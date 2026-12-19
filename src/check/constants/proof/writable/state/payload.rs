//! v2 transports data only. Keep the goal identity in the local handle and
//! check caller-supplied shape and resource limits before accepting a reply.
use super::*;
use airr_host_std::proof_search::{
    Application, CandidateReader, ExactMatrix, MAX_MESSAGE_BYTES, SearchReply, TypedGoal,
};
use num_bigint::BigUint;

fn charge(budget: &Budget, pos: Position, n: usize) -> Checked<()> {
    budget
        .charge(n, pos)
        .map_err(|e| anyhow::Error::msg(e.message))
}

fn fetch<T>(
    budget: &Budget,
    pos: Position,
    name: &str,
    format: u32,
    input: &[u8],
    limit: usize,
    decode: impl FnOnce(&mut CandidateReader<'_>) -> std::io::Result<T>,
) -> Checked<Result<T, String>> {
    let limit = limit.min(budget.remaining.get());
    let reply = budget
        .search
        .request_decoded(name, format, input, limit, |reader| {
            let size = reader.remaining();
            Ok((size, decode(reader)?))
        })?;
    Ok(match reply {
        SearchReply::Candidate((size, reply)) => {
            charge(budget, pos, size)?;
            Ok(reply)
        }
        SearchReply::Miss => Err(format!("proof worker {name} found no candidate")),
        SearchReply::Unsupported => Err(format!(
            "proof worker {name} does not support format {format}"
        )),
    })
}

impl Writable {
    fn expression_reply(
        &mut self,
        values: &Values,
        name: &str,
        format: u32,
        budget: &Budget,
        pos: Position,
    ) -> Checked<Result<Reply, String>> {
        let n = values.0.len();
        ensure!(
            (1..=TypedGoal::MAX_INPUTS).contains(&n),
            "invalid expression input count"
        );
        charge(budget, pos, n)?;
        let mut terms = Vec::with_capacity(n);
        for value in &values.0 {
            match self.resolve(value)? {
                Ok(id) => terms.push(id),
                Err(why) => return Ok(Err(why)),
            }
        }
        let Backend::Steps(ctx) = &mut self.backend else {
            bail!("expression search requires a proof step")
        };
        let input = match ctx.typed_goal(&terms)? {
            Ok(query) => query.to_bytes()?,
            Err(why) => return Ok(Err(why)),
        };
        ensure!(
            input.len() <= budget.max_value_bytes,
            "expression request exceeds comptime.max_value_bytes"
        );
        charge(budget, pos, input.len())?;
        let answer = match fetch(
            budget,
            pos,
            name,
            format,
            &input,
            budget.max_value_bytes,
            |r| Application::read(r, n),
        )? {
            Ok(candidate) => candidate,
            Err(why) => return Ok(Err(why)),
        };
        Ok(ctx.check_application(&terms, &answer)?.map(Reply::Expr))
    }

    pub(super) fn exchange(
        &mut self,
        op: ProofOp,
        args: &[&Value],
        budget: &Budget,
        pos: Position,
    ) -> Checked<Result<Value, String>> {
        let (Value::String(name), Value::I64(format)) = (args[1], args[2]) else {
            bail!("invalid proof search request")
        };
        let name = name.as_str();
        let format = u32::try_from(*format)
            .ok()
            .filter(|&id| id != 0)
            .context("proof search format must be a nonzero u32")?;
        let goal = self.main_goal().context("missing main goal")?;
        if let (ProofOp::OffloadExpr, [Value::Vector(_, values)]) = (op, &args[3..]) {
            let result = self.expression_reply(values, name, format, budget, pos)?;
            return Ok(result.map(|reply| {
                self.register(Handle::Candidate {
                    id: self.next,
                    goal,
                    reply,
                })
            }));
        }
        let (input, shape, limit) = match (op, &args[3..]) {
            (ProofOp::OffloadBytes, [Value::Vector(Element::U8, values)]) => {
                ensure!(
                    values.0.len() <= MAX_MESSAGE_BYTES,
                    "proof search request exceeds byte limit"
                );
                charge(budget, pos, values.0.len())?;
                let input = values
                    .0
                    .iter()
                    .map(|value| match value {
                        Value::U8(n) => Ok(*n),
                        _ => bail!("expected a byte vector"),
                    })
                    .collect::<Checked<Vec<_>>>()?;
                // bytes() materializes one interpreter Value per byte inside a Result.
                let slots = budget.max_value_bytes / size_of::<Value>();
                (input, None, slots.saturating_sub(1))
            }
            (ProofOp::OffloadSparse, [Value::Vector(_, values)]) => {
                let (ctx, rules) = match self.arithmetic_rules(values)? {
                    Ok(pair) => pair,
                    Err(why) => return Ok(Err(why)),
                };
                let rows = match ctx.nat_sparse_rows(&rules)? {
                    Ok(rows) => rows,
                    Err(why) => return Ok(Err(why)),
                };
                let shape = (rows.rows.len() - 1, 1);
                let index = ExactMatrix::index_bytes(shape.0, shape.1)?;
                let input = rows.to_bytes()?;
                ensure!(
                    input.len() <= budget.max_value_bytes,
                    "sparse request exceeds comptime.max_value_bytes"
                );
                charge(budget, pos, input.len())?;
                (
                    input,
                    Some(shape),
                    budget.max_value_bytes.saturating_sub(index),
                )
            }
            (
                ProofOp::OffloadMatrix,
                [
                    Value::Vector(Element::I64, values),
                    Value::I64(columns),
                    Value::I64(d),
                    Value::Struct(_, fields),
                ],
            ) => {
                let [Value::I64(rows), Value::I64(cols)] = fields.0.as_slice() else {
                    bail!("expected a reply shape")
                };
                let shape = (
                    usize::try_from(*rows).context("invalid reply row count")?,
                    usize::try_from(*cols).context("invalid reply column count")?,
                );
                let index = ExactMatrix::index_bytes(shape.0, shape.1)?;
                let columns = usize::try_from(*columns).context("invalid matrix column count")?;
                ensure!(
                    values.0.len() <= ExactMatrix::MAX_ENTRIES,
                    "matrix exceeds entry limit"
                );
                charge(budget, pos, values.0.len())?;
                let numbers = values
                    .0
                    .iter()
                    .map(|value| match value {
                        Value::I64(n) => Ok(*n),
                        _ => bail!("expected an integer vector"),
                    })
                    .collect::<Checked<Vec<_>>>()?;
                let input = ExactMatrix::from_i64(columns, *d, &numbers)?.into_bytes();
                charge(budget, pos, input.len())?;
                (
                    input,
                    Some(shape),
                    budget.max_value_bytes.saturating_sub(index),
                )
            }
            _ => bail!("invalid proof search payload"),
        };
        let result = fetch(budget, pos, name, format, &input, limit, |reader| {
            Ok(match shape {
                Some(shape) => Reply::Matrix(Rc::new(ExactMatrix::read(reader, Some(shape))?)),
                None => Reply::Bytes(reader.read_remaining()?),
            })
        })?;
        Ok(result.map(|reply| {
            self.register(Handle::Candidate {
                id: self.next,
                goal,
                reply,
            })
        }))
    }
}

pub(super) fn project(
    matrix: &ExactMatrix,
    op: ProofOp,
    args: &[&Value],
    out: &Ty,
    budget: &Budget,
    pos: Position,
) -> Checked<Result<Value, String>> {
    if op == ProofOp::CandidateScaledValues {
        let (rows, cols) = matrix.shape();
        let count = rows * cols + 1;
        ensure!(
            count + 1 <= budget.max_value_bytes / size_of::<Value>(),
            "scaled matrix exceeds comptime.max_value_bytes"
        );
        charge(budget, pos, count)?;
        return Ok(matrix
            .scaled_values()
            .map(|values| {
                Value::Vector(
                    Element::I64,
                    Values(values.into_iter().map(Value::I64).collect()),
                )
            })
            .map_err(|e| e.to_string()));
    }
    let (Value::I64(row), Value::I64(col), Ty::Struct(tuple)) = (args[1], args[2], out) else {
        bail!("invalid matrix index")
    };
    let entry = usize::try_from(*row)
        .ok()
        .zip(usize::try_from(*col).ok())
        .and_then(|(r, c)| matrix.numerator(r, c))
        .with_context(|| format!("matrix entry [{row}, {col}] out of range"))?;
    let denominator = matrix.denominator();
    let bytes = entry.magnitude.len() + denominator.len();
    charge(budget, pos, bytes)?;
    // Each byte adds fewer than three decimal digits. The sign is separate.
    ensure!(
        4 * size_of::<Value>() + 3 * bytes + 1 <= budget.max_value_bytes,
        "matrix entry exceeds comptime.max_value_bytes"
    );
    let nat = |data: &[u8]| Value::Nat(BigUint::from_bytes_le(data).to_string().into());
    Ok(Ok(Value::Struct(
        tuple.clone(),
        Values(vec![
            Value::Bool(entry.negative),
            nat(entry.magnitude),
            nat(denominator),
        ]),
    )))
}
