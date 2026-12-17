//! A logical Tile entry is verified before either proof emission or host
//! lowering. Block arguments are the ordered read handles and optional prior
//! output, followed by index vectors, an optional random key and an optional i64 limit.
use super::*;
use crate::value::TensorOp;

#[pliron_op(name = "rn.tile", format, interfaces = [OneResultInterface, NRegionsInterface<0>], attributes = (tile_program: Operator))]
pub struct TileOp;

impl Verify for TileOp {
    fn verify(&self, ctx: &Context) -> pliron::result::Result<()> {
        let handle = self.get_operation().deref(ctx);
        let inputs = handle
            .operands()
            .map(|v| value_type(v.get_type(ctx), ctx))
            .collect::<Result<Vec<_>, _>>()?;
        let attr = self.get_attr_tile_program(ctx);
        let Some(Operator::Tensor(op)) = attr.as_deref() else {
            return verify_err!(self.loc(ctx), "expected a Tile program");
        };
        let ty = value_type(handle.get_type(0), ctx)?;
        if op.result_type(&inputs).as_ref() != Ok(&ty) {
            return verify_err!(self.loc(ctx), "invalid Tile signature or data dependency");
        }
        let views = match op {
            TensorOp::LaunchMatrix(view, _) => std::slice::from_ref(view),
            TensorOp::LaunchTiles(_, views, _) => &views.inputs,
            // Dense dynamic entries have no static view descriptors. The
            // signature above checks the operation subset and block shape.
            TensorOp::LaunchDenseTiles(..)
            | TensorOp::LaunchScan(..)
            | TensorOp::LaunchIndices(..)
            | TensorOp::LaunchHistogram(..)
            | TensorOp::LaunchLastIndex(..) => return Ok(()),
            _ => return verify_err!(self.loc(ctx), "expected a matrix Tile program"),
        };
        let output = views[0].plan();
        for input in views {
            let view = input.plan();
            if view.bounds().is_err()
                || output.shape != view.shape
                || output.block != view.block
                || output.output_offset != view.output_offset
                || output.output_stride != view.output_stride
            {
                return verify_err!(self.loc(ctx), "inconsistent Tile layout");
            }
        }
        if inputs
            .iter()
            .filter(|ty| matches!(ty.tensor_parts(), Some((_,t)) if *t != Ty::I64))
            .count()
            == views.len()
            && (output.output_offset != 0 || output.output_stride != output.shape[1])
        {
            return verify_err!(
                self.loc(ctx),
                "pitched Tile output requires initial storage"
            );
        }
        Ok(())
    }
}

pub(crate) fn checked(
    operator: TensorOp,
    inputs: &[Ty],
    pos: Position,
) -> Result<TensorOp, Diagnostic> {
    let mut ctx = Context::new();
    let result = operator
        .result_type(inputs)
        .map_err(|why| Diagnostic::new("TileError", pos, why))?;
    let ty = ir_type(&ctx, &result);
    let params = inputs.iter().map(|t| ir_type(&ctx, t)).collect();
    let block = BasicBlock::new(&mut ctx, None, params);
    let args = block.deref(&ctx).arguments().collect();
    let op = create::<TileOp>(&mut ctx, vec![ty], args, vec![]);
    op.set_attr_tile_program(&ctx, Operator::Tensor(operator));
    op.get_operation().insert_at_back(block, &ctx);
    verify_op(&op, &ctx)
        .map_err(|e| Diagnostic::new("TileError", pos, e.disp(&ctx).to_string()))?;
    let attr = op.get_attr_tile_program(&ctx).unwrap();
    let Operator::Tensor(program) = &*attr else {
        unreachable!()
    };
    Ok(program.clone())
}
