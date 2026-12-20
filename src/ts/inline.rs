//! Delimit one expression before the AirR lexer touches its contents.
//! This is an operand check for trusted host code, not a sandbox. Bun checks
//! the generated function against its concrete TypeScript signature.
fn global(s: &str) -> bool {
    matches!(
        s,
        "Math"
            | "Number"
            | "String"
            | "Boolean"
            | "BigInt"
            | "JSON"
            | "Array"
            | "Object"
            | "RegExp"
            | "undefined"
            | "NaN"
            | "Infinity"
            | "true"
            | "false"
            | "null"
    )
}

pub(crate) fn operand(s: &str) -> bool {
    super::exports::identifier(s) && !global(s) && !matches!(s, "mut" | "ref")
}

pub fn block(text: &str) -> Option<usize> {
    let mut scan = Scanner {
        rest: text.strip_prefix('{')?,
        inputs: None,
    };
    scan.code(0).ok()?;
    Some(text.len() - scan.rest.len())
}

pub(crate) fn expression(text: &str, inputs: &[&str]) -> Result<String, String> {
    let mut scan = Scanner {
        rest: text
            .strip_prefix('{')
            .ok_or("expected unsafe ts expression in braces")?,
        inputs: Some(inputs),
    };
    scan.code(0)?;
    if !scan.rest.is_empty() || text[1..text.len() - 1].trim().is_empty() {
        return Err("expected one TypeScript expression".into());
    }
    Ok(text[1..text.len() - 1].to_owned())
}

struct Scanner<'a> {
    rest: &'a str,
    inputs: Option<&'a [&'a str]>,
}

impl Scanner<'_> {
    fn next(&mut self) -> Result<char, String> {
        let c = self
            .rest
            .chars()
            .next()
            .ok_or("unterminated unsafe ts expression")?;
        self.rest = &self.rest[c.len_utf8()..];
        Ok(c)
    }

    fn eat(&mut self, s: &str) -> bool {
        if let Some(tail) = self.rest.strip_prefix(s) {
            self.rest = tail;
            true
        } else {
            false
        }
    }

    fn literal(&mut self, quote: char, depth: usize) -> Result<(), String> {
        let mut class = false;
        loop {
            let c = self.next()?;
            match c {
                '\\' => {
                    self.next()?;
                }
                '[' if quote == '/' => class = true,
                ']' if quote == '/' => class = false,
                '$' if quote == '`' && self.eat("{") => self.code(depth + 1)?,
                _ if c == quote && !class => break,
                '\n' | '\r' if quote != '`' => return Err("unterminated TypeScript literal".into()),
                _ => {}
            }
        }
        if quote == '/' {
            self.rest = self
                .rest
                .trim_start_matches(|c: char| c.is_ascii_alphabetic());
        }
        Ok(())
    }

    fn code(&mut self, depth: usize) -> Result<(), String> {
        if depth > 64 {
            return Err("TypeScript expression is nested too deeply".into());
        }
        let mut expect_value = true;
        let mut member = false;
        loop {
            let start = self.rest;
            let c = self.next()?;
            if c.is_whitespace() {
                continue;
            }
            let property = member;
            member = false;
            match c {
                '}' => return Ok(()),
                '{' => {
                    self.code(depth + 1)?;
                    expect_value = false;
                }
                '/' if self.eat("/") => {
                    self.rest = self.rest.trim_start_matches(|c| !matches!(c, '\n' | '\r'));
                    member = property;
                }
                '/' if self.eat("*") => {
                    self.rest = self
                        .rest
                        .split_once("*/")
                        .ok_or("unterminated TypeScript comment")?
                        .1;
                    member = property;
                }
                '\'' | '"' | '`' => {
                    self.literal(c, depth)?;
                    expect_value = false;
                }
                '/' if expect_value => {
                    self.literal(c, depth)?;
                    expect_value = false;
                }
                '.' => {
                    member = true;
                    expect_value = true;
                }
                ')' | ']' => expect_value = false,
                c if c.is_ascii_digit() => {
                    self.rest = self
                        .rest
                        .trim_start_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
                    expect_value = false;
                }
                c if c.is_alphabetic() || c == '_' || c == '$' => {
                    self.rest = self
                        .rest
                        .trim_start_matches(|c: char| c.is_alphanumeric() || c == '_' || c == '$');
                    let word = &start[..start.len() - self.rest.len()];
                    if let Some(inputs) = self.inputs {
                        if matches!(
                            word,
                            "import" | "await" | "eval" | "Function" | "constructor"
                        ) {
                            return Err(format!("unsupported operation in unsafe ts: {word}"));
                        }
                        if !property
                            && !global(word)
                            && !inputs.contains(&word)
                            && !matches!(
                                word,
                                "typeof"
                                    | "as"
                                    | "number"
                                    | "bigint"
                                    | "string"
                                    | "boolean"
                                    | "unknown"
                            )
                        {
                            return Err(format!("undeclared TypeScript operand {word}"));
                        }
                    }
                    expect_value = word == "typeof";
                }
                ';' | '\\' if self.inputs.is_some() => {
                    return Err("expected one synchronous TypeScript expression".into());
                }
                '=' if self.rest.starts_with('>') && self.inputs.is_some() => {
                    return Err("define the arrow function in a TypeScript adapter or pass an AirR callback".into());
                }
                _ => expect_value = true,
            }
        }
    }
}
