use super::*;
const META: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}"#;
fn read(s: &str) -> R<Program> {
    let lines = format!("{META}\n{s}\n");
    Program::decode(lines.as_bytes(), lines.len() as u64)
}
#[test]
fn invalid_or_ambiguous_records() {
    for line in [
        r#"{"ie":0,"sort":0,"sort":1}"#,
        r#"{"in":1,"str":{"pre":0,"str":"x","str":"z"}}"#,
        r#"{"ie":0,"bvar":0,"sort":0}"#,
        r#"{"ie":0,"sort":-1}"#,
        r#"{"app":{"arg":1,"fn":0},"ie":0}"#,
        r#"{"in":0,"str":{"pre":0,"str":"n"}}"#,
        r#"{"il":1,"succ":1}"#,
        r#"{"ie":0,"natVal":"-12"}"#,
        r#"{"ie":0,"sort":01}"#,
        r#"{"ie":0,"sort":4294967296}"#,
    ] {
        assert!(read(line).is_err(), "{line}")
    }
}
#[test]
fn decimal_fast_path() {
    let mut state = 1u32;
    for n in (0..10000)
        .chain([0, 1, 99, 10_000_000, 99_999_999, 100_000_000, MAX - 1])
        .chain((0..10000).map(|_| {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            state % MAX
        }))
    {
        let s = format!("{n},\"fn\":12345");
        let mut bytes = s.as_bytes();
        assert_eq!(dec(&mut bytes), Some(n));
        assert_eq!(bytes, b",\"fn\":12345")
    }
}
#[test]
fn no_primitive_by_spelling() {
    let p = read(
        r#"{"in":1,"str":{"pre":0,"str":"Nat"}}
{"in":2,"str":{"pre":1,"str":"add"}}
{"ie":0,"sort":0}
{"axiom":{"name":2,"type":0,"levelParams":[],"isUnsafe":false}}"#,
    )
    .unwrap();
    assert!(
        p.check(1)
            .unwrap_err()
            .to_string()
            .contains("incompatible primitive Nat.add")
    )
}
#[test]
fn no_out_of_scope_reference_even_in_a_later_worker() {
    let mut lines = String::new();
    for i in 1..=256 {
        lines.push_str(&format!("{{\"in\":{i},\"num\":{{\"i\":{i},\"pre\":0}}}}\n"))
    }
    lines.push_str("{\"ie\":0,\"sort\":0}\n{\"const\":{\"name\":256,\"us\":[]},\"ie\":1}\n");
    for i in 1..=256 {
        let ty = u32::from(i == 21);
        lines.push_str(&format!(
            "{{\"axiom\":{{\"name\":{i},\"type\":{ty},\"levelParams\":[],\"isUnsafe\":false}}}}\n"
        ))
    }
    let p = read(&lines).unwrap();
    for jobs in [1, 2, 4] {
        assert!(p.check(jobs).is_err())
    }
}
