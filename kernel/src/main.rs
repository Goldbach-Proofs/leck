use leck_kernel::{Error, ErrorKind, Program};
use std::process::ExitCode;
#[global_allocator]
static HEAP: mimalloc::MiMalloc = mimalloc::MiMalloc;
fn run() -> Result<(), Error> {
    let mut args = std::env::args_os().skip(1);
    let mut path = None;
    let mut jobs = 4;
    let mut debug = false;
    let mut parse = false;
    while let Some(a) = args.next() {
        match a.to_str() {
            Some("--parse-only") => parse = true,
            Some("--stats") => debug = true,
            Some("--jobs" | "-j") => {
                jobs = args
                    .next()
                    .and_then(|n| n.to_str()?.parse::<usize>().ok())
                    .filter(|n| *n > 0 && *n <= 256)
                    .ok_or_else(|| Error::unsupported("expected 1 to 256 jobs"))?
            }
            Some("--help" | "-h") => {
                println!("leck-kernel [--jobs N] [--stats] FILE.ndjson");
                return Ok(());
            }
            Some("--version" | "-V") => {
                println!("leck-kernel {}", env!("CARGO_PKG_VERSION"));
                return Ok(());
            }
            _ if path.is_none() => path = Some(a),
            _ => return Err(Error::unsupported("too many arguments")),
        }
    }
    let file = path.ok_or_else(|| Error::unsupported("expected a Lean export file"))?;
    let start = std::time::Instant::now();
    let p = Program::read(std::path::Path::new(&file))?;
    if debug {
        eprintln!(
            "decoded {} declarations, {} expressions in {:.3}s",
            p.declarations(),
            p.expressions(),
            start.elapsed().as_secs_f64()
        );
    }
    if parse {
        return Err(Error::unsupported("parsed only"));
    }
    let checking = std::time::Instant::now();
    p.check(jobs)?;
    if debug {
        eprintln!(
            "checked {} groups in {:.3}s (total {:.3}s)",
            p.groups(),
            checking.elapsed().as_secs_f64(),
            start.elapsed().as_secs_f64()
        );
    }
    Ok(())
}
fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(match e.kind() {
                ErrorKind::Invalid => 1,
                ErrorKind::Unsupported => 2,
                ErrorKind::Internal => 3,
            })
        }
    }
}
