// What the driver needs from the process it runs in.
//
// The command line comes from `moonbitlang/core/env`; the four `extern "js"`
// functions below are the whole of the hand-written JavaScript left in the
// project, because the standard library does not offer them:
//
//   - the process *exit code*: `moonbitlang/x/sys`'s `exit` calls
//     `process.exit()`, which can truncate buffered output when stdout is a
//     pipe — exactly how the CLI is usually invoked,
//   - stderr: the standard library only prints to stdout,
//   - running a generated script with `node` (`child_process`),
//   - catching an exception thrown by the runtime itself (`guard_host_errors`).

///|
/// A failure that came from outside the compiler: the JavaScript runtime threw
/// while the compiler was running. [[guard_host]] raises it, and `compile_file`
/// turns it into a diagnostic, the way the phases' `EffektError` becomes one.
priv suberror HostFailure {
  /// The engine ran out of stack: the program is too large or too deeply nested
  /// for the stack the compiler was given (see `guard_host_errors`).
  OutOfStack
  /// Anything else: a bug in the compiler or in the host, with the runtime's own
  /// message.
  Other(String)
}

///|
/// Runs `body`, reporting a JavaScript exception that escapes it to one of the
/// two callbacks.
///
/// A MoonBit `raise` is a *value* — the backend compiles it into a return — so
/// nothing but the runtime itself can throw through `body`. The exception that
/// happens in practice is the engine's `RangeError` when the stack is
/// exhausted: the parser, the normalizer and the substitution recurse once per
/// nested statement (the normalizer also once per statement of a block), so a
/// large enough program overflows whatever stack `node` was started with — the
/// README has the measurements. Without this, such a program kills the compiler
/// with a JavaScript stack trace, which names the compiler's internals and not
/// the problem.
extern "js" fn guard_host_errors(
  body : () -> Unit,
  on_out_of_stack : () -> Unit,
  on_other : (String) -> Unit,
) -> Unit =
  #| (body, onOutOfStack, onOther) => {
  #|   try {
  #|     body();
  #|   } catch (e) {
  #|     // Node reports stack exhaustion as a RangeError ("Maximum call stack
  #|     // size exceeded"). Its other RangeErrors — an invalid array length, say —
  #|     // are ordinary bugs and are reported as such.
  #|     if (e instanceof RangeError && /stack|recursion/i.test(String(e.message))) {
  #|       onOutOfStack();
  #|     } else {
  #|       onOther(String((e && e.message) || e));
  #|     }
  #|   }
  #| }

///|
/// Runs `body` under [[guard_host_errors]], raising the failure the runtime threw.
///
/// The two callbacks of [[guard_host_errors]] cannot raise: they are called from
/// JavaScript, where a MoonBit error is a return value nobody reads. They record the
/// failure instead, and this raises it once the call has returned.
fn[T] guard_host(body : () -> T) -> T raise HostFailure {
  let mut result : T? = None
  let mut failure : HostFailure? = None
  guard_host_errors(
    () => result = Some(body()),
    () => failure = Some(OutOfStack),
    message => failure = Some(Other(message)),
  )
  if failure is Some(f) {
    raise f
  }
  // The runtime either returned from `body` (which set `result`) or threw at it
  // (which set `failure`), so one of the two is always there.
  result.unwrap()
}

///|
/// Sets the process exit code.
///
/// Deliberately does *not* call `process.exit()`: see the note above.
extern "js" fn node_set_exit_code(code : Int32) -> Unit =
  #| (code) => { process.exitCode = code; }

///|
extern "js" fn node_eprintln(message : String) -> Unit =
  #| (message) => { process.stderr.write(message + "\n"); }

///|
extern "js" fn node_run(path : String) -> Int32 =
  #| (path) => {
  #|   const cp = require("node:child_process");
  #|   try {
  #|     cp.execFileSync(process.execPath, [path], { stdio: "inherit" });
  #|     return 0;
  #|   } catch (e) {
  #|     if (typeof e.status === "number") return e.status;
  #|     console.error(String(e.message || e));
  #|     return 1;
  #|   }
  #| }

///|
/// The arguments the compiler was invoked with, without the interpreter and
/// the script itself: on JavaScript `@env.args()` is the raw `process.argv`.
pub fn command_line_args() -> Array[String] {
  let args = @env.args()
  if args.length() <= 2 {
    []
  } else {
    args[2:].to_owned()
  }
}

///|
/// Sets the exit code the CLI finishes with.
pub fn exit(code : Int32) -> Unit {
  node_set_exit_code(code)
}

///|
/// Writes a message to stderr, keeping stdout for the program's own output
/// when `--run` is used (and for the generated JavaScript with `--show-js`).
pub fn eprintln(message : String) -> Unit {
  node_eprintln(message)
}

///|
/// Executes a generated script with `node`, returning its exit code.
pub fn run_node(path : String) -> Int32 {
  node_run(path)
}
