// Whitebox tests for the host layer's failure guard (`node.mbt`).
//
// The guard is what keeps a runtime failure — in practice the engine running out
// of stack — from killing the compiler with a JavaScript stack trace. It is
// tested on the mechanism rather than through a program that is nested deeply
// enough to overflow, because such a test would pin the parser's stack use
// instead of the guard.

///|
/// Recursion that accumulates, so that the engine cannot turn it into a loop and
/// the stack is exhausted after a few thousand frames.
fn recurse_without_end(n : Int32) -> Int32 {
  1 + recurse_without_end(n + 1)
}

///|
test "the host guard reports the engine running out of stack" {
  let failure = guard_host(() => ignore(recurse_without_end(0)))
  match failure {
    Some(OutOfStack) => ()
    Some(Other(message)) => fail("expected stack exhaustion, got \{message}")
    None => fail("expected the host guard to report a failure")
  }
}

///|
test "the host guard passes a run through" {
  let mut ran = false
  assert_true(guard_host(() => ran = true) is None)
  assert_true(ran)
}
