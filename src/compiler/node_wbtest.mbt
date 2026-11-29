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
  let mut out_of_stack = false
  guard_host(() => ignore(recurse_without_end(0))) catch {
    OutOfStack => out_of_stack = true
    Other(message) => fail("expected stack exhaustion, got \{message}")
  }
  assert_true(out_of_stack)
}

///|
test "the host guard passes a run through" {
  let mut ran = false
  guard_host(() => ran = true) catch {
    OutOfStack => fail("did not expect the stack to run out")
    Other(message) => fail("did not expect a host failure: \{message}")
  }
  assert_true(ran)
}
