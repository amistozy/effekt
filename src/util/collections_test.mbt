// Tests for the "append unless it is already there" helpers.
//
// The operation is what a compiler needs to concatenate sets: `Array::push`
// alone duplicates, and `Array::dedup` (which drops *consecutive* duplicates, in
// place) is a different thing.

///|
test "push_unique keeps the first occurrence" {
  let out : Array[String] = []
  for x in ["b", "a", "b", "c", "a"] {
    @util.push_unique(out, x)
  }
  assert_eq(out, ["b", "a", "c"])
}

///|
test "push_all_unique appends in order and skips what is there" {
  let out : Array[String] = ["a", "b"]
  @util.push_all_unique(out, ["b", "c", "a", "d"])
  assert_eq(out, ["a", "b", "c", "d"])
}

///|
test "dedup is not Array::dedup: it drops every repeat, not only a run" {
  assert_eq(@util.dedup(["a", "b", "a"]), ["a", "b"])
  let empty : Array[String] = []
  assert_eq(@util.dedup(empty), [])
}

///|
test "dedup leaves the input alone" {
  let input = ["a", "a"]
  ignore(@util.dedup(input))
  assert_eq(input, ["a", "a"])
}

///|
test "push_unique_by accepts an identity of its own" {
  // Identity that is not `Eq`: compare by length, the way the compiler compares
  // types up to binder renaming and diagnostics by their text.
  let out : Array[String] = []
  @util.push_unique_by(out, "abc", (a, b) => a.length() == b.length())
  @util.push_unique_by(out, "xyz", (a, b) => a.length() == b.length())
  @util.push_unique_by(out, "de", (a, b) => a.length() == b.length())
  assert_eq(out, ["abc", "de"])
}

///|
test "push_all_unique_by and dedup_by compare with the given predicate" {
  let out : Array[String] = []
  @util.push_all_unique_by(out, ["aa", "b", "cc", "d"], (a, b) => {
    a.length() == b.length()
  })
  assert_eq(out, ["aa", "b"])
  assert_eq(
    @util.dedup_by(["aa", "b", "cc"], (a, b) => a.length() == b.length()),
    ["aa", "b"],
  )
}
