// Building arrays without duplicates.
//
// A compiler collects a lot into arrays: the free variables of a tree, the
// candidates of a scope, the modules a file imports. Appending with `push`
// alone duplicates, so the same loop — append unless the element is already
// there — used to be spelled out at twenty call sites and re-implemented as
// four private helpers (`dedup_syms`, `dedup_syms_strings`, `push_new`,
// `unique_candidates`). These are the one place it lives now.
//
// The `by` variants are for elements whose identity is not their `Eq`: types
// are compared up to binder renaming (`same_type`), diagnostics by their text
// (`same_message`), and a `Sym` compares by `uid` — so `push_unique` covers the
// common case and only a real comparison of its own needs a `by`.

///|
/// Appends `value` to `out` unless it already contains it.
///
/// The array keeps the order in which elements were first appended, so this is
/// "concatenate these two sets" rather than `Array::dedup`'s "drop *consecutive*
/// duplicates" (which is a different operation and runs in place).
pub fn[T : Eq] push_unique(out : Array[T], value : T) -> Unit {
  if !out.contains(value) {
    out.push(value)
  }
}

///|
/// Appends `value` to `out` unless an element for which `same` holds is already
/// in it. `push_unique` is this with `Eq::equal`.
pub fn[T] push_unique_by(
  out : Array[T],
  value : T,
  same : (T, T) -> Bool,
) -> Unit {
  if !out.any(other => same(other, value)) {
    out.push(value)
  }
}

///|
/// Appends every element of `values` that `out` does not contain yet, in order.
pub fn[T : Eq] push_all_unique(out : Array[T], values : ArrayView[T]) -> Unit {
  for value in values {
    push_unique(out, value)
  }
}

///|
/// Appends every element of `values` that no element `same` holds of is in
/// `out` yet, in order.
pub fn[T] push_all_unique_by(
  out : Array[T],
  values : ArrayView[T],
  same : (T, T) -> Bool,
) -> Unit {
  for value in values {
    push_unique_by(out, value, same)
  }
}

///|
/// The elements of `values` without duplicates, in the order they first occur.
pub fn[T : Eq] dedup(values : ArrayView[T]) -> Array[T] {
  let out : Array[T] = []
  push_all_unique(out, values)
  out
}

///|
/// The elements of `values` without duplicates according to `same`, in the order
/// they first occur. `dedup` is this with `Eq::equal`.
pub fn[T] dedup_by(values : ArrayView[T], same : (T, T) -> Bool) -> Array[T] {
  let out : Array[T] = []
  push_all_unique_by(out, values, same)
  out
}
