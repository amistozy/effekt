// The type language of Effekt.
//
// Mirrors `effekt/symbols/types.scala`. Types mention symbols (type
// constructors, type parameters, effect interfaces), so the `Sym` enum lives
// in the same package.

///|
/// Value types.
///
/// Equality is derived, and therefore structural: the same constructor with
/// equal arguments, symbols by identity and capture sets as sets (see
/// `Eq for Captures`).
#derive(Eq)
pub(all) enum ValueType {
  /// The type of a first-class (boxed) block.
  BoxedType(BlockType, Captures)
  /// A reference to a type variable (value or unification variable).
  ValueTypeRef(Sym)
  /// A reference to a type constructor applied to arguments.
  ValueTypeApp(Sym, Array[ValueType])
}

///|
/// Block types: functions and interfaces (effects).
///
/// Equality is derived, see `ValueType`; effect sets are the one field whose
/// `Eq` is not structural (see `Eq for Effects`).
#derive(Eq)
pub(all) enum BlockType {
  /// A (second-class) function type.
  ///
  /// `cparams` holds one capture per block parameter and one per effect.
  FunctionType(
    Array[Sym],
    Array[Captures],
    Array[ValueType],
    Array[BlockType],
    ValueType,
    Effects,
  )
  /// An effect / capability type, e.g. `State[Int]`.
  InterfaceType(Sym, Array[ValueType])
}

///|
pub fn BlockType::interface_name(self : BlockType) -> Name? {
  match self {
    InterfaceType(ctor, _) => Some(ctor.name())
    _ => None
  }
}

///|
/// A set of effects. Effect sets carry no order and are deduplicated on
/// demand; keeping duplicates around is important while substituting types.
pub(all) struct Effects {
  effects : Array[BlockType]
}

///|
pub fn Effects::Effects(effects : Array[BlockType]) -> Effects {
  { effects, }
}

///|
pub fn Effects::empty() -> Effects {
  { effects: [], }
}

///|
pub fn Effects::is_empty(self : Effects) -> Bool {
  self.effects.is_empty()
}

///|
pub fn Effects::non_empty(self : Effects) -> Bool {
  !self.effects.is_empty()
}

///|
pub fn Effects::size(self : Effects) -> Int32 {
  self.effects.length()
}

///|
pub fn Effects::to_list(self : Effects) -> Array[BlockType] {
  dedup_blocks(self.effects)
}

///|
pub fn Effects::union(self : Effects, other : Effects) -> Effects {
  { effects: self.effects + other.effects, }
}

///|
pub fn Effects::filter_not(self : Effects, p : (BlockType) -> Bool) -> Effects {
  { effects: self.effects.filter(x => !p(x)), }
}

///|
pub fn Effects::forall(self : Effects, p : (BlockType) -> Bool) -> Bool {
  self.effects.all(p)
}

///|
pub fn Effects::exists(self : Effects, p : (BlockType) -> Bool) -> Bool {
  self.effects.any(p)
}

///|
pub fn Effects::distinct(self : Effects) -> Effects {
  { effects: dedup_blocks(self.effects), }
}

///|
pub fn dedup_blocks(xs : ArrayView[BlockType]) -> Array[BlockType] {
  let out : Array[BlockType] = []
  for x in xs {
    if !out.any(y => same_type(x, y)) {
      out.push(x)
    }
  }
  out
}

// ---------------------------------------------------------------------------
// Equality up to binder renaming
//
// Every *written* function type binds its own type and capture parameters, so
// `==` — which compares symbols by identity — says that two occurrences of the
// same type are different. `State[() => Unit / {Exc} at {}]` written in a
// signature and `State[() => Unit / {Exc} at {}]` written at a call site are the
// same effect (upstream issue #727), but the two `Exc` captures are distinct
// symbols.
//
// This is the relation effect sets are compared with. It is what upstream's
// `sameType` is: structural equality that renames the binders of one side to the
// other's as it descends, instead of building a substitution (see
// `unify_function_types`, which renames the same way).
// ---------------------------------------------------------------------------

///|
/// The bindings of the enclosing function types that are in scope while two
/// types are compared: the left side's type parameters, and its capture
/// parameters, each mapped to the right side's. A variable that is bound by
/// neither side is compared by identity.
priv struct Renaming {
  types : Array[(Int32, Int32)]
  captures : Array[(Int32, Int32)]
}

///|
fn Renaming::none() -> Renaming {
  { types: [], captures: [], }
}

///|
/// Extends `self` with the parameters the two function types bind; the right
/// side's are the image of the left side's.
fn Renaming::bind(
  self : Renaming,
  left_tparams : ArrayView[Sym],
  right_tparams : ArrayView[Sym],
  left_cparams : ArrayView[Captures],
  right_cparams : ArrayView[Captures],
) -> Renaming {
  let types = self.types.copy()
  for i in 0..<left_tparams.length() {
    types.push((left_tparams[i].uid(), right_tparams[i].uid()))
  }
  let captures = self.captures.copy()
  for i in 0..<left_cparams.length() {
    // A capture slot is either a written capture parameter or a unification
    // variable; both are binders of this function type. Slots of different
    // shapes are not related, and bind nothing.
    match (left_cparams[i], right_cparams[i]) {
      (CaptureSetOf([l]), CaptureSetOf([r])) =>
        captures.push((l.uid(), r.uid()))
      (CaptVar(l), CaptVar(r)) => captures.push((l.uid(), r.uid()))
      _ => ()
    }
  }
  { types, captures, }
}

///|
fn rename(env : ArrayView[(Int32, Int32)], s : Sym) -> Int32 {
  for pair in env {
    if pair.0 == s.uid() {
      return pair.1
    }
  }
  s.uid()
}

///|
/// Equality up to binder renaming, on block types (effects and functions).
///
/// Effects compare by their type constructor and their arguments, functions
/// additionally by their parameters, result and effect set, the latter as a set
/// (like `unify_effects` does).
pub fn same_type(a : BlockType, b : BlockType) -> Bool {
  same_block_type_in(Renaming::none(), a, b)
}

///|
/// Equality up to binder renaming, on value types. The `Renaming` versions of
/// these two are the recursive cases; the exported ones start with no binders
/// in scope.
pub fn same_value_type(a : ValueType, b : ValueType) -> Bool {
  same_value_type_in(Renaming::none(), a, b)
}

///|
fn same_block_type_in(env : Renaming, a : BlockType, b : BlockType) -> Bool {
  match (a, b) {
    (InterfaceType(c1, args1), InterfaceType(c2, args2)) =>
      c1.uid() == c2.uid() && same_value_types_in(env, args1, args2)
    (
      FunctionType(tps1, cps1, vps1, bps1, ret1, effs1),
      FunctionType(tps2, cps2, vps2, bps2, ret2, effs2),
    ) => {
      guard tps1.length() == tps2.length() && cps1.length() == cps2.length() else {
        return false
      }
      let env = env.bind(tps1, tps2, cps1, cps2)
      same_value_types_in(env, vps1, vps2) &&
      same_block_types_in(env, bps1, bps2) &&
      same_value_type_in(env, ret1, ret2) &&
      same_effect_sets_in(env, effs1, effs2)
    }
    _ => false
  }
}

///|
fn same_value_type_in(env : Renaming, a : ValueType, b : ValueType) -> Bool {
  match (a, b) {
    (ValueTypeApp(c1, args1), ValueTypeApp(c2, args2)) =>
      c1.uid() == c2.uid() && same_value_types_in(env, args1, args2)
    (BoxedType(t1, c1), BoxedType(t2, c2)) =>
      same_block_type_in(env, t1, t2) && same_captures_in(env, c1, c2)
    (ValueTypeRef(s1), ValueTypeRef(s2)) => rename(env.types, s1) == s2.uid()
    _ => false
  }
}

///|
fn same_value_types_in(
  env : Renaming,
  xs : ArrayView[ValueType],
  ys : ArrayView[ValueType],
) -> Bool {
  guard xs.length() == ys.length() else { return false }
  for i in 0..<xs.length() {
    guard same_value_type_in(env, xs[i], ys[i]) else { return false }
  }
  true
}

///|
fn same_block_types_in(
  env : Renaming,
  xs : ArrayView[BlockType],
  ys : ArrayView[BlockType],
) -> Bool {
  guard xs.length() == ys.length() else { return false }
  for i in 0..<xs.length() {
    guard same_block_type_in(env, xs[i], ys[i]) else { return false }
  }
  true
}

///|
/// Capture sets are unordered; their captures are compared through the
/// renaming, so a capture parameter bound by a function type on one side equals
/// the corresponding one on the other.
fn same_captures_in(env : Renaming, a : Captures, b : Captures) -> Bool {
  match (a, b) {
    (CaptureSetOf(xs), CaptureSetOf(ys)) =>
      xs.length() == ys.length() &&
      xs.all(x => ys.any(y => rename(env.captures, x) == y.uid())) &&
      ys.all(y => xs.any(x => rename(env.captures, x) == y.uid()))
    (CaptVar(x), CaptVar(y)) => rename(env.captures, x) == y.uid()
    _ => false
  }
}

///|
fn same_effect_sets_in(env : Renaming, a : Effects, b : Effects) -> Bool {
  let xs = a.to_list()
  let ys = b.to_list()
  xs.length() == ys.length() &&
  xs.all(x => ys.any(y => same_block_type_in(env, x, y)))
}

///|
/// The canonical ordering of effects. This must be stable and total on
/// concrete (unification-variable free) types, otherwise capability passing
/// gets out of sync — see upstream issue #108.
pub fn canonical_order(effs : ArrayView[BlockType]) -> Array[BlockType] {
  let sorted = effs.to_owned()
  sorted.sort_by((a, b) => canonical_compare(a, b))
  sorted
}

///|
fn canonical_compare(a : BlockType, b : BlockType) -> Int32 {
  match (a, b) {
    (InterfaceType(c1, args1), InterfaceType(c2, args2)) =>
      if c1.uid() != c2.uid() {
        c1.uid() - c2.uid()
      } else {
        canonical_compare_value_lists(args1, args2)
      }
    (InterfaceType(_, _), _) => -1
    (_, InterfaceType(_, _)) => 1
    // Function types only occur as the arguments of an effect, where they have
    // to be ordered by their structure: comparing the binders by identity would
    // make two occurrences of the same type #727-style unequal. The effect set
    // is compared in canonical order, so that `{ A, B }` and `{ B, A }` are the
    // same type here as they are for `same_type` — capability passing depends on
    // this order, and it must not depend on how the effects were written.
    (
      FunctionType(tps1, cps1, vps1, bps1, ret1, effs1),
      FunctionType(tps2, cps2, vps2, bps2, ret2, effs2),
    ) => {
      let c = tps1.length() - tps2.length()
      if c != 0 {
        c
      } else {
        let c = cps1.length() - cps2.length()
        if c != 0 {
          c
        } else {
          let c = canonical_compare_value_lists(vps1, vps2)
          if c != 0 {
            c
          } else {
            let c = canonical_compare_lists(bps1, bps2)
            if c != 0 {
              c
            } else {
              let c = canonical_compare_value(ret1, ret2)
              if c != 0 {
                c
              } else {
                canonical_compare_lists(
                  canonical_order(effs1.to_list()),
                  canonical_order(effs2.to_list()),
                )
              }
            }
          }
        }
      }
    }
  }
}

///|
fn canonical_compare_lists(
  a : ArrayView[BlockType],
  b : ArrayView[BlockType],
) -> Int32 {
  let n = a.length().min(b.length())
  for i in 0..<n {
    let c = canonical_compare(a[i], b[i])
    guard c == 0 else { return c }
  }
  a.length() - b.length()
}

///|
fn canonical_compare_value_lists(
  a : ArrayView[ValueType],
  b : ArrayView[ValueType],
) -> Int32 {
  let n = a.length().min(b.length())
  for i in 0..<n {
    let c = canonical_compare_value(a[i], b[i])
    guard c == 0 else { return c }
  }
  a.length() - b.length()
}

///|
fn canonical_compare_value(a : ValueType, b : ValueType) -> Int32 {
  match (a, b) {
    (ValueTypeRef(s1), ValueTypeRef(s2)) => s1.uid() - s2.uid()
    (ValueTypeRef(_), _) => -1
    (_, ValueTypeRef(_)) => 1
    (ValueTypeApp(c1, args1), ValueTypeApp(c2, args2)) =>
      if c1.uid() != c2.uid() {
        c1.uid() - c2.uid()
      } else {
        canonical_compare_value_lists(args1, args2)
      }
    (ValueTypeApp(_, _), _) => -1
    (_, ValueTypeApp(_, _)) => 1
    (BoxedType(t1, _), BoxedType(t2, _)) => canonical_compare(t1, t2)
  }
}

// ---------------------------------------------------------------------------
// Structural equality and printing
//
// These are `Eq` / `Show` instead of ad-hoc helpers so that `==` and
// `"\{t}"` work at every call site. `value_type_equal` and
// `interface_type_equal` above are a *different*, coarser relation: they
// ignore capture sets and are not reflexive on function types, so they cannot
// be `Eq` without breaking its laws.
// ---------------------------------------------------------------------------

///|
/// Effect sets are unordered and keep duplicates, so equality is set equality
/// of their interfaces — up to binder renaming, like every other comparison of
/// effects (see `same_type`).
pub impl Eq for Effects with fn equal(self, other) {
  let xs = self.distinct().effects
  let ys = other.distinct().effects
  xs.length() == ys.length() && xs.all(x => ys.any(y => same_type(x, y)))
}

///|
/// The surface rendering of a type, mirroring upstream's `TypePrinter.toDoc`.
///
/// Type constructors print their *local* name: a `QualifiedName` only matters
/// where a bare `Name` is interpolated (e.g. "Possible overload:
/// effekt::infixPlus …"), not inside a type.
fn show_type_application(name : Name, args : ArrayView[ValueType]) -> String {
  if args.is_empty() {
    name.name
  } else {
    let rendered = args.map(a => "\{a}")
    "\{name.name}[\{rendered.join(", ")}]"
  }
}

///|
/// Effekt surface syntax, on one line: this is what diagnostics print. It is not
/// what `--show-core` prints — that is `@core.pretty`, which lays out a whole
/// module through `Doc` at a fixed width.
pub impl Show for ValueType with fn output(self, logger) {
  match self {
    ValueTypeRef(s) => logger.write_string(s.name().name)
    ValueTypeApp(c, args) =>
      logger.write_string(show_type_application(c.name(), args))
    BoxedType(b, c) => logger.write_string("\{b} at \{c}")
  }
}

///|
pub impl Show for BlockType with fn output(self, logger) {
  match self {
    InterfaceType(c, args) =>
      logger.write_string(show_type_application(c.name(), args))
    FunctionType(tparams, _, vps, bps, ret, effs) => {
      // Upstream's `TypePrinter.toDoc(FunctionType)`: a single value parameter
      // prints without parentheses unless the function binds type parameters, a
      // boxed parameter is always parenthesized, and the effect set is only
      // shown when it is not empty.
      let params = if vps.is_empty() && bps.is_empty() {
        "()"
      } else if bps.is_empty() && vps.length() == 1 && vps[0] is BoxedType(_, _) {
        "(\{vps[0]})"
      } else if bps.is_empty() && vps.length() == 1 {
        if tparams.is_empty() {
          "\{vps[0]}"
        } else {
          "(\{vps[0]})"
        }
      } else {
        let value_params = if vps.is_empty() {
          ""
        } else {
          "(\{vps.map(v => "\{v}").join(", ")})"
        }
        let block_params = bps.map(b => "{\{b}}").join("")
        "\{value_params}\{block_params}"
      }
      let result = match ret {
        BoxedType(_, _) => "(\{ret})"
        _ => "\{ret}"
      }
      let type_params = if tparams.is_empty() {
        ""
      } else {
        "[\{tparams.map(t => t.name().name).join(", ")}]"
      }
      let effect = if effs.is_empty() { "" } else { " / \{effs}" }
      logger.write_string("\{type_params}\{params} => \{result}\{effect}")
    }
  }
}

///|
pub impl Show for Effects with fn output(self, logger) {
  // Upstream: `braces(space <> hsep(effects, comma) <> space)`, i.e. `{ io }`.
  // An empty set has nothing to separate, so it prints `{}` (not `{  }`).
  let names = self.distinct().effects.map(e => "\{e}")
  if names.is_empty() {
    logger.write_string("{}")
  } else {
    logger.write_string("{ \{names.join(", ")} }")
  }
}
