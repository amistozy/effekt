// The entry point of a module.
//
// Upstream `ModuleDB.findMain` / `ensureMainExists`: the functions called `main`
// in a module, wherever they are declared. Both the type checker (which rejects
// a module with several) and the backend (which needs the one) ask for them, so
// the walk lives here once, with the order the diagnostic shows them in.

///|
/// The name of the entry point (upstream `findMain` hardcodes `"main"`).
pub fn main_name() -> String {
  "main"
}

///|
/// The `main` functions declared at the top level of `defs` or of one of its
/// namespaces, in the order upstream finds them: the module's own definitions
/// first, then the ones inside namespaces (that order shows up in the "Multiple
/// main functions defined" message).
pub fn Context::find_mains(self : Context, defs : ArrayView[Def]) -> Array[Sym] {
  let out : Array[Sym] = []
  find_mains_into(self, defs, out)
  out
}

///|
fn find_mains_into(
  ctx : Context,
  defs : ArrayView[Def],
  out : Array[Sym],
) -> Unit {
  for d in defs {
    if d.kind is DefKind::FunDef(id, _, _, _, _, _, _) &&
      id.name == main_name() &&
      ctx.symbol_of(id.uid) is Some(sym) {
      out.push(sym)
    }
  }
  for d in defs {
    if d.kind is DefKind::NamespaceDef(_, inner) {
      find_mains_into(ctx, inner, out)
    }
  }
}
