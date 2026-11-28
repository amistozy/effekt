// Names of symbols: either local or qualified by a module/namespace path.
//
// Mirrors `effekt/symbols/Name.scala`.

///|
#derive(Eq)
pub(all) struct Name {
  path : Array[String]
  name : String
}

///|
pub fn Name::local(name : String) -> Name {
  { path: [], name, }
}

///|
pub fn Name::qualified(prefix : Array[String], name : String) -> Name {
  { path: prefix, name, }
}

///|
pub fn Name::anon() -> Name {
  { path: [], name: "__anon", }
}

///|
/// The name with its last component renamed: the qualification is kept, so a
/// renamed symbol stays in its namespace.
pub fn Name::rename(self : Name, f : (String) -> String) -> Name {
  { path: self.path, name: f(self.name), }
}

///|
/// The name as it is written in source: `path::name`, or just `name` when it is
/// local.
pub fn Name::qualified_name(self : Name) -> String {
  if self.path.is_empty() {
    self.name
  } else {
    "\{self.path.join("::")}::\{self.name}"
  }
}

///|
pub impl Show for Name with fn output(self, logger) {
  if self.path.is_empty() {
    logger.write_string(self.name)
  } else {
    for segment in self.path {
      logger.write_string(segment)
      logger.write_string("::")
    }
    logger.write_string(self.name)
  }
}

///|
/// The name of a generated JavaScript identifier.
pub(all) struct JSName {
  name : String
}

///|
pub fn JSName::JSName(name : String) -> JSName {
  { name, }
}
