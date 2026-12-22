module

public meta import Lean.Elab.Command
public meta import Lean.CoreM

/-!
# Compatibility names for shared structures

An `abbrev` keeps the old name of a structure but does not create names for
its constructor, projections or recursors. Give those declarations the same
chapter names as before, retaining the book's notation in their types.
Every alias is kernel checked against the corresponding core declaration.
-/

open Lean in
public meta def LeanOCO.bookAliases (src dst : Name) (fields : List Name)
    (aliases : List (Name × Name) := []) : Elab.Command.CommandElabM Unit :=
  Elab.Command.liftCoreM do
    for field in fields do
      let info ← getConstInfo (src ++ field)
      let name := dst ++ field
      let value := mkConst info.name (info.levelParams.map Level.param)
      let type := info.type.replace fun e => do
        let .const n ls := e | none
        for (a, b) in (src, dst) :: aliases do
          if a.isPrefixOf n then return mkConst (n.replacePrefix a b) ls
        none
      let sig : ConstantVal := { name, levelParams := info.levelParams, type }
      if info.isTheorem then
        addDecl <| .thmDecl { sig with value }
      else
        addDecl <| .defnDecl { sig with value, hints := .abbrev, safety := .safe }
