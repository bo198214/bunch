/-
Checks that no compiled proof of a project uses `sorry` or an axiom of its own.

Run in the directory of a Lake project, after `lake build`:

    lake env lean --run ../../.github/lean/Audit.lean Module₁ Module₂ …

For every constant (theorem, definition, …) of the given modules, all axioms on which it
depends are collected, through Mathlib as well. Only the three standard axioms of Lean are allowed.
-/
import Lean

open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure State where
  visited : NameHashSet := {}
  axioms : Array Name := #[]

/-- Collects all axioms on which `c` depends. Every constant is looked at only once. -/
partial def visit (env : Environment) (c : Name) : StateT State IO Unit := do
  if (← get).visited.contains c then return
  modify fun s => { s with visited := s.visited.insert c }
  let some info := env.find? c | throw <| IO.userError s!"unknown constant {c}"
  if info matches .axiomInfo _ then
    modify fun s => { s with axioms := s.axioms.push c }
  info.type.getUsedConstants.forM (visit env)
  if let some v := info.value? (allowOpaque := true) then
    v.getUsedConstants.forM (visit env)
  if let .inductInfo i := info then
    i.ctors.forM (visit env)

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "no modules given"
    return 1
  initSearchPath (← findSysroot)
  let modules := args.toArray.map String.toName
  -- fails if a module was not compiled
  let env ← importModules (modules.map fun m => { module := m }) {}
  let mut state : State := {}
  let mut count := 0
  let mut ok := true
  for m in modules do
    let some idx := env.getModuleIdx? m | throw <| IO.userError s!"module {m} not found"
    for c in env.header.moduleData[idx.toNat]!.constNames do
      count := count + 1
      let old := state.axioms.size
      state := (← (visit env c).run state).2
      -- each forbidden axiom is reported once, with the first constant that uses it
      for a in state.axioms[old:] do
        unless allowed.contains a do
          ok := false
          IO.eprintln s!"::error::{c} in {m} depends on the axiom {a}"
  if count == 0 then
    IO.eprintln "::error::no constants found"
    return 1
  IO.println s!"{modules.size} modules, {count} constants, {state.visited.size} with dependencies, axioms: {state.axioms.toList}"
  return if ok then 0 else 1
