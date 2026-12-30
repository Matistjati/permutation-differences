import ModularGame
import Lean.Util.CollectAxioms

/-!
Run from the root of this Lean project after building it.
Check the complete import closure of ModularGame against the three
standard axioms. The index puts declaration names in inline code,
with one exception for the LaTeX labels of numbered results.
-/
open Lean

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut index := ({} : NameSet)
  let mut names := ({} : NameSet)
  for mod in env.header.modules, data in env.header.moduleData do
    if (`ModularGame).isPrefixOf mod.module then
      modules := modules + 1
      for n in data.constNames do
        declarations := declarations + 1
        names := names.insert n
        for ax in ← collectAxioms n do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            logError m!"{n} depends on {ax}"
  let contents ← IO.FS.readFile "COVERAGE.md"
  let parts := contents.splitOn "`"
  unless parts.length % 2 = 1 do
    throwError "Unpaired delimiter in COVERAGE.md"
  for i in [:parts.length], text in parts do
    if i % 2 = 1 && !text.contains ':' then
      let n := `ModularGame ++ text.toName
      unless names.contains n do
        logError m!"COVERAGE.md refers to unknown declaration {n}"
      index := index.insert n
  if index.isEmpty then
    throwError "Empty proof index"
  logInfo m!"Checked {modules} modules, {declarations} declarations and {index.toArray.size} distinct index entries."
