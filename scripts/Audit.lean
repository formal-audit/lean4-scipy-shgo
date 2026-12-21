module

public meta import Lean.Elab.Command
import all Shgo
import all Shgo.Area
import all Shgo.Basic
import all Shgo.Blocks
import all Shgo.Candidates
import all Shgo.Certificates
import all Shgo.Defs
import all Shgo.Growth
import all Shgo.Independent
import all Shgo.Mesh
import all Shgo.Persistence
import all Shgo.Star
import all Palomar.Solution

/-! Check the transitive axioms of every library and Solution declaration. -/

open Lean Elab Command

namespace Audit

meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit" : command => do
  let env ← getEnv
  let mut checked := false
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Shgo).isPrefixOf mod || mod == `Palomar.Solution then
      for decl in data.constNames do
        let axioms ← liftCoreM <| collectAxioms decl
        if axioms.any (!permitted.contains ·) then
          throwError m!"Unexpected axiom dependencies for {decl}: {axioms}"
        if (`ShgoChallenge).isPrefixOf decl && (env.find? decl).any (·.isTheorem) then
          checked := true
          logInfo m!"{decl} uses {axioms}"
  unless checked do throwError "Missing Solution theorems"

end Audit

#audit
