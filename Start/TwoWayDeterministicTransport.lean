import Start.TwoWayDeterministicCore
import Start.TwoWayMain

/-
Absorbed from github.com/openai/math (commit 25d68c071, Apache-2.0),
file `lean/OAI/Combinatorics/TwoWayAutomata/DeterministicTransport.lean`, family 129,
paper "An exponential state lower bound for two-way nondeterministic complementation".
Adapted to this library's Lean v4.34.0 / Mathlib `v4.34.0` pin (upstream: Lean v4.34.1, Mathlib
d13f23b7): the `OAI` namespace was dropped, imports were renamed to `Start.TwoWay*`, and
proofs were repaired only where the pin required it.  See `NOTICE` at the repository root.
-/

namespace TwoWayComplementation

theorem TwoNFA.Deterministic.reindex {Sigma Q Q' : Type*} {A : TwoNFA Sigma Q}
    (hA : A.Deterministic) (e : Q ≃ Q') : (A.reindex e).Deterministic := by
  intro q symbol a ha b hb
  have h := hA (e.symm q) symbol ha hb
  apply Prod.ext
  · exact e.symm.injective (congrArg (fun t : Q × Fin 3 => t.1) h)
  · exact congrArg (fun t : Q × Fin 3 => t.2) h

theorem TwoNFA.Deterministic.pullAlphabet {Sigma Gamma Q : Type*} {A : TwoNFA Gamma Q}
    (hA : A.Deterministic) (f : Sigma → Gamma) : (A.pullAlphabet f).Deterministic := by
  intro q symbol
  exact hA q (Sum.map id f symbol)

end TwoWayComplementation

