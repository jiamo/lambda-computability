import Start.TwoWayModel

/-
Absorbed from github.com/openai/math (commit 25d68c071, Apache-2.0),
file `lean/OAI/Combinatorics/TwoWayAutomata/DeterministicCore.lean`, family 129,
paper "An exponential state lower bound for two-way nondeterministic complementation".
Adapted to this library's Lean v4.34.0 / Mathlib `v4.34.0` pin (upstream: Lean v4.34.1, Mathlib
d13f23b7): the `OAI` namespace was dropped, imports were renamed to `Start.TwoWay*`, and
proofs were repaired only where the pin required it.  See `NOTICE` at the repository root.
-/

namespace TwoWayComplementation

/-- At most one next-state/move pair at every state and scanned symbol. -/
def TwoNFA.Deterministic {Sigma Q : Type*} (A : TwoNFA Sigma Q) : Prop :=
  ∀ q symbol, (A.transition q symbol).Subsingleton

end TwoWayComplementation

