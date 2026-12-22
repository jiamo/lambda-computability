/-
**A canonical-CNF-code test as a Cobham term.**

`isCanonT` decides whether a word is the code `encCnf F` of its own decoding
(`z = encCnf (decode z)`, using `decodeCnfT`).  Canonical prefixes delimit clause boundaries
inside a formula code, which the tree checker uses for the alignment-safe clause membership test.
-/

import Start.ResolutionTreeParse
import Start.CobhamSubstring
import Start.CobhamTimeIter
namespace Complexity
open Complexity
open Complexity.Sat

/-- `isCanonT` decides whether its argument is a canonical CNF code, i.e. equals the code of its
own decoding: `z = encCnf (decode z)`. -/
def isCanonT : Cob := Cob.eqW (.proj 0) (.comp decodeCnfT [.proj 0])

theorem isCanonT_eval (z : Word) :
    isCanonT.eval [z] = bw (decide (z = encCnf (decode z))) := by
  unfold isCanonT
  rw [Cob.eval_eqW]
  simp [decodeCnfT_eval]

end Complexity
