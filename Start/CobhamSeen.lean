/-
**Appending clause codes to a "seen" field list (`seenStepT`).**

The resolution checker accumulates the clause codes of accepted proof lines as a field list
`encFieldList seen`.  `encFieldT` builds `encField c = 1^{|c|} 0 c` from a word, and `seenStepT`
moves the first field content of `remaining` into the accumulator:

* `encFieldT_eval : encFieldT.eval [c] = encField c`;
* **`seenStepT_eval : seenStepT.eval [pairW (encFieldList (c :: cs)) acc] = pairW (encFieldList cs)
  (acc ++ encField c)`**.
-/

import Start.CobhamFieldMem
namespace Complexity
open Complexity
open Complexity.Sat

-- Appending a field: appT code  (code is a clause code) = encField code
-- A step to accumulate seen clause codes: state = pairW remaining acc (acc = encFieldList seen)
-- stepSeenT: acc' = acc ++ encField (firstFieldT remaining).
-- Define encFieldT : Cob := comp (?) -- Cob terms can't call Lean functions like encField directly, but we can build:
--   encField c = 1^{|c|} 0 c = replicate |c| true ++ [false] ++ c = unary(c) ++ [false] ++ c
def encFieldT : Cob := Cob.catL [Cob.unary (.proj 0), Cob.constT [false], .proj 0]

theorem encFieldT_eval (c : Word) : encFieldT.eval [c] = encField c := by
  unfold encFieldT encField
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_unary,
    Cob.eval_proj, Cob.eval_constT, List.getD_cons_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  simp

-- append-field step on state pairW remaining acc with context arg? step needs c = firstFieldT remaining:
def seenStepT : Cob := .comp pairWT [
  .comp restFieldT [.comp fstTerm [.proj 0, .empty]],
  .comp Cob.concat [.comp sndTerm [.proj 0, .empty],
    .comp encFieldT [.comp firstFieldT [.comp fstTerm [.proj 0, .empty]]]]]

theorem seenStepT_eval (c : Word) (cs : List Word) (acc : Word) :
    seenStepT.eval [pairW (encFieldList (c :: cs)) acc] = pairW (encFieldList cs) (acc ++ encField c) := by
  unfold seenStepT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil]
  rw [pairWT_eval]
  congr 1
  · -- restFieldT (fstOf state) = encFieldList cs
    have hf : fstTerm.eval [(Cob.proj 0).eval [pairW (encFieldList (c::cs)) acc], Cob.empty.eval [pairW (encFieldList (c::cs)) acc]] = encFieldList (c :: cs) := by
      simp only [Cob.eval_proj, List.getD_cons_zero, Cob.eval_empty]
      rw [eval_fstTerm, fstOf_pairW]
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, hf]
    exact restFieldT_fieldList c cs
  · -- concat acc (encFieldT (firstFieldT (fstOf state))) = acc ++ encField c
    simp only [Cob.eval_comp, List.map_cons, List.map_nil]
    rw [Cob.eval_concat]
    have hacc : sndTerm.eval [(Cob.proj 0).eval [pairW (encFieldList (c::cs)) acc], Cob.empty.eval [pairW (encFieldList (c::cs)) acc]] = acc := by
      simp only [Cob.eval_proj, List.getD_cons_zero, Cob.eval_empty]
      rw [eval_sndTerm, sndOf_pairW]
    have h1 : fstTerm.eval [(Cob.proj 0).eval [pairW (encFieldList (c::cs)) acc], Cob.empty.eval [pairW (encFieldList (c::cs)) acc]] = encFieldList (c :: cs) := by
      simp only [Cob.eval_proj, List.getD_cons_zero, Cob.eval_empty]
      rw [eval_fstTerm, fstOf_pairW]
    have hfirst : firstFieldT.eval [encFieldList (c :: cs)] = c := firstFieldT_fieldList c cs
    simp only [hacc, h1, hfirst, encFieldT_eval]


end Complexity
