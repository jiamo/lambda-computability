/-
**The Cobham pivot-filter step on `pairW`-encoded states.**

State `pairW remaining output`; arguments `[state, dropCode]`.  The step splits the first
reversed literal (`litCodeT`), its remainder (`litRestT`), tests whether the literal code equals
the drop code (`fKeepT := notT (eqW fLitT (.proj 1))`), appends the literal code to the output if
kept (`fOutNewT`), and rebuilds `pairW rest out'` (`pairWT`).

* `fRemT_eval`, `fLitT_eval`, `fRestT_eval`, `fKeepT_eval`, `fOutNewT_eval`, and
  **`filterStepT_eval : filterStepT.eval [pairW (rev(encLit (s,k)) ++ rest) out, drop] = pairW rest
  (if rev(encLit (s,k)) ≠ drop then out ++ rev(encLit (s,k)) else out)`**.
-/

import Start.CobhamDup
namespace Complexity
open Complexity
open Complexity.Sat

def fRemT : Cob := .comp fstTerm [.proj 0, .empty]
def fOutT : Cob := .comp sndTerm [.proj 0, .empty]
def fLitT : Cob := .comp litCodeT [fRemT]
def fRestT : Cob := .comp litRestT [fRemT]
def fKeepT : Cob := Cob.notT (Cob.eqW fLitT (.proj 1))
def fOutNewT : Cob := Cob.iteT fKeepT (.comp Cob.concat [fOutT, fLitT]) fOutT
def filterStepT : Cob := .comp pairWT [fRestT, fOutNewT]

theorem fRemT_eval (s : Bool) (k : ℕ) (rest out drop : Word) :
    fRemT.eval [pairW ((encLit (s,k)).reverse ++ rest) out, drop] = (encLit (s,k)).reverse ++ rest := by
  unfold fRemT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
    Cob.eval_empty]
  rw [eval_fstTerm, fstOf_pairW]

theorem fLitT_eval (s : Bool) (k : ℕ) (rest out drop : Word) :
    fLitT.eval [pairW ((encLit (s,k)).reverse ++ rest) out, drop] = (encLit (s,k)).reverse := by
  unfold fLitT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, fRemT_eval]
  exact litCodeT_eval s k rest

theorem fRestT_eval (s : Bool) (k : ℕ) (rest out drop : Word) :
    fRestT.eval [pairW ((encLit (s,k)).reverse ++ rest) out, drop] = rest := by
  unfold fRestT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, fRemT_eval]
  exact litRestT_eval s k rest

theorem fKeepT_eval (s : Bool) (k : ℕ) (rest out drop : Word) :
    fKeepT.eval [pairW ((encLit (s,k)).reverse ++ rest) out, drop] =
      bw (decide ((encLit (s,k)).reverse ≠ drop)) := by
  unfold fKeepT
  have hq : (Cob.eqW fLitT (.proj 1)).eval [pairW ((encLit (s,k)).reverse ++ rest) out, drop] =
      bw (decide ((encLit (s,k)).reverse = drop)) := by
    rw [Cob.eval_eqW]
    simp [fLitT_eval, Cob.eval_proj]
  rw [Cob.eval_notT (s := Cob.eqW fLitT (.proj 1))
    (args := [pairW ((encLit (s,k)).reverse ++ rest) out, drop])
    (p := decide ((encLit (s,k)).reverse = drop)) hq]
  cases h : decide ((encLit (s,k)).reverse = drop) <;> simp [h, bw]

theorem fOutNewT_eval (s : Bool) (k : ℕ) (rest out drop : Word) :
    fOutNewT.eval [pairW ((encLit (s,k)).reverse ++ rest) out, drop] =
      (if (encLit (s,k)).reverse ≠ drop then out ++ (encLit (s,k)).reverse else out) := by
  unfold fOutNewT
  rw [Cob.iteT, Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, Cob.eval_iteC, fKeepT_eval]
  cases hd : decide ((encLit (s,k)).reverse = drop)
  · -- decide = false → rev ≠ drop → keep (bw false? decide(rev≠drop)=true)
    have hne : (encLit (s,k)).reverse ≠ drop := by
      intro h; subst h; simp at hd
    have hb : bw (decide ((encLit (s,k)).reverse ≠ drop)) = bw true := by simp [hne]
    rw [hb]
    simp only [bw_true, reduceCtorEq, ite_false]
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_concat]
    have ho : fOutT.eval [pairW ((encLit (s,k)).reverse ++ rest) out, drop] = out := by
      unfold fOutT
      simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
        Cob.eval_empty]
      rw [eval_sndTerm, sndOf_pairW]
    rw [ho, fLitT_eval]
    simp [hne]
  · have heq : (encLit (s,k)).reverse = drop := by
      by_contra hn
      simp [hn] at hd
    have hb : bw (decide ((encLit (s,k)).reverse ≠ drop)) = bw false := by simp [heq]
    rw [hb]
    simp only [bw_false, ite_true]
    have ho : fOutT.eval [pairW ((encLit (s,k)).reverse ++ rest) out, drop] = out := by
      unfold fOutT
      simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
        Cob.eval_empty]
      rw [eval_sndTerm, sndOf_pairW]
    rw [ho, heq]
    simp

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

/-- The whole filter step on a well-formed state. -/
theorem filterStepT_eval (s : Bool) (k : ℕ) (rest out drop : Word) :
    filterStepT.eval [pairW ((encLit (s,k)).reverse ++ rest) out, drop] =
      pairW rest (if (encLit (s,k)).reverse ≠ drop then out ++ (encLit (s,k)).reverse else out) := by
  unfold filterStepT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, fRestT_eval, fOutNewT_eval]
  exact pairWT_eval rest _

theorem parseSignTrue_nil : parseSignTrue.eval [[]] = bw true := by
  unfold parseSignTrue parseV2
  have h : (Cob.headTrue.comp [Cob.tail.comp [Cob.dropOnes.comp [Cob.proj 0]]]).eval [[]] = bw false := by
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, Cob.eval_dropOnes,
      Cob.eval_tail, Cob.eval_headTrue]
    simp [drop1]
  rw [Cob.eval_notT (s := Cob.headTrue.comp [Cob.tail.comp [Cob.dropOnes.comp [Cob.proj 0]]])
    (args := [[]]) (p := false) h]
  simp [bw]

theorem cmdLenT_nil : cmdLenT.eval [[]] = [true,true,true] := by
  unfold cmdLenT
  rw [Cob.iteT, Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, Cob.eval_iteC, parseSignTrue_nil]
  simp

theorem litLenTerm_nil : litLenTerm.eval [[]] = [true,true,true] := by
  unfold litLenTerm
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, Cob.eval_concat]
  rw [show (Cob.leadOnes.comp [Cob.proj 0]).eval [[]] = [] from by
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, Cob.eval_leadOnes]
    simp [lead1], cmdLenT_nil]
  simp

theorem litCodeT_nil : litCodeT.eval [[]] = [] := by
  unfold litCodeT
  have h := takeLenT_eval litLenTerm (.proj 0) [[]] [true,true,true] []
    litLenTerm_nil (by simp)
  simp [h]

theorem litRestT_nil : litRestT.eval [[]] = [] := by
  unfold litRestT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj,
    Cob.eval_dropN, litLenTerm_nil, List.length_cons, List.length_nil]
  rfl

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

theorem filterStepT_nil (out dc : Word) : filterStepT.eval [pairW [] out, dc] = pairW [] out := by
  unfold filterStepT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil]
  rw [pairWT_eval]
  congr 1
  · -- fRestT = []
    unfold fRestT
    rw [Cob.eval_comp]
    simp only [List.map_cons, List.map_nil]
    have hrem : fRemT.eval [pairW [] out, dc] = [] := by
      unfold fRemT
      simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
        Cob.eval_empty]
      rw [eval_fstTerm, fstOf_pairW]
    rw [hrem]
    exact litRestT_nil
  · -- fOutNewT = out
    unfold fOutNewT fKeepT
    rw [Cob.iteT, Cob.eval_comp]
    simp only [List.map_cons, List.map_nil, Cob.eval_iteC]
    have hrem : fRemT.eval [pairW [] out, dc] = [] := by
      unfold fRemT
      simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
        Cob.eval_empty]
      rw [eval_fstTerm, fstOf_pairW]
    have hlit : fLitT.eval [pairW [] out, dc] = [] := by
      unfold fLitT
      rw [Cob.eval_comp]
      simp only [List.map_cons, List.map_nil, hrem]
      exact litCodeT_nil
    have hq : (Cob.eqW fLitT (.proj 1)).eval [pairW [] out, dc] = bw (decide ([] = dc)) := by
      rw [Cob.eval_eqW]
      simp [hlit, Cob.eval_proj]
    rw [Cob.eval_notT (s := Cob.eqW fLitT (.proj 1)) (args := [pairW [] out, dc])
      (p := decide ([] = dc)) hq]
    cases h : decide ([] = dc)
    · -- keep true (decide [] = dc is false → [] ≠ dc → keep true → out ++ [])
      simp [bw]
      have ho : fOutT.eval [pairW [] out, dc] = out := by
        unfold fOutT
        simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
          Cob.eval_empty]
        rw [eval_sndTerm, sndOf_pairW]
      simp only [ho, hlit, List.append_nil]
    · -- keep false (h : decide ([] = dc) = true) → out
      simp only [Bool.not_true, bw_false, ite_true]
      unfold fOutT
      simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
        Cob.eval_empty]
      rw [eval_sndTerm, sndOf_pairW]


theorem fRemT_eval_extra (s dc extra : Word) :
    fRemT.eval [s, dc, extra] = fRemT.eval [s, dc] := by
  unfold fRemT
  simp [Cob.eval_comp, Cob.eval_proj, eval_fstTerm]

theorem fOutT_eval_extra (s dc extra : Word) :
    fOutT.eval [s, dc, extra] = fOutT.eval [s, dc] := by
  unfold fOutT
  simp [Cob.eval_comp, Cob.eval_proj, eval_sndTerm]

theorem fLitT_eval_extra (s dc extra : Word) :
    fLitT.eval [s, dc, extra] = fLitT.eval [s, dc] := by
  unfold fLitT
  rw [Cob.eval_comp, Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, fRemT_eval_extra]

theorem fRestT_eval_extra (s dc extra : Word) :
    fRestT.eval [s, dc, extra] = fRestT.eval [s, dc] := by
  unfold fRestT
  rw [Cob.eval_comp, Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, fRemT_eval_extra]

theorem fKeepT_eval_extra (s dc extra : Word) :
    fKeepT.eval [s, dc, extra] = fKeepT.eval [s, dc] := by
  unfold fKeepT
  have he1 : (Cob.eqW fLitT (.proj 1)).eval [s, dc, extra] = bw (decide (fLitT.eval [s, dc] = dc)) := by
    rw [Cob.eval_eqW]
    simp only [fLitT_eval_extra, Cob.eval_proj, List.getD_cons_succ, List.getD_cons_zero]
  have he2 : (Cob.eqW fLitT (.proj 1)).eval [s, dc] = bw (decide (fLitT.eval [s, dc] = dc)) := by
    rw [Cob.eval_eqW]
    simp only [Cob.eval_proj, List.getD_cons_zero, List.getD_cons_succ]
  rw [Cob.eval_notT (s := Cob.eqW fLitT (.proj 1)) (args := [s, dc, extra]) (p := decide (fLitT.eval [s, dc] = dc)) he1]
  rw [Cob.eval_notT (s := Cob.eqW fLitT (.proj 1)) (args := [s, dc]) (p := decide (fLitT.eval [s, dc] = dc)) he2]

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

theorem fOutNewT_eval_extra (s dc extra : Word) :
    fOutNewT.eval [s, dc, extra] = fOutNewT.eval [s, dc] := by
  unfold fOutNewT
  simp only [Cob.iteT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_iteC,
    fKeepT_eval_extra]
  -- after simp the goal is either `concat.eval […]=concat.eval […]` (true branch) or `fOutT.eval …=fOutT.eval …` (false branch)
  first
  | exact fOutT_eval_extra s dc extra
  | rw [Cob.eval_concat, Cob.eval_concat, fOutT_eval_extra, fLitT_eval_extra]

theorem filterStepT_eval_extra (s dc extra : Word) :
    filterStepT.eval [s, dc, extra] = filterStepT.eval [s, dc] := by
  unfold filterStepT
  rw [Cob.eval_comp, Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, fRestT_eval_extra, fOutNewT_eval_extra]


end Complexity
