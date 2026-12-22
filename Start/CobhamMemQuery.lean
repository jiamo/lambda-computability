/-
**A Cobham membership query over a field list (`memQueryT`).**

`memQueryT.eval [u, encFieldList Fcs] = bw (fieldMem u Fcs)` decides whether the word `u` is
one of the field contents of the list `Fcs` — the "is this proof line a formula clause" test
of the resolution checker.

* `memInitT_eval`, `memBoundT_eval`, `memStepT_ctx` — the `iterT` pieces;
* **`memQueryT_eval (hu : u ≠ []) : memQueryT.eval [u, encFieldList Fcs] = bw (fieldMem u Fcs)`**
  (iterating `fieldMemStepT` `|encFieldList Fcs|` times, split at `|Fcs|` steps with
  `fieldMemStep_iter`, fixed point `fieldMemStepT_nil`).
-/

import Start.CobhamSeen
import Start.CobhamEncClause
import Start.CobhamResolvent
import Start.CobhamFieldMem
import Start.CobhamStateBound
import Start.PolyHierarchy
namespace Complexity
open Complexity
open Complexity.Sat

def memInitT : Cob := .comp pairWT [.proj 1, Cob.constT []]
def memStepT : Cob := .comp fieldMemStepT [.proj 0, .proj 1]
def memBoundT : Cob := Cob.catL [Cob.unary (.proj 1), Cob.unary (.proj 1), Cob.unary (.proj 1),
    Cob.unary (.proj 1), Cob.constT [true, true, true, true]]
def memQueryT : Cob := .comp sndTerm [
  .comp (Cob.iterT memInitT memStepT memBoundT 2)
    [Cob.unary (.proj 1), .proj 0, .proj 1],
  .empty]

theorem memInitT_eval (u fw : Word) : memInitT.eval [u, fw] = pairW fw [] := by
  unfold memInitT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, Cob.eval_constT,
    List.getD_cons_succ, List.getD_cons_zero]
  exact pairWT_eval fw []

theorem memBoundT_eval (u fw : Word) :
    memBoundT.eval [u, fw] = List.replicate (4 * fw.length + 4) true := by
  unfold memBoundT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_unary, Cob.eval_proj,
    List.getD_cons_succ, List.getD_cons_zero, Cob.eval_constT, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  rw [show 4 * fw.length + 4 = fw.length + fw.length + fw.length + fw.length + 4 by ring]
  simp only [List.replicate_add, List.append_assoc]
  rfl

-- step eval in iterT: (s :: [u, fw]) -> fieldMemStepT.eval [s, u]
theorem memStepT_ctx (s u fw : Word) :
    memStepT.eval (s :: [u, fw]) = fieldMemStepT.eval [s, u] := by
  unfold memStepT
  simp [Cob.eval_comp, Cob.eval_proj]

theorem memQueryT_eval (u : Word) (Fcs : List Word) (hu : u ≠ []) :
    memQueryT.eval [u, encFieldList Fcs] = bw (fieldMem u Fcs) := by
  unfold memQueryT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil]
  -- goal: sndTerm.eval [iterT.eval [...], empty.eval] = bw (fieldMem u Fcs)
  -- First evaluate iterT using eval_iterT
  have hiter : (Cob.iterT memInitT memStepT memBoundT 2).eval
      (List.replicate (encFieldList Fcs).length true :: [u, encFieldList Fcs]) =
      (fun s : Word => fieldMemStepT.eval [s, u])^[(encFieldList Fcs).length] (pairW (encFieldList Fcs) []) := by
    have h := Cob.eval_iterT (init := memInitT) (step := memStepT) (bnd := memBoundT)
      (ctx := [u, encFieldList Fcs]) (w := List.replicate (encFieldList Fcs).length true)
      (by
        intro j hj1 hj2
        rw [memBoundT_eval]
        have hstep : (fun s : Word => memStepT.eval (s :: [u, encFieldList Fcs])) =
            (fun s : Word => fieldMemStepT.eval [s, u]) := by
          funext s; exact memStepT_ctx s u (encFieldList Fcs)
        rw [hstep, memInitT_eval]
        -- iterate j = state pairW (encFieldList (Fcs.drop j)) (bw (false || fieldMem u (Fcs.take j)))
        have hij := fieldMemStep_iter Fcs u hu j false
        -- init is pairW (encFieldList Fcs) [] = pairW ... (bw false)
        rw [show ([] : Word) = bw false from rfl, hij]
        rw [length_pairW]
        simp only [List.length_replicate, bw]
        -- bw false = [] so |acc| = 0; the state length = 2|rem|+2+0 or +1
        -- case split on fieldMem u (Fcs.take j)
        by_cases hm : fieldMem u (Fcs.take j) = true
        · rw [ite_eq_left (by simp [hm])]
          have h1 : (encFieldList (Fcs.drop j)).length ≤ (encFieldList Fcs).length := by
            have hsplit : encFieldList Fcs = encFieldList (Fcs.take j) ++ encFieldList (Fcs.drop j) := by
              unfold encFieldList
              rw [← List.flatMap_append, List.take_append_drop]
            rw [hsplit, List.length_append]; omega
          have := hj2; simp only [List.length_replicate] at this
          simp only [List.length_cons, List.length_nil]
          omega
        · rw [ite_eq_right (by simp [hm])]
          have h1 : (encFieldList (Fcs.drop j)).length ≤ (encFieldList Fcs).length := by
            have hsplit : encFieldList Fcs = encFieldList (Fcs.take j) ++ encFieldList (Fcs.drop j) := by
              unfold encFieldList
              rw [← List.flatMap_append, List.take_append_drop]
            rw [hsplit, List.length_append]; omega
          have := hj2; simp only [List.length_replicate] at this
          simp only [List.length_nil]
          omega)
    rw [show (2 : ℕ) = ([u, encFieldList Fcs]).length from rfl]
    rw [h]
    have hstep : (fun s : Word => memStepT.eval (s :: [u, encFieldList Fcs])) =
        (fun s : Word => fieldMemStepT.eval [s, u]) := by
      funext s; exact memStepT_ctx s u (encFieldList Fcs)
    rw [hstep, memInitT_eval]
    simp only [List.length_replicate]
  -- now the goal: sndTerm.eval [iterT.eval [replicate |w| true, u, w], empty.eval [u, w]] = bw (fieldMem u Fcs)
  -- simplify the goal's eval terms to expose the iterT call exactly
  simp only [Cob.eval_proj, List.getD_cons_zero, List.getD_cons_succ, Cob.eval_unary,
    Cob.eval_empty]
  rw [hiter]
  -- iterate |w| = 2|flat|+|Fcs| times from pairW w []; split at |Fcs| steps
  set w := encFieldList Fcs
  have hww : w.length = 2 * (Fcs.flatten).length + Fcs.length := encFieldList_length Fcs
  have hge : Fcs.length ≤ w.length := by omega
  have hsplit : ∀ m d : ℕ, ∀ x : Word, (fun s : Word => fieldMemStepT.eval [s, u])^[m + d] x =
      (fun s : Word => fieldMemStepT.eval [s, u])^[d] ((fun s : Word => fieldMemStepT.eval [s, u])^[m] x) := by
    intro m d; induction d with
    | zero => intro x; simp
    | succ d ih => intro x; rw [Nat.add_succ, Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  have hms : w.length = Fcs.length + (w.length - Fcs.length) := by omega
  rw [hms, hsplit Fcs.length (w.length - Fcs.length) (pairW w [])]
  rw [show pairW w [] = pairW w (bw false) from rfl]
  rw [show pairW w (bw false) = pairW (encFieldList Fcs) [] from by simp [w, bw]]
  have hcs : (fun s : Word => fieldMemStepT.eval [s, u])^[Fcs.length] (pairW (encFieldList Fcs) ([] : Word)) =
      pairW [] (bw (fieldMem u Fcs)) := by
    show (fun s : Word => fieldMemStepT.eval [s, u])^[Fcs.length] (pairW (encFieldList Fcs) (bw false)) = _
    have := fieldMemStep_iter Fcs u hu Fcs.length false
    rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega)] at this
    simpa [encFieldList] using this
  rw [hcs]
  have hfix : (fun s : Word => fieldMemStepT.eval [s, u])^[w.length - Fcs.length] (pairW [] (bw (fieldMem u Fcs))) =
      pairW [] (bw (fieldMem u Fcs)) := by
    induction w.length - Fcs.length with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      exact fieldMemStepT_nil (fieldMem u Fcs) u hu
  rw [hfix]
  simp [eval_sndTerm, sndOf_pairW]

end Complexity
