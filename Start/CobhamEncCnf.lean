/-
**A Cobham encoder for CNF codes (`encCnf`) from a field list of clause codes.**

Uses the field-list iteration step `fieldStepT` of `Start/CobhamFieldIter.lean` (accumulator
appended with the first field content) inside `Cob.iterT` with the single context argument `w`,
counter `1^{|w|}`, and bound `4|w|+4`:

* `encCnfBoundT_eval`, `encCnfInitT_eval`, `fieldStepT_extra` — the bound/init/context pieces;
* `encCnfT` and **`encCnfT_eval : encCnfT.eval [encFieldList (F.map encClause)] = encCnf F`** —
  the CNF code `F.flatMap encClause` is computed from the field list of clause codes.
-/

import Start.CobhamFieldIter
import Start.CobhamStateBound
import Start.PolyHierarchy
import Start.CobhamEncClause
namespace Complexity
open Complexity
open Complexity.Sat

-- encCnfT for a field list of clause codes (each field content = encClause C, i.e. the whole clause code).
-- We iterate over the field list prepending? No—appending to acc in order (fieldStepT does acc ++ first content).
-- After n steps acc = c_1 ++ ... ++ c_n = (cs.take n).flatten. After |cs| steps (and beyond via fixed point),
-- acc = encCnf F where cs = F.map encClause.
-- The bound must cover state pairW(remaining) (acc): length ≤ 2|w|+2+|acc|; with |acc| ≤ |w|, ≤ 3|w|+2 ≤ 4|w|+4.

def encCnfBoundT : Cob :=
  Cob.catL [Cob.unary (.proj 0), Cob.unary (.proj 0), Cob.unary (.proj 0), Cob.unary (.proj 0),
    Cob.constT [true, true, true, true]]

theorem encCnfBoundT_eval (w : Word) :
    encCnfBoundT.eval [w] = List.replicate (4 * w.length + 4) true := by
  unfold encCnfBoundT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_unary, Cob.eval_proj,
    List.getD_cons_zero, Cob.eval_constT, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [show 4 * w.length + 4 = w.length + w.length + w.length + w.length + 4 by ring]
  simp only [List.replicate_add, List.append_assoc]
  rfl

-- Init for 1-arg ctx [w]: pairW w []
def encCnfInitT : Cob := .comp pairWT [.proj 0, Cob.constT []]

theorem encCnfInitT_eval (w : Word) : encCnfInitT.eval [w] = pairW w [] := by
  unfold encCnfInitT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, Cob.eval_constT,
    List.getD_cons_zero]
  exact pairWT_eval w []

-- step ignores context: fieldStepT.eval [s, w] = fieldStepT.eval [s] (proj 0 only)
theorem fieldStepT_extra (s w : Word) : fieldStepT.eval [s, w] = fieldStepT.eval [s] := by
  unfold fieldStepT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil]
  congr 2
  · unfold fListRestT
    simp [Cob.eval_comp, Cob.eval_proj, Cob.eval_empty]
  · simp only [Cob.eval_concat]
    rw [show fListAccT.eval [s, w] = fListAccT.eval [s] from by
      unfold fListAccT
      simp [Cob.eval_comp, Cob.eval_proj, Cob.eval_empty]]
    rw [show fListFirstT.eval [s, w] = fListFirstT.eval [s] from by
      unfold fListFirstT
      simp [Cob.eval_comp, Cob.eval_proj, Cob.eval_empty]]

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

-- Iterate fieldStepT: need fieldIterT-like result using fieldIter_aux:
-- (fun s => fieldStepT.eval [s])^[n] (pairW (encFieldList cs) []) = pairW (encFieldList (cs.drop n)) (acc= [] ++ (cs.take n).flatten)
-- Note fieldIter_aux gives acc = out ++ (cs.take n).flatten = (cs.take n).flatten when out=[].
-- Since |encFieldList cs| ≥ |cs|, after |encFieldList cs| steps: state = pairW [] (cs.take |w|).flatten = pairW [] cs.flatten.
-- Then sndTerm gives cs.flatten = encCnf F when cs = F.map encClause.
-- Let's prove the encCnfT via iterT.
def encCnfT : Cob := .comp sndTerm [.comp (Cob.iterT encCnfInitT fieldStepT encCnfBoundT 1)
    [Cob.unary (.proj 0), .proj 0], .empty]

theorem encCnfT_eval (F : Cnf) :
    encCnfT.eval [encFieldList (F.map encClause)] = encCnf F := by
  unfold encCnfT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil]
  set cs := F.map encClause
  have hiter : (Cob.iterT encCnfInitT fieldStepT encCnfBoundT 1).eval
      (List.replicate (encFieldList cs).length true :: [encFieldList cs]) =
      (fun s : Word => fieldStepT.eval [s])^[(encFieldList cs).length] (pairW (encFieldList cs) []) := by
    have h := Cob.eval_iterT (init := encCnfInitT) (step := fieldStepT) (bnd := encCnfBoundT)
      (ctx := [encFieldList cs]) (w := List.replicate (encFieldList cs).length true)
      (by
        intro j hj1 hj2
        rw [encCnfBoundT_eval]
        have hstep : (fun s : Word => fieldStepT.eval (s :: [encFieldList cs])) =
            (fun s : Word => fieldStepT.eval [s]) := by
          funext s; exact fieldStepT_extra s (encFieldList cs)
        rw [hstep, encCnfInitT_eval]
        have hij := fieldIter_aux cs [] j
        rw [hij, List.nil_append]
        rw [length_pairW]
        simp only [List.length_replicate]
        -- need |(cs.take j).flatten| ≤ |w|: use : (cs.take j).flatten is prefix of cs.flatten = |part of w|
        have h1 : ((cs.take j).flatten).length ≤ (cs.flatten).length := by
          have hs : cs.flatten = (cs.take j).flatten ++ (cs.drop j).flatten := by
            have h2 : (cs.take j ++ cs.drop j).flatten = (cs.take j).flatten ++ (cs.drop j).flatten :=
              List.flatten_append (L₁ := cs.take j) (L₂ := cs.drop j)
            rw [List.take_append_drop] at h2
            exact h2
          have := congrArg List.length hs
          simp only [List.length_append] at this
          omega
        have h2 : (cs.flatten).length ≤ (encFieldList cs).length := by
          rw [encFieldList_length]; omega
        have h3 : (encFieldList (cs.drop j)).length ≤ (encFieldList cs).length := by
          have hsplit : encFieldList cs = encFieldList (cs.take j) ++ encFieldList (cs.drop j) := by
            unfold encFieldList
            rw [← List.flatMap_append, List.take_append_drop]
          rw [hsplit, List.length_append]; omega
        have := hj2; simp only [List.length_replicate] at this
        omega)
    rw [show (1 : ℕ) = ([encFieldList cs]).length from rfl]
    rw [h]
    -- h: iterT...eval = iterate with step (s :: ctx) and init.eval ctx; rewrite step and init
    have hstep : (fun s : Word => fieldStepT.eval (s :: [encFieldList cs])) =
        (fun s : Word => fieldStepT.eval [s]) := by
      funext s; exact fieldStepT_extra s (encFieldList cs)
    rw [hstep, encCnfInitT_eval]
    simp only [List.length_replicate]
  -- simplify the goal's evals to expose the iterT term
  simp only [Cob.eval_proj, List.getD_cons_zero, Cob.eval_unary, Cob.eval_empty]
  rw [hiter]
  -- Now evaluate the iterate: |w| ≥ |cs|, split
  -- use fieldIter_aux at n = |cs| after splitting
  have hww : (encFieldList cs).length = 2 * (cs.flatten).length + cs.length := encFieldList_length cs
  have hge : cs.length ≤ (encFieldList cs).length := by omega
  have hsplit : ∀ m d : ℕ, ∀ x : Word, (fun s : Word => fieldStepT.eval [s])^[m + d] x =
      (fun s : Word => fieldStepT.eval [s])^[d] ((fun s : Word => fieldStepT.eval [s])^[m] x) := by
    intro m d; induction d with
    | zero => intro x; simp
    | succ d ih => intro x; rw [Nat.add_succ, Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  have hms : (encFieldList cs).length = cs.length + ((encFieldList cs).length - cs.length) := by omega
  rw [hms, hsplit cs.length ((encFieldList cs).length - cs.length) (pairW (encFieldList cs) [])]
  have hcs : (fun s : Word => fieldStepT.eval [s])^[cs.length] (pairW (encFieldList cs) []) =
      pairW [] (cs.flatten) := by
    have := fieldIter_aux cs [] cs.length
    rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega)] at this
    simpa [encFieldList] using this
  rw [hcs]
  have hfix : (fun s : Word => fieldStepT.eval [s])^[(encFieldList cs).length - cs.length] (pairW [] cs.flatten) =
      pairW [] cs.flatten := by
    induction (encFieldList cs).length - cs.length with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      exact fieldStepT_nil _
  rw [hfix]
  simp [eval_sndTerm, sndOf_pairW, cs, encCnf, List.flatMap_def]

end Complexity
