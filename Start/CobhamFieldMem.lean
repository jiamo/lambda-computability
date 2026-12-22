/-
**Field-list membership test (`fieldMem`) and its Cobham step/iteration.**

`fieldMem u cs` decides whether the word `u` occurs as a field content of the list `cs`
(`fieldMem_iff`).  The Cobham step `fieldMemStepT` on the state `pairW remaining (bw flag)` with
arguments `[state, u]` peels the first field content (`firstFieldT`) and ORs the equality test
into the flag:

* `fieldMemStepT_eval : fieldMemStepT.eval [pairW (encFieldList (c :: cs)) (bw b), u] =
  pairW (encFieldList cs) (bw (b || decide (c = u)))`;
* `fieldMemStepT_nil` (`u ≠ []` fixed point on the empty list);
* **`fieldMemStep_iter`** — after n steps the state is `pairW (encFieldList (cs.drop n))
  (bw (b || fieldMem u (cs.take n)))`.
-/

import Start.CobhamFieldIter
namespace Complexity
open Complexity
open Complexity.Sat

def fieldMem (u : Word) : List Word → Bool
  | [] => false
  | c :: cs => (c = u) || fieldMem u cs

def fmFirstT : Cob := .comp firstFieldT [.comp fstTerm [.proj 0, .empty]]
def fmRestT : Cob := .comp restFieldT [.comp fstTerm [.proj 0, .empty]]
def fmFlagT : Cob := .comp sndTerm [.proj 0, .empty]
def fmEqT : Cob := Cob.eqW fmFirstT (.proj 1)
def fmFlagNewT : Cob := Cob.iteT fmFlagT (Cob.constT [true]) (Cob.iteT fmEqT (Cob.constT [true]) (Cob.constT []))
def fieldMemStepT : Cob := .comp pairWT [fmRestT, fmFlagNewT]

theorem fieldMem_iff (u : Word) (cs : List Word) : fieldMem u cs = true ↔ u ∈ cs := by
  induction cs with
  | nil => simp [fieldMem]
  | cons c cs ih =>
    simp only [fieldMem, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

theorem fieldMem_append_single (u : Word) (L : List Word) (x : Word) :
    fieldMem u (L ++ [x]) = (fieldMem u L || decide (x = u)) := by
  induction L with
  | nil => simp [fieldMem]
  | cons c L ih => simp only [List.cons_append, fieldMem, ih, Bool.or_assoc]

theorem fmFirstT_eval (w acc u : Word) : fmFirstT.eval [pairW w acc, u] = firstFieldT.eval [w] := by
  unfold fmFirstT
  have h : fstTerm.eval [(Cob.proj 0).eval [pairW w acc, u], Cob.empty.eval [pairW w acc, u]] = w := by
    simp only [Cob.eval_proj, List.getD_cons_zero, Cob.eval_empty]
    rw [eval_fstTerm, fstOf_pairW]
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, h]

theorem fmRestT_eval (w acc u : Word) : fmRestT.eval [pairW w acc, u] = restFieldT.eval [w] := by
  unfold fmRestT
  have h : fstTerm.eval [(Cob.proj 0).eval [pairW w acc, u], Cob.empty.eval [pairW w acc, u]] = w := by
    simp only [Cob.eval_proj, List.getD_cons_zero, Cob.eval_empty]
    rw [eval_fstTerm, fstOf_pairW]
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, h]

theorem fmFlagT_eval (w acc u : Word) : fmFlagT.eval [pairW w acc, u] = acc := by
  unfold fmFlagT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
    Cob.eval_empty]
  rw [eval_sndTerm, sndOf_pairW]

theorem fieldMemStepT_eval (c : Word) (cs : List Word) (b : Bool) (u : Word) :
    fieldMemStepT.eval [pairW (encFieldList (c :: cs)) (bw b), u] =
      pairW (encFieldList cs) (bw (b || decide (c = u))) := by
  unfold fieldMemStepT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil]
  rw [pairWT_eval]
  congr 1
  · rw [fmRestT_eval, restFieldT_fieldList]
  · unfold fmFlagNewT
    simp only [Cob.iteT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_iteC, fmFlagT_eval,
      Cob.eval_constT]
    by_cases hb : b = true
    · subst hb; simp
    · have hbf : b = false := Bool.eq_false_iff.mpr hb
      subst hbf
      simp only [Bool.false_or]
      have heq : fmEqT.eval [pairW (encFieldList (c :: cs)) (bw false), u] =
          bw (decide (c = u)) := by
        unfold fmEqT
        rw [Cob.eval_eqW]
        simp only [fmFirstT_eval, firstFieldT_fieldList, Cob.eval_proj, List.getD_cons_succ,
          List.getD_cons_zero]
      rw [heq]
      cases decide (c = u) <;> simp [bw]

-- Empty field list fixed point: fieldMemStepT.eval [pairW [] acc, u] = pairW [] acc
-- (firstFieldT [] = [], restFieldT [] = [], flag stays acc when acc = bw true or [] ... 
-- For general acc it may not be fixed: fmFlagNewT on acc if acc is not [] → [T]. But for bw b it's fine when b=true; when b=false: flag [] → checks firstFieldT [] = [] equals u? [] = u maybe... 
-- Hmm: if b = false and u = [] then flag becomes [T]! That would be wrong since encFieldList [] has no fields.
-- Indeed firstFieldT.eval [[]] = [] and if u = [] the comparison [] = [] is true → flag true. That's an artifact: fields are never empty content? encField [] = [F]. 
-- So we must ensure in the iteration that when remaining is empty we stop; or note u = clause code is never [] (encClause C = [F,F,F]++... nonempty). So u ≠ [].
-- With u ≠ []: firstFieldT [] = [] ≠ u → decide ([] = u) = false → flag stays b. Good.
theorem fieldMemStepT_nil (b : Bool) (u : Word) (hu : u ≠ []) :
    fieldMemStepT.eval [pairW ([] : Word) (bw b), u] = pairW [] (bw b) := by
  -- at state pairW [] (bw b): use a general formula with c := []? fieldMemStepT_eval covers encFieldList (c :: cs) only.
  -- Direct evaluation:
  unfold fieldMemStepT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil]
  rw [pairWT_eval]
  congr 1
  · rw [fmRestT_eval, restFieldT_nil]
  · unfold fmFlagNewT
    simp only [Cob.iteT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_iteC, fmFlagT_eval,
      Cob.eval_constT]
    cases b with
    | true => simp
    | false =>
      have heq : fmEqT.eval [pairW ([] : Word) (bw false), u] = bw (decide (([] : Word) = u)) := by
        unfold fmEqT
        rw [Cob.eval_eqW]
        simp only [fmFirstT_eval, firstFieldT_nil, Cob.eval_proj, List.getD_cons_succ,
          List.getD_cons_zero]
      rw [heq]
      have hne : decide (([] : Word) = u) = false := by
        rw [decide_eq_false_iff_not]
        exact fun h => hu h.symm
      simp [bw]
      exact hu

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

-- Now the iteration: after n steps the state is pairW (encFieldList (cs.drop n)) (bw (b || fieldMem u (cs.take n)))
theorem fieldMemStep_iter (cs : List Word) (u : Word) (hu : u ≠ []) : ∀ n b,
    (fun s : Word => fieldMemStepT.eval [s, u])^[n] (pairW (encFieldList cs) (bw b)) =
      pairW (encFieldList (cs.drop n)) (bw (b || fieldMem u (cs.take n))) := by
  intro n
  induction n with
  | zero =>
    intro b
    have h0 : fieldMem u ([] : List Word) = false := rfl
    rw [List.take_zero, List.drop_zero, h0, Bool.or_false]
    rfl
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply', ih]
    by_cases hn : n < cs.length
    · rw [List.drop_eq_getElem_cons hn, List.take_add_one, List.getElem?_eq_getElem hn]
      simp only [Option.toList_some]
      rw [fieldMemStepT_eval]
      simp only [Bool.or_assoc]
      rw [fieldMem_append_single]
    · have hdrop : cs.drop n = [] := List.drop_eq_nil_of_le (by omega)
      have htake : cs.take n = cs := List.take_of_length_le (by omega)
      rw [hdrop, htake]
      simp only [encFieldList, List.flatMap_nil]
      rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]
      simp only [List.flatMap_nil]
      rw [fieldMemStepT_nil (b || fieldMem u cs) u hu]


end Complexity
