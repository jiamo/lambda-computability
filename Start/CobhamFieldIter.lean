/-
**Iterating over a list of length-prefixed fields (`encFieldList`).**

The resolution checker's witness is a list of clause codes written as a concatenation of
length-prefixed fields `cs.flatMap encField`.  `firstFieldT_fieldList` / `restFieldT_fieldList`
read the first field content and the remainder off such a word; `fieldStepT` is the Cobham step
on the state `pairW remaining acc` that moves the first field content into the accumulator, with
**`fieldStepT_eval : fieldStepT.eval [pairW (encFieldList (c :: cs)) acc] = pairW (encFieldList cs)
(acc ++ c)`**.
-/

import Start.CobhamFilterIter
import Start.CobhamFieldTake
namespace Complexity
open Complexity
open Complexity.Sat

def encFieldList (cs : List Word) : Word := cs.flatMap encField

theorem firstFieldT_fieldList (c : Word) (cs : List Word) :
    firstFieldT.eval [encFieldList (c :: cs)] = c := by
  unfold encFieldList; simp only [List.flatMap_cons]; exact firstFieldT_eval_concat c (encFieldList cs)

theorem restFieldT_fieldList (c : Word) (cs : List Word) :
    restFieldT.eval [encFieldList (c :: cs)] = encFieldList cs := by
  unfold encFieldList; simp only [List.flatMap_cons]; exact restFieldT_eval_concat c (encFieldList cs)

def fListFirstT : Cob := .comp firstFieldT [.comp fstTerm [.proj 0, .empty]]
def fListRestT : Cob := .comp restFieldT [.comp fstTerm [.proj 0, .empty]]
def fListAccT : Cob := .comp sndTerm [.proj 0, .empty]
def fieldStepT : Cob :=
  .comp pairWT [fListRestT, .comp Cob.concat [fListAccT, fListFirstT]]
def fieldInitT : Cob := .comp pairWT [.proj 1, Cob.constT []]

-- helper eval lemmas for the state projections at [pairW w acc]
theorem fListFirstT_eval (w acc : Word) : fListFirstT.eval [pairW w acc] = firstFieldT.eval [w] := by
  unfold fListFirstT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil]
  have h : fstTerm.eval [(Cob.proj 0).eval [pairW w acc], Cob.empty.eval [pairW w acc]] = w := by
    simp only [Cob.eval_proj, List.getD_cons_zero, Cob.eval_empty]
    rw [eval_fstTerm, fstOf_pairW]
  simp only [h]

theorem fListRestT_eval (w acc : Word) : fListRestT.eval [pairW w acc] = restFieldT.eval [w] := by
  unfold fListRestT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil]
  have h : fstTerm.eval [(Cob.proj 0).eval [pairW w acc], Cob.empty.eval [pairW w acc]] = w := by
    simp only [Cob.eval_proj, List.getD_cons_zero, Cob.eval_empty]
    rw [eval_fstTerm, fstOf_pairW]
  simp only [h]

theorem fListAccT_eval (w acc : Word) : fListAccT.eval [pairW w acc] = acc := by
  unfold fListAccT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
    Cob.eval_empty]
  rw [eval_sndTerm, sndOf_pairW]

theorem fieldStepT_eval (c : Word) (cs : List Word) (acc : Word) :
    fieldStepT.eval [pairW (encFieldList (c :: cs)) acc] =
      pairW (encFieldList cs) (acc ++ c) := by
  unfold fieldStepT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil]
  rw [pairWT_eval]
  congr 1
  · rw [fListRestT_eval, restFieldT_fieldList]
  · rw [Cob.eval_comp]
    simp only [List.map_cons, List.map_nil, Cob.eval_concat, fListAccT_eval, fListFirstT_eval,
      firstFieldT_fieldList]


theorem firstFieldT_nil : firstFieldT.eval [[]] = [] := by
  unfold firstFieldT
  -- firstFieldT = takeLenT (comp leadOnes [proj 0]) (comp tail [comp dropOnes [proj 0]])
  have hu : (Cob.comp Cob.leadOnes [Cob.proj 0]).eval [[]] = ([] : Word) := by
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero]
    rw [Cob.eval_leadOnes]
    simp [lead1]
  have hw : (Cob.comp Cob.tail [Cob.comp Cob.dropOnes [Cob.proj 0]]).eval [[]] = ([] : Word) := by
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
      Cob.eval_tail, Cob.eval_dropOnes]
    simp [drop1]
  rw [takeLenT_eval (u := (Cob.leadOnes.comp [Cob.proj 0])) (w := (Cob.tail.comp [Cob.dropOnes.comp [Cob.proj 0]])) (args := [[]]) (x := []) (y := []) hu hw]
  simp

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

theorem restFieldT_nil : restFieldT.eval [[]] = [] := by
  unfold restFieldT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_dropN, Cob.eval_leadOnes,
    Cob.eval_tail, Cob.eval_dropOnes, Cob.eval_proj, List.getD_cons_zero]
  simp [lead1, drop1]

theorem fieldStepT_nil (acc : Word) : fieldStepT.eval [pairW ([] : Word) acc] = pairW [] acc := by
  unfold fieldStepT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil]
  rw [pairWT_eval]
  congr 1
  · rw [fListRestT_eval, restFieldT_nil]
  · rw [Cob.eval_comp]
    simp only [List.map_cons, List.map_nil, Cob.eval_concat, fListAccT_eval, fListFirstT_eval,
      firstFieldT_nil, List.append_nil]

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

theorem fieldIter_aux (cs : List Word) (acc : Word) : ∀ n,
    (fun s : Word => fieldStepT.eval [s])^[n] (pairW (encFieldList cs) acc) =
      pairW (encFieldList (cs.drop n)) (acc ++ (cs.take n).flatten) := by
  intro n
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hn : n < cs.length
    · rw [List.drop_eq_getElem_cons hn, List.take_add_one, List.getElem?_eq_getElem hn]
      simp only [Option.toList_some]
      have := fieldStepT_eval cs[n] (cs.drop (n + 1)) (acc ++ (cs.take n).flatten)
      rw [this]
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.append_assoc]
    · have hdrop : cs.drop n = [] := List.drop_eq_nil_of_le (by omega)
      have htake : cs.take n = cs := List.take_of_length_le (by omega)
      rw [hdrop, htake]
      simp only [encFieldList, List.flatMap_nil]
      rw [fieldStepT_nil]
      rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]
      simp only [List.flatMap_nil]


end Complexity
