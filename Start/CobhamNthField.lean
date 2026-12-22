/-
**Indexed field extraction from a field list (`nthFieldT`).**

`nthFieldT` takes the unary index `1^i` and a field list `encFieldList cs` and returns the
`i`-th field content (via `firstFieldT` after iterating `restFieldT` `i` times):

* `restFieldT_fieldList_drop : restFieldT^[i] (encFieldList cs) = encFieldList (cs.drop i)`;
* `nthBoundT_eval` — the length bound `4|lc|+4` for the `Cob.iterT`;
* **`nthFieldT_eval (i) (cs) : nthFieldT.eval [1^i, encFieldList cs] = firstFieldT.eval
  [encFieldList (cs.drop i)]`** — the `i`-th field content of the list (for the resolvent
  candidates `seen[i]`, `seen[j]` of the checker).
-/

import Start.CobhamFieldIter
namespace Complexity
open Complexity
open Complexity.Sat

def nthStepT : Cob := .comp restFieldT [.proj 0]
def nthInitT : Cob := .proj 1
def nthBoundT : Cob := Cob.catL [Cob.unary (.proj 1), Cob.unary (.proj 1), Cob.unary (.proj 1),
    Cob.unary (.proj 1), Cob.constT [true, true, true, true]]
def nthFieldT : Cob := .comp firstFieldT [.comp (Cob.iterT nthInitT nthStepT nthBoundT 2)
    [.proj 0, .proj 0, .proj 1]]

theorem nthStepT_ctx (s i lc : Word) : nthStepT.eval (s :: [i, lc]) = restFieldT.eval [s] := by
  unfold nthStepT; simp [Cob.eval_comp, Cob.eval_proj]

theorem restFieldT_fieldList_drop (cs : List Word) : ∀ i,
    (fun s : Word => restFieldT.eval [s])^[i] (encFieldList cs) = encFieldList (cs.drop i) := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    cases h : cs.drop i with
    | nil =>
      have hle : cs.length ≤ i := List.drop_eq_nil_iff.mp h
      have : cs.drop (i+1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [this]
      simp only [encFieldList, List.flatMap_nil]
      exact restFieldT_nil
    | cons c cs' =>
      have hc : cs.drop (i+1) = cs' := by
        have hd : cs.drop (i+1) = (cs.drop i).drop 1 := by
          rw [show i + 1 = i + 1 from rfl, List.drop_drop]
        rw [hd, h]
        simp
      rw [hc]
      rw [show encFieldList (c :: cs') = encField c ++ encFieldList cs' from by simp [encFieldList]]
      exact restFieldT_eval_concat c (encFieldList cs')

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

-- Now prove nthFieldT_eval: with index i as unary 1^i and listcode encFieldList cs, 
theorem nthBoundT_eval (i lc : Word) :
    nthBoundT.eval [i, lc] = List.replicate (4 * lc.length + 4) true := by
  unfold nthBoundT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_unary, Cob.eval_proj,
    Cob.eval_constT, List.getD_cons_succ, List.getD_cons_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  rw [show 4 * lc.length + 4 = lc.length + lc.length + lc.length + lc.length + 4 by ring]
  simp only [List.replicate_add, List.append_assoc]
  rfl

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

-- nthFieldT.eval [1^i, encFieldList cs] = firstFieldT (encFieldList (cs.drop i)) = (cs.drop i).headD?...
-- If cs.drop i = c :: cs', returns c.
-- The counter is 1^{|i|}? In nthFieldT, counter = .proj 0 = i (unary 1^i) and iterT ... 2 with ctx [i, lc]:
-- (iterT nthInitT nthStepT nthBoundT 2).eval [i, i, lc]: counter word is i (=1^i), length |i| = i.
theorem nthFieldT_eval (i : ℕ) (cs : List Word) :
    nthFieldT.eval [List.replicate i true, encFieldList cs] =
      firstFieldT.eval [encFieldList (cs.drop i)] := by
  unfold nthFieldT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil]
  have hiter : (Cob.iterT nthInitT nthStepT nthBoundT 2).eval
      (List.replicate (List.replicate i true).length true :: [List.replicate i true, encFieldList cs]) =
      (fun s : Word => restFieldT.eval [s])^[i] (encFieldList cs) := by
    have h := Cob.eval_iterT (init := nthInitT) (step := nthStepT) (bnd := nthBoundT)
      (ctx := [List.replicate i true, encFieldList cs])
      (w := List.replicate (List.replicate i true).length true)
      (by
        intro j hj1 hj2
        rw [nthBoundT_eval]
        have hstep : (fun s : Word => nthStepT.eval (s :: [List.replicate i true, encFieldList cs])) =
            (fun s : Word => restFieldT.eval [s]) := by
          funext s; exact nthStepT_ctx s _ _
        rw [hstep]
        -- init: nthInitT.eval [i, lc] = proj 1 = encFieldList cs
        have hinit : nthInitT.eval [List.replicate i true, encFieldList cs] = encFieldList cs := by
          unfold nthInitT; simp [Cob.eval_proj]
        rw [hinit]
        -- iterate j restFieldT from encFieldList cs = encFieldList (cs.drop j), length ≤ |w| = |lc|
        rw [restFieldT_fieldList_drop cs j]
        -- |encFieldList (cs.drop j)| ≤ |encFieldList cs|
        have h1 : (encFieldList (cs.drop j)).length ≤ (encFieldList cs).length := by
          have hsplit : encFieldList cs = encFieldList (cs.take j) ++ encFieldList (cs.drop j) := by
            unfold encFieldList
            rw [← List.flatMap_append, List.take_append_drop]
          rw [hsplit, List.length_append]; omega
        have := hj2; simp only [List.length_replicate] at this
        simp only [List.length_replicate]
        omega)
    rw [show (2 : ℕ) = ([List.replicate i true, encFieldList cs]).length from rfl]
    rw [h]
    simp only [List.length_replicate]
    have hstep : (fun s : Word => nthStepT.eval (s :: [List.replicate i true, encFieldList cs])) =
        (fun s : Word => restFieldT.eval [s]) := by
      funext s; exact nthStepT_ctx s _ _
    rw [hstep]
    have hinit : nthInitT.eval [List.replicate i true, encFieldList cs] = encFieldList cs := by
      unfold nthInitT; simp [Cob.eval_proj]
    rw [hinit]
  -- simplify the goal to expose iterT eval term
  simp only [Cob.eval_proj, List.getD_cons_zero, List.getD_cons_succ]
  -- prove evaluation of iterT ... 2 at [1^i, 1^i, lc] separately
  have h2 : (Cob.iterT nthInitT nthStepT nthBoundT 2).eval
      [List.replicate i true, List.replicate i true, encFieldList cs] =
      (fun s : Word => restFieldT.eval [s])^[i] (encFieldList cs) := by
    have := hiter
    rw [show (List.replicate (List.replicate i true).length true :: [List.replicate i true, encFieldList cs]) =
        [List.replicate i true, List.replicate i true, encFieldList cs] from by simp] at this
    exact this
  rw [h2, restFieldT_fieldList_drop cs i]

end Complexity
