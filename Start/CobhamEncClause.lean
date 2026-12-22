/-
**A Cobham encoder for clause codes (`encClause`) from a field list of literal codes.**

Given a list of literal codes written as a field list `encFieldList cs`, the step
`encClauseStepT` reverses the first field code and prepends it to the accumulator, so after
all fields the accumulator is the reversed concatenation.  The module proves:

* `encClauseStepT_eval` / `encClauseStepT_nil` / `encClauseStep_iter` — the iteration evaluation;
* `encClauseT` — the final term `[F,F,F] ++ acc.reverse`;
* `encClauseBoundT_eval`, `encClauseStepT_extra` — the bound and context-argument invariance needed
  for the `Cob.iterT` encoding;
* `encFieldList_length : |encFieldList cs| = 2|cs.flatten| + |cs|` and
  `encClauseStep_state_length` — the state length bound `4|w|+4`.
-/

import Start.CobhamStateBound
import Start.CobhamFieldIter
import Start.PolyHierarchy
namespace Complexity
open Complexity
open Complexity.Sat


def ecFirstRevT : Cob := .comp Cob.revTerm [.comp firstFieldT [.comp fstTerm [.proj 0, .empty]]]
def ecRestT : Cob := .comp restFieldT [.comp fstTerm [.proj 0, .empty]]
def ecAccT : Cob := .comp sndTerm [.proj 0, .empty]
def encClauseStepT : Cob := .comp pairWT [ecRestT, .comp Cob.concat [ecFirstRevT, ecAccT]]
def encClauseInitT : Cob := .comp pairWT [.proj 0, Cob.constT []]

theorem ecFirstRevT_eval (w acc : Word) :
    ecFirstRevT.eval [pairW w acc] = (firstFieldT.eval [w]).reverse := by
  unfold ecFirstRevT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_revTerm]
  have h : fstTerm.eval [(Cob.proj 0).eval [pairW w acc], Cob.empty.eval [pairW w acc]] = w := by
    simp only [Cob.eval_proj, List.getD_cons_zero, Cob.eval_empty]
    rw [eval_fstTerm, fstOf_pairW]
  simp only [h]

theorem ecRestT_eval (w acc : Word) : ecRestT.eval [pairW w acc] = restFieldT.eval [w] := by
  unfold ecRestT
  have h : fstTerm.eval [(Cob.proj 0).eval [pairW w acc], Cob.empty.eval [pairW w acc]] = w := by
    simp only [Cob.eval_proj, List.getD_cons_zero, Cob.eval_empty]
    rw [eval_fstTerm, fstOf_pairW]
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, h]

theorem ecAccT_eval (w acc : Word) : ecAccT.eval [pairW w acc] = acc := by
  unfold ecAccT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
    Cob.eval_empty]
  rw [eval_sndTerm, sndOf_pairW]

theorem encClauseStepT_eval (c : Word) (cs : List Word) (acc : Word) :
    encClauseStepT.eval [pairW (encFieldList (c :: cs)) acc] =
      pairW (encFieldList cs) (c.reverse ++ acc) := by
  unfold encClauseStepT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil]
  rw [pairWT_eval]
  congr 1
  · rw [ecRestT_eval, restFieldT_fieldList]
  · rw [Cob.eval_comp]
    simp only [List.map_cons, List.map_nil, Cob.eval_concat, ecFirstRevT_eval, ecAccT_eval]
    rw [firstFieldT_fieldList]

theorem encClauseStepT_nil (acc : Word) : encClauseStepT.eval [pairW ([] : Word) acc] = pairW [] acc := by
  unfold encClauseStepT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil]
  rw [pairWT_eval]
  congr 1
  · rw [ecRestT_eval, restFieldT_nil]
  · rw [Cob.eval_comp]
    simp only [List.map_cons, List.map_nil, Cob.eval_concat, ecFirstRevT_eval, ecAccT_eval]
    rw [firstFieldT_nil]
    simp

-- Iterate: after n steps, acc = (cs.take n).reverse.flatMap List.reverse? Actually acc = rev(c_n) ++ ... ++ rev(c_1) = (c_1 ++ ... ++ c_n).reverse.
-- (c_1 ++ ... ++ c_n) = (cs.take n).flatten; reversed = ((cs.take n).flatten).reverse
theorem encClauseStep_iter (cs : List Word) (acc : Word) : ∀ n,
    (fun s : Word => encClauseStepT.eval [s])^[n] (pairW (encFieldList cs) acc) =
      pairW (encFieldList (cs.drop n)) (((cs.take n).flatten).reverse ++ acc) := by
  intro n
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hn : n < cs.length
    · rw [List.drop_eq_getElem_cons hn, List.take_add_one, List.getElem?_eq_getElem hn]
      simp only [Option.toList_some]
      rw [encClauseStepT_eval]
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.reverse_append]
      simp only [List.append_assoc]
    · have hdrop : cs.drop n = [] := List.drop_eq_nil_of_le (by omega)
      have htake : cs.take n = cs := List.take_of_length_le (by omega)
      rw [hdrop, htake]
      simp only [encFieldList, List.flatMap_nil]
      rw [encClauseStepT_nil]
      rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]
      simp only [List.flatMap_nil]


-- Final: encClause of a list of literal codes (forward) given as fields: [F,F,F] ++ (acc.reverse)
-- where acc after all fields = ((cs.flatten).reverse) (from encClauseStep_iter with n = |cs|, acc0 = [])
def encClauseT : Cob :=
  Cob.catL [Cob.constT [false, false, false],
    .comp Cob.revTerm [.comp sndTerm [.comp (Cob.iterT encClauseInitT encClauseStepT
      (Cob.catL [Cob.unary (.proj 0), Cob.unary (.proj 0), Cob.unary (.proj 0),
        Cob.unary (.proj 0), Cob.constT [true, true, true, true]]) 1) [Cob.unary (.proj 0), .proj 0],
      .empty]]]

def encClauseBoundT : Cob :=
  Cob.catL [Cob.unary (.proj 0), Cob.unary (.proj 0), Cob.unary (.proj 0), Cob.unary (.proj 0),
    Cob.constT [true, true, true, true]]

theorem encClauseBoundT_eval (w : Word) :
    encClauseBoundT.eval [w] = List.replicate (4 * w.length + 4) true := by
  unfold encClauseBoundT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_unary, Cob.eval_proj,
    List.getD_cons_zero, Cob.eval_constT, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [show 4 * w.length + 4 = w.length + w.length + w.length + w.length + 4 by ring]
  simp only [List.replicate_add, List.append_assoc]
  rfl

-- encClauseStepT ignores extra context args (uses proj 0 only)
theorem ecFirstRevT_extra (s w : Word) : ecFirstRevT.eval [s, w] = ecFirstRevT.eval [s] := by
  unfold ecFirstRevT
  simp [Cob.eval_comp, Cob.eval_revTerm, Cob.eval_proj, Cob.eval_empty]



theorem ecRestT_extra (s w : Word) : ecRestT.eval [s, w] = ecRestT.eval [s] := by
  unfold ecRestT
  simp [Cob.eval_comp, Cob.eval_proj, Cob.eval_empty]

theorem ecAccT_extra (s w : Word) : ecAccT.eval [s, w] = ecAccT.eval [s] := by
  unfold ecAccT
  simp [Cob.eval_comp, Cob.eval_proj, Cob.eval_empty]

theorem encClauseStepT_extra (s w : Word) :
    encClauseStepT.eval [s, w] = encClauseStepT.eval [s] := by
  unfold encClauseStepT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil]
  congr 2
  · -- ecRestT eval
    simp only [ecRestT_extra]
  · -- concat [ecFirstRevT, ecAccT]
    simp only [Cob.eval_concat, ecFirstRevT_extra, ecAccT_extra]


-- State length bound during encClause iteration:
-- state after j steps from pairW (encFieldList cs) [] = pairW (encFieldList (cs.drop j)) (((cs.take j).flatten).reverse)
-- |state| = 2|rem| + 2 + |acc| where rem = encFieldList (cs.drop j), acc = reverse ((cs.take j).flatten)
-- |rem| ≤ |encFieldList cs| ... need: |encFieldList (cs.drop j)| ≤ |encFieldList cs| and |(cs.take j).flatten| ≤ |cs.flatten| ≤ |encFieldList cs|.
-- |encFieldList cs| = sum (|encField c|) = sum (1 + |c| + 1) = |cs.flatten| + 2|cs|.

theorem encFieldList_length (cs : List Word) :
    (encFieldList cs).length = 2 * (cs.flatten).length + cs.length := by
  induction cs with
  | nil => simp [encFieldList]
  | cons c cs ih =>
    simp only [encFieldList, List.flatMap_cons, List.length_append, List.flatten_cons]
    rw [length_encField]
    simp only [encFieldList] at ih
    rw [ih]
    simp only [List.length_cons]
    ring


-- State length bound for encClauseStep_iter
theorem encClauseStep_state_length (cs : List Word) (j : ℕ) :
    (2 * (encFieldList (cs.drop j)).length + 2 +
      (((cs.take j).flatten).reverse).length) ≤ 4 * (encFieldList cs).length + 4 := by
  rw [List.length_reverse]
  have h1 : (encFieldList (cs.drop j)).length ≤ (encFieldList cs).length := by
    have hsplit : encFieldList cs = encFieldList (cs.take j) ++ encFieldList (cs.drop j) := by
      unfold encFieldList
      rw [← List.flatMap_append, List.take_append_drop]
    rw [hsplit, List.length_append]; omega
  have h2 : ((cs.take j).flatten).length ≤ (cs.flatten).length := by
    have hsplit : cs.flatten = (cs.take j).flatten ++ (cs.drop j).flatten := by
      have h2 : (cs.take j ++ cs.drop j).flatten = (cs.take j).flatten ++ (cs.drop j).flatten :=
        List.flatten_append (L₁ := cs.take j) (L₂ := cs.drop j)
      rw [List.take_append_drop] at h2
      exact h2
    rw [hsplit, List.length_append]; omega
  have h3 : (cs.flatten).length ≤ (encFieldList cs).length := by
    rw [encFieldList_length]; omega
  omega

theorem encClauseInitT_eval (w : Word) : encClauseInitT.eval [w] = pairW w [] := by
  unfold encClauseInitT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, Cob.eval_constT,
    List.getD_cons_zero]
  exact pairWT_eval w []

theorem encClause_bound_eval (w : Word) :
    (Cob.catL [Cob.unary (.proj 0), Cob.unary (.proj 0), Cob.unary (.proj 0),
      Cob.unary (.proj 0), Cob.constT [true, true, true, true]]).eval [w] =
      List.replicate (4 * w.length + 4) true := by
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_unary, Cob.eval_proj,
    List.getD_cons_zero, Cob.eval_constT, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [show 4 * w.length + 4 = w.length + w.length + w.length + w.length + 4 by ring]
  simp only [List.replicate_add, List.append_assoc]
  rfl

theorem encClauseIterT_eval (cs : List Word) :
    (Cob.iterT encClauseInitT encClauseStepT
      (Cob.catL [Cob.unary (.proj 0), Cob.unary (.proj 0), Cob.unary (.proj 0),
        Cob.unary (.proj 0), Cob.constT [true, true, true, true]]) 1).eval
      (List.replicate (encFieldList cs).length true :: [encFieldList cs]) =
    (fun s : Word => encClauseStepT.eval [s])^[(encFieldList cs).length] (pairW (encFieldList cs) []) := by
  have h := Cob.eval_iterT (init := encClauseInitT) (step := encClauseStepT)
    (bnd := Cob.catL [Cob.unary (.proj 0), Cob.unary (.proj 0), Cob.unary (.proj 0),
      Cob.unary (.proj 0), Cob.constT [true, true, true, true]])
    (ctx := [encFieldList cs]) (w := List.replicate (encFieldList cs).length true)
    (by
      intro j hj1 hj2
      rw [encClause_bound_eval]
      have hstep : (fun s : Word => encClauseStepT.eval (s :: [encFieldList cs])) =
          (fun s : Word => encClauseStepT.eval [s]) := by
        funext s; exact encClauseStepT_extra s (encFieldList cs)
      rw [hstep, encClauseInitT_eval]
      have hij := encClauseStep_iter cs [] j
      rw [hij]
      have hlen := encClauseStep_state_length cs j
      rw [length_pairW]
      simp only [List.length_replicate, List.append_nil]
      have := hj2
      simp only [List.length_replicate] at this
      omega)
  rw [show (1 : ℕ) = ([encFieldList cs]).length from rfl]
  rw [h]
  have hstep : (fun s : Word => encClauseStepT.eval (s :: [encFieldList cs])) =
      (fun s : Word => encClauseStepT.eval [s]) := by
    funext s; exact encClauseStepT_extra s (encFieldList cs)
  rw [hstep, encClauseInitT_eval]
  simp only [List.length_replicate]


theorem encClauseT_eval (C : Clause) :
    encClauseT.eval [encFieldList (C.map encLit)] = encClause C := by
  unfold encClauseT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_constT, Cob.eval_comp,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  -- goal: [F,F,F] ++ revTerm (sndTerm ([iterT ... unary (proj 0).eval ..., proj 0.eval ...], empty.eval)) = encClause C
  simp only [Cob.eval_proj, List.getD_cons_zero, Cob.eval_unary, Cob.eval_empty]
  -- now revTerm.eval [sndTerm.eval [iterT.eval [replicate |w| true, w], []], ...] 
  have hiter : (Cob.iterT encClauseInitT encClauseStepT
      (Cob.catL [Cob.unary (.proj 0), Cob.unary (.proj 0), Cob.unary (.proj 0),
        Cob.unary (.proj 0), Cob.constT [true, true, true, true]]) 1).eval
      (List.replicate (encFieldList (C.map encLit)).length true :: [encFieldList (C.map encLit)]) =
      (fun s : Word => encClauseStepT.eval [s])^[(encFieldList (C.map encLit)).length]
        (pairW (encFieldList (C.map encLit)) []) :=
    encClauseIterT_eval (C.map encLit)
  -- replace the iterT eval term
  rw [hiter]
  -- Now the sndTerm: the iterate equals pairW (encFieldList cs) -> ...; use encClauseStep_iter with n = |cs| = length of field list
  set cs := C.map encLit
  have hww : (encFieldList cs).length = 2 * (cs.flatten).length + cs.length := encFieldList_length cs
  have hge : cs.length ≤ (encFieldList cs).length := by omega
  -- split iterate
  have hsplit : (fun s : Word => encClauseStepT.eval [s])^[(encFieldList cs).length] (pairW (encFieldList cs) []) =
      (fun s : Word => encClauseStepT.eval [s])^[(encFieldList cs).length - cs.length]
        ((fun s : Word => encClauseStepT.eval [s])^[cs.length] (pairW (encFieldList cs) [])) := by
    -- f^[a] x = f^[a-b] (f^[b] x) — use iterate lemma
    have : (encFieldList cs).length = cs.length + ((encFieldList cs).length - cs.length) := by omega
    -- prove via induction on d for f^[m+d] x = f^[d] (f^[m] x)
    have hd : ∀ m d : ℕ, ∀ x : Word, (fun s : Word => encClauseStepT.eval [s])^[m + d] x =
        (fun s : Word => encClauseStepT.eval [s])^[d] ((fun s : Word => encClauseStepT.eval [s])^[m] x) := by
      intro m d; induction d with
      | zero => intro x; simp
      | succ d ih => intro x; rw [Nat.add_succ, Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hd' := hd cs.length ((encFieldList cs).length - cs.length) (pairW (encFieldList cs) [])
    -- the RHS exponent in goal: |encFieldList cs| - cs.length after rw [this] becomes `cs.length + d - cs.length`
    -- normalize with Nat.add_sub_cancel_left instead
    rw [this]
    rw [Nat.add_sub_cancel_left]
    exact hd'
  rw [hsplit]
  -- first |cs| steps: encClauseStep_iter with n = |cs|: cs.drop |cs| = [] and take = cs
  have hcs : (fun s : Word => encClauseStepT.eval [s])^[cs.length] (pairW (encFieldList cs) []) =
      pairW [] ((cs.flatten).reverse) := by
    have := encClauseStep_iter cs [] cs.length
    rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega)] at this
    simpa [encFieldList] using this
  rw [hcs]
  -- remaining steps on pairW [] ((cs.flatten).reverse): fixed point encClauseStepT_nil
  have hfix : (fun s : Word => encClauseStepT.eval [s])^[(encFieldList cs).length - cs.length] (pairW [] ((cs.flatten).reverse)) = pairW [] ((cs.flatten).reverse) := by
    induction (encFieldList cs).length - cs.length with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      exact encClauseStepT_nil _
  rw [hfix]
  -- now sndTerm.eval [pairW [], []] and revTerm
  simp [eval_sndTerm, sndOf_pairW, Cob.eval_revTerm, List.reverse_reverse, encClause, cs]
  simp [List.flatMap_def]


end Complexity
