/-
**The iterated Cobham pivot filter (`Cob.iterT` over `filterStepT`).**

State `pairW remaining output`, context `[dropCode, w]`, counter `1^{|w|}`.  The step is
`filterStepT` (from `Start/CobhamFilterStep.lean`); `filterInitT` initialises `pairW w []` and
`filterBoundT` is the length bound `1^{4|w|+4}`.

* `filterStep_litStream` — one step consumes the head literal of the reversed stream;
* **`filterIter_aux`** — after `n` steps the state is
  `pairW (litStream (L.drop n)) (out ++ litStream ((L.take n).filter (· ≠ drop)))` — so iterating
  `|L|` times filters the whole reversed literal list.
-/

import Start.CobhamFilterStep
import Start.CobhamTimeIter
namespace Complexity
open Complexity
open Complexity.Sat

def filterInitT : Cob := .comp pairWT [.proj 1, Cob.constT []]
def filterBoundT : Cob :=
  Cob.catL [Cob.unary (.proj 1), Cob.unary (.proj 1), Cob.unary (.proj 1), Cob.unary (.proj 1),
    Cob.constT [true,true,true,true]]
def filterIterT : Cob :=
  Cob.comp (Cob.iterT filterInitT filterStepT filterBoundT 2)
    [Cob.unary (.proj 1), .proj 0, .proj 1]

theorem filterStep_litStream (l : Lit) (L : List Lit) (out : Word) (drop : Lit) :
    filterStepT.eval [pairW ((encLit l).reverse ++ litStream L) out, (encLit drop).reverse] =
      pairW (litStream L) (if l ≠ drop then out ++ (encLit l).reverse else out) := by
  obtain ⟨s, k⟩ := l
  have h := filterStepT_eval s k (litStream L) out (encLit drop).reverse
  have hrev : (encLit (s,k)).reverse ≠ (encLit drop).reverse ↔ (s,k) ≠ drop := by
    constructor
    · intro hne he; apply hne; rw [he]
    · intro hne hh
      apply hne
      have := congrArg List.reverse hh
      have hh2 : encLit (s,k) = encLit drop := by simpa using this
      obtain ⟨hs, hk⟩ := encLit_inj hh2
      exact Prod.ext hs hk
  rw [h]
  by_cases he : (s,k) = drop <;> simp [he, hrev]

theorem litStream_cons' (l : Lit) (L : List Lit) :
    litStream (l :: L) = (encLit l).reverse ++ litStream L := by
  simp [litStream, List.flatMap_cons]

theorem litStream_append (L M : List Lit) :
    litStream (L ++ M) = litStream L ++ litStream M := by
  simp [litStream, List.flatMap_append]

theorem filterIter_aux (drop : Lit) (out : Word) (L : List Lit) : ∀ n,
    (fun s : Word => filterStepT.eval [s, (encLit drop).reverse])^[n] (pairW (litStream L) out) =
      pairW (litStream (L.drop n)) (out ++ litStream ((L.take n).filter (· ≠ drop))) := by
  intro n
  induction n generalizing out with
  | zero => simp [litStream]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hn : n < L.length
    · rw [List.drop_eq_getElem_cons hn, List.take_add_one, List.getElem?_eq_getElem hn]
      simp only [Option.toList_some, List.filter_append, List.filter_cons]
      rw [show litStream (L[n] :: List.drop (n + 1) L) = (encLit L[n]).reverse ++ litStream (List.drop (n + 1) L) from litStream_cons' _ _]
      rw [filterStep_litStream]
      simp only [litStream_append]
      by_cases hl : L[n] ≠ drop
      · rw [ite_eq_left hl, ite_eq_left (decide_eq_true hl)]
        simp only [litStream, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_nil]
        simp [List.append_assoc]
      · rw [ite_eq_right (by simp [hl]), ite_eq_right (by simp [hl])]
        simp only [litStream, List.flatMap_nil, List.append_nil, List.filter_nil]
    · rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega)]
      rw [List.drop_eq_nil_of_le (by omega)]
      -- the state is pairW [] out' with out' = out ++ litStream (...)
      -- apply filterStepT_nil to show step doesn't change
      -- take (n+1) = L: filters agree
      have htake : (L.take (n + 1)).filter (· ≠ drop) = (L.take n).filter (· ≠ drop) := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      have hdrop : L.drop (n + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [htake]
      rw [List.take_of_length_le (by omega)]
      simp only [litStream, List.flatMap_nil]
      exact filterStepT_nil _ _

theorem litStream_length_ge (L : List Lit) : L.length ≤ (litStream L).length := by
  induction L with
  | nil => simp [litStream]
  | cons l L ih =>
    simp only [litStream, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have hle : 1 ≤ (encLit l).reverse.length := by
      obtain ⟨s, k⟩ := l
      cases s <;> simp [encLit]
    omega

theorem filterStep_iter_nil (out drop : Word) : ∀ k,
    (fun s : Word => filterStepT.eval [s, drop])^[k] (pairW [] out) = pairW [] out := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    exact filterStepT_nil out drop

theorem litStream_append_len (L M : List Lit) :
    (litStream (L ++ M)).length = (litStream L).length + (litStream M).length := by
  simp [litStream, List.flatMap_append, List.length_append]

-- filter length bound: |litStream (L.filter p)| ≤ |litStream L|.
theorem litStream_filter_le (p : Lit → Bool) : ∀ L : List Lit,
    (litStream (L.filter p)).length ≤ (litStream L).length := by
  intro L
  induction L with
  | nil => simp
  | cons l L ih =>
    by_cases h : p l = true
    · simp only [List.filter_cons, h, ↓reduceIte, litStream, List.flatMap_cons, List.length_append]
      have := ih
      simp only [litStream] at this
      omega
    · have hp : p l = false := Bool.eq_false_iff.mpr h
      simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false]
      have := ih
      simp only [litStream, List.flatMap_cons, List.length_append] at *
      omega

theorem litStream_take_le (j : ℕ) (L : List Lit) :
    (litStream (L.take j)).length ≤ (litStream L).length := by
  have := litStream_append_len (L.take j) (L.drop j)
  rw [List.take_append_drop] at this
  omega

theorem filterState_length_le (drop : Lit) (L : List Lit) : ∀ j,
    2 * (litStream (L.drop j)).length + 2 + (litStream ((L.take j).filter (· ≠ drop))).length ≤
      4 * (litStream L).length + 4 := by
  intro j
  have h1 : (litStream (L.drop j)).length ≤ (litStream L).length := by
    have := litStream_append_len (L.take j) (L.drop j)
    rw [List.take_append_drop] at this
    omega
  have h2 : (litStream ((L.take j).filter (· ≠ drop))).length ≤ (litStream L).length := by
    refine le_trans (litStream_filter_le _ _) (litStream_take_le j L)
  omega

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

-- Now put it together: the iterT evaluation for filterIterT.
-- filterIterT.eval [drop, w] with w = litStream L:
--   = result after |1^{|w|}| = |w| iterations of (s => filterStepT.eval [s, (encLit drop).reverse]) starting from pairW w []
-- We show: |w| = |litStream L| ≥ |L| and iterations beyond |L| are fixed (empty stream).
-- Step 1: after |L| steps state = pairW [] (litStream (L.filter (·≠drop))) by filterIter_aux.
-- Step 2: remaining |w|-|L| steps: state has remaining = litStream [] = [] → fixed point by filterStep_iter_nil.
theorem filterIterT_aux (drop : Lit) (L : List Lit) :
    (fun s : Word => filterStepT.eval [s, (encLit drop).reverse])^[(litStream L).length]
        (pairW (litStream L) []) =
      pairW [] (litStream (L.filter (· ≠ drop))) := by
  have hge : L.length ≤ (litStream L).length := litStream_length_ge L
  -- let m := |L|, d := |w| - m
  set m := L.length
  set d := (litStream L).length - m
  have hdm : (litStream L).length = m + d := by omega
  -- iterate m+d = iterate d after iterate m (apply m first, then d)
  -- Use: f^[m+d] x = f^[d] (f^[m] x). Prove by induction on d or use iterate_add + comp.
  have hsplit2 : ∀ m d : ℕ, ∀ x : Word,
      (fun s : Word => filterStepT.eval [s, (encLit drop).reverse])^[m + d] x =
        (fun s : Word => filterStepT.eval [s, (encLit drop).reverse])^[d]
          ((fun s : Word => filterStepT.eval [s, (encLit drop).reverse])^[m] x) := by
    intro m d; induction d with
    | zero => intro x; simp
    | succ d ih => intro x; rw [Nat.add_succ, Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  rw [hdm]
  rw [hsplit2]
  rw [show (fun s : Word => filterStepT.eval [s, (encLit drop).reverse])^[m] (pairW (litStream L) []) =
      pairW [] (litStream (L.filter (· ≠ drop))) from by
    have := filterIter_aux drop [] L m
    rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega)] at this
    simpa [litStream] using this]
  exact filterStep_iter_nil _ _ d


theorem filterInitT_eval (drop w : Word) : filterInitT.eval [drop, w] = pairW w [] := by
  unfold filterInitT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_succ, List.getD_cons_zero,
    Cob.eval_constT]
  exact pairWT_eval w []

theorem filterBoundT_eval (drop w : Word) :
    filterBoundT.eval [drop, w] = List.replicate (4 * w.length + 4) true := by
  unfold filterBoundT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_unary, Cob.eval_proj,
    List.getD_cons_zero, List.getD_cons_succ, Cob.eval_constT, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  rw [show 4 * w.length + 4 = w.length + w.length + w.length + w.length + 4 by ring]
  simp only [List.replicate_add, List.append_assoc]
  rfl

-- iteration step in the iterT shape: step.eval (s :: ctx) with ctx = [drop, w] equals filterStepT.eval [s, drop]
theorem iterT_step_eval (s drop w : Word) :
    filterStepT.eval (s :: [drop, w]) = filterStepT.eval [s, drop] :=
  filterStepT_eval_extra s drop w

theorem filterIterT_eval_iter (drop : Lit) (L : List Lit) :
    (Cob.iterT filterInitT filterStepT filterBoundT 2).eval
        (List.replicate (litStream L).length true :: [(encLit drop).reverse, litStream L]) =
      (fun s : Word => filterStepT.eval [s, (encLit drop).reverse])^[(litStream L).length]
        (pairW (litStream L) []) := by
  have h := Cob.eval_iterT (init := filterInitT) (step := filterStepT) (bnd := filterBoundT)
    (ctx := [(encLit drop).reverse, litStream L]) (w := List.replicate (litStream L).length true)
    (by
      intro j hj1 hj2
      rw [filterBoundT_eval]
      rw [filterInitT_eval]
      -- rewrite the iterate to the filterIter_aux form: step in h is (fun s => filterStepT.eval (s :: [drop, w])); use iterT_step_eval
      have hstep : (fun s : Word => filterStepT.eval (s :: [(encLit drop).reverse, litStream L])) =
          (fun s : Word => filterStepT.eval [s, (encLit drop).reverse]) := by
        funext s; exact iterT_step_eval s _ _
      rw [hstep]
      -- after hstep the goal is |iterate| ≤ |replicate|; rewrite the iterate via filterIter_aux
      have hih := filterIter_aux drop [] L j
      rw [hih, List.nil_append]
      rw [length_pairW]
      have := filterState_length_le drop L j
      simp only [List.length_replicate]
      omega)
  -- relate iterT ... 2 with h's iterT ... [ctx].length
  -- use h: rewrite the LHS iterT ... [ctx].length by h
  have hctx : ([(encLit drop).reverse, litStream L]).length = 2 := rfl
  -- Make LHS use [ctx].length then rw [h]
  change (filterInitT.iterT filterStepT filterBoundT [(encLit drop).reverse, litStream L].length).eval
      [List.replicate (litStream L).length true, (encLit drop).reverse, litStream L] = _
  rw [h]
  -- Now goal: iterate with step (s :: [drop,w]) and init.eval [drop,w] = iterate with [s,drop] and pairW w []
  have hstep : (fun s : Word => filterStepT.eval (s :: [(encLit drop).reverse, litStream L])) =
      (fun s : Word => filterStepT.eval [s, (encLit drop).reverse]) := by
    funext s; exact iterT_step_eval s _ _
  rw [hstep, filterInitT_eval]
  simp only [List.length_replicate]


end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

/-- The final evaluation of the iterated filter on a reversed literal stream `litStream L`:
`filterIterT.eval [dropCode, litStream L]` filters the literal list and returns the pair state
with an empty remainder. -/
theorem filterIterT_eval (drop : Lit) (L : List Lit) :
    filterIterT.eval [(encLit drop).reverse, litStream L] = pairW [] (litStream (L.filter (· ≠ drop))) := by
  unfold filterIterT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero, List.getD_cons_succ]
  -- goal: (iterT ...).eval [(unary (.proj 1)).eval [dropCode, w], dropCode, w] = ...
  have hcounter : (Cob.unary (.proj 1)).eval [(encLit drop).reverse, litStream L] =
      List.replicate (litStream L).length true := by
    rw [Cob.eval_unary]; simp [Cob.eval_proj]
  rw [hcounter]
  rw [filterIterT_eval_iter drop L]
  exact filterIterT_aux drop L

/-- The output component of the iterated filter is `litStream (L.filter (· ≠ drop))`. -/
theorem filterIterT_snd (drop : Lit) (L : List Lit) :
    sndOf (filterIterT.eval [(encLit drop).reverse, litStream L]) = litStream (L.filter (· ≠ drop)) := by
  rw [filterIterT_eval, sndOf_pairW]

/-- The remainder component after the iterated filter is empty. -/
theorem filterIterT_fst (drop : Lit) (L : List Lit) :
    fstOf (filterIterT.eval [(encLit drop).reverse, litStream L]) = [] := by
  rw [filterIterT_eval, fstOf_pairW]

end Complexity
