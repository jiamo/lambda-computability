/-
**Reversed clause-code parsing facts.**

The CNF decoder reads a clause code from the right, so the clause-level Cobham operations
(pivot filtering for `resolvent`) work on the reversed literal stream.  This module records the
reverse of a literal code and of a clause body.

* `rev_encLit : (encLit l).reverse = 1^{l.2} ++ (if l.1 then [F,F,T] else [F,T])` — unary
  index first, then the reversed command bits;
* `rev_flatMap_encLit` — reversing `C.flatMap encLit` is the flatMap of the reversed literal codes
  over `C.reverse`.
-/

import Start.CobhamScan
import Start.ResolutionTreeParse
namespace Complexity
open Complexity
open Complexity.Sat

/-- The reverse of a literal code: unary index first, then the reversed command bits. -/
theorem rev_encLit (l : Lit) :
    (encLit l).reverse =
      List.replicate l.2 true ++ (if l.1 then [false, false, true] else [false, true]) := by
  obtain ⟨s, k⟩ := l
  cases s <;> simp [encLit]

/-- Reversing a clause body is the flatMap of the reversed literal codes over the reversed clause. -/
theorem rev_flatMap_encLit (C : Clause) :
    (C.flatMap encLit).reverse = (C.reverse).flatMap (fun l => (encLit l).reverse) := by
  induction C with
  | nil => simp
  | cons l C ih =>
    simp only [List.flatMap_cons, List.reverse_append, List.reverse_cons, List.flatMap_cons]
    rw [ih]
    simp

def parseRev (w : Word) : Option (Lit × Word) :=
  let k := lead1 w
  let u := drop1 w   -- match u with false :: v
  match u with
  | false :: v =>
    match v with
    | true :: rest => some ((false, k), rest)
    | false :: true :: rest => some ((true, k), rest)
    | _ => none
  | _ => none

-- Test on actual literal codes: for any l, parseRev ((encLit l).reverse ++ rest) = some (l, rest)
theorem parseRev_eq (l : Lit) (rest : Word) :
    parseRev ((encLit l).reverse ++ rest) = some (l, rest) := by
  rw [rev_encLit]
  obtain ⟨s, k⟩ := l
  cases s <;> simp [parseRev]

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

-- Now the Cobham term implementing parseRev at the "consume one literal" level:
--   kU := leadOnes (proj 0)
--   u  := dropOnes (proj 0)   -- starts with false
--   v  := tail u              -- command starts: T (false sign) or F,T (true sign)
--   s  := decide (v.headD false = false)  (i.e. head bit is false → sign true)
--   rest := if s then (tail v).tail else tail v  ...  = if s then v.drop 2 else v.drop 1
-- Evaluating these in Cob we can use `fstOf`/`sndOf`-free helpers with projections/nthBit.
-- But for a full parser returning (Lit, Word) we need to encode Lit as a word for subsequent Cobham
-- filtering. Instead of an Option, we can work in "decoded-by-pairW" format.
-- This is getting long; record the pure parse lemma and the Cobham pieces exist (lead1, drop1, head).


def parseV2 : Cob := Cob.tail.comp [Cob.dropOnes.comp [.proj 0]]
def parseSignTrue : Cob := Cob.notT (Cob.headTrue.comp [parseV2])
def dropK (n : ℕ) (t : Cob) : Cob := Cob.comp Cob.dropN [Cob.constT (List.replicate n true), t]
def parseRest : Cob := Cob.iteT parseSignTrue (dropK 2 parseV2) (dropK 1 parseV2)

theorem drop1_rep (k : ℕ) (s : Word) :
    drop1 (List.replicate k true ++ (false :: s)) = false :: s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    show drop1 (true :: (List.replicate k true ++ false :: s)) = false :: s
    rw [drop1]; exact ih

-- Evaluate parseV2 directly at the target shape (encoded literal reversed)
theorem parseV2_encLit (s : Bool) (k : ℕ) (rest : Word) :
    parseV2.eval [(encLit (s,k)).reverse ++ rest] =
      (if s then false :: true :: rest else true :: rest) := by
  rw [rev_encLit]
  cases s
  · simp only [ite_false, Bool.false_eq_true, List.append_assoc]
    have h := drop1_rep k (true :: rest)
    unfold parseV2
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
      Cob.eval_dropOnes]
    rw [show List.replicate k true ++ ([false, true] ++ rest) = List.replicate k true ++ false :: (true :: rest) from rfl, h, Cob.eval_tail]
    rfl
  · simp only [ite_true, List.append_assoc]
    have h := drop1_rep k (false :: true :: rest)
    unfold parseV2
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
      Cob.eval_dropOnes]
    rw [show List.replicate k true ++ ([false, false, true] ++ rest) = List.replicate k true ++ false :: (false :: true :: rest) from rfl, h, Cob.eval_tail]
    rfl

theorem parseSignTrue_encLit (s : Bool) (k : ℕ) (rest : Word) :
    parseSignTrue.eval [(encLit (s,k)).reverse ++ rest] = bw s := by
  unfold parseSignTrue
  have h0 : (Cob.headTrue.comp [parseV2]).eval [(encLit (s,k)).reverse ++ rest] = bw (!s) := by
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_headTrue, parseV2_encLit]
    cases s <;> simp [bw]
  exact Cob.eval_notT (p := !s) h0 |>.trans (by cases s <;> simp [bw])

theorem parseRest_encLit (s : Bool) (k : ℕ) (rest : Word) :
    parseRest.eval [(encLit (s,k)).reverse ++ rest] = rest := by
  unfold parseRest
  rw [Cob.iteT, Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, Cob.eval_iteC, parseSignTrue_encLit]
  -- now if bw s = [] then (dropK 1 parseV2).eval ... else (dropK 2 parseV2).eval ...
  cases s
  · simp only [bw_false, ite_true]  -- false → dropK 1
    unfold dropK
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_dropN, Cob.eval_constT,
      List.length_replicate, parseV2_encLit false k rest]
    simp
  · simp only [bw_true, reduceCtorEq, ite_false]  -- true → dropK 2
    unfold dropK
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_dropN, Cob.eval_constT,
      List.length_replicate, parseV2_encLit true k rest]
    simp


theorem length_drop1_le (w : Word) : (drop1 w).length ≤ w.length := by
  cases w with
  | nil => simp [drop1]
  | cons b w =>
    cases b
    · simp [drop1]
    · simp only [drop1, List.length_cons]
      have ih := length_drop1_le w
      omega

/-- helper: a strict length drop after removing the `false` and the sign command bits. -/
theorem parseRev_rest_lt {w : Word} {l : Lit} {rest : Word}
    (h : parseRev w = some (l, rest)) : rest.length < w.length := by
  unfold parseRev at h
  dsimp only at h
  -- do case analysis by generalizing the equation on drop1 w
  generalize hd : drop1 w = u at h
  cases u with
  | nil => simp at h
  | cons b u =>
    cases b
    · -- false :: u
      cases u with
      | nil => simp at h
      | cons c v =>
        cases c
        · -- false :: false :: v
          cases v with
          | nil => simp at h
          | cons d v' =>
            cases d
            · simp at h
            · simp at h
              obtain ⟨_, rfl⟩ := h
              have hl := length_drop1_le w
              rw [hd] at hl
              simp only [List.length_cons] at hl
              omega
        · -- false :: true :: v
          cases v with
          | nil =>
            simp at h
            obtain ⟨_, rfl⟩ := h
            have hl := length_drop1_le w
            rw [hd] at hl
            have h2 : 2 ≤ w.length := by
              have h3 : (drop1 w).length = 2 := by rw [hd]; rfl
              omega
            -- goal: 0 < |w| (rest = [])
            simp at hl ⊢
            omega
          | cons e v2 =>
            cases e
            · simp at h
              obtain ⟨_, rfl⟩ := h
              have hl := length_drop1_le w
              rw [hd] at hl
              simp only [List.length_cons] at hl ⊢
              omega
            · simp at h
              obtain ⟨_, rfl⟩ := h
              have hl := length_drop1_le w
              rw [hd] at hl
              simp only [List.length_cons] at hl ⊢
              omega
    · simp at h


/-- Filter a reversed literal stream by dropping the literal `drop`. -/
def filterRev (drop : Lit) (w : Word) : Word :=
  if _h : w.length = 0 then [] else
    match _hparse : parseRev w with
    | some (l, rest) => (if l ≠ drop then (encLit l).reverse else []) ++ filterRev drop rest
    | none => w
termination_by w.length
decreasing_by
  have := parseRev_rest_lt _hparse
  omega

theorem filterRev_eq_aux (drop : Lit) (w : Word) :
    filterRev drop w =
      if _h : w.length = 0 then [] else
        match _hparse : parseRev w with
        | some (l, rest) => (if l ≠ drop then (encLit l).reverse else []) ++ filterRev drop rest
        | none => w := by
  rw [filterRev]

theorem filterRev_cons (drop : Lit) (l : Lit) (rest : Word) :
    filterRev drop ((encLit l).reverse ++ rest) =
      (if l ≠ drop then (encLit l).reverse else []) ++ filterRev drop rest := by
  rw [filterRev_eq_aux]
  have hne : ((encLit l).reverse ++ rest).length ≠ 0 := by
    have h1 : encLit l ≠ [] := by obtain ⟨s, k⟩ := l; cases s <;> simp [encLit]
    intro h
    simp [List.length_append] at h
    exact h1 h.1
  simp only [hne, dite_false]
  rw [parseRev_eq]


def litStream (L : List Lit) : Word := L.flatMap (fun l => (encLit l).reverse)

theorem filterRev_litStream (drop : Lit) (L : List Lit) :
    filterRev drop (litStream L) = litStream (L.filter (· ≠ drop)) := by
  induction L with
  | nil => simp [litStream, filterRev]
  | cons l L ih =>
    show filterRev drop ((encLit l).reverse ++ litStream L) = _
    rw [filterRev_cons drop l (litStream L), ih]
    simp only [litStream]
    by_cases h : l = drop
    · subst h
      simp
    · simp [h]

theorem filterRev_clause_reverse (drop : Lit) (C : Clause) :
    filterRev drop ((C.flatMap encLit).reverse) =
      ((C.filter (· ≠ drop)).flatMap encLit).reverse := by
  rw [rev_flatMap_encLit]
  have h := filterRev_litStream drop C.reverse
  simp only [litStream] at h
  rw [h, List.filter_reverse]
  -- goal: litStream ((C.filter ...).reverse) = ((C.filter ...).flatMap encLit).reverse
  have h2 := rev_flatMap_encLit (C.filter (· ≠ drop))
  -- h2 : (C.filter...).flatMap encLit).reverse = (C.filter...).reverse.flatMap (fun l => (encLit l).reverse)
  exact h2.symm


def cmdLenT : Cob := Cob.iteT parseSignTrue (Cob.constT [true,true,true]) (Cob.constT [true,true])

-- helper: lead1 (replicate k true ++ cmd) = k for cmd starting with false
theorem lead1_rep_false (k : ℕ) (s : Word) : lead1 (List.replicate k true ++ (false :: s)) = k := by
  induction k with
  | zero => simp [lead1]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    show lead1 (true :: (List.replicate k true ++ false :: s)) = k + 1
    rw [lead1]
    rw [ih]

example (s : Bool) (k : ℕ) (rest : Word) :
    lead1 ((encLit (s,k)).reverse ++ rest) = k := by
  rw [rev_encLit]
  cases s <;> simp only [ite_true, ite_false, Bool.false_eq_true, List.append_assoc]
  · -- false: replicate k true ++ [false,true] ++ rest
    rw [show List.replicate k true ++ ([false, true] ++ rest) = List.replicate k true ++ false :: (true :: rest) from rfl]
    exact lead1_rep_false k (true :: rest)
  · rw [show List.replicate k true ++ ([false, false, true] ++ rest) = List.replicate k true ++ false :: (false :: true :: rest) from rfl]
    exact lead1_rep_false k (false :: true :: rest)

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

theorem cmdLenT_eval (s : Bool) (k : ℕ) (rest : Word) :
    cmdLenT.eval [(encLit (s,k)).reverse ++ rest] = (if s then [true,true,true] else [true,true]) := by
  unfold cmdLenT
  rw [Cob.iteT, Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, Cob.eval_iteC, parseSignTrue_encLit]
  cases s <;> simp

theorem litLenT_eval (s : Bool) (k : ℕ) (rest : Word) :
    (Cob.comp Cob.concat [Cob.leadOnes.comp [.proj 0], cmdLenT]).eval [(encLit (s,k)).reverse ++ rest] =
      List.replicate k true ++ (if s then [true,true,true] else [true,true]) := by
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_concat]
  have h1 : (Cob.leadOnes.comp [.proj 0]).eval [(encLit (s,k)).reverse ++ rest] = List.replicate k true := by
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero]
    rw [Cob.eval_leadOnes, rev_encLit]
    cases s <;> simp only [ite_true, ite_false, Bool.false_eq_true, List.append_assoc]
    · rw [show List.replicate k true ++ ([false, true] ++ rest) = List.replicate k true ++ false :: (true :: rest) from rfl,
        lead1_rep_false k (true :: rest)]
    · rw [show List.replicate k true ++ ([false, false, true] ++ rest) = List.replicate k true ++ false :: (false :: true :: rest) from rfl,
        lead1_rep_false k (false :: true :: rest)]
  -- rewrite the eval_comp form
  have h1' : Cob.leadOnes.eval [(Cob.proj 0).eval [(encLit (s,k)).reverse ++ rest]] =
      List.replicate k true := by
    simpa only [Cob.eval_comp, List.map_cons, List.map_nil] using h1
  rw [h1', cmdLenT_eval]


theorem take_rep_append (k c : ℕ) (x : Word) :
    (List.replicate k true ++ x).take (k + c) = List.replicate k true ++ x.take c := by
  rw [show List.replicate k true ++ x = (List.replicate k true) ++ x from rfl]
  have h1 : (List.replicate k true ++ x).take (k + c) =
      (List.replicate k true ++ x).take k ++ ((List.replicate k true ++ x).drop k).take c := by
    rw [← List.take_add]
  rw [h1]
  have ht : (List.replicate k true ++ x).take k = List.replicate k true := by
    have := List.take_left (l₁ := List.replicate k true) (l₂ := x)
    simp
  have hd : (List.replicate k true ++ x).drop k = x := by
    have := List.drop_left (l₁ := List.replicate k true) (l₂ := x)
    simp
  rw [ht, hd]

def litLenTerm : Cob := Cob.comp Cob.concat [Cob.leadOnes.comp [.proj 0], cmdLenT]

theorem litLenTerm_eval (s : Bool) (k : ℕ) (rest : Word) :
    litLenTerm.eval [(encLit (s,k)).reverse ++ rest] =
      List.replicate k true ++ (if s then [true,true,true] else [true,true]) :=
  litLenT_eval s k rest

def litCodeT : Cob := takeLenT litLenTerm (.proj 0)
def litRestT : Cob := Cob.comp Cob.dropN [litLenTerm, .proj 0]

theorem litCodeT_eval (s : Bool) (k : ℕ) (rest : Word) :
    litCodeT.eval [(encLit (s,k)).reverse ++ rest] = (encLit (s,k)).reverse := by
  unfold litCodeT
  have h := takeLenT_eval litLenTerm (.proj 0) [(encLit (s,k)).reverse ++ rest]
      (List.replicate k true ++ (if s then [true,true,true] else [true,true]))
      ((encLit (s,k)).reverse ++ rest) (litLenTerm_eval s k rest) (by simp)
  rw [h]
  rw [rev_encLit]
  cases s <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · -- false
    rw [show (List.replicate k true ++ [false, true] ++ rest) =
        List.replicate k true ++ ([false, true] ++ rest) from by rw [List.append_assoc]]
    have hlen : (List.replicate k true ++ [true, true]).length = k + 2 := by simp
    rw [hlen, take_rep_append]
    simp
  · rw [show (List.replicate k true ++ [false, false, true] ++ rest) =
        List.replicate k true ++ ([false, false, true] ++ rest) from by rw [List.append_assoc]]
    have hlen : (List.replicate k true ++ [true, true, true]).length = k + 3 := by simp
    rw [hlen, take_rep_append]
    simp


theorem drop_rep_append (k : ℕ) (x : Word) (c : ℕ) :
    (List.replicate k true ++ x).drop (k + c) = x.drop c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    -- (true :: (replicate k true ++ x)).drop ((k+1)+c)
    rw [show (k+1)+c = (k+c)+1 by omega]
    -- drop (n+1) (true :: rest) = drop n rest
    show (List.replicate k true ++ x).drop (k + c) = x.drop c
    exact ih

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

theorem litRestT_eval (s : Bool) (k : ℕ) (rest : Word) :
    litRestT.eval [(encLit (s,k)).reverse ++ rest] = rest := by
  unfold litRestT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_dropN, litLenTerm_eval,
    Cob.eval_proj, List.getD_cons_zero]
  rw [rev_encLit]
  cases s <;> simp only [ite_true, ite_false, Bool.false_eq_true, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  · rw [show List.replicate k true ++ [false, true] ++ rest =
        List.replicate k true ++ ([false, true] ++ rest) from by rw [List.append_assoc]]
    rw [show k + (0 + 1 + 1) = k + 2 by omega]
    rw [drop_rep_append]
    simp
  · rw [show List.replicate k true ++ [false, false, true] ++ rest =
        List.replicate k true ++ ([false, false, true] ++ rest) from by rw [List.append_assoc]]
    rw [show k + (0 + 1 + 1 + 1) = k + 3 by omega]
    rw [drop_rep_append]
    simp


theorem encLit_true_third_getD (j : ℕ) : (encLit (true, j)).getD 2 false = false := by
  simp [encLit]

theorem encLit_false_third_getD (k : ℕ) (hk : 1 ≤ k) : (encLit (false, k)).getD 2 false = true := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp [encLit]

theorem encLit_inj {s b : Bool} {k j : ℕ} (h : encLit (s,k) = encLit (b,j)) : s = b ∧ k = j := by
  cases s <;> cases b
  · simp only [encLit, Bool.false_eq_true, ite_false] at h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hlen
    exact ⟨rfl, by omega⟩
  · have hlen := congrArg List.length h
    simp only [encLit, ite_true, ite_false, Bool.false_eq_true, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate] at hlen
    have hk : 1 ≤ k := by omega
    have hbit := congrArg (fun l => l.getD 2 false) h
    rw [show (encLit (false,k)).getD 2 false = true from encLit_false_third_getD k hk,
      show (encLit (true,j)).getD 2 false = false from encLit_true_third_getD j] at hbit
    exact absurd hbit (by simp)
  · have hlen := congrArg List.length h
    simp only [encLit, ite_true, ite_false, Bool.false_eq_true, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate] at hlen
    have hj : 1 ≤ j := by omega
    have hbit := congrArg (fun l => l.getD 2 false) h
    rw [show (encLit (true,k)).getD 2 false = false from encLit_true_third_getD k,
      show (encLit (false,j)).getD 2 false = true from encLit_false_third_getD j hj] at hbit
    exact absurd hbit (by simp)
  · simp only [encLit, ite_true] at h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hlen
    exact ⟨rfl, by omega⟩


end Complexity
