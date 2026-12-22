/-
**A Cobham substring test on binary words.**

`isPrefixOfT u w` decides whether the value of `u` is a prefix of the value of `w` (via
`takeLenT` and `Cob.eqW`), and `occursT` folds the prefix test over the suffixes of a word with
`Cob.bRec`:

* `isPrefixOfT_eval : isPrefixOfT.eval [u, w] = bw (decide (w.take u.length = u))`;
* `Occurs u w := ∃ k ≤ w.length, (w.drop k).take u.length = u` and
  `occursT_eval : occursT.eval (w :: u :: rest) = bw (decide (Occurs u w))`.

This is the substring primitive needed by the Cobham resolution checker to test whether a proof
line (a clause code) occurs in the decoded formula's clause code.
-/

import Start.CobhamDecode
import Start.CobhamCond
import Start.BinArith
namespace Complexity
open Complexity
open Complexity.Sat

def isPrefixOfT (u w : Cob) : Cob := Cob.eqW (takeLenT u w) u

theorem isPrefixOfT_eval (u w : Cob) (args : List Word) (a b : Word)
    (hu : u.eval args = a) (hw : w.eval args = b) :
    (isPrefixOfT u w).eval args = bw (decide (b.take a.length = a)) := by
  unfold isPrefixOfT
  rw [Cob.eval_eqW, hu, takeLenT_eval u w args a b hu hw]

def occursStep (b : Bool) : Cob :=
  Cob.orT (isPrefixOfT (.proj 2) (.comp (.app b) [.proj 0])) (.proj 1)

/-- The empty-pattern base: true iff rest[0] (the pattern) is empty. -/
def occursBase : Cob := Cob.eqW (.proj 0) .empty

def occursT : Cob :=
  Cob.bRec occursBase (occursStep false) (occursStep true) (Cob.constT [true])

def Occurs (u w : Word) : Prop := ∃ k ≤ w.length, (w.drop k).take u.length = u

instance (u w : Word) : Decidable (Occurs u w) := by
  unfold Occurs; infer_instance

theorem occurs_cons (b : Bool) (x u : Word) :
    Occurs u (b :: x) ↔ ((b :: x).take u.length = u) ∨ Occurs u x := by
  unfold Occurs
  constructor
  · rintro ⟨k, hk, h⟩
    cases k with
    | zero => left; simpa using h
    | succ j => right; refine ⟨j, by simp at hk; omega, ?_⟩; simpa using h
  · rintro (h | ⟨k, hk, h⟩)
    · exact ⟨0, by simp, h⟩
    · refine ⟨k+1, by simp; omega, ?_⟩; simpa using h

theorem occursT_step_eval (b : Bool) (u : Word) (x : Word) (rest : List Word) :
    (occursStep b).eval (x :: bw (decide (Occurs u x)) :: u :: rest) =
      bw (decide (Occurs u (b :: x))) := by
  unfold occursStep
  have h1 : (isPrefixOfT (.proj 2) ((Cob.app b).comp [Cob.proj 0])).eval
      (x :: bw (decide (Occurs u x)) :: u :: rest) =
      bw (decide ((b :: x).take u.length = u)) := by
    have := isPrefixOfT_eval (.proj 2) ((Cob.app b).comp [Cob.proj 0])
      (x :: bw (decide (Occurs u x)) :: u :: rest) u (b :: x)
      (by simp) (by simp [Cob.eval_comp, Cob.eval_app])
    simpa using this
  have h2 : (Cob.proj 1 : Cob).eval (x :: bw (decide (Occurs u x)) :: u :: rest) =
      bw (decide (Occurs u x)) := by
    rw [Cob.eval_proj]; simp
  rw [Cob.eval_orT h1 h2]
  by_cases hA : (b :: x).take u.length = u <;> by_cases hB : Occurs u x
  · have h : Occurs u (b :: x) := (occurs_cons b x u).2 (Or.inl hA)
    simp [bw, hA, hB, h]
  · have h : Occurs u (b :: x) := (occurs_cons b x u).2 (Or.inl hA)
    simp [bw, hA, hB, h]
  · have h : Occurs u (b :: x) := (occurs_cons b x u).2 (Or.inr hB)
    simp [bw, hA, hB, h]
  · have h : ¬ Occurs u (b :: x) := fun hh => by
      rcases (occurs_cons b x u).1 hh with hA' | hB'
      · exact hA hA'
      · exact hB hB'
    simp [bw, hA, hB, h]

theorem take1_decide (P : Prop) [Decidable P] : (bw (decide P)).take 1 = bw (decide P) := by
  dsimp [bw]
  by_cases h : P <;> simp [h]

theorem occursT_eval (u : Word) : ∀ (w : Word) (rest : List Word),
    occursT.eval (w :: u :: rest) = bw (decide (Occurs u w)) := by
  intro w
  induction w with
  | nil =>
    intro rest
    -- occursT.eval ([] :: u :: rest) = occursBase.eval (u :: rest)
    simp only [occursT, Cob.eval_bRec_nil, occursBase, Cob.eval_eqW, Cob.eval_proj, Cob.eval_empty]
    -- goal: bw (decide ((u :: rest).getD 0 [] = [])) = bw (decide (Occurs u []))
    simp only [List.getD_cons_zero]
    congr 1
    by_cases hu : u = []
    · subst hu
      have hP : Occurs [] [] := ⟨0, by simp, by simp⟩
      simp [hP]
    · have hP : ¬ Occurs u [] := by
        rintro ⟨k, hk, h⟩
        have hk0 : k = 0 := by simpa using hk
        subst hk0
        simp at h
        exact hu h
      have hne : decide (u = ([] : Word)) = false := decide_eq_false hu
      rw [hne, show decide (Occurs u []) = false from decide_eq_false hP]
  | cons b x ih =>
    intro rest
    -- unfold occursT and rewrite one bRec step
    show (Cob.bRec occursBase (occursStep false) (occursStep true) (Cob.constT [true])).eval
        ((b :: x) :: u :: rest) = bw (decide (Occurs u (b :: x)))
    rw [Cob.eval_bRec_cons]
    simp only [Cob.eval_constT]
    have hlen : ([true] : Word).length = 1 := rfl
    rw [hlen]
    have hrec : (Cob.bRec occursBase (occursStep false) (occursStep true) (Cob.constT [true])).eval
        (x :: u :: rest) = bw (decide (Occurs u x)) := ih rest
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      rw [hrec, occursT_step_eval false u x rest, take1_decide]
    · simp only [ite_true]
      rw [hrec, occursT_step_eval true u x rest, take1_decide]

end Complexity
