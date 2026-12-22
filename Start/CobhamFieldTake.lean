/-
**Length-prefixed fields and a Cobham field extractor.**

A word is written in a length-prefixed field format `encField w = 1^{|w|} 0 w`.  This module
proves that the leading-ones counter `lead1` recovers the length, and builds a Cobham term
`firstFieldT` that extracts the content `w` of the first field of its input.  This is a small
piece of the Cobham implementation of the resolution checker: the decoder state is encoded as a
concatenation of such fields.
-/

import Start.CobhamRange
import Start.CobhamBlock
import Start.CobhamPin
namespace Complexity
open Complexity

def encField (w : Word) : Word := List.replicate w.length true ++ (false :: w)

theorem lead1_encField (w : Word) : lead1 (encField w) = w.length := by
  unfold encField
  have h : ∀ k (s : Word), lead1 (List.replicate k true ++ (false :: s)) = k := by
    intro k; induction k with
    | zero => intro s; simp [lead1]
    | succ k ih =>
      intro s; rw [List.replicate_succ, List.cons_append]
      show lead1 (true :: (List.replicate k true ++ (false :: s))) = k + 1
      rw [lead1, ih s]
  exact h w.length w

theorem drop1_encField (w : Word) : drop1 (encField w) = false :: w := by
  unfold encField
  have h : ∀ k (s : Word), drop1 (List.replicate k true ++ (false :: s)) = false :: s := by
    intro k; induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s; rw [List.replicate_succ, List.cons_append]
      show drop1 (true :: (List.replicate k true ++ (false :: s))) = false :: s
      rw [drop1]; exact ih s
  exact h w.length w

def onesOf (t : Cob) : Cob := .comp .smash [t, Cob.trueC]
theorem eval_onesOf (t : Cob) (args : List Word) (w : Word) (hw : t.eval args = w) :
    (onesOf t).eval args = List.replicate w.length true := by
  simp [onesOf, Cob.eval_comp, Cob.eval_smash, Cob.eval_trueC, hw]

def takeLenT (u : Cob) (w : Cob) : Cob :=
  .comp Cob.revTerm [.comp Cob.dropN [.comp Cob.dropN [u, onesOf w], .comp Cob.revTerm [w]]]

theorem takeLenT_eval (u w : Cob) (args : List Word) (x y : Word) (hx : u.eval args = x)
    (hy : w.eval args = y) :
    (takeLenT u w).eval args = y.take x.length := by
  have key : (y.reverse.drop (y.length - x.length)).reverse = y.take x.length := by
    have h := List.rdrop_eq_reverse_drop_reverse (l := y) (n := y.length - x.length)
    rw [← h]
    apply List.ext_getElem
    · simp [List.rdrop]; omega
    · intro i hi hj; simp [List.rdrop]
  simp [takeLenT, Cob.eval_comp, Cob.eval_dropN, Cob.eval_revTerm, eval_onesOf, hx, hy, key]

/-- `parseFieldT x` returns the content of the first length-prefixed field of the word `x.eval args`
and, as second component, the remainder after that field.  We package the content extraction as
`firstFieldT x` (with x supplied as the current argument word via `Cob.proj`). -/
def firstFieldT : Cob :=
  let x : Cob := .proj 0
  let n := .comp Cob.leadOnes [x]
  let v := .comp Cob.tail [.comp Cob.dropOnes [x]]
  takeLenT n v

theorem firstFieldT_eval (w : Word) (rest : List Word) :
    firstFieldT.eval (encField w :: rest) = w := by
  have h1 : (Cob.leadOnes.comp [Cob.proj 0]).eval (encField w :: rest) = List.replicate w.length true := by
    simp [Cob.eval_leadOnes, lead1_encField]
  have hv : (Cob.tail.comp [Cob.dropOnes.comp [Cob.proj 0]]).eval (encField w :: rest) = w := by
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_dropOnes, Cob.eval_tail,
      Cob.eval_proj, List.getD_cons_zero]
    rw [drop1_encField]; rfl
  unfold firstFieldT
  rw [takeLenT_eval _ _ _ _ _ h1 hv]
  simp


/-- Cobham term: the remainder after the first length-prefixed field of the input word. -/
def restFieldT : Cob :=
  let x : Cob := .proj 0
  let n := .comp Cob.leadOnes [x]
  let v := .comp Cob.tail [.comp Cob.dropOnes [x]]
  .comp Cob.dropN [n, v]

theorem restFieldT_eval (w : Word) :
    restFieldT.eval [encField w] = [] := by
  unfold restFieldT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
    Cob.eval_leadOnes, lead1_encField, Cob.eval_tail, Cob.eval_dropOnes, drop1_encField,
    List.tail_cons, Cob.eval_dropN, List.length_replicate]
  simp

theorem lead1_concat (w r : Word) :
    lead1 (encField w ++ r) = w.length := by
  have : encField w ++ r = List.replicate w.length true ++ (false :: (w ++ r)) := by
    simp only [encField, List.append_assoc, List.cons_append]
  rw [this]
  have h : ∀ k (s : Word), lead1 (List.replicate k true ++ (false :: s)) = k := by
    intro k; induction k with
    | zero => intro s; simp [lead1]
    | succ k ih =>
      intro s; rw [List.replicate_succ, List.cons_append]
      show lead1 (true :: (List.replicate k true ++ (false :: s))) = k + 1
      rw [lead1, ih s]
  exact h w.length _

theorem drop1_concat (w r : Word) : drop1 (encField w ++ r) = false :: (w ++ r) := by
  have : encField w ++ r = List.replicate w.length true ++ (false :: (w ++ r)) := by
    simp only [encField, List.append_assoc, List.cons_append]
  rw [this]
  have h : ∀ k (s : Word), drop1 (List.replicate k true ++ (false :: s)) = false :: s := by
    intro k; induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s; rw [List.replicate_succ, List.cons_append]
      show drop1 (true :: (List.replicate k true ++ (false :: s))) = false :: s
      rw [drop1]; exact ih s
  exact h w.length _

theorem restFieldT_eval_concat (w r : Word) :
    restFieldT.eval [encField w ++ r] = r := by
  unfold restFieldT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
    Cob.eval_leadOnes, lead1_concat, Cob.eval_dropOnes, Cob.eval_tail, drop1_concat,
    Cob.eval_dropN, List.length_replicate, List.tail_cons]
  simp


theorem firstFieldT_eval_concat (w r : Word) :
    firstFieldT.eval [encField w ++ r] = w := by
  have h := takeLenT_eval
    (.comp Cob.leadOnes [.proj 0])
    (.comp Cob.tail [.comp Cob.dropOnes [.proj 0]])
    [encField w ++ r]
    (List.replicate w.length true) (w ++ r)
    (by simp [Cob.eval_leadOnes, lead1_concat])
    (by simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj,
      List.getD_cons_zero, Cob.eval_dropOnes, Cob.eval_tail, drop1_concat, List.tail_cons])
  unfold firstFieldT
  rw [h]
  simp

/-- A term that extracts the second field of a two-field concatenation. -/
def secondFieldT : Cob := .comp firstFieldT [.comp restFieldT [.proj 0]]

theorem secondFieldT_eval (w1 w2 r : Word) :
    secondFieldT.eval [encField w1 ++ encField w2 ++ r] = w2 := by
  simp only [secondFieldT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj,
    List.getD_cons_zero]
  have hrest : restFieldT.eval [encField w1 ++ encField w2 ++ r] = encField w2 ++ r := by
    have := restFieldT_eval_concat w1 (encField w2 ++ r)
    simpa [List.append_assoc] using this
  rw [hrest]
  exact firstFieldT_eval_concat w2 r

/-- Term extracting the third field of a three-field concatenation. -/
def thirdFieldT : Cob :=
  .comp firstFieldT [.comp restFieldT [.comp restFieldT [.proj 0]]]

theorem thirdFieldT_eval (w1 w2 w3 r : Word) :
    thirdFieldT.eval [encField w1 ++ encField w2 ++ encField w3 ++ r] = w3 := by
  have ha : restFieldT.eval [encField w1 ++ encField w2 ++ encField w3 ++ r] =
      encField w2 ++ encField w3 ++ r := by
    have := restFieldT_eval_concat w1 (encField w2 ++ encField w3 ++ r)
    simpa [List.append_assoc] using this
  have hb : restFieldT.eval [encField w2 ++ encField w3 ++ r] = encField w3 ++ r := by
    have := restFieldT_eval_concat w2 (encField w3 ++ r)
    simpa [List.append_assoc] using this
  simp only [thirdFieldT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj,
    List.getD_cons_zero]
  have : firstFieldT.eval [restFieldT.eval [restFieldT.eval
      [encField w1 ++ encField w2 ++ encField w3 ++ r]]] = w3 := by
    rw [ha, hb]; exact firstFieldT_eval_concat w3 r
  exact this

end Complexity
