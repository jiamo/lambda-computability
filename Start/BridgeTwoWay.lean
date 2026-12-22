import Start.TwoWayMain
import Start.TwoWayExplicitFamily
import Start.TwoWayPolynomialBound
import Start.OneWayLivenessMain
import Start.StarHeightMain

/-!
# Two-way automata (absorbed, family 129) ↔ regular languages and star height (bridge)

This library's own module (not absorbed).  The absorbed theorem
`OneWayLiveness.main_theorem` says that the one-way liveness language `OWL h` over the alphabet
`BRel (Fin h)` is recognized by a one-way nondeterministic machine with `h + 3` states, while every
two-way deterministic machine for it needs `2 ^ ((h - 2) / 31) ≤ 4 (s + 2)²` states.

Here `OWL h` is placed among the regular languages of the star-height part:

* `OneWayLiveness.owlDFA`: a one-way deterministic automaton for `OWL h` whose states are the
  relations `BRel (Fin h)` (the product of the letters read so far);
* `OneWayLiveness.owl_isRegular`: `OWL h` is a regular language in Mathlib's sense;
* `OneWayLiveness.owl_height_le_three`: by the absorbed `GeneralizedStarHeight.main`, it has
  generalized star height at most three;
* `OneWayLiveness.owl_regular_but_two_way_expensive`: the two facts side by side, so that the
  state lower bound is a statement about a regular language.
-/

namespace OneWayLiveness

open BRel

variable (h : ℕ)

/-- The one-way deterministic automaton for `OWL h`: the state is the product of the letters
read so far, and a state is accepting when the relation is nonempty. -/
def owlDFA : DFA (Alphabet h) (BRel (Fin h)) where
  step s a := s * a
  start := 1
  accept := {r | ∃ x y, r.holds x y}

theorem owlDFA_evalFrom (s : BRel (Fin h)) (w : List (Alphabet h)) :
    (owlDFA h).evalFrom s w = s * w.prod := by
  induction w generalizing s with
  | nil => simp [DFA.evalFrom]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih, List.prod_cons]
    exact mul_assoc s a w.prod

/-- `OWL h` as a `Language` (the upstream set of words, unchanged). -/
def owlLang : Language (Alphabet h) := OWL h

theorem mem_owlLang (w : List (Alphabet h)) : w ∈ owlLang h ↔ BRel.live w := Iff.rfl

theorem owlDFA_accepts : (owlDFA h).accepts = owlLang h := by
  ext w
  rw [DFA.mem_accepts, DFA.eval, owlDFA_evalFrom]
  change (∃ x y, ((1 : BRel (Fin h)) * w.prod).holds x y) ↔ BRel.live w
  rw [one_mul]
  rfl

/-- `OWL h` is a regular language. -/
theorem owl_isRegular : (owlLang h).IsRegular := by
  have : Fintype (BRel (Fin h)) := Fintype.ofFinite _
  exact ⟨BRel (Fin h), inferInstance, owlDFA h, owlDFA_accepts h⟩

/-- `OWL h` has generalized star height at most three. -/
theorem owl_height_le_three :
    GeneralizedStarHeight.HasHeightAtMost (owlLang h) 3 :=
  GeneralizedStarHeight.main _ (owl_isRegular h)

/-- `OWL h` is regular, of generalized star height at most three, and every two-way
deterministic automaton recognizing it with `s` states satisfies `2 ^ ((h - 2) / 31) ≤ 4 (s + 2)²`
(accepting or rejecting form). -/
theorem owl_regular_but_two_way_expensive (hh : 2 ≤ h) :
    (owlLang h).IsRegular ∧ GeneralizedStarHeight.HasHeightAtMost (owlLang h) 3 ∧
      ∀ (positive : Bool) (s : ℕ) (D : DMachine (Alphabet h) s), D.Recognizes positive (OWL h) →
        2 ^ ((h - 2) / 31) ≤ 4 * (s + if positive then 2 else 1) ^ 2 :=
  ⟨owl_isRegular h, owl_height_le_three h, (main_theorem h hh).2⟩

end OneWayLiveness
