import Start.SingleFoldMain
import Start.HaltingComplete
import Start.NormalizationUndecidable

/-!
# Single-fold Diophantine representations ↔ λ-computability (bridge)

This library's own module (not absorbed).  It connects the absorbed theorem
`SingleFold.main` (openai/math, family 242: every recursively enumerable subset of `ℕⁿ`, `n ≥ 1`,
is the projection of the zero set of an integer polynomial whose witness is unique) with the
untyped λ-calculus of this library.

* `Lambda.Diophantine.rePred_singleFold`: every r.e. predicate on `ℕ` is single-fold
  Diophantine (one parameter, `m ≥ 1` unknowns, at most one witness for every parameter).
* `Lambda.Diophantine.hasNormalForm_diophantine`: there is one integer polynomial `P` such that a
  λ-term `t` has a β-normal form exactly when `P(⌜t⌝, w) = 0` has a solution `w` in natural
  numbers, and that solution is then unique.
* `Lambda.Diophantine.hilbert_tenth`: Hilbert's tenth problem, in the single-fold form: there is
  an integer polynomial `P(a, w)` for which "`P(a, w) = 0` has a solution `w`" is not a computable
  predicate of `a`, although every `a` has at most one solution.
-/

namespace Lambda
namespace Diophantine

open SingleFold

/-- Natural zeros of `P` at the parameter `a` (one parameter, `m` unknowns). -/
def Solvable {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℕ) : Prop :=
  ∃ w : Fin m → ℕ, evalNat P (fun _ => a) w = 0

/-- `P` has at most one natural zero at every parameter. -/
def SingleFoldAt {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) : Prop :=
  ∀ a (w v : Fin m → ℕ), evalNat P (fun _ => a) w = 0 → evalNat P (fun _ => a) v = 0 → w = v

theorem rePred_comp_zero {p : ℕ → Prop} (hp : REPred p) :
    REPred (fun x : Fin 1 → ℕ => x ∈ {x : Fin 1 → ℕ | p (x 0)}) := by
  have hf : Computable (fun x : Fin 1 → ℕ => x 0) :=
    (Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 1))).to_comp
  exact Partrec.comp hp hf

/-- Every r.e. predicate on `ℕ` is single-fold Diophantine. -/
theorem rePred_singleFold {p : ℕ → Prop} (hp : REPred p) :
    ∃ m, 1 ≤ m ∧ ∃ P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ,
      (∀ a, p a ↔ Solvable P a) ∧ SingleFoldAt P := by
  obtain ⟨m, hm, P, hP⟩ := SingleFold.main 1 le_rfl {x | p (x 0)} (rePred_comp_zero hp)
  refine ⟨m, hm, P, fun a => (hP (fun _ => a)).1, fun a => (hP (fun _ => a)).2⟩

/-- The Matiyasevich–Robinson–Davis–Putnam theorem for predicates on `ℕ`, as a corollary. -/
theorem rePred_diophantine {p : ℕ → Prop} (hp : REPred p) :
    ∃ m, ∃ P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ, ∀ a, p a ↔ Solvable P a := by
  obtain ⟨m, -, P, h, -⟩ := rePred_singleFold hp
  exact ⟨m, P, h⟩

/-- β-normalization of λ-terms is single-fold Diophantine in the code of the term. -/
theorem hasNormalForm_diophantine :
    ∃ m, ∃ P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ,
      (∀ t : Lambda, HasNormalForm t ↔ Solvable P (Lambda.encode t)) ∧ SingleFoldAt P := by
  obtain ⟨m, -, P, h, hu⟩ := rePred_singleFold rePred_codeHasNormalForm
  exact ⟨m, P, fun t => (codeHasNormalForm_encode t).symm.trans (h _), hu⟩

/-- **Hilbert's tenth problem** (single-fold form): one integer polynomial `P(a, w)` whose
solvability in natural numbers is not a computable predicate of the parameter `a`, although
every parameter has at most one solution. -/
theorem hilbert_tenth :
    ∃ m, ∃ P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ,
      ¬ ComputablePred (Solvable P) ∧ SingleFoldAt P := by
  obtain ⟨m, -, P, h, hu⟩ := rePred_singleFold rePred_codeHasNormalForm
  refine ⟨m, P, fun hc => not_computablePred_codeHasNormalForm ?_, hu⟩
  have : CodeHasNormalForm = Solvable P := funext fun a => propext (h a)
  rw [this]
  exact hc

end Diophantine
end Lambda
