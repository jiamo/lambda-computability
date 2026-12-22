/-
**A tree certificate for resolution refutations, and its length bound.**

`Start/ResolutionLength.lean` bounds the sizes of derivation nodes; this module encodes a
derivation tree `d : Deriv F C` as a prefix-free word `encDeriv d` (axiom nodes carry the clause
code in a length-prefixed field; resolution nodes carry the unary pivot and the `pairW` of the two
child codes) and proves:

* `deriv_lit_mem` — every literal of a derived clause comes from a clause of `F`;
* `deriv_pivot_lt` — pivot indices stay below `|x|` when `F = decode x`;
* `encDeriv_le_weight : (encDeriv d).length ≤ 2·weight d·treeBound x` — a linear-in-tree-size,
  quadratic-in-`|x|` bound (unbalanced weight `weight (ax) = 1`,
  `weight (res d1 d2) = 2·weight d1 + weight d2 + 1`).

This is the bound the certificate in `resolution_checker` needs: the tree code has length
`O(d.size·(|x|+1)^2)`.
-/

import Start.CobhamDecode
import Start.CobhamSubstring
import Start.ResolutionDagCheck
import Start.ResolutionLength
namespace Complexity
open Complexity
open Complexity.Sat

def encDeriv {F : Cnf} : {C : Clause} → Deriv F C → Word
  | _, .ax (C := C) _ => [false] ++ encField (encClause C)
  | _, .res (C := C) (D := D) k d1 d2 _ _ =>
      [true] ++ encField (List.replicate k true) ++ pairW (encDeriv d1) (encDeriv d2)

/-- Unbalanced tree weight: `ax` has weight 1, `res d1 d2` weighs `2·w d1 + w d2 + 1`. -/
def Deriv.weight {F : Cnf} : {C : Clause} → Deriv F C → ℕ
  | _, .ax _ => 1
  | _, .res _ d1 d2 _ _ => 2 * Deriv.weight d1 + Deriv.weight d2 + 1

theorem encClause_len_decode (x : Word) {C : Clause} (hC : C ∈ decode x) :
    (encClause C).length ≤ (x.length + 2) ^ 2 := by
  have hidx : ∀ l ∈ C, l.2 < x.length := fun l hl => decode_bounded x C hC l hl
  have h := encClause_length_bound C x.length hidx
  have hlen := decode_clause_len hC
  have h2 : 3 + C.length * (x.length + 2) ≤ 3 + x.length * (x.length + 2) := by nlinarith
  have h3 : 3 + x.length * (x.length + 2) ≤ (x.length + 2) ^ 2 := by nlinarith [sq_nonneg (x.length : ℤ)]
  exact le_trans h (le_trans h2 h3)

theorem deriv_lit_mem {F : Cnf} {C : Clause} (d : Deriv F C) {l : Lit} (hl : l ∈ C) :
    ∃ F0 ∈ F, l ∈ F0 := by
  induction d with
  | @ax A hA => exact ⟨A, hA, hl⟩
  | @res A B k d1 d2 h1 h2 ih1 ih2 =>
    have hmem : l ∈ A.filter (· ≠ (true, k)) ∨ l ∈ B.filter (· ≠ (false, k)) := by
      simpa [Sat.resolvent] using hl
    rcases hmem with h | h
    · exact ih1 (List.mem_filter.mp h).1
    · exact ih2 (List.mem_filter.mp h).1

theorem deriv_pivot_lt {F : Cnf} {C : Clause} (d : Deriv F C) (x : Word) (hF : F = decode x)
    {k : ℕ} (hk : (true, k) ∈ C) : k < x.length := by
  obtain ⟨F0, hF0, hl⟩ := deriv_lit_mem d hk
  rw [hF] at hF0
  exact decode_bounded x F0 hF0 (true, k) hl

/-- Bound constant `B = 2·(|x|+2)^2 + 3·(|x|+3)`. -/
abbrev treeBound (x : Word) : ℕ := 2 * (x.length + 2) ^ 2 + 3 * (x.length + 3)

theorem encDeriv_le_weight {F : Cnf} {C : Clause} (d : Deriv F C) (x : Word) (hF : F = decode x) :
    (encDeriv d).length ≤ 2 * Deriv.weight d * treeBound x := by
  induction d with
  | @ax C' hC =>
    simp only [encDeriv, Deriv.weight, List.length_append, List.length_cons, List.length_nil,
      length_encField]
    have hc : C' ∈ decode x := by rw [← hF]; exact hC
    have := encClause_len_decode x hc
    simp only [treeBound]; omega
  | @res C' D' k d1 d2 h1 h2 ih1 ih2 =>
    simp only [encDeriv, Deriv.weight]
    rw [List.length_append, List.length_append, List.length_cons, List.length_nil,
      length_encField, length_pairW, List.length_replicate]
    have hk : k < x.length := deriv_pivot_lt d1 x hF h1
    have hB : 2 * k + 2 ≤ treeBound x := by
      simp only [treeBound]; nlinarith
    -- goal: 1 + (2k+1) + (2|d1|+2+|d2|) ≤ 2*(2w1+w2+1)*B
    nlinarith [ih1, ih2, hB, Nat.zero_le (Deriv.weight d1), Nat.zero_le (Deriv.weight d2)]

end Complexity
