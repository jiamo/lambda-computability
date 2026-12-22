/-
**Length bounds for resolution derivations.**

For a tree-like resolution derivation `d : Deriv F C` with all clauses of `F` of length at most
`M`, every node clause has length at most `d.size * M` (`deriv_size_len`) and so does every line
of `d.toLines` (`toLines_clause_len`).  Together with
`decode_clause_len` (clauses of `decode x` have length at most `|x|`) this bounds the size of
resolution derivations relative to the input.
-/

import Start.CobhamDecode
import Start.CobhamSubstring
import Start.ResolutionDagCheck
namespace Complexity
open Complexity
open Complexity.Sat

theorem resolvent_len (k : ℕ) (C D : Clause) :
    (Sat.resolvent k C D).length ≤ C.length + D.length := by
  unfold Sat.resolvent
  rw [List.length_append]
  have h1 := List.length_filter_le (fun l : Lit => l ≠ (true, k)) C
  have h2 := List.length_filter_le (fun l : Lit => l ≠ (false, k)) D
  -- h1, h2 are about `l.filter p` where p is the function `l ≠ ...`; the goal has `decide (...)`
  -- which is definitionally equal? try exact
  exact Nat.add_le_add h1 h2


theorem deriv_size_len {F : Cnf} {C : Clause} (d : Deriv F C) (M : ℕ)
    (hM : ∀ D ∈ F, D.length ≤ M) :
    C.length ≤ d.size * M := by
  induction d with
  | ax hC =>
    simp only [Deriv.size]
    exact le_trans (hM _ hC) (by simp)
  | @res C' D' k d1 d2 h1 h2 ih1 ih2 =>
    simp only [Deriv.size]
    have hlen := resolvent_len k C' D'
    have hm : (d1.size + d2.size + 1) * M = d1.size * M + d2.size * M + M := by ring
    rw [hm]
    omega


/-- Every clause of `decode x` has length at most `|x|` (from the decoder invariants). -/
theorem decode_clause_len {x : Word} {C : Clause} (h : C ∈ decode x) : C.length ≤ x.length := by
  have h1 : C ∈ (drunFrom dinit x).done := h
  have := inv_done_clause_len x C h1
  simpa [drun] using this

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

/-- Every line of `d.toLines` has length ≤ `d.size * M` when all clauses of `F` have length ≤ M. -/
theorem toLines_clause_len {F : Cnf} {C : Clause} (d : Deriv F C) (M : ℕ)
    (hM : ∀ D ∈ F, D.length ≤ M) :
    ∀ D ∈ Deriv.toLines d, D.length ≤ d.size * M := by
  intro D hD
  -- Use the general fact: any clause in toLines is a clause derived by a subderivation with smaller size;
  -- we prove by induction on d.
  induction d with
  | ax hC =>
    simp only [Deriv.toLines, List.mem_singleton] at hD
    subst hD
    simp only [Deriv.size]
    exact le_trans (hM _ hC) (by simp)
  | @res C' D' k d1 d2 h1 h2 ih1 ih2 =>
    simp only [Deriv.toLines, List.mem_append, List.mem_singleton] at hD
    rcases hD with (hD | hD) | rfl
    · have h := ih1 hD
      simp only [Deriv.size]
      have hle : d1.size * M ≤ (d1.size + d2.size + 1) * M := by
        rw [show (d1.size + d2.size + 1) * M = d1.size * M + d2.size * M + M by ring]; omega
      exact le_trans h hle
    · have h := ih2 hD
      simp only [Deriv.size]
      have hle : d2.size * M ≤ (d1.size + d2.size + 1) * M := by
        rw [show (d1.size + d2.size + 1) * M = d1.size * M + d2.size * M + M by ring]; omega
      exact le_trans h hle
    · simp only [Deriv.size]
      have hlen := resolvent_len k C' D'
      have h1' := deriv_size_len d1 M hM
      have h2' := deriv_size_len d2 M hM
      have hm : (d1.size + d2.size + 1) * M = d1.size * M + d2.size * M + M := by ring
      rw [hm]; omega

end Complexity
