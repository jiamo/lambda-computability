/-
**Size bounds for the decoded state encoding.**

The `Cob.bRec` evaluation of the CNF decoder needs the encoded state `encSt (drunFrom dinit u)` to
fit in its bound word.  This module tracks, along `drunFrom dinit u` with `n = |u|`, the number
of clauses (`done.length ≤ n`), the lengths and literal indices of the clauses, and proves the
polynomial bound `|encSt (drunFrom dinit u)| ≤ 100 · (n + 1)^3`.
-/

import Start.CobhamStateStep
import Start.CobhamCond
import Start.BinArith
namespace Complexity

open Complexity
open Complexity.Sat

theorem inv_done_len : ∀ (u : Word), (drunFrom dinit u).done.length ≤ u.length := by
  intro u
  induction u with
  | nil => simp [drunFrom, dinit]
  | cons b x ih =>
    simp only [drunFrom_cons, List.length_cons]
    set d0 := drunFrom dinit x
    cases hp : d0.phase <;> cases b <;> simp [dstep, hp] <;> omega

theorem inv_cur_len : ∀ (u : Word), (drunFrom dinit u).cur.length ≤ u.length := by
  intro u
  induction u with
  | nil => simp [drunFrom, dinit]
  | cons b x ih =>
    simp only [drunFrom_cons, List.length_cons]
    have ih' : (drunFrom dinit x).cur.length ≤ x.length := ih
    cases hp : (drunFrom dinit x).phase <;> cases b <;> simp [dstep, hp] <;> omega

theorem inv_ticks : ∀ (u : Word), (drunFrom dinit u).ticks ≤ u.length := by
  intro u
  induction u with
  | nil => simp [drunFrom, dinit]
  | cons b x ih =>
    simp only [drunFrom_cons, List.length_cons]
    have ih' : (drunFrom dinit x).ticks ≤ x.length := ih
    cases hp : (drunFrom dinit x).phase <;> cases b <;> simp [dstep, hp] <;> omega

/-- The size of every clause of `done` stays ≤ |u|. -/
theorem inv_done_clause_len : ∀ (u : Word),
    ∀ C ∈ (drunFrom dinit u).done, C.length ≤ u.length := by
  intro u
  induction u with
  | nil => simp [drunFrom, dinit]
  | cons b x ih =>
    simp only [drunFrom_cons, List.length_cons]
    intro C hC
    have hcl := inv_cur_len x
    cases hp : (drunFrom dinit x).phase <;> cases b <;> simp [dstep, hp] at hC
    all_goals
      first
      | exact le_trans (ih C hC) (by omega)
      | (rcases hC with rfl | hC
         · omega
         · exact le_trans (ih C hC) (by omega))

/-- Literal indices in `cur` are below |u|. -/
theorem inv_cur_lit : ∀ (u : Word),
    ∀ l ∈ (drunFrom dinit u).cur, l.2 < u.length := by
  intro u
  induction u with
  | nil => simp [drunFrom, dinit]
  | cons b x ih =>
    simp only [drunFrom_cons, List.length_cons]
    intro l hl
    have ht := inv_ticks x
    cases hp : (drunFrom dinit x).phase <;> cases b <;> simp [dstep, hp] at hl
    all_goals
      first
      | (have := ih l hl; omega)
      | (rcases hl with rfl | hl
         · simp; omega
         · have := ih l hl; omega)

/-- Literal indices in `done` are below |u|. -/
theorem inv_done_lit : ∀ (u : Word),
    ∀ C ∈ (drunFrom dinit u).done, ∀ l ∈ C, l.2 < u.length := by
  intro u
  induction u with
  | nil => simp [drunFrom, dinit]
  | cons b x ih =>
    simp only [drunFrom_cons, List.length_cons]
    intro C hC l hl
    have hcl := inv_cur_lit x
    cases hp : (drunFrom dinit x).phase <;> cases b <;> simp [dstep, hp] at hC
    all_goals
      first
      | (have := ih C hC l hl; omega)
      | (rcases hC with rfl | hC
         · have := hcl l hl; omega
         · have := ih C hC l hl; omega)

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

open Complexity
open Complexity.Sat

theorem encClause_length_bound (C : Clause) (n : ℕ) (h : ∀ l ∈ C, l.2 < n) :
    (encClause C).length ≤ 3 + C.length * (n + 2) := by
  simp only [encClause, List.length_append, List.length_cons, List.length_nil]
  have hfl : (C.flatMap encLit).length ≤ C.length * (n + 2) := by
    induction C with
    | nil => simp
    | cons l C ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      obtain ⟨b, k⟩ := l
      have hk : k < n := h (b, k) (by simp)
      have hlen : (encLit (b, k)).length = k + (if b then 3 else 2) := by
        cases b <;> simp [encLit]
      have ih' := ih (fun x hx => h x (by simp [hx]))
      have hle2 : (if b then (3:ℕ) else 2) ≤ 3 := by cases b <;> simp
      have key : k + (if b then (3:ℕ) else 2) ≤ n + 2 := by omega
      have hmul : (C.length + 1) * (n + 2) = C.length * (n + 2) + (n + 2) := by ring
      omega
  omega

/-- A CNF with at most `m` clauses, each of length ≤ `n` and literal index < `n`, has code length
at most `m * (3 + n * (n + 2))`. -/
theorem encCnf_length_le (F : Cnf) (m n : ℕ) (h1 : F.length ≤ m)
    (h2 : ∀ C ∈ F, C.length ≤ n) (h3 : ∀ C ∈ F, ∀ l ∈ C, l.2 < n) :
    (encCnf F).length ≤ m * (3 + n * (n + 2)) := by
  induction F generalizing m with
  | nil => simp [encCnf]
  | cons C F ih =>
    simp only [encCnf, List.flatMap_cons, List.length_append]
    have h1' : F.length ≤ m - 1 := by simp only [List.length_cons] at h1; omega
    have ih' := ih (m - 1) h1' (fun D hD => h2 D (by simp [hD])) (fun D hD => h3 D (by simp [hD]))
    have hC := encClause_length_bound C n (h3 C (by simp))
    have hlenC : C.length ≤ n := h2 C (by simp)
    have hCm : C.length * (n + 2) ≤ n * (n + 2) := Nat.mul_le_mul_right _ hlenC
    have hmul : (m - 1) * (3 + n * (n + 2)) + (3 + n * (n + 2)) = m * (3 + n * (n + 2)) := by
      cases m with
      | zero => simp only [List.length_cons] at h1; omega
      | succ k => simp; ring
    simp only [List.length_cons] at h1
    have : (3 + C.length * (n + 2)) ≤ 3 + n * (n + 2) := by omega
    have hsum : List.length (encClause C) + (encCnf F).length ≤ (3 + n * (n + 2)) + (m - 1) * (3 + n * (n + 2)) := by omega
    have hcomm : (3 + n * (n + 2)) + (m - 1) * (3 + n * (n + 2)) = m * (3 + n * (n + 2)) := by rw [Nat.add_comm, hmul]
    exact le_trans hsum (le_of_eq hcomm)


open Complexity
open Complexity.Sat

theorem length_encField (w : Word) : (encField w).length = 2 * w.length + 1 := by
  simp [encField]; omega

-- Compose the invariants and encCnf_length_le to bound encSt length by n^3-ish.

theorem encSt_drunFrom_length (u : Word) :
    (encSt (drunFrom dinit u)).length ≤ 100 * (u.length + 1) ^ 3 := by
  set d := drunFrom dinit u
  set n := u.length
  have hdone := inv_done_len u
  have hcl := inv_done_clause_len u
  have hlit := inv_done_lit u
  have hcur := inv_cur_lit u
  have hcnf := encCnf_length_le d.done n n (by omega) (fun C hC => by
    have := hcl C hC; omega) (fun C hC => hlit C hC)
  have hclause := encClause_length_bound d.cur n hcur
  have hticks : (List.replicate d.ticks true).length ≤ n := by simp; exact inv_ticks u
  have hdone' : (encField (encCnf d.done)).length = 2 * (encCnf d.done).length + 1 := length_encField _
  have hcur' : (encField (encClause d.cur)).length = 2 * (encClause d.cur).length + 1 := length_encField _
  have hticks' : (encField (List.replicate d.ticks true)).length = 2 * (List.replicate d.ticks true).length + 1 := length_encField _
  have hphase : (encPhase d.phase).length = 2 := len_encPhase d.phase
  have hst : (encSt d).length = (encField (encCnf d.done)).length + (encField (encClause d.cur)).length +
      (encField (List.replicate d.ticks true)).length + (encPhase d.phase).length := by
    simp [encSt, List.length_append]; ring
  have hcnf' : (encCnf d.done).length ≤ n * (3 + n * (n + 2)) := hcnf
  have hclause' : (encClause d.cur).length ≤ 3 + d.cur.length * (n + 2) := hclause
  have hcurlen : d.cur.length ≤ n := inv_cur_len u
  rw [hst, hdone', hcur', hticks', hphase]
  have : n * (3 + n * (n + 2)) ≤ 3 * n + n ^ 2 * (n + 2) := by ring_nf; omega
  have hn : 100 * (n + 1) ^ 3 ≥ 100 * n ^ 3 + 300 * n ^ 2 + 300 * n + 100 := by ring_nf; omega
  nlinarith


end Complexity
