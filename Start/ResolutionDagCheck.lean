/-
**A decidable checker for DAG-like resolution refutations.**

`Start/ResolutionDag.lean` defines DAG-like resolution derivations (`Complexity.Sat.DagDeriv`)
and refutations (`DagRefutation`).  This module provides a total Boolean checker for them, the
first half of a Cook–Reckhow checker for resolution:

* `maxVarC`, `supVar` — the largest variable index in a clause and in a list of clauses;
* `isDagStep` — the decidable check of one DAG step: a clause of `F`, or the resolvent of two
  earlier clauses on a pivot below `supVar prev` (any other pivot cannot occur in the resolvent);
* `isDagStep_iff` — the check is exact: `isDagStep F L C = true ↔ DagStep F L C`;
* `dagDerivB` — the checker of a reversed derivation list; `dagDerivB_rev_iff`:
  `dagDerivB F L.reverse = true ↔ DagDeriv F L`;
* `isDagRefutation` — the checker of a refutation (valid derivation and last line empty),
  with `isDagRefutation_iff`.

The functional checker is total and computable.  The Cobham-term implementation of this checker
(and the encoding of `isDagRefutation` as a `Complexity.Cob` term for `IsProofSystem`) is not
built here.
-/

import Start.ResolutionDag
import Start.CookReckhow
namespace Complexity
open Complexity.Sat

/-! ### Decidable checking of DAG-like resolution refutations -/

/-- The largest variable index occurring in a clause. -/
def maxVarC (C : Clause) : ℕ := C.foldr (fun l acc => max l.2 acc) 0

/-- The largest variable index occurring in a list of clauses. -/
def supVar : List Clause → ℕ
  | [] => 0
  | C :: L => max (maxVarC C) (supVar L)

theorem le_maxVarC {C : Clause} {l : Lit} (hl : l ∈ C) : l.2 ≤ maxVarC C := by
  induction C with
  | nil => simp at hl
  | cons l₀ C ih =>
    rw [maxVarC, List.foldr_cons]
    rcases List.mem_cons.1 hl with rfl | hl
    · exact le_max_left _ _
    · exact le_trans (ih hl) (le_max_right _ _)

theorem le_supVar {L : List Clause} {C : Clause} (hC : C ∈ L) {l : Lit} (hl : l ∈ C) :
    l.2 ≤ supVar L := by
  induction L with
  | nil => simp at hC
  | cons C₀ L ih =>
    rw [supVar]
    rcases List.mem_cons.1 hC with rfl | hC
    · exact le_trans (le_maxVarC hl) (le_max_left _ _)
    · exact le_trans (ih hC) (le_max_right _ _)

theorem supVar_le_iff (L : List Clause) (n : ℕ) :
    supVar L ≤ n ↔ ∀ C ∈ L, maxVarC C ≤ n := by
  induction L with
  | nil => simp [supVar]
  | cons C L ih =>
    simp only [supVar, max_le_iff, ih, List.mem_cons]
    constructor
    · intro ⟨h1, h2⟩ X hX
      rcases hX with rfl | hX
      · exact h1
      · exact h2 X hX
    · intro h
      exact ⟨h C (by simp), fun X hX => h X (by simp [hX])⟩

theorem maxVarC_le_supVar {L : List Clause} {C : Clause} (hC : C ∈ L) : maxVarC C ≤ supVar L := by
  by_contra hlt
  have h := (supVar_le_iff L (supVar L)).1 le_rfl C hC
  omega

theorem supVar_perm {L L' : List Clause} (h : L.Perm L') : supVar L = supVar L' := by
  have hiff : ∀ n, supVar L ≤ n ↔ supVar L' ≤ n := by
    intro n
    rw [supVar_le_iff, supVar_le_iff]
    constructor
    · intro hh C hC; exact hh C (h.mem_iff.2 hC)
    · intro hh C hC; exact hh C (h.mem_iff.1 hC)
  exact le_antisymm ((hiff (supVar L')).2 le_rfl) ((hiff (supVar L)).1 le_rfl)

/-- The Boolean checker of one DAG step: membership in `F`, or a resolution step with the pivot
below `supVar prev`.  This is a total, decidable predicate. -/
def isDagStep (F : Cnf) (prev : List Clause) (C : Clause) : Bool :=
  decide (C ∈ F) ||
    (List.range (supVar prev + 1)).any fun k =>
      (List.range prev.length).any fun i =>
        (List.range prev.length).any fun j =>
          decide ((true, k) ∈ prev.getD i [] ∧ (false, k) ∈ prev.getD j [] ∧
            C = resolvent k (prev.getD i []) (prev.getD j []))

theorem isDagStep_iff {F : Cnf} {L : List Clause} {C : Clause} :
    isDagStep F L C = true ↔ DagStep F L C := by
  simp only [isDagStep, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  constructor
  · rintro (h | ⟨k, hk, i, hi, j, hj, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨k, L.getD i [], L.getD j [], ?_, ?_, h.1, h.2.1, h.2.2⟩
      · rw [List.getD_eq_getElem _ _ (by simpa using hi)]; exact List.getElem_mem hi
      · rw [List.getD_eq_getElem _ _ (by simpa using hj)]; exact List.getElem_mem hj
  · rintro (h | ⟨k, C₁, C₂, h₁, h₂, hk₁, hk₂, rfl⟩)
    · exact Or.inl h
    · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem h₁
      obtain ⟨j, hj, hget'⟩ := List.getElem_of_mem h₂
      refine Or.inr ⟨k, ?_, i, by simpa using hi, j, by simpa using hj, ?_⟩
      · have := le_supVar h₁ hk₁
        omega
      · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, hget, hget']
        exact ⟨hk₁, hk₂, rfl⟩

/-- Checker of a DAG derivation given in reverse order. -/
def dagDerivB (F : Cnf) : List Clause → Bool
  | [] => true
  | C :: Ls => dagDerivB F Ls && isDagStep F Ls C

theorem dagStep_perm {F : Cnf} {L L' : List Clause} (h : L.Perm L') {C : Clause} :
    DagStep F L C ↔ DagStep F L' C := by
  constructor
  · rintro (hs | ⟨k, C₁, C₂, h₁, h₂, hk₁, hk₂, rfl⟩)
    · exact .inl hs
    · exact .inr ⟨k, C₁, C₂, h.mem_iff.1 h₁, h.mem_iff.1 h₂, hk₁, hk₂, rfl⟩
  · rintro (hs | ⟨k, C₁, C₂, h₁, h₂, hk₁, hk₂, rfl⟩)
    · exact .inl hs
    · exact .inr ⟨k, C₁, C₂, h.mem_iff.2 h₁, h.mem_iff.2 h₂, hk₁, hk₂, rfl⟩

theorem dagDeriv_snoc_iff {F : Cnf} {L : List Clause} {C : Clause} :
    DagDeriv F (L ++ [C]) ↔ DagDeriv F L ∧ DagStep F L C := by
  constructor
  · intro h
    generalize hM : L ++ [C] = M at h
    induction h generalizing C with
    | nil => simp at hM
    | @snoc L₀ D hL hs ih =>
      have hlen : L.length = L₀.length := by
        have := congrArg (fun x : List Clause => x.length) hM
        simp at this
        omega
      have eD : D = C := by
        have := congrArg (fun x : List Clause => x.getLast?) hM
        simp at this
        exact this.symm
      have eL : L₀ = L := by
        have h' : L₀ ++ [D] = L ++ [C] := hM.symm
        rw [eD] at h'
        exact List.append_left_injective [C] h'
      rw [eD] at hs
      rw [eL] at hs
      subst eL
      exact ⟨hL, hs⟩
  · rintro ⟨h', hs⟩; exact .snoc h' hs

/-- The reversed list checker: `dagDerivB F L.reverse = true` exactly when `DagDeriv F L`. -/
theorem dagDerivB_rev_iff : ∀ {F : Cnf} {L : List Clause},
    dagDerivB F L.reverse = true ↔ DagDeriv F L := by
  intro F L
  induction L using List.reverseRecOn with
  | nil => simp [dagDerivB, DagDeriv.nil]
  | append_singleton L C ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [dagDerivB, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      refine DagDeriv.snoc (ih.1 h1) ?_
      have h2' : DagStep F L.reverse C := isDagStep_iff.1 h2
      exact (dagStep_perm (F := F) (h := List.reverse_perm L) (C := C)).mp h2'
    · intro h
      obtain ⟨h1, h2⟩ := dagDeriv_snoc_iff.1 h
      refine ⟨ih.2 h1, ?_⟩
      have h2' : DagStep F L.reverse C :=
        (dagStep_perm (F := F) (h := List.reverse_perm L) (C := C)).mpr h2
      exact isDagStep_iff.2 h2'

/-- A list `Ls` is a valid DAG refutation of `F` when `Ls.reverse` passes the checker and the
last line of `Ls` (i.e. the first of `Ls.reverse`) is empty. -/
def isDagRefutation (F : Cnf) (Ls : List Clause) : Bool :=
  dagDerivB F Ls.reverse && decide (Ls.getLast? = some [])

theorem isDagRefutation_iff {F : Cnf} {Ls : List Clause} :
    isDagRefutation F Ls = true ↔ Nonempty (DagRefutation F) ∧
      (∃ R : DagRefutation F, R.lines = Ls) := by
  simp only [isDagRefutation, Bool.and_eq_true, dagDerivB_rev_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hv, hl⟩
    exact ⟨⟨⟨Ls, hv, hl⟩⟩, ⟨⟨Ls, hv, hl⟩, rfl⟩⟩
  · rintro ⟨_, ⟨R, rfl⟩⟩
    exact ⟨R.valid, R.last⟩



/-! ### Size of the CNF encoding -/

/-- The literal encoding uses at most `3 + variable index` bits. -/
theorem length_encLit_le (l : Lit) : (encLit l).length ≤ l.2 + 3 := by
  obtain ⟨b, k⟩ := l
  cases b <;> simp [encLit]

/-- A clause with `n` literals has a code of at most `3 · |C| + 3 + Σ indices` bits. -/
theorem length_encClause_le (C : Clause) :
    (encClause C).length ≤ 3 + C.length * 3 + (C.map Prod.snd).sum := by
  induction C with
  | nil => simp [encClause]
  | cons l C ih =>
    simp only [encClause, List.flatMap_cons, List.length_append, List.length_cons,
      List.map_cons, List.sum_cons] at ih ⊢
    have := length_encLit_le l
    omega

/-- The code of a CNF has at most `3 · Σ|C| + 3 · |F| + Σ indices` bits. -/
theorem length_encCnf_le (F : Cnf) :
    (encCnf F).length ≤ 3 * (F.map List.length).sum + 3 * F.length +
      (F.map fun C => (C.map Prod.snd).sum).sum := by
  induction F with
  | nil => simp [encCnf]
  | cons C F ih =>
    simp only [encCnf, List.flatMap_cons, List.length_append, List.length_cons,
      List.map_cons, List.sum_cons] at ih ⊢
    have := length_encClause_le C
    omega


/-- **The checker decides refutability**: a CNF has some list accepted by `isDagRefutation`
exactly when it is unsatisfiable. -/
theorem isDagRefutation_iff_unsat (F : Cnf) :
    (∃ Ls, isDagRefutation F Ls = true) ↔ ∀ σ, cnfVal σ F = false := by
  constructor
  · rintro ⟨Ls, h⟩
    obtain ⟨R, rfl⟩ := (isDagRefutation_iff.1 h).2
    exact R.unsat
  · intro h
    obtain ⟨d⟩ := refutation_of_unsat h
    exact ⟨d.toDag.lines, isDagRefutation_iff.2 ⟨⟨d.toDag⟩, ⟨d.toDag, rfl⟩⟩⟩


/-! ### A functional resolution proof system -/

/-- The proof word of a DAG refutation: the self-delimiting pairing of the code of the CNF and the
code of the list of its clauses. -/
def proofOf (F : Cnf) (Ls : List Clause) : Word := pairW (encCnf F) (encCnf Ls)

/-- The functional resolution checker: on `pairW x w` it returns `x` when `decode w` is a DAG
refutation of `decode x`, and `unsatWord` (the code of the unsatisfiable one-clause CNF) otherwise. -/
def checkProof (π : Word) : Word :=
  let F := decode (fstOf π)
  let Ls := decode (sndOf π)
  if isDagRefutation F Ls then fstOf π else unsatWord

theorem unsat_iff_decode (x : Word) : UNSAT x ↔ ∀ σ, cnfVal σ (decode x) = false := by
  simp [UNSAT, SAT]

/-- Every value of the functional checker is an unsatisfiable CNF code. -/
theorem checkProof_mem {π : Word} : UNSAT (checkProof π) := by
  unfold checkProof
  by_cases h : isDagRefutation (decode (fstOf π)) (decode (sndOf π))
  · simp only [h, ite_true]
    obtain ⟨R, -⟩ := (isDagRefutation_iff.1 h).2
    rw [unsat_iff_decode]
    intro σ
    exact R.unsat σ
  · simp [h, unsat_unsatWord]

/-- Every unsatisfiable CNF code has a proof accepted by the functional checker. -/
theorem checkProof_complete {x : Word} (hx : UNSAT x) : ∃ π, checkProof π = x := by
  have hx' : ∀ σ, cnfVal σ (decode x) = false := (unsat_iff_decode x).1 hx
  obtain ⟨d⟩ := refutation_of_unsat hx'
  let R := d.toDag
  refine ⟨pairW x (encCnf R.lines), ?_⟩
  simp only [checkProof, fstOf_pairW, sndOf_pairW, decode_encCnf]
  have h : isDagRefutation (decode x) R.lines = true :=
    isDagRefutation_iff.2 ⟨⟨R⟩, ⟨R, rfl⟩⟩
  simp [h]

/-- **The image of the functional checker is exactly `UNSAT`.** -/
theorem checkProof_image (x : Word) : UNSAT x ↔ ∃ π, checkProof π = x :=
  ⟨checkProof_complete, fun ⟨_, h⟩ => h ▸ checkProof_mem⟩

/-- **The checker's image on encoded proofs**: if `x` is the code `encCnf F` of a formula and `Ls`
is a DAG refutation of `F`, the proof word is accepted. -/
theorem checkProof_of_dagRefutation {F : Cnf} {Ls : List Clause}
    (h : DagDeriv F Ls ∧ Ls.getLast? = some []) : checkProof (proofOf F Ls) = encCnf F := by
  simp only [proofOf, checkProof, fstOf_pairW, sndOf_pairW, decode_encCnf]
  have : isDagRefutation F Ls = true :=
    isDagRefutation_iff.2 ⟨⟨⟨Ls, h.1, h.2⟩⟩, ⟨⟨Ls, h.1, h.2⟩, rfl⟩⟩
  simp [this]


/-! ### A membership property of DAG derivations -/

/-- Every literal of a clause in a DAG derivation from `F` occurs in some clause of `F`. -/
theorem mem_dagDeriv {F : Cnf} {Ls : List Clause} (h : DagDeriv F Ls) :
    ∀ {C : Clause}, C ∈ Ls → ∀ l ∈ C, ∃ F0 ∈ F, l ∈ F0 := by
  induction h with
  | nil => intro C hC; simp at hC
  | snoc hL hs ih =>
    intro C hC l hl
    rcases List.mem_append.1 hC with hC | hC
    · exact ih hC l hl
    · rw [List.mem_singleton] at hC
      subst hC
      rcases hs with hF | ⟨k, C₁, C₂, h₁, h₂, hk₁, hk₂, hEq⟩
      · exact ⟨C, hF, hl⟩
      · subst hEq
        have hmem : l ∈ C₁ ∨ l ∈ C₂ := by
          simp only [Sat.resolvent, List.mem_append, List.mem_filter] at hl
          tauto
        rcases hmem with hl | hl
        · exact ih h₁ l hl
        · exact ih h₂ l hl

end Complexity
