/-
**Resolution is a Cook–Reckhow proof system.**

The verifier `rcVerT` reads a formula word `x` and a certificate word `w`:

* the formula code `X = encCnf (decode x)` is computed by the total decoder `decodeCnfT`, so the
  formula is in canonical form whatever `x` is;
* `w` is read as a pair: `fstOf w` is the number of proof lines (its length), `sndOf w` the line
  records, parsed by the total loop `rcIterT` of `Start/ResolutionCheckLoop.lean`;
* the verifier accepts when every line passed the line test and the empty clause `000` is among
  the lines.

`resolutionPS := proofSystemOf rcVerT` (`Start/CookReckhow.lean`) returns `x` on an accepted
proof `pairW x w` and the unsatisfiable formula `unsatWord` otherwise.

Main results:

* `rcVerT_sound` — **an accepted certificate proves `x` unsatisfiable**, for arbitrary words;
* `rcVerT_complete_dag` — every DAG-like refutation `R` of `decode x` gives an accepted
  certificate of length at most `2n + 2 + n (4M + 4n + 4)`, where `n = R.size` and `M` bounds the
  formula code and the codes of the lines;
* `length_encCnf_decode_le` — the canonical code of `decode x` is no longer than `x`;
* `rc_toLines_lits_le` — in a tree-like derivation every clause has at most `size · |encCnf G|`
  literal bits;
* `resolutionPS_isProofSystem` — **`IsProofSystem resolutionPS`**: its range is exactly `UNSAT`;
* **`resolution_checker`** — resolution is a proof system in the sense of `M22-COOK-RECKHOW`, and
  every tree-like refutation `d` of `decode x` gives a proof of `x` of length at most
  `32 (|x| + 1) (d.size + 1)²`.
-/

import Start.ResolutionCheckLoop

set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace Complexity
open Complexity.Sat

/-! ### The verifier -/

/-- The canonical formula code `encCnf (decode x)` from `[x, w]`. -/
def rcXT : Cob := .comp decodeCnfT [.proj 0]

/-- The line count `fstOf w` from `[x, w]`. -/
def rcCT : Cob := .comp fstTerm [.proj 1, .empty]

/-- The line records `sndOf w` from `[x, w]`. -/
def rcRT : Cob := .comp sndTerm [.proj 1, .empty]

/-- The final loop state from `[x, w]`. -/
def rcFinT : Cob := .comp rcIterT [rcCT, rcXT, rcRT, rcCT]

/-- **The resolution verifier**: all lines valid, and the empty clause among them. -/
def rcVerT : Cob :=
  Cob.andT (.comp okProjT [rcFinT])
    (.comp memQueryT [Cob.constT [false, false, false], .comp seenProjT [rcFinT]])

/-- The final loop state, as a pure function. -/
def rcFinal (x w : Word) : Word × List Word × Bool :=
  (rcStep (encCnf (decode x)))^[(fstOf w).length] (sndOf w, [], true)

theorem rcFinT_eval (x w : Word) : rcFinT.eval [x, w] = rcEncS (rcFinal x w) := by
  simp only [rcFinT, rcCT, rcXT, rcRT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj,
    List.getD_cons_zero, List.getD_cons_succ, Cob.eval_empty, eval_fstTerm, eval_sndTerm,
    decodeCnfT_eval]
  exact rcIterT_eval _ _ _

theorem okProjT_totalS (st : Word × List Word × Bool) (rest : List Word) :
    okProjT.eval (rcEncS st :: rest) = bw st.2.2 :=
  okProjT_total _ _ _ _

theorem seenProjT_totalS (st : Word × List Word × Bool) (rest : List Word) :
    seenProjT.eval (rcEncS st :: rest) = encFieldList st.2.1 :=
  seenProjT_total _ _ _ _

theorem rcVerT_eval (x w : Word) :
    rcVerT.eval [x, w] =
      bw ((rcFinal x w).2.2 && fieldMem [false, false, false] (rcFinal x w).2.1) := by
  have h1 : (Cob.comp okProjT [rcFinT]).eval [x, w] = bw (rcFinal x w).2.2 := by
    rw [Cob.eval_comp, List.map_cons, List.map_nil, rcFinT_eval, okProjT_totalS]
  have h2 : (Cob.comp memQueryT [Cob.constT [false, false, false], .comp seenProjT [rcFinT]]).eval
      [x, w] = bw (fieldMem [false, false, false] (rcFinal x w).2.1) := by
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_constT, rcFinT_eval,
      seenProjT_totalS]
    exact memQueryT_eval _ _ (by simp)
  exact Cob.eval_andT h1 h2

/-! ### Soundness -/

theorem encClause_nil : encClause [] = [false, false, false] := by simp [encClause]

/-- **Soundness of the verifier, on arbitrary words**: an accepted certificate proves the formula
unsatisfiable. -/
theorem rcVerT_sound {x w : Word} (h : rcVerT.eval [x, w] ≠ []) : UNSAT x := by
  rw [rcVerT_eval] at h
  have hb : ((rcFinal x w).2.2 && fieldMem [false, false, false] (rcFinal x w).2.1) = true := by
    cases hv : ((rcFinal x w).2.2 && fieldMem [false, false, false] (rcFinal x w).2.1)
    · rw [hv] at h; simp [bw] at h
    · rfl
  rw [Bool.and_eq_true] at hb
  obtain ⟨hok, hmem⟩ := hb
  have hS := rcIter_sound (decode x) (sndOf w) (fstOf w).length hok
  obtain ⟨C, hC, himp⟩ := hS _ ((fieldMem_iff _ _).1 hmem)
  have hC' : C = [] := encClause_injective (by rw [← hC, encClause_nil])
  subst hC'
  rw [unsat_iff_decode]
  intro σ
  by_contra hσ
  have := himp σ (by simpa using hσ)
  simp [clauseVal] at this

/-! ### Honest certificates -/

theorem rcFold_append (X : Word) :
    ∀ (Ls Ls' : List (Word × ℕ × ℕ × ℕ)) (Seen : List Word) (ok : Bool),
      rcFold X (Ls ++ Ls') Seen ok = rcFold X Ls' (Seen ++ Ls.map (·.1)) (rcFold X Ls Seen ok)
  | [], Ls', Seen, ok => by simp [rcFold]
  | l :: Ls, Ls', Seen, ok => by
      simp only [List.cons_append, rcFold, List.map_cons]
      rw [rcFold_append X Ls Ls']
      simp [List.append_assoc]

theorem lt_length_encClause {l : Lit} {C : Clause} (h : l ∈ C) : l.2 < (encClause C).length := by
  have key : l.2 + 2 ≤ (C.flatMap encLit).length := by
    induction C with
    | nil => simp at h
    | cons a C ih =>
        rw [List.flatMap_cons, List.length_append]
        rcases List.mem_cons.1 h with rfl | h
        · have : l.2 + 2 ≤ (encLit l).length := by
            obtain ⟨s, k⟩ := l; cases s <;> simp [encLit]
          omega
        · have := ih h; omega
  simp only [encClause, List.length_append, List.length_cons, List.length_nil]
  omega

/-- **Honest certificates for DAG-like derivations**: line records listing the derivation, accepted
by the line tests, with pivots and offsets at most `M` and indices below the length. -/
theorem rc_lines_of_dagDeriv {G : Cnf} {M : ℕ} (hM : (encCnf G).length ≤ M) {L : List Clause}
    (hL : DagDeriv G L) :
    (∀ C ∈ L, (encClause C).length ≤ M) →
      ∃ Ls : List (Word × ℕ × ℕ × ℕ), Ls.map (·.1) = L.map encClause ∧
        rcFold (encCnf G) Ls [] true = true ∧
        ∀ l ∈ Ls, l.2.1 ≤ M ∧ l.2.2.1 < L.length ∧ l.2.2.2 < L.length := by
  induction hL with
  | nil => intro _; exact ⟨[], rfl, rfl, by simp⟩
  | @snoc L C _ hs ih =>
      intro hlen
      obtain ⟨Ls, hmap, hfold, hbd⟩ := ih (fun D hD => hlen D (List.mem_append_left _ hD))
      have key : ∃ l : Word × ℕ × ℕ × ℕ, l.1 = encClause C ∧
          rcLineOK (encCnf G) (L.map encClause) l.1 (List.replicate l.2.1 true)
            (List.replicate l.2.2.1 true) (List.replicate l.2.2.2 true) = true ∧
          l.2.1 ≤ M ∧ l.2.2.1 < (L ++ [C]).length ∧ l.2.2.2 < (L ++ [C]).length := by
        rcases hs with hC | ⟨k, C₁, C₂, h₁, h₂, hk₁, _, rfl⟩
        · obtain ⟨p, hp, hpos⟩ := posOK_complete hC
          exact ⟨(encClause C, p, 0, 0), rfl, rcLineOK_ax _ _ _ hpos, by simp; omega,
            by simp, by simp⟩
        · have hi := List.idxOf_lt_length_of_mem h₁
          have hj := List.idxOf_lt_length_of_mem h₂
          have hi' : L.idxOf C₁ < (L.map encClause).length := by simpa using hi
          have hj' : L.idxOf C₂ < (L.map encClause).length := by simpa using hj
          refine ⟨(encClause (resolvent k C₁ C₂), k, L.idxOf C₁, L.idxOf C₂), rfl,
            rcLineOK_res _ hi' hj' (by simp [List.getElem_idxOf hi])
              (by simp [List.getElem_idxOf hj]), ?_, ?_, ?_⟩
          · have h1 := lt_length_encClause hk₁
            have h2 := hlen C₁ (List.mem_append_left _ h₁)
            simp only
            omega
          · simp only [List.length_append, List.length_singleton]; omega
          · simp only [List.length_append, List.length_singleton]; omega
      obtain ⟨l, hl1, hlok, hlk, hli, hlj⟩ := key
      refine ⟨Ls ++ [l], ?_, ?_, ?_⟩
      · simp [hmap, hl1]
      · rw [rcFold_append, hfold]
        simp [rcFold, hmap, hlok]
      · intro l' hl'
        rcases List.mem_append.1 hl' with hl' | hl'
        · obtain ⟨a, b, c⟩ := hbd l' hl'
          simp only [List.length_append, List.length_singleton]
          omega
        · rw [List.mem_singleton] at hl'
          subst hl'
          exact ⟨hlk, hli, hlj⟩

/-- The certificate of a list of line records. -/
def rcCert (Ls : List (Word × ℕ × ℕ × ℕ)) : Word :=
  pairW (List.replicate Ls.length true) (encFieldList (encLines Ls))

theorem length_encLines_le (M n : ℕ) :
    ∀ (Ls : List (Word × ℕ × ℕ × ℕ)),
      (∀ l ∈ Ls, l.1.length ≤ M ∧ l.2.1 ≤ M ∧ l.2.2.1 < n ∧ l.2.2.2 < n) →
      (encFieldList (encLines Ls)).length ≤ Ls.length * (4 * M + 4 * n + 4)
  | [], _ => by simp [encLines, encFieldList]
  | l :: Ls, h => by
      have ih := length_encLines_le M n Ls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
      obtain ⟨h1, h2, h3, h4⟩ := h l (List.mem_cons_self ..)
      have hsplit : encFieldList (encLines (l :: Ls)) =
          encFieldList (encLine l) ++ encFieldList (encLines Ls) := by
        simp [encLines, encFieldList, List.flatMap_append]
      have hline : (encFieldList (encLine l)).length =
          2 * (l.1.length + l.2.1 + l.2.2.1 + l.2.2.2) + 4 := by
        simp [encLine, encFieldList, encField]
        omega
      rw [hsplit, List.length_append, hline, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- **Completeness for DAG-like refutations**, with the certificate length. -/
theorem rcVerT_complete_dag (x : Word) (R : DagRefutation (decode x)) (M : ℕ)
    (hM : (encCnf (decode x)).length ≤ M) (hL : ∀ C ∈ R.lines, (encClause C).length ≤ M) :
    ∃ w, rcVerT.eval [x, w] ≠ [] ∧
      w.length ≤ 2 * R.size + 2 + R.size * (4 * M + 4 * R.size + 4) := by
  obtain ⟨Ls, hmap, hfold, hbd⟩ := rc_lines_of_dagDeriv hM R.valid hL
  have hlen : Ls.length = R.size := by
    have := congrArg List.length hmap
    simpa [DagRefutation.size] using this
  refine ⟨rcCert Ls, ?_, ?_⟩
  · have hfin : rcFinal x (rcCert Ls) = ([], Ls.map (·.1), true) := by
      rw [rcFinal, rcCert, fstOf_pairW, sndOf_pairW, List.length_replicate, rcIter_lines]
      simp [hfold]
    rw [rcVerT_eval, hfin]
    have hmem : [false, false, false] ∈ Ls.map (·.1) := by
      rw [hmap, ← encClause_nil]
      exact List.mem_map_of_mem (List.mem_of_getLast? R.last)
    simp [(fieldMem_iff _ _).2 hmem, bw]
  · have hz : ∀ l ∈ Ls, l.1.length ≤ M := by
      intro l hl
      have : l.1 ∈ R.lines.map encClause := hmap ▸ List.mem_map_of_mem hl
      obtain ⟨C, hC, e⟩ := List.mem_map.1 this
      rw [← e]
      exact hL C hC
    have hb := length_encLines_le M R.size Ls (fun l hl => by
      obtain ⟨a, b, c⟩ := hbd l hl
      exact ⟨hz l hl, a, b, c⟩)
    rw [rcCert, length_pairW, List.length_replicate, hlen]
    rw [hlen] at hb
    omega

/-! ### Length of canonical codes -/

/-- A potential of the decoder state: it grows by at most one per bit read. -/
def dPot (d : DSt) : ℕ :=
  (encCnf d.done).length + (d.cur.flatMap encLit).length + d.ticks +
    (match d.phase with
      | .main => 0
      | .esc => 1
      | .esc2 => 2)

theorem dPot_dstep (b : Bool) (d : DSt) : dPot (dstep b d) ≤ dPot d + 1 := by
  obtain ⟨done, cur, t, ph⟩ := d
  cases ph <;> cases b <;> simp [dstep, dPot, encLit, encCnf, encClause] <;> omega

theorem dPot_drunFrom (u : Word) : dPot (drunFrom dinit u) ≤ u.length := by
  induction u with
  | nil => simp [dPot, dinit, encCnf]
  | cons b u ih =>
      rw [drunFrom_cons]
      have := dPot_dstep b (drunFrom dinit u)
      simp only [List.length_cons]
      omega

/-- **The canonical code of `decode x` is no longer than `x`.** -/
theorem length_encCnf_decode_le (x : Word) : (encCnf (decode x)).length ≤ x.length := by
  have h := dPot_drunFrom x
  have h2 : (encCnf (decode x)).length ≤ dPot (drunFrom dinit x) := by
    simp only [dPot, decode, drun]
    omega
  omega

/-! ### Clause widths in tree-like derivations -/

theorem lits_filter_le (p : Lit → Bool) (C : Clause) :
    ((C.filter p).flatMap encLit).length ≤ (C.flatMap encLit).length := by
  induction C with
  | nil => simp
  | cons a C ih =>
      by_cases h : p a
      · rw [List.filter_cons_of_pos h, List.flatMap_cons, List.flatMap_cons, List.length_append,
          List.length_append]
        omega
      · rw [List.filter_cons_of_neg h, List.flatMap_cons, List.length_append]
        omega

theorem lits_resolvent_le (k : ℕ) (C D : Clause) :
    ((Sat.resolvent k C D).flatMap encLit).length ≤
      (C.flatMap encLit).length + (D.flatMap encLit).length := by
  unfold Sat.resolvent
  rw [List.flatMap_append, List.length_append]
  exact Nat.add_le_add (lits_filter_le _ _) (lits_filter_le _ _)

theorem encClause_le_encCnf {C : Clause} {G : Cnf} (h : C ∈ G) :
    (encClause C).length ≤ (encCnf G).length := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  rw [encCnf_append, encCnf_cons']
  simp only [List.length_append]
  omega

/-- The derived clause of a tree-like derivation has at most `size · |encCnf G|` literal bits. -/
theorem rc_lits_le {G : Cnf} :
    ∀ {C : Clause} (d : Deriv G C), (C.flatMap encLit).length ≤ d.size * (encCnf G).length
  | _, .ax h => by
      have := encClause_le_encCnf h
      simp only [Deriv.size, Nat.one_mul]
      simp only [encClause, List.length_append] at this
      omega
  | _, .res (C := C) (D := D) k d e _ _ => by
      have h1 := rc_lits_le d
      have h2 := rc_lits_le e
      have h3 := lits_resolvent_le k C D
      simp only [Deriv.size, Nat.add_mul, Nat.one_mul]
      omega

/-- **Every clause listed by a tree-like derivation has at most `size · |encCnf G|` literal
bits.** -/
theorem rc_toLines_lits_le {G : Cnf} :
    ∀ {C : Clause} (d : Deriv G C), ∀ C' ∈ d.toLines,
      (C'.flatMap encLit).length ≤ d.size * (encCnf G).length
  | _, .ax h => by
      intro C' hC'
      simp only [Deriv.toLines, List.mem_singleton] at hC'
      subst hC'
      exact rc_lits_le (.ax h)
  | _, .res k d e h1 h2 => by
      intro C' hC'
      simp only [Deriv.toLines, List.mem_append, List.mem_singleton] at hC'
      rcases hC' with (hC' | hC') | rfl
      · exact le_trans (rc_toLines_lits_le d C' hC')
          (Nat.mul_le_mul_right _ (by simp only [Deriv.size]; omega))
      · exact le_trans (rc_toLines_lits_le e C' hC')
          (Nat.mul_le_mul_right _ (by simp only [Deriv.size]; omega))
      · exact rc_lits_le (.res k d e h1 h2)

/-- **Completeness for tree-like refutations**, with the certificate length. -/
theorem rcVerT_complete (x : Word) (d : Refutation (decode x)) :
    ∃ w, rcVerT.eval [x, w] ≠ [] ∧
      w.length ≤ 2 * d.size + 2 +
        d.size * (4 * ((d.size + 1) * (x.length + 3)) + 4 * d.size + 4) := by
  have hX := length_encCnf_decode_le x
  have hM : (encCnf (decode x)).length ≤ (d.size + 1) * (x.length + 3) := by
    nlinarith
  have hL : ∀ C ∈ d.toDag.lines, (encClause C).length ≤ (d.size + 1) * (x.length + 3) := by
    intro C hC
    have h1 := rc_toLines_lits_le d C hC
    have h2 : d.size * (encCnf (decode x)).length ≤ d.size * x.length :=
      Nat.mul_le_mul_left _ hX
    have h3 : (encClause C).length = 3 + (C.flatMap encLit).length := by
      simp only [encClause, List.length_append]; simp
    rw [h3]
    nlinarith
  obtain ⟨w, hw, hlen⟩ := rcVerT_complete_dag x d.toDag _ hM hL
  rw [Refutation.toDag_size] at hlen
  exact ⟨w, hw, hlen⟩

/-! ### The proof system -/

/-- **The resolution proof system**: a proof is `pairW x w` with `w` a certificate accepted by the
verifier; it proves `x`. -/
def resolutionPS : Cob := proofSystemOf rcVerT

theorem resolutionPS_eval (x w : Word) :
    resolutionPS.eval [pairW x w] = if rcVerT.eval [x, w] = [] then unsatWord else x := by
  rw [resolutionPS, eval_proofSystemOf, fstOf_pairW, sndOf_pairW]

/-- The proofs of `x` from tree-like refutations, with their length. -/
theorem resolutionPS_tree (x : Word) (d : Refutation (decode x)) :
    ∃ π, resolutionPS.eval [π] = x ∧ π.length ≤ 32 * (x.length + 1) * (d.size + 1) ^ 2 := by
  obtain ⟨w, hw, hlen⟩ := rcVerT_complete x d
  refine ⟨pairW x w, by rw [resolutionPS_eval]; simp [hw], ?_⟩
  rw [length_pairW]
  set n := d.size
  set a := x.length
  have key : 2 * a + 2 + (2 * n + 2 + n * (4 * ((n + 1) * (a + 3)) + 4 * n + 4)) ≤
      32 * (a + 1) * (n + 1) ^ 2 := by
    nlinarith [Nat.zero_le (n * n * a), Nat.zero_le (n * a), Nat.zero_le (n * n)]
  omega

/-- **`resolutionPS` is a propositional proof system**: its range is exactly `UNSAT`. -/
theorem resolutionPS_isProofSystem : IsProofSystem resolutionPS := by
  intro x
  constructor
  · intro hx
    obtain ⟨d⟩ := refutation_of_unsat ((unsat_iff_decode x).1 hx)
    obtain ⟨π, hπ, -⟩ := resolutionPS_tree x d
    exact ⟨π, hπ⟩
  · rintro ⟨π, rfl⟩
    rw [resolutionPS, eval_proofSystemOf]
    split_ifs with h
    · exact unsat_unsatWord
    · exact rcVerT_sound h

/-- **Resolution is a Cook–Reckhow proof system**: a Cobham term whose range is exactly the codes
of the unsatisfiable CNFs, in which every tree-like resolution refutation `d` of `decode x` gives
a proof of `x` of length at most `32 (|x| + 1) (d.size + 1)²`. -/
theorem resolution_checker :
    ∃ f : Cob, IsProofSystem f ∧
      ∀ (x : Word) (d : Refutation (decode x)),
        ∃ π, f.eval [π] = x ∧ π.length ≤ 32 * (x.length + 1) * (d.size + 1) ^ 2 :=
  ⟨resolutionPS, resolutionPS_isProofSystem, resolutionPS_tree⟩

end Complexity
