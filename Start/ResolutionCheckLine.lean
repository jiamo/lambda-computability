/-
**The line test of the total resolution checker.**

The certificate of the resolution proof system is an arbitrary word, so the checker must be
sound on every input, not only on well-formed certificates.  This module provides the pieces whose
evaluation is known on *every* argument:

* `ffst`, `frest` — the first length-prefixed field of an arbitrary word and the remainder, with
  `firstFieldT_total`, `restFieldT_total` (the Cobham terms compute them on every word) and
  `length_ffst_add_frest` (parsing never lengthens);
* `isClauseCode` and `clauseCodeT` — **a total test for single clause codes**:
  `isClauseCode z = true ↔ ∃ C, z = encClause C` (`isClauseCode_iff`), built only from the total
  decoder `decodeCnfT`: `z` is canonical, nonempty, and `z` without its separator decodes to no
  clause;
* `posOK` and `posT` — `z` occurs in the formula code `X` at the offset `p`, with canonical codes
  before and after; for `X = encCnf G` and `z = encClause C` this means `C ∈ G` (`posOK_sound`),
  and every clause of `G` has such an offset (`posOK_complete`);
* `rcLineOK` and `rcLineT` — the line test: a line `z` is an initial clause found at the offset
  `|pk|` of `X`, or the resolvent on the pivot `|pk|` of the seen lines number `|pi|` and `|pj|`,
  both present (the lookups are nonempty).  **`rcLineT_eval`** holds for arbitrary words
  `z, pk, pi, pj`, and `rcLineOK_sound` gives: if every seen line is the code of a clause implied
  by `G`, so is an accepted line.

The guard "both lookups nonempty" is what makes the test sound: a lookup past the end of the
seen list returns the empty word, which the resolvent term would otherwise read as the empty
clause.
-/

import Start.CobhamNthField
import Start.CobhamMemQuery
import Start.CobhamResolvent
import Start.CobhamSeen
import Start.CobhamDecode

set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace Complexity
open Complexity.Sat

/-! ### Total field parsing -/

/-- The content of the first length-prefixed field of an arbitrary word. -/
def ffst (u : Word) : Word := ((drop1 u).tail).take (lead1 u)

/-- The remainder after the first length-prefixed field of an arbitrary word. -/
def frest (u : Word) : Word := ((drop1 u).tail).drop (lead1 u)

theorem firstFieldT_total (u : Word) (rest : List Word) :
    firstFieldT.eval (u :: rest) = ffst u := by
  have h := takeLenT_eval
    (.comp Cob.leadOnes [.proj 0])
    (.comp Cob.tail [.comp Cob.dropOnes [.proj 0]])
    (u :: rest) (List.replicate (lead1 u) true) ((drop1 u).tail)
    (by simp [Cob.eval_leadOnes])
    (by simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj,
      List.getD_cons_zero, Cob.eval_dropOnes, Cob.eval_tail])
  unfold firstFieldT
  rw [h]
  simp [ffst]

theorem restFieldT_total (u : Word) (rest : List Word) :
    restFieldT.eval (u :: rest) = frest u := by
  unfold restFieldT
  simp [Cob.eval_comp, Cob.eval_dropN, Cob.eval_leadOnes, frest]

theorem ffst_concat (w r : Word) : ffst (encField w ++ r) = w := by
  rw [← firstFieldT_total _ []]
  exact firstFieldT_eval_concat w r

theorem frest_concat (w r : Word) : frest (encField w ++ r) = r := by
  rw [← restFieldT_total _ []]
  exact restFieldT_eval_concat w r

@[simp] theorem ffst_nil : ffst [] = [] := by simp [ffst, drop1, lead1]

@[simp] theorem frest_nil : frest [] = [] := by simp [frest, drop1, lead1]

theorem ffst_fieldList (c : Word) (cs : List Word) : ffst (encFieldList (c :: cs)) = c := by
  simp only [encFieldList, List.flatMap_cons]
  exact ffst_concat c _

theorem frest_fieldList (c : Word) (cs : List Word) :
    frest (encFieldList (c :: cs)) = encFieldList cs := by
  simp only [encFieldList, List.flatMap_cons]
  exact frest_concat c _

/-- **Parsing never lengthens**: the first field and the remainder together are no longer than
the word. -/
theorem length_ffst_add_frest (u : Word) : (ffst u).length + (frest u).length ≤ u.length := by
  have h1 : ((drop1 u).tail).length ≤ u.length :=
    le_trans (by simp) (length_drop1 u)
  simp only [ffst, frest, List.length_take, List.length_drop]
  omega

theorem length_frest_le (u : Word) : (frest u).length ≤ u.length :=
  le_trans (Nat.le_add_left _ _) (length_ffst_add_frest u)

/-! ### Lookups in the seen list -/

/-- The `n`-th seen line, as the field-list lookup computes it (empty past the end). -/
def rcLook (Seen : List Word) (n : ℕ) : Word := ffst (encFieldList (Seen.drop n))

theorem rcLook_of_lt {Seen : List Word} {n : ℕ} (h : n < Seen.length) :
    rcLook Seen n = Seen[n] := by
  rw [rcLook, List.drop_eq_getElem_cons h, ffst_fieldList]

theorem rcLook_of_le {Seen : List Word} {n : ℕ} (h : Seen.length ≤ n) : rcLook Seen n = [] := by
  rw [rcLook, List.drop_eq_nil_of_le h]
  simp [encFieldList]

theorem rcLook_mem {Seen : List Word} {n : ℕ} (h : rcLook Seen n ≠ []) : rcLook Seen n ∈ Seen := by
  by_cases hn : n < Seen.length
  · rw [rcLook_of_lt hn]; exact List.getElem_mem hn
  · exact absurd (rcLook_of_le (by omega)) h

/-! ### Clause codes -/

theorem encClause_ne_nil (C : Clause) : encClause C ≠ [] := by simp [encClause]

theorem encCnf_eq_nil {G : Cnf} (h : encCnf G = []) : G = [] := by
  cases G with
  | nil => rfl
  | cons C G =>
      exfalso
      have : (encCnf (C :: G)).length ≥ 3 := by simp [encCnf, encClause]
      rw [h] at this
      simp at this

theorem encCnf_singleton (C : Clause) : encCnf [C] = encClause C := by simp [encCnf]

theorem encCnf_append (G H : Cnf) : encCnf (G ++ H) = encCnf G ++ encCnf H := by
  simp [encCnf, List.flatMap_append]

theorem encCnf_cons' (C : Clause) (G : Cnf) : encCnf (C :: G) = encClause C ++ encCnf G := by
  simp [encCnf]

/-- The literals of a clause, read with no separator, contribute no clause. -/
theorem decode_lits_append (C : Clause) (G : Cnf) :
    decode (C.flatMap encLit ++ encCnf G) = G := by
  rw [decode, drun, drunFrom_append, ← drun, drun_encCnf,
    drunFrom_lits _ rfl rfl C]

theorem decode_encClause (C : Clause) : decode (encClause C) = [C] := by
  rw [← encCnf_singleton, decode_encCnf]

/-- **A total test for single clause codes**: the word is canonical, nonempty, and without its
three separator bits it decodes to no clause. -/
def isClauseCode (z : Word) : Bool :=
  decide (z = encCnf (decode z)) && decide (z ≠ []) && decide (encCnf (decode (z.drop 3)) = [])

theorem isClauseCode_encClause (C : Clause) : isClauseCode (encClause C) = true := by
  have h3 : (encClause C).drop 3 = C.flatMap encLit ++ encCnf [] := by simp [encClause, encCnf]
  simp only [isClauseCode, decode_encClause, encCnf_singleton, h3, decode_lits_append,
    ne_eq, encClause_ne_nil, not_false_eq_true, decide_true, Bool.and_true, Bool.true_and]
  simp [encCnf]

theorem isClauseCode_iff (z : Word) : isClauseCode z = true ↔ ∃ C, z = encClause C := by
  constructor
  · intro h
    simp only [isClauseCode, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, hne⟩, ht⟩ := h
    cases hG : decode z with
    | nil => rw [hG] at hc; exact absurd hc (by simpa [encCnf] using hne)
    | cons C G =>
        rw [hG, encCnf_cons'] at hc
        have h3 : z.drop 3 = C.flatMap encLit ++ encCnf G := by
          rw [hc]; simp [encClause]
        rw [h3, decode_lits_append] at ht
        have hG' : G = [] := encCnf_eq_nil ht
        subst hG'
        exact ⟨C, by simpa [encCnf] using hc⟩
  · rintro ⟨C, rfl⟩
    exact isClauseCode_encClause C

/-- The clause-code test as a Cobham term on `[z]`. -/
def clauseCodeT : Cob :=
  Cob.andT (Cob.eqW (.proj 0) (.comp decodeCnfT [.proj 0]))
    (Cob.andT (Cob.notT (Cob.eqW (.proj 0) .empty))
      (Cob.eqW (.comp decodeCnfT [.comp Cob.dropN [Cob.constT [true, true, true], .proj 0]])
        .empty))

theorem clauseCodeT_eval (z : Word) (rest : List Word) :
    clauseCodeT.eval (z :: rest) = bw (isClauseCode z) := by
  have h1 : (Cob.eqW (.proj 0) (.comp decodeCnfT [.proj 0])).eval (z :: rest) =
      bw (decide (z = encCnf (decode z))) := by
    simp [decodeCnfT_eval]
  have h2 : (Cob.notT (Cob.eqW (.proj 0) .empty)).eval (z :: rest) = bw (!decide (z = [])) :=
    Cob.eval_notT (by simp)
  have h3 : (Cob.eqW (.comp decodeCnfT [.comp Cob.dropN [Cob.constT [true, true, true], .proj 0]])
      .empty).eval (z :: rest) = bw (decide (encCnf (decode (z.drop 3)) = [])) := by
    simp [decodeCnfT_eval]
  unfold clauseCodeT
  rw [Cob.eval_andT h1 (Cob.eval_andT h2 h3), isClauseCode]
  simp [Bool.and_assoc]

/-! ### Initial clauses by position -/

/-- `z` occurs in `X` at the offset `p`, and the parts of `X` before and after it are canonical
CNF codes. -/
def posOK (X z : Word) (p : ℕ) : Bool :=
  decide (X.take p = encCnf (decode (X.take p))) && decide ((X.drop p).take z.length = z) &&
    decide ((X.drop p).drop z.length = encCnf (decode ((X.drop p).drop z.length)))

/-- **Soundness of the position test**: a clause code found at a canonical offset of the code
of `G` is the code of a clause of `G`. -/
theorem posOK_sound {G : Cnf} {C : Clause} {p : ℕ} (h : posOK (encCnf G) (encClause C) p = true) :
    C ∈ G := by
  simp only [posOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hA, hz⟩, hB⟩ := h
  set X := encCnf G with hX
  have hsplit : X = X.take p ++ ((X.drop p).take (encClause C).length ++
      (X.drop p).drop (encClause C).length) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [hz, hB, hA, ← encCnf_cons', ← encCnf_append, hX] at hsplit
  have := encCnf_injective hsplit
  rw [this]
  simp

/-- **Completeness of the position test**: every clause of `G` occurs at some offset of the
code of `G`, no larger than that code. -/
theorem posOK_complete {G : Cnf} {C : Clause} (h : C ∈ G) :
    ∃ p, p ≤ (encCnf G).length ∧ posOK (encCnf G) (encClause C) p = true := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  refine ⟨(encCnf s).length, ?_, ?_⟩
  · rw [encCnf_append]; simp
  · have hX : encCnf (s ++ C :: t) = encCnf s ++ (encClause C ++ encCnf t) := by
      rw [encCnf_append, encCnf_cons']
    simp [posOK, hX]

/-- The position test as a Cobham term on `[z, pk, pi, pj, seen, X]` (offset `|pk|`). -/
def posT : Cob :=
  let A : Cob := takeLenT (.proj 1) (.proj 5)
  let D : Cob := .comp Cob.dropN [.proj 1, .proj 5]
  let B : Cob := .comp Cob.dropN [.proj 0, D]
  Cob.andT (Cob.eqW A (.comp decodeCnfT [A]))
    (Cob.andT (Cob.eqW (takeLenT (.proj 0) D) (.proj 0)) (Cob.eqW B (.comp decodeCnfT [B])))

theorem posT_eval (z pk pi pj sn X : Word) :
    posT.eval [z, pk, pi, pj, sn, X] = bw (posOK X z pk.length) := by
  have hA : (takeLenT (.proj 1) (.proj 5)).eval [z, pk, pi, pj, sn, X] = X.take pk.length :=
    takeLenT_eval _ _ _ pk X (by simp) (by simp)
  have hD : (Cob.comp Cob.dropN [.proj 1, .proj 5]).eval [z, pk, pi, pj, sn, X] =
      X.drop pk.length := by simp
  have hZ : (takeLenT (.proj 0) (.comp Cob.dropN [.proj 1, .proj 5])).eval
      [z, pk, pi, pj, sn, X] = (X.drop pk.length).take z.length :=
    takeLenT_eval _ _ _ z _ (by simp) hD
  have hB : (Cob.comp Cob.dropN [.proj 0, .comp Cob.dropN [.proj 1, .proj 5]]).eval
      [z, pk, pi, pj, sn, X] = (X.drop pk.length).drop z.length := by simp
  have e1 : (Cob.eqW (takeLenT (.proj 1) (.proj 5))
      (.comp decodeCnfT [takeLenT (.proj 1) (.proj 5)])).eval [z, pk, pi, pj, sn, X] =
      bw (decide (X.take pk.length = encCnf (decode (X.take pk.length)))) := by
    rw [Cob.eval_eqW, Cob.eval_comp, List.map_cons, List.map_nil, hA, decodeCnfT_eval]
  have e2 : (Cob.eqW (takeLenT (.proj 0) (.comp Cob.dropN [.proj 1, .proj 5])) (.proj 0)).eval
      [z, pk, pi, pj, sn, X] = bw (decide ((X.drop pk.length).take z.length = z)) := by
    rw [Cob.eval_eqW, hZ]; simp
  have e3 : (Cob.eqW (.comp Cob.dropN [.proj 0, .comp Cob.dropN [.proj 1, .proj 5]])
      (.comp decodeCnfT [.comp Cob.dropN [.proj 0, .comp Cob.dropN [.proj 1, .proj 5]]])).eval
      [z, pk, pi, pj, sn, X] = bw (decide ((X.drop pk.length).drop z.length =
        encCnf (decode ((X.drop pk.length).drop z.length)))) := by
    rw [Cob.eval_eqW, hB, Cob.eval_comp, List.map_cons, List.map_nil, hB, decodeCnfT_eval]
  unfold posT
  simp only
  rw [Cob.eval_andT e1 (Cob.eval_andT e2 e3), posOK, Bool.and_assoc]

/-! ### The line test -/

/-- **The line test**: `z` is an initial clause found at the offset `|pk|` of the formula code `X`,
or the resolvent on the pivot `|pk|` of the seen lines number `|pi|` and `|pj|`, both present. -/
def rcLineOK (X : Word) (Seen : List Word) (z pk pi pj : Word) : Bool :=
  (isClauseCode z && posOK X z pk.length) ||
    (decide (rcLook Seen pi.length ≠ []) && decide (rcLook Seen pj.length ≠ []) &&
      decide (resolventT.eval [rcLook Seen pi.length, rcLook Seen pj.length,
        List.replicate pk.length true] = z))

/-- The seen line looked up by the index field at position `a` of `[z, pk, pi, pj, seen, X]`. -/
def rcLookT (a : ℕ) : Cob := .comp nthFieldT [Cob.unary (.proj a), .proj 4]

theorem rcLookT_eval (a : ℕ) (args : List Word) (Seen : List Word)
    (hs : args.getD 4 [] = encFieldList Seen) :
    (rcLookT a).eval args = rcLook Seen (args.getD a []).length := by
  unfold rcLookT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_unary, Cob.eval_proj, hs]
  rw [nthFieldT_eval, firstFieldT_total]
  rfl

/-- "Nonempty" as a Boolean-valued term. -/
def neT (t : Cob) : Cob := Cob.notT (Cob.eqW t .empty)

theorem neT_eval {t : Cob} {args : List Word} {w : Word} (h : t.eval args = w) :
    (neT t).eval args = bw (decide (w ≠ [])) := by
  unfold neT
  rw [Cob.eval_notT (p := decide (w = [])) (by simp [h])]
  simp

/-- The line test as a Cobham term on `[z, pk, pi, pj, encFieldList Seen, X]`. -/
def rcLineT : Cob :=
  Cob.orT (Cob.andT clauseCodeT posT)
    (Cob.andT (neT (rcLookT 2))
      (Cob.andT (neT (rcLookT 3))
        (Cob.eqW (.comp resolventT [rcLookT 2, rcLookT 3, Cob.unary (.proj 1)]) (.proj 0))))

/-- **The line test computes `rcLineOK`, on arbitrary words `z, pk, pi, pj`.** -/
theorem rcLineT_eval (z pk pi pj X : Word) (Seen : List Word) :
    rcLineT.eval [z, pk, pi, pj, encFieldList Seen, X] = bw (rcLineOK X Seen z pk pi pj) := by
  have hI : (rcLookT 2).eval [z, pk, pi, pj, encFieldList Seen, X] = rcLook Seen pi.length :=
    rcLookT_eval 2 _ Seen rfl
  have hJ : (rcLookT 3).eval [z, pk, pi, pj, encFieldList Seen, X] = rcLook Seen pj.length :=
    rcLookT_eval 3 _ Seen rfl
  have hR : (Cob.eqW (.comp resolventT [rcLookT 2, rcLookT 3, Cob.unary (.proj 1)])
      (.proj 0)).eval [z, pk, pi, pj, encFieldList Seen, X] =
      bw (decide (resolventT.eval [rcLook Seen pi.length, rcLook Seen pj.length,
        List.replicate pk.length true] = z)) := by
    rw [Cob.eval_eqW, Cob.eval_comp]
    simp only [List.map_cons, List.map_nil, hI, hJ, Cob.eval_unary, Cob.eval_proj,
      List.getD_cons_succ, List.getD_cons_zero]
  have hA : (Cob.andT clauseCodeT posT).eval [z, pk, pi, pj, encFieldList Seen, X] =
      bw (isClauseCode z && posOK X z pk.length) :=
    Cob.eval_andT (clauseCodeT_eval z _) (posT_eval _ _ _ _ _ _)
  unfold rcLineT
  rw [Cob.eval_orT hA (Cob.eval_andT (neT_eval hI) (Cob.eval_andT (neT_eval hJ) hR)), rcLineOK,
    Bool.and_assoc]

/-! ### Soundness and completeness of one line -/

/-- The clauses implied by `G`. -/
def Implied (G : Cnf) (C : Clause) : Prop := ∀ σ, cnfVal σ G = true → clauseVal σ C = true

/-- Every seen line is the code of a clause implied by `G`. -/
def SeenOK (G : Cnf) (Seen : List Word) : Prop := ∀ s ∈ Seen, ∃ C, s = encClause C ∧ Implied G C

/-- **The resolution rule is sound**, whatever the pivot. -/
theorem clauseVal_resolvent {σ : Word} {C D : Clause} (k : ℕ) (hC : clauseVal σ C = true)
    (hD : clauseVal σ D = true) : clauseVal σ (resolvent k C D) = true := by
  rw [clauseVal_eq_true] at hC hD ⊢
  obtain ⟨l, hl, hlv⟩ := hC
  obtain ⟨l', hl', hl'v⟩ := hD
  by_cases e1 : l = (true, k)
  · by_cases e2 : l' = (false, k)
    · subst e1; subst e2
      rw [litVal_true] at hlv; rw [litVal_false, hlv] at hl'v
      exact absurd hl'v (by decide)
    · exact ⟨l', List.mem_append_right _ (List.mem_filter.2 ⟨hl', by simpa using e2⟩), hl'v⟩
  · exact ⟨l, List.mem_append_left _ (List.mem_filter.2 ⟨hl, by simpa using e1⟩), hlv⟩

/-- **Soundness of the line test**: if every seen line codes a clause implied by `G`, an
accepted line codes a clause implied by `G`. -/
theorem rcLineOK_sound {G : Cnf} {Seen : List Word} {z pk pi pj : Word} (hS : SeenOK G Seen)
    (h : rcLineOK (encCnf G) Seen z pk pi pj = true) : ∃ C, z = encClause C ∧ Implied G C := by
  simp only [rcLineOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hz, hp⟩ | ⟨⟨hi, hj⟩, hr⟩
  · obtain ⟨C, rfl⟩ := (isClauseCode_iff z).1 hz
    exact ⟨C, rfl, fun σ hσ => cnfVal_eq_true.1 hσ C (posOK_sound hp)⟩
  · obtain ⟨C₁, e₁, h₁⟩ := hS _ (rcLook_mem hi)
    obtain ⟨C₂, e₂, h₂⟩ := hS _ (rcLook_mem hj)
    rw [e₁, e₂, resolventT_eval pk.length C₁ C₂ _ rfl] at hr
    exact ⟨_, hr.symm, fun σ hσ => clauseVal_resolvent _ (h₁ σ hσ) (h₂ σ hσ)⟩

theorem SeenOK.append {G : Cnf} {Seen : List Word} {z : Word} (hS : SeenOK G Seen)
    (hz : ∃ C, z = encClause C ∧ Implied G C) : SeenOK G (Seen ++ [z]) := by
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · exact hS s hs
  · rw [List.mem_singleton] at hs; subst hs; exact hz

/-- **An initial clause passes the line test** at its offset. -/
theorem rcLineOK_ax {G : Cnf} {C : Clause} {p : ℕ} (Seen : List Word) (pi pj : Word)
    (hp : posOK (encCnf G) (encClause C) p = true) :
    rcLineOK (encCnf G) Seen (encClause C) (List.replicate p true) pi pj = true := by
  simp [rcLineOK, isClauseCode_encClause, hp]

/-- **A resolvent of two seen lines passes the line test.** -/
theorem rcLineOK_res (X : Word) {Seen : List Word} {i j k : ℕ} {C₁ C₂ : Clause}
    (hi : i < Seen.length) (hj : j < Seen.length) (h₁ : Seen[i] = encClause C₁)
    (h₂ : Seen[j] = encClause C₂) :
    rcLineOK X Seen (encClause (resolvent k C₁ C₂)) (List.replicate k true)
      (List.replicate i true) (List.replicate j true) = true := by
  have e₁ : rcLook Seen i = encClause C₁ := by rw [rcLook_of_lt hi, h₁]
  have e₂ : rcLook Seen j = encClause C₂ := by rw [rcLook_of_lt hj, h₂]
  simp only [rcLineOK, List.length_replicate, e₁, e₂, resolventT_eval k C₁ C₂ _ rfl, ne_eq,
    encClause_ne_nil, not_false_eq_true, decide_true, Bool.and_self, Bool.or_true]

end Complexity
