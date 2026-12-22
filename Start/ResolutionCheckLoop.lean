/-
**The proof-line loop of the total resolution checker.**

The loop state is `rcEnc r Seen ok = pairW r (pairW (encFieldList Seen) (bw ok))`: the unread
rest `r` of the certificate (an arbitrary word), the lines read so far, and the verdict.  One step
reads four fields `z, pk, pi, pj` off `r` with the total parsers `ffst`/`frest`, tests the line
with `rcLineOK` (`Start/ResolutionCheckLine.lean`) and appends `z` to the seen lines.  Nothing is
assumed about the shape of the certificate.

* `rcStep`, `rcStepT` and **`rcStepT_eval`** — the Cobham step computes the pure step on every
  state;
* `rcLen_invariant` — the unread rest and the seen lines together never outgrow the certificate,
  so every state of `n` steps has length at most `4|r₀| + 2n + 5`;
* **`rcIterT_eval`** — the `Cob.iterT` loop run `|c|` times computes `(rcStep X)^[|c|]`;
* **`rcIter_sound`** — if the verdict is still true after any number of steps, every seen line is
  the code of a clause implied by `G` (for `X = encCnf G`);
* `rcFold` and **`rcIter_lines`** — on a well-formed certificate `encFieldList (encLines Ls)` the
  loop reads exactly the lines `Ls`.

The state projections (`remProjT`, `seenProjT`, `okProjT`), the line-record parsers
(`zT`, `pkT`, `piT`, `pjT`, `remNewT`), `seenNewT` and the record encoding `encLine`/`encLines`
are defined here.
-/

import Start.ResolutionCheckLine

set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace Complexity
open Complexity.Sat

/-! ### Line records, projections and parsers -/

/-- A line record `(z, k, i, j)` as the four fields `[z, 1^k, 1^i, 1^j]`. -/
def encLine (L : Word × ℕ × ℕ × ℕ) : List Word :=
  [L.1, List.replicate L.2.1 true, List.replicate L.2.2.1 true, List.replicate L.2.2.2 true]

/-- A list of line records as a list of fields. -/
def encLines (Ls : List (Word × ℕ × ℕ × ℕ)) : List Word := Ls.flatMap encLine

theorem encLines_cons (l : Word × ℕ × ℕ × ℕ) (Ls : List (Word × ℕ × ℕ × ℕ)) :
    encFieldList (encLines (l :: Ls)) =
      encFieldList (l.1 :: List.replicate l.2.1 true :: List.replicate l.2.2.1 true ::
        List.replicate l.2.2.2 true :: encLines Ls) := by
  simp [encLines, encLine, encFieldList, List.flatMap_cons]

/-- The unread rest of the certificate in the state `pairW r (pairW seen ok)`. -/
def remProjT : Cob := .comp fstTerm [.proj 0, .empty]
/-- The seen lines in the state. -/
def seenProjT : Cob := .comp fstTerm [.comp sndTerm [.proj 0, .empty], .empty]
/-- The verdict in the state. -/
def okProjT : Cob := .comp sndTerm [.comp sndTerm [.proj 0, .empty], .empty]
/-- The four fields of the next line record, and the rest after them. -/
def zT : Cob := .comp firstFieldT [remProjT]
def r1T : Cob := .comp restFieldT [remProjT]
def pkT : Cob := .comp firstFieldT [r1T]
def r2T : Cob := .comp restFieldT [r1T]
def piT : Cob := .comp firstFieldT [r2T]
def r3T : Cob := .comp restFieldT [r2T]
def pjT : Cob := .comp firstFieldT [r3T]
def remNewT : Cob := .comp restFieldT [r3T]
/-- The seen lines with the line just read appended. -/
def seenNewT : Cob := .comp Cob.concat [seenProjT, .comp encFieldT [zT]]

/-! ### State and pure step -/

/-- The encoded loop state. -/
def rcEnc (r : Word) (Seen : List Word) (ok : Bool) : Word :=
  pairW r (pairW (encFieldList Seen) (bw ok))

/-- The fields of the next line record and the rest after it. -/
def rcZ (r : Word) : Word := ffst r
def rcK (r : Word) : Word := ffst (frest r)
def rcI (r : Word) : Word := ffst (frest (frest r))
def rcJ (r : Word) : Word := ffst (frest (frest (frest r)))
def rcNext (r : Word) : Word := frest (frest (frest (frest r)))

/-- The pure loop step on `(unread rest, seen lines, verdict)`. -/
def rcStep (X : Word) (st : Word × List Word × Bool) : Word × List Word × Bool :=
  (rcNext st.1, st.2.1 ++ [rcZ st.1],
    st.2.2 && rcLineOK X st.2.1 (rcZ st.1) (rcK st.1) (rcI st.1) (rcJ st.1))

/-! ### The Cobham step -/

/-- The line test on the loop state, with the formula code at position 1. -/
def rcValidT : Cob := .comp rcLineT [zT, pkT, piT, pjT, seenProjT, .proj 1]

/-- The new verdict. -/
def rcOkT : Cob := Cob.andT okProjT rcValidT

/-- **The Cobham loop step.** -/
def rcStepT : Cob := .comp pairWT [remNewT, .comp pairWT [seenNewT, rcOkT]]

section Total

variable (r : Word) (Seen : List Word) (ok : Bool) (rest : List Word)

theorem remProjT_total : remProjT.eval (rcEnc r Seen ok :: rest) = r := by
  simp [remProjT, rcEnc, eval_fstTerm, fstOf_pairW]

theorem seenProjT_total : seenProjT.eval (rcEnc r Seen ok :: rest) = encFieldList Seen := by
  simp [seenProjT, rcEnc, eval_fstTerm, eval_sndTerm, fstOf_pairW, sndOf_pairW]

theorem okProjT_total : okProjT.eval (rcEnc r Seen ok :: rest) = bw ok := by
  simp [okProjT, rcEnc, eval_sndTerm, sndOf_pairW]

theorem zT_total : zT.eval (rcEnc r Seen ok :: rest) = rcZ r := by
  simp only [zT, Cob.eval_comp, List.map_cons, List.map_nil, remProjT_total, firstFieldT_total,
    rcZ]

theorem pkT_total : pkT.eval (rcEnc r Seen ok :: rest) = rcK r := by
  simp only [pkT, r1T, Cob.eval_comp, List.map_cons, List.map_nil, remProjT_total,
    firstFieldT_total, restFieldT_total, rcK]

theorem piT_total : piT.eval (rcEnc r Seen ok :: rest) = rcI r := by
  simp only [piT, r2T, r1T, Cob.eval_comp, List.map_cons, List.map_nil, remProjT_total,
    firstFieldT_total, restFieldT_total, rcI]

theorem pjT_total : pjT.eval (rcEnc r Seen ok :: rest) = rcJ r := by
  simp only [pjT, r3T, r2T, r1T, Cob.eval_comp, List.map_cons, List.map_nil, remProjT_total,
    firstFieldT_total, restFieldT_total, rcJ]

theorem remNewT_total : remNewT.eval (rcEnc r Seen ok :: rest) = rcNext r := by
  simp only [remNewT, r3T, r2T, r1T, Cob.eval_comp, List.map_cons, List.map_nil, remProjT_total,
    restFieldT_total, rcNext]

theorem encFieldList_append_single (Seen : List Word) (z : Word) :
    encFieldList (Seen ++ [z]) = encFieldList Seen ++ encField z := by
  simp [encFieldList, List.flatMap_append]

theorem seenNewT_total :
    seenNewT.eval (rcEnc r Seen ok :: rest) = encFieldList (Seen ++ [rcZ r]) := by
  simp only [seenNewT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_concat,
    seenProjT_total, zT_total, encFieldT_eval, encFieldList_append_single]

theorem rcOkT_total (X : Word) :
    rcOkT.eval (rcEnc r Seen ok :: X :: rest) =
      bw (ok && rcLineOK X Seen (rcZ r) (rcK r) (rcI r) (rcJ r)) := by
  have hv : rcValidT.eval (rcEnc r Seen ok :: X :: rest) =
      bw (rcLineOK X Seen (rcZ r) (rcK r) (rcI r) (rcJ r)) := by
    simp only [rcValidT, Cob.eval_comp, List.map_cons, List.map_nil, zT_total, pkT_total,
      piT_total, pjT_total, seenProjT_total, Cob.eval_proj, List.getD_cons_succ,
      List.getD_cons_zero]
    exact rcLineT_eval _ _ _ _ _ _
  exact Cob.eval_andT (okProjT_total r Seen ok _) hv

end Total

/-- **The Cobham step computes the pure step, on every state.** -/
theorem rcStepT_eval (X : Word) (st : Word × List Word × Bool) (rest : List Word) :
    rcStepT.eval (rcEnc st.1 st.2.1 st.2.2 :: X :: rest) =
      rcEnc (rcStep X st).1 (rcStep X st).2.1 (rcStep X st).2.2 := by
  obtain ⟨r, Seen, ok⟩ := st
  simp only [rcStepT, Cob.eval_comp, List.map_cons, List.map_nil, pairWT_eval]
  rw [remNewT_total, seenNewT_total, rcOkT_total]
  rfl

/-- The encoded state of a triple. -/
def rcEncS (st : Word × List Word × Bool) : Word := rcEnc st.1 st.2.1 st.2.2

theorem rcStepT_iter (X : Word) (rest : List Word) (st : Word × List Word × Bool) :
    ∀ n, (fun s => rcStepT.eval (s :: X :: rest))^[n] (rcEncS st) = rcEncS ((rcStep X)^[n] st)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', rcStepT_iter X rest st n, Function.iterate_succ_apply']
      exact rcStepT_eval X _ rest

/-! ### Length bound -/

theorem length_rcNext_le (r : Word) : (rcNext r).length ≤ (frest r).length := by
  unfold rcNext
  exact le_trans (length_frest_le _) (le_trans (length_frest_le _) (length_frest_le _))

/-- The unread rest and the seen lines never outgrow the certificate. -/
theorem rcLen_invariant (X r₀ : Word) :
    ∀ n, ((rcStep X)^[n] (r₀, [], true)).1.length +
        (((rcStep X)^[n] (r₀, [], true)).2.1.flatten).length ≤ r₀.length ∧
      ((rcStep X)^[n] (r₀, [], true)).2.1.length = n
  | 0 => by simp
  | n + 1 => by
      obtain ⟨ih1, ih2⟩ := rcLen_invariant X r₀ n
      rw [Function.iterate_succ_apply']
      set st := (rcStep X)^[n] (r₀, [], true)
      have h1 := length_rcNext_le st.1
      have h2 := length_ffst_add_frest st.1
      refine ⟨?_, ?_⟩
      · simp only [rcStep, List.flatten_append, List.length_append, List.flatten_cons,
          List.flatten_nil, List.append_nil, rcZ]
        omega
      · simp [rcStep, ih2]

theorem length_bw_le (b : Bool) : (bw b).length ≤ 1 := by cases b <;> simp [bw]

theorem length_rcEnc_le (X r₀ : Word) (n : ℕ) :
    (rcEncS ((rcStep X)^[n] (r₀, [], true))).length ≤ 4 * r₀.length + 2 * n + 5 := by
  obtain ⟨h1, h2⟩ := rcLen_invariant X r₀ n
  set st := (rcStep X)^[n] (r₀, [], true)
  have h3 := length_bw_le st.2.2
  simp only [rcEncS, rcEnc, length_pairW, encFieldList_length]
  omega

/-! ### The loop as a Cobham term -/

/-- The initial state `rcEnc r₀ [] true` from the context `[X, r₀, c]`. -/
def rcInitT : Cob := .comp pairWT [.proj 1, .comp pairWT [Cob.constT [], Cob.constT [true]]]

/-- The bound `4|r₀| + 2|c| + 5` from the context `[X, r₀, c]`. -/
def rcBoundT : Cob := Cob.catL [.proj 1, .proj 1, .proj 1, .proj 1, .proj 2, .proj 2,
  Cob.constT (List.replicate 5 true)]

/-- The loop: `|c|` steps on the context `[X, r₀, c]`. -/
def rcIterT : Cob := Cob.iterT rcInitT rcStepT rcBoundT 3

theorem rcInitT_eval (X r₀ c : Word) : rcInitT.eval [X, r₀, c] = rcEncS (r₀, [], true) := by
  simp [rcInitT, pairWT_eval, rcEncS, rcEnc, encFieldList, bw]

theorem rcBoundT_eval (X r₀ c : Word) :
    (rcBoundT.eval [X, r₀, c]).length = 4 * r₀.length + 2 * c.length + 5 := by
  simp [rcBoundT]
  omega

/-- **The loop computes `|c|` pure steps from `(r₀, [], true)`.** -/
theorem rcIterT_eval (X r₀ c : Word) :
    rcIterT.eval [c, X, r₀, c] = rcEncS ((rcStep X)^[c.length] (r₀, [], true)) := by
  have h := Cob.eval_iterT rcInitT rcStepT rcBoundT [X, r₀, c] c (by
    intro j _ hj
    rw [rcInitT_eval, rcStepT_iter X [r₀, c] (r₀, [], true) j, rcBoundT_eval]
    have := length_rcEnc_le X r₀ j
    omega)
  rw [rcInitT_eval, rcStepT_iter X [r₀, c] (r₀, [], true)] at h
  exact h

/-! ### Soundness of the loop -/

/-- **Soundness of the loop**: while the verdict is true, every seen line is the code of a clause
implied by `G`. -/
theorem rcIter_sound (G : Cnf) (r₀ : Word) :
    ∀ n, ((rcStep (encCnf G))^[n] (r₀, [], true)).2.2 = true →
      SeenOK G ((rcStep (encCnf G))^[n] (r₀, [], true)).2.1
  | 0 => by intro _ s hs; simp at hs
  | n + 1 => by
      intro h
      rw [Function.iterate_succ_apply'] at h ⊢
      set st := (rcStep (encCnf G))^[n] (r₀, [], true)
      simp only [rcStep, Bool.and_eq_true] at h ⊢
      exact (rcIter_sound G r₀ n h.1).append (rcLineOK_sound (rcIter_sound G r₀ n h.1) h.2)

/-! ### Well-formed certificates -/

/-- The verdict of the line test along a list of line records, from the seen lines `Seen`. -/
def rcFold (X : Word) : List (Word × ℕ × ℕ × ℕ) → List Word → Bool → Bool
  | [], _, ok => ok
  | l :: Ls, Seen, ok => rcFold X Ls (Seen ++ [l.1])
      (ok && rcLineOK X Seen l.1 (List.replicate l.2.1 true) (List.replicate l.2.2.1 true)
        (List.replicate l.2.2.2 true))

theorem rcStep_line (X : Word) (l : Word × ℕ × ℕ × ℕ) (Ls : List (Word × ℕ × ℕ × ℕ))
    (Seen : List Word) (ok : Bool) :
    rcStep X (encFieldList (encLines (l :: Ls)), Seen, ok) =
      (encFieldList (encLines Ls), Seen ++ [l.1],
        ok && rcLineOK X Seen l.1 (List.replicate l.2.1 true) (List.replicate l.2.2.1 true)
          (List.replicate l.2.2.2 true)) := by
  simp only [rcStep, encLines_cons, rcZ, rcK, rcI, rcJ, rcNext, ffst_fieldList, frest_fieldList]

/-- **On a well-formed certificate the loop reads exactly its line records.** -/
theorem rcIter_lines (X : Word) :
    ∀ (Ls : List (Word × ℕ × ℕ × ℕ)) (Seen : List Word) (ok : Bool),
      (rcStep X)^[Ls.length] (encFieldList (encLines Ls), Seen, ok) =
        ([], Seen ++ Ls.map (·.1), rcFold X Ls Seen ok)
  | [], Seen, ok => by simp [encLines, encFieldList, rcFold]
  | l :: Ls, Seen, ok => by
      rw [List.length_cons, Function.iterate_succ_apply, rcStep_line, rcIter_lines X Ls]
      simp [rcFold]

end Complexity
