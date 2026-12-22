/-
**The Cobham decoder fold: `encDStT` computes the encoded decoder state of a word.**

The decoder state transition `stepBitT` (from `Start/CobhamStateStep.lean`) reads the state from
argument 1.  This module folds it over the input word with `Cob.bRec`:

    encDStT = Cob.bRec (const encDinit) (stepBitT false) (stepBitT true) bdT

with bound `bdT u = 1^{128·(|u|+1)^3}`, large enough by `encSt_drunFrom_length`.  The main result
`encDStT_eval : encDStT.eval (u :: rest) = encSt (drunFrom dinit u)` states that the Cobham term
computes the encoded decoder state `encSt (drun u)`.
-/

import Start.CobhamStateBound
import Start.NPInter
import Start.CobhamStateStep
import Start.CobhamCond
import Start.BinArith
namespace Complexity
open Complexity
open Complexity.Sat

def encDinit : Word := [false] ++ [true,true,true,false,false,false,false] ++ [false] ++ [false,false]

theorem encSt_dinit : encSt dinit = encDinit := by
  simp [encSt, dinit, encField, encCnf, encClause, encPhase, encDinit]

/-- Bound term `1^{128·(|u|+1)^3}`: 128 copies of the cube of the length `|u|+1`. -/
def bdT : Cob :=
  .comp .smash
    [ .comp (Cob.pre (List.replicate 128 true) .empty) []
    , .comp .smash
        [ .comp (.app true) [.proj 0]
        , .comp .smash [.comp (.app true) [.proj 0], .comp (.app true) [.proj 0]] ] ]

theorem bdT_eval (u : Word) (rest : List Word) :
    bdT.eval (u :: rest) = List.replicate (128 * (u.length + 1) ^ 3) true := by
  simp [bdT, Cob.eval_comp, Cob.eval_smash, Cob.eval_app, Cob.eval_pre, Cob.eval_empty,
    Cob.eval_proj]
  ring


def encDStT : Cob :=
  Cob.bRec (Cob.pre encDinit .empty) (stepBitT false) (stepBitT true) bdT

theorem encDStT_eval : ∀ (u : Word) (rest : List Word),
    encDStT.eval (u :: rest) = encSt (drunFrom dinit u) := by
  intro u
  induction u with
  | nil =>
    intro rest
    simp only [encDStT, Cob.eval_bRec_nil, Cob.eval_pre, Cob.eval_empty]
    rw [show encDinit = encSt dinit from encSt_dinit.symm]
    rfl
  | cons b x ih =>
    intro rest
    simp only [encDStT, Cob.eval_bRec_cons]
    have hih := ih rest
    have hstep : (if b then stepBitT true else stepBitT false).eval
        (x :: encDStT.eval (x :: rest) :: rest) = encSt (drunFrom dinit (b :: x)) := by
      rw [hih]
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        rw [stepBitT_eval_cons' false (drunFrom dinit x) x rest]
        rfl
      · simp only [ite_true]
        rw [stepBitT_eval_cons' true (drunFrom dinit x) x rest]
        rfl
    -- rewrite the recursive state inside the goal and then the take bound
    have hval : (if b then stepBitT true else stepBitT false).eval
        (x :: encDStT.eval (x :: rest) :: rest) = encSt (drunFrom dinit (b :: x)) := hstep
    -- simplify the goal's recursive state first using the definitional unfolding of encDStT
    have hrec : encDStT.eval (x :: rest) = encSt (drunFrom dinit x) := hih
    rw [bdT_eval, List.length_replicate]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      show List.take (128 * ((false :: x).length + 1) ^ 3)
        ((stepBitT false).eval (x :: encDStT.eval (x :: rest) :: rest)) = _
      rw [hrec, stepBitT_eval_cons' false (drunFrom dinit x) x rest]
      have heq : dstep false (drunFrom dinit x) = drunFrom dinit (false :: x) := rfl
      rw [heq]
      refine List.take_of_length_le ?_
      have h := encSt_drunFrom_length (false :: x)
      simp only [List.length_cons] at h
      have he : ((false :: x).length + 1) ^ 3 = (x.length + 2) ^ 3 := by simp
      rw [he] at *
      have hle : 100 * (x.length + 2) ^ 3 ≤ 128 * (x.length + 2) ^ 3 := by
        have : 0 ≤ (x.length + 2) ^ 3 := by positivity
        omega
      exact le_trans h hle
    · simp only [ite_true]
      show List.take (128 * ((true :: x).length + 1) ^ 3)
        ((stepBitT true).eval (x :: encDStT.eval (x :: rest) :: rest)) = _
      rw [hrec, stepBitT_eval_cons' true (drunFrom dinit x) x rest]
      have heq : dstep true (drunFrom dinit x) = drunFrom dinit (true :: x) := rfl
      rw [heq]
      refine List.take_of_length_le ?_
      have h := encSt_drunFrom_length (true :: x)
      simp only [List.length_cons] at h
      have he : ((true :: x).length + 1) ^ 3 = (x.length + 2) ^ 3 := by simp
      rw [he] at *
      have hle : 100 * (x.length + 2) ^ 3 ≤ 128 * (x.length + 2) ^ 3 := by
        have : 0 ≤ (x.length + 2) ^ 3 := by positivity
        omega
      exact le_trans h hle

/-- The decoded state of the input word: `encSt (drun u)`. -/
theorem encDStT_drun (u : Word) : encDStT.eval [u] = encSt (drun u) := by
  simpa [drun] using encDStT_eval u []

/-- The `done` field of the encoded decoder state is the code of the decoded CNF. -/
theorem doneFieldT_eval_drun (u : Word) :
    doneFieldT.eval [encDStT.eval [u]] = encCnf (decode u) := by
  rw [encDStT_drun]
  have := doneFieldT_eval (drun u)
  rwa [show (drun u).done = decode u from rfl] at this

def decodeCnfT : Cob := .comp doneFieldT [.comp encDStT [.proj 0]]

theorem decodeCnfT_eval (x : Word) : decodeCnfT.eval [x] = encCnf (decode x) := by
  simp only [decodeCnfT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj,
    List.getD_cons_zero]
  exact doneFieldT_eval_drun x

-- Define the Cobham term computing the `decode x` re-encoding from the first projection,
-- and from the second projection. 
-- fstTerm.eval [x, []] = fstOf x, sndTerm similar. In a composition of two args [π] we need
-- evaluate fstTerm at [π, []]: term = fstTerm.comp [.proj 0, .empty].
def fstProjT : Cob := .comp fstTerm [.proj 0, .empty]
def sndProjT : Cob := .comp sndTerm [.proj 0, .empty]

theorem fstProjT_eval (π : Word) : fstProjT.eval [π] = fstOf π := by
  simp only [fstProjT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, Cob.eval_empty,
    List.getD_cons_zero]
  rw [eval_fstTerm]

theorem sndProjT_eval (π : Word) : sndProjT.eval [π] = sndOf π := by
  simp only [sndProjT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, Cob.eval_empty,
    List.getD_cons_zero]
  rw [eval_sndTerm]

-- Now decodeCnfT applied to projection: encCnf (decode (fstOf π)).
def decodeFstT : Cob := .comp decodeCnfT [fstProjT]
theorem decodeFstT_eval (π : Word) : decodeFstT.eval [π] = encCnf (decode (fstOf π)) := by
  simp only [decodeFstT, Cob.eval_comp, List.map_cons, List.map_nil, fstProjT_eval]
  exact decodeCnfT_eval (fstOf π)

def decodeSndT : Cob := .comp decodeCnfT [sndProjT]
theorem decodeSndT_eval (π : Word) : decodeSndT.eval [π] = encCnf (decode (sndOf π)) := by
  simp only [decodeSndT, Cob.eval_comp, List.map_cons, List.map_nil, sndProjT_eval]
  exact decodeCnfT_eval (sndOf π)


theorem encClause_injective {C D : Clause} (h : encClause C = encClause D) : C = D := by
  have h1 := drunFrom_encClause ⟨[], [], 0, .main⟩ rfl rfl rfl C
  have h2 := drunFrom_encClause ⟨[], [], 0, .main⟩ rfl rfl rfl D
  rw [h] at h1
  have : ({ done := C :: [], cur := [], ticks := 0, phase := .main } : DSt) =
      ⟨D :: [], [], 0, .main⟩ := by
    rw [← h1, h2]
  simp only [DSt.mk.injEq] at this
  exact List.cons.inj this.1 |>.1

theorem encCnf_injective {F G : Cnf} (h : encCnf F = encCnf G) : F = G := by
  have h1 := drun_encCnf F
  have h2 := drun_encCnf G
  rw [h] at h1
  have : ({ done := F, cur := [], ticks := 0, phase := .main } : DSt) =
      ⟨G, [], 0, .main⟩ := by
    rw [← h1, h2]
  simpa using this


end Complexity
