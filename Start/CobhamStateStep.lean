/-
**Cobham terms for the decoder state transitions of the CNF token reader.**

`Start/CobhamStateEncoding.lean` encodes `DSt` as a word.  This module builds the Cobham pieces
that rebuild an encoded state with one field changed: `rebuildT` (from the four field contents),
`setPhaseT` (the `main,false` and `esc,false` transitions), and `stepMainTrueT` (the
`main,true` transition, incrementing the unary tick counter).  Each comes with an evaluation
lemma against the encoded `dstep` result.
-/

import Start.CobhamStateEncoding
import Start.CobhamCond
import Start.BinArith
namespace Complexity
open Complexity
open Complexity.Sat

def encFieldFromContent : Cob :=
  Cob.catL [(Cob.unary (.proj 0)), (Cob.constT [false]), (.proj 0)]

theorem encFieldFromContent_eval (w : Word) :
    encFieldFromContent.eval [w] = encField w := by
  unfold encFieldFromContent encField
  simp [Cob.eval_catL, Cob.eval_constT, Cob.eval_unary, Cob.eval_proj]

def rebuildT : Cob :=
  Cob.catL
    [ encFieldFromContent.comp [.proj 0]
    , encFieldFromContent.comp [.proj 1]
    , encFieldFromContent.comp [.proj 2]
    , .proj 3 ]

theorem rebuildT_eval (a b c p : Word) :
    rebuildT.eval [a, b, c, p] = encField a ++ encField b ++ encField c ++ p := by
  unfold rebuildT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_comp, Cob.eval_proj,
    List.getD_cons_zero, List.getD_cons_succ, encFieldFromContent_eval]
  simp [List.append_assoc]

-- The six cases on (phase, bit). Build the phase-changing steps that leave done/cur/ticks unchanged:
-- main,false : phase := esc
-- esc,false  : phase := esc2
-- esc2,false : phase := main (also pushes cur into done; but here ignore)

/-- `setPhaseT p` rebuilds encSt with the same three fields and a fixed phase word `p`. -/
def setPhaseT (p : Word) : Cob :=
  .comp rebuildT
    [.comp doneFieldT [.proj 0], .comp curFieldT [.proj 0], .comp ticksFieldT [.proj 0],
     Cob.constT p]

theorem setPhaseT_eval (p : Word) (d : DSt) :
    (setPhaseT p).eval [encSt d] =
      encField (encCnf d.done) ++ encField (encClause d.cur) ++
        encField (List.replicate d.ticks true) ++ p := by
  unfold setPhaseT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero]
  rw [doneFieldT_eval d, curFieldT_eval d, ticksFieldT_eval d, Cob.eval_constT]
  rw [rebuildT_eval]

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

theorem dstep_main_false (d : DSt) (hp : d.phase = .main) :
    dstep false d = { d with phase := .esc } := by
  cases d with
  | mk done cur ticks phase => simp only at hp; subst hp; rfl

theorem dstep_esc_false (d : DSt) (hp : d.phase = .esc) :
    dstep false d = { d with phase := .esc2 } := by
  cases d with
  | mk done cur ticks phase => simp only at hp; subst hp; rfl

theorem setPhaseT_main_false (d : DSt) (hp : d.phase = .main) :
    (setPhaseT [false, true]).eval [encSt d] = encSt (dstep false d) := by
  rw [dstep_main_false d hp]
  rw [setPhaseT_eval]
  unfold encSt; simp [encPhase]

theorem setPhaseT_esc_false (d : DSt) (hp : d.phase = .esc) :
    (setPhaseT [true, false]).eval [encSt d] = encSt (dstep false d) := by
  rw [dstep_esc_false d hp]
  rw [setPhaseT_eval]
  unfold encSt; simp [encPhase]


theorem dstep_main_true (d : DSt) (hp : d.phase = .main) :
    dstep true d = { d with ticks := d.ticks + 1 } := by
  cases d with
  | mk done cur ticks phase => simp only at hp; subst hp; rfl

def stepMainTrueT : Cob :=
  .comp rebuildT
    [.comp doneFieldT [.proj 0], .comp curFieldT [.proj 0],
     .comp (.app true) [.comp ticksFieldT [.proj 0]], Cob.constT [false, false]]

theorem stepMainTrueT_eval (d : DSt) (hp : d.phase = .main) :
    stepMainTrueT.eval [encSt d] = encSt (dstep true d) := by
  rw [dstep_main_true d hp]
  unfold stepMainTrueT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero]
  rw [doneFieldT_eval d, curFieldT_eval d]
  have h3 : (Cob.app true).eval [ticksFieldT.eval [encSt d]] =
      true :: ticksFieldT.eval [encSt d] := by simp
  rw [h3]
  rw [ticksFieldT_eval d]
  simp only [Cob.eval_constT]
  rw [rebuildT_eval]
  unfold encSt
  have hp' : d.phase = .main := hp
  rw [hp']
  rfl


/-- `encLitT s` builds the code of the literal `(s, k)` from the unary word `1^k` in argument 0. -/
def encLitT (s : Bool) : Cob :=
  Cob.catL [(Cob.constT (if s then [true,false,false] else [true,false])), Cob.unary (.proj 0)]

theorem encLitT_eval (s : Bool) (w : Word) :
    (encLitT s).eval [w] = encLit (s, w.length) := by
  unfold encLitT encLit
  cases s <;> simp [Cob.eval_catL, Cob.eval_constT, Cob.eval_unary, Cob.eval_proj]

def newCurT (s : Bool) : Cob :=
  Cob.catL
    [ Cob.constT [false, false, false]
    , .comp (encLitT s) [.comp ticksFieldT [.proj 0]]
    , Cob.tailN 3 (.comp curFieldT [.proj 0]) ]

theorem newCurT_eval (s : Bool) (d : DSt) :
    (newCurT s).eval [encSt d] =
      [false, false, false] ++ encLit (s, d.ticks) ++ (encClause d.cur).drop 3 := by
  unfold newCurT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil]
  rw [Cob.eval_constT]
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
    encLitT_eval, ticksFieldT_eval, Cob.eval_tailN, curFieldT_eval, List.length_replicate]
  simp

theorem encClause_cons (s : Bool) (k : ℕ) (C : Clause) :
    encClause ((s, k) :: C) = [false, false, false] ++ encLit (s, k) ++ (encClause C).drop 3 := by
  simp [encClause, List.flatMap_cons]

/-- The step term for `(esc, true)`: `cur := (false, ticks) :: cur`, `ticks := 0`, phase `main`. -/
def stepEscTrueT : Cob :=
  .comp rebuildT
    [ .comp doneFieldT [.proj 0]
    , newCurT false
    , Cob.constT [] -- ticks := 1^0 = []
    , Cob.constT [false, false] ]

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

theorem dstep_esc_true (d : DSt) (hp : d.phase = .esc) :
    dstep true d = { done := d.done, cur := (false, d.ticks) :: d.cur, ticks := 0, phase := .main } := by
  cases d with
  | mk done cur ticks phase => simp only at hp; subst hp; rfl

theorem stepEscTrueT_eval (d : DSt) (hp : d.phase = .esc) :
    stepEscTrueT.eval [encSt d] = encSt (dstep true d) := by
  rw [dstep_esc_true d hp]
  unfold stepEscTrueT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero]
  rw [doneFieldT_eval d, newCurT_eval false d, Cob.eval_constT, Cob.eval_constT]
  rw [rebuildT_eval]
  unfold encSt encPhase
  rw [encClause_cons false d.ticks d.cur]
  simp

/-- The step term for `(esc2, true)`: `cur := (true, ticks) :: cur`, `ticks := 0`, phase `main`. -/
def stepEsc2TrueT : Cob :=
  .comp rebuildT
    [ .comp doneFieldT [.proj 0]
    , newCurT true
    , Cob.constT []
    , Cob.constT [false, false] ]

theorem dstep_esc2_true (d : DSt) (hp : d.phase = .esc2) :
    dstep true d = { done := d.done, cur := (true, d.ticks) :: d.cur, ticks := 0, phase := .main } := by
  cases d with
  | mk done cur ticks phase => simp only at hp; subst hp; rfl

theorem stepEsc2TrueT_eval (d : DSt) (hp : d.phase = .esc2) :
    stepEsc2TrueT.eval [encSt d] = encSt (dstep true d) := by
  rw [dstep_esc2_true d hp]
  unfold stepEsc2TrueT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero]
  rw [doneFieldT_eval d, newCurT_eval true d, Cob.eval_constT, Cob.eval_constT]
  rw [rebuildT_eval]
  unfold encSt encPhase
  rw [encClause_cons true d.ticks d.cur]
  simp



def newDoneT : Cob :=
  Cob.catL [ .comp curFieldT [.proj 0], .comp doneFieldT [.proj 0] ]

theorem newDoneT_eval (d : DSt) :
    newDoneT.eval [encSt d] = encClause d.cur ++ encCnf d.done := by
  unfold newDoneT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_comp, Cob.eval_proj,
    List.getD_cons_zero, curFieldT_eval, doneFieldT_eval]
  simp

def stepEsc2FalseT : Cob :=
  .comp rebuildT
    [ newDoneT
    , Cob.constT [false, false, false]
    , Cob.constT []
    , Cob.constT [false, false] ]

theorem dstep_esc2_false (d : DSt) (hp : d.phase = .esc2) :
    dstep false d = { done := d.cur :: d.done, cur := [], ticks := 0, phase := .main } := by
  cases d with
  | mk done cur ticks phase => simp only at hp; subst hp; rfl

theorem encCnf_cons (C : Clause) (F : Cnf) :
    encCnf (C :: F) = encClause C ++ encCnf F := by
  simp [encCnf, List.flatMap_cons]

theorem stepEsc2FalseT_eval (d : DSt) (hp : d.phase = .esc2) :
    stepEsc2FalseT.eval [encSt d] = encSt (dstep false d) := by
  rw [dstep_esc2_false d hp]
  unfold stepEsc2FalseT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil]
  rw [newDoneT_eval, Cob.eval_constT, Cob.eval_constT, Cob.eval_constT, rebuildT_eval]
  unfold encSt encPhase
  simp [encCnf_cons, encClause]


def onState (T : Cob) : Cob := T.comp [.proj 1]

def stepBitT (b : Bool) : Cob :=
  Cob.iteT (onState isMainT)
    (if b then onState stepMainTrueT else onState (setPhaseT [false, true]))
    (Cob.iteT (onState isEscT)
      (if b then onState stepEscTrueT else onState (setPhaseT [true, false]))
      (if b then onState stepEsc2TrueT else onState stepEsc2FalseT))

theorem stepBitT_eval_main_true (d : DSt) (hp : d.phase = .main) :
    (stepBitT true).eval [[], encSt d] = encSt (dstep true d) := by
  unfold stepBitT
  simp only [ite_true, Cob.iteT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_iteC]
  have hc : (onState isMainT).eval [[], encSt d] = bw true := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, isMainT_eval, hp]
  have hs : (onState stepMainTrueT).eval [[], encSt d] = encSt (dstep true d) := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, stepMainTrueT_eval d hp]
  rw [hc, hs]
  simp [bw]

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

theorem stepBitT_eval_main_false (d : DSt) (hp : d.phase = .main) :
    (stepBitT false).eval [[], encSt d] = encSt (dstep false d) := by
  unfold stepBitT
  simp only [Bool.false_eq_true, ite_false, Cob.iteT, Cob.eval_comp, List.map_cons, List.map_nil,
    Cob.eval_iteC]
  have hc : (onState isMainT).eval [[], encSt d] = bw true := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, isMainT_eval, hp]
  have hs : (onState (setPhaseT [false, true])).eval [[], encSt d] = encSt (dstep false d) := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, setPhaseT_main_false d hp]
  rw [hc, hs]; simp [bw]

theorem stepBitT_eval_esc_true (d : DSt) (hp : d.phase = .esc) :
    (stepBitT true).eval [[], encSt d] = encSt (dstep true d) := by
  unfold stepBitT
  simp only [ite_true, Cob.iteT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_iteC]
  have hm : (onState isMainT).eval [[], encSt d] = bw false := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, isMainT_eval, hp]
  have he : (onState isEscT).eval [[], encSt d] = bw true := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, isEscT_eval, hp]
  have hs : (onState stepEscTrueT).eval [[], encSt d] = encSt (dstep true d) := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, stepEscTrueT_eval d hp]
  rw [hm, he, hs]
  simp [bw]

theorem stepBitT_eval_esc_false (d : DSt) (hp : d.phase = .esc) :
    (stepBitT false).eval [[], encSt d] = encSt (dstep false d) := by
  unfold stepBitT
  simp only [Bool.false_eq_true, ite_false, Cob.iteT, Cob.eval_comp, List.map_cons, List.map_nil,
    Cob.eval_iteC]
  have hm : (onState isMainT).eval [[], encSt d] = bw false := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, isMainT_eval, hp]
  have he : (onState isEscT).eval [[], encSt d] = bw true := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, isEscT_eval, hp]
  have hs : (onState (setPhaseT [true, false])).eval [[], encSt d] = encSt (dstep false d) := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, setPhaseT_esc_false d hp]
  rw [hm, he, hs]; simp [bw]

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

theorem stepBitT_eval_esc2_true (d : DSt) (hp : d.phase = .esc2) :
    (stepBitT true).eval [[], encSt d] = encSt (dstep true d) := by
  unfold stepBitT
  simp only [ite_true, Cob.iteT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_iteC]
  have hm : (onState isMainT).eval [[], encSt d] = bw false := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, isMainT_eval, hp]
  have he : (onState isEscT).eval [[], encSt d] = bw false := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, isEscT_eval, hp]
  have hs : (onState stepEsc2TrueT).eval [[], encSt d] = encSt (dstep true d) := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, stepEsc2TrueT_eval d hp]
  rw [hm, he, hs]
  simp [bw]

theorem stepBitT_eval_esc2_false (d : DSt) (hp : d.phase = .esc2) :
    (stepBitT false).eval [[], encSt d] = encSt (dstep false d) := by
  unfold stepBitT
  simp only [Bool.false_eq_true, ite_false, Cob.iteT, Cob.eval_comp, List.map_cons, List.map_nil,
    Cob.eval_iteC]
  have hm : (onState isMainT).eval [[], encSt d] = bw false := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, isMainT_eval, hp]
  have he : (onState isEscT).eval [[], encSt d] = bw false := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, isEscT_eval, hp]
  have hs : (onState stepEsc2FalseT).eval [[], encSt d] = encSt (dstep false d) := by
    simp [onState, Cob.eval_comp, Cob.eval_proj, stepEsc2FalseT_eval d hp]
  rw [hm, he, hs]; simp [bw]


/-- The generic transition: for any state (not just phase-constrained). -/
theorem stepBitT_eval_true (d : DSt) :
    (stepBitT true).eval [[], encSt d] = encSt (dstep true d) := by
  cases hp : d.phase with
  | main => exact stepBitT_eval_main_true d hp
  | esc => exact stepBitT_eval_esc_true d hp
  | esc2 => exact stepBitT_eval_esc2_true d hp

theorem stepBitT_eval_false (d : DSt) :
    (stepBitT false).eval [[], encSt d] = encSt (dstep false d) := by
  cases hp : d.phase with
  | main => exact stepBitT_eval_main_false d hp
  | esc => exact stepBitT_eval_esc_false d hp
  | esc2 => exact stepBitT_eval_esc2_false d hp


/-- A rewriting helper: stepBitT b on `x :: st :: rest` equals on `[] :: st :: rest`. -/
theorem onState_eval_cons (T : Cob) (x st : Word) (rest : List Word) :
    (onState T).eval (x :: st :: rest) = T.eval [st] := by
  simp [onState, Cob.eval_comp, Cob.eval_proj]

-- Prove the general statement: for arbitrary args list with second element st, stepBitT b
-- equals the evaluation on [[], st, ...] i.e. [ [], st ] (rest irrelevant as stepBitT only uses proj 1).
theorem stepBitT_eval_cons (b : Bool) (d : DSt) (x : Word) (rest : List Word) :
    (stepBitT b).eval (x :: encSt d :: rest) = (stepBitT b).eval [[], encSt d] := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, stepBitT]
    simp only [Cob.iteT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_iteC]
    -- both sides are if-tests on onState ... ; use congruence on the tests
    have h1 : (onState isMainT).eval (x :: encSt d :: rest) =
        (onState isMainT).eval [[], encSt d] := by
      simp [onState, Cob.eval_comp, Cob.eval_proj]
    have h2 : (onState isEscT).eval (x :: encSt d :: rest) =
        (onState isEscT).eval [[], encSt d] := by
      simp [onState, Cob.eval_comp, Cob.eval_proj]
    have h3 : (onState (setPhaseT [false, true])).eval (x :: encSt d :: rest) =
        (onState (setPhaseT [false, true])).eval [[], encSt d] := by
      simp [onState, Cob.eval_comp, Cob.eval_proj]
    have h4 : (onState (setPhaseT [true, false])).eval (x :: encSt d :: rest) =
        (onState (setPhaseT [true, false])).eval [[], encSt d] := by
      simp [onState, Cob.eval_comp, Cob.eval_proj]
    have h5 : (onState stepEsc2FalseT).eval (x :: encSt d :: rest) =
        (onState stepEsc2FalseT).eval [[], encSt d] := by
      simp [onState, Cob.eval_comp, Cob.eval_proj]
    simp only [h1, h2, h3, h4, h5]
  · simp only [ite_true, stepBitT]
    simp only [Cob.iteT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_iteC]
    have h1 : (onState isMainT).eval (x :: encSt d :: rest) =
        (onState isMainT).eval [[], encSt d] := by
      simp [onState, Cob.eval_comp, Cob.eval_proj]
    have h2 : (onState isEscT).eval (x :: encSt d :: rest) =
        (onState isEscT).eval [[], encSt d] := by
      simp [onState, Cob.eval_comp, Cob.eval_proj]
    have h3 : (onState stepMainTrueT).eval (x :: encSt d :: rest) =
        (onState stepMainTrueT).eval [[], encSt d] := by
      simp [onState, Cob.eval_comp, Cob.eval_proj]
    have h4 : (onState stepEscTrueT).eval (x :: encSt d :: rest) =
        (onState stepEscTrueT).eval [[], encSt d] := by
      simp [onState, Cob.eval_comp, Cob.eval_proj]
    have h5 : (onState stepEsc2TrueT).eval (x :: encSt d :: rest) =
        (onState stepEsc2TrueT).eval [[], encSt d] := by
      simp [onState, Cob.eval_comp, Cob.eval_proj]
    simp only [h1, h2, h3, h4, h5]

theorem stepBitT_eval_cons' (b : Bool) (d : DSt) (x : Word) (rest : List Word) :
    (stepBitT b).eval (x :: encSt d :: rest) = encSt (dstep b d) := by
  rw [stepBitT_eval_cons]
  cases b
  · exact stepBitT_eval_false d
  · exact stepBitT_eval_true d


end Complexity
