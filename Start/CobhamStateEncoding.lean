/-
**The decoder state of the CNF token reader as a word and its Cobham field extractors.**

`Start/Sat.lean` decodes a binary word into a CNF by a right-to-left fold over the token code,
with a state `DSt = (done, cur, ticks, phase)`.  This module fixes an encoding of `DSt` as a word,

    encSt d = encField (encCnf d.done) ++ encField (encClause d.cur)
                ++ encField (ticks unary) ++ encPhase d.phase,

and provides Cobham terms extracting the fields: `doneFieldT`, `curFieldT`, `ticksFieldT`, and
`lastTwoT` (the phase bits).  These are the field operations of the Cobham implementation of the
resolution checker.
-/

import Start.CobhamFieldTake
import Start.Sat
import Start.KrivineCobBin
import Start.CobhamCond
import Start.BinArith
namespace Complexity
open Complexity
open Complexity.Sat

/-- Encoding of a decoder phase as two bits (main = 00, esc = 01, esc2 = 10). -/
def encPhase : Phase → Word
  | .main => [false, false]
  | .esc => [false, true]
  | .esc2 => [true, false]

theorem len_encPhase (p : Phase) : (encPhase p).length = 2 := by
  cases p <;> rfl

/-- The encoding of a decoder state: the fields `done`, `cur`, `ticks` length-prefixed, then the
two phase bits. -/
def encSt (d : DSt) : Word :=
  encField (encCnf d.done) ++ encField (encClause d.cur) ++
    encField (List.replicate d.ticks true) ++ encPhase d.phase

/-- Cobham terms extracting the three list fields of an encoded state. -/
def doneFieldT : Cob := .comp firstFieldT [.proj 0]
def curFieldT : Cob := .comp secondFieldT [.proj 0]
def ticksFieldT : Cob := .comp thirdFieldT [.proj 0]

theorem doneFieldT_eval (d : DSt) :
    doneFieldT.eval [encSt d] = encCnf d.done := by
  unfold doneFieldT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero]
  have := firstFieldT_eval_concat (encCnf d.done)
    (encField (encClause d.cur) ++ encField (List.replicate d.ticks true) ++ encPhase d.phase)
  simpa [encSt] using this

theorem curFieldT_eval (d : DSt) :
    curFieldT.eval [encSt d] = encClause d.cur := by
  unfold curFieldT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero]
  have := secondFieldT_eval (encCnf d.done) (encClause d.cur)
    (encField (List.replicate d.ticks true) ++ encPhase d.phase)
  simpa [encSt] using this

theorem ticksFieldT_eval (d : DSt) :
    ticksFieldT.eval [encSt d] = List.replicate d.ticks true := by
  unfold ticksFieldT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero]
  have := thirdFieldT_eval (encCnf d.done) (encClause d.cur)
    (List.replicate d.ticks true) (encPhase d.phase)
  simpa [encSt] using this

/-- Cobham term taking the last two bits of its argument (the phase field). -/
def lastTwoT : Cob :=
  .comp Cob.revTerm [.comp (Cob.takeNT 2 (.comp Cob.revTerm [.proj 0])) [.proj 0]]

theorem lastTwoT_eval (x : Word) (h : 2 ≤ x.length) :
    lastTwoT.eval [x] = (x.reverse.take 2).reverse := by
  unfold lastTwoT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
    Cob.eval_revTerm]
  have hlen : 2 ≤ ((Cob.revTerm.comp [Cob.proj 0]).eval [x]).length := by simp; simpa using h
  rw [Cob.eval_takeNT 2 (.comp Cob.revTerm [.proj 0]) [x] hlen]
  simp

theorem encSt_length_ge2 (d : DSt) : 2 ≤ (encSt d).length := by
  unfold encSt
  simp only [List.length_append]
  have := len_encPhase d.phase
  omega

theorem phaseFieldT_eval (d : DSt) : lastTwoT.eval [encSt d] = encPhase d.phase := by
  rw [lastTwoT_eval _ (encSt_length_ge2 d)]
  have hsplit : encSt d = (encField (encCnf d.done) ++ encField (encClause d.cur) ++
      encField (List.replicate d.ticks true)) ++ encPhase d.phase := by
    simp [encSt, List.append_assoc]
  rw [hsplit, List.reverse_append]
  rw [List.take_append_of_le_length (by simp [len_encPhase])]
  have : ((encPhase d.phase).reverse.take 2).reverse = encPhase d.phase := by cases d.phase <;> rfl
  exact this

/-- phase predicates as Cobham terms -/
def isMainT : Cob := Cob.eqW lastTwoT (Cob.constT [false, false])
def isEscT : Cob := Cob.eqW lastTwoT (Cob.constT [false, true])
def isEsc2T : Cob := Cob.eqW lastTwoT (Cob.constT [true, false])

theorem isMainT_eval (d : DSt) :
    isMainT.eval [encSt d] = bw (decide (d.phase = .main)) := by
  simp only [isMainT, Cob.eval_eqW, Cob.eval_constT, phaseFieldT_eval]
  congr 1
  cases d.phase <;> simp [encPhase]

theorem isEscT_eval (d : DSt) :
    isEscT.eval [encSt d] = bw (decide (d.phase = .esc)) := by
  simp only [isEscT, Cob.eval_eqW, Cob.eval_constT, phaseFieldT_eval]
  congr 1
  cases d.phase <;> simp [encPhase]

theorem isEsc2T_eval (d : DSt) :
    isEsc2T.eval [encSt d] = bw (decide (d.phase = .esc2)) := by
  simp only [isEsc2T, Cob.eval_eqW, Cob.eval_constT, phaseFieldT_eval]
  congr 1
  cases d.phase <;> simp [encPhase]


end Complexity
