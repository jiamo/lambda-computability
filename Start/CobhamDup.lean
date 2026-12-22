/-
**Bit-doubling as a Cobham function (`pairW`'s first component).**

`dupT` computes `u ↦ u.flatMap (fun b => [b,b])` with `Cob.bRec` (`dupStepT` prepends `[b,b]`,
`dupBoundT` is the length bound `1^{2|u|}`), and `dupT_eval` states the semantics.  This is the
missing piece for building `pairW u v` as a Cobham term, needed to encode filter states.
-/

import Start.CobhamClauseParse
namespace Complexity
open Complexity
open Complexity.Sat

def dupBoundT : Cob := Cob.comp Cob.concat [Cob.unary (.proj 0), Cob.unary (.proj 0)]
def dupStepT (b : Bool) : Cob := Cob.comp Cob.concat [Cob.constT (if b then [true,true] else [false,false]), .proj 1]
def dupT : Cob := Cob.bRec .empty (dupStepT false) (dupStepT true) dupBoundT

theorem dupBoundT_eval (u : Word) (rest : List Word) :
    dupBoundT.eval (u :: rest) = List.replicate (2 * u.length) true := by
  simp [dupBoundT, Cob.eval_comp, Cob.eval_concat, Cob.eval_unary, Cob.eval_proj]
  ring_nf

theorem flatMap_dup_length (u : Word) : (u.flatMap (fun b => [b, b])).length = 2 * u.length := by
  induction u with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]; omega

theorem dupT_eval : ∀ (u : Word) (rest : List Word),
    dupT.eval (u :: rest) = u.flatMap (fun b => [b, b]) := by
  intro u
  induction u with
  | nil => intro rest; simp [dupT, Cob.eval_bRec_nil]
  | cons b u ih =>
    intro rest
    show (Cob.bRec .empty (dupStepT false) (dupStepT true) dupBoundT).eval ((b :: u) :: rest) = _
    rw [Cob.eval_bRec_cons]
    have hb : (dupBoundT.eval ((b :: u) :: rest)).length = 2 * (u.length + 1) := by
      rw [dupBoundT_eval]
      simp
    rw [hb]
    have hx : (Cob.bRec .empty (dupStepT false) (dupStepT true) dupBoundT).eval (u :: rest) =
        u.flatMap (fun b => [b, b]) := ih rest
    rw [hx]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      simp only [dupStepT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_concat, Cob.eval_constT,
        Cob.eval_proj, List.getD_cons_zero, List.getD_cons_succ]
      simp only [List.flatMap_cons, Bool.false_eq_true, ite_false]
      have hlen : 2 * (u.length + 1) = 2 + 2 * u.length := by omega
      have hl := flatMap_dup_length u
      apply List.take_of_length_le
      simp only [List.length_append, List.length_cons, List.length_nil, hl]
      omega
    · simp only [ite_true]
      simp only [dupStepT, Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_concat, Cob.eval_constT,
        Cob.eval_proj, List.getD_cons_zero, List.getD_cons_succ]
      simp only [List.flatMap_cons, ite_true]
      have hl := flatMap_dup_length u
      apply List.take_of_length_le
      simp only [List.length_append, List.length_cons, List.length_nil, hl]
      omega


-- Build pairWT: Cob computing pairW u v = (u.flatMap dup) ++ [true,false] ++ v
-- args [u, v].
def pairWT : Cob :=
  Cob.comp Cob.concat [
    Cob.comp dupT [.proj 0],
    Cob.comp Cob.concat [Cob.constT [true, false], .proj 1]
  ]

theorem pairWT_eval (u v : Word) :
    pairWT.eval [u, v] = pairW u v := by
  unfold pairWT pairW
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_concat, Cob.eval_constT,
    Cob.eval_proj, List.getD_cons_zero, List.getD_cons_succ]
  rw [show dupT.eval [u] = u.flatMap (fun b => [b, b]) from dupT_eval u []]
  simp [List.append_assoc]


end Complexity
