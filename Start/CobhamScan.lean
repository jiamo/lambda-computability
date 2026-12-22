/-
**A Cobham scan step over a word (the position counter and a found bit).**

A state is encoded as `1^k ++ [false] ++ bw b` (a unary counter followed by a separator and a
Boolean word).  The step `scanStep2` reads the counter with `Cob.leadOnes` and the bit with
`Cob.tail (Cob.dropOnes _)`, tests whether the word is canonical at position `k` (`canonAt`:
`isCanonT` of the `k`-prefix) and whether the pattern `c` matches at position `k` (`matchAt`),
and writes back `1^{k+1} ++ [false] ++ bw (b || cond)`.

* `lead1_state`, `drop1_state` — reading the counter and the bit back from the state;
* **`scanStep2_eval`** — the Cobham step computes the scan transition.

This is the step of the alignment-safe clause membership scan over a formula code.
-/

import Start.CobhamCanonical
import Start.CobhamTimeIter
namespace Complexity
open Complexity
open Complexity.Sat

theorem lead1_state_aux (k : ℕ) (s : Word) : lead1 (List.replicate k true ++ (false :: s)) = k := by
  induction k with
  | zero => simp [lead1]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    show lead1 (true :: (List.replicate k true ++ (false :: s))) = k + 1
    rw [lead1]
    rw [ih]

theorem lead1_state (k : ℕ) (b : Bool) :
    lead1 (List.replicate k true ++ [false] ++ bw b) = k := by
  have h := lead1_state_aux k (bw b)
  rw [← h]
  simp [List.append_assoc]

theorem drop1_state_aux (k : ℕ) (s : Word) : drop1 (List.replicate k true ++ (false :: s)) = false :: s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    show drop1 (true :: (List.replicate k true ++ (false :: s))) = false :: s
    rw [drop1]
    exact ih

theorem drop1_state (k : ℕ) (b : Bool) :
    drop1 (List.replicate k true ++ [false] ++ bw b) = false :: bw b := by
  have h := drop1_state_aux k (bw b)
  rw [← h]
  simp [List.append_assoc]

def canonAt (kU w : Cob) : Cob := .comp isCanonT [takeLenT kU w]
def matchAt (kU c w : Cob) : Cob := Cob.eqW (takeLenT c (.comp Cob.dropN [kU, w])) c

def scanStep2 : Cob :=
  let s : Cob := .proj 0
  let c : Cob := .proj 1
  let w : Cob := .proj 2
  let kU : Cob := .comp Cob.leadOnes [s]
  let b : Cob := .comp Cob.tail [.comp Cob.dropOnes [s]]
  let kU' : Cob := .comp Cob.concat [kU, Cob.constT [true]]
  let cond : Cob := Cob.andT (canonAt kU w) (matchAt kU c w)
  let b' : Cob := Cob.orT b cond
  .comp Cob.concat [kU', .comp Cob.concat [Cob.constT [false], b']]

-- Now the full evaluation of scanStep2. Use the earlier condEval style.
theorem scanStep2_eval (k : ℕ) (b : Bool) (cc ww : Word) :
    scanStep2.eval [List.replicate k true ++ [false] ++ bw b, cc, ww] =
      (List.replicate k true ++ [true]) ++ [false] ++
        bw (b || (decide (ww.take k = encCnf (decode (ww.take k))) &&
                  decide ((ww.drop k).take cc.length = cc))) := by
  unfold scanStep2
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero]
  -- sub-evaluations
  have hk : (Cob.leadOnes.comp [Cob.proj 0]).eval
      [List.replicate k true ++ [false] ++ bw b, cc, ww] = List.replicate k true := by
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero]
    rw [Cob.eval_leadOnes, lead1_state]
  have hb : (Cob.tail.comp [Cob.dropOnes.comp [Cob.proj 0]]).eval
      [List.replicate k true ++ [false] ++ bw b, cc, ww] = bw b := by
    simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_zero,
      Cob.eval_tail, Cob.eval_dropOnes]
    rw [drop1_state]; rfl
  -- cond evaluation with kU = List.replicate k true
  have hcanon : (canonAt (Cob.leadOnes.comp [Cob.proj 0]) (.proj 2)).eval
      [List.replicate k true ++ [false] ++ bw b, cc, ww] =
      bw (decide (ww.take k = encCnf (decode (ww.take k)))) := by
    unfold canonAt
    simp only [Cob.eval_comp, List.map_cons, List.map_nil]
    have hw : (Cob.proj 2 : Cob).eval [List.replicate k true ++ [false] ++ bw b, cc, ww] = ww := by simp [Cob.eval_proj]
    have ht := takeLenT_eval (Cob.leadOnes.comp [Cob.proj 0]) (.proj 2)
      [List.replicate k true ++ [false] ++ bw b, cc, ww] (List.replicate k true) ww hk hw
    rw [ht, List.length_replicate, isCanonT_eval]
  have hmatch : (matchAt (Cob.leadOnes.comp [Cob.proj 0]) (.proj 1) (.proj 2)).eval
      [List.replicate k true ++ [false] ++ bw b, cc, ww] =
      bw (decide ((ww.drop k).take cc.length = cc)) := by
    unfold matchAt
    rw [Cob.eval_eqW]
    have hc : (Cob.proj 1 : Cob).eval [List.replicate k true ++ [false] ++ bw b, cc, ww] = cc := by simp [Cob.eval_proj]
    have hw : (Cob.proj 2 : Cob).eval [List.replicate k true ++ [false] ++ bw b, cc, ww] = ww := by simp [Cob.eval_proj]
    have hd : (Cob.comp Cob.dropN [Cob.leadOnes.comp [Cob.proj 0], .proj 2]).eval
        [List.replicate k true ++ [false] ++ bw b, cc, ww] = ww.drop k := by
      simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_dropN, hk, hw, List.length_replicate]
    rw [takeLenT_eval (.proj 1) (Cob.comp Cob.dropN [Cob.leadOnes.comp [Cob.proj 0], .proj 2]) _ cc (ww.drop k) hc hd]
    change bw (decide (List.take (List.length cc) (List.drop k ww) = (Cob.proj 1).eval [List.replicate k true ++ [false] ++ bw b, cc, ww])) = _
    rw [hc]
  have hcond : (Cob.andT (canonAt (Cob.leadOnes.comp [Cob.proj 0]) (.proj 2))
      (matchAt (Cob.leadOnes.comp [Cob.proj 0]) (.proj 1) (.proj 2))).eval
      [List.replicate k true ++ [false] ++ bw b, cc, ww] =
      bw (decide (ww.take k = encCnf (decode (ww.take k))) &&
          decide ((ww.drop k).take cc.length = cc)) := Cob.eval_andT hcanon hmatch
  have hor : (Cob.orT (Cob.tail.comp [Cob.dropOnes.comp [Cob.proj 0]])
      (Cob.andT (canonAt (Cob.leadOnes.comp [Cob.proj 0]) (.proj 2))
        (matchAt (Cob.leadOnes.comp [Cob.proj 0]) (.proj 1) (.proj 2)))).eval
      [List.replicate k true ++ [false] ++ bw b, cc, ww] =
      bw (b || (decide (ww.take k = encCnf (decode (ww.take k))) &&
          decide ((ww.drop k).take cc.length = cc))) := Cob.eval_orT hb hcond
  simp only [Cob.eval_constT, Cob.eval_concat, hor]
  simp [List.append_assoc]

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

/-- Condition at position 0: `w.take |c| = c` (the canonical-part is true at 0). -/
def initCondT : Cob := Cob.eqW (takeLenT (.proj 0) (.proj 1)) (.proj 0)

/-- Initial scan state: `[false] ++ bw (initCondT)`. -/
def initScanT : Cob := Cob.catL [Cob.constT [false], initCondT]

theorem initCondT_eval (cc ww : Word) :
    initCondT.eval [cc, ww] = bw (decide (ww.take cc.length = cc)) := by
  unfold initCondT
  rw [Cob.eval_eqW]
  have ht := takeLenT_eval (.proj 0) (.proj 1) [cc, ww] cc ww (by simp) (by simp)
  simp [ht]

theorem initScanT_eval (cc ww : Word) :
    initScanT.eval [cc, ww] = [false] ++ bw (decide (ww.take cc.length = cc)) := by
  unfold initScanT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_constT, initCondT_eval,
    List.flatten_cons, List.flatten_nil, List.append_nil]

/-- `scanFound c w n`: the found bit after `n` scan steps from k=0 on context `[c, w]`. -/
def scanFound (cc ww : Word) : ℕ → Bool
  | 0 => decide (ww.take cc.length = cc)
  | n + 1 => scanFound cc ww n ||
      (decide (ww.take n = encCnf (decode (ww.take n))) && decide ((ww.drop n).take cc.length = cc))

theorem scanStep2_iter (cc ww : Word) : ∀ n,
    (fun s : Word => scanStep2.eval (s :: [cc, ww]))^[n]
        ([false] ++ bw (decide (ww.take cc.length = cc))) =
      List.replicate n true ++ [false] ++ bw (scanFound cc ww n) := by
  intro n
  induction n with
  | zero => simp [scanFound]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hstep := scanStep2_eval n (scanFound cc ww n) cc ww
    rw [hstep]
    rw [List.replicate_succ']
    simp only [scanFound, List.append_assoc]

/-- `bndScanT` : a bound word `1^{|w|+4}` where `w` is context word 1 (unary length plus 4). -/
def bndScanT : Cob :=
  Cob.catL [Cob.unary (.proj 1), Cob.constT [true, true, true, true]]

theorem bndScanT_eval (cc ww : Word) :
    bndScanT.eval [cc, ww] = List.replicate (ww.length + 4) true := by
  unfold bndScanT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_unary, Cob.eval_proj,
    List.getD_cons_zero, List.getD_cons_succ, Cob.eval_constT, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  rw [List.replicate_add]
  simp

/-- The iterated scan via `Cob.iterT`: on a counter of length `|w|+1` and context `[c, w]`. -/
def scanIterT : Cob :=
  Cob.comp (Cob.iterT initScanT scanStep2 bndScanT 2)
    [Cob.comp (.app true) [.proj 1], .proj 0, .proj 1]

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

/-- A helper: the iterate from the init state equals the explicit state. -/
theorem scanTrim (cc ww : Word) (j : ℕ) : j ≤ ww.length + 1 →
    (List.replicate j true ++ [false] ++ bw (scanFound cc ww j)).length ≤ ww.length + 4 := by
  intro hj
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  have hbl : (bw (scanFound cc ww j)).length ≤ 1 := by cases scanFound cc ww j <;> simp [bw]
  omega

/-- Evaluation of the iterated scan: the result is the state after `|w|+1` steps. -/
theorem scanIterT_eval (cc ww : Word) :
    scanIterT.eval [cc, ww] = List.replicate (ww.length + 1) true ++ [false] ++
      bw (scanFound cc ww (ww.length + 1)) := by
  unfold scanIterT
  rw [Cob.eval_comp]
  simp only [List.map_cons, List.map_nil, Cob.eval_comp, Cob.eval_app, Cob.eval_proj,
    List.getD_cons_zero, List.getD_cons_succ]
  have h := Cob.eval_iterT (init := initScanT) (step := scanStep2) (bnd := bndScanT)
    (ctx := [cc, ww]) (w := true :: ww) (by
      intro j hj1 hj2
      have hj : j ≤ ww.length + 1 := by simp at hj2; omega
      rw [show (fun s : Word => scanStep2.eval (s :: [cc, ww]))^[j] (initScanT.eval [cc, ww]) =
          List.replicate j true ++ [false] ++ bw (scanFound cc ww j) from by
        rw [initScanT_eval]; exact scanStep2_iter cc ww j]
      rw [bndScanT_eval, List.length_replicate]
      exact scanTrim cc ww j hj)
  -- the goal's LHS is (iterT initScanT scanStep2 bndScanT 2).eval [true::ww, cc, ww]
  -- use h directly after rewriting the explicit 2 to the list length
  rw [show (Cob.iterT initScanT scanStep2 bndScanT 2).eval [true :: ww, cc, ww] =
      (Cob.iterT initScanT scanStep2 bndScanT [cc, ww].length).eval [true :: ww, cc, ww] from rfl]
  rw [h]
  have hlen : (true :: ww).length = ww.length + 1 := by simp
  rw [hlen]
  -- the RHS iterate uses (fun s => scanStep2.eval (s :: [cc,ww]))^[n]; h gives (fun s => scanStep2.eval [s,cc,ww])^[n] which is the same function
  rw [show (fun s : Word => scanStep2.eval (s :: [cc, ww])) = (fun s : Word => scanStep2.eval [s, cc, ww]) from rfl]
  rw [initScanT_eval]
  exact scanStep2_iter cc ww (ww.length + 1)

def scanGood (cc ww : Word) (k : ℕ) : Prop :=
  ww.take k = encCnf (decode (ww.take k)) ∧ (ww.drop k).take cc.length = cc

instance (cc ww : Word) (k : ℕ) : Decidable (scanGood cc ww k) := by
  unfold scanGood; infer_instance

theorem scanFound_zero' (cc ww : Word) : scanFound cc ww 0 = decide (ww.take cc.length = cc) := rfl

theorem scanFound_succ (cc ww : Word) (n : ℕ) :
    scanFound cc ww (n + 1) = (scanFound cc ww n ||
      (decide (ww.take n = encCnf (decode (ww.take n))) && decide ((ww.drop n).take cc.length = cc))) := by
  rw [scanFound]

theorem scanFound_iff (cc ww : Word) : ∀ n,
    scanFound cc ww (n + 1) = true ↔ ∃ k, k ≤ n ∧ scanGood cc ww k := by
  intro n
  induction n with
  | zero =>
    rw [scanFound_succ cc ww 0, scanFound_zero']
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨_, h⟩)
      · refine ⟨0, le_refl 0, ?_, ?_⟩
        · simp [Sat.decode, Sat.drun, Sat.drunFrom, Sat.dinit, Sat.encCnf]
        · simpa using h
      · refine ⟨0, le_refl 0, ?_, ?_⟩
        · simp [Sat.decode, Sat.drun, Sat.drunFrom, Sat.dinit, Sat.encCnf]
        · simpa using h
    · rintro ⟨k, hk, hc, hm⟩
      have hk0 : k = 0 := by omega
      subst hk0
      rw [List.drop_zero] at hm
      exact Or.inr ⟨by simp [Sat.decode, Sat.drun, Sat.drunFrom, Sat.dinit, Sat.encCnf], by simpa using hm⟩
  | succ n ih =>
    rw [scanFound_succ cc ww (n + 1)]
    rw [Bool.or_eq_true, ih, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro (⟨k, hk, h⟩ | ⟨hc, hm⟩)
      · exact ⟨k, by omega, h⟩
      · refine ⟨n + 1, by omega, ?_, ?_⟩
        · simpa using hc
        · simpa using hm
    · rintro ⟨k, hk, hk'⟩
      by_cases hkn : k ≤ n
      · exact Or.inl ⟨k, hkn, hk'⟩
      · have hk1 : k = n + 1 := by omega
        subst hk1
        exact Or.inr hk'


end Complexity
