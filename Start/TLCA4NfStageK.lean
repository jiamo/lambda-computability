import Start.TLCA4NfCores
import Start.TLCA4StageNf
import Start.TLCA4Hit5Index

/-!
# TLCA open problem 4: the finite `x`-prefix stage (row `M20-TLCA4-NFSTAGE-K`)

The parametric stage of `Start/TLCA4NfGrammar.lean` is strengthened here by a finite `x`-prefix
inside the abstraction:

    nfStageK x k T T' = λc e. x^{k+1} (c (λz w'. x (c z T')) T)

(`k = 0` is `nfStage x T' T`).  It is a component of index `k` of the grammar `NG`
(`nfStageK_NG`), and the `x`-prefix is measured by the `x`-depth of
`Start/TLCA4Hit5Index.lean`:

* `xdepth_x_prefix` — `x^{k+1}` applied to a neutral spine headed by a variable other than `x`
  has `x`-depth exactly `k + 1`;
* `nfStageK_xdepth` — under the binders `c e`, the stage applied to `c` and `e` has `x`-depth
  `k + 1` (`x` at index `x + 2`).

The non-fixed-point criterion itself (`not_fixedPoint_of_MM_nfStageK`) is not proved here: the
`x`-depth with head `x` is not unique (`XDepth.unique` requires the head to be a variable other
than `x`), so the shape argument does not yet apply to the `x`-prefixed stages.  The two
lemmas above are the first piece of that criterion, checked on its own.
-/

set_option autoImplicit false

namespace TLCA4

open Tm
open Lambda (BetaEtaNf betaEtaReduces betaEtaStep)

/-- The finite `x`-prefix stage: `λc e. x^{k+1} (c G T)` with `G = qG x T'`. -/
def nfStageK (x k : ℕ) (T T' : Lambda) : Lambda :=
  .lam (.lam (xPow (.var (x + 2)) (k + 1)
    (.app (.app (.var 1) (Lambda.lift 1 0 (qG x T'))) T)))

/-- **The finite-prefix stage is a component of index `k`.** -/
theorem nfStageK_NG (x k : ℕ) (T T' : Lambda) : NG x k (nfStageK x k T T') := by
  have e : nfStageK x k T T' = .lam (.lam (xPow (.var (x + 2)) (k + 1)
      (.app (Lambda.lift 1 0 (.app (.var 0) (qG x T'))) T))) := by
    simp [nfStageK, Lambda.lift]
  rw [e]
  exact .lam (.rq (m := k + 1) (.base .q) rfl) (by norm_num)

/-- The `x`-prefix of length `k + 1` over a neutral spine headed by an index different from the
prefix variable has `x`-depth `k + 1`. -/
theorem xdepth_x_prefix {x a : ℕ} (k : ℕ) {M : Lambda} {n : ℕ} (hM : NSp M a n) :
    XDepth x a (k + 1) (xPow (Lambda.var x) (k + 1) M) := by
  have h0 : XDepth x a 0 M := XDepth.neutral hM
  have : ∀ m : ℕ, XDepth x a m (xPow (Lambda.var x) m M) := by
    intro m
    induction m with
    | zero => simpa [xPow] using h0
    | succ m ih =>
      rw [xPow]
      exact ih.x_app
  exact this (k + 1)

/-- The `x`-depth of the stage, applied to the two fresh bound variables `c = var 1`,
`e = var 0`. -/
theorem nfStageK_xdepth (x k : ℕ) (T T' : Lambda) :
    XDepth (x + 2) 1 (k + 1)
      (xPow (Lambda.var (x + 2)) (k + 1)
        (.app (.app (.var 1) (Lambda.lift 1 0 (qG x T'))) T)) :=
  xdepth_x_prefix k (NSp.app T (NSp.app (Lambda.lift 1 0 (qG x T')) (NSp.var 1)))

/-- The zero-prefix stage is the classical stage `nfStage`. -/
theorem nfStageK_zero (x : ℕ) (T T' : Lambda) : nfStageK x 0 T T' = nfStage x T T' := by
  simp [nfStageK, nfStage, xPow]

/-- The stage `nfStageK x k T T'` is never a variable. -/
theorem nfStageK_ne_var (x k : ℕ) (T T' : Lambda) (j : ℕ) :
    nfStageK x k T T' ≠ .var j :=
  (nfStageK_NG x k T T').ne_var

/-- Stage indices are determined by the stage term: a common βη-reduct of two stages forces the
same index. -/
theorem nfStageK_index_of_convergent {x k k' : ℕ} {s : Lambda} {T T' A B : Lambda}
    (h : betaEtaReduces (nfStageK x k T T') s) (h' : betaEtaReduces (nfStageK x k' A B) s) : k = k' := by
  have h1 : NG x k s := (nfStageK_NG x k T T').reduces h
  have h2 : NG x k' s := (nfStageK_NG x k' A B).reduces h'
  exact NG.index_unique h1 h2

/-- The `k = 0` case of the `nfStageK` criterion follows from the classical stage theorem via
`nfStageK_zero`. -/
theorem not_fixedPoint_of_MM_nfStageK_zero {x : ℕ} {L s T T' : Lambda}
    (hL : betaEtaReduces L (.app lamM (.app lamM s))) (hs : betaEtaReduces s (nfStageK x 0 T T')) :
    ¬ Lambda.betaEtaConv L (.app (.var x) L) :=
  not_fixedPoint_of_MM_nfStage hL (nfStageK_zero x T T' ▸ hs)

end TLCA4
