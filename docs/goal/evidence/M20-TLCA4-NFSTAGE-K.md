# M20-TLCA4-NFSTAGE-K — progress (lean 4.34, local toolchain)

Task: TLCA 4, the finite `x`-prefix stage criterion `nfStageK`.

## Done

New module `Start/TLCA4NfStageK.lean` (in the import closure of `Start.lean`, registered in
`Start/Capstones.lean`), compiled with `lake build Start.TLCA4NfStageK` (no warnings):

* `TLCA4.nfStageK` — `nfStageK x k T T' = λc e. x^{k+1} (c (λz w'. x (c z T')) T)`
  (the first piece named in the board row: the definition `(Lambda.app (.var (x + 2)))^[k+1]`
  written with `xPow`);
* `TLCA4.nfStageK_NG : NG x k (nfStageK x k T T')` — it is a component of index `k` of the
  grammar `NG` of `Start/TLCA4NfGrammar.lean`;
* `TLCA4.xdepth_x_prefix` — `x^{k+1}` applied to a neutral spine headed by a variable different
  from the prefix variable has `XDepth x a (k + 1)`;
* `TLCA4.nfStageK_xdepth` — under the binders `c = var 1`, `e = var 0`, the stage applied to
  `c` and `e` has `XDepth (x + 2) 1 (k + 1)`.

## Not done

`TLCA4.not_fixedPoint_of_MM_nfStageK` is **not** proved.

## Why the shape argument stops here

The `x`-depth `XDepth x a k` of `Start/TLCA4Hit5Index.lean` is only unique when the head
variable `a` is different from the prefix variable `x` (`XDepth.unique`); `a = x` is allowed
but the depth is then not determined by the term (`x^k (x M) = x^{k+1} M`). In the stage
criterion the fixed point hypothesis `L =βη x L`, applied to `c` and `e`, and the reduct
`L c e →βη x^{k+1} A c e` share both the head `x` and the arity difference 3, so
`XDepth.unique` and `HSp.betaEtaConv` do not separate them.  A new invariant (or the
coinductive treatment of the infinite `x`-prefix described in the board row's own note) is
the missing construction.

## Gates

* `lake build Start.TLCA4NfStageK` — OK (3193 jobs).
* `python3 scripts/check_closure.py` — OK: 2210 modules, all in the import closure and registered.
* `python3 scripts/goal_state.py validate` — OK.

## Additional progress (2026-12-16)

`Start/TLCA4NfStageK.lean` now also contains:

* `TLCA4.nfStageK_zero : nfStageK x 0 T T' = nfStage x T T'` (the zero-prefix stage is the
  classical stage);
* `TLCA4.nfStageK_ne_var` (a stage is never a variable);
* `TLCA4.nfStageK_index_of_convergent`: if a common βη-reduct is reached from
  `nfStageK x k T T'` and from `nfStageK x k' A B`, then `k = k'` (via `NG.index_unique`);
* `TLCA4.not_fixedPoint_of_MM_nfStageK_zero`: the `k = 0` instance of the parameterised criterion,
  obtained from `not_fixedPoint_of_MM_nfStage` through `nfStageK_zero`.

The general `not_fixedPoint_of_MM_nfStageK` remains open (see above); its `k ≥ 1` cases are not
covered by these lemmas.
