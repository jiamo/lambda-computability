# M30-MLTT — Martin-Löf type theory: normalization and conversion

Rows: `M30-MLTT-DECL`, `M30-MLTT-LR`, `M30-MLTT-FUND`, `M30-MLTT-NORM` (done),
`M30-MLTT-CONV` (next), `M30-MLTT-CHECK`, `M30-UNIFY-PTS-MLTT` (open).

## 2026-10-28 — normalization (local work, single-file checks; full build by CI)

### The system (`Start/MLTTSyntax.lean`, `Start/MLTTTyping.lean`)

Curry-style de Bruijn terms `MLTT.Tm`: `var`, `univ l`, `pi F G`, `lam b`, `app`, `nat`, `zero`,
`succ`, `natrec P z s n`, `empty`, `emptyrec P e`.  Parallel substitution with the usual
algebra (`subst_subst`, `subst_inst`, `subst_inst2`, …).

One inductive `MLTT.Der : Jd → Prop` over five judgement forms (`wf Γ`, `tyWf Γ A`, `ty Γ t A`,
`tyEq Γ A B`, `eq Γ t u A`), 36 rules:

* a **Russell hierarchy** `U l : U (l+1)`, non-cumulative: `ℕ, ⊥ : U 0`,
  `Π F G : U (max i j)` from `F : U i` and `G : U j`; a term of type `U l` is a type (`el`);
* Π with `lam` (domain well-formed), `app`, `β` and the extensional **η** rule
  (`f, g : Π F G` and `f x ≡ g x : G` in `F :: Γ` give `f ≡ g`);
* ℕ with `zero`, `succ` and the dependent eliminator `natrec` (motive in `ℕ :: Γ`, step in
  `P :: ℕ :: Γ` at `stepTy P`), with both computation rules;
* ⊥ with `emptyrec`;
* conversion, congruence for every former, and equivalence rules at both levels.

`MLTT.Der.ren`: weakening along any well-formed renaming for all five forms.

### Reduction (`Start/MLTTReduction.lean`, `Start/MLTTGenEq.lean`)

Typed weak head reduction `TRed Γ t u A` (β, `natrec` on `zero`/`succ`, head positions of `app`,
`natrec`, `emptyrec`, closed under conversion), its closure `TReds`, and reduction of types
`TyReds`.  `TRed.det` (determinism), `TReds.whnf_unique`.

`MLTT.GenEq` is the **generic equality** interface of Abel, Öhman and Vezzosi (*Decidability of
conversion for type theory in type theory*, POPL 2018): three relations (types, terms, neutrals)
with the closure properties the logical relation needs.  `MLTT.declEq` is the declarative
instance.  The algorithmic instance is the content of `M30-MLTT-CONV`.

### The logical relation (`Start/MLTTLogRel*.lean`)

`MLTT.TyR E l Γ A I`: `A` is reducible at universe level `l`, with interpretation
`I : Interp` (`I.tyEq`, `I.tmEq`).  Induction–recursion is encoded by a graph: the
interpretation is an index of an inductive family `TyRAt`, whose universe case refers to
`TyR` at strictly smaller levels; `TyR` is then defined by well-founded recursion on `l`.
Cases: universe, ℕ (`NatR`: whnf `zero`, `succ`, or neutral), ⊥ (neutral only), neutral types,
Π (Kripke: for every weakening and every related argument pair).

* `TyR.lift`: cumulativity of the relation (no `emb` constructor needed);
* `TyR.good`: in one induction, `I.tmEq` is a PER, invariant under `I.tyEq`-related types
  (`conv`), and `I.tyEq` is symmetric and transitive;
* `TyR.irrel`: two reducibility proofs of the same type give the same relations;
* `TyR.wk`, `TyR.expand`/`reduce` (closure under weak head reduction), `TyR.neutral`
  (neutrals are reducible), `TyR.escapeTm`, `TyR.escapeTyEq`.

### The fundamental theorem (`Start/MLTTValid*.lean`, `Start/MLTTFund*.lean`)

`SubstR E Δ Γ σ σ'`: related substitutions, by recursion on `Γ`.  `ValidTy`, `ValidTm`,
`ValidTyEq`, `ValidEq`: closed under related substitutions.  One validity lemma per rule
(`valid_piT`, `valid_lam`, `valid_beta`, `valid_eta`, `valid_natrec`, …); the ℕ eliminator by
induction on `NatR` (`natrec_core`).

**`MLTT.Der.valid (E : GenEq) {J : Jd} (h : Der J) : J.Valid E`** — every derivable judgement is
valid, for every generic equality.

### Consequences (`Start/MLTTConsequences.lean`), at `E = declEq` and the identity substitution

* `MLTT.HasTy.whnf : HasTy Γ t A → ∃ t', TReds Γ t t' A ∧ Whnf t'` and
  `MLTT.WfTy.whnf : WfTy Γ A → ∃ A', TyReds Γ A A' ∧ Whnf A'` — **weak head normalization**;
* `MLTT.TyEq.pi_inj : TyEq Γ (pi F G) (pi H E') → TyEq Γ F H ∧ TyEq (F :: Γ) G E'`;
* `MLTT.TyEq.univ_inj : TyEq Γ (univ i) (univ j) → i = j`;
* `MLTT.Der.neHead`, `MLTT.Neutral.not_closed` — a typable neutral term has a declared head
  variable, so none is closed;
* `MLTT.canonicity : HasTy [] t nat → ∃ k, DEq [] t (numeral k) nat`;
* `MLTT.consistency : HasTy [] t empty → False`.

Axioms: `propext`, `Classical.choice`, `Quot.sound` only
(`docs/goal/evidence/M30-MLTT-axioms.txt`).  No `sorry` (`scripts/check_sorry.py`).

Size: 15 modules, 4325 lines.

### Checks run

Each module was type-checked on its own (`lake env lean -o …` against the oleans of the modules
it imports, compiled the same way), in dependency order.  Warnings are checked by CI's
`lake build --wfail`.  `#print axioms` was
run on a scratch file importing `Start.MLTTConsequences`.  `python3 scripts/check_closure.py`
and `python3 scripts/goal_state.py validate` pass.  The full `lake build --wfail` is CI's.

## 2026-10-28 — algorithmic conversion: soundness and completeness (`M30-MLTT-INV`, `M30-MLTT-ALG`)

### Syntactic metatheory (`Start/MLTTInversion.lean`)

Derived from `MLTT.Der.valid` at `declEq`, as in Abel, Öhman and Vezzosi's `Typed.Consequences`:

* syntactic validity (`HasTy.wfTy`, `DEq.tyL`, `DEq.tyR`, `TyEq.wfL`, `TyEq.wfR`);
* substitution of one term, or of two equal terms, for `var 0` (`WfTy.inst`, `HasTy.inst`,
  `TyEq.inst`, `DEq.inst`, `WfTy.instEq`);
* context conversion of the last entry (`HasTy.ctxConv` and companions);
* inversion of typing for every term former (`HasTy.inv_univ` … `HasTy.inv_emptyrec`);
* `Neutral.tyUnique`: a neutral term has a unique type up to `TyEq`;
* the heads of `TyEq`-equal weak head normal types agree (`TyEq.univ_whnf`, `nat_whnf`,
  `empty_whnf`, `pi_whnf`, `ne_whnf`).

### The algorithm (`Start/MLTTAlg*.lean`)

Six judgements in one inductive family `MLTT.Alg : AJd → Prop`: neutral comparison inferring a
type (`NeUp`) and with the type reduced (`NeDown`); types (`TyUp`, `TyDown`); terms (`TmUp`,
`TmDown`).  Terms of a universe are compared **as types**, so the algorithm never computes a
universe level.  The variable rule takes a typing premise, as in the Agda development, so that
the relations are stable under context conversion.

* `Alg.sound` — soundness.  The universe case needs, inside the same induction, that two
  algorithmically equal types in `U i` and `U j` have `i = j` and are equal terms of `U i`
  (`UnivSound`); this follows from inversion and `Neutral.tyUnique`.
* `Alg.ren` (weakening), `Alg.stab` (equal contexts, `CtxEq`), `Alg.conv` (equal types).
* `Alg.symm` — into any equal context, with the inferred type of neutrals changing up to `TyEq`.
* `Alg.trans` — by induction on the first derivation and inversion of the second.
* `TyR.liftNe` — algorithmically equal neutrals are algorithmically equal terms at every
  reducible type, by η-expansion along the reducibility proof (declarative instance).
* `algEq : GenEq` — every field of the generic equality.
* **`TyEq.iff_alg : TyEq Γ A B ↔ TyUp Γ A B`** and **`DEq.iff_alg : DEq Γ t u A ↔ TmUp Γ t u A`**:
  completeness is `MLTT.Der.valid algEq` at the identity substitution.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`docs/goal/evidence/M30-MLTT-axioms.txt`).
Six modules, 1738 lines; each type-checked on its own, in dependency order.

## 2026-10-28 — decidability of conversion (`M30-MLTT-CONV` done)

`Start/MLTTDecideRun.lean`, `Start/MLTTDecideCorrect.lean`, `Start/MLTTDecide.lean` (1374 lines).

The program `MLTT.cRun n` (fuel `n`) has three components:

* `neDn` — compare two neutral terms; it answers the weak head normal form of the inferred
  type (the declared type of the head variable `ctxGet`, through the eliminators), or `none`
  when they differ;
* `tyUp` — reduce both types by untyped weak head normalization with fuel (`whnfF`), then compare
  heads, recursing at products only after the domains compared equal;
* `tmUp` — reduce the type and both terms, then compare by the head of the type:
  - at universes, compare as types;
  - at products, by η-expansion;
  - at `ℕ`, compare `zero`, `succ` or neutrals;
  - at `⊥` and at neutral types, compare as neutrals.

Comparisons inside `natrec` run in sequence, each only after the previous one succeeded:
motive, then base case, then step, then the scrutinee.  So every recursive call is on
well-typed inputs.

* `whnfF_typed`, `whnfF_tyTyped` — on typed inputs, untyped normalization follows the typed
  reduction.  The two stuck endpoints of the deterministic untyped reduction coincide
  (`whSteps_stuck_unique`).
* `cRun_correct` — every answer is correct on typed inputs, by induction on the fuel.
  - Boolean answers `b` satisfy `b = true ↔ TyUp …`, respectively `TmUp …`.
  - A neutral answer is a type at which `NeDown` holds, and `none` means no `NeDown`.
* `Alg.terminates` — the run answers for all large fuels on a left-hand side with an
  algorithmic derivation and a right-hand side with one.
  - It holds in any equal context and at any equal type.
  - Neutral answers are eventually constant.
  - By induction on the left derivation and inversion of the right one.
* **`TyEq.decide_spec`, `DEq.decide_spec`** — combine termination, correctness and
  `TyEq.iff_alg`/`DEq.iff_alg`.  Typed terms have algorithmic derivations by completeness
  (`DEq.alg (Der.refl _)`).
* **`TyEq.decidable`, `DEq.decidable`** — decide with `decideTyEq`, `decideDEq`: the run at
  the least fuel at which it answers (`Nat.find`).  These are executable `def`s; classical logic
  occurs only in proofs.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`docs/goal/evidence/M30-MLTT-axioms.txt`).
Each module was type-checked on its own; the full build is CI's.

## 2026-10-28 — a bidirectional type checker (`M30-MLTT-CHECK` done)

`Start/MLTTCheck.lean`, `Start/MLTTCheckDecide.lean` (996 lines).

The checker works in the style of Agda's internal syntax.
- Abstractions are checked against a type that reduces to a product.
- Everything else is inferred.
- A checked term that is not an abstraction is inferred, and its type is compared with the
  expected one by the conversion program (`cRun`).
- The recursion is structural on the term. The fuel only bounds weak head normalization and
  conversion.

Results:
- `tcInfer`, `tcCheck` — the checker; `none` means the fuel ran out.
- `tc_sound` — soundness for every term. An inferred type is a type of the term. A term
  accepted against a well-formed type has that type.
- `Shape` — the bidirectional fragment: no abstraction at the head of an application.
  Every term without a β-redex `(λ b) a` is in it.
- `Shape.ok` — completeness on the fragment.
  - The inferred type equals each type of the term.
  - The checker accepts the term at each of its types.
  - The proof uses inversion and `Neutral.tyUnique`, plus the new lemma `WfTy.univ`: every
    well-formed type is a term of a universe.
- `tc_terminates` — in a well-formed context the answers are eventually constant, for
  inference and for checking against well-formed types.
- **`HasTy.decidable`**, **`WfTy.decidable`**, **`WfCtx.decidable`**,
  **`typeCheck_decidable`** — `⊢ Γ ∧ Γ ⊢ A ∧ Γ ⊢ t : A` is decidable for inputs in the fragment.
- Four `example`s evaluate the checker in the kernel (`by decide`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`. Each module was type-checked on its own.

## 2026-10-28 — normalization for full reduction (`M30-MLTT-WN` done)

`Start/MLTTFullRed.lean`, `Start/MLTTNormalize.lean`.

* `FStep` is full reduction: β and both `natrec` rules, under every term former, including
  binders and types.
* `NfB` defines normal forms (`Nf`) and neutral normal forms (`NeNf`).
* `FStep.subst`, `FStep.rename`, `FSteps.substArg`: reduction commutes with substitution and
  renaming, and substituting reducing terms reduces.
* `FStep.unrename`, `NfB.unrename`: anti-renaming.
* **`FStep.deq`**: subject reduction for full reduction.
  * A step of a typed term is a judgemental equality at its type.
  * Congruence of abstraction is derived from η (`DEq.lam_cong`).
* `Whnf.pi_canon`: canonical forms at products.
* `wnEq` is the generic equality "declaratively equal, and weakly normalizing".
  * Neutral terms carry neutral normal forms.
  * Its η field (`WN.of_eta`) does the real work, in two cases.
    * Abstraction: a normalizing reduction of `(λ c) x` passes through `c[x]`
      (`fsteps_beta_expand`).
    * Neutral term: the reducts of `app k x` are applications, and anti-renaming removes the
      weakening (`fsteps_app_neutral`).
* **`HasTy.wn`, `WfTy.wn`**: every typable term and every well-formed type of MLTT has a normal
  form. This is `Der.valid wnEq` at the identity substitution.

## 2026-10-28 — MLTT and the absorbed PTS (`M30-UNIFY-PTS-MLTT`, weak)

`Start/MLTTPTS.lean`.

The Π-and-universe fragment of MLTT is the PTS `mlttPTS`: sorts `ℕ`, axioms `l : l+1`, rules
`(i, j, max i j)`.

`toTm` erases domain annotations.
* It commutes with renaming, substitution and instantiation.
* A β-step of the PTS erases to at most one `FStep`.

Results:
* **`HasType.toTm`**: soundness. A typing of `mlttPTS` erases to a typing of MLTT in a
  well-formed context. The conversion rule goes through two pieces:
  * the absorbed Church–Rosser property (`PureTypeSystem.Reduces.confluent`, `converts_join`);
  * `FSteps.tyEq`.
* **`Legal.toTm_wn`**: the erasure of a legal term has a normal form.
* `FSteps.liftPTS`: reductions of erasures lift to the PTS. `Legal.reduces` follows from the
  absorbed subject reduction and regularity. Together they give **`Legal.reduces_nf`**: every
  legal term reduces to a legal term with a normal erasure.
* `normal_of_nf`: a term with a normal erasure and normal annotations is normal.
* **`mlttPTS_sn_of_annotationWN : AnnotationWN → SystemStronglyNormalizing mlttPTS`**, via the
  absorbed `PureTypeSystem.weak_implies_strong`.

Left open on this date: `AnnotationWN` (task `M30-UNIFY-PTS-ANNOT`). It says that legal terms
whose erasure is normal are weakly normalizing; in such terms every redex lies inside a domain
annotation. It was proved on 2027-01-01, see the section of that date below.

Why the erasure route stops there:
1. The erasure does not see annotations.
2. A structural "annotations first" induction breaks at applications. Contracting `(λx:A.b) a`
   substitutes `a` into the annotations of `b` and can create redexes there, with no bound on
   size.
3. The generic logical relation relates functions only through η, so it never inspects
   annotations.

A route that does not erase was found on 2027-01-01, machine-checked first in another system
(`docs/goal/evidence/M34-PCC-ANCHOR.md`) and then written in Lean (section below).

Axioms: `propext`, `Classical.choice`, `Quot.sound`. The PTS modules were type-checked against
the existing `.lake` oleans of the absorbed development, symlinked into the scratch olean
directory; none were rebuilt.

## `M30-UNIFY-PTS-MLTT` (filed in M30, not M26)

The Π-and-universe fragment of MLTT is the PTS with sorts `ℕ`, axioms `(l, l+1)` and rules
`(i, j, max i j)` (`Start/PTSExpansionLocal.lean`'s `natHier`, rules `(m, n, n)` for `n ≤ m`,
is a different hierarchy).  With the absorbed `PureTypeSystem.weak_implies_strong`
(`Start/PTSNormalization.lean`), weak normalization of this PTS gives strong normalization.
The row is filed in milestone M30 because it depends on `M30-MLTT-CONV`, and the board does not
let an M26 row depend on an M30 one.  It was `DONE_WEAK` until `AnnotationWN` was proved on
2027-01-01.

## 2027-01-01 — `mlttPTS` is normalizing, annotations included (`M30-UNIFY-PTS-ANNOT`)

`Start/MLTTPTSNormal.lean`, namespace `MLTT.PTSNormal`.

* **`mlttPTS_weaklyNormalizing : SystemWeaklyNormalizing mlttPTS`**
* **`mlttPTS_stronglyNormalizing : SystemStronglyNormalizing mlttPTS`**, by the absorbed
  `PureTypeSystem.weak_implies_strong`
* **`annotationWN : AnnotationWN`**

With this `M30-UNIFY-PTS-ANNOT` and `M30-UNIFY-PTS-MLTT` are closed.

The proof does not erase annotations and does not use the normalization of MLTT. It is a Tait
predicate on the annotated terms of the PTS.

* `Neu`: a variable applied to normal arguments. `Stuck t`: `t` reduces to such a term.
* `Means low n a P`: the type `a` is read as the set of terms `P`, where `low i` are the members
  of the universe `i < n`. Three clauses:
  * `a` reduces to a neutral term: `P` is `Stuck`;
  * `a` reduces to `sort i` with `i < n`: `P` is `low i`;
  * `a` reduces to `pi d b`, `d` is read as `D` and `b[m]` as `B m` for every `m ∈ D`:
    `P t ↔ WeaklyNormalizing t ∧ ∀ m ∈ D, B m (t m)`.
* `U n a := ∃ P, Means U n a P`, by well-founded recursion on `n` (`U_iff`). The predicates are
  `Prop`-valued, so one definition covers every level.
* `Means.reduce_ty`, `Means.expand_ty`, `Means.conv`: the reading is invariant under conversion
  of the type (through `Reduces.confluent`). `Means.mono`: it is kept at higher levels.
  `Means.unique`: a type is read in one way.
* `Means.expand`: members are closed under expansion.
* `Means.cr`: a readable type has a normal form, its members have normal forms, and every
  `Stuck` term is a member. For the product clause the codomain is read at the variable `0`;
  `instantiate_var_zero` shows that `b[var 0]` is a renaming of `b`, and **`wn_of_rename`**
  (from `beta_rename_inv`: a step of a renamed term is the renaming of a step) gives a normal
  form of `b` from one of `b[var 0]`.
* `fundamental : HasType mlttPTS Γ M A → ∀ σ, Fills Γ σ → Mem (A.subst σ) (M.subst σ)`. In the
  abstraction case the premise `Γ ⊢ pi A B : sort s` puts the product in the universe `s`, so
  the annotation `A` is readable and has a normal form; the body has one because it is a member
  of its type at the variable `0`.
* `fills_var`: in a valid context every variable is a member of its type.

What answers the three obstacles listed on 2026-10-28: the predicate is on annotated terms
(1), the induction is on the typing derivation under an arbitrary substitution of members (2),
and the product clause asks for a normal form of the function itself, not only of its
applications (3).

Local checks on 2027-01-01, against the existing `.lake` oleans (no module was rebuilt):

* `lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true
  Start/MLTTPTSNormal.lean`: exit 0, no output (no warning).
* the same for `Start/MLTTPTS.lean` after the change of its comments: exit 0, no output.
* `#print axioms` for the three theorems: `propext`, `Classical.choice`, `Quot.sound`
  (`docs/goal/evidence/M30-MLTT-axioms.txt`).
* The seven `#check` lines added to `Start/Capstones.lean` were checked in a scratch copy of the
  module. `Start/Capstones.lean` and `Start.lean` themselves were not compiled locally.

`lake build --wfail` was not run locally; it is left to CI.

## 2027-01-01 — `mlttPTS` is consistent

`MLTT.mlttPTS_consistent` (`Start/MLTTPTS.lean`): no closed term of `mlttPTS` has the type
`Π A : sort 0. A`. The erasure of such a term is a closed MLTT term of type `Π A : U₀. A`
(`HasType.toTm`); applied to the empty type it is a closed term of the empty type, which
`MLTT.consistency` excludes. The statement is for all universes and does not use the
normalization of `mlttPTS`.

Local check: `Start/MLTTPTS.lean` compiled alone, exit 0, no output; axioms `propext`,
`Classical.choice`, `Quot.sound`.
