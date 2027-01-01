/-
**The cumulative universe hierarchy** — milestone M34 (`M34-PCC-ANCHOR-CUMULATIVE`).

The proof checker of the `pcc` repository proves facts about its own core rules
(`pcc/proof/rules_typing.py`, `rules_fits.py`).  Those rules are `MLTT.mlttPTS` (sorts `ℕ`, axioms
`l : l+1`, products at `max i j`) with one change: the conversion rule lets a term pass from a
type to every type that its type *fits*, and a universe fits every higher universe.  This module
states that system in Lean and proves, for all universes at once, what `pcc` proves one number of
universes at a time.

* `At`, `Typed F`, `Valid F` — the rules, with the relation `F` of the conversion rule as a
  parameter.  They are the rules of `pcc` constructor by constructor: a variable and a sort are
  typed in every context, an abstraction carries the typing of its domain and of its codomain,
  and validity of the context is a separate judgement.
* `Fits` — `pcc`'s `Fits`: a common reduct, or `sort n` below `sort m` for `n ≤ m`, or products
  with convertible domains and fitting codomains.
* **`typed_alike_iff`** — with conversion only between terms that have a common reduct, the rules
  are exactly `mlttPTS` on valid contexts; `valid_alike_iff` for contexts.
* **`HasType.cumulative`** — every derivation of `mlttPTS` is a derivation of the cumulative
  system; `typed_sort_zero_two` and `not_hasType_sort_zero_two` — the converse fails.
* **`fits_into`** — if `a` fits `c`, every member of `a` is a member of `c`, in the reading of
  types of `Start/MLTTPTSNormal.lean`.
* **`typed_wn`**, **`cumulative_weaklyNormalizing`** — every term typed in a valid context, and
  its type, have normal forms.

`pcc` proves the last statement for each number of universes separately
(`rules_normal.halts_so_high`), because its predicate for `n + 1` universes lives one universe
above its predicate for `n`.  See `docs/goal/evidence/M34-PCC-ANCHOR.md`.
-/

import Start.MLTTPTSNormal
import Start.PTSSyntaxDirected

set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace MLTT

namespace Cumulative

open PureTypeSystem
open MLTT.PTSNormal

/-! ### The rules -/

/-- The two terms have a common reduct. -/
abbrev Alike (a c : E) : Prop := Relation.Join Reduces a c

/-- `pcc` states its rules with `Pars`, zero or more steps of parallel reduction, whose rules are
those of `PureTypeSystem.Parallel`.  It is the relation `Reduces` used here. -/
theorem pars_iff_reduces {a b : E} : Relation.ReflTransGen Parallel a b ↔ Reduces a b :=
  ⟨Parallel.rtc_reduces, Reduces.parallel⟩

/-- `At Γ x A`: the variable `x` has the type `A` in `Γ`. -/
inductive At : List E → ℕ → E → Prop
  | here {b : E} {rest : List E} : At (b :: rest) 0 (b.rename Nat.succ)
  | there {b : E} {rest : List E} {x : ℕ} {below : E} :
      At rest x below → At (b :: rest) (x + 1) (below.rename Nat.succ)

/-- **Cumulativity**: every member of `a` is one of `c`. -/
inductive Fits : E → E → Prop
  | same {a c : E} : Alike a c → Fits a c
  | grow {a c : E} {n m : ℕ} : Reduces a (.sort n) → Reduces c (.sort m) → n ≤ m → Fits a c
  | follow {a c p q p₁ q₁ : E} : Reduces a (.pi p q) → Reduces c (.pi p₁ q₁) → Alike p p₁ →
      Fits q q₁ → Fits a c

/-- The typing rules, with conversion through the relation `F`. -/
inductive Typed (F : E → E → Prop) : List E → E → E → Prop
  | var {Γ : List E} {x : ℕ} {A : E} : At Γ x A → Typed F Γ (.var x) A
  | sort {Γ : List E} {n : ℕ} : Typed F Γ (.sort n) (.sort (n + 1))
  | prod {Γ : List E} {a b : E} {i j : ℕ} : Typed F Γ a (.sort i) →
      Typed F (a :: Γ) b (.sort j) → Typed F Γ (.pi a b) (.sort (max i j))
  | lam {Γ : List E} {a r b : E} {i j : ℕ} : Typed F Γ a (.sort i) →
      Typed F (a :: Γ) r (.sort j) → Typed F (a :: Γ) b r → Typed F Γ (.lam a b) (.pi a r)
  | app {Γ : List E} {f d c a : E} : Typed F Γ f (.pi d c) → Typed F Γ a d →
      Typed F Γ (.app f a) (c.instantiate a)
  | convert {Γ : List E} {t old c : E} {n : ℕ} : Typed F Γ t old → F old c →
      Typed F Γ c (.sort n) → Typed F Γ t c

/-- Each type of the context is one, over the types outside it. -/
inductive Valid (F : E → E → Prop) : List E → Prop
  | nil : Valid F ([] : List E)
  | more {Γ : List E} {a : E} {n : ℕ} : Valid F Γ → Typed F Γ a (.sort n) → Valid F (a :: Γ)

theorem Typed.mono {F G : E → E → Prop} (hFG : ∀ a c, F a c → G a c) {Γ : List E} {M A : E}
    (h : Typed F Γ M A) : Typed G Γ M A := by
  induction h with
  | var hat => exact .var hat
  | sort => exact .sort
  | prod _ _ iha ihb => exact .prod iha ihb
  | lam _ _ _ iha ihr ihb => exact .lam iha ihr ihb
  | app _ _ ihf iha => exact .app ihf iha
  | convert _ hf _ iht ihc => exact .convert iht (hFG _ _ hf) ihc

theorem Valid.mono {F G : E → E → Prop} (hFG : ∀ a c, F a c → G a c) {Γ : List E}
    (h : Valid F Γ) : Valid G Γ := by
  induction h with
  | nil => exact .nil
  | more _ ha ih => exact .more ih (ha.mono hFG)

theorem alike_rename {a c : E} (h : Alike a c) (ρ : ℕ → ℕ) : Alike (a.rename ρ) (c.rename ρ) := by
  obtain ⟨d, had, hcd⟩ := h
  exact ⟨d.rename ρ, had.rename ρ, hcd.rename ρ⟩

theorem alike_subst {a c : E} (h : Alike a c) (σ : ℕ → E) : Alike (a.subst σ) (c.subst σ) := by
  obtain ⟨d, had, hcd⟩ := h
  exact ⟨d.subst σ, had.subst σ, hcd.subst σ⟩

theorem converts_of_alike {a c : E} (h : Alike a c) : Converts a c := by
  obtain ⟨d, had, hcd⟩ := h
  exact .trans _ _ _ had.converts (.symm _ _ hcd.converts)

/-! ### Without cumulativity the rules are `mlttPTS` -/

/-- A product is typed from typings of its two parts. -/
theorem Typed.pi_inv {F : E → E → Prop} {Γ : List E} {a b C : E} (h : Typed F Γ (.pi a b) C) :
    ∃ i j, Typed F Γ a (.sort i) ∧ Typed F (a :: Γ) b (.sort j) := by
  generalize hM : Expr.pi a b = M at h
  induction h with
  | var _ => cases hM
  | sort => cases hM
  | prod ha hb _ _ =>
      cases hM
      exact ⟨_, _, ha, hb⟩
  | lam _ _ _ _ _ _ => cases hM
  | app _ _ _ _ => cases hM
  | convert _ _ _ iht _ => exact iht hM

/-- The renaming sends the variables of `Γ` to variables of `Δ` of the renamed types. -/
def Renames (Γ Δ : List E) (ρ : ℕ → ℕ) : Prop :=
  ∀ x A, At Γ x A → At Δ (ρ x) (A.rename ρ)

theorem rename_succ_lift (a : E) (ρ : ℕ → ℕ) :
    (a.rename Nat.succ).rename (Expr.liftRen ρ) = (a.rename ρ).rename Nat.succ := by
  rw [Expr.rename_comp, Expr.rename_comp]
  congr 1

theorem Renames.lift {Γ Δ : List E} {ρ : ℕ → ℕ} (h : Renames Γ Δ ρ) (a : E) :
    Renames (a :: Γ) (a.rename ρ :: Δ) (Expr.liftRen ρ) := by
  intro x A hat
  cases hat with
  | here =>
      rw [rename_succ_lift]
      exact At.here
  | @there _ _ x below hb =>
      rw [rename_succ_lift]
      exact At.there (h x below hb)

theorem Typed.rename {F : E → E → Prop}
    (hF : ∀ a c (ρ : ℕ → ℕ), F a c → F (a.rename ρ) (c.rename ρ)) {Γ : List E} {M A : E}
    (h : Typed F Γ M A) :
    ∀ {Δ : List E} {ρ : ℕ → ℕ}, Renames Γ Δ ρ → Typed F Δ (M.rename ρ) (A.rename ρ) := by
  induction h with
  | var hat =>
      intro Δ ρ hρ
      exact .var (hρ _ _ hat)
  | sort =>
      intro Δ ρ _
      exact .sort
  | prod _ _ iha ihb =>
      intro Δ ρ hρ
      exact .prod (iha hρ) (ihb (hρ.lift _))
  | lam _ _ _ iha ihr ihb =>
      intro Δ ρ hρ
      exact .lam (iha hρ) (ihr (hρ.lift _)) (ihb (hρ.lift _))
  | @app Γ f d c a _ _ ihf iha =>
      intro Δ ρ hρ
      rw [← Expr.instantiate_rename]
      exact .app (ihf hρ) (iha hρ)
  | convert _ hf _ iht ihc =>
      intro Δ ρ hρ
      exact .convert (iht hρ) (hF _ _ _ hf) (ihc hρ)

/-- Every derivation of `mlttPTS` is one of the rules with conversion between terms that have a
common reduct. -/
theorem typed_of_hasType {Γ : List E} {M A : E} (h : HasType mlttPTS Γ M A) :
    Typed Alike Γ M A := by
  induction h with
  | @ax s t hax =>
      have e : t = s + 1 := hax
      subst e
      exact .sort
  | @var Γ A s _ _ => exact .var .here
  | @weaken Γ M B A s _ _ ihM _ =>
      exact ihM.rename (fun _ _ ρ h => alike_rename h ρ) (fun _ _ h => .there h)
  | @product Γ A B s₁ s₂ s₃ _ _ hr ihA ihB =>
      have e : s₃ = max s₁ s₂ := hr
      subst e
      exact .prod ihA ihB
  | @abstraction Γ A b B s _ _ ihb ihpi =>
      obtain ⟨i, j, hA, hB⟩ := ihpi.pi_inv
      exact .lam hA hB ihb
  | @application Γ f a A B _ _ ihf iha => exact .app ihf iha
  | @conversion Γ M A B s _ _ hc ihM ihB => exact .convert ihM hc.join ihB

theorem sort_hasType {Γ : List E} (h : ValidContext mlttPTS Γ) (n : ℕ) :
    HasType mlttPTS Γ (.sort n) (.sort (n + 1)) := by
  induction h with
  | nil => exact .ax rfl
  | cons _ hA ih => exact .weaken ih hA

theorem at_hasType {Γ : List E} {x : ℕ} {A : E} (hat : At Γ x A) :
    ValidContext mlttPTS Γ → HasType mlttPTS Γ (.var x) A := by
  induction hat with
  | @here b rest =>
      intro hΓ
      cases hΓ with
      | cons _ hb => exact .var hb
  | @there b rest x below _ ih =>
      intro hΓ
      cases hΓ with
      | cons hrest hb => exact .weaken (ih hrest) hb

/-- In a valid context, the rules with conversion between terms that have a common reduct derive
only what `mlttPTS` derives. -/
theorem hasType_of_typed {Γ : List E} {M A : E} (h : Typed Alike Γ M A) :
    ValidContext mlttPTS Γ → HasType mlttPTS Γ M A := by
  induction h with
  | var hat =>
      intro hΓ
      exact at_hasType hat hΓ
  | sort =>
      intro hΓ
      exact sort_hasType hΓ _
  | prod _ _ iha ihb =>
      intro hΓ
      exact .product (iha hΓ) (ihb (.cons hΓ (iha hΓ))) rfl
  | lam _ _ _ iha ihr ihb =>
      intro hΓ
      have hA := iha hΓ
      have hΓ' := ValidContext.cons hΓ hA
      exact .abstraction (ihb hΓ') (.product hA (ihr hΓ') rfl)
  | app _ _ ihf iha =>
      intro hΓ
      exact .application (ihf hΓ) (iha hΓ)
  | convert _ hj _ iht ihc =>
      intro hΓ
      exact .conversion (iht hΓ) (ihc hΓ) (converts_of_alike hj)

/-- **Without cumulativity the rules are `mlttPTS`.** -/
theorem typed_alike_iff {Γ : List E} {M A : E} (hΓ : ValidContext mlttPTS Γ) :
    Typed Alike Γ M A ↔ HasType mlttPTS Γ M A :=
  ⟨fun h => hasType_of_typed h hΓ, typed_of_hasType⟩

theorem valid_alike_iff {Γ : List E} : Valid Alike Γ ↔ ValidContext mlttPTS Γ := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | more _ ha ih => exact .cons ih (hasType_of_typed ha ih)
  · intro h
    induction h with
    | nil => exact .nil
    | cons _ hA ih => exact .more ih (typed_of_hasType hA)

/-- **Every derivation of `mlttPTS` is a derivation of the cumulative system.** -/
theorem HasType.cumulative {Γ : List E} {M A : E} (h : HasType mlttPTS Γ M A) :
    Typed Fits Γ M A :=
  (typed_of_hasType h).mono (fun _ _ => Fits.same)

theorem ValidContext.cumulative {Γ : List E} (h : ValidContext mlttPTS Γ) : Valid Fits Γ :=
  (valid_alike_iff.mpr h).mono (fun _ _ => Fits.same)

/-- In the cumulative system the universe `0` is a member of the universe `2`. -/
theorem typed_sort_zero_two : Typed Fits ([] : List E) (.sort 0) (.sort 2) :=
  .convert (n := 3) .sort (.grow (n := 1) (m := 2) .refl .refl (by decide)) .sort

theorem mlttPTS_functional : Functional mlttPTS :=
  ⟨fun _ _ _ (h : _ = _) (h' : _ = _) => h.trans h'.symm,
    fun _ _ _ _ (h : _ = _) (h' : _ = _) => h.trans h'.symm⟩

/-- In `mlttPTS` it is not: the cumulative system derives more. -/
theorem not_hasType_sort_zero_two :
    ¬ HasType mlttPTS ([] : List E) (.sort 0) (.sort 2) := by
  intro h
  have h1 : HasType mlttPTS ([] : List E) (.sort 0) (.sort 1) := .ax rfl
  have hc := HasType.type_unique_of_functional mlttPTS_functional h1 h
  have e := Normal.eq_of_converts (Normal.sort 1) (Normal.sort 2) hc
  have e' : (1 : ℕ) = 2 := Expr.sort.inj e
  exact absurd e' (by decide)

/-! ### A type that fits another has fewer members -/

theorem U_mono {i j : ℕ} (hij : i ≤ j) {t : E} (h : U i t) : U j t := by
  obtain ⟨P, hP⟩ := U_iff.mp h
  exact U_iff.mpr ⟨P, hP.mono hij⟩

theorem means_of_alike {low : ℕ → E → Prop} {n : ℕ} {a a' : E} {P : E → Prop}
    (h : Means low n a P) (hj : Alike a a') : Means low n a' P := by
  obtain ⟨d, had, ha'd⟩ := hj
  exact (h.reduce_ty had).expand_ty ha'd

/-- **Cumulativity is sound for the reading of types**: if `a` fits `c`, every member of `a` is
a member of `c`, under every substitution. -/
theorem fits_into {a c : E} (h : Fits a c) :
    ∀ (σ : ℕ → E) {n n' : ℕ} {P Q : E → Prop}, Means U n (a.subst σ) P →
      Means U n' (c.subst σ) Q → ∀ t, P t → Q t := by
  induction h with
  | @same a c hj =>
      intro σ n n' P Q hP hQ t ht
      have hP' : Means U n (c.subst σ) P := means_of_alike hP (alike_subst hj σ)
      exact ((hP'.mono (le_max_left n n')).unique (hQ.mono (le_max_right n n')) t).mp ht
  | @grow a c i j ha hc hij =>
      intro σ n n' P Q hP hQ t ht
      have ha' : Reduces (a.subst σ) (.sort i) := ha.subst σ
      have hc' : Reduces (c.subst σ) (.sort j) := hc.subst σ
      have h1 := (hP.reduce_ty ha').sort_inv
      have h2 := (hQ.reduce_ty hc').sort_inv
      exact (h2.2 t).mpr (U_mono hij ((h1.2 t).mp ht))
  | @follow a c p q p₁ q₁ ha hc hj _ ih =>
      intro σ n n' P Q hP hQ t ht
      have ha' : Reduces (a.subst σ) (.pi (p.subst σ) (q.subst (Expr.liftSub σ))) := ha.subst σ
      have hc' : Reduces (c.subst σ) (.pi (p₁.subst σ) (q₁.subst (Expr.liftSub σ))) :=
        hc.subst σ
      obtain ⟨D, B, hD, hB, hPiff⟩ := (hP.reduce_ty ha').pi_inv
      obtain ⟨D', B', hD', hB', hQiff⟩ := (hQ.reduce_ty hc').pi_inv
      obtain ⟨hwn, hall⟩ := (hPiff t).mp ht
      refine (hQiff t).mpr ⟨hwn, fun m hm' => ?_⟩
      have hDD : ∀ x, D x ↔ D' x := fun x =>
        (((means_of_alike hD (alike_subst hj σ)).mono (le_max_left n n')).unique
          (hD'.mono (le_max_right n n')) x)
      have hm : D m := (hDD m).mpr hm'
      have h1 := hB m hm
      have h2 := hB' m hm'
      rw [instantiate_liftSub] at h1 h2
      exact ih (PTSNormal.scons m σ) h1 h2 _ (hall m hm)

/-! ### Each rule keeps terms in their types -/

/-- The reading of a product, from readings of its domain and of its codomain at every member of
the domain. -/
theorem means_pi {σ : ℕ → E} {a r : E} {i j : ℕ} {D : E → Prop}
    (hD : Means U i (a.subst σ) D)
    (hB : ∀ m, D m → ∃ Q, Means U j (r.subst (PTSNormal.scons m σ)) Q) :
    ∃ Bf : ∀ m, D m → E → Prop, (∀ m h, Means U j (r.subst (PTSNormal.scons m σ)) (Bf m h)) ∧
      Means U (max i j) ((Expr.pi a r).subst σ)
        (fun t => WeaklyNormalizing t ∧ ∀ m (h : D m), Bf m h (.app t m)) := by
  choose Bf hBf using hB
  refine ⟨Bf, hBf, .pi (d := a.subst σ) (b := r.subst (Expr.liftSub σ)) (B := Bf) .refl
    (hD.mono (le_max_left i j)) (fun m h => ?_) (fun _ => Iff.rfl)⟩
  rw [instantiate_liftSub]
  exact (hBf m h).mono (le_max_right i j)

theorem at_mem {Γ : List E} {x : ℕ} {A : E} (h : At Γ x A) :
    ∀ σ : ℕ → E, Fills Γ σ → Mem (A.subst σ) (σ x) := by
  induction h with
  | @here b rest =>
      intro σ hσ
      rw [Expr.subst_rename]
      exact hσ.2
  | @there b rest x below _ ih =>
      intro σ hσ
      rw [Expr.subst_rename]
      exact ih _ hσ.1

/-- **The fundamental lemma for the cumulative system.** -/
theorem fundamental {Γ : List E} {M A : E} (h : Typed Fits Γ M A) :
    ∀ σ : ℕ → E, Fills Γ σ → Mem (A.subst σ) (M.subst σ) := by
  induction h with
  | var hat =>
      intro σ hσ
      exact at_mem hat σ hσ
  | @sort Γ n =>
      intro σ _
      exact mem_sort (U_iff.mpr ⟨U n, .sort (Nat.lt_succ_self n) .refl (fun _ => Iff.rfl)⟩)
  | @prod Γ a b i j _ _ iha ihb =>
      intro σ hσ
      obtain ⟨D, hD⟩ := U_iff.mp (iha σ hσ).sort
      obtain ⟨Bf, _, hpi⟩ := means_pi (r := b) hD (fun m hm =>
        U_iff.mp (ihb (PTSNormal.scons m σ) (fills_scons hσ ⟨i, D, hD, hm⟩)).sort)
      exact mem_sort (U_iff.mpr ⟨_, hpi⟩)
  | @lam Γ a r b i j _ _ _ iha ihr ihb =>
      intro σ hσ
      obtain ⟨D, hD⟩ := U_iff.mp (iha σ hσ).sort
      obtain ⟨Bf, hBf, hpi⟩ := means_pi (r := r) hD (fun m hm =>
        U_iff.mp (ihr (PTSNormal.scons m σ) (fills_scons hσ ⟨i, D, hD, hm⟩)).sort)
      refine ⟨max i j, _, hpi, ?_, ?_⟩
      · have hv : D (.var 0) := hD.cr'.2.2 _ (stuck_var 0)
        obtain ⟨n', P', hm', hp'⟩ :=
          ihb (PTSNormal.scons (.var 0) σ) (fills_scons hσ ⟨i, D, hD, hv⟩)
        have h0 : WeaklyNormalizing (b.subst (PTSNormal.scons (.var 0) σ)) := hm'.cr'.2.1 _ hp'
        rw [← instantiate_liftSub, instantiate_var_zero] at h0
        exact wn_lam hD.cr'.1 (wn_of_rename h0)
      · intro m hm
        obtain ⟨n', P', hm', hp'⟩ := ihb (PTSNormal.scons m σ) (fills_scons hσ ⟨i, D, hD, hm⟩)
        have h1 := hBf m hm
        have h2 : Bf m hm (b.subst (PTSNormal.scons m σ)) := (hm'.unique' h1 (.refl _) _).mp hp'
        refine h1.expand' ?_ h2
        rw [← instantiate_liftSub]
        exact .single (Beta.head _ _ _)
  | @app Γ f d c a _ _ ihf iha =>
      intro σ hσ
      obtain ⟨n, P, hm, hp⟩ := ihf σ hσ
      obtain ⟨D, Bf, hD, hBf, hPiff⟩ := Means.pi_inv hm
      obtain ⟨n', Q, hm', hq⟩ := iha σ hσ
      have hDa : D (a.subst σ) := (hm'.unique' hD (.refl _) _).mp hq
      refine ⟨n, Bf _ hDa, ?_, ((hPiff _).mp hp).2 _ hDa⟩
      rw [← Expr.instantiate_subst]
      exact hBf _ hDa
  | @convert Γ t old c n _ hf _ iht ihc =>
      intro σ hσ
      obtain ⟨n₁, P, hm, hp⟩ := iht σ hσ
      obtain ⟨Q, hQ⟩ := U_iff.mp (ihc σ hσ).sort
      exact ⟨n, Q, hQ, fits_into hf σ hm hQ _ hp⟩

theorem fills_var {Γ : List E} (h : Valid Fits Γ) :
    ∀ k : ℕ, Fills Γ (fun n => .var (n + k)) := by
  induction h with
  | nil =>
      intro k
      trivial
  | @more Γ a s _ ha ih =>
      intro k
      have e : (fun n => (Expr.var (n + 1 + k) : E)) = fun n => .var (n + (k + 1)) := by
        funext n
        congr 1
        omega
      have hσ : Fills Γ (fun n => .var (n + 1 + k)) := by
        rw [e]
        exact ih (k + 1)
      obtain ⟨D, hD⟩ := U_iff.mp (fundamental ha _ hσ).sort
      exact ⟨hσ, s, D, hD, hD.cr'.2.2 _ (stuck_var _)⟩

/-! ### Normalization -/

/-- **A term typed in the cumulative system, and its type, have normal forms.** -/
theorem typed_wn {Γ : List E} {M A : E} (hΓ : Valid Fits Γ) (h : Typed Fits Γ M A) :
    WeaklyNormalizing M ∧ WeaklyNormalizing A := by
  have hf : Fills Γ (Expr.var : ℕ → E) := fills_var hΓ 0
  obtain ⟨n, P, hm, hp⟩ := fundamental h _ hf
  rw [Expr.subst_var] at hm hp
  exact ⟨hm.cr'.2.1 _ hp, hm.cr'.1⟩

/-- **Weak normalization of the cumulative hierarchy**, for all universes at once. -/
theorem cumulative_weaklyNormalizing (Γ : List E) (hΓ : Valid Fits Γ) (M : E)
    (hM : ∃ A, Typed Fits Γ M A ∨ Typed Fits Γ A M) : WeaklyNormalizing M := by
  obtain ⟨A, h | h⟩ := hM
  · exact (typed_wn hΓ h).1
  · exact (typed_wn hΓ h).2

end Cumulative

end MLTT
