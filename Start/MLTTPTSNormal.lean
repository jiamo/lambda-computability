/-
**Normalization of `mlttPTS`, annotations included** — milestone M30 (`M30-UNIFY-PTS-ANNOT`).

`Start/MLTTPTS.lean` reaches weak normalization of the pure type system `MLTT.mlttPTS` (sorts `ℕ`,
axioms `l : l+1`, rules `(i, j, max i j)`) only up to `MLTT.AnnotationWN`: the erasure into MLTT
does not see the domain written in an abstraction, so the normalization of MLTT says nothing about
a redex inside it.  This module does not erase.  It proves weak normalization of the annotated
terms directly, by a Tait predicate.

* `Means low n a P` — the type `a` is read, with the universes below `n` read by `low`, as the set
  of terms `P`: a type that reduces to a neutral term as the terms that reduce to a neutral term, a
  type that reduces to `sort i` as `low i`, and a type that reduces to `pi d b` as
  `{t | t has a normal form ∧ ∀ m ∈ ⟦d⟧, t m ∈ ⟦b[m]⟧}`.  The first conjunct is what makes the
  argument see annotations: for `lam A b` it asks that `A` has a normal form, which holds because
  `A` is a member of a universe, and that `b` has one, which holds because `b[x]` is a member of
  its type at a variable `x`.
* `U n` — the members of the universe `n`: the types that `Means U n` reads.  The predicates are
  `Prop`-valued, so `U` is defined for all levels at once by recursion on the level.
* `Means.cr` — a readable type has a normal form, its members have normal forms, and every term
  that reduces to a neutral term is a member.
* `fundamental` — a typed term is a member of its type under every substitution of members for
  the variables.
* **`mlttPTS_weaklyNormalizing`**, **`mlttPTS_stronglyNormalizing`** (by the absorbed
  `PureTypeSystem.weak_implies_strong`) and **`annotationWN`**.

The argument was first checked in the proof checker of the `pcc` repository
(`pcc/proof/rules_normal.py`), for the same system with cumulativity and one universe at a time;
see `docs/goal/evidence/M34-PCC-ANCHOR.md`.
-/

import Start.MLTTPTS

set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace MLTT

namespace PTSNormal

open PureTypeSystem

/-- Terms of a pure type system whose sorts are natural numbers. -/
abbrev E := PureTypeSystem.Expr ℕ

/-! ### Neutral terms -/

/-- A variable applied to normal arguments. -/
inductive Neu : E → Prop
  | var (n : ℕ) : Neu (.var n)
  | app {f a : E} : Neu f → Normal a → Neu (.app f a)

theorem Neu.normal {t : E} (h : Neu t) : Normal t := by
  induction h with
  | var n => exact Normal.var n
  | @app f a hf ha ih =>
      intro N hN
      cases hN with
      | head A b a' => cases hf
      | app_left h => exact ih _ h
      | app_right h => exact ha _ h

/-- The term reduces to a neutral term. -/
def Stuck (t : E) : Prop := ∃ k, Reduces t k ∧ Neu k

theorem Stuck.wn {t : E} (h : Stuck t) : WeaklyNormalizing t := by
  obtain ⟨k, hk, hn⟩ := h
  exact ⟨k, hk, hn.normal⟩

theorem stuck_var (n : ℕ) : Stuck (.var n) := ⟨_, .refl, .var n⟩

theorem wn_of_reduces {t t' : E} (h : Reduces t' t) (ht : WeaklyNormalizing t) :
    WeaklyNormalizing t' := by
  obtain ⟨k, hk, hn⟩ := ht
  exact ⟨k, h.trans hk, hn⟩

theorem stuck_of_reduces {t t' : E} (h : Reduces t' t) (ht : Stuck t) : Stuck t' := by
  obtain ⟨k, hk, hn⟩ := ht
  exact ⟨k, h.trans hk, hn⟩

/-- Every reduct of a term reaches the normal form of the term. -/
theorem normal_reduct {t k c : E} (hk : Reduces t k) (hn : Normal k) (hc : Reduces t c) :
    Reduces c k := by
  obtain ⟨d, hkd, hcd⟩ := Reduces.confluent hk hc
  have e : k = d := hn.reduces_eq hkd
  rw [e]
  exact hcd

theorem normal_lam {A b : E} (hA : Normal A) (hb : Normal b) : Normal (.lam A b) := by
  intro N h
  cases h with
  | lam_domain h => exact hA _ h
  | lam_body h => exact hb _ h

theorem normal_pi {A B : E} (hA : Normal A) (hB : Normal B) : Normal (.pi A B) := by
  intro N h
  cases h with
  | pi_domain h => exact hA _ h
  | pi_body h => exact hB _ h

theorem wn_lam {A b : E} (hA : WeaklyNormalizing A) (hb : WeaklyNormalizing b) :
    WeaklyNormalizing (.lam A b) := by
  obtain ⟨A', hA', hAn⟩ := hA
  obtain ⟨b', hb', hbn⟩ := hb
  exact ⟨.lam A' b', Reduces.lam hA' hb', normal_lam hAn hbn⟩

theorem wn_pi {A B : E} (hA : WeaklyNormalizing A) (hB : WeaklyNormalizing B) :
    WeaklyNormalizing (.pi A B) := by
  obtain ⟨A', hA', hAn⟩ := hA
  obtain ⟨B', hB', hBn⟩ := hB
  exact ⟨.pi A' B', Reduces.pi hA' hB', normal_pi hAn hBn⟩

theorem Stuck.app {t m : E} (ht : Stuck t) (hm : WeaklyNormalizing m) : Stuck (.app t m) := by
  obtain ⟨k, hk, hn⟩ := ht
  obtain ⟨m', hm', hmn⟩ := hm
  exact ⟨.app k m', Reduces.app hk hm', .app hn hmn⟩

theorem ne_not_sort {a k : E} {i : ℕ} (hk : Reduces a k) (hn : Neu k)
    (hs : Reduces a (.sort i)) : False := by
  have e := reduces_sort (normal_reduct hk hn.normal hs)
  subst e
  cases hn

theorem ne_not_pi {a k d b : E} (hk : Reduces a k) (hn : Neu k)
    (hp : Reduces a (.pi d b)) : False := by
  obtain ⟨A', B', rfl, _, _⟩ := (normal_reduct hk hn.normal hp).pi_inv
  cases hn

theorem sort_not_pi {a d b : E} {i : ℕ} (hs : Reduces a (.sort i))
    (hp : Reduces a (.pi d b)) : False := by
  obtain ⟨A', B', e, _, _⟩ := (normal_reduct hs (Normal.sort i) hp).pi_inv
  cases e

theorem sort_reduct_unique {a : E} {i j : ℕ} (hi : Reduces a (.sort i))
    (hj : Reduces a (.sort j)) : i = j :=
  Expr.sort.inj (reduces_sort (normal_reduct hi (Normal.sort i) hj))

theorem reduces_instantiate {b b' : E} (h : Reduces b b') (m : E) :
    Reduces (b.instantiate m) (b'.instantiate m) := h.subst _

/-! ### Renaming reflects normal forms -/

/-- A step of a renamed term is the renaming of a step of the term. -/
theorem beta_rename_inv {X N : E} (h : Beta X N) :
    ∀ (M : E) (ρ : ℕ → ℕ), X = M.rename ρ → ∃ M', Beta M M' ∧ N = M'.rename ρ := by
  induction h with
  | head A b a =>
      intro M ρ hX
      cases M with
      | app f₀ a₀ =>
          simp only [Expr.rename, Expr.app.injEq] at hX
          obtain ⟨hf, rfl⟩ := hX
          cases f₀ with
          | lam A₀ b₀ =>
              simp only [Expr.rename, Expr.lam.injEq] at hf
              obtain ⟨rfl, rfl⟩ := hf
              exact ⟨b₀.instantiate a₀, Beta.head _ _ _, Expr.instantiate_rename b₀ a₀ ρ⟩
          | _ => simp [Expr.rename] at hf
      | _ => simp [Expr.rename] at hX
  | @app_left f f' a _ ih =>
      intro M ρ hX
      cases M with
      | app f₀ a₀ =>
          simp only [Expr.rename, Expr.app.injEq] at hX
          obtain ⟨rfl, rfl⟩ := hX
          obtain ⟨f₁, hf₁, rfl⟩ := ih f₀ ρ rfl
          exact ⟨.app f₁ a₀, Beta.app_left hf₁, rfl⟩
      | _ => simp [Expr.rename] at hX
  | @app_right f a a' _ ih =>
      intro M ρ hX
      cases M with
      | app f₀ a₀ =>
          simp only [Expr.rename, Expr.app.injEq] at hX
          obtain ⟨rfl, rfl⟩ := hX
          obtain ⟨a₁, ha₁, rfl⟩ := ih a₀ ρ rfl
          exact ⟨.app f₀ a₁, Beta.app_right ha₁, rfl⟩
      | _ => simp [Expr.rename] at hX
  | @lam_domain A A' b _ ih =>
      intro M ρ hX
      cases M with
      | lam A₀ b₀ =>
          simp only [Expr.rename, Expr.lam.injEq] at hX
          obtain ⟨rfl, rfl⟩ := hX
          obtain ⟨A₁, hA₁, rfl⟩ := ih A₀ ρ rfl
          exact ⟨.lam A₁ b₀, Beta.lam_domain hA₁, rfl⟩
      | _ => simp [Expr.rename] at hX
  | @lam_body A b b' _ ih =>
      intro M ρ hX
      cases M with
      | lam A₀ b₀ =>
          simp only [Expr.rename, Expr.lam.injEq] at hX
          obtain ⟨rfl, rfl⟩ := hX
          obtain ⟨b₁, hb₁, rfl⟩ := ih b₀ (Expr.liftRen ρ) rfl
          exact ⟨.lam A₀ b₁, Beta.lam_body hb₁, rfl⟩
      | _ => simp [Expr.rename] at hX
  | @pi_domain A A' B _ ih =>
      intro M ρ hX
      cases M with
      | pi A₀ B₀ =>
          simp only [Expr.rename, Expr.pi.injEq] at hX
          obtain ⟨rfl, rfl⟩ := hX
          obtain ⟨A₁, hA₁, rfl⟩ := ih A₀ ρ rfl
          exact ⟨.pi A₁ B₀, Beta.pi_domain hA₁, rfl⟩
      | _ => simp [Expr.rename] at hX
  | @pi_body A B B' _ ih =>
      intro M ρ hX
      cases M with
      | pi A₀ B₀ =>
          simp only [Expr.rename, Expr.pi.injEq] at hX
          obtain ⟨rfl, rfl⟩ := hX
          obtain ⟨B₁, hB₁, rfl⟩ := ih B₀ (Expr.liftRen ρ) rfl
          exact ⟨.pi A₀ B₁, Beta.pi_body hB₁, rfl⟩
      | _ => simp [Expr.rename] at hX

theorem reduces_rename_inv {M : E} {ρ : ℕ → ℕ} {N : E} (h : Reduces (M.rename ρ) N) :
    ∃ M', Reduces M M' ∧ N = M'.rename ρ := by
  induction h with
  | refl => exact ⟨M, .refl, rfl⟩
  | tail _ hs ih =>
      obtain ⟨M₁, h₁, rfl⟩ := ih
      obtain ⟨M₂, h₂, rfl⟩ := beta_rename_inv hs M₁ ρ rfl
      exact ⟨M₂, h₁.tail h₂, rfl⟩

/-- **Renaming reflects normal forms**: if a renaming of a term has a normal form, so has the
term.  The renaming need not be injective. -/
theorem wn_of_rename {M : E} {ρ : ℕ → ℕ} (h : WeaklyNormalizing (M.rename ρ)) :
    WeaklyNormalizing M := by
  obtain ⟨N, hN, hn⟩ := h
  obtain ⟨M', hM', rfl⟩ := reduces_rename_inv hN
  exact ⟨M', hM', fun K hK => hn _ (hK.rename ρ)⟩

/-- Putting a variable into a body renames the body. -/
theorem instantiate_var_zero (b : E) : b.instantiate (.var 0) = b.rename Nat.pred := by
  have h := Expr.rename_subst b Nat.pred (Expr.var : ℕ → E)
  rw [Expr.subst_var] at h
  rw [h]
  unfold Expr.instantiate
  congr 1
  funext n
  cases n <;> rfl

/-- A substitution extended by one term. -/
def scons (m : E) (σ : ℕ → E) : ℕ → E
  | 0 => m
  | n + 1 => σ n

theorem instantiate_liftSub (b : E) (σ : ℕ → E) (m : E) :
    (b.subst (Expr.liftSub σ)).instantiate m = b.subst (scons m σ) := by
  unfold Expr.instantiate
  rw [Expr.subst_subst]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n =>
      show Expr.subst (Expr.single m) (Expr.rename Nat.succ (σ n)) = σ n
      rw [Expr.subst_rename]
      have e : (Expr.single m ∘ Nat.succ) = (Expr.var : ℕ → E) := by
        funext k
        rfl
      rw [e, Expr.subst_var]

theorem converts_subst {A B : E} (h : Converts A B) (σ : ℕ → E) :
    Converts (A.subst σ) (B.subst σ) := by
  induction h with
  | rel x y hxy => exact .rel _ _ (hxy.subst σ)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-! ### Reading a type -/

/-- `Means low n a P`: the members of the type `a` are the terms in `P`, where `low i` are the
members of the universe `i < n`. -/
inductive Means (low : ℕ → E → Prop) (n : ℕ) : E → (E → Prop) → Prop
  | ne {a k : E} {P : E → Prop} : Reduces a k → Neu k → (∀ t, P t ↔ Stuck t) → Means low n a P
  | sort {a : E} {i : ℕ} {P : E → Prop} : i < n → Reduces a (.sort i) →
      (∀ t, P t ↔ low i t) → Means low n a P
  | pi {a d b : E} {P D : E → Prop} {B : ∀ m, D m → E → Prop} :
      Reduces a (.pi d b) → Means low n d D →
      (∀ m (h : D m), Means low n (b.instantiate m) (B m h)) →
      (∀ t, P t ↔ WeaklyNormalizing t ∧ ∀ m (h : D m), B m h (.app t m)) → Means low n a P

namespace Means

variable {low : ℕ → E → Prop} {n : ℕ} {a : E} {P : E → Prop}

/-- A type that reduces to a readable type is read in the same way. -/
theorem expand_ty {a' : E} (h : Means low n a P) (hr : Reduces a' a) : Means low n a' P := by
  cases h with
  | ne hk hn hP => exact .ne (hr.trans hk) hn hP
  | sort hi hs hP => exact .sort hi (hr.trans hs) hP
  | pi hp hD hB hP => exact .pi (hr.trans hp) hD hB hP

/-- A reduct of a readable type is read in the same way. -/
theorem reduce_ty (h : Means low n a P) : ∀ {a' : E}, Reduces a a' → Means low n a' P := by
  induction h with
  | @ne a k P hk hn hP =>
      intro a' hr
      exact .ne (normal_reduct hk hn.normal hr) hn hP
  | @sort a i P hi hs hP =>
      intro a' hr
      exact .sort hi (normal_reduct hs (Normal.sort i) hr) hP
  | @pi a d b P D B hp _ _ hP ihD ihB =>
      intro a' hr
      obtain ⟨c, hc, hc'⟩ := Reduces.confluent hp hr
      obtain ⟨d', b', rfl, hd, hb⟩ := hc.pi_inv
      exact .pi hc' (ihD hd) (fun m h => ihB m h (reduces_instantiate hb m)) hP

/-- Convertible types are read in the same way. -/
theorem conv {a' : E} (h : Means low n a P) (hc : Converts a a') : Means low n a' P := by
  obtain ⟨c, hac, ha'c⟩ := hc.join
  exact (h.reduce_ty hac).expand_ty ha'c

theorem mono {n' : ℕ} (h : Means low n a P) (hn : n ≤ n') : Means low n' a P := by
  induction h with
  | ne hk hne hP => exact .ne hk hne hP
  | sort hi hs hP => exact .sort (lt_of_lt_of_le hi hn) hs hP
  | pi hp _ _ hP ihD ihB => exact .pi hp ihD ihB hP

/-- Only the universes below `n` matter. -/
theorem congr_low {low' : ℕ → E → Prop} (hl : ∀ i, i < n → ∀ t, low i t ↔ low' i t)
    (h : Means low n a P) : Means low' n a P := by
  induction h with
  | ne hk hne hP => exact .ne hk hne hP
  | sort hi hs hP => exact .sort hi hs (fun t => (hP t).trans (hl _ hi t))
  | pi hp _ _ hP ihD ihB => exact .pi hp ihD ihB hP

theorem sort_inv {i : ℕ} (h : Means low n (.sort i) P) : i < n ∧ ∀ t, P t ↔ low i t := by
  cases h with
  | ne hk hn hP => exact (ne_not_sort hk hn .refl).elim
  | @sort _ j _ hj hs hP =>
      have e : i = j := sort_reduct_unique .refl hs
      subst e
      exact ⟨hj, hP⟩
  | pi hp hD hB hP => exact (sort_not_pi .refl hp).elim

theorem pi_inv {d b : E} (h : Means low n (.pi d b) P) :
    ∃ (D : E → Prop) (B : ∀ m, D m → E → Prop), Means low n d D ∧
      (∀ m (h : D m), Means low n (b.instantiate m) (B m h)) ∧
      ∀ t, P t ↔ WeaklyNormalizing t ∧ ∀ m (h : D m), B m h (.app t m) := by
  cases h with
  | ne hk hn hP => exact (ne_not_pi hk hn .refl).elim
  | sort hi hs hP => exact (sort_not_pi hs .refl).elim
  | @pi _ d₁ b₁ _ D B hp hD hB hP =>
      obtain ⟨d', b', e, hd, hb⟩ := hp.pi_inv
      cases e
      exact ⟨D, B, hD.expand_ty hd, fun m h => (hB m h).expand_ty (reduces_instantiate hb m), hP⟩

/-- **A type is read in one way.** -/
theorem unique (h₁ : Means low n a P) :
    ∀ {Q : E → Prop}, Means low n a Q → ∀ t, P t ↔ Q t := by
  induction h₁ with
  | @ne a k P hk hn hP =>
      intro Q h₂ t
      cases h₂ with
      | ne hk' hn' hQ => exact (hP t).trans (hQ t).symm
      | sort hi hs hQ => exact (ne_not_sort hk hn hs).elim
      | pi hp hD hB hQ => exact (ne_not_pi hk hn hp).elim
  | @sort a i P hi hs hP =>
      intro Q h₂ t
      cases h₂ with
      | ne hk' hn' hQ => exact (ne_not_sort hk' hn' hs).elim
      | @sort _ j _ hj hs' hQ =>
          have e : i = j := sort_reduct_unique hs hs'
          subst e
          exact (hP t).trans (hQ t).symm
      | pi hp hD hB hQ => exact (sort_not_pi hs hp).elim
  | @pi a d b P D B hp _ _ hP ihD ihB =>
      intro Q h₂ t
      cases h₂ with
      | ne hk' hn' hQ => exact (ne_not_pi hk' hn' hp).elim
      | sort hi hs hQ => exact (sort_not_pi hs hp).elim
      | @pi _ d' b' _ D' B' hp' hD' hB' hQ =>
          obtain ⟨c, hc, hc'⟩ := Reduces.confluent hp hp'
          obtain ⟨x, y, rfl, hdx, hby⟩ := hc.pi_inv
          obtain ⟨x', y', e, hdx', hby'⟩ := hc'.pi_inv
          cases e
          have hDD : ∀ t, D t ↔ D' t := ihD ((hD'.reduce_ty hdx').expand_ty hdx)
          have hBB : ∀ m (h : D m) (h' : D' m) t, B m h t ↔ B' m h' t := fun m h h' =>
            ihB m h (((hB' m h').reduce_ty (reduces_instantiate hby' m)).expand_ty
              (reduces_instantiate hby m))
          rw [hP t, hQ t]
          constructor
          · rintro ⟨ht, hall⟩
            exact ⟨ht, fun m h' =>
              (hBB m ((hDD m).mpr h') h' _).mp (hall m ((hDD m).mpr h'))⟩
          · rintro ⟨ht, hall⟩
            exact ⟨ht, fun m h =>
              (hBB m h ((hDD m).mp h) _).mpr (hall m ((hDD m).mp h))⟩

/-- A type is read in one way, at whatever levels and up to conversion. -/
theorem unique' {n' : ℕ} {a' : E} {Q : E → Prop} (h₁ : Means low n a P)
    (h₂ : Means low n' a' Q) (hc : Converts a a') : ∀ t, P t ↔ Q t :=
  ((h₁.conv hc).mono (le_max_left n n')).unique (h₂.mono (le_max_right n n'))

/-- The members of a type are closed under expansion. -/
theorem expand (hlow : ∀ i, i < n → ∀ t t', Reduces t' t → low i t → low i t')
    (h : Means low n a P) : ∀ {t t' : E}, Reduces t' t → P t → P t' := by
  induction h with
  | @ne a k P hk hn hP =>
      intro t t' hr ht
      exact (hP t').mpr (stuck_of_reduces hr ((hP t).mp ht))
  | @sort a i P hi hs hP =>
      intro t t' hr ht
      exact (hP t').mpr (hlow i hi t t' hr ((hP t).mp ht))
  | @pi a d b P D B hp _ _ hP _ ihB =>
      intro t t' hr ht
      obtain ⟨hwn, hall⟩ := (hP t).mp ht
      exact (hP t').mpr ⟨wn_of_reduces hr hwn, fun m hm =>
        ihB m hm (Reduces.app hr .refl) (hall m hm)⟩

/-- **A readable type has a normal form, so have its members, and every term that reduces to a
neutral term is a member**, provided the same holds for the universes below. -/
theorem cr (hlow : ∀ i, i < n → ∀ t, low i t → WeaklyNormalizing t)
    (hlow' : ∀ i, i < n → ∀ t, Stuck t → low i t) (h : Means low n a P) :
    WeaklyNormalizing a ∧ (∀ t, P t → WeaklyNormalizing t) ∧ (∀ t, Stuck t → P t) := by
  induction h with
  | @ne a k P hk hn hP =>
      exact ⟨⟨k, hk, hn.normal⟩, fun t ht => ((hP t).mp ht).wn, fun t ht => (hP t).mpr ht⟩
  | @sort a i P hi hs hP =>
      exact ⟨⟨.sort i, hs, Normal.sort i⟩, fun t ht => hlow i hi t ((hP t).mp ht),
        fun t ht => (hP t).mpr (hlow' i hi t ht)⟩
  | @pi a d b P D B hp _ _ hP ihD ihB =>
      obtain ⟨hd, hD1, hD3⟩ := ihD
      have hv : D (.var 0) := hD3 _ (stuck_var 0)
      have hb : WeaklyNormalizing b := by
        have h0 := (ihB (.var 0) hv).1
        rw [instantiate_var_zero] at h0
        exact wn_of_rename h0
      exact ⟨wn_of_reduces hp (wn_pi hd hb), fun t ht => ((hP t).mp ht).1,
        fun t ht => (hP t).mpr ⟨ht.wn, fun m hm => (ihB m hm).2.2 _ (ht.app (hD1 m hm))⟩⟩

end Means

/-! ### The universes -/

/-- **The members of the universe `n`**: the types that can be read with the universes below
`n`.  All levels at once, by recursion on the level. -/
def U (n : ℕ) (a : E) : Prop :=
  ∃ P, Means (fun i b => ∃ _ : i < n, U i b) n a P
termination_by n

theorem U_iff {n : ℕ} {a : E} : U n a ↔ ∃ P, Means U n a P := by
  rw [U]
  constructor
  · rintro ⟨P, h⟩
    exact ⟨P, h.congr_low (fun i hi t => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩)⟩
  · rintro ⟨P, h⟩
    exact ⟨P, h.congr_low (fun i hi t => ⟨fun h => ⟨hi, h⟩, fun ⟨_, h⟩ => h⟩)⟩

theorem U_stuck {i : ℕ} {t : E} (h : Stuck t) : U i t := by
  obtain ⟨k, hk, hn⟩ := h
  exact U_iff.mpr ⟨Stuck, .ne hk hn (fun _ => Iff.rfl)⟩

theorem U_expand {i : ℕ} {t t' : E} (hr : Reduces t' t) (h : U i t) : U i t' := by
  obtain ⟨P, hP⟩ := U_iff.mp h
  exact U_iff.mpr ⟨P, hP.expand_ty hr⟩

/-- The members of a universe have normal forms. -/
theorem U_wn : ∀ (n : ℕ) (t : E), U n t → WeaklyNormalizing t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro t ht
      obtain ⟨P, hP⟩ := U_iff.mp ht
      exact (hP.cr (fun i hi t => ih i hi t) (fun _ _ _ h => U_stuck h)).1

theorem Means.cr' {n : ℕ} {a : E} {P : E → Prop} (h : Means U n a P) :
    WeaklyNormalizing a ∧ (∀ t, P t → WeaklyNormalizing t) ∧ (∀ t, Stuck t → P t) :=
  h.cr (fun i _ t => U_wn i t) (fun _ _ _ h => U_stuck h)

theorem Means.expand' {n : ℕ} {a : E} {P : E → Prop} (h : Means U n a P) {t t' : E}
    (hr : Reduces t' t) (ht : P t) : P t' :=
  Means.expand (low := U) (fun _ _ _ _ hr h => U_expand hr h) h hr ht

/-! ### Each typing rule keeps terms in their types -/

/-- `t` is a member of the type `a`. -/
def Mem (a t : E) : Prop := ∃ n P, Means U n a P ∧ P t

/-- The members of a universe are the readable types. -/
theorem Mem.sort {s : ℕ} {t : E} (h : Mem (.sort s) t) : U s t := by
  obtain ⟨n, P, hm, hp⟩ := h
  exact (hm.sort_inv.2 t).mp hp

theorem mem_sort {s : ℕ} {t : E} (h : U s t) : Mem (.sort s) t :=
  ⟨s + 1, U s, .sort (Nat.lt_succ_self s) .refl (fun _ => Iff.rfl), h⟩

/-- The substitution gives every variable of the context a member of its type. -/
def Fills : List E → (ℕ → E) → Prop
  | [], _ => True
  | A :: Γ, σ => Fills Γ (fun n => σ (n + 1)) ∧ Mem (A.subst (fun n => σ (n + 1))) (σ 0)

theorem fills_scons {Γ : List E} {A m : E} {σ : ℕ → E} (hσ : Fills Γ σ)
    (hm : Mem (A.subst σ) m) : Fills (A :: Γ) (scons m σ) :=
  ⟨hσ, hm⟩

/-- **The fundamental lemma**: a typed term is a member of its type, whatever members of their
types its variables stand for. -/
theorem fundamental {Γ : List E} {M A : E} (h : HasType mlttPTS Γ M A) :
    ∀ σ : ℕ → E, Fills Γ σ → Mem (A.subst σ) (M.subst σ) := by
  induction h with
  | @ax s t hax =>
      intro σ _
      have e : t = s + 1 := hax
      subst e
      exact mem_sort (U_iff.mpr ⟨U s, .sort (Nat.lt_succ_self s) .refl (fun _ => Iff.rfl)⟩)
  | @var Γ A s _ _ =>
      intro σ hσ
      show Mem ((A.rename Nat.succ).subst σ) (σ 0)
      rw [Expr.subst_rename]
      exact hσ.2
  | @weaken Γ M B A s _ _ ihM _ =>
      intro σ hσ
      rw [Expr.subst_rename, Expr.subst_rename]
      exact ihM _ hσ.1
  | @product Γ A B s₁ s₂ s₃ _ _ hr ihA ihB =>
      intro σ hσ
      have e : s₃ = max s₁ s₂ := hr
      subst e
      obtain ⟨D, hD⟩ := U_iff.mp (ihA σ hσ).sort
      have hB : ∀ m, D m → ∃ Q, Means U s₂ ((B.subst (Expr.liftSub σ)).instantiate m) Q := by
        intro m hm
        have h2 := (ihB (scons m σ) (fills_scons hσ ⟨s₁, D, hD, hm⟩)).sort
        rw [instantiate_liftSub]
        exact U_iff.mp h2
      choose Bf hBf using hB
      exact mem_sort (U_iff.mpr ⟨_, .pi (B := Bf) .refl (hD.mono (le_max_left s₁ s₂))
        (fun m h => (hBf m h).mono (le_max_right s₁ s₂)) (fun _ => Iff.rfl)⟩)
  | @abstraction Γ A b B s _ _ ihb ihpi =>
      intro σ hσ
      obtain ⟨Q, hQ⟩ := U_iff.mp (ihpi σ hσ).sort
      obtain ⟨D, Bf, hD, hBf, hQiff⟩ := Means.pi_inv hQ
      refine ⟨s, Q, hQ, (hQiff _).mpr ⟨?_, ?_⟩⟩
      · have hv : D (.var 0) := hD.cr'.2.2 _ (stuck_var 0)
        obtain ⟨n', P', hm', hp'⟩ := ihb (scons (.var 0) σ) (fills_scons hσ ⟨s, D, hD, hv⟩)
        have h0 : WeaklyNormalizing (b.subst (scons (.var 0) σ)) := hm'.cr'.2.1 _ hp'
        rw [← instantiate_liftSub, instantiate_var_zero] at h0
        exact wn_lam hD.cr'.1 (wn_of_rename h0)
      · intro m hm
        obtain ⟨n', P', hm', hp'⟩ := ihb (scons m σ) (fills_scons hσ ⟨s, D, hD, hm⟩)
        have h1 := hBf m hm
        rw [instantiate_liftSub] at h1
        have h2 : Bf m hm (b.subst (scons m σ)) := (hm'.unique' h1 (.refl _) _).mp hp'
        refine h1.expand' ?_ h2
        rw [← instantiate_liftSub]
        exact .single (Beta.head _ _ _)
  | @application Γ f a A B _ _ ihf iha =>
      intro σ hσ
      obtain ⟨n, P, hm, hp⟩ := ihf σ hσ
      obtain ⟨D, Bf, hD, hBf, hPiff⟩ := Means.pi_inv hm
      obtain ⟨n', Q, hm', hq⟩ := iha σ hσ
      have hDa : D (a.subst σ) := (hm'.unique' hD (.refl _) _).mp hq
      refine ⟨n, Bf _ hDa, ?_, ((hPiff _).mp hp).2 _ hDa⟩
      rw [← Expr.instantiate_subst]
      exact hBf _ hDa
  | @conversion Γ M A B s _ _ hc ihM _ =>
      intro σ hσ
      obtain ⟨n, P, hm, hp⟩ := ihM σ hσ
      exact ⟨n, P, hm.conv (converts_subst hc σ), hp⟩

/-- Every variable of a valid context is a member of its type, seen from under `k` more
binders. -/
theorem fills_var {Γ : List E} (h : ValidContext mlttPTS Γ) :
    ∀ k : ℕ, Fills Γ (fun n => .var (n + k)) := by
  induction h with
  | nil =>
      intro k
      trivial
  | @cons Γ A s _ hA ih =>
      intro k
      have e : (fun n => (Expr.var (n + 1 + k) : E)) = fun n => .var (n + (k + 1)) := by
        funext n
        congr 1
        omega
      have hσ : Fills Γ (fun n => .var (n + 1 + k)) := by
        rw [e]
        exact ih (k + 1)
      obtain ⟨D, hD⟩ := U_iff.mp (fundamental hA _ hσ).sort
      exact ⟨hσ, s, D, hD, hD.cr'.2.2 _ (stuck_var _)⟩

/-! ### Normalization -/

/-- **A typed term and its type have normal forms.** -/
theorem hasType_wn {Γ : List E} {M A : E} (hΓ : ValidContext mlttPTS Γ)
    (h : HasType mlttPTS Γ M A) : WeaklyNormalizing M ∧ WeaklyNormalizing A := by
  have hf : Fills Γ (Expr.var : ℕ → E) := fills_var hΓ 0
  obtain ⟨n, P, hm, hp⟩ := fundamental h _ hf
  rw [Expr.subst_var] at hm hp
  exact ⟨hm.cr'.2.1 _ hp, hm.cr'.1⟩

/-- **Weak normalization of `mlttPTS`**: every legal term reduces to a normal form, redexes
inside domain annotations included. -/
theorem mlttPTS_weaklyNormalizing : SystemWeaklyNormalizing mlttPTS := by
  intro Γ hΓ M hM
  obtain ⟨A, h | h⟩ := hM
  · exact (hasType_wn hΓ h).1
  · exact (hasType_wn hΓ h).2

/-- **Strong normalization of `mlttPTS`**, by the absorbed
`PureTypeSystem.weak_implies_strong`. -/
theorem mlttPTS_stronglyNormalizing : SystemStronglyNormalizing mlttPTS :=
  weak_implies_strong _ mlttPTS_weaklyNormalizing

/-- **The statement that `Start/MLTTPTS.lean` left open.** -/
theorem annotationWN : AnnotationWN :=
  fun Γ M hΓ hM _ => mlttPTS_weaklyNormalizing Γ hΓ M hM

end PTSNormal

end MLTT
