import Start.KrivineSpaceConfig

/-!
# The collected Krivine machine: a stack invariant and the run-level space bound

`Start/KrivineSpaceGc.lean` collects the heap of the Krivine implementation at every transition
(`Krivine.Impl.gcState`), and `Start/KrivineSpaceConfig.lean` bounds the binary encoding of a
collected state in terms of its stack and live data.  This module adds the invariant that makes
the stack term of that bound redundant along a run:

* `Krivine.Impl.StackND s` — the stack stores pairwise distinct addresses (true initially and
  preserved by `hstep` and by collection `gcState`, because every stack pointer is live and
  `rankIn` is injective on live addresses);
* `Krivine.Impl.stack_length_le_space` — for a valid state with distinct stack entries the stack
  has no more entries than live cells;
* `Krivine.Impl.stack_length_le_gpeak` — hence along a collected run the stack of every state is
  at most the peak live data `gpeak`;
* `Krivine.Impl.spaceConfig_space_le_gpeak_nd` and `.spaceConfig_space_le_gpeak_init` — every
  state of a collected run is written in at most `(4 + 4 · peak) · (width + 1)` bits, with no
  separate hypothesis on the stack length.
-/

namespace Krivine
namespace Impl

def StackND (s : HState) : Prop := s.stack.Nodup

theorem stackND_initState (t : Lambda) : StackND (initState t) := by simp [StackND, initState]

theorem hstep_stackND {tab : Tab} {s : HState} (hv : Valid tab s) (hs : StackND s)
    {l : Label} {s' : HState} (h : hstep tab s = some (l, s')) : StackND s' := by
  obtain ⟨nd, hnd⟩ : ∃ nd, tab[s.code]? = some nd := ⟨_, List.getElem?_eq_getElem hv.code_lt⟩
  cases nd with
  | var n =>
      cases hw : envNth s.heap s.env n with
      | none => rw [hstep_var_none_eq hnd hw] at h; exact absurd h (by simp)
      | some q =>
          cases hcell : s.heap[q]? with
          | none => rw [hstep_var_cell_none_eq hnd hw hcell] at h; exact absurd h (by simp)
          | some cl =>
              cases cl with
              | cons a t => rw [hstep_var_cell_cons_eq hnd hw hcell] at h; exact absurd h (by simp)
              | clos c e =>
                  rw [hstep_var_eq hnd hw hcell] at h
                  simp only [Option.some_inj, Prod.mk.injEq] at h
                  obtain ⟨-, rfl⟩ := h
                  exact hs
  | app f a =>
      rw [hstep_app_eq hnd] at h
      simp only [Option.some_inj, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, by simpa [StackND] using hs⟩
      have hlt := hv.stack_lt s.heap.length hmem
      omega
  | lam b =>
      cases hst : s.stack with
      | nil => rw [hstep_lam_nil_eq hnd hst] at h; exact absurd h (by simp)
      | cons p π =>
          rw [hstep_lam_cons_eq hnd hst] at h
          simp only [Option.some_inj, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          have hnd : List.Nodup π := by
            rw [StackND] at hs
            rw [hst] at hs
            exact (List.nodup_cons.mp hs).2
          exact hnd

theorem gcState_stackND {tab : Tab} {s : HState} (hv : Valid tab s) (hs : StackND s) :
    StackND (gcState s) := by
  simp only [StackND, gcState_stack]
  have hlive : ∀ x ∈ s.stack, IsLive s x := by
    intro x hx
    have hlt : x < s.heap.length := hv.stack_lt x hx
    have hc : s.heap[x]? = some ((s.heap)[x]'hlt) := List.getElem?_eq_getElem hlt
    exact isLive_root (mem_roots_stack hx) hc
  rw [List.nodup_map_iff_inj_on hs]
  intro a ha b hb h
  have haL := hlive a ha
  have hbL := hlive b hb
  rcases lt_trichotomy a b with hab | hab | hab
  · have := rankIn_lt_rankIn haL hab
    omega
  · exact hab
  · have := rankIn_lt_rankIn hbL hab
    omega


theorem gstep_stackND {tab : Tab} {s : HState} (hv : Valid tab s) (hs : StackND s)
    {l : Label} {s' : HState} (h : gstep tab s = some (l, s')) : StackND s' := by
  obtain ⟨u, hu, rfl⟩ := gstep_cases h
  exact gcState_stackND (hv.hstep hu) (hstep_stackND hv hs hu)

theorem grun_stackND {tab : Tab} : ∀ (n : ℕ) {s u : HState}, Valid tab s → StackND s →
    grun tab n s = some u → StackND u := by
  intro n
  induction n with
  | zero =>
      intro s u _ hs h
      simp only [grun, Option.some_inj] at h
      exact h ▸ hs
  | succ n ih =>
      intro s u hv hs h
      cases hcase : gstep tab s with
      | none => rw [grun, hcase] at h; exact absurd h (by simp)
      | some ls =>
          obtain ⟨l, s'⟩ := ls
          rw [grun, hcase] at h
          exact ih (gstep_valid hv hcase) (gstep_stackND hv hs hcase) h


/-- A valid state with distinct stack entries has no more stack entries than live cells. -/
theorem stack_length_le_space {tab : Tab} {s : HState} (hv : Valid tab s) (hs : StackND s) :
    s.stack.length ≤ space s := by
  have hmem : ∀ p ∈ s.stack, p ∈ liveList s := by
    intro p hp
    have hlt : p < s.heap.length := hv.stack_lt p hp
    have hlive : IsLive s p :=
      isLive_root (mem_roots_stack hp) (List.getElem?_eq_getElem hlt)
    exact (List.mem_filter.2 ⟨List.mem_range.2 hlt, hlive⟩)
  have hsubl : s.stack.Subperm (liveList s) := hs.subperm hmem
  exact hsubl.length_le

/-- **Stack size bounded by the peak**: along a collected run from a valid state with distinct
stack entries, every state's stack has at most as many entries as the peak of the run. -/
theorem stack_length_le_gpeak {tab : Tab} : ∀ (n : ℕ) {s s₁ : HState},
    Valid tab s → StackND s → grun tab n s = some s₁ → s₁.stack.length ≤ gpeak tab n s := by
  intro n
  induction n with
  | zero =>
      intro s s₁ hv hs h
      simp only [grun, Option.some_inj] at h
      subst h
      have h1 : s.stack.length ≤ s.heap.length := by
        have := stack_length_le_space hv hs
        have hsubl : s.stack.Subperm (List.range s.heap.length) := by
          refine hs.subperm ?_
          intro x hx
          exact List.mem_range.2 (hv.stack_lt x hx)
        simpa using hsubl.length_le
      simpa [gpeak] using h1
  | succ n ih =>
      intro s s₁ hv hs h
      cases hcase : gstep tab s with
      | none => rw [grun, hcase] at h; exact absurd h (by simp)
      | some ls =>
          obtain ⟨l, s'⟩ := ls
          rw [grun, hcase] at h
          have hv' := gstep_valid hv hcase
          have hs' := gstep_stackND hv hs hcase
          have := ih hv' hs' h
          simp only [gpeak, hcase]
          omega

/-- **The space a collected run occupies in bits, from `Sized`/`StackND` invariants alone**:
along a collected run from a valid state with distinct stack entries, every state is written on at
most `(4 + 3·peak) · (width + 1)` bits, where `peak = gpeak tab n s`. -/
theorem spaceConfig_space_le_gpeak_nd {tab : Tab} {n : ℕ} {s s₁ : HState}
    (hv : Valid tab s) (hc : Collected s) (hs : StackND s) (hrun : grun tab n s = some s₁) :
    (spaceConfig (widthOf tab s₁) s₁).space
      ≤ (4 + 4 * gpeak tab n s) * (widthOf tab s₁ + 1) := by
  have hstk : s₁.stack.length ≤ gpeak tab n s := stack_length_le_gpeak n hv hs hrun
  have h1 := spaceConfig_space_le_gpeak hv hc hrun
  have h2 : 4 + s₁.stack.length + 3 * gpeak tab n s ≤ 4 + 4 * gpeak tab n s := by omega
  exact le_trans h1 (Nat.mul_le_mul_right _ h2)

/-- The space bound for a collected run from `initState`, in terms of the peak. -/
theorem spaceConfig_space_le_gpeak_init {t : Lambda} {n : ℕ} {s₁ : HState}
    (hrun : grun (tabOf t) n (initState t) = some s₁) :
    (spaceConfig (widthOf (tabOf t) s₁) s₁).space
      ≤ (4 + 4 * gpeak (tabOf t) n (initState t)) * (widthOf (tabOf t) s₁ + 1) :=
  spaceConfig_space_le_gpeak_nd (valid_initState t) (collected_initState t) (stackND_initState t)
    hrun

end Impl
end Krivine
