module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Moving-Boundary Heat Domains and Boundary Derivative Monotonicity

Space-time domain definitions, inclusion and monotonicity API, compactness of the moving-boundary
slab, and one-dimensional boundary and interior `derivWithin` lemmas on `[0, a]` for parabolic
moving-boundary problems `0 < x < s(t)`, `0 < t ≤ T`.

## Main declarations

* Domains and membership API: `MovingBoundaryHeat.movingHeatOpen`,
  `MovingBoundaryHeat.movingHeatTopOpen`, `MovingBoundaryHeat.movingHeatSlab`,
  `MovingBoundaryHeat.movingHeatBoundary`, `MovingBoundaryHeat.movingHeatRightBottomBoundary`,
  together with `*_def` and `@[simp, grind =] mem_*_iff` characterizations.
* Inclusion, monotonicity, decomposition, and compactness:
  `MovingBoundaryHeat.movingHeatOpen_subset_movingHeatTopOpen`,
  `MovingBoundaryHeat.movingHeatTopOpen_subset_movingHeatSlab`,
  `MovingBoundaryHeat.movingHeatOpen_subset_movingHeatSlab`,
  `MovingBoundaryHeat.movingHeatBoundary_subset_movingHeatSlab`,
  `MovingBoundaryHeat.movingHeatRightBottomBoundary_subset_movingHeatBoundary`,
  `MovingBoundaryHeat.movingHeatSlab_mono`, `MovingBoundaryHeat.movingHeatOpen_mono`,
  `MovingBoundaryHeat.movingHeatSlab_mono_time`,
  `MovingBoundaryHeat.mem_movingHeatOpen_or_boundary_of_mem_movingHeatSlab`,
  `MovingBoundaryHeat.movingHeatOpen_disjoint_movingHeatBoundary`,
  `MovingBoundaryHeat.isCompact_movingHeatSlab`, and the concrete witnesses
  `MovingBoundaryHeat.isCompact_movingHeatSlab_id_witness` and
  `MovingBoundaryHeat.movingHeatDomains_id_witness`.
* One-dimensional right-endpoint and interior derivative lemmas on `Set.Icc 0 a`:
  `MovingBoundaryHeat.hasDerivWithinAt_zero_nonneg_of_le_on_Icc`,
  `MovingBoundaryHeat.hasDerivWithinAt_zero_nonpos_of_le_on_Icc`,
  `MovingBoundaryHeat.hasDerivWithinAt_zero_le_of_le_on_Icc`,
  `MovingBoundaryHeat.derivWithin_Icc_eq_deriv_of_mem_Ioo`,
  `MovingBoundaryHeat.derivWithin_derivWithin_Icc_eq_deriv_deriv`,
  `MovingBoundaryHeat.hasDerivAt_derivWithin_Icc_of_contDiffAt`,
  `MovingBoundaryHeat.hasDerivWithinAt_derivWithin_Icc_of_contDiffAt`.

## References

* Evangelos F. Magirou, Paraskevas Vassalos, Nikolaos Barakitis, *On a Boundary Updating Method
  for the Scalar Stefan Problem*, arXiv:2202.06418 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MovingBoundaryHeat

open scoped Topology

/-! ### 1. Moving-boundary space-time domains -/

section Domains

/-- The open space-time moving-boundary region
`{(x, t) | 0 < t < T ∧ 0 < x < s(t)}`. -/
def movingHeatOpen (s : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2}

/-- The top-closed open space-time moving-boundary region
`{(x, t) | 0 < t ≤ T ∧ 0 < x < s(t)}`. -/
def movingHeatTopOpen (s : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ p.2 ≤ T ∧ 0 < p.1 ∧ p.1 < s p.2}

/-- The closed space-time moving-boundary slab
`{(x, t) | t ∈ [0, T] ∧ 0 ≤ x ≤ s(t)}`. -/
def movingHeatSlab (s : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Set.Icc 0 T ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2}

/-- The full parabolic boundary of `movingHeatSlab s T`, consisting of points with
`t = 0`, `x = 0`, or `x = s(t)`. -/
def movingHeatBoundary (s : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ movingHeatSlab s T | p.2 = 0 ∨ p.1 = 0 ∨ p.1 = s p.2}

/-- The right-and-bottom parabolic boundary of `movingHeatSlab s T`, consisting of points with
`t = 0` or `x = s(t)`. -/
def movingHeatRightBottomBoundary (s : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ movingHeatSlab s T | p.2 = 0 ∨ p.1 = s p.2}

theorem movingHeatOpen_def (s : ℝ → ℝ) (T : ℝ) :
    movingHeatOpen s T = {p | 0 < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2} := rfl

theorem movingHeatTopOpen_def (s : ℝ → ℝ) (T : ℝ) :
    movingHeatTopOpen s T = {p | 0 < p.2 ∧ p.2 ≤ T ∧ 0 < p.1 ∧ p.1 < s p.2} := rfl

theorem movingHeatSlab_def (s : ℝ → ℝ) (T : ℝ) :
    movingHeatSlab s T = {p | p.2 ∈ Set.Icc 0 T ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2} := rfl

theorem movingHeatBoundary_def (s : ℝ → ℝ) (T : ℝ) :
    movingHeatBoundary s T =
      {p ∈ movingHeatSlab s T | p.2 = 0 ∨ p.1 = 0 ∨ p.1 = s p.2} := rfl

theorem movingHeatRightBottomBoundary_def (s : ℝ → ℝ) (T : ℝ) :
    movingHeatRightBottomBoundary s T =
      {p ∈ movingHeatSlab s T | p.2 = 0 ∨ p.1 = s p.2} := rfl

@[simp, grind =]
theorem mem_movingHeatOpen_iff {s : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ movingHeatOpen s T ↔ 0 < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2 := Iff.rfl

@[simp, grind =]
theorem mem_movingHeatTopOpen_iff {s : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ movingHeatTopOpen s T ↔ 0 < p.2 ∧ p.2 ≤ T ∧ 0 < p.1 ∧ p.1 < s p.2 := Iff.rfl

@[simp, grind =]
theorem mem_movingHeatSlab_iff {s : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ movingHeatSlab s T ↔ 0 ≤ p.2 ∧ p.2 ≤ T ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2 := by
  simp [movingHeatSlab_def, and_assoc]

@[simp, grind =]
theorem mem_movingHeatBoundary_iff {s : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ movingHeatBoundary s T ↔
      0 ≤ p.2 ∧ p.2 ≤ T ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2 ∧ (p.2 = 0 ∨ p.1 = 0 ∨ p.1 = s p.2) := by
  simp [movingHeatBoundary_def, and_assoc]

@[simp, grind =]
theorem mem_movingHeatRightBottomBoundary_iff {s : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ movingHeatRightBottomBoundary s T ↔
      0 ≤ p.2 ∧ p.2 ≤ T ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2 ∧ (p.2 = 0 ∨ p.1 = s p.2) := by
  simp [movingHeatRightBottomBoundary_def, and_assoc]

/-- The open moving-boundary domain is contained in the top-closed moving-boundary domain. -/
theorem movingHeatOpen_subset_movingHeatTopOpen (s : ℝ → ℝ) (T : ℝ) :
    movingHeatOpen s T ⊆ movingHeatTopOpen s T :=
  fun _ hp ↦ ⟨hp.1, hp.2.1.le, hp.2.2⟩

/-- The top-closed moving-boundary domain is contained in the closed moving-boundary slab. -/
theorem movingHeatTopOpen_subset_movingHeatSlab (s : ℝ → ℝ) (T : ℝ) :
    movingHeatTopOpen s T ⊆ movingHeatSlab s T :=
  fun _ hp ↦ ⟨⟨hp.1.le, hp.2.1⟩, hp.2.2.1.le, hp.2.2.2.le⟩

/-- The open moving-boundary domain is contained in the closed moving-boundary slab. -/
theorem movingHeatOpen_subset_movingHeatSlab (s : ℝ → ℝ) (T : ℝ) :
    movingHeatOpen s T ⊆ movingHeatSlab s T :=
  (movingHeatOpen_subset_movingHeatTopOpen s T).trans
    (movingHeatTopOpen_subset_movingHeatSlab s T)

/-- The parabolic boundary of `movingHeatSlab s T` is contained in `movingHeatSlab s T`. -/
theorem movingHeatBoundary_subset_movingHeatSlab (s : ℝ → ℝ) (T : ℝ) :
    movingHeatBoundary s T ⊆ movingHeatSlab s T :=
  fun _ hp ↦ hp.1

/-- The right-and-bottom parabolic boundary is contained in the full parabolic boundary. -/
theorem movingHeatRightBottomBoundary_subset_movingHeatBoundary (s : ℝ → ℝ) (T : ℝ) :
    movingHeatRightBottomBoundary s T ⊆ movingHeatBoundary s T :=
  fun _ ⟨hp, hor⟩ ↦ ⟨hp, hor.imp_right Or.inr⟩

/-- Monotonicity of `movingHeatSlab` with respect to the right boundary curve on `[0, T]`. -/
theorem movingHeatSlab_mono {s₁ s₂ : ℝ → ℝ} {T : ℝ} (hs : ∀ t ∈ Set.Icc 0 T, s₁ t ≤ s₂ t) :
    movingHeatSlab s₁ T ⊆ movingHeatSlab s₂ T := by
  intro p hp
  rw [mem_movingHeatSlab_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans (hs p.2 ⟨hp.1, hp.2.1⟩)⟩

/-- Monotonicity of `movingHeatOpen` with respect to the right boundary curve on `(0, T)`. -/
theorem movingHeatOpen_mono {s₁ s₂ : ℝ → ℝ} {T : ℝ} (hs : ∀ t ∈ Set.Ioo 0 T, s₁ t ≤ s₂ t) :
    movingHeatOpen s₁ T ⊆ movingHeatOpen s₂ T := by
  intro p hp
  rw [mem_movingHeatOpen_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans_le (hs p.2 ⟨hp.1, hp.2.1⟩)⟩

/-- Monotonicity of `movingHeatSlab` with respect to the terminal time `T`. -/
theorem movingHeatSlab_mono_time {s : ℝ → ℝ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    movingHeatSlab s T₁ ⊆ movingHeatSlab s T₂ := by
  intro p hp
  rw [mem_movingHeatSlab_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans hT, hp.2.2⟩

/-- Every point `(x, t)` in `movingHeatSlab s T` with `t < T` lies either in the interior
`movingHeatOpen s T` or on the parabolic boundary `movingHeatBoundary s T`. -/
theorem mem_movingHeatOpen_or_boundary_of_mem_movingHeatSlab {s : ℝ → ℝ} {T x t : ℝ}
    (hp : (x, t) ∈ movingHeatSlab s T) (ht : t < T) :
    (x, t) ∈ movingHeatOpen s T ∨ (x, t) ∈ movingHeatBoundary s T := by
  rw [mem_movingHeatSlab_iff] at hp
  rcases hp with ⟨ht0, htT, hx0, hxs⟩
  dsimp only at ht0 htT hx0 hxs
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · exact Or.inr (mem_movingHeatBoundary_iff.mpr ⟨le_rfl, htT, hx0, hxs, Or.inl rfl⟩)
  · rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · exact Or.inr (mem_movingHeatBoundary_iff.mpr
        ⟨ht_pos.le, htT, le_rfl, hxs, Or.inr (Or.inl rfl)⟩)
    · rcases eq_or_lt_of_le hxs with hxeq | hx_lt
      · exact Or.inr (mem_movingHeatBoundary_iff.mpr
          ⟨ht_pos.le, htT, hx_pos.le, hxs, Or.inr (Or.inr hxeq)⟩)
      · exact Or.inl (mem_movingHeatOpen_iff.mpr ⟨ht_pos, ht, hx_pos, hx_lt⟩)

/-- The open moving-boundary domain and its parabolic boundary are disjoint. -/
theorem movingHeatOpen_disjoint_movingHeatBoundary (s : ℝ → ℝ) (T : ℝ) :
    Disjoint (movingHeatOpen s T) (movingHeatBoundary s T) := by
  rw [Set.disjoint_left]
  intro p hp_open hp_bdry
  rw [mem_movingHeatOpen_iff] at hp_open
  rw [mem_movingHeatBoundary_iff] at hp_bdry
  rcases hp_bdry.2.2.2.2 with h0 | h0 | hs
  · exact hp_open.1.ne' h0
  · exact hp_open.2.2.1.ne' h0
  · exact hp_open.2.2.2.ne hs

/-- For a curve `s` continuous on `[0, T]`, the moving-boundary slab `movingHeatSlab s T` is
compact in `ℝ × ℝ`. -/
theorem isCompact_movingHeatSlab {s : ℝ → ℝ} {T : ℝ} (hs : ContinuousOn s (Set.Icc 0 T)) :
    IsCompact (movingHeatSlab s T) := by
  by_cases hT : 0 ≤ T
  · obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) hs
    let K : Set (ℝ × ℝ) := Set.Icc 0 (s t₀) ×ˢ Set.Icc 0 T
    have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_closed : IsClosed K := isClosed_Icc.prod isClosed_Icc
    have hclosed : IsClosed {p ∈ K | p.1 ≤ s p.2} :=
      hK_closed.isClosed_le continuous_fst.continuousOn
        (hs.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
    have heq : movingHeatSlab s T = {p ∈ K | p.1 ≤ s p.2} := by
      ext p
      simp only [mem_movingHeatSlab_iff, Set.mem_ofPred_eq, K, Set.mem_prod, Set.mem_Icc]
      exact ⟨fun ⟨ht0, htT, hx0, hxs⟩ ↦ ⟨⟨⟨hx0, hxs.trans (ht₀ ⟨ht0, htT⟩)⟩, ht0, htT⟩, hxs⟩,
        fun ⟨⟨⟨hx0, _⟩, ht0, htT⟩, hxs⟩ ↦ ⟨ht0, htT, hx0, hxs⟩⟩
    rw [heq]
    exact hK_compact.of_isClosed_subset hclosed fun _ hp ↦ hp.1
  · have hempty : movingHeatSlab s T = ∅ := by
      ext p
      simp only [mem_movingHeatSlab_iff, Set.mem_empty_iff_false, iff_false]
      intro ⟨ht0, htT, _⟩
      exact hT (ht0.trans htT)
    rw [hempty]
    exact isCompact_empty

end Domains

/-! ### 2. One-dimensional boundary and interior derivative lemmas on `[0, a]` -/

section BoundaryDeriv

/-- If `a > 0`, `f 0 ≤ f x` for all `x ∈ [0, a]`, and `f` has derivative `f'` within `[0, a]`
at `0`, then `0 ≤ f'`. -/
theorem hasDerivWithinAt_zero_nonneg_of_le_on_Icc {a : ℝ} {f : ℝ → ℝ} {f' : ℝ}
    (ha : 0 < a) (hmin : ∀ x ∈ Set.Icc 0 a, f 0 ≤ f x)
    (hf : HasDerivWithinAt f f' (Set.Icc 0 a) 0) : 0 ≤ f' := by
  have htend : Filter.Tendsto (slope f 0) (𝓝[>] 0) (𝓝 f') := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hf
    rwa [Set.Icc_sdiff_left, nhdsWithin_Ioc_eq_nhdsGT ha] at h
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioc_mem_nhdsGT ha] with x hx
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (hmin x ⟨hx.1.le, hx.2⟩)) hx.1.le

/-- If `a > 0`, `f x ≤ f 0` for all `x ∈ [0, a]`, and `f` has derivative `f'` within `[0, a]`
at `0`, then `f' ≤ 0`. -/
theorem hasDerivWithinAt_zero_nonpos_of_le_on_Icc {a : ℝ} {f : ℝ → ℝ} {f' : ℝ}
    (ha : 0 < a) (hmax : ∀ x ∈ Set.Icc 0 a, f x ≤ f 0)
    (hf : HasDerivWithinAt f f' (Set.Icc 0 a) 0) : f' ≤ 0 := by
  have hneg : 0 ≤ -f' :=
    hasDerivWithinAt_zero_nonneg_of_le_on_Icc ha
      (fun x hx ↦ show (-f) 0 ≤ (-f) x from neg_le_neg (hmax x hx)) hf.neg
  exact neg_nonneg.mp hneg

/-- Comparison of right-endpoint derivatives at `0`: if `a > 0`, `f₁ 0 = f₂ 0`, and
`f₁ ≤ f₂` on `[0, a]`, then `f₁' ≤ f₂'` for their derivatives within `[0, a]` at `0`. -/
theorem hasDerivWithinAt_zero_le_of_le_on_Icc {a : ℝ} {f₁ f₂ : ℝ → ℝ} {f₁' f₂' : ℝ}
    (ha : 0 < a) (h0 : f₁ 0 = f₂ 0) (hle : ∀ x ∈ Set.Icc 0 a, f₁ x ≤ f₂ x)
    (hf₁ : HasDerivWithinAt f₁ f₁' (Set.Icc 0 a) 0)
    (hf₂ : HasDerivWithinAt f₂ f₂' (Set.Icc 0 a) 0) : f₁' ≤ f₂' := by
  have hsub : 0 ≤ f₂' - f₁' :=
    hasDerivWithinAt_zero_nonneg_of_le_on_Icc ha
      (fun x hx ↦ by simpa [h0] using sub_nonneg.mpr (hle x hx)) (hf₂.sub hf₁)
  exact sub_nonneg.mp hsub

/-- At an interior point `x ∈ (0, a)`, the within-`[0, a]` derivative of `f` agrees with the
unrestricted derivative `deriv f x`. -/
theorem derivWithin_Icc_eq_deriv_of_mem_Ioo {a x : ℝ} {f : ℝ → ℝ} (hx : x ∈ Set.Ioo 0 a) :
    derivWithin f (Set.Icc 0 a) x = deriv f x :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

/-- At an interior point `x ∈ (0, a)`, the iterated within-`[0, a]` second derivative agrees with
the unrestricted second derivative `deriv (deriv f) x`. -/
theorem derivWithin_derivWithin_Icc_eq_deriv_deriv {a x : ℝ} {f : ℝ → ℝ}
    (hx : x ∈ Set.Ioo 0 a) :
    derivWithin (derivWithin f (Set.Icc 0 a)) (Set.Icc 0 a) x = deriv (deriv f) x := by
  have hev :
      Filter.EventuallyEq (𝓝[Set.Icc 0 a] x) (derivWithin f (Set.Icc 0 a)) (deriv f) :=
    nhdsWithin_le_nhds (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
      derivWithin_Icc_eq_deriv_of_mem_Ioo hy)
  rw [hev.derivWithin_eq (derivWithin_Icc_eq_deriv_of_mem_Ioo hx),
    derivWithin_Icc_eq_deriv_of_mem_Ioo hx]

/-- If `x ∈ (0, a)` and `f` is `C²` at `x`, then `derivWithin f (Set.Icc 0 a)` has derivative
`deriv (deriv f) x` at `x`. -/
theorem hasDerivAt_derivWithin_Icc_of_contDiffAt {a x : ℝ} {f : ℝ → ℝ}
    (hx : x ∈ Set.Ioo 0 a) (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (derivWithin f (Set.Icc 0 a)) (deriv (deriv f) x) x := by
  have hd : DifferentiableAt ℝ (deriv f) x :=
    (ContDiffAt.derivWithin hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : derivWithin f (Set.Icc 0 a) =ᶠ[𝓝 x] deriv f :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
      derivWithin_Icc_eq_deriv_of_mem_Ioo hy
  exact hd.hasDerivAt.congr_of_eventuallyEq hev

/-- If `x ∈ (0, a)` and `f` is `C²` at `x`, then `derivWithin f (Set.Icc 0 a)` has derivative
`deriv (deriv f) x` within `Set.Icc 0 a` at `x`. -/
theorem hasDerivWithinAt_derivWithin_Icc_of_contDiffAt {a x : ℝ} {f : ℝ → ℝ}
    (hx : x ∈ Set.Ioo 0 a) (hf : ContDiffAt ℝ 2 f x) :
    HasDerivWithinAt (derivWithin f (Set.Icc 0 a)) (deriv (deriv f) x) (Set.Icc 0 a) x :=
  (hasDerivAt_derivWithin_Icc_of_contDiffAt hx hf).hasDerivWithinAt

end BoundaryDeriv

/-! ### 3. Concrete non-vacuity check -/

section NonVacuity

/-- Concrete non-vacuity check for `isCompact_movingHeatSlab` on the linear moving boundary
`s = id` and terminal time `T = 1`. -/
theorem isCompact_movingHeatSlab_id_witness : IsCompact (movingHeatSlab id 1) :=
  isCompact_movingHeatSlab continuous_id.continuousOn

/-- Concrete non-emptiness and strict separation check for the moving-boundary domains on
`s = id` and `T = 1`. -/
theorem movingHeatDomains_id_witness :
    ((1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ movingHeatOpen id 1 ∧
      ((1 / 2 : ℝ), (1 : ℝ)) ∈ movingHeatTopOpen id 1 ∧
      ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ movingHeatRightBottomBoundary id 1 ∧
      ((0 : ℝ), (1 / 2 : ℝ)) ∈ movingHeatBoundary id 1 ∧
      ((0 : ℝ), (1 / 2 : ℝ)) ∉ movingHeatRightBottomBoundary id 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num

end NonVacuity

end MovingBoundaryHeat
