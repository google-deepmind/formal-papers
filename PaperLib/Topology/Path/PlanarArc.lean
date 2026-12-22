module

public import PaperLib.Analysis.Complex.Mergelyan

import PaperLib.Topology.Path.Arc
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Normed.Module.Connected

/-!
# Planar Jordan Arcs and Disjoint-Arc Mergelyan Approximation

A subset $K \subseteq \mathbb{C}$ is a *planar Jordan arc* (`Complex.IsJordanArc K`) when it is
traced by an injective continuous path $\gamma \colon [0, 1] \to \mathbb{C}$. Compactness of the
unit interval and Hausdorffness of $\mathbb{C}$ identify planar Jordan arcs with topological
embeddings of $[0, 1]$ and with injective continuous images of arbitrary nondegenerate compact
real intervals $[a, b]$ ($a < b$).

Because $\mathbb{C}$ is two-dimensional over $\mathbb{R}$, punctured open balls in $\mathbb{C}$
are connected (`TauCeti.isConnected_ball_sdiff_singleton`), whereas removing any interior point of a
Jordan arc separates the arc (`PaperLib.Topology.Path.Arc`). Consequently every planar Jordan arc
has empty interior, and by Borsuk--Janiszewski plane separation
(`Path.isConnected_compl_range_of_injective`, `TauCeti.janiszewski`) neither a single Jordan arc nor
any finite union of pairwise disjoint Jordan arcs separates $\mathbb{C}$. Combining empty interior
with trivial filled hull turns Mergelyan's theorem (`Complex.mergelyan_polynomial_approx`) into
unconditional uniform polynomial approximation for every continuous function on a finite union of
pairwise disjoint planar Jordan arcs.

1. **Definition and parametric equivalences**: `Complex.IsJordanArc`, `Complex.isJordanArc_def`,
   `Complex.isJordanArc_iff`, equivalence with `Nonempty (unitInterval ≃ₜ K)`, and equivalence with
   continuous injective images of compact intervals `[a, b]` (`a < b`).
2. **Point-set topology, empty interior, and planar non-separation**: compactness, closedness,
   boundedness, nonemptiness, path-connectedness, connectedness, permanence under continuous
   injections, empty interior (`Complex.IsJordanArc.interior_eq_empty`), connected complement
   (`Complex.IsJordanArc.isConnected_compl`), and trivial filled hull
   (`Complex.IsJordanArc.filledHull_eq_self`).
3. **Finite disjoint unions and Mergelyan approximation**: `Finset` and `[Finite ι]` versions of
   connected complement, empty interior, trivial filled hull, and uniform polynomial approximation
   (`Complex.mergelyan_polynomial_approx_of_pairwise_disjoint_isJordanArc`).
4. **Nontrivial witnesses and sharpness**: the real unit segment `[0, 1]` is a Jordan arc; the unit
   circle `Metric.sphere 0 1` is not; two parallel horizontal segments provide a positive joint
   disjoint-arc witness; and the upper and lower semicircles on `Metric.sphere 0 1` are Jordan arcs
   whose non-disjoint union separates $\mathbb{C}$, fails `filledHull K = K`, and obstructs
   uniform polynomial approximation of $z \mapsto z^{-1}$.

## Main declarations

- `Complex.IsJordanArc`, `Complex.isJordanArc_def`, `Complex.isJordanArc_iff`,
  `Complex.IsJordanArc.exists_injective_path`, `Complex.IsJordanArc.exists_homeomorph_unitInterval`,
  `Complex.isJordanArc_iff_nonempty_homeomorph_unitInterval`,
  `Complex.isJordanArc_of_continuousOn_injOn_Icc`,
  `Complex.isJordanArc_iff_exists_continuousOn_injOn_Icc`.
- `Complex.IsJordanArc.isCompact`, `Complex.IsJordanArc.isClosed`,
  `Complex.IsJordanArc.isBounded`, `Complex.IsJordanArc.nonempty`, `Complex.IsJordanArc.ne_empty`,
  `Complex.not_isJordanArc_empty`, `Complex.IsJordanArc.isPathConnected`,
  `Complex.IsJordanArc.isConnected`, `Complex.IsJordanArc.image`, `Complex.IsJordanArc.of_image`,
  `Complex.isJordanArc_image_homeomorph_iff`, `Complex.IsJordanArc.interior_eq_empty`,
  `Complex.IsJordanArc.isNowhereDense`, `Complex.IsJordanArc.isConnected_compl`,
  `Complex.IsJordanArc.filledHull_eq_self`.
- `Complex.isConnected_compl_biUnion_of_pairwise_disjoint`,
  `Complex.isConnected_compl_iUnion_of_pairwise_disjoint`,
  `Complex.interior_biUnion_eq_empty_of_isJordanArc`,
  `Complex.interior_iUnion_eq_empty_of_isJordanArc`,
  `Complex.filledHull_biUnion_eq_self_of_pairwise_disjoint`,
  `Complex.filledHull_iUnion_eq_self_of_pairwise_disjoint`,
  `Complex.IsJordanArc.mergelyan_polynomial_approx`,
  `Complex.mergelyan_polynomial_approx_of_pairwise_disjoint_isJordanArc`,
  `Complex.mergelyan_polynomial_approx_of_pairwise_disjoint_isJordanArc_iUnion`.
- `Complex.isJordanArc_ofReal_Icc`, `Complex.not_isJordanArc_unitCircle`,
  `Complex.upperSemicircle`, `Complex.lowerSemicircle`, `Complex.upperSemicircle_def`,
  `Complex.lowerSemicircle_def`, `Complex.isJordanArc_upperSemicircle`,
  `Complex.isJordanArc_lowerSemicircle`, `Complex.upperSemicircle_union_lowerSemicircle`,
  `Complex.not_isConnected_compl_upperSemicircle_union_lowerSemicircle`,
  `Complex.exists_pair_isJordanArc_not_isConnected_compl`,
  `Complex.isJordanArc_parallel_segments_witness`.

## References

* Michael Schönlein, *Feedback equivalence and uniform ensemble reachability*, arXiv:2106.00658
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Complex Filter Function Metric Polynomial Set Topology
open scoped unitInterval

namespace Complex

/-! ### 1. Planar Jordan Arcs and Parametric Characterizations -/

/-- A subset `K ⊆ ℂ` is a **planar Jordan arc** if it is the range of an injective continuous
path `γ : Path p q` for some endpoints `p, q : ℂ`. -/
def IsJordanArc (K : Set ℂ) : Prop :=
  ∃ (p q : ℂ) (γ : Path p q), Function.Injective γ ∧ Set.range γ = K

/-- Unfolding equivalence for `Complex.IsJordanArc`. -/
theorem isJordanArc_def (K : Set ℂ) :
    IsJordanArc K ↔
      ∃ (p q : ℂ) (γ : Path p q), Function.Injective γ ∧ Set.range γ = K :=
  Iff.rfl

/-- Characterization of `Complex.IsJordanArc`. -/
theorem isJordanArc_iff {K : Set ℂ} :
    IsJordanArc K ↔
      ∃ (p q : ℂ) (γ : Path p q), Function.Injective γ ∧ Set.range γ = K :=
  Iff.rfl

/-- Every planar Jordan arc `K` admits an injective path parametrization tracing `K`. -/
theorem IsJordanArc.exists_injective_path {K : Set ℂ} (hK : IsJordanArc K) :
    ∃ (p q : ℂ) (γ : Path p q), Function.Injective γ ∧ Set.range γ = K :=
  hK

/-- Every planar Jordan arc `K` is homeomorphic to the unit interval `I = [0, 1]`. -/
theorem IsJordanArc.exists_homeomorph_unitInterval {K : Set ℂ} (hK : IsJordanArc K) :
    Nonempty (I ≃ₜ K) := by
  obtain ⟨_, _, γ, hγ, rfl⟩ := hK
  exact ⟨γ.rangeHomeomorph hγ⟩

/-- A subset `K ⊆ ℂ` is a planar Jordan arc if and only if `K` is homeomorphic to the unit
interval `I`. -/
theorem isJordanArc_iff_nonempty_homeomorph_unitInterval {K : Set ℂ} :
    IsJordanArc K ↔ Nonempty (I ≃ₜ K) := by
  refine ⟨IsJordanArc.exists_homeomorph_unitInterval, ?_⟩
  rintro ⟨e⟩
  refine ⟨(e 0 : ℂ), (e 1 : ℂ),
    { toFun := fun t ↦ (e t : ℂ)
      continuous_toFun := continuous_subtypeVal.comp e.continuous
      source' := rfl
      target' := rfl },
    Subtype.val_injective.comp e.injective, ?_⟩
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact (e t).property
  · intro hz
    refine ⟨e.symm ⟨z, hz⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)

/-- The image of a nondegenerate compact real interval `[a, b]` (`a < b`) under a map
`f : ℝ → ℂ` that is continuous and injective on `[a, b]` is a planar Jordan arc. -/
theorem isJordanArc_of_continuousOn_injOn_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hfc : ContinuousOn f (Icc a b)) (hfinj : InjOn f (Icc a b)) :
    IsJordanArc (f '' Icc a b) := by
  let φ : I → ℝ := fun t ↦ (1 - (t : ℝ)) * a + (t : ℝ) * b
  have hφ_mem : ∀ t : I, φ t ∈ Icc a b := fun t ↦ by
    refine ⟨?_, ?_⟩ <;> nlinarith [t.property.1, t.property.2, hab]
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_inj : Injective φ := fun s t hst ↦ by
    have hmul : ((s : ℝ) - (t : ℝ)) * (b - a) = 0 := by dsimp [φ] at hst; linarith
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hba))
  refine ⟨f a, f b,
    { toFun := fun t ↦ f (φ t)
      continuous_toFun := hfc.comp_continuous hφ_cont hφ_mem
      source' := by simp [φ]
      target' := by simp [φ] },
    fun s t hst ↦ hφ_inj (hfinj (hφ_mem s) (hφ_mem t) hst), ?_⟩
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨φ t, hφ_mem t, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hba : 0 < b - a := sub_pos.mpr hab
    let r : ℝ := (x - a) / (b - a)
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hx.1) hba.le
    have hr1 : r ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hx.2 a)
    refine ⟨⟨r, hr0, hr1⟩, congrArg f ?_⟩
    dsimp [φ, r]
    have hne : b - a ≠ 0 := hba.ne'
    field_simp
    ring

/-- A subset `K ⊆ ℂ` is a planar Jordan arc if and only if it is the image of some nondegenerate
compact interval `[a, b]` (`a < b`) under a map `f : ℝ → ℂ` that is continuous and injective on
`[a, b]`. -/
theorem isJordanArc_iff_exists_continuousOn_injOn_Icc {K : Set ℂ} :
    IsJordanArc K ↔
      ∃ (a b : ℝ) (_ : a < b) (f : ℝ → ℂ),
        ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f '' Icc a b = K := by
  constructor
  · rintro ⟨p, q, γ, hγ, rfl⟩
    refine ⟨0, 1, zero_lt_one, γ.extend, γ.continuous_extend.continuousOn, ?_, ?_⟩
    · intro s hs t ht hst
      have hs' : γ.extend ((⟨s, hs⟩ : I) : ℝ) = γ ⟨s, hs⟩ := γ.extend_extends' ⟨s, hs⟩
      have ht' : γ.extend ((⟨t, ht⟩ : I) : ℝ) = γ ⟨t, ht⟩ := γ.extend_extends' ⟨t, ht⟩
      exact congrArg Subtype.val (hγ (hs'.symm.trans (hst.trans ht')))
    · exact γ.image_extend_of_subset subset_rfl
  · rintro ⟨a, b, hab, f, hfc, hfinj, rfl⟩
    exact isJordanArc_of_continuousOn_injOn_Icc hab hfc hfinj

/-! ### 2. Point-Set Topology, Empty Interior, and Planar Non-Separation -/

/-- Every planar Jordan arc is compact. -/
theorem IsJordanArc.isCompact {K : Set ℂ} (hK : IsJordanArc K) : IsCompact K := by
  obtain ⟨_, _, γ, _, rfl⟩ := hK
  exact isCompact_range γ.continuous

/-- Every planar Jordan arc is closed in `ℂ`. -/
theorem IsJordanArc.isClosed {K : Set ℂ} (hK : IsJordanArc K) : IsClosed K :=
  hK.isCompact.isClosed

/-- Every planar Jordan arc is bounded in `ℂ`. -/
theorem IsJordanArc.isBounded {K : Set ℂ} (hK : IsJordanArc K) : IsBounded K :=
  hK.isCompact.isBounded

/-- Every planar Jordan arc is nonempty. -/
theorem IsJordanArc.nonempty {K : Set ℂ} (hK : IsJordanArc K) : K.Nonempty := by
  obtain ⟨p, _, γ, _, rfl⟩ := hK
  exact ⟨p, γ.source_mem_range⟩

/-- Every planar Jordan arc is different from `∅`. -/
theorem IsJordanArc.ne_empty {K : Set ℂ} (hK : IsJordanArc K) : K ≠ ∅ :=
  hK.nonempty.ne_empty

/-- The empty set is not a planar Jordan arc. -/
@[simp]
theorem not_isJordanArc_empty : ¬ IsJordanArc (∅ : Set ℂ) :=
  fun h ↦ h.ne_empty rfl

/-- Every planar Jordan arc is path-connected. -/
theorem IsJordanArc.isPathConnected {K : Set ℂ} (hK : IsJordanArc K) : IsPathConnected K := by
  obtain ⟨_, _, γ, _, rfl⟩ := hK
  rw [← γ.image_extend_of_subset subset_rfl]
  exact ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.mpr zero_le_one⟩).image'
    γ.continuous_extend.continuousOn

/-- Every planar Jordan arc is connected. -/
theorem IsJordanArc.isConnected {K : Set ℂ} (hK : IsJordanArc K) : IsConnected K :=
  hK.isPathConnected.isConnected

/-- The image of a planar Jordan arc under a map `f : ℂ → ℂ` continuous and injective on `K` is
a planar Jordan arc. -/
theorem IsJordanArc.image {K : Set ℂ} (hK : IsJordanArc K) {f : ℂ → ℂ}
    (hf : ContinuousOn f K) (hfinj : InjOn f K) : IsJordanArc (f '' K) := by
  obtain ⟨p, q, γ, hγ, rfl⟩ := hK
  exact ⟨f p, f q, γ.map' hf, Path.injective_map'_of_injOn hγ hf hfinj,
    by rw [Path.map'_coe, Set.range_comp]⟩

/-- A compact planar set carried onto a Jordan arc by a map continuous and injective on the set
is itself a Jordan arc. -/
theorem IsJordanArc.of_image {K : Set ℂ} (hKc : IsCompact K) {f : ℂ → ℂ}
    (hf : ContinuousOn f K) (hfinj : InjOn f K) (hKf : IsJordanArc (f '' K)) :
    IsJordanArc K := by
  have hcomp : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let eK : K ≃ₜ f '' K :=
    Continuous.homeoOfEquivCompactToT2 (f := hfinj.bijOn_image.equiv f)
      (hf.mapsToRestrict hfinj.bijOn_image.mapsTo)
  obtain ⟨eI⟩ := hKf.exists_homeomorph_unitInterval
  exact isJordanArc_iff_nonempty_homeomorph_unitInterval.mpr ⟨eI.trans eK.symm⟩

/-- Being a planar Jordan arc is invariant under ambient homeomorphisms of `ℂ`. -/
@[simp]
theorem isJordanArc_image_homeomorph_iff (e : ℂ ≃ₜ ℂ) {K : Set ℂ} :
    IsJordanArc (e '' K) ↔ IsJordanArc K :=
  ⟨fun h ↦ e.symm_image_image K ▸ h.image e.symm.continuous.continuousOn e.symm.injective.injOn,
    fun h ↦ h.image e.continuous.continuousOn e.injective.injOn⟩

/-- Every planar Jordan arc has empty interior in `ℂ`. -/
theorem IsJordanArc.interior_eq_empty {K : Set ℂ} (hK : IsJordanArc K) : interior K = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z₀ hz₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀)
  obtain ⟨_, _, γ, hγ, rfl⟩ := hK
  obtain ⟨s, rfl⟩ := mem_range.mp (hr_sub (mem_ball_self hr_pos))
  have hs_cl : s ∈ closure (Ioo (0 : I) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact s.property
  obtain ⟨t, ht_ball, ht_Ioo⟩ := mem_closure_iff.mp hs_cl (γ ⁻¹' ball (γ s) r)
    (isOpen_ball.preimage γ.continuous) (mem_ball_self hr_pos)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds ht_ball)
  have hδ_range : ball (γ t) δ ⊆ range γ := hδ_sub.trans hr_sub
  have hB_sub : ball (γ t) δ \ {γ t} ⊆ range γ \ {γ t} := sdiff_subset_sdiff_left hδ_range
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hB_conn : IsConnected (ball (γ t) δ \ {γ t}) :=
    TauCeti.isConnected_ball_sdiff_singleton hrank (γ t) hδ_pos
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.preimage γ.continuous).mem_nhds (mem_ball_self hδ_pos))
  let ε : ℝ := min (min (t : ℝ) (1 - (t : ℝ))) (η / 2)
  have hε_pos : 0 < ε := lt_min (lt_min ht_Ioo.1 (sub_pos.mpr ht_Ioo.2)) (half_pos hη_pos)
  have hε_le_t : ε ≤ (t : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_one_sub : ε ≤ 1 - (t : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
  have hε_lt_eta : ε < η := (min_le_right _ _).trans_lt (half_lt_self hη_pos)
  let u₁ : I := ⟨(t : ℝ) - ε, sub_nonneg.mpr hε_le_t, by linarith [t.property.2]⟩
  let u₂ : I := ⟨(t : ℝ) + ε, by linarith [t.property.1], by linarith⟩
  have hu₁_lt : u₁ < t := show (t : ℝ) - ε < (t : ℝ) by linarith
  have hu₂_gt : t < u₂ := show (t : ℝ) < (t : ℝ) + ε by linarith
  have hu₁_ball : u₁ ∈ ball t η := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simpa [u₁, abs_of_pos hε_pos] using hε_lt_eta
  have hu₂_ball : u₂ ∈ ball t η := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simpa [u₂, abs_of_pos hε_pos] using hε_lt_eta
  have hγu₁_B : γ u₁ ∈ ball (γ t) δ \ {γ t} :=
    ⟨hη_sub hu₁_ball, fun h ↦ hu₁_lt.ne (hγ h)⟩
  have hγu₂_B : γ u₂ ∈ ball (γ t) δ \ {γ t} :=
    ⟨hη_sub hu₂_ball, fun h ↦ hu₂_gt.ne' (hγ h)⟩
  obtain ⟨V₁, hV₁_open, hV₁_eq⟩ :=
    isOpen_induced_iff.mp (Path.isOpen_preimage_image_Iio_range_sdiff hγ t)
  obtain ⟨V₂, hV₂_open, hV₂_eq⟩ :=
    isOpen_induced_iff.mp (Path.isOpen_preimage_image_Ioi_range_sdiff hγ t)
  have hV₁_iff : ∀ z : ℂ, z ∈ range γ \ {γ t} → (z ∈ V₁ ↔ z ∈ γ '' Iio t) := fun z hz ↦
    Set.ext_iff.mp hV₁_eq ⟨z, hz⟩
  have hV₂_iff : ∀ z : ℂ, z ∈ range γ \ {γ t} → (z ∈ V₂ ↔ z ∈ γ '' Ioi t) := fun z hz ↦
    Set.ext_iff.mp hV₂_eq ⟨z, hz⟩
  have hcov : ball (γ t) δ \ {γ t} ⊆ V₁ ∪ V₂ := fun z hz ↦ by
    have hz' : z ∈ range γ \ {γ t} := hB_sub hz
    rcases (Path.range_sdiff_singleton_eq_union hγ t ▸ hz' :
      z ∈ γ '' Iio t ∪ γ '' Ioi t) with h1 | h2
    · exact Or.inl ((hV₁_iff z hz').mpr h1)
    · exact Or.inr ((hV₂_iff z hz').mpr h2)
  have hne1 : (ball (γ t) δ \ {γ t} ∩ V₁).Nonempty :=
    ⟨γ u₁, hγu₁_B, (hV₁_iff (γ u₁) (hB_sub hγu₁_B)).mpr ⟨u₁, hu₁_lt, rfl⟩⟩
  have hne2 : (ball (γ t) δ \ {γ t} ∩ V₂).Nonempty :=
    ⟨γ u₂, hγu₂_B, (hV₂_iff (γ u₂) (hB_sub hγu₂_B)).mpr ⟨u₂, hu₂_gt, rfl⟩⟩
  obtain ⟨w, hwB, hwV₁, hwV₂⟩ := hB_conn.isPreconnected V₁ V₂ hV₁_open hV₂_open hcov hne1 hne2
  have hw_sub : w ∈ range γ \ {γ t} := hB_sub hwB
  exact disjoint_left.mp (Path.disjoint_image_Iio_image_Ioi hγ t)
    ((hV₁_iff w hw_sub).mp hwV₁) ((hV₂_iff w hw_sub).mp hwV₂)

/-- Every planar Jordan arc is nowhere dense in `ℂ`. -/
theorem IsJordanArc.isNowhereDense {K : Set ℂ} (hK : IsJordanArc K) : IsNowhereDense K :=
  hK.isClosed.isNowhereDense_iff.mpr hK.interior_eq_empty

/-- A planar Jordan arc does not separate `ℂ`: its complement `Kᶜ` is connected. -/
theorem IsJordanArc.isConnected_compl {K : Set ℂ} (hK : IsJordanArc K) : IsConnected Kᶜ := by
  obtain ⟨_, _, γ, hγ, rfl⟩ := hK
  exact γ.isConnected_compl_range_of_injective hγ

/-- The filled hull of a planar Jordan arc `K` is `K` itself. -/
theorem IsJordanArc.filledHull_eq_self {K : Set ℂ} (hK : IsJordanArc K) :
    TauCeti.filledHull K = K :=
  TauCeti.filledHull_eq_self hK.isConnected_compl.isPreconnected fun hb ↦
    NormedSpace.unbounded_univ ℝ ℂ (union_compl_self K ▸ hK.isBounded.union hb)

/-! ### 3. Finite Disjoint Unions and Mergelyan Approximation -/

/-- A finite union of pairwise disjoint planar Jordan arcs has connected complement in `ℂ`. -/
theorem isConnected_compl_biUnion_of_pairwise_disjoint {ι : Type*} {S : Finset ι}
    {A : ι → Set ℂ} (hA : ∀ i ∈ S, IsJordanArc (A i))
    (hdisj : (S : Set ι).Pairwise (Function.onFun Disjoint A)) :
    IsConnected (⋃ i ∈ S, A i)ᶜ := by
  classical
  induction S using Finset.induction with
  | empty =>
    simpa only [Finset.notMem_empty, iUnion_false, iUnion_empty, compl_empty] using
      (isConnected_univ : IsConnected (univ : Set ℂ))
  | @insert j S hjS ih =>
    have hAS : ∀ i ∈ S, IsJordanArc (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hdisjS : (S : Set ι).Pairwise (Function.onFun Disjoint A) :=
      hdisj.mono fun i hi ↦ Finset.mem_insert_of_mem hi
    have hVc : IsConnected (⋃ i ∈ S, A i)ᶜ := ih hAS hdisjS
    have hAj : IsJordanArc (A j) := hA j (Finset.mem_insert_self j S)
    have hUc : IsConnected (A j)ᶜ := hAj.isConnected_compl
    have hV_cpt : IsCompact (⋃ i ∈ S, A i) :=
      S.isCompact_biUnion fun i hi ↦ (hAS i hi).isCompact
    have hUV_eq : (⋃ i ∈ insert j S, A i) = A j ∪ ⋃ i ∈ S, A i := by
      ext z
      simp [Finset.mem_insert]
    have hUV_cpt : IsCompact (A j ∪ ⋃ i ∈ S, A i) := hAj.isCompact.union hV_cpt
    have hUV_inter : (A j ∩ ⋃ i ∈ S, A i) = ∅ := by
      refine eq_empty_of_forall_notMem fun z ⟨hzj, hzi⟩ ↦ ?_
      obtain ⟨i, hiS, hzi'⟩ := mem_iUnion₂.mp hzi
      have hne : j ≠ i := fun h ↦ hjS (h ▸ hiS)
      exact disjoint_left.mp (hdisj (Finset.mem_insert_self j S)
        (Finset.mem_insert_of_mem hiS) hne) hzj hzi'
    rw [hUV_eq]
    refine ⟨nonempty_compl.mpr fun h ↦
        NormedSpace.unbounded_univ ℝ ℂ (h ▸ hUV_cpt.isBounded),
      isPreconnected_of_forall_pair fun a ha b hb ↦ ?_⟩
    have haU : a ∈ (A j)ᶜ := fun h ↦ ha (Or.inl h)
    have hbU : b ∈ (A j)ᶜ := fun h ↦ hb (Or.inl h)
    have haV : a ∈ (⋃ i ∈ S, A i)ᶜ := fun h ↦ ha (Or.inr h)
    have hbV : b ∈ (⋃ i ∈ S, A i)ᶜ := fun h ↦ hb (Or.inr h)
    have hjan : b ∈ connectedComponentIn (A j ∪ ⋃ i ∈ S, A i)ᶜ a :=
      TauCeti.janiszewski hAj.isClosed hV_cpt.isClosed hAj.isBounded hV_cpt.isBounded
        (hUV_inter ▸ isPreconnected_empty)
        (hUc.isPreconnected.subset_connectedComponentIn haU subset_rfl hbU)
        (hVc.isPreconnected.subset_connectedComponentIn haV subset_rfl hbV)
    exact ⟨connectedComponentIn (A j ∪ ⋃ i ∈ S, A i)ᶜ a, connectedComponentIn_subset _ _,
      mem_connectedComponentIn ha, hjan, isPreconnected_connectedComponentIn⟩

/-- Finite-index `iUnion` specialization of
`Complex.isConnected_compl_biUnion_of_pairwise_disjoint`. -/
theorem isConnected_compl_iUnion_of_pairwise_disjoint {ι : Type*} [Finite ι]
    {A : ι → Set ℂ} (hA : ∀ i, IsJordanArc (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    IsConnected (⋃ i, A i)ᶜ := by
  have : Fintype ι := Fintype.ofFinite ι
  simpa using isConnected_compl_biUnion_of_pairwise_disjoint (S := Finset.univ)
    (fun i _ ↦ hA i) (fun i _ j _ hij ↦ hdisj hij)

/-- Every finite union of planar Jordan arcs has empty interior in `ℂ`. -/
theorem interior_biUnion_eq_empty_of_isJordanArc {ι : Type*} {S : Finset ι}
    {A : ι → Set ℂ} (hA : ∀ i ∈ S, IsJordanArc (A i)) :
    interior (⋃ i ∈ S, A i) = ∅ := by
  have hclosed : IsClosed (⋃ i ∈ S, A i) :=
    (S.isCompact_biUnion fun i hi ↦ (hA i hi).isCompact).isClosed
  have hnd : IsNowhereDense (⋃ i ∈ S, A i) :=
    IsNowhereDense.biUnion fun i hi ↦ (hA i hi).isNowhereDense
  exact hclosed.isNowhereDense_iff.mp hnd

/-- Finite-index `iUnion` specialization of
`Complex.interior_biUnion_eq_empty_of_isJordanArc`. -/
theorem interior_iUnion_eq_empty_of_isJordanArc {ι : Type*} [Finite ι]
    {A : ι → Set ℂ} (hA : ∀ i, IsJordanArc (A i)) :
    interior (⋃ i, A i) = ∅ := by
  have : Fintype ι := Fintype.ofFinite ι
  simpa using interior_biUnion_eq_empty_of_isJordanArc (S := Finset.univ) fun i _ ↦ hA i

/-- The filled hull of a finite union of pairwise disjoint planar Jordan arcs equals the union
itself. -/
theorem filledHull_biUnion_eq_self_of_pairwise_disjoint {ι : Type*} {S : Finset ι}
    {A : ι → Set ℂ} (hA : ∀ i ∈ S, IsJordanArc (A i))
    (hdisj : (S : Set ι).Pairwise (Function.onFun Disjoint A)) :
    TauCeti.filledHull (⋃ i ∈ S, A i) = ⋃ i ∈ S, A i :=
  TauCeti.filledHull_eq_self
    (isConnected_compl_biUnion_of_pairwise_disjoint hA hdisj).isPreconnected
    fun hb ↦ NormedSpace.unbounded_univ ℝ ℂ
      (union_compl_self (⋃ i ∈ S, A i) ▸
        (S.isCompact_biUnion fun i hi ↦ (hA i hi).isCompact).isBounded.union hb)

/-- Finite-index `iUnion` specialization of
`Complex.filledHull_biUnion_eq_self_of_pairwise_disjoint`. -/
theorem filledHull_iUnion_eq_self_of_pairwise_disjoint {ι : Type*} [Finite ι]
    {A : ι → Set ℂ} (hA : ∀ i, IsJordanArc (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    TauCeti.filledHull (⋃ i, A i) = ⋃ i, A i := by
  have : Fintype ι := Fintype.ofFinite ι
  simpa using filledHull_biUnion_eq_self_of_pairwise_disjoint (S := Finset.univ)
    (fun i _ ↦ hA i) (fun i _ j _ hij ↦ hdisj hij)

/-- **Lavrentiev--Mergelyan approximation on a planar Jordan arc**: every continuous function on
a planar Jordan arc `K` can be uniformly approximated on `K` by complex polynomials. -/
theorem IsJordanArc.mergelyan_polynomial_approx {K : Set ℂ} (hK : IsJordanArc K)
    {f : ℂ → ℂ} (hfc : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], ∀ z ∈ K, ‖f z - P.eval z‖ < ε :=
  _root_.Complex.mergelyan_polynomial_approx hK.isCompact hK.filledHull_eq_self hfc
    (by rw [hK.interior_eq_empty]; exact differentiableOn_empty) hε

/-- **Mergelyan polynomial approximation on finitely many pairwise disjoint Jordan arcs**: every
continuous function on a finite union `⋃ i ∈ S, A i` of pairwise disjoint planar Jordan arcs can
be uniformly approximated on that union by complex polynomials. -/
theorem mergelyan_polynomial_approx_of_pairwise_disjoint_isJordanArc {ι : Type*}
    {S : Finset ι} {A : ι → Set ℂ} (hA : ∀ i ∈ S, IsJordanArc (A i))
    (hdisj : (S : Set ι).Pairwise (Function.onFun Disjoint A))
    {f : ℂ → ℂ} (hfc : ContinuousOn f (⋃ i ∈ S, A i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], ∀ z ∈ ⋃ i ∈ S, A i, ‖f z - P.eval z‖ < ε :=
  _root_.Complex.mergelyan_polynomial_approx
    (S.isCompact_biUnion fun i hi ↦ (hA i hi).isCompact)
    (filledHull_biUnion_eq_self_of_pairwise_disjoint hA hdisj)
    hfc
    (by rw [interior_biUnion_eq_empty_of_isJordanArc hA]; exact differentiableOn_empty)
    hε

/-- Finite-index `iUnion` specialization of
`Complex.mergelyan_polynomial_approx_of_pairwise_disjoint_isJordanArc`. -/
theorem mergelyan_polynomial_approx_of_pairwise_disjoint_isJordanArc_iUnion
    {ι : Type*} [Finite ι] {A : ι → Set ℂ} (hA : ∀ i, IsJordanArc (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A))
    {f : ℂ → ℂ} (hfc : ContinuousOn f (⋃ i, A i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], ∀ z ∈ ⋃ i, A i, ‖f z - P.eval z‖ < ε := by
  have : Fintype ι := Fintype.ofFinite ι
  simpa using mergelyan_polynomial_approx_of_pairwise_disjoint_isJordanArc (S := Finset.univ)
    (fun i _ ↦ hA i) (fun i _ j _ hij ↦ hdisj hij) (by simpa using hfc) hε

/-! ### 4. Nontrivial Witnesses and Sharpness -/

private lemma not_isPreconnected_compl_unitCircle : ¬ IsPreconnected (sphere (0 : ℂ) 1)ᶜ := by
  intro hpre
  have hcov : (sphere (0 : ℂ) 1)ᶜ ⊆ ball (0 : ℂ) 1 ∪ (closedBall (0 : ℂ) 1)ᶜ := by
    intro z hz
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · exact Or.inl (mem_ball_zero_iff.mpr hlt)
    · exact (hz (mem_sphere_zero_iff_norm.mpr heq)).elim
    · exact Or.inr (by simp [hgt])
  have h0 : ((sphere (0 : ℂ) 1)ᶜ ∩ ball 0 1).Nonempty := ⟨0, by simp⟩
  have h2 : ((sphere (0 : ℂ) 1)ᶜ ∩ (closedBall 0 1)ᶜ).Nonempty := ⟨2, by simp⟩
  obtain ⟨w, -, hw1, hw2⟩ := hpre (ball 0 1) (closedBall 0 1)ᶜ isOpen_ball
    isClosed_closedBall.isOpen_compl hcov h0 h2
  exact hw2 (ball_subset_closedBall hw1)

/-- The real unit interval embedded in `ℂ`, `Complex.ofReal '' Set.Icc 0 1`, is a planar Jordan
arc. -/
theorem isJordanArc_ofReal_Icc : IsJordanArc ((Complex.ofReal : ℝ → ℂ) '' Icc (0 : ℝ) 1) :=
  isJordanArc_of_continuousOn_injOn_Icc zero_lt_one Complex.continuous_ofReal.continuousOn
    Complex.ofReal_injective.injOn

/-- Positive nontrivial joint witness for
`Complex.mergelyan_polynomial_approx_of_pairwise_disjoint_isJordanArc_iUnion`: the parallel
horizontal segments `[0, 1]` and `[0, 1] + i` are two disjoint planar Jordan arcs, so their union
has connected complement, empty interior, trivial filled hull, and supports uniform polynomial
approximation of every continuous function. -/
theorem isJordanArc_parallel_segments_witness :
    let A : Fin 2 → Set ℂ := ![
      (Complex.ofReal : ℝ → ℂ) '' Icc (0 : ℝ) 1,
      (fun t : ℝ ↦ (t : ℂ) + Complex.I) '' Icc (0 : ℝ) 1]
    (∀ i, IsJordanArc (A i)) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      IsConnected (⋃ i, A i)ᶜ ∧
      TauCeti.filledHull (⋃ i, A i) = (⋃ i, A i) := by
  let A : Fin 2 → Set ℂ := ![
    (Complex.ofReal : ℝ → ℂ) '' Icc (0 : ℝ) 1,
    (fun t : ℝ ↦ (t : ℂ) + Complex.I) '' Icc (0 : ℝ) 1]
  have hA : ∀ i, IsJordanArc (A i) := by
    intro i
    fin_cases i
    · exact isJordanArc_ofReal_Icc
    · exact isJordanArc_of_continuousOn_injOn_Icc zero_lt_one
        (by fun_prop) fun s _ t _ hst ↦ by simpa using congrArg Complex.re hst
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    refine disjoint_left.mpr fun z hzi hzj ↦ ?_
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · obtain ⟨s, _, rfl⟩ := hzi
      obtain ⟨t, _, ht⟩ := hzj
      have him := congrArg Complex.im ht
      simp at him
    · obtain ⟨s, _, hs⟩ := hzi
      obtain ⟨t, _, rfl⟩ := hzj
      have him := congrArg Complex.im hs
      simp at him
    · exact hij rfl
  exact ⟨hA, hdisj,
    isConnected_compl_iUnion_of_pairwise_disjoint hA hdisj,
    filledHull_iUnion_eq_self_of_pairwise_disjoint hA hdisj⟩

/-- The unit circle `Metric.sphere (0 : ℂ) 1` is not a planar Jordan arc. -/
theorem not_isJordanArc_unitCircle : ¬ IsJordanArc (sphere (0 : ℂ) 1) :=
  fun h ↦ not_isPreconnected_compl_unitCircle h.isConnected_compl.isPreconnected

/-- The upper unit semicircle `{exp(i θ) | θ ∈ [0, π]}` in `ℂ`. -/
noncomputable def upperSemicircle : Set ℂ :=
  (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) '' Icc 0 Real.pi

/-- Unfolding identity for `Complex.upperSemicircle`. -/
theorem upperSemicircle_def :
    upperSemicircle = (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) '' Icc 0 Real.pi :=
  rfl

/-- The lower unit semicircle `{exp(-i θ) | θ ∈ [0, π]}` in `ℂ`. -/
noncomputable def lowerSemicircle : Set ℂ :=
  (fun θ : ℝ ↦ Complex.exp (-θ * Complex.I)) '' Icc 0 Real.pi

/-- Unfolding identity for `Complex.lowerSemicircle`. -/
theorem lowerSemicircle_def :
    lowerSemicircle = (fun θ : ℝ ↦ Complex.exp (-θ * Complex.I)) '' Icc 0 Real.pi :=
  rfl

/-- The upper unit semicircle is a planar Jordan arc. -/
theorem isJordanArc_upperSemicircle : IsJordanArc upperSemicircle := by
  rw [upperSemicircle_def]
  refine isJordanArc_of_continuousOn_injOn_Icc Real.pi_pos (by fun_prop) fun θ₁ h₁ θ₂ h₂ heq ↦ ?_
  have hre := congrArg Complex.re heq
  simp only [Complex.exp_ofReal_mul_I_re] at hre
  exact Real.strictAntiOn_cos.injOn h₁ h₂ hre

/-- The lower unit semicircle is a planar Jordan arc. -/
theorem isJordanArc_lowerSemicircle : IsJordanArc lowerSemicircle := by
  rw [lowerSemicircle_def]
  refine isJordanArc_of_continuousOn_injOn_Icc Real.pi_pos (by fun_prop) fun θ₁ h₁ θ₂ h₂ heq ↦ ?_
  have hre := congrArg Complex.re heq
  have hre₁ : (Complex.exp ((-θ₁ : ℂ) * Complex.I)).re = Real.cos θ₁ := by
    simpa [Real.cos_neg] using Complex.exp_ofReal_mul_I_re (-θ₁)
  have hre₂ : (Complex.exp ((-θ₂ : ℂ) * Complex.I)).re = Real.cos θ₂ := by
    simpa [Real.cos_neg] using Complex.exp_ofReal_mul_I_re (-θ₂)
  have heq' : Real.cos θ₁ = Real.cos θ₂ := by
    simpa only [← neg_mul, Complex.ofReal_neg, hre₁, hre₂] using hre
  exact Real.strictAntiOn_cos.injOn h₁ h₂ heq'

/-- The union of the upper and lower unit semicircles is the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem upperSemicircle_union_lowerSemicircle :
    upperSemicircle ∪ lowerSemicircle = sphere (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro (⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩)
    · simp [Complex.norm_exp_ofReal_mul_I]
    · simp [← Complex.ofReal_neg]
  · intro hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hpolar : Complex.exp (Complex.arg z * Complex.I) = z := by
      simpa [hz1] using Complex.norm_mul_exp_arg_mul_I z
    rcases le_or_gt 0 (Complex.arg z) with harg | harg
    · exact Or.inl ⟨Complex.arg z, ⟨harg, Complex.arg_le_pi z⟩, hpolar⟩
    · refine Or.inr ⟨-Complex.arg z, ⟨by linarith, by linarith [Complex.neg_pi_lt_arg z]⟩, ?_⟩
      calc Complex.exp (-((-Complex.arg z : ℝ) : ℂ) * Complex.I)
          = Complex.exp (Complex.arg z * Complex.I) := by congr 1; push_cast; ring
        _ = z := hpolar

/-- The complement of `Complex.upperSemicircle ∪ Complex.lowerSemicircle` in `ℂ` is
disconnected. -/
theorem not_isConnected_compl_upperSemicircle_union_lowerSemicircle :
    ¬ IsConnected (upperSemicircle ∪ lowerSemicircle)ᶜ := by
  rw [upperSemicircle_union_lowerSemicircle]
  exact fun h ↦ not_isPreconnected_compl_unitCircle h.isPreconnected

/-- **Sharpness of pairwise disjointness**: the upper and lower unit semicircles form a pair of
planar Jordan arcs whose union separates `ℂ` (disconnected complement), has strictly larger filled
hull (`TauCeti.filledHull (⋃ i, A i) ≠ ⋃ i, A i`), and carries the continuous function
`z ↦ z⁻¹` which cannot be uniformly approximated by complex polynomials. -/
theorem exists_pair_isJordanArc_not_isConnected_compl :
    ∃ A : Fin 2 → Set ℂ,
      (∀ i, IsJordanArc (A i)) ∧
      ¬ IsConnected (⋃ i, A i)ᶜ ∧
      TauCeti.filledHull (⋃ i, A i) ≠ (⋃ i, A i) ∧
      ∃ f : ℂ → ℂ, ContinuousOn f (⋃ i, A i) ∧
        ∃ ε > 0, ∀ P : ℂ[X], ∃ z ∈ ⋃ i, A i, ε ≤ ‖f z - P.eval z‖ := by
  let A : Fin 2 → Set ℂ := ![upperSemicircle, lowerSemicircle]
  have hU : (⋃ i, A i) = sphere (0 : ℂ) 1 := by
    calc (⋃ i, A i) = A 0 ∪ A 1 := by
          ext z
          simp [Fin.exists_fin_two]
      _ = upperSemicircle ∪ lowerSemicircle := rfl
      _ = sphere (0 : ℂ) 1 := upperSemicircle_union_lowerSemicircle
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isJordanArc_upperSemicircle
    · exact isJordanArc_lowerSemicircle
  · rw [hU]
    exact fun h ↦ not_isPreconnected_compl_unitCircle h.isPreconnected
  · rw [hU]
    intro heq
    have h0_fill : (0 : ℂ) ∈ TauCeti.filledHull (sphere (0 : ℂ) 1) :=
      TauCeti.subset_filledHull_of_frontier_subset isBounded_ball frontier_ball_subset_sphere
        (mem_ball_self zero_lt_one)
    have h0_sph : (0 : ℂ) ∈ sphere (0 : ℂ) 1 := heq ▸ h0_fill
    simp at h0_sph
  · refine ⟨(fun z : ℂ ↦ z⁻¹), ?_, ?_⟩
    · rw [hU]
      exact continuousOn_inv₀.mono fun z hz h0 ↦ by
        rw [mem_singleton_iff] at h0
        subst h0
        simp at hz
    · rw [hU]
      exact not_forall_exists_polynomial_norm_inv_sub_lt_sphere

end Complex

end
