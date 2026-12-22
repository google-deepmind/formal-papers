/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.LinearSpectralPair

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fiberwise Slicing and Sublattice Parseval Identity

Fiberwise disintegration of $\mathbb{R}^{d_1 + d_2}$ into $\mathbb{R}^{d_1}$-slices over
$\mathbb{R}^{d_2}$, sublattice Parseval and Plancherel identities for
`MeasureTheory.sublatticePairMeasure`, and density of the Fourier image of
$L^1(\Omega) \cap L^2(\Omega)$ in $L^2(\mu(I_{d_1 + d_2}))$:

1. **Fiberwise slicing and tiling disintegration**:
   `MeasureTheory.sublatticeFiberSlice`, `MeasureTheory.mem_sublatticeTileSet_one_iff`,
   `MeasureTheory.countable_sublatticeTileSet_one`,
   `MeasureTheory.volume_inter_vadd_sublattice_eq_zero_iff`, and
   `MeasureTheory.tilesSpaceBy_one_iff_ae_fiber`.
2. **Sublattice Parseval identity and Fourier density**:
   `MeasureTheory.isLocallyFiniteMeasure_sublatticePairMeasure_one`,
   `MeasureTheory.inner_fourier_indicator_eq`,
   `MeasureTheory.parseval_sublattice_of_fiber_parseval`,
   `MeasureTheory.parseval_zLattice_of_pairwise_aedisjoint`,
   `MeasureTheory.parseval_sublattice_of_aedisjoint`, and
   `MeasureTheory.dense_fourier_sublatticePairMeasure_one`.

## References

* Piyali Chakraborty, Dorin Ervin Dutkay, *Some Plancherel identities for unbounded subsets of
  $\mathbb R$ in duality*, arXiv:2510.23754 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Matrix Pointwise
  RealInnerProductSpace SchwartzMap Topology

namespace MeasureTheory

/-! ### 1. Fiberwise slicing and tiling disintegration -/

section FiberSlicing

private def splitEuclideanMeasurableEquiv (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) ≃ᵐ
      EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) :=
  (splitEuclideanEquiv d₁ d₂).toHomeomorph.toMeasurableEquiv

private lemma lp_norm_sq_eq_integral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖(f : Y → ℂ) x‖ ^ 2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  change Complex.reCLM (∫ a, ⟪(f : Y → ℂ) a, (f : Y → ℂ) a⟫_ℂ ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, RCLike.inner_apply, RCLike.mul_conj]; norm_cast

/-- The $y$-fiber slice $\{x \in \mathbb{R}^{d_1} : \Phi_{d_1, d_2}^{-1}(x, y) \in \Omega\}$ of a
subset $\Omega \subseteq \mathbb{R}^{d_1 + d_2}$. -/
@[expose] def sublatticeFiberSlice (d₁ d₂ : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂))))
    (y : EuclideanSpace ℝ (Fin d₂)) : Set (EuclideanSpace ℝ (Fin d₁)) :=
  {x | (splitEuclideanEquiv d₁ d₂).symm (x, y) ∈ Ω}

lemma sublatticeFiberSlice_def (d₁ d₂ : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂))))
    (y : EuclideanSpace ℝ (Fin d₂)) :
    sublatticeFiberSlice d₁ d₂ Ω y = {x | (splitEuclideanEquiv d₁ d₂).symm (x, y) ∈ Ω} := rfl

@[simp] lemma mem_sublatticeFiberSlice_iff {d₁ d₂ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))} {y : EuclideanSpace ℝ (Fin d₂)}
    {x : EuclideanSpace ℝ (Fin d₁)} :
    x ∈ sublatticeFiberSlice d₁ d₂ Ω y ↔ (splitEuclideanEquiv d₁ d₂).symm (x, y) ∈ Ω := Iff.rfl

private lemma measurableSet_fiberSlice {d₁ d₂ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))} (hΩ : MeasurableSet Ω)
    (y : EuclideanSpace ℝ (Fin d₂)) : MeasurableSet (sublatticeFiberSlice d₁ d₂ Ω y) :=
  hΩ.preimage ((splitEuclideanEquiv d₁ d₂).symm.continuous.comp
    (continuous_id.prodMk continuous_const)).measurable

private lemma volume_eq_lintegral_fiberSlice {d₁ d₂ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))} (hΩ : MeasurableSet Ω) :
    volume Ω = ∫⁻ y, volume (sublatticeFiberSlice d₁ d₂ Ω y) ∂volume := by
  let e := splitEuclideanMeasurableEquiv d₁ d₂
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    measurePreserving_splitEuclideanEquiv_symm d₁ d₂
  rw [← hmp.measure_preimage hΩ.nullMeasurableSet,
    Measure.prod_apply_symm (hΩ.preimage e.symm.measurable)]
  rfl

private lemma volume_eq_zero_iff_ae_fiberSlice_eq_zero {d₁ d₂ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))} (hΩ : MeasurableSet Ω) :
    volume Ω = 0 ↔ ∀ᵐ y ∂volume, volume (sublatticeFiberSlice d₁ d₂ Ω y) = 0 := by
  have hmeas : Measurable fun y : EuclideanSpace ℝ (Fin d₂) ↦
      volume (sublatticeFiberSlice d₁ d₂ Ω y) :=
    measurable_measure_prodMk_right
      (hΩ.preimage (splitEuclideanMeasurableEquiv d₁ d₂).symm.measurable)
  rw [volume_eq_lintegral_fiberSlice hΩ, lintegral_eq_zero_iff hmeas]; rfl

private lemma vadd_neg_unitCubeIco_eq_image_sub (d : ℕ) (k : Fin d → ℤ) :
    zLatticeVec (-k) +ᵥ unitCubeIco d = (· - zLatticeVec k) '' unitCubeIco d := by
  ext y; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, zLatticeVec_neg,
    sub_eq_add_neg, add_comm]

private lemma lintegral_unitCubeIco_tsum_indicator (d : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    ∫⁻ x in unitCubeIco d,
      (∑' k : Fin d → ℤ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - zLatticeVec k)) ∂volume =
    volume S := by
  rw [lintegral_tsum (f := fun k x ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - zLatticeVec k))
    fun k ↦ ((measurable_const.indicator hS).comp (measurable_sub_const _)).aemeasurable.restrict]
  have hterm : ∀ k : Fin d → ℤ,
      (∫⁻ x in unitCubeIco d, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - zLatticeVec k) ∂volume) =
        volume (S ∩ (zLatticeVec (-k) +ᵥ unitCubeIco d)) := fun k ↦ by
    have hm : MeasurableSet (S ∩ (zLatticeVec (-k) +ᵥ unitCubeIco d)) :=
      hS.inter (MeasurableSet.const_vadd (measurableSet_unitCubeIco d) _)
    rw [← lintegral_indicator (measurableSet_unitCubeIco d)]
    have hmem_vadd : ∀ x, x - zLatticeVec k ∈ zLatticeVec (-k) +ᵥ unitCubeIco d ↔
        x ∈ unitCubeIco d := fun x ↦ by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, zLatticeVec_neg, neg_neg,
        add_comm, sub_add_cancel]
    have hind : (unitCubeIco d).indicator (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (x - zLatticeVec k)) =
        fun x ↦ (S ∩ (zLatticeVec (-k) +ᵥ unitCubeIco d)).indicator (fun _ ↦ (1 : ℝ≥0∞))
          (x - zLatticeVec k) := by
      ext x; by_cases hx : x ∈ unitCubeIco d
      · by_cases hxS : x - zLatticeVec k ∈ S
        · have hx' : x - zLatticeVec k ∈ zLatticeVec (-k) +ᵥ unitCubeIco d :=
            (hmem_vadd x).mpr hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxS,
            Set.indicator_of_mem (And.intro hxS hx')]
        · have hx' : x - zLatticeVec k ∉ S ∩ (zLatticeVec (-k) +ᵥ unitCubeIco d) :=
            fun h ↦ hxS h.1
          rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hxS, Set.indicator_of_notMem hx']
      · have hx' : x - zLatticeVec k ∉ S ∩ (zLatticeVec (-k) +ᵥ unitCubeIco d) :=
          fun h ↦ hx ((hmem_vadd x).mp h.2)
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
    rw [hind, (measurePreserving_sub_right volume (zLatticeVec k)).lintegral_comp
      (measurable_const.indicator hm), lintegral_indicator hm, setLIntegral_one]
  simp_rw [hterm]
  have htile := isTranslationalTileWith_unitCubeIco d
  have hdisj : Pairwise (AEDisjoint volume on
      fun k : Fin d → ℤ ↦ S ∩ (zLatticeVec (-k) +ᵥ unitCubeIco d)) := fun k₁ k₂ hne ↦
    measure_mono_null (Set.inter_subset_inter Set.inter_subset_right Set.inter_subset_right)
      (htile.measure_inter_eq_zero ⟨-k₁, rfl⟩ ⟨-k₂, rfl⟩
        fun heq ↦ hne (neg_injective (zLatticeVec_injective d heq)))
  rw [← measure_iUnion₀ hdisj fun k ↦
    (MeasurableSet.inter hS
      (MeasurableSet.const_vadd (measurableSet_unitCubeIco d)
        (zLatticeVec (-k)))).nullMeasurableSet]
  have huniv : S =ᵐ[volume] ⋃ k : Fin d → ℤ, S ∩ (zLatticeVec (-k) +ᵥ unitCubeIco d) := by
    rw [← Set.inter_iUnion]
    have hemp : (S ∩ ⋃ k : Fin d → ℤ, zLatticeVec (-k) +ᵥ unitCubeIco d) \ S = ∅ := by
      ext y; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hy, _⟩, hny⟩; exact hny hy
    refine ae_eq_set.mpr ⟨measure_mono_null ?_ htile.measure_univ_sdiff_eq_zero,
      by rw [hemp, measure_empty]⟩
    rintro x ⟨hxS, hnot⟩
    refine ⟨trivial, fun hu ↦ hnot ⟨hxS, ?_⟩⟩
    obtain ⟨_, ⟨k, rfl⟩, hxk⟩ := Set.mem_iUnion₂.mp hu
    refine Set.mem_iUnion.mpr ⟨-k, ?_⟩
    simpa [zLatticeVec_neg] using hxk
  exact measure_congr huniv.symm

/-- Membership in `sublatticeTileSet d₁ d₂ 1` is parameterized by integer vectors in
$\mathbb{Z}^{d_1}$. -/
theorem mem_sublatticeTileSet_one_iff {d₁ d₂ : ℕ}
    {t : EuclideanSpace ℝ (Fin (d₁ + d₂))} :
    t ∈ sublatticeTileSet d₁ d₂ 1 ↔
      ∃ k : Fin d₁ → ℤ, t = (splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k, 0) := by
  simp only [sublatticeTileSet_def, map_one, one_apply_eq_self, Set.mem_image,
    Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨?_, fun ⟨k, hkt⟩ ↦ ⟨t, ⟨⟨k, by simp [hkt]⟩, by simp [hkt]⟩, rfl⟩⟩
  rintro ⟨x, ⟨⟨k, hk⟩, hx2⟩, rfl⟩
  refine ⟨k, ?_⟩
  apply (splitEuclideanEquiv d₁ d₂).injective; ext i <;> simp [hk, hx2]

/-- `sublatticeTileSet d₁ d₂ 1` is countable. -/
theorem countable_sublatticeTileSet_one (d₁ d₂ : ℕ) :
    (sublatticeTileSet d₁ d₂ 1).Countable := by
  rw [show sublatticeTileSet d₁ d₂ 1 =
    Set.range (fun k : Fin d₁ → ℤ ↦ (splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k, 0)) by
      ext t; simp [mem_sublatticeTileSet_one_iff, eq_comm]]
  exact Set.countable_range _

private lemma fiberSlice_vadd_sublatticeTile {d₁ d₂ : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))) (k : Fin d₁ → ℤ)
    (y : EuclideanSpace ℝ (Fin d₂)) :
    sublatticeFiberSlice d₁ d₂ ((splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k, 0) +ᵥ Ω) y =
      zLatticeVec k +ᵥ sublatticeFiberSlice d₁ d₂ Ω y := by
  ext x; simp only [mem_sublatticeFiberSlice_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  refine iff_of_eq (congrArg (· ∈ Ω) ?_)
  apply (splitEuclideanEquiv d₁ d₂).injective; ext i <;> simp

/-- Almost-disjointness of two sublattice translates of `Ω` is equivalent to almost-everywhere
fiberwise almost-disjointness of the corresponding $\mathbb{Z}^{d_1}$-translates. -/
theorem volume_inter_vadd_sublattice_eq_zero_iff {d₁ d₂ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))} (hΩ : MeasurableSet Ω)
    (k₁ k₂ : Fin d₁ → ℤ) :
    volume (((splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k₁, 0) +ᵥ Ω) ∩
      ((splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k₂, 0) +ᵥ Ω)) = 0 ↔
    ∀ᵐ y ∂volume, volume ((zLatticeVec k₁ +ᵥ sublatticeFiberSlice d₁ d₂ Ω y) ∩
      (zLatticeVec k₂ +ᵥ sublatticeFiberSlice d₁ d₂ Ω y)) = 0 := by
  have hm := (MeasurableSet.const_vadd hΩ
      ((splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k₁, 0))).inter
    (MeasurableSet.const_vadd hΩ
      ((splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k₂, 0)))
  rw [volume_eq_zero_iff_ae_fiberSlice_eq_zero hm]
  refine eventually_congr (ae_of_all volume fun y ↦ ?_)
  rw [show sublatticeFiberSlice d₁ d₂
      (((splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k₁, 0) +ᵥ Ω) ∩
        ((splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k₂, 0) +ᵥ Ω)) y =
      (zLatticeVec k₁ +ᵥ sublatticeFiberSlice d₁ d₂ Ω y) ∩
        (zLatticeVec k₂ +ᵥ sublatticeFiberSlice d₁ d₂ Ω y) by
    ext x
    simp only [mem_sublatticeFiberSlice_iff, Set.mem_inter_iff,
      Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    have h1 : -(splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k₁, 0) +
        (splitEuclideanEquiv d₁ d₂).symm (x, y) =
        (splitEuclideanEquiv d₁ d₂).symm (-zLatticeVec k₁ + x, y) := by
      apply (splitEuclideanEquiv d₁ d₂).injective; ext i <;> simp
    have h2 : -(splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k₂, 0) +
        (splitEuclideanEquiv d₁ d₂).symm (x, y) =
        (splitEuclideanEquiv d₁ d₂).symm (-zLatticeVec k₂ + x, y) := by
      apply (splitEuclideanEquiv d₁ d₂).injective; ext i <;> simp
    rw [h1, h2]]

private lemma isTranslationalTileWith_zLattice_of_ae_disjoint_and_cov {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hd : ∀ k₁ k₂ : Fin d → ℤ, k₁ ≠ k₂ →
      volume ((zLatticeVec k₁ +ᵥ S) ∩ (zLatticeVec k₂ +ᵥ S)) = 0)
    (hc : volume (Set.univ \ ⋃ k : Fin d → ℤ, zLatticeVec k +ᵥ S) = 0) :
    IsTranslationalTileWith S (Set.range (zLatticeVec (d := d))) := by
  have htile_ae : TilesAtLevelAE (S.indicator (fun _ ↦ (1 : ℝ)))
      (Set.range (zLatticeVec (d := d))) 1 := by
    rw [tilesAtLevelAE_indicator_iff_ae_unique]
    have hno_ov : ∀ᵐ x ∂volume, ∀ k₁ k₂ : Fin d → ℤ, k₁ ≠ k₂ →
        ¬ (x ∈ zLatticeVec k₁ +ᵥ S ∧ x ∈ zLatticeVec k₂ +ᵥ S) := by
      rw [ae_all_iff]; intro k₁; rw [ae_all_iff]; intro k₂
      by_cases hne : k₁ = k₂
      · subst hne; exact ae_of_all volume fun _ h _ ↦ h rfl
      · filter_upwards [compl_mem_ae_iff.mpr (hd k₁ k₂ hne)] with x hx _ hmem; exact hx hmem
    filter_upwards [compl_mem_ae_iff.mpr hc, hno_ov] with x hcov hno
    have hcov' : x ∈ ⋃ k : Fin d → ℤ, zLatticeVec k +ᵥ S := by
      by_contra hn; exact hcov ⟨trivial, by simpa using hn⟩
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hcov'
    refine ⟨zLatticeVec k₀, ⟨⟨k₀, rfl⟩, hk₀⟩, ?_⟩
    rintro _ ⟨⟨k, rfl⟩, hk⟩
    by_contra hne
    exact hno k k₀ (fun heq ↦ hne (by simp [heq])) ⟨hk, hk₀⟩
  have hw1 : (fun x ↦ ∑' k : Fin d → ℤ,
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - zLatticeVec k)) =ᵐ[volume]
      fun _ ↦ (1 : ℝ≥0∞) := by
    rw [tilesAtLevelAE_indicator_iff_ae_unique] at htile_ae
    filter_upwards [htile_ae] with x ⟨_, ⟨⟨k₀, rfl⟩, hk₀⟩, huniq⟩
    rw [tsum_eq_single k₀]
    · rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hk₀; simp [hk₀]
    · intro k hne
      have hnk : x - zLatticeVec k ∉ S := fun hm ↦ hne <| zLatticeVec_injective d <|
        huniq (zLatticeVec k) ⟨⟨k, rfl⟩,
          by rwa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]⟩
      exact Set.indicator_of_notMem hnk (fun _ ↦ (1 : ℝ≥0∞))
  have hvol1 : volume S = 1 := by
    rw [← lintegral_unitCubeIco_tsum_indicator d hS,
      lintegral_congr_ae (ae_restrict_of_ae hw1),
      setLIntegral_one, volume_unitCubeIco]
  exact isTranslationalTileWith_iff_tilesAtLevelAE_indicator.mpr
    ⟨hS, by simp [hvol1], by simp [hvol1], htile_ae⟩

/-- A Borel set `Ω ⊆ ℝ^{d₁ + d₂}` tiles space by `sublatticeTileSet d₁ d₂ 1` if and only if
almost every fiber slice `sublatticeFiberSlice d₁ d₂ Ω y` tiles `ℝ^{d₁}` by `ℤ^{d₁}`. -/
theorem tilesSpaceBy_one_iff_ae_fiber {d₁ d₂ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))} (hΩ : MeasurableSet Ω) :
    TilesSpaceBy Ω (sublatticeTileSet d₁ d₂ 1) ↔
      ∀ᵐ y ∂volume, IsTranslationalTileWith (sublatticeFiberSlice d₁ d₂ Ω y)
        (Set.range (zLatticeVec (d := d₁))) := by
  have hcnt := countable_sublatticeTileSet_one d₁ d₂
  rw [tilesSpaceBy_iff_sdiff_null, and_iff_right hΩ, and_iff_right hcnt]
  have hdisj_iff :
      (∀ t₁ ∈ sublatticeTileSet d₁ d₂ 1, ∀ t₂ ∈ sublatticeTileSet d₁ d₂ 1, t₁ ≠ t₂ →
        volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0) ↔
      ∀ᵐ y ∂volume, ∀ k₁ k₂ : Fin d₁ → ℤ, k₁ ≠ k₂ →
        volume ((zLatticeVec k₁ +ᵥ sublatticeFiberSlice d₁ d₂ Ω y) ∩
          (zLatticeVec k₂ +ᵥ sublatticeFiberSlice d₁ d₂ Ω y)) = 0 := by
    simp only [mem_sublatticeTileSet_one_iff, forall_exists_index]
    have hstep : (∀ k₁ k₂ : Fin d₁ → ℤ, k₁ ≠ k₂ →
        ∀ᵐ y ∂volume, volume ((zLatticeVec k₁ +ᵥ sublatticeFiberSlice d₁ d₂ Ω y) ∩
          (zLatticeVec k₂ +ᵥ sublatticeFiberSlice d₁ d₂ Ω y)) = 0) ↔
        ∀ᵐ y ∂volume, ∀ k₁ k₂ : Fin d₁ → ℤ, k₁ ≠ k₂ →
          volume ((zLatticeVec k₁ +ᵥ sublatticeFiberSlice d₁ d₂ Ω y) ∩
            (zLatticeVec k₂ +ᵥ sublatticeFiberSlice d₁ d₂ Ω y)) = 0 := by simp_rw [ae_all_iff]
    rw [← hstep]
    refine ⟨fun h k₁ k₂ hne ↦ (volume_inter_vadd_sublattice_eq_zero_iff hΩ k₁ k₂).mp
      (h _ k₁ rfl _ k₂ rfl fun heq ↦ hne (zLatticeVec_injective d₁ (by
        simpa using congrArg (fun z ↦ (splitEuclideanEquiv d₁ d₂ z).1) heq))),
      fun h t₁ k₁ ht₁ t₂ k₂ ht₂ hne ↦ by
        subst ht₁ ht₂
        exact (volume_inter_vadd_sublattice_eq_zero_iff hΩ k₁ k₂).mpr
          (h k₁ k₂ fun heq ↦ hne (congrArg
            (fun k : Fin d₁ → ℤ ↦ (splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k, 0)) heq))⟩
  have hcov_iff :
      volume (Set.univ \ ⋃ t ∈ sublatticeTileSet d₁ d₂ 1, t +ᵥ Ω) = 0 ↔
      ∀ᵐ y ∂volume, volume (Set.univ \ ⋃ k : Fin d₁ → ℤ,
        zLatticeVec k +ᵥ sublatticeFiberSlice d₁ d₂ Ω y) = 0 := by
    have hm : MeasurableSet (Set.univ \ ⋃ t ∈ sublatticeTileSet d₁ d₂ 1, t +ᵥ Ω) :=
      MeasurableSet.univ.diff
        (MeasurableSet.biUnion hcnt fun t _ ↦ MeasurableSet.const_vadd hΩ t)
    rw [volume_eq_zero_iff_ae_fiberSlice_eq_zero hm]
    have hslice_cov : ∀ y : EuclideanSpace ℝ (Fin d₂),
        sublatticeFiberSlice d₁ d₂ (Set.univ \ ⋃ t ∈ sublatticeTileSet d₁ d₂ 1, t +ᵥ Ω) y =
          Set.univ \ ⋃ k : Fin d₁ → ℤ,
            zLatticeVec k +ᵥ sublatticeFiberSlice d₁ d₂ Ω y := fun y ↦ by
      ext x
      simp only [mem_sublatticeFiberSlice_iff, Set.mem_sdiff, Set.mem_univ, true_and,
        Set.mem_iUnion, exists_prop, mem_sublatticeTileSet_one_iff]
      refine not_congr ⟨?_, fun ⟨k, hx⟩ ↦ ⟨_, ⟨k, rfl⟩, ?_⟩⟩
      · rintro ⟨_, ⟨k, rfl⟩, hx⟩
        change x ∈ sublatticeFiberSlice d₁ d₂
          ((splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k, 0) +ᵥ Ω) y at hx
        rw [fiberSlice_vadd_sublatticeTile] at hx; exact ⟨k, hx⟩
      · change x ∈ sublatticeFiberSlice d₁ d₂
          ((splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k, 0) +ᵥ Ω) y
        rw [fiberSlice_vadd_sublatticeTile]; exact hx
    simp_rw [hslice_cov]
  rw [hdisj_iff, hcov_iff, ← Filter.eventually_and]
  refine eventually_congr (ae_of_all volume fun y ↦ ⟨fun ⟨hd, hc⟩ ↦
    isTranslationalTileWith_zLattice_of_ae_disjoint_and_cov (measurableSet_fiberSlice hΩ y) hd hc,
    fun h ↦ ⟨fun k₁ k₂ hne ↦ h.measure_inter_eq_zero ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
      fun heq ↦ hne (zLatticeVec_injective d₁ heq),
      by convert h.measure_univ_sdiff_eq_zero using 2; ext x; simp⟩⟩)

end FiberSlicing

/-! ### 2. Sublattice Parseval identity and Fourier density -/

section SublatticeParsevalIdentity

private def fiberFourier (d₁ d₂ : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂))))
    (f : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ) (k : Fin d₁ → ℤ)
    (y : EuclideanSpace ℝ (Fin d₂)) : ℂ :=
  ∫ x, Complex.exp ((↑(-2 * Real.pi * ⟪x, zLatticeVec k⟫_ℝ) * Complex.I)) *
    Ω.indicator f ((splitEuclideanEquiv d₁ d₂).symm (x, y)) ∂volume

private lemma fiberFourier_integrable_and_fourier {d₁ d₂ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))} (hΩ : MeasurableSet Ω)
    {f : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ} (hf₁ : IntegrableOn f Ω volume)
    (k : Fin d₁ → ℤ) :
    Integrable (fiberFourier d₁ d₂ Ω f k) volume ∧
      ∀ η : EuclideanSpace ℝ (Fin d₂),
        𝓕 (Ω.indicator f) ((splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k, η)) =
          𝓕 (fiberFourier d₁ d₂ Ω f k) η := by
  let e := splitEuclideanEquiv d₁ d₂
  let e_m := splitEuclideanMeasurableEquiv d₁ d₂
  have hmp : MeasurePreserving e_m.symm (volume.prod volume) volume :=
    measurePreserving_splitEuclideanEquiv_symm d₁ d₂
  let F : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℂ :=
    fun p ↦ Ω.indicator f (e.symm p)
  have hF_int : Integrable F (volume.prod volume) :=
    (measurePreserving_splitEuclideanEquiv_symm d₁ d₂).integrable_comp_of_integrable
      (hf₁.integrable_indicator hΩ)
  let G : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℂ :=
    fun p ↦ Complex.exp ((↑(-2 * Real.pi * ⟪p.1, zLatticeVec k⟫_ℝ) * Complex.I)) * F p
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) :=
    ((Continuous.aestronglyMeasurable (by fun_prop)) : AEStronglyMeasurable _ _).mul
      hF_int.aestronglyMeasurable
  have hG_int : Integrable G (volume.prod volume) :=
    hF_int.norm.mono' hG_meas (ae_of_all _ fun p ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  refine ⟨hG_int.integral_prod_right, fun η ↦ ?_⟩
  rw [Real.fourier_eq', Real.fourier_eq', ← hmp.integral_comp']
  let H : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℂ :=
    fun p ↦ Complex.exp ((↑(-2 * Real.pi * ⟪p.2, η⟫_ℝ) * Complex.I)) * G p
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hG_int.aestronglyMeasurable
  have hH_int : Integrable H (volume.prod volume) :=
    hG_int.norm.mono' hH_meas (ae_of_all _ fun p ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hem_eq : ∀ p, e_m.symm p = e.symm p := fun _ ↦ rfl
  have hpt : (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      Complex.exp ((↑(-2 * Real.pi * ⟪e_m.symm p, e.symm (zLatticeVec k, η)⟫_ℝ) * Complex.I)) •
        Ω.indicator f (e_m.symm p)) = H := by
    ext p
    have hinner : ⟪e.symm p, e.symm (zLatticeVec k, η)⟫_ℝ =
        ⟪p.1, zLatticeVec k⟫_ℝ + ⟪p.2, η⟫_ℝ := by
      rw [inner_splitEuclideanEquiv]; simp [e]
    simp only [H, G, F, hem_eq, smul_eq_mul, hinner, mul_add, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    ring
  rw [hpt, integral_prod_symm H hH_int]
  refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
  dsimp only [H, G, F, fiberFourier]
  rw [integral_const_mul, smul_eq_mul]

private lemma lintegral_norm_sq_sublatticePairMeasure_one {d₁ d₂ : ℕ}
    {g : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ} (hg : Measurable g) :
    ∫⁻ ζ, ‖g ζ‖ₑ ^ (2 : ℝ) ∂(sublatticePairMeasure d₁ d₂ 1) =
      ∑' k : Fin d₁ → ℤ,
        ∫⁻ η, ‖g ((splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k, η))‖ₑ ^ (2 : ℝ) ∂volume := by
  let e := splitEuclideanMeasurableEquiv d₁ d₂
  let μ₁ := diracComb (Set.range (zLatticeVec (d := d₁)))
  have hmeas_fn : Measurable fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      ‖g (e.symm p)‖ₑ ^ (2 : ℝ) :=
    (hg.comp e.symm.measurable).eNorm.pow_const _
  rw [sublatticePairMeasure_def, matrixTransposeActionMeasure_one,
    show Measure.map (splitEuclideanEquiv d₁ d₂).symm (μ₁.prod volume) =
      Measure.map e.symm (μ₁.prod volume) from rfl,
    lintegral_map (hg.eNorm.pow_const _) e.symm.measurable,
    lintegral_prod _ hmeas_fn.aemeasurable, lintegral_diracComb]
  let eqv : (Fin d₁ → ℤ) ≃ Set.range (zLatticeVec (d := d₁)) :=
    Equiv.ofInjective _ (zLatticeVec_injective d₁)
  rw [← eqv.tsum_eq]; rfl

private lemma hasSpectralPairMeasure_unitCubeIco_diracComb (d₁ : ℕ) :
    HasSpectralPairMeasure (unitCubeIco d₁) (diracComb (Set.range (zLatticeVec (d := d₁)))) := by
  have hb := (isTranslationalTileWith_zLattice_iff_isExponentialOrthogonalBasis
    (unitCubeIco d₁)).mp (isTranslationalTileWith_unitCubeIco d₁)
  have hs : HasSetSpectrum (unitCubeIco d₁) (Set.range (zLatticeVec (d := d₁))) :=
    hasSetSpectrum_euclideanSpace_iff.mpr
      (hasLebesgueSpectrum_iff_isSpectralPair.mpr
        (isExponentialOrthogonalBasis_iff_isSpectralPair.mp hb))
  simpa [volume_unitCubeIco] using hs.hasSpectralPairMeasure_diracComb

/-- `sublatticePairMeasure d₁ d₂ 1` is locally finite. -/
theorem isLocallyFiniteMeasure_sublatticePairMeasure_one (d₁ d₂ : ℕ) :
    IsLocallyFiniteMeasure (sublatticePairMeasure d₁ d₂ 1) := by
  let e := splitEuclideanEquiv d₁ d₂
  have hdisc : IsLocallyFiniteMeasure (diracComb (Set.range (zLatticeVec (d := d₁)))) :=
    (hasSpectralPairMeasure_unitCubeIco_diracComb d₁).isLocallyFiniteMeasure
  rw [sublatticePairMeasure_def, matrixTransposeActionMeasure_one]
  refine ⟨fun ζ ↦ ?_⟩
  obtain ⟨K₁, hK₁c, hK₁x⟩ := exists_compact_mem_nhds (e ζ).1
  obtain ⟨K₂, hK₂c, hK₂x⟩ := exists_compact_mem_nhds (e ζ).2
  refine ⟨e ⁻¹' (K₁ ×ˢ K₂), e.continuous.continuousAt (prod_mem_nhds hK₁x hK₂x), ?_⟩
  rw [show Measure.map e.symm _ = Measure.map (splitEuclideanMeasurableEquiv d₁ d₂).symm _ from rfl,
    Measure.map_apply (splitEuclideanMeasurableEquiv d₁ d₂).symm.measurable
      ((hK₁c.isClosed.measurableSet.prod hK₂c.isClosed.measurableSet).preimage
        e.continuous.measurable),
    show (splitEuclideanMeasurableEquiv d₁ d₂).symm ⁻¹' (e ⁻¹' (K₁ ×ˢ K₂)) = K₁ ×ˢ K₂ by
      ext ⟨u, v⟩; simp [splitEuclideanMeasurableEquiv, e],
    Measure.prod_prod]
  exact ENNReal.mul_lt_top hK₁c.measure_lt_top hK₂c.measure_lt_top

private lemma enorm_sq_eq_ofReal_norm_sq {F : Type*} [SeminormedAddGroup F] (x : F) :
    ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg x) 2, ofReal_norm, ENNReal.rpow_two]

private lemma lintegral_enorm_sq_eq_ofReal_integral_sq
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℂ} (hg : MemLp g 2 ν) :
    ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂ν = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂ν) := by
  have hint : Integrable (fun x ↦ ‖g x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all ν fun x ↦ sq_nonneg _)]
  exact lintegral_congr fun x ↦ enorm_sq_eq_ofReal_norm_sq (g x)

private lemma memLp_two_and_integral_sq_of_lintegral_enorm_sq
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℂ} (hg : AEStronglyMeasurable g ν)
    (hfin : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂ν < ⊤) :
    MemLp g 2 ν ∧
      ∫ x, ‖g x‖ ^ 2 ∂ν = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂ν).toReal := by
  have hasm_sq : AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ 2) ν :=
    (continuous_pow 2).comp_aestronglyMeasurable hg.norm
  have hfin_sq : HasFiniteIntegral (fun x ↦ ‖g x‖ ^ 2) ν := by
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hfin
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), enorm_sq_eq_ofReal_norm_sq]
  have hmem : MemLp g 2 ν := (memLp_two_iff_integrable_sq_norm hg).mpr ⟨hasm_sq, hfin_sq⟩
  refine ⟨hmem, ?_⟩
  rw [lintegral_enorm_sq_eq_ofReal_integral_sq hmem,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma inner_fourier_indicator_norm_sq_add_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : Set E} (hS : MeasurableSet S) {μ : Measure E}
    (hiso : ∀ u : E → ℂ, IntegrableOn u S volume → MemLp u 2 (volume.restrict S) →
      MemLp (𝓕 (S.indicator u)) 2 μ ∧
        ∫ ζ, ‖𝓕 (S.indicator u) ζ‖ ^ 2 ∂μ = ∫ z in S, ‖u z‖ ^ 2 ∂volume)
    {u₁ u₂ : E → ℂ} (hu₁₁ : IntegrableOn u₁ S volume) (hu₁₂ : MemLp u₁ 2 (volume.restrict S))
    (hu₂₁ : IntegrableOn u₂ S volume) (hu₂₂ : MemLp u₂ 2 (volume.restrict S))
    (c : ℂ) :
    ‖(hiso u₁ hu₁₁ hu₁₂).1.toLp (𝓕 (S.indicator u₁)) +
        c • (hiso u₂ hu₂₁ hu₂₂).1.toLp (𝓕 (S.indicator u₂))‖ ^ 2 =
      ‖hu₁₂.toLp u₁ + c • hu₂₂.toLp u₂‖ ^ 2 := by
  let y₁ : Lp ℂ 2 μ := (hiso u₁ hu₁₁ hu₁₂).1.toLp (𝓕 (S.indicator u₁))
  let y₂ : Lp ℂ 2 μ := (hiso u₂ hu₂₁ hu₂₂).1.toLp (𝓕 (S.indicator u₂))
  let x₁ : Lp ℂ 2 (volume.restrict S) := hu₁₂.toLp u₁
  let x₂ : Lp ℂ 2 (volume.restrict S) := hu₂₂.toLp u₂
  have hind : S.indicator (u₁ + c • u₂) = S.indicator u₁ + c • S.indicator u₂ := by
    ext z; by_cases hz : z ∈ S <;> simp [hz]
  have hfour : 𝓕 (S.indicator (u₁ + c • u₂)) =
      𝓕 (S.indicator u₁) + c • 𝓕 (S.indicator u₂) := by
    rw [hind, ((integrable_indicator_iff hS).mpr hu₁₁).fourier_add
      (((integrable_indicator_iff hS).mpr hu₂₁).smul c),
      Real.fourier_const_smul]
  have hy_ae : ((y₁ + c • y₂ : Lp ℂ 2 μ) : E → ℂ) =ᵐ[μ] 𝓕 (S.indicator (u₁ + c • u₂)) := by
    filter_upwards [Lp.coeFn_add y₁ (c • y₂), Lp.coeFn_smul c y₂,
      (hiso u₁ hu₁₁ hu₁₂).1.coeFn_toLp, (hiso u₂ hu₂₁ hu₂₂).1.coeFn_toLp]
      with ζ hadd hsm hy₁ hy₂
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hy₁, hy₂, hfour]; rfl
  have hx_ae : ((x₁ + c • x₂ : Lp ℂ 2 (volume.restrict S)) : E → ℂ) =ᵐ[volume.restrict S]
      u₁ + c • u₂ := by
    filter_upwards [Lp.coeFn_add x₁ (c • x₂), Lp.coeFn_smul c x₂,
      hu₁₂.coeFn_toLp, hu₂₂.coeFn_toLp] with z hadd hsm hx₁ hx₂
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hx₁, hx₂]; rfl
  rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral,
    integral_congr_ae (hy_ae.mono fun ζ hζ ↦ by rw [hζ]),
    integral_congr_ae (hx_ae.mono fun z hz ↦ by rw [hz])]
  exact (hiso (u₁ + c • u₂) (hu₁₁.add (hu₂₁.smul c)) (hu₁₂.add (hu₂₂.const_smul c))).2

/-- Polarization identity for the Fourier indicator map whenever `f ↦ 𝓕 (S.indicator f)` is
$L^2$-isometric into `L^2(μ)`. -/
theorem inner_fourier_indicator_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : Set E} (hS : MeasurableSet S) {μ : Measure E}
    (hiso : ∀ u : E → ℂ, IntegrableOn u S volume → MemLp u 2 (volume.restrict S) →
      MemLp (𝓕 (S.indicator u)) 2 μ ∧
        ∫ ζ, ‖𝓕 (S.indicator u) ζ‖ ^ 2 ∂μ = ∫ z in S, ‖u z‖ ^ 2 ∂volume)
    {u₁ u₂ : E → ℂ} (hu₁₁ : IntegrableOn u₁ S volume) (hu₁₂ : MemLp u₁ 2 (volume.restrict S))
    (hu₂₁ : IntegrableOn u₂ S volume) (hu₂₂ : MemLp u₂ 2 (volume.restrict S)) :
    ∫ ζ, star (𝓕 (S.indicator u₁) ζ) * 𝓕 (S.indicator u₂) ζ ∂μ =
      ∫ z in S, star (u₁ z) * u₂ z ∂volume := by
  let y₁ : Lp ℂ 2 μ := (hiso u₁ hu₁₁ hu₁₂).1.toLp (𝓕 (S.indicator u₁))
  let y₂ : Lp ℂ 2 μ := (hiso u₂ hu₂₁ hu₂₂).1.toLp (𝓕 (S.indicator u₂))
  let x₁ : Lp ℂ 2 (volume.restrict S) := hu₁₂.toLp u₁
  let x₂ : Lp ℂ 2 (volume.restrict S) := hu₂₂.toLp u₂
  have hnorm_c : ∀ c : ℂ, ‖y₁ + c • y₂‖ ^ 2 = ‖x₁ + c • x₂‖ ^ 2 :=
    inner_fourier_indicator_norm_sq_add_smul hS hiso hu₁₁ hu₁₂ hu₂₁ hu₂₂
  have hinner : ⟪y₁, y₂⟫_ℂ = ⟪x₁, x₂⟫_ℂ := by
    rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
    have hp1 : (Complex.ofReal ‖y₁ + y₂‖) ^ 2 = (Complex.ofReal ‖x₁ + x₂‖) ^ 2 := by
      exact_mod_cast (by simpa using hnorm_c 1)
    have hm1 : (Complex.ofReal ‖y₁ - y₂‖) ^ 2 = (Complex.ofReal ‖x₁ - x₂‖) ^ 2 := by
      exact_mod_cast (by simpa [← sub_eq_add_neg] using hnorm_c (-1))
    have hmi : (Complex.ofReal ‖y₁ - Complex.I • y₂‖) ^ 2 =
        (Complex.ofReal ‖x₁ - Complex.I • x₂‖) ^ 2 := by
      exact_mod_cast (by simpa [← sub_eq_add_neg] using hnorm_c (-Complex.I))
    have hpi : (Complex.ofReal ‖y₁ + Complex.I • y₂‖) ^ 2 =
        (Complex.ofReal ‖x₁ + Complex.I • x₂‖) ^ 2 := by
      exact_mod_cast hnorm_c Complex.I
    change (Complex.ofReal ‖y₁ + y₂‖ ^ 2 - Complex.ofReal ‖y₁ - y₂‖ ^ 2 +
        (Complex.ofReal ‖y₁ - Complex.I • y₂‖ ^ 2 -
          Complex.ofReal ‖y₁ + Complex.I • y₂‖ ^ 2) * Complex.I) / 4 =
      (Complex.ofReal ‖x₁ + x₂‖ ^ 2 - Complex.ofReal ‖x₁ - x₂‖ ^ 2 +
        (Complex.ofReal ‖x₁ - Complex.I • x₂‖ ^ 2 -
          Complex.ofReal ‖x₁ + Complex.I • x₂‖ ^ 2) * Complex.I) / 4
    rw [hp1, hm1, hmi, hpi]
  rw [L2.inner_def, L2.inner_def] at hinner
  have hy_in : (fun ζ ↦ ⟪(y₁ : E → ℂ) ζ, (y₂ : E → ℂ) ζ⟫_ℂ) =ᵐ[μ]
      fun ζ ↦ star (𝓕 (S.indicator u₁) ζ) * 𝓕 (S.indicator u₂) ζ := by
    filter_upwards [(hiso u₁ hu₁₁ hu₁₂).1.coeFn_toLp,
      (hiso u₂ hu₂₁ hu₂₂).1.coeFn_toLp] with ζ h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply, mul_comm, Complex.star_def]
  have hx_in : (fun z ↦ ⟪(x₁ : E → ℂ) z, (x₂ : E → ℂ) z⟫_ℂ) =ᵐ[volume.restrict S]
      fun z ↦ star (u₁ z) * u₂ z := by
    filter_upwards [hu₁₂.coeFn_toLp, hu₂₂.coeFn_toLp] with z h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply, mul_comm, Complex.star_def]
  rwa [integral_congr_ae hy_in, integral_congr_ae hx_in] at hinner

private instance instSFiniteDiracCombZLattice (d₁ : ℕ) :
    SFinite (diracComb (Set.range (zLatticeVec (d := d₁)))) := by
  have : Countable (Set.range (zLatticeVec (d := d₁))) := (Set.countable_range _).to_subtype
  rw [diracComb_def]; infer_instance

private lemma integral_sublatticePairMeasure_one {d₁ d₂ : ℕ}
    {H : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ}
    (hH : Integrable H (sublatticePairMeasure d₁ d₂ 1)) :
    ∫ ζ, H ζ ∂(sublatticePairMeasure d₁ d₂ 1) =
      ∑' k : Fin d₁ → ℤ,
        ∫ η, H ((splitEuclideanEquiv d₁ d₂).symm (zLatticeVec k, η)) ∂volume := by
  let e := splitEuclideanEquiv d₁ d₂
  let μ₁ := diracComb (Set.range (zLatticeVec (d := d₁)))
  have he_emb : MeasurableEmbedding (e.symm :
      EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
    (splitEuclideanMeasurableEquiv d₁ d₂).symm.measurableEmbedding
  have hH_map : Integrable H (Measure.map e.symm (μ₁.prod volume)) := by
    simpa [sublatticePairMeasure_def, matrixTransposeActionMeasure_one, e, μ₁] using hH
  have hH_prod : Integrable (H ∘ e.symm) (μ₁.prod volume) :=
    he_emb.integrable_map_iff.mp hH_map
  have hcomp : (fun p ↦ H (e.symm p)) = H ∘ e.symm := rfl
  rw [sublatticePairMeasure_def, matrixTransposeActionMeasure_one,
    he_emb.integral_map, hcomp, integral_prod (H ∘ e.symm) hH_prod,
    hH_prod.integral_prod_left.integral_diracComb]
  let eqv : (Fin d₁ → ℤ) ≃ Set.range (zLatticeVec (d := d₁)) :=
    Equiv.ofInjective _ (zLatticeVec_injective d₁)
  rw [← eqv.tsum_eq]; rfl

/-- If almost every $\mathbb{R}^{d_1}$-fiber slice of $S$ satisfies the $\mathbb{Z}^{d_1}$-Parseval
identity, then $u \mapsto \widehat{\mathbf{1}_S u}$ is an isometry from
$L^1(S) \cap L^2(S)$ into $L^2(\mu(I_{d_1 + d_2}))$. -/
theorem parseval_sublattice_of_fiber_parseval {d₁ d₂ : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))} (hS : MeasurableSet S)
    (hfib : ∀ᵐ y ∂volume, ∀ (φ : EuclideanSpace ℝ (Fin d₁) → ℂ), Measurable φ →
      IntegrableOn φ (sublatticeFiberSlice d₁ d₂ S y) volume →
      MemLp φ 2 (volume.restrict (sublatticeFiberSlice d₁ d₂ S y)) →
      (∑' k : Fin d₁ → ℤ,
        ‖𝓕 ((sublatticeFiberSlice d₁ d₂ S y).indicator φ) (zLatticeVec k)‖ₑ ^ (2 : ℝ)) =
      ∫⁻ x, ‖(sublatticeFiberSlice d₁ d₂ S y).indicator φ x‖ₑ ^ (2 : ℝ) ∂volume)
    {u : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ} (hu_meas : Measurable u)
    (hu₁ : IntegrableOn u S volume) (hu₂ : MemLp u 2 (volume.restrict S)) :
    MemLp (𝓕 (S.indicator u)) 2 (sublatticePairMeasure d₁ d₂ 1) ∧
      ∫ ζ, ‖𝓕 (S.indicator u) ζ‖ ^ 2 ∂(sublatticePairMeasure d₁ d₂ 1) =
        ∫ z in S, ‖u z‖ ^ 2 ∂volume := by
  let e := splitEuclideanEquiv d₁ d₂
  let e_m := splitEuclideanMeasurableEquiv d₁ d₂
  have hmp : MeasurePreserving e_m.symm (volume.prod volume) volume :=
    measurePreserving_splitEuclideanEquiv_symm d₁ d₂
  let μ := sublatticePairMeasure d₁ d₂ 1
  have hdom_eq : ∫⁻ z in S, ‖u z‖ₑ ^ (2 : ℝ) ∂volume =
      ∫⁻ y, ∫⁻ x, ‖S.indicator u (e.symm (x, y))‖ₑ ^ (2 : ℝ) ∂volume ∂volume := by
    have hind_sq : S.indicator (fun z ↦ ‖u z‖ₑ ^ (2 : ℝ)) =
        fun z ↦ ‖S.indicator u z‖ₑ ^ (2 : ℝ) := by ext z; by_cases hzS : z ∈ S <;> simp [hzS]
    have hmeas_z : AEMeasurable (fun z ↦ ‖S.indicator u z‖ₑ ^ (2 : ℝ)) volume :=
      (hu_meas.indicator hS).eNorm.pow_const _ |>.aemeasurable
    have hmeas_ind : AEMeasurable (fun p ↦ ‖S.indicator u (e_m.symm p)‖ₑ ^ (2 : ℝ))
        (volume.prod volume) :=
      ((hu_meas.indicator hS).comp e_m.symm.measurable).eNorm.pow_const _ |>.aemeasurable
    rw [← lintegral_indicator hS, hind_sq, ← hmp.lintegral_comp' hmeas_z]
    exact lintegral_prod_symm _ hmeas_ind
  have hdom_fin : ∫⁻ z in S, ‖u z‖ₑ ^ (2 : ℝ) ∂volume < ⊤ :=
    (lintegral_enorm_sq_eq_ofReal_integral_sq hu₂).trans_lt ENNReal.ofReal_lt_top
  have hF_int : Integrable (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      S.indicator u (e.symm p)) (volume.prod volume) :=
    (measurePreserving_splitEuclideanEquiv_symm d₁ d₂).integrable_comp_of_integrable
      (hu₁.integrable_indicator hS)
  have hF_sq : Integrable (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      ‖S.indicator u (e.symm p)‖ ^ 2) (volume.prod volume) :=
    (measurePreserving_splitEuclideanEquiv_symm d₁ d₂).integrable_comp_of_integrable
      ((memLp_two_iff_integrable_sq_norm
        ((hu₁.integrable_indicator hS).aestronglyMeasurable)).mp
          ((memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr hu₂))
  have hfiber_id : ∀ᵐ y ∂volume,
      (∑' k : Fin d₁ → ℤ, ‖fiberFourier d₁ d₂ S u k y‖ₑ ^ (2 : ℝ)) =
        ∫⁻ x, ‖S.indicator u (e.symm (x, y))‖ₑ ^ (2 : ℝ) ∂volume := by
    filter_upwards [hfib, hF_int.prod_left_ae, hF_sq.prod_left_ae] with y hy hy₁ hy₂
    let φ : EuclideanSpace ℝ (Fin d₁) → ℂ := fun x ↦ u (e.symm (x, y))
    have hφ_meas : Measurable φ :=
      hu_meas.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const)).measurable
    have hφ_ind : (sublatticeFiberSlice d₁ d₂ S y).indicator φ =
        fun x ↦ S.indicator u (e.symm (x, y)) := by
      ext x; by_cases hx : (splitEuclideanEquiv d₁ d₂).symm (x, y) ∈ S <;> simp [φ, e, hx]
    have hφ₁ : IntegrableOn φ (sublatticeFiberSlice d₁ d₂ S y) volume := by
      rw [← integrable_indicator_iff (measurableSet_fiberSlice hS y), hφ_ind]; exact hy₁
    have hφ₂ : MemLp φ 2 (volume.restrict (sublatticeFiberSlice d₁ d₂ S y)) := by
      rw [← memLp_indicator_iff_restrict (measurableSet_fiberSlice hS y).nullMeasurableSet,
        hφ_ind]
      exact (memLp_two_iff_integrable_sq_norm hy₁.aestronglyMeasurable).mpr hy₂
    have hfour_y : ∀ k : Fin d₁ → ℤ, 𝓕 ((sublatticeFiberSlice d₁ d₂ S y).indicator φ)
        (zLatticeVec k) = fiberFourier d₁ d₂ S u k y := fun k ↦ by
      rw [hφ_ind, Real.fourier_eq']; rfl
    have hy' := hy φ hφ_meas hφ₁ hφ₂
    simp_rw [hfour_y, hφ_ind] at hy'; exact hy'
  have hff_mem : ∀ k : Fin d₁ → ℤ, MemLp (fiberFourier d₁ d₂ S u k) 2 volume := fun k ↦ by
    refine (memLp_two_and_integral_sq_of_lintegral_enorm_sq
      (fiberFourier_integrable_and_fourier hS hu₁ k).1.aestronglyMeasurable ?_).1
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hdom_eq ▸ hdom_fin)
    filter_upwards [hfiber_id] with y hy; exact (le_tsum _ k).trans_eq hy
  have hfour_cont : Continuous (𝓕 (S.indicator u)) :=
    (hu₁.integrable_indicator hS).continuous_fourier
  have htot_enorm : ∫⁻ ζ, ‖𝓕 (S.indicator u) ζ‖ₑ ^ (2 : ℝ) ∂μ =
      ∫⁻ z in S, ‖u z‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [lintegral_norm_sq_sublatticePairMeasure_one hfour_cont.measurable]
    have hterm : ∀ k : Fin d₁ → ℤ,
        ∫⁻ η, ‖𝓕 (S.indicator u) (e.symm (zLatticeVec k, η))‖ₑ ^ (2 : ℝ) ∂volume =
          ∫⁻ y, ‖fiberFourier d₁ d₂ S u k y‖ₑ ^ (2 : ℝ) ∂volume := fun k ↦ by
      have h1 : (fun η ↦ ‖𝓕 (S.indicator u) (e.symm (zLatticeVec k, η))‖ₑ ^ (2 : ℝ)) =
          fun η ↦ ‖𝓕 (fiberFourier d₁ d₂ S u k) η‖ₑ ^ (2 : ℝ) := funext fun η ↦ by
        rw [(fiberFourier_integrable_and_fourier hS hu₁ k).2 η]
      rw [h1]
      have hpl := hasSpectralPairMeasure_univ.integral_norm_fourier_sq
        (integrableOn_univ.mpr (fiberFourier_integrable_and_fourier hS hu₁ k).1)
        (Measure.restrict_univ ▸ hff_mem k)
      rw [Set.indicator_univ, Measure.restrict_univ] at hpl
      have hmem_f := hasSpectralPairMeasure_univ.memLp_fourier
        (integrableOn_univ.mpr (fiberFourier_integrable_and_fourier hS hu₁ k).1)
        (Measure.restrict_univ ▸ hff_mem k)
      rw [Set.indicator_univ] at hmem_f
      rw [lintegral_enorm_sq_eq_ofReal_integral_sq hmem_f,
        lintegral_enorm_sq_eq_ofReal_integral_sq (hff_mem k), hpl]
    rw [tsum_congr hterm]
    have hmeas_ff : ∀ k : Fin d₁ → ℤ,
        AEMeasurable (fun y ↦ ‖fiberFourier d₁ d₂ S u k y‖ₑ ^ (2 : ℝ)) volume := fun k ↦
      (fiberFourier_integrable_and_fourier hS hu₁ k).1.aestronglyMeasurable.eNorm.pow_const _
    rw [← lintegral_tsum hmeas_ff, lintegral_congr_ae hfiber_id, ← hdom_eq]
  obtain ⟨hmem_u, hint_u⟩ := memLp_two_and_integral_sq_of_lintegral_enorm_sq
    hfour_cont.aestronglyMeasurable (htot_enorm.trans_lt hdom_fin)
  rw [htot_enorm, lintegral_enorm_sq_eq_ofReal_integral_sq hu₂,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hint_u
  exact ⟨hmem_u, hint_u⟩

/-- Any Borel set $S \subseteq \mathbb{R}^d$ whose $\mathbb{Z}^d$-translates are pairwise
almost disjoint satisfies the $\mathbb{Z}^d$-Parseval identity on $L^1(S) \cap L^2(S)$. -/
theorem parseval_zLattice_of_pairwise_aedisjoint {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hdisj : ∀ k₁ k₂ : Fin d → ℤ, k₁ ≠ k₂ →
      volume ((zLatticeVec k₁ +ᵥ S) ∩ (zLatticeVec k₂ +ᵥ S)) = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ_meas : Measurable φ)
    (hφ₁ : IntegrableOn φ S volume) (hφ₂ : MemLp φ 2 (volume.restrict S)) :
    (∑' m : Fin d → ℤ, ‖𝓕 (S.indicator φ) (zLatticeVec m)‖ₑ ^ (2 : ℝ)) =
      ∫⁻ x, ‖S.indicator φ x‖ₑ ^ (2 : ℝ) ∂volume := by
  let Φ : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ↦ ∑' k : Fin d → ℤ, S.indicator φ (x - zLatticeVec k)
  have hae_atMostOne : ∀ᵐ x ∂volume, ∀ k₁ k₂ : Fin d → ℤ,
      x - zLatticeVec k₁ ∈ S → x - zLatticeVec k₂ ∈ S → k₁ = k₂ := by
    rw [ae_all_iff]; intro k₁; rw [ae_all_iff]; intro k₂
    by_cases hne : k₁ = k₂
    · exact ae_of_all volume fun _ _ _ ↦ hne
    · filter_upwards [compl_mem_ae_iff.mpr (hdisj k₁ k₂ hne)] with x hx h1 h2
      exfalso; apply hx
      refine ⟨?_, ?_⟩ <;> rwa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  have hae_pt : ∀ᵐ x ∂volume,
      (Summable fun k : Fin d → ℤ ↦ S.indicator φ (x - zLatticeVec k)) ∧
      ‖Φ x‖ₑ = (∑' k : Fin d → ℤ, ‖S.indicator φ (x - zLatticeVec k)‖ₑ) ∧
      ‖Φ x‖ₑ ^ (2 : ℝ) = ∑' k : Fin d → ℤ, ‖S.indicator φ (x - zLatticeVec k)‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hae_atMostOne] with x hx
    by_cases hex : ∃ k₀ : Fin d → ℤ, x - zLatticeVec k₀ ∈ S
    · obtain ⟨k₀, hk₀⟩ := hex
      have hnot : ∀ k ≠ k₀, x - zLatticeVec k ∉ S := fun k hk hm ↦ hk (hx k k₀ hm hk₀)
      have hite : (fun k : Fin d → ℤ ↦ S.indicator φ (x - zLatticeVec k)) =
          fun k ↦ if k = k₀ then φ (x - zLatticeVec k₀) else 0 := funext fun k ↦ by
        by_cases hk : k = k₀
        · subst hk; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Set.indicator_of_mem hk₀]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), Set.indicator_of_notMem (hnot k hk)]
      have hΦ : Φ x = φ (x - zLatticeVec k₀) := by dsimp only [Φ]; rw [hite, tsum_ite_eq]
      refine ⟨hite ▸ (hasSum_ite_eq k₀ _).summable, ?_, ?_⟩
      · rw [hΦ, tsum_eq_single k₀ (fun k (hk : k ≠ k₀) ↦ by
          rw [Set.indicator_of_notMem (hnot k hk), eNorm_zero]), Set.indicator_of_mem hk₀]
      · rw [hΦ, tsum_eq_single k₀ (fun k (hk : k ≠ k₀) ↦ by
          rw [Set.indicator_of_notMem (hnot k hk), eNorm_zero]; norm_num),
          Set.indicator_of_mem hk₀]
    · push Not at hex
      have h0 : ∀ k : Fin d → ℤ, S.indicator φ (x - zLatticeVec k) = 0 :=
        fun k ↦ Set.indicator_of_notMem (hex k) φ
      have hΦ : Φ x = 0 := by simp [Φ, h0]
      refine ⟨(funext h0 : (fun k ↦ S.indicator φ (x - zLatticeVec k)) = 0) ▸ summable_zero,
        by simp [hΦ, h0], by simp [hΦ, h0]⟩
  have hΦ_meas : AEStronglyMeasurable Φ volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (s : Finset (Fin d → ℤ)) x ↦ ∑ k ∈ s, S.indicator φ (x - zLatticeVec k))
      (fun s ↦ by
        rw [show (fun x ↦ ∑ k ∈ s, S.indicator φ (x - zLatticeVec k)) =
            ∑ k ∈ s, fun x ↦ S.indicator φ (x - zLatticeVec k) from by ext x; simp]
        exact Finset.aestronglyMeasurable_sum s fun k _ ↦
          ((hφ_meas.indicator hS).comp (measurable_id.sub_const _)).aestronglyMeasurable)
      (hae_pt.mono fun _ ⟨hsumm, _⟩ ↦ hsumm.hasSum)
  let e_dom : (Fin d → ℤ) ≃ zLattice d := (Equiv.neg (Fin d → ℤ)).trans (zLatticeEquiv d)
  have hfund_lint : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
      (∑' k : Fin d → ℤ, ∫⁻ x in unitCubeIco d, g (x - zLatticeVec k) ∂volume) =
        ∫⁻ y, g y ∂volume := fun g ↦ by
    have hshift : ∀ k : Fin d → ℤ, ∫⁻ x in unitCubeIco d, g (x - zLatticeVec k) ∂volume =
        ∫⁻ y in zLatticeVec (-k) +ᵥ unitCubeIco d, g y ∂volume := fun k ↦ by
      rw [vadd_neg_unitCubeIco_eq_image_sub]
      exact (measurePreserving_sub_right volume (zLatticeVec k)).setLIntegral_comp_emb
        (measurableEmbedding_subRight (zLatticeVec k)) g (unitCubeIco d)
    simp_rw [hshift]
    have hfund := (isAddFundamentalDomain_unitCubeIco d).lintegral_eq_tsum g
    rw [← e_dom.tsum_eq] at hfund; exact hfund.symm
  have hΦ_int : IntegrableOn Φ (unitCubeIco d) volume := by
    refine ⟨hΦ_meas.restrict, ?_⟩
    change ∫⁻ x in unitCubeIco d, ‖Φ x‖ₑ ∂volume < ⊤
    have hae_e : ∀ᵐ x ∂volume.restrict (unitCubeIco d), ‖Φ x‖ₑ =
        ∑' k : Fin d → ℤ, ‖S.indicator φ (x - zLatticeVec k)‖ₑ :=
      ae_restrict_of_ae (hae_pt.mono fun _ ⟨_, he, _⟩ ↦ he)
    have hts :
        (∫⁻ x in unitCubeIco d, ∑' k : Fin d → ℤ, ‖S.indicator φ (x - zLatticeVec k)‖ₑ ∂volume) =
        ∑' k : Fin d → ℤ, ∫⁻ x in unitCubeIco d, ‖S.indicator φ (x - zLatticeVec k)‖ₑ ∂volume :=
      lintegral_tsum fun k ↦
        ((hφ_meas.indicator hS).comp (measurable_id.sub_const _)).eNorm.aemeasurable.restrict
    rw [lintegral_congr_ae hae_e, hts, hfund_lint (fun y ↦ ‖S.indicator φ y‖ₑ)]
    exact (hφ₁.integrable_indicator hS).2
  have hΦ_enorm_sq : (∫⁻ x in unitCubeIco d, ‖Φ x‖ₑ ^ (2 : ℝ) ∂volume) =
      ∫⁻ x, ‖S.indicator φ x‖ₑ ^ (2 : ℝ) ∂volume := by
    have hae_sq : ∀ᵐ x ∂volume.restrict (unitCubeIco d),
        ‖Φ x‖ₑ ^ (2 : ℝ) = ∑' k : Fin d → ℤ, ‖S.indicator φ (x - zLatticeVec k)‖ₑ ^ (2 : ℝ) :=
      ae_restrict_of_ae (hae_pt.mono fun _ ⟨_, _, hsq⟩ ↦ hsq)
    have hts : (∫⁻ x in unitCubeIco d,
          ∑' k : Fin d → ℤ, ‖S.indicator φ (x - zLatticeVec k)‖ₑ ^ (2 : ℝ) ∂volume) =
        ∑' k : Fin d → ℤ,
          ∫⁻ x in unitCubeIco d, ‖S.indicator φ (x - zLatticeVec k)‖ₑ ^ (2 : ℝ) ∂volume :=
      lintegral_tsum fun k ↦ (((hφ_meas.indicator hS).comp
        (measurable_id.sub_const _)).eNorm.pow_const _).aemeasurable.restrict
    rw [lintegral_congr_ae hae_sq, hts, hfund_lint (fun y ↦ ‖S.indicator φ y‖ₑ ^ (2 : ℝ))]
  have hind_mem : MemLp (S.indicator φ) 2 volume :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr hφ₂
  have hΦ_mem : MemLp Φ 2 (volume.restrict (unitCubeIco d)) := by
    refine (memLp_two_and_integral_sq_of_lintegral_enorm_sq hΦ_meas.restrict ?_).1
    rw [hΦ_enorm_sq]
    exact (lintegral_enorm_sq_eq_ofReal_integral_sq hind_mem).trans_lt ENNReal.ofReal_lt_top
  have hfour_m : ∀ m : Fin d → ℤ,
      𝓕 ((unitCubeIco d).indicator Φ) (zLatticeVec m) = 𝓕 (S.indicator φ) (zLatticeVec m) := by
    intro m
    let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦
      Complex.exp ((↑(-2 * Real.pi * ⟪y, zLatticeVec m⟫_ℝ) * Complex.I)) * S.indicator φ y
    have hψ_meas : Measurable ψ :=
      (Continuous.measurable (by fun_prop)).mul (hφ_meas.indicator hS)
    have hψ_int : Integrable ψ volume :=
      (hφ₁.integrable_indicator hS).mono hψ_meas.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hψ_sum_lint :
        (∑' k : Fin d → ℤ, ∫⁻ x in unitCubeIco d, ‖ψ (x - zLatticeVec k)‖ₑ ∂volume) ≠ ⊤ := by
      rw [hfund_lint (fun y ↦ ‖ψ y‖ₑ)]; exact hψ_int.2.ne
    have htsum_int :
        ∫ x in unitCubeIco d, ∑' k : Fin d → ℤ, ψ (x - zLatticeVec k) ∂volume =
          ∫ y, ψ y ∂volume := by
      rw [integral_tsum (f := fun k x ↦ ψ (x - zLatticeVec k))
        (fun k ↦
          (hψ_meas.comp (measurable_sub_const (zLatticeVec k))).aestronglyMeasurable.restrict)
        hψ_sum_lint]
      have hshift : ∀ k : Fin d → ℤ,
          ∫ x in unitCubeIco d, ψ (x - zLatticeVec k) ∂volume =
            ∫ y in zLatticeVec (-k) +ᵥ unitCubeIco d, ψ y ∂volume := fun k ↦ by
        rw [vadd_neg_unitCubeIco_eq_image_sub]
        exact ((measurePreserving_sub_right volume (zLatticeVec k)).setIntegral_image_emb
          (measurableEmbedding_subRight (zLatticeVec k)) ψ (unitCubeIco d)).symm
      simp_rw [hshift]
      have hfund := (isAddFundamentalDomain_unitCubeIco d).integral_eq_tsum ψ hψ_int
      rw [← e_dom.tsum_eq] at hfund; exact hfund.symm
    have hind_mul : (fun v ↦
        Complex.exp ((↑(-2 * Real.pi * ⟪v, zLatticeVec m⟫_ℝ) * Complex.I)) •
          (unitCubeIco d).indicator Φ v) =
        (unitCubeIco d).indicator (fun v ↦
          Complex.exp ((↑(-2 * Real.pi * ⟪v, zLatticeVec m⟫_ℝ) * Complex.I)) • Φ v) := by
      ext v; by_cases hv : v ∈ unitCubeIco d <;> simp [hv]
    rw [Real.fourier_eq', hind_mul, integral_indicator (measurableSet_unitCubeIco d)]
    have hae_integrand :
        (fun x ↦ Complex.exp ((↑(-2 * Real.pi * ⟪x, zLatticeVec m⟫_ℝ) * Complex.I)) • Φ x)
          =ᵐ[volume.restrict (unitCubeIco d)]
        fun x ↦ ∑' k : Fin d → ℤ, ψ (x - zLatticeVec k) := by
      filter_upwards [ae_restrict_of_ae hae_pt] with x ⟨hsumm, _⟩
      rw [smul_eq_mul, mul_comm, ← hsumm.tsum_mul_right]
      refine tsum_congr fun k ↦ ?_
      dsimp only [ψ]; rw [mul_comm]; congr 1
      have hinner : ⟪x, zLatticeVec m⟫_ℝ =
          ⟪x - zLatticeVec k, zLatticeVec m⟫_ℝ + ∑ i : Fin d, (k i : ℝ) * (m i : ℝ) := by
        rw [sub_eq_add_neg, inner_add_left, inner_neg_left]
        simp [PiLp.inner_apply, zLatticeVec_apply, mul_comm]
      rw [hinner, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
      have hexp1 : Complex.exp
          ((↑(-2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * (m i : ℝ)) * Complex.I)) = 1 := by
        rw [show (↑(-2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * (m i : ℝ)) * Complex.I) =
          (((-(∑ i : Fin d, k i * m i) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) by
            push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp1, mul_one]
    rw [integral_congr_ae hae_integrand, htsum_int, Real.fourier_eq']
    rfl
  have hunit_spec := hasSpectralPairMeasure_unitCubeIco_diracComb d
  have hmem_comb := hunit_spec.memLp_fourier hΦ_int hΦ_mem
  have hsq_comb := hunit_spec.integral_norm_fourier_sq hΦ_int hΦ_mem
  rw [integral_norm_sq_diracComb (Set.countable_range _)] at hsq_comb
  let eqv : (Fin d → ℤ) ≃ Set.range (zLatticeVec (d := d)) :=
    Equiv.ofInjective _ (zLatticeVec_injective d)
  rw [← eqv.tsum_eq] at hsq_comb
  have hsumm : Summable fun m : Fin d → ℤ ↦ ‖𝓕 (S.indicator φ) (zLatticeVec m)‖ ^ 2 := by
    have hs0 := (memLp_two_diracComb_iff (Set.countable_range _)).mp hmem_comb
    rw [← eqv.summable_iff] at hs0
    exact hs0.congr fun m ↦ by simp [eqv, hfour_m m]
  have hsum_real :
      (∑' m : Fin d → ℤ, ‖𝓕 (S.indicator φ) (zLatticeVec m)‖ ^ 2) =
        ∫ x, ‖S.indicator φ x‖ ^ 2 ∂volume := by
    have hL : (∑' m : Fin d → ℤ, ‖𝓕 (S.indicator φ) (zLatticeVec m)‖ ^ 2) =
        ∫ x in unitCubeIco d, ‖Φ x‖ ^ 2 ∂volume := by
      simpa [eqv, hfour_m] using hsq_comb
    have hR : ∫ x in unitCubeIco d, ‖Φ x‖ ^ 2 ∂volume = ∫ x, ‖S.indicator φ x‖ ^ 2 ∂volume := by
      rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
        ← lintegral_enorm_sq_eq_ofReal_integral_sq hΦ_mem, hΦ_enorm_sq,
        lintegral_enorm_sq_eq_ofReal_integral_sq hind_mem,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hL.trans hR
  have hof := congrArg ENNReal.ofReal hsum_real
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm] at hof
  rw [lintegral_enorm_sq_eq_ofReal_integral_sq hind_mem]
  simpa [enorm_sq_eq_ofReal_norm_sq] using hof

/-- Any Borel set $S \subseteq \mathbb{R}^{d_1 + d_2}$ whose $\mathbb{Z}^{d_1}$-fiber translates
are almost everywhere pairwise almost disjoint satisfies the sublattice Parseval identity for
`sublatticePairMeasure d₁ d₂ 1`. -/
theorem parseval_sublattice_of_aedisjoint {d₁ d₂ : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))} (hS : MeasurableSet S)
    (hfib : ∀ᵐ y ∂volume, ∀ k₁ k₂ : Fin d₁ → ℤ, k₁ ≠ k₂ →
      volume ((zLatticeVec k₁ +ᵥ sublatticeFiberSlice d₁ d₂ S y) ∩
        (zLatticeVec k₂ +ᵥ sublatticeFiberSlice d₁ d₂ S y)) = 0)
    {u : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ}
    (hu₁ : IntegrableOn u S volume) (hu₂ : MemLp u 2 (volume.restrict S)) :
    MemLp (𝓕 (S.indicator u)) 2 (sublatticePairMeasure d₁ d₂ 1) ∧
      ∫ ζ, ‖𝓕 (S.indicator u) ζ‖ ^ 2 ∂(sublatticePairMeasure d₁ d₂ 1) =
        ∫ z in S, ‖u z‖ ^ 2 ∂volume := by
  let u₀ : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ :=
    (hu₁.integrable_indicator hS).aestronglyMeasurable.mk (S.indicator u)
  have hu₀_meas : Measurable u₀ :=
    (hu₁.integrable_indicator hS).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae_ind : S.indicator u =ᵐ[volume] S.indicator u₀ := by
    filter_upwards [(hu₁.integrable_indicator hS).aestronglyMeasurable.ae_eq_mk] with z hz
    by_cases hzS : z ∈ S
    · simp only [Set.indicator_of_mem hzS] at hz ⊢; exact hz
    · simp only [Set.indicator_of_notMem hzS]
  have hu₀₁ : IntegrableOn u₀ S volume :=
    (integrable_indicator_iff hS).mp ((hu₁.integrable_indicator hS).congr hae_ind)
  have hu₀₂ : MemLp u₀ 2 (volume.restrict S) :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).mp
      (((memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr hu₂).ae_eq hae_ind)
  have hfour_eq : 𝓕 (S.indicator u) = 𝓕 (S.indicator u₀) :=
    funext fun ξ ↦ Real.fourier_congr_ae hae_ind ξ
  have hdom_eq : ∫ z in S, ‖u z‖ ^ 2 ∂volume = ∫ z in S, ‖u₀ z‖ ^ 2 ∂volume := by
    rw [← integral_indicator hS, ← integral_indicator hS]
    refine integral_congr_ae (hae_ind.mono fun z hz ↦ ?_)
    by_cases hzS : z ∈ S
    · simp only [Set.indicator_of_mem hzS] at hz ⊢; rw [hz]
    · simp only [Set.indicator_of_notMem hzS]
  rw [hfour_eq, hdom_eq]
  refine parseval_sublattice_of_fiber_parseval hS ?_ hu₀_meas hu₀₁ hu₀₂
  filter_upwards [hfib] with y hy φ hφ_meas hφ₁ hφ₂
  exact parseval_zLattice_of_pairwise_aedisjoint (measurableSet_fiberSlice hS y) hy
    hφ_meas hφ₁ hφ₂

private lemma fiberChar_integrableOn_and_memLp {d₁ d₂ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))} (hΩ : MeasurableSet Ω)
    (hae_vol : ∀ᵐ y ∂volume, volume (sublatticeFiberSlice d₁ d₂ Ω y) = 1)
    (k₀ : Fin d₁ → ℤ) (G : 𝓢(EuclideanSpace ℝ (Fin d₂), ℂ)) :
    let e := splitEuclideanEquiv d₁ d₂
    let f : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ :=
      fun z ↦ (𝓕⁻ G) (e z).2 * posExpChar (zLatticeVec k₀) (e z).1
    IntegrableOn f Ω volume ∧ MemLp f 2 (volume.restrict Ω) := by
  intro e f
  let e_m := splitEuclideanMeasurableEquiv d₁ d₂
  have hmp : MeasurePreserving e_m.symm (volume.prod volume) volume :=
    measurePreserving_splitEuclideanEquiv_symm d₁ d₂
  let G_inv : 𝓢(EuclideanSpace ℝ (Fin d₂), ℂ) := 𝓕⁻ G
  let g : EuclideanSpace ℝ (Fin d₂) → ℂ := ⇑G_inv
  have hf_cont : Continuous f :=
    (G_inv.continuous.comp (continuous_snd.comp e.continuous)).mul
      ((continuous_posExpChar (zLatticeVec k₀)).comp (continuous_fst.comp e.continuous))
  have hfib_lint : ∀ p : ℝ, 0 < p →
      (fun y ↦ ∫⁻ x, ‖Ω.indicator f (e.symm (x, y))‖ₑ ^ p ∂volume) =ᵐ[volume]
        fun y ↦ ‖g y‖ₑ ^ p := fun p hp ↦ by
    filter_upwards [hae_vol] with y hvol1
    have hind : (fun x ↦ ‖Ω.indicator f (e.symm (x, y))‖ₑ ^ p) =
        (sublatticeFiberSlice d₁ d₂ Ω y).indicator (fun _ ↦ ‖g y‖ₑ ^ p) := by
      ext x; by_cases hx : e.symm (x, y) ∈ Ω
      · have h1 : ‖posExpChar (zLatticeVec k₀) x‖ₑ = 1 := by
          rw [← ofReal_norm, norm_posExpChar, ENNReal.ofReal_one]
        simp [f, g, G_inv, e, hx, eNorm_mul, h1]
      · simp [e, hx, ENNReal.zero_rpow_of_pos hp]
    rw [hind, lintegral_indicator_const (measurableSet_fiberSlice hΩ y), hvol1, mul_one]
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff hΩ]
    refine ⟨(hf_cont.measurable.indicator hΩ).aestronglyMeasurable, ?_⟩
    change ∫⁻ z, ‖Ω.indicator f z‖ₑ ∂volume < ⊤
    rw [← hmp.lintegral_comp' (hf_cont.measurable.indicator hΩ).eNorm.aemeasurable,
      lintegral_prod_symm
        (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
          ‖Ω.indicator f (e_m.symm p)‖ₑ)
        (((hf_cont.measurable.indicator hΩ).comp e_m.symm.measurable).eNorm).aemeasurable]
    have hem_eq : ∀ p, e_m.symm p = e.symm p := fun _ ↦ rfl
    simp_rw [hem_eq]
    have h1 : (fun y ↦ ∫⁻ x, ‖Ω.indicator f (e.symm (x, y))‖ₑ ∂volume) =ᵐ[volume]
        fun y ↦ ‖g y‖ₑ := by simpa using hfib_lint 1 zero_lt_one
    rw [lintegral_congr_ae h1]
    exact G_inv.integrable.2
  · refine (memLp_two_and_integral_sq_of_lintegral_enorm_sq
      hf_cont.aestronglyMeasurable.restrict ?_).1
    have hind_sq : Ω.indicator (fun z ↦ ‖f z‖ₑ ^ (2 : ℝ)) =
        fun z ↦ ‖Ω.indicator f z‖ₑ ^ (2 : ℝ) := by
      ext z; by_cases hz : z ∈ Ω <;> simp [hz]
    rw [← lintegral_indicator hΩ, hind_sq,
      ← hmp.lintegral_comp'
        ((hf_cont.measurable.indicator hΩ).eNorm.pow_const _).aemeasurable,
      lintegral_prod_symm
        (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
          ‖Ω.indicator f (e_m.symm p)‖ₑ ^ (2 : ℝ))
        (((hf_cont.measurable.indicator hΩ).comp
          e_m.symm.measurable).eNorm.pow_const _).aemeasurable]
    have hem_eq : ∀ p, e_m.symm p = e.symm p := fun _ ↦ rfl
    simp_rw [hem_eq]
    rw [lintegral_congr_ae (hfib_lint 2 (by norm_num))]
    exact (lintegral_enorm_sq_eq_ofReal_integral_sq (G_inv.memLp 2 (by norm_num))).trans_lt
      ENNReal.ofReal_lt_top

private lemma fiberFourier_fiberChar_eq_ite {d₁ d₂ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))} (hΩ : MeasurableSet Ω)
    (hae_pair : ∀ᵐ y ∂volume,
      HasSpectralPairMeasure (sublatticeFiberSlice d₁ d₂ Ω y)
        (diracComb (Set.range (zLatticeVec (d := d₁)))) ∧
      volume (sublatticeFiberSlice d₁ d₂ Ω y) = 1)
    (k₀ : Fin d₁ → ℤ) (g : EuclideanSpace ℝ (Fin d₂) → ℂ) :
    let e := splitEuclideanEquiv d₁ d₂
    let f : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ :=
      fun z ↦ g (e z).2 * posExpChar (zLatticeVec k₀) (e z).1
    ∀ᵐ y ∂volume, ∀ k : Fin d₁ → ℤ,
      fiberFourier d₁ d₂ Ω f k y = if k = k₀ then g y else 0 := by
  intro e f
  filter_upwards [hae_pair] with y ⟨hpy, hvol1⟩ k
  let S := sublatticeFiberSlice d₁ d₂ Ω y
  have hS : MeasurableSet S := measurableSet_fiberSlice hΩ y
  have hS_lt : volume S < ⊤ := by dsimp only [S]; rw [hvol1]; exact ENNReal.one_lt_top
  let I : (Fin d₁ → ℤ) → ℂ :=
    fun m ↦ 𝓕 (S.indicator (posExpChar (zLatticeVec k₀))) (zLatticeVec m)
  have hff_eq : fiberFourier d₁ d₂ Ω f k y = g y * I k := by
    dsimp only [fiberFourier, I]
    rw [Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
    by_cases hx : (splitEuclideanEquiv d₁ d₂).symm (x, y) ∈ Ω
    · have hxS : x ∈ S := hx
      simp only [f, e, ContinuousLinearEquiv.apply_symm_apply, Set.indicator_of_mem hx,
        Set.indicator_of_mem hxS, smul_eq_mul]
      ring
    · simp [S, hx]
  have hIk₀ : I k₀ = 1 := by
    dsimp only [I]
    rw [Real.fourier_eq']
    have hint1 : (fun x ↦ Complex.exp ((↑(-2 * Real.pi * ⟪x, zLatticeVec k₀⟫_ℝ) * Complex.I)) •
        S.indicator (posExpChar (zLatticeVec k₀)) x) =
        S.indicator (fun _ ↦ (1 : ℂ)) := by
      ext x; by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx, smul_eq_mul, posExpChar_eq_exp, ← Complex.exp_add]
        have hzero : (↑(-2 * Real.pi * ⟪x, zLatticeVec k₀⟫_ℝ) * Complex.I) +
            2 * Real.pi * Complex.I * (⟪zLatticeVec k₀, x⟫_ℝ : ℂ) = 0 := by
          rw [real_inner_comm]; push_cast; ring
        rw [hzero, Complex.exp_zero]
      · simp [hx]
    rw [hint1, integral_indicator hS, setIntegral_const, Measure.real_def]
    dsimp only [S]; rw [hvol1, ENNReal.toReal_one, one_smul]
  have hpos_int : IntegrableOn (posExpChar (zLatticeVec k₀)) S volume :=
    (integrableOn_const (C := (1 : ℝ)) hS_lt.ne).mono'
      (measurable_posExpChar _).aestronglyMeasurable.restrict
      (ae_of_all _ fun x ↦ by simp)
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS_lt⟩
  have hpos_mem : MemLp (posExpChar (zLatticeVec k₀)) 2 (volume.restrict S) :=
    MemLp.of_bound (measurable_posExpChar _).aestronglyMeasurable.restrict 1
      (ae_of_all _ fun x ↦ by simp)
  let eqv : (Fin d₁ → ℤ) ≃ Set.range (zLatticeVec (d := d₁)) :=
    Equiv.ofInjective _ (zLatticeVec_injective d₁)
  have hsumm : Summable fun m : Fin d₁ → ℤ ↦ ‖I m‖ ^ 2 := by
    have hs0 := (memLp_two_diracComb_iff (Set.countable_range _)).mp
      (hpy.memLp_fourier hpos_int hpos_mem)
    rw [← eqv.summable_iff] at hs0
    exact hs0.congr fun m ↦ rfl
  have hsum_one : ∑' m : Fin d₁ → ℤ, ‖I m‖ ^ 2 = 1 := by
    have hsq := hpy.integral_norm_fourier_sq hpos_int hpos_mem
    rw [integral_norm_sq_diracComb (Set.countable_range _), ← eqv.tsum_eq] at hsq
    have hrhs : ∫ x in S, ‖posExpChar (zLatticeVec k₀) x‖ ^ 2 ∂volume = 1 := by
      simp_rw [norm_posExpChar, one_pow]
      rw [setIntegral_const, Measure.real_def]
      dsimp only [S]; rw [hvol1, ENNReal.toReal_one, one_smul]
    rw [hrhs] at hsq; exact hsq
  have hI_val : I k = if k = k₀ then 1 else 0 := by
    by_cases hk : k = k₀
    · subst hk; simp [hIk₀]
    · simp only [hk, ↓reduceIte]
      have hle : ∑ m ∈ ({k₀, k} : Finset (Fin d₁ → ℤ)), ‖I m‖ ^ 2 ≤
          ∑' m : Fin d₁ → ℤ, ‖I m‖ ^ 2 :=
        hsumm.sum_le_tsum {k₀, k} (fun _ _ ↦ sq_nonneg _)
      rw [Finset.sum_pair (Ne.symm hk), hIk₀, norm_one, one_pow, hsum_one] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  rw [hff_eq, hI_val]; by_cases hk : k = k₀ <;> simp [hk]

/-- When almost every fiber slice of `Ω` has volume `1` and forms a spectral pair with
`diracComb (Set.range zLatticeVec)`, and `u ↦ 𝓕 (Ω.indicator u)` is isometric into
`L^2(sublatticePairMeasure d₁ d₂ 1)`, its range is dense in `L^2(sublatticePairMeasure d₁ d₂ 1)`. -/
theorem dense_fourier_sublatticePairMeasure_one {d₁ d₂ : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))} (hΩ : MeasurableSet Ω)
    (hae_pair : ∀ᵐ y ∂volume,
      HasSpectralPairMeasure (sublatticeFiberSlice d₁ d₂ Ω y)
        (diracComb (Set.range (zLatticeVec (d := d₁)))) ∧
      volume (sublatticeFiberSlice d₁ d₂ Ω y) = 1)
    (hparseval : ∀ f : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ,
      IntegrableOn f Ω volume → MemLp f 2 (volume.restrict Ω) →
      MemLp (𝓕 (Ω.indicator f)) 2 (sublatticePairMeasure d₁ d₂ 1) ∧
        ∫ ζ, ‖𝓕 (Ω.indicator f) ζ‖ ^ 2 ∂(sublatticePairMeasure d₁ d₂ 1) =
          ∫ z in Ω, ‖f z‖ ^ 2 ∂volume) :
    Dense {g : Lp ℂ 2 (sublatticePairMeasure d₁ d₂ 1) |
      ∃ f : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ,
        IntegrableOn f Ω volume ∧ MemLp f 2 (volume.restrict Ω) ∧
        (g : _ → ℂ) =ᵐ[sublatticePairMeasure d₁ d₂ 1] 𝓕 (Ω.indicator f)} := by
  let e := splitEuclideanEquiv d₁ d₂
  let μ := sublatticePairMeasure d₁ d₂ 1
  let M : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {g | ∃ f : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ,
        IntegrableOn f Ω volume ∧ MemLp f 2 (volume.restrict Ω) ∧
        (g : _ → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator f)}
      zero_mem' := ⟨0, integrableOn_zero, MemLp.zero,
        (Lp.coeFn_zero ℂ 2 μ).trans (Filter.EventuallyEq.of_eq (by ext ξ; simp [Real.fourier_eq']))⟩
      add_mem' := by
        rintro g₁ g₂ ⟨f₁, hf₁₁, hf₁₂, hg₁⟩ ⟨f₂, hf₂₁, hf₂₂, hg₂⟩
        refine ⟨f₁ + f₂, hf₁₁.add hf₂₁, hf₁₂.add hf₂₂, ?_⟩
        filter_upwards [Lp.coeFn_add g₁ g₂, hg₁, hg₂] with ζ hadd h₁ h₂
        have hind : Ω.indicator (f₁ + f₂) = Ω.indicator f₁ + Ω.indicator f₂ := by
          ext x; by_cases hx : x ∈ Ω <;> simp [hx]
        have hadd_f : 𝓕 (Ω.indicator (f₁ + f₂)) = 𝓕 (Ω.indicator f₁) + 𝓕 (Ω.indicator f₂) := by
          rw [hind]
          exact ((integrable_indicator_iff hΩ).mpr hf₁₁).fourier_add
            ((integrable_indicator_iff hΩ).mpr hf₂₁)
        rw [hadd, Pi.add_apply, h₁, h₂, hadd_f]; rfl
      smul_mem' := by
        rintro c g ⟨f, hf₁, hf₂, hg⟩
        refine ⟨c • f, hf₁.smul c, hf₂.const_smul c, ?_⟩
        filter_upwards [Lp.coeFn_smul c g, hg] with ζ hsm h₁
        have hind : Ω.indicator (c • f) = c • Ω.indicator f := by
          ext x; by_cases hx : x ∈ Ω <;> simp [hx]
        rw [hsm, Pi.smul_apply, h₁, hind, Real.fourier_const_smul]; rfl }
  suffices htop : M.topologicalClosure = ⊤ from fun g ↦ by
    have hg : g ∈ M.topologicalClosure := htop ▸ Submodule.mem_top
    exact (hg : g ∈ closure (M : Set (Lp ℂ 2 μ)))
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro w hw
  have horth : ∀ (f : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ) (hf₁ : IntegrableOn f Ω volume)
      (hf₂ : MemLp f 2 (volume.restrict Ω)),
      ⟪w, (hparseval f hf₁ hf₂).1.toLp (𝓕 (Ω.indicator f))⟫_ℂ = 0 := fun f hf₁ hf₂ ↦ by
    have hmem : (hparseval f hf₁ hf₂).1.toLp (𝓕 (Ω.indicator f)) ∈ M :=
      ⟨f, hf₁, hf₂, (hparseval f hf₁ hf₂).1.coeFn_toLp⟩
    rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hw _ hmem, map_zero]
  let w₀ := (Lp.memLp w).aestronglyMeasurable.mk (w : _ → ℂ)
  have hw₀_meas : Measurable w₀ :=
    (Lp.memLp w).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw_ae : (w : _ → ℂ) =ᵐ[μ] w₀ := (Lp.memLp w).aestronglyMeasurable.ae_eq_mk
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hw_ae)
  have hN_fiber : ∀ k : Fin d₁ → ℤ, ∀ᵐ η ∂volume,
      (w : _ → ℂ) (e.symm (zLatticeVec k, η)) = w₀ (e.symm (zLatticeVec k, η)) := fun k ↦ by
    have hlint : ∫⁻ ζ, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) ζ ∂μ = 0 := by
      rw [lintegral_indicator hN_meas, setLIntegral_one, hN_null]
    let e_m := splitEuclideanMeasurableEquiv d₁ d₂
    let μ₁ := diracComb (Set.range (zLatticeVec (d := d₁)))
    have hmeas_N : Measurable fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (e_m.symm p) :=
      (measurable_const.indicator hN_meas).comp e_m.symm.measurable
    dsimp only [μ] at hlint
    rw [sublatticePairMeasure_def, matrixTransposeActionMeasure_one,
      show Measure.map e.symm (μ₁.prod volume) = Measure.map e_m.symm (μ₁.prod volume) from rfl,
      lintegral_map (measurable_const.indicator hN_meas) e_m.symm.measurable,
      lintegral_prod _ hmeas_N.aemeasurable, lintegral_diracComb] at hlint
    let eqv : (Fin d₁ → ℤ) ≃ Set.range (zLatticeVec (d := d₁)) :=
      Equiv.ofInjective _ (zLatticeVec_injective d₁)
    rw [← eqv.tsum_eq, tsum_eq_zero_iff] at hlint
    have hk0 : ∫⁻ η, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (e.symm (zLatticeVec k, η)) ∂volume = 0 :=
      hlint k
    have hmeas_Nk : Measurable fun η : EuclideanSpace ℝ (Fin d₂) ↦
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (e.symm (zLatticeVec k, η)) :=
      (measurable_const.indicator hN_meas).comp
        (e.symm.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    rw [lintegral_eq_zero_iff hmeas_Nk] at hk0
    filter_upwards [hk0] with η hη
    by_contra hne; have hmem : e.symm (zLatticeVec k, η) ∈ N := hN_sub hne; simp [hmem] at hη
  have hw₀_fiber_zero : ∀ k₀ : Fin d₁ → ℤ, ∀ᵐ η ∂volume,
      w₀ (e.symm (zLatticeVec k₀, η)) = 0 := fun k₀ ↦ by
    let u_fn : EuclideanSpace ℝ (Fin d₂) → ℂ := fun η ↦ star (w₀ (e.symm (zLatticeVec k₀, η)))
    have hu_meas : Measurable u_fn := continuous_star.measurable.comp
      (hw₀_meas.comp (e.symm.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
    have hu_fin : ∫⁻ η, ‖u_fn η‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
      have hsum_lt : (∑' k : Fin d₁ → ℤ,
          ∫⁻ η, ‖w₀ (e.symm (zLatticeVec k, η))‖ₑ ^ (2 : ℝ) ∂volume) < ⊤ := by
        rw [← lintegral_norm_sq_sublatticePairMeasure_one hw₀_meas,
          lintegral_congr_ae (hw_ae.symm.mono fun ζ hζ ↦ by rw [hζ])]
        exact (lintegral_enorm_sq_eq_ofReal_integral_sq (Lp.memLp w)).trans_lt
          ENNReal.ofReal_lt_top
      exact (le_of_eq_of_le (by simp [u_fn]) (le_tsum _ k₀)).trans_lt hsum_lt
    obtain ⟨hu_mem, _⟩ :=
      memLp_two_and_integral_sq_of_lintegral_enorm_sq hu_meas.aestronglyMeasurable hu_fin
    let uLp : Lp ℂ 2 volume := hu_mem.toLp u_fn
    have huLp_zero : uLp =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin d₂) → ℂ) := by
      refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq uLp
        locallyIntegrable_zero fun G ↦ ?_
      simp only [Pi.zero_apply, smul_zero, integral_zero]
      let G_inv : 𝓢(EuclideanSpace ℝ (Fin d₂), ℂ) := 𝓕⁻ G
      let g : EuclideanSpace ℝ (Fin d₂) → ℂ := ⇑G_inv
      let f : EuclideanSpace ℝ (Fin (d₁ + d₂)) → ℂ :=
        fun z ↦ g (e z).2 * posExpChar (zLatticeVec k₀) (e z).1
      obtain ⟨hf₁, hf₂⟩ := fiberChar_integrableOn_and_memLp hΩ
        (hae_pair.mono fun _ h ↦ h.2) k₀ G
      have hfiber_val := fiberFourier_fiberChar_eq_ite hΩ hae_pair k₀ g
      have hfour_val : ∀ (k : Fin d₁ → ℤ) (η : EuclideanSpace ℝ (Fin d₂)),
          𝓕 (Ω.indicator f) (e.symm (zLatticeVec k, η)) = if k = k₀ then G η else 0 := by
        intro k η
        rw [(fiberFourier_integrable_and_fourier hΩ hf₁ k).2 η]
        by_cases hk : k = k₀
        · subst hk
          rw [Real.fourier_congr_ae (hfiber_val.mono fun y hy ↦ by simpa using hy k) η]
          simp only [↓reduceIte]
          change 𝓕 (⇑G_inv) η = G η
          rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]
        · simp only [hk, ↓reduceIte]
          rw [Real.fourier_congr_ae (hfiber_val.mono fun y hy ↦ by simpa [hk] using hy k) η]
          simp [Real.fourier_eq']
      let F_lp := (hparseval f hf₁ hf₂).1.toLp (𝓕 (Ω.indicator f))
      have hH_congr : (fun ζ ↦ ⟪(w : _ → ℂ) ζ, (F_lp : _ → ℂ) ζ⟫_ℂ) =ᵐ[μ]
          fun ζ ↦ 𝓕 (Ω.indicator f) ζ * star ((w : _ → ℂ) ζ) := by
        filter_upwards [(hparseval f hf₁ hf₂).1.coeFn_toLp] with ζ hζ
        rw [hζ, RCLike.inner_apply, Complex.star_def]
      have hH_int2 : Integrable (fun ζ ↦ 𝓕 (Ω.indicator f) ζ * star ((w : _ → ℂ) ζ)) μ :=
        (L2.integrable_inner w F_lp).congr hH_congr
      have hsum_eq : (∑' k : Fin d₁ → ℤ,
          ∫ η, 𝓕 (Ω.indicator f) (e.symm (zLatticeVec k, η)) *
            star ((w : _ → ℂ) (e.symm (zLatticeVec k, η))) ∂volume) = 0 := by
        rw [← integral_sublatticePairMeasure_one hH_int2, ← integral_congr_ae hH_congr,
          ← L2.inner_def]
        exact horth f hf₁ hf₂
      have hterm_eq : (fun k : Fin d₁ → ℤ ↦
          ∫ η, 𝓕 (Ω.indicator f) (e.symm (zLatticeVec k, η)) *
            star ((w : _ → ℂ) (e.symm (zLatticeVec k, η))) ∂volume) =
          fun k ↦ if k = k₀ then ∫ η, G η * u_fn η ∂volume else 0 := funext fun k ↦ by
        by_cases hk : k = k₀
        · subst hk; simp only [↓reduceIte]
          refine integral_congr_ae (hN_fiber k |>.mono fun η hη ↦ ?_)
          simp only [hfour_val k η, ↓reduceIte, hη]; rfl
        · simp only [hk, ↓reduceIte, hfour_val k _, zero_mul, integral_zero]
      rw [hterm_eq, tsum_ite_eq] at hsum_eq
      rw [Lp.toTemperedDistribution_apply,
        integral_congr_ae (hu_mem.coeFn_toLp.mono fun η hη ↦ by rw [hη, smul_eq_mul]), hsum_eq]
    filter_upwards [hu_mem.coeFn_toLp, huLp_zero] with η h₁ h₂
    exact star_eq_zero.mp (by change u_fn η = 0; rw [← h₁]; exact h₂)
  have hw_zero_enorm : ∫⁻ ζ, ‖(w : _ → ℂ) ζ‖ₑ ^ (2 : ℝ) ∂μ = 0 := by
    rw [lintegral_congr_ae (hw_ae.mono fun ζ hζ ↦ by rw [hζ]),
      lintegral_norm_sq_sublatticePairMeasure_one hw₀_meas]
    have hzero_k : ∀ k : Fin d₁ → ℤ,
        ∫⁻ η, ‖w₀ (e.symm (zLatticeVec k, η))‖ₑ ^ (2 : ℝ) ∂volume = 0 := fun k ↦ by
      have hmeas_k : Measurable fun η : EuclideanSpace ℝ (Fin d₂) ↦
          ‖w₀ (e.symm (zLatticeVec k, η))‖ₑ ^ (2 : ℝ) :=
        (hw₀_meas.comp (e.symm.continuous.comp
          (continuous_const.prodMk continuous_id)).measurable).eNorm.pow_const _
      rw [lintegral_eq_zero_iff hmeas_k]
      filter_upwards [hw₀_fiber_zero k] with η hη; simp [hη]
    rw [tsum_congr hzero_k, tsum_zero]
  have hnorm0 : ‖w‖ ^ 2 = 0 := by
    rw [lp_norm_sq_eq_integral, ← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ← lintegral_enorm_sq_eq_ofReal_integral_sq (Lp.memLp w), hw_zero_enorm, ENNReal.toReal_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

end SublatticeParsevalIdentity

end MeasureTheory
