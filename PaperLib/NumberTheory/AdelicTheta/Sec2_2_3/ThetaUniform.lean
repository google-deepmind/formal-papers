/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.ThetaDecay
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.LocallyConvex.BalancedCoreHull

import Mathlib.RingTheory.FractionalIdeal.Operations

/-!
# Uniform Rapid Decay on Convex Circled Hulls of Bounded Tensor Families

This module extends the pointwise and pure-tensor decay bounds of `ThetaDecay` to the convex
circled (balanced) hull of any bounded product family `B_∞ ⊗ B_f ⊂ 𝒮(𝔸_K)`:

* `archTraceFourier` preserves `IsBoundedArchSchwartz`
  (`isBoundedArchSchwartz_image_archTraceFourier`);
* `finiteAdelicFourier` preserves `IsBoundedFiniteSchwartz`
  (`isBoundedFiniteSchwartz_image_finiteAdelicFourier`);
* uniform large-norm rapid decay (`|c|_K ≥ 1`), uniform small-norm asymptotic estimates
  (`|c|_K ≤ 1`), and uniform two-sided rapid decay on `𝒮₀(𝔸_K)` hold over the entire convex
  balanced hull `convexHull ℝ (balancedHull ℂ (adelicPureTensorSet K B_inf B_fin))`.

## Main definitions

* `NumberField.AdelicTheta.adelicPureTensorSet`: the subset of pure tensors
  `{f_∞ ⊗ f_f | f_∞ ∈ B_∞, f_f ∈ B_f ∩ localSchwartz 𝔸ᶠ[K]}` in `adelicSchwartz K`.

## Main results

* `NumberField.AdelicTheta.isBoundedArchSchwartz_image_archTraceFourier`
* `NumberField.AdelicTheta.isBoundedFiniteSchwartz_image_finiteAdelicFourier`
* `NumberField.AdelicTheta.exists_uniform_bound_adelicTheta_largeNorm_convexBalancedHull`
* `NumberField.AdelicTheta.exists_uniform_bound_adelicTheta_sub_boundary_convexBalancedHull`
* `NumberField.AdelicTheta.exists_uniform_bound_adelicTheta_two_sided_convexBalancedHull`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding Topology
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open scoped BigOperators ENNReal NNReal NumberField NumberField.AdeleRing Pointwise Real
  SchwartzMap nonZeroDivisors

namespace NumberField.AdelicTheta

attribute [local instance] Classical.propDecidable

variable (K : Type*) [Field K] [NumberField K]

/-- The set of pure tensors `f_∞ ⊗ f_f` in `adelicSchwartz K` formed from `f_∞ ∈ B_inf` and
`f_f ∈ B_fin ∩ localSchwartz 𝔸ᶠ[K]`. -/
def adelicPureTensorSet (B_inf : Set 𝓢(mixedSpace K, ℂ)) (B_fin : Set (𝔸ᶠ[K] → ℂ)) :
    Set (adelicSchwartz K) :=
  {f | ∃ f_inf ∈ B_inf, ∃ (f_fin : 𝔸ᶠ[K] → ℂ), f_fin ∈ B_fin ∧
    ∃ (hf_fin : f_fin ∈ TauCeti.localSchwartz 𝔸ᶠ[K]),
      f = ⟨adelicPureTensor K f_inf f_fin,
        adelicPureTensor_mem_adelicSchwartz K f_inf hf_fin⟩}

/-- The archimedean trace-Fourier transform maps bounded sets in `𝓢(mixedSpace K, ℂ)` to bounded
sets. -/
theorem isBoundedArchSchwartz_image_archTraceFourier
    {B_inf : Set 𝓢(mixedSpace K, ℂ)} (hB : IsBoundedArchSchwartz K B_inf) :
    IsBoundedArchSchwartz K (archTraceFourier K '' B_inf) := by
  rw [isBoundedArchSchwartz_iff] at hB ⊢
  intro k m
  let q : Seminorm ℝ 𝓢(mixedSpace K, ℂ) :=
    (SchwartzMap.seminorm ℝ k m).comp ((archTraceFourier K).toLinearMap.restrictScalars ℝ)
  have hq_cont : Continuous q := by
    have hws := schwartz_withSeminorms ℝ (mixedSpace K) ℂ
    exact (hws.continuous_seminorm (k, m)).comp (archTraceFourier K).continuous
  obtain ⟨s, C, -, hC⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (mixedSpace K) ℂ) q hq_cont
  have hM_each : ∀ p : ℕ × ℕ, ∃ M ≥ 0, ∀ f ∈ B_inf, SchwartzMap.seminorm ℝ p.1 p.2 f ≤ M :=
    fun p ↦ by
      obtain ⟨M₀, hM₀⟩ := hB p.1 p.2
      exact ⟨max 0 M₀, le_max_left _ _, fun f hf ↦ (hM₀ f hf).trans (le_max_right _ _)⟩
  choose M hM_nonneg hM_bound using hM_each
  refine ⟨(C : ℝ) * ∑ p ∈ s, M p, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hle := hC f
  have hsup_le : (s.sup (schwartzSeminormFamily ℝ (mixedSpace K) ℂ)) f ≤ ∑ p ∈ s, M p := by
    refine Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun r _ ↦ hM_nonneg r) ?_
    intro p hp
    exact (hM_bound p f hf).trans (Finset.single_le_sum (fun r _ ↦ hM_nonneg r) hp)
  have hq_eq : q f = SchwartzMap.seminorm ℝ k m (archTraceFourier K f) := rfl
  rw [← hq_eq]
  exact hle.trans (mul_le_mul_of_nonneg_left hsup_le C.coe_nonneg)

/-- The finite-adelic Fourier transform maps bounded sets in `localSchwartz 𝔸ᶠ[K]` to bounded
sets. -/
theorem isBoundedFiniteSchwartz_image_finiteAdelicFourier
    {B_fin : Set (𝔸ᶠ[K] → ℂ)} (hB : IsBoundedFiniteSchwartz K B_fin) :
    IsBoundedFiniteSchwartz K (finiteAdelicFourier K '' B_fin) := by
  classical
  rw [isBoundedFiniteSchwartz_iff] at hB ⊢
  obtain ⟨I, s, M, hM_nonneg, hB_decomp⟩ := hB
  let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := traceDualIdeal K I
  have hlc_all : ∀ x : s, ∃ U : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      ∀ a ∈ finiteIdealHat K U,
        finiteAddChar K (algebraMap K 𝔸ᶠ[K] x.val * a) = 1 := fun x ↦ by
    have hopen : IsOpen {a : 𝔸ᶠ[K] | finiteAddChar K (algebraMap K 𝔸ᶠ[K] x.val * a) = 1} :=
      (isLocallyConstant_finiteAddChar K).comp_continuous
        (continuous_const.mul continuous_id) |>.isOpen_fiber 1
    have hnhds : {a : 𝔸ᶠ[K] | finiteAddChar K (algebraMap K 𝔸ᶠ[K] x.val * a) = 1} ∈ 𝓝 (0 : 𝔸ᶠ[K]) :=
      hopen.mem_nhds (by simp)
    obtain ⟨U, -, hU⟩ := exists_finiteIdealHat_subset_of_mem_nhds_zero (K := K) hnhds
    exact ⟨U, fun a ha ↦ hU ha⟩
  choose Ux hUx using hlc_all
  -- Choose a single invertible fractional ideal `L` contained in `J` and in every `Ux x`.
  have hcommon : ∃ L : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      (L : FractionalIdeal (𝓞 K)⁰ K) ≤ J ∧
      ∀ x : s, (L : FractionalIdeal (𝓞 K)⁰ K) ≤ Ux x := by
    have hL_each : ∀ I₀ : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∃ d : 𝓞 K, d ≠ 0 ∧
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d) ≤
          (I₀ : FractionalIdeal (𝓞 K)⁰ K) := fun I₀ ↦ by
      have hne : (I₀ : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := I₀.ne_zero
      have hex : ∃ q : K, q ∈ (I₀ : FractionalIdeal (𝓞 K)⁰ K) ∧ q ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        ext q
        simp only [FractionalIdeal.mem_zero_iff]
        exact ⟨fun hq ↦ hall q hq, fun hq ↦ hq.symm ▸ (I₀ : FractionalIdeal (𝓞 K)⁰ K).zero_mem⟩
      obtain ⟨q, hq_mem, hq_ne⟩ := hex
      obtain ⟨⟨a, b⟩, hq_eq⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ q
      dsimp only at hq_eq
      have ha_ne : a ≠ 0 := by
        intro ha0
        apply hq_ne
        rw [← hq_eq, ha0, IsLocalization.mk'_zero]
      have ha_mem : algebraMap (𝓞 K) K a ∈ (I₀ : FractionalIdeal (𝓞 K)⁰ K) := by
        have hmul : (b : 𝓞 K) • q = algebraMap (𝓞 K) K a := by
          rw [Algebra.smul_def, ← hq_eq, IsLocalization.mul_mk'_eq_mk'_of_mul,
            IsLocalization.mk'_mul_cancel_left]
        rw [← hmul]
        exact Submodule.smul_mem _ _ hq_mem
      exact ⟨a, ha_ne, FractionalIdeal.spanSingleton_le_iff_mem.mpr ha_mem⟩
    obtain ⟨dJ, hdJ_ne, hdJ_le⟩ := hL_each J
    choose dx hdx_ne hdx_le using fun x : s ↦ hL_each (Ux x)
    set D : 𝓞 K := dJ * ∏ x : s, dx x
    have hD_ne : D ≠ 0 :=
      mul_ne_zero hdJ_ne (Finset.prod_ne_zero_iff.mpr fun x _ ↦ hdx_ne x)
    have hD_map : algebraMap (𝓞 K) K D ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
      exact hD_ne
    let L : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
      Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K D))
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hD_map)
    refine ⟨L, ?_, ?_⟩
    · refine FractionalIdeal.spanSingleton_le_iff_mem.mpr ?_
      have hdJ_mem : algebraMap (𝓞 K) K dJ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) :=
        FractionalIdeal.spanSingleton_le_iff_mem.mp hdJ_le
      have hD_eq : algebraMap (𝓞 K) K D = (∏ x : s, dx x) • algebraMap (𝓞 K) K dJ := by
        rw [Algebra.smul_def, map_mul, mul_comm]
      rw [hD_eq]
      exact Submodule.smul_mem _ _ hdJ_mem
    · intro x
      refine FractionalIdeal.spanSingleton_le_iff_mem.mpr ?_
      have hdx_mem : algebraMap (𝓞 K) K (dx x) ∈ (Ux x : FractionalIdeal (𝓞 K)⁰ K) :=
        FractionalIdeal.spanSingleton_le_iff_mem.mp (hdx_le x)
      have hD_eq : algebraMap (𝓞 K) K D =
          (dJ * ∏ y ∈ Finset.univ.erase x, dx y) • algebraMap (𝓞 K) K (dx x) := by
        rw [Algebra.smul_def, ← map_mul]
        congr 1
        have hsplit : ∏ y : s, dx y = dx x * ∏ y ∈ Finset.univ.erase x, dx y :=
          (Finset.mul_prod_erase Finset.univ dx (Finset.mem_univ x)).symm
        simp only [D, hsplit]
        ring
      rw [hD_eq]
      exact Submodule.smul_mem _ _ hdx_mem
  obtain ⟨L, hLJ, hLUx⟩ := hcommon
  -- Cover the compact open `Ĵ` by finitely many pairwise disjoint cosets `y + L̂` (`y ∈ t ⊆ K`).
  have hcov : ∃ t : Finset K,
      (∀ y ∈ t, algebraMap K 𝔸ᶠ[K] y ∈ finiteIdealHat K J) ∧
      (∀ y₁ ∈ t, ∀ y₂ ∈ t, y₁ ≠ y₂ →
        Disjoint ((algebraMap K 𝔸ᶠ[K] y₁ + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K]))
          ((algebraMap K 𝔸ᶠ[K] y₂ + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K]))) ∧
      (finiteIdealHat K J : Set 𝔸ᶠ[K]) =
        ⋃ y ∈ t, (algebraMap K 𝔸ᶠ[K] y + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K]) := by
    have hopen : ∀ y : 𝔸ᶠ[K], IsOpen ((y + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K])) :=
      fun y ↦ (Homeomorph.addLeft y).isOpenMap _ (isOpen_finiteIdealHat L)
    obtain ⟨t₀, ht₀⟩ := (isCompact_finiteIdealHat J).elim_finite_subcover
      (fun y : 𝔸ᶠ[K] ↦ (y + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K]))
      hopen
      (fun a _ ↦ Set.mem_iUnion.mpr ⟨a, 0, zero_mem _, by simp⟩)
    have hrep : ∀ y ∈ t₀,
        (((y + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K])) ∩
          (finiteIdealHat K J : Set 𝔸ᶠ[K])).Nonempty →
        ∃ q : K, algebraMap K 𝔸ᶠ[K] q ∈ finiteIdealHat K J ∧
          (algebraMap K 𝔸ᶠ[K] q + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K]) =
            (y + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K]) := by
      rintro y _ ⟨z, ⟨u, huL, rfl⟩, hzJ⟩
      obtain ⟨q, hq'⟩ := exists_algebraMap_sub_mem_finiteIdealHat (K := K) L (y + u)
      have hq : algebraMap K 𝔸ᶠ[K] q - (y + u) ∈ finiteIdealHat K L := by
        simpa [neg_sub] using neg_mem hq'
      have hqJ : algebraMap K 𝔸ᶠ[K] q ∈ finiteIdealHat K J := by
        have hsubL : algebraMap K 𝔸ᶠ[K] q - (y + u) ∈ finiteIdealHat K J :=
          finiteIdealHat_mono hLJ hq
        simpa using add_mem hsubL hzJ
      refine ⟨q, hqJ, ?_⟩
      ext w
      simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨v, hvL, rfl⟩
        refine ⟨(algebraMap K 𝔸ᶠ[K] q - (y + u)) + u + v, add_mem (add_mem hq huL) hvL, ?_⟩
        abel
      · rintro ⟨v, hvL, rfl⟩
        refine ⟨(y + u - algebraMap K 𝔸ᶠ[K] q) + (v - u),
          add_mem hq' (sub_mem hvL huL), ?_⟩
        abel
    let t₁ : Finset 𝔸ᶠ[K] := t₀.filter fun y ↦
      (((y + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K])) ∩
        (finiteIdealHat K J : Set 𝔸ᶠ[K])).Nonempty
    choose qf hqfJ hqf_eq using fun y : t₁ ↦ hrep y.val (Finset.mem_filter.mp y.property).1
      (Finset.mem_filter.mp y.property).2
    let cosetOf : K → Set 𝔸ᶠ[K] := fun q ↦
      (algebraMap K 𝔸ᶠ[K] q + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K])
    let imgCosets : Finset (Set 𝔸ᶠ[K]) := Finset.univ.image fun y : t₁ ↦ cosetOf (qf y)
    have hpick : ∀ S ∈ imgCosets, ∃ q : K, algebraMap K 𝔸ᶠ[K] q ∈ finiteIdealHat K J ∧
        cosetOf q = S := by
      intro S hS
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨qf y, hqfJ y, rfl⟩
    choose rep hrepJ hrep_eq using hpick
    let t : Finset K := imgCosets.attach.image fun S ↦ rep S.val S.property
    refine ⟨t, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hq
      exact hrepJ S.val S.property
    · intro q₁ hq₁ q₂ hq₂ hne
      obtain ⟨S₁, -, rfl⟩ := Finset.mem_image.mp hq₁
      obtain ⟨S₂, -, rfl⟩ := Finset.mem_image.mp hq₂
      have hSne : S₁.val ≠ S₂.val := fun hS ↦ hne (by
        have hsub : S₁ = S₂ := Subtype.ext hS
        rw [hsub])
      rw [Set.disjoint_left]
      rintro w ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
      apply hSne
      rw [← hrep_eq S₁.val S₁.property, ← hrep_eq S₂.val S₂.property]
      ext z
      simp only [cosetOf, Set.mem_image, SetLike.mem_coe]
      have hdiff : algebraMap K 𝔸ᶠ[K] (rep S₁.val S₁.property) -
          algebraMap K 𝔸ᶠ[K] (rep S₂.val S₂.property) ∈
          finiteIdealHat K L := by
        have : algebraMap K 𝔸ᶠ[K] (rep S₁.val S₁.property) -
            algebraMap K 𝔸ᶠ[K] (rep S₂.val S₂.property) = u₂ - u₁ := by
          linear_combination -hEq
        rw [this]
        exact sub_mem hu₂ hu₁
      constructor
      · rintro ⟨v, hvL, rfl⟩
        exact ⟨(algebraMap K 𝔸ᶠ[K] (rep S₁.val S₁.property) -
            algebraMap K 𝔸ᶠ[K] (rep S₂.val S₂.property)) + v,
          add_mem hdiff hvL, by abel⟩
      · rintro ⟨v, hvL, rfl⟩
        exact ⟨v - (algebraMap K 𝔸ᶠ[K] (rep S₁.val S₁.property) -
            algebraMap K 𝔸ᶠ[K] (rep S₂.val S₂.property)),
          sub_mem hvL hdiff, by abel⟩
    · apply Set.Subset.antisymm
      · intro w hwJ
        obtain ⟨y, hy, hwy⟩ := Set.mem_iUnion₂.mp (ht₀ hwJ)
        have hne : (((y + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K])) ∩
            (finiteIdealHat K J : Set 𝔸ᶠ[K])).Nonempty := ⟨w, hwy, hwJ⟩
        let y' : t₁ := ⟨y, Finset.mem_filter.mpr ⟨hy, hne⟩⟩
        have hSm : cosetOf (qf y') ∈ imgCosets :=
          Finset.mem_image.mpr ⟨y', Finset.mem_univ _, rfl⟩
        refine Set.mem_iUnion₂.mpr ⟨rep (cosetOf (qf y')) hSm,
          Finset.mem_image.mpr ⟨⟨cosetOf (qf y'), hSm⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        change w ∈ cosetOf (rep (cosetOf (qf y')) hSm)
        rw [hrep_eq]
        change w ∈ (algebraMap K 𝔸ᶠ[K] (qf y') + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K])
        rw [hqf_eq y']
        exact hwy
      · refine Set.iUnion₂_subset fun q hq ↦ ?_
        obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hq
        rintro w ⟨v, hvL, rfl⟩
        exact add_mem (hrepJ S.val S.property) (finiteIdealHat_mono hLJ hvL)
  obtain ⟨t, htJ, htDisj, htCov⟩ := hcov
  set volI : ℝ :=
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ *
      (Real.sqrt ((discr K).natAbs : ℝ))⁻¹
  have hvolI_nonneg : 0 ≤ volI := by
    have hI : (0 : ℝ) ≤ FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
      exact_mod_cast FractionalIdeal.absNorm_nonneg I.val
    positivity
  refine ⟨L, t, (s.card : ℝ) * M * volI, by positivity, ?_⟩
  rintro _ ⟨f, hfB, rfl⟩
  obtain ⟨c, hc_bound, hf_decomp⟩ := hB_decomp f hfB
  have hFf_eq : ∀ y : 𝔸ᶠ[K], finiteAdelicFourier K f y =
      (∑ x ∈ s, c x * ((volI : ℂ) * finiteAddChar K (algebraMap K 𝔸ᶠ[K] x * y))) *
        (finiteIdealHat K J : Set 𝔸ᶠ[K]).indicator (fun _ ↦ (1 : ℂ)) y := by
    intro y
    let _ : MeasurableSpace 𝔸ᶠ[K] := borel 𝔸ᶠ[K]
    have _ : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩
    have _ : Measure.IsAddHaarMeasure (finiteAdelicHaar K) := isAddHaarMeasure_finiteAdelicHaar K
    rw [finiteAdelicFourier_apply]
    simp_rw [hf_decomp, Finset.mul_sum]
    rw [integral_finsetSum]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1 : ∫ a, finiteAddChar K (a * y) * (c x *
          (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ)) a)) ∂(finiteAdelicHaar K) =
          c x * finiteAdelicFourier K
            (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
              (fun _ ↦ (1 : ℂ))) y := by
        rw [finiteAdelicFourier_apply, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by ring)
      rw [h1, finiteAdelicFourier_indicator_coset]
      simp only [volI, J]
      ring
    · intro x _
      have hterm : (fun a : 𝔸ᶠ[K] ↦ finiteAddChar K (a * y) * (c x *
          (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ)) a))) ∈ TauCeti.localSchwartz 𝔸ᶠ[K] := by
        have hlc : IsLocallyConstant (fun a : 𝔸ᶠ[K] ↦ finiteAddChar K (a * y)) :=
          (isLocallyConstant_finiteAddChar K).comp_continuous (continuous_id.mul continuous_const)
        have hind : (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ))) ∈ TauCeti.localSchwartz 𝔸ᶠ[K] :=
          TauCeti.localSchwartz_indicator_isCompact_isOpen
            ((isCompact_finiteIdealHat I).image (continuous_const.add continuous_id))
            ((Homeomorph.addLeft _).isOpenMap _ (isOpen_finiteIdealHat I)) 1
        exact ⟨hlc.mul ((IsLocallyConstant.const (c x)).mul hind.1), hind.2.mul_left.mul_left⟩
      exact TauCeti.localSchwartz_integrable (finiteAdelicHaar K) hterm
  let d : K → ℂ := fun q ↦ ∑ x ∈ s, c x * ((volI : ℂ) *
    finiteAddChar K (algebraMap K 𝔸ᶠ[K] x * algebraMap K 𝔸ᶠ[K] q))
  refine ⟨d, fun q _ ↦ ?_, fun a ↦ ?_⟩
  · calc ‖d q‖
        ≤ ∑ x ∈ s, ‖c x * ((volI : ℂ) *
            finiteAddChar K (algebraMap K 𝔸ᶠ[K] x * algebraMap K 𝔸ᶠ[K] q))‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ s, M * volI := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hvolI_nonneg,
            norm_finiteAddChar, mul_one]
          exact mul_le_mul_of_nonneg_right (hc_bound x hx) hvolI_nonneg
      _ = (s.card : ℝ) * M * volI := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  · rw [hFf_eq]
    by_cases ha : a ∈ (finiteIdealHat K J : Set 𝔸ᶠ[K])
    · rw [Set.indicator_of_mem ha, mul_one]
      have haU : a ∈ ⋃ q ∈ t, (algebraMap K 𝔸ᶠ[K] q + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K]) := by
        rwa [← htCov]
      obtain ⟨q₀, hq₀t, u, huL, rfl⟩ := Set.mem_iUnion₂.mp haU
      symm
      rw [Finset.sum_eq_single q₀]
      · have hq0u : algebraMap K 𝔸ᶠ[K] q₀ + u ∈
            (algebraMap K 𝔸ᶠ[K] q₀ + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K]) := ⟨u, huL, rfl⟩
        rw [Set.indicator_of_mem hq0u, mul_one]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        congr 2
        rw [mul_add, AddChar.map_add_eq_mul]
        have hu1 : finiteAddChar K (algebraMap K 𝔸ᶠ[K] x * u) = 1 :=
          hUx ⟨x, hx⟩ u (finiteIdealHat_mono (hLUx ⟨x, hx⟩) huL)
        rw [hu1, mul_one]
      · intro q hqt hq_ne
        have hnot : algebraMap K 𝔸ᶠ[K] q₀ + u ∉
            (algebraMap K 𝔸ᶠ[K] q + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K]) :=
          Set.disjoint_left.mp (htDisj q₀ hq₀t q hqt hq_ne.symm) ⟨u, huL, rfl⟩
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · intro hnot; exact absurd hq₀t hnot
    · rw [Set.indicator_of_notMem ha, mul_zero]
      symm
      refine Finset.sum_eq_zero fun q hqt ↦ ?_
      have hnot : a ∉ (algebraMap K 𝔸ᶠ[K] q + ·) '' (finiteIdealHat K L : Set 𝔸ᶠ[K]) := by
        intro hmem
        apply ha
        rw [htCov]
        exact Set.mem_iUnion₂.mpr ⟨q, hqt, hmem⟩
      rw [Set.indicator_of_notMem hnot, mul_zero]

/-- **Uniform rapid decay on the convex circled (balanced) hull of `B_∞ ⊗ B_f` for `|c|_K ≥ 1`**:
for every bounded `B_inf ⊆ 𝓢(mixedSpace K, ℂ)`, every bounded `B_fin ⊆ localSchwartz 𝔸ᶠ[K]`, and
every `N : ℕ`, there exists `C ≥ 0` such that for all `f` in the convex balanced hull
`convexHull ℝ (balancedHull ℂ (adelicPureTensorSet K B_inf B_fin))` and every `c ∈ C_K` with
`1 ≤ |c|_K`, `‖Φ_K(f)(c)‖ ≤ C * |c|_K ^ (-N)`. -/
theorem exists_uniform_bound_adelicTheta_largeNorm_convexBalancedHull
    {B_inf : Set 𝓢(mixedSpace K, ℂ)} (hB_inf : IsBoundedArchSchwartz K B_inf)
    {B_fin : Set (𝔸ᶠ[K] → ℂ)} (hB_fin : IsBoundedFiniteSchwartz K B_fin) (N : ℕ) :
    ∃ C ≥ 0, ∀ f ∈ convexHull ℝ (balancedHull ℂ (adelicPureTensorSet K B_inf B_fin)),
      ∀ c : IdeleClassGroup (𝓞 K) K, 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) →
        ‖adelicTheta K f c‖ ≤ C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC, hpure⟩ := exists_uniform_bound_adelicTheta_largeNorm K hB_inf hB_fin N
  refine ⟨C, hC, ?_⟩
  let S : Set (adelicSchwartz K) :=
    {f | ∀ c : IdeleClassGroup (𝓞 K) K, 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) →
      ‖adelicTheta K f c‖ ≤ C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ))}
  have hS_conv : Convex ℝ S := by
    intro f₁ hf₁ f₂ hf₂ a b ha hb hab c hc
    have hlin : adelicTheta K (a • f₁ + b • f₂) c =
        (a : ℂ) * adelicTheta K f₁ c + (b : ℂ) * adelicTheta K f₂ c := by
      have h1 : adelicTheta K (a • f₁ + b • f₂) c =
          adelicTheta K ((a : ℂ) • f₁) c + adelicTheta K ((b : ℂ) • f₂) c := by
        rw [adelicTheta_add]
        rfl
      rw [h1, adelicTheta_smul, adelicTheta_smul]
      rfl
    rw [hlin]
    calc ‖(a : ℂ) * adelicTheta K f₁ c + (b : ℂ) * adelicTheta K f₂ c‖
        ≤ ‖(a : ℂ) * adelicTheta K f₁ c‖ + ‖(b : ℂ) * adelicTheta K f₂ c‖ := norm_add_le _ _
      _ = a * ‖adelicTheta K f₁ c‖ + b * ‖adelicTheta K f₂ c‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ))) +
          b * (C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ))) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf₁ c hc) ha)
            (mul_le_mul_of_nonneg_left (hf₂ c hc) hb)
      _ = (a + b) * (C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ))) := by ring
      _ = C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by rw [hab, one_mul]
  have hS_bal : Balanced ℂ S := by
    intro z hz
    rintro _ ⟨g, hg, rfl⟩ c hc
    have hsmul : adelicTheta K (z • g) c = z * adelicTheta K g c := by
      rw [adelicTheta_smul]
      rfl
    rw [hsmul, norm_mul]
    calc ‖z‖ * ‖adelicTheta K g c‖
        ≤ 1 * (C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ))) :=
          mul_le_mul hz (hg c hc) (norm_nonneg _) zero_le_one
      _ = C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := one_mul _
  have hsub : adelicPureTensorSet K B_inf B_fin ⊆ S := by
    rintro f ⟨f_inf, hf_inf, f_fin, hf_finB, hf_fin, rfl⟩ c hc
    exact hpure f_inf hf_inf f_fin hf_finB hf_fin c hc
  exact convexHull_min (hS_bal.balancedHull_subset_of_subset hsub) hS_conv

/-- **Uniform small-norm asymptotic estimate on the convex circled hull of `B_∞ ⊗ B_f`**:
for every bounded `B_inf ⊆ 𝓢(mixedSpace K, ℂ)`, every bounded `B_fin ⊆ localSchwartz 𝔸ᶠ[K]`, and
every `N : ℕ`, there exists `C ≥ 0` such that for all `f` in the convex balanced hull
`convexHull ℝ (balancedHull ℂ (adelicPureTensorSet K B_inf B_fin))` and every `c ∈ C_K` with
`|c|_K ≤ 1`,
`‖Φ_K(f)(c) - (|c|_K⁻¹ * (𝓕 f)(0) - f(0))‖ ≤ C * |c|_K ^ N`. -/
theorem exists_uniform_bound_adelicTheta_sub_boundary_convexBalancedHull
    {B_inf : Set 𝓢(mixedSpace K, ℂ)} (hB_inf : IsBoundedArchSchwartz K B_inf)
    {B_fin : Set (𝔸ᶠ[K] → ℂ)} (hB_fin : IsBoundedFiniteSchwartz K B_fin) (N : ℕ) :
    ∃ C ≥ 0, ∀ f ∈ convexHull ℝ (balancedHull ℂ (adelicPureTensorSet K B_inf B_fin)),
      ∀ c : IdeleClassGroup (𝓞 K) K, ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 →
        ‖adelicTheta K f c -
          ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * (adelicFourier K f).val 0 - f.val 0)‖ ≤
        C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (N : ℤ) := by
  obtain ⟨C, hC, hF⟩ := exists_uniform_bound_adelicTheta_largeNorm_convexBalancedHull K
    (isBoundedArchSchwartz_image_archTraceFourier K hB_inf)
    (isBoundedFiniteSchwartz_image_finiteAdelicFourier K hB_fin) (N + 1)
  refine ⟨C, hC, fun f hf c hc1 ↦ ?_⟩
  have hFf_mem : adelicFourier K f ∈ convexHull ℝ (balancedHull ℂ
      (adelicPureTensorSet K (archTraceFourier K '' B_inf) (finiteAdelicFourier K '' B_fin))) := by
    let Target : Set (adelicSchwartz K) := convexHull ℝ (balancedHull ℂ
      (adelicPureTensorSet K (archTraceFourier K '' B_inf) (finiteAdelicFourier K '' B_fin)))
    let T : Set (adelicSchwartz K) := (adelicFourier K) ⁻¹' Target
    have hT_conv : Convex ℝ T :=
      (convex_convexHull ℝ _).linear_preimage ((adelicFourier K).restrictScalars ℝ)
    have hTarget_bal : Balanced ℂ Target := by
      intro z hz
      rintro _ ⟨g, hg, rfl⟩
      have hmap : (z • · : adelicSchwartz K → adelicSchwartz K) =
          (LinearMap.lsmul ℂ (adelicSchwartz K) z).restrictScalars ℝ := rfl
      have hmem : z • g ∈ (LinearMap.lsmul ℂ (adelicSchwartz K) z).restrictScalars ℝ '' Target :=
        ⟨g, hg, rfl⟩
      rw [LinearMap.image_convexHull] at hmem
      refine convexHull_min ?_ (convex_convexHull ℝ _) hmem
      rintro _ ⟨h, hh, rfl⟩
      exact subset_convexHull ℝ _ ((balancedHull.balanced _).smul_mem hz hh)
    have hT_bal : Balanced ℂ T := by
      intro z hz
      rintro _ ⟨g, hg, rfl⟩
      change adelicFourier K (z • g) ∈ Target
      rw [map_smul]
      exact hTarget_bal.smul_mem hz hg
    have hsub : adelicPureTensorSet K B_inf B_fin ⊆ T := by
      rintro g ⟨f_inf, hf_inf, f_fin, hf_finB, hf_fin, rfl⟩
      change adelicFourier K _ ∈ Target
      have heq : adelicFourier K ⟨adelicPureTensor K f_inf f_fin,
          adelicPureTensor_mem_adelicSchwartz K f_inf hf_fin⟩ =
          ⟨adelicPureTensor K (archTraceFourier K f_inf) (finiteAdelicFourier K f_fin),
            adelicPureTensor_mem_adelicSchwartz K _
              (finiteAdelicFourier_mem_localSchwartz K hf_fin)⟩ := by
        apply Subtype.ext
        rw [coe_adelicFourier]
        exact adelicFourierFun_pureTensor K f_inf f_fin
      rw [heq]
      refine subset_convexHull ℝ _ (subset_balancedHull ℂ ?_)
      exact ⟨archTraceFourier K f_inf, ⟨f_inf, hf_inf, rfl⟩,
        finiteAdelicFourier K f_fin, ⟨f_fin, hf_finB, rfl⟩,
        finiteAdelicFourier_mem_localSchwartz K hf_fin, rfl⟩
    exact convexHull_min (hT_bal.balancedHull_subset_of_subset hsub) hT_conv hf
  have hpos : (0 : ℝ) < (ideleClassNorm c : ℝ≥0) := coe_ideleClassNorm_pos c
  have hinv_ge1 : 1 ≤ ((ideleClassNorm c⁻¹ : ℝ≥0) : ℝ) := by
    rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv]
    exact one_le_inv₀ hpos |>.mpr hc1
  have hrr := adelicRiemannRoch K f c
  have hdiff : adelicTheta K f c -
      ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * (adelicFourier K f).val 0 - f.val 0) =
      (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicTheta K (adelicFourier K f) c⁻¹ := by
    linear_combination hrr
  rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hb := hF (adelicFourier K f) hFf_mem c⁻¹ hinv_ge1
  have hnorm_inv : ((ideleClassNorm c⁻¹ : ℝ≥0) : ℝ) = ((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv]
  rw [hnorm_inv] at hb
  have hzpow : (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹) ^ (-((N + 1 : ℕ) : ℤ)) =
      ((ideleClassNorm c : ℝ≥0) : ℝ) ^ ((N + 1 : ℕ) : ℤ) := by
    rw [zpow_neg, inv_zpow, inv_inv]
  rw [hzpow] at hb
  calc ((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ * ‖adelicTheta K (adelicFourier K f) c⁻¹‖
      ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ *
          (C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ ((N + 1 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpos.le)
    _ = C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (N : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one, zpow_add_one₀ hpos.ne']
        field_simp [hpos.ne']

/-- **Uniform two-sided rapid decay on bounded subsets of `𝒮₀(𝔸_K)`**:
for `f` in the convex circled hull of `B_∞ ⊗ B_f` intersecting `adelicSchwartzZero K`,
`‖Φ_K(f)(c)‖ ≤ C * min (|c|_K ^ (-N)) (|c|_K ^ N)` holds uniformly in `f` and `c ∈ C_K`. -/
theorem exists_uniform_bound_adelicTheta_two_sided_convexBalancedHull
    {B_inf : Set 𝓢(mixedSpace K, ℂ)} (hB_inf : IsBoundedArchSchwartz K B_inf)
    {B_fin : Set (𝔸ᶠ[K] → ℂ)} (hB_fin : IsBoundedFiniteSchwartz K B_fin) (N : ℕ) :
    ∃ C ≥ 0, ∀ f ∈ convexHull ℝ (balancedHull ℂ (adelicPureTensorSet K B_inf B_fin)),
      f ∈ adelicSchwartzZero K →
      ∀ c : IdeleClassGroup (𝓞 K) K,
        ‖adelicTheta K f c‖ ≤
          C * min (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)))
            (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (N : ℤ)) := by
  obtain ⟨C₁, hC₁, hlarge⟩ :=
    exists_uniform_bound_adelicTheta_largeNorm_convexBalancedHull K hB_inf hB_fin N
  obtain ⟨C₂, hC₂, hsmall⟩ :=
    exists_uniform_bound_adelicTheta_sub_boundary_convexBalancedHull K hB_inf hB_fin N
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun f hf hf0 c ↦ ?_⟩
  have hf' := (mem_adelicSchwartzZero_iff (K := K)).mp hf0
  have hpos : (0 : ℝ) < (ideleClassNorm c : ℝ≥0) := coe_ideleClassNorm_pos c
  rcases le_total 1 ((ideleClassNorm c : ℝ≥0) : ℝ) with hc | hc
  · have hmin : min (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)))
        (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (N : ℤ)) =
        ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
      apply min_eq_left
      rw [zpow_neg, zpow_natCast]
      have h1 : 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := one_le_pow₀ hc
      exact (inv_le_one_of_one_le₀ h1).trans h1
    rw [hmin]
    exact (hlarge f hf c hc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hmin : min (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)))
        (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (N : ℤ)) =
        ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (N : ℤ) := by
      apply min_eq_right
      rw [zpow_neg, zpow_natCast]
      have h1 : ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N ≤ 1 := pow_le_one₀ hpos.le hc
      have h1p : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := pow_pos hpos N
      exact h1.trans (one_le_inv₀ h1p |>.mpr h1)
    rw [hmin]
    have hsm := hsmall f hf c hc
    rw [hf'.1, hf'.2, mul_zero, sub_zero, sub_zero] at hsm
    exact hsm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end NumberField.AdelicTheta
