/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsOpenUnits

/-!
# Exact Archimedean Multiplicative Volume for Number Fields

Let `K` be a number field with `r₁` real places and `r₂` complex places. On the Minkowski mixed
space `mixedSpace K ≃ ℝ^r₁ × ℂ^r₂`, we define the archimedean additive Tamagawa measure
`mixedAddTamagawa K := 2 ^ r₂ • volume` (so each real place carries Lebesgue measure `dx` and each
complex place carries `2 dx dy = |dz ∧ d z̄|`) and the multiplicative Tamagawa measure
`mixedMulTamagawa K := (mixedAddTamagawa K).withDensity (fun x ↦ ENNReal.ofReal (norm x)⁻¹)`.

Integrating in polar and logarithmic unit coordinates computes the exact multiplicative volume of
norm shells `a < N(x) ≤ b` in the fundamental cone and, after dividing out the torsion subgroup
`torsion K` of order `w_K = torsionOrder K`, in an explicit measurable fundamental domain for the
full unit group `(𝓞 K)ˣ`. Transporting along the open embedding
`(InfiniteAdeleRing K)ˣ ↪ mixedSpace K` yields a Haar measure `infAdeleMulTamagawa K` and a
measurable fundamental domain `unitFundamentalDomainInf K` on `(InfiniteAdeleRing K)ˣ` with exact
shell volume `2 ^ r₁ * (2π) ^ r₂ * R_K / w_K * (log b - log a)`.

## Main declarations

* `TauCeti.GlobalNumberFields.mixedAddTamagawa`, `TauCeti.GlobalNumberFields.mixedMulTamagawa`:
  archimedean additive and multiplicative Tamagawa measures on `mixedSpace K`.
* `TauCeti.GlobalNumberFields.mixedMulTamagawa_image_mul_left`,
  `TauCeti.GlobalNumberFields.instSMulInvariantMeasureMixedMulTamagawa`: invariance of
  `mixedMulTamagawa K` under left multiplication by elements of nonzero norm and under `(𝓞 K)ˣ`.
* `TauCeti.GlobalNumberFields.lintegral_normAtAllPlaces_eq_two_pow_mul_two_pi_pow`: weighted
  polar-coordinate Lebesgue integral formula on norm-stable measurable subsets of `mixedSpace K`.
* `TauCeti.GlobalNumberFields.mixedMulTamagawa_fundamentalCone_shell`,
  `TauCeti.GlobalNumberFields.mixedMulTamagawa_fundamentalCone_unitShell`: exact shell volumes of
  `fundamentalCone K`.
* `TauCeti.GlobalNumberFields.unitFundamentalDomainMixed`,
  `TauCeti.GlobalNumberFields.existsUnique_unit_smul_mem_unitFundamentalDomainMixed`,
  `TauCeti.GlobalNumberFields.mixedMulTamagawa_unitFundamentalDomainMixed_shell`: explicit
  measurable fundamental domain for `(𝓞 K)ˣ` in `mixedSpace K` and its exact shell volume.
* `TauCeti.GlobalNumberFields.infAdeleMulTamagawa`,
  `TauCeti.GlobalNumberFields.instIsHaarMeasureInfAdeleMulTamagawa`,
  `TauCeti.GlobalNumberFields.unitFundamentalDomainInf`,
  `TauCeti.GlobalNumberFields.isFundamentalDomain_unitFundamentalDomainInf`,
  `TauCeti.GlobalNumberFields.infAdeleMulTamagawa_unitFundamentalDomainInf_shell`: Haar measure,
  fundamental domain, and exact shell volume on `(InfiniteAdeleRing K)ˣ`.

## Source correspondence

* Archimedean multiplicative shell volume and fundamental domain for `(𝓞 K)ˣ` acting on
  `(InfiniteAdeleRing K)ˣ`, supporting the Tamagawa volume computation `μ₁(C_F¹)` for global
  number fields.
-/

public section

open MeasureTheory MeasureTheory.Measure NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units
open scoped ENNReal Function Pointwise Real

namespace TauCeti.GlobalNumberFields

/-- Local `Fintype` instance on real infinite places of `K` via `Classical.propDecidable`. -/
noncomputable local instance instFintypeRealPlaces {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Local `Fintype` instance on complex infinite places of `K` via `Classical.propDecidable`. -/
noncomputable local instance instFintypeComplexPlaces {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

section MixedTamagawa

variable (K : Type*) [Field K] [NumberField K]

/-- The archimedean additive Tamagawa measure on `mixedSpace K`: Lebesgue measure `dx` at each real
place and `2 dx dy` at each complex place. -/
noncomputable def mixedAddTamagawa : Measure (mixedSpace K) :=
  (2 : ℝ≥0∞) ^ nrComplexPlaces K • volume

/-- The archimedean multiplicative Tamagawa measure on `mixedSpace K`, obtained by weighting
`mixedAddTamagawa K` by `(mixedEmbedding.norm x)⁻¹`. -/
noncomputable def mixedMulTamagawa : Measure (mixedSpace K) :=
  (mixedAddTamagawa K).withDensity fun x ↦ ENNReal.ofReal (mixedEmbedding.norm x)⁻¹

variable {K}

/-- On a measurable subset `A` of `mixedSpace K`, `mixedMulTamagawa K A` is `2 ^ r₂` times the
Lebesgue integral of `(mixedEmbedding.norm x)⁻¹` over `A`. -/
theorem mixedMulTamagawa_apply {A : Set (mixedSpace K)} (hA : MeasurableSet A) :
    mixedMulTamagawa K A =
      (2 : ℝ≥0∞) ^ nrComplexPlaces K *
        ∫⁻ x in A, ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ ∂volume := by
  rw [mixedMulTamagawa, withDensity_apply _ hA, mixedAddTamagawa, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul]

/-- Left multiplication by any element `c : mixedSpace K` of nonzero norm preserves the measure
`mixedMulTamagawa K`. -/
theorem map_mul_left_mixedMulTamagawa {c : mixedSpace K} (hc : mixedEmbedding.norm c ≠ 0) :
    Measure.map (c * ·) (mixedMulTamagawa K) = mixedMulTamagawa K := by
  classical
  have hdet : LinearMap.det (Algebra.lmul ℝ (mixedSpace K) c) ≠ 0 := by
    rw [← Algebra.norm_apply, ← abs_ne_zero, abs_algebraNorm]
    exact hc
  have hmapVol : Measure.map (c * ·) (volume : Measure (mixedSpace K)) =
      ENNReal.ofReal (mixedEmbedding.norm c)⁻¹ • (volume : Measure (mixedSpace K)) := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (mixedSpace K)) hdet
    rwa [abs_inv, ← Algebra.norm_apply, abs_algebraNorm] at h
  have hmul_meas : Measurable (fun x : mixedSpace K ↦ c * x) :=
    (continuous_const_mul c).measurable
  have hmapAdd : Measure.map (c * ·) (mixedAddTamagawa K) =
      ENNReal.ofReal (mixedEmbedding.norm c)⁻¹ • mixedAddTamagawa K := by
    rw [mixedAddTamagawa, Measure.map_smul _ hmul_meas.aemeasurable, hmapVol, smul_comm]
  have hcpos : 0 < mixedEmbedding.norm c :=
    lt_of_le_of_ne (mixedEmbedding.norm_nonneg c) hc.symm
  have hcinv_ne_zero : ENNReal.ofReal (mixedEmbedding.norm c)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hcpos)).ne'
  have hg_meas : Measurable fun x : mixedSpace K ↦ ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ :=
    (mixedEmbedding.continuous_norm K).measurable.inv.ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hmul_meas hs, mixedMulTamagawa,
    withDensity_apply _ (hs.preimage hmul_meas), withDensity_apply _ hs]
  have hchg :
      ∫⁻ y in s, ENNReal.ofReal (mixedEmbedding.norm y)⁻¹
          ∂Measure.map (c * ·) (mixedAddTamagawa K) =
        ∫⁻ x in (c * ·) ⁻¹' s, ENNReal.ofReal (mixedEmbedding.norm (c * x))⁻¹
          ∂mixedAddTamagawa K :=
    setLIntegral_map hs hg_meas hmul_meas
  rw [hmapAdd, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at hchg
  have hmul : ∀ x : mixedSpace K,
      ENNReal.ofReal (mixedEmbedding.norm (c * x))⁻¹ =
        ENNReal.ofReal (mixedEmbedding.norm c)⁻¹ * ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ := by
    intro x
    rw [map_mul, mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hcpos.le)]
  simp_rw [hmul] at hchg
  rw [lintegral_const_mul _ hg_meas] at hchg
  exact ((ENNReal.mul_right_inj hcinv_ne_zero ENNReal.ofReal_ne_top).mp hchg).symm

/-- Left multiplication by an element `c : mixedSpace K` of nonzero norm preserves the
`mixedMulTamagawa K` measure of every subset `A` of `mixedSpace K`. -/
theorem mixedMulTamagawa_image_mul_left {c : mixedSpace K} (hc : mixedEmbedding.norm c ≠ 0)
    (A : Set (mixedSpace K)) :
    mixedMulTamagawa K ((c * ·) '' A) = mixedMulTamagawa K A := by
  have hu : IsUnit c := TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mpr hc
  let e : mixedSpace K ≃L[ℝ] mixedSpace K :=
    (hu.unit.mulLeftLinearEquiv ℝ (mixedSpace K)).toContinuousLinearEquiv
  have he : ⇑e = (c * ·) := rfl
  have hcinv_mul : c * (hu.unit⁻¹ : mixedSpace K) = 1 := by
    simpa [hu.unit_spec] using hu.unit.mul_inv
  have he_inv : mixedEmbedding.norm (hu.unit⁻¹ : mixedSpace K) ≠ 0 := by
    intro h0
    have h1 := congrArg mixedEmbedding.norm hcinv_mul
    rw [map_mul, map_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hsymm : ⇑e.symm = ((hu.unit⁻¹ : mixedSpace K) * ·) := funext fun x ↦ by
    apply e.injective
    rw [e.apply_symm_apply, he]
    dsimp only
    rw [← mul_assoc, hcinv_mul, one_mul]
  let f : mixedSpace K ≃ᵐ mixedSpace K := e.symm.toHomeomorph.toMeasurableEquiv
  have hf : ⇑f = ((hu.unit⁻¹ : mixedSpace K) * ·) := hsymm
  have hmap : Measure.map f (mixedMulTamagawa K) = mixedMulTamagawa K := by
    rw [hf]
    exact map_mul_left_mixedMulTamagawa he_inv
  have hA := congrArg (fun μ : Measure (mixedSpace K) ↦ μ A) hmap
  rw [f.map_apply A] at hA
  rw [← he, e.image_eq_preimage_symm]
  exact hA

/-- The unit group `(𝓞 K)ˣ` preserves `mixedMulTamagawa K`. -/
instance instSMulInvariantMeasureMixedMulTamagawa :
    SMulInvariantMeasure (𝓞 K)ˣ (mixedSpace K) (mixedMulTamagawa K) :=
  ⟨fun u s _ ↦ by
    rw [Set.preimage_smul, ← Set.image_smul]
    exact mixedMulTamagawa_image_mul_left (c := mixedEmbedding K ((u⁻¹ : (𝓞 K)ˣ) : K))
      (by rw [mixedEmbedding.norm_unit]; exact one_ne_zero) s⟩

end MixedTamagawa

section PolarIntegration

variable {K : Type*} [Field K] [NumberField K]

private theorem measurable_normAtComplexPlaces :
    Measurable (normAtComplexPlaces : mixedSpace K → realSpace K) := by
  classical
  refine measurable_pi_iff.mpr fun w ↦ ?_
  dsimp only [normAtComplexPlaces]
  split_ifs with hw
  · exact (measurable_pi_apply (⟨w, hw⟩ : {v : InfinitePlace K // v.IsReal})).comp measurable_fst
  · exact (continuous_normAtPlace w).measurable

omit [NumberField K] in
private theorem normAtComplexPlaces_image_eq {B : Set (mixedSpace K)}
    (hB : normAtComplexPlaces ⁻¹' (normAtComplexPlaces '' B) = B) :
    normAtComplexPlaces '' B =
      (mixedSpaceOfRealSpace ⁻¹' B) ∩
        Set.univ.pi fun w : InfinitePlace K ↦
          @ite _ w.IsReal (Classical.propDecidable _) Set.univ (Set.Ici 0) := by
  classical
  have hnn : ∀ (x : mixedSpace K) (w : InfinitePlace K),
      IsComplex w → 0 ≤ normAtComplexPlaces x w := fun x w hw ↦ by
    rw [normAtComplexPlaces_apply_isComplex ⟨w, hw⟩]
    exact norm_nonneg _
  ext x
  refine ⟨?_, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Set.mem_preimage, ← hB, Set.mem_preimage,
        normAtComplexPlaces_mixedSpaceOfRealSpace (hnn a)]
      exact Set.mem_image_of_mem _ ha
    · intro w _
      dsimp only
      split_ifs with hw
      · trivial
      · exact normAtPlace_nonneg w a
  · rwa [Set.mem_preimage, ← hB, Set.mem_preimage,
      normAtComplexPlaces_mixedSpaceOfRealSpace] at hx₁
    intro w hw
    simpa [ite_eq_right (not_isReal_iff_isComplex.mpr hw)] using hx₂ w (Set.mem_univ w)

private theorem lintegral_normAtComplexPlaces_eq_two_pi_pow
    {g : realSpace K → ℝ≥0∞} (hg : Measurable g)
    {B : Set (mixedSpace K)} (hB : normAtComplexPlaces ⁻¹' (normAtComplexPlaces '' B) = B)
    (hm : MeasurableSet B) :
    ∫⁻ x in B, g (normAtComplexPlaces x) ∂volume =
      ENNReal.ofReal (2 * π) ^ nrComplexPlaces K *
        ∫⁻ y in normAtComplexPlaces '' B,
          (∏ w : {w // IsComplex w}, ENNReal.ofReal (y w.val)) * g y := by
  classical
  have hB' : ∀ x : mixedSpace K,
      B.indicator (fun z ↦ g (normAtComplexPlaces z)) x =
        (normAtComplexPlaces '' B).indicator g (normAtComplexPlaces x) := fun x ↦ by
    rw [← Set.indicator_comp_right (f := normAtComplexPlaces) (g := g), hB]
    rfl
  rw [← lintegral_indicator hm, ← lintegral_comp_polarSpaceCoord_symm, polarSpaceCoord_target',
    Measure.volume_eq_prod, setLIntegral_prod]
  · simp_rw [hB', normAtComplexPlaces_polarSpaceCoord_symm]
    have hconst : ∀ y : realSpace K,
        ∫⁻ _ in Set.univ.pi (fun _ : {w : InfinitePlace K // IsComplex w} ↦ Set.Ioo (-π) π),
          (∏ w : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal (y w.val)) *
            (normAtComplexPlaces '' B).indicator g
              (normAtComplexPlaces (mixedSpaceOfRealSpace y)) =
          ((∏ w : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal (y w.val)) *
            (normAtComplexPlaces '' B).indicator g
              (normAtComplexPlaces (mixedSpaceOfRealSpace y))) *
            ENNReal.ofReal (2 * π) ^ nrComplexPlaces K := by
      intro y
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, volume_pi,
        Measure.pi_pi]
      simp_rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ]
    simp_rw [hconst]
    rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), mul_comm]
    congr 1
    let T : Set (realSpace K) :=
      Set.univ.pi fun w : InfinitePlace K ↦ if w.IsReal then Set.univ else Set.Ioi 0
    have hT_meas : MeasurableSet T :=
      MeasurableSet.univ_pi fun w ↦ by
        split_ifs
        · exact MeasurableSet.univ
        · exact measurableSet_Ioi
    have hpre_meas : MeasurableSet (mixedSpaceOfRealSpace ⁻¹' B) :=
      hm.preimage mixedSpaceOfRealSpace.continuous.measurable
    have hcongr :
        ∫⁻ y in T, (∏ w : {w // IsComplex w}, ENNReal.ofReal (y w.val)) *
          (normAtComplexPlaces '' B).indicator g (normAtComplexPlaces (mixedSpaceOfRealSpace y)) =
        ∫⁻ y in T, (mixedSpaceOfRealSpace ⁻¹' B).indicator
          (fun y ↦ (∏ w : {w // IsComplex w}, ENNReal.ofReal (y w.val)) * g y) y := by
      refine setLIntegral_congr_fun hT_meas fun y hy ↦ ?_
      have hy_nonneg : ∀ w, IsComplex w → 0 ≤ y w := fun w hw ↦ by
        have hmem := hy w (Set.mem_univ w)
        dsimp only at hmem
        rw [ite_eq_right (not_isReal_iff_isComplex.mpr hw)] at hmem
        exact hmem.le
      rw [normAtComplexPlaces_mixedSpaceOfRealSpace hy_nonneg]
      by_cases hyB : mixedSpaceOfRealSpace y ∈ B
      · have hyimg : y ∈ normAtComplexPlaces '' B :=
          ⟨mixedSpaceOfRealSpace y, hyB, normAtComplexPlaces_mixedSpaceOfRealSpace hy_nonneg⟩
        simp [Set.mem_preimage, hyB, hyimg]
      · have hyimg : y ∉ normAtComplexPlaces '' B := fun h ↦ by
          apply hyB
          rw [← hB, Set.mem_preimage, normAtComplexPlaces_mixedSpaceOfRealSpace hy_nonneg]
          exact h
        simp [Set.mem_preimage, hyB, hyimg]
    rw [hcongr, setLIntegral_indicator hpre_meas, normAtComplexPlaces_image_eq hB]
    refine setLIntegral_congr (ae_eq_set_inter .rfl (Measure.ae_eq_set_pi fun w _ ↦ ?_))
    split_ifs
    exacts [.rfl, Ioi_ae_eq_Ici]
  · refine (Measurable.mul ?_ ?_).aemeasurable
    · refine Finset.measurable_prod _ fun w _ ↦ ?_
      exact ((measurable_pi_apply w.val).comp measurable_fst).ennreal_ofReal
    · exact ((hg.comp measurable_normAtComplexPlaces).indicator hm).comp
        (measurable_polarSpaceCoord_symm K)

/-- Weighted polar-coordinate integration formula on `mixedSpace K`: for any measurable function
`f : realSpace K → ℝ≥0∞` and any measurable norm-stable set `A : Set (mixedSpace K)` satisfying
`normAtAllPlaces ⁻¹' (normAtAllPlaces '' A) = A`, integrating `f ∘ normAtAllPlaces` over `A`
reduces to integrating `(∏_{w complex} y_w) * f y` over `normAtAllPlaces '' A`. -/
theorem lintegral_normAtAllPlaces_eq_two_pow_mul_two_pi_pow
    {f : realSpace K → ℝ≥0∞} (hf : Measurable f)
    {A : Set (mixedSpace K)} (hA : normAtAllPlaces ⁻¹' (normAtAllPlaces '' A) = A)
    (hm : MeasurableSet A) :
    ∫⁻ x in A, f (normAtAllPlaces x) ∂volume =
      2 ^ nrRealPlaces K * ENNReal.ofReal (2 * π) ^ nrComplexPlaces K *
        ∫⁻ y in normAtAllPlaces '' A,
          (∏ w : {w // IsComplex w}, ENNReal.ofReal (y w.val)) * f y := by
  classical
  have hA₁ : ∀ x : mixedSpace K, x ∈ A ↔ (fun w ↦ ‖x.1 w‖, x.2) ∈ A := fun x ↦ by
    rw [← hA]
    simp_rw [Set.mem_preimage, Set.mem_image, normAtAllPlaces_norm_at_real_places]
  have hA₃ : normAtComplexPlaces ⁻¹' (normAtComplexPlaces '' plusPart A) = plusPart A := by
    refine subset_antisymm (fun x ⟨a, ha₁, ha₂⟩ ↦ ⟨?_, fun w ↦ ?_⟩) (Set.subset_preimage_image _ _)
    · rw [← hA, Set.mem_preimage, ← normAtAllPlaces_eq_of_normAtComplexPlaces_eq ha₂]
      exact Set.mem_image_of_mem normAtAllPlaces (Set.inter_subset_left ha₁)
    · have := congrFun ha₂ w.val
      rw [normAtComplexPlaces_apply_isReal, normAtComplexPlaces_apply_isReal] at this
      rw [← this]
      exact ha₁.2 w
  have hneg : ∀ s : Set {w : InfinitePlace K // IsReal w},
      ∫⁻ x in negAt s '' plusPart A, f (normAtAllPlaces x) ∂volume =
        ∫⁻ x in plusPart A, f (normAtAllPlaces x) ∂volume := by
    intro s
    have hpre : negAt s ⁻¹' (negAt s '' plusPart A) = plusPart A := by
      rw [Set.preimage_image_eq _ (negAt s).injective]
    rw [← (volume_preserving_negAt (s := s)).setLIntegral_comp_preimage_emb
      (negAt s).toHomeomorph.measurableEmbedding, hpre]
    refine setLIntegral_congr_fun (measurableSet_plusPart hm) fun x _ ↦ ?_
    congr 1
    ext w
    exact normAtPlace_negAt s x w
  have hsplit :
      ∫⁻ x in A, f (normAtAllPlaces x) ∂volume =
        2 ^ nrRealPlaces K * ∫⁻ x in plusPart A, f (normAtAllPlaces x) ∂volume := by
    rw [← setLIntegral_congr (iUnion_negAt_plusPart_ae A hA₁),
      lintegral_iUnion (fun s ↦ measurableSet_negAt_plusPart s A hm) (disjoint_negAt_plusPart A)]
    simp_rw [hneg, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_set,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hplus_eq :
      ∫⁻ x in plusPart A, f (normAtAllPlaces x) ∂volume =
        ∫⁻ x in plusPart A, f (normAtComplexPlaces x) ∂volume := by
    refine setLIntegral_congr_fun (measurableSet_plusPart hm) fun x hx ↦ ?_
    congr 1
    ext w
    obtain hw | hw := isReal_or_isComplex w
    · rw [normAtAllPlaces_apply, normAtPlace_apply_of_isReal hw,
        normAtComplexPlaces_apply_isReal ⟨w, hw⟩, Real.norm_of_nonneg (hx.2 ⟨w, hw⟩).le]
    · rw [normAtAllPlaces_apply, normAtPlace_apply_of_isComplex hw,
        normAtComplexPlaces_apply_isComplex ⟨w, hw⟩]
  have hae_img : normAtComplexPlaces '' plusPart A =ᵐ[volume] normAtAllPlaces '' A := by
    have haux : normAtAllPlaces '' A ∩ (⋂ w : {w // IsReal w}, {x | x w.val ≠ 0}) =
        normAtComplexPlaces '' plusPart A := by
      ext x
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨a, ha, rfl⟩, ha₂⟩
        refine ⟨mixedSpaceOfRealSpace (normAtAllPlaces a), ⟨?_, ?_⟩,
          normAtComplexPlaces_normAtAllPlaces a⟩
        · rw [← hA, Set.mem_preimage, normAtAllPlaces_normAtAllPlaces]
          exact Set.mem_image_of_mem normAtAllPlaces ha
        · intro w
          exact lt_of_le_of_ne' (normAtPlace_nonneg _ _) (Set.mem_iInter.mp ha₂ w)
      · rintro ⟨a, ⟨ha₁, ha₂⟩, rfl⟩
        refine ⟨⟨a, ha₁, funext fun w ↦ ?_⟩, Set.mem_iInter.mpr fun w ↦ ?_⟩
        · obtain hw | hw := isReal_or_isComplex w
          · simpa [normAtComplexPlaces_apply_isReal ⟨w, hw⟩, normAtPlace_apply_of_isReal hw]
              using (ha₂ ⟨w, hw⟩).le
          · rw [normAtAllPlaces_apply, normAtPlace_apply_of_isComplex hw,
              normAtComplexPlaces_apply_isComplex ⟨w, hw⟩]
        · simpa [Set.mem_ofPred_eq, normAtComplexPlaces_apply_isReal] using (ha₂ w).ne'
    rw [← haux]
    refine inter_ae_eq_left_of_ae_eq_univ <| ae_eq_univ.mpr <|
      Set.compl_iInter _ ▸ measure_iUnion_null_iff.mpr fun w ↦ ?_
    rw [show {x : realSpace K | x w.val ≠ 0}ᶜ = {x | x w.val = 0} by ext; simp]
    exact realSpace.volume_eq_zero w.val
  rw [hsplit, hplus_eq, lintegral_normAtComplexPlaces_eq_two_pi_pow hf hA₃
    (measurableSet_plusPart hm), ← mul_assoc, setLIntegral_congr hae_img]

end PolarIntegration

section FundamentalConeShell

variable (K : Type*) [Field K] [NumberField K]

private noncomputable def paramShell (a b : ℝ) : Set (realSpace K) :=
  Set.univ.pi fun w ↦
    @ite _ (w = dirichletUnitTheorem.w₀) (Classical.propDecidable _)
      (Set.Ioc (Real.log a / Module.finrank ℚ K) (Real.log b / Module.finrank ℚ K))
      (Set.Ico 0 1)

private theorem measurableSet_paramShell (a b : ℝ) :
    MeasurableSet (paramShell K a b) := by
  classical
  refine MeasurableSet.univ_pi fun w ↦ ?_
  split_ifs
  · exact measurableSet_Ioc
  · exact measurableSet_Ico

private theorem normAtAllPlaces_fundamentalCone_shell_eq_image {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    normAtAllPlaces ''
        (fundamentalCone K ∩ {x | mixedEmbedding.norm x ∈ Set.Ioc a b}) =
      expMapBasis '' paramShell K a b := by
  classical
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hn : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  ext x
  by_cases hx : ∀ w, 0 < x w
  · rw [← expMapBasis.right_inv (Set.mem_univ_pi.mpr hx), (injective_expMapBasis K).mem_set_image]
    set z := expMapBasis.symm x
    have hnorm_iff :
        mixedEmbedding.norm (mixedSpaceOfRealSpace (expMapBasis z)) ∈ Set.Ioc a b ↔
          z dirichletUnitTheorem.w₀ ∈
            Set.Ioc (Real.log a / Module.finrank ℚ K) (Real.log b / Module.finrank ℚ K) := by
      rw [norm_expMapBasis, ← Real.exp_natCast_mul, mul_comm (Module.finrank ℚ K : ℝ), Set.mem_Ioc,
        Set.mem_Ioc, ← Real.log_lt_iff_lt_exp ha, ← Real.le_log_iff_exp_le hb, div_lt_iff₀ hn,
        le_div_iff₀ hn]
    have hmem_iff :
        expMapBasis z ∈
            normAtAllPlaces '' (fundamentalCone K ∩ {x | mixedEmbedding.norm x ∈ Set.Ioc a b}) ↔
          mixedSpaceOfRealSpace (expMapBasis z) ∈
            fundamentalCone K ∩ {x | mixedEmbedding.norm x ∈ Set.Ioc a b} := by
      constructor
      · rintro ⟨y, ⟨hy₁, hy₂⟩, hy₃⟩
        refine ⟨?_, ?_⟩
        · rw [← normAtAllPlaces_mem_fundamentalCone_iff, hy₃] at hy₁
          exact hy₁
        · rw [Set.mem_ofPred_eq, ← norm_normAtAllPlaces, hy₃] at hy₂
          exact hy₂
      · intro h
        exact ⟨mixedSpaceOfRealSpace (expMapBasis z), h,
          normAtAllPlaces_mixedSpaceOfRealSpace (expMapBasis_nonneg z)⟩
    have hcone_iff : mixedSpaceOfRealSpace (expMapBasis z) ∈ fundamentalCone K ↔
        ∀ w, w ≠ dirichletUnitTheorem.w₀ → z w ∈ Set.Ico 0 1 := by
      rw [fundamentalCone, Set.mem_sdiff, Set.mem_preimage]
      exact (and_iff_left (norm_expMapBasis_ne_zero z)).trans (logMap_expMapBasis z)
    rw [hmem_iff]
    change (mixedSpaceOfRealSpace (expMapBasis z) ∈ fundamentalCone K ∧
        mixedEmbedding.norm (mixedSpaceOfRealSpace (expMapBasis z)) ∈ Set.Ioc a b) ↔
      z ∈ paramShell K a b
    rw [hcone_iff, hnorm_iff, paramShell, Set.mem_univ_pi]
    refine ⟨fun ⟨h₁, h₂⟩ w ↦ ?_,
      fun h ↦ ⟨fun w hw ↦ by simpa [hw] using h w, by simpa using h dirichletUnitTheorem.w₀⟩⟩
    split_ifs with hw
    · exact hw ▸ h₂
    · exact h₁ w hw
  · refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨hy, _⟩, rfl⟩
      exact (hx fun w ↦ fundamentalCone.normAtPlace_pos_of_mem hy w).elim
    · rintro ⟨y, _, rfl⟩
      exact (hx fun w ↦ expMapBasis_pos y w).elim

variable {K}

/-- Exact archimedean multiplicative Tamagawa volume of a norm shell `a < N(x) ≤ b` in the
fundamental cone `fundamentalCone K`. -/
theorem mixedMulTamagawa_fundamentalCone_shell {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    mixedMulTamagawa K
      (fundamentalCone K ∩ {x | mixedEmbedding.norm x ∈ Set.Ioc a b}) =
    2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
      ENNReal.ofReal (NumberField.Units.regulator K) *
      ENNReal.ofReal (Real.log b - Real.log a) := by
  classical
  let A : Set (mixedSpace K) :=
    fundamentalCone K ∩ {x | mixedEmbedding.norm x ∈ Set.Ioc a b}
  have hmA : MeasurableSet A :=
    (measurableSet_fundamentalCone K).inter <|
      measurableSet_Ioc.preimage (mixedEmbedding.continuous_norm K).measurable
  have hA_stable : normAtAllPlaces ⁻¹' (normAtAllPlaces '' A) = A := by
    refine subset_antisymm ?_ (Set.subset_preimage_image _ _)
    rintro x ⟨y, ⟨hy₁, hy₂⟩, hy₃⟩
    refine ⟨?_, ?_⟩
    · rw [← normAtAllPlaces_mem_fundamentalCone_iff] at hy₁ ⊢
      rwa [← hy₃]
    · rw [Set.mem_ofPred_eq, ← norm_normAtAllPlaces] at hy₂ ⊢
      rwa [← hy₃]
  let f : realSpace K → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal (∏ w : InfinitePlace K, (y w) ^ w.mult)⁻¹
  have hf_meas : Measurable f := by
    refine (Finset.measurable_prod _ fun w _ ↦ ?_).inv.ennreal_ofReal
    exact (measurable_pi_apply w).pow_const w.mult
  have hf_norm : ∀ x : mixedSpace K,
      f (normAtAllPlaces x) = ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ := fun x ↦ by
    simp only [f, mixedEmbedding.norm_apply, normAtAllPlaces_apply]
  have hstep1 :
      mixedMulTamagawa K A =
        (2 : ℝ≥0∞) ^ nrComplexPlaces K *
          (2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
            ∫⁻ y in normAtAllPlaces '' A,
              (∏ w : {w // IsComplex w}, ENNReal.ofReal (y w.val)) * f y) := by
    rw [mixedMulTamagawa_apply hmA]
    congr 1
    simp_rw [← hf_norm]
    exact lintegral_normAtAllPlaces_eq_two_pow_mul_two_pi_pow hf_meas hA_stable hmA
  rw [hstep1, normAtAllPlaces_fundamentalCone_shell_eq_image K ha hab]
  have hg_meas : Measurable fun y : realSpace K ↦
      (∏ w : {w // IsComplex w}, ENNReal.ofReal (y w.val)) * f y :=
    (Finset.measurable_prod _ fun w _ ↦ (measurable_pi_apply w.val).ennreal_ofReal).mul hf_meas
  rw [setLIntegral_expMapBasis_image (measurableSet_paramShell K a b) hg_meas]
  have hint_one :
      ∫⁻ z in paramShell K a b,
        ENNReal.ofReal (Real.exp (z dirichletUnitTheorem.w₀ * Module.finrank ℚ K)) *
          (∏ i : {w : InfinitePlace K // IsComplex w},
            ENNReal.ofReal (expMapBasis (fun w ↦ z w) i.val))⁻¹ *
          ((∏ i : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal (expMapBasis z i.val)) *
            f (expMapBasis z)) =
        volume (paramShell K a b) := by
    rw [← setLIntegral_one]
    refine setLIntegral_congr_fun (measurableSet_paramShell K a b) fun z _ ↦ ?_
    have hprod_ne_zero :
        (∏ i : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal (expMapBasis z i.val)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ENNReal.ofReal_ne_zero_iff.mpr (expMapBasis_pos _ _)
    have hprod_ne_top :
        (∏ i : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal (expMapBasis z i.val)) ≠ ⊤ :=
      ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
    have hf_val :
        f (expMapBasis z) =
          (ENNReal.ofReal (Real.exp (z dirichletUnitTheorem.w₀ * Module.finrank ℚ K)))⁻¹ := by
      dsimp only [f]
      rw [prod_expMapBasis_pow, ← Real.exp_natCast_mul, mul_comm (Module.finrank ℚ K : ℝ),
        ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
    have hexp_ne_zero :
        ENNReal.ofReal (Real.exp (z dirichletUnitTheorem.w₀ * Module.finrank ℚ K)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
    rw [hf_val, mul_assoc, ← mul_assoc _ (∏ i : {w // IsComplex w}, _),
      ENNReal.inv_mul_cancel hprod_ne_zero hprod_ne_top, one_mul,
      ENNReal.mul_inv_cancel hexp_ne_zero ENNReal.ofReal_ne_top]
  rw [hint_one]
  have hvol_shell :
      volume (paramShell K a b) =
        ENNReal.ofReal (Real.log b - Real.log a) / (Module.finrank ℚ K : ℝ≥0∞) := by
    have hn : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
    rw [paramShell, volume_pi, Measure.pi_pi,
      Finset.prod_eq_single dirichletUnitTheorem.w₀]
    · rw [ite_eq_left rfl, Real.volume_Ioc, ← sub_div, ENNReal.ofReal_div_of_pos hn,
        ENNReal.ofReal_natCast]
    · intro w _ hw
      rw [ite_eq_right hw, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hvol_shell]
  have hn_ne_zero : (Module.finrank ℚ K : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have htwo_ne_zero : (2 : ℝ≥0∞) ^ nrComplexPlaces K ≠ 0 :=
    pow_ne_zero _ two_ne_zero
  have htwo_ne_top : (2 : ℝ≥0∞) ^ nrComplexPlaces K ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hn_cancel :
      (Module.finrank ℚ K : ℝ≥0∞) *
          (ENNReal.ofReal (Real.log b - Real.log a) / (Module.finrank ℚ K : ℝ≥0∞)) =
        ENNReal.ofReal (Real.log b - Real.log a) := by
    rw [div_eq_mul_inv, mul_left_comm,
      ENNReal.mul_inv_cancel hn_ne_zero (ENNReal.natCast_ne_top _), mul_one]
  calc
    (2 : ℝ≥0∞) ^ nrComplexPlaces K *
        (2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
          ((2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K * ENNReal.ofReal (regulator K) *
            (Module.finrank ℚ K : ℝ≥0∞) *
            (ENNReal.ofReal (Real.log b - Real.log a) / (Module.finrank ℚ K : ℝ≥0∞))))
      = ((2 : ℝ≥0∞) ^ nrComplexPlaces K * (2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K) *
          (2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
            ENNReal.ofReal (regulator K)) *
          ((Module.finrank ℚ K : ℝ≥0∞) *
            (ENNReal.ofReal (Real.log b - Real.log a) / (Module.finrank ℚ K : ℝ≥0∞))) := by ring
    _ = 1 * (2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
            ENNReal.ofReal (regulator K)) *
          ENNReal.ofReal (Real.log b - Real.log a) := by
        rw [← ENNReal.inv_pow, ENNReal.mul_inv_cancel htwo_ne_zero htwo_ne_top, hn_cancel]
    _ = 2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
          ENNReal.ofReal (regulator K) * ENNReal.ofReal (Real.log b - Real.log a) := by
        rw [one_mul]

/-- Exact archimedean multiplicative Tamagawa volume of the unit logarithmic shell
`1 < N(x) ≤ exp 1` in `fundamentalCone K`. -/
theorem mixedMulTamagawa_fundamentalCone_unitShell :
    mixedMulTamagawa K
      (fundamentalCone K ∩ {x | mixedEmbedding.norm x ∈ Set.Ioc 1 (Real.exp 1)}) =
    2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
      ENNReal.ofReal (NumberField.Units.regulator K) := by
  rw [mixedMulTamagawa_fundamentalCone_shell zero_lt_one (Real.one_le_exp zero_le_one),
    Real.log_exp, Real.log_one, sub_zero, ENNReal.ofReal_one, mul_one]

end FundamentalConeShell

section UnitFundamentalDomainMixed

private theorem existsUnique_fin_arg_mul_exp_mem_Ioc {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ≠ 0) :
    ∃! k : Fin m,
      Complex.arg (Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / m)) * z) ∈
        Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi / m) := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge_one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set L : ℝ := 2 * Real.pi / m
  have hL_pos : 0 < L := div_pos Real.two_pi_pos hm_real
  have hL_le : L ≤ 2 * Real.pi := div_le_self Real.two_pi_pos.le hm_ge_one
  have hmL : (m : ℝ) * L = 2 * Real.pi := mul_div_cancel₀ _ hm_real.ne'
  set θ : ℝ := Complex.arg z
  have harg_eq : ∀ k : ℕ,
      Complex.arg (Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / m)) * z) =
        toIocMod Real.two_pi_pos (-Real.pi) (θ + k * L) := by
    intro k
    have hz_eq :
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / m)) * z =
          ((‖z‖ : ℝ) : ℂ) * Complex.exp (((θ + k * L : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [L, θ, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_natCast, Complex.ofReal_ofNat]
      ring
    rw [hz_eq, Complex.arg_ofReal_mul (norm_pos_iff.mpr hz) _, Complex.arg_exp_mul_I]
  set n : ℤ := ⌈(θ + Real.pi) / L⌉ - 1
  have hmem_iff : ∀ k : ℕ,
      Complex.arg (Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / m)) * z) ∈
          Set.Ioc (-Real.pi) (-Real.pi + L) ↔
        ∃ q : ℤ, q * (m : ℤ) - (k : ℤ) = n := by
    intro k
    rw [harg_eq k]
    constructor
    · intro h
      set q : ℤ := toIocDiv Real.two_pi_pos (-Real.pi) (θ + k * L)
      have hsub : toIocMod Real.two_pi_pos (-Real.pi) (θ + k * L) =
          θ + k * L - q * (2 * Real.pi) := by
        have := toIocMod_sub_self_eq_mul Real.two_pi_pos (-Real.pi) (θ + k * L)
        linarith
      rw [hsub, Set.mem_Ioc] at h
      have hqmL : (q : ℝ) * (2 * Real.pi) = (q : ℝ) * (m : ℝ) * L := by
        rw [mul_assoc, hmL]
      have h1 : ((q * (m : ℤ) - (k : ℤ) : ℤ) : ℝ) < (θ + Real.pi) / L := by
        rw [lt_div_iff₀ hL_pos]
        push_cast
        linarith [h.1, hqmL]
      have h2 : (θ + Real.pi) / L ≤ ((q * (m : ℤ) - (k : ℤ) + 1 : ℤ) : ℝ) := by
        rw [div_le_iff₀ hL_pos]
        push_cast
        linarith [h.2, hqmL]
      have hceil : ⌈(θ + Real.pi) / L⌉ = q * (m : ℤ) - (k : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]
        refine ⟨?_, h2⟩
        push_cast at h1 ⊢
        linarith
      exact ⟨q, by omega⟩
    · rintro ⟨q, hq⟩
      have hceil : ⌈(θ + Real.pi) / L⌉ = q * (m : ℤ) - (k : ℤ) + 1 := by omega
      have ⟨h1, h2⟩ := Int.ceil_eq_iff.mp hceil
      have hqmL : (q : ℝ) * (2 * Real.pi) = (q : ℝ) * (m : ℝ) * L := by
        rw [mul_assoc, hmL]
      set c : ℝ := θ + k * L - q * (2 * Real.pi)
      have hc_lo : -Real.pi < c := by
        have h1' : ((q : ℝ) * (m : ℝ) - (k : ℝ)) < (θ + Real.pi) / L := by
          push_cast at h1
          linarith
        rw [lt_div_iff₀ hL_pos] at h1'
        dsimp only [c]
        linarith [hqmL]
      have hc_hi : c ≤ -Real.pi + L := by
        have h2' : (θ + Real.pi) / L ≤ (q : ℝ) * (m : ℝ) - (k : ℝ) + 1 := by
          push_cast at h2
          linarith
        rw [div_le_iff₀ hL_pos] at h2'
        dsimp only [c]
        linarith [hqmL]
      have hmod : toIocMod Real.two_pi_pos (-Real.pi) (θ + k * L) = c := by
        rw [toIocMod_eq_iff]
        refine ⟨⟨hc_lo, hc_hi.trans (by linarith)⟩, q, ?_⟩
        rw [zsmul_eq_mul]
        dsimp only [c]
        ring
      rw [hmod]
      exact ⟨hc_lo, hc_hi⟩
  have hm_int_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  let k0_int : ℤ := (-n) % (m : ℤ)
  have hk0_nonneg : 0 ≤ k0_int := Int.emod_nonneg (-n) hm_int_pos.ne'
  have hk0_lt : k0_int < m := Int.emod_lt_of_pos (-n) hm_int_pos
  let k0 : Fin m := ⟨k0_int.toNat, by omega⟩
  have hk0_spec : -((-n) / (m : ℤ)) * (m : ℤ) - (k0.val : ℤ) = n := by
    have hcoe : (k0.val : ℤ) = k0_int := Int.toNat_of_nonneg hk0_nonneg
    have hdiv := Int.mul_ediv_add_emod (-n) (m : ℤ)
    rw [hcoe]
    dsimp only [k0_int]
    linarith
  refine ⟨k0, (hmem_iff k0.val).mpr ⟨-((-n) / (m : ℤ)), hk0_spec⟩, ?_⟩
  intro k hk
  obtain ⟨q, hq⟩ := (hmem_iff k.val).mp hk
  set q0 : ℤ := -((-n) / (m : ℤ))
  have hdiff : (q - q0) * (m : ℤ) = (k.val : ℤ) - (k0.val : ℤ) := by linarith
  have hlt1 : (k.val : ℤ) < m := Int.ofNat_lt.mpr k.isLt
  have hlt2 : (k0.val : ℤ) < m := Int.ofNat_lt.mpr k0.isLt
  have hq_eq : q - q0 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : q - q0 ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ q - q0 := by omega
      nlinarith
  have hk_eq : (k.val : ℤ) = (k0.val : ℤ) := by
    rw [hq_eq, zero_mul] at hdiff
    omega
  exact Fin.ext (Int.ofNat.inj hk_eq)

variable (K : Type*) [Field K] [NumberField K]

/-- Explicit measurable fundamental domain for the full unit group `(𝓞 K)ˣ` acting on the nonzero-
norm locus of `mixedSpace K`, obtained by slicing `fundamentalCone K` by the sign at a real place
or by an angular sector of width `2π / w_K` at a complex place. -/
noncomputable def unitFundamentalDomainMixed : Set (mixedSpace K) :=
  @dite _ (dirichletUnitTheorem.w₀ (K := K)).IsReal (Classical.propDecidable _)
    (fun hw ↦ {x ∈ fundamentalCone K | 0 < x.1 ⟨dirichletUnitTheorem.w₀, hw⟩})
    (fun hw ↦ {x ∈ fundamentalCone K |
      Complex.arg (x.2 ⟨dirichletUnitTheorem.w₀, not_isReal_iff_isComplex.mp hw⟩) ∈
        Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi / torsionOrder K)})

/-- `unitFundamentalDomainMixed K` is contained in `fundamentalCone K`. -/
theorem unitFundamentalDomainMixed_subset_fundamentalCone :
    unitFundamentalDomainMixed K ⊆ fundamentalCone K := by
  classical
  dsimp only [unitFundamentalDomainMixed]
  split_ifs <;> exact Set.sep_subset _ _

/-- `unitFundamentalDomainMixed K` is measurable. -/
theorem measurableSet_unitFundamentalDomainMixed :
    MeasurableSet (unitFundamentalDomainMixed K) := by
  classical
  dsimp only [unitFundamentalDomainMixed]
  split_ifs with hw
  · exact (measurableSet_fundamentalCone K).inter <|
      measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_fst)
  · exact (measurableSet_fundamentalCone K).inter <|
      measurableSet_Ioc.preimage
        (Complex.measurable_arg.comp ((measurable_pi_apply _).comp measurable_snd))

variable {K}

/-- `unitFundamentalDomainMixed K` is invariant under scaling by positive real numbers. -/
theorem smul_mem_unitFundamentalDomainMixed_iff {c : ℝ} (hc : 0 < c) {x : mixedSpace K} :
    c • x ∈ unitFundamentalDomainMixed K ↔ x ∈ unitFundamentalDomainMixed K := by
  classical
  dsimp only [unitFundamentalDomainMixed]
  split_ifs with hw
  · simp only [Set.mem_sep_iff, fundamentalCone.smul_mem_iff_mem hc.ne', Prod.smul_fst,
      Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hc]
  · simp only [Set.mem_sep_iff, fundamentalCone.smul_mem_iff_mem hc.ne', Prod.smul_snd,
      Pi.smul_apply, Complex.real_smul, Complex.arg_ofReal_mul hc]

/-- Every element of `fundamentalCone K` has a unique translate under `torsion K` in
`unitFundamentalDomainMixed K`. -/
theorem existsUnique_torsion_smul_mem_unitFundamentalDomainMixed {x : mixedSpace K}
    (hx : x ∈ fundamentalCone K) :
    ∃! ζ : torsion K, (ζ : (𝓞 K)ˣ) • x ∈ unitFundamentalDomainMixed K := by
  classical
  let w₀ : InfinitePlace K := dirichletUnitTheorem.w₀
  dsimp only [unitFundamentalDomainMixed]
  split_ifs with hw
  · have hcoord_ne : x.1 ⟨w₀, hw⟩ ≠ 0 := by
      have hpos := fundamentalCone.normAtPlace_pos_of_mem hx w₀
      rw [normAtPlace_apply_of_isReal hw] at hpos
      exact norm_pos_iff.mp hpos
    have htors_sign : ∀ ζ : torsion K,
        (mixedEmbedding K ((ζ : (𝓞 K)ˣ) : K)).1 ⟨w₀, hw⟩ = 1 ∨
          (mixedEmbedding K ((ζ : (𝓞 K)ˣ) : K)).1 ⟨w₀, hw⟩ = -1 := by
      intro ζ
      have habs : |(mixedEmbedding K ((ζ : (𝓞 K)ˣ) : K)).1 ⟨w₀, hw⟩| = 1 := by
        rw [← Real.norm_eq_abs, ← normAtPlace_apply_of_isReal hw, normAtPlace_apply,
          (mem_torsion K).mp ζ.property w₀]
      exact eq_or_eq_neg_of_abs_eq habs
    have hreal_inj : ∀ ζ₁ ζ₂ : torsion K,
        (mixedEmbedding K ((ζ₁ : (𝓞 K)ˣ) : K)).1 ⟨w₀, hw⟩ =
          (mixedEmbedding K ((ζ₂ : (𝓞 K)ˣ) : K)).1 ⟨w₀, hw⟩ → ζ₁ = ζ₂ := by
      intro ζ₁ ζ₂ h
      apply Subtype.ext
      apply NumberField.Units.coe_injective K
      rw [mixedEmbedding_apply_isReal, mixedEmbedding_apply_isReal] at h
      exact (embedding_of_isReal hw).injective h
    have hsmul_coord : ∀ ζ : torsion K,
        ((ζ : (𝓞 K)ˣ) • x).1 ⟨w₀, hw⟩ =
          (mixedEmbedding K ((ζ : (𝓞 K)ˣ) : K)).1 ⟨w₀, hw⟩ * x.1 ⟨w₀, hw⟩ := fun _ ↦ rfl
    have hneg_one_mem : (-1 : (𝓞 K)ˣ) ∈ torsion K := neg_one_mem_torsion
    let negOne : torsion K := ⟨-1, hneg_one_mem⟩
    have hneg_one_coord :
        (mixedEmbedding K ((negOne : (𝓞 K)ˣ) : K)).1 ⟨w₀, hw⟩ = -1 := by
      rw [mixedEmbedding_apply_isReal]
      change embedding_of_isReal hw ((-1 : (𝓞 K)ˣ) : K) = -1
      rw [NumberField.Units.coe_neg_one, map_neg, map_one]
    have hone_coord :
        (mixedEmbedding K (((1 : torsion K) : (𝓞 K)ˣ) : K)).1 ⟨w₀, hw⟩ = 1 := by
      rw [mixedEmbedding_apply_isReal]
      change embedding_of_isReal hw ((1 : (𝓞 K)ˣ) : K) = 1
      rw [NumberField.Units.coe_one, map_one]
    rcases lt_or_gt_of_ne hcoord_ne with hneg | hpos
    · refine ⟨negOne, ⟨fundamentalCone.torsion_smul_mem_of_mem hx negOne.property, ?_⟩, ?_⟩
      · change 0 < ((negOne : (𝓞 K)ˣ) • x).1 ⟨w₀, hw⟩
        rw [hsmul_coord, hneg_one_coord, neg_mul, one_mul, neg_pos]
        exact hneg
      · intro ζ hζ
        apply hreal_inj
        rcases htors_sign ζ with h1 | hm1
        · exfalso
          have hgt : 0 < ((ζ : (𝓞 K)ˣ) • x).1 ⟨w₀, hw⟩ := hζ.2
          rw [hsmul_coord, h1, one_mul] at hgt
          linarith
        · rw [hm1, hneg_one_coord]
    · refine ⟨1, ⟨by simpa using hx, by simpa using hpos⟩, ?_⟩
      intro ζ hζ
      apply hreal_inj
      rcases htors_sign ζ with h1 | hm1
      · rw [h1, hone_coord]
      · exfalso
        have hgt : 0 < ((ζ : (𝓞 K)ˣ) • x).1 ⟨w₀, hw⟩ := hζ.2
        rw [hsmul_coord, hm1, neg_mul, one_mul] at hgt
        linarith
  · have hwc : w₀.IsComplex := not_isReal_iff_isComplex.mp hw
    have hz_ne : x.2 ⟨w₀, hwc⟩ ≠ 0 := by
      have hpos := fundamentalCone.normAtPlace_pos_of_mem hx w₀
      rw [normAtPlace_apply_of_isComplex hwc] at hpos
      exact norm_pos_iff.mp hpos
    let m : ℕ := torsionOrder K
    have hm_pos : 0 < m := torsionOrder_pos K
    obtain ⟨k0, hk0_mem, hk0_uniq⟩ :=
      existsUnique_fin_arg_mul_exp_mem_Ioc hm_pos hz_ne
    have hmap_tors :
        (torsion K).map (NumberField.Units.complexEmbedding w₀.embedding) =
          rootsOfUnity m ℂ :=
      NumberField.Units.map_complexEmbedding_torsion K w₀.embedding
    have hexp_mem : ∀ k : Fin m,
        ∃! ζ : torsion K,
          w₀.embedding ((ζ : (𝓞 K)ˣ) : K) =
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / m)) := by
      intro k
      have hne0 : Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / m)) ≠ 0 :=
        Complex.exp_ne_zero _
      let uC : ℂˣ := _root_.Units.mk0 _ hne0
      have huC_mem : uC ∈ rootsOfUnity m ℂ := by
        rw [Complex.mem_rootsOfUnity m uC]
        exact ⟨k.val, k.isLt, rfl⟩
      rw [← hmap_tors] at huC_mem
      obtain ⟨ζ, hζ_tors, hζ_eq⟩ := huC_mem
      refine ⟨⟨ζ, hζ_tors⟩, ?_, ?_⟩
      · have := congrArg _root_.Units.val hζ_eq
        simpa [uC] using this
      · intro ζ' hζ'
        apply Subtype.ext
        apply NumberField.Units.coe_injective K
        apply w₀.embedding.injective
        have := congrArg _root_.Units.val hζ_eq
        simpa [uC] using hζ'.trans this.symm
    obtain ⟨ζ0, hζ0_eq, _⟩ := hexp_mem k0
    have hsmul_coord : ∀ ζ : torsion K,
        ((ζ : (𝓞 K)ˣ) • x).2 ⟨w₀, hwc⟩ =
          w₀.embedding ((ζ : (𝓞 K)ˣ) : K) * x.2 ⟨w₀, hwc⟩ := fun ζ ↦ by
      simp [unitSMul_smul, mixedEmbedding_apply_isComplex]
    refine ⟨ζ0, ⟨fundamentalCone.torsion_smul_mem_of_mem hx ζ0.property, ?_⟩, ?_⟩
    · rw [hsmul_coord, hζ0_eq]
      exact hk0_mem
    · intro ζ hζ
      have hu_mem : NumberField.Units.complexEmbedding w₀.embedding (ζ : (𝓞 K)ˣ) ∈
          rootsOfUnity m ℂ := by
        rw [← hmap_tors]
        exact ⟨ζ.val, ζ.property, rfl⟩
      rw [Complex.mem_rootsOfUnity m] at hu_mem
      obtain ⟨k, hk_lt, hk_eq⟩ := hu_mem
      have harg_k : Complex.arg (Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / m)) *
          x.2 ⟨w₀, hwc⟩) ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi / m) := by
        have hval : Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / m)) =
            w₀.embedding ((ζ : (𝓞 K)ˣ) : K) := by
          simpa using hk_eq
        rw [hval, ← hsmul_coord]
        exact hζ.2
      have hk_eq_k0 : (⟨k, hk_lt⟩ : Fin m) = k0 := hk0_uniq ⟨k, hk_lt⟩ harg_k
      have hζ_val : w₀.embedding ((ζ : (𝓞 K)ˣ) : K) =
          Complex.exp (2 * Real.pi * Complex.I * ((k0 : ℝ) / m)) := by
        have : k = k0.val := congrArg Fin.val hk_eq_k0
        subst this
        simpa using hk_eq.symm
      exact (hexp_mem k0).unique hζ_val hζ0_eq

/-- Every point `x : mixedSpace K` of nonzero norm has a unique `(𝓞 K)ˣ`-translate in
`unitFundamentalDomainMixed K`. -/
theorem existsUnique_unit_smul_mem_unitFundamentalDomainMixed {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) :
    ∃! u : (𝓞 K)ˣ, u • x ∈ unitFundamentalDomainMixed K := by
  obtain ⟨u₁, hu₁⟩ := fundamentalCone.exists_unit_smul_mem hx
  obtain ⟨ζ, hζ, _⟩ := existsUnique_torsion_smul_mem_unitFundamentalDomainMixed hu₁
  refine ⟨(ζ : (𝓞 K)ˣ) * u₁, by dsimp only; rw [mul_smul]; exact hζ, ?_⟩
  intro u₂ hu₂
  set u := (ζ : (𝓞 K)ˣ) * u₁
  have hu : u • x ∈ unitFundamentalDomainMixed K := by rw [mul_smul]; exact hζ
  have hu_cone : u • x ∈ fundamentalCone K :=
    unitFundamentalDomainMixed_subset_fundamentalCone K hu
  have hu₂_cone : u₂ • x ∈ fundamentalCone K :=
    unitFundamentalDomainMixed_subset_fundamentalCone K hu₂
  have hact : (u₂ * u⁻¹) • (u • x) = u₂ • x := by
    rw [mul_smul, inv_smul_smul]
  have htors : u₂ * u⁻¹ ∈ torsion K := by
    rw [← fundamentalCone.unit_smul_mem_iff_mem_torsion hu_cone, hact]
    exact hu₂_cone
  have huniq := existsUnique_torsion_smul_mem_unitFundamentalDomainMixed hu_cone
  have h1 : (⟨u₂ * u⁻¹, htors⟩ : torsion K) = 1 :=
    huniq.unique (by change (u₂ * u⁻¹) • (u • x) ∈ _; rw [hact]; exact hu₂)
      (by change (1 : (𝓞 K)ˣ) • (u • x) ∈ _; rw [one_smul]; exact hu)
  have h2 : u₂ * u⁻¹ = 1 := congrArg Subtype.val h1
  exact mul_inv_eq_one.mp h2

variable (K)

/-- The `torsion K`-translates of `unitFundamentalDomainMixed K` are pairwise disjoint. -/
theorem pairwise_disjoint_torsion_smul_unitFundamentalDomainMixed :
    Pairwise (Disjoint on fun ζ : torsion K ↦ (ζ : (𝓞 K)ˣ) • unitFundamentalDomainMixed K) := by
  intro ζ₁ ζ₂ hne
  refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hy₁ hy₂
  have hy_cone : y ∈ fundamentalCone K := by
    have h1 := fundamentalCone.torsion_smul_mem_of_mem
      (unitFundamentalDomainMixed_subset_fundamentalCone K hy₁) ζ₁.property
    rwa [smul_inv_smul] at h1
  have huniq := existsUnique_torsion_smul_mem_unitFundamentalDomainMixed hy_cone
  have heq : ζ₁⁻¹ = ζ₂⁻¹ := huniq.unique hy₁ hy₂
  exact hne (inv_injective heq)

/-- The `torsion K`-translates of `unitFundamentalDomainMixed K` cover `fundamentalCone K`. -/
theorem iUnion_torsion_smul_unitFundamentalDomainMixed :
    (⋃ ζ : torsion K, (ζ : (𝓞 K)ˣ) • unitFundamentalDomainMixed K) = fundamentalCone K := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨ζ, hζ⟩
    have h1 := fundamentalCone.torsion_smul_mem_of_mem
      (unitFundamentalDomainMixed_subset_fundamentalCone K hζ) ζ.property
    rwa [smul_inv_smul] at h1
  · intro hx
    obtain ⟨ζ, hζ, _⟩ := existsUnique_torsion_smul_mem_unitFundamentalDomainMixed hx
    refine ⟨ζ⁻¹, ?_⟩
    change ((ζ⁻¹ : torsion K) : (𝓞 K)ˣ)⁻¹ • x ∈ unitFundamentalDomainMixed K
    rw [Subgroup.coe_inv, inv_inv]
    exact hζ

variable {K}

/-- Exact archimedean multiplicative Tamagawa volume of a norm shell `a < N(x) ≤ b` in
`unitFundamentalDomainMixed K`. -/
theorem mixedMulTamagawa_unitFundamentalDomainMixed_shell {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    mixedMulTamagawa K
      (unitFundamentalDomainMixed K ∩ {x | mixedEmbedding.norm x ∈ Set.Ioc a b}) =
    (2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
      ENNReal.ofReal (NumberField.Units.regulator K) /
      (NumberField.Units.torsionOrder K : ℝ≥0∞)) *
      ENNReal.ofReal (Real.log b - Real.log a) := by
  classical
  let D := unitFundamentalDomainMixed K
  let S : Set (mixedSpace K) := {x | mixedEmbedding.norm x ∈ Set.Ioc a b}
  have hmS : MeasurableSet S :=
    measurableSet_Ioc.preimage (mixedEmbedding.continuous_norm K).measurable
  have hmDS : MeasurableSet (D ∩ S) := (measurableSet_unitFundamentalDomainMixed K).inter hmS
  have hsmul_inter : ∀ ζ : torsion K, (ζ : (𝓞 K)ˣ) • (D ∩ S) = ((ζ : (𝓞 K)ˣ) • D) ∩ S := by
    intro ζ
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_inter_iff, S, Set.mem_ofPred_eq,
      norm_unit_smul]
  have hunion :
      (⋃ ζ : torsion K, (ζ : (𝓞 K)ˣ) • (D ∩ S)) = fundamentalCone K ∩ S := by
    simp_rw [hsmul_inter, ← Set.iUnion_inter]
    rw [iUnion_torsion_smul_unitFundamentalDomainMixed K]
  have hdisj : Pairwise (Disjoint on fun ζ : torsion K ↦ (ζ : (𝓞 K)ˣ) • (D ∩ S)) := by
    intro ζ₁ ζ₂ hne
    dsimp only [Function.onFun]
    rw [hsmul_inter, hsmul_inter]
    exact (pairwise_disjoint_torsion_smul_unitFundamentalDomainMixed K hne).mono
      Set.inter_subset_left Set.inter_subset_left
  have hm_smul : ∀ ζ : torsion K, MeasurableSet ((ζ : (𝓞 K)ˣ) • (D ∩ S)) := fun ζ ↦
    hmDS.const_smul (ζ : (𝓞 K)ˣ)
  have hvol_cone :
      mixedMulTamagawa K (fundamentalCone K ∩ S) =
        (torsionOrder K : ℝ≥0∞) * mixedMulTamagawa K (D ∩ S) := by
    let _ := Fintype.ofFinite (torsion K)
    rw [← hunion, measure_iUnion hdisj hm_smul]
    simp_rw [measure_smul, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, torsionOrder]
  have hw_ne_zero : (torsionOrder K : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hw_ne_top : (torsionOrder K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hw_cancel :
      ((torsionOrder K : ℝ≥0∞) * mixedMulTamagawa K (D ∩ S)) / (torsionOrder K : ℝ≥0∞) =
        mixedMulTamagawa K (D ∩ S) := by
    rw [div_eq_mul_inv, mul_comm (torsionOrder K : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel hw_ne_zero hw_ne_top, mul_one]
  calc
    mixedMulTamagawa K (D ∩ S)
      = ((torsionOrder K : ℝ≥0∞) * mixedMulTamagawa K (D ∩ S)) / (torsionOrder K : ℝ≥0∞) :=
        hw_cancel.symm
    _ = mixedMulTamagawa K (fundamentalCone K ∩ S) / (torsionOrder K : ℝ≥0∞) := by
        rw [hvol_cone]
    _ = (2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
          ENNReal.ofReal (NumberField.Units.regulator K) /
          (NumberField.Units.torsionOrder K : ℝ≥0∞)) *
          ENNReal.ofReal (Real.log b - Real.log a) := by
        rw [mixedMulTamagawa_fundamentalCone_shell ha hab, ENNReal.mul_div_right_comm]

/-- Exact archimedean multiplicative Tamagawa volume of the unit logarithmic shell
`1 < N(x) ≤ exp 1` in `unitFundamentalDomainMixed K`. -/
theorem mixedMulTamagawa_unitFundamentalDomainMixed_unitShell :
    mixedMulTamagawa K
      (unitFundamentalDomainMixed K ∩ {x | mixedEmbedding.norm x ∈ Set.Ioc 1 (Real.exp 1)}) =
    2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
      ENNReal.ofReal (NumberField.Units.regulator K) /
      (NumberField.Units.torsionOrder K : ℝ≥0∞) := by
  rw [mixedMulTamagawa_unitFundamentalDomainMixed_shell zero_lt_one (Real.one_le_exp zero_le_one),
    Real.log_exp, Real.log_one, sub_zero, ENNReal.ofReal_one, mul_one]

end UnitFundamentalDomainMixed

section InfiniteAdeleUnits

variable (K : Type*) [Field K]

/-- The diagonal group homomorphism embedding global units `(𝓞 K)ˣ` into `(InfiniteAdeleRing K)ˣ`.
-/
noncomputable def unitEmbeddingInf : (𝓞 K)ˣ →* (InfiniteAdeleRing K)ˣ :=
  _root_.Units.map ((algebraMap K (InfiniteAdeleRing K)).toMonoidHom.comp
    (algebraMap (𝓞 K) K).toMonoidHom)

variable {K} in
@[simp]
theorem coe_unitEmbeddingInf (u : (𝓞 K)ˣ) :
    ((unitEmbeddingInf K u : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) =
      algebraMap K (InfiniteAdeleRing K) (u : K) := by
  simp only [unitEmbeddingInf, _root_.Units.coe_map, MonoidHom.coe_comp, Function.comp_apply]
  rfl

/-- The diagonal multiplicative action of `(𝓞 K)ˣ` on `(InfiniteAdeleRing K)ˣ`. -/
noncomputable instance instUnitSMulInfAdeleUnits :
    SMul (𝓞 K)ˣ (InfiniteAdeleRing K)ˣ where
  smul u x := unitEmbeddingInf K u * x

/-- The diagonal multiplicative action of `(𝓞 K)ˣ` on `(InfiniteAdeleRing K)ˣ` is a group action.
-/
noncomputable instance instUnitMulActionInfAdeleUnits :
    MulAction (𝓞 K)ˣ (InfiniteAdeleRing K)ˣ where
  one_smul x := by change unitEmbeddingInf K 1 * x = x; simp
  mul_smul u v x := by
    change unitEmbeddingInf K (u * v) * x = unitEmbeddingInf K u * (unitEmbeddingInf K v * x)
    rw [map_mul, mul_assoc]

/-- Left multiplication by a fixed unit `u : (𝓞 K)ˣ` is continuous on `(InfiniteAdeleRing K)ˣ`. -/
instance instContinuousConstSMulInfAdeleUnits :
    ContinuousConstSMul (𝓞 K)ˣ (InfiniteAdeleRing K)ˣ :=
  ⟨fun u ↦ continuous_const_mul (unitEmbeddingInf K u)⟩

/-- The canonical multiplicative embedding `(InfiniteAdeleRing K)ˣ →* mixedSpace K` obtained by
restricting `InfiniteAdeleRing.homeomorphMixedSpace K` to units. -/
noncomputable def infAdeleUnitsToMixed : (InfiniteAdeleRing K)ˣ →* mixedSpace K where
  toFun x := InfiniteAdeleRing.homeomorphMixedSpace K (x : InfiniteAdeleRing K)
  map_one' := by
    rw [InfiniteAdeleRing.homeomorphMixedSpace_apply, _root_.Units.val_one, map_one]
  map_mul' x y := by
    rw [InfiniteAdeleRing.homeomorphMixedSpace_apply, InfiniteAdeleRing.homeomorphMixedSpace_apply,
      InfiniteAdeleRing.homeomorphMixedSpace_apply, _root_.Units.val_mul, map_mul]

variable {K} in
@[simp]
theorem infAdeleUnitsToMixed_apply (x : (InfiniteAdeleRing K)ˣ) :
    infAdeleUnitsToMixed K x =
      InfiniteAdeleRing.homeomorphMixedSpace K (x : InfiniteAdeleRing K) := by
  simp only [infAdeleUnitsToMixed, MonoidHom.coe_mk, OneHom.coe_mk]

/-- `infAdeleUnitsToMixed K` is equivariant for the `(𝓞 K)ˣ`-actions. -/
theorem infAdeleUnitsToMixed_unit_smul (u : (𝓞 K)ˣ) (x : (InfiniteAdeleRing K)ˣ) :
    infAdeleUnitsToMixed K (u • x) = u • infAdeleUnitsToMixed K x := by
  change infAdeleUnitsToMixed K (unitEmbeddingInf K u * x) = u • infAdeleUnitsToMixed K x
  rw [infAdeleUnitsToMixed_apply, infAdeleUnitsToMixed_apply,
    InfiniteAdeleRing.homeomorphMixedSpace_apply, InfiniteAdeleRing.homeomorphMixedSpace_apply,
    _root_.Units.val_mul, map_mul, coe_unitEmbeddingInf,
    ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, unitSMul_smul]

variable [NumberField K]

/-- `infAdeleUnitsToMixed K` is an open embedding of `(InfiniteAdeleRing K)ˣ` into `mixedSpace K`.
-/
theorem isOpenEmbedding_infAdeleUnitsToMixed :
    Topology.IsOpenEmbedding (infAdeleUnitsToMixed K) := by
  let eEquiv : (InfiniteAdeleRing K)ˣ ≃* (mixedSpace K)ˣ :=
    _root_.Units.mapEquiv (InfiniteAdeleRing.ringEquiv_mixedSpace K).toMulEquiv
  let e : (InfiniteAdeleRing K)ˣ ≃ₜ (mixedSpace K)ˣ :=
    { toEquiv := eEquiv.toEquiv
      continuous_toFun := (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).units_map _
      continuous_invFun := (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K).units_map _ }
  have hcomp :
      ⇑(infAdeleUnitsToMixed K) = (_root_.Units.val : (mixedSpace K)ˣ → mixedSpace K) ∘ ⇑e :=
    funext fun x ↦ by
      rw [Function.comp_apply, infAdeleUnitsToMixed_apply,
        InfiniteAdeleRing.homeomorphMixedSpace_apply]
      rfl
  rw [hcomp]
  exact (IsOpenUnits.isOpenEmbedding_unitsVal (M := mixedSpace K)).comp e.isOpenEmbedding

variable {K} in
/-- `infAdeleUnitsToMixed K` carries the norm on `InfiniteAdeleRing K` to `mixedEmbedding.norm`. -/
theorem mixedEmbedding_norm_infAdeleUnitsToMixed (x : (InfiniteAdeleRing K)ˣ) :
    mixedEmbedding.norm (infAdeleUnitsToMixed K x) = ‖(x : InfiniteAdeleRing K)‖ := by
  rw [infAdeleUnitsToMixed_apply, InfiniteAdeleRing.homeomorphMixedSpace_apply,
    InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  exact InfiniteAdeleRing.mixedEmbedding_norm_ringEquiv_mixedSpace K (x : InfiniteAdeleRing K)

variable {K} in
/-- The image of any infinite idele under `infAdeleUnitsToMixed K` has nonzero mixed norm. -/
theorem mixedEmbedding_norm_infAdeleUnitsToMixed_ne_zero (x : (InfiniteAdeleRing K)ˣ) :
    mixedEmbedding.norm (infAdeleUnitsToMixed K x) ≠ 0 := by
  have hu : IsUnit (infAdeleUnitsToMixed K x) :=
    isUnit_iff_exists_inv.mpr ⟨infAdeleUnitsToMixed K x⁻¹, by
      rw [← map_mul, mul_inv_cancel, map_one]⟩
  exact TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mp hu

/-- The archimedean multiplicative Tamagawa measure on `(InfiniteAdeleRing K)ˣ`, defined as the
pullback (`comap`) of `mixedMulTamagawa K` along the open embedding
`x ↦ InfiniteAdeleRing.homeomorphMixedSpace K (x : InfiniteAdeleRing K)`. -/
noncomputable def infAdeleMulTamagawa [MeasurableSpace (InfiniteAdeleRing K)ˣ] :
    Measure (InfiniteAdeleRing K)ˣ :=
  (mixedMulTamagawa K).comap (infAdeleUnitsToMixed K)

/-- `infAdeleMulTamagawa K` is a Haar measure on `(InfiniteAdeleRing K)ˣ`. -/
instance instIsHaarMeasureInfAdeleMulTamagawa
    [MeasurableSpace (InfiniteAdeleRing K)ˣ] [BorelSpace (InfiniteAdeleRing K)ˣ] :
    Measure.IsHaarMeasure (infAdeleMulTamagawa K) := by
  classical
  have hopen : Topology.IsOpenEmbedding (infAdeleUnitsToMixed K) :=
    isOpenEmbedding_infAdeleUnitsToMixed K
  have hemb : MeasurableEmbedding (infAdeleUnitsToMixed K) := hopen.measurableEmbedding
  have hcomap : ∀ {s : Set (InfiniteAdeleRing K)ˣ}, MeasurableSet s →
      infAdeleMulTamagawa K s = mixedMulTamagawa K (infAdeleUnitsToMixed K '' s) := fun hs ↦
    Measure.comap_apply _ hemb.injective hemb.measurableSet_image' _ hs
  refine
    { lt_top_of_isCompact := fun C hC ↦ ?_
      map_mul_left_eq_self := fun g ↦ ?_
      open_pos := fun U hU hUne ↦ ?_ }
  · have hC_meas : MeasurableSet C := hC.isClosed.measurableSet
    have hK_comp : IsCompact (infAdeleUnitsToMixed K '' C) := hC.image hopen.continuous
    have hK_meas : MeasurableSet (infAdeleUnitsToMixed K '' C) := hK_comp.isClosed.measurableSet
    rw [hcomap hC_meas, mixedMulTamagawa_apply hK_meas]
    have hcont : ContinuousOn (fun y : mixedSpace K ↦ (mixedEmbedding.norm y)⁻¹)
        (infAdeleUnitsToMixed K '' C) := by
      refine (mixedEmbedding.continuous_norm K).continuousOn.inv₀ ?_
      rintro _ ⟨x, _, rfl⟩
      exact mixedEmbedding_norm_infAdeleUnitsToMixed_ne_zero x
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont
    have hle :
        ∫⁻ y in infAdeleUnitsToMixed K '' C, ENNReal.ofReal (mixedEmbedding.norm y)⁻¹ ∂volume ≤
          ENNReal.ofReal M * volume (infAdeleUnitsToMixed K '' C) := by
      calc
        ∫⁻ y in infAdeleUnitsToMixed K '' C, ENNReal.ofReal (mixedEmbedding.norm y)⁻¹ ∂volume
          ≤ ∫⁻ _ in infAdeleUnitsToMixed K '' C, ENNReal.ofReal M ∂volume := by
            refine setLIntegral_mono' hK_meas fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
            exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hM y hy)
        _ = ENNReal.ofReal M * volume (infAdeleUnitsToMixed K '' C) := by
            rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)
      (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_comp.measure_lt_top))
  · ext s hs
    rw [Measure.map_apply (continuous_const_mul g).measurable hs,
      hcomap (hs.preimage (continuous_const_mul g).measurable), hcomap hs]
    have himg :
        infAdeleUnitsToMixed K '' ((g * ·) ⁻¹' s) =
          (infAdeleUnitsToMixed K g⁻¹ * ·) '' (infAdeleUnitsToMixed K '' s) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨infAdeleUnitsToMixed K (g * x), ⟨g * x, hx, rfl⟩, ?_⟩
        dsimp only
        rw [← map_mul, inv_mul_cancel_left]
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨g⁻¹ * z, by simpa [Set.mem_preimage] using hz, ?_⟩
        dsimp only
        rw [map_mul]
    rw [himg]
    exact mixedMulTamagawa_image_mul_left
      (mixedEmbedding_norm_infAdeleUnitsToMixed_ne_zero g⁻¹) _
  · rw [hcomap hU.measurableSet, mixedMulTamagawa_apply (hopen.isOpenMap U hU).measurableSet]
    refine mul_ne_zero (pow_ne_zero _ two_ne_zero) ?_
    intro hzero
    have hg_meas : Measurable fun y : mixedSpace K ↦ ENNReal.ofReal (mixedEmbedding.norm y)⁻¹ :=
      (mixedEmbedding.continuous_norm K).measurable.inv.ennreal_ofReal
    have hae := (lintegral_eq_zero_iff hg_meas).mp hzero
    have hV_open : IsOpen (infAdeleUnitsToMixed K '' U) := hopen.isOpenMap U hU
    have hV_ne : (infAdeleUnitsToMixed K '' U).Nonempty := hUne.image _
    have hV_null : volume (infAdeleUnitsToMixed K '' U) = 0 := by
      have hae' := (ae_restrict_iff' hV_open.measurableSet).mp hae
      have hsub : infAdeleUnitsToMixed K '' U ⊆
          {y : mixedSpace K | y ∈ infAdeleUnitsToMixed K '' U →
            ENNReal.ofReal (mixedEmbedding.norm y)⁻¹ = 0}ᶜ := by
        rintro y ⟨x, hx, rfl⟩ hmem
        have hpos : 0 < mixedEmbedding.norm (infAdeleUnitsToMixed K x) :=
          lt_of_le_of_ne (mixedEmbedding.norm_nonneg _)
            (mixedEmbedding_norm_infAdeleUnitsToMixed_ne_zero x).symm
        exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr hpos)).ne'
          (hmem ⟨x, hx, rfl⟩)
      exact measure_mono_null hsub hae'
    exact hV_open.measure_ne_zero volume hV_ne hV_null

/-- The action of `(𝓞 K)ˣ` on `(InfiniteAdeleRing K)ˣ` preserves `infAdeleMulTamagawa K`. -/
instance instSMulInvariantMeasureInfAdeleMulTamagawa
    [MeasurableSpace (InfiniteAdeleRing K)ˣ] [BorelSpace (InfiniteAdeleRing K)ˣ] :
    SMulInvariantMeasure (𝓞 K)ˣ (InfiniteAdeleRing K)ˣ (infAdeleMulTamagawa K) :=
  ⟨fun u s _ ↦ measure_preimage_mul (infAdeleMulTamagawa K) (unitEmbeddingInf K u) s⟩

/-- The explicit measurable fundamental domain for `(𝓞 K)ˣ` acting on `(InfiniteAdeleRing K)ˣ`,
obtained as the preimage of `unitFundamentalDomainMixed K` under `infAdeleUnitsToMixed K`. -/
noncomputable def unitFundamentalDomainInf : Set (InfiniteAdeleRing K)ˣ :=
  infAdeleUnitsToMixed K ⁻¹' unitFundamentalDomainMixed K

/-- `unitFundamentalDomainInf K` is measurable. -/
theorem measurableSet_unitFundamentalDomainInf
    [MeasurableSpace (InfiniteAdeleRing K)ˣ] [BorelSpace (InfiniteAdeleRing K)ˣ] :
    MeasurableSet (unitFundamentalDomainInf K) :=
  (measurableSet_unitFundamentalDomainMixed K).preimage
    (isOpenEmbedding_infAdeleUnitsToMixed K).continuous.measurable

/-- Every element `x : (InfiniteAdeleRing K)ˣ` has a unique `(𝓞 K)ˣ`-translate in
`unitFundamentalDomainInf K`. -/
theorem existsUnique_unit_smul_mem_unitFundamentalDomainInf (x : (InfiniteAdeleRing K)ˣ) :
    ∃! u : (𝓞 K)ˣ, u • x ∈ unitFundamentalDomainInf K := by
  have hiff : ∀ u : (𝓞 K)ˣ,
      u • x ∈ unitFundamentalDomainInf K ↔
        u • infAdeleUnitsToMixed K x ∈ unitFundamentalDomainMixed K := fun u ↦ by
    rw [unitFundamentalDomainInf, Set.mem_preimage, infAdeleUnitsToMixed_unit_smul]
  simp_rw [hiff]
  exact existsUnique_unit_smul_mem_unitFundamentalDomainMixed
    (mixedEmbedding_norm_infAdeleUnitsToMixed_ne_zero x)

/-- `unitFundamentalDomainInf K` is a fundamental domain for `(𝓞 K)ˣ` acting on
`(InfiniteAdeleRing K)ˣ` with respect to `infAdeleMulTamagawa K`. -/
theorem isFundamentalDomain_unitFundamentalDomainInf
    [MeasurableSpace (InfiniteAdeleRing K)ˣ] [BorelSpace (InfiniteAdeleRing K)ˣ] :
    IsFundamentalDomain (𝓞 K)ˣ (unitFundamentalDomainInf K) (infAdeleMulTamagawa K) :=
  IsFundamentalDomain.mk' (measurableSet_unitFundamentalDomainInf K).nullMeasurableSet
    (existsUnique_unit_smul_mem_unitFundamentalDomainInf K)

variable {K}

/-- Exact Haar volume of a norm shell `a < ‖x‖ ≤ b` in `unitFundamentalDomainInf K`. -/
theorem infAdeleMulTamagawa_unitFundamentalDomainInf_shell
    [MeasurableSpace (InfiniteAdeleRing K)ˣ] [BorelSpace (InfiniteAdeleRing K)ˣ]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    infAdeleMulTamagawa K
      (unitFundamentalDomainInf K ∩ {x | ‖(x : InfiniteAdeleRing K)‖ ∈ Set.Ioc a b}) =
    (2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
      ENNReal.ofReal (NumberField.Units.regulator K) /
      (NumberField.Units.torsionOrder K : ℝ≥0∞)) *
      ENNReal.ofReal (Real.log b - Real.log a) := by
  have hemb : MeasurableEmbedding (infAdeleUnitsToMixed K) :=
    (isOpenEmbedding_infAdeleUnitsToMixed K).measurableEmbedding
  have hnorm_cont : Continuous fun x : (InfiniteAdeleRing K)ˣ ↦ ‖(x : InfiniteAdeleRing K)‖ := by
    have hfn : (fun x : (InfiniteAdeleRing K)ˣ ↦ ‖(x : InfiniteAdeleRing K)‖) =
        fun x ↦ mixedEmbedding.norm (infAdeleUnitsToMixed K x) :=
      funext fun x ↦ (mixedEmbedding_norm_infAdeleUnitsToMixed x).symm
    rw [hfn]
    exact (mixedEmbedding.continuous_norm K).comp
      (isOpenEmbedding_infAdeleUnitsToMixed K).continuous
  have hmeas : MeasurableSet
      (unitFundamentalDomainInf K ∩ {x | ‖(x : InfiniteAdeleRing K)‖ ∈ Set.Ioc a b}) :=
    (measurableSet_unitFundamentalDomainInf K).inter
      (measurableSet_Ioc.preimage hnorm_cont.measurable)
  rw [infAdeleMulTamagawa, Measure.comap_apply _ hemb.injective hemb.measurableSet_image' _ hmeas]
  have himg :
      infAdeleUnitsToMixed K ''
          (unitFundamentalDomainInf K ∩ {x | ‖(x : InfiniteAdeleRing K)‖ ∈ Set.Ioc a b}) =
        unitFundamentalDomainMixed K ∩ {y | mixedEmbedding.norm y ∈ Set.Ioc a b} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
      exact ⟨hx₁, by simpa [Set.mem_ofPred_eq] using hx₂⟩
    · rintro ⟨hy₁, hy₂⟩
      have hne : mixedEmbedding.norm y ≠ 0 :=
        (fundamentalCone.norm_pos_of_mem
          (unitFundamentalDomainMixed_subset_fundamentalCone K hy₁)).ne'
      have huy : IsUnit y :=
        TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mpr hne
      let x : (InfiniteAdeleRing K)ˣ :=
        _root_.Units.mapEquiv (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toMulEquiv huy.unit
      have hxy : infAdeleUnitsToMixed K x = y := by
        rw [infAdeleUnitsToMixed_apply, InfiniteAdeleRing.homeomorphMixedSpace_apply]
        change InfiniteAdeleRing.ringEquiv_mixedSpace K
          ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm y) = y
        exact (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply y
      refine ⟨x, ⟨?_, ?_⟩, hxy⟩
      · rwa [unitFundamentalDomainInf, Set.mem_preimage, hxy]
      · rw [Set.mem_ofPred_eq, ← mixedEmbedding_norm_infAdeleUnitsToMixed, hxy]
        exact hy₂
  rw [himg]
  exact mixedMulTamagawa_unitFundamentalDomainMixed_shell ha hab

/-- Exact Haar volume of the unit logarithmic shell `1 < ‖x‖ ≤ exp 1` in
`unitFundamentalDomainInf K`. -/
theorem infAdeleMulTamagawa_unitFundamentalDomainInf_unitShell
    [MeasurableSpace (InfiniteAdeleRing K)ˣ] [BorelSpace (InfiniteAdeleRing K)ˣ] :
    infAdeleMulTamagawa K
      (unitFundamentalDomainInf K ∩
        {x | ‖(x : InfiniteAdeleRing K)‖ ∈ Set.Ioc 1 (Real.exp 1)}) =
    2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
      ENNReal.ofReal (NumberField.Units.regulator K) /
      (NumberField.Units.torsionOrder K : ℝ≥0∞) := by
  rw [infAdeleMulTamagawa_unitFundamentalDomainInf_shell zero_lt_one
    (Real.one_le_exp zero_le_one), Real.log_exp, Real.log_one, sub_zero, ENNReal.ofReal_one,
    mul_one]

end InfiniteAdeleUnits

end TauCeti.GlobalNumberFields
