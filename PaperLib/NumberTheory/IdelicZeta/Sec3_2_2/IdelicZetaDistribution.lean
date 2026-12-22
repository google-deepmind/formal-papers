/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_2_2.IdelicZeta

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Tempered-Distribution Continuity (Lemma 3.2.2.3) and Dirichlet-Eta Singularity Resolution

This module establishes the final two results of Section 3.2.2:

1. **Lemma 3.2.2.3 (`idelicZetaDistribution`)**: for every fixed quasi-character
   $c \in \Omega(C_K)_{> 1}$, section $\tau$, finite Haar measure $\mu_1$ on $C_K^1$, and
   finite-adelic test component `(finCenter, finScale, finFreq)`, the linear functional
   $\varphi \mapsto Z(\varphi \otimes \mathbf{1}_{\mathrm{finCenter} + \mathrm{finScale}\cdot
   \widehat{\mathcal{O}}_K} \cdot \psi_{\mathrm{finFreq}},\, c)$
   is a continuous linear functional (tempered distribution) `𝓢(mixedSpace K, ℂ) →L[ℂ] ℂ`.
2. **Singularity resolution & Dirichlet $\eta$-function bridge**:
   - `tendsto_one_sub_two_cpow_mul_completedRiemannZeta_one`: the alternating factor
     $1 - 2^{1 - s}$ cancels the simple pole of $\Lambda(s) = \pi^{-s/2}\Gamma(s/2)\zeta(s)$ at
     $s = 1$ with limit $\log 2$.
   - `dirichletEta_eq_one_sub_two_cpow_mul_completedRiemannZeta_div`: exact bridge between
     `dirichletEta` and `completedRiemannZeta`.
   - `vanishingAdelicSchwartz_globalIdelicZeta_entire`: non-vacuous idelic counterpart on every
     number field `K`, showing `vanishingAdelicSchwartz K` yields an entire global idelic
     Z-function on every component $\Omega(C_K)(\omega)$.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Measure NumberField NumberField.mixedEmbedding
  Set TauCeti TauCeti.GlobalNumberFields Topology
open PaperLib.DirichletEta
open scoped BigOperators ENNReal NNReal NumberField Real SchwartzMap

namespace NumberField.IdelicZeta

attribute [local instance 10] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Lemma 3.2.2.3: Continuity of $f \mapsto Z(f, c)$ on $\Omega(C_K)_{>1}$ -/

/-- Underlying `ℂ`-linear functional for `idelicZetaDistribution`, defined in term mode so that
evaluation reduces definitionally. -/
private def idelicZetaDistributionLinear (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (finCenter : FiniteAdeleRing (𝓞 K) K)
    (finScale : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (finFreq : FiniteAdeleRing (𝓞 K) K)
    {c : HeckeCharacter K} (hc : c ∈ quasiCharHalfPlane K 1) :
    𝓢(mixedSpace K, ℂ) →ₗ[ℂ] ℂ where
  toFun := fun φ ↦
    idelicZetaIntegral K τ μ₁ (AdelicSchwartz.ofBasis ⟨φ, finCenter, finScale, finFreq⟩) c
  map_add' := fun φ₁ φ₂ ↦ by
    classical
    have hsum_eq : ∀ x : IdeleClassGroup (𝓞 K) K,
        adelicThetaClass K (AdelicSchwartz.ofBasis ⟨φ₁ + φ₂, finCenter, finScale, finFreq⟩) x =
          adelicThetaClass K (AdelicSchwartz.ofBasis ⟨φ₁, finCenter, finScale, finFreq⟩) x +
          adelicThetaClass K (AdelicSchwartz.ofBasis ⟨φ₂, finCenter, finScale, finFreq⟩) x := by
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [adelicThetaClass_mk, adelicThetaClass_mk, adelicThetaClass_mk, ← adelicTheta_add,
        adelicTheta_def, adelicTheta_def]
      refine tsum_congr fun q ↦ ?_
      rw [AdelicSchwartz.ofBasis_apply, AdelicSchwartz.add_apply,
        AdelicSchwartz.ofBasis_apply, AdelicSchwartz.ofBasis_apply,
        AdelicBasisElem.eval_def, AdelicBasisElem.eval_def, AdelicBasisElem.eval_def]
      by_cases hm : ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K)) ∈
          {y : AdeleRing (𝓞 K) K |
            ((finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - finCenter)) ∈
              FiniteAdeleRing.integralAdeles (𝓞 K) K}
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Set.indicator_of_mem hm,
          _root_.add_apply]; ring
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, Set.indicator_of_notMem hm,
          add_zero]
    have hint₁ := integrable_idelicZetaIntegrand_of_one_lt τ μ₁
      (AdelicSchwartz.ofBasis ⟨φ₁, finCenter, finScale, finFreq⟩) hc
    have hint₂ := integrable_idelicZetaIntegrand_of_one_lt τ μ₁
      (AdelicSchwartz.ofBasis ⟨φ₂, finCenter, finScale, finFreq⟩) hc
    rw [idelicZetaIntegral_def, idelicZetaIntegral_def, idelicZetaIntegral_def,
      ← integral_add hint₁ hint₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hsum_eq x]; ring
  map_smul' := fun a φ ↦ by
    classical
    have hsmul_eq : ∀ x : IdeleClassGroup (𝓞 K) K,
        adelicThetaClass K (AdelicSchwartz.ofBasis ⟨a • φ, finCenter, finScale, finFreq⟩) x =
          a * adelicThetaClass K (AdelicSchwartz.ofBasis ⟨φ, finCenter, finScale, finFreq⟩) x := by
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [adelicThetaClass_mk, adelicThetaClass_mk, ← adelicTheta_smul,
        adelicTheta_def, adelicTheta_def]
      refine tsum_congr fun q ↦ ?_
      rw [AdelicSchwartz.ofBasis_apply, AdelicSchwartz.smul_apply,
        AdelicSchwartz.ofBasis_apply, AdelicBasisElem.eval_def, AdelicBasisElem.eval_def]
      by_cases hm : ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K)) ∈
          {y : AdeleRing (𝓞 K) K |
            ((finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - finCenter)) ∈
              FiniteAdeleRing.integralAdeles (𝓞 K) K}
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, _root_.smul_apply, smul_eq_mul]
        ring
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
    rw [RingHom.id_apply, smul_eq_mul, idelicZetaIntegral_def, idelicZetaIntegral_def,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hsmul_eq x]; ring

private theorem continuous_idelicZetaDistributionLinear (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (finCenter : FiniteAdeleRing (𝓞 K) K)
    (finScale : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (finFreq : FiniteAdeleRing (𝓞 K) K)
    {c : HeckeCharacter K} (hc : c ∈ quasiCharHalfPlane K 1) :
    Continuous (idelicZetaDistributionLinear τ μ₁ finCenter finScale finFreq hc) := by
  classical
  set L := idelicZetaDistributionLinear τ μ₁ finCenter finScale finFreq hc
  set σ : ℝ := c.shift
  have hσ : 1 < σ := hc
  set N : ℕ := Nat.floor (max 0 σ) + 2
  have hN : σ - (N : ℝ) < 0 := by
    have h1 := Nat.lt_floor_add_one (max 0 σ)
    have h2 : σ ≤ max 0 σ := le_max_right _ _
    have hN' : (N : ℝ) = (Nat.floor (max 0 σ) : ℝ) + 2 := by push_cast [N]; ring
    linarith
  obtain ⟨k, C_hi, hC_hi, hbound_hi⟩ :=
    exists_seminorm_bound_basisTheta_of_one_le finCenter finScale finFreq N
  obtain ⟨s_lo, C_lo, hC_lo, hbound_lo⟩ :=
    exists_seminorm_bound_basisTheta_of_le_one finCenter finScale finFreq
  set s : Finset (ℕ × ℕ) := insert (k, 0) s_lo
  set I_lo : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (σ - 1) ∂TauCeti.multHaar
  set I_hi : ℝ := ∫ t in Set.Ici (1 : ℝ), t ^ (σ - (N : ℝ)) ∂TauCeti.multHaar
  have hI_lo_nonneg : 0 ≤ I_lo :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _
  have hI_hi_nonneg : 0 ≤ I_hi :=
    setIntegral_nonneg measurableSet_Ici fun t ht ↦ Real.rpow_nonneg (zero_lt_one.trans_le ht).le _
  set Kconst : ℝ := μ₁.real Set.univ * (C_lo * I_lo + C_hi * I_hi)
  have hKconst_nonneg : 0 ≤ Kconst := by positivity
  let Knn : ℝ≥0 := ⟨Kconst, hKconst_nonneg⟩
  refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℝ (mixedSpace K) ℂ)
    (norm_withSeminorms ℝ ℂ) (L.restrictScalars ℝ) fun _ ↦ ?_
  refine ⟨s, Knn, ?_⟩
  rw [Seminorm.le_def]
  intro φ
  set P : ℝ := s.sup (schwartzSeminormFamily ℝ (mixedSpace K) ℂ) φ
  have hP_nonneg : 0 ≤ P := apply_nonneg _ _
  have hk_le : SchwartzMap.seminorm ℝ k 0 φ ≤ P := by
    rw [← SchwartzMap.schwartzSeminormFamily_apply]
    exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ (mixedSpace K) ℂ)
      (Finset.mem_insert_self _ _)) φ
  have hs_lo_le : s_lo.sup (schwartzSeminormFamily ℝ (mixedSpace K) ℂ) φ ≤ P :=
    Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_insert _ _)) φ
  let g_dom : ℝ → ℝ := fun t ↦
    if t ≤ 1 then (C_lo * P) * t ^ (σ - 1) else (C_hi * P) * t ^ (σ - (N : ℝ))
  have hIoi_ae : (Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[TauCeti.multHaar] Set.univ :=
    Filter.Eventually.mono TauCeti.ae_pos_multHaar fun t ht ↦ by simp [ht]
  have hg_dom_int : Integrable g_dom TauCeti.multHaar := by
    have h1 : IntegrableOn g_dom (Set.Ioc (0 : ℝ) 1) TauCeti.multHaar :=
      IntegrableOn.congr_fun
        ((integrableOn_multHaar_Ioc_zero_one_rpow (r := σ - 1) (by linarith)).const_mul (C_lo * P))
        (fun t ht ↦ by simp [g_dom, ht.2]) measurableSet_Ioc
    have h2 : IntegrableOn g_dom (Set.Ioi (1 : ℝ)) TauCeti.multHaar :=
      IntegrableOn.congr_fun
        (IntegrableOn.mono_set ((integrableOn_multHaar_Ici_one_rpow hN).const_mul (C_hi * P))
          Set.Ioi_subset_Ici_self)
        (fun t ht ↦ by simp [g_dom, not_le.mpr ht]) measurableSet_Ioi
    have hunion := h1.union h2
    have hIoi : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext t; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro (⟨ht, _⟩ | h1)
        · exact ht
        · exact zero_lt_one.trans h1
      · intro ht
        rcases le_or_gt t 1 with h | h
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr h
    rw [hIoi] at hunion
    rwa [← integrableOn_univ, ← integrableOn_congr_set_ae hIoi_ae]
  have hint_dom : Integrable (fun x : IdeleClassGroup (𝓞 K) K ↦ g_dom (ideleClassNormReal K x))
      (ideleClassHaar τ μ₁) := by
    refine integrable_ideleClassHaar_of_bound τ μ₁ ?_ hg_dom_int fun x ↦ ?_
    · have hmeas_g : Measurable g_dom :=
        Measurable.ite measurableSet_Iic
          (measurable_const.mul (measurable_id.pow_const _))
          (measurable_const.mul (measurable_id.pow_const _))
      exact (hmeas_g.comp continuous_ideleClassNormReal.measurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg]
      have hx_pos := ideleClassNormReal_pos x
      dsimp only [g_dom]
      split_ifs <;> positivity
  have hpt_le : ∀ x : IdeleClassGroup (𝓞 K) K,
      ‖adelicThetaClass K (AdelicSchwartz.ofBasis ⟨φ, finCenter, finScale, finFreq⟩) x *
          ((c x : ℂˣ) : ℂ)‖ ≤ g_dom (ideleClassNormReal K x) := fun x ↦ by
    have hx_pos := ideleClassNormReal_pos x
    rw [norm_mul, HeckeCharacter.norm_apply_eq_rpow_shift]
    change ‖adelicThetaClass K _ x‖ * (ideleClassNormReal K x) ^ σ ≤ g_dom (ideleClassNormReal K x)
    by_cases hx1 : ideleClassNormReal K x ≤ 1
    · simp only [g_dom, hx1, ↓reduceIte]
      have hb := (hbound_lo φ x hx1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_lo_le hC_lo)
          (inv_pos.mpr hx_pos).le)
      calc ‖adelicThetaClass K _ x‖ * (ideleClassNormReal K x) ^ σ
          ≤ (C_lo * P * (ideleClassNormReal K x)⁻¹) * (ideleClassNormReal K x) ^ σ :=
            mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hx_pos.le _)
        _ = C_lo * P * (ideleClassNormReal K x) ^ (σ - 1) := by
            rw [Real.rpow_sub hx_pos, Real.rpow_one, div_eq_inv_mul]; ring
    · simp only [g_dom, hx1, ↓reduceIte]
      have h1x : 1 ≤ ideleClassNormReal K x := le_of_not_ge hx1
      have hb := (hbound_hi φ x h1x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hC_hi) (by positivity))
      calc ‖adelicThetaClass K _ x‖ * (ideleClassNormReal K x) ^ σ
          ≤ (C_hi * P * (ideleClassNormReal K x) ^ (-(N : ℤ))) * (ideleClassNormReal K x) ^ σ :=
            mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hx_pos.le _)
        _ = C_hi * P * (ideleClassNormReal K x) ^ (σ - (N : ℝ)) := by
            rw [← Real.rpow_intCast, mul_assoc, ← Real.rpow_add hx_pos]
            congr 2; push_cast; ring
  have hint_L := integrable_idelicZetaIntegrand_of_one_lt τ μ₁
    (AdelicSchwartz.ofBasis ⟨φ, finCenter, finScale, finFreq⟩) hc
  have hnorm_int : ‖L φ‖ ≤ ∫ x : IdeleClassGroup (𝓞 K) K,
      g_dom (ideleClassNormReal K x) ∂ideleClassHaar τ μ₁ := by
    change ‖idelicZetaIntegral K τ μ₁ _ c‖ ≤ _
    rw [idelicZetaIntegral_def]
    exact (norm_integral_le_integral_norm _).trans (integral_mono hint_L.norm hint_dom hpt_le)
  have hdom_eval : (∫ x : IdeleClassGroup (𝓞 K) K,
      g_dom (ideleClassNormReal K x) ∂ideleClassHaar τ μ₁) = Kconst * P := by
    rw [integral_ideleClassHaar τ μ₁ hint_dom]
    have hinner : (fun t : ℝ ↦ ∫ u : IdeleClassGroup.normOne K,
        g_dom (ideleClassNormReal K
          ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t))) ∂μ₁)
        =ᵐ[TauCeti.multHaar] fun t : ℝ ↦ μ₁.real Set.univ * g_dom t := by
      filter_upwards [TauCeti.ae_pos_multHaar] with t ht
      have hnorm : ∀ u : IdeleClassGroup.normOne K,
          ideleClassNormReal K
            ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) = t := fun u ↦ by
        rw [ideleClassNormReal_mul, ideleClassNormReal_def, IdeleClassGroup.mem_normOne_iff.mp
            u.property,
          Units.val_one, NNReal.coe_one, one_mul, ideleClassNormReal_def,
          IdeleNormSection.ideleClassNorm_toClassHom, coe_realToNNRealUnits ht]
      simp_rw [hnorm, integral_const, smul_eq_mul]
    rw [integral_congr_ae hinner, integral_const_mul]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht
        rcases le_or_gt t 1 with h | h
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr h
      · rintro (⟨ht, _⟩ | h1)
        · exact ht
        · exact zero_lt_one.trans h1
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt_of_ge h1.2 h2
    have hIoi_Ici : (Set.Ioi (1 : ℝ) : Set ℝ) =ᵐ[TauCeti.multHaar] Set.Ici (1 : ℝ) := by
      have h1null : TauCeti.multHaar ({(1 : ℝ)} : Set ℝ) = 0 := by
        rw [← Set.Icc_self, TauCeti.multHaar_Icc zero_lt_one le_rfl, sub_self, ENNReal.ofReal_zero]
      have hae : ∀ᵐ t : ℝ ∂TauCeti.multHaar, t ≠ 1 := by
        rw [ae_iff]; simp
      refine Filter.Eventually.mono hae fun t ht ↦ ?_
      simp [Set.mem_Ioi, Set.mem_Ici, lt_iff_le_and_ne, ht.symm]
    have hg_split : (∫ t : ℝ, g_dom t ∂TauCeti.multHaar) =
        C_lo * P * I_lo + C_hi * P * I_hi := by
      rw [← setIntegral_univ, ← setIntegral_congr_set hIoi_ae, hunion,
        setIntegral_union hdisj measurableSet_Ioi hg_dom_int.integrableOn hg_dom_int.integrableOn]
      have hpart1 : (∫ t in Set.Ioc (0 : ℝ) 1, g_dom t ∂TauCeti.multHaar) = C_lo * P * I_lo := by
        rw [setIntegral_congr_fun measurableSet_Ioc
            (fun t ht ↦ show g_dom t = C_lo * P * t ^ (σ - 1) by simp [g_dom, ht.2]),
          integral_const_mul]
      have hpart2 : (∫ t in Set.Ioi (1 : ℝ), g_dom t ∂TauCeti.multHaar) = C_hi * P * I_hi := by
        rw [setIntegral_congr_fun measurableSet_Ioi
            (fun t ht ↦ show g_dom t = C_hi * P * t ^ (σ - (N : ℝ)) by simp [g_dom, not_le.mpr ht]),
          setIntegral_congr_set hIoi_Ici, integral_const_mul]
      rw [hpart1, hpart2]
    rw [hg_split]
    dsimp only [Kconst]
    ring
  rw [Seminorm.comp_apply, LinearMap.coe_restrictScalars, _root_.smul_apply,
    NNReal.smul_def, smul_eq_mul]
  dsimp only [Knn]
  rw [coe_normSeminorm]
  exact hnorm_int.trans_eq hdom_eval

/-- **Lemma 3.2.2.3 ($Z(\cdot, c)$ is a tempered distribution for $c \in \Omega(C_K)_{> 1}$)**:
for every fixed finite-adelic test component `(finCenter, finScale, finFreq)`, section `τ`,
finite Haar measure `μ₁` on `C_K¹`, and quasi-character `c ∈ quasiCharHalfPlane K 1`, the linear
functional $\varphi \mapsto Z(\varphi \otimes \mathbf{1}_{\dots}, c)$ is continuous on
`𝓢(mixedSpace K, ℂ)` (i.e., a tempered distribution `𝓢(mixedSpace K, ℂ) →L[ℂ] ℂ`). -/
def idelicZetaDistribution (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (finCenter : FiniteAdeleRing (𝓞 K) K)
    (finScale : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (finFreq : FiniteAdeleRing (𝓞 K) K)
    {c : HeckeCharacter K} (hc : c ∈ quasiCharHalfPlane K 1) :
    𝓢(mixedSpace K, ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.mk (idelicZetaDistributionLinear τ μ₁ finCenter finScale finFreq hc)
    (continuous_idelicZetaDistributionLinear τ μ₁ finCenter finScale finFreq hc)

@[simp]
theorem idelicZetaDistribution_apply (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (finCenter : FiniteAdeleRing (𝓞 K) K)
    (finScale : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (finFreq : FiniteAdeleRing (𝓞 K) K)
    {c : HeckeCharacter K} (hc : c ∈ quasiCharHalfPlane K 1) (φ : 𝓢(mixedSpace K, ℂ)) :
    idelicZetaDistribution τ μ₁ finCenter finScale finFreq hc φ =
      idelicZetaIntegral K τ μ₁ (AdelicSchwartz.ofBasis ⟨φ, finCenter, finScale, finFreq⟩) c := by
  rfl

/-! ### 2. Singularity Resolution & Dirichlet $\eta$-Function Bridge -/

/-- **Pole cancellation at $s = 1$ for the completed Riemann zeta function $\Lambda(s)$ via the
Dirichlet $\eta$-factor $(1 - 2^{1 - s})$**: matching the Section 3.2.2 analogy between the
Dirichlet $\eta$-function $\eta(s) = (1 - 2^{1-s})\zeta(s)$ and vanishing-at-zero idelic zeta
functions $Z(f, c)$ with $f(0) = \hat{f}(0) = 0$. -/
theorem tendsto_one_sub_two_cpow_mul_completedRiemannZeta_one :
    Tendsto (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * completedRiemannZeta s)
      (𝓝[≠] (1 : ℂ)) (𝓝 (Real.log 2 : ℂ)) := by
  have hev : (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * completedRiemannZeta s) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun s : ℂ ↦ ((1 - (2 : ℂ) ^ (1 - s)) / (s - 1)) * ((s - 1) * completedRiemannZeta s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp [hne]
  rw [tendsto_congr' hev]
  have h1 := tendsto_one_sub_two_cpow_div_sub_one
  have h2 := completedRiemannZeta_residue_one
  simpa using h1.mul h2

/-- The Dirichlet $\eta$-function agrees with $(1 - 2^{1-s}) \Lambda(s) / \Gamma_{\mathbb{R}}(s)$
for $s \notin \{0, 1\}$, bridging `PaperLib.NumberTheory.LSeries.DirichletEta.Basic` to
`completedRiemannZeta`. -/
theorem dirichletEta_eq_one_sub_two_cpow_mul_completedRiemannZeta_div {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * (completedRiemannZeta s / Complex.Gammaℝ s) := by
  rw [dirichletEta_eq_of_ne_one hs1, riemannZeta_def_of_ne_zero hs0]

/-- Non-vacuous idelic counterpart of pole resolution on EVERY number field `K`: the explicit
Schwartz–Bruhat function `vanishingAdelicSchwartz K` has `f 0 = 0`, `f.fourier 0 = 0`, non-zero
theta function, and an entire global idelic zeta function on EVERY component $\Omega(C_K)(\omega)$
satisfying the exact functional equation $Z(f_0, c) = Z(\hat{f}_0, \hat{c})$. -/
theorem vanishingAdelicSchwartz_globalIdelicZeta_entire (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant] (ω : PontryaginDual (IdeleClassGroup.normOne K)) :
    Differentiable ℂ (fun s : ℂ ↦
      globalIdelicZeta K τ μ₁ (vanishingAdelicSchwartz K) (quasiCharOfSection τ ω s)) :=
  differentiable_globalIdelicZeta_of_vanish τ μ₁
    vanishingAdelicSchwartz_apply_zero vanishingAdelicSchwartz_fourier_apply_zero ω

end NumberField.IdelicZeta
