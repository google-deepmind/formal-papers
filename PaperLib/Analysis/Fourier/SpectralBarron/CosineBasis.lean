module

public import PaperLib.Analysis.Fourier.SpectralBarron.CosineModes
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.HilbertBasis
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Multidimensional Orthonormal Cosine Hilbert Basis on $(0, 1)^d$

This module develops the $L^2((0, 1)^d)$-normalized multidimensional cosine modes `normCosineMode`,
proves their exact $L^2((0, 1)^d)$ orthonormality and completeness as a `HilbertBasis`, and
establishes Stone–Weierstrass density of the cosine algebra in `C(unitClosedCube d, ℝ)`.

## Main declarations

* `cosineModeNormFactor`, `normCosineMode`: $L^2((0, 1)^d)$-normalized multidimensional cosine
  modes.
* `setIntegral_unitOpenCube_cosineMode_mul`, `setIntegral_unitOpenCube_normCosineMode_mul`:
  exact $L^2((0, 1)^d)$ inner product and orthonormality identities.
* `normCosineModeLp`, `cosineHilbertBasis`, `coeFn_cosineHilbertBasis`: complete orthonormal
  cosine `HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (volume.restrict (unitOpenCube d)))`.
* `dense_span_cosineMode_continuousMap`: Stone–Weierstrass density of finite cosine polynomials
  in `C(unitClosedCube d, ℝ)`.

## References

* Qinling Wang, Xiaoyu Shen, Fang Fang, *A Note on the Conditions for COS Convergence*,
  arXiv:2512.02745 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace Real

namespace SpectralBarron

section CosineHilbertBasis

/-- Normalization factor $\sqrt{2^{\#\{i \mid k_i \neq 0\}}}$ making `cosineMode k` have unit
$L^2((0, 1)^d)$ norm. -/
def cosineModeNormFactor {d : ℕ} (k : Fin d → ℕ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ (Finset.univ.filter (fun i : Fin d ↦ k i ≠ 0)).card)

/-- Definitional expansion of `cosineModeNormFactor`. -/
lemma cosineModeNormFactor_def {d : ℕ} (k : Fin d → ℕ) :
    cosineModeNormFactor k =
      Real.sqrt ((2 : ℝ) ^ (Finset.univ.filter (fun i : Fin d ↦ k i ≠ 0)).card) := (rfl)

/-- Positivity of `cosineModeNormFactor`. -/
lemma cosineModeNormFactor_pos {d : ℕ} (k : Fin d → ℕ) : 0 < cosineModeNormFactor k :=
  Real.sqrt_pos.mpr (by positivity)

/-- Square of `cosineModeNormFactor`. -/
lemma cosineModeNormFactor_sq {d : ℕ} (k : Fin d → ℕ) :
    cosineModeNormFactor k ^ 2 =
      (2 : ℝ) ^ (Finset.univ.filter (fun i : Fin d ↦ k i ≠ 0)).card :=
  Real.sq_sqrt (by positivity)

/-- Product factorization of `cosineModeNormFactor`. -/
lemma cosineModeNormFactor_eq_prod {d : ℕ} (k : Fin d → ℕ) :
    cosineModeNormFactor k = ∏ i : Fin d, if k i = 0 then 1 else Real.sqrt 2 := by
  have hsq_eq : (∏ i : Fin d, if k i = 0 then (1 : ℝ) else Real.sqrt 2) ^ 2 =
      (2 : ℝ) ^ (Finset.univ.filter (fun i : Fin d ↦ k i ≠ 0)).card := by
    rw [← Finset.prod_pow]
    have hterm : ∀ i : Fin d, (if k i = 0 then (1 : ℝ) else Real.sqrt 2) ^ 2 =
        if k i ≠ 0 then 2 else 1 := fun i ↦ by
      by_cases h : k i = 0
      · simp [h]
      · simp [h, Real.sq_sqrt zero_le_two]
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [cosineModeNormFactor_def, ← hsq_eq, Real.sqrt_sq]
  exact Finset.prod_nonneg fun i _ ↦ by split_ifs <;> positivity

/-- $L^2((0, 1)^d)$-normalized multidimensional cosine mode. -/
def normCosineMode {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cosineModeNormFactor k * cosineMode k x

/-- Definitional expansion of `normCosineMode`. -/
lemma normCosineMode_def {d : ℕ} (k : Fin d → ℕ) :
    normCosineMode k = fun x ↦ cosineModeNormFactor k * cosineMode k x := (rfl)

/-- Pointwise evaluation of `normCosineMode`. -/
@[simp, grind =]
lemma normCosineMode_apply {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    normCosineMode k x = cosineModeNormFactor k * cosineMode k x := (rfl)

/-- Product factorization of `normCosineMode k`. -/
lemma normCosineMode_eq_prod {d : ℕ} (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    normCosineMode k x =
      ∏ i : Fin d, (if k i = 0 then 1 else Real.sqrt 2) * Real.cos (π * (k i : ℝ) * x i) := by
  rw [normCosineMode_apply, cosineModeNormFactor_eq_prod, cosineMode_apply,
    Finset.prod_mul_distrib]

/-- One-dimensional orthogonality of `t ↦ cos (π m t)` on `(0, 1)`. -/
private lemma setIntegral_Ioo_zero_one_cos_mul_cos (m n : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, Real.cos (π * (m : ℝ) * t) * Real.cos (π * (n : ℝ) * t) =
      if m = n then (if m = 0 then 1 else 2⁻¹) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub : ∫ t in (0 : ℝ)..1, Real.cos (π * (m : ℝ) * t) * Real.cos (π * (n : ℝ) * t) =
      π⁻¹ * ∫ θ in (0 : ℝ)..π, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) := by
    let g : ℝ → ℝ := fun θ ↦ Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ)
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) g Real.pi_ne_zero
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [g]; congr 2 <;> ring
  rw [hsub]
  have hprod : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      2⁻¹ * Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) +
        2⁻¹ * Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * θ) := fun θ ↦ by
    push_cast
    rw [sub_mul, add_mul]
    linarith [Real.cos_sub ((m : ℝ) * θ) ((n : ℝ) * θ),
      Real.cos_add ((m : ℝ) * θ) ((n : ℝ) * θ)]
  simp_rw [hprod]
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    TauCeti.integral_cos_int_mul, TauCeti.integral_cos_int_mul]
  by_cases hmn : m = n
  · subst hmn
    by_cases hm : m = 0
    · subst hm; simp only [Nat.cast_zero, sub_self, ↓reduceIte, add_zero]
      field_simp [Real.pi_ne_zero]; norm_num
    · have hne : ((m : ℤ) + (m : ℤ)) ≠ 0 := by omega
      simp only [sub_self, ↓reduceIte, hne, mul_zero, add_zero, hm]
      field_simp [Real.pi_ne_zero]
  · have h1 : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    have h2 : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
    simp [hmn, h1, h2]

/-- Exact $L^2((0, 1)^d)$ inner product of unnormalized cosine modes. -/
theorem setIntegral_unitOpenCube_cosineMode_mul {d : ℕ} (j k : Fin d → ℕ) :
    ∫ x in unitOpenCube d, cosineMode j x * cosineMode k x =
      if j = k then
        (2 : ℝ)⁻¹ ^ (Finset.univ.filter (fun i : Fin d ↦ j i ≠ 0)).card
      else 0 := by
  classical
  have hmul : ∀ x : EuclideanSpace ℝ (Fin d),
      cosineMode j x * cosineMode k x =
        ∏ i : Fin d, (Real.cos (π * (j i : ℝ) * x i) * Real.cos (π * (k i : ℝ) * x i)) :=
    fun x ↦ by rw [cosineMode_apply, cosineMode_apply, ← Finset.prod_mul_distrib]
  simp_rw [hmul]
  rw [setIntegral_unitOpenCube_prod (fun i t ↦
      Real.cos (π * (j i : ℝ) * t) * Real.cos (π * (k i : ℝ) * t))]
  simp_rw [setIntegral_Ioo_zero_one_cos_mul_cos]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hterm : ∀ i : Fin d, (if j i = 0 then (1 : ℝ) else 2⁻¹) =
        if j i ≠ 0 then 2⁻¹ else 1 := fun i ↦ by by_cases h : j i = 0 <;> simp [h]
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  · rw [ite_eq_right hjk]
    have ⟨i, hi⟩ : ∃ i, j i ≠ k i := by
      by_contra hall; push Not at hall; exact hjk (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Exact $L^2((0, 1)^d)$ orthonormality of normalized cosine modes. -/
theorem setIntegral_unitOpenCube_normCosineMode_mul {d : ℕ} (j k : Fin d → ℕ) :
    ∫ x in unitOpenCube d, normCosineMode j x * normCosineMode k x =
      if j = k then 1 else 0 := by
  have hmul : ∀ x : EuclideanSpace ℝ (Fin d),
      normCosineMode j x * normCosineMode k x =
        (cosineModeNormFactor j * cosineModeNormFactor k) *
          (cosineMode j x * cosineMode k x) := fun x ↦ by
    simp only [normCosineMode_apply]; ring
  simp_rw [hmul, integral_const_mul, setIntegral_unitOpenCube_cosineMode_mul]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, ← sq, cosineModeNormFactor_sq, ← mul_pow]
    rw [mul_inv_cancel₀ (two_ne_zero (α := ℝ)), one_pow]
  · simp [hjk]

/-- `cosineMode k` belongs to $L^2((0, 1)^d)$. -/
lemma memLp_cosineMode {d : ℕ} (k : Fin d → ℕ) :
    MemLp (cosineMode k) 2 (volume.restrict (unitOpenCube d)) :=
  MemLp.of_bound (continuous_cosineMode k).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ norm_cosineMode_le_one k x)

/-- `normCosineMode k` belongs to $L^2((0, 1)^d)$. -/
lemma memLp_normCosineMode {d : ℕ} (k : Fin d → ℕ) :
    MemLp (normCosineMode k) 2 (volume.restrict (unitOpenCube d)) :=
  (memLp_cosineMode k).const_mul (cosineModeNormFactor k)

/-- The $L^2((0, 1)^d)$ class of `normCosineMode k`. -/
def normCosineModeLp {d : ℕ} (k : Fin d → ℕ) :
    Lp ℝ 2 (volume.restrict (unitOpenCube d)) :=
  (memLp_normCosineMode k).toLp (normCosineMode k)

/-- Almost-everywhere representative of `normCosineModeLp k`. -/
lemma coeFn_normCosineModeLp {d : ℕ} (k : Fin d → ℕ) :
    ⇑(normCosineModeLp k) =ᵐ[volume.restrict (unitOpenCube d)] normCosineMode k :=
  (memLp_normCosineMode k).coeFn_toLp

/-- One-dimensional cosine Hilbert basis on `Ioo (0 : ℝ) 1` transported from
`TauCeti.chebyshevCosineHilbertBasis`. -/
private def cosineHilbertBasis1D :
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) //
      ∀ n : ℕ, ⇑(B n) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t ↦ (if n = 0 then 1 else Real.sqrt 2) * Real.cos (π * (n : ℝ) * t)} := by
  let μ01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ01 :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let fn : ℕ → ℝ → ℝ := fun n t ↦ (if n = 0 then 1 else Real.sqrt 2) * Real.cos (π * (n : ℝ) * t)
  have hm : ∀ n, MemLp (fn n) 2 μ01 := fun n ↦
    MemLp.of_bound (by fun_prop) |(if n = 0 then (1 : ℝ) else Real.sqrt 2)|
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot (v := fun n ↦ (hm n).toLp (fn n)) ?_ ?_, fun n ↦ by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; exact (hm n).coeFn_toLp⟩
  · rw [orthonormal_iff_ite]; intro m n
    rw [L2.inner_def]
    have hcongr : ∫ t in Ioo (0 : ℝ) 1, inner ℝ ((hm m).toLp (fn m) t) ((hm n).toLp (fn n) t) =
        ((if m = 0 then (1 : ℝ) else Real.sqrt 2) * (if n = 0 then 1 else Real.sqrt 2)) *
          ∫ t in Ioo (0 : ℝ) 1, Real.cos (π * (m : ℝ) * t) * Real.cos (π * (n : ℝ) * t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(hm m).coeFn_toLp, (hm n).coeFn_toLp] with t h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, h2]; dsimp only [fn]; ring
    rw [hcongr, setIntegral_Ioo_zero_one_cos_mul_cos]
    by_cases hmn : m = n
    · subst hmn
      by_cases hm0 : m = 0
      · subst hm0; simp
      · simp [hm0, Real.mul_self_sqrt zero_le_two]
    · simp [hmn]
  · rw [Submodule.eq_bot_iff]; intro f hf
    let e : ℝ ≃ᵐ ℝ :=
      { toFun := fun t ↦ π * t
        invFun := fun θ ↦ π⁻¹ * θ
        left_inv := fun t ↦ by field_simp [Real.pi_ne_zero]
        right_inv := fun θ ↦ by field_simp [Real.pi_ne_zero]
        measurable_toFun := measurable_const.mul measurable_id
        measurable_invFun := measurable_const.mul measurable_id }
    let g : ℝ → ℝ := fun θ ↦ f (π⁻¹ * θ)
    have hmp_inv : MeasurePreserving (fun θ : ℝ ↦ π⁻¹ * θ)
        (ENNReal.ofReal π⁻¹ • TauCeti.chebyshevAngleMeasure)
        (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [TauCeti.chebyshevAngleMeasure_def]
      have hscale : Measure.map (fun θ : ℝ ↦ π⁻¹ * θ) (volume : Measure ℝ) =
          ENNReal.ofReal π • (volume : Measure ℝ) := by
        simpa [abs_of_pos Real.pi_pos] using Real.map_volume_mul_left (inv_ne_zero Real.pi_ne_zero)
      have hpre : (fun θ : ℝ ↦ π⁻¹ * θ) ⁻¹' Ioc (0 : ℝ) 1 = Ioc 0 π := by
        ext θ; simp only [mem_preimage, mem_Ioc]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by nlinarith [Real.pi_pos, mul_inv_cancel₀ Real.pi_ne_zero],
            by have := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
               rwa [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul, mul_one] at this⟩
        · rintro ⟨h1, h2⟩
          exact ⟨mul_pos (inv_pos.mpr Real.pi_pos) h1,
            by have := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr Real.pi_pos).le
               rwa [inv_mul_cancel₀ Real.pi_ne_zero] at this⟩
      have hmeas_inv : Measurable (fun θ : ℝ ↦ π⁻¹ * θ) := measurable_const.mul measurable_id
      refine ⟨hmeas_inv, ?_⟩
      rw [Measure.map_smul, ← hpre, ← Measure.restrict_map hmeas_inv measurableSet_Ioc, hscale,
        Measure.restrict_smul, smul_smul, ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le,
        inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one, one_smul]
      exact hmeas_inv.aemeasurable
    have hf_ioc : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Lp.memLp f
    have hg_smul : MemLp g 2 (ENNReal.ofReal π⁻¹ • TauCeti.chebyshevAngleMeasure) :=
      hf_ioc.comp_measurePreserving hmp_inv
    have hg_lp : MemLp g 2 TauCeti.chebyshevAngleMeasure := by
      have h2 := hg_smul.smul_measure ENNReal.ofReal_ne_top (c := ENNReal.ofReal π)
      rwa [smul_smul, ← ENNReal.ofReal_mul Real.pi_pos.le,
        mul_inv_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one, one_smul] at h2
    let G : Lp ℝ 2 TauCeti.chebyshevAngleMeasure := hg_lp.toLp g
    have hG0 : G = 0 := by
      apply (TauCeti.chebyshevCosineHilbertBasis ℝ).repr.injective
      rw [map_zero]; ext n
      rw [FunLike.coe_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, L2.inner_def]
      have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨n, rfl⟩)
      rw [L2.inner_def] at hin
      have hzero_f : ∫ t in Ioo (0 : ℝ) 1, Real.cos (π * (n : ℝ) * t) * f t = 0 := by
        have hpos : (if n = 0 then (1 : ℝ) else Real.sqrt 2) ≠ 0 := by
          split_ifs <;> positivity
        have hmul0 : (if n = 0 then (1 : ℝ) else Real.sqrt 2) *
            ∫ t in Ioo (0 : ℝ) 1, Real.cos (π * (n : ℝ) * t) * f t = 0 := by
          rw [← integral_const_mul]
          refine (integral_congr_ae ((hm n).coeFn_toLp.mono fun t ht ↦ ?_)).trans hin
          rw [RCLike.inner_apply, conj_trivial, ht]; dsimp only [fn]; ring
        exact (mul_eq_zero.1 hmul0).resolve_left hpos
      have hzero_ioc : ∫ t in (0 : ℝ)..1, Real.cos (π * (n : ℝ) * t) * f t = 0 := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        exact hzero_f
      have hzero_theta : ∫ θ in (0 : ℝ)..π, Real.cos ((n : ℝ) * θ) * g θ = 0 := by
        let h : ℝ → ℝ := fun θ ↦ Real.cos ((n : ℝ) * θ) * g θ
        have hcomp :=
          intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) h Real.pi_ne_zero
        simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
        have heq : (fun t : ℝ ↦ h (π * t)) = fun t : ℝ ↦ Real.cos (π * (n : ℝ) * t) * f t := by
          ext t; simp only [h, g]
          rw [show π⁻¹ * (π * t) = t by field_simp [Real.pi_ne_zero],
            show (n : ℝ) * (π * t) = π * (n : ℝ) * t by ring]
        rw [heq, hzero_ioc] at hcomp
        exact (mul_eq_zero.1 hcomp.symm).resolve_left (inv_ne_zero Real.pi_ne_zero)
      have hc : ∀ θ, TauCeti.normalizedChebyshevCosine n θ =
          (Real.sqrt (TauCeti.chebyshevTNormSq n))⁻¹ * Real.cos ((n : ℝ) * θ) := fun θ ↦ by
        rw [TauCeti.normalizedChebyshevCosine_def, div_eq_inv_mul, TauCeti.chebyshevCosine_def]
      calc ∫ θ, inner ℝ (TauCeti.chebyshevCosineHilbertBasis ℝ n θ) (G θ)
              ∂TauCeti.chebyshevAngleMeasure
          = ∫ θ, TauCeti.normalizedChebyshevCosine n θ * g θ ∂TauCeti.chebyshevAngleMeasure := by
            refine integral_congr_ae ?_
            filter_upwards [TauCeti.coeFn_chebyshevCosineHilbertBasis ℝ n, hg_lp.coeFn_toLp]
              with θ h1 h2
            rw [RCLike.inner_apply, conj_trivial, h1, h2]
            change g θ * TauCeti.normalizedChebyshevCosine n θ = _
            ring
        _ = (Real.sqrt (TauCeti.chebyshevTNormSq n))⁻¹ *
              ∫ θ in (0 : ℝ)..π, Real.cos ((n : ℝ) * θ) * g θ := by
            rw [TauCeti.integral_chebyshevAngleMeasure, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_
            rw [hc θ, mul_assoc]
        _ = 0 := by rw [hzero_theta, mul_zero]
    have hg0 : g =ᵐ[TauCeti.chebyshevAngleMeasure] 0 := by
      have h1 : g =ᵐ[TauCeti.chebyshevAngleMeasure] ⇑G := hg_lp.coeFn_toLp.symm
      rw [hG0] at h1
      exact h1.trans (Lp.coeFn_zero ℝ 2 _)
    have hg0_smul : g =ᵐ[ENNReal.ofReal π⁻¹ • TauCeti.chebyshevAngleMeasure] 0 :=
      Measure.ae_smul_measure hg0 _
    have hf0_ioc : f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
      have hmp_fwd : MeasurePreserving (fun t : ℝ ↦ π * t)
          (volume.restrict (Ioc (0 : ℝ) 1))
          (ENNReal.ofReal π⁻¹ • TauCeti.chebyshevAngleMeasure) :=
        hmp_inv.symm e.symm
      filter_upwards [hmp_fwd.quasiMeasurePreserving.ae_eq_comp hg0_smul] with t ht
      change f (π⁻¹ * (π * t)) = 0 at ht
      rwa [show π⁻¹ * (π * t) = t by field_simp [Real.pi_ne_zero]] at ht
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hf0_ioc
    exact Lp.ext (hf0_ioc.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- Inductive tensor construction of the multidimensional cosine Hilbert basis on
`Measure.pi (fun _ : Fin d ↦ volume.restrict (Ioo 0 1))`. -/
private def cosineHilbertBasisPi :
    ∀ d : ℕ,
      {B : HilbertBasis (Fin d → ℕ) ℝ
          (Lp ℝ 2 (Measure.pi fun _ : Fin d ↦ volume.restrict (Ioo (0 : ℝ) 1))) //
        ∀ k, ⇑(B k) =ᵐ[Measure.pi fun _ : Fin d ↦ volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ ∏ i : Fin d, (if k i = 0 then 1 else Real.sqrt 2) *
            Real.cos (π * (k i : ℝ) * x i)}
  | 0 => by
      let μ := Measure.pi fun _ : Fin 0 ↦ volume.restrict (Ioo (0 : ℝ) 1)
      have huniv : (univ : Set (Fin 0 → ℝ)) = {0} := by ext x; simp [Subsingleton.elim x 0]
      have hvol : μ {0} = 1 := by
        rw [← huniv, show (univ : Set (Fin 0 → ℝ)) = univ.pi fun _ ↦ univ by simp, Measure.pi_pi]
        simp
      have : IsFiniteMeasure μ := ⟨by rw [huniv, hvol]; exact ENNReal.one_lt_top⟩
      have hm : MemLp (fun _ : Fin 0 → ℝ ↦ (1 : ℝ)) 2 μ := memLp_const 1
      refine ⟨HilbertBasis.mkOfOrthogonalEqBot (v := fun _ : Fin 0 → ℕ ↦ hm.toLp _) ?_ ?_,
        fun _ ↦ by
          rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
          exact hm.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]; simp⟩
      · rw [orthonormal_iff_ite]; intro k k'
        rw [Subsingleton.elim k k', ite_eq_left rfl, L2.inner_def]
        have hint : ∫ x, inner ℝ (hm.toLp _ x) (hm.toLp _ x) ∂μ = ∫ _ : Fin 0 → ℝ, (1 : ℝ) ∂μ :=
          integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]; simp)
        rw [hint, ← setIntegral_univ, huniv, integral_singleton]
        simp only [Measure.real, hvol, ENNReal.toReal_one, smul_eq_mul, mul_one]
      · rw [Submodule.eq_bot_iff]; intro f hf
        have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨Fin.elim0, rfl⟩)
        rw [L2.inner_def] at hin
        have h0 : f 0 = 0 := by
          have hint : ∫ x, f x ∂μ = 0 :=
            (integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by
              rw [RCLike.inner_apply, conj_trivial, hx, mul_one])).trans hin
          rwa [← setIntegral_univ, huniv, integral_singleton, Measure.real, hvol,
            ENNReal.toReal_one, one_smul] at hint
        exact Lp.ext ((Lp.coeFn_zero ℝ 2 μ).mono fun x hx ↦ by
          rw [hx, Subsingleton.elim x 0]; exact h0)
  | n + 1 => by
      let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
      let μ' := Measure.pi fun _ : Fin n ↦ volume.restrict (Ioo (0 : ℝ) 1)
      let μ := Measure.pi fun _ : Fin (n + 1) ↦ volume.restrict (Ioo (0 : ℝ) 1)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e μ (μ₀.prod μ') := measurePreserving_piFinSuccAbove _ 0
      obtain ⟨B₀, hB₀⟩ := cosineHilbertBasis1D
      obtain ⟨B', hB'⟩ := cosineHilbertBasisPi n
      let U : Lp ℝ 2 (μ₀.prod μ') ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
        Lp.compMeasurePreservingₗᵢEquiv ℝ hmp hmp.symm (Eventually.of_forall e.apply_symm_apply)
      let v : (Fin (n + 1) → ℕ) → Lp ℝ 2 μ := fun k ↦ U ((B₀.prod B') (k 0, fun m ↦ k m.succ))
      have hv_orth : Orthonormal ℝ v := by
        rw [orthonormal_iff_ite]; intro k k'
        rw [LinearIsometryEquiv.inner_map_map, (orthonormal_iff_ite.1 (B₀.prod B').orthonormal)]
        have hiff : (k 0, fun m : Fin n ↦ k m.succ) = (k' 0, fun m : Fin n ↦ k' m.succ) ↔ k = k' :=
          ⟨fun h ↦ funext fun m ↦ Fin.cases (congrArg Prod.fst h)
            (fun j ↦ congrFun (congrArg Prod.snd h) j) m, fun h ↦ by subst h; rfl⟩
        exact if_congr hiff rfl rfl
      have hv_bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro f hf
        apply U.symm.injective; rw [map_zero]
        apply (B₀.prod B').repr.injective; rw [map_zero]; ext p
        rw [FunLike.coe_zero, Pi.zero_apply, (B₀.prod B').repr_apply_apply,
          ← LinearIsometryEquiv.inner_map_map U, LinearIsometryEquiv.apply_symm_apply]
        exact (Submodule.mem_orthogonal _ _).1 hf _
          (Submodule.subset_span ⟨Fin.cases p.1 p.2, by dsimp [v]⟩)
      refine ⟨HilbertBasis.mkOfOrthogonalEqBot hv_orth hv_bot, fun k ↦ ?_⟩
      rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ')).tendsto_ae.eventually
        (hB₀ (k 0))
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ₀) (ν := μ')).tendsto_ae.eventually
        (hB' (fun m ↦ k m.succ))
      have hprod := (HilbertBasis.coeFn_prod B₀ B' (k 0, fun m ↦ k m.succ)).trans (by
        filter_upwards [h1, h2] with p hp1 hp2
        exact congrArg₂ (· * ·) hp1 hp2)
      filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ hmp hmp.symm
          (Eventually.of_forall e.apply_symm_apply) ((B₀.prod B') (k 0, fun m ↦ k m.succ)),
        hmp.quasiMeasurePreserving.ae_eq_comp hprod] with x hx1 hx2
      change (U ((B₀.prod B') (k 0, fun m ↦ k m.succ))) x = _
      rw [hx1, hx2, Function.comp_apply, Fin.prod_univ_succ]; rfl

/-- Complete orthonormal cosine Hilbert basis of $L^2((0, 1)^d)$ indexed by `Fin d → ℕ`. -/
def cosineHilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (volume.restrict (unitOpenCube d))) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp := measurePreserving_ofLp_unitOpenCube d
  let U : Lp ℝ 2 (Measure.pi fun _ : Fin d ↦ volume.restrict (Ioo (0 : ℝ) 1)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (unitOpenCube d)) :=
    Lp.compMeasurePreservingₗᵢEquiv ℝ hmp hmp.symm (Eventually.of_forall e.apply_symm_apply)
  exact (cosineHilbertBasisPi d).val.mapₗᵢ U

/-- Every basis vector of `cosineHilbertBasis d` equals `normCosineModeLp k`. -/
@[simp]
lemma cosineHilbertBasis_apply {d : ℕ} (k : Fin d → ℕ) :
    cosineHilbertBasis d k = normCosineModeLp k := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp := measurePreserving_ofLp_unitOpenCube d
  apply Lp.ext
  have h1 : ⇑(cosineHilbertBasis d k) =ᵐ[volume.restrict (unitOpenCube d)]
      fun x ↦ ((cosineHilbertBasisPi d).val k) (e x) := by
    let U : Lp ℝ 2 (Measure.pi fun _ : Fin d ↦ volume.restrict (Ioo (0 : ℝ) 1)) ≃ₗᵢ[ℝ]
        Lp ℝ 2 (volume.restrict (unitOpenCube d)) :=
      Lp.compMeasurePreservingₗᵢEquiv ℝ hmp hmp.symm (Eventually.of_forall e.apply_symm_apply)
    change ⇑(((cosineHilbertBasisPi d).val.mapₗᵢ U) k) =ᵐ[volume.restrict (unitOpenCube d)] _
    rw [HilbertBasis.mapₗᵢ_apply]
    exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ hmp hmp.symm
      (Eventually.of_forall e.apply_symm_apply) ((cosineHilbertBasisPi d).val k)
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp ((cosineHilbertBasisPi d).property k)
  filter_upwards [h1, h2, coeFn_normCosineModeLp k] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3, normCosineMode_eq_prod]
  rfl

/-- Almost-everywhere representative of `cosineHilbertBasis d k`. -/
lemma coeFn_cosineHilbertBasis {d : ℕ} (k : Fin d → ℕ) :
    ⇑(cosineHilbertBasis d k) =ᵐ[volume.restrict (unitOpenCube d)] normCosineMode k := by
  rw [cosineHilbertBasis_apply]
  exact coeFn_normCosineModeLp k

/-- The linear span of the cosine modes is dense in `C(unitClosedCube d, ℝ)` by Stone–Weierstrass.
-/
theorem dense_span_cosineMode_continuousMap (d : ℕ) :
    Dense (Submodule.span ℝ (Set.range fun k : Fin d → ℕ ↦
      (⟨fun x : unitClosedCube d ↦ cosineMode k x.val,
        (continuous_cosineMode k).comp continuous_subtypeVal⟩ :
          C(unitClosedCube d, ℝ))) : Set C(unitClosedCube d, ℝ)) := by
  let φ : (Fin d → ℕ) → C(unitClosedCube d, ℝ) := fun k ↦
    ⟨fun x : unitClosedCube d ↦ cosineMode k x.val,
      (continuous_cosineMode k).comp continuous_subtypeVal⟩
  let A : Subalgebra ℝ C(unitClosedCube d, ℝ) :=
    { carrier := Submodule.span ℝ (Set.range φ)
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun r ↦ by
        have hr : algebraMap ℝ C(unitClosedCube d, ℝ) r = r • φ 0 := by
          ext x; simp [φ]
        rw [hr]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
      mul_mem' := fun {f g} hf hg ↦ by
        induction hf using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨j, rfl⟩ := hu
          induction hg using Submodule.span_induction with
          | mem v hv =>
            obtain ⟨k, rfl⟩ := hv
            have hmul : φ j * φ k =
                (2 : ℝ)⁻¹ ^ d • ∑ σ : Fin d → Bool, φ (cosineModeCombine j k σ) := by
              ext x
              simp only [mul_apply, smul_apply,
                FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, φ, ContinuousMap.coe_mk]
              exact cosineMode_mul_cosineMode j k x.val
            rw [hmul]
            exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦
              Submodule.subset_span ⟨cosineModeCombine j k σ, rfl⟩)
          | zero => rw [mul_zero]; exact Submodule.zero_mem _
          | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
          | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
        | zero => rw [zero_mul]; exact Submodule.zero_mem _
        | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
        | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : x.val ≠ y.val := Subtype.coe_ne_coe.mpr hxy
    have ⟨i, hi⟩ : ∃ i : Fin d, x.val i ≠ y.val i := by
      by_contra hall; push Not at hall; exact hne (PiLp.ext fun i ↦ hall i)
    let k : Fin d → ℕ := Pi.single i 1
    refine ⟨φ k, ⟨φ k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩, ?_⟩
    have hval : ∀ z : unitClosedCube d, φ k z = Real.cos (π * z.val i) := fun z ↦ by
      simp only [φ, ContinuousMap.coe_mk, cosineMode_apply]
      rw [Finset.prod_eq_single i]
      · simp [k]
      · intro j _ hji; simp [k, Pi.single_eq_of_ne hji]
      · intro hi'; exact (hi' (Finset.mem_univ i)).elim
    rw [hval x, hval y]
    intro heq
    have hxin : π * x.val i ∈ Icc 0 π :=
      ⟨mul_nonneg Real.pi_pos.le (x.property i).1, mul_le_of_le_one_right Real.pi_pos.le
          (x.property i).2⟩
    have hyin : π * y.val i ∈ Icc 0 π :=
      ⟨mul_nonneg Real.pi_pos.le (y.property i).1, mul_le_of_le_one_right Real.pi_pos.le
          (y.property i).2⟩
    have hprod_eq := Real.injOn_cos hxin hyin heq
    exact hi (mul_left_cancel₀ Real.pi_ne_zero hprod_eq)
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  intro f
  have hmem : f ∈ (A.topologicalClosure : Set C(unitClosedCube d, ℝ)) := by
    rw [htop]; trivial
  exact hmem

end CosineHilbertBasis

end SpectralBarron
