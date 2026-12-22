module

public import PaperLib.Analysis.HarmonicAnalysis.VladimirovTaibleson.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Support

/-!
# Fourier Multiplier Representation of the Vladimirov--Taibleson Operator

Fourier transform and inverse Fourier transform on $K^n$ over a nonarchimedean local field $K$
($q = \lvert \kappa_K \rvert$) with respect to a rank-zero additive character $\chi$ and normalized
product Haar measure $\mu_{K^n}$, exact evaluation of the Taibleson kernel integral, Fourier
multiplier representation of $D^{\alpha, n}$ on the Bruhat--Schwartz space $\mathcal{D}(K^n)$,
and the ball-character eigenfunction identity.

## Main declarations

* `VladimirovTaibleson.vtFourierTransform`, `VladimirovTaibleson.vtInvFourierTransform`,
  `VladimirovTaibleson.vtFourierTransform_eq_localFourierTransform`,
  `VladimirovTaibleson.vtFourierTransform_indicator_localClosedBall`: dot-product Fourier and
  inverse Fourier transforms on $K^n$ and exact ball-indicator transform.
* `VladimirovTaibleson.integrable_taiblesonKernel`,
  `VladimirovTaibleson.setIntegral_taiblesonKernel`: integrability and exact evaluation
  $c_{n, \alpha} \int_{K^n} (1 - \chi(-y \cdot \xi)) \lVert y \rVert_{K^n}^{-(n + \alpha)}\,
  d\mu_{K^n}(y) = \lVert \xi \rVert_{K^n}^\alpha$ of the Taibleson kernel.
* `VladimirovTaibleson.isLocallyConstant_vladimirovOpComplex_of_mem_localSchwartz`,
  `VladimirovTaibleson.integrable_vladimirovOpComplex_of_mem_localSchwartz`,
  `VladimirovTaibleson.memLp_vladimirovOpComplex_of_mem_localSchwartz`,
  `VladimirovTaibleson.vtFourierTransform_vladimirovOpComplex`,
  `VladimirovTaibleson.vladimirovOpComplex_eq_vtInvFourierTransform_rpow_mul`: regularity,
  $L^1 \cap L^2$ mapping property, Fourier symbol $\mathcal{F}(D^{\alpha, n} u)(\xi) =
  \lVert \xi \rVert_{K^n}^\alpha (\mathcal{F} u)(\xi)$, and inverse Fourier multiplier
  representation on $\mathcal{D}(K^n)$.
* `VladimirovTaibleson.vladimirovOpComplex_indicator_mul_addChar`: ball-character eigenfunction
  identity $D^{\alpha, n}(\mathbf{1}_{B_N(K^n)} \chi(\cdot \cdot \eta))(x) =
  \lVert \eta \rVert_{K^n}^\alpha \chi(x \cdot \eta)$ for $\lVert \eta \rVert_{K^n} > q^{-N}$ and
  $x \in B_N(K^n)$.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Neumann problem: weak and strong
  solutions*, arXiv:2508.20548 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace VladimirovTaibleson

/-! ### Dot-Product Fourier Transform and Inverse Fourier Transform on $K^n$ -/

section FourierTransforms
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

/-- The dot-product Fourier transform $(\mathcal{F} f)(\xi) = \int_{K^n} \chi(x \cdot \xi)\,
f(x)\, d\mu_{K^n}(x)$ on $K^n$. -/
noncomputable def vtFourierTransform (χ : AddChar K ℂ) (n : ℕ) (f : (Fin n → K) → ℂ)
    (ξ : Fin n → K) : ℂ :=
  ∫ x, χ (localDotProduct x ξ) * f x ∂(localVecAddHaar K n)

theorem vtFourierTransform_def (χ : AddChar K ℂ) (n : ℕ) (f : (Fin n → K) → ℂ) (ξ : Fin n → K) :
    vtFourierTransform K χ n f ξ =
      ∫ x, χ (localDotProduct x ξ) * f x ∂(localVecAddHaar K n) := rfl

/-- The dot-product inverse Fourier transform $(\mathcal{F}^{-1} f)(x) = \int_{K^n} \chi(-x \cdot
\xi)\, f(\xi)\, d\mu_{K^n}(\xi)$ on $K^n$. -/
noncomputable def vtInvFourierTransform (χ : AddChar K ℂ) (n : ℕ) (f : (Fin n → K) → ℂ)
    (x : Fin n → K) : ℂ :=
  ∫ ξ, χ (-localDotProduct x ξ) * f ξ ∂(localVecAddHaar K n)

theorem vtInvFourierTransform_def (χ : AddChar K ℂ) (n : ℕ) (f : (Fin n → K) → ℂ) (x : Fin n → K) :
    vtInvFourierTransform K χ n f x =
      ∫ ξ, χ (-localDotProduct x ξ) * f ξ ∂(localVecAddHaar K n) := rfl

variable {K}

private lemma integrable_addChar_dotProduct_mul {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ)
    {n : ℕ} {f : (Fin n → K) → ℂ} (hf : Integrable f (localVecAddHaar K n)) (ξ : Fin n → K) :
    Integrable (fun x : Fin n → K ↦ χ (localDotProduct x ξ) * f x) (localVecAddHaar K n) := by
  have hcont : Continuous (fun x : Fin n → K ↦ χ (localDotProduct x ξ)) :=
    hχ.1.comp (continuous_localDotProduct_left ξ)
  refine hf.norm.mono' (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, hχ.2.1, one_mul]

private lemma integrable_addChar_neg_dotProduct_mul {χ : AddChar K ℂ}
    (hχ : IsSmoothUnitaryAddChar χ) {n : ℕ} {f : (Fin n → K) → ℂ}
    (hf : Integrable f (localVecAddHaar K n)) (x : Fin n → K) :
    Integrable (fun ξ : Fin n → K ↦ χ (-localDotProduct x ξ) * f ξ) (localVecAddHaar K n) := by
  have hcont : Continuous (fun ξ : Fin n → K ↦ χ (-localDotProduct x ξ)) :=
    hχ.1.comp (continuous_localDotProduct_right x).neg
  refine hf.norm.mono' (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, hχ.2.1, one_mul]

/-- Additivity of `vtFourierTransform` on $L^1(K^n)$. -/
theorem vtFourierTransform_add {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ) (n : ℕ)
    {f g : (Fin n → K) → ℂ} (hf : Integrable f (localVecAddHaar K n))
    (hg : Integrable g (localVecAddHaar K n)) (ξ : Fin n → K) :
    vtFourierTransform K χ n (f + g) ξ =
      vtFourierTransform K χ n f ξ + vtFourierTransform K χ n g ξ := by
  rw [vtFourierTransform_def, vtFourierTransform_def, vtFourierTransform_def]
  simp_rw [Pi.add_apply, mul_add]
  exact integral_add (integrable_addChar_dotProduct_mul hχ hf ξ)
    (integrable_addChar_dotProduct_mul hχ hg ξ)

/-- Complex-scalar homogeneity of `vtFourierTransform`. -/
theorem vtFourierTransform_smul (χ : AddChar K ℂ) (n : ℕ) (c : ℂ) (f : (Fin n → K) → ℂ)
    (ξ : Fin n → K) :
    vtFourierTransform K χ n (c • f) ξ = c * vtFourierTransform K χ n f ξ := by
  rw [vtFourierTransform_def, vtFourierTransform_def]
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (χ _), ← integral_const_mul]

@[simp, grind =] theorem vtFourierTransform_zero (χ : AddChar K ℂ) (n : ℕ) (ξ : Fin n → K) :
    vtFourierTransform K χ n 0 ξ = 0 := by
  simp [vtFourierTransform]

@[simp, grind =] theorem vtFourierTransform_apply_zero (χ : AddChar K ℂ) (n : ℕ)
    (f : (Fin n → K) → ℂ) :
    vtFourierTransform K χ n f 0 = ∫ x, f x ∂(localVecAddHaar K n) := by
  simp [vtFourierTransform]

/-- Additivity of `vtInvFourierTransform` on $L^1(K^n)$. -/
theorem vtInvFourierTransform_add {χ : AddChar K ℂ} (hχ : IsSmoothUnitaryAddChar χ) (n : ℕ)
    {f g : (Fin n → K) → ℂ} (hf : Integrable f (localVecAddHaar K n))
    (hg : Integrable g (localVecAddHaar K n)) (x : Fin n → K) :
    vtInvFourierTransform K χ n (f + g) x =
      vtInvFourierTransform K χ n f x + vtInvFourierTransform K χ n g x := by
  rw [vtInvFourierTransform_def, vtInvFourierTransform_def, vtInvFourierTransform_def]
  simp_rw [Pi.add_apply, mul_add]
  exact integral_add (integrable_addChar_neg_dotProduct_mul hχ hf x)
    (integrable_addChar_neg_dotProduct_mul hχ hg x)

/-- Complex-scalar homogeneity of `vtInvFourierTransform`. -/
theorem vtInvFourierTransform_smul (χ : AddChar K ℂ) (n : ℕ) (c : ℂ) (f : (Fin n → K) → ℂ)
    (x : Fin n → K) :
    vtInvFourierTransform K χ n (c • f) x = c * vtInvFourierTransform K χ n f x := by
  rw [vtInvFourierTransform_def, vtInvFourierTransform_def]
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (χ _), ← integral_const_mul]

@[simp, grind =] theorem vtInvFourierTransform_zero (χ : AddChar K ℂ) (n : ℕ) (x : Fin n → K) :
    vtInvFourierTransform K χ n 0 x = 0 := by
  simp [vtInvFourierTransform]

@[simp, grind =] theorem vtInvFourierTransform_apply_zero (χ : AddChar K ℂ) (n : ℕ)
    (f : (Fin n → K) → ℂ) :
    vtInvFourierTransform K χ n f 0 = ∫ ξ, f ξ ∂(localVecAddHaar K n) := by
  simp [vtInvFourierTransform]

/-- Relation `vtInvFourierTransform K χ n f x = vtFourierTransform K χ n f (-x)`. -/
theorem vtInvFourierTransform_eq_vtFourierTransform_neg (χ : AddChar K ℂ) (n : ℕ)
    (f : (Fin n → K) → ℂ) (x : Fin n → K) :
    vtInvFourierTransform K χ n f x = vtFourierTransform K χ n f (-x) := by
  rw [vtInvFourierTransform_def, vtFourierTransform_def]
  simp_rw [localDotProduct_neg_right, localDotProduct_comm x]

/-- Identification of `vtFourierTransform` with `localFourierTransform` for the standard identity
dot-product bilinear form. -/
theorem vtFourierTransform_eq_localFourierTransform (χ : AddChar K ℂ) (n : ℕ)
    (f : (Fin n → K) → ℂ) (ξ : Fin n → K) :
    vtFourierTransform K χ n f ξ =
      localFourierTransform (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) K)) χ
        (localVecAddHaar K n) f ξ := by
  rw [vtFourierTransform_def, localFourierTransform_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hbilin : (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) K)) x ξ = localDotProduct x ξ := by
    rw [Matrix.toBilin'_apply', Matrix.one_mulVec, localDotProduct_def]; rfl
  rw [hbilin, mul_comm]

/-- Exact dot-product Fourier transform of the closed-ball indicator $\mathbf{1}_{B_N(K^n)}$ for
a rank-zero additive character $\chi$: $\mathcal{F}(\mathbf{1}_{B_N(K^n)}) = q^{n N}
\mathbf{1}_{B_{-N}(K^n)}$. -/
theorem vtFourierTransform_indicator_localClosedBall {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) (n : ℕ) (N : ℤ) (ξ : Fin n → K) :
    vtFourierTransform K χ n ((localClosedBall K n N).indicator fun _ ↦ (1 : ℂ)) ξ =
      ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) : ℂ) *
        (localClosedBall K n (-N)).indicator (fun _ ↦ (1 : ℂ)) ξ := by
  rw [vtFourierTransform_def]
  have hind (x : Fin n → K) :
      χ (localDotProduct x ξ) * ((localClosedBall K n N).indicator fun _ ↦ (1 : ℂ)) x =
        (localClosedBall K n N).indicator (fun z ↦ χ (localDotProduct z ξ)) x := by
    by_cases hx : x ∈ localClosedBall K n N
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  simp_rw [hind]
  rw [integral_indicator (measurableSet_localClosedBall n N),
    setIntegral_localClosedBall_addChar hχ N ξ]
  by_cases hξ : ξ ∈ localClosedBall K n (-N)
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (mem_localClosedBall_iff.mp hξ)).elim,
      Set.indicator_of_mem hξ, mul_one]
  · rw [ite_eq_right_iff.mpr fun hle ↦ (hξ (mem_localClosedBall_iff.mpr hle)).elim,
      Set.indicator_of_notMem hξ, mul_zero]

end FourierTransforms

/-! ### Exact Evaluation of the Taibleson Kernel Integral -/

section TaiblesonKernel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma addChar_neg_localDotProduct_eq_one_of_mem_localClosedBall {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {n : ℕ} {k : ℤ} {ξ y : Fin n → K}
    (hξ : localSupNorm K n ξ ≤ (Nat.card 𝓀[K] : ℝ) ^ k) (hy : y ∈ localClosedBall K n (-k)) :
    χ (-localDotProduct y ξ) = 1 := by
  have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  refine hχ.2.1 _ ?_
  rw [SetLike.mem_coe, mem_integer_iff_normalizedAbsoluteValue_le_one]
  have hle : (normalizedAbsoluteValue K (-localDotProduct y ξ) : ℝ) ≤ 1 := by
    rw [← localDotProduct_neg_left]
    calc (normalizedAbsoluteValue K (localDotProduct (-y) ξ) : ℝ)
      _ ≤ localSupNorm K n (-y) * localSupNorm K n ξ :=
          normalizedAbsoluteValue_localDotProduct_le (-y) ξ
      _ ≤ (Nat.card 𝓀[K] : ℝ) ^ (-k) * (Nat.card 𝓀[K] : ℝ) ^ k := by
          rw [localSupNorm_neg]
          exact mul_le_mul (mem_localClosedBall_iff.mp hy) hξ (localSupNorm_nonneg ξ)
            (zpow_pos hq0 (-k)).le
      _ = 1 := by rw [← zpow_add₀ hq0.ne', neg_add_cancel, zpow_zero]
  exact_mod_cast hle

private lemma integrableOn_addChar_neg_dotProduct_div_rpow_compl {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 0 < α) (n : ℕ) (N : ℤ) (ξ : Fin n → K) :
    IntegrableOn
      (fun y : Fin n → K ↦
        χ (-localDotProduct y ξ) / (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ))
      (localClosedBall K n N)ᶜ (localVecAddHaar K n) := by
  have hnum_meas : Measurable (fun y : Fin n → K ↦ χ (-localDotProduct y ξ)) :=
    (hχ.1.1.comp (continuous_localDotProduct_left ξ).neg).measurable
  have hden_meas :
      Measurable (fun y : Fin n → K ↦ (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp ((continuous_localSupNorm n).measurable.pow_const _)
  refine (integrableOn_inv_rpow_localClosedBall_compl hα N).mono'
    (hnum_meas.div hden_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (localSupNorm_nonneg y) _), hχ.1.2.1, one_div]

private lemma integrableOn_ofReal_inv_rpow_compl {α : ℝ} (hα : 0 < α) (n : ℕ) (N : ℤ) :
    IntegrableOn (fun y : Fin n → K ↦ ((((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹ : ℝ) : ℂ))
      (localClosedBall K n N)ᶜ (localVecAddHaar K n) :=
  Complex.ofRealCLM.integrable_comp (integrableOn_inv_rpow_localClosedBall_compl hα N)

/-- **Integrability of the Taibleson kernel** on $K^n$ for any rank-zero additive character $\chi$,
$\alpha > 0$, and $\xi \in K^n$. -/
theorem integrable_taiblesonKernel {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 < α) (n : ℕ) (ξ : Fin n → K) :
    Integrable (fun y : Fin n → K ↦
      (1 - χ (-localDotProduct y ξ)) / (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ))
      (localVecAddHaar K n) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · obtain ⟨k, hk⟩ := exists_int_localSupNorm_eq_zpow hξ
    set B := localClosedBall K n (-k)
    rw [← integrableOn_univ, ← Set.union_compl_self B, integrableOn_union]
    refine ⟨integrableOn_zero.congr_fun (fun y hy ↦ ?_) (measurableSet_localClosedBall n (-k)), ?_⟩
    · dsimp only
      rw [addChar_neg_localDotProduct_eq_one_of_mem_localClosedBall hχ hk.le hy, sub_self, zero_div]
    · have hsub : EqOn
          (fun y : Fin n → K ↦
            (1 - χ (-localDotProduct y ξ)) / (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ))
          (fun y : Fin n → K ↦
            ((((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹ : ℝ) : ℂ) -
              χ (-localDotProduct y ξ) / (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ))
          Bᶜ := fun y _ ↦ by
        dsimp only; rw [sub_div, one_div, Complex.ofReal_inv]
      rw [integrableOn_congr_fun hsub (measurableSet_localClosedBall n (-k)).compl]
      exact (integrableOn_ofReal_inv_rpow_compl hα n (-k)).sub
        (integrableOn_addChar_neg_dotProduct_div_rpow_compl hχ hα n (-k) ξ)

private lemma setIntegral_localSphere_addChar_neg_dotProduct {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {n : ℕ} {k : ℤ} {ξ : Fin n → K}
    (hξ : localSupNorm K n ξ = (Nat.card 𝓀[K] : ℝ) ^ k) (m : ℕ) :
    ∫ y in localSphere K n (-k + 1 + (m : ℤ)), χ (-localDotProduct y ξ)
        ∂(localVecAddHaar K n) =
      if m = 0 then -((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * (-k)) : ℂ) else 0 := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  set N : ℤ := -k + 1 + (m : ℤ)
  have hξ_neg : localSupNorm K n (-ξ) = (Nat.card 𝓀[K] : ℝ) ^ k := by rw [localSupNorm_neg, hξ]
  have hcongr : EqOn (fun y : Fin n → K ↦ χ (-localDotProduct y ξ))
      (fun y : Fin n → K ↦ χ (localDotProduct y (-ξ))) (localSphere K n N) :=
    fun y _ ↦ by dsimp only; rw [localDotProduct_neg_right]
  have hint_ball : IntegrableOn (fun y : Fin n → K ↦ χ (localDotProduct y (-ξ)))
      (localClosedBall K n N) (localVecAddHaar K n) :=
    (hχ.1.1.comp (continuous_localDotProduct_left (-ξ))).continuousOn.integrableOn_compact
      (isCompact_localClosedBall n N)
  rw [setIntegral_congr_fun (measurableSet_localSphere n N) hcongr, localSphere_eq_diff,
    setIntegral_sdiff (measurableSet_localClosedBall n (N - 1)) hint_ball
      (localClosedBall_monotone n (by omega))]
  have hN_gt : (Nat.card 𝓀[K] : ℝ) ^ (-N) < localSupNorm K n (-ξ) := by
    rw [hξ_neg, zpow_lt_zpow_iff_right₀ hq1]; omega
  rw [setIntegral_localClosedBall_addChar_of_gt hχ hN_gt, zero_sub]
  cases m with
  | zero =>
    have hN1 : N - 1 = -k := by simp [N]
    rw [hN1, setIntegral_localClosedBall_addChar_of_le hχ (by rw [hξ_neg, neg_neg])]
    simp
  | succ m' =>
    have hN1_gt : (Nat.card 𝓀[K] : ℝ) ^ (-(N - 1)) < localSupNorm K n (-ξ) := by
      rw [hξ_neg, zpow_lt_zpow_iff_right₀ hq1]; omega
    rw [setIntegral_localClosedBall_addChar_of_gt hχ hN1_gt, neg_zero]; simp

private lemma setIntegral_taiblesonKernel_compl {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 < α) {n : ℕ} {k : ℤ} {ξ : Fin n → K}
    (hξ : localSupNorm K n ξ = (Nat.card 𝓀[K] : ℝ) ^ k) :
    ∫ y in (localClosedBall K n (-k))ᶜ,
        χ (-localDotProduct y ξ) / (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ)
        ∂(localVecAddHaar K n) =
      -((((((Nat.card 𝓀[K] : ℝ) ^ (-k + 1)) ^ ((n : ℝ) + α))⁻¹ *
        (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * (-k)) : ℝ) : ℂ)) := by
  have hint := integrableOn_addChar_neg_dotProduct_div_rpow_compl hχ hα n (-k) ξ
  rw [compl_localClosedBall_eq_iUnion_localSphere n (-k)] at hint ⊢
  rw [integral_iUnion (fun m : ℕ ↦ measurableSet_localSphere n (-k + 1 + (m : ℤ)))
    (fun _ _ hij ↦ pairwiseDisjoint_localSphere n (by omega)) hint]
  have hterm (m : ℕ) :
      ∫ y in localSphere K n (-k + 1 + (m : ℤ)),
          χ (-localDotProduct y ξ) / (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ)
          ∂(localVecAddHaar K n) =
        if m = 0 then
          -((((((Nat.card 𝓀[K] : ℝ) ^ (-k + 1)) ^ ((n : ℝ) + α))⁻¹ *
            (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * (-k)) : ℝ) : ℂ))
        else 0 := by
    set N : ℤ := -k + 1 + (m : ℤ)
    have hcongr : EqOn
        (fun y : Fin n → K ↦
          χ (-localDotProduct y ξ) / (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ))
        (fun y : Fin n → K ↦
          ((((((Nat.card 𝓀[K] : ℝ) ^ N) ^ ((n : ℝ) + α))⁻¹ : ℝ) : ℂ)) *
            χ (-localDotProduct y ξ))
        (localSphere K n N) := fun y hy ↦ by
      dsimp only
      rw [mem_localSphere_iff.mp hy, div_eq_inv_mul, Complex.ofReal_inv]
    rw [setIntegral_congr_fun (measurableSet_localSphere n N) hcongr, integral_const_mul,
      setIntegral_localSphere_addChar_neg_dotProduct hχ hξ m]
    cases m with
    | zero =>
      have hN0 : N = -k + 1 := by simp [N]
      simp only [↓reduceIte, hN0, mul_neg, Complex.ofReal_mul, Complex.ofReal_zpow,
        Complex.ofReal_natCast]
    | succ m' => simp
  simp_rw [hterm]
  rw [tsum_eq_single 0 (fun m hm ↦ ite_eq_right_iff.mpr fun h0 ↦ (hm h0).elim),
    ite_eq_left_iff.mpr (by simp)]

/-- **Exact evaluation of the Taibleson kernel integral** on $K^n$: for any rank-zero additive
character $\chi$, $\alpha > 0$, and $\xi \in K^n$,
$$c_{n, \alpha} \int_{K^n} \frac{1 - \chi(-y \cdot \xi)}{\lVert y \rVert_{K^n}^{n + \alpha}}\,
  d\mu_{K^n}(y) = \lVert \xi \rVert_{K^n}^\alpha.$$ -/
theorem setIntegral_taiblesonKernel {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 < α) (n : ℕ) (ξ : Fin n → K) :
    (vladimirovConst K n α : ℂ) *
        ∫ y, (1 - χ (-localDotProduct y ξ)) / (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ)
          ∂(localVecAddHaar K n) =
      (((localSupNorm K n ξ) ^ α : ℝ) : ℂ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [Real.zero_rpow hα.ne']
  · have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
    have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := zero_lt_one.trans hq1
    obtain ⟨k, hk⟩ := exists_int_localSupNorm_eq_zpow hξ
    set B := localClosedBall K n (-k)
    have hint_all := integrable_taiblesonKernel hχ hα n ξ
    rw [← setIntegral_univ, ← Set.union_compl_self B,
      setIntegral_union disjoint_compl_right (measurableSet_localClosedBall n (-k)).compl
        hint_all.integrableOn hint_all.integrableOn]
    have hball0 : EqOn
        (fun y : Fin n → K ↦
          (1 - χ (-localDotProduct y ξ)) / (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ))
        (fun _ ↦ 0) B := fun y hy ↦ by
      dsimp only
      rw [addChar_neg_localDotProduct_eq_one_of_mem_localClosedBall hχ hk.le hy, sub_self, zero_div]
    have hcompl_split : EqOn
        (fun y : Fin n → K ↦
          (1 - χ (-localDotProduct y ξ)) / (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ))
        (fun y : Fin n → K ↦
          ((((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹ : ℝ) : ℂ) -
            χ (-localDotProduct y ξ) / (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ))
        Bᶜ := fun y _ ↦ by dsimp only; rw [sub_div, one_div, Complex.ofReal_inv]
    rw [setIntegral_congr_fun (measurableSet_localClosedBall n (-k)) hball0,
      setIntegral_congr_fun (measurableSet_localClosedBall n (-k)).compl hcompl_split,
      integral_sub (integrableOn_ofReal_inv_rpow_compl hα n (-k))
        (integrableOn_addChar_neg_dotProduct_div_rpow_compl hχ hα n (-k) ξ)]
    have hfirst : ∫ y in Bᶜ, ((((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹ : ℝ) : ℂ)
        ∂(localVecAddHaar K n) =
        (((1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / ((Nat.card 𝓀[K] : ℝ) ^ α - 1) *
          (Nat.card 𝓀[K] : ℝ) ^ ((k : ℝ) * α) : ℝ) : ℂ) := by
      have hcongr : EqOn (fun y : Fin n → K ↦ ((((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹ : ℝ) : ℂ))
          (fun y : Fin n → K ↦ Complex.ofRealCLM (((localSupNorm K n y) ^ ((n : ℝ) + α))⁻¹)) Bᶜ :=
        fun _ _ ↦ rfl
      rw [setIntegral_congr_fun (measurableSet_localClosedBall n (-k)).compl hcongr,
        Complex.ofRealCLM.integral_comp_comm (integrableOn_inv_rpow_localClosedBall_compl hα (-k)),
        setIntegral_inv_rpow_localClosedBall_compl hα (-k)]
      simp only [Complex.ofRealCLM_apply]
      congr 2; congr 1; push_cast; ring
    rw [hfirst, setIntegral_taiblesonKernel_compl hχ hα hk, hk]
    simp only [integral_zero, zero_add, sub_neg_eq_add]
    rw [← Complex.ofReal_add, ← Complex.ofReal_mul]
    congr 1
    have hqα_ne : (Nat.card 𝓀[K] : ℝ) ^ α - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow hq1 hα)).ne'
    have hden_ne : 1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)) ≠ 0 :=
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq1
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))).ne'
    have hshell : (((Nat.card 𝓀[K] : ℝ) ^ (-k + 1)) ^ ((n : ℝ) + α))⁻¹ *
        (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * (-k)) =
        (Nat.card 𝓀[K] : ℝ) ^ ((k : ℝ) * α) * (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)) := by
      rw [← Real.rpow_intCast (Nat.card 𝓀[K] : ℝ) (-k + 1), ← Real.rpow_mul hq0.le,
        ← Real.rpow_neg hq0.le, ← Real.rpow_intCast (Nat.card 𝓀[K] : ℝ) ((n : ℤ) * (-k)),
        ← Real.rpow_add hq0, ← Real.rpow_add hq0]
      congr 1; push_cast; ring
    have hpow_cancel : (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)) * (Nat.card 𝓀[K] : ℝ) ^ α =
        (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℝ)) := by
      rw [← Real.rpow_add hq0]; congr 1; ring
    have hpow_lhs : ((Nat.card 𝓀[K] : ℝ) ^ k) ^ α = (Nat.card 𝓀[K] : ℝ) ^ ((k : ℝ) * α) := by
      rw [← Real.rpow_intCast (Nat.card 𝓀[K] : ℝ) k, ← Real.rpow_mul hq0.le]
    rw [hshell, hpow_lhs, vladimirovConst_def]
    calc (((Nat.card 𝓀[K] : ℝ) ^ α - 1) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)))) *
          ((1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) / ((Nat.card 𝓀[K] : ℝ) ^ α - 1) *
            (Nat.card 𝓀[K] : ℝ) ^ ((k : ℝ) * α) +
            (Nat.card 𝓀[K] : ℝ) ^ ((k : ℝ) * α) * (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)))
      _ = (Nat.card 𝓀[K] : ℝ) ^ ((k : ℝ) * α) *
            (((1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) +
              (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)) * ((Nat.card 𝓀[K] : ℝ) ^ α - 1)) /
              (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)))) := by
          field_simp [hqα_ne, hden_ne]
      _ = (Nat.card 𝓀[K] : ℝ) ^ ((k : ℝ) * α) *
            ((1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ))) /
              (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)))) := by
          congr 2
          rw [← Real.rpow_intCast (Nat.card 𝓀[K] : ℝ) (-(n : ℤ))]
          push_cast
          calc 1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℝ)) +
                (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)) * ((Nat.card 𝓀[K] : ℝ) ^ α - 1)
            _ = 1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℝ)) +
                  ((Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)) * (Nat.card 𝓀[K] : ℝ) ^ α -
                    (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ))) := by ring
            _ = 1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)) := by rw [hpow_cancel]; ring
      _ = (Nat.card 𝓀[K] : ℝ) ^ ((k : ℝ) * α) := by rw [div_self hden_ne, mul_one]

end TaiblesonKernel

/-! ### Fourier Multiplier Representation on Bruhat--Schwartz Space $\mathcal{D}(K^n)$ -/

section FourierMultiplier
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma exists_localClosedBall_const_of_mem_localSchwartz {n : ℕ}
    {u : (Fin n → K) → ℂ} (hu : u ∈ localSchwartz (Fin n → K)) :
    ∃ M : ℤ, ∀ x : Fin n → K, ∀ z ∈ localClosedBall K n M, u (x + z) = u x := by
  classical
  rcases mem_localSchwartz_iff.mp hu with ⟨hu_lc, hu_supp⟩
  have hconst_nhds (x : Fin n → K) :
      ∃ m : ℤ, ∀ z ∈ localClosedBall K n m, u (x + z) = u x := by
    have hev : {y : Fin n → K | u y = u x} ∈ 𝓝 (x + 0) := by
      rw [add_zero]; exact hu_lc.eventually_eq x
    have hcont : ContinuousAt (fun z : Fin n → K ↦ x + z) 0 :=
      (continuous_const.add continuous_id).continuousAt
    obtain ⟨r, hr⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero (hcont.preimage_mem_nhds hev)
    refine ⟨-r, fun z hz ↦ hr ?_⟩
    rwa [← neg_neg r, ← localClosedBall_eq_localLatticeBox]
  choose m hm using hconst_nhds
  obtain ⟨t₀, -, ht₀_cover⟩ := hu_supp.isCompact.elim_nhds_subcover
    (fun x ↦ x +ᵥ localClosedBall K n (m x)) fun x _ ↦
    ((isOpen_localClosedBall n (m x)).vadd x).mem_nhds
      ⟨0, zero_mem_localClosedBall n (m x), by simp [vadd_eq_add]⟩
  let M : ℤ := (insert (0 : Fin n → K) t₀).inf' (Finset.insert_nonempty _ t₀) m
  refine ⟨M, fun x z hz ↦ ?_⟩
  by_cases hx_cov : ∃ w ∈ t₀, x ∈ w +ᵥ localClosedBall K n (m w)
  · rcases hx_cov with ⟨w, hw, v, hv, rfl⟩
    have hz_mw : z ∈ localClosedBall K n (m w) :=
      localClosedBall_monotone n (Finset.inf'_le m (Finset.mem_insert_of_mem hw)) hz
    change u ((w + v) + z) = u (w + v)
    rw [add_assoc, hm w (v + z) (add_mem_localClosedBall hv hz_mw), hm w v hv]
  · have hux0 : u x = 0 := by_contra fun hux ↦ by
      rcases mem_iUnion₂.mp (ht₀_cover (subset_tsupport u hux)) with ⟨w, hw, hxw⟩
      exact hx_cov ⟨w, hw, hxw⟩
    have huxz0 : u (x + z) = 0 := by_contra fun huxz ↦ by
      rcases mem_iUnion₂.mp (ht₀_cover (subset_tsupport u huxz)) with ⟨w, hw, v, hv, hwv⟩
      have hz_mw : z ∈ localClosedBall K n (m w) :=
        localClosedBall_monotone n (Finset.inf'_le m (Finset.mem_insert_of_mem hw)) hz
      refine hx_cov ⟨w, hw, v - z, sub_mem_localClosedBall hv hz_mw, ?_⟩
      dsimp only at hwv ⊢; rw [vadd_eq_add] at hwv ⊢
      calc w + (v - z) = (w + v) - z := by abel
        _ = (x + z) - z := by rw [hwv]
        _ = x := by abel
    rw [huxz0, hux0]

private lemma exists_coset_sum_localClosedBall_of_mem_localSchwartz {n : ℕ}
    {u : (Fin n → K) → ℂ} (hu : u ∈ localSchwartz (Fin n → K)) :
    ∃ (M : ℤ) (s : Finset (Fin n → K)),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint (a +ᵥ localClosedBall K n M) (b +ᵥ localClosedBall K n M)) ∧
      u = ∑ a ∈ s, u a • ((a +ᵥ localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)) := by
  classical
  obtain ⟨M, hu_inv⟩ := exists_localClosedBall_const_of_mem_localSchwartz hu
  have hsupp : IsCompact (tsupport u) := (mem_localSchwartz_iff.mp hu).2
  have heq_lat : localClosedBall K n M = (localLatticeBox K n (-M) : Set (Fin n → K)) :=
    localClosedBall_eq_localLatticeBox n M
  obtain ⟨s, -, hdisj_lat, hcov_lat⟩ := exists_coset_representatives_localLatticeBox hsupp (-M)
  have hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      Disjoint (a +ᵥ localClosedBall K n M) (b +ᵥ localClosedBall K n M) := by
    simpa only [heq_lat] using hdisj_lat
  refine ⟨M, s, hdisj, funext fun x ↦ ?_⟩
  by_cases hxs : ∃ a ∈ s, x ∈ a +ᵥ localClosedBall K n M
  · rcases hxs with ⟨a, ha, hxa⟩
    rw [Finset.sum_apply, Finset.sum_eq_single a]
    · rw [Pi.smul_apply, Set.indicator_of_mem hxa, smul_eq_mul, mul_one]
      rcases hxa with ⟨z, hz, rfl⟩; exact hu_inv a z hz
    · intro b hb hba
      rw [Pi.smul_apply,
        Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj a ha b hb hba.symm) hxa), smul_zero]
    · exact fun ha' ↦ (ha' ha).elim
  · push Not at hxs
    rw [Finset.sum_apply, Finset.sum_eq_zero fun a ha ↦ by
      rw [Pi.smul_apply, Set.indicator_of_notMem (hxs a ha), smul_zero]]
    exact by_contra fun hux ↦ by
      rcases hcov_lat x (subset_tsupport u hux) with ⟨a, ha, hxa⟩
      exact hxs a ha (heq_lat ▸ hxa)

private lemma mem_localSchwartz_coset_localClosedBall {n : ℕ} (a : Fin n → K) (M : ℤ) :
    ((a +ᵥ localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)) ∈ localSchwartz (Fin n → K) :=
  localSchwartz_indicator_isCompact_isOpen
    ((isCompact_localClosedBall n M).vadd a) ((isOpen_localClosedBall n M).vadd a) 1

section MultiplierProofs
variable [MeasurableSpace K] [BorelSpace K]

private lemma vladimirovOpComplex_indicator_localClosedBall_of_mem {n : ℕ} {α : ℝ} (hα : 0 < α)
    {M : ℤ} {x : Fin n → K} (hx : x ∈ localClosedBall K n M) :
    vladimirovOpComplex K n α ((localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)) x =
      (((1 - (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ))) /
        (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ))) *
        (Nat.card 𝓀[K] : ℝ) ^ (-(M : ℝ) * α) : ℝ) : ℂ) := by
  have hind (y : Fin n → K) :
      ((localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)) y =
        (((localClosedBall K n M).indicator fun _ ↦ (1 : ℝ)) y : ℂ) := by
    by_cases hy : y ∈ localClosedBall K n M
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; norm_num
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; norm_num
  rw [funext hind, vladimirovOpComplex_ofReal, vladimirovOp_indicator_localClosedBall_of_mem hα hx]

private lemma vladimirovOpComplex_indicator_localClosedBall_of_notMem {n : ℕ} {α : ℝ}
    (hα : 0 < α) {M : ℤ} {x : Fin n → K} (hx : x ∉ localClosedBall K n M) :
    vladimirovOpComplex K n α ((localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)) x =
      -((vladimirovConst K n α * (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * M) /
        (localSupNorm K n x) ^ ((n : ℝ) + α) : ℝ) : ℂ) := by
  have hind (y : Fin n → K) :
      ((localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)) y =
        (((localClosedBall K n M).indicator fun _ ↦ (1 : ℝ)) y : ℂ) := by
    by_cases hy : y ∈ localClosedBall K n M
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; norm_num
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; norm_num
  rw [funext hind, vladimirovOpComplex_ofReal,
    vladimirovOp_indicator_localClosedBall_of_notMem hα hx, Complex.ofReal_neg]

private lemma isLocallyConstant_vladimirovOpComplex_indicator_localClosedBall {n : ℕ} {α : ℝ}
    (hα : 0 < α) (M : ℤ) :
    IsLocallyConstant
      (vladimirovOpComplex K n α ((localClosedBall K n M).indicator fun _ ↦ (1 : ℂ))) := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro x
  by_cases hx : x ∈ localClosedBall K n M
  · filter_upwards [(isOpen_localClosedBall n M).mem_nhds hx] with z hz
    rw [vladimirovOpComplex_indicator_localClosedBall_of_mem hα hz,
      vladimirovOpComplex_indicator_localClosedBall_of_mem hα hx]
  · have hnhds : (localClosedBall K n M)ᶜ ∩ (x +ᵥ localClosedBall K n M) ∈ 𝓝 x :=
      Filter.inter_mem ((isClosed_localClosedBall n M).isOpen_compl.mem_nhds hx)
        (((isOpen_localClosedBall n M).vadd x).mem_nhds
          ⟨0, zero_mem_localClosedBall n M, by simp [vadd_eq_add]⟩)
    filter_upwards [hnhds] with z ⟨hz_out, w, hw, hzw⟩
    change x + w = z at hzw; subst hzw
    have hnorm : localSupNorm K n (x + w) = localSupNorm K n x :=
      localSupNorm_eq_left_of_lt ((mem_localClosedBall_iff.mp hw).trans_lt (not_le.mp hx))
    rw [vladimirovOpComplex_indicator_localClosedBall_of_notMem hα hz_out,
      vladimirovOpComplex_indicator_localClosedBall_of_notMem hα hx, hnorm]

private lemma integrable_vladimirovOpComplex_indicator_localClosedBall {n : ℕ} {α : ℝ}
    (hα : 0 < α) (M : ℤ) :
    Integrable
      (vladimirovOpComplex K n α ((localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)))
      (localVecAddHaar K n) := by
  set B := localClosedBall K n M
  have hlc := isLocallyConstant_vladimirovOpComplex_indicator_localClosedBall (K := K) (n := n) hα M
  rw [← integrableOn_univ, ← Set.union_compl_self B, integrableOn_union]
  refine ⟨hlc.continuous.continuousOn.integrableOn_compact (isCompact_localClosedBall n M), ?_⟩
  set C : ℝ := vladimirovConst K n α * (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * M)
  have hcongr : EqOn
      (vladimirovOpComplex K n α ((localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)))
      (fun x : Fin n → K ↦
        -((C * ((localSupNorm K n x) ^ ((n : ℝ) + α))⁻¹ : ℝ) : ℂ)) Bᶜ := fun x hx ↦ by
    dsimp only
    rw [vladimirovOpComplex_indicator_localClosedBall_of_notMem hα hx, div_eq_mul_inv]
  rw [integrableOn_congr_fun hcongr (measurableSet_localClosedBall n M).compl]
  have hintR : IntegrableOn (fun x : Fin n → K ↦ C * ((localSupNorm K n x) ^ ((n : ℝ) + α))⁻¹)
      Bᶜ (localVecAddHaar K n) :=
    (integrableOn_inv_rpow_localClosedBall_compl hα M).const_mul C
  exact (Complex.ofRealCLM.integrable_comp hintR).neg

private lemma memLp_vladimirovOpComplex_indicator_localClosedBall {n : ℕ} {α : ℝ}
    (hα : 0 < α) (M : ℤ) :
    MemLp
      (vladimirovOpComplex K n α ((localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)))
      2 (localVecAddHaar K n) := by
  set f := vladimirovOpComplex K n α ((localClosedBall K n M).indicator fun _ ↦ (1 : ℂ))
  set B := localClosedBall K n M
  have hlc := isLocallyConstant_vladimirovOpComplex_indicator_localClosedBall (K := K) (n := n) hα M
  rw [memLp_two_iff_integrable_sq_norm hlc.continuous.aestronglyMeasurable,
    ← integrableOn_univ, ← Set.union_compl_self B, integrableOn_union]
  refine ⟨(hlc.continuous.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_localClosedBall n M), ?_⟩
  set C : ℝ := vladimirovConst K n α * (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * M)
  have hα2 : 0 < (n : ℝ) + 2 * α := by positivity
  have hcongr : EqOn (fun x : Fin n → K ↦ ‖f x‖ ^ 2)
      (fun x : Fin n → K ↦ (C ^ 2) * ((localSupNorm K n x) ^ ((n : ℝ) + ((n : ℝ) + 2 * α)))⁻¹)
      Bᶜ := fun x hx ↦ by
    dsimp only [f]
    rw [vladimirovOpComplex_indicator_localClosedBall_of_notMem hα hx, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, div_eq_mul_inv]
    congr 2
    have hpos : 0 < localSupNorm K n x :=
      (zpow_pos (Nat.cast_pos.mpr Nat.card_pos) M).trans (not_le.mp hx)
    rw [← Real.rpow_natCast ((localSupNorm K n x) ^ ((n : ℝ) + α)) 2,
      ← Real.rpow_mul hpos.le]
    congr 1; push_cast; ring
  rw [integrableOn_congr_fun hcongr (measurableSet_localClosedBall n M).compl]
  exact (integrableOn_inv_rpow_localClosedBall_compl hα2 M).const_mul (C ^ 2)

omit [MeasurableSpace K] [BorelSpace K] in
private lemma coset_indicator_eq_translate {n : ℕ} (a : Fin n → K) (M : ℤ) (y : Fin n → K) :
    ((a +ᵥ localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)) y =
      ((localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)) (y + (-a)) := by
  have hmem : y ∈ a +ᵥ localClosedBall K n M ↔ y + (-a) ∈ localClosedBall K n M := by
    simp only [mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ by simp [hz],
      fun hz ↦ ⟨y + (-a), hz, by abel⟩⟩
  by_cases hy : y ∈ a +ᵥ localClosedBall K n M
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.mp hy)]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.mpr hy)]

private lemma integrable_finset_sum' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {g : ι → α → ℂ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (∑ i ∈ s, g i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma memLp_finset_sum' {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {ι : Type*} (s : Finset ι) {g : ι → α → ℂ} (hg : ∀ i ∈ s, MemLp (g i) p μ) :
    MemLp (∑ i ∈ s, g i) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma vladimirovOpComplex_sum_of_mem_localSchwartz {n : ℕ} {α : ℝ} (hα : 0 < α)
    {ι : Type*} (s : Finset ι) {g : ι → (Fin n → K) → ℂ}
    (hg : ∀ i ∈ s, g i ∈ localSchwartz (Fin n → K)) :
    vladimirovOpComplex K n α (∑ i ∈ s, g i) =
      ∑ i ∈ s, vladimirovOpComplex K n α (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x; rw [Finset.sum_empty, Finset.sum_empty]; exact vladimirovOpComplex_const α 0 x
  | @insert a s ha ih =>
    have hgs : ∀ i ∈ s, g i ∈ localSchwartz (Fin n → K) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    ext x
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply,
      vladimirovOpComplex_add
        (integrable_vladimirovIntegrandComplex_of_mem_localSchwartz hα
          (hg a (Finset.mem_insert_self a s)) x)
        (integrable_vladimirovIntegrandComplex_of_mem_localSchwartz hα (sum_mem hgs) x),
      ih hgs]

private lemma vladimirovOpComplex_smul_coset_indicator {n : ℕ} {α : ℝ}
    (c : ℂ) (a : Fin n → K) (M : ℤ) :
    vladimirovOpComplex K n α (c • ((a +ᵥ localClosedBall K n M).indicator fun _ ↦ (1 : ℂ))) =
      fun x ↦ c * vladimirovOpComplex K n α
        ((localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)) (x + (-a)) := by
  ext x
  rw [vladimirovOpComplex_smul]
  have hcongr : ((a +ᵥ localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)) =
      fun y ↦ ((localClosedBall K n M).indicator fun _ ↦ (1 : ℂ)) (y + (-a)) :=
    funext fun y ↦ coset_indicator_eq_translate a M y
  rw [hcongr, vladimirovOpComplex_translate]

/-- **Local constancy of $D^{\alpha, n} u$** on $K^n$ for every Bruhat--Schwartz function
$u \in \mathcal{D}(K^n)$ and $\alpha > 0$. -/
theorem isLocallyConstant_vladimirovOpComplex_of_mem_localSchwartz {n : ℕ} {α : ℝ} (hα : 0 < α)
    {u : (Fin n → K) → ℂ} (hu : u ∈ localSchwartz (Fin n → K)) :
    IsLocallyConstant (vladimirovOpComplex K n α u) := by
  obtain ⟨M, s, hdisj, hu_eq⟩ := exists_coset_sum_localClosedBall_of_mem_localSchwartz hu
  rw [hu_eq, vladimirovOpComplex_sum_of_mem_localSchwartz hα s fun a _ ↦
    (localSchwartz (Fin n → K)).smul_mem (u a) (mem_localSchwartz_coset_localClosedBall a M)]
  clear hdisj hu_eq
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsLocallyConstant.const (0 : ℂ)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine IsLocallyConstant.add ?_ ih
    rw [vladimirovOpComplex_smul_coset_indicator]
    have hlc_ind :=
      isLocallyConstant_vladimirovOpComplex_indicator_localClosedBall (K := K) (n := n) hα M
    exact ((IsLocallyConstant.const (u a)).mul hlc_ind).comp_continuous
      (continuous_id.add continuous_const)

/-- **Integrability of $D^{\alpha, n} u$** in $L^1(K^n, \mu_{K^n})$ for every Bruhat--Schwartz
function $u \in \mathcal{D}(K^n)$ and $\alpha > 0$. -/
theorem integrable_vladimirovOpComplex_of_mem_localSchwartz {n : ℕ} {α : ℝ} (hα : 0 < α)
    {u : (Fin n → K) → ℂ} (hu : u ∈ localSchwartz (Fin n → K)) :
    Integrable (vladimirovOpComplex K n α u) (localVecAddHaar K n) := by
  obtain ⟨M, s, _, hu_eq⟩ := exists_coset_sum_localClosedBall_of_mem_localSchwartz hu
  rw [hu_eq, vladimirovOpComplex_sum_of_mem_localSchwartz hα s fun a _ ↦
    (localSchwartz (Fin n → K)).smul_mem (u a) (mem_localSchwartz_coset_localClosedBall a M)]
  refine integrable_finset_sum' s fun a _ ↦ ?_
  rw [vladimirovOpComplex_smul_coset_indicator]
  exact ((integrable_vladimirovOpComplex_indicator_localClosedBall (K := K) hα M).comp_add_right
    (-a)).const_mul (u a)

/-- **Square-integrability of $D^{\alpha, n} u$** in $L^2(K^n, \mu_{K^n})$ for every
Bruhat--Schwartz function $u \in \mathcal{D}(K^n)$ and $\alpha > 0$. -/
theorem memLp_vladimirovOpComplex_of_mem_localSchwartz {n : ℕ} {α : ℝ} (hα : 0 < α)
    {u : (Fin n → K) → ℂ} (hu : u ∈ localSchwartz (Fin n → K)) :
    MemLp (vladimirovOpComplex K n α u) 2 (localVecAddHaar K n) := by
  obtain ⟨M, s, _, hu_eq⟩ := exists_coset_sum_localClosedBall_of_mem_localSchwartz hu
  rw [hu_eq, vladimirovOpComplex_sum_of_mem_localSchwartz hα s fun a _ ↦
    (localSchwartz (Fin n → K)).smul_mem (u a) (mem_localSchwartz_coset_localClosedBall a M)]
  refine memLp_finset_sum' s fun a _ ↦ ?_
  rw [vladimirovOpComplex_smul_coset_indicator]
  have hemp := measurePreserving_add_right (localVecAddHaar K n) (-a)
  exact ((memLp_vladimirovOpComplex_indicator_localClosedBall (K := K) hα M).comp_measurePreserving
    hemp).const_mul (u a)

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_ball_const_and_char_trivial {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {n : ℕ} {u : (Fin n → K) → ℂ} (hu : u ∈ localSchwartz (Fin n → K)) (ξ : Fin n → K) :
    ∃ M : ℤ, (∀ x : Fin n → K, ∀ z ∈ localClosedBall K n M, u (x - z) = u x) ∧
      (∀ z ∈ localClosedBall K n M, χ (localDotProduct z ξ) = 1) := by
  obtain ⟨M₀, hu_inv⟩ := exists_localClosedBall_const_of_mem_localSchwartz hu
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine ⟨M₀, fun x z hz ↦ ?_, fun z _ ↦ by simp⟩
    rw [sub_eq_add_neg]; exact hu_inv x (-z) (neg_mem_localClosedBall hz)
  · obtain ⟨k, hk⟩ := exists_int_localSupNorm_eq_zpow hξ
    refine ⟨min M₀ (-k), fun x z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [sub_eq_add_neg]
      exact hu_inv x (-z)
        (neg_mem_localClosedBall (localClosedBall_monotone n (min_le_left _ _) hz))
    · have hz_neg : -z ∈ localClosedBall K n (-k) :=
        neg_mem_localClosedBall (localClosedBall_monotone n (min_le_right _ _) hz)
      have h1 := addChar_neg_localDotProduct_eq_one_of_mem_localClosedBall hχ hk.le hz_neg
      rwa [localDotProduct_neg_left, neg_neg] at h1

private lemma integrable_prod_fubini_symbol {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {n : ℕ} {α : ℝ} (hα : 0 < α) {u : (Fin n → K) → ℂ} (hu : u ∈ localSchwartz (Fin n → K))
    (M : ℤ) (ξ : Fin n → K) :
    Integrable
      (fun p : (Fin n → K) × (Fin n → K) ↦
        χ (localDotProduct p.1 ξ) *
          ((u p.1 - u (p.1 - p.2)) /
            (((localSupNorm K n p.2) ^ ((n : ℝ) + α) : ℝ) : ℂ)))
      ((localVecAddHaar K n).prod ((localVecAddHaar K n).restrict (localClosedBall K n M)ᶜ)) := by
  set μ := localVecAddHaar K n
  let H : (Fin n → K) × (Fin n → K) → ℂ := fun p ↦
    χ (localDotProduct p.1 ξ) *
      ((u p.1 - u (p.1 - p.2)) / (((localSupNorm K n p.2) ^ ((n : ℝ) + α) : ℝ) : ℂ))
  have hH_meas : Measurable H := by
    have h1 : Measurable (fun p : (Fin n → K) × (Fin n → K) ↦ χ (localDotProduct p.1 ξ)) :=
      (hχ.1.1.comp ((continuous_localDotProduct_left ξ).comp continuous_fst)).measurable
    have h2 : Measurable (fun p : (Fin n → K) × (Fin n → K) ↦ u p.1 - u (p.1 - p.2)) :=
      ((hu.1.continuous.comp continuous_fst).sub
        (hu.1.continuous.comp (continuous_fst.sub continuous_snd))).measurable
    have h3 : Measurable (fun p : (Fin n → K) × (Fin n → K) ↦
        (((localSupNorm K n p.2) ^ ((n : ℝ) + α) : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp
        (((continuous_localSupNorm n).comp continuous_snd).measurable.pow_const _)
    exact h1.mul (h2.div h3)
  have hu_int : Integrable u μ := localSchwartz_integrable μ hu
  have hx_int (z : Fin n → K) : Integrable (fun x : Fin n → K ↦ H (x, z)) μ := by
    have hsub_int : Integrable (fun x : Fin n → K ↦ u x - u (x - z)) μ :=
      hu_int.sub (hu_int.comp_sub_right z)
    refine (hsub_int.norm.mul_const (((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹)).mono'
      (hH_meas.comp (Measurable.prodMk measurable_id measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [H]
    rw [norm_mul, hχ.1.2.1, one_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (localSupNorm_nonneg z) _), div_eq_mul_inv]
  rw [integrable_prod_iff' hH_meas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hx_int, ?_⟩
  set I₁ : ℝ := ∫ x, ‖u x‖ ∂μ
  have hnorm_meas : AEStronglyMeasurable (fun z : Fin n → K ↦ ∫ x, ‖H (x, z)‖ ∂μ)
      (μ.restrict (localClosedBall K n M)ᶜ) :=
    hH_meas.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
  refine ((integrableOn_inv_rpow_localClosedBall_compl hα M).const_mul (2 * I₁)).mono'
    hnorm_meas (Filter.Eventually.of_forall fun z ↦ ?_)
  have hnorm_le (x : Fin n → K) :
      ‖H (x, z)‖ ≤ (‖u x‖ + ‖u (x - z)‖) * ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹ := by
    dsimp only [H]
    rw [norm_mul, hχ.1.2.1, one_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (localSupNorm_nonneg z) _), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _)
      (inv_nonneg.mpr (Real.rpow_nonneg (localSupNorm_nonneg z) _))
  have hint_dom : Integrable
      (fun x : Fin n → K ↦
        (‖u x‖ + ‖u (x - z)‖) * ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹) μ :=
    (hu_int.norm.add (hu_int.comp_sub_right z).norm).mul_const _
  have hsub_eq : ∫ x, ‖u (x - z)‖ ∂μ = I₁ := integral_sub_right_eq_self (fun x ↦ ‖u x‖) z
  have hbound : ∫ x, ‖H (x, z)‖ ∂μ ≤ (2 * I₁) * ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹ := by
    calc ∫ x, ‖H (x, z)‖ ∂μ
      _ ≤ ∫ x, (‖u x‖ + ‖u (x - z)‖) * ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹ ∂μ :=
          integral_mono (hx_int z).norm hint_dom hnorm_le
      _ = (∫ x, (‖u x‖ + ‖u (x - z)‖) ∂μ) * ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹ :=
          integral_mul_const _ _
      _ = (I₁ + I₁) * ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹ := by
          rw [integral_add hu_int.norm (hu_int.comp_sub_right z).norm, hsub_eq]
      _ = (2 * I₁) * ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹ := by ring
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact hbound

/-- **Fourier multiplier theorem for $D^{\alpha, n}$ on $\mathcal{D}(K^n)$:** for any rank-zero
additive character $\chi$, $\alpha > 0$, $u \in \mathcal{D}(K^n)$, and $\xi \in K^n$,
$$\mathcal{F}(D^{\alpha, n} u)(\xi) = \lVert \xi \rVert_{K^n}^\alpha\, (\mathcal{F} u)(\xi).$$ -/
theorem vtFourierTransform_vladimirovOpComplex {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {n : ℕ} {α : ℝ} (hα : 0 < α) {u : (Fin n → K) → ℂ} (hu : u ∈ localSchwartz (Fin n → K))
    (ξ : Fin n → K) :
    vtFourierTransform K χ n (vladimirovOpComplex K n α u) ξ =
      (((localSupNorm K n ξ) ^ α : ℝ) : ℂ) * vtFourierTransform K χ n u ξ := by
  obtain ⟨M, hu_inv, hχ_triv⟩ := exists_ball_const_and_char_trivial hχ hu ξ
  have hinner_rewrite (x : Fin n → K) :
      vladimirovOpComplex K n α u x =
        (vladimirovConst K n α : ℂ) *
          ∫ z in (localClosedBall K n M)ᶜ,
            (u x - u (x - z)) / (((localSupNorm K n z) ^ ((n : ℝ) + α) : ℝ) : ℂ)
            ∂(localVecAddHaar K n) := by
    rw [vladimirovOpComplex_def]; congr 1
    let e : (Fin n → K) ≃ᵐ (Fin n → K) := (Homeomorph.subLeft x).toMeasurableEquiv
    have he_mp : MeasurePreserving e (localVecAddHaar K n) (localVecAddHaar K n) :=
      measurePreserving_sub_left_localVecAddHaar x
    let g : (Fin n → K) → ℂ := fun z ↦
      (u x - u (x - z)) / (((localSupNorm K n z) ^ ((n : ℝ) + α) : ℝ) : ℂ)
    have hsub_var :
        ∫ y, (u x - u y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ)
            ∂(localVecAddHaar K n) =
          ∫ z, g z ∂(localVecAddHaar K n) := by
      have heq : (fun y : Fin n → K ↦
          (u x - u y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ)) =
          fun y ↦ g (e y) := by
        ext y; dsimp only [g, e]; rw [Homeomorph.toMeasurableEquiv_coe, Homeomorph.subLeft_apply,
          sub_sub_cancel]
      rw [heq]; exact he_mp.integral_comp' g
    have hg_int : Integrable g (localVecAddHaar K n) := by
      have heq : g = fun z ↦ ((fun y ↦
          (u x - u y) / (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ))) (e z) := by
        ext z; dsimp only [g, e]; rw [Homeomorph.toMeasurableEquiv_coe, Homeomorph.subLeft_apply,
          sub_sub_cancel]
      rw [heq]
      exact (he_mp.integrable_comp_emb e.measurableEmbedding).mpr
        (integrable_vladimirovIntegrandComplex_of_mem_localSchwartz hα hu x)
    rw [hsub_var, ← setIntegral_univ, ← Set.union_compl_self (localClosedBall K n M),
      setIntegral_union disjoint_compl_right (measurableSet_localClosedBall n M).compl
        hg_int.integrableOn hg_int.integrableOn]
    have hball0 : EqOn g (fun _ ↦ 0) (localClosedBall K n M) :=
      fun z hz ↦ by dsimp only [g]; rw [hu_inv x z hz, sub_self, zero_div]
    rw [setIntegral_congr_fun (measurableSet_localClosedBall n M) hball0]
    simp only [integral_zero, zero_add]
    dsimp only [g]
  rw [vtFourierTransform_def]
  simp_rw [hinner_rewrite]
  have hpull (x : Fin n → K) :
      χ (localDotProduct x ξ) * ((vladimirovConst K n α : ℂ) *
        ∫ z in (localClosedBall K n M)ᶜ,
          (u x - u (x - z)) / (((localSupNorm K n z) ^ ((n : ℝ) + α) : ℝ) : ℂ)
          ∂(localVecAddHaar K n)) =
      (vladimirovConst K n α : ℂ) *
        ∫ z in (localClosedBall K n M)ᶜ, χ (localDotProduct x ξ) *
          ((u x - u (x - z)) / (((localSupNorm K n z) ^ ((n : ℝ) + α) : ℝ) : ℂ))
          ∂(localVecAddHaar K n) := by
    simp_rw [← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_localClosedBall n M).compl fun _ _ ↦ by ring
  simp_rw [hpull]
  rw [integral_const_mul,
    integral_integral_swap (integrable_prod_fubini_symbol hχ hα hu M ξ)]
  have hu_int : Integrable u (localVecAddHaar K n) :=
    localSchwartz_integrable (localVecAddHaar K n) hu
  have hinner_z (z : Fin n → K) :
      (∫ x, χ (localDotProduct x ξ) *
        ((u x - u (x - z)) / (((localSupNorm K n z) ^ ((n : ℝ) + α) : ℝ) : ℂ))
        ∂(localVecAddHaar K n)) =
      vtFourierTransform K χ n u ξ *
        ((1 - χ (localDotProduct z ξ)) / (((localSupNorm K n z) ^ ((n : ℝ) + α) : ℝ) : ℂ)) := by
    set d : ℂ := (((localSupNorm K n z) ^ ((n : ℝ) + α) : ℝ) : ℂ)
    have hsplit (x : Fin n → K) :
        χ (localDotProduct x ξ) * ((u x - u (x - z)) / d) =
          d⁻¹ * (χ (localDotProduct x ξ) * u x - χ (localDotProduct x ξ) * u (x - z)) := by
      ring
    simp_rw [hsplit]
    rw [integral_const_mul]
    have h1 : Integrable (fun x : Fin n → K ↦ χ (localDotProduct x ξ) * u x)
        (localVecAddHaar K n) :=
      integrable_addChar_dotProduct_mul hχ.isSmoothUnitaryAddChar hu_int ξ
    have h2 : Integrable (fun x : Fin n → K ↦ χ (localDotProduct x ξ) * u (x - z))
        (localVecAddHaar K n) :=
      integrable_addChar_dotProduct_mul hχ.isSmoothUnitaryAddChar (hu_int.comp_sub_right z) ξ
    rw [integral_sub h1 h2]
    have hshift : ∫ x, χ (localDotProduct x ξ) * u (x - z) ∂(localVecAddHaar K n) =
        χ (localDotProduct z ξ) * vtFourierTransform K χ n u ξ := by
      rw [← integral_add_right_eq_self (fun x ↦ χ (localDotProduct x ξ) * u (x - z)) z]
      have harg (w : Fin n → K) :
          χ (localDotProduct (w + z) ξ) * u ((w + z) - z) =
            χ (localDotProduct z ξ) * (χ (localDotProduct w ξ) * u w) := by
        rw [add_sub_cancel_right, localDotProduct_add_left, AddChar.map_add_eq_mul]; ring
      simp_rw [harg, integral_const_mul, vtFourierTransform_def]
    rw [hshift, ← vtFourierTransform_def]; ring
  simp_rw [hinner_z]
  rw [integral_const_mul]
  let eneg : (Fin n → K) ≃ᵐ (Fin n → K) := (Homeomorph.neg _).toMeasurableEquiv
  have heneg_mp : MeasurePreserving eneg (localVecAddHaar K n) (localVecAddHaar K n) :=
    measurePreserving_neg (localVecAddHaar K n)
  let Kpos : (Fin n → K) → ℂ := fun z ↦
    (1 - χ (localDotProduct z ξ)) / (((localSupNorm K n z) ^ ((n : ℝ) + α) : ℝ) : ℂ)
  have hKpos_int : Integrable Kpos (localVecAddHaar K n) := by
    have heq : Kpos = fun z ↦ ((fun y ↦
        (1 - χ (-localDotProduct y ξ)) /
          (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ))) (eneg z) := by
      ext z; change _ = (1 - χ (-localDotProduct (-z) ξ)) /
        (((localSupNorm K n (-z)) ^ ((n : ℝ) + α) : ℝ) : ℂ)
      rw [localDotProduct_neg_left, neg_neg, localSupNorm_neg]
    rw [heq]
    exact (heneg_mp.integrable_comp_emb eneg.measurableEmbedding).mpr
      (integrable_taiblesonKernel hχ hα n ξ)
  have hextend : ∫ z in (localClosedBall K n M)ᶜ, Kpos z ∂(localVecAddHaar K n) =
      ∫ z, Kpos z ∂(localVecAddHaar K n) := by
    conv_rhs => rw [← setIntegral_univ, ← Set.union_compl_self (localClosedBall K n M)]
    rw [setIntegral_union disjoint_compl_right (measurableSet_localClosedBall n M).compl
      hKpos_int.integrableOn hKpos_int.integrableOn]
    have hball0 : EqOn Kpos (fun _ ↦ 0) (localClosedBall K n M) := fun z hz ↦ by
      dsimp only [Kpos]; rw [hχ_triv z hz, sub_self, zero_div]
    rw [setIntegral_congr_fun (measurableSet_localClosedBall n M) hball0]
    simp only [integral_zero, zero_add]
  have hneg_var : ∫ z, Kpos z ∂(localVecAddHaar K n) =
      ∫ y, (1 - χ (-localDotProduct y ξ)) / (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ)
        ∂(localVecAddHaar K n) := by
    have heq : Kpos = fun z ↦ ((fun y ↦
        (1 - χ (-localDotProduct y ξ)) /
          (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ))) (eneg z) := by
      ext z; change _ = (1 - χ (-localDotProduct (-z) ξ)) /
        (((localSupNorm K n (-z)) ^ ((n : ℝ) + α) : ℝ) : ℂ)
      rw [localDotProduct_neg_left, neg_neg, localSupNorm_neg]
    rw [heq]; exact heneg_mp.integral_comp' _
  rw [hextend, hneg_var]
  calc (vladimirovConst K n α : ℂ) * (vtFourierTransform K χ n u ξ *
        ∫ y, (1 - χ (-localDotProduct y ξ)) /
          (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ) ∂(localVecAddHaar K n))
    _ = vtFourierTransform K χ n u ξ * ((vladimirovConst K n α : ℂ) *
          ∫ y, (1 - χ (-localDotProduct y ξ)) /
            (((localSupNorm K n y) ^ ((n : ℝ) + α) : ℝ) : ℂ) ∂(localVecAddHaar K n)) := by ring
    _ = (((localSupNorm K n ξ) ^ α : ℝ) : ℂ) * vtFourierTransform K χ n u ξ := by
          rw [setIntegral_taiblesonKernel hχ hα n ξ, mul_comm]

private lemma exists_localClosedBall_support_vtFourierTransform {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {n : ℕ} {u : (Fin n → K) → ℂ}
    (hu : u ∈ localSchwartz (Fin n → K)) :
    ∃ R : ℤ, ∀ ξ : Fin n → K, ξ ∉ localClosedBall K n R → vtFourierTransform K χ n u ξ = 0 := by
  obtain ⟨M, s, hdisj, hu_eq⟩ := exists_coset_sum_localClosedBall_of_mem_localSchwartz hu
  refine ⟨-M, fun ξ hξ ↦ ?_⟩
  rw [hu_eq, vtFourierTransform_def]
  clear hdisj hu_eq
  have hsum (x : Fin n → K) :
      χ (localDotProduct x ξ) *
        (∑ a ∈ s, u a • ((a +ᵥ localClosedBall K n M).indicator fun _ ↦ (1 : ℂ))) x =
      ∑ a ∈ s, (u a * χ (localDotProduct a ξ)) *
        (localClosedBall K n M).indicator (fun z ↦ χ (localDotProduct z ξ)) (x + (-a)) := by
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, coset_indicator_eq_translate a M]
    by_cases hxa : x + (-a) ∈ localClosedBall K n M
    · rw [Set.indicator_of_mem hxa, Set.indicator_of_mem hxa, mul_one]
      have hx_split : x = a + (x + (-a)) := by abel
      conv_lhs => rw [hx_split, localDotProduct_add_left, AddChar.map_add_eq_mul]
      ring
    · simp [hxa]
  simp_rw [hsum]
  clear hsum
  have hterm_int (a : Fin n → K) :
      Integrable (fun x : Fin n → K ↦
        (u a * χ (localDotProduct a ξ)) *
          (localClosedBall K n M).indicator (fun z ↦ χ (localDotProduct z ξ)) (x + (-a)))
        (localVecAddHaar K n) := by
    refine Integrable.const_mul ?_ _
    change Integrable
      (((localClosedBall K n M).indicator fun z ↦ χ (localDotProduct z ξ)) ∘ fun x ↦ x + (-a))
      (localVecAddHaar K n)
    refine (measurePreserving_add_right (localVecAddHaar K n) (-a)).integrable_comp_emb
      (Homeomorph.addRight (-a)).measurableEmbedding |>.mpr ?_
    exact ((hχ.1.1.comp (continuous_localDotProduct_left ξ)).continuousOn.integrableOn_compact
      (isCompact_localClosedBall n M)).integrable_indicator (measurableSet_localClosedBall n M)
  have hterm_zero (a : Fin n → K) :
      ∫ x, (u a * χ (localDotProduct a ξ)) *
        (localClosedBall K n M).indicator (fun z ↦ χ (localDotProduct z ξ)) (x + (-a))
        ∂(localVecAddHaar K n) = 0 := by
    rw [integral_const_mul,
      integral_add_right_eq_self
        ((localClosedBall K n M).indicator fun z ↦ χ (localDotProduct z ξ)) (-a),
      integral_indicator (measurableSet_localClosedBall n M),
      setIntegral_localClosedBall_addChar_of_gt hχ (not_le.mp hξ), mul_zero]
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hint_s : Integrable (fun x : Fin n → K ↦ ∑ b ∈ s,
        (u b * χ (localDotProduct b ξ)) *
          (localClosedBall K n M).indicator (fun z ↦ χ (localDotProduct z ξ)) (x + (-b)))
        (localVecAddHaar K n) := by
      have heq : (fun x : Fin n → K ↦ ∑ b ∈ s,
          (u b * χ (localDotProduct b ξ)) *
            (localClosedBall K n M).indicator (fun z ↦ χ (localDotProduct z ξ)) (x + (-b))) =
          ∑ b ∈ s, fun x : Fin n → K ↦ (u b * χ (localDotProduct b ξ)) *
            (localClosedBall K n M).indicator (fun z ↦ χ (localDotProduct z ξ)) (x + (-b)) := by
        ext x; rw [Finset.sum_apply]
      rw [heq]
      exact integrable_finset_sum' s fun b _ ↦ hterm_int b
    rw [integral_add (hterm_int a) hint_s, hterm_zero a, ih, add_zero]

private lemma continuous_vtFourierTransform_of_integrable {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {n : ℕ} {f : (Fin n → K) → ℂ}
    (hf : Integrable f (localVecAddHaar K n)) :
    Continuous (vtFourierTransform K χ n f) := by
  have hmeas : ∀ ξ : Fin n → K, AEStronglyMeasurable (fun x ↦ χ (localDotProduct x ξ) * f x)
      (localVecAddHaar K n) := fun ξ ↦
    (hχ.1.1.comp (continuous_localDotProduct_left ξ)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have hbound : ∀ ξ : Fin n → K, ∀ᵐ x ∂(localVecAddHaar K n),
      ‖χ (localDotProduct x ξ) * f x‖ ≤ ‖f x‖ := fun ξ ↦
    Filter.Eventually.of_forall fun x ↦ by rw [norm_mul, hχ.1.2.1, one_mul]
  have hcont : ∀ x : Fin n → K, Continuous (fun ξ : Fin n → K ↦ χ (localDotProduct x ξ) * f x) :=
    fun x ↦ (hχ.1.1.comp (continuous_localDotProduct_right x)).mul continuous_const
  exact continuous_of_dominated hmeas hbound hf.norm (Filter.Eventually.of_forall hcont)

/-- **Inverse Fourier multiplier representation of $D^{\alpha, n}$ on $\mathcal{D}(K^n)$:** for any
rank-zero additive character $\chi$, $\alpha > 0$, $u \in \mathcal{D}(K^n)$, and $x \in K^n$,
$$(D^{\alpha, n} u)(x)
  = \mathcal{F}^{-1}\bigl(\lVert \cdot \rVert_{K^n}^\alpha\, \mathcal{F} u\bigr)(x).$$ -/
theorem vladimirovOpComplex_eq_vtInvFourierTransform_rpow_mul {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {n : ℕ} {α : ℝ} (hα : 0 < α) {u : (Fin n → K) → ℂ}
    (hu : u ∈ localSchwartz (Fin n → K)) (x : Fin n → K) :
    vladimirovOpComplex K n α u x =
      vtInvFourierTransform K χ n
        (fun ξ ↦ (((localSupNorm K n ξ) ^ α : ℝ) : ℂ) * vtFourierTransform K χ n u ξ) x := by
  have hqC : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  set f := vladimirovOpComplex K n α u
  have hf_lc : IsLocallyConstant f :=
    isLocallyConstant_vladimirovOpComplex_of_mem_localSchwartz hα hu
  have hf_int : Integrable f (localVecAddHaar K n) :=
    integrable_vladimirovOpComplex_of_mem_localSchwartz hα hu
  obtain ⟨R₁, hR₁⟩ := exists_localClosedBall_support_vtFourierTransform hχ hu
  have hnhds : (fun z : Fin n → K ↦ x + z) ⁻¹' {y | f y = f x} ∈ 𝓝 (0 : Fin n → K) := by
    refine ((continuous_const.add continuous_id).continuousAt (x := 0)).preimage_mem_nhds ?_
    simp only [Pi.add_apply, id_eq, add_zero]; exact hf_lc.eventually_eq x
  obtain ⟨r₂, hr₂⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero hnhds
  set R : ℤ := max R₁ r₂
  have hsupp_f : ∀ ξ : Fin n → K, ξ ∉ localClosedBall K n R →
      vtFourierTransform K χ n f ξ = 0 := fun ξ hξ ↦ by
    have hξ₁ : ξ ∉ localClosedBall K n R₁ :=
      fun h ↦ hξ (localClosedBall_monotone n (le_max_left R₁ r₂) h)
    rw [vtFourierTransform_vladimirovOpComplex hχ hα hu ξ, hR₁ ξ hξ₁, mul_zero]
  have hf_const_ball : ∀ y ∈ x +ᵥ localClosedBall K n (-R), f y = f x := by
    rintro y ⟨z, hz, rfl⟩
    have hz_r₂ : z ∈ localClosedBall K n (-r₂) :=
      localClosedBall_monotone n (neg_le_neg (le_max_right R₁ r₂)) hz
    have hz_lat : z ∈ localLatticeBox K n r₂ := by
      rwa [← SetLike.mem_coe, ← neg_neg r₂, ← localClosedBall_eq_localLatticeBox]
    exact hr₂ hz_lat
  have hinv_eq :
      vtInvFourierTransform K χ n
        (fun ξ ↦ (((localSupNorm K n ξ) ^ α : ℝ) : ℂ) * vtFourierTransform K χ n u ξ) x =
      ∫ ξ in localClosedBall K n R,
        χ (-localDotProduct x ξ) * vtFourierTransform K χ n f ξ ∂(localVecAddHaar K n) := by
    rw [vtInvFourierTransform_def]
    simp_rw [← vtFourierTransform_vladimirovOpComplex hχ hα hu]
    have hcont : Continuous (fun ξ : Fin n → K ↦
        χ (-localDotProduct x ξ) * vtFourierTransform K χ n f ξ) :=
      (hχ.1.1.comp (continuous_localDotProduct_right x).neg).mul
        (continuous_vtFourierTransform_of_integrable hχ hf_int)
    have hcompl0 : EqOn (fun ξ : Fin n → K ↦
        χ (-localDotProduct x ξ) * vtFourierTransform K χ n f ξ) (fun _ ↦ 0)
        (localClosedBall K n R)ᶜ :=
      fun ξ hξ ↦ by dsimp only; rw [hsupp_f ξ hξ, mul_zero]
    conv_lhs => rw [← setIntegral_univ, ← Set.union_compl_self (localClosedBall K n R)]
    rw [setIntegral_union disjoint_compl_right (measurableSet_localClosedBall n R).compl
        (hcont.continuousOn.integrableOn_compact (isCompact_localClosedBall n R))
        (integrableOn_zero.congr_fun hcompl0.symm (measurableSet_localClosedBall n R).compl),
      setIntegral_congr_fun (measurableSet_localClosedBall n R).compl hcompl0]
    simp only [integral_zero, add_zero]
  rw [hinv_eq]
  let G : (Fin n → K) × (Fin n → K) → ℂ := fun p ↦
    χ (-localDotProduct x p.1) * (χ (localDotProduct p.2 p.1) * f p.2)
  have hG_meas : Measurable G := by
    have h1 : Measurable (fun p : (Fin n → K) × (Fin n → K) ↦ χ (-localDotProduct x p.1)) :=
      (hχ.1.1.comp ((continuous_localDotProduct_right x).neg.comp continuous_fst)).measurable
    have h2 : Measurable (fun p : (Fin n → K) × (Fin n → K) ↦
        χ (localDotProduct p.2 p.1)) := by
      have hdot : Continuous (fun p : (Fin n → K) × (Fin n → K) ↦ localDotProduct p.2 p.1) := by
        simp_rw [localDotProduct_def]; fun_prop
      exact (hχ.1.1.comp hdot).measurable
    exact h1.mul (h2.mul (hf_lc.continuous.comp continuous_snd).measurable)
  have hG_int :
      Integrable G (((localVecAddHaar K n).restrict (localClosedBall K n R)).prod
        (localVecAddHaar K n)) := by
    rw [integrable_prod_iff hG_meas.aestronglyMeasurable]
    have hξ_int (ξ : Fin n → K) : Integrable (fun y : Fin n → K ↦ G (ξ, y))
        (localVecAddHaar K n) :=
      (integrable_addChar_dotProduct_mul hχ.isSmoothUnitaryAddChar hf_int ξ).const_mul
        (χ (-localDotProduct x ξ))
    refine ⟨Filter.Eventually.of_forall hξ_int, ?_⟩
    have hconst_int : IntegrableOn (fun _ : Fin n → K ↦ ∫ y, ‖f y‖ ∂(localVecAddHaar K n))
        (localClosedBall K n R) (localVecAddHaar K n) :=
      integrableOn_const (hs := (isCompact_localClosedBall n R).measure_lt_top.ne)
    have hswap_meas :
        StronglyMeasurable (Function.uncurry fun y ξ : Fin n → K ↦ ‖G (ξ, y)‖) :=
      (hG_meas.norm.comp measurable_swap).stronglyMeasurable
    refine hconst_int.mono' hswap_meas.integral_prod_left.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hnorm_eq (y : Fin n → K) : ‖G (ξ, y)‖ = ‖f y‖ := by
      dsimp only [G]; rw [norm_mul, norm_mul, hχ.1.2.1, hχ.1.2.1, one_mul, one_mul]
    simp_rw [hnorm_eq]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hswap : ∫ ξ in localClosedBall K n R,
        χ (-localDotProduct x ξ) * vtFourierTransform K χ n f ξ ∂(localVecAddHaar K n) =
      ∫ y, f y *
        (∫ ξ in localClosedBall K n R, χ (localDotProduct (y - x) ξ) ∂(localVecAddHaar K n))
        ∂(localVecAddHaar K n) := by
    have hinner1 (ξ : Fin n → K) :
        χ (-localDotProduct x ξ) * vtFourierTransform K χ n f ξ =
          ∫ y, G (ξ, y) ∂(localVecAddHaar K n) := by
      rw [vtFourierTransform_def, ← integral_const_mul]
    simp_rw [hinner1]
    rw [integral_integral_swap hG_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hinner2 (ξ : Fin n → K) :
        G (ξ, y) = f y * χ (localDotProduct (y - x) ξ) := by
      dsimp only [G]
      rw [localDotProduct_sub_left, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [hinner2, integral_const_mul]
  rw [hswap]
  set qnR : ℂ := ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * R) : ℂ)
  have heval_y (y : Fin n → K) :
      f y * (∫ ξ in localClosedBall K n R, χ (localDotProduct (y - x) ξ) ∂(localVecAddHaar K n)) =
        (x +ᵥ localClosedBall K n (-R)).indicator (fun _ ↦ qnR * f x) y := by
    simp_rw [localDotProduct_comm (y - x)]
    rw [setIntegral_localClosedBall_addChar hχ R (y - x)]
    have hmem_iff : y - x ∈ localClosedBall K n (-R) ↔ y ∈ x +ᵥ localClosedBall K n (-R) := by
      simp only [mem_localClosedBall_iff, mem_vadd_set, vadd_eq_add]
      exact ⟨fun h ↦ ⟨y - x, h, by abel⟩, fun ⟨z, hz, hzy⟩ ↦ hzy ▸ by simpa using hz⟩
    by_cases hy : y ∈ x +ᵥ localClosedBall K n (-R)
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (mem_localClosedBall_iff.mp (hmem_iff.mpr hy))).elim,
        Set.indicator_of_mem hy, hf_const_ball y hy]; ring
    · rw [ite_eq_right_iff.mpr fun hle ↦ (hy (hmem_iff.mp (mem_localClosedBall_iff.mpr hle))).elim,
        Set.indicator_of_notMem hy, mul_zero]
  simp_rw [heval_y]
  have hmeas_ball : MeasurableSet (x +ᵥ localClosedBall K n (-R)) :=
    ((isOpen_localClosedBall n (-R)).vadd x).measurableSet
  have hvol_ball : (localVecAddHaar K n).real (x +ᵥ localClosedBall K n (-R)) =
      (Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * (-R)) := by
    have hpre : (fun z : Fin n → K ↦ z + (-x)) ⁻¹' localClosedBall K n (-R) =
        x +ᵥ localClosedBall K n (-R) := by
      ext z; simp only [mem_preimage, mem_vadd_set, vadd_eq_add]
      exact ⟨fun hz ↦ ⟨z + (-x), hz, by abel⟩, fun ⟨w, hw, hwz⟩ ↦ hwz ▸ by simpa using hw⟩
    rw [Measure.real, ← hpre,
      (measurePreserving_add_right (localVecAddHaar K n) (-x)).measure_preimage
        (measurableSet_localClosedBall n (-R)).nullMeasurableSet,
      ← Measure.real, measureReal_localVecAddHaar_localClosedBall]
  rw [integral_indicator_const _ hmeas_ball, hvol_ball, Complex.real_smul]
  dsimp only [qnR]
  push_cast
  rw [← mul_assoc, ← zpow_add₀ hqC, show (n : ℤ) * (-R) + (n : ℤ) * R = 0 by ring, zpow_zero,
    one_mul]

end MultiplierProofs
end FourierMultiplier

/-! ### Ball-Character Eigenfunction Identity -/

section BallCharacterEigenfunction
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K] in
private lemma mem_localSchwartz_indicator_localClosedBall_mul_addChar {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) (n : ℕ) (N : ℤ) (η : Fin n → K) :
    ((localClosedBall K n N).indicator fun y ↦ χ (localDotProduct y η)) ∈
      localSchwartz (Fin n → K) := by
  rw [mem_localSchwartz_iff]
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact (isCompact_localClosedBall n N)
    fun y hy ↦ by_contra fun hyB ↦ hy (Set.indicator_of_notMem hyB _)⟩
  rw [IsLocallyConstant.iff_eventually_eq]; intro y₀
  by_cases hy₀ : y₀ ∈ localClosedBall K n N
  · rcases eq_or_ne η 0 with rfl | hη
    · filter_upwards [(isOpen_localClosedBall n N).mem_nhds hy₀] with y hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy₀]; simp
    · obtain ⟨k, hk⟩ := exists_int_localSupNorm_eq_zpow hη
      have hnhds : (localClosedBall K n N) ∩ (y₀ +ᵥ localClosedBall K n (-k)) ∈ 𝓝 y₀ :=
        Filter.inter_mem ((isOpen_localClosedBall n N).mem_nhds hy₀)
          (((isOpen_localClosedBall n (-k)).vadd y₀).mem_nhds
            ⟨0, zero_mem_localClosedBall n (-k), by simp [vadd_eq_add]⟩)
      filter_upwards [hnhds] with y ⟨hyB, z, hz, hyz⟩
      change y₀ + z = y at hyz; subst hyz
      rw [Set.indicator_of_mem hyB, Set.indicator_of_mem hy₀, localDotProduct_add_left,
        AddChar.map_add_eq_mul]
      have hz_neg : -z ∈ localClosedBall K n (-k) := neg_mem_localClosedBall hz
      have h1 := addChar_neg_localDotProduct_eq_one_of_mem_localClosedBall hχ hk.le hz_neg
      rw [localDotProduct_neg_left, neg_neg] at h1
      rw [h1, mul_one]
  · filter_upwards [(isClosed_localClosedBall n N).isOpen_compl.mem_nhds hy₀] with y hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy₀]

/-- **Ball-character eigenfunction identity for $D^{\alpha, n}$:** for any rank-zero additive
character $\chi$, $\alpha > 0$, $N \in \mathbb{Z}$, frequency $\eta \in K^n$ with
$\lVert \eta \rVert_{K^n} > q^{-N}$, and point $x \in B_N(K^n)$,
$$D^{\alpha, n}\bigl(\mathbf{1}_{B_N(K^n)} \chi(\cdot \cdot \eta)\bigr)(x)
  = \lVert \eta \rVert_{K^n}^\alpha\, \chi(x \cdot \eta).$$ -/
theorem vladimirovOpComplex_indicator_mul_addChar {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ)
    {η x : Fin n → K} (hη : (Nat.card 𝓀[K] : ℝ) ^ (-N) < localSupNorm K n η)
    (hx : x ∈ localClosedBall K n N) :
    vladimirovOpComplex K n α
        ((localClosedBall K n N).indicator fun y ↦ χ (localDotProduct y η)) x =
      (((localSupNorm K n η) ^ α : ℝ) : ℂ) * χ (localDotProduct x η) := by
  have hqC : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let u : (Fin n → K) → ℂ := (localClosedBall K n N).indicator fun y ↦ χ (localDotProduct y η)
  have hu : u ∈ localSchwartz (Fin n → K) :=
    mem_localSchwartz_indicator_localClosedBall_mul_addChar hχ n N η
  have hFu (ξ : Fin n → K) :
      vtFourierTransform K χ n u ξ =
        ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) : ℂ) *
          (localClosedBall K n (-N)).indicator (fun _ ↦ (1 : ℂ)) (ξ + η) := by
    rw [vtFourierTransform_def]
    have hind (y : Fin n → K) :
        χ (localDotProduct y ξ) * u y =
          (localClosedBall K n N).indicator (fun z ↦ χ (localDotProduct z (ξ + η))) y := by
      dsimp only [u]
      by_cases hy : y ∈ localClosedBall K n N
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, localDotProduct_add_right,
          AddChar.map_add_eq_mul]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
    simp_rw [hind]
    rw [integral_indicator (measurableSet_localClosedBall n N),
      setIntegral_localClosedBall_addChar hχ N (ξ + η)]
    by_cases hξη : ξ + η ∈ localClosedBall K n (-N)
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (mem_localClosedBall_iff.mp hξη)).elim,
        Set.indicator_of_mem hξη, mul_one]
    · rw [ite_eq_right_iff.mpr fun hle ↦ (hξη (mem_localClosedBall_iff.mpr hle)).elim,
        Set.indicator_of_notMem hξη, mul_zero]
  rw [vladimirovOpComplex_eq_vtInvFourierTransform_rpow_mul hχ hα hu x, vtInvFourierTransform_def]
  simp_rw [hFu]
  have hpull (ξ : Fin n → K) :
      χ (-localDotProduct x ξ) * ((((localSupNorm K n ξ) ^ α : ℝ) : ℂ) *
        (((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) : ℂ) *
          (localClosedBall K n (-N)).indicator (fun _ ↦ (1 : ℂ)) (ξ + η))) =
      (((localSupNorm K n η) ^ α : ℝ) : ℂ) *
        (χ (-localDotProduct x ξ) * (((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) : ℂ) *
          (localClosedBall K n (-N)).indicator (fun _ ↦ (1 : ℂ)) (ξ + η))) := by
    by_cases hξη : ξ + η ∈ localClosedBall K n (-N)
    · have hnorm : localSupNorm K n ξ = localSupNorm K n η := by
        have hlt : localSupNorm K n (ξ + η) < localSupNorm K n (-η) := by
          rw [localSupNorm_neg]; exact (mem_localClosedBall_iff.mp hξη).trans_lt hη
        calc localSupNorm K n ξ
          _ = localSupNorm K n (-η + (ξ + η)) := by congr 1; abel
          _ = localSupNorm K n (-η) := localSupNorm_eq_left_of_lt hlt
          _ = localSupNorm K n η := localSupNorm_neg η
      rw [hnorm]; ring
    · rw [Set.indicator_of_notMem hξη]; simp
  simp_rw [hpull, integral_const_mul]
  congr 1
  rw [← integral_add_right_eq_self (fun ξ ↦
    χ (-localDotProduct x ξ) * (((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) : ℂ) *
      (localClosedBall K n (-N)).indicator (fun _ ↦ (1 : ℂ)) (ξ + η))) (-η)]
  have hshift (z : Fin n → K) :
      χ (-localDotProduct x (z + -η)) * (((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) : ℂ) *
        (localClosedBall K n (-N)).indicator (fun _ ↦ (1 : ℂ)) (z + -η + η)) =
      (localClosedBall K n (-N)).indicator
        (fun w ↦ (χ (localDotProduct x η) * ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) : ℂ)) *
          χ (localDotProduct w (-x))) z := by
    rw [neg_add_cancel_right]
    by_cases hz : z ∈ localClosedBall K n (-N)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mul_one]
      have hdot : -localDotProduct x (z + -η) =
          localDotProduct x η + localDotProduct z (-x) := by
        rw [localDotProduct_add_right, localDotProduct_neg_right, localDotProduct_neg_right,
          localDotProduct_comm z x]
        ring
      rw [hdot, AddChar.map_add_eq_mul]; ring
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; simp
  simp_rw [hshift]
  rw [integral_indicator (measurableSet_localClosedBall n (-N)), integral_const_mul,
    setIntegral_localClosedBall_addChar_of_le hχ (N := -N)
      (by rw [localSupNorm_neg, neg_neg]; exact mem_localClosedBall_iff.mp hx)]
  have hzpow : (((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) : ℂ)) *
      (((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * (-N)) : ℂ)) = 1 := by
    push_cast
    rw [← zpow_add₀ hqC, show (n : ℤ) * N + (n : ℤ) * (-N) = 0 by ring, zpow_zero]
  calc (χ (localDotProduct x η) * ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) : ℂ)) *
        ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * (-N)) : ℂ)
    _ = χ (localDotProduct x η) *
          (((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * N) : ℂ) *
            ((Nat.card 𝓀[K] : ℝ) ^ ((n : ℤ) * (-N)) : ℂ)) := by ring
    _ = χ (localDotProduct x η) := by rw [hzpow, mul_one]

end BallCharacterEigenfunction

end VladimirovTaibleson
