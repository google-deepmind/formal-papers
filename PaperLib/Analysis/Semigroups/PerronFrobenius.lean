module

public import PaperLib.Analysis.ODE.MaximalFlow
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import TauCeti.Analysis.Semigroups.Defs
public import TauCeti.Analysis.Semigroups.Group.Basic

import PaperLib.Analysis.Semigroups.Constructions
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Perron–Frobenius Semigroups for Non-Complete Smooth Flows

This module constructs and analyzes the $L^1$ Perron–Frobenius transfer operator and semigroup
associated to a $C^1$ vector field `v : E → E` on a finite-dimensional real normed space `E` with a
Borel Haar measure `μ`, on any measurable forward-preimage-invariant set `s ⊆ E` (without assuming
completeness of `v` or compact invariant sets).

## Main declarations

- **Finite-measure `L^1` Radon–Nikodym theorem (`namespace MeasureTheory`)**:
  `Measure.rnDerivL1`, `exists_unique_Lp_radonNikodym`,
  `eq_rnDerivL1_of_forall_setIntegral_eq`, and infinite-measure sharpness witness
  `exists_absolutelyContinuous_not_memLp_rnDeriv_volume_real`.
- **Single-time Perron–Frobenius operator (`namespace ODE`)**:
  `perronFrobeniusFun`, `perronFrobeniusMeasure`, `perronFrobeniusOp`,
  `setIntegral_perronFrobeniusOp`, `perronFrobeniusOp_eq_rnDerivL1`,
  `eq_perronFrobeniusOp_of_setIntegral_eq`, `coeFn_perronFrobeniusOp_of_mem_flowSlice`,
  `coeFn_perronFrobeniusOp_of_notMem_flowSlice`, `perronFrobeniusOp_posPart`,
  `perronFrobeniusOp_negPart`, `perronFrobeniusOp_abs`, `perronFrobeniusOp_nonneg`,
  `norm_perronFrobeniusOp_apply_eq`, `perronFrobeniusOp_comp_of_mul_nonneg`.
- **Forward contraction semigroup, backward semigroup, and isometric group extension**:
  `perronFrobeniusSemigroup`, `perronFrobeniusBackwardSemigroup`, `perronFrobeniusGroup`,
  `flowSlice_eq_univ_of_pos_of_flowSlice_eq_univ`,
  `flowSlice_eq_univ_of_neg_of_flowSlice_eq_univ`,
  `perronFrobeniusOp_isometry_of_flowSlice_eq_univ`,
  `perronFrobeniusOp_eq_zero_of_disjoint_flowSlice`, `perronFrobeniusGroup_isometry`,
  `perronFrobeniusGroup_neg_eq_symm`.
- **Active and sharpness witnesses**:
  `neg_id_perronFrobeniusOp_ae_eq` (complete isometric group for `v(x) = -x`) and
  `sq_perronFrobeniusOp_indicator_Ioo_eq_zero` (finite-time escape obstruction to injectivity on
  `v(x) = x ^ 2`).

## References

* Pietro Lorenzetti, George Weiss, *The strong stability of the Perron-Frobenius semigroup and
  almost global attractivity*, arXiv:2607.07331 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Manifold MeasureTheory Set Filter TauCeti TauCeti.Semigroups ODE
open scoped ContDiff Manifold Topology ENNReal NNReal

private lemma lp1_norm_eq_integral_abs {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (f : Lp ℝ 1 ν) : ‖f‖ = ∫ x, |f x| ∂ν := by
  have hfi : Integrable (⇑f) ν := memLp_one_iff_integrable.mp (Lp.memLp f)
  have hof : ENNReal.ofReal (∫ x, |f x| ∂ν) = ∫⁻ x, ‖f x‖ₑ ∂ν := by
    simp_rw [← Real.norm_eq_abs]
    rw [ofReal_integral_eq_lintegral_ofReal hfi.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
    simp only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), ← hof,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

/-! ### 1. Finite-measure `L¹` Radon–Nikodym theorem and infinite-measure sharpness -/

namespace MeasureTheory

section RadonNikodymL1

variable {α : Type*} [MeasurableSpace α]

/-- The `L¹(m)` class of the Radon–Nikodym derivative `x ↦ (ν.rnDeriv m x).toReal` for a finite
measure `ν`. -/
def Measure.rnDerivL1 (ν m : Measure α) [IsFiniteMeasure ν] : Lp ℝ 1 m :=
  (memLp_one_iff_integrable.mpr Measure.integrable_toReal_rnDeriv).toLp
    (fun x ↦ (ν.rnDeriv m x).toReal)

/-- Unfolding equation for `Measure.rnDerivL1`. -/
theorem Measure.rnDerivL1_def (ν m : Measure α) [IsFiniteMeasure ν] :
    ν.rnDerivL1 m =
      (memLp_one_iff_integrable.mpr Measure.integrable_toReal_rnDeriv).toLp
        (fun x ↦ (ν.rnDeriv m x).toReal) := by
  rw [Measure.rnDerivL1]

/-- Almost-everywhere evaluation of `Measure.rnDerivL1`. -/
theorem Measure.coeFn_rnDerivL1 (ν m : Measure α) [IsFiniteMeasure ν] :
    ⇑(ν.rnDerivL1 m) =ᵐ[m] fun x ↦ (ν.rnDeriv m x).toReal :=
  (memLp_one_iff_integrable.mpr Measure.integrable_toReal_rnDeriv).coeFn_toLp

/-- `Measure.rnDerivL1` is nonnegative in `Lp ℝ 1 m`. -/
theorem Measure.rnDerivL1_nonneg (ν m : Measure α) [IsFiniteMeasure ν] :
    0 ≤ ν.rnDerivL1 m := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [Measure.coeFn_rnDerivL1 ν m] with _ hx
  rw [hx]
  exact ENNReal.toReal_nonneg

/-- Set-integral identity for `Measure.rnDerivL1` when `ν ≪ m` and `m` is `σ`-finite. -/
theorem Measure.setIntegral_rnDerivL1 (ν m : Measure α) [IsFiniteMeasure ν] [SigmaFinite m]
    (hνm : ν ≪ m) (A : Set α) :
    ∫ x in A, ν.rnDerivL1 m x ∂m = ν.real A := by
  rw [integral_congr_ae (ae_restrict_of_ae (Measure.coeFn_rnDerivL1 ν m))]
  exact Measure.setIntegral_toReal_rnDeriv hνm A

/-- Uniqueness of an `Lp ℝ 1 m` representative of a finite measure `ν`. -/
theorem eq_rnDerivL1_of_forall_setIntegral_eq (m ν : Measure α) [SigmaFinite m] [IsFiniteMeasure ν]
    (hνm : ν ≪ m) {g : Lp ℝ 1 m}
    (hg : ∀ A : Set α, MeasurableSet A → ν.real A = ∫ x in A, g x ∂m) :
    g = ν.rnDerivL1 m := by
  ext1
  refine Lp.ae_eq_of_forall_setIntegral_eq g (ν.rnDerivL1 m) ENNReal.one_ne_top
    (fun _ _ _ ↦ (memLp_one_iff_integrable.mp (Lp.memLp g)).integrableOn)
    (fun _ _ _ ↦ (memLp_one_iff_integrable.mp (Lp.memLp _)).integrableOn)
    fun A hA _ ↦ ?_
  rw [← hg A hA, Measure.setIntegral_rnDerivL1 ν m hνm A]

/-- **Finite-measure `L¹` Radon–Nikodym theorem.** Let `(α, m)` be `σ`-finite and let `ν` be a
finite measure with `ν ≪ m`. Then there exists a unique `f : Lp ℝ 1 m` with `0 ≤ f` satisfying
`ν.real A = ∫ x in A, f x ∂m` for every measurable set `A`. -/
theorem exists_unique_Lp_radonNikodym (m ν : Measure α) [SigmaFinite m] [IsFiniteMeasure ν]
    (hνm : ν ≪ m) :
    ∃! f : Lp ℝ 1 m, 0 ≤ f ∧ ∀ A : Set α, MeasurableSet A → ν.real A = ∫ x in A, f x ∂m := by
  refine ⟨ν.rnDerivL1 m, ⟨Measure.rnDerivL1_nonneg ν m, fun A _ ↦
    (Measure.setIntegral_rnDerivL1 ν m hνm A).symm⟩, fun g hg ↦ ?_⟩
  exact eq_rnDerivL1_of_forall_setIntegral_eq m ν hνm hg.2

/-- **Infinite-measure sharpness witness.** On `(ℝ, volume)`, `ν = volume` satisfies `ν ≪ volume`,
yet no `f : Lp ℝ 1 volume` satisfies `(volume A).toReal = ∫ x in A, f x ∂volume` for every
finite-measure Borel set `A`. -/
theorem exists_absolutelyContinuous_not_memLp_rnDeriv_volume_real :
    ∃ ν : Measure ℝ, ν ≪ volume ∧
      ¬ ∃ f : Lp ℝ 1 (volume : Measure ℝ),
        ∀ A : Set ℝ, MeasurableSet A → volume A < (⊤ : ℝ≥0∞) →
          (ν A).toReal = ∫ x in A, f x ∂volume := by
  refine ⟨volume, Measure.AbsolutelyContinuous.rfl, fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖f‖
  have hmeas : MeasurableSet (Icc (0 : ℝ) n) := measurableSet_Icc
  have hlt : volume (Icc (0 : ℝ) n) < (⊤ : ℝ≥0∞) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have heq := hf (Icc (0 : ℝ) n) hmeas hlt
  rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (Nat.cast_nonneg n)] at heq
  have hle : ∫ x in Icc (0 : ℝ) n, f x ∂volume ≤ ‖f‖ := by
    calc ∫ x in Icc (0 : ℝ) n, f x ∂volume
        ≤ ∫ x in Icc (0 : ℝ) n, |f x| ∂volume :=
          setIntegral_mono_on (memLp_one_iff_integrable.mp (Lp.memLp f)).integrableOn
            (memLp_one_iff_integrable.mp (Lp.memLp f)).norm.integrableOn hmeas
            fun x _ ↦ le_abs_self (f x)
      _ ≤ ∫ x, |f x| ∂volume :=
          setIntegral_le_integral (memLp_one_iff_integrable.mp (Lp.memLp f)).norm
            (ae_of_all _ fun _ ↦ abs_nonneg _)
      _ = ‖f‖ := (lp1_norm_eq_integral_abs f).symm
  linarith

end RadonNikodymL1

end MeasureTheory

/-! ### 2. Domain-guarded Perron–Frobenius operator on `Lp ℝ 1 (μ.restrict s)` -/

namespace ODE

section Lp1Helpers

private lemma lp_posPart_sub_negPart {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (f : Lp ℝ 1 ν) : Lp.posPart f - Lp.negPart f = f := by
  ext1
  filter_upwards [Lp.coeFn_sub (Lp.posPart f) (Lp.negPart f), Lp.coeFn_posPart f,
    Lp.coeFn_negPart_eq_max f] with x hx1 hx2 hx3
  rw [hx1, Pi.sub_apply, hx2, hx3]
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]

private lemma lp_posPart_add_negPart {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (f : Lp ℝ 1 ν) : Lp.posPart f + Lp.negPart f = |f| := by
  ext1
  filter_upwards [Lp.coeFn_add (Lp.posPart f) (Lp.negPart f), Lp.coeFn_abs f,
    Lp.coeFn_posPart f, Lp.coeFn_negPart_eq_max f] with x hx1 hxabs hx2 hx3
  rw [hx1, Pi.add_apply, hxabs, hx2, hx3]
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]

end Lp1Helpers

section PerronFrobeniusFun

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise backward-flow Jacobian formula for the Perron–Frobenius density at time `t`. -/
def perronFrobeniusFun (v : E → E) (t : ℝ) (ρ : E → ℝ) (x : E) : ℝ :=
  (flowSlice (I := 𝓘(ℝ, E)) v (-t)).indicator
    (fun y ↦ ρ (flowOf (I := 𝓘(ℝ, E)) v (-t) y) * (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) y).det)
    x

/-- Unfolding equation for `perronFrobeniusFun`. -/
theorem perronFrobeniusFun_def (v : E → E) (t : ℝ) (ρ : E → ℝ) (x : E) :
    perronFrobeniusFun v t ρ x =
      (flowSlice (I := 𝓘(ℝ, E)) v (-t)).indicator
        (fun y ↦
          ρ (flowOf (I := 𝓘(ℝ, E)) v (-t) y) * (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) y).det)
        x := by
  rw [perronFrobeniusFun]

/-- Evaluation of `perronFrobeniusFun` inside the backward slice `flowSlice v (-t)`. -/
@[simp, grind =]
theorem perronFrobeniusFun_of_mem {v : E → E} {t : ℝ} {ρ : E → ℝ} {x : E}
    (hx : x ∈ flowSlice (I := 𝓘(ℝ, E)) v (-t)) :
    perronFrobeniusFun v t ρ x =
      ρ (flowOf (I := 𝓘(ℝ, E)) v (-t) x) * (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) x).det := by
  rw [perronFrobeniusFun_def, indicator_of_mem hx]

/-- Evaluation of `perronFrobeniusFun` outside the backward slice `flowSlice v (-t)`. -/
@[simp, grind =]
theorem perronFrobeniusFun_of_notMem {v : E → E} {t : ℝ} {ρ : E → ℝ} {x : E}
    (hx : x ∉ flowSlice (I := 𝓘(ℝ, E)) v (-t)) :
    perronFrobeniusFun v t ρ x = 0 := by
  rw [perronFrobeniusFun_def, indicator_of_notMem hx]

/-- Additivity of `perronFrobeniusFun` in the density argument. -/
@[simp]
theorem perronFrobeniusFun_add (v : E → E) (t : ℝ) (ρ₁ ρ₂ : E → ℝ) (x : E) :
    perronFrobeniusFun v t (fun y ↦ ρ₁ y + ρ₂ y) x =
      perronFrobeniusFun v t ρ₁ x + perronFrobeniusFun v t ρ₂ x := by
  classical
  by_cases hx : x ∈ flowSlice (I := 𝓘(ℝ, E)) v (-t)
  · simp [hx, add_mul]
  · simp [hx]

/-- Homogeneous scaling of `perronFrobeniusFun` in the density argument. -/
@[simp]
theorem perronFrobeniusFun_smul (v : E → E) (t : ℝ) (c : ℝ) (ρ : E → ℝ) (x : E) :
    perronFrobeniusFun v t (fun y ↦ c * ρ y) x = c * perronFrobeniusFun v t ρ x := by
  classical
  by_cases hx : x ∈ flowSlice (I := 𝓘(ℝ, E)) v (-t)
  · simp [hx, mul_assoc]
  · simp [hx]

variable [FiniteDimensional ℝ E]

/-- Pointwise modulus commutation for `perronFrobeniusFun` when `v` is `C¹`. -/
theorem perronFrobeniusFun_abs {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ) (ρ : E → ℝ) (x : E) :
    perronFrobeniusFun v t (fun y ↦ |ρ y|) x = |perronFrobeniusFun v t ρ x| := by
  classical
  by_cases hx : x ∈ flowSlice (I := 𝓘(ℝ, E)) v (-t)
  · have hdet : 0 < (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) x).det :=
      det_fderiv_flowOf_pos hv hx
    simp [hx, abs_mul, abs_of_pos hdet]
  · simp [hx]

/-- Pointwise positive-part commutation for `perronFrobeniusFun` when `v` is `C¹`. -/
theorem perronFrobeniusFun_posPart {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ) (ρ : E → ℝ)
    (x : E) :
    perronFrobeniusFun v t (fun y ↦ max (ρ y) 0) x = max (perronFrobeniusFun v t ρ x) 0 := by
  classical
  by_cases hx : x ∈ flowSlice (I := 𝓘(ℝ, E)) v (-t)
  · have hdet : 0 < (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) x).det :=
      det_fderiv_flowOf_pos hv hx
    simp only [perronFrobeniusFun_of_mem hx]
    rw [max_mul_of_nonneg _ _ hdet.le, zero_mul]
  · simp [hx]

/-- Pointwise nonnegativity preservation for `perronFrobeniusFun` when `v` is `C¹`. -/
theorem perronFrobeniusFun_nonneg {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ) {ρ : E → ℝ}
    (hρ : ∀ y, 0 ≤ ρ y) (x : E) :
    0 ≤ perronFrobeniusFun v t ρ x := by
  classical
  by_cases hx : x ∈ flowSlice (I := 𝓘(ℝ, E)) v (-t)
  · rw [perronFrobeniusFun_of_mem hx]
    exact mul_nonneg (hρ _) (det_fderiv_flowOf_pos hv hx).le
  · rw [perronFrobeniusFun_of_notMem hx]

/-- At `t = 0`, `perronFrobeniusFun` reduces to the identity on `ρ`. -/
@[simp]
theorem perronFrobeniusFun_zero (v : E → E) (hv : ContDiff ℝ 1 v) (ρ : E → ℝ) (x : E) :
    perronFrobeniusFun v 0 ρ x = ρ x := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hx : x ∈ flowSlice (I := 𝓘(ℝ, E)) v (-0) := by
    rw [neg_zero, flowSlice_zero hv_m]
    exact mem_univ x
  rw [perronFrobeniusFun_of_mem hx, neg_zero, flowOf_zero (I := 𝓘(ℝ, E)) v x,
    fderiv_flowOf_zero v x]
  simp [ContinuousLinearMap.det]

end PerronFrobeniusFun

section PerronFrobeniusSingle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The pushforward-density measure `ν_{t, ρ}(A) = ∫_{φ_t⁻¹(A ∩ s)} ρ₊ dμ` associated to a
density `ρ ∈ L¹(s, μ)`. For `ρ ≥ 0`, its Radon–Nikodym derivative is `perronFrobeniusOp`. -/
def perronFrobeniusMeasure (v : E → E) (t : ℝ) (s : Set E) (ρ : Lp ℝ 1 (μ.restrict s)) :
    Measure E :=
  Measure.map (flowOf (I := 𝓘(ℝ, E)) v t)
    ((μ.restrict (flowPreimage (I := 𝓘(ℝ, E)) v t s)).withDensity fun x ↦ ENNReal.ofReal (ρ x))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Unfolding equation for `perronFrobeniusMeasure`. -/
theorem perronFrobeniusMeasure_def (v : E → E) (t : ℝ) (s : Set E)
    (ρ : Lp ℝ 1 (μ.restrict s)) :
    perronFrobeniusMeasure μ v t s ρ =
      Measure.map (flowOf (I := 𝓘(ℝ, E)) v t)
        ((μ.restrict (flowPreimage (I := 𝓘(ℝ, E)) v t s)).withDensity
          fun x ↦ ENNReal.ofReal (ρ x)) := by
  rw [perronFrobeniusMeasure]

/-- Evaluation of `perronFrobeniusMeasure` on any Borel measurable set `A`. -/
theorem perronFrobeniusMeasure_apply {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ) (s : Set E)
    (ρ : Lp ℝ 1 (μ.restrict s)) {A : Set E} (hA : MeasurableSet A) :
    perronFrobeniusMeasure μ v t s ρ A =
      ∫⁻ x in flowPreimage (I := 𝓘(ℝ, E)) v t (A ∩ s), ENNReal.ofReal (ρ x) ∂μ := by
  have hpre : MeasurableSet (flowOf (I := 𝓘(ℝ, E)) v t ⁻¹' A) := (measurable_flowOf hv t) hA
  have hset : flowOf (I := 𝓘(ℝ, E)) v t ⁻¹' A ∩ flowPreimage (I := 𝓘(ℝ, E)) v t s =
      flowPreimage (I := 𝓘(ℝ, E)) v t (A ∩ s) := by
    ext x
    exact ⟨fun ⟨hx1, hx2, hx3⟩ ↦ ⟨hx2, hx1, hx3⟩, fun ⟨hx1, hx2, hx3⟩ ↦ ⟨hx2, hx1, hx3⟩⟩
  rw [perronFrobeniusMeasure_def, Measure.map_apply (measurable_flowOf hv t) hA,
    withDensity_apply _ hpre, Measure.restrict_restrict hpre, hset]

/-- When `φ_t⁻¹(s) ⊆ s`, `perronFrobeniusMeasure` is a finite measure. -/
theorem isFiniteMeasure_perronFrobeniusMeasure {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ)
    {s : Set E} (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s) (ρ : Lp ℝ 1 (μ.restrict s)) :
    IsFiniteMeasure (perronFrobeniusMeasure μ v t s ρ) := by
  refine ⟨?_⟩
  rw [perronFrobeniusMeasure_apply μ hv t s ρ MeasurableSet.univ, univ_inter]
  have hfin : ∫⁻ x in s, ‖ρ x‖ₑ ∂μ < (⊤ : ℝ≥0∞) :=
    (memLp_one_iff_integrable.mp (Lp.memLp ρ)).hasFiniteIntegral
  calc ∫⁻ x in flowPreimage (I := 𝓘(ℝ, E)) v t s, ENNReal.ofReal (ρ x) ∂μ
      ≤ ∫⁻ x in s, ENNReal.ofReal (ρ x) ∂μ := lintegral_mono_set ht
    _ ≤ ∫⁻ x in s, ‖ρ x‖ₑ ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ < (⊤ : ℝ≥0∞) := hfin

/-- Set-wise real evaluation of `perronFrobeniusMeasure` for nonnegative `ρ ∈ L¹(s, μ)`. -/
theorem perronFrobeniusMeasure_real_apply {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ)
    {s : Set E} (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    {ρ : Lp ℝ 1 (μ.restrict s)} (hρ : 0 ≤ ρ) {A : Set E} (hA : MeasurableSet A) :
    (perronFrobeniusMeasure μ v t s ρ).real A =
      ∫ x in flowPreimage (I := 𝓘(ℝ, E)) v t (A ∩ s), ρ x ∂μ := by
  have hsub : flowPreimage (I := 𝓘(ℝ, E)) v t (A ∩ s) ⊆ s :=
    (flowPreimage_mono v t inter_subset_right).trans ht
  have hρ_on : IntegrableOn (⇑ρ) s μ := memLp_one_iff_integrable.mp (Lp.memLp ρ)
  have hint : IntegrableOn (⇑ρ) (flowPreimage (I := 𝓘(ℝ, E)) v t (A ∩ s)) μ :=
    hρ_on.mono_set hsub
  have hnonneg : ∀ᵐ x ∂(μ.restrict (flowPreimage (I := 𝓘(ℝ, E)) v t (A ∩ s))), 0 ≤ ρ x :=
    ae_mono (Measure.restrict_mono hsub le_rfl) ((Lp.coeFn_nonneg ρ).mpr hρ)
  rw [measureReal_def, perronFrobeniusMeasure_apply μ hv t s ρ hA,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg, ENNReal.toReal_ofReal]
  exact integral_nonneg_of_ae hnonneg

variable [μ.IsAddHaarMeasure]

/-- When `v` is `C¹` and `s` is Borel measurable, `perronFrobeniusMeasure` is absolutely
continuous with respect to `μ.restrict s`. -/
theorem perronFrobeniusMeasure_absolutelyContinuous {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ)
    (s : Set E) (ρ : Lp ℝ 1 (μ.restrict s)) :
    perronFrobeniusMeasure μ v t s ρ ≪ μ.restrict s := by
  refine Measure.AbsolutelyContinuous.mk fun A hAm hA0 ↦ ?_
  have hAs : μ (A ∩ s) = 0 := by rwa [Measure.restrict_apply hAm] at hA0
  have hpre0 : μ (flowPreimage (I := 𝓘(ℝ, E)) v t (A ∩ s)) = 0 :=
    measure_flowPreimage_eq_zero μ hv t hAs
  rw [perronFrobeniusMeasure_apply μ hv t s ρ hAm]
  exact setLIntegral_measure_zero _ _ hpre0

private lemma integrableOn_perronFrobeniusFun_iff {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ)
    {A : Set E} (hA : MeasurableSet A) (ρ : E → ℝ) :
    IntegrableOn (perronFrobeniusFun v t ρ) A μ ↔
      IntegrableOn ρ (flowPreimage (I := 𝓘(ℝ, E)) v t A) μ := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hD_meas : MeasurableSet (flowSlice (I := 𝓘(ℝ, E)) v (-t)) :=
    (isOpen_flowSlice hv_m (-t)).measurableSet
  have hunion : A ∩ flowSlice (I := 𝓘(ℝ, E)) v (-t) ∪ A \ flowSlice (I := 𝓘(ℝ, E)) v (-t) = A :=
    inter_union_sdiff A _
  have hzero : IntegrableOn (perronFrobeniusFun v t ρ)
      (A \ flowSlice (I := 𝓘(ℝ, E)) v (-t)) μ := by
    refine IntegrableOn.congr_fun_ae integrableOn_zero ?_
    filter_upwards [ae_restrict_mem (hA.diff hD_meas)] with x hx
    rw [perronFrobeniusFun_of_notMem hx.2]
  have hstep : IntegrableOn (perronFrobeniusFun v t ρ) A μ ↔
      IntegrableOn (perronFrobeniusFun v t ρ) (A ∩ flowSlice (I := 𝓘(ℝ, E)) v (-t)) μ := by
    constructor
    · intro h
      exact h.mono_set inter_subset_left
    · intro h
      rw [← hunion]
      exact h.union hzero
  have hcongr : IntegrableOn (perronFrobeniusFun v t ρ) (A ∩ flowSlice (I := 𝓘(ℝ, E)) v (-t)) μ ↔
      IntegrableOn (fun x ↦ (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) x).det •
        ρ (flowOf (I := 𝓘(ℝ, E)) v (-t) x)) (A ∩ flowSlice (I := 𝓘(ℝ, E)) v (-t)) μ := by
    refine integrableOn_congr_fun (fun x hx ↦ ?_) (hA.inter hD_meas)
    rw [perronFrobeniusFun_of_mem hx.2, smul_eq_mul, mul_comm]
  exact hstep.trans (hcongr.trans (integrableOn_flowPreimage_iff μ hv t hA ρ).symm)

private lemma setIntegral_perronFrobeniusFun {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ)
    {A : Set E} (hA : MeasurableSet A) (ρ : E → ℝ) :
    ∫ x in A, perronFrobeniusFun v t ρ x ∂μ =
      ∫ x in flowPreimage (I := 𝓘(ℝ, E)) v t A, ρ x ∂μ := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hD_meas : MeasurableSet (flowSlice (I := 𝓘(ℝ, E)) v (-t)) :=
    (isOpen_flowSlice hv_m (-t)).measurableSet
  have hsplit : ∫ x in A, perronFrobeniusFun v t ρ x ∂μ =
      ∫ x in A ∩ flowSlice (I := 𝓘(ℝ, E)) v (-t), perronFrobeniusFun v t ρ x ∂μ := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hA.nullMeasurableSet inter_subset_left
      (Eventually.of_forall fun x hx ↦ ?_)
    exact perronFrobeniusFun_of_notMem fun hxD ↦ hx.2 ⟨hx.1, hxD⟩
  rw [hsplit, integral_flowPreimage_eq_integral_det_smul μ hv t hA ρ]
  refine setIntegral_congr_fun (hA.inter hD_meas) fun x hx ↦ ?_
  rw [perronFrobeniusFun_of_mem hx.2, smul_eq_mul, mul_comm]

private lemma integrable_perronFrobeniusFun {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) {t : ℝ} (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) :
    Integrable (perronFrobeniusFun v t ρ) (μ.restrict s) := by
  change IntegrableOn (perronFrobeniusFun v t ρ) s μ
  rw [integrableOn_perronFrobeniusFun_iff μ hv t hs ρ]
  have hρ : IntegrableOn ρ s μ := memLp_one_iff_integrable.mp (Lp.memLp ρ)
  exact hρ.mono_set ht

private lemma ae_eq_perronFrobeniusFun_of_ae_eq {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) {t : ℝ} (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    {ρ₁ ρ₂ : E → ℝ} (hρ : ρ₁ =ᵐ[μ.restrict s] ρ₂) :
    perronFrobeniusFun v t ρ₁ =ᵐ[μ.restrict s] perronFrobeniusFun v t ρ₂ := by
  classical
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  let N : Set E := {y ∈ s | ρ₁ y ≠ ρ₂ y}
  have hN : μ N = 0 := by
    rw [EventuallyEq, ae_restrict_iff' hs, ae_iff] at hρ
    have hsub : N ⊆ {a | ¬ (a ∈ s → ρ₁ a = ρ₂ a)} := fun y hy hys ↦ hy.2 (hys hy.1)
    exact measure_mono_null hsub hρ
  have hpre : μ (flowPreimage (I := 𝓘(ℝ, E)) v (-t) N) = 0 :=
    measure_flowPreimage_eq_zero μ hv (-t) hN
  rw [EventuallyEq, ae_restrict_iff' hs]
  filter_upwards [compl_mem_ae_iff.mpr hpre] with x hx hxs
  by_cases hxD : x ∈ flowSlice (I := 𝓘(ℝ, E)) v (-t)
  · rw [perronFrobeniusFun_of_mem hxD, perronFrobeniusFun_of_mem hxD]
    have hneg := neg_mem_flowDomain_flowOf hv_m hxD
    rw [neg_neg] at hneg
    have hback := flowOf_neg_flowOf hv_m hxD
    rw [neg_neg] at hback
    have hmem_s : flowOf (I := 𝓘(ℝ, E)) v t (flowOf (I := 𝓘(ℝ, E)) v (-t) x) ∈ s := by
      simpa only [hback] using hxs
    have hys : flowOf (I := 𝓘(ℝ, E)) v (-t) x ∈ s := ht ⟨hneg, hmem_s⟩
    have heq : ρ₁ (flowOf (I := 𝓘(ℝ, E)) v (-t) x) =
        ρ₂ (flowOf (I := 𝓘(ℝ, E)) v (-t) x) := by
      by_contra hne
      exact hx ⟨hxD, hys, hne⟩
    rw [heq]
  · rw [perronFrobeniusFun_of_notMem hxD, perronFrobeniusFun_of_notMem hxD]

private def perronFrobeniusToLp {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) : Lp ℝ 1 (μ.restrict s) :=
  (memLp_one_iff_integrable.mpr (integrable_perronFrobeniusFun μ hv hs ht ρ)).toLp
    (perronFrobeniusFun v t ρ)

private lemma coeFn_perronFrobeniusToLp {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) :
    ⇑(perronFrobeniusToLp μ hv hs t ht ρ) =ᵐ[μ.restrict s] perronFrobeniusFun v t ρ :=
  (memLp_one_iff_integrable.mpr (integrable_perronFrobeniusFun μ hv hs ht ρ)).coeFn_toLp

private lemma norm_perronFrobeniusToLp_apply_eq {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) :
    ‖perronFrobeniusToLp μ hv hs t ht ρ‖ =
      ∫ x in flowPreimage (I := 𝓘(ℝ, E)) v t s, |ρ x| ∂μ := by
  have hae := coeFn_perronFrobeniusToLp μ hv hs t ht ρ
  have h_abs : (fun x ↦ |perronFrobeniusToLp μ hv hs t ht ρ x|) =ᵐ[μ.restrict s]
      perronFrobeniusFun v t (fun y ↦ |ρ y|) := by
    filter_upwards [hae] with x hx
    rw [hx, perronFrobeniusFun_abs hv]
  rw [lp1_norm_eq_integral_abs, integral_congr_ae h_abs,
    setIntegral_perronFrobeniusFun μ hv t hs (fun y ↦ |ρ y|)]

/-- The domain-guarded single-time Perron–Frobenius continuous linear operator on `L¹(s, μ)`,
requiring only `φ_t⁻¹(s) ⊆ s` and `C¹` regularity of `v`. -/
def perronFrobeniusOp (v : E → E) (hv : ContDiff ℝ 1 v) {s : Set E} (hs : MeasurableSet s)
    (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s) :
    Lp ℝ 1 (μ.restrict s) →L[ℝ] Lp ℝ 1 (μ.restrict s) :=
  LinearMap.mkContinuous
    { toFun := perronFrobeniusToLp μ hv hs t ht
      map_add' := fun ρ₁ ρ₂ ↦ by
        ext1
        have h1 := coeFn_perronFrobeniusToLp μ hv hs t ht (ρ₁ + ρ₂)
        have h2 := coeFn_perronFrobeniusToLp μ hv hs t ht ρ₁
        have h3 := coeFn_perronFrobeniusToLp μ hv hs t ht ρ₂
        have hsum := ae_eq_perronFrobeniusFun_of_ae_eq μ hv hs ht (Lp.coeFn_add ρ₁ ρ₂)
        filter_upwards [h1, hsum, Lp.coeFn_add (perronFrobeniusToLp μ hv hs t ht ρ₁)
          (perronFrobeniusToLp μ hv hs t ht ρ₂), h2, h3] with x hx1 hxs hxadd hx2 hx3
        rw [hx1, hxs]
        change perronFrobeniusFun v t (fun y ↦ ρ₁ y + ρ₂ y) x = _
        rw [perronFrobeniusFun_add, hxadd, Pi.add_apply, hx2, hx3]
      map_smul' := fun c ρ ↦ by
        ext1
        have h1 := coeFn_perronFrobeniusToLp μ hv hs t ht (c • ρ)
        have h2 := coeFn_perronFrobeniusToLp μ hv hs t ht ρ
        have hsmul := ae_eq_perronFrobeniusFun_of_ae_eq μ hv hs ht (Lp.coeFn_smul c ρ)
        filter_upwards [h1, hsmul, Lp.coeFn_smul c (perronFrobeniusToLp μ hv hs t ht ρ), h2] with
          x hx1 hxs hxsm hx2
        simp only [RingHom.id_apply] at hxsm ⊢
        rw [hx1, hxs, hxsm, Pi.smul_apply, smul_eq_mul]
        change perronFrobeniusFun v t (fun y ↦ c * ρ y) x = _
        rw [perronFrobeniusFun_smul, hx2] }
    1 fun ρ ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk,
        norm_perronFrobeniusToLp_apply_eq μ hv hs t ht, lp1_norm_eq_integral_abs]
      refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ abs_nonneg _) ht.eventuallySubset
      exact (memLp_one_iff_integrable.mp (Lp.memLp ρ)).norm

private lemma perronFrobeniusOp_congr_time {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) {t₁ t₂ : ℝ} (hteq : t₁ = t₂)
    (ht₁ : flowPreimage (I := 𝓘(ℝ, E)) v t₁ s ⊆ s)
    (ht₂ : flowPreimage (I := 𝓘(ℝ, E)) v t₂ s ⊆ s) :
    perronFrobeniusOp μ v hv hs t₁ ht₁ = perronFrobeniusOp μ v hv hs t₂ ht₂ := by
  subst hteq
  rfl

/-- Almost-everywhere evaluation of `perronFrobeniusOp` in terms of `perronFrobeniusFun`. -/
theorem coeFn_perronFrobeniusOp {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) :
    ⇑(perronFrobeniusOp μ v hv hs t ht ρ) =ᵐ[μ.restrict s] perronFrobeniusFun v t ρ :=
  coeFn_perronFrobeniusToLp μ hv hs t ht ρ

/-- Defining set-integral identity for `perronFrobeniusOp` on every Borel set `A`:
`∫_{A} (T_t ρ) d(μ|_s) = ∫_{φ_t⁻¹(A ∩ s)} ρ dμ`. -/
theorem setIntegral_perronFrobeniusOp {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) {A : Set E} (hA : MeasurableSet A) :
    ∫ x in A, perronFrobeniusOp μ v hv hs t ht ρ x ∂(μ.restrict s) =
      ∫ x in flowPreimage (I := 𝓘(ℝ, E)) v t (A ∩ s), ρ x ∂μ := by
  rw [integral_congr_ae (ae_restrict_of_ae (coeFn_perronFrobeniusOp μ hv hs t ht ρ)),
    Measure.restrict_restrict hA, setIntegral_perronFrobeniusFun μ hv t (hA.inter hs)]

/-- Restriction of the set integral of `perronFrobeniusOp ρ` to the backward flow slice
`A ∩ flowSlice v (-t)`. -/
theorem setIntegral_perronFrobeniusOp_inter_flowSlice {v : E → E} (hv : ContDiff ℝ 1 v)
    {s : Set E} (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) {A : Set E} (hA : MeasurableSet A) :
    ∫ x in A, perronFrobeniusOp μ v hv hs t ht ρ x ∂(μ.restrict s) =
      ∫ x in A ∩ flowSlice (I := 𝓘(ℝ, E)) v (-t),
        perronFrobeniusOp μ v hv hs t ht ρ x ∂(μ.restrict s) := by
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hA.nullMeasurableSet inter_subset_left ?_
  filter_upwards [coeFn_perronFrobeniusOp μ hv hs t ht ρ] with x hx hxs
  have hxD : x ∉ flowSlice (I := 𝓘(ℝ, E)) v (-t) := fun hmem ↦ hxs.2 ⟨hxs.1, hmem⟩
  rw [hx, perronFrobeniusFun_of_notMem hxD]

/-- Characterization of `perronFrobeniusOp` as the unique `L¹(s, μ)` element satisfying the
set-integral transfer identity over all Borel sets `A`. -/
theorem eq_perronFrobeniusOp_of_setIntegral_eq {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    {ρ g : Lp ℝ 1 (μ.restrict s)}
    (hg : ∀ A : Set E, MeasurableSet A →
      ∫ x in A, g x ∂(μ.restrict s) = ∫ x in flowPreimage (I := 𝓘(ℝ, E)) v t (A ∩ s), ρ x ∂μ) :
    g = perronFrobeniusOp μ v hv hs t ht ρ := by
  ext1
  refine Lp.ae_eq_of_forall_setIntegral_eq g (perronFrobeniusOp μ v hv hs t ht ρ) ENNReal.one_ne_top
    (fun _ _ _ ↦ (memLp_one_iff_integrable.mp (Lp.memLp g)).integrableOn)
    (fun _ _ _ ↦ (memLp_one_iff_integrable.mp (Lp.memLp _)).integrableOn)
    fun A hA _ ↦ ?_
  rw [hg A hA, setIntegral_perronFrobeniusOp μ hv hs t ht ρ hA]

/-- Radon–Nikodym characterization: for `0 ≤ ρ` in `L¹(s, μ)`, `perronFrobeniusOp μ v hv hs t ht ρ`
equals the finite-measure Radon–Nikodym derivative of `perronFrobeniusMeasure μ v t s ρ`. -/
theorem perronFrobeniusOp_eq_rnDerivL1 {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    {ρ : Lp ℝ 1 (μ.restrict s)} (hρ : 0 ≤ ρ) :
    perronFrobeniusOp μ v hv hs t ht ρ =
      have : IsFiniteMeasure (perronFrobeniusMeasure μ v t s ρ) :=
        isFiniteMeasure_perronFrobeniusMeasure μ hv t ht ρ
      (perronFrobeniusMeasure μ v t s ρ).rnDerivL1 (μ.restrict s) := by
  have : IsFiniteMeasure (perronFrobeniusMeasure μ v t s ρ) :=
    isFiniteMeasure_perronFrobeniusMeasure μ hv t ht ρ
  refine eq_rnDerivL1_of_forall_setIntegral_eq (μ.restrict s)
    (perronFrobeniusMeasure μ v t s ρ)
    (perronFrobeniusMeasure_absolutelyContinuous μ hv t s ρ) fun A hA ↦ ?_
  rw [perronFrobeniusMeasure_real_apply μ hv t ht hρ hA,
    setIntegral_perronFrobeniusOp μ hv hs t ht ρ hA]

/-- Explicit almost-everywhere Jacobian evaluation inside the backward slice `flowSlice v (-t)`. -/
theorem coeFn_perronFrobeniusOp_of_mem_flowSlice {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) :
    ∀ᵐ x ∂((μ.restrict s).restrict (flowSlice (I := 𝓘(ℝ, E)) v (-t))),
      perronFrobeniusOp μ v hv hs t ht ρ x =
        ρ (flowOf (I := 𝓘(ℝ, E)) v (-t) x) *
          (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) x).det := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hDm : MeasurableSet (flowSlice (I := 𝓘(ℝ, E)) v (-t)) :=
    (isOpen_flowSlice hv_m (-t)).measurableSet
  filter_upwards [ae_restrict_of_ae (coeFn_perronFrobeniusOp μ hv hs t ht ρ),
    ae_restrict_mem hDm] with x hx hmx
  rw [hx, perronFrobeniusFun_of_mem hmx]

/-- Almost-everywhere vanishing of `perronFrobeniusOp ρ` outside the backward slice
`flowSlice v (-t)`. -/
theorem coeFn_perronFrobeniusOp_of_notMem_flowSlice {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) :
    ∀ᵐ x ∂((μ.restrict s).restrict (flowSlice (I := 𝓘(ℝ, E)) v (-t))ᶜ),
      perronFrobeniusOp μ v hv hs t ht ρ x = 0 := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hDm : MeasurableSet (flowSlice (I := 𝓘(ℝ, E)) v (-t))ᶜ :=
    (isOpen_flowSlice hv_m (-t)).isClosed_compl.measurableSet
  filter_upwards [ae_restrict_of_ae (coeFn_perronFrobeniusOp μ hv hs t ht ρ),
    ae_restrict_mem hDm] with x hx hmx
  rw [hx, perronFrobeniusFun_of_notMem hmx]

/-- Commutation of `perronFrobeniusOp` with the positive part `Lp.posPart`. -/
theorem perronFrobeniusOp_posPart {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) :
    perronFrobeniusOp μ v hv hs t ht (Lp.posPart ρ) =
      Lp.posPart (perronFrobeniusOp μ v hv hs t ht ρ) := by
  ext1
  have hpos_ae := ae_eq_perronFrobeniusFun_of_ae_eq μ hv hs ht (Lp.coeFn_posPart ρ)
  filter_upwards [coeFn_perronFrobeniusOp μ hv hs t ht (Lp.posPart ρ), hpos_ae,
    Lp.coeFn_posPart (perronFrobeniusOp μ v hv hs t ht ρ),
    coeFn_perronFrobeniusOp μ hv hs t ht ρ] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, perronFrobeniusFun_posPart hv, hx3, hx4]

/-- Commutation of `perronFrobeniusOp` with the negative part `Lp.negPart`. -/
theorem perronFrobeniusOp_negPart {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) :
    perronFrobeniusOp μ v hv hs t ht (Lp.negPart ρ) =
      Lp.negPart (perronFrobeniusOp μ v hv hs t ht ρ) := by
  have hdecomp := lp_posPart_sub_negPart ρ
  have hmap := congrArg (perronFrobeniusOp μ v hv hs t ht) hdecomp
  rw [map_sub, perronFrobeniusOp_posPart μ hv hs t ht ρ] at hmap
  have hTdecomp := lp_posPart_sub_negPart (perronFrobeniusOp μ v hv hs t ht ρ)
  exact sub_right_inj.mp (hmap.trans hTdecomp.symm)

/-- Commutation of `perronFrobeniusOp` with absolute value `|·|`. -/
theorem perronFrobeniusOp_abs {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) :
    perronFrobeniusOp μ v hv hs t ht |ρ| = |perronFrobeniusOp μ v hv hs t ht ρ| := by
  rw [← lp_posPart_add_negPart ρ, ← lp_posPart_add_negPart (perronFrobeniusOp μ v hv hs t ht ρ),
    map_add, perronFrobeniusOp_posPart, perronFrobeniusOp_negPart]

/-- Positivity preservation: `0 ≤ ρ` implies `0 ≤ perronFrobeniusOp μ v hv hs t ht ρ`. -/
theorem perronFrobeniusOp_nonneg {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    {ρ : Lp ℝ 1 (μ.restrict s)} (hρ : 0 ≤ ρ) :
    0 ≤ perronFrobeniusOp μ v hv hs t ht ρ := by
  have habs : |ρ| = ρ := by
    ext1
    filter_upwards [Lp.coeFn_abs ρ, (Lp.coeFn_nonneg ρ).mpr hρ] with x hx h0
    rw [hx, abs_of_nonneg h0]
  rw [← habs, perronFrobeniusOp_abs, ← Lp.coeFn_nonneg]
  filter_upwards [Lp.coeFn_abs (perronFrobeniusOp μ v hv hs t ht ρ)] with x hx
  rw [hx]
  exact abs_nonneg _

/-- Monotonicity: `ρ₁ ≤ ρ₂` implies
`perronFrobeniusOp μ v hv hs t ht ρ₁ ≤ perronFrobeniusOp μ v hv hs t ht ρ₂`. -/
theorem perronFrobeniusOp_mono {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    {ρ₁ ρ₂ : Lp ℝ 1 (μ.restrict s)} (hρ : ρ₁ ≤ ρ₂) :
    perronFrobeniusOp μ v hv hs t ht ρ₁ ≤ perronFrobeniusOp μ v hv hs t ht ρ₂ := by
  have hdiff : 0 ≤ ρ₂ - ρ₁ := sub_nonneg.mpr hρ
  have hpos := perronFrobeniusOp_nonneg μ hv hs t ht hdiff
  rw [map_sub] at hpos
  exact sub_nonneg.mp hpos

/-- Exact norm identity: `‖T_t ρ‖ = ∫_{φ_t⁻¹(s)} |ρ| dμ`. -/
theorem norm_perronFrobeniusOp_apply_eq {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) :
    ‖perronFrobeniusOp μ v hv hs t ht ρ‖ =
      ∫ x in flowPreimage (I := 𝓘(ℝ, E)) v t s, |ρ x| ∂μ := by
  change ‖perronFrobeniusToLp μ hv hs t ht ρ‖ = _
  exact norm_perronFrobeniusToLp_apply_eq μ hv hs t ht ρ

/-- Pointwise contraction bound: `‖T_t ρ‖ ≤ ‖ρ‖`. -/
theorem norm_perronFrobeniusOp_apply_le {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s)
    (ρ : Lp ℝ 1 (μ.restrict s)) :
    ‖perronFrobeniusOp μ v hv hs t ht ρ‖ ≤ ‖ρ‖ := by
  rw [norm_perronFrobeniusOp_apply_eq μ hv hs t ht ρ, lp1_norm_eq_integral_abs]
  refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ abs_nonneg _) ht.eventuallySubset
  exact (memLp_one_iff_integrable.mp (Lp.memLp ρ)).norm

/-- Operator-norm contraction bound: `‖T_t‖ ≤ 1`. -/
theorem norm_perronFrobeniusOp_le {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t : ℝ) (ht : flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s) :
    ‖perronFrobeniusOp μ v hv hs t ht‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ρ ↦ by
    rw [one_mul]
    exact norm_perronFrobeniusOp_apply_le μ hv hs t ht ρ

/-- Identity at time `t = 0`: `perronFrobeniusOp μ v hv hs 0 ht₀ = id`. -/
@[simp]
theorem perronFrobeniusOp_zero {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (ht0 : flowPreimage (I := 𝓘(ℝ, E)) v 0 s ⊆ s) :
    perronFrobeniusOp μ v hv hs 0 ht0 = ContinuousLinearMap.id ℝ (Lp ℝ 1 (μ.restrict s)) := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  ext1 ρ
  rw [ContinuousLinearMap.id_apply]
  refine (eq_perronFrobeniusOp_of_setIntegral_eq μ hv hs 0 ht0 fun A hA ↦ ?_).symm
  rw [flowPreimage_zero hv_m (A ∩ s), Measure.restrict_restrict hA]

/-- Same-sign composition law (`0 ≤ t₁ * t₂`): `T_{t₁ + t₂} = T_{t₁} ∘ T_{t₂}`. -/
theorem perronFrobeniusOp_comp_of_mul_nonneg {v : E → E} (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s) (t₁ t₂ : ℝ) (hmul : 0 ≤ t₁ * t₂)
    (ht₁ : flowPreimage (I := 𝓘(ℝ, E)) v t₁ s ⊆ s)
    (ht₂ : flowPreimage (I := 𝓘(ℝ, E)) v t₂ s ⊆ s)
    (ht₁₂ : flowPreimage (I := 𝓘(ℝ, E)) v (t₁ + t₂) s ⊆ s) :
    perronFrobeniusOp μ v hv hs (t₁ + t₂) ht₁₂ =
      (perronFrobeniusOp μ v hv hs t₁ ht₁).comp (perronFrobeniusOp μ v hv hs t₂ ht₂) := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  ext1 ρ
  rw [ContinuousLinearMap.comp_apply]
  refine (eq_perronFrobeniusOp_of_setIntegral_eq μ hv hs (t₁ + t₂) ht₁₂ fun A hA ↦ ?_).symm
  rw [setIntegral_perronFrobeniusOp μ hv hs t₁ ht₁ _ hA]
  have hBmeas : MeasurableSet (flowPreimage (I := 𝓘(ℝ, E)) v t₁ (A ∩ s)) :=
    measurableSet_flowPreimage hv t₁ (hA.inter hs)
  have hBsub : flowPreimage (I := 𝓘(ℝ, E)) v t₁ (A ∩ s) ⊆ s :=
    (flowPreimage_mono v t₁ inter_subset_right).trans ht₁
  have hres : (μ.restrict s).restrict (flowPreimage (I := 𝓘(ℝ, E)) v t₁ (A ∩ s)) =
      μ.restrict (flowPreimage (I := 𝓘(ℝ, E)) v t₁ (A ∩ s)) := by
    rw [Measure.restrict_restrict hBmeas, inter_eq_left.mpr hBsub]
  rw [← hres, setIntegral_perronFrobeniusOp μ hv hs t₂ ht₂ ρ hBmeas,
    inter_eq_left.mpr hBsub, ← flowPreimage_add_eq_of_mul_nonneg hv_m hmul (A ∩ s)]

/-- Full-line composition law when `v` is complete: `T_{t₁ + t₂} = T_{t₁} ∘ T_{t₂}` for all
`t₁, t₂ : ℝ`. -/
theorem perronFrobeniusOp_comp_of_isCompleteVectorField {v : E → E} (hv : ContDiff ℝ 1 v)
    (hc : IsCompleteVectorField (I := 𝓘(ℝ, E)) v) {s : Set E} (hs : MeasurableSet s)
    (t₁ t₂ : ℝ)
    (ht₁ : flowPreimage (I := 𝓘(ℝ, E)) v t₁ s ⊆ s)
    (ht₂ : flowPreimage (I := 𝓘(ℝ, E)) v t₂ s ⊆ s)
    (ht₁₂ : flowPreimage (I := 𝓘(ℝ, E)) v (t₁ + t₂) s ⊆ s) :
    perronFrobeniusOp μ v hv hs (t₁ + t₂) ht₁₂ =
      (perronFrobeniusOp μ v hv hs t₁ ht₁).comp (perronFrobeniusOp μ v hv hs t₂ ht₂) := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  ext1 ρ
  rw [ContinuousLinearMap.comp_apply]
  refine (eq_perronFrobeniusOp_of_setIntegral_eq μ hv hs (t₁ + t₂) ht₁₂ fun A hA ↦ ?_).symm
  rw [setIntegral_perronFrobeniusOp μ hv hs t₁ ht₁ _ hA]
  have hBmeas : MeasurableSet (flowPreimage (I := 𝓘(ℝ, E)) v t₁ (A ∩ s)) :=
    measurableSet_flowPreimage hv t₁ (hA.inter hs)
  have hBsub : flowPreimage (I := 𝓘(ℝ, E)) v t₁ (A ∩ s) ⊆ s :=
    (flowPreimage_mono v t₁ inter_subset_right).trans ht₁
  have hres : (μ.restrict s).restrict (flowPreimage (I := 𝓘(ℝ, E)) v t₁ (A ∩ s)) =
      μ.restrict (flowPreimage (I := 𝓘(ℝ, E)) v t₁ (A ∩ s)) := by
    rw [Measure.restrict_restrict hBmeas, inter_eq_left.mpr hBsub]
  rw [← hres, setIntegral_perronFrobeniusOp μ hv hs t₂ ht₂ ρ hBmeas,
    inter_eq_left.mpr hBsub, ← flowPreimage_add_eq_of_isCompleteVectorField hv_m hc t₁ t₂ (A ∩ s)]

end PerronFrobeniusSingle

/-! ### 3. Forward contraction semigroup, backward semigroup, and isometric group extension -/

section FlowSliceUniversality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If the full space `E` exists up to a positive time `t₀ > 0` (`D_{t₀} = univ`), then `D_t = univ`
for all `t ≥ 0`. -/
theorem flowSlice_eq_univ_of_pos_of_flowSlice_eq_univ {v : E → E} (hv : ContDiff ℝ 1 v)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hD : flowSlice (I := 𝓘(ℝ, E)) v t₀ = univ)
    {t : ℝ} (ht : 0 ≤ t) :
    flowSlice (I := 𝓘(ℝ, E)) v t = univ := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hmem : ∀ x : E, (t₀, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v := fun x ↦ by
    have : x ∈ flowSlice (I := 𝓘(ℝ, E)) v t₀ := hD.symm ▸ mem_univ x
    exact this
  have hnat : ∀ (k : ℕ) (x : E), ((k : ℝ) * t₀, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v := by
    intro k
    induction k with
    | zero =>
      intro x
      simpa only [Nat.cast_zero, zero_mul] using mem_flowDomain_zero (hv_m x)
    | succ k ih =>
      intro x
      have hkx := ih x
      have hnext := hmem (flowOf (I := 𝓘(ℝ, E)) v (k * t₀) x)
      have hadd := (flowOf_add hv_m hkx hnext).1
      rwa [show ((k + 1 : ℕ) : ℝ) * t₀ = k * t₀ + t₀ by push_cast; ring]
  obtain ⟨k, hk⟩ := exists_nat_gt (t / t₀)
  have hkt : t ≤ (k : ℝ) * t₀ := (div_lt_iff₀ ht₀).mp hk |>.le
  exact eq_univ_of_forall fun x ↦ flowSlice_subset_of_nonneg ht hkt (hnat k x)

/-- If `D_{t₀} = univ` for some `t₀ < 0`, then `D_t = univ` for all `t ≤ 0`. -/
theorem flowSlice_eq_univ_of_neg_of_flowSlice_eq_univ {v : E → E} (hv : ContDiff ℝ 1 v)
    {t₀ : ℝ} (ht₀ : t₀ < 0) (hD : flowSlice (I := 𝓘(ℝ, E)) v t₀ = univ)
    {t : ℝ} (ht : t ≤ 0) :
    flowSlice (I := 𝓘(ℝ, E)) v t = univ := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hmem : ∀ x : E, (t₀, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v := fun x ↦ by
    have : x ∈ flowSlice (I := 𝓘(ℝ, E)) v t₀ := hD.symm ▸ mem_univ x
    exact this
  have hnat : ∀ (k : ℕ) (x : E), ((k : ℝ) * t₀, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v := by
    intro k
    induction k with
    | zero =>
      intro x
      simpa only [Nat.cast_zero, zero_mul] using mem_flowDomain_zero (hv_m x)
    | succ k ih =>
      intro x
      have hkx := ih x
      have hnext := hmem (flowOf (I := 𝓘(ℝ, E)) v (k * t₀) x)
      have hadd := (flowOf_add hv_m hkx hnext).1
      rwa [show ((k + 1 : ℕ) : ℝ) * t₀ = k * t₀ + t₀ by push_cast; ring]
  obtain ⟨k, hk⟩ := exists_nat_gt (t / t₀)
  have hkt : (k : ℝ) * t₀ ≤ t := by
    have hlt : (k : ℝ) * t₀ < (t / t₀) * t₀ := mul_lt_mul_of_neg_right hk ht₀
    rw [div_mul_cancel₀ t ht₀.ne] at hlt
    exact hlt.le
  exact eq_univ_of_forall fun x ↦ flowSlice_subset_of_nonpos hkt ht (hnat k x)

end FlowSliceUniversality

section PerronFrobeniusSemigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private lemma measurable_perronFrobeniusFun_of_continuous {v : E → E} (hv : ContDiff ℝ 1 v)
    (t : ℝ) {h : E → ℝ} (hh : Continuous h) :
    Measurable (perronFrobeniusFun v t h) := by
  classical
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have heq : perronFrobeniusFun v t h =
      (flowSlice (I := 𝓘(ℝ, E)) v (-t)).piecewise
        (fun x ↦ h (flowOf (I := 𝓘(ℝ, E)) v (-t) x) *
          (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) x).det)
        (fun _ ↦ 0) := by
    ext x
    by_cases hx : x ∈ flowSlice (I := 𝓘(ℝ, E)) v (-t)
    · rw [perronFrobeniusFun_of_mem hx, Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [perronFrobeniusFun_of_notMem hx, Set.piecewise_eq_of_notMem _ _ _ hx]
  have hdet : ContinuousOn (fun x ↦ (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) x).det)
      (flowSlice (I := 𝓘(ℝ, E)) v (-t)) :=
    (continuousOn_det_fderiv_flowOf hv).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ hx
  have hcont : ContinuousOn
      (fun x ↦ h (flowOf (I := 𝓘(ℝ, E)) v (-t) x) *
        (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) x).det)
      (flowSlice (I := 𝓘(ℝ, E)) v (-t)) :=
    (hh.comp_continuousOn (differentiableOn_flowSlice hv (-t)).continuousOn).mul hdet
  rw [heq]
  exact ContinuousOn.measurable_piecewise hcont continuousOn_const
    (isOpen_flowSlice hv_m (-t)).measurableSet

private lemma tendsto_integral_abs_perronFrobeniusFun_sub {v : E → E} (hv : ContDiff ℝ 1 v)
    (s : Set E) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {τ : ι → ℝ}
    (hτ : Tendsto τ l (𝓝 0)) {h : E → ℝ} (hh_cont : Continuous h)
    (hh_supp : HasCompactSupport h) :
    Tendsto (fun i ↦ ∫ x, |perronFrobeniusFun v (τ i) h x - h x| ∂(μ.restrict s)) l (𝓝 0) := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  let K : Set E := tsupport h
  have hK : IsCompact K := hh_supp
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_Icc_prod_subset_flowDomain hv_m hK
  have hIK_sub : Icc (-δ) δ ×ˢ K ⊆ flowDomain (I := 𝓘(ℝ, E)) v := fun ⟨r, y⟩ ⟨hr, hy⟩ ↦
    hδ r hr hy
  have hIK_comp : IsCompact (Icc (-δ) δ ×ˢ K) := isCompact_Icc.prod hK
  have hflow_cont : ContinuousOn (fun p : ℝ × E ↦ flowOf (I := 𝓘(ℝ, E)) v p.1 p.2)
      (flowDomain (I := 𝓘(ℝ, E)) v) :=
    (contMDiffOn_flowOf (I := 𝓘(ℝ, E)) le_rfl hv_m).continuousOn
  let K₁ : Set E := (fun p : ℝ × E ↦ flowOf (I := 𝓘(ℝ, E)) v p.1 p.2) '' (Icc (-δ) δ ×ˢ K)
  have hK₁ : IsCompact K₁ := hIK_comp.image_of_continuousOn (hflow_cont.mono hIK_sub)
  have hK_sub_K₁ : K ⊆ K₁ := fun y hy ↦ ⟨(0, y),
    ⟨⟨by linarith, hδ_pos.le⟩, hy⟩, flowOf_zero v y⟩
  let C : Set (ℝ × E) :=
    (fun p : ℝ × E ↦ (-p.1, flowOf (I := 𝓘(ℝ, E)) v p.1 p.2)) '' (Icc (-δ) δ ×ˢ K)
  have hC_comp : IsCompact C :=
    hIK_comp.image_of_continuousOn
      ((continuous_fst.neg.continuousOn).prodMk (hflow_cont.mono hIK_sub))
  have hC_sub : C ⊆ flowDomain (I := 𝓘(ℝ, E)) v := by
    rintro _ ⟨⟨r, y⟩, hmem, rfl⟩
    exact neg_mem_flowDomain_flowOf hv_m (hIK_sub hmem)
  obtain ⟨M₁, hM₁⟩ := hC_comp.exists_bound_of_continuousOn
    ((continuousOn_det_fderiv_flowOf hv).mono hC_sub)
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hh_cont.continuousOn
  let M : ℝ := max M₁ 0 * max M₂ 0 + max M₂ 0
  have hM_nonneg : 0 ≤ M := by positivity
  let bound : E → ℝ := K₁.indicator fun _ ↦ M
  have hbound_int : Integrable bound (μ.restrict s) := by
    rw [integrable_indicator_iff hK₁.isClosed.measurableSet]
    exact integrableOn_const
      (((Measure.restrict_apply_le _ _).trans_lt hK₁.measure_lt_top).ne)
  have hmeas : ∀ᶠ i in l, AEStronglyMeasurable
      (fun x ↦ |perronFrobeniusFun v (τ i) h x - h x|) (μ.restrict s) :=
    Eventually.of_forall fun i ↦
      (continuous_abs.measurable.comp
        ((measurable_perronFrobeniusFun_of_continuous hv (τ i) hh_cont).sub
          hh_cont.measurable)).aestronglyMeasurable
  have hev_Icc : ∀ᶠ i in l, τ i ∈ Icc (-δ) δ :=
    hτ.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hbound : ∀ᶠ i in l, ∀ᵐ x ∂(μ.restrict s),
      ‖|perronFrobeniusFun v (τ i) h x - h x|‖ ≤ bound x := by
    filter_upwards [hev_Icc] with i hi
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    have hx_le : |h x| ≤ max M₂ 0 := by
      by_cases hxK : x ∈ K
      · exact (hM₂ x hxK).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hxK, abs_zero]
        exact le_max_right _ _
    by_cases hxD : x ∈ flowSlice (I := 𝓘(ℝ, E)) v (-τ i)
    · by_cases hyK : flowOf (I := 𝓘(ℝ, E)) v (-τ i) x ∈ K
      · let y := flowOf (I := 𝓘(ℝ, E)) v (-τ i) x
        have hy_mem : (τ i, y) ∈ Icc (-δ) δ ×ˢ K := ⟨hi, hyK⟩
        have hflow_y : flowOf (I := 𝓘(ℝ, E)) v (τ i) y = x := by
          have hback := flowOf_neg_flowOf hv_m hxD
          rwa [neg_neg] at hback
        have hxK₁ : x ∈ K₁ := ⟨(τ i, y), hy_mem, hflow_y⟩
        have hqC : (-τ i, x) ∈ C := ⟨(τ i, y), hy_mem, by simp [hflow_y]⟩
        have hdet : |(fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-τ i)) x).det| ≤ max M₁ 0 :=
          (hM₁ (-τ i, x) hqC).trans (le_max_left _ _)
        have hhy : |h y| ≤ max M₂ 0 := (hM₂ y hyK).trans (le_max_left _ _)
        rw [perronFrobeniusFun_of_mem hxD]
        have htri : |h (flowOf (I := 𝓘(ℝ, E)) v (-τ i) x) *
            (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-τ i)) x).det - h x| ≤ M := by
          calc |h y * (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-τ i)) x).det - h x|
              ≤ |h y * (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-τ i)) x).det| + |h x| :=
                abs_sub _ _
            _ = |h y| * |(fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-τ i)) x).det| + |h x| := by
                rw [abs_mul]
            _ ≤ max M₂ 0 * max M₁ 0 + max M₂ 0 := by gcongr
            _ = M := by simp [M, mul_comm]
        have hbx : bound x = M := indicator_of_mem hxK₁ _
        exact htri.trans_eq hbx.symm
      · rw [perronFrobeniusFun_of_mem hxD, image_eq_zero_of_notMem_tsupport hyK, zero_mul,
          zero_sub, abs_neg]
        by_cases hxK : x ∈ K
        · have hbx : bound x = M := indicator_of_mem (hK_sub_K₁ hxK) _
          exact (hx_le.trans (le_add_of_nonneg_left (by positivity))).trans_eq hbx.symm
        · rw [image_eq_zero_of_notMem_tsupport hxK, abs_zero]
          exact indicator_nonneg (fun _ _ ↦ hM_nonneg) x
    · rw [perronFrobeniusFun_of_notMem hxD, zero_sub, abs_neg]
      by_cases hxK : x ∈ K
      · have hbx : bound x = M := indicator_of_mem (hK_sub_K₁ hxK) _
        exact (hx_le.trans (le_add_of_nonneg_left (by positivity))).trans_eq hbx.symm
      · rw [image_eq_zero_of_notMem_tsupport hxK, abs_zero]
        exact indicator_nonneg (fun _ _ ↦ hM_nonneg) x
  have hlim : ∀ᵐ x ∂(μ.restrict s),
      Tendsto (fun i ↦ |perronFrobeniusFun v (τ i) h x - h x|) l (𝓝 0) := by
    refine Eventually.of_forall fun x ↦ ?_
    have h0 : ((0 : ℝ), x) ∈ flowDomain (I := 𝓘(ℝ, E)) v := mem_flowDomain_zero (hv_m x)
    have hpair : Tendsto (fun i ↦ (-τ i, x)) l (𝓝 ((0 : ℝ), x)) := by
      rw [nhds_prod_eq]
      simpa only [neg_zero] using hτ.neg.prodMk (tendsto_const_nhds (x := x))
    have hev_dom : ∀ᶠ i in l, (-τ i, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v :=
      hpair.eventually ((isOpen_flowDomain hv_m).mem_nhds h0)
    have hflow_at : ContinuousAt (fun p : ℝ × E ↦ flowOf (I := 𝓘(ℝ, E)) v p.1 p.2) (0, x) :=
      hflow_cont.continuousAt ((isOpen_flowDomain hv_m).mem_nhds h0)
    have hdet_at : ContinuousAt
        (fun p : ℝ × E ↦ (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v p.1) p.2).det) (0, x) :=
      (continuousOn_det_fderiv_flowOf hv).continuousAt ((isOpen_flowDomain hv_m).mem_nhds h0)
    have hdet0 : (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v 0) x).det = 1 := by
      rw [fderiv_flowOf_zero v x]
      change LinearMap.det (LinearMap.id (R := ℝ) (M := E)) = 1
      exact LinearMap.det_id
    have hflow_lim : Tendsto (fun i ↦ flowOf (I := 𝓘(ℝ, E)) v (-τ i) x) l (𝓝 x) :=
      (hflow_at.tendsto.comp hpair).mono_right (by rw [flowOf_zero (I := 𝓘(ℝ, E)) v x])
    have hdet_lim :
        Tendsto (fun i ↦ (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-τ i)) x).det) l (𝓝 1) :=
      (hdet_at.tendsto.comp hpair).mono_right (by rw [hdet0])
    have hmul_lim : Tendsto
        (fun i ↦ h (flowOf (I := 𝓘(ℝ, E)) v (-τ i) x) *
          (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-τ i)) x).det)
        l (𝓝 (h x * 1)) :=
      (hh_cont.continuousAt.tendsto.comp hflow_lim).mul hdet_lim
    have hpf_lim : Tendsto (fun i ↦ perronFrobeniusFun v (τ i) h x) l (𝓝 (h x)) := by
      rw [mul_one] at hmul_lim
      refine hmul_lim.congr' ?_
      filter_upwards [hev_dom] with i hi
      exact (perronFrobeniusFun_of_mem hi).symm
    have hsub := hpf_lim.sub (tendsto_const_nhds (x := h x))
    rw [sub_self] at hsub
    simpa only [abs_zero] using hsub.abs
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hbound_int hlim
  simpa only [integral_zero] using hdct

private lemma continuousAt_zero_perronFrobenius_dense {v : E → E} (hv : ContDiff ℝ 1 v)
    {s : Set E} (hs : MeasurableSet s)
    {T : ℝ≥0 → Lp ℝ 1 (μ.restrict s) →L[ℝ] Lp ℝ 1 (μ.restrict s)}
    {τ : ℝ≥0 → ℝ} (hτ : Continuous τ) (hτ0 : τ 0 = 0)
    (hT0 : T 0 = ContinuousLinearMap.id ℝ (Lp ℝ 1 (μ.restrict s)))
    (hTnorm : ∀ t : ℝ≥0, ‖T t‖ ≤ 1)
    (hTae : ∀ t : ℝ≥0, ∀ ρ : Lp ℝ 1 (μ.restrict s),
      ⇑(T t ρ) =ᵐ[μ.restrict s] perronFrobeniusFun v (τ t) ρ)
    (hTpre : ∀ t : ℝ≥0, flowPreimage (I := 𝓘(ℝ, E)) v (τ t) s ⊆ s) :
    ∀ ρ : Lp ℝ 1 (μ.restrict s), ContinuousAt (fun t : ℝ≥0 ↦ T t ρ) 0 := by
  let D : Set (Lp ℝ 1 (μ.restrict s)) :=
    {ρ | ∃ h : E → ℝ, Continuous h ∧ HasCompactSupport h ∧ (ρ =ᵐ[μ.restrict s] h)}
  have hD : Dense D := by
    refine Metric.dense_iff.mpr fun ρ ε hε ↦ ?_
    have hε' : ENNReal.ofReal (ε / 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    obtain ⟨h, hh_supp, heLp, hh_cont, hh_mem⟩ :=
      (Lp.memLp ρ).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top hε'
    let ρ' : Lp ℝ 1 (μ.restrict s) := hh_mem.toLp h
    refine ⟨ρ', ?_, ⟨h, hh_cont, hh_supp, hh_mem.coeFn_toLp⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, Lp.norm_def]
    have heLp_eq : eLpNorm ⇑(ρ - ρ') 1 (μ.restrict s) = eLpNorm (⇑ρ - h) 1 (μ.restrict s) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ρ ρ', hh_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.sub_apply, Pi.sub_apply, hx2]
    rw [heLp_eq]
    exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le heLp).trans_lt (half_lt_self hε)
  refine continuousAt_zero_of_dense hT0 ⟨1, one_pos, 1, fun t _ ↦ hTnorm t⟩ hD ?_
  rintro ρ ⟨h, hh_cont, hh_supp, hρh⟩
  rw [ContinuousAt, hT0, ContinuousLinearMap.id_apply, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : ∀ t : ℝ≥0,
      ‖T t ρ - ρ‖ = ∫ x, |perronFrobeniusFun v (τ t) h x - h x| ∂(μ.restrict s) := by
    intro t
    rw [lp1_norm_eq_integral_abs]
    refine integral_congr_ae ?_
    have hae_pf := ae_eq_perronFrobeniusFun_of_ae_eq μ hv hs (hTpre t) hρh
    filter_upwards [Lp.coeFn_sub (T t ρ) ρ, hTae t ρ, hae_pf, hρh] with x hx1 hx2 hx3 hx4
    rw [hx1, Pi.sub_apply, hx2, hx3, hx4]
  simp_rw [hnorm_eq]
  exact tendsto_integral_abs_perronFrobeniusFun_sub μ hv s (hτ.tendsto' 0 0 hτ0) hh_cont hh_supp

/-- **The Perron–Frobenius strongly continuous contraction semigroup.** Given any `C¹` vector field
`v` on a finite-dimensional real normed space `E` with a Haar measure `μ` and any Borel measurable
set `s` satisfying `φ_t⁻¹(s) ⊆ s` for all `t ≥ 0` (without completeness of `v` or compactness
assumptions), `t ↦ perronFrobeniusOp μ v hv hs t.1 (hinv t.1 t.2)` forms a `ContractionSemigroup`
on `L¹(s, μ)`. -/
def perronFrobeniusSemigroup (v : E → E) (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s)
    (hinv : ∀ t : ℝ, 0 ≤ t → flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s) :
    ContractionSemigroup (Lp ℝ 1 (μ.restrict s)) where
  toFun t := perronFrobeniusOp μ v hv hs t.val (hinv t.val t.val_nonneg)
  map_zero' :=
    (perronFrobeniusOp_congr_time μ hv hs NNReal.coe_zero _ (hinv 0 le_rfl)).trans
      (perronFrobeniusOp_zero μ hv hs (hinv 0 le_rfl))
  map_add' t₁ t₂ :=
    (perronFrobeniusOp_congr_time μ hv hs (NNReal.coe_add t₁ t₂) _
      (hinv (t₁.val + t₂.val) (add_nonneg t₁.val_nonneg t₂.val_nonneg))).trans
      (perronFrobeniusOp_comp_of_mul_nonneg μ hv hs t₁.val t₂.val
        (mul_nonneg t₁.val_nonneg t₂.val_nonneg)
        (hinv t₁.val t₁.val_nonneg) (hinv t₂.val t₂.val_nonneg)
        (hinv (t₁.val + t₂.val) (add_nonneg t₁.val_nonneg t₂.val_nonneg)))
  continuousAt_zero' ρ :=
    continuousAt_zero_perronFrobenius_dense μ hv hs NNReal.continuous_coe rfl
      ((perronFrobeniusOp_congr_time μ hv hs NNReal.coe_zero _ (hinv 0 le_rfl)).trans
        (perronFrobeniusOp_zero μ hv hs (hinv 0 le_rfl)))
      (fun t ↦ norm_perronFrobeniusOp_le μ hv hs t.val (hinv t.val t.val_nonneg))
      (fun t ↦ coeFn_perronFrobeniusOp μ hv hs t.val (hinv t.val t.val_nonneg))
      (fun t ↦ hinv t.val t.val_nonneg) ρ
  contracting t := norm_perronFrobeniusOp_le μ hv hs t.val (hinv t.val t.val_nonneg)

/-- Function-level unfolding of `perronFrobeniusSemigroup`. -/
theorem perronFrobeniusSemigroup_def (v : E → E) (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s)
    (hinv : ∀ t : ℝ, 0 ≤ t → flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s) :
    ⇑(perronFrobeniusSemigroup μ v hv hs hinv) =
      fun t : ℝ≥0 ↦ perronFrobeniusOp μ v hv hs t.val (hinv t.val t.val_nonneg) := by
  funext t
  rw [perronFrobeniusSemigroup]
  rfl

/-- Evaluation of `perronFrobeniusSemigroup` at `t : ℝ≥0`. -/
@[simp, grind =]
theorem perronFrobeniusSemigroup_apply (v : E → E) (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s)
    (hinv : ∀ t : ℝ, 0 ≤ t → flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s) (t : ℝ≥0) :
    perronFrobeniusSemigroup μ v hv hs hinv t =
      perronFrobeniusOp μ v hv hs t.val (hinv t.val t.val_nonneg) := by
  rw [perronFrobeniusSemigroup]
  rfl

/-- Evaluation of `realOperator` for `perronFrobeniusSemigroup` at any nonnegative real time
`0 ≤ t`. -/
theorem perronFrobeniusSemigroup_realOperator_of_nonneg (v : E → E) (hv : ContDiff ℝ 1 v)
    {s : Set E} (hs : MeasurableSet s)
    (hinv : ∀ t : ℝ, 0 ≤ t → flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s) {t : ℝ} (ht : 0 ≤ t) :
    (perronFrobeniusSemigroup μ v hv hs hinv).realOperator t =
      perronFrobeniusOp μ v hv hs t (hinv t ht) := by
  rw [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, perronFrobeniusSemigroup_apply]
  exact perronFrobeniusOp_congr_time μ hv hs (Real.coe_toNNReal t ht) _ _

/-- Positivity of `perronFrobeniusSemigroup` on `L¹(s, μ)`. -/
theorem perronFrobeniusSemigroup_nonneg (v : E → E) (hv : ContDiff ℝ 1 v) {s : Set E}
    (hs : MeasurableSet s)
    (hinv : ∀ t : ℝ, 0 ≤ t → flowPreimage (I := 𝓘(ℝ, E)) v t s ⊆ s) (t : ℝ≥0)
    {ρ : Lp ℝ 1 (μ.restrict s)} (hρ : 0 ≤ ρ) :
    0 ≤ perronFrobeniusSemigroup μ v hv hs hinv t ρ :=
  perronFrobeniusOp_nonneg μ hv hs t.val (hinv t.val t.val_nonneg) hρ

/-- The backward Perron–Frobenius contraction semigroup `t ↦ T_{-t}` (`t ≥ 0`) on `L¹(univ, μ)`. -/
def perronFrobeniusBackwardSemigroup (v : E → E) (hv : ContDiff ℝ 1 v) :
    ContractionSemigroup (Lp ℝ 1 (μ.restrict univ)) where
  toFun t := perronFrobeniusOp μ v hv MeasurableSet.univ (-t.val) (fun _ _ ↦ mem_univ _)
  map_zero' :=
    (perronFrobeniusOp_congr_time μ hv MeasurableSet.univ (by simp) _ _).trans
      (perronFrobeniusOp_zero μ hv MeasurableSet.univ (fun _ _ ↦ mem_univ _))
  map_add' t₁ t₂ :=
    have hm : 0 ≤ (-t₁.val) * (-t₂.val) :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr t₁.val_nonneg) (neg_nonpos.mpr t₂.val_nonneg)
    (perronFrobeniusOp_congr_time μ hv MeasurableSet.univ (by simp [NNReal.coe_add]; ring)
        _ _).trans
      (perronFrobeniusOp_comp_of_mul_nonneg μ hv MeasurableSet.univ (-t₁.val) (-t₂.val) hm
        (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _))
  continuousAt_zero' ρ :=
    continuousAt_zero_perronFrobenius_dense μ hv MeasurableSet.univ
      NNReal.continuous_coe.neg (by simp)
      ((perronFrobeniusOp_congr_time μ hv MeasurableSet.univ (by simp) _ _).trans
        (perronFrobeniusOp_zero μ hv MeasurableSet.univ (fun _ _ ↦ mem_univ _)))
      (fun t ↦ norm_perronFrobeniusOp_le μ hv MeasurableSet.univ (-t.val) (fun _ _ ↦ mem_univ _))
      (fun t ↦ coeFn_perronFrobeniusOp μ hv MeasurableSet.univ (-t.val) (fun _ _ ↦ mem_univ _))
      (fun _ _ _ ↦ mem_univ _) ρ
  contracting t := norm_perronFrobeniusOp_le μ hv MeasurableSet.univ (-t.val) (fun _ _ ↦ mem_univ _)

/-- Function-level unfolding of `perronFrobeniusBackwardSemigroup`. -/
theorem perronFrobeniusBackwardSemigroup_def (v : E → E) (hv : ContDiff ℝ 1 v) :
    ⇑(perronFrobeniusBackwardSemigroup μ v hv) =
      fun t : ℝ≥0 ↦
        perronFrobeniusOp μ v hv MeasurableSet.univ (-t.val) (fun _ _ ↦ mem_univ _) := by
  funext t
  rw [perronFrobeniusBackwardSemigroup]
  rfl

/-- Evaluation of `perronFrobeniusBackwardSemigroup` at `t : ℝ≥0`. -/
@[simp, grind =]
theorem perronFrobeniusBackwardSemigroup_apply (v : E → E) (hv : ContDiff ℝ 1 v) (t : ℝ≥0) :
    perronFrobeniusBackwardSemigroup μ v hv t =
      perronFrobeniusOp μ v hv MeasurableSet.univ (-t.val) (fun _ _ ↦ mem_univ _) := by
  rw [perronFrobeniusBackwardSemigroup]
  rfl

/-- **Finite-time escape obstruction to injectivity:** if `M` is disjoint from `flowSlice v t`
and `ρ` vanishes almost everywhere on `Mᶜ`, then `perronFrobeniusOp` at time `t` annihilates
`ρ`. -/
theorem perronFrobeniusOp_eq_zero_of_disjoint_flowSlice {v : E → E} (hv : ContDiff ℝ 1 v)
    (t : ℝ) {M : Set E} (hM : Disjoint M (flowSlice (I := 𝓘(ℝ, E)) v t))
    {ρ : Lp ℝ 1 (μ.restrict univ)}
    (hρ : ∀ᵐ x ∂(μ.restrict Mᶜ), ρ x = 0) :
    perronFrobeniusOp μ v hv MeasurableSet.univ t (fun _ _ ↦ mem_univ _) ρ = 0 := by
  have hnorm : ‖perronFrobeniusOp μ v hv MeasurableSet.univ t (fun _ _ ↦ mem_univ _) ρ‖ = 0 := by
    rw [norm_perronFrobeniusOp_apply_eq μ hv MeasurableSet.univ t (fun _ _ ↦ mem_univ _) ρ,
      flowPreimage_univ (I := 𝓘(ℝ, E)) (v := v) t]
    refine integral_eq_zero_of_ae ?_
    have hsub : flowSlice (I := 𝓘(ℝ, E)) v t ⊆ Mᶜ := hM.subset_compl_left
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hρ] with x hx
    simp only [Pi.zero_apply]
    rw [hx, abs_zero]
  exact norm_eq_zero.mp hnorm

/-- Single-time isometry: whenever `flowSlice v t = univ`, `perronFrobeniusOp` at time `t` on
`L¹(univ, μ)` is an isometry. -/
theorem perronFrobeniusOp_isometry_of_flowSlice_eq_univ {v : E → E} (hv : ContDiff ℝ 1 v)
    {t : ℝ} (hD : flowSlice (I := 𝓘(ℝ, E)) v t = univ) :
    Isometry (perronFrobeniusOp μ v hv MeasurableSet.univ t (fun _ _ ↦ mem_univ _)) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun ρ ↦ ?_
  rw [norm_perronFrobeniusOp_apply_eq μ hv MeasurableSet.univ t (fun _ _ ↦ mem_univ _) ρ,
    flowPreimage_univ (I := 𝓘(ℝ, E)) (v := v) t, hD, lp1_norm_eq_integral_abs]

/-- For a complete `C¹` vector field `v`, the Perron–Frobenius operators form a strongly
continuous one-parameter group on `L¹(univ, μ)`. -/
def perronFrobeniusGroup (v : E → E) (hv : ContDiff ℝ 1 v)
    (hc : IsCompleteVectorField (I := 𝓘(ℝ, E)) v) :
    StronglyContinuousGroup (Lp ℝ 1 (μ.restrict univ)) where
  toFun t := perronFrobeniusOp μ v hv MeasurableSet.univ t (fun _ _ ↦ mem_univ _)
  map_zero' := perronFrobeniusOp_zero μ hv MeasurableSet.univ (fun _ _ ↦ mem_univ _)
  map_add' t₁ t₂ :=
    perronFrobeniusOp_comp_of_isCompleteVectorField μ hv hc MeasurableSet.univ t₁ t₂
      (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
  continuousAt_zero' ρ := by
    have hpos : ContinuousAt
        (fun s : ℝ≥0 ↦ perronFrobeniusSemigroup μ v hv MeasurableSet.univ
          (fun _ _ _ _ ↦ mem_univ _) s ρ) 0 :=
      (perronFrobeniusSemigroup μ v hv MeasurableSet.univ
        (fun _ _ _ _ ↦ mem_univ _)).continuousAt_zero ρ
    have hneg : ContinuousAt
        (fun s : ℝ≥0 ↦ perronFrobeniusBackwardSemigroup μ v hv s ρ) 0 :=
      (perronFrobeniusBackwardSemigroup μ v hv).continuousAt_zero ρ
    have hIci : ContinuousWithinAt
        (fun t : ℝ ↦ perronFrobeniusOp μ v hv MeasurableSet.univ t (fun _ _ ↦ mem_univ _) ρ)
        (Ici 0) 0 := by
      have h0 : perronFrobeniusSemigroup μ v hv MeasurableSet.univ
          (fun _ _ _ _ ↦ mem_univ _) 0 ρ =
          perronFrobeniusOp μ v hv MeasurableSet.univ 0 (fun _ _ ↦ mem_univ _) ρ :=
        congrArg (· ρ) (perronFrobeniusOp_congr_time μ hv MeasurableSet.univ NNReal.coe_zero _ _)
      have hcomp : Tendsto
          (fun t : ℝ ↦ perronFrobeniusSemigroup μ v hv MeasurableSet.univ
            (fun _ _ _ _ ↦ mem_univ _) t.toNNReal ρ)
          (𝓝[≥] 0)
          (𝓝 (perronFrobeniusOp μ v hv MeasurableSet.univ 0 (fun _ _ ↦ mem_univ _) ρ)) := by
        rw [← h0]
        exact (hpos.tendsto.comp
          (continuous_real_toNNReal.tendsto' 0 0 Real.toNNReal_zero)).mono_left
            (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
      refine hcomp.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      have hstep := congrArg (fun S ↦ S ρ) (perronFrobeniusSemigroup_apply μ v hv MeasurableSet.univ
        (fun _ _ _ _ ↦ mem_univ _) t.toNNReal)
      exact hstep.trans (congrArg (· ρ) (perronFrobeniusOp_congr_time μ hv MeasurableSet.univ
        (Real.coe_toNNReal t ht) _ _))
    have hIic : ContinuousWithinAt
        (fun t : ℝ ↦ perronFrobeniusOp μ v hv MeasurableSet.univ t (fun _ _ ↦ mem_univ _) ρ)
        (Iic 0) 0 := by
      have h0 : perronFrobeniusBackwardSemigroup μ v hv 0 ρ =
          perronFrobeniusOp μ v hv MeasurableSet.univ 0 (fun _ _ ↦ mem_univ _) ρ :=
        congrArg (· ρ) (perronFrobeniusOp_congr_time μ hv MeasurableSet.univ (by simp) _ _)
      have hcomp : Tendsto
          (fun t : ℝ ↦ perronFrobeniusBackwardSemigroup μ v hv (-t).toNNReal ρ)
          (𝓝[≤] 0)
          (𝓝 (perronFrobeniusOp μ v hv MeasurableSet.univ 0 (fun _ _ ↦ mem_univ _) ρ)) := by
        rw [← h0]
        exact (hneg.tendsto.comp
          ((continuous_real_toNNReal.comp continuous_neg).tendsto' 0 0 (by simp))).mono_left
            (nhdsWithin_le_nhds (s := Iic (0 : ℝ)))
      refine hcomp.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      rw [perronFrobeniusBackwardSemigroup_apply]
      have heqt : -((-t).toNNReal : ℝ) = t := by
        rw [Real.coe_toNNReal (-t) (neg_nonneg.mpr ht), neg_neg]
      exact congrArg (· ρ) (perronFrobeniusOp_congr_time μ hv MeasurableSet.univ heqt _ _)
    have hunion : ContinuousWithinAt
        (fun t : ℝ ↦ perronFrobeniusOp μ v hv MeasurableSet.univ t (fun _ _ ↦ mem_univ _) ρ)
        (Iic 0 ∪ Ici 0) 0 :=
      hIic.union hIci
    rw [Iic_union_Ici, continuousWithinAt_univ] at hunion
    exact hunion

/-- Function-level unfolding of `perronFrobeniusGroup`. -/
theorem perronFrobeniusGroup_def (v : E → E) (hv : ContDiff ℝ 1 v)
    (hc : IsCompleteVectorField (I := 𝓘(ℝ, E)) v) :
    ⇑(perronFrobeniusGroup μ v hv hc) =
      fun t : ℝ ↦ perronFrobeniusOp μ v hv MeasurableSet.univ t (fun _ _ ↦ mem_univ _) := by
  funext t
  rw [perronFrobeniusGroup]
  rfl

/-- Evaluation of `perronFrobeniusGroup` at any `t : ℝ`. -/
@[simp, grind =]
theorem perronFrobeniusGroup_apply (v : E → E) (hv : ContDiff ℝ 1 v)
    (hc : IsCompleteVectorField (I := 𝓘(ℝ, E)) v) (t : ℝ) :
    perronFrobeniusGroup μ v hv hc t =
      perronFrobeniusOp μ v hv MeasurableSet.univ t (fun _ _ ↦ mem_univ _) := by
  rw [perronFrobeniusGroup]
  rfl

/-- Every operator in `perronFrobeniusGroup` is a linear isometry of `L¹(univ, μ)`. -/
theorem perronFrobeniusGroup_isometry (v : E → E) (hv : ContDiff ℝ 1 v)
    (hc : IsCompleteVectorField (I := 𝓘(ℝ, E)) v) (t : ℝ) :
    Isometry (perronFrobeniusGroup μ v hv hc t) :=
  (perronFrobeniusGroup μ v hv hc).isometry_of_forall_norm_le_one
    (fun s ↦ by
      rw [perronFrobeniusGroup_apply]
      exact norm_perronFrobeniusOp_le μ hv MeasurableSet.univ s (fun _ _ ↦ mem_univ _))
    t

/-- The inverse of `(perronFrobeniusGroup μ v hv hc).toContinuousLinearEquiv t` is
`perronFrobeniusGroup μ v hv hc (-t)`. -/
theorem perronFrobeniusGroup_neg_eq_symm (v : E → E) (hv : ContDiff ℝ 1 v)
    (hc : IsCompleteVectorField (I := 𝓘(ℝ, E)) v) (t : ℝ) :
    ((perronFrobeniusGroup μ v hv hc).toContinuousLinearEquiv t).symm.toContinuousLinearMap =
      perronFrobeniusGroup μ v hv hc (-t) := by
  ext1 ρ
  simp

end PerronFrobeniusSemigroup

/-! ### 4. Active and sharpness witnesses -/

section Witnesses

/-- Complete isometric witness: for `v(x) = -x` on `ℝ`, the Perron–Frobenius operator acts via
the exact scaling formula `(T_t ρ)(x) = e^t ρ(e^t x)` almost everywhere for all `t : ℝ`. -/
theorem neg_id_perronFrobeniusOp_ae_eq (t : ℝ) (ρ : Lp ℝ 1 (volume.restrict (univ : Set ℝ))) :
    ∀ᵐ x ∂(volume.restrict (univ : Set ℝ)),
      perronFrobeniusOp volume (fun y : ℝ ↦ -y) contDiff_neg MeasurableSet.univ t
        (fun _ _ ↦ mem_univ _) ρ x =
        Real.exp t * ρ (Real.exp t * x) := by
  have hc : IsCompleteVectorField (I := 𝓘(ℝ, ℝ)) (fun y : ℝ ↦ -y) :=
    (flowOf_neg_id (E := ℝ) t 0).1
  have hflow : flowOf (I := 𝓘(ℝ, ℝ)) (fun y : ℝ ↦ -y) (-t) =
      fun x : ℝ ↦ Real.exp t * x := by
    ext x
    simpa only [neg_neg, smul_eq_mul] using (flowOf_neg_id (E := ℝ) (-t) x).2
  filter_upwards [coeFn_perronFrobeniusOp volume contDiff_neg MeasurableSet.univ t
    (fun _ _ ↦ mem_univ _) ρ] with x hx
  rw [hx, perronFrobeniusFun_of_mem (hc.mem_flowDomain (-t) x), hflow]
  have hder : fderiv ℝ (fun y : ℝ ↦ Real.exp t * y) x =
      Real.exp t • ContinuousLinearMap.id ℝ ℝ := by
    have hsm : HasFDerivAt (Real.exp t • ContinuousLinearMap.id ℝ ℝ)
        (Real.exp t • ContinuousLinearMap.id ℝ ℝ) x :=
      ContinuousLinearMap.hasFDerivAt _
    have heq : (fun y : ℝ ↦ Real.exp t * y) = ⇑(Real.exp t • ContinuousLinearMap.id ℝ ℝ) := by
      ext y
      simp [smul_eq_mul]
    rw [heq]
    exact hsm.fderiv
  have hdet : (fderiv ℝ (fun y : ℝ ↦ Real.exp t * y) x).det = Real.exp t := by
    rw [hder]
    change LinearMap.det (Real.exp t • LinearMap.id (R := ℝ) (M := ℝ)) = Real.exp t
    rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  rw [hdet, mul_comm (Real.exp t)]

/-- Blowup non-injectivity witness: for `v(x) = x ^ 2` on `ℝ`, `M = (1, 2)` is disjoint from
`flowSlice v 1`, so `1_M` is a unit-norm density in `L¹(ℝ)` annihilated by `T_1`. -/
theorem sq_perronFrobeniusOp_indicator_Ioo_eq_zero :
    ∃ ρ : Lp ℝ 1 (volume.restrict (univ : Set ℝ)), ‖ρ‖ = 1 ∧
      perronFrobeniusOp volume (fun x : ℝ ↦ x ^ 2) (contDiff_id.pow 2) MeasurableSet.univ 1
        (fun _ _ ↦ mem_univ _) ρ = 0 := by
  have hv : ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  have hv_m : CMDiff 1 (fun y : ℝ ↦ (⟨y, y ^ 2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  let M : Set ℝ := Ioo 1 2
  have hdisj : Disjoint M (flowSlice (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) 1) := by
    rw [Set.disjoint_left]
    intro x₀ hx₀ hslice
    have hx₀_pos : 0 < x₀ := zero_lt_one.trans hx₀.1
    have hinv_pos : 0 < x₀⁻¹ := inv_pos.mpr hx₀_pos
    have hinv_lt1 : x₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx₀.1
    have hcurve : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ))
        (fun t : ℝ ↦ 1 / (x₀⁻¹ - t)) (fun x : ℝ ↦ x ^ 2) (Ioo (-1) x₀⁻¹) := by
      refine (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn
        (v := (fun x : ℝ ↦ x ^ 2 : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x))).mpr fun t ht ↦ ?_
      have hne : x₀⁻¹ - t ≠ 0 := by linarith [ht.2]
      have h1 : HasDerivAt (fun r : ℝ ↦ x₀⁻¹ - r) (-1) t := by
        simpa using (hasDerivAt_const t x₀⁻¹).fun_sub (hasDerivAt_id t)
      have hinv : HasDerivAt (fun r : ℝ ↦ (x₀⁻¹ - r)⁻¹) (-(-1) / (x₀⁻¹ - t) ^ 2) t :=
        h1.fun_inv hne
      have hderiv : HasDerivAt (fun r : ℝ ↦ 1 / (x₀⁻¹ - r)) ((1 / (x₀⁻¹ - t)) ^ 2) t := by
        simp only [one_div]
        exact hinv.congr_deriv (by rw [neg_neg, one_div, inv_pow])
      exact hderiv.hasDerivWithinAt
    have hnot : x₀⁻¹ ∉ maximalIntegralCurveInterval (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) x₀ := by
      intro hmem
      have hcont : ContinuousAt (flowOf (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) · x₀) x₀⁻¹ :=
        (mdifferentiableAt_flowOf hv_m (mem_flowDomain.mpr hmem)).continuousAt
      have heq : (fun t ↦ flowOf (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) t x₀) =ᶠ[𝓝[<] x₀⁻¹]
          fun t ↦ 1 / (x₀⁻¹ - t) := by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : (-1 : ℝ) < x₀⁻¹)] with t ht
        rw [flowOf_apply]
        have h0val : (1 / (x₀⁻¹ - 0) : ℝ) = x₀ := by
          rw [sub_zero, one_div, inv_inv]
        have h0mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) x₀⁻¹ := ⟨by norm_num, hinv_pos⟩
        exact hcurve.eqOn_maximalIntegralCurve hv_m h0mem h0val ht
      have hlim : Tendsto (fun t : ℝ ↦ 1 / (x₀⁻¹ - t)) (𝓝[<] x₀⁻¹)
          (𝓝 (flowOf (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) x₀⁻¹ x₀)) :=
        (hcont.mono_left nhdsWithin_le_nhds).congr' heq
      have hsub1 : Tendsto (fun t : ℝ ↦ x₀⁻¹ - t) (𝓝[<] x₀⁻¹) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_const.sub continuous_id').tendsto' x₀⁻¹ 0 (sub_self _)).mono_left
            nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t ht ↦ sub_pos.mpr ht)
      have hdiv : Tendsto (fun t : ℝ ↦ 1 / (x₀⁻¹ - t)) (𝓝[<] x₀⁻¹) atTop := by
        simpa only [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hsub1
      exact absurd hdiv (hlim.not_tendsto (disjoint_nhds_atTop _))
    exact hnot (mem_flowDomain.mp (flowSlice_subset_of_nonneg hinv_pos.le hinv_lt1.le hslice))
  have hint : Integrable (M.indicator fun _ ↦ (1 : ℝ)) (volume.restrict (univ : Set ℝ)) := by
    rw [Measure.restrict_univ, integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne
  let ρ : Lp ℝ 1 (volume.restrict (univ : Set ℝ)) :=
    (memLp_one_iff_integrable.mpr hint).toLp (M.indicator fun _ ↦ (1 : ℝ))
  have hae : ⇑ρ =ᵐ[volume.restrict (univ : Set ℝ)] M.indicator fun _ ↦ (1 : ℝ) :=
    (memLp_one_iff_integrable.mpr hint).coeFn_toLp
  refine ⟨ρ, ?_, ?_⟩
  · rw [lp1_norm_eq_integral_abs]
    have habs : (fun x ↦ |ρ x|) =ᵐ[volume.restrict (univ : Set ℝ)]
        M.indicator fun _ ↦ (1 : ℝ) := by
      filter_upwards [hae] with x hx
      rw [hx, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
    rw [integral_congr_ae habs, Measure.restrict_univ, integral_indicator measurableSet_Ioo,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num
  · refine perronFrobeniusOp_eq_zero_of_disjoint_flowSlice volume hv 1 hdisj ?_
    have hae' : ∀ᵐ x ∂volume, ρ x = M.indicator (fun _ ↦ (1 : ℝ)) x := by
      filter_upwards [(ae_restrict_iff' MeasurableSet.univ).mp hae] with x hx
      exact hx (mem_univ x)
    filter_upwards [ae_restrict_of_ae hae',
      ae_restrict_mem measurableSet_Ioo.compl] with x hx hxc
    rw [hx, indicator_of_notMem hxc]

end Witnesses

end ODE
