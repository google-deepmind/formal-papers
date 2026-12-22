module

public import PaperLib.Analysis.InnerProductSpace.OperatorMean.KuboAndo
public import PaperLib.Analysis.InnerProductSpace.OperatorMean.WeightedGeometricMean

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Kubo–Ando Structure and Ando Block Characterizations for the Operator Geometric Mean

This module develops the remaining Kubo–Ando operator mean structure and Ando block positivity
theorems for `ContinuousLinearMap.weightedGeometricMean` (`A ♯_t B`, `t ∈ [0, 1]`) and
`ContinuousLinearMap.opGeometricMean` (`A ♯ B = A ♯_{1/2} B`) over `RCLike 𝕜` (`ℝ` or `ℂ`) under
standard Lean axioms:

* **Inversion, bivariate homogeneity, rectangular transformer, and Vigier continuity**:
  `ringInverse_weightedGeometricMean`, `weightedGeometricMean_smul_ofReal`,
  `opGeometricMean_smul_ofReal`, `weightedGeometricMean_smul`, `opGeometricMean_smul`,
  `comp_weightedGeometricMean_comp_le`, `comp_opGeometricMean_comp_le`,
  `weightedGeometricMean_tendsto_pointwise_of_antitone`,
  `opGeometricMean_tendsto_pointwise_of_antitone`.
* **Bundled Kubo–Ando mean instances and consequences**:
  `weightedGeometricMeanOfIcc`, `opGeometricMeanOfRCLike`, `isSymmetric_opGeometricMeanOfRCLike`,
  `isSymmetric_weightedGeometricMeanOfIcc_iff`,
  `weightedGeometricMean_add_weightedGeometricMean_le`, `concave_weightedGeometricMean`,
  `harmonicMean_le_opGeometricMean`, `opGeometricMean_le_weightedArithmeticMean_half`.
* **Ando block positivity, two-sided sandwich, and block extremality**:
  `blockOp_adjoint_weightedGeometricMean_nonneg`, `blockOp_adjoint_opGeometricMean_nonneg`,
  `blockOp_weightedGeometricMean_nonneg`, `blockOp_opGeometricMean_nonneg`,
  `neg_le_and_le_weightedGeometricMean_of_le`, `blockOp_opGeometricMean_nonneg_self`,
  `neg_opGeometricMean_le_and_le_of_blockOp_nonneg`, `le_opGeometricMean_of_blockOp_nonneg`.

## References

* Mohammad Sababheh, Hamid Reza Moradi, *New Orders Among Hilbert Space Operators*,
  arXiv:2212.06382 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma ofReal_smul_nonneg_bc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {c : ℝ} (hc : 0 ≤ c) {A : E →L[𝕜] E} (hA : 0 ≤ A) : 0 ≤ (c : 𝕜) • A :=
  nonneg_iff_isPositive.mpr
    ((nonneg_iff_isPositive.mp hA).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hc))

private lemma ofReal_smul_le_of_le_bc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {c : ℝ} (hc : 0 ≤ c) {S T : E →L[𝕜] E} (hST : S ≤ T) : (c : 𝕜) • S ≤ (c : 𝕜) • T := by
  rw [le_def, ← smul_sub]; exact (le_def.mp hST).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hc)

private lemma ofReal_eq_of_smul_one_eq_bc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Nontrivial E] {a b : ℝ}
    (h : (a : 𝕜) • (1 : E →L[𝕜] E) = (b : 𝕜) • 1) : a = b := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx_eq := DFunLike.congr_fun h x; simp only [smul_apply, one_apply_eq_self] at hx_eq
  have hsub : ((a - b : ℝ) : 𝕜) • x = 0 := by rw [RCLike.ofReal_sub, sub_smul, sub_eq_zero, hx_eq]
  exact sub_eq_zero.mp (RCLike.ofReal_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx))

private lemma isStrictlyPositive_ofReal_smul_one_bc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) :
    IsStrictlyPositive ((ε : 𝕜) • (1 : E →L[𝕜] E)) := by
  have hpos := (isPositive_one (𝕜 := 𝕜) (E := E)).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hε.le)
  refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hpos.isSelfAdjoint, ε, hε, fun x ↦ ?_⟩
  rw [smul_apply, one_apply_eq_self, inner_smul_right, RCLike.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma isStrictlyPositive_add_eps_bc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {A : E →L[𝕜] E} (hA : 0 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    IsStrictlyPositive (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) :=
  isStrictlyPositive_nonneg_add hA (isStrictlyPositive_ofReal_smul_one_bc hε)

private lemma re_inner_ofReal_smul_bc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (c : ℝ) (T : E →L[𝕜] E) (x : E) :
    RCLike.re ⟪((c : 𝕜) • T) x, x⟫_𝕜 = c * RCLike.re ⟪T x, x⟫_𝕜 := by
  rw [smul_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]

private lemma conj_nonneg_bc {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    (C : E₁ →L[𝕜] E₂) {A : E₂ →L[𝕜] E₂} (hA : 0 ≤ A) : 0 ≤ C† ∘L A ∘L C := by
  simpa only [comp_zero, zero_comp] using conj_le_conj_of_le hA C

end Helpers

/-! ### Part A: Inversion, Homogeneity, Transformer Inequality, and Vigier Continuity -/

section RealAlgInversion

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

section LocalRealAlg

attribute [local instance] realAlgebra realIsScalarTower

private lemma invSqrt_comp_nonneg_comp_invSqrt_bc {A B : E →L[𝕜] E} (hB : 0 ≤ B) :
    0 ≤ A.invSqrt ∘L B ∘L A.invSqrt := by
  simpa only [adjoint_invSqrt, comp_zero, zero_comp] using conj_le_conj_of_le hB A.invSqrt

private lemma cfcSqrt_ringInverse_eq_invSqrt {A : E →L[𝕜] E} (hA : IsStrictlyPositive A) :
    CFC.sqrt (Ring.inverse A) = A.invSqrt :=
  ((eq_cfcSqrt_iff hA.ringInverse.nonneg).mpr
    ⟨A.invSqrt_nonneg, invSqrt_comp_invSqrt_eq_inv hA⟩).symm

private lemma invSqrt_ringInverse_eq_cfcSqrt {A : E →L[𝕜] E} (hA : IsStrictlyPositive A) :
    (Ring.inverse A).invSqrt = CFC.sqrt A := by
  refine ((eq_invSqrt_iff hA.ringInverse).mpr ⟨CFC.sqrt_nonneg A, ?_⟩).symm
  rw [← invSqrt_comp_invSqrt_eq_inv hA]
  calc CFC.sqrt A ∘L (A.invSqrt ∘L A.invSqrt) ∘L CFC.sqrt A
      = (CFC.sqrt A ∘L A.invSqrt) ∘L (A.invSqrt ∘L CFC.sqrt A) := by simp only [comp_assoc]
    _ = 1 := by rw [cfcSqrt_comp_invSqrt hA, invSqrt_comp_cfcSqrt hA, one_def, id_comp]

private lemma cfcSqrt_comp_ringInverse_comp_cfcSqrt {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    CFC.sqrt A ∘L Ring.inverse B ∘L CFC.sqrt A = Ring.inverse (A.invSqrt ∘L B ∘L A.invSqrt) := by
  set Z : E →L[𝕜] E := A.invSqrt ∘L B ∘L A.invSqrt
  set Q : E →L[𝕜] E := CFC.sqrt A ∘L Ring.inverse B ∘L CFC.sqrt A
  have hZ : IsStrictlyPositive Z := IsStrictlyPositive.iff_of_unital.mpr
    ⟨invSqrt_comp_nonneg_comp_invSqrt_bc hB.nonneg,
      (isUnit_invSqrt hA).mul (hB.isUnit.mul (isUnit_invSqrt hA))⟩
  have hinv_sqrt : A.invSqrt * CFC.sqrt A = 1 := invSqrt_comp_cfcSqrt hA
  have hmul : Z * Q = 1 := by
    calc Z * Q
        = A.invSqrt * B * ((A.invSqrt * CFC.sqrt A) * Ring.inverse B) * CFC.sqrt A := by
            simp only [Z, Q, mul_def, comp_assoc]
      _ = A.invSqrt * (B * Ring.inverse B) * CFC.sqrt A := by
            rw [hinv_sqrt, one_mul]; simp only [mul_assoc]
      _ = 1 := by rw [Ring.mul_inverse_cancel B hB.isUnit, mul_one, hinv_sqrt]
  calc Q = (Ring.inverse Z * Z) * Q := by rw [Ring.inverse_mul_cancel Z hZ.isUnit, one_mul]
    _ = Ring.inverse Z := by rw [mul_assoc, hmul, mul_one]

private lemma ringInverse_weightedGeometricMean_aux {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    Ring.inverse (weightedGeometricMean t A B) =
      weightedGeometricMean t (Ring.inverse A) (Ring.inverse B) := by
  set Z : E →L[𝕜] E := A.invSqrt ∘L B ∘L A.invSqrt
  have hZ : IsStrictlyPositive Z := IsStrictlyPositive.iff_of_unital.mpr
    ⟨invSqrt_comp_nonneg_comp_invSqrt_bc hB.nonneg,
      (isUnit_invSqrt hA).mul (hB.isUnit.mul (isUnit_invSqrt hA))⟩
  have hwg1 := weightedGeometricMean_eq_of_isStrictlyPositive ht hA hB.nonneg
  have hwg2 := weightedGeometricMean_eq_of_isStrictlyPositive ht hA.ringInverse
    hB.ringInverse.nonneg
  rw [cfcSqrt_ringInverse_eq_invSqrt hA, invSqrt_ringInverse_eq_cfcSqrt hA,
    cfcSqrt_comp_ringInverse_comp_cfcSqrt hA hB] at hwg2
  have hZinv_rpow : (Ring.inverse Z) ^ t * (Z ^ t) = 1 := by
    obtain ⟨u, hu⟩ := hZ.isUnit
    have hu_nn : (0 : E →L[𝕜] E) ≤ (u : E →L[𝕜] E) := hu ▸ hZ.nonneg
    have hinv_u : Ring.inverse Z = ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) := by
      rw [← hu, Ring.inverse_unit]
    rw [hinv_u, ← CFC.rpow_neg u t hu_nn, hu, ← CFC.rpow_add hZ.isUnit, neg_add_cancel,
      CFC.rpow_zero Z hZ.nonneg]
  have hinv_sqrt : A.invSqrt * CFC.sqrt A = 1 := invSqrt_comp_cfcSqrt hA
  have hmul : weightedGeometricMean t (Ring.inverse A) (Ring.inverse B) *
      weightedGeometricMean t A B = 1 := by
    rw [hwg2, hwg1]
    calc (A.invSqrt ∘L ((Ring.inverse Z) ^ t) ∘L A.invSqrt) *
          (CFC.sqrt A ∘L (Z ^ t) ∘L CFC.sqrt A)
        = A.invSqrt * ((Ring.inverse Z) ^ t) * ((A.invSqrt * CFC.sqrt A) *
            (Z ^ t)) * CFC.sqrt A := by simp only [mul_def, comp_assoc]
      _ = A.invSqrt * (((Ring.inverse Z) ^ t) * (Z ^ t)) * CFC.sqrt A := by
            rw [hinv_sqrt, one_mul]; simp only [mul_assoc]
      _ = 1 := by rw [hZinv_rpow, mul_one, hinv_sqrt]
  have hsp := isStrictlyPositive_weightedGeometricMean ht hA hB
  calc Ring.inverse (weightedGeometricMean t A B)
      = weightedGeometricMean t (Ring.inverse A) (Ring.inverse B) *
          (weightedGeometricMean t A B * Ring.inverse (weightedGeometricMean t A B)) := by
          rw [← mul_assoc, hmul, one_mul]
    _ = weightedGeometricMean t (Ring.inverse A) (Ring.inverse B) := by
          rw [Ring.mul_inverse_cancel _ hsp.isUnit, mul_one]

private lemma comp_opGeometricMean_comp_ringInverse_self_aux {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    opGeometricMean A B ∘L Ring.inverse B ∘L opGeometricMean A B = A := by
  rw [opGeometricMean_comm A B, opGeometricMean_eq_geometricMean_of_isStrictlyPositive hB hA.nonneg]
  simpa only [mul_def, comp_assoc] using
    TauCeti.geometricMean_mul_ringInverse_mul_geometricMean hB hA.nonneg

end LocalRealAlg

/-- Inversion equivariance of the weighted geometric mean on strictly positive operators:
`(A ♯_t B)⁻¹ = A⁻¹ ♯_t B⁻¹` for `t ∈ [0, 1]`. -/
theorem ringInverse_weightedGeometricMean {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    Ring.inverse (weightedGeometricMean t A B) =
      weightedGeometricMean t (Ring.inverse A) (Ring.inverse B) :=
  ringInverse_weightedGeometricMean_aux ht hA hB

end RealAlgInversion

section BivariateHomogeneity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Bivariate positive `RCLike`-cast homogeneity of the weighted geometric mean:
for `t ∈ [0, 1]`, `0 ≤ a`, `0 ≤ b`, and `0 ≤ A, B`,
`(a • A) ♯_t (b • B) = (a^(1 - t) * b^t) • (A ♯_t B)`. -/
theorem weightedGeometricMean_smul_ofReal {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    weightedGeometricMean t ((a : 𝕜) • A) ((b : 𝕜) • B) =
      ((a ^ (1 - t) * b ^ t : ℝ) : 𝕜) • weightedGeometricMean t A B := by
  have haA := ofReal_smul_nonneg_bc ha hA
  have hbB := ofReal_smul_nonneg_bc hb hB
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [weightedGeometricMean_zero_weight haA hbB, weightedGeometricMean_zero_weight hA hB,
      sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [weightedGeometricMean_one_weight haA hbB, weightedGeometricMean_one_weight hA hB,
      sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
  have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
  rcases eq_or_lt_of_le ha with rfl | ha0
  · rw [RCLike.ofReal_zero, zero_smul, weightedGeometricMean_zero_left ht_oo,
      Real.zero_rpow (sub_pos.mpr ht1).ne', zero_mul, RCLike.ofReal_zero, zero_smul]
  rcases eq_or_lt_of_le hb with rfl | hb0
  · rw [RCLike.ofReal_zero, zero_smul, weightedGeometricMean_zero_right ht_oo,
      Real.zero_rpow ht0.ne', mul_zero, RCLike.ofReal_zero, zero_smul]
  refine eq_of_isSelfAdjoint_of_re_inner_eq (isSelfAdjoint_weightedGeometricMean t _ _)
    ((nonneg_iff_isPositive.mp (ofReal_smul_nonneg_bc (by positivity)
      (weightedGeometricMean_nonneg t A B))).isSelfAdjoint) fun x ↦ ?_
  rw [re_inner_ofReal_smul_bc, re_inner_weightedGeometricMean_eq_integral ht_oo haA hbB x,
    re_inner_weightedGeometricMean_eq_integral ht_oo hA hB x]
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ u ^ (t - 2) *
        RCLike.re ⟪sotParallelSum ((u : 𝕜) • ((a : 𝕜) • A)) ((b : 𝕜) • B) x, x⟫_𝕜)
      (fun u : ℝ ↦ (b : ℝ) * (u ^ (t - 2) *
        RCLike.re ⟪sotParallelSum ((((a / b) * u : ℝ) : 𝕜) • A) B x, x⟫_𝕜))
      (Set.Ioi 0) := fun u (hu : 0 < u) ↦ by
    dsimp only
    have hpar_eq : sotParallelSum ((u : 𝕜) • ((a : 𝕜) • A)) ((b : 𝕜) • B) =
        (b : 𝕜) • sotParallelSum ((((a / b) * u : ℝ) : 𝕜) • A) B := by
      have hc : (u : 𝕜) • ((a : 𝕜) • A) =
          (b : 𝕜) • ((((a / b) * u : ℝ) : 𝕜) • A) := by
        rw [smul_smul, smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
        congr 2; field_simp [hb0.ne']
      rw [hc, sotParallelSum_smul_ofReal hb (ofReal_smul_nonneg_bc (by positivity) hA) hB]
    rw [hpar_eq, re_inner_ofReal_smul_bc]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul]
  let c : ℝ := a / b
  have hc0 : 0 < c := div_pos ha0 hb0
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun v : ℝ ↦ (c⁻¹ * v) ^ (t - 2) * RCLike.re ⟪sotParallelSum ((v : 𝕜) • A) B x, x⟫_𝕜)
    0 hc0
  rw [mul_zero] at hcomp
  have hsub : ∀ v : ℝ, 0 < v →
      (c⁻¹ * (c * v)) ^ (t - 2) * RCLike.re ⟪sotParallelSum (((c * v : ℝ) : 𝕜) • A) B x, x⟫_𝕜 =
        v ^ (t - 2) * RCLike.re ⟪sotParallelSum (((c * v : ℝ) : 𝕜) • A) B x, x⟫_𝕜 := by
    intro v _; rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
  have hint_eq : ∫ u in Set.Ioi (0 : ℝ),
        u ^ (t - 2) * RCLike.re ⟪sotParallelSum (((c * u : ℝ) : 𝕜) • A) B x, x⟫_𝕜 =
      c⁻¹ * ∫ v in Set.Ioi (0 : ℝ),
        (c⁻¹ * v) ^ (t - 2) * RCLike.re ⟪sotParallelSum ((v : 𝕜) • A) B x, x⟫_𝕜 := by
    simp only [smul_eq_mul] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    exact (hsub u hu).symm
  have hfac : Set.EqOn
      (fun v : ℝ ↦ (c⁻¹ * v) ^ (t - 2) * RCLike.re ⟪sotParallelSum ((v : 𝕜) • A) B x, x⟫_𝕜)
      (fun v : ℝ ↦ (c⁻¹ ^ (t - 2)) *
        (v ^ (t - 2) * RCLike.re ⟪sotParallelSum ((v : 𝕜) • A) B x, x⟫_𝕜))
      (Set.Ioi 0) := fun v (hv : 0 < v) ↦ by
    dsimp only; rw [Real.mul_rpow (inv_nonneg.mpr hc0.le) hv.le]; ring
  rw [hint_eq, setIntegral_congr_fun measurableSet_Ioi hfac, MeasureTheory.integral_const_mul]
  have hcoeff : b * (c⁻¹ * c⁻¹ ^ (t - 2)) = a ^ (1 - t) * b ^ t := by
    have hrpow : c⁻¹ * c⁻¹ ^ (t - 2) = c ^ (1 - t) := by
      rw [Real.inv_rpow hc0.le, ← Real.rpow_neg hc0.le, ← Real.rpow_neg_one c,
        ← Real.rpow_add hc0]
      congr 1; ring
    rw [hrpow, show c = a / b from rfl, Real.div_rpow ha0.le hb0.le]
    have hdiv : b / b ^ (1 - t) = b ^ t := by
      conv_lhs => arg 1; rw [← Real.rpow_one b]
      rw [← Real.rpow_sub hb0, sub_sub_cancel]
    calc b * (a ^ (1 - t) / b ^ (1 - t))
        = a ^ (1 - t) * (b / b ^ (1 - t)) := by ring
      _ = a ^ (1 - t) * b ^ t := by rw [hdiv]
  calc (Real.sin (Real.pi * t) / Real.pi) *
        (b * (c⁻¹ * (c⁻¹ ^ (t - 2) * ∫ v in Set.Ioi (0 : ℝ),
          v ^ (t - 2) * RCLike.re ⟪sotParallelSum ((v : 𝕜) • A) B x, x⟫_𝕜)))
      = (b * (c⁻¹ * c⁻¹ ^ (t - 2))) * ((Real.sin (Real.pi * t) / Real.pi) *
          ∫ v in Set.Ioi (0 : ℝ),
            v ^ (t - 2) * RCLike.re ⟪sotParallelSum ((v : 𝕜) • A) B x, x⟫_𝕜) := by ring
    _ = (a ^ (1 - t) * b ^ t) * ((Real.sin (Real.pi * t) / Real.pi) *
          ∫ v in Set.Ioi (0 : ℝ),
            v ^ (t - 2) * RCLike.re ⟪sotParallelSum ((v : 𝕜) • A) B x, x⟫_𝕜) := by
          rw [hcoeff]

/-- Bivariate positive `RCLike`-cast homogeneity of `opGeometricMean`:
`(a • A) ♯ (b • B) = √(a * b) • (A ♯ B)`. -/
theorem opGeometricMean_smul_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    opGeometricMean ((a : 𝕜) • A) ((b : 𝕜) • B) =
      ((Real.sqrt (a * b) : ℝ) : 𝕜) • opGeometricMean A B := by
  rw [opGeometricMean_def, weightedGeometricMean_smul_ofReal (by norm_num) ha hb hA hB,
    opGeometricMean_def]
  have hcoeff : a ^ (1 - (2⁻¹ : ℝ)) * b ^ (2⁻¹ : ℝ) = Real.sqrt (a * b) := by
    rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ← Real.mul_rpow ha hb,
      ← one_div, Real.sqrt_eq_rpow]
  rw [hcoeff]

/-- Bivariate positive real homogeneity of `weightedGeometricMean` over an `ℝ`-algebra. -/
theorem weightedGeometricMean_smul [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    weightedGeometricMean t (a • A) (b • B) =
      (a ^ (1 - t) * b ^ t) • weightedGeometricMean t A B := by
  rw [real_smul_eq_coe_smul a A, real_smul_eq_coe_smul b B,
    real_smul_eq_coe_smul (a ^ (1 - t) * b ^ t) (weightedGeometricMean t A B)]
  exact weightedGeometricMean_smul_ofReal ht ha hb hA hB

/-- Bivariate positive real homogeneity of `opGeometricMean` over an `ℝ`-algebra. -/
theorem opGeometricMean_smul [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    opGeometricMean (a • A) (b • B) = Real.sqrt (a * b) • opGeometricMean A B := by
  rw [real_smul_eq_coe_smul a A, real_smul_eq_coe_smul b B,
    real_smul_eq_coe_smul (Real.sqrt (a * b)) (opGeometricMean A B)]
  exact opGeometricMean_smul_ofReal ha hb hA hB

end BivariateHomogeneity

section TransformerAndVigier

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Rectangular transformer inequality** for the weighted geometric mean:
`C† ∘L (A ♯_t B) ∘L C ≤ (C† ∘L A ∘L C) ♯_t (C† ∘L B ∘L C)` for `0 ≤ A`, `0 ≤ B`, `t ∈ [0, 1]`. -/
theorem comp_weightedGeometricMean_comp_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {A B : E₂ →L[𝕜] E₂} (hA : 0 ≤ A) (hB : 0 ≤ B) (C : E₁ →L[𝕜] E₂) :
    C† ∘L weightedGeometricMean t A B ∘L C ≤
      weightedGeometricMean t (C† ∘L A ∘L C) (C† ∘L B ∘L C) := by
  have hCAC := conj_nonneg_bc C hA
  have hCBC := conj_nonneg_bc C hB
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [weightedGeometricMean_zero_weight hA hB, weightedGeometricMean_zero_weight hCAC hCBC]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [weightedGeometricMean_one_weight hA hB, weightedGeometricMean_one_weight hCAC hCBC]
  have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have hlhs_sa : IsSelfAdjoint (C† ∘L weightedGeometricMean t A B ∘L C) :=
    (nonneg_iff_isPositive.mp (conj_nonneg_bc C (weightedGeometricMean_nonneg t A B))).isSelfAdjoint
  refine le_of_isSelfAdjoint_of_re_inner_le hlhs_sa
    (isSelfAdjoint_weightedGeometricMean t _ _) fun x ↦ ?_
  have hre_lhs : RCLike.re ⟪(C† ∘L weightedGeometricMean t A B ∘L C) x, x⟫_𝕜 =
      RCLike.re ⟪weightedGeometricMean t A B (C x), C x⟫_𝕜 := by
    rw [comp_apply, comp_apply, adjoint_inner_left]
  rw [hre_lhs, re_inner_weightedGeometricMean_eq_integral ht_oo hA hB (C x),
    re_inner_weightedGeometricMean_eq_integral ht_oo hCAC hCBC x]
  have hsin : 0 ≤ Real.sin (Real.pi * t) / Real.pi := by
    have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos])
    positivity
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrableOn_rpow_mul_re_inner_sotParallelSum hA hB ht_oo (C x))
    (integrableOn_rpow_mul_re_inner_sotParallelSum hCAC hCBC ht_oo x) measurableSet_Ioi
    fun u (hu : 0 < u) ↦ mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu.le _)) hsin
  have htr := comp_sotParallelSum_comp_le (ofReal_smul_nonneg_bc hu.le hA) hB C
  rw [show C† ∘L ((u : 𝕜) • A) ∘L C = (u : 𝕜) • (C† ∘L A ∘L C) by
    rw [smul_comp, comp_smul]] at htr
  simpa only [comp_apply, adjoint_inner_left] using re_inner_le_of_le htr x

/-- **Rectangular transformer inequality** for the symmetric operator geometric mean. -/
theorem comp_opGeometricMean_comp_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {A B : E₂ →L[𝕜] E₂} (hA : 0 ≤ A) (hB : 0 ≤ B) (C : E₁ →L[𝕜] E₂) :
    C† ∘L opGeometricMean A B ∘L C ≤ opGeometricMean (C† ∘L A ∘L C) (C† ∘L B ∘L C) := by
  simp only [opGeometricMean_def]
  exact comp_weightedGeometricMean_comp_le (by norm_num) hA hB C

/-- **Downward strong-operator continuity** of `weightedGeometricMean t` (`t ∈ [0, 1]`) along
antitone sequences bounded below in the positive cone. -/
theorem weightedGeometricMean_tendsto_pointwise_of_antitone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : ℕ → E →L[𝕜] E} {A₀ B₀ : E →L[𝕜] E} (hAanti : Antitone A) (hBanti : Antitone B)
    (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (hAA₀ : ∀ n, A₀ ≤ A n) (hBB₀ : ∀ n, B₀ ≤ B n)
    (hAlim : ∀ x : E, Filter.Tendsto (fun n ↦ A n x) Filter.atTop (nhds (A₀ x)))
    (hBlim : ∀ x : E, Filter.Tendsto (fun n ↦ B n x) Filter.atTop (nhds (B₀ x))) (x : E) :
    Filter.Tendsto (fun n ↦ weightedGeometricMean t (A n) (B n) x)
      Filter.atTop (nhds (weightedGeometricMean t A₀ B₀ x)) := by
  have hAn : ∀ n, 0 ≤ A n := fun n ↦ hA₀.trans (hAA₀ n)
  have hBn : ∀ n, 0 ≤ B n := fun n ↦ hB₀.trans (hBB₀ n)
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa only [weightedGeometricMean_zero_weight (hAn _) (hBn _),
      weightedGeometricMean_zero_weight hA₀ hB₀] using hAlim x
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simpa only [weightedGeometricMean_one_weight (hAn _) (hBn _),
      weightedGeometricMean_one_weight hA₀ hB₀] using hBlim x
  have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have hManti : Antitone (fun n ↦ weightedGeometricMean t (A n) (B n)) := fun m n hmn ↦
    weightedGeometricMean_mono ht (hAn n) (hBn n) (hAanti hmn) (hBanti hmn)
  have hMbdd : ∀ n, weightedGeometricMean t A₀ B₀ ≤ weightedGeometricMean t (A n) (B n) :=
    fun n ↦ weightedGeometricMean_mono ht hA₀ hB₀ (hAA₀ n) (hBB₀ n)
  obtain ⟨L, ⟨hLsa, hLlim, _⟩, _⟩ := exists_tendsto_pointwise_of_antitone hManti
    (isSelfAdjoint_weightedGeometricMean t A₀ B₀) hMbdd
  suffices hLeq : L = weightedGeometricMean t A₀ B₀ from hLeq ▸ hLlim x
  refine eq_of_isSelfAdjoint_of_re_inner_eq hLsa (isSelfAdjoint_weightedGeometricMean t A₀ B₀)
    fun y ↦ ?_
  have hre_L : Filter.Tendsto
      (fun n : ℕ ↦ RCLike.re ⟪weightedGeometricMean t (A n) (B n) y, y⟫_𝕜)
      Filter.atTop (nhds (RCLike.re ⟪L y, y⟫_𝕜)) :=
    RCLike.reCLM.continuous.continuousAt.tendsto.comp
      ((continuous_inner.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
        (hLlim y))
  let f : ℕ → ℝ → ℝ := fun n u ↦
    u ^ (t - 2) * RCLike.re ⟪sotParallelSum ((u : 𝕜) • A n) (B n) y, y⟫_𝕜
  let bound : ℝ → ℝ := fun u ↦
    u ^ (t - 2) * RCLike.re ⟪sotParallelSum ((u : 𝕜) • A 0) (B 0) y, y⟫_𝕜
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Set.Ioi 0)) := fun n ↦
    ((continuousOn_id.rpow_const fun _ (hu : 0 < _) ↦ Or.inl hu.ne').mul
      (continuousOn_re_inner_sotParallelSum_smul (hAn n) (hBn n) y)).aestronglyMeasurable
      measurableSet_Ioi
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    integrableOn_rpow_mul_re_inner_sotParallelSum (hAn 0) (hBn 0) ht_oo y
  have hbound_le : ∀ n : ℕ, ∀ᵐ u ∂volume.restrict (Set.Ioi 0), ‖f n u‖ ≤ bound u := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hfn_nn : 0 ≤ f n u := mul_nonneg (Real.rpow_nonneg hu.le _)
      ((nonneg_iff_isPositive.mp (sotParallelSum_nonneg _ _)).re_inner_nonneg_left y)
    rw [Real.norm_of_nonneg hfn_nn]
    exact mul_le_mul_of_nonneg_left (re_inner_le_of_le (sotParallelSum_mono
      (ofReal_smul_nonneg_bc hu.le (hAn n)) (hBn n)
      (ofReal_smul_le_of_le_bc hu.le (hAanti (Nat.zero_le n)))
      (hBanti (Nat.zero_le n))) y) (Real.rpow_nonneg hu.le _)
  have hf_lim : ∀ᵐ u ∂volume.restrict (Set.Ioi 0), Filter.Tendsto (fun n ↦ f n u) Filter.atTop
      (nhds (u ^ (t - 2) * RCLike.re ⟪sotParallelSum ((u : 𝕜) • A₀) B₀ y, y⟫_𝕜)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hpar_lim := sotParallelSum_tendsto_pointwise_of_antitone
      (fun _ _ hij ↦ ofReal_smul_le_of_le_bc hu.le (hAanti hij)) hBanti
      (ofReal_smul_nonneg_bc hu.le hA₀) hB₀
      (fun n ↦ ofReal_smul_le_of_le_bc hu.le (hAA₀ n)) hBB₀
      (fun z ↦ by simpa only [smul_apply] using (hAlim z).const_smul (u : 𝕜)) hBlim y
    exact (RCLike.reCLM.continuous.continuousAt.tendsto.comp
      ((continuous_inner.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
        hpar_lim)).const_mul _
  have hint_lim := MeasureTheory.tendsto_integral_of_dominated_convergence bound hf_meas hbound_int
    hbound_le hf_lim
  have hre_lim : Filter.Tendsto
      (fun n : ℕ ↦ RCLike.re ⟪weightedGeometricMean t (A n) (B n) y, y⟫_𝕜)
      Filter.atTop (nhds (RCLike.re ⟪weightedGeometricMean t A₀ B₀ y, y⟫_𝕜)) := by
    rw [re_inner_weightedGeometricMean_eq_integral ht_oo hA₀ hB₀ y]
    refine (hint_lim.const_mul _).congr fun n ↦ ?_
    exact (re_inner_weightedGeometricMean_eq_integral ht_oo (hAn n) (hBn n) y).symm
  exact tendsto_nhds_unique hre_L hre_lim

/-- Downward strong-operator continuity of `opGeometricMean`. -/
theorem opGeometricMean_tendsto_pointwise_of_antitone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {A B : ℕ → E →L[𝕜] E} {A₀ B₀ : E →L[𝕜] E}
    (hAanti : Antitone A) (hBanti : Antitone B) (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀)
    (hAA₀ : ∀ n, A₀ ≤ A n) (hBB₀ : ∀ n, B₀ ≤ B n)
    (hAlim : ∀ x : E, Filter.Tendsto (fun n ↦ A n x) Filter.atTop (nhds (A₀ x)))
    (hBlim : ∀ x : E, Filter.Tendsto (fun n ↦ B n x) Filter.atTop (nhds (B₀ x))) (x : E) :
    Filter.Tendsto (fun n ↦ opGeometricMean (A n) (B n) x)
      Filter.atTop (nhds (opGeometricMean A₀ B₀ x)) := by
  simp only [opGeometricMean_def]
  exact weightedGeometricMean_tendsto_pointwise_of_antitone (by norm_num) hAanti hBanti hA₀ hB₀ hAA₀
    hBB₀ hAlim hBlim x

end TransformerAndVigier

/-! ### Part B: Bundled Kubo–Ando Operator Mean Instances and Consequences -/

section BundledMeans

universe v u

variable {𝕜 : Type u} [RCLike 𝕜]

/-- The weighted operator geometric mean `weightedGeometricMean t` (`t ∈ [0, 1]`) bundled as a
Kubo–Ando operator mean. -/
def weightedGeometricMeanOfIcc (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : KuboAndoMean.{v, u} 𝕜 where
  op A B := weightedGeometricMean t A B
  op_nonneg _ _ := weightedGeometricMean_nonneg t _ _
  mono hA₁ hB₁ hA hB := weightedGeometricMean_mono ht hA₁ hB₁ hA hB
  transformer_le {_ _} _ _ _ _ _ _ C {_ _} hA hB :=
    comp_weightedGeometricMean_comp_le ht hA hB C
  tendsto_of_antitone hAa hBa hA₀ hB₀ hAA₀ hBB₀ hAlim hBlim x :=
    weightedGeometricMean_tendsto_pointwise_of_antitone ht hAa hBa hA₀ hB₀ hAA₀ hBB₀
      hAlim hBlim x
  op_one := weightedGeometricMean_self ht (nonneg_iff_isPositive.mpr isPositive_one)

/-- Definitional equation for `weightedGeometricMeanOfIcc`. -/
theorem weightedGeometricMeanOfIcc_def (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    (weightedGeometricMeanOfIcc.{v, u} (𝕜 := 𝕜) t ht).op (E := E) = weightedGeometricMean t := by
  rfl

/-- Evaluation of `weightedGeometricMeanOfIcc.op` is `weightedGeometricMean`. -/
@[simp]
theorem weightedGeometricMeanOfIcc_op (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (A B : E →L[𝕜] E) :
    (weightedGeometricMeanOfIcc.{v, u} (𝕜 := 𝕜) t ht).op A B = weightedGeometricMean t A B := by
  rfl

/-- The symmetric operator geometric mean `opGeometricMean` bundled as a Kubo–Ando operator mean.
-/
def opGeometricMeanOfRCLike : KuboAndoMean.{v, u} 𝕜 :=
  weightedGeometricMeanOfIcc (2⁻¹ : ℝ) (by norm_num)

/-- Definitional equation for `opGeometricMeanOfRCLike`. -/
theorem opGeometricMeanOfRCLike_def {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    (opGeometricMeanOfRCLike.{v, u} (𝕜 := 𝕜)).op (E := E) = opGeometricMean := by
  rw [opGeometricMeanOfRCLike, weightedGeometricMeanOfIcc_def]
  funext A B
  exact (opGeometricMean_def A B).symm

/-- Evaluation of `opGeometricMeanOfRCLike.op` is `opGeometricMean`. -/
@[simp]
theorem opGeometricMeanOfRCLike_op {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (A B : E →L[𝕜] E) :
    (opGeometricMeanOfRCLike.{v, u} (𝕜 := 𝕜)).op A B = opGeometricMean A B := by
  rw [opGeometricMeanOfRCLike, weightedGeometricMeanOfIcc_op, opGeometricMean_def]

/-- `opGeometricMeanOfRCLike` is a symmetric Kubo–Ando operator mean. -/
theorem isSymmetric_opGeometricMeanOfRCLike :
    (opGeometricMeanOfRCLike.{v, u} (𝕜 := 𝕜)).IsSymmetric :=
  (KuboAndoMean.isSymmetric_def _).mpr fun {_} _ _ _ {A B} _ _ ↦ by
    simp only [opGeometricMeanOfRCLike_op, opGeometricMean_comm]

/-- On a nontrivial Hilbert space `E`, `weightedGeometricMeanOfIcc t ht` is symmetric iff
`t = 2⁻¹`. -/
theorem isSymmetric_weightedGeometricMeanOfIcc_iff {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Nontrivial E]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (weightedGeometricMeanOfIcc.{v, u} (𝕜 := 𝕜) t ht).IsSymmetric ↔ t = 2⁻¹ := by
  refine ⟨fun hsym ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (0 : E →L[𝕜] E) ≤ 1 := nonneg_iff_isPositive.mpr isPositive_one
    have h2 : (0 : E →L[𝕜] E) ≤ ((2 : ℝ) : 𝕜) • (1 : E →L[𝕜] E) :=
      ofReal_smul_nonneg_bc (by norm_num) h1
    have heq := hsym.op_comm h1 h2
    simp only [weightedGeometricMeanOfIcc_op] at heq
    have hL : weightedGeometricMean t (1 : E →L[𝕜] E) (((2 : ℝ) : 𝕜) • 1) =
        ((2 ^ t : ℝ) : 𝕜) • (1 : E →L[𝕜] E) := by
      have hsc := weightedGeometricMean_smul_ofReal ht (zero_le_one : (0 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) ≤ 2) h1 h1
      simp only [RCLike.ofReal_one, one_smul, weightedGeometricMean_self ht h1] at hsc
      rwa [Real.one_rpow, one_mul] at hsc
    have hR : weightedGeometricMean t (((2 : ℝ) : 𝕜) • (1 : E →L[𝕜] E)) 1 =
        ((2 ^ (1 - t) : ℝ) : 𝕜) • (1 : E →L[𝕜] E) := by
      have hsc := weightedGeometricMean_smul_ofReal ht (by norm_num : (0 : ℝ) ≤ 2)
        (zero_le_one : (0 : ℝ) ≤ 1) h1 h1
      simp only [RCLike.ofReal_one, one_smul, weightedGeometricMean_self ht h1] at hsc
      rwa [Real.one_rpow, mul_one] at hsc
    rw [hL, hR] at heq
    have hexp := Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      |>.mp (ofReal_eq_of_smul_one_eq_bc heq)
    linarith
  · subst h
    exact (KuboAndoMean.isSymmetric_def _).mpr fun {_} _ _ _ {A B} _ _ ↦ by
      simp only [weightedGeometricMeanOfIcc_op, ← opGeometricMean_def, opGeometricMean_comm]

section MeanCorollaries

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **Joint superadditivity** of the weighted operator geometric mean:
`(A₁ ♯_t B₁) + (A₂ ♯_t B₂) ≤ (A₁ + A₂) ♯_t (B₁ + B₂)` for `t ∈ [0, 1]`. -/
theorem weightedGeometricMean_add_weightedGeometricMean_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A₁ B₁ A₂ B₂ : E →L[𝕜] E} (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) :
    weightedGeometricMean t A₁ B₁ + weightedGeometricMean t A₂ B₂ ≤
      weightedGeometricMean t (A₁ + A₂) (B₁ + B₂) :=
  (weightedGeometricMeanOfIcc.{v, u} t ht).op_add_op_le hA₁ hB₁ hA₂ hB₂

/-- **Joint operator concavity** of the weighted operator geometric mean on the positive cone. -/
theorem concave_weightedGeometricMean {t w : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) {A₁ B₁ A₂ B₂ : E →L[𝕜] E}
    (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) :
    ((1 - w : ℝ) : 𝕜) • weightedGeometricMean t A₁ B₁ +
        (w : 𝕜) • weightedGeometricMean t A₂ B₂ ≤
      weightedGeometricMean t (((1 - w : ℝ) : 𝕜) • A₁ + (w : 𝕜) • A₂)
        (((1 - w : ℝ) : 𝕜) • B₁ + (w : 𝕜) • B₂) :=
  (weightedGeometricMeanOfIcc.{v, u} t ht).concave_op hw hA₁ hB₁ hA₂ hB₂

/-- **Harmonic–geometric mean inequality**: `A ! B ≤ A ♯ B` for `0 ≤ A` and `0 ≤ B`. -/
theorem harmonicMean_le_opGeometricMean {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    harmonicMean A B ≤ opGeometricMean A B := by
  simpa only [opGeometricMeanOfRCLike_op] using
    (opGeometricMeanOfRCLike.{v, u} (𝕜 := 𝕜)).harmonicMean_le_op_of_isSymmetric
      isSymmetric_opGeometricMeanOfRCLike hA hB

/-- **Geometric–arithmetic mean inequality**: `A ♯ B ≤ (A + B) / 2` for `0 ≤ A` and `0 ≤ B`. -/
theorem opGeometricMean_le_weightedArithmeticMean_half {A B : E →L[𝕜] E}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    opGeometricMean A B ≤ weightedArithmeticMean (2⁻¹ : ℝ) A B := by
  simpa only [opGeometricMeanOfRCLike_op] using
    (opGeometricMeanOfRCLike.{v, u} (𝕜 := 𝕜)).op_le_weightedArithmeticMean_half_of_isSymmetric
      isSymmetric_opGeometricMeanOfRCLike hA hB

end MeanCorollaries

end BundledMeans

/-! ### Part C: Ando Block Positivity, Two-Sided Sandwich, and Block Extremality -/

section AndoBlockTheorems

variable {𝕜 : Type*} [RCLike 𝕜]

section LocalRealAlgBlock

attribute [local instance] realAlgebra realIsScalarTower

private lemma blockOp_adjoint_weightedGeometricMean_nonneg_sp
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A₁ A₂ : E₁ →L[𝕜] E₁} {B₁ B₂ : E₂ →L[𝕜] E₂} {C : E₂ →L[𝕜] E₁}
    (hB₁ : IsStrictlyPositive B₁) (hB₂ : IsStrictlyPositive B₂)
    (h1 : 0 ≤ blockOp A₁ C (C†) B₁) (h2 : 0 ≤ blockOp A₂ C (C†) B₂) :
    0 ≤ blockOp (weightedGeometricMean t A₁ A₂) C (C†) (weightedGeometricMean t B₁ B₂) := by
  have hS1 := ((blockOp_nonneg_iff_comp_ringInverse_comp_le_of_isStrictlyPositive_right
    A₁ hB₁ C).mp h1).2
  have hS2 := ((blockOp_nonneg_iff_comp_ringInverse_comp_le_of_isStrictlyPositive_right
    A₂ hB₂ C).mp h2).2
  have hB₁inv : 0 ≤ Ring.inverse B₁ := hB₁.ringInverse.nonneg
  have hB₂inv : 0 ≤ Ring.inverse B₂ := hB₂.ringInverse.nonneg
  have htr : C ∘L weightedGeometricMean t (Ring.inverse B₁) (Ring.inverse B₂) ∘L C† ≤
      weightedGeometricMean t A₁ A₂ := by
    have htr0 := comp_weightedGeometricMean_comp_le ht hB₁inv hB₂inv (C†)
    rw [adjoint_adjoint] at htr0
    exact htr0.trans (weightedGeometricMean_mono ht
      (by simpa only [adjoint_adjoint] using conj_nonneg_bc (C†) hB₁inv)
      (by simpa only [adjoint_adjoint] using conj_nonneg_bc (C†) hB₂inv) hS1 hS2)
  rw [← ringInverse_weightedGeometricMean ht hB₁ hB₂] at htr
  exact (blockOp_nonneg_iff_comp_ringInverse_comp_le_of_isStrictlyPositive_right
    (weightedGeometricMean t A₁ A₂) (isStrictlyPositive_weightedGeometricMean ht hB₁ hB₂) C).mpr
    ⟨isSelfAdjoint_weightedGeometricMean t A₁ A₂, htr⟩

private lemma blockOp_opGeometricMean_nonneg_self_pert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    0 ≤ blockOp (A + (ε : 𝕜) • 1) (opGeometricMean (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1))
      ((opGeometricMean (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1))†) (B + (ε : 𝕜) • 1) := by
  have hAε := isStrictlyPositive_add_eps_bc hA hε
  have hBε := isStrictlyPositive_add_eps_bc hB hε
  have hMsa := isSelfAdjoint_opGeometricMean (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) (B + (ε : 𝕜) • 1)
  refine (blockOp_nonneg_iff_comp_ringInverse_comp_le_of_isStrictlyPositive_right
    (A + (ε : 𝕜) • 1) hBε (opGeometricMean (A + (ε : 𝕜) • 1) (B + (ε : 𝕜) • 1))).mpr
    ⟨hAε.nonneg.isSelfAdjoint, ?_⟩
  rw [hMsa.adjoint_eq, comp_opGeometricMean_comp_ringInverse_self_aux hAε hBε]

end LocalRealAlgBlock

/-- **Ando weighted block-positivity preservation** (adjoint-below form):
if `0 ≤ blockOp Aᵢ C C† Bᵢ` for `i = 1, 2` and `t ∈ [0, 1]`, then
`0 ≤ blockOp (A₁ ♯_t A₂) C C† (B₁ ♯_t B₂)`. -/
theorem blockOp_adjoint_weightedGeometricMean_nonneg
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A₁ A₂ : E₁ →L[𝕜] E₁} {B₁ B₂ : E₂ →L[𝕜] E₂} {C : E₂ →L[𝕜] E₁}
    (h1 : 0 ≤ blockOp A₁ C (C†) B₁) (h2 : 0 ≤ blockOp A₂ C (C†) B₂) :
    0 ≤ blockOp (weightedGeometricMean t A₁ A₂) C (C†) (weightedGeometricMean t B₁ B₂) := by
  have hA₁ := nonneg_left_of_blockOp_adjoint_nonneg h1
  have hB₁ := nonneg_right_of_blockOp_adjoint_nonneg h1
  have hA₂ := nonneg_left_of_blockOp_adjoint_nonneg h2
  have hB₂ := nonneg_right_of_blockOp_adjoint_nonneg h2
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hpert : ∀ ε : ℝ, 0 < ε →
      0 ≤ blockOp (weightedGeometricMean t (A₁ + (ε : 𝕜) • 1) (A₂ + (ε : 𝕜) • 1)) C (C†)
        (weightedGeometricMean t (B₁ + (ε : 𝕜) • 1) (B₂ + (ε : 𝕜) • 1)) := fun ε hε ↦ by
    have hshift {X₁ : E₁ →L[𝕜] E₁} {X₂ : E₂ →L[𝕜] E₂} (hX : 0 ≤ blockOp X₁ C (C†) X₂) :
        0 ≤ blockOp (X₁ + (ε : 𝕜) • 1) C (C†) (X₂ + (ε : 𝕜) • 1) := by
      have hpos : 0 ≤ blockOp ((ε : 𝕜) • (1 : E₁ →L[𝕜] E₁)) 0 0
          ((ε : 𝕜) • (1 : E₂ →L[𝕜] E₂)) := by
        rw [show (0 : E₂ →L[𝕜] E₁) = (0 : E₁ →L[𝕜] E₂)† by rw [map_zero]]
        exact (blockOp_nonneg_iff_norm_inner_sq_le
          (isStrictlyPositive_ofReal_smul_one_bc hε).nonneg
          (isStrictlyPositive_ofReal_smul_one_bc hε).nonneg 0).mpr fun x y ↦ by
          simp only [zero_apply, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          exact mul_nonneg (nonneg_iff_isPositive.mp
            (isStrictlyPositive_ofReal_smul_one_bc hε).nonneg |>.re_inner_nonneg_left x)
            (nonneg_iff_isPositive.mp
              (isStrictlyPositive_ofReal_smul_one_bc hε).nonneg |>.re_inner_nonneg_left y)
      rw [show blockOp (X₁ + (ε : 𝕜) • 1) C (C†) (X₂ + (ε : 𝕜) • 1) =
          blockOp X₁ C (C†) X₂ + blockOp ((ε : 𝕜) • 1) 0 0 ((ε : 𝕜) • 1) by
        rw [← blockOp_add, add_zero, add_zero]]
      exact add_nonneg hX hpos
    exact blockOp_adjoint_weightedGeometricMean_nonneg_sp ht
      (isStrictlyPositive_add_eps_bc hB₁ hε) (isStrictlyPositive_add_eps_bc hB₂ hε)
      (hshift h1) (hshift h2)
  exact blockOp_adjoint_nonneg_of_tendsto_pointwise (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (Filter.mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ hpert ε hε)
    (tendsto_weightedGeometricMean_add_smul_nhdsGT ht hA₁ hA₂)
    (tendsto_weightedGeometricMean_add_smul_nhdsGT ht hB₁ hB₂)
    (fun _ ↦ tendsto_const_nhds)

/-- Ando block-positivity preservation for `opGeometricMean` (adjoint-below form). -/
theorem blockOp_adjoint_opGeometricMean_nonneg
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {A₁ A₂ : E₁ →L[𝕜] E₁} {B₁ B₂ : E₂ →L[𝕜] E₂} {C : E₂ →L[𝕜] E₁}
    (h1 : 0 ≤ blockOp A₁ C (C†) B₁) (h2 : 0 ≤ blockOp A₂ C (C†) B₂) :
    0 ≤ blockOp (opGeometricMean A₁ A₂) C (C†) (opGeometricMean B₁ B₂) := by
  simp only [opGeometricMean_def]
  exact blockOp_adjoint_weightedGeometricMean_nonneg (by norm_num) h1 h2

/-- **Ando weighted block-positivity preservation** (standard `blockOp A (C†) C B` form):
if `0 ≤ blockOp Aᵢ (C†) C Bᵢ` for `i = 1, 2` and `t ∈ [0, 1]`, then
`0 ≤ blockOp (A₁ ♯_t A₂) (C†) C (B₁ ♯_t B₂)`. -/
theorem blockOp_weightedGeometricMean_nonneg
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A₁ A₂ : E₁ →L[𝕜] E₁} {B₁ B₂ : E₂ →L[𝕜] E₂} {C : E₁ →L[𝕜] E₂}
    (h1 : 0 ≤ blockOp A₁ (C†) C B₁) (h2 : 0 ≤ blockOp A₂ (C†) C B₂) :
    0 ≤ blockOp (weightedGeometricMean t A₁ A₂) (C†) C (weightedGeometricMean t B₁ B₂) := by
  have h1' : 0 ≤ blockOp A₁ (C†) ((C†)†) B₁ := by simpa only [adjoint_adjoint] using h1
  have h2' : 0 ≤ blockOp A₂ (C†) ((C†)†) B₂ := by simpa only [adjoint_adjoint] using h2
  simpa only [adjoint_adjoint] using blockOp_adjoint_weightedGeometricMean_nonneg ht h1' h2'

/-- Ando block-positivity preservation for `opGeometricMean` (`blockOp A (C†) C B` form). -/
theorem blockOp_opGeometricMean_nonneg
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {A₁ A₂ : E₁ →L[𝕜] E₁} {B₁ B₂ : E₂ →L[𝕜] E₂} {C : E₁ →L[𝕜] E₂}
    (h1 : 0 ≤ blockOp A₁ (C†) C B₁) (h2 : 0 ≤ blockOp A₂ (C†) C B₂) :
    0 ≤ blockOp (opGeometricMean A₁ A₂) (C†) C (opGeometricMean B₁ B₂) := by
  simp only [opGeometricMean_def]
  exact blockOp_weightedGeometricMean_nonneg (by norm_num) h1 h2

/-- **Weighted geometric-mean two-sided Loewner sandwich**: if `X` is self-adjoint and
`± X ≤ A`, `± X ≤ B`, then `± X ≤ A ♯_t B` for every `t ∈ [0, 1]`. -/
theorem neg_le_and_le_weightedGeometricMean_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B X : E →L[𝕜] E} (hX : IsSelfAdjoint X) (hnegA : -A ≤ X) (hA : X ≤ A)
    (hnegB : -B ≤ X) (hB : X ≤ B) :
    -weightedGeometricMean t A B ≤ X ∧ X ≤ weightedGeometricMean t A B := by
  have hAnn : 0 ≤ A := by
    have h1 : 0 ≤ A - X := nonneg_iff_isPositive.mpr (le_def.mp hA)
    have h2 : 0 ≤ X + A :=
      nonneg_iff_isPositive.mpr (by rwa [le_def, sub_neg_eq_add] at hnegA)
    have heq : (2 : 𝕜) • A = (A - X) + (X + A) := by rw [two_smul]; abel
    have h2A : 0 ≤ (2 : 𝕜) • A := heq ▸ add_nonneg h1 h2
    have hinv := ofReal_smul_nonneg_bc (by norm_num : (0 : ℝ) ≤ 2⁻¹) h2A
    rwa [smul_smul, ← RCLike.ofReal_ofNat (K := 𝕜) 2, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ (two_ne_zero' ℝ), RCLike.ofReal_one, one_smul] at hinv
  have hBnn : 0 ≤ B := by
    have h1 : 0 ≤ B - X := nonneg_iff_isPositive.mpr (le_def.mp hB)
    have h2 : 0 ≤ X + B :=
      nonneg_iff_isPositive.mpr (by rwa [le_def, sub_neg_eq_add] at hnegB)
    have heq : (2 : 𝕜) • B = (B - X) + (X + B) := by rw [two_smul]; abel
    have h2B : 0 ≤ (2 : 𝕜) • B := heq ▸ add_nonneg h1 h2
    have hinv := ofReal_smul_nonneg_bc (by norm_num : (0 : ℝ) ≤ 2⁻¹) h2B
    rwa [smul_smul, ← RCLike.ofReal_ofNat (K := 𝕜) 2, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ (two_ne_zero' ℝ), RCLike.ofReal_one, one_smul] at hinv
  have hAsa := (nonneg_iff_isPositive.mp hAnn).isSelfAdjoint
  have hBsa := (nonneg_iff_isPositive.mp hBnn).isSelfAdjoint
  have hblkA : 0 ≤ blockOp A (X†) X A := by
    rw [hX.adjoint_eq]; exact (neg_le_and_le_iff_blockOp_nonneg hAsa hX).mp ⟨hnegA, hA⟩
  have hblkB : 0 ≤ blockOp B (X†) X B := by
    rw [hX.adjoint_eq]; exact (neg_le_and_le_iff_blockOp_nonneg hBsa hX).mp ⟨hnegB, hB⟩
  have hblkM := blockOp_weightedGeometricMean_nonneg ht hblkA hblkB
  rw [hX.adjoint_eq] at hblkM
  exact (neg_le_and_le_iff_blockOp_nonneg (isSelfAdjoint_weightedGeometricMean t A B) hX).mpr hblkM

/-- **Canonical positivity of the geometric-mean block**: for `0 ≤ A` and `0 ≤ B`,
`0 ≤ blockOp A (A ♯ B) (A ♯ B) B`. -/
theorem blockOp_opGeometricMean_nonneg_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ blockOp A (opGeometricMean A B) (opGeometricMean A B) B := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hAlim : ∀ x : E, Filter.Tendsto (fun ε : ℝ ↦ (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x)) := fun x ↦ by
    have hc : Continuous (fun ε : ℝ ↦ (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) x) := by fun_prop
    simpa only [RCLike.ofReal_zero, zero_smul, add_apply, zero_apply, add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hBlim : ∀ x : E, Filter.Tendsto (fun ε : ℝ ↦ (B + (ε : 𝕜) • (1 : E →L[𝕜] E)) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (B x)) := fun x ↦ by
    have hc : Continuous (fun ε : ℝ ↦ (B + (ε : 𝕜) • (1 : E →L[𝕜] E)) x) := by fun_prop
    simpa only [RCLike.ofReal_zero, zero_smul, add_apply, zero_apply, add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hMlim : ∀ x : E, Filter.Tendsto
      (fun ε : ℝ ↦ opGeometricMean (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) (B + (ε : 𝕜) • 1) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (opGeometricMean A B x)) := fun x ↦ by
    simp only [opGeometricMean_def]
    exact tendsto_weightedGeometricMean_add_smul_nhdsGT (by norm_num) hA hB x
  have hlim := blockOp_adjoint_nonneg_of_tendsto_pointwise
    (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (Filter.mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      blockOp_opGeometricMean_nonneg_self_pert hA hB hε)
    hAlim hBlim hMlim
  rwa [(isSelfAdjoint_opGeometricMean A B).adjoint_eq] at hlim

/-- **Ando block extremality characterization**: if `C` is self-adjoint and
`0 ≤ blockOp A C C B`, then `0 ≤ A`, `0 ≤ B`, and `± C ≤ A ♯ B`. -/
theorem neg_opGeometricMean_le_and_le_of_blockOp_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {A B C : E →L[𝕜] E}
    (hC : IsSelfAdjoint C) (hblk : 0 ≤ blockOp A C C B) :
    0 ≤ A ∧ 0 ≤ B ∧ -opGeometricMean A B ≤ C ∧ C ≤ opGeometricMean A B := by
  have hblk' : 0 ≤ blockOp A C (C†) B := by rwa [hC.adjoint_eq]
  have hA : 0 ≤ A := nonneg_left_of_blockOp_adjoint_nonneg hblk'
  have hB : 0 ≤ B := nonneg_right_of_blockOp_adjoint_nonneg hblk'
  have hswap : 0 ≤ blockOp B C (C†) A := by
    have h := (blockOp_swap_nonneg_iff A B C).mp hblk'
    rw [hC.adjoint_eq] at h; rw [hC.adjoint_eq]; exact h
  have hmean := blockOp_adjoint_opGeometricMean_nonneg hblk' hswap
  rw [hC.adjoint_eq, opGeometricMean_comm B A] at hmean
  exact ⟨hA, hB,
    (neg_le_and_le_iff_blockOp_nonneg (isSelfAdjoint_opGeometricMean A B) hC).mpr hmean⟩

/-- Positive upper-bound corollary of Ando block extremality:
if `C` is self-adjoint and `0 ≤ blockOp A C C B`, then `C ≤ A ♯ B`. -/
theorem le_opGeometricMean_of_blockOp_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {A B C : E →L[𝕜] E}
    (hC : IsSelfAdjoint C) (hblk : 0 ≤ blockOp A C C B) :
    C ≤ opGeometricMean A B :=
  (neg_opGeometricMean_le_and_le_of_blockOp_nonneg hC hblk).2.2.2

end AndoBlockTheorems

end ContinuousLinearMap
