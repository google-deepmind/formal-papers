module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
public import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Bounds

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
import TauCeti.Analysis.InnerProductSpace.Sylvester.Integral
import TauCeti.Analysis.InnerProductSpace.Sylvester.Pairwise

/-!
# Positive Operators, Inverse Square Roots, and Sylvester Perturbation Bounds

Loewner order characterizations, continuous-functional-calculus square roots `CFC.sqrt` and
inverse square roots `ContinuousLinearMap.invSqrt`, dimension-free Sylvester perturbation bounds,
uniform `1/2`-Hölder continuity on the positive cone, filter continuity, and finite-dimensional
spectral trace distance formulas for bounded self-adjoint and positive operators on Hilbert spaces
over `RCLike 𝕜`.

## Main declarations & source correspondence

* `thm:loewner-interval-spectrum-eigenvalues`:
  `ContinuousLinearMap.isStrictlyPositive_of_lowerFormBoundOn`,
  `ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn`,
  `ContinuousLinearMap.le_smul_one_iff_upperFormBoundOn`,
  `ContinuousLinearMap.smul_one_le_iff_spectrum_subset_Ici`,
  `ContinuousLinearMap.le_smul_one_iff_spectrum_subset_Iic`,
  `ContinuousLinearMap.loewner_interval_tfae`,
  `ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds`,
  `ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc`,
  `ContinuousLinearMap.isStrictlyPositive_of_smul_one_le`,
  `IsSelfAdjoint.opNorm_le_iff_smul_one_bounds`, `IsSelfAdjoint.opNorm_le_of_bounds`,
  `ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg`,
  `ContinuousLinearMap.smul_one_le_iff_forall_le_eigenvalues`,
  `ContinuousLinearMap.le_smul_one_iff_forall_eigenvalues_le`,
  `ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_eigenvalues`,
  `ContinuousLinearMap.smul_one_le_iff_le_inf'_eigenvalues`,
  `ContinuousLinearMap.le_smul_one_iff_sup'_eigenvalues_le`,
  `IsSelfAdjoint.opNorm_eq_sup'_abs_eigenvalues`,
  `ContinuousLinearMap.isStrictlyPositive_iff_forall_pos_eigenvalues`.
* `def:operator-inv-sqrt`:
  `ContinuousLinearMap.invSqrt`, `ContinuousLinearMap.invSqrt_def`.
* `prop:sqrt-inv-sqrt-calculus`:
  `ContinuousLinearMap.isSelfAdjoint_invSqrt`, `ContinuousLinearMap.adjoint_invSqrt`,
  `ContinuousLinearMap.adjoint_cfcSqrt`, `ContinuousLinearMap.invSqrt_zero`,
  `ContinuousLinearMap.invSqrt_one`, `ContinuousLinearMap.invSqrt_nonneg`,
  `ContinuousLinearMap.cfcSqrt_comp_cfcSqrt`, `ContinuousLinearMap.invSqrt_comp_cfcSqrt`,
  `ContinuousLinearMap.cfcSqrt_comp_invSqrt`, `ContinuousLinearMap.invSqrt_apply_cfcSqrt`,
  `ContinuousLinearMap.cfcSqrt_apply_invSqrt`,
  `ContinuousLinearMap.invSqrt_comp_self_comp_invSqrt`,
  `ContinuousLinearMap.self_comp_invSqrt_comp_invSqrt`,
  `ContinuousLinearMap.invSqrt_comp_invSqrt_comp_self`,
  `ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt`,
  `ContinuousLinearMap.inner_invSqrt_apply_invSqrt`, `ContinuousLinearMap.isUnit_cfcSqrt`,
  `ContinuousLinearMap.isUnit_invSqrt`, `ContinuousLinearMap.isStrictlyPositive_cfcSqrt`,
  `ContinuousLinearMap.isStrictlyPositive_invSqrt`,
  `ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv`,
  `ContinuousLinearMap.invSqrt_eq_ringInverse_cfcSqrt`, `ContinuousLinearMap.eq_cfcSqrt_iff`,
  `ContinuousLinearMap.eq_invSqrt_iff`, `ContinuousLinearMap.cfcSqrtEquiv`,
  `ContinuousLinearMap.cfcSqrtEquiv_def`, `ContinuousLinearMap.cfcSqrtEquiv_apply`,
  `ContinuousLinearMap.cfcSqrtEquiv_symm_apply`,
  `ContinuousLinearMap.toContinuousLinearMap_cfcSqrtEquiv`,
  `ContinuousLinearMap.toContinuousLinearMap_cfcSqrtEquiv_symm`,
  `ContinuousLinearMap.sqrt_smul_one_le_cfcSqrt`,
  `ContinuousLinearMap.cfcSqrt_le_sqrt_smul_one`, `ContinuousLinearMap.opNorm_cfcSqrt_le`,
  `ContinuousLinearMap.inv_sqrt_smul_one_le_invSqrt`,
  `ContinuousLinearMap.invSqrt_le_inv_sqrt_smul_one`, `ContinuousLinearMap.opNorm_invSqrt_le`,
  `ContinuousLinearMap.cfcSqrt_apply_of_apply_eq_smul`,
  `ContinuousLinearMap.invSqrt_apply_of_apply_eq_smul`,
  `ContinuousLinearMap.cfcSqrt_apply_eigenvectorBasis`,
  `ContinuousLinearMap.invSqrt_apply_eigenvectorBasis`.
* `thm:sylvester-sqrt-perturbation-continuity`:
  `ContinuousLinearMap.norm_cfcSqrt_sub_le_of_bounds`,
  `ContinuousLinearMap.norm_cfcSqrt_sub_le`,
  `ContinuousLinearMap.norm_cfcSqrt_sub_le_of_nonneg`, `ContinuousLinearMap.invSqrt_sub_eq`,
  `ContinuousLinearMap.norm_invSqrt_sub_le_of_bounds`, `ContinuousLinearMap.norm_invSqrt_sub_le`,
  `ContinuousLinearMap.tendsto_cfcSqrt_of_tendsto`,
  `ContinuousLinearMap.tendsto_cfcSqrt_of_tendsto_of_isStrictlyPositive`,
  `ContinuousLinearMap.tendsto_invSqrt_of_tendsto`.
* `thm:trace-spectral-distance`:
  `ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis`,
  `ContinuousLinearMap.trace_toLinearMap_eq_sum_eigenvalues`,
  `ContinuousLinearMap.trace_cfc_eq_sum_eigenvalues`, `ContinuousLinearMap.trace_cfcSqrt`,
  `ContinuousLinearMap.trace_invSqrt`, `ContinuousLinearMap.trace_sub_two_mul_cfcSqrt_eq_sum_sq`,
  `ContinuousLinearMap.diagFinTwo`, `ContinuousLinearMap.skewFinTwo`,
  `ContinuousLinearMap.diagFinTwo_apply`, `ContinuousLinearMap.skewFinTwo_apply`,
  `ContinuousLinearMap.witness_positive_not_strictlyPositive_finTwo`,
  `ContinuousLinearMap.witness_diagOneFour_finTwo`,
  `ContinuousLinearMap.witness_sylvester_nonscalar_finTwo`,
  `ContinuousLinearMap.witness_perturbation_sharpness_finTwo`,
  `ContinuousLinearMap.witness_nonselfadjoint_sqrt_discontinuous_finTwo`.
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace InnerProduct

namespace ContinuousLinearMap

/-! ### Loewner Order, Quadratic-Form Bounds, Spectra, and Norms -/

section RealScalarHelpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma real_smul_one_eq (c : ℝ) :
    c • (1 : E →L[𝕜] E) = (c : 𝕜) • (1 : E →L[𝕜] E) := by
  rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E),
    Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal]

private lemma re_inner_real_smul_one (c : ℝ) (x : E) :
    RCLike.re ⟪(c • (1 : E →L[𝕜] E)) x, x⟫_𝕜 = c * ‖x‖ ^ 2 := by
  rw [real_smul_one_eq, smul_apply, one_apply_eq_self, inner_smul_left, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

end RealScalarHelpers

section CoerciveStrictPositivity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- A self-adjoint operator with a positive uniform lower form bound is strictly positive. -/
theorem isStrictlyPositive_of_lowerFormBoundOn {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {a : ℝ} (ha : 0 < a) (hlo : S.LowerFormBoundOn ⊤ a) : IsStrictlyPositive S :=
  isStrictlyPositive_iff_exists_coercive.mpr
    ⟨hS, a, ha, fun x ↦ by
      rw [inner_re_symm]
      exact (lowerFormBoundOn_iff S ⊤ a).mp hlo x Submodule.mem_top⟩

end CoerciveStrictPositivity

section LoewnerOrder

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma isSelfAdjoint_real_smul_one (c : ℝ) :
    IsSelfAdjoint (c • (1 : E →L[𝕜] E)) := by
  rw [real_smul_one_eq, IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one]

private lemma real_smul_one_le_real_smul_one {a b : ℝ} (hab : a ≤ b) :
    a • (1 : E →L[𝕜] E) ≤ b • (1 : E →L[𝕜] E) := by
  rw [le_def, isPositive_def', ← sub_smul]
  refine ⟨isSelfAdjoint_real_smul_one (b - a), fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, re_inner_real_smul_one]
  exact mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg ‖x‖)

private lemma isStrictlyPositive_of_pos_smul_one_le {S : E →L[𝕜] E} {a : ℝ} (ha : 0 < a)
    (hle : a • (1 : E →L[𝕜] E) ≤ S) : IsStrictlyPositive S := by
  have h0 : 0 ≤ a • (1 : E →L[𝕜] E) := by
    simpa only [zero_smul] using real_smul_one_le_real_smul_one (𝕜 := 𝕜) (E := E) ha.le
  have hsa : IsSelfAdjoint S := (nonneg_iff_isPositive.mp (h0.trans hle)).isSelfAdjoint
  refine isStrictlyPositive_of_lowerFormBoundOn hsa ha ?_
  rw [le_def, isPositive_def'] at hle
  rw [lowerFormBoundOn_iff]
  intro x _
  have hx := hle.2 x
  rw [reApplyInnerSelf, sub_apply, inner_sub_left, map_sub, re_inner_real_smul_one,
    sub_nonneg] at hx
  exact hx

/-- For self-adjoint `S`, `a • 1 ≤ S` is equivalent to `S.LowerFormBoundOn ⊤ a`. -/
theorem smul_one_le_iff_lowerFormBoundOn {S : E →L[𝕜] E} (hS : IsSelfAdjoint S) {a : ℝ} :
    a • (1 : E →L[𝕜] E) ≤ S ↔ S.LowerFormBoundOn ⊤ a := by
  have hsa : IsSelfAdjoint (S - a • (1 : E →L[𝕜] E)) := hS.sub (isSelfAdjoint_real_smul_one a)
  rw [le_def, isPositive_def', and_iff_right hsa, lowerFormBoundOn_iff]
  simp only [reApplyInnerSelf, sub_apply, inner_sub_left, map_sub, re_inner_real_smul_one,
    sub_nonneg, Submodule.mem_top, forall_true_left]

/-- For self-adjoint `S`, `S ≤ b • 1` is equivalent to `S.UpperFormBoundOn ⊤ b`. -/
theorem le_smul_one_iff_upperFormBoundOn {S : E →L[𝕜] E} (hS : IsSelfAdjoint S) {b : ℝ} :
    S ≤ b • (1 : E →L[𝕜] E) ↔ S.UpperFormBoundOn ⊤ b := by
  have hsa : IsSelfAdjoint (b • (1 : E →L[𝕜] E) - S) := (isSelfAdjoint_real_smul_one b).sub hS
  rw [le_def, isPositive_def', and_iff_right hsa, upperFormBoundOn_iff]
  simp only [reApplyInnerSelf, sub_apply, inner_sub_left, map_sub, re_inner_real_smul_one,
    sub_nonneg, Submodule.mem_top, forall_true_left]

/-- For self-adjoint `S`, `a • 1 ≤ S` holds if and only if `spectrum ℝ S ⊆ Set.Ici a`. -/
theorem smul_one_le_iff_spectrum_subset_Ici {S : E →L[𝕜] E} (hS : IsSelfAdjoint S) {a : ℝ} :
    a • (1 : E →L[𝕜] E) ≤ S ↔ spectrum ℝ S ⊆ Set.Ici a := by
  rw [← Algebra.algebraMap_eq_smul_one, algebraMap_le_iff_le_spectrum (ha := hS)]; rfl

/-- For self-adjoint `S`, `S ≤ b • 1` holds if and only if `spectrum ℝ S ⊆ Set.Iic b`. -/
theorem le_smul_one_iff_spectrum_subset_Iic {S : E →L[𝕜] E} (hS : IsSelfAdjoint S) {b : ℝ} :
    S ≤ b • (1 : E →L[𝕜] E) ↔ spectrum ℝ S ⊆ Set.Iic b := by
  rw [← Algebra.algebraMap_eq_smul_one, le_algebraMap_iff_spectrum_le (ha := hS)]; rfl

/-- Three-way equivalence for two-sided bounds on a self-adjoint operator `S`: Loewner order
`a • 1 ≤ S ∧ S ≤ b • 1`, uniform quadratic-form bounds, and `spectrum ℝ S ⊆ Set.Icc a b`. -/
theorem loewner_interval_tfae {S : E →L[𝕜] E} (hS : IsSelfAdjoint S) (a b : ℝ) :
    [a • (1 : E →L[𝕜] E) ≤ S ∧ S ≤ b • (1 : E →L[𝕜] E),
      S.LowerFormBoundOn ⊤ a ∧ S.UpperFormBoundOn ⊤ b,
      spectrum ℝ S ⊆ Set.Icc a b].TFAE := by
  tfae_have 1 ↔ 2 :=
    and_congr (smul_one_le_iff_lowerFormBoundOn hS) (le_smul_one_iff_upperFormBoundOn hS)
  tfae_have 1 ↔ 3 := by
    rw [smul_one_le_iff_spectrum_subset_Ici hS, le_smul_one_iff_spectrum_subset_Iic hS,
      ← Set.subset_inter_iff, Set.Ici_inter_Iic]
  tfae_finish

/-- Two-sided Loewner scalar bounds match uniform lower and upper quadratic-form bounds on `⊤`. -/
theorem smul_one_le_and_le_smul_one_iff_formBounds {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    (a b : ℝ) :
    a • (1 : E →L[𝕜] E) ≤ S ∧ S ≤ b • (1 : E →L[𝕜] E) ↔
      S.LowerFormBoundOn ⊤ a ∧ S.UpperFormBoundOn ⊤ b :=
  (loewner_interval_tfae hS a b).out 1 2

/-- Two-sided Loewner scalar bounds match spectral confinement `spectrum ℝ S ⊆ Set.Icc a b`. -/
theorem smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    (a b : ℝ) :
    a • (1 : E →L[𝕜] E) ≤ S ∧ S ≤ b • (1 : E →L[𝕜] E) ↔ spectrum ℝ S ⊆ Set.Icc a b :=
  (loewner_interval_tfae hS a b).out 1 3

/-- A self-adjoint operator bounded below by `a • 1` with `0 < a` is strictly positive. -/
theorem isStrictlyPositive_of_smul_one_le {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {a : ℝ} (ha : 0 < a) (hle : a • (1 : E →L[𝕜] E) ≤ S) : IsStrictlyPositive S :=
  isStrictlyPositive_of_lowerFormBoundOn hS ha ((smul_one_le_iff_lowerFormBoundOn hS).mp hle)

/-- For self-adjoint `S` and `0 ≤ b`, `‖S‖ ≤ b` holds iff `(-b) • 1 ≤ S ∧ S ≤ b • 1`. -/
theorem _root_.IsSelfAdjoint.opNorm_le_iff_smul_one_bounds {S : E →L[𝕜] E}
    (hS : IsSelfAdjoint S) {b : ℝ} (hb : 0 ≤ b) :
    ‖S‖ ≤ b ↔ (-b) • (1 : E →L[𝕜] E) ≤ S ∧ S ≤ b • (1 : E →L[𝕜] E) := by
  rw [smul_one_le_and_le_smul_one_iff_formBounds hS, lowerFormBoundOn_iff, upperFormBoundOn_iff,
    S.norm_eq_iSup_rayleighQuotient hS.isSymmetric]
  have hle_abs : ∀ h : ⨆ x, |S.rayleighQuotient x| ≤ b, ∀ x : E,
      -b * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜 ∧ RCLike.re ⟪S x, x⟫_𝕜 ≤ b * ‖x‖ ^ 2 := by
    intro h x
    by_cases hx : x = 0
    · simp [hx]
    · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      have hrx := abs_le.mp ((le_ciSup S.bddAbove_rayleighQuotient x).trans h)
      rw [rayleighQuotient, reApplyInnerSelf_apply] at hrx
      exact ⟨by linarith [(le_div_iff₀ hpos).mp hrx.1], by linarith [(div_le_iff₀ hpos).mp hrx.2]⟩
  refine ⟨fun h ↦ ⟨fun x _ ↦ (hle_abs h x).1, fun x _ ↦ (hle_abs h x).2⟩,
    fun ⟨hlo, hhi⟩ ↦ ciSup_le fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx, hb]
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [rayleighQuotient, reApplyInnerSelf_apply, abs_div, abs_sq, div_le_iff₀ hpos, abs_le]
    exact ⟨by linarith [hlo x Submodule.mem_top], hhi x Submodule.mem_top⟩

/-- If a self-adjoint operator satisfies `a • 1 ≤ S ≤ b • 1` with `0 ≤ a` and `a ≤ b`,
then `‖S‖ ≤ b`. -/
theorem _root_.IsSelfAdjoint.opNorm_le_of_bounds {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hle : a • (1 : E →L[𝕜] E) ≤ S) (hge : S ≤ b • (1 : E →L[𝕜] E)) : ‖S‖ ≤ b :=
  (hS.opNorm_le_iff_smul_one_bounds (ha.trans hab)).mpr
    ⟨(real_smul_one_le_real_smul_one (by linarith)).trans hle, hge⟩

/-- A nonnegative operator `S` satisfies `‖S‖ ≤ b` (for `b ≥ 0`) if and only if `S ≤ b • 1`. -/
theorem opNorm_le_iff_le_smul_one_of_nonneg {S : E →L[𝕜] E} (hS : 0 ≤ S)
    {b : ℝ} (hb : 0 ≤ b) : ‖S‖ ≤ b ↔ S ≤ b • (1 : E →L[𝕜] E) := by
  have hsa : IsSelfAdjoint S := (nonneg_iff_isPositive.mp hS).isSelfAdjoint
  rw [hsa.opNorm_le_iff_smul_one_bounds hb]
  have hneg : (-b) • (1 : E →L[𝕜] E) ≤ 0 := by
    simpa only [zero_smul] using
      real_smul_one_le_real_smul_one (𝕜 := 𝕜) (E := E) (neg_nonpos.mpr hb)
  exact and_iff_right (hneg.trans hS)

end LoewnerOrder

section FiniteDimensionalLoewner

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [FiniteDimensional 𝕜 E]

private lemma re_inner_eigenvectorBasis_apply {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    RCLike.re ⟪S (hS.isSymmetric.eigenvectorBasis hn i),
      hS.isSymmetric.eigenvectorBasis hn i⟫_𝕜 = hS.isSymmetric.eigenvalues hn i := by
  set hsym := hS.isSymmetric
  set b := hsym.eigenvectorBasis hn
  have hbi : S (b i) = (hsym.eigenvalues hn i : 𝕜) • b i := hsym.apply_eigenvectorBasis hn i
  rw [hbi, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
    b.orthonormal.norm_eq_one i, one_pow, mul_one]

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- In finite dimension, a self-adjoint operator `S` satisfies `a • 1 ≤ S` if and only if all of
its eigenvalues are at least `a`. -/
theorem smul_one_le_iff_forall_le_eigenvalues {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {n : ℕ} (hn : finrank 𝕜 E = n) {a : ℝ} :
    a • (1 : E →L[𝕜] E) ≤ S ↔ ∀ i : Fin n, a ≤ hS.isSymmetric.eigenvalues hn i := by
  rw [smul_one_le_iff_lowerFormBoundOn hS, lowerFormBoundOn_iff]
  set hsym := hS.isSymmetric
  set b := hsym.eigenvectorBasis hn
  refine ⟨fun h i ↦ ?_, fun h x _ ↦ ?_⟩
  · have hbi := h (b i) Submodule.mem_top
    rw [b.orthonormal.norm_eq_one i, one_pow, mul_one, re_inner_eigenvectorBasis_apply hS hn i]
      at hbi
    exact hbi
  · rw [← coe_coe, hsym.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn x,
      show a * ‖x‖ ^ 2 = ∑ i : Fin n, a * ‖b.repr x i‖ ^ 2 by
        rw [← Finset.mul_sum, ← b.sum_sq_norm_inner_right]
        simp only [b.repr_apply_apply]]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- In finite dimension, a self-adjoint operator `S` satisfies `S ≤ b • 1` if and only if all of
its eigenvalues are at most `b`. -/
theorem le_smul_one_iff_forall_eigenvalues_le {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {n : ℕ} (hn : finrank 𝕜 E = n) {b : ℝ} :
    S ≤ b • (1 : E →L[𝕜] E) ↔ ∀ i : Fin n, hS.isSymmetric.eigenvalues hn i ≤ b := by
  rw [le_smul_one_iff_upperFormBoundOn hS, upperFormBoundOn_iff]
  set hsym := hS.isSymmetric
  set basis := hsym.eigenvectorBasis hn
  refine ⟨fun h i ↦ ?_, fun h x _ ↦ ?_⟩
  · have hbi := h (basis i) Submodule.mem_top
    rw [basis.orthonormal.norm_eq_one i, one_pow, mul_one, re_inner_eigenvectorBasis_apply hS hn i]
      at hbi
    exact hbi
  · rw [← coe_coe, hsym.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn x,
      show b * ‖x‖ ^ 2 = ∑ i : Fin n, b * ‖basis.repr x i‖ ^ 2 by
        rw [← Finset.mul_sum, ← basis.sum_sq_norm_inner_right]
        simp only [basis.repr_apply_apply]]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- In finite dimension, two-sided scalar Loewner bounds `a • 1 ≤ S ∧ S ≤ b • 1` hold if and only
if every eigenvalue of `S` lies in `[a, b]`. -/
theorem smul_one_le_and_le_smul_one_iff_eigenvalues {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {n : ℕ} (hn : finrank 𝕜 E = n) (a b : ℝ) :
    a • (1 : E →L[𝕜] E) ≤ S ∧ S ≤ b • (1 : E →L[𝕜] E) ↔
      ∀ i : Fin n, a ≤ hS.isSymmetric.eigenvalues hn i ∧ hS.isSymmetric.eigenvalues hn i ≤ b := by
  rw [smul_one_le_iff_forall_le_eigenvalues hS hn, le_smul_one_iff_forall_eigenvalues_le hS hn,
    forall_and]

/-- On a nontrivial finite-dimensional Hilbert space, a self-adjoint operator `S` is bounded below
by `a • 1` if and only if `a` is at most the minimum eigenvalue `Finset.inf'`. -/
theorem smul_one_le_iff_le_inf'_eigenvalues {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {n : ℕ} (hn : finrank 𝕜 E = n) (hn0 : 0 < n) {a : ℝ} :
    a • (1 : E →L[𝕜] E) ≤ S ↔
      a ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn0⟩⟩)
        (hS.isSymmetric.eigenvalues hn) := by
  rw [smul_one_le_iff_forall_le_eigenvalues hS hn, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- On a nontrivial finite-dimensional Hilbert space, a self-adjoint operator `S` is bounded above
by `b • 1` if and only if the maximum eigenvalue `Finset.sup'` is at most `b`. -/
theorem le_smul_one_iff_sup'_eigenvalues_le {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {n : ℕ} (hn : finrank 𝕜 E = n) (hn0 : 0 < n) {b : ℝ} :
    S ≤ b • (1 : E →L[𝕜] E) ↔
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn0⟩⟩)
        (hS.isSymmetric.eigenvalues hn) ≤ b := by
  rw [le_smul_one_iff_forall_eigenvalues_le hS hn, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- On a nontrivial finite-dimensional Hilbert space, the operator norm of a self-adjoint
operator `S` equals the maximum absolute value of its eigenvalues. -/
theorem _root_.IsSelfAdjoint.opNorm_eq_sup'_abs_eigenvalues {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {n : ℕ} (hn : finrank 𝕜 E = n) (hn0 : 0 < n) :
    ‖S‖ = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn0⟩⟩)
      fun i ↦ |hS.isSymmetric.eigenvalues hn i| := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  refine le_antisymm ?_ ?_
  · set M := Finset.univ.sup' hne fun i ↦ |hS.isSymmetric.eigenvalues hn i|
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (Finset.le_sup' (fun i ↦
      |hS.isSymmetric.eigenvalues hn i|) (Finset.mem_univ ⟨0, hn0⟩))
    rw [hS.opNorm_le_iff_smul_one_bounds hM0, smul_one_le_and_le_smul_one_iff_eigenvalues hS hn]
    intro i
    rw [← abs_le]
    exact Finset.le_sup' (fun j ↦ |hS.isSymmetric.eigenvalues hn j|) (Finset.mem_univ i)
  · rw [Finset.sup'_le_iff]
    intro i _
    have hbounds := (hS.opNorm_le_iff_smul_one_bounds (norm_nonneg S)).mp le_rfl
    rw [smul_one_le_and_le_smul_one_iff_eigenvalues hS hn] at hbounds
    exact abs_le.mpr (hbounds i)

/-- In finite dimension, a self-adjoint operator is strictly positive if and only if all of its
eigenvalues are strictly positive. -/
theorem isStrictlyPositive_iff_forall_pos_eigenvalues {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {n : ℕ} (hn : finrank 𝕜 E = n) :
    IsStrictlyPositive S ↔ ∀ i : Fin n, 0 < hS.isSymmetric.eigenvalues hn i := by
  rw [StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (R := ℝ) S hS]
  have hne : ∀ i : Fin n, hS.isSymmetric.eigenvalues hn i ∈ spectrum ℝ S := by
    intro i
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, real_smul_one_eq]
    intro hu
    have hker : ((hS.isSymmetric.eigenvalues hn i : 𝕜) • (1 : E →L[𝕜] E) - S)
        (hS.isSymmetric.eigenvectorBasis hn i) = 0 := by
      simp only [sub_apply, smul_apply, one_apply_eq_self]
      have heig : S (hS.isSymmetric.eigenvectorBasis hn i) =
          (hS.isSymmetric.eigenvalues hn i : 𝕜) • hS.isSymmetric.eigenvectorBasis hn i :=
        hS.isSymmetric.apply_eigenvectorBasis hn i
      rw [heig, sub_self]
    exact (hS.isSymmetric.eigenvectorBasis hn).orthonormal.ne_zero i
      ((isUnit_iff_bijective.mp hu).injective (hker.trans (map_zero _).symm))
  refine ⟨fun h i ↦ h _ (hne i), fun h μ hμ ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn
    exact False.elim (hμ (isUnit_of_subsingleton _))
  · have hm : 0 < n := Nat.pos_of_ne_zero hn0
    set m := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      (hS.isSymmetric.eigenvalues hn)
    have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ ↦ h i
    have hle : m • (1 : E →L[𝕜] E) ≤ S :=
      (smul_one_le_iff_le_inf'_eigenvalues hS hn hm).mpr le_rfl
    exact hm_pos.trans_le ((smul_one_le_iff_spectrum_subset_Ici hS).mp hle hμ)

end FiniteDimensionalLoewner

/-! ### Square Roots, Inverse Square Roots, Bounds, and Eigenvectors -/

section SquareRootAndInvSqrt

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Inverse square root `S⁻¹/² = cfc (fun t ↦ (√t)⁻¹) S` of a bounded operator on a complete
Hilbert space. When `S` is strictly positive, `invSqrt S` is the positive inverse of `CFC.sqrt S`
and satisfies `invSqrt S ∘L S ∘L invSqrt S = 1`. -/
def invSqrt (S : E →L[𝕜] E) : E →L[𝕜] E :=
  cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) S

/-- Definitional equation for `ContinuousLinearMap.invSqrt`. -/
theorem invSqrt_def (S : E →L[𝕜] E) :
    invSqrt S = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) S := rfl

/-- `invSqrt S` is always self-adjoint. -/
theorem isSelfAdjoint_invSqrt (S : E →L[𝕜] E) : IsSelfAdjoint (invSqrt S) := by
  rw [invSqrt_def]
  exact cfc_predicate _ S

/-- The adjoint of `invSqrt S` equals `invSqrt S`. -/
@[simp, grind =]
theorem adjoint_invSqrt (S : E →L[𝕜] E) : (invSqrt S).adjoint = invSqrt S :=
  (isSelfAdjoint_invSqrt S).adjoint_eq

/-- The adjoint of `CFC.sqrt S` equals `CFC.sqrt S`. -/
@[simp, grind =]
theorem adjoint_cfcSqrt (S : E →L[𝕜] E) : (CFC.sqrt S).adjoint = CFC.sqrt S :=
  (CFC.sqrt_nonneg S).isSelfAdjoint.adjoint_eq

/-- The inverse square root of `0` is `0`. -/
@[simp]
theorem invSqrt_zero : invSqrt (0 : E →L[𝕜] E) = 0 := by
  rw [invSqrt_def, cfc_apply_zero]
  simp

/-- The inverse square root of `1` is `1`. -/
@[simp]
theorem invSqrt_one : invSqrt (1 : E →L[𝕜] E) = 1 := by
  rw [invSqrt_def, cfc_apply_one]
  simp

/-- `invSqrt S` is always nonnegative in the Loewner order. -/
@[simp]
theorem invSqrt_nonneg (S : E →L[𝕜] E) : 0 ≤ invSqrt S := by
  rw [invSqrt_def]
  exact cfc_nonneg fun t _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg t)

private lemma spectrum_pos_of_isStrictlyPositive {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    ∀ t ∈ spectrum ℝ S, 0 < t :=
  (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos S hS.nonneg.isSelfAdjoint).mp hS

private lemma continuousOn_invSqrt_of_isStrictlyPositive {S : E →L[𝕜] E}
    (hS : IsStrictlyPositive S) :
    ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (spectrum ℝ S) :=
  Real.continuous_sqrt.continuousOn.inv₀ fun t ht ↦
    (Real.sqrt_pos.mpr (spectrum_pos_of_isStrictlyPositive hS t ht)).ne'

/-- For `0 ≤ S`, composing `CFC.sqrt S` with itself yields `S`. -/
@[simp]
theorem cfcSqrt_comp_cfcSqrt {S : E →L[𝕜] E} (hS : 0 ≤ S) :
    CFC.sqrt S ∘L CFC.sqrt S = S :=
  CFC.sqrt_mul_sqrt_self S hS

/-- For strictly positive `S`, `invSqrt S ∘L CFC.sqrt S = 1`. -/
@[simp]
theorem invSqrt_comp_cfcSqrt {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    invSqrt S ∘L CFC.sqrt S = 1 := by
  have hsa : IsSelfAdjoint S := hS.nonneg.isSelfAdjoint
  rw [invSqrt_def, CFC.sqrt_eq_real_sqrt S hS.nonneg, cfcₙ_eq_cfc, ← mul_def,
    ← cfc_mul _ _ S (continuousOn_invSqrt_of_isStrictlyPositive hS)
      Real.continuous_sqrt.continuousOn,
    ← cfc_one ℝ S]
  exact cfc_congr fun t ht ↦
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (spectrum_pos_of_isStrictlyPositive hS t ht)).ne'

/-- For strictly positive `S`, `CFC.sqrt S ∘L invSqrt S = 1`. -/
@[simp]
theorem cfcSqrt_comp_invSqrt {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    CFC.sqrt S ∘L invSqrt S = 1 := by
  have hsa : IsSelfAdjoint S := hS.nonneg.isSelfAdjoint
  rw [invSqrt_def, CFC.sqrt_eq_real_sqrt S hS.nonneg, cfcₙ_eq_cfc, ← mul_def,
    ← cfc_mul _ _ S Real.continuous_sqrt.continuousOn
      (continuousOn_invSqrt_of_isStrictlyPositive hS),
    ← cfc_one ℝ S]
  exact cfc_congr fun t ht ↦
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (spectrum_pos_of_isStrictlyPositive hS t ht)).ne'

/-- Pointwise evaluation of `invSqrt S` on `CFC.sqrt S x` for strictly positive `S`. -/
@[simp]
theorem invSqrt_apply_cfcSqrt {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) (x : E) :
    invSqrt S (CFC.sqrt S x) = x :=
  DFunLike.congr_fun (invSqrt_comp_cfcSqrt hS) x

/-- Pointwise evaluation of `CFC.sqrt S` on `invSqrt S x` for strictly positive `S`. -/
@[simp]
theorem cfcSqrt_apply_invSqrt {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) (x : E) :
    CFC.sqrt S (invSqrt S x) = x :=
  DFunLike.congr_fun (cfcSqrt_comp_invSqrt hS) x

/-- For strictly positive `S`, `invSqrt S ∘L S ∘L invSqrt S = 1`. -/
@[simp]
theorem invSqrt_comp_self_comp_invSqrt {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    invSqrt S ∘L S ∘L invSqrt S = 1 := by
  calc invSqrt S ∘L S ∘L invSqrt S
      = invSqrt S ∘L (CFC.sqrt S ∘L CFC.sqrt S) ∘L invSqrt S := by
          rw [cfcSqrt_comp_cfcSqrt hS.nonneg]
    _ = (invSqrt S ∘L CFC.sqrt S) ∘L (CFC.sqrt S ∘L invSqrt S) := by simp only [comp_assoc]
    _ = 1 := by rw [invSqrt_comp_cfcSqrt hS, cfcSqrt_comp_invSqrt hS, ← mul_def, mul_one]

/-- For strictly positive `S`, `S ∘L invSqrt S ∘L invSqrt S = 1`. -/
@[simp]
theorem self_comp_invSqrt_comp_invSqrt {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    S ∘L invSqrt S ∘L invSqrt S = 1 := by
  calc S ∘L invSqrt S ∘L invSqrt S
      = (CFC.sqrt S ∘L CFC.sqrt S) ∘L invSqrt S ∘L invSqrt S := by
          rw [cfcSqrt_comp_cfcSqrt hS.nonneg]
    _ = CFC.sqrt S ∘L (CFC.sqrt S ∘L invSqrt S) ∘L invSqrt S := by simp only [comp_assoc]
    _ = 1 := by
        rw [cfcSqrt_comp_invSqrt hS, ← mul_def, ← mul_def, one_mul, mul_def,
          cfcSqrt_comp_invSqrt hS]

/-- For strictly positive `S`, `invSqrt S ∘L invSqrt S ∘L S = 1`. -/
@[simp]
theorem invSqrt_comp_invSqrt_comp_self {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    invSqrt S ∘L invSqrt S ∘L S = 1 := by
  calc invSqrt S ∘L invSqrt S ∘L S
      = invSqrt S ∘L invSqrt S ∘L (CFC.sqrt S ∘L CFC.sqrt S) := by
          rw [cfcSqrt_comp_cfcSqrt hS.nonneg]
    _ = invSqrt S ∘L ((invSqrt S ∘L CFC.sqrt S) ∘L CFC.sqrt S) := by simp only [comp_assoc]
    _ = 1 := by
        rw [invSqrt_comp_cfcSqrt hS, ← mul_def, ← mul_def, one_mul, mul_def,
          invSqrt_comp_cfcSqrt hS]

/-- For `0 ≤ S`, `⟪x, S y⟫ = ⟪CFC.sqrt S x, CFC.sqrt S y⟫`. -/
theorem inner_apply_eq_inner_cfcSqrt {S : E →L[𝕜] E} (hS : 0 ≤ S) (x y : E) :
    ⟪x, S y⟫_𝕜 = ⟪CFC.sqrt S x, CFC.sqrt S y⟫_𝕜 := by
  calc ⟪x, S y⟫_𝕜
      = ⟪x, (CFC.sqrt S ∘L CFC.sqrt S) y⟫_𝕜 := by rw [cfcSqrt_comp_cfcSqrt hS]
    _ = ⟪(CFC.sqrt S).adjoint x, CFC.sqrt S y⟫_𝕜 := by rw [comp_apply, adjoint_inner_left]
    _ = ⟪CFC.sqrt S x, CFC.sqrt S y⟫_𝕜 := by rw [adjoint_cfcSqrt]

/-- For strictly positive `S`, `invSqrt S` is an isometry for the `S`-weighted inner product:
`⟪invSqrt S x, S (invSqrt S y)⟫ = ⟪x, y⟫`. -/
theorem inner_invSqrt_apply_invSqrt {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) (x y : E) :
    ⟪invSqrt S x, S (invSqrt S y)⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  calc ⟪invSqrt S x, S (invSqrt S y)⟫_𝕜
      = ⟪x, (invSqrt S).adjoint (S (invSqrt S y))⟫_𝕜 := (adjoint_inner_right _ _ _).symm
    _ = ⟪x, (invSqrt S ∘L S ∘L invSqrt S) y⟫_𝕜 := by rw [adjoint_invSqrt]; rfl
    _ = ⟪x, y⟫_𝕜 := by rw [invSqrt_comp_self_comp_invSqrt hS, one_apply_eq_self]

/-- For strictly positive `S`, `CFC.sqrt S` is a unit in `E →L[𝕜] E`. -/
theorem isUnit_cfcSqrt {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    IsUnit (CFC.sqrt S) :=
  ⟨⟨CFC.sqrt S, invSqrt S, cfcSqrt_comp_invSqrt hS, invSqrt_comp_cfcSqrt hS⟩, rfl⟩

/-- For strictly positive `S`, `invSqrt S` is a unit in `E →L[𝕜] E`. -/
theorem isUnit_invSqrt {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    IsUnit (invSqrt S) :=
  ⟨⟨invSqrt S, CFC.sqrt S, invSqrt_comp_cfcSqrt hS, cfcSqrt_comp_invSqrt hS⟩, rfl⟩

/-- For strictly positive `S`, `CFC.sqrt S` is strictly positive. -/
theorem isStrictlyPositive_cfcSqrt {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    IsStrictlyPositive (CFC.sqrt S) :=
  IsStrictlyPositive.iff_of_unital.mpr ⟨CFC.sqrt_nonneg S, isUnit_cfcSqrt hS⟩

/-- For strictly positive `S`, `invSqrt S` is strictly positive. -/
theorem isStrictlyPositive_invSqrt {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    IsStrictlyPositive (invSqrt S) :=
  IsStrictlyPositive.iff_of_unital.mpr ⟨invSqrt_nonneg S, isUnit_invSqrt hS⟩

/-- For strictly positive `S`, `invSqrt S ∘L invSqrt S = Ring.inverse S`. -/
theorem invSqrt_comp_invSqrt_eq_inv {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    invSqrt S ∘L invSqrt S = Ring.inverse S := by
  have hmul : (invSqrt S ∘L invSqrt S) * S = 1 := by
    simpa only [mul_def, comp_assoc] using invSqrt_comp_invSqrt_comp_self hS
  calc invSqrt S ∘L invSqrt S
      = (invSqrt S ∘L invSqrt S) * (S * Ring.inverse S) := by
          rw [Ring.mul_inverse_cancel S hS.isUnit, mul_one]
    _ = ((invSqrt S ∘L invSqrt S) * S) * Ring.inverse S := (mul_assoc _ _ _).symm
    _ = Ring.inverse S := by rw [hmul, one_mul]

/-- For strictly positive `S`, `invSqrt S = Ring.inverse (CFC.sqrt S)`. -/
theorem invSqrt_eq_ringInverse_cfcSqrt {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    invSqrt S = Ring.inverse (CFC.sqrt S) := by
  calc invSqrt S
      = invSqrt S * (CFC.sqrt S * Ring.inverse (CFC.sqrt S)) := by
          rw [Ring.mul_inverse_cancel (CFC.sqrt S) (isUnit_cfcSqrt hS), mul_one]
    _ = (invSqrt S * CFC.sqrt S) * Ring.inverse (CFC.sqrt S) := (mul_assoc _ _ _).symm
    _ = Ring.inverse (CFC.sqrt S) := by
          rw [show invSqrt S * CFC.sqrt S = 1 from invSqrt_comp_cfcSqrt hS, one_mul]

/-- Characterization of `CFC.sqrt S`: for `0 ≤ S`, `R = CFC.sqrt S` iff `0 ≤ R` and
`R ∘L R = S`. -/
theorem eq_cfcSqrt_iff {S R : E →L[𝕜] E} (hS : 0 ≤ S) :
    R = CFC.sqrt S ↔ 0 ≤ R ∧ R ∘L R = S :=
  ⟨fun h ↦ h ▸ ⟨CFC.sqrt_nonneg S, cfcSqrt_comp_cfcSqrt hS⟩,
    fun ⟨hR, hRR⟩ ↦ (CFC.sqrt_unique hRR hR).symm⟩

/-- Characterization of `invSqrt S`: for strictly positive `S`, `R = invSqrt S` iff `0 ≤ R`
and `R ∘L S ∘L R = 1`. -/
theorem eq_invSqrt_iff {S R : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    R = invSqrt S ↔ 0 ≤ R ∧ R ∘L S ∘L R = 1 := by
  refine ⟨fun h ↦ h ▸ ⟨invSqrt_nonneg S, invSqrt_comp_self_comp_invSqrt hS⟩,
    fun ⟨hR, hRSR⟩ ↦ ?_⟩
  have hSR : R * (S * R) = 1 := by simpa only [mul_def] using hRSR
  have hRS : (R * S) * R = 1 := by simpa only [mul_assoc] using hSR
  have hcomm : R * S = S * R := left_inv_eq_right_inv hRS hSR
  have hmul : (R * R) * S = 1 := by rw [mul_assoc, hcomm, hSR]
  have hsq : R * R = invSqrt S * invSqrt S := by
    calc R * R = (R * R) * (S * Ring.inverse S) := by
          rw [Ring.mul_inverse_cancel S hS.isUnit, mul_one]
      _ = ((R * R) * S) * Ring.inverse S := by rw [← mul_assoc]
      _ = Ring.inverse S := by rw [hmul, one_mul]
      _ = invSqrt S * invSqrt S := (invSqrt_comp_invSqrt_eq_inv hS).symm
  exact (CFC.mul_self_eq_mul_self_iff R (invSqrt S) hR (invSqrt_nonneg S)).mp hsq

/-- For strictly positive `S`, `CFC.sqrt S` bundled as a continuous linear equivalence `E ≃L[𝕜] E`
with explicit inverse `invSqrt S`. -/
def cfcSqrtEquiv {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) : E ≃L[𝕜] E where
  toLinearMap := (CFC.sqrt S).toLinearMap
  invFun := invSqrt S
  left_inv x := invSqrt_apply_cfcSqrt hS x
  right_inv x := cfcSqrt_apply_invSqrt hS x
  continuous_toFun := (CFC.sqrt S).continuous
  continuous_invFun := (invSqrt S).continuous

/-- Definitional equation for `ContinuousLinearMap.cfcSqrtEquiv`. -/
theorem cfcSqrtEquiv_def {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    (cfcSqrtEquiv hS : E →L[𝕜] E) = CFC.sqrt S := by
  ext x; rfl

@[simp, grind =]
theorem cfcSqrtEquiv_apply {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) (x : E) :
    cfcSqrtEquiv hS x = CFC.sqrt S x := rfl

@[simp, grind =]
theorem cfcSqrtEquiv_symm_apply {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) (x : E) :
    (cfcSqrtEquiv hS).symm x = invSqrt S x := rfl

@[simp]
theorem toContinuousLinearMap_cfcSqrtEquiv {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    (cfcSqrtEquiv hS).toContinuousLinearMap = CFC.sqrt S := by
  ext x; rfl

@[simp]
theorem toContinuousLinearMap_cfcSqrtEquiv_symm {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) :
    (cfcSqrtEquiv hS).symm.toContinuousLinearMap = invSqrt S := by
  ext x; rfl

/-- If `a • 1 ≤ S`, then `(√a) • 1 ≤ CFC.sqrt S`. -/
theorem sqrt_smul_one_le_cfcSqrt {S : E →L[𝕜] E} {a : ℝ}
    (hle : a • (1 : E →L[𝕜] E) ≤ S) : (Real.sqrt a) • (1 : E →L[𝕜] E) ≤ CFC.sqrt S := by
  rcases le_or_gt a 0 with ha | ha
  · rw [Real.sqrt_eq_zero_of_nonpos ha, zero_smul]
    exact CFC.sqrt_nonneg S
  · have hS : IsStrictlyPositive S := isStrictlyPositive_of_pos_smul_one_le ha hle
    have hsa : IsSelfAdjoint S := hS.nonneg.isSelfAdjoint
    rw [CFC.sqrt_eq_real_sqrt S hS.nonneg, cfcₙ_eq_cfc, ← Algebra.algebraMap_eq_smul_one,
      ← cfc_const (R := ℝ) (Real.sqrt a) S hsa,
      cfc_le_iff (f := fun _ ↦ Real.sqrt a) (g := Real.sqrt) (a := S)
        continuousOn_const Real.continuous_sqrt.continuousOn hsa]
    intro t ht
    exact Real.sqrt_le_sqrt ((smul_one_le_iff_spectrum_subset_Ici hsa).mp hle ht)

/-- If `S ≤ b • 1`, then `CFC.sqrt S ≤ (√b) • 1`. -/
theorem cfcSqrt_le_sqrt_smul_one {S : E →L[𝕜] E} {b : ℝ}
    (hle : S ≤ b • (1 : E →L[𝕜] E)) : CFC.sqrt S ≤ (Real.sqrt b) • (1 : E →L[𝕜] E) := by
  by_cases hS : 0 ≤ S
  · have hsa : IsSelfAdjoint S := (nonneg_iff_isPositive.mp hS).isSelfAdjoint
    rw [CFC.sqrt_eq_real_sqrt S hS, cfcₙ_eq_cfc, ← Algebra.algebraMap_eq_smul_one,
      ← cfc_const (R := ℝ) (Real.sqrt b) S hsa,
      cfc_le_iff (f := Real.sqrt) (g := fun _ ↦ Real.sqrt b) (a := S)
        Real.continuous_sqrt.continuousOn continuousOn_const hsa]
    intro t ht
    exact Real.sqrt_le_sqrt ((le_smul_one_iff_spectrum_subset_Iic hsa).mp hle ht)
  · rw [CFC.sqrt_of_not_nonneg hS]
    simpa only [zero_smul] using
      real_smul_one_le_real_smul_one (𝕜 := 𝕜) (E := E) (Real.sqrt_nonneg b)

/-- If `S ≤ b • 1`, then `‖CFC.sqrt S‖ ≤ √b`. -/
theorem opNorm_cfcSqrt_le {S : E →L[𝕜] E} {b : ℝ} (hle : S ≤ b • (1 : E →L[𝕜] E)) :
    ‖CFC.sqrt S‖ ≤ Real.sqrt b :=
  (opNorm_le_iff_le_smul_one_of_nonneg (CFC.sqrt_nonneg S) (Real.sqrt_nonneg b)).mpr
    (cfcSqrt_le_sqrt_smul_one hle)

/-- If `S` is strictly positive and `S ≤ b • 1`, then `(√b)⁻¹ • 1 ≤ invSqrt S`. -/
theorem inv_sqrt_smul_one_le_invSqrt {S : E →L[𝕜] E} (hS : IsStrictlyPositive S) {b : ℝ}
    (hle : S ≤ b • (1 : E →L[𝕜] E)) :
    (Real.sqrt b)⁻¹ • (1 : E →L[𝕜] E) ≤ invSqrt S := by
  rcases le_or_gt b 0 with hb | hb
  · simp [Real.sqrt_eq_zero'.mpr hb, invSqrt_nonneg]
  · have hsa : IsSelfAdjoint S := hS.nonneg.isSelfAdjoint
    rw [invSqrt_def, ← Algebra.algebraMap_eq_smul_one,
      ← cfc_const (R := ℝ) (Real.sqrt b)⁻¹ S hsa,
      cfc_le_iff (f := fun _ ↦ (Real.sqrt b)⁻¹) (g := fun t : ℝ ↦ (Real.sqrt t)⁻¹)
        (a := S) continuousOn_const (continuousOn_invSqrt_of_isStrictlyPositive hS) hsa]
    intro t ht
    have htp := spectrum_pos_of_isStrictlyPositive hS t ht
    have htb : t ≤ b := (le_smul_one_iff_spectrum_subset_Iic hsa).mp hle ht
    exact inv_anti₀ (Real.sqrt_pos.mpr htp) (Real.sqrt_le_sqrt htb)

/-- If `a • 1 ≤ S` with `0 < a`, then `invSqrt S ≤ (√a)⁻¹ • 1`. -/
theorem invSqrt_le_inv_sqrt_smul_one {S : E →L[𝕜] E} {a : ℝ} (ha : 0 < a)
    (hle : a • (1 : E →L[𝕜] E) ≤ S) : invSqrt S ≤ (Real.sqrt a)⁻¹ • (1 : E →L[𝕜] E) := by
  have hS : IsStrictlyPositive S := isStrictlyPositive_of_pos_smul_one_le ha hle
  have hsa : IsSelfAdjoint S := hS.nonneg.isSelfAdjoint
  rw [invSqrt_def, ← Algebra.algebraMap_eq_smul_one,
    ← cfc_const (R := ℝ) (Real.sqrt a)⁻¹ S hsa,
    cfc_le_iff (f := fun t : ℝ ↦ (Real.sqrt t)⁻¹) (g := fun _ ↦ (Real.sqrt a)⁻¹)
      (a := S) (continuousOn_invSqrt_of_isStrictlyPositive hS) continuousOn_const hsa]
  intro t ht
  have hta : a ≤ t := (smul_one_le_iff_spectrum_subset_Ici hsa).mp hle ht
  exact inv_anti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hta)

/-- If `a • 1 ≤ S` with `0 < a`, then `‖invSqrt S‖ ≤ (√a)⁻¹`. -/
theorem opNorm_invSqrt_le {S : E →L[𝕜] E} {a : ℝ} (ha : 0 < a)
    (hle : a • (1 : E →L[𝕜] E) ≤ S) : ‖invSqrt S‖ ≤ (Real.sqrt a)⁻¹ :=
  (opNorm_le_iff_le_smul_one_of_nonneg (invSqrt_nonneg S)
    (inv_nonneg.mpr (Real.sqrt_nonneg a))).mpr (invSqrt_le_inv_sqrt_smul_one ha hle)

section FiniteDimensionalEigenvectors

variable [FiniteDimensional 𝕜 E]

/-- On a finite-dimensional Hilbert space, if `0 ≤ S` and `S x = μ • x`, then
`CFC.sqrt S x = (√μ) • x`. -/
theorem cfcSqrt_apply_of_apply_eq_smul {S : E →L[𝕜] E} (hS : 0 ≤ S) {x : E} {μ : ℝ}
    (hx : S x = (μ : 𝕜) • x) : CFC.sqrt S x = (Real.sqrt μ : 𝕜) • x := by
  rw [CFC.sqrt_eq_real_sqrt S hS, cfcₙ_eq_cfc]
  exact cfc_apply_of_apply_eq_smul Real.sqrt hx (nonneg_iff_isPositive.mp hS).isSelfAdjoint

/-- On a finite-dimensional Hilbert space, if `S` is self-adjoint and `S x = μ • x`, then
`invSqrt S x = ((√μ)⁻¹) • x`. -/
theorem invSqrt_apply_of_apply_eq_smul {S : E →L[𝕜] E} (hS : IsSelfAdjoint S) {x : E} {μ : ℝ}
    (hx : S x = (μ : 𝕜) • x) : invSqrt S x = (((Real.sqrt μ)⁻¹ : ℝ) : 𝕜) • x := by
  rw [invSqrt_def]
  exact cfc_apply_of_apply_eq_smul (fun t : ℝ ↦ (Real.sqrt t)⁻¹) hx hS

/-- In finite dimension, `CFC.sqrt S` acts diagonally on the orthonormal eigenbasis of `S`. -/
@[simp]
theorem cfcSqrt_apply_eigenvectorBasis {S : E →L[𝕜] E} (hS : IsSelfAdjoint S) (hS0 : 0 ≤ S)
    {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    CFC.sqrt S (hS.isSymmetric.eigenvectorBasis hn i) =
      (Real.sqrt (hS.isSymmetric.eigenvalues hn i) : 𝕜) •
        hS.isSymmetric.eigenvectorBasis hn i :=
  cfcSqrt_apply_of_apply_eq_smul hS0 (hS.isSymmetric.apply_eigenvectorBasis hn i)

/-- In finite dimension, `invSqrt S` acts diagonally on the orthonormal eigenbasis of `S`. -/
@[simp]
theorem invSqrt_apply_eigenvectorBasis {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    invSqrt S (hS.isSymmetric.eigenvectorBasis hn i) =
      (((Real.sqrt (hS.isSymmetric.eigenvalues hn i))⁻¹ : ℝ) : 𝕜) •
        hS.isSymmetric.eigenvectorBasis hn i :=
  invSqrt_apply_of_apply_eq_smul hS (hS.isSymmetric.apply_eigenvectorBasis hn i)

end FiniteDimensionalEigenvectors

end SquareRootAndInvSqrt

/-! ### Dimension-Free Sylvester Perturbation Bounds and Filter Continuity -/

section PerturbationBounds

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma re_inner_cfcSqrt_ge_of_smul_one_le {S : E →L[𝕜] E} {a : ℝ}
    (hS : a • (1 : E →L[𝕜] E) ≤ S) (x : E) :
    Real.sqrt a * ‖x‖ ^ 2 ≤ RCLike.re ⟪CFC.sqrt S x, x⟫_𝕜 :=
  (lowerFormBoundOn_iff _ ⊤ _).mp
    ((smul_one_le_iff_lowerFormBoundOn (CFC.sqrt_nonneg S).isSelfAdjoint).mp
      (sqrt_smul_one_le_cfcSqrt hS)) x Submodule.mem_top

/-- **Asymmetric Sylvester perturbation bound for `CFC.sqrt`.** If `a • 1 ≤ S` and `b • 1 ≤ T`
with `0 < a` and `0 < b`, then `‖CFC.sqrt S - CFC.sqrt T‖ ≤ (√a + √b)⁻¹ * ‖S - T‖`. -/
theorem norm_cfcSqrt_sub_le_of_bounds {S T : E →L[𝕜] E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hS : a • (1 : E →L[𝕜] E) ≤ S) (hT : b • (1 : E →L[𝕜] E) ≤ T) :
    ‖CFC.sqrt S - CFC.sqrt T‖ ≤ (Real.sqrt a + Real.sqrt b)⁻¹ * ‖S - T‖ := by
  have hSsp : IsStrictlyPositive S := isStrictlyPositive_of_pos_smul_one_le ha hS
  have hTsp : IsStrictlyPositive T := isStrictlyPositive_of_pos_smul_one_le hb hT
  have hsylv := add_mul_norm_le_norm_comp_add_comp
    (re_inner_cfcSqrt_ge_of_smul_one_le hS)
    (re_inner_cfcSqrt_ge_of_smul_one_le hT) (CFC.sqrt S - CFC.sqrt T)
  have hid : CFC.sqrt S ∘L (CFC.sqrt S - CFC.sqrt T) +
      (CFC.sqrt S - CFC.sqrt T) ∘L CFC.sqrt T = S - T := by
    rw [comp_sub, sub_comp, cfcSqrt_comp_cfcSqrt hSsp.nonneg, cfcSqrt_comp_cfcSqrt hTsp.nonneg,
      sub_add_sub_cancel]
  rw [hid] at hsylv
  have hpos : 0 < Real.sqrt a + Real.sqrt b := add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
  rwa [inv_mul_eq_div, le_div_iff₀' hpos]

/-- **Dimension-free Sylvester Lipschitz bound for `CFC.sqrt`.** If `a • 1 ≤ S` and `a • 1 ≤ T`
with `0 < a`, then `‖CFC.sqrt S - CFC.sqrt T‖ ≤ (2 * √a)⁻¹ * ‖S - T‖`. -/
theorem norm_cfcSqrt_sub_le {S T : E →L[𝕜] E} {a : ℝ} (ha : 0 < a)
    (hS : a • (1 : E →L[𝕜] E) ≤ S) (hT : a • (1 : E →L[𝕜] E) ≤ T) :
    ‖CFC.sqrt S - CFC.sqrt T‖ ≤ (2 * Real.sqrt a)⁻¹ * ‖S - T‖ := by
  simpa only [two_mul] using norm_cfcSqrt_sub_le_of_bounds ha ha hS hT

private lemma norm_cfcSqrt_add_smul_sub_cfcSqrt_le {A : E →L[𝕜] E} (hA : 0 ≤ A)
    {δ : ℝ} (hδ : 0 < δ) :
    ‖CFC.sqrt (A + δ • (1 : E →L[𝕜] E)) - CFC.sqrt A‖ ≤ Real.sqrt δ := by
  have hsa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  set R : E →L[𝕜] E := cfc (fun t : ℝ ↦ Real.sqrt (t + δ)) A
  have hcontR : ContinuousOn (fun t : ℝ ↦ Real.sqrt (t + δ)) (spectrum ℝ A) :=
    (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn
  have hR0 : 0 ≤ R := cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hRR : R * R = A + δ • (1 : E →L[𝕜] E) := by
    rw [← cfc_mul _ _ A hcontR hcontR]
    have hadd : cfc (fun t : ℝ ↦ t + δ) A = A + δ • (1 : E →L[𝕜] E) := by
      rw [cfc_add (R := ℝ) (f := fun t : ℝ ↦ t) (g := fun _ ↦ δ) (a := A)
          continuousOn_id continuousOn_const,
        cfc_id' ℝ A, cfc_const δ A, Algebra.algebraMap_eq_smul_one]
    rw [← hadd]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
    exact Real.mul_self_sqrt (by linarith)
  have hsqrt_shift : CFC.sqrt (A + δ • (1 : E →L[𝕜] E)) = R := CFC.sqrt_unique hRR hR0
  have hdiff : CFC.sqrt (A + δ • (1 : E →L[𝕜] E)) - CFC.sqrt A =
      cfc (fun t : ℝ ↦ Real.sqrt (t + δ) - Real.sqrt t) A := by
    rw [hsqrt_shift, CFC.sqrt_eq_real_sqrt A hA, cfcₙ_eq_cfc,
      ← cfc_sub _ _ A hcontR Real.continuous_sqrt.continuousOn]
  have hdiff0 : 0 ≤ CFC.sqrt (A + δ • (1 : E →L[𝕜] E)) - CFC.sqrt A := by
    rw [hdiff]
    refine cfc_nonneg fun t _ ↦ ?_
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hdiff_le : CFC.sqrt (A + δ • (1 : E →L[𝕜] E)) - CFC.sqrt A ≤
      (Real.sqrt δ) • (1 : E →L[𝕜] E) := by
    rw [hdiff, ← Algebra.algebraMap_eq_smul_one, ← cfc_const (R := ℝ) (Real.sqrt δ) A hsa,
      cfc_le_iff (f := fun t : ℝ ↦ Real.sqrt (t + δ) - Real.sqrt t) (g := fun _ ↦ Real.sqrt δ)
        (a := A) (hcontR.sub Real.continuous_sqrt.continuousOn) continuousOn_const hsa]
    intro t ht
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
    rw [sub_le_iff_le_add]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hprod : 0 ≤ Real.sqrt t * Real.sqrt δ :=
      mul_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg δ)
    nlinarith [Real.sq_sqrt ht0, Real.sq_sqrt hδ.le]
  exact (opNorm_le_iff_le_smul_one_of_nonneg hdiff0 (Real.sqrt_nonneg δ)).mpr hdiff_le

/-- **Dimension-free uniform `1/2`-Hölder bound for `CFC.sqrt` on the positive cone.** For all
`0 ≤ S` and `0 ≤ T` on an arbitrary complete Hilbert space `E`,
`‖CFC.sqrt S - CFC.sqrt T‖ ≤ 2 * √‖S - T‖`. -/
theorem norm_cfcSqrt_sub_le_of_nonneg {S T : E →L[𝕜] E} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    ‖CFC.sqrt S - CFC.sqrt T‖ ≤ 2 * Real.sqrt ‖S - T‖ := by
  by_cases hST : S = T
  · subst hST; simp
  · have hd : 0 < ‖S - T‖ := norm_sub_pos_iff.mpr hST
    set δ : ℝ := ‖S - T‖ / 4
    have hδ : 0 < δ := by positivity
    have hSδ : δ • (1 : E →L[𝕜] E) ≤ S + δ • (1 : E →L[𝕜] E) := by
      simpa only [zero_add] using add_le_add hS (le_rfl : δ • (1 : E →L[𝕜] E) ≤ _)
    have hTδ : δ • (1 : E →L[𝕜] E) ≤ T + δ • (1 : E →L[𝕜] E) := by
      simpa only [zero_add] using add_le_add hT (le_rfl : δ • (1 : E →L[𝕜] E) ≤ _)
    have hrt : Real.sqrt δ = Real.sqrt ‖S - T‖ / 2 := by
      rw [Real.sqrt_div hd.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hshift : ‖CFC.sqrt (S + δ • (1 : E →L[𝕜] E)) - CFC.sqrt (T + δ • (1 : E →L[𝕜] E))‖ ≤
        Real.sqrt ‖S - T‖ := by
      have h1 := norm_cfcSqrt_sub_le hδ hSδ hTδ
      have hsub : (S + δ • (1 : E →L[𝕜] E)) - (T + δ • (1 : E →L[𝕜] E)) = S - T := by abel
      rw [hsub, hrt, show 2 * (Real.sqrt ‖S - T‖ / 2) = Real.sqrt ‖S - T‖ by ring,
        inv_mul_eq_div] at h1
      exact h1.trans_eq (by rw [div_eq_iff (Real.sqrt_pos.mpr hd).ne', Real.mul_self_sqrt hd.le])
    have h1 := norm_cfcSqrt_add_smul_sub_cfcSqrt_le hS hδ
    have h2 := norm_cfcSqrt_add_smul_sub_cfcSqrt_le hT hδ
    rw [norm_sub_rev] at h1
    calc ‖CFC.sqrt S - CFC.sqrt T‖
        ≤ ‖CFC.sqrt S - CFC.sqrt (S + δ • (1 : E →L[𝕜] E))‖ +
            ‖CFC.sqrt (S + δ • (1 : E →L[𝕜] E)) - CFC.sqrt T‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖CFC.sqrt S - CFC.sqrt (S + δ • (1 : E →L[𝕜] E))‖ +
            (‖CFC.sqrt (S + δ • (1 : E →L[𝕜] E)) - CFC.sqrt (T + δ • (1 : E →L[𝕜] E))‖ +
              ‖CFC.sqrt (T + δ • (1 : E →L[𝕜] E)) - CFC.sqrt T‖) :=
          add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ ≤ Real.sqrt δ + (Real.sqrt ‖S - T‖ + Real.sqrt δ) :=
          add_le_add h1 (add_le_add hshift h2)
      _ = 2 * Real.sqrt ‖S - T‖ := by rw [hrt]; ring

/-- Second-resolvent-style identity for `invSqrt`: for strictly positive operators `S` and `T`,
`invSqrt S - invSqrt T = invSqrt S ∘L (CFC.sqrt T - CFC.sqrt S) ∘L invSqrt T`. -/
theorem invSqrt_sub_eq {S T : E →L[𝕜] E} (hS : IsStrictlyPositive S)
    (hT : IsStrictlyPositive T) :
    invSqrt S - invSqrt T = invSqrt S ∘L (CFC.sqrt T - CFC.sqrt S) ∘L invSqrt T := by
  rw [sub_comp, comp_sub, cfcSqrt_comp_invSqrt hT, ← mul_def, mul_one, ← comp_assoc,
    invSqrt_comp_cfcSqrt hS, ← mul_def, one_mul]

/-- **Asymmetric Sylvester perturbation bound for `invSqrt`.** If `a • 1 ≤ S` and `b • 1 ≤ T`
with `0 < a` and `0 < b`, then
`‖invSqrt S - invSqrt T‖ ≤ (√a * √b * (√a + √b))⁻¹ * ‖S - T‖`. -/
theorem norm_invSqrt_sub_le_of_bounds {S T : E →L[𝕜] E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hS : a • (1 : E →L[𝕜] E) ≤ S) (hT : b • (1 : E →L[𝕜] E) ≤ T) :
    ‖invSqrt S - invSqrt T‖ ≤
      (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b))⁻¹ * ‖S - T‖ := by
  have hSsp : IsStrictlyPositive S := isStrictlyPositive_of_pos_smul_one_le ha hS
  have hTsp : IsStrictlyPositive T := isStrictlyPositive_of_pos_smul_one_le hb hT
  have hsqrt : ‖CFC.sqrt T - CFC.sqrt S‖ ≤ (Real.sqrt a + Real.sqrt b)⁻¹ * ‖S - T‖ := by
    rw [norm_sub_rev]
    exact norm_cfcSqrt_sub_le_of_bounds ha hb hS hT
  calc ‖invSqrt S - invSqrt T‖
      = ‖invSqrt S ∘L (CFC.sqrt T - CFC.sqrt S) ∘L invSqrt T‖ := by rw [invSqrt_sub_eq hSsp hTsp]
    _ ≤ ‖invSqrt S‖ * ‖(CFC.sqrt T - CFC.sqrt S) ∘L invSqrt T‖ := opNorm_comp_le _ _
    _ ≤ ‖invSqrt S‖ * (‖CFC.sqrt T - CFC.sqrt S‖ * ‖invSqrt T‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖invSqrt S‖ * ‖invSqrt T‖ * ‖CFC.sqrt T - CFC.sqrt S‖ := by ring
    _ ≤ (Real.sqrt a)⁻¹ * (Real.sqrt b)⁻¹ * ((Real.sqrt a + Real.sqrt b)⁻¹ * ‖S - T‖) := by
        refine mul_le_mul (mul_le_mul (opNorm_invSqrt_le ha hS) (opNorm_invSqrt_le hb hT)
          (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg a))) hsqrt
          (norm_nonneg _) (by positivity)
    _ = (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b))⁻¹ * ‖S - T‖ := by
        rw [← mul_assoc, ← mul_inv, ← mul_inv]

/-- **Dimension-free Sylvester Lipschitz bound for `invSqrt`.** If `a • 1 ≤ S` and `a • 1 ≤ T`
with `0 < a`, then `‖invSqrt S - invSqrt T‖ ≤ (2 * a * √a)⁻¹ * ‖S - T‖`. -/
theorem norm_invSqrt_sub_le {S T : E →L[𝕜] E} {a : ℝ} (ha : 0 < a)
    (hS : a • (1 : E →L[𝕜] E) ≤ S) (hT : a • (1 : E →L[𝕜] E) ≤ T) :
    ‖invSqrt S - invSqrt T‖ ≤ (2 * a * Real.sqrt a)⁻¹ * ‖S - T‖ := by
  have h := norm_invSqrt_sub_le_of_bounds ha ha hS hT
  have hconst : Real.sqrt a * Real.sqrt a * (Real.sqrt a + Real.sqrt a) = 2 * a * Real.sqrt a := by
    rw [Real.mul_self_sqrt ha.le]; ring
  rwa [hconst] at h

omit [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
private lemma isClosed_setOf_nonneg : IsClosed {A : E →L[𝕜] E | 0 ≤ A} := by
  have heq : {A : E →L[𝕜] E | 0 ≤ A} =
      (⋂ x : E, ⋂ y : E, {A : E →L[𝕜] E | ⟪A x, y⟫_𝕜 = ⟪x, A y⟫_𝕜}) ∩
        (⋂ x : E, {A : E →L[𝕜] E | 0 ≤ RCLike.re ⟪A x, x⟫_𝕜}) := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, nonneg_iff_isPositive,
      isPositive_def', isSelfAdjoint_iff_isSymmetric, LinearMap.IsSymmetric, coe_coe,
      reApplyInnerSelf_apply]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq ?_ ?_
    · exact (apply 𝕜 E x).continuous.inner continuous_const
    · exact continuous_const.inner (apply 𝕜 E y).continuous
  · refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
    exact RCLike.continuous_re.comp ((apply 𝕜 E x).continuous.inner continuous_const)

private lemma eventually_smul_one_le_of_tendsto {ι : Type*} {l : Filter ι} {S : ι → E →L[𝕜] E}
    {S₀ : E →L[𝕜] E} {a : ℝ} (ha : 0 < a) (hS₀ : a • (1 : E →L[𝕜] E) ≤ S₀)
    (hsa : ∀ᶠ i in l, IsSelfAdjoint (S i)) (hlim : Filter.Tendsto S l (nhds S₀)) :
    ∀ᶠ i in l, (a / 2) • (1 : E →L[𝕜] E) ≤ S i := by
  have hS₀sa : IsSelfAdjoint S₀ :=
    (isStrictlyPositive_of_pos_smul_one_le ha hS₀).nonneg.isSelfAdjoint
  have hclose : ∀ᶠ i in l, ‖S i - S₀‖ < a / 2 := by
    filter_upwards [hlim.eventually_mem (Metric.ball_mem_nhds S₀ (half_pos ha))] with i hi
    simpa only [Metric.mem_ball, dist_eq_norm] using hi
  filter_upwards [hsa, hclose] with i hSi hnorm
  rw [smul_one_le_iff_lowerFormBoundOn hSi, lowerFormBoundOn_iff]
  intro x _
  have h0x : a * ‖x‖ ^ 2 ≤ RCLike.re ⟪S₀ x, x⟫_𝕜 :=
    (lowerFormBoundOn_iff _ ⊤ _).mp ((smul_one_le_iff_lowerFormBoundOn hS₀sa).mp hS₀) x
      Submodule.mem_top
  have hdiff : |RCLike.re ⟪(S i - S₀) x, x⟫_𝕜| ≤ ‖S i - S₀‖ * ‖x‖ ^ 2 := by
    calc |RCLike.re ⟪(S i - S₀) x, x⟫_𝕜|
        ≤ ‖⟪(S i - S₀) x, x⟫_𝕜‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖(S i - S₀) x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (‖S i - S₀‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (le_opNorm _ x) (norm_nonneg x)
      _ = ‖S i - S₀‖ * ‖x‖ ^ 2 := by ring
  have hsub : RCLike.re ⟪S₀ x, x⟫_𝕜 - RCLike.re ⟪S i x, x⟫_𝕜 ≤ ‖S i - S₀‖ * ‖x‖ ^ 2 := by
    have hre : RCLike.re ⟪(S i - S₀) x, x⟫_𝕜 =
        RCLike.re ⟪S i x, x⟫_𝕜 - RCLike.re ⟪S₀ x, x⟫_𝕜 := by
      rw [sub_apply, inner_sub_left, map_sub]
    linarith [(abs_le.mp hdiff).1]
  nlinarith [sq_nonneg ‖x‖]

private lemma tendsto_of_local_lipschitz_at_strictlyPositive {ι : Type*} {l : Filter ι}
    {S : ι → E →L[𝕜] E} {S₀ : E →L[𝕜] E} (F : (E →L[𝕜] E) → (E →L[𝕜] E)) (C : ℝ → ℝ)
    (hS₀ : IsStrictlyPositive S₀) (hsa : ∀ᶠ i in l, IsSelfAdjoint (S i))
    (hlim : Filter.Tendsto S l (nhds S₀))
    (hbound : ∀ {c : ℝ}, 0 < c → ∀ X Y : E →L[𝕜] E,
      c • (1 : E →L[𝕜] E) ≤ X → c • (1 : E →L[𝕜] E) ≤ Y → ‖F X - F Y‖ ≤ C c * ‖X - Y‖) :
    Filter.Tendsto (fun i ↦ F (S i)) l (nhds (F S₀)) := by
  obtain ⟨_, a, ha, hle⟩ := isStrictlyPositive_iff_exists_coercive.mp hS₀
  have hS₀le : a • (1 : E →L[𝕜] E) ≤ S₀ :=
    (smul_one_le_iff_lowerFormBoundOn hS₀.nonneg.isSelfAdjoint).mpr
      ((lowerFormBoundOn_iff _ ⊤ _).mpr fun x _ ↦ by rw [inner_re_symm]; exact hle x)
  have hhalf : (a / 2) • (1 : E →L[𝕜] E) ≤ S₀ :=
    (real_smul_one_le_real_smul_one (by linarith)).trans hS₀le
  have hev := eventually_smul_one_le_of_tendsto ha hS₀le hsa hlim
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M := max (C (a / 2)) 0 + 1
  have hM : 0 < M := by positivity
  have hclose : ∀ᶠ i in l, ‖S i - S₀‖ < ε / M := by
    filter_upwards [hlim.eventually_mem (Metric.ball_mem_nhds S₀ (div_pos hε hM))] with i hi
    simpa only [Metric.mem_ball, dist_eq_norm] using hi
  filter_upwards [hev, hclose] with i hi hci
  rw [dist_eq_norm]
  calc ‖F (S i) - F S₀‖
      ≤ C (a / 2) * ‖S i - S₀‖ := hbound (half_pos ha) (S i) S₀ hi hhalf
    _ ≤ M * ‖S i - S₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_left (C (a / 2)) 0]) (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hci hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- **Dimension-free continuity of `CFC.sqrt` along any filter in the positive cone.** If
`S i → S₀` in operator norm along `l` and `0 ≤ S i` eventually, then `CFC.sqrt (S i) → CFC.sqrt S₀`.
-/
theorem tendsto_cfcSqrt_of_tendsto {ι : Type*} {l : Filter ι} {S : ι → E →L[𝕜] E}
    {S₀ : E →L[𝕜] E} (hS : ∀ᶠ i in l, 0 ≤ S i) (hlim : Filter.Tendsto S l (nhds S₀)) :
    Filter.Tendsto (fun i ↦ CFC.sqrt (S i)) l (nhds (CFC.sqrt S₀)) := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hS₀ : 0 ≤ S₀ := isClosed_setOf_nonneg.mem_of_tendsto hlim hS
  have hmaj : Filter.Tendsto (fun i ↦ 2 * Real.sqrt ‖S i - S₀‖) l (nhds 0) := by
    have hnorm : Filter.Tendsto (fun i ↦ ‖S i - S₀‖) l (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hlim
    have hsqrt : Filter.Tendsto (fun i ↦ Real.sqrt ‖S i - S₀‖) l (nhds (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
    simpa only [Real.sqrt_zero, mul_zero] using hsqrt.const_mul 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [hS] with i hi
  exact norm_cfcSqrt_sub_le_of_nonneg hi hS₀

/-- **Dimension-free continuity of `CFC.sqrt` at strictly positive operators** when the
approximating family is only assumed eventually self-adjoint. -/
theorem tendsto_cfcSqrt_of_tendsto_of_isStrictlyPositive {ι : Type*} {l : Filter ι}
    {S : ι → E →L[𝕜] E} {S₀ : E →L[𝕜] E} (hS₀ : IsStrictlyPositive S₀)
    (hsa : ∀ᶠ i in l, IsSelfAdjoint (S i)) (hlim : Filter.Tendsto S l (nhds S₀)) :
    Filter.Tendsto (fun i ↦ CFC.sqrt (S i)) l (nhds (CFC.sqrt S₀)) :=
  tendsto_of_local_lipschitz_at_strictlyPositive CFC.sqrt (fun c ↦ (2 * Real.sqrt c)⁻¹) hS₀ hsa
    hlim fun hc _ _ hX hY ↦ norm_cfcSqrt_sub_le hc hX hY

/-- **Dimension-free continuity of `invSqrt` at strictly positive operators** along any filter `l`
of eventually self-adjoint operators converging in operator norm. -/
theorem tendsto_invSqrt_of_tendsto {ι : Type*} {l : Filter ι} {S : ι → E →L[𝕜] E}
    {S₀ : E →L[𝕜] E} (hS₀ : IsStrictlyPositive S₀) (hsa : ∀ᶠ i in l, IsSelfAdjoint (S i))
    (hlim : Filter.Tendsto S l (nhds S₀)) :
    Filter.Tendsto (fun i ↦ invSqrt (S i)) l (nhds (invSqrt S₀)) :=
  tendsto_of_local_lipschitz_at_strictlyPositive invSqrt (fun c ↦ (2 * c * Real.sqrt c)⁻¹) hS₀
    hsa hlim fun hc _ _ hX hY ↦ norm_invSqrt_sub_le hc hX hY

end PerturbationBounds

/-! ### Finite-Dimensional Traces and Spectral Distance Formulas -/

section TraceFormulas

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- With respect to any finite orthonormal basis `b`, the trace of a bounded operator `S` is the
sum of its diagonal inner products `∑ i, ⟪b i, S (b i)⟫`. -/
theorem trace_toLinearMap_eq_sum_inner_orthonormalBasis {ι : Type*} [Fintype ι]
    (S : E →L[𝕜] E) (b : OrthonormalBasis ι 𝕜 E) :
    LinearMap.trace 𝕜 E S.toLinearMap = ∑ i, ⟪b i, S (b i)⟫_𝕜 :=
  LinearMap.trace_eq_sum_inner S.toLinearMap b

variable [FiniteDimensional 𝕜 E] [CompleteSpace E]

/-- In finite dimension, the trace of a self-adjoint operator `S` equals the sum of its
eigenvalues. -/
theorem trace_toLinearMap_eq_sum_eigenvalues {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {n : ℕ} (hn : finrank 𝕜 E = n) :
    LinearMap.trace 𝕜 E S.toLinearMap = ∑ i : Fin n, (hS.isSymmetric.eigenvalues hn i : 𝕜) := by
  simpa only [map_sum] using hS.isSymmetric.trace_eq_sum_eigenvalues hn

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- In finite dimension, the trace of `cfc f S` equals the sum of `f` evaluated on the eigenvalues
of `S`. -/
theorem trace_cfc_eq_sum_eigenvalues {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {n : ℕ} (hn : finrank 𝕜 E = n) (f : ℝ → ℝ) :
    LinearMap.trace 𝕜 E (cfc f S).toLinearMap =
      ∑ i : Fin n, (f (hS.isSymmetric.eigenvalues hn i) : 𝕜) := by
  set b := hS.isSymmetric.eigenvectorBasis hn
  rw [trace_toLinearMap_eq_sum_inner_orthonormalBasis _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : S (b i) = (hS.isSymmetric.eigenvalues hn i : 𝕜) • b i :=
    hS.isSymmetric.apply_eigenvectorBasis hn i
  rw [cfc_apply_of_apply_eq_smul f hbi hS, inner_smul_right, inner_self_eq_norm_sq_to_K,
    b.orthonormal.norm_eq_one i, RCLike.ofReal_one, one_pow, mul_one]

/-- In finite dimension, the trace of `CFC.sqrt S` equals the sum of the square roots of the
eigenvalues of `S`. -/
theorem trace_cfcSqrt {S : E →L[𝕜] E} (hS : IsSelfAdjoint S) (hS0 : 0 ≤ S)
    {n : ℕ} (hn : finrank 𝕜 E = n) :
    LinearMap.trace 𝕜 E (CFC.sqrt S).toLinearMap =
      ∑ i : Fin n, (Real.sqrt (hS.isSymmetric.eigenvalues hn i) : 𝕜) := by
  rw [CFC.sqrt_eq_real_sqrt S hS0, cfcₙ_eq_cfc]
  exact trace_cfc_eq_sum_eigenvalues hS hn Real.sqrt

/-- In finite dimension, the trace of `invSqrt S` equals the sum of the inverse square roots of
the eigenvalues of `S`. -/
theorem trace_invSqrt {S : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    {n : ℕ} (hn : finrank 𝕜 E = n) :
    LinearMap.trace 𝕜 E (invSqrt S).toLinearMap =
      ∑ i : Fin n, (((Real.sqrt (hS.isSymmetric.eigenvalues hn i))⁻¹ : ℝ) : 𝕜) := by
  rw [invSqrt_def]
  exact trace_cfc_eq_sum_eigenvalues hS hn (fun t ↦ (Real.sqrt t)⁻¹)

/-- **Bures--Wasserstein squared trace distance to `1`.** In finite dimension, for `0 ≤ S`,
`Re tr(S + 1 - 2 • CFC.sqrt S) = ∑ i, (1 - √(λᵢ S)) ^ 2`. -/
theorem trace_sub_two_mul_cfcSqrt_eq_sum_sq {S : E →L[𝕜] E} (hS : IsSelfAdjoint S) (hS0 : 0 ≤ S)
    {n : ℕ} (hn : finrank 𝕜 E = n) :
    RCLike.re (LinearMap.trace 𝕜 E (S + 1 - (2 : 𝕜) • CFC.sqrt S).toLinearMap) =
      ∑ i : Fin n, (1 - Real.sqrt (hS.isSymmetric.eigenvalues hn i)) ^ 2 := by
  set b := hS.isSymmetric.eigenvectorBasis hn
  have hμ0 : ∀ i : Fin n, 0 ≤ hS.isSymmetric.eigenvalues hn i := by
    rw [← smul_one_le_iff_forall_le_eigenvalues hS hn]
    simpa only [zero_smul] using hS0
  rw [trace_toLinearMap_eq_sum_inner_orthonormalBasis _ b, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set μ : ℝ := hS.isSymmetric.eigenvalues hn i
  have hSb : S (b i) = (μ : 𝕜) • b i := hS.isSymmetric.apply_eigenvectorBasis hn i
  have hsqrtb : CFC.sqrt S (b i) = (Real.sqrt μ : 𝕜) • b i :=
    cfcSqrt_apply_eigenvectorBasis hS hS0 hn i
  have happly : (S + 1 - (2 : 𝕜) • CFC.sqrt S) (b i) =
      ((μ + 1 - 2 * Real.sqrt μ : ℝ) : 𝕜) • b i := by
    simp only [sub_apply, add_apply, one_apply_eq_self, smul_apply, hSb, hsqrtb, smul_smul]
    push_cast
    module
  rw [happly, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one i,
    RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re]
  nlinarith [Real.sq_sqrt (hμ0 i)]

end TraceFormulas

/-! ### Non-Vacuity and Sharpness Witnesses -/

section NonVacuityAndSharpness

/-- Diagonal bounded linear operator `(x₀, x₁) ↦ (d₀ x₀, d₁ x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
def diagFinTwo (d₀ d₁ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![d₀ * x 0, d₁ * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

/-- Skew-symmetric rotation generator `(x₀, x₁) ↦ (-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def skewFinTwo : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![-x 1, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

@[simp, grind =]
theorem diagFinTwo_apply (d₀ d₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagFinTwo d₀ d₁ x = WithLp.toLp 2 ![d₀ * x 0, d₁ * x 1] := rfl

@[simp, grind =]
theorem skewFinTwo_apply (x : EuclideanSpace ℝ (Fin 2)) :
    skewFinTwo x = WithLp.toLp 2 ![-x 1, x 0] := rfl

private lemma diagFinTwo_nonneg {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    0 ≤ diagFinTwo d₀ d₁ := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [coe_coe, diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [reApplyInnerSelf_apply, RCLike.re_to_real, diagFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma opNorm_diagFinTwo_le {d₀ d₁ C : ℝ} (hC : 0 ≤ C) (h₀ : |d₀| ≤ C) (h₁ : |d₁| ≤ C) :
    ‖diagFinTwo d₀ d₁‖ ≤ C := by
  refine opNorm_le_bound _ hC fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [diagFinTwo_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hsq0 : d₀ ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg d₀]) h₀
  have hsq1 : d₁ ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg d₁]) h₁
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma norm_one_finTwo :
    ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ = 1 :=
  ContinuousLinearMap.norm_id

/-- Non-vacuity separation witness on `EuclideanSpace ℝ (Fin 2)`: the rank-one projection
`diagFinTwo 1 0` is nonzero and positive with `CFC.sqrt P = P`, yet not strictly positive. -/
theorem witness_positive_not_strictlyPositive_finTwo :
    diagFinTwo 1 0 ≠ 0 ∧ 0 ≤ diagFinTwo 1 0 ∧ ¬ IsStrictlyPositive (diagFinTwo 1 0) ∧
      CFC.sqrt (diagFinTwo 1 0) = diagFinTwo 1 0 := by
  have hne : diagFinTwo 1 0 ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun h0 (WithLp.toLp 2 ![1, 0]))
    norm_num at h
  have hpos : 0 ≤ diagFinTwo 1 0 := diagFinTwo_nonneg zero_le_one le_rfl
  have hnotsp : ¬ IsStrictlyPositive (diagFinTwo 1 0) := by
    intro hsp
    have hzero : diagFinTwo 1 0 (WithLp.toLp 2 ![0, 1]) = 0 := by
      ext i; fin_cases i <;> simp
    have h01 : WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ) = 0 :=
      (isUnit_iff_bijective.mp hsp.isUnit).injective (hzero.trans (map_zero _).symm)
    have h10 : (1 : ℝ) = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h01
    norm_num at h10
  have hidem : diagFinTwo 1 0 ∘L diagFinTwo 1 0 = diagFinTwo 1 0 := by
    ext x i; fin_cases i <;> simp
  exact ⟨hne, hpos, hnotsp, ((eq_cfcSqrt_iff hpos).mpr ⟨hpos, hidem⟩).symm⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: `diagFinTwo 1 4` is strictly positive with
two-sided Loewner bounds `1 • 1 ≤ S ≤ 4 • 1`, exact `CFC.sqrt S = diagFinTwo 1 2`, exact
`invSqrt S = diagFinTwo 1 2⁻¹`, and positive trace distance `1` to `1`. -/
theorem witness_diagOneFour_finTwo :
    IsStrictlyPositive (diagFinTwo 1 4) ∧
      (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ diagFinTwo 1 4 ∧
      diagFinTwo 1 4 ≤ (4 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ∧
      CFC.sqrt (diagFinTwo 1 4) = diagFinTwo 1 2 ∧
      invSqrt (diagFinTwo 1 4) = diagFinTwo 1 (2 : ℝ)⁻¹ ∧
      RCLike.re (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (diagFinTwo 1 4 + 1 - (2 : ℝ) • CFC.sqrt (diagFinTwo 1 4)).toLinearMap) = 1 := by
  have hlo : (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ diagFinTwo 1 4 := by
    rw [le_def, ← nonneg_iff_isPositive]
    have heq : diagFinTwo 1 4 - (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) =
        diagFinTwo 0 3 := by
      ext x i; fin_cases i <;> simp; ring
    rw [heq]
    exact diagFinTwo_nonneg (d₀ := 0) (d₁ := 3) (by norm_num) (by norm_num)
  have hhi : diagFinTwo 1 4 ≤ (4 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) := by
    rw [le_def, ← nonneg_iff_isPositive]
    have heq : (4 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) - diagFinTwo 1 4 =
        diagFinTwo 3 0 := by
      ext x i; fin_cases i <;> simp; ring
    rw [heq]
    exact diagFinTwo_nonneg (d₀ := 3) (d₁ := 0) (by norm_num) (by norm_num)
  have hsp : IsStrictlyPositive (diagFinTwo 1 4) :=
    isStrictlyPositive_of_pos_smul_one_le zero_lt_one hlo
  have h12_sq : diagFinTwo 1 2 ∘L diagFinTwo 1 2 = diagFinTwo 1 4 := by
    ext x i; fin_cases i <;> simp; ring
  have hsqrt : CFC.sqrt (diagFinTwo 1 4) = diagFinTwo 1 2 :=
    ((eq_cfcSqrt_iff hsp.nonneg).mpr ⟨diagFinTwo_nonneg zero_le_one (by norm_num), h12_sq⟩).symm
  have hhalf_conj : diagFinTwo 1 (2 : ℝ)⁻¹ ∘L diagFinTwo 1 4 ∘L diagFinTwo 1 (2 : ℝ)⁻¹ = 1 := by
    ext x i; fin_cases i <;> simp; ring
  have hinv : invSqrt (diagFinTwo 1 4) = diagFinTwo 1 (2 : ℝ)⁻¹ :=
    ((eq_invSqrt_iff hsp).mpr ⟨diagFinTwo_nonneg zero_le_one (by norm_num), hhalf_conj⟩).symm
  have htr : RCLike.re (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (diagFinTwo 1 4 + 1 - (2 : ℝ) • CFC.sqrt (diagFinTwo 1 4)).toLinearMap) = 1 := by
    rw [hsqrt, trace_toLinearMap_eq_sum_inner_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    norm_num
  exact ⟨hsp, hlo, hhi, hsqrt, hinv, htr⟩

/-- Non-scalar perturbation witness on `EuclideanSpace ℝ (Fin 2)` for `diag(4, 1)` and `diag(9, 1)`
with lower bound `1 • 1`. -/
theorem witness_sylvester_nonscalar_finTwo :
    let S := diagFinTwo 4 1
    let T := diagFinTwo 9 1
    ‖CFC.sqrt S - CFC.sqrt T‖ = 1 ∧ ‖invSqrt S - invSqrt T‖ = 6⁻¹ ∧ ‖S - T‖ = 5 ∧
      ‖CFC.sqrt S - CFC.sqrt T‖ ≤ (2 * Real.sqrt 1)⁻¹ * ‖S - T‖ ∧
      ‖invSqrt S - invSqrt T‖ ≤ (2 * 1 * Real.sqrt 1)⁻¹ * ‖S - T‖ := by
  intro S T
  have hSlo : (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ S := by
    rw [le_def, ← nonneg_iff_isPositive,
      show S - (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) = diagFinTwo 3 0 by
        ext x i; fin_cases i <;> simp [S]; ring]
    exact diagFinTwo_nonneg (d₀ := 3) (d₁ := 0) (by norm_num) (by norm_num)
  have hTlo : (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ T := by
    rw [le_def, ← nonneg_iff_isPositive,
      show T - (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) = diagFinTwo 8 0 by
        ext x i; fin_cases i <;> simp [T]; ring]
    exact diagFinTwo_nonneg (d₀ := 8) (d₁ := 0) (by norm_num) (by norm_num)
  have hSsp : IsStrictlyPositive S := isStrictlyPositive_of_pos_smul_one_le zero_lt_one hSlo
  have hTsp : IsStrictlyPositive T := isStrictlyPositive_of_pos_smul_one_le zero_lt_one hTlo
  have hsqrtS : CFC.sqrt S = diagFinTwo 2 1 :=
    ((eq_cfcSqrt_iff hSsp.nonneg).mpr ⟨diagFinTwo_nonneg (by norm_num) zero_le_one,
      by ext x i; fin_cases i <;> simp [S]; ring⟩).symm
  have hsqrtT : CFC.sqrt T = diagFinTwo 3 1 :=
    ((eq_cfcSqrt_iff hTsp.nonneg).mpr ⟨diagFinTwo_nonneg (by norm_num) zero_le_one,
      by ext x i; fin_cases i <;> simp [T]; ring⟩).symm
  have hinvS : invSqrt S = diagFinTwo (2 : ℝ)⁻¹ 1 :=
    ((eq_invSqrt_iff hSsp).mpr ⟨diagFinTwo_nonneg (by norm_num) zero_le_one,
      by ext x i; fin_cases i <;> simp [S]; ring⟩).symm
  have hinvT : invSqrt T = diagFinTwo (3 : ℝ)⁻¹ 1 :=
    ((eq_invSqrt_iff hTsp).mpr ⟨diagFinTwo_nonneg (by norm_num) zero_le_one,
      by ext x i; fin_cases i <;> simp [T]; ring⟩).symm
  have hnorm_diff (d₀ : ℝ) : ‖diagFinTwo d₀ 0‖ = |d₀| := by
    refine le_antisymm
      (opNorm_diagFinTwo_le (abs_nonneg d₀) le_rfl (by simp)) ?_
    have hunit : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    have hle := le_opNorm (diagFinTwo d₀ 0) (WithLp.toLp 2 ![1, 0])
    rw [hunit, mul_one] at hle
    have hnorm_val : ‖diagFinTwo d₀ 0 (WithLp.toLp 2 ![1, 0])‖ = |d₀| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg d₀), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    rwa [hnorm_val] at hle
  have hnd : ‖CFC.sqrt S - CFC.sqrt T‖ = 1 := by
    rw [show CFC.sqrt S - CFC.sqrt T = diagFinTwo (-1) 0 by
      rw [hsqrtS, hsqrtT]; ext x i; fin_cases i <;> simp; ring, hnorm_diff]; norm_num
  have hni : ‖invSqrt S - invSqrt T‖ = 6⁻¹ := by
    rw [show invSqrt S - invSqrt T = diagFinTwo (6⁻¹) 0 by
      rw [hinvS, hinvT]; ext x i; fin_cases i <;> simp; ring, hnorm_diff,
      abs_of_pos (by norm_num)]
  have hnST : ‖S - T‖ = 5 := by
    rw [show S - T = diagFinTwo (-5) 0 by ext x i; fin_cases i <;> simp [S, T]; ring,
      hnorm_diff]; norm_num
  exact ⟨hnd, hni, hnST, norm_cfcSqrt_sub_le zero_lt_one hSlo hTlo,
    norm_invSqrt_sub_le zero_lt_one hSlo hTlo⟩

/-- **Exact sharpness of the Sylvester perturbation constants.** On `EuclideanSpace ℝ (Fin 2)`,
the pair `S = 4 • 1` and `T = 1` attains equality in both `norm_cfcSqrt_sub_le_of_bounds` and
`norm_invSqrt_sub_le_of_bounds`. -/
theorem witness_perturbation_sharpness_finTwo :
    let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (4 : ℝ) • 1
    let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 1
    ‖CFC.sqrt S - CFC.sqrt T‖ = (Real.sqrt 4 + Real.sqrt 1)⁻¹ * ‖S - T‖ ∧
      ‖invSqrt S - invSqrt T‖ =
        (Real.sqrt 4 * Real.sqrt 1 * (Real.sqrt 4 + Real.sqrt 1))⁻¹ * ‖S - T‖ := by
  intro S T
  have hST : ‖S - T‖ = 3 := by
    rw [show S - T = (3 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) by
      simp only [S, T]; module, norm_smul, Real.norm_of_nonneg (by norm_num), norm_one_finTwo,
      mul_one]
  have hSnonneg : 0 ≤ S := by
    simpa only [S, zero_smul] using
      real_smul_one_le_real_smul_one (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (by norm_num : (0 : ℝ) ≤ 4)
  have hSsp : IsStrictlyPositive S :=
    isStrictlyPositive_of_pos_smul_one_le (by norm_num : (0 : ℝ) < 4) le_rfl
  have hsqrtS : CFC.sqrt S = (2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) := by
    refine ((eq_cfcSqrt_iff hSnonneg).mpr ⟨?_, by ext x i; simp [S]; ring⟩).symm
    simpa only [zero_smul] using
      real_smul_one_le_real_smul_one (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (by norm_num : (0 : ℝ) ≤ 2)
  have hinvS : invSqrt S = (2 : ℝ)⁻¹ • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) := by
    refine ((eq_invSqrt_iff hSsp).mpr ⟨?_, by ext x i; simp [S]; ring⟩).symm
    simpa only [zero_smul] using
      real_smul_one_le_real_smul_one (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · have hdiff : CFC.sqrt S - CFC.sqrt T = (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) := by
      rw [hsqrtS, CFC.sqrt_one]; module
    rw [hdiff, norm_smul, norm_one, norm_one_finTwo, hST, hsqrt4, Real.sqrt_one]; norm_num
  · have hdiff : invSqrt S - invSqrt T =
        (-(1 / 2 : ℝ)) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) := by
      rw [hinvS, invSqrt_one]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, norm_one_finTwo, hST, hsqrt4, Real.sqrt_one]; norm_num

/-- **Necessity of self-adjointness in `tendsto_cfcSqrt_of_tendsto`.** On
`EuclideanSpace ℝ (Fin 2)`, `S n = 1 + (n + 1)⁻¹ • skewFinTwo` converges to `1` in operator norm,
yet `CFC.sqrt (S n) = 0` for all `n`. -/
theorem witness_nonselfadjoint_sqrt_discontinuous_finTwo :
    let S : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun n ↦ 1 + ((n + 1 : ℝ)⁻¹) • skewFinTwo
    Filter.Tendsto S Filter.atTop (nhds 1) ∧
      (∀ n, CFC.sqrt (S n) = 0) ∧
      ¬ Filter.Tendsto (fun n ↦ CFC.sqrt (S n)) Filter.atTop (nhds (CFC.sqrt 1)) := by
  intro S
  have hlim : Filter.Tendsto S Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • skewFinTwo) Filter.atTop (nhds 0) := by
      simpa only [one_div, zero_smul] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const skewFinTwo)
    simpa only [S, add_zero] using tendsto_const_nhds.add h0
  have hzero : ∀ n, CFC.sqrt (S n) = 0 := by
    intro n
    refine CFC.sqrt_of_not_nonneg fun hnn ↦ ?_
    have hsym := (nonneg_iff_isPositive.mp hnn).isSelfAdjoint.isSymmetric
    have hpair := hsym (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1])
    simp only [S, coe_coe, add_apply, one_apply_eq_self, smul_apply, skewFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hpair
    have hpos : (0 : ℝ) < ((n + 1 : ℝ)⁻¹) := inv_pos.mpr (by positivity)
    linarith
  have hnot : ¬ Filter.Tendsto (fun n ↦ CFC.sqrt (S n)) Filter.atTop (nhds (CFC.sqrt 1)) := by
    intro hconv
    have hconst : Filter.Tendsto (fun n ↦ CFC.sqrt (S n)) Filter.atTop (nhds 0) := by
      simp only [hzero]; exact tendsto_const_nhds
    have h01 : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
      have heq := tendsto_nhds_unique hconst hconv
      rwa [CFC.sqrt_one] at heq
    have hnorm := congrArg
      (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ ‖A‖) h01
    rw [norm_zero, norm_one_finTwo] at hnorm
    norm_num at hnorm
  exact ⟨hlim, hzero, hnot⟩

end NonVacuityAndSharpness

end ContinuousLinearMap

