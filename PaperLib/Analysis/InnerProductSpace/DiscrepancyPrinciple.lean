module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.TikhonovConvergence

/-!
# Resolvent Perturbation and Morozov's Discrepancy Principle for Operator Tikhonov Regularization

Perturbation stability of the operator-level Tikhonov regularization map
`T.tikhonovOp hlam = (T^* T + lam • id_H)⁻¹ ∘ T^*`, dual-resolvent analysis of the Tikhonov
residual `T (T.tikhonovOp hlam y) - y`, and Morozov's discrepancy principle for bounded linear
operators `T : H →L[𝕜] K` between complete inner product spaces over `𝕜` (`[RCLike 𝕜]`).

Starting from the first resolvent identity for `(T^* T + lam I)⁻¹`, we establish quantitative
parameter- and data-perturbation bounds and joint continuity of `(lam, y) ↦ T.tikhonovOp hlam y`
for `lam > 0`. Using the dual resolvent identity
`T (T.tikhonovOp hlam y) - y = -(lam : 𝕜) • (T T^* + lam I)⁻¹ y` and exact variational excess,
we prove that the residual norm `lam ↦ ‖T (T.tikhonovOp hlam y) - y‖` is continuous and monotone
on `(0, ∞)`, strictly increasing if and only if `T^* y ≠ 0`, `1`-Lipschitz in `y`, and converges
to `‖(range T)ᗮ.starProjection y‖` as `lam → 0⁺` and to `‖y‖` as `lam → ∞`. Consequently, for
every discrepancy level `r` strictly between `‖(range T)ᗮ.starProjection y‖` and `‖y‖`, Morozov's
discrepancy equation admits a unique positive root `T.discrepancyParam r y`, which depends
continuously on `(r, y)` and yields strong zero-noise convergence to the bounded Moore–Penrose
pseudoinverse `T.moorePenrose hT y` for closed-range (and in particular finite-dimensional-domain)
operators.

## Main declarations

- Resolvent perturbation & stability: `tikhonovNormalEquiv_symm_sub`,
  `tikhonovOp_sub_tikhonovOp_same_data`, `norm_tikhonovOp_sub_tikhonovOp_same_data_le`,
  `norm_tikhonovOp_sub_tikhonovOp_le`, `tendsto_tikhonovOp_of_tendsto`,
  `continuousOn_tikhonovOp_param`, `tikhonovOp_apply_mem_ker_orthogonal`.
- Residual & dual resolvent: `tikhonovResidual`, `tikhonovResidual_def`,
  `tikhonovResidual_of_pos`, `tikhonovResidual_of_nonpos`, `tikhonovResidual_zero_data`,
  `tikhonovResidualNorm`, `tikhonovResidualNorm_def`, `tikhonovResidualNorm_of_pos`,
  `tikhonovResidualNorm_zero_data`, `tikhonovResidualNorm_nonneg`,
  `tikhonovResidual_of_pos_eq_neg_smul`, `continuousOn_tikhonovResidualNorm`,
  `norm_tikhonovResidual_sub_le`, `lipschitzWith_tikhonovResidual`,
  `lipschitzWith_tikhonovResidualNorm`, `continuous_tikhonovResidualNorm_data`.
- Monotonicity & limits: `mul_sub_sq_tikhonovResidualNorm_eq`, `monotoneOn_tikhonovResidualNorm`,
  `strictMonoOn_tikhonovResidualNorm_iff`, `tikhonovResidualNorm_le_norm`,
  `norm_orthogonal_range_proj_le_tikhonovResidualNorm`, `tendsto_tikhonovResidual_nhdsGT_zero`,
  `tendsto_tikhonovResidualNorm_nhdsGT_zero`, `tendsto_tikhonovResidual_atTop`,
  `tendsto_tikhonovResidualNorm_atTop`.
- Morozov discrepancy principle: `existsUnique_tikhonovResidualNorm_eq`,
  `existsUnique_tikhonovResidualNorm_eq_iff`, `discrepancyParam`, `discrepancyParam_def`,
  `discrepancyParam_pos`, `discrepancyParam_nonneg`, `discrepancyParam_eq_zero_of_not_mem`,
  `tikhonovResidualNorm_discrepancyParam`, `eq_discrepancyParam_iff`,
  `discrepancyParam_eq_of_tikhonovResidualNorm_eq`, `tendsto_discrepancyParam`,
  `tendsto_tikhonovOp_discrepancyParam`, `norm_tikhonovOp_discrepancyParam_le`,
  `eventually_discrepancyParam_pos`, `norm_tikhonovOp_discrepancyParam_sub_moorePenrose_le`,
  `tendsto_tikhonovOp_discrepancyParam_zero_of_isClosed_range`,
  `tendsto_tikhonovOp_discrepancyParam_zero`.
- Concrete witnesses: `tikhonovResidual_id_real`, `tikhonovResidualNorm_id_real`,
  `discrepancyParam_id_real`, `exists_discrepancyPrinciple_finTwo_witness`.

## References

* Davide Bianchi, Davide Evangelista, Stefano Aleotti, Marco Donatelli, Elena Loli Piccolomini,
  et al., *A data-dependent regularization method based on the graph Laplacian*,
  arXiv:2312.16936 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

section Discrepancy

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-! ### First resolvent identity and Tikhonov operator stability -/

/-- First resolvent identity for the Tikhonov normal operator inverse: for `0 < lam₁` and
`0 < lam₂`,
`(T^* T + lam₁ I)⁻¹ - (T^* T + lam₂ I)⁻¹ = (lam₂ - lam₁) • (T^* T + lam₁ I)⁻¹ (T^* T + lam₂ I)⁻¹`.
-/
theorem tikhonovNormalEquiv_symm_sub (T : H →L[𝕜] K) {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    (T.tikhonovNormalEquiv h₁).symm.toContinuousLinearMap -
        (T.tikhonovNormalEquiv h₂).symm.toContinuousLinearMap =
      ((lam₂ - lam₁ : ℝ) : 𝕜) •
        ((T.tikhonovNormalEquiv h₁).symm.toContinuousLinearMap.comp
          (T.tikhonovNormalEquiv h₂).symm.toContinuousLinearMap) := by
  ext x
  simp only [sub_apply, smul_apply, comp_apply, ContinuousLinearEquiv.coe_coe]
  apply (T.tikhonovNormalEquiv h₁).injective
  simp only [tikhonovNormalEquiv_apply, map_sub, map_smul,
    T.tikhonovNormalOp_tikhonovNormalEquiv_symm h₁]
  have hx₂ : T.tikhonovNormalOp lam₂ ((T.tikhonovNormalEquiv h₂).symm x) = x :=
    T.tikhonovNormalOp_tikhonovNormalEquiv_symm h₂ x
  nth_rw 1 [← hx₂]
  rw [tikhonovNormalOp_apply, tikhonovNormalOp_apply, sub_smul]
  abel

/-- Parameter-perturbation identity for `tikhonovOp` at fixed data `y : K`. -/
theorem tikhonovOp_sub_tikhonovOp_same_data (T : H →L[𝕜] K) {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (y : K) :
    T.tikhonovOp h₁ y - T.tikhonovOp h₂ y =
      ((lam₂ - lam₁ : ℝ) : 𝕜) • (T.tikhonovNormalEquiv h₁).symm (T.tikhonovOp h₂ y) := by
  have h := DFunLike.congr_fun (T.tikhonovNormalEquiv_symm_sub h₁ h₂) (T.adjoint y)
  simpa only [sub_apply, smul_apply, comp_apply, ContinuousLinearEquiv.coe_coe,
    ← tikhonovOp_apply] using h

/-- Quantitative parameter-perturbation bound for `tikhonovOp` at fixed data `y : K`:
`‖T.tikhonovOp h₁ y - T.tikhonovOp h₂ y‖ ≤ |lam₂ - lam₁| / (2 * lam₁ * √lam₂) * ‖y‖`. -/
theorem norm_tikhonovOp_sub_tikhonovOp_same_data_le (T : H →L[𝕜] K) {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (y : K) :
    ‖T.tikhonovOp h₁ y - T.tikhonovOp h₂ y‖ ≤
      |lam₂ - lam₁| / (2 * lam₁ * Real.sqrt lam₂) * ‖y‖ := by
  rw [T.tikhonovOp_sub_tikhonovOp_same_data h₁ h₂ y, norm_smul, RCLike.norm_ofReal]
  calc |lam₂ - lam₁| * ‖(T.tikhonovNormalEquiv h₁).symm (T.tikhonovOp h₂ y)‖
      ≤ |lam₂ - lam₁| *
          (‖(T.tikhonovNormalEquiv h₁).symm.toContinuousLinearMap‖ * ‖T.tikhonovOp h₂ y‖) := by
        gcongr; exact (T.tikhonovNormalEquiv h₁).symm.toContinuousLinearMap.le_opNorm _
    _ ≤ |lam₂ - lam₁| * (lam₁⁻¹ * ((2 * Real.sqrt lam₂)⁻¹ * ‖y‖)) := by
        gcongr
        · exact T.norm_tikhonovNormalEquiv_symm_le h₁
        · exact T.norm_tikhonovOp_apply_le h₂ y
    _ = |lam₂ - lam₁| / (2 * lam₁ * Real.sqrt lam₂) * ‖y‖ := by
        have h1 : lam₁ ≠ 0 := h₁.ne'
        have h2 : Real.sqrt lam₂ ≠ 0 := (Real.sqrt_pos.mpr h₂).ne'
        field_simp [h1, h2]

/-- Joint parameter- and data-perturbation bound for `tikhonovOp`. -/
theorem norm_tikhonovOp_sub_tikhonovOp_le (T : H →L[𝕜] K) {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (y₁ y₂ : K) :
    ‖T.tikhonovOp h₁ y₁ - T.tikhonovOp h₂ y₂‖ ≤
      |lam₂ - lam₁| / (2 * lam₁ * Real.sqrt lam₂) * ‖y₁‖ +
        (2 * Real.sqrt lam₂)⁻¹ * ‖y₁ - y₂‖ := by
  have hsplit : T.tikhonovOp h₁ y₁ - T.tikhonovOp h₂ y₂ =
      (T.tikhonovOp h₁ y₁ - T.tikhonovOp h₂ y₁) + T.tikhonovOp h₂ (y₁ - y₂) := by
    rw [map_sub]
    abel
  calc ‖T.tikhonovOp h₁ y₁ - T.tikhonovOp h₂ y₂‖
      = ‖(T.tikhonovOp h₁ y₁ - T.tikhonovOp h₂ y₁) + T.tikhonovOp h₂ (y₁ - y₂)‖ := by rw [hsplit]
    _ ≤ ‖T.tikhonovOp h₁ y₁ - T.tikhonovOp h₂ y₁‖ + ‖T.tikhonovOp h₂ (y₁ - y₂)‖ :=
        norm_add_le _ _
    _ ≤ |lam₂ - lam₁| / (2 * lam₁ * Real.sqrt lam₂) * ‖y₁‖ +
          (2 * Real.sqrt lam₂)⁻¹ * ‖y₁ - y₂‖ :=
        add_le_add (T.norm_tikhonovOp_sub_tikhonovOp_same_data_le h₁ h₂ y₁)
          (T.norm_tikhonovOp_apply_le h₂ (y₁ - y₂))

/-- Joint continuity of `(lam, y) ↦ T.tikhonovOp h y` along any filter `l` where `lam → lam₀ > 0`
and `y → y₀`. -/
theorem tendsto_tikhonovOp_of_tendsto (T : H →L[𝕜] K) {ι : Type*} {l : Filter ι}
    {lam : ι → ℝ} {y : ι → K} {lam₀ : ℝ} {y₀ : K}
    (hlam₀ : 0 < lam₀) (hlam : Tendsto lam l (𝓝 lam₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun k ↦ if h : 0 < lam k then T.tikhonovOp h (y k) else 0) l
      (𝓝 (T.tikhonovOp hlam₀ y₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpos : ∀ᶠ k in l, 0 < lam k := hlam.eventually (Ioi_mem_nhds hlam₀)
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (lam k)) l (𝓝 (Real.sqrt lam₀)) :=
    (Real.continuous_sqrt.tendsto lam₀).comp hlam
  have hden_ne : 2 * lam₀ * Real.sqrt lam₀ ≠ 0 := by positivity
  have h2rt_ne : 2 * Real.sqrt lam₀ ≠ 0 := by positivity
  have hterm1 : Tendsto
      (fun k ↦ |lam k - lam₀| / (2 * lam₀ * Real.sqrt (lam k)) * ‖y₀‖) l (𝓝 0) := by
    have habs : Tendsto (fun k ↦ |lam k - lam₀|) l (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hlam.sub (tendsto_const_nhds (x := lam₀))).abs
    simpa only [Pi.div_apply, zero_div, zero_mul] using
      (habs.div (tendsto_const_nhds.mul hsqrt) hden_ne).mul (tendsto_const_nhds (x := ‖y₀‖))
  have hterm2 : Tendsto (fun k ↦ (2 * Real.sqrt (lam k))⁻¹ * ‖y₀ - y k‖) l (𝓝 0) := by
    have hyn : Tendsto (fun k ↦ ‖y₀ - y k‖) l (𝓝 0) := by
      simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := y₀)).sub hy).norm
    simpa only [mul_zero] using ((tendsto_const_nhds.mul hsqrt).inv₀ h2rt_ne).mul hyn
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [add_zero] using hterm1.add hterm2)
  filter_upwards [hpos] with k hk
  rw [dite_eq_left hk, norm_sub_rev]
  exact T.norm_tikhonovOp_sub_tikhonovOp_le hlam₀ hk y₀ (y k)

/-- Continuity of the Tikhonov regularization curve `lam ↦ T.tikhonovOp h y` on `(0, ∞)` for
every fixed datum `y : K`. -/
theorem continuousOn_tikhonovOp_param (T : H →L[𝕜] K) (y : K) :
    ContinuousOn (fun lam : ℝ ↦ if h : 0 < lam then T.tikhonovOp h y else 0) (Set.Ioi 0) := by
  intro lam₀ hlam₀
  have hpos : 0 < lam₀ := hlam₀
  have hlim := T.tendsto_tikhonovOp_of_tendsto hpos
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) (tendsto_const_nhds (x := y))
  simpa only [ContinuousWithinAt, id_eq, dite_eq_left hpos] using hlim

/-- Every Tikhonov regularized solution `T.tikhonovOp hlam y` lies in `(ker T)ᗮ`. -/
theorem tikhonovOp_apply_mem_ker_orthogonal (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (y : K) :
    T.tikhonovOp hlam y ∈ (LinearMap.ker (T : H →ₗ[𝕜] K))ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro z hz
  have hTz : T z = 0 := LinearMap.mem_ker.mp hz
  have hel := T.inner_sub_add_tikhonovOp_eq_zero hlam y z
  rw [hTz, inner_zero_right, zero_add] at hel
  have hlam_ne : (lam : 𝕜) ≠ 0 := by exact_mod_cast hlam.ne'
  exact (mul_eq_zero.mp hel).resolve_left hlam_ne

/-! ### Tikhonov residual and dual resolvent identity -/

/-- The Tikhonov residual `T (T.tikhonovOp h y) - y` for `0 < lam`, extended by `-y` for
`lam ≤ 0`. -/
def tikhonovResidual (T : H →L[𝕜] K) (lam : ℝ) (y : K) : K :=
  if h : 0 < lam then T (T.tikhonovOp h y) - y else -y

/-- Definitional equation for `ContinuousLinearMap.tikhonovResidual`. -/
theorem tikhonovResidual_def (T : H →L[𝕜] K) (lam : ℝ) (y : K) :
    T.tikhonovResidual lam y = if h : 0 < lam then T (T.tikhonovOp h y) - y else -y := by rfl

@[simp, grind =]
theorem tikhonovResidual_of_pos (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (y : K) :
    T.tikhonovResidual lam y = T (T.tikhonovOp hlam y) - y := by
  rw [tikhonovResidual_def, dite_eq_left hlam]

@[simp, grind =]
theorem tikhonovResidual_of_nonpos (T : H →L[𝕜] K) {lam : ℝ} (hlam : lam ≤ 0) (y : K) :
    T.tikhonovResidual lam y = -y := by
  rw [tikhonovResidual_def, dite_eq_right (not_lt.mpr hlam)]

@[simp, grind =]
theorem tikhonovResidual_zero_data (T : H →L[𝕜] K) (lam : ℝ) :
    T.tikhonovResidual lam 0 = 0 := by
  by_cases h : 0 < lam
  · simp [tikhonovResidual_of_pos, h]
  · simp [tikhonovResidual_of_nonpos, not_lt.mp h]

/-- Norm of the Tikhonov residual `‖T.tikhonovResidual lam y‖`. -/
def tikhonovResidualNorm (T : H →L[𝕜] K) (lam : ℝ) (y : K) : ℝ :=
  ‖T.tikhonovResidual lam y‖

/-- Definitional equation for `ContinuousLinearMap.tikhonovResidualNorm`. -/
theorem tikhonovResidualNorm_def (T : H →L[𝕜] K) (lam : ℝ) (y : K) :
    T.tikhonovResidualNorm lam y = ‖T.tikhonovResidual lam y‖ := by rfl

@[simp, grind =]
theorem tikhonovResidualNorm_of_pos (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (y : K) :
    T.tikhonovResidualNorm lam y = ‖T (T.tikhonovOp hlam y) - y‖ := by
  rw [tikhonovResidualNorm_def, T.tikhonovResidual_of_pos hlam]

@[simp, grind =]
theorem tikhonovResidualNorm_zero_data (T : H →L[𝕜] K) (lam : ℝ) :
    T.tikhonovResidualNorm lam 0 = 0 := by
  rw [tikhonovResidualNorm_def, T.tikhonovResidual_zero_data, norm_zero]

/-- Nonnegativity of the Tikhonov residual norm. -/
theorem tikhonovResidualNorm_nonneg (T : H →L[𝕜] K) (lam : ℝ) (y : K) :
    0 ≤ T.tikhonovResidualNorm lam y :=
  norm_nonneg _

/-- Dual resolvent identity for the Tikhonov residual: for `0 < lam`,
`T (T.tikhonovOp hlam y) - y = -(lam : 𝕜) • (T.adjoint.tikhonovNormalEquiv hlam).symm y`. -/
theorem tikhonovResidual_of_pos_eq_neg_smul (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (y : K) :
    T (T.tikhonovOp hlam y) - y =
      -(lam : 𝕜) • (T.adjoint.tikhonovNormalEquiv hlam).symm y := by
  apply (T.adjoint.tikhonovNormalEquiv hlam).injective
  rw [tikhonovNormalEquiv_apply, tikhonovNormalEquiv_apply, map_smul,
    T.adjoint.tikhonovNormalOp_tikhonovNormalEquiv_symm hlam, tikhonovNormalOp_apply,
    adjoint_adjoint, map_sub, map_sub, smul_sub]
  have hnorm : T.adjoint (T (T.tikhonovOp hlam y)) + (lam : 𝕜) • T.tikhonovOp hlam y =
      T.adjoint y := by
    simpa only [tikhonovNormalOp_apply] using T.tikhonovNormalOp_tikhonovOp hlam y
  have hTnorm : T (T.adjoint (T (T.tikhonovOp hlam y))) + (lam : 𝕜) • T (T.tikhonovOp hlam y) =
      T (T.adjoint y) := by
    simpa only [map_add, map_smul] using congrArg T hnorm
  rw [neg_smul]
  calc T (T.adjoint (T (T.tikhonovOp hlam y))) - T (T.adjoint y) +
          ((lam : 𝕜) • T (T.tikhonovOp hlam y) - (lam : 𝕜) • y)
      = (T (T.adjoint (T (T.tikhonovOp hlam y))) + (lam : 𝕜) • T (T.tikhonovOp hlam y)) -
          T (T.adjoint y) - (lam : 𝕜) • y := by abel
    _ = -((lam : 𝕜) • y) := by rw [hTnorm, sub_self, zero_sub]

/-- Continuity of the Tikhonov residual norm in the regularization parameter on `(0, ∞)`. -/
theorem continuousOn_tikhonovResidualNorm (T : H →L[𝕜] K) (y : K) :
    ContinuousOn (fun lam : ℝ ↦ T.tikhonovResidualNorm lam y) (Set.Ioi 0) := by
  have hcont : ContinuousOn
      (fun lam : ℝ ↦ ‖T (if h : 0 < lam then T.tikhonovOp h y else 0) - y‖) (Set.Ioi 0) :=
    ((T.continuous.comp_continuousOn (T.continuousOn_tikhonovOp_param y)).sub
      continuousOn_const).norm
  refine hcont.congr fun lam hlam ↦ ?_
  have hpos : 0 < lam := hlam
  simp only [T.tikhonovResidualNorm_of_pos hpos, dite_eq_left hpos]

/-- Upper bound `T.tikhonovResidualNorm lam y ≤ ‖y‖` for every `lam : ℝ` and `y : K`. -/
theorem tikhonovResidualNorm_le_norm (T : H →L[𝕜] K) (lam : ℝ) (y : K) :
    T.tikhonovResidualNorm lam y ≤ ‖y‖ := by
  by_cases hlam : 0 < lam
  · rw [T.tikhonovResidualNorm_of_pos hlam, T.tikhonovResidual_of_pos_eq_neg_smul hlam,
      norm_smul, norm_neg, RCLike.norm_ofReal, abs_of_pos hlam]
    calc lam * ‖(T.adjoint.tikhonovNormalEquiv hlam).symm y‖
        ≤ lam * (‖(T.adjoint.tikhonovNormalEquiv hlam).symm.toContinuousLinearMap‖ * ‖y‖) := by
          gcongr; exact (T.adjoint.tikhonovNormalEquiv hlam).symm.toContinuousLinearMap.le_opNorm y
      _ ≤ lam * (lam⁻¹ * ‖y‖) := by gcongr; exact T.adjoint.norm_tikhonovNormalEquiv_symm_le hlam
      _ = ‖y‖ := by rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  · rw [tikhonovResidualNorm_def, T.tikhonovResidual_of_nonpos (not_lt.mp hlam), norm_neg]

/-- `1`-Lipschitz continuity of the Tikhonov residual map `y ↦ T.tikhonovResidual lam y` for
every `lam : ℝ`. -/
theorem norm_tikhonovResidual_sub_le (T : H →L[𝕜] K) (lam : ℝ) (y₁ y₂ : K) :
    ‖T.tikhonovResidual lam y₁ - T.tikhonovResidual lam y₂‖ ≤ ‖y₁ - y₂‖ := by
  have hsub : T.tikhonovResidual lam y₁ - T.tikhonovResidual lam y₂ =
      T.tikhonovResidual lam (y₁ - y₂) := by
    by_cases hlam : 0 < lam
    · simp only [T.tikhonovResidual_of_pos hlam, map_sub]; abel
    · simp only [T.tikhonovResidual_of_nonpos (not_lt.mp hlam)]; abel
  rw [hsub]
  exact T.tikhonovResidualNorm_le_norm lam (y₁ - y₂)

/-- `1`-Lipschitz constant of `y ↦ T.tikhonovResidual lam y`. -/
theorem lipschitzWith_tikhonovResidual (T : H →L[𝕜] K) (lam : ℝ) :
    LipschitzWith 1 (T.tikhonovResidual lam) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      T.norm_tikhonovResidual_sub_le lam y₁ y₂

/-- `1`-Lipschitz constant of `y ↦ T.tikhonovResidualNorm lam y`. -/
theorem lipschitzWith_tikhonovResidualNorm (T : H →L[𝕜] K) (lam : ℝ) :
    LipschitzWith 1 (T.tikhonovResidualNorm lam) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    simpa only [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, tikhonovResidualNorm_def,
      Real.norm_eq_abs] using
      (abs_norm_sub_norm_le _ _).trans (T.norm_tikhonovResidual_sub_le lam y₁ y₂)

/-- Continuity of the Tikhonov residual norm in the datum `y : K` for every fixed `lam : ℝ`. -/
theorem continuous_tikhonovResidualNorm_data (T : H →L[𝕜] K) (lam : ℝ) :
    Continuous (fun y : K ↦ T.tikhonovResidualNorm lam y) :=
  (T.lipschitzWith_tikhonovResidualNorm lam).continuous

/-! ### Monotonicity, strict monotonicity, and asymptotic limits -/

/-- Exact variational monotonicity identity relating the squared Tikhonov residual norms at two
positive parameters `lam₁, lam₂ > 0`. -/
theorem mul_sub_sq_tikhonovResidualNorm_eq (T : H →L[𝕜] K) {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (y : K) :
    (lam₂ - lam₁) * (T.tikhonovResidualNorm lam₂ y ^ 2 - T.tikhonovResidualNorm lam₁ y ^ 2) =
      (lam₁ + lam₂) * ‖T (T.tikhonovOp h₁ y - T.tikhonovOp h₂ y)‖ ^ 2 +
        2 * lam₁ * lam₂ * ‖T.tikhonovOp h₁ y - T.tikhonovOp h₂ y‖ ^ 2 := by
  set x₁ := T.tikhonovOp h₁ y
  set x₂ := T.tikhonovOp h₂ y
  have hex₁ := T.tikhonovQuadObjective_sub_tikhonovOp h₁ y x₂
  have hex₂ := T.tikhonovQuadObjective_sub_tikhonovOp h₂ y x₁
  rw [tikhonovQuadObjective_def, tikhonovQuadObjective_def] at hex₁ hex₂
  have hnorm_d : ‖x₂ - x₁‖ = ‖x₁ - x₂‖ := norm_sub_rev x₂ x₁
  have hnorm_Td : ‖T (x₂ - x₁)‖ = ‖T (x₁ - x₂)‖ := by
    rw [map_sub, map_sub, norm_sub_rev]
  rw [hnorm_d, hnorm_Td] at hex₁
  rw [T.tikhonovResidualNorm_of_pos h₁, T.tikhonovResidualNorm_of_pos h₂]
  nlinarith

/-- Monotonicity of `lam ↦ T.tikhonovResidualNorm lam y` on `(0, ∞)`. -/
theorem monotoneOn_tikhonovResidualNorm (T : H →L[𝕜] K) (y : K) :
    MonotoneOn (fun lam : ℝ ↦ T.tikhonovResidualNorm lam y) (Set.Ioi 0) := by
  intro lam₁ h₁ lam₂ h₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hid := T.mul_sub_sq_tikhonovResidualNorm_eq h₁ h₂ y
  have hnonneg : 0 ≤ (lam₂ - lam₁) *
      (T.tikhonovResidualNorm lam₂ y ^ 2 - T.tikhonovResidualNorm lam₁ y ^ 2) := by
    rw [hid]
    have h₁' : 0 < lam₁ := h₁
    have h₂' : 0 < lam₂ := h₂
    positivity
  have hsq : 0 ≤ T.tikhonovResidualNorm lam₂ y ^ 2 - T.tikhonovResidualNorm lam₁ y ^ 2 :=
    nonneg_of_mul_nonneg_right hnonneg (sub_pos.mpr hlt)
  nlinarith [T.tikhonovResidualNorm_nonneg lam₁ y, T.tikhonovResidualNorm_nonneg lam₂ y]

/-- Strict monotonicity characterization: `lam ↦ T.tikhonovResidualNorm lam y` is strictly
increasing on `(0, ∞)` if and only if `T.adjoint y ≠ 0`. -/
theorem strictMonoOn_tikhonovResidualNorm_iff (T : H →L[𝕜] K) (y : K) :
    StrictMonoOn (fun lam : ℝ ↦ T.tikhonovResidualNorm lam y) (Set.Ioi 0) ↔ T.adjoint y ≠ 0 := by
  constructor
  · intro hstrict hadj
    have h1 : T.tikhonovResidualNorm 1 y = ‖y‖ := by
      rw [T.tikhonovResidualNorm_of_pos zero_lt_one, tikhonovOp_apply, hadj, map_zero, map_zero,
        zero_sub, norm_neg]
    have h2 : T.tikhonovResidualNorm 2 y = ‖y‖ := by
      rw [T.tikhonovResidualNorm_of_pos zero_lt_two, tikhonovOp_apply, hadj, map_zero, map_zero,
        zero_sub, norm_neg]
    have hlt := hstrict (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
    linarith
  · intro hadj lam₁ h₁ lam₂ h₂ hlt
    have h₁' : 0 < lam₁ := h₁
    have h₂' : 0 < lam₂ := h₂
    have hx₂_ne : T.tikhonovOp h₂' y ≠ 0 := by
      intro hx₂
      rw [tikhonovOp_apply] at hx₂
      exact hadj ((T.tikhonovNormalEquiv h₂').symm.map_eq_zero_iff.mp hx₂)
    have hdiff_ne : T.tikhonovOp h₁' y - T.tikhonovOp h₂' y ≠ 0 := by
      rw [T.tikhonovOp_sub_tikhonovOp_same_data h₁' h₂' y]
      intro h0
      have hsc : ((lam₂ - lam₁ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast (sub_pos.mpr hlt).ne'
      have hsymm : (T.tikhonovNormalEquiv h₁').symm (T.tikhonovOp h₂' y) = 0 :=
        (smul_eq_zero.mp h0).resolve_left hsc
      exact hx₂_ne ((T.tikhonovNormalEquiv h₁').symm.map_eq_zero_iff.mp hsymm)
    have hdiff_pos : 0 < ‖T.tikhonovOp h₁' y - T.tikhonovOp h₂' y‖ := norm_pos_iff.mpr hdiff_ne
    have hpos : 0 < (lam₂ - lam₁) *
        (T.tikhonovResidualNorm lam₂ y ^ 2 - T.tikhonovResidualNorm lam₁ y ^ 2) := by
      rw [T.mul_sub_sq_tikhonovResidualNorm_eq h₁' h₂' y]
      positivity
    have hsq : 0 < T.tikhonovResidualNorm lam₂ y ^ 2 - T.tikhonovResidualNorm lam₁ y ^ 2 :=
      pos_of_mul_pos_right hpos (sub_nonneg.mpr hlt.le)
    nlinarith [T.tikhonovResidualNorm_nonneg lam₁ y, T.tikhonovResidualNorm_nonneg lam₂ y]

/-- Universal lower bound on the Tikhonov residual norm by the orthogonal projection onto
`(range T)ᗮ`. -/
theorem norm_orthogonal_range_proj_le_tikhonovResidualNorm (T : H →L[𝕜] K) (lam : ℝ) (y : K) :
    ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ ≤ T.tikhonovResidualNorm lam y := by
  set W := (LinearMap.range (T : H →ₗ[𝕜] K))ᗮ
  by_cases hlam : 0 < lam
  · rw [T.tikhonovResidualNorm_of_pos hlam]
    have hproj_T : W.starProjection (T (T.tikhonovOp hlam y)) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero
        (LinearMap.mem_range_self (T : H →ₗ[𝕜] K) (T.tikhonovOp hlam y))
    have hproj_sub : W.starProjection (T (T.tikhonovOp hlam y) - y) = -W.starProjection y := by
      rw [map_sub, hproj_T, zero_sub]
    calc ‖W.starProjection y‖ = ‖-W.starProjection y‖ := (norm_neg _).symm
      _ = ‖W.starProjection (T (T.tikhonovOp hlam y) - y)‖ := by rw [hproj_sub]
      _ ≤ ‖T (T.tikhonovOp hlam y) - y‖ := W.norm_starProjection_apply_le _
  · rw [tikhonovResidualNorm_def, T.tikhonovResidual_of_nonpos (not_lt.mp hlam), norm_neg]
    exact W.norm_starProjection_apply_le y

/-- Zero-damping vector limit of the Tikhonov residual:
`T.tikhonovResidual lam y → -(range T)ᗮ.starProjection y` as `lam → 0⁺`. -/
theorem tendsto_tikhonovResidual_nhdsGT_zero (T : H →L[𝕜] K) (y : K) :
    Tendsto (fun lam : ℝ ↦ T.tikhonovResidual lam y) (𝓝[>] 0)
      (𝓝 (-((LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y))) := by
  have hker : LinearMap.ker (T.adjoint : K →ₗ[𝕜] H) = (LinearMap.range (T : H →ₗ[𝕜] K))ᗮ :=
    T.orthogonal_range.symm
  have hlim_adj := T.adjoint.tendsto_tikhonovOp_apply y
  have hlim_sub : Tendsto
      (fun lam : ℝ ↦ (if h : 0 < lam then T.adjoint.tikhonovOp h (T.adjoint y)
        else (LinearMap.ker (T.adjoint : K →ₗ[𝕜] H))ᗮ.starProjection y) - y)
      (𝓝[>] 0) (𝓝 ((LinearMap.ker (T.adjoint : K →ₗ[𝕜] H))ᗮ.starProjection y - y)) :=
    hlim_adj.sub tendsto_const_nhds
  have hlimit_eq : (LinearMap.ker (T.adjoint : K →ₗ[𝕜] H))ᗮ.starProjection y - y =
      -((LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y) := by
    set V := LinearMap.ker (T.adjoint : K →ₗ[𝕜] H)
    set W := (LinearMap.range (T : H →ₗ[𝕜] K))ᗮ
    have hproj_eq : V.starProjection y = W.starProjection y := by
      have hmem : W.starProjection y ∈ V := hker.symm ▸ W.starProjection_apply_mem y
      have horth : y - W.starProjection y ∈ Vᗮ := hker.symm ▸ W.sub_starProjection_mem_orthogonal y
      exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth
    have hsum : V.starProjection y + Vᗮ.starProjection y = y :=
      Submodule.starProjection_add_starProjection_orthogonal y
    rw [← hproj_eq]
    calc Vᗮ.starProjection y - y
        = Vᗮ.starProjection y - (V.starProjection y + Vᗮ.starProjection y) := by rw [hsum]
      _ = -V.starProjection y := by abel
  rw [hlimit_eq] at hlim_sub
  refine hlim_sub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hpos : 0 < lam := hlam
  rw [dite_eq_left hpos, T.tikhonovResidual_of_pos hpos,
    T.tikhonovResidual_of_pos_eq_neg_smul hpos]
  have hbias := T.adjoint.sub_tikhonovOp_apply_eq hpos y
  rw [neg_smul, ← hbias]
  abel

/-- Zero-damping limit of the Tikhonov residual norm:
`T.tikhonovResidualNorm lam y → ‖(range T)ᗮ.starProjection y‖` as `lam → 0⁺`. -/
theorem tendsto_tikhonovResidualNorm_nhdsGT_zero (T : H →L[𝕜] K) (y : K) :
    Tendsto (fun lam : ℝ ↦ T.tikhonovResidualNorm lam y) (𝓝[>] 0)
      (𝓝 ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖) := by
  simpa only [tikhonovResidualNorm_def, norm_neg] using
    (T.tendsto_tikhonovResidual_nhdsGT_zero y).norm

/-- Infinite-damping vector limit of the Tikhonov residual:
`T.tikhonovResidual lam y → -y` as `lam → ∞`. -/
theorem tendsto_tikhonovResidual_atTop (T : H →L[𝕜] K) (y : K) :
    Tendsto (fun lam : ℝ ↦ T.tikhonovResidual lam y) atTop (𝓝 (-y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun x hx ↦
      (le_max_right 0 b).trans
        ((Real.sqrt_sq (le_max_left 0 b)).symm.le.trans (Real.sqrt_le_sqrt hx))⟩
  have hinv : Tendsto (fun lam : ℝ ↦ (2 * Real.sqrt lam)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hsqrt.const_mul_atTop zero_lt_two)
  have hrhs : Tendsto (fun lam : ℝ ↦ ‖T‖ * ((2 * Real.sqrt lam)⁻¹ * ‖y‖)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      tendsto_const_nhds.mul (hinv.mul tendsto_const_nhds)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [T.tikhonovResidual_of_pos hlam, sub_neg_eq_add, sub_add_cancel]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (T.norm_tikhonovOp_apply_le hlam y)
    (norm_nonneg T))

/-- Infinite-damping limit of the Tikhonov residual norm:
`T.tikhonovResidualNorm lam y → ‖y‖` as `lam → ∞`. -/
theorem tendsto_tikhonovResidualNorm_atTop (T : H →L[𝕜] K) (y : K) :
    Tendsto (fun lam : ℝ ↦ T.tikhonovResidualNorm lam y) atTop (𝓝 ‖y‖) := by
  simpa only [tikhonovResidualNorm_def, norm_neg] using
    (T.tendsto_tikhonovResidual_atTop y).norm

/-! ### Morozov's discrepancy principle: existence, uniqueness, and continuity -/

private lemma adjoint_apply_ne_zero_of_norm_orthogonal_range_proj_lt (T : H →L[𝕜] K) {y : K}
    (hlt : ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ < ‖y‖) :
    T.adjoint y ≠ 0 := by
  intro hadj
  have hy_mem : y ∈ (LinearMap.range (T : H →ₗ[𝕜] K))ᗮ := by
    rw [T.orthogonal_range]
    exact LinearMap.mem_ker.mpr hadj
  rw [Submodule.starProjection_eq_self_iff.mpr hy_mem] at hlt
  exact lt_irrefl _ hlt

/-- Existence and uniqueness of Morozov's discrepancy parameter: whenever
`‖(range T)ᗮ.starProjection y‖ < r < ‖y‖`, there is a unique `lam > 0` satisfying
`T.tikhonovResidualNorm lam y = r`. -/
theorem existsUnique_tikhonovResidualNorm_eq (T : H →L[𝕜] K) {r : ℝ} {y : K}
    (hlo : ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ < r) (hhi : r < ‖y‖) :
    ∃! lam : ℝ, 0 < lam ∧ T.tikhonovResidualNorm lam y = r := by
  have hadj : T.adjoint y ≠ 0 :=
    adjoint_apply_ne_zero_of_norm_orthogonal_range_proj_lt T (hlo.trans hhi)
  have hstrict : StrictMonoOn (fun lam : ℝ ↦ T.tikhonovResidualNorm lam y) (Set.Ioi 0) :=
    (T.strictMonoOn_tikhonovResidualNorm_iff y).mpr hadj
  have h_ev_lo : ∀ᶠ lam : ℝ in 𝓝[>] 0, T.tikhonovResidualNorm lam y < r :=
    (T.tendsto_tikhonovResidualNorm_nhdsGT_zero y).eventually (Iio_mem_nhds hlo)
  obtain ⟨a, ha_pos, ha_lt⟩ : ∃ a : ℝ, 0 < a ∧ T.tikhonovResidualNorm a y < r :=
    (h_ev_lo.and self_mem_nhdsWithin).exists.imp fun _ h ↦ ⟨h.2, h.1⟩
  have h_ev_hi : ∀ᶠ lam : ℝ in atTop, r < T.tikhonovResidualNorm lam y :=
    (T.tendsto_tikhonovResidualNorm_atTop y).eventually (Ioi_mem_nhds hhi)
  obtain ⟨b, hb_gt, hb_gt_r⟩ : ∃ b : ℝ, a < b ∧ r < T.tikhonovResidualNorm b y :=
    ((eventually_gt_atTop a).and h_ev_hi).exists
  have hcont : ContinuousOn (fun lam : ℝ ↦ T.tikhonovResidualNorm lam y) (Set.Icc a b) :=
    (T.continuousOn_tikhonovResidualNorm y).mono fun _ hx ↦ ha_pos.trans_le hx.1
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc hb_gt.le hcont ⟨ha_lt.le, hb_gt_r.le⟩
  refine ⟨lam, ⟨ha_pos.trans_le hlam_mem.1, hlam_eq⟩, ?_⟩
  rintro lam' ⟨hlam'_pos, hlam'_eq⟩
  exact hstrict.injOn hlam'_pos (ha_pos.trans_le hlam_mem.1) (hlam'_eq.trans hlam_eq.symm)

private lemma norm_orthogonal_range_proj_lt_and_lt_norm_of_tikhonovResidualNorm_eq (T : H →L[𝕜] K)
    {lam r : ℝ} {y : K} (hlam : 0 < lam) (hadj : T.adjoint y ≠ 0)
    (heq : T.tikhonovResidualNorm lam y = r) :
    ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ < r ∧ r < ‖y‖ := by
  have hstrict := (T.strictMonoOn_tikhonovResidualNorm_iff y).mpr hadj
  refine ⟨?_, ?_⟩
  · calc ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖
        ≤ T.tikhonovResidualNorm (lam / 2) y :=
          T.norm_orthogonal_range_proj_le_tikhonovResidualNorm (lam / 2) y
      _ < T.tikhonovResidualNorm lam y :=
          hstrict (half_pos hlam) hlam (half_lt_self hlam)
      _ = r := heq
  · calc r = T.tikhonovResidualNorm lam y := heq.symm
      _ < T.tikhonovResidualNorm (lam + 1) y :=
          hstrict hlam (show 0 < lam + 1 by linarith) (by linarith)
      _ ≤ ‖y‖ := T.tikhonovResidualNorm_le_norm (lam + 1) y

/-- Necessary and sufficient condition for the existence and uniqueness of a positive root of
Morozov's discrepancy equation `T.tikhonovResidualNorm lam y = r`. -/
theorem existsUnique_tikhonovResidualNorm_eq_iff (T : H →L[𝕜] K) (r : ℝ) (y : K) :
    (∃! lam : ℝ, 0 < lam ∧ T.tikhonovResidualNorm lam y = r) ↔
      ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ < r ∧ r < ‖y‖ := by
  constructor
  · rintro ⟨lam, ⟨hlam_pos, hlam_eq⟩, huniq⟩
    have hadj : T.adjoint y ≠ 0 := by
      intro hadj0
      have hconst : ∀ μ : ℝ, 0 < μ → T.tikhonovResidualNorm μ y = ‖y‖ := fun μ hμ ↦ by
        rw [T.tikhonovResidualNorm_of_pos hμ, tikhonovOp_apply, hadj0, map_zero, map_zero,
          zero_sub, norm_neg]
      have hlam1 : lam + 1 = lam := huniq (lam + 1) ⟨by linarith, by
        rw [hconst (lam + 1) (by linarith), ← hconst lam hlam_pos, hlam_eq]⟩
      linarith
    exact norm_orthogonal_range_proj_lt_and_lt_norm_of_tikhonovResidualNorm_eq T
      hlam_pos hadj hlam_eq
  · rintro ⟨hlo, hhi⟩
    exact T.existsUnique_tikhonovResidualNorm_eq hlo hhi

/-- Canonical Morozov discrepancy parameter: returns the unique positive root `lam > 0` of
`T.tikhonovResidualNorm lam y = r` whenever `‖(range T)ᗮ.starProjection y‖ < r < ‖y‖`, and `0`
otherwise. -/
def discrepancyParam (T : H →L[𝕜] K) (r : ℝ) (y : K) : ℝ :=
  if h : ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ < r ∧ r < ‖y‖ then
    Classical.choose (T.existsUnique_tikhonovResidualNorm_eq h.1 h.2).exists
  else 0

/-- Definitional equation for `ContinuousLinearMap.discrepancyParam`. -/
theorem discrepancyParam_def (T : H →L[𝕜] K) (r : ℝ) (y : K) :
    T.discrepancyParam r y =
      if h : ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ < r ∧ r < ‖y‖ then
        Classical.choose (T.existsUnique_tikhonovResidualNorm_eq h.1 h.2).exists
      else 0 := by rfl

/-- Strict positivity of `T.discrepancyParam r y` in the admissible range
`‖(range T)ᗮ.starProjection y‖ < r < ‖y‖`. -/
theorem discrepancyParam_pos (T : H →L[𝕜] K) {r : ℝ} {y : K}
    (hlo : ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ < r) (hhi : r < ‖y‖) :
    0 < T.discrepancyParam r y := by
  rw [discrepancyParam_def, dite_eq_left ⟨hlo, hhi⟩]
  exact (Classical.choose_spec (T.existsUnique_tikhonovResidualNorm_eq hlo hhi).exists).1

/-- Nonnegativity of `T.discrepancyParam r y` for all `r : ℝ` and `y : K`. -/
theorem discrepancyParam_nonneg (T : H →L[𝕜] K) (r : ℝ) (y : K) :
    0 ≤ T.discrepancyParam r y := by
  by_cases h : ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ < r ∧ r < ‖y‖
  · exact (T.discrepancyParam_pos h.1 h.2).le
  · rw [discrepancyParam_def, dite_eq_right h]

/-- Outside the admissible interval `(‖(range T)ᗮ.starProjection y‖, ‖y‖)`,
`T.discrepancyParam r y` defaults to `0`. -/
theorem discrepancyParam_eq_zero_of_not_mem (T : H →L[𝕜] K) {r : ℝ} {y : K}
    (h : ¬ (‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ < r ∧ r < ‖y‖)) :
    T.discrepancyParam r y = 0 := by
  rw [discrepancyParam_def, dite_eq_right h]

/-- Residual-norm equation satisfied by `T.discrepancyParam r y` in the admissible range. -/
theorem tikhonovResidualNorm_discrepancyParam (T : H →L[𝕜] K) {r : ℝ} {y : K}
    (hlo : ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ < r) (hhi : r < ‖y‖) :
    T.tikhonovResidualNorm (T.discrepancyParam r y) y = r := by
  rw [discrepancyParam_def, dite_eq_left ⟨hlo, hhi⟩]
  exact (Classical.choose_spec (T.existsUnique_tikhonovResidualNorm_eq hlo hhi).exists).2

/-- Uniqueness characterization of `T.discrepancyParam r y`: for `r` in the admissible range,
`lam = T.discrepancyParam r y ↔ 0 < lam ∧ T.tikhonovResidualNorm lam y = r`. -/
theorem eq_discrepancyParam_iff (T : H →L[𝕜] K) {r : ℝ} {y : K}
    (hlo : ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ < r) (hhi : r < ‖y‖)
    (lam : ℝ) :
    lam = T.discrepancyParam r y ↔ 0 < lam ∧ T.tikhonovResidualNorm lam y = r := by
  constructor
  · rintro rfl
    exact ⟨T.discrepancyParam_pos hlo hhi, T.tikhonovResidualNorm_discrepancyParam hlo hhi⟩
  · rintro ⟨hpos, heq⟩
    exact (T.existsUnique_tikhonovResidualNorm_eq hlo hhi).unique ⟨hpos, heq⟩
      ⟨T.discrepancyParam_pos hlo hhi, T.tikhonovResidualNorm_discrepancyParam hlo hhi⟩

/-- Identification of `T.discrepancyParam r y` from any positive root when `T.adjoint y ≠ 0`. -/
theorem discrepancyParam_eq_of_tikhonovResidualNorm_eq (T : H →L[𝕜] K) {lam r : ℝ} {y : K}
    (hlam : 0 < lam) (hadj : T.adjoint y ≠ 0) (heq : T.tikhonovResidualNorm lam y = r) :
    T.discrepancyParam r y = lam := by
  obtain ⟨hlo, hhi⟩ :=
    norm_orthogonal_range_proj_lt_and_lt_norm_of_tikhonovResidualNorm_eq T hlam hadj heq
  exact ((T.eq_discrepancyParam_iff hlo hhi lam).mpr ⟨hlam, heq⟩).symm

/-- Continuity of the Morozov discrepancy parameter `T.discrepancyParam r y` in both the target
residual level `r` and the datum `y`. -/
theorem tendsto_discrepancyParam (T : H →L[𝕜] K) {ι : Type*} {l : Filter ι}
    {r_seq : ι → ℝ} {y_seq : ι → K} {r : ℝ} {y : K}
    (hr : Tendsto r_seq l (𝓝 r)) (hy : Tendsto y_seq l (𝓝 y))
    (hlo : ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ < r) (hhi : r < ‖y‖) :
    Tendsto (fun k ↦ T.discrepancyParam (r_seq k) (y_seq k)) l (𝓝 (T.discrepancyParam r y)) := by
  set lam₀ := T.discrepancyParam r y
  have hlam₀_pos : 0 < lam₀ := T.discrepancyParam_pos hlo hhi
  have hlam₀_eq : T.tikhonovResidualNorm lam₀ y = r :=
    T.tikhonovResidualNorm_discrepancyParam hlo hhi
  have hadj : T.adjoint y ≠ 0 :=
    adjoint_apply_ne_zero_of_norm_orthogonal_range_proj_lt T (hlo.trans hhi)
  have hstrict : StrictMonoOn (fun lam : ℝ ↦ T.tikhonovResidualNorm lam y) (Set.Ioi 0) :=
    (T.strictMonoOn_tikhonovResidualNorm_iff y).mpr hadj
  have hproj_cont : Tendsto
      (fun k ↦ ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection (y_seq k)‖) l
      (𝓝 ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖) :=
    (((LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection.continuous.tendsto y).comp hy).norm
  have hev_lo : ∀ᶠ k in l,
      ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection (y_seq k)‖ < r_seq k :=
    hproj_cont.eventually_lt hr hlo
  have hev_hi : ∀ᶠ k in l, r_seq k < ‖y_seq k‖ :=
    hr.eventually_lt hy.norm hhi
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha_pos : 0 < a
    · have hlt_a : T.tikhonovResidualNorm a y < r := hlam₀_eq ▸ hstrict ha_pos hlam₀_pos ha
      have ha_lim := ((T.continuous_tikhonovResidualNorm_data a).tendsto y).comp hy
      filter_upwards [hev_lo, hev_hi, ha_lim.eventually_lt hr hlt_a] with k hlo_k hhi_k hlt_k
      by_contra hle
      have hmono : T.tikhonovResidualNorm (T.discrepancyParam (r_seq k) (y_seq k)) (y_seq k) ≤
          T.tikhonovResidualNorm a (y_seq k) :=
        T.monotoneOn_tikhonovResidualNorm (y_seq k)
          (T.discrepancyParam_pos hlo_k hhi_k) ha_pos (not_lt.mp hle)
      rw [T.tikhonovResidualNorm_discrepancyParam hlo_k hhi_k] at hmono
      exact absurd hlt_k (not_lt.mpr hmono)
    · filter_upwards [hev_lo, hev_hi] with k hlo_k hhi_k
      exact (not_lt.mp ha_pos).trans_lt (T.discrepancyParam_pos hlo_k hhi_k)
  · intro b hb
    have hb_pos : 0 < b := hlam₀_pos.trans hb
    have hlt_b : r < T.tikhonovResidualNorm b y := hlam₀_eq ▸ hstrict hlam₀_pos hb_pos hb
    have hb_lim := ((T.continuous_tikhonovResidualNorm_data b).tendsto y).comp hy
    filter_upwards [hev_lo, hev_hi, hr.eventually_lt hb_lim hlt_b] with k hlo_k hhi_k hlt_k
    by_contra hle
    have hmono : T.tikhonovResidualNorm b (y_seq k) ≤
        T.tikhonovResidualNorm (T.discrepancyParam (r_seq k) (y_seq k)) (y_seq k) :=
      T.monotoneOn_tikhonovResidualNorm (y_seq k) hb_pos
        (T.discrepancyParam_pos hlo_k hhi_k) (not_lt.mp hle)
    rw [T.tikhonovResidualNorm_discrepancyParam hlo_k hhi_k] at hmono
    exact absurd hlt_k (not_lt.mpr hmono)

/-- Joint continuity of the discrepancy-regularized reconstruction
`T.tikhonovOp (discrepancyParam_pos ...) y` with respect to `(r, y)`. -/
theorem tendsto_tikhonovOp_discrepancyParam (T : H →L[𝕜] K) {ι : Type*} {l : Filter ι}
    {r_seq : ι → ℝ} {y_seq : ι → K} {r : ℝ} {y : K}
    (hr : Tendsto r_seq l (𝓝 r)) (hy : Tendsto y_seq l (𝓝 y))
    (hlo : ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y‖ < r) (hhi : r < ‖y‖) :
    Tendsto
      (fun k ↦ if h : 0 < T.discrepancyParam (r_seq k) (y_seq k) then
        T.tikhonovOp h (y_seq k) else 0)
      l (𝓝 (T.tikhonovOp (T.discrepancyParam_pos hlo hhi) y)) :=
  T.tendsto_tikhonovOp_of_tendsto (T.discrepancyParam_pos hlo hhi)
    (T.tendsto_discrepancyParam hr hy hlo hhi) hy

/-! ### Morozov variational norm bound and zero-noise convergence -/

/-- Morozov variational norm bound: if `1 ≤ τ`, `‖y_δ - T x‖ ≤ δ`, and `τ * δ` lies in the
admissible discrepancy range for `y_δ`, then the discrepancy-regularized reconstruction satisfies
`‖T.tikhonovOp (T.discrepancyParam_pos hlo hhi) y_δ‖ ≤ ‖x‖`. -/
theorem norm_tikhonovOp_discrepancyParam_le (T : H →L[𝕜] K) {τ δ : ℝ} {x : H} {y_δ : K}
    (hτ : 1 ≤ τ) (hnoise : ‖y_δ - T x‖ ≤ δ)
    (hlo : ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y_δ‖ < τ * δ)
    (hhi : τ * δ < ‖y_δ‖) :
    ‖T.tikhonovOp (T.discrepancyParam_pos hlo hhi) y_δ‖ ≤ ‖x‖ := by
  set lam := T.discrepancyParam (τ * δ) y_δ
  have hlam : 0 < lam := T.discrepancyParam_pos hlo hhi
  have hres : ‖T (T.tikhonovOp hlam y_δ) - y_δ‖ = τ * δ := by
    rw [← T.tikhonovResidualNorm_of_pos hlam]
    exact T.tikhonovResidualNorm_discrepancyParam hlo hhi
  have hopt := T.tikhonovQuadObjective_tikhonovOp_le hlam y_δ x
  rw [tikhonovQuadObjective_def, tikhonovQuadObjective_def, hres, norm_sub_rev (T x) y_δ] at hopt
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hnoise
  have h1 : ‖y_δ - T x‖ ^ 2 ≤ δ ^ 2 := by nlinarith [norm_nonneg (y_δ - T x)]
  have hτδ : δ ≤ τ * δ := by nlinarith
  have h2 : δ ^ 2 ≤ (τ * δ) ^ 2 := by nlinarith
  have hsq : lam * ‖T.tikhonovOp hlam y_δ‖ ^ 2 ≤ lam * ‖x‖ ^ 2 := by linarith
  have hle : ‖T.tikhonovOp hlam y_δ‖ ^ 2 ≤ ‖x‖ ^ 2 := le_of_mul_le_mul_left hsq hlam
  nlinarith [norm_nonneg (T.tikhonovOp hlam y_δ), norm_nonneg x]

omit [CompleteSpace H] in
private lemma norm_orthogonal_range_proj_lt_of_noise (T : H →L[𝕜] K) {τ δ : ℝ} {y y_δ : K}
    (hτ : 1 < τ) (hy_mem : y ∈ LinearMap.range (T : H →ₗ[𝕜] K))
    (hδ : 0 < δ) (hnoise : ‖y_δ - y‖ ≤ δ) :
    ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y_δ‖ < τ * δ := by
  have hproj_y : (LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero hy_mem
  calc ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection y_δ‖
      = ‖(LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.starProjection (y_δ - y)‖ := by
        rw [map_sub, hproj_y, sub_zero]
    _ ≤ ‖y_δ - y‖ := (LinearMap.range (T : H →ₗ[𝕜] K))ᗮ.norm_starProjection_apply_le _
    _ ≤ δ := hnoise
    _ < τ * δ := by nlinarith

omit [CompleteSpace K] in
private lemma eventually_mul_lt_norm_of_noise {ι : Type*} {l : Filter ι} {τ : ℝ} {y : K}
    {δ : ι → ℝ} {y_seq : ι → K} (hy_ne : y ≠ 0) (hδ : Tendsto δ l (𝓝 0))
    (hnoise : ∀ᶠ k in l, ‖y_seq k - y‖ ≤ δ k) :
    ∀ᶠ k in l, τ * δ k < ‖y_seq k‖ := by
  have hy_lim : Tendsto y_seq l (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnoise hδ
  have hτδ : Tendsto (fun k ↦ τ * δ k) l (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul τ
  exact hτδ.eventually_lt hy_lim.norm (norm_pos_iff.mpr hy_ne)

/-- Quantitative discrepancy-principle error bound for a closed-range operator `T : H →L[𝕜] K`:
whenever `y ∈ range T`, `1 < τ`, `0 < δ`, `‖y_δ - y‖ ≤ δ`, and `τ * δ < ‖y_δ‖`, the discrepancy
parameter is positive and the reconstruction error to `T.moorePenrose hT y` is at most
`‖T.moorePenrose hT‖ * (τ + 1) * δ`. -/
theorem norm_tikhonovOp_discrepancyParam_sub_moorePenrose_le (T : H →L[𝕜] K)
    (hT : IsClosed (T.range : Set K)) {τ δ : ℝ} {y y_δ : K}
    (hτ : 1 < τ) (hy_mem : y ∈ LinearMap.range (T : H →ₗ[𝕜] K))
    (hδ : 0 < δ) (hnoise : ‖y_δ - y‖ ≤ δ) (hhi : τ * δ < ‖y_δ‖) :
    ∃ hpos : 0 < T.discrepancyParam (τ * δ) y_δ,
      ‖T.tikhonovOp hpos y_δ - T.moorePenrose hT y‖ ≤ ‖T.moorePenrose hT‖ * (τ + 1) * δ := by
  have hlo := norm_orthogonal_range_proj_lt_of_noise T hτ hy_mem hδ hnoise
  have hpos : 0 < T.discrepancyParam (τ * δ) y_δ := T.discrepancyParam_pos hlo hhi
  refine ⟨hpos, ?_⟩
  set x_rec := T.tikhonovOp hpos y_δ
  set x_mp := T.moorePenrose hT y
  have hmem_diff : x_rec - x_mp ∈ T.kerᗮ :=
    Submodule.sub_mem _ (T.tikhonovOp_apply_mem_ker_orthogonal hpos y_δ)
      (T.moorePenrose_apply_mem_ker_orthogonal hT y)
  have hmp_apply : T.moorePenrose hT (T (x_rec - x_mp)) = x_rec - x_mp := by
    have hcomp := DFunLike.congr_fun
      (T.moorePenrose_comp_eq_starProjection_ker_orthogonal hT) (x_rec - x_mp)
    simpa only [comp_apply, Submodule.starProjection_eq_self_iff.mpr hmem_diff] using hcomp
  have hres : ‖T x_rec - y_δ‖ = τ * δ := by
    simpa only [T.tikhonovResidualNorm_of_pos hpos] using
      T.tikhonovResidualNorm_discrepancyParam hlo hhi
  have hTdiff : ‖T (x_rec - x_mp)‖ ≤ (τ + 1) * δ := by
    rw [map_sub, T.apply_moorePenrose_of_mem_range hT hy_mem]
    calc ‖T x_rec - y‖ = ‖(T x_rec - y_δ) + (y_δ - y)‖ := by abel_nf
      _ ≤ ‖T x_rec - y_δ‖ + ‖y_δ - y‖ := norm_add_le _ _
      _ ≤ τ * δ + δ := add_le_add hres.le hnoise
      _ = (τ + 1) * δ := by ring
  calc ‖x_rec - x_mp‖ = ‖T.moorePenrose hT (T (x_rec - x_mp))‖ := by rw [hmp_apply]
    _ ≤ ‖T.moorePenrose hT‖ * ‖T (x_rec - x_mp)‖ := (T.moorePenrose hT).le_opNorm _
    _ ≤ ‖T.moorePenrose hT‖ * ((τ + 1) * δ) := mul_le_mul_of_nonneg_left hTdiff (norm_nonneg _)
    _ = ‖T.moorePenrose hT‖ * (τ + 1) * δ := by ring

/-- Eventual solvability of Morozov's discrepancy equation: for nonzero `y ∈ range T`, `1 < τ`,
and noisy data `‖y_seq k - y‖ ≤ δ k` with `0 < δ k → 0`, the discrepancy parameter
`T.discrepancyParam (τ * δ k) (y_seq k)` is eventually strictly positive. -/
theorem eventually_discrepancyParam_pos (T : H →L[𝕜] K) {ι : Type*} {l : Filter ι}
    {τ : ℝ} {y : K} {δ : ι → ℝ} {y_seq : ι → K}
    (hτ : 1 < τ) (hy_mem : y ∈ LinearMap.range (T : H →ₗ[𝕜] K)) (hy_ne : y ≠ 0)
    (hδ_pos : ∀ᶠ k in l, 0 < δ k) (hδ : Tendsto δ l (𝓝 0))
    (hnoise : ∀ᶠ k in l, ‖y_seq k - y‖ ≤ δ k) :
    ∀ᶠ k in l, 0 < T.discrepancyParam (τ * δ k) (y_seq k) := by
  filter_upwards [hδ_pos, hnoise, eventually_mul_lt_norm_of_noise hy_ne hδ hnoise]
    with k hδk hnk hhi
  exact T.discrepancyParam_pos (norm_orthogonal_range_proj_lt_of_noise T hτ hy_mem hδk hnk) hhi

/-- Zero-noise convergence of Morozov's discrepancy principle for any closed-range bounded linear
operator `T : H →L[𝕜] K` between complete Hilbert spaces. -/
theorem tendsto_tikhonovOp_discrepancyParam_zero_of_isClosed_range (T : H →L[𝕜] K)
    (hT : IsClosed (T.range : Set K)) {ι : Type*} {l : Filter ι}
    {τ : ℝ} {y : K} {δ : ι → ℝ} {y_seq : ι → K}
    (hτ : 1 < τ) (hy_mem : y ∈ LinearMap.range (T : H →ₗ[𝕜] K)) (hy_ne : y ≠ 0)
    (hδ_pos : ∀ᶠ k in l, 0 < δ k) (hδ : Tendsto δ l (𝓝 0))
    (hnoise : ∀ᶠ k in l, ‖y_seq k - y‖ ≤ δ k) :
    Tendsto
      (fun k ↦ if h : 0 < T.discrepancyParam (τ * δ k) (y_seq k) then
        T.tikhonovOp h (y_seq k) else 0)
      l (𝓝 (T.moorePenrose hT y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Tendsto (fun k ↦ ‖T.moorePenrose hT‖ * (τ + 1) * δ k) l (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul (‖T.moorePenrose hT‖ * (τ + 1))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
  filter_upwards [hδ_pos, hnoise, eventually_mul_lt_norm_of_noise hy_ne hδ hnoise]
    with k hδk hnk hhi
  obtain ⟨hpos, hbound⟩ :=
    T.norm_tikhonovOp_discrepancyParam_sub_moorePenrose_le hT hτ hy_mem hδk hnk hhi
  rw [dite_eq_left hpos]
  exact hbound

/-- Zero-noise convergence of Morozov's discrepancy principle on finite-dimensional domain `H`:
as noise `δ k → 0⁺` with `‖y_seq k - y‖ ≤ δ k` and `1 < τ`, the discrepancy-regularized
reconstructions converge to the minimum-norm solution `T.moorePenrose _ y`. -/
theorem tendsto_tikhonovOp_discrepancyParam_zero [FiniteDimensional 𝕜 H] (T : H →L[𝕜] K)
    {ι : Type*} {l : Filter ι} {τ : ℝ} {x_gt : H} {y : K} {δ : ι → ℝ} {y_seq : ι → K}
    (hτ : 1 < τ) (hy : y = T x_gt) (hy_ne : y ≠ 0)
    (hδ_pos : ∀ k, 0 < δ k) (hδ : Tendsto δ l (𝓝 0))
    (hnoise : ∀ k, ‖y_seq k - y‖ ≤ δ k) :
    Tendsto
      (fun k ↦ if h : 0 < T.discrepancyParam (τ * δ k) (y_seq k) then
        T.tikhonovOp h (y_seq k) else 0)
      l (𝓝 (T.moorePenrose (Submodule.isClosed_of_finiteDimensional _) y)) :=
  T.tendsto_tikhonovOp_discrepancyParam_zero_of_isClosed_range
    (Submodule.isClosed_of_finiteDimensional _) hτ ⟨x_gt, hy.symm⟩ hy_ne
    (Eventually.of_forall hδ_pos) hδ (Eventually.of_forall hnoise)

end Discrepancy

/-! ### Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

/-- Closed-form Tikhonov residual for `T = id_ℝ`: for `0 < lam`,
`(id_ℝ).tikhonovResidual lam y = -(lam / (1 + lam)) * y`. -/
theorem tikhonovResidual_id_real {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    (ContinuousLinearMap.id ℝ ℝ).tikhonovResidual lam y = -(lam / (1 + lam)) * y := by
  rw [(ContinuousLinearMap.id ℝ ℝ).tikhonovResidual_of_pos hlam, ContinuousLinearMap.id_apply,
    tikhonovOp_id_real hlam]
  have hpos : (1 + lam) ≠ 0 := by linarith
  field_simp [hpos]
  ring

/-- Closed-form Tikhonov residual norm for `T = id_ℝ`: for `0 < lam`,
`(id_ℝ).tikhonovResidualNorm lam y = lam / (1 + lam) * |y|`. -/
theorem tikhonovResidualNorm_id_real {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    (ContinuousLinearMap.id ℝ ℝ).tikhonovResidualNorm lam y = lam / (1 + lam) * |y| := by
  rw [tikhonovResidualNorm_def, tikhonovResidual_id_real hlam, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (div_pos hlam (by linarith))]

/-- Closed-form Morozov discrepancy parameter for `T = id_ℝ`: whenever `0 < r < |y|`,
`(id_ℝ).discrepancyParam r y = r / (|y| - r)`. -/
theorem discrepancyParam_id_real {r y : ℝ} (hr : 0 < r) (hry : r < |y|) :
    (ContinuousLinearMap.id ℝ ℝ).discrepancyParam r y = r / (|y| - r) := by
  have hsub_pos : 0 < |y| - r := sub_pos.mpr hry
  have hlam_pos : 0 < r / (|y| - r) := div_pos hr hsub_pos
  have hadj : (ContinuousLinearMap.id ℝ ℝ).adjoint y ≠ 0 := by
    rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    exact abs_pos.mp (hr.trans hry)
  refine (ContinuousLinearMap.id ℝ ℝ).discrepancyParam_eq_of_tikhonovResidualNorm_eq
    hlam_pos hadj ?_
  rw [tikhonovResidualNorm_id_real hlam_pos]
  have hden : |y| - r ≠ 0 := hsub_pos.ne'
  have hy0 : |y| ≠ 0 := (hr.trans hry).ne'
  field_simp [hden, hy0]
  ring

private def finTwoFirstCoordProj :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight !₂[(1 : ℝ), 0]

private lemma finTwoFirstCoordProj_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (finTwoFirstCoordProj x) i = if i = 0 then x 0 else 0 := by
  fin_cases i <;> simp [finTwoFirstCoordProj]

private lemma finTwoFirstCoordProj_adjoint :
    finTwoFirstCoordProj.adjoint = finTwoFirstCoordProj :=
  ((ContinuousLinearMap.eq_adjoint_iff finTwoFirstCoordProj finTwoFirstCoordProj).mpr fun x y ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    change y 0 * finTwoFirstCoordProj x 0 + y 1 * finTwoFirstCoordProj x 1 =
      finTwoFirstCoordProj y 0 * x 0 + finTwoFirstCoordProj y 1 * x 1
    simp only [finTwoFirstCoordProj_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one]
    ring).symm

/-- Sharpness and nontriviality witness on `EuclideanSpace ℝ (Fin 2)` using the rank-1 coordinate
projection `T(x₀, x₁) = (x₀, 0)`:
1. For `y₁ = (0, 1)`, `T^* y₁ = 0` and `lam ↦ T.tikhonovResidualNorm lam y₁` is not strictly
   increasing on `(0, ∞)`.
2. For `y₂ = (1, 1)`, `‖(range T)ᗮ.starProjection y₂‖ = 1 < 5 / 4 < √2 = ‖y₂‖`, yielding a unique
   positive discrepancy parameter equal to `3`. -/
theorem exists_discrepancyPrinciple_finTwo_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (y₁ y₂ : EuclideanSpace ℝ (Fin 2)),
      T.adjoint y₁ = 0 ∧
      ¬ StrictMonoOn (fun lam : ℝ ↦ T.tikhonovResidualNorm lam y₁) (Set.Ioi 0) ∧
      ‖(LinearMap.range (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2)))ᗮ.starProjection y₂‖ = 1 ∧
      ‖y₂‖ = Real.sqrt 2 ∧
      (∃! lam : ℝ, 0 < lam ∧ T.tikhonovResidualNorm lam y₂ = 5 / 4) ∧
      T.discrepancyParam (5 / 4) y₂ = 3 := by
  let T := finTwoFirstCoordProj
  let y₁ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  let y₂ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  set W := (LinearMap.range (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))ᗮ
  have hadj : T.adjoint = T := finTwoFirstCoordProj_adjoint
  have hy₁_adj : T.adjoint y₁ = 0 := by
    rw [hadj]; ext i; fin_cases i <;> simp [T, y₁, finTwoFirstCoordProj_apply]
  have hnot_strict : ¬ StrictMonoOn (fun lam : ℝ ↦ T.tikhonovResidualNorm lam y₁) (Set.Ioi 0) :=
    (T.strictMonoOn_tikhonovResidualNorm_iff y₁).not.mpr (not_not.mpr hy₁_adj)
  have hy₂_norm : ‖y₂‖ = Real.sqrt 2 := by
    have hsq : ‖y₂‖ ^ 2 = 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      norm_num [y₂]
    nlinarith [norm_nonneg y₂, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hy₁_mem : y₁ ∈ W := by
    change y₁ ∈ (LinearMap.range (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))ᗮ
    rw [T.orthogonal_range]
    exact LinearMap.mem_ker.mpr hy₁_adj
  have hproj_y₂ : W.starProjection y₂ = y₁ := by
    have hdiff : T y₂ = y₂ - y₁ := by
      ext i; fin_cases i <;> simp [T, y₁, y₂, finTwoFirstCoordProj_apply]
    exact Submodule.eq_starProjection_of_mem_orthogonal hy₁_mem
      (Submodule.le_orthogonal_orthogonal _ ⟨y₂, hdiff⟩)
  have hy₁_norm : ‖y₁‖ = 1 := by
    have hsq : ‖y₁‖ ^ 2 = 1 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      norm_num [y₁]
    nlinarith [norm_nonneg y₁]
  have hproj_norm : ‖W.starProjection y₂‖ = 1 := by rw [hproj_y₂, hy₁_norm]
  have hlo : ‖W.starProjection y₂‖ < 5 / 4 := by rw [hproj_norm]; norm_num
  have hhi : (5 / 4 : ℝ) < ‖y₂‖ := by
    rw [hy₂_norm]
    have hsq : (5 / 4 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  have hx3 : T.tikhonovOp h3_pos y₂ = !₂[(1 / 4 : ℝ), 0] := by
    refine ((T.eq_tikhonovOp_iff_normal_eq h3_pos y₂ !₂[(1 / 4 : ℝ), 0]).mpr ?_).symm
    rw [tikhonovNormalOp_apply, hadj]
    ext i; fin_cases i <;> simp [T, y₂, finTwoFirstCoordProj_apply]
    norm_num
  have hres3 : T.tikhonovResidualNorm 3 y₂ = 5 / 4 := by
    rw [T.tikhonovResidualNorm_of_pos h3_pos, hx3]
    have hsq : ‖T !₂[(1 / 4 : ℝ), 0] - y₂‖ ^ 2 = (5 / 4 : ℝ) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      change (T !₂[(1 / 4 : ℝ), 0] 0 - y₂ 0) ^ 2 + (T !₂[(1 / 4 : ℝ), 0] 1 - y₂ 1) ^ 2 =
        (5 / 4 : ℝ) ^ 2
      simp only [T, y₂, finTwoFirstCoordProj_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
      norm_num
    nlinarith [norm_nonneg (T !₂[(1 / 4 : ℝ), 0] - y₂)]
  exact ⟨T, y₁, y₂, hy₁_adj, hnot_strict, hproj_norm, hy₂_norm,
    T.existsUnique_tikhonovResidualNorm_eq hlo hhi,
    ((T.eq_discrepancyParam_iff hlo hhi 3).mpr ⟨h3_pos, hres3⟩).symm⟩

end Witnesses

end ContinuousLinearMap
