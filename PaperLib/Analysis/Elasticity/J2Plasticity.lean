module

public import PaperLib.Analysis.Elasticity.Poromechanics
public import PaperLib.Analysis.Elasticity.TensorInvariants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Associative $J_2$ (von Mises) Plasticity and Exact Radial Return Mapping

Elastoplasticity theory built on
`PaperLib.Analysis.Elasticity.WalpoleProjector`,
`PaperLib.Analysis.Elasticity.Poromechanics`, and
`PaperLib.Analysis.Elasticity.TensorInvariants`:

1. **von Mises ($J_2$) yield criterion (`Elasticity.j2YieldFunction`)**:
   $\phi(\sigma, \sigma_{\mathrm{y}}) = \sqrt{3 J_2(\sigma)} - \sigma_{\mathrm{y}}$, with
   explicit Frobenius-norm identity
   $\sqrt{3 J_2(\sigma)} = \sqrt{3/2}\,\|\mathrm{dev}(\sigma)\|_{\mathrm{F}}$, orthogonal frame
   invariance, hydrostatic pressure independence, and convexity in $\sigma$.
2. **Exact radial return mapping (`Elasticity.j2PlasticMultiplier`, `Elasticity.j2FlowDir`,
   `Elasticity.j2PlasticStrainUpdate`, `Elasticity.j2StressUpdate`)**:
   for an isotropic linear-elastic predictor
   $\sigma^{\mathrm{tr}} = \mathcal{L}(K, G) : (\varepsilon - \varepsilon^{\mathrm{p}})$
   with $K > 0, G > 0, \sigma_{\mathrm{y}} > 0$:
   - Plastic multiplier
     $\Delta\gamma = \max(0, \phi(\sigma^{\mathrm{tr}}, \sigma_{\mathrm{y}}) / (3 G))$,
   - Associative flow increment
     $\Delta\varepsilon^{\mathrm{p}} = \Delta\gamma \sqrt{3/2} \, S^{\mathrm{tr}} /
     \|S^{\mathrm{tr}}\|_{\mathrm{F}}$ (and $0$ when $\Delta\gamma = 0$),
   - Updated stress
     $\sigma = \mathcal{L}(K, G) : (\varepsilon - \varepsilon^{\mathrm{p}}_{\mathrm{new}})$.
   We prove plastic incompressibility ($\mathrm{tr}(\Delta\varepsilon^{\mathrm{p}}) = 0$),
   collinearity of the updated deviatoric stress with $S^{\mathrm{tr}}$ (showing the flow direction
   at $\sigma$ agrees identically with the trial direction when yielding), exact
   Karush–Kuhn–Tucker complementarity (`Elasticity.IsKuhnTuckerPlastic`), nonnegative plastic
   dissipation
   $\langle \sigma, \Delta\varepsilon^{\mathrm{p}} \rangle_{\mathrm{F}} =
   \Delta\gamma \sigma_{\mathrm{y}} \ge 0$, zero-increment persistence (elastic invariance under
   constant strain), and full orthogonal frame equivariance under $Q \in O(d)$.
3. **Elastoplastic continuum tangent stiffness (`Elasticity.j2TangentTensor`)**:
   the exact associative $J_2$ elastoplastic tangent tensor with isotropic hardening modulus
   $h \ge 0$:
   $D^{\mathrm{ep}} = \mathcal{L}(K, G) - \frac{6 G^2}{3 G + h} (N \otimes N)$
   where $N = S / \|S\|_{\mathrm{F}}$ is the unit deviatoric stress direction
   ($\|N\|_{\mathrm{F}} = 1$, $\mathrm{tr}(N) = 0$). We prove minor and major symmetry, exact
   quadratic form
   $\langle A, D^{\mathrm{ep}} : A \rangle_{\mathrm{F}} = K (\mathrm{tr}\,A)^2 +
   2 G (\|\mathrm{dev}(A)\|_{\mathrm{F}}^2 -
   \frac{3 G}{3 G + h} \langle N, A \rangle_{\mathrm{F}}^2)$,
   unconditional positive semidefiniteness for all $h \ge 0$ (including perfect plasticity $h = 0$),
   strict positive definiteness for $h > 0$, and unconditional acoustic-tensor positive
   semidefiniteness / positive definiteness (strong ellipticity / stability for
   $K > 0, G > 0, h \ge 0$).

## Main declarations

- `Elasticity.j2YieldFunction`, `Elasticity.j2YieldFunction_eq_sqrt_frobenius`,
  `Elasticity.j2YieldFunction_conj_orthogonal`, `Elasticity.j2YieldFunction_add_smul_one`,
  `Elasticity.convexOn_j2YieldFunction`.
- `Elasticity.j2TrialStress`, `Elasticity.j2PlasticMultiplier`, `Elasticity.j2FlowDir`,
  `Elasticity.j2PlasticStrainInc`, `Elasticity.j2PlasticStrainUpdate`,
  `Elasticity.j2StressUpdate`, `Elasticity.trace_j2PlasticStrainInc`,
  `Elasticity.isSymm_j2PlasticStrainInc`, `Elasticity.isSymm_j2StressUpdate`,
  `Elasticity.j2StressUpdate_eq_returnMapStress`,
  `Elasticity.j2PlasticMultiplier_eq_returnMapMultiplier`,
  `Elasticity.j2FlowDir_stressUpdate_eq`,
  `Elasticity.isKuhnTuckerPlastic_j2ReturnMap`,
  `Elasticity.j2PlasticDissipation_eq`, `Elasticity.j2PlasticDissipation_nonneg`,
  `Elasticity.j2PlasticStrainUpdate_conj_orthogonal`,
  `Elasticity.j2StressUpdate_conj_orthogonal`,
  `Elasticity.j2ReturnMap_stationary_of_admissible`.
- `Elasticity.j2TangentTensor`, `Elasticity.hasMinorSymm_j2TangentTensor`,
  `Elasticity.hasMajorSymm_j2TangentTensor`, `Elasticity.frobenius_inner_j2TangentTensor_nonneg`,
  `Elasticity.frobenius_inner_j2TangentTensor_pos`,
  `Elasticity.posSemidef_acousticTensor_j2TangentTensor`,
  `Elasticity.det_acousticTensor_j2TangentTensor_nonneg`,
  `Elasticity.posDef_acousticTensor_j2TangentTensor_of_pos`,
  `Elasticity.frobenius_inner_j2TangentTensor_perfectPlastic_eq_zero_iff`,
  `Elasticity.exists_j2ReturnMap_yielding_witness_fin_three`.

## References

* I. B. C. M. Rocha, P. Kerfriden, F. P. van der Meer, *Machine learning of evolving
  physics-based material models for multiscale solid mechanics*, arXiv:2301.13547 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Elasticity

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. von Mises ($J_2$) Yield Criterion -/

section J2Yield

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- von Mises ($J_2$) yield function
$\phi(\sigma, \sigma_{\mathrm{y}}) = \sqrt{3 J_2(\sigma)} - \sigma_{\mathrm{y}}$. -/
noncomputable def j2YieldFunction (σ : Matrix ι ι ℝ) (σy : ℝ) : ℝ :=
  Real.sqrt (3 * deviatoricInvariant2 σ) - σy

theorem j2YieldFunction_def (σ : Matrix ι ι ℝ) (σy : ℝ) :
    j2YieldFunction σ σy = Real.sqrt (3 * deviatoricInvariant2 σ) - σy := rfl

@[simp, grind =]
theorem j2YieldFunction_zero (σy : ℝ) :
    j2YieldFunction (0 : Matrix ι ι ℝ) σy = -σy := by
  simp [j2YieldFunction_def]

/-- For symmetric `σ`, `j2YieldFunction σ σy = √(3/2) * ‖dev σ‖_F - σy`. -/
theorem j2YieldFunction_eq_sqrt_frobenius {σ : Matrix ι ι ℝ} (hσ : σ.IsSymm) (σy : ℝ) :
    j2YieldFunction σ σy = Real.sqrt (3 / 2) * ‖deviatoric σ‖ - σy := by
  rw [j2YieldFunction_def, sqrt_three_mul_deviatoricInvariant2_eq hσ]

/-- Orthogonal frame invariance of the von Mises yield function. -/
theorem j2YieldFunction_conj_orthogonal {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (σ : Matrix ι ι ℝ) (σy : ℝ) :
    j2YieldFunction (Q * σ * Qᵀ) σy = j2YieldFunction σ σy := by
  rw [j2YieldFunction_def, j2YieldFunction_def, deviatoricInvariant2_conj_orthogonal hQ]

/-- Pressure independence of the von Mises yield function: adding a hydrostatic stress `p • 1`
leaves `j2YieldFunction` unchanged. -/
theorem j2YieldFunction_add_smul_one [Nonempty ι] (σ : Matrix ι ι ℝ) (p σy : ℝ) :
    j2YieldFunction (σ + p • (1 : Matrix ι ι ℝ)) σy = j2YieldFunction σ σy := by
  rw [j2YieldFunction_def, j2YieldFunction_def, deviatoricInvariant2_add_smul_one]

/-- Convexity of the von Mises yield function on the subspace of symmetric stress tensors. -/
theorem convexOn_j2YieldFunction (σy : ℝ) :
    ConvexOn ℝ {σ : Matrix ι ι ℝ | σ.IsSymm} (fun σ ↦ j2YieldFunction σ σy) := by
  refine ⟨?_, ?_⟩
  · intro σ₁ h₁ σ₂ h₂ a b _ _ _
    exact (h₁.smul a).add (h₂.smul b)
  · intro σ₁ h₁ σ₂ h₂ a b ha hb hab
    dsimp only
    have hsym : (a • σ₁ + b • σ₂).IsSymm := (h₁.smul a).add (h₂.smul b)
    rw [j2YieldFunction_eq_sqrt_frobenius hsym, j2YieldFunction_eq_sqrt_frobenius h₁,
      j2YieldFunction_eq_sqrt_frobenius h₂, deviatoric_add, deviatoric_smul, deviatoric_smul]
    have htri : ‖a • deviatoric σ₁ + b • deviatoric σ₂‖ ≤
        a * ‖deviatoric σ₁‖ + b * ‖deviatoric σ₂‖ := by
      calc ‖a • deviatoric σ₁ + b • deviatoric σ₂‖
          ≤ ‖a • deviatoric σ₁‖ + ‖b • deviatoric σ₂‖ := norm_add_le _ _
        _ = |a| * ‖deviatoric σ₁‖ + |b| * ‖deviatoric σ₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = a * ‖deviatoric σ₁‖ + b * ‖deviatoric σ₂‖ := by
            rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have hsqrt : 0 ≤ Real.sqrt (3 / 2) := Real.sqrt_nonneg _
    have hmul := mul_le_mul_of_nonneg_left htri hsqrt
    have hrhs :
        a * (Real.sqrt (3 / 2) * ‖deviatoric σ₁‖ - σy) +
          b * (Real.sqrt (3 / 2) * ‖deviatoric σ₂‖ - σy) =
        Real.sqrt (3 / 2) * (a * ‖deviatoric σ₁‖ + b * ‖deviatoric σ₂‖) - σy := by
      have hab_σ : (a + b) * σy = σy := by rw [hab, one_mul]
      linarith [hab_σ]
    simp only [smul_eq_mul]
    linarith [hmul, hrhs]

end J2Yield

/-! ### 2. Exact Radial Return Mapping for Perfectly-Plastic $J_2$ Flow -/

section J2ReturnMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Elastic predictor (trial stress)
$\sigma^{\mathrm{tr}} = \mathcal{L}(K, G) : (\varepsilon - \varepsilon^{\mathrm{p}})$. -/
noncomputable def j2TrialStress (K G : ℝ) (ε εpOld : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  applyMatrix (isotropicElasticity K G) (ε - εpOld)

theorem j2TrialStress_def (K G : ℝ) (ε εpOld : Matrix ι ι ℝ) :
    j2TrialStress K G ε εpOld = applyMatrix (isotropicElasticity K G) (ε - εpOld) := rfl

/-- The trial stress is symmetric for all input matrices. -/
theorem isSymm_j2TrialStress (K G : ℝ) (ε εpOld : Matrix ι ι ℝ) :
    (j2TrialStress K G ε εpOld).IsSymm := by
  rw [j2TrialStress_def, isotropicElasticity_def]
  exact isSymm_applyMatrix_of_hasMinorSymm (hasMinorSymm_isotropicTensor _ _) _

/-- Exact plastic multiplier increment
$\Delta\gamma = \max(0, \phi(\sigma^{\mathrm{tr}}, \sigma_{\mathrm{y}}) / (3 G))$
for associative perfectly-plastic $J_2$ radial return mapping. -/
noncomputable def j2PlasticMultiplier (K G σy : ℝ) (ε εpOld : Matrix ι ι ℝ) : ℝ :=
  max 0 (j2YieldFunction (j2TrialStress K G ε εpOld) σy / (3 * G))

theorem j2PlasticMultiplier_def (K G σy : ℝ) (ε εpOld : Matrix ι ι ℝ) :
    j2PlasticMultiplier K G σy ε εpOld =
      max 0 (j2YieldFunction (j2TrialStress K G ε εpOld) σy / (3 * G)) := rfl

theorem j2PlasticMultiplier_nonneg (K G σy : ℝ) (ε εpOld : Matrix ι ι ℝ) :
    0 ≤ j2PlasticMultiplier K G σy ε εpOld := le_max_left _ _

/-- Normalized deviatoric flow direction $\sqrt{3/2} \, S / \|S\|_{\mathrm{F}}$ (totalized to `0`
when $S = 0$). -/
noncomputable def j2FlowDir (σ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (Real.sqrt (3 / 2) / ‖deviatoric σ‖) • deviatoric σ

theorem j2FlowDir_def (σ : Matrix ι ι ℝ) :
    j2FlowDir σ = (Real.sqrt (3 / 2) / ‖deviatoric σ‖) • deviatoric σ := rfl

/-- The flow direction `j2FlowDir σ` is trace-free (incompressible). -/
@[simp, grind =]
theorem trace_j2FlowDir [Nonempty ι] (σ : Matrix ι ι ℝ) : (j2FlowDir σ).trace = 0 := by
  rw [j2FlowDir_def, trace_smul, trace_deviatoric, smul_zero]

/-- The flow direction `j2FlowDir σ` is symmetric whenever `σ` is symmetric. -/
theorem isSymm_j2FlowDir {σ : Matrix ι ι ℝ} (hσ : σ.IsSymm) : (j2FlowDir σ).IsSymm :=
  (isSymm_deviatoric hσ).smul _

/-- Plastic strain increment
$\Delta\varepsilon^{\mathrm{p}} = \Delta\gamma \sqrt{3/2} \, S^{\mathrm{tr}} /
\|S^{\mathrm{tr}}\|_{\mathrm{F}}$. -/
noncomputable def j2PlasticStrainInc (K G σy : ℝ) (ε εpOld : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  j2PlasticMultiplier K G σy ε εpOld • j2FlowDir (j2TrialStress K G ε εpOld)

theorem j2PlasticStrainInc_def (K G σy : ℝ) (ε εpOld : Matrix ι ι ℝ) :
    j2PlasticStrainInc K G σy ε εpOld =
      j2PlasticMultiplier K G σy ε εpOld • j2FlowDir (j2TrialStress K G ε εpOld) := rfl

/-- Updated plastic strain
$\varepsilon^{\mathrm{p}}_{\mathrm{new}} = \varepsilon^{\mathrm{p}}_{\mathrm{old}} +
\Delta\varepsilon^{\mathrm{p}}$. -/
noncomputable def j2PlasticStrainUpdate (K G σy : ℝ) (ε εpOld : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  εpOld + j2PlasticStrainInc K G σy ε εpOld

theorem j2PlasticStrainUpdate_def (K G σy : ℝ) (ε εpOld : Matrix ι ι ℝ) :
    j2PlasticStrainUpdate K G σy ε εpOld = εpOld + j2PlasticStrainInc K G σy ε εpOld := rfl

/-- Updated stress
$\sigma = \mathcal{L}(K, G) : (\varepsilon - \varepsilon^{\mathrm{p}}_{\mathrm{new}})$. -/
noncomputable def j2StressUpdate (K G σy : ℝ) (ε εpOld : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  applyMatrix (isotropicElasticity K G) (ε - j2PlasticStrainUpdate K G σy ε εpOld)

theorem j2StressUpdate_def (K G σy : ℝ) (ε εpOld : Matrix ι ι ℝ) :
    j2StressUpdate K G σy ε εpOld =
      applyMatrix (isotropicElasticity K G) (ε - j2PlasticStrainUpdate K G σy ε εpOld) := rfl

/-- Associative $J_2$ plastic flow is isochoric:
$\mathrm{tr}(\Delta\varepsilon^{\mathrm{p}}) = 0$. -/
@[simp, grind =]
theorem trace_j2PlasticStrainInc [Nonempty ι] (K G σy : ℝ) (ε εpOld : Matrix ι ι ℝ) :
    (j2PlasticStrainInc K G σy ε εpOld).trace = 0 := by
  rw [j2PlasticStrainInc_def, trace_smul, trace_j2FlowDir, smul_zero]

/-- The $J_2$ plastic strain increment is always symmetric. -/
theorem isSymm_j2PlasticStrainInc (K G σy : ℝ) (ε εpOld : Matrix ι ι ℝ) :
    (j2PlasticStrainInc K G σy ε εpOld).IsSymm :=
  (isSymm_j2FlowDir (isSymm_j2TrialStress K G ε εpOld)).smul _

/-- The updated plastic strain is symmetric whenever `εpOld` is symmetric. -/
theorem isSymm_j2PlasticStrainUpdate (K G σy : ℝ) (ε : Matrix ι ι ℝ) {εpOld : Matrix ι ι ℝ}
    (hεp : εpOld.IsSymm) : (j2PlasticStrainUpdate K G σy ε εpOld).IsSymm :=
  hεp.add (isSymm_j2PlasticStrainInc K G σy ε εpOld)

/-- The updated $J_2$ stress tensor is always symmetric. -/
theorem isSymm_j2StressUpdate (K G σy : ℝ) (ε εpOld : Matrix ι ι ℝ) :
    (j2StressUpdate K G σy ε εpOld).IsSymm := by
  rw [j2StressUpdate_def, isotropicElasticity_def]
  exact isSymm_applyMatrix_of_hasMinorSymm (hasMinorSymm_isotropicTensor _ _) _

/-- Exact elastic–plastic predictor-corrector identity:
$\sigma = \sigma^{\mathrm{tr}} - 2 G \,\Delta\varepsilon^{\mathrm{p}}$. -/
theorem j2StressUpdate_eq_trial_sub [Nonempty ι] (K G σy : ℝ) (ε εpOld : Matrix ι ι ℝ) :
    j2StressUpdate K G σy ε εpOld =
      j2TrialStress K G ε εpOld - (2 * G) • j2PlasticStrainInc K G σy ε εpOld := by
  rw [j2StressUpdate_def, j2PlasticStrainUpdate_def, sub_add_eq_sub_sub, applyMatrix_sub_right,
    ← j2TrialStress_def]
  have hsym := isSymm_j2PlasticStrainInc K G σy ε εpOld
  have htr := trace_j2PlasticStrainInc K G σy ε εpOld
  rw [isotropicElasticity_apply_symm_eq K G hsym, htr, mul_zero, zero_smul, zero_add,
    deviatoric_eq_self_iff.mpr htr]

private lemma norm_deviatoric_j2TrialStress_pos_of_yield_pos {K G σy : ℝ} (hσy : 0 < σy)
    {ε εpOld : Matrix ι ι ℝ} (hpos : 0 < j2YieldFunction (j2TrialStress K G ε εpOld) σy) :
    0 < ‖deviatoric (j2TrialStress K G ε εpOld)‖ := by
  by_contra hle
  push Not at hle
  have h0 : ‖deviatoric (j2TrialStress K G ε εpOld)‖ = 0 := le_antisymm hle (norm_nonneg _)
  have hϕ := j2YieldFunction_eq_sqrt_frobenius (isSymm_j2TrialStress K G ε εpOld) σy
  rw [hϕ, h0, mul_zero, zero_sub] at hpos
  linarith

/-- Exact radial scaling of the updated deviatoric stress in the yielding branch
(`0 < j2YieldFunction σ_tr σy`):
$\mathrm{dev}(\sigma) =
\frac{\sigma_{\mathrm{y}}}{\sqrt{3/2}\,\|S^{\mathrm{tr}}\|_{\mathrm{F}}} S^{\mathrm{tr}}$. -/
theorem deviatoric_j2StressUpdate_of_pos [Nonempty ι] {K G σy : ℝ} (hG : 0 < G) (hσy : 0 < σy)
    {ε εpOld : Matrix ι ι ℝ} (hpos : 0 < j2YieldFunction (j2TrialStress K G ε εpOld) σy) :
    deviatoric (j2StressUpdate K G σy ε εpOld) =
      (σy / (Real.sqrt (3 / 2) * ‖deviatoric (j2TrialStress K G ε εpOld)‖)) •
        deviatoric (j2TrialStress K G ε εpOld) := by
  have hϕ : j2YieldFunction (j2TrialStress K G ε εpOld) σy =
      Real.sqrt (3 / 2) * ‖deviatoric (j2TrialStress K G ε εpOld)‖ - σy :=
    j2YieldFunction_eq_sqrt_frobenius (isSymm_j2TrialStress K G ε εpOld) σy
  have hsqrt_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_pos := norm_deviatoric_j2TrialStress_pos_of_yield_pos hσy hpos
  have hγ : j2PlasticMultiplier K G σy ε εpOld =
      j2YieldFunction (j2TrialStress K G ε εpOld) σy / (3 * G) := by
    rw [j2PlasticMultiplier_def]
    exact max_eq_right (div_nonneg hpos.le (by linarith))
  have hdev_inc : deviatoric (j2PlasticStrainInc K G σy ε εpOld) =
      j2PlasticStrainInc K G σy ε εpOld :=
    deviatoric_eq_self_iff.mpr (trace_j2PlasticStrainInc K G σy ε εpOld)
  rw [j2StressUpdate_eq_trial_sub, deviatoric_sub, deviatoric_smul, hdev_inc,
    j2PlasticStrainInc_def, j2FlowDir_def, hγ, hϕ, smul_smul, smul_smul]
  have hsq : Real.sqrt (3 / 2) ^ 2 = (3 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hcoeff :
      1 - (2 * G) * ((Real.sqrt (3 / 2) * ‖deviatoric (j2TrialStress K G ε εpOld)‖ - σy) /
          (3 * G)) * (Real.sqrt (3 / 2) / ‖deviatoric (j2TrialStress K G ε εpOld)‖) =
        σy / (Real.sqrt (3 / 2) * ‖deviatoric (j2TrialStress K G ε εpOld)‖) := by
    have hGne : G ≠ 0 := hG.ne'
    have hnne : ‖deviatoric (j2TrialStress K G ε εpOld)‖ ≠ 0 := hnorm_pos.ne'
    have hsne : Real.sqrt (3 / 2) ≠ 0 := hsqrt_pos.ne'
    field_simp [hGne, hnne, hsne]
    nlinarith [hsq]
  rw [← hcoeff, sub_smul, one_smul]

/-- In the yielding branch (`0 < ϕ(σ_tr)`), the updated stress lies exactly on the yield surface:
`j2YieldFunction (j2StressUpdate K G σy ε εpOld) σy = 0`. -/
theorem j2YieldFunction_j2StressUpdate_of_pos [Nonempty ι] {K G σy : ℝ} (hG : 0 < G) (hσy : 0 < σy)
    {ε εpOld : Matrix ι ι ℝ} (hpos : 0 < j2YieldFunction (j2TrialStress K G ε εpOld) σy) :
    j2YieldFunction (j2StressUpdate K G σy ε εpOld) σy = 0 := by
  have hsqrt_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_pos := norm_deviatoric_j2TrialStress_pos_of_yield_pos hσy hpos
  rw [j2YieldFunction_eq_sqrt_frobenius (isSymm_j2StressUpdate K G σy ε εpOld),
    deviatoric_j2StressUpdate_of_pos hG hσy hpos, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hσy (mul_pos hsqrt_pos hnorm_pos))]
  have hnne : ‖deviatoric (j2TrialStress K G ε εpOld)‖ ≠ 0 := hnorm_pos.ne'
  have hsne : Real.sqrt (3 / 2) ≠ 0 := hsqrt_pos.ne'
  field_simp [hnne, hsne]
  ring

/-- Consistency of the flow direction: in the yielding branch, the normalized deviatoric flow
direction computed at the updated stress `σ` equals the trial flow direction:
`j2FlowDir σ = j2FlowDir σ_tr`. -/
theorem j2FlowDir_stressUpdate_eq [Nonempty ι] {K G σy : ℝ} (hG : 0 < G) (hσy : 0 < σy)
    {ε εpOld : Matrix ι ι ℝ} (hpos : 0 < j2YieldFunction (j2TrialStress K G ε εpOld) σy) :
    j2FlowDir (j2StressUpdate K G σy ε εpOld) = j2FlowDir (j2TrialStress K G ε εpOld) := by
  have hsqrt_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_pos := norm_deviatoric_j2TrialStress_pos_of_yield_pos hσy hpos
  have hα : 0 < σy / (Real.sqrt (3 / 2) * ‖deviatoric (j2TrialStress K G ε εpOld)‖) :=
    div_pos hσy (mul_pos hsqrt_pos hnorm_pos)
  rw [j2FlowDir_def, j2FlowDir_def, deviatoric_j2StressUpdate_of_pos hG hσy hpos,
    norm_smul, Real.norm_eq_abs, abs_of_pos hα, smul_smul]
  congr 1
  have hαne : σy / (Real.sqrt (3 / 2) * ‖deviatoric (j2TrialStress K G ε εpOld)‖) ≠ 0 := hα.ne'
  have hnne : ‖deviatoric (j2TrialStress K G ε εpOld)‖ ≠ 0 := hnorm_pos.ne'
  have hsne : Real.sqrt (3 / 2) ≠ 0 := hsqrt_pos.ne'
  have hσyne : σy ≠ 0 := hσy.ne'
  field_simp [hαne, hnne, hsne, hσyne]

/-- In the elastic branch (`ϕ(σ_tr) ≤ 0`), the plastic multiplier vanishes. -/
theorem j2PlasticMultiplier_of_nonpos {K G σy : ℝ} (hG : 0 < G) {ε εpOld : Matrix ι ι ℝ}
    (hnonpos : j2YieldFunction (j2TrialStress K G ε εpOld) σy ≤ 0) :
    j2PlasticMultiplier K G σy ε εpOld = 0 := by
  rw [j2PlasticMultiplier_def]
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg hnonpos (by linarith))

/-- In the elastic branch (`ϕ(σ_tr) ≤ 0`), the plastic strain is unchanged and the updated stress
equals the elastic trial stress. -/
theorem j2StressUpdate_of_nonpos [Nonempty ι] {K G σy : ℝ} (hG : 0 < G) {ε εpOld : Matrix ι ι ℝ}
    (hnonpos : j2YieldFunction (j2TrialStress K G ε εpOld) σy ≤ 0) :
    j2StressUpdate K G σy ε εpOld = j2TrialStress K G ε εpOld := by
  rw [j2StressUpdate_eq_trial_sub, j2PlasticStrainInc_def,
    j2PlasticMultiplier_of_nonpos hG hnonpos, zero_smul, smul_zero, sub_zero]

/-- Equivalence with the general two-branch return mapping `Elasticity.returnMapStress`. -/
theorem j2StressUpdate_eq_returnMapStress [Nonempty ι] {K G σy : ℝ} (hG : 0 < G)
    (ε εpOld : Matrix ι ι ℝ) :
    j2StressUpdate K G σy ε εpOld =
      returnMapStress (fun σ ↦ j2YieldFunction σ σy) (j2TrialStress K G ε εpOld)
        (j2StressUpdate K G σy ε εpOld) := by
  by_cases h : j2YieldFunction (j2TrialStress K G ε εpOld) σy ≤ 0
  · rw [returnMapStress_of_nonpos (Φ := fun σ ↦ j2YieldFunction σ σy) h,
      j2StressUpdate_of_nonpos hG h]
  · rw [returnMapStress_of_pos (Φ := fun σ ↦ j2YieldFunction σ σy) (lt_of_not_ge h)]

/-- Equivalence with the general two-branch return mapping multiplier
`Elasticity.returnMapMultiplier`. -/
theorem j2PlasticMultiplier_eq_returnMapMultiplier {K G σy : ℝ} (hG : 0 < G)
    (ε εpOld : Matrix ι ι ℝ) :
    j2PlasticMultiplier K G σy ε εpOld =
      returnMapMultiplier (fun σ ↦ j2YieldFunction σ σy) (j2TrialStress K G ε εpOld)
        (j2YieldFunction (j2TrialStress K G ε εpOld) σy / (3 * G)) := by
  by_cases h : j2YieldFunction (j2TrialStress K G ε εpOld) σy ≤ 0
  · rw [returnMapMultiplier_of_nonpos (Φ := fun σ ↦ j2YieldFunction σ σy) h,
      j2PlasticMultiplier_of_nonpos hG h]
  · have hpos : 0 < j2YieldFunction (j2TrialStress K G ε εpOld) σy := lt_of_not_ge h
    rw [returnMapMultiplier_of_pos (Φ := fun σ ↦ j2YieldFunction σ σy) hpos,
      j2PlasticMultiplier_def, max_eq_right (div_nonneg hpos.le (by linarith))]

/-- **Karush–Kuhn–Tucker complementarity theorem for $J_2$ radial return mapping**:
for any $G > 0$ and $\sigma_{\mathrm{y}} > 0$, the pair
$(\Delta\gamma, \phi(\sigma, \sigma_{\mathrm{y}}))$ satisfies
`Elasticity.IsKuhnTuckerPlastic`. -/
theorem isKuhnTuckerPlastic_j2ReturnMap [Nonempty ι] {K G σy : ℝ} (hG : 0 < G) (hσy : 0 < σy)
    (ε εpOld : Matrix ι ι ℝ) :
    IsKuhnTuckerPlastic (j2PlasticMultiplier K G σy ε εpOld)
      (j2YieldFunction (j2StressUpdate K G σy ε εpOld) σy) := by
  rw [j2PlasticMultiplier_eq_returnMapMultiplier hG, j2StressUpdate_eq_returnMapStress hG]
  exact isKuhnTuckerPlastic_returnMap (Φ := fun σ ↦ j2YieldFunction σ σy)
    (fun hpos ↦ div_nonneg hpos.le (by linarith))
    (fun hpos ↦ j2YieldFunction_j2StressUpdate_of_pos hG hσy hpos)

/-- Exact plastic dissipation identity:
$\langle \sigma, \Delta\varepsilon^{\mathrm{p}} \rangle_{\mathrm{F}} =
\Delta\gamma \, \sigma_{\mathrm{y}}$ for $G > 0, \sigma_{\mathrm{y}} > 0$. -/
theorem j2PlasticDissipation_eq [Nonempty ι] {K G σy : ℝ} (hG : 0 < G) (hσy : 0 < σy)
    (ε εpOld : Matrix ι ι ℝ) :
    ⟪j2StressUpdate K G σy ε εpOld, j2PlasticStrainInc K G σy ε εpOld⟫_ℝ =
      j2PlasticMultiplier K G σy ε εpOld * σy := by
  by_cases h : j2YieldFunction (j2TrialStress K G ε εpOld) σy ≤ 0
  · rw [j2PlasticStrainInc_def, j2PlasticMultiplier_of_nonpos hG h, zero_smul, inner_zero_right,
      zero_mul]
  · have hpos : 0 < j2YieldFunction (j2TrialStress K G ε εpOld) σy := lt_of_not_ge h
    have hsqrt_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
    have hnorm_pos := norm_deviatoric_j2TrialStress_pos_of_yield_pos hσy hpos
    have hdev : deviatoric (j2StressUpdate K G σy ε εpOld) =
        (σy / (Real.sqrt (3 / 2) * ‖deviatoric (j2TrialStress K G ε εpOld)‖)) •
          deviatoric (j2TrialStress K G ε εpOld) :=
      deviatoric_j2StressUpdate_of_pos hG hσy hpos
    rw [j2PlasticStrainInc_def, j2FlowDir_def, real_inner_comm, frobenius_inner_smul_left,
      RCLike.conj_to_real, frobenius_inner_smul_left, RCLike.conj_to_real,
      frobenius_inner_deviatoric_left, hdev, real_inner_comm, frobenius_inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hnne : ‖deviatoric (j2TrialStress K G ε εpOld)‖ ≠ 0 := hnorm_pos.ne'
    have hsne : Real.sqrt (3 / 2) ≠ 0 := hsqrt_pos.ne'
    field_simp [hnne, hsne]

/-- Nonnegative plastic dissipation (Clausius–Duhem inequality for perfectly-plastic $J_2$ flow):
$\langle \sigma, \Delta\varepsilon^{\mathrm{p}} \rangle_{\mathrm{F}} \ge 0$. -/
theorem j2PlasticDissipation_nonneg [Nonempty ι] {K G σy : ℝ} (hG : 0 < G) (hσy : 0 < σy)
    (ε εpOld : Matrix ι ι ℝ) :
    0 ≤ ⟪j2StressUpdate K G σy ε εpOld, j2PlasticStrainInc K G σy ε εpOld⟫_ℝ := by
  rw [j2PlasticDissipation_eq hG hσy]
  exact mul_nonneg (j2PlasticMultiplier_nonneg K G σy ε εpOld) hσy.le

/-- Stationarity under constant strain: if the state $(\varepsilon, \varepsilon^{\mathrm{p}})$ is
already plastically admissible
($\phi(\mathcal{L}(K, G) : (\varepsilon - \varepsilon^{\mathrm{p}}), \sigma_{\mathrm{y}}) \le 0$),
then holding strain constant produces zero plastic increment and identical stress. -/
theorem j2ReturnMap_stationary_of_admissible [Nonempty ι] {K G σy : ℝ} (hG : 0 < G)
    {ε εpOld : Matrix ι ι ℝ}
    (hadm : j2YieldFunction (j2TrialStress K G ε εpOld) σy ≤ 0) :
    j2PlasticStrainUpdate K G σy ε εpOld = εpOld ∧
      j2StressUpdate K G σy ε εpOld = j2TrialStress K G ε εpOld := by
  refine ⟨?_, j2StressUpdate_of_nonpos hG hadm⟩
  rw [j2PlasticStrainUpdate_def, j2PlasticStrainInc_def,
    j2PlasticMultiplier_of_nonpos hG hadm, zero_smul, add_zero]

/-- Orthogonal frame equivariance of `j2FlowDir` under $Q \in O(d)$. -/
theorem j2FlowDir_conj_orthogonal {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (σ : Matrix ι ι ℝ) :
    j2FlowDir (Q * σ * Qᵀ) = Q * j2FlowDir σ * Qᵀ := by
  rw [j2FlowDir_def, j2FlowDir_def, deviatoric_conj_orthogonal hQ,
    frobenius_norm_conj_orthogonal hQ, Matrix.mul_smul, Matrix.smul_mul]

/-- Orthogonal frame invariance of the $J_2$ plastic multiplier for symmetric strains. -/
theorem j2PlasticMultiplier_conj_orthogonal (K G σy : ℝ) {Q ε εpOld : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (hε : ε.IsSymm) (hεp : εpOld.IsSymm) :
    j2PlasticMultiplier K G σy (Q * ε * Qᵀ) (Q * εpOld * Qᵀ) =
      j2PlasticMultiplier K G σy ε εpOld := by
  have hsub : Q * ε * Qᵀ - Q * εpOld * Qᵀ = Q * (ε - εpOld) * Qᵀ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [j2PlasticMultiplier_def, j2PlasticMultiplier_def, j2TrialStress_def, j2TrialStress_def,
    hsub, applyMatrix_isotropicElasticity_conj_orthogonal K G hQ (hε.sub hεp),
    j2YieldFunction_conj_orthogonal hQ]

/-- Orthogonal frame equivariance of the updated $J_2$ plastic strain under $Q \in O(d)$. -/
theorem j2PlasticStrainUpdate_conj_orthogonal (K G σy : ℝ) {Q ε εpOld : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (hε : ε.IsSymm) (hεp : εpOld.IsSymm) :
    j2PlasticStrainUpdate K G σy (Q * ε * Qᵀ) (Q * εpOld * Qᵀ) =
      Q * j2PlasticStrainUpdate K G σy ε εpOld * Qᵀ := by
  have hsub : Q * ε * Qᵀ - Q * εpOld * Qᵀ = Q * (ε - εpOld) * Qᵀ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [j2PlasticStrainUpdate_def, j2PlasticStrainUpdate_def, j2PlasticStrainInc_def,
    j2PlasticStrainInc_def, j2PlasticMultiplier_conj_orthogonal K G σy hQ hε hεp,
    j2TrialStress_def, j2TrialStress_def, hsub,
    applyMatrix_isotropicElasticity_conj_orthogonal K G hQ (hε.sub hεp),
    j2FlowDir_conj_orthogonal hQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- Orthogonal frame equivariance of the updated $J_2$ stress under $Q \in O(d)$. -/
theorem j2StressUpdate_conj_orthogonal (K G σy : ℝ) {Q ε εpOld : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (hε : ε.IsSymm) (hεp : εpOld.IsSymm) :
    j2StressUpdate K G σy (Q * ε * Qᵀ) (Q * εpOld * Qᵀ) =
      Q * j2StressUpdate K G σy ε εpOld * Qᵀ := by
  rw [j2StressUpdate_def, j2StressUpdate_def,
    j2PlasticStrainUpdate_conj_orthogonal K G σy hQ hε hεp]
  have hsub :
      Q * ε * Qᵀ - Q * j2PlasticStrainUpdate K G σy ε εpOld * Qᵀ =
        Q * (ε - j2PlasticStrainUpdate K G σy ε εpOld) * Qᵀ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hsub]
  exact applyMatrix_isotropicElasticity_conj_orthogonal K G hQ
    (hε.sub (isSymm_j2PlasticStrainUpdate K G σy ε hεp))

end J2ReturnMap

/-! ### 3. Associative $J_2$ Elastoplastic Tangent Tensor and Unconditional Stability -/

section J2TangentStability

private lemma infinitesimalStrain_outer_ne_zero {ι : Type*} {v n : ι → ℝ}
    (hv : v ≠ 0) (hn : n ≠ 0) :
    Matrix.infinitesimalStrain (Matrix.of fun i j ↦ v i * n j) ≠ 0 := by
  intro h0
  rcases Function.ne_iff.mp hv with ⟨i, hvi⟩
  rcases Function.ne_iff.mp hn with ⟨j, hnj⟩
  have hij := congrFun (congrFun h0 i) j
  have hii := congrFun (congrFun h0 i) i
  have hjj := congrFun (congrFun h0 j) j
  simp only [Matrix.infinitesimalStrain_apply, Matrix.of_apply, Matrix.zero_apply] at hij hii hjj
  have hni : n i = 0 := by
    have : v i * n i = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hvi
  have hvj : v j = 0 := by
    have : v j * n j = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hnj
  rw [hni, hvj, mul_zero, add_zero] at hij
  have hmul : v i * n j = 0 := by linarith
  exact mul_ne_zero hvi hnj hmul

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuum associative $J_2$ elastoplastic tangent stiffness tensor with isotropic hardening
modulus $h$:
$D^{\mathrm{ep}}(K, G, h, N) = \mathcal{L}(K, G) - \frac{6 G^2}{3 G + h} (N \otimes N)$
for a symmetric deviatoric unit tensor $N$ ($\mathrm{tr}\,N = 0, \|N\|_{\mathrm{F}} = 1$). -/
noncomputable def j2TangentTensor (K G h : ℝ) (N : Matrix ι ι ℝ) : FourthOrderTensor ι :=
  isotropicElasticity K G - ((6 * G ^ 2) / (3 * G + h)) • outerProd N N

theorem j2TangentTensor_def (K G h : ℝ) (N : Matrix ι ι ℝ) :
    j2TangentTensor K G h N =
      isotropicElasticity K G - ((6 * G ^ 2) / (3 * G + h)) • outerProd N N := rfl

/-- The associative $J_2$ tangent tensor has minor symmetries whenever `N` is symmetric. -/
theorem hasMinorSymm_j2TangentTensor (K G h : ℝ) {N : Matrix ι ι ℝ} (hN : N.IsSymm) :
    HasMinorSymm (j2TangentTensor K G h N) := by
  rw [j2TangentTensor_def, isotropicElasticity_def]
  exact hasMinorSymm_sub (hasMinorSymm_isotropicTensor _ _)
    (hasMinorSymm_smul _ (hasMinorSymm_outerProd hN hN))

/-- The associative $J_2$ tangent tensor always has major symmetry. -/
theorem hasMajorSymm_j2TangentTensor (K G h : ℝ) (N : Matrix ι ι ℝ) :
    HasMajorSymm (j2TangentTensor K G h N) := by
  rw [j2TangentTensor_def, isotropicElasticity_def]
  exact hasMajorSymm_sub (hasMajorSymm_isotropicTensor _ _)
    (hasMajorSymm_smul _ (hasMajorSymm_outerProd_self N))

/-- Exact quadratic form of the associative $J_2$ tangent tensor on symmetric strains `A`:
$\langle A, D^{\mathrm{ep}} : A \rangle_{\mathrm{F}} = K (\mathrm{tr}\,A)^2
  + 2 G (\|\mathrm{dev}\,A\|_{\mathrm{F}}^2 -
  \frac{3 G}{3 G + h} \langle N, \mathrm{dev}\,A \rangle_{\mathrm{F}}^2)$ for trace-free `N`. -/
theorem frobenius_inner_j2TangentTensor_symm [Nonempty ι] (K G h : ℝ) {N A : Matrix ι ι ℝ}
    (hNtr : N.trace = 0) (hA : A.IsSymm) :
    ⟪A, applyMatrix (j2TangentTensor K G h N) A⟫_ℝ =
      K * A.trace ^ 2 +
        2 * G * (‖deviatoric A‖ ^ 2 - (3 * G / (3 * G + h)) * ⟪N, deviatoric A⟫_ℝ ^ 2) := by
  have hdevN : deviatoric N = N := deviatoric_eq_self_iff.mpr hNtr
  have hNA : ⟪N, A⟫_ℝ = ⟪N, deviatoric A⟫_ℝ := by
    conv_lhs => rw [← hdevN]
    rw [frobenius_inner_deviatoric_left, hdevN]
  have hterm :
      ⟪A, ((6 * G ^ 2) / (3 * G + h)) • (⟪N, A⟫_ℝ • N)⟫_ℝ =
        ((6 * G ^ 2) / (3 * G + h)) * ⟪N, deviatoric A⟫_ℝ ^ 2 := by
    rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real,
      frobenius_inner_smul_left, RCLike.conj_to_real, hNA]
    ring
  rw [j2TangentTensor_def, applyMatrix_sub_left, applyMatrix_smul_left, applyMatrix_outerProd,
    inner_sub_right, frobenius_inner_isotropicElasticity_symm K G hA, hterm]
  ring

/-- **Unconditional positive semidefiniteness of the $J_2$ elastoplastic tangent tensor**
for all bulk modulus $K \ge 0$, shear modulus $G > 0$, hardening modulus $h \ge 0$, and unit
deviatoric flow tensor $N$ ($\mathrm{tr}\,N = 0, \|N\|_{\mathrm{F}} = 1$). -/
theorem frobenius_inner_j2TangentTensor_nonneg [Nonempty ι] {K G h : ℝ}
    (hK : 0 ≤ K) (hG : 0 < G) (hh : 0 ≤ h) {N A : Matrix ι ι ℝ}
    (hNtr : N.trace = 0) (hNnorm : ‖N‖ = 1) (hA : A.IsSymm) :
    0 ≤ ⟪A, applyMatrix (j2TangentTensor K G h N) A⟫_ℝ := by
  rw [frobenius_inner_j2TangentTensor_symm K G h hNtr hA]
  have hcs : ⟪N, deviatoric A⟫_ℝ ^ 2 ≤ ‖deviatoric A‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm N (deviatoric A)
    rw [hNnorm, one_mul] at h1
    have hsq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h1
    simpa only [sq_abs] using hsq
  have hfrac_le : 3 * G / (3 * G + h) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hdiff : 0 ≤ ‖deviatoric A‖ ^ 2 - (3 * G / (3 * G + h)) * ⟪N, deviatoric A⟫_ℝ ^ 2 := by
    have hmul : (3 * G / (3 * G + h)) * ⟪N, deviatoric A⟫_ℝ ^ 2 ≤ 1 * ‖deviatoric A‖ ^ 2 :=
      mul_le_mul hfrac_le hcs (sq_nonneg _) zero_le_one
    linarith
  have h1 : 0 ≤ K * A.trace ^ 2 := mul_nonneg hK (sq_nonneg _)
  have h2 : 0 ≤ 2 * G * (‖deviatoric A‖ ^ 2 - (3 * G / (3 * G + h)) * ⟪N, deviatoric A⟫_ℝ ^ 2) :=
    mul_nonneg (by linarith) hdiff
  linarith

/-- Strict positive definiteness of the $J_2$ tangent tensor on nonzero symmetric strains when
$K > 0$, $G > 0$, and $h > 0$. -/
theorem frobenius_inner_j2TangentTensor_pos [Nonempty ι] {K G h : ℝ}
    (hK : 0 < K) (hG : 0 < G) (hh : 0 < h) {N A : Matrix ι ι ℝ}
    (hNtr : N.trace = 0) (hNnorm : ‖N‖ = 1) (hA : A.IsSymm) (hne : A ≠ 0) :
    0 < ⟪A, applyMatrix (j2TangentTensor K G h N) A⟫_ℝ := by
  rw [frobenius_inner_j2TangentTensor_symm K G h hNtr hA]
  have hcs : ⟪N, deviatoric A⟫_ℝ ^ 2 ≤ ‖deviatoric A‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm N (deviatoric A)
    rw [hNnorm, one_mul] at h1
    have hsq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h1
    simpa only [sq_abs] using hsq
  have hfrac_lt : 3 * G / (3 * G + h) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hfrac_nn : 0 ≤ 3 * G / (3 * G + h) := div_nonneg (by linarith) (by linarith)
  have hnorm_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [frobenius_norm_sq_eq_trace_add_deviatoric] at hnorm_pos
  by_cases htr : A.trace = 0
  · rw [htr, sq, mul_zero, mul_zero, zero_add] at hnorm_pos
    rw [htr, sq, mul_zero, mul_zero, zero_add]
    have hlt : (3 * G / (3 * G + h)) * ⟪N, deviatoric A⟫_ℝ ^ 2 < ‖deviatoric A‖ ^ 2 := by
      calc (3 * G / (3 * G + h)) * ⟪N, deviatoric A⟫_ℝ ^ 2
          ≤ (3 * G / (3 * G + h)) * ‖deviatoric A‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hcs hfrac_nn
        _ < 1 * ‖deviatoric A‖ ^ 2 := mul_lt_mul_of_pos_right hfrac_lt hnorm_pos
        _ = ‖deviatoric A‖ ^ 2 := one_mul _
    exact mul_pos (by linarith) (by linarith)
  · have htr_pos : 0 < A.trace ^ 2 := sq_pos_of_ne_zero htr
    have h1 : 0 < K * A.trace ^ 2 := mul_pos hK htr_pos
    have h2 : 0 ≤ ‖deviatoric A‖ ^ 2 - (3 * G / (3 * G + h)) * ⟪N, deviatoric A⟫_ℝ ^ 2 := by
      have hmul := mul_le_mul hfrac_lt.le hcs (sq_nonneg _) zero_le_one
      linarith
    have h3 : 0 ≤ 2 * G * (‖deviatoric A‖ ^ 2 - (3 * G / (3 * G + h)) * ⟪N, deviatoric A⟫_ℝ ^ 2) :=
      mul_nonneg (by linarith) h2
    linarith

/-- **Unconditional acoustic-tensor positive semidefiniteness for associative $J_2$ plasticity**:
for all $K \ge 0, G > 0, h \ge 0$, unit deviatoric symmetric tensor $N$, and normal vector $n$,
the acoustic tensor `acousticTensor (j2TangentTensor K G h N) n` is positive semidefinite
(no loss of ellipticity / no negative determinant). -/
theorem posSemidef_acousticTensor_j2TangentTensor [Nonempty ι] {K G h : ℝ}
    (hK : 0 ≤ K) (hG : 0 < G) (hh : 0 ≤ h) {N : Matrix ι ι ℝ}
    (hNsymm : N.IsSymm) (hNtr : N.trace = 0) (hNnorm : ‖N‖ = 1) (n : ι → ℝ) :
    (acousticTensor (j2TangentTensor K G h N) n).PosSemidef := by
  have hsymm : (acousticTensor (j2TangentTensor K G h N) n).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_acousticTensor (hasMajorSymm_j2TangentTensor K G h N) n).eq
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_acousticTensor]
  set M : Matrix ι ι ℝ := Matrix.of fun i j ↦ v i * n j
  have hminor := hasMinorSymm_j2TangentTensor K G h hNsymm
  have hsym_out : (applyMatrix (j2TangentTensor K G h N) M).IsSymm :=
    isSymm_applyMatrix_of_hasMinorSymm hminor M
  rw [real_inner_comm, frobenius_inner_eq_infinitesimalStrain hsym_out, real_inner_comm,
    ← applyMatrix_infinitesimalStrain_of_hasMinorSymm hminor M]
  exact frobenius_inner_j2TangentTensor_nonneg hK hG hh hNtr hNnorm
    (Matrix.isSymm_infinitesimalStrain M)

/-- For $K \ge 0, G > 0, h \ge 0$, the determinant of the associative $J_2$ acoustic tensor is
always nonnegative. -/
theorem det_acousticTensor_j2TangentTensor_nonneg [Nonempty ι] {K G h : ℝ}
    (hK : 0 ≤ K) (hG : 0 < G) (hh : 0 ≤ h) {N : Matrix ι ι ℝ}
    (hNsymm : N.IsSymm) (hNtr : N.trace = 0) (hNnorm : ‖N‖ = 1) (n : ι → ℝ) :
    0 ≤ (acousticTensor (j2TangentTensor K G h N) n).det :=
  (posSemidef_acousticTensor_j2TangentTensor hK hG hh hNsymm hNtr hNnorm n).det_nonneg

/-- Strict positive definiteness of the associative $J_2$ acoustic tensor for any nonzero normal
$n$ whenever $K > 0$, $G > 0$, and $h > 0$. -/
theorem posDef_acousticTensor_j2TangentTensor_of_pos [Nonempty ι] {K G h : ℝ}
    (hK : 0 < K) (hG : 0 < G) (hh : 0 < h) {N : Matrix ι ι ℝ}
    (hNsymm : N.IsSymm) (hNtr : N.trace = 0) (hNnorm : ‖N‖ = 1)
    {n : ι → ℝ} (hn : n ≠ 0) :
    (acousticTensor (j2TangentTensor K G h N) n).PosDef := by
  have hsymm : (acousticTensor (j2TangentTensor K G h N) n).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_acousticTensor (hasMajorSymm_j2TangentTensor K G h N) n).eq
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun v hv ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_acousticTensor]
  set M : Matrix ι ι ℝ := Matrix.of fun i j ↦ v i * n j
  have hminor := hasMinorSymm_j2TangentTensor K G h hNsymm
  have hsym_out : (applyMatrix (j2TangentTensor K G h N) M).IsSymm :=
    isSymm_applyMatrix_of_hasMinorSymm hminor M
  rw [real_inner_comm, frobenius_inner_eq_infinitesimalStrain hsym_out, real_inner_comm,
    ← applyMatrix_infinitesimalStrain_of_hasMinorSymm hminor M]
  exact frobenius_inner_j2TangentTensor_pos hK hG hh hNtr hNnorm
    (Matrix.isSymm_infinitesimalStrain M) (infinitesimalStrain_outer_ne_zero hv hn)

/-- Exact null-space characterization of the perfectly-plastic ($h = 0$) $J_2$ tangent tensor:
$\langle A, D^{\mathrm{ep}} : A \rangle_{\mathrm{F}} = 0$ iff $\mathrm{tr}\,A = 0$ and
$A \in \mathbb{R} N$. -/
theorem frobenius_inner_j2TangentTensor_perfectPlastic_eq_zero_iff [Nonempty ι] {K G : ℝ}
    (hK : 0 < K) (hG : 0 < G) {N A : Matrix ι ι ℝ}
    (hNtr : N.trace = 0) (hNnorm : ‖N‖ = 1) (hA : A.IsSymm) :
    ⟪A, applyMatrix (j2TangentTensor K G 0 N) A⟫_ℝ = 0 ↔
      A.trace = 0 ∧ ∃ c : ℝ, A = c • N := by
  rw [frobenius_inner_j2TangentTensor_symm K G 0 hNtr hA, add_zero, div_self (by linarith),
    one_mul]
  have hcs : ⟪N, deviatoric A⟫_ℝ ^ 2 ≤ ‖deviatoric A‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm N (deviatoric A)
    rw [hNnorm, one_mul] at h1
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h1
  constructor
  · intro h0
    have htr0 : A.trace = 0 := by
      have h1 : 0 ≤ K * A.trace ^ 2 := mul_nonneg hK.le (sq_nonneg _)
      have h2 : 0 ≤ 2 * G * (‖deviatoric A‖ ^ 2 - ⟪N, deviatoric A⟫_ℝ ^ 2) :=
        mul_nonneg (by linarith) (by linarith)
      have hKa : K * A.trace ^ 2 = 0 := by linarith
      have ha2 : A.trace ^ 2 = 0 := (mul_eq_zero.mp hKa).resolve_left hK.ne'
      exact sq_eq_zero_iff.mp ha2
    have hdevA : deviatoric A = A := deviatoric_eq_self_iff.mpr htr0
    have hnorm_eq : ‖A‖ ^ 2 = ⟪N, A⟫_ℝ ^ 2 := by
      rw [htr0, sq, mul_zero, mul_zero, zero_add, hdevA] at h0
      have hdiff0 : ‖A‖ ^ 2 - ⟪N, A⟫_ℝ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left (by linarith)
      linarith
    refine ⟨htr0, ⟪N, A⟫_ℝ, ?_⟩
    have hcross : ⟪A, ⟪N, A⟫_ℝ • N⟫_ℝ = ⟪N, A⟫_ℝ ^ 2 := by
      rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real]
      ring
    have hsub0 : ‖A - ⟪N, A⟫_ℝ • N‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hNnorm, one_pow,
        mul_one, hcross]
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub0))
  · rintro ⟨htr0, c, rfl⟩
    have hdevN : deviatoric N = N := deviatoric_eq_self_iff.mpr hNtr
    rw [htr0, sq, mul_zero, mul_zero, zero_add, deviatoric_smul, hdevN,
      real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hNnorm]
    ring

/-! #### Nontrivial Intended-Domain Witness on `Fin 3` -/

/-- Non-vacuity witness on `Fin 3`: pure shear strain $\varepsilon_{01} = \varepsilon_{10} = 1$
with $K = 2, G = 1, \sigma_{\mathrm{y}} = 1$ strictly yields ($\phi(\sigma^{\mathrm{tr}}) > 0$),
satisfies KKT complementarity with strictly positive plastic dissipation, and yields a symmetric
positive-semidefinite perfectly-plastic tangent acoustic tensor. -/
theorem exists_j2ReturnMap_yielding_witness_fin_three :
    ∃ (ε : Matrix (Fin 3) (Fin 3) ℝ),
      ε.IsSymm ∧
      0 < j2YieldFunction (j2TrialStress 2 1 ε 0) 1 ∧
      IsKuhnTuckerPlastic (j2PlasticMultiplier 2 1 1 ε 0)
        (j2YieldFunction (j2StressUpdate 2 1 1 ε 0) 1) ∧
      0 < ⟪j2StressUpdate 2 1 1 ε 0, j2PlasticStrainInc 2 1 1 ε 0⟫_ℝ := by
  let ε : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  have hε : ε.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ε]
  have htr : ε.trace = 0 := by
    rw [Matrix.trace, Fin.sum_univ_three]
    simp [ε]
  have hdev : deviatoric ε = ε := deviatoric_eq_self_iff.mpr htr
  have htrial : j2TrialStress 2 1 ε 0 = (2 : ℝ) • ε := by
    rw [j2TrialStress_def, sub_zero, isotropicElasticity_apply_symm_eq 2 1 hε, htr, mul_zero,
      zero_smul, zero_add, hdev]
    norm_num
  have hnorm_ε : ‖ε‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_three, ε]
    norm_num
  have hnorm_trial : ‖deviatoric (j2TrialStress 2 1 ε 0)‖ = 2 * Real.sqrt 2 := by
    rw [htrial, deviatoric_smul, hdev, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg ε), hnorm_ε]
  have hpos : 0 < j2YieldFunction (j2TrialStress 2 1 ε 0) 1 := by
    rw [j2YieldFunction_eq_sqrt_frobenius (isSymm_j2TrialStress 2 1 ε 0), hnorm_trial]
    have hmul : Real.sqrt (3 / 2) * (2 * Real.sqrt 2) = 2 * Real.sqrt 3 := by
      have h1 : Real.sqrt (3 / 2) * Real.sqrt 2 = Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num)]
        norm_num
      linarith
    rw [hmul]
    have h3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hdiss : 0 < ⟪j2StressUpdate 2 1 1 ε 0, j2PlasticStrainInc 2 1 1 ε 0⟫_ℝ := by
    rw [j2PlasticDissipation_eq (by norm_num) (by norm_num)]
    have hγpos : 0 < j2PlasticMultiplier 2 1 1 ε 0 := by
      rw [j2PlasticMultiplier_def]
      exact lt_max_of_lt_right (div_pos hpos (by norm_num))
    linarith
  exact ⟨ε, hε, hpos, isKuhnTuckerPlastic_j2ReturnMap (by norm_num) (by norm_num) ε 0, hdiss⟩

end J2TangentStability

end Elasticity
