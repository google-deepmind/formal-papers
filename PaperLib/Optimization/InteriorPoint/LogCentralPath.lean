module

public import PaperLib.Optimization.InteriorPoint.LogDomainQP

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Central-Path Existence, Uniqueness, Stability, and Newton Direction Bounds for LDIPM

Foundational central-path and potential-reduction theory for the log-domain interior-point method
(LDIPM) on inequality-constrained convex quadratic programs:

- Hyperbolic-cosine central-path potential `Optimization.InteriorPoint.coshPotential`
  ($\psi(x) = e^x + e^{-x} - 2$) and vector potential
  `Optimization.InteriorPoint.centralPathPotential`
  ($\Psi(\gamma, \gamma^*) = \sum_i \psi(\gamma_i - \gamma^*_i)$).
- Existence and uniqueness of the log-domain central path $(z^*(\eta), \gamma^*(\eta))$ for
  every $\eta > 0$ under $H \succeq 0$, strict primal feasibility, bounded feasible sublevel
  sets, and $A^\top A + H \succ 0$ (`Optimization.InteriorPoint.exists_isLogDomainCentralPath`,
  `Optimization.InteriorPoint.unique_isLogDomainCentralPath`,
  `Optimization.InteriorPoint.existsUnique_isLogDomainCentralPath`).
- Exact algebraic $\eta$-stability (`Optimization.InteriorPoint.centralPathPotential_change_le`,
  `Optimization.InteriorPoint.norm_sub_centralPath_le`,
  `Optimization.InteriorPoint.centralPathPotential_change_shift_le`).
- Quadratic residual identity and norm bound for the log-domain Newton direction
  (`Optimization.InteriorPoint.centralPath_newtonDir_identity`,
  `Optimization.InteriorPoint.centralPath_newtonDir_sum_le_zero`,
  `Optimization.InteriorPoint.norm_newtonDir_le_of_potential`,
  `Optimization.InteriorPoint.norm_newtonDir_le_half_of_potential`).

All results are proved under standard Lean axioms.

## References

* Jordan Leung, Frank Permenter, Ilya V. Kolmanovsky, *A Computationally Governed Log-domain
  Interior-point Method for Model Predictive Control*, arXiv:2205.05648 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter
open scoped Topology Matrix

namespace Optimization.InteriorPoint

/-! ### 1. Hyperbolic-Cosine Central-Path Potential -/

section Potential

variable {ιm : Type*}

/-- Scalar **hyperbolic-cosine central-path potential**
$\psi(x) = e^x + e^{-x} - 2 = 2(\cosh x - 1)$. -/
@[expose] noncomputable def coshPotential (x : ℝ) : ℝ :=
  Real.exp x + Real.exp (-x) - 2

/-- Definitional formula for `coshPotential`. -/
theorem coshPotential_def (x : ℝ) :
    coshPotential x = Real.exp x + Real.exp (-x) - 2 := rfl

/-- At `0`, `coshPotential` vanishes. -/
@[simp, grind =]
lemma coshPotential_zero : coshPotential 0 = 0 := by simp [coshPotential_def]; norm_num

/-- Even symmetry of `coshPotential`. -/
theorem coshPotential_neg (x : ℝ) : coshPotential (-x) = coshPotential x := by
  simp only [coshPotential_def, neg_neg]; ring

/-- Perfect-square representation $\psi(x) = (e^{x/2} - e^{-x/2})^2$. -/
theorem coshPotential_eq_sq (x : ℝ) :
    coshPotential x = (Real.exp (x / 2) - Real.exp (-x / 2)) ^ 2 := by
  have h1 : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add, add_halves]
  have h2 : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by rw [sq, ← Real.exp_add]; ring_nf
  have h12 : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [coshPotential_def, ← h1, ← h2]
  linarith [show (Real.exp (x / 2) - Real.exp (-x / 2)) ^ 2 =
    Real.exp (x / 2) ^ 2 - 2 * (Real.exp (x / 2) * Real.exp (-x / 2)) +
      Real.exp (-x / 2) ^ 2 by ring]

/-- Nonnegativity of `coshPotential`. -/
@[simp]
lemma coshPotential_nonneg (x : ℝ) : 0 ≤ coshPotential x := by
  rw [coshPotential_eq_sq]; exact sq_nonneg _

/-- Zero characterization `coshPotential x = 0 ↔ x = 0`. -/
theorem coshPotential_eq_zero_iff (x : ℝ) : coshPotential x = 0 ↔ x = 0 := by
  rw [coshPotential_eq_sq, sq_eq_zero_iff, sub_eq_zero, Real.exp_eq_exp]
  constructor <;> intro h <;> linarith

private theorem sq_le_coshPotential_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ coshPotential x := by
  let g₁ : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  let g₂ : ℝ → ℝ := fun t ↦ Real.exp t + Real.exp (-t) - 2 - t ^ 2
  have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ (coshPotential t) t := fun t ↦ by
    have hExp : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have hNegExp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).scomp t (hasDerivAt_neg t)
    have hLin : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    convert (hExp.sub hNegExp).sub hLin using 1
    rw [coshPotential_def]; ring
  have hg₁_mono : Monotone g₁ :=
    monotone_of_deriv_nonneg (fun t ↦ (hg₁_deriv t).differentiableAt) fun t ↦ by
      rw [(hg₁_deriv t).deriv]; exact coshPotential_nonneg t
  have hg₂_deriv : ∀ t : ℝ, HasDerivAt g₂ (g₁ t) t := fun t ↦ by
    have hExp : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have hNegExp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).scomp t (hasDerivAt_neg t)
    have hSq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert ((hExp.add hNegExp).sub_const 2).sub hSq using 1
  have hg₂_mono : MonotoneOn g₂ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg₂_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg₂_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Ici, Set.mem_Ioi] at ht; rw [(hg₂_deriv t).deriv]
        exact (by simp [g₁] : g₁ 0 = 0) ▸ hg₁_mono ht.le
  have h0 : g₂ 0 = 0 := by simp [g₂]; norm_num
  have hLe := hg₂_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [g₂, h0, coshPotential_def] at hLe ⊢
  linarith

/-- Quadratic lower bound $x^2 \le \psi(x)$ for all $x \in \mathbb{R}$. -/
theorem sq_le_coshPotential (x : ℝ) : x ^ 2 ≤ coshPotential x := by
  rcases le_total 0 x with hx | hx
  · exact sq_le_coshPotential_nonneg hx
  · have hNeg := sq_le_coshPotential_nonneg (neg_nonneg.mpr hx)
    rwa [coshPotential_neg, neg_sq] at hNeg

/-- Hyperbolic identity $(e^x - e^{-x})^2 = \psi(x)(\psi(x) + 4)$. -/
theorem sinh_sq_eq_coshPotential (x : ℝ) :
    (Real.exp x - Real.exp (-x)) ^ 2 = coshPotential x * (coshPotential x + 4) := by
  have hProd : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [coshPotential_def]
  linear_combination -4 * hProd

/-- Hyperbolic sine identity $\sinh^2 x = \frac{\psi(x)}{2}\bigl(\frac{\psi(x)}{2} + 2\bigr)$. -/
theorem real_sinh_sq_eq_coshPotential (x : ℝ) :
    Real.sinh x ^ 2 = (coshPotential x / 2) * (coshPotential x / 2 + 2) := by
  rw [Real.sinh_eq]; linarith [sinh_sq_eq_coshPotential x]

/-- Perturbation bound $\psi(x + h) \le e^{|h|} \psi(x) + 2(e^{|h|} - 1)$ for all
$x, h \in \mathbb{R}$. -/
theorem coshPotential_add_le (x h : ℝ) :
    coshPotential (x + h) ≤ Real.exp |h| * coshPotential x + 2 * (Real.exp |h| - 1) := by
  have h1 := Real.exp_le_exp.mpr (le_abs_self h)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs h)
  have hxPos : 0 ≤ Real.exp x := (Real.exp_pos x).le
  have hnxPos : 0 ≤ Real.exp (-x) := (Real.exp_pos (-x)).le
  rw [coshPotential_def, coshPotential_def, Real.exp_add, neg_add, Real.exp_add]
  nlinarith

/-- Vector **central-path potential**
$\Psi(\gamma, \gamma^*) = \sum_{i \in \iota_m} \psi(\gamma_i - \gamma^*_i)$. -/
@[expose] noncomputable def centralPathPotential [Fintype ιm] (γ γStar : ιm → ℝ) : ℝ :=
  ∑ i : ιm, coshPotential (γ i - γStar i)

/-- Definitional formula for `centralPathPotential`. -/
theorem centralPathPotential_def [Fintype ιm] (γ γStar : ιm → ℝ) :
    centralPathPotential γ γStar = ∑ i : ιm, coshPotential (γ i - γStar i) := rfl

/-- At `γ = γStar`, `centralPathPotential` vanishes. -/
@[simp, grind =]
lemma centralPathPotential_self [Fintype ιm] (γ : ιm → ℝ) :
    centralPathPotential γ γ = 0 := by simp [centralPathPotential_def]

/-- Symmetry of `centralPathPotential`. -/
theorem centralPathPotential_comm [Fintype ιm] (γ₁ γ₂ : ιm → ℝ) :
    centralPathPotential γ₁ γ₂ = centralPathPotential γ₂ γ₁ := by
  simp only [centralPathPotential_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← coshPotential_neg, neg_sub]

/-- Nonnegativity of `centralPathPotential`. -/
@[simp]
lemma centralPathPotential_nonneg [Fintype ιm] (γ γStar : ιm → ℝ) :
    0 ≤ centralPathPotential γ γStar :=
  Finset.sum_nonneg fun _ _ ↦ coshPotential_nonneg _

/-- Zero characterization `centralPathPotential γ γStar = 0 ↔ γ = γStar`. -/
theorem centralPathPotential_eq_zero_iff [Fintype ιm] (γ γStar : ιm → ℝ) :
    centralPathPotential γ γStar = 0 ↔ γ = γStar := by
  rw [centralPathPotential_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ coshPotential_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, coshPotential_eq_zero_iff, sub_eq_zero]
  exact funext_iff.symm

/-- Coordinatewise bound $\psi(\gamma_i - \gamma^*_i) \le \Psi(\gamma, \gamma^*)$. -/
theorem coshPotential_le_centralPathPotential [Fintype ιm]
    (γ γStar : ιm → ℝ) (i : ιm) :
    coshPotential (γ i - γStar i) ≤ centralPathPotential γ γStar :=
  Finset.single_le_sum (fun j _ ↦ coshPotential_nonneg (γ j - γStar j)) (Finset.mem_univ i)

/-- Coordinatewise quadratic bound $(\gamma_i - \gamma^*_i)^2 \le \Psi(\gamma, \gamma^*)$. -/
theorem sq_sub_le_centralPathPotential [Fintype ιm]
    (γ γStar : ιm → ℝ) (i : ιm) :
    (γ i - γStar i) ^ 2 ≤ centralPathPotential γ γStar :=
  (sq_le_coshPotential _).trans (coshPotential_le_centralPathPotential γ γStar i)

end Potential

/-! ### 2. Existence and Uniqueness of the Log-Domain Central Path -/

section CentralPathExistence

variable {ιp ιm : Type*}

private noncomputable def qpObj [Fintype ιp]
    (H : Matrix ιp ιp ℝ) (c z : ιp → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z

private noncomputable def barrierObj [Fintype ιp] [Fintype ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η : ℝ) (z : ιp → ℝ) : ℝ :=
  (1 / η) * qpObj H c z - ∑ i : ιm, Real.log ((A *ᵥ z + b) i)

private def dotCLM [Fintype ιp] (w : ιp → ℝ) : (ιp → ℝ) →L[ℝ] ℝ :=
  { toFun := fun v ↦ w ⬝ᵥ v
    map_add' := fun u v ↦ dotProduct_add w u v
    map_smul' := fun r v ↦ by simp [dotProduct_smul]
    cont := by
      have hEq : (fun v : ιp → ℝ ↦ w ⬝ᵥ v) = ∑ i : ιp, fun v : ιp → ℝ ↦ w i * v i := by
        ext v; simp [dotProduct]
      rw [hEq]
      exact Finset.sum_induction (fun i (v : ιp → ℝ) ↦ w i * v i) Continuous
        (fun _ _ ha hb ↦ ha.add hb) continuous_const
        fun i _ ↦ continuous_const.mul (continuous_apply i) }

private theorem qpObj_convex_comb [Fintype ιp] {H : Matrix ιp ιp ℝ} (hH : H.PosSemidef)
    (c : ιp → ℝ) (x y : ιp → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    qpObj H c ((1 - t) • x + t • y) ≤ (1 - t) * qpObj H c x + t * qpObj H c y := by
  have hComm : x ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ (H *ᵥ x) := hH.isHermitian.isSymm.dotProduct_mulVec_comm
  have hQuadNonneg : 0 ≤ (x - y) ⬝ᵥ (H *ᵥ (x - y)) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (x - y)
  have hQuadExpand : (x - y) ⬝ᵥ (H *ᵥ (x - y)) =
      x ⬝ᵥ (H *ᵥ x) - 2 * (x ⬝ᵥ (H *ᵥ y)) + y ⬝ᵥ (H *ᵥ y) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hComm]; ring
  have hCombQuad : ((1 - t) • x + t • y) ⬝ᵥ (H *ᵥ ((1 - t) • x + t • y)) =
      (1 - t) ^ 2 * (x ⬝ᵥ (H *ᵥ x)) + 2 * (1 - t) * t * (x ⬝ᵥ (H *ᵥ y)) +
        t ^ 2 * (y ⬝ᵥ (H *ᵥ y)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, hComm]; ring
  have hCombLin : c ⬝ᵥ ((1 - t) • x + t • y) = (1 - t) * (c ⬝ᵥ x) + t * (c ⬝ᵥ y) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hAlg : (1 - t) * qpObj H c x + t * qpObj H c y - qpObj H c ((1 - t) • x + t • y) =
      (1 / 2 : ℝ) * (1 - t) * t * ((x - y) ⬝ᵥ (H *ᵥ (x - y))) := by
    simp only [qpObj]; rw [hCombQuad, hCombLin, hQuadExpand]; ring
  have hNonneg := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (sub_nonneg.mpr ht1)) ht0) hQuadNonneg
  linarith

private theorem hasFDerivAt_qpObj [Fintype ιp] {H : Matrix ιp ιp ℝ} (hH : H.PosSemidef)
    (c : ιp → ℝ) (zStar : ιp → ℝ) :
    HasFDerivAt (qpObj H c) (dotCLM (H *ᵥ zStar + c)) zStar := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hComm : ∀ v : ιp → ℝ, zStar ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ zStar) :=
    fun _ ↦ hH.isHermitian.isSymm.dotProduct_mulVec_comm
  have hRem : (fun v : ιp → ℝ ↦
      qpObj H c (zStar + v) - qpObj H c zStar - (dotCLM (H *ᵥ zStar + c)) v) =
      fun v : ιp → ℝ ↦ (1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v)) := by
    ext v
    simp only [qpObj, dotCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
      add_dotProduct, hComm v, dotProduct_comm (H *ᵥ zStar) v]
    ring
  rw [hRem]
  set C : ℝ := (1 / 2 : ℝ) * ∑ j : ιp, ∑ k : ιp, |H j k|
  have hBigO : (fun v : ιp → ℝ ↦ (1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v))) =O[𝓝 0]
      (fun v : ιp → ℝ ↦ ‖v‖ * ‖v‖) := by
    refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg v)), Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hDot : |v ⬝ᵥ (H *ᵥ v)| ≤ (∑ j : ιp, ∑ k : ιp, |H j k|) * (‖v‖ * ‖v‖) := by
      simp only [dotProduct, Matrix.mulVec]
      have hSumJ : (∑ j : ιp, |v j * ∑ k : ιp, H j k * v k|) ≤
          ∑ j : ιp, ‖v‖ * ∑ k : ιp, |H j k| * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul (norm_le_pi_norm v j) ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (abs_nonneg _)))
          (abs_nonneg _) (norm_nonneg v)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (hSumJ.trans_eq ?_)
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]; ring
    simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left hDot (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hLittleO : (fun v : ιp → ℝ ↦ ‖v‖ * ‖v‖) =o[𝓝 0] (fun v : ιp → ℝ ↦ ‖v‖) := by
    rw [Asymptotics.isLittleO_iff]
    intro r hr
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun {v} hv ↦ ?_⟩
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg v)),
      Real.norm_of_nonneg (norm_nonneg v)]
    exact mul_le_mul_of_nonneg_right (by simpa [dist_zero_right] using hv : ‖v‖ < r).le
      (norm_nonneg v)
  exact Asymptotics.isLittleO_norm_right.mp (hBigO.trans_isLittleO hLittleO)

private theorem sum_slack_le [Fintype ιp] [Fintype ιm]
    (A : Matrix ιm ιp ℝ) (b : ιm → ℝ) (z₀ z : ιp → ℝ) :
    ∑ i : ιm, (A *ᵥ z + b) i ≤
      (∑ i : ιm, ∑ j : ιp, |A i j|) * ‖z - z₀‖ + ∑ i : ιm, (A *ᵥ z₀ + b) i := by
  have hSplit : ∀ i : ιm, (A *ᵥ z + b) i = (A *ᵥ (z - z₀)) i + (A *ᵥ z₀ + b) i := fun i ↦ by
    rw [Matrix.mulVec_sub]; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hSumEq : ∑ i : ιm, (A *ᵥ z + b) i =
      ∑ i : ιm, (A *ᵥ (z - z₀)) i + ∑ i : ιm, (A *ᵥ z₀ + b) i := by
    simp_rw [hSplit, Finset.sum_add_distrib]
  have hSumA : (∑ i : ιm, ∑ j : ιp, |A i j| * ‖z - z₀‖) =
      (∑ i : ιm, ∑ j : ιp, |A i j|) * ‖z - z₀‖ := by
    simp only [← Finset.sum_mul]
  have hSubLe : ∑ i : ιm, (A *ᵥ (z - z₀)) i ≤ (∑ i : ιm, ∑ j : ιp, |A i j|) * ‖z - z₀‖ := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hSumA
    simp only [Matrix.mulVec, dotProduct]
    exact (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (z - z₀) j) (abs_nonneg _)))
  linarith

private theorem barrierObj_sublevel_bounded [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef)
    {z₀ : ιp → ℝ} (hz₀ : ∀ i : ιm, 0 < (A *ᵥ z₀ + b) i)
    (hSub : ∀ β : ℝ, Bornology.IsBounded
      { z : ιp → ℝ | qpObj H c z ≤ β ∧ ∀ i : ιm, 0 ≤ (A *ᵥ z + b) i })
    {η : ℝ} (hη : 0 < η) :
    ∃ R_max > 0, ∀ z : ιp → ℝ, (∀ i : ιm, 0 < (A *ᵥ z + b) i) →
      barrierObj H c A b η z ≤ barrierObj H c A b η z₀ → ‖z - z₀‖ < R_max := by
  obtain ⟨R₀, hR₀⟩ := (hSub (qpObj H c z₀ + 1)).subset_ball z₀
  set R : ℝ := max R₀ 1
  have hRPos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hBallSub : { z : ιp → ℝ | qpObj H c z ≤ qpObj H c z₀ + 1 ∧ ∀ i : ιm, 0 ≤ (A *ᵥ z + b) i } ⊆
      Metric.ball z₀ R := hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  set C_A : ℝ := ∑ i : ιm, ∑ j : ιp, |A i j|
  set C_b : ℝ := ∑ i : ιm, (A *ᵥ z₀ + b) i
  have hCAPos : 0 ≤ C_A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set ε : ℝ := 1 / (2 * η * R * (C_A + 1))
  have hεPos : 0 < ε := by positivity
  set R_max : ℝ := max R (2 * η * R * (barrierObj H c A b η z₀ - (1 / η) * qpObj H c z₀ +
    ε * C_b - (Fintype.card ιm : ℝ) * (1 + Real.log ε))) + 1
  refine ⟨R_max, by positivity, fun z hzPos hfz ↦ ?_⟩
  rcases lt_or_ge ‖z - z₀‖ R with hLt | hGe
  · exact hLt.trans_le ((le_max_left R _).trans (by linarith))
  · have hNormPos : 0 < ‖z - z₀‖ := lt_of_lt_of_le hRPos hGe
    set t : ℝ := R / ‖z - z₀‖
    have htPos : 0 < t := div_pos hRPos hNormPos
    have htLe : t ≤ 1 := (div_le_one hNormPos).mpr hGe
    set w : ιp → ℝ := (1 - t) • z₀ + t • z
    have hwDist : ‖w - z₀‖ = R := by
      have hwSub : w - z₀ = t • (z - z₀) := by simp only [w]; module
      rw [hwSub, norm_smul, Real.norm_of_nonneg htPos.le, div_mul_cancel₀ _ hNormPos.ne']
    have hwFeas : ∀ i : ιm, 0 ≤ (A *ᵥ w + b) i := fun i ↦ by
      have hEq : (A *ᵥ w + b) i = (1 - t) * (A *ᵥ z₀ + b) i + t * (A *ᵥ z + b) i := by
        simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      rw [hEq]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr htLe) (hz₀ i).le)
        (mul_nonneg htPos.le (hzPos i).le)
    have hqwGt : qpObj H c z₀ + 1 < qpObj H c w := by
      by_contra hLe; push Not at hLe
      exact absurd (Metric.mem_ball.mp (hBallSub ⟨hLe, hwFeas⟩))
        (by rw [dist_eq_norm, hwDist]; exact lt_irrefl R)
    have hConv := qpObj_convex_comb hH c z₀ z htPos.le htLe
    have hGrow : qpObj H c z₀ + ‖z - z₀‖ / R ≤ qpObj H c z := by
      have hMul := mul_lt_mul_of_pos_left (by linarith : 1 < t * (qpObj H c z - qpObj H c z₀))
        (div_pos hNormPos hRPos)
      have hCancel : (‖z - z₀‖ / R) * (t * (qpObj H c z - qpObj H c z₀)) =
          qpObj H c z - qpObj H c z₀ := by
        simp only [t]; field_simp [hRPos.ne', hNormPos.ne']
      linarith
    have hEachLog : ∀ i : ιm,
        Real.log ((A *ᵥ z + b) i) ≤ ε * (A *ᵥ z + b) i - (1 + Real.log ε) := fun i ↦ by
      have hLe := Real.log_le_sub_one_of_pos (mul_pos hεPos (hzPos i))
      rw [Real.log_mul hεPos.ne' (hzPos i).ne'] at hLe; linarith
    have hSum1 : ∑ i : ιm, Real.log ((A *ᵥ z + b) i) ≤
        ε * (∑ i : ιm, (A *ᵥ z + b) i) - (Fintype.card ιm : ℝ) * (1 + Real.log ε) := by
      refine (Finset.sum_le_sum fun i _ ↦ hEachLog i).trans_eq ?_
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have hEpsCA : ε * C_A ≤ 1 / (2 * η * R) := by
      simp only [ε]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hSlack := mul_le_mul_of_nonneg_left (sum_slack_le A b z₀ z) hεPos.le
    have hLog : ∑ i : ιm, Real.log ((A *ᵥ z + b) i) ≤
        (1 / (2 * η * R)) * ‖z - z₀‖ + ε * C_b - (Fintype.card ιm : ℝ) * (1 + Real.log ε) := by
      nlinarith [norm_nonneg (z - z₀)]
    have hqDiv : (1 / η) * (qpObj H c z₀ + ‖z - z₀‖ / R) ≤ (1 / η) * qpObj H c z :=
      mul_le_mul_of_nonneg_left hGrow (one_div_nonneg.mpr hη.le)
    have hLower : (1 / (2 * η * R)) * ‖z - z₀‖ ≤ barrierObj H c A b η z -
        (1 / η) * qpObj H c z₀ + ε * C_b - (Fintype.card ιm : ℝ) * (1 + Real.log ε) := by
      have hAlg2 : (1 / η) * (qpObj H c z₀ + ‖z - z₀‖ / R) - (1 / (2 * η * R)) * ‖z - z₀‖ =
          (1 / η) * qpObj H c z₀ + (1 / (2 * η * R)) * ‖z - z₀‖ := by
        field_simp [hη.ne', hRPos.ne']; ring
      simp only [barrierObj]; linarith
    have hMul := mul_le_mul_of_nonneg_left (hLower.trans (by linarith) :
      (1 / (2 * η * R)) * ‖z - z₀‖ ≤ barrierObj H c A b η z₀ -
        (1 / η) * qpObj H c z₀ + ε * C_b - (Fintype.card ιm : ℝ) * (1 + Real.log ε))
      (by positivity : 0 ≤ 2 * η * R)
    have hCancel : (2 * η * R) * ((1 / (2 * η * R)) * ‖z - z₀‖) = ‖z - z₀‖ := by
      field_simp [hη.ne', hRPos.ne']
    exact (by linarith : ‖z - z₀‖ ≤ 2 * η * R * (barrierObj H c A b η z₀ -
      (1 / η) * qpObj H c z₀ + ε * C_b - (Fintype.card ιm : ℝ) * (1 + Real.log ε))).trans_lt
      ((le_max_right R _).trans_lt (by linarith))

private theorem barrierObj_slack_lower [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef)
    {z₀ : ιp → ℝ} (hz₀ : ∀ i : ιm, 0 < (A *ᵥ z₀ + b) i)
    {η : ℝ} (hη : 0 < η) {R_max : ℝ} (hRmax : 0 < R_max) :
    ∃ δ > 0, ∀ z : ιp → ℝ, ‖z - z₀‖ ≤ R_max → (∀ i : ιm, 0 < (A *ᵥ z + b) i) →
      barrierObj H c A b η z ≤ barrierObj H c A b η z₀ → ∀ i : ιm, δ < (A *ᵥ z + b) i := by
  set C_A : ℝ := ∑ i : ιm, ∑ j : ιp, |A i j|
  set C_b : ℝ := ∑ i : ιm, (A *ᵥ z₀ + b) i
  have hCAPos : 0 ≤ C_A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set Q_min : ℝ := -(∑ j : ιp, |c j|) * (‖z₀‖ + R_max)
  set M_top : ℝ := C_A * R_max + C_b + 1
  have hMtopGeOne : 1 ≤ M_top := by
    have hCbPos : 0 ≤ C_b := Finset.sum_nonneg fun i _ ↦ (hz₀ i).le
    simp only [M_top]; nlinarith
  set L_max : ℝ := barrierObj H c A b η z₀ - (1 / η) * Q_min +
    (Fintype.card ιm : ℝ) * Real.log M_top
  set δ : ℝ := Real.exp (-L_max) / 2
  refine ⟨δ, by positivity, fun z hzNorm hzPos hfz i₀ ↦ ?_⟩
  have hzBound : ‖z‖ ≤ ‖z₀‖ + R_max := by
    have h1 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by simpa [add_sub_cancel] using norm_add_le z₀ (z - z₀)
    linarith
  have hQuad : 0 ≤ z ⬝ᵥ (H *ᵥ z) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg z
  have hSumC : ∑ j : ιp, |c j * z j| ≤ ∑ j : ιp, |c j| * (‖z₀‖ + R_max) :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm z j).trans hzBound)
        (abs_nonneg _)
  have hAbs : |c ⬝ᵥ z| ≤ (∑ j : ιp, |c j|) * (‖z₀‖ + R_max) := by
    simp only [dotProduct]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hSumC.trans_eq (Finset.sum_mul _ _ _).symm)
  have hQmin : Q_min ≤ qpObj H c z := by
    have hLin : -(∑ j : ιp, |c j|) * (‖z₀‖ + R_max) ≤ c ⬝ᵥ z := by linarith [neg_abs_le (c ⬝ᵥ z)]
    simp only [qpObj, Q_min]; linarith
  have hSumLe := sum_slack_le A b z₀ z
  have hCoordTop : ∀ j : ιm, (A *ᵥ z + b) j ≤ M_top := fun j ↦ by
    have hSingle := Finset.single_le_sum (fun i _ ↦ (hzPos i).le) (Finset.mem_univ j)
    have hMulLe : C_A * ‖z - z₀‖ ≤ C_A * R_max := mul_le_mul_of_nonneg_left hzNorm hCAPos
    simp only [M_top]; linarith
  have hLogMtopNonneg : 0 ≤ Real.log M_top := Real.log_nonneg hMtopGeOne
  have hLogBound : ∑ j : ιm, Real.log ((A *ᵥ z + b) j) ≤
      Real.log ((A *ᵥ z + b) i₀) + (Fintype.card ιm : ℝ) * Real.log M_top := by
    classical
    have hEach : ∀ j : ιm, Real.log ((A *ᵥ z + b) j) ≤
        (if j = i₀ then Real.log ((A *ᵥ z + b) i₀) else 0) + Real.log M_top := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [hLogMtopNonneg]
      · simp only [hj, ↓reduceIte, zero_add]; exact Real.log_le_log (hzPos j) (hCoordTop j)
    exact (Finset.sum_le_sum fun j _ ↦ hEach j).trans_eq (by
      simp [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul])
  have hQDiv : (1 / η) * Q_min ≤ (1 / η) * qpObj H c z :=
    mul_le_mul_of_nonneg_left hQmin (one_div_nonneg.mpr hη.le)
  have hNegLogLe : -L_max ≤ Real.log ((A *ᵥ z + b) i₀) := by
    simp only [barrierObj, L_max] at hfz ⊢; linarith
  have hExpLe : Real.exp (-L_max) ≤ (A *ᵥ z + b) i₀ := by
    rw [← Real.exp_log (hzPos i₀)]; exact Real.exp_le_exp.mpr hNegLogLe
  exact (by simp only [δ]; linarith [Real.exp_pos (-L_max)] : δ < Real.exp (-L_max)).trans_le
    hExpLe

/-- **Existence of the log-domain central path**: under $H \succeq 0$, strict primal
feasibility, and bounded feasible sublevel sets, for every $\eta > 0$ there exists a pair
$(z^*, \gamma^*)$ satisfying `IsLogDomainCentralPath H c A b η zStar γStar`. -/
theorem exists_isLogDomainCentralPath [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef)
    (hStrict : ∃ z₀ : ιp → ℝ, ∀ i : ιm, 0 < (A *ᵥ z₀ + b) i)
    (hSub : ∀ β : ℝ, Bornology.IsBounded
      { z : ιp → ℝ | (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z ≤ β ∧
        ∀ i : ιm, 0 ≤ (A *ᵥ z + b) i })
    {η : ℝ} (hη : 0 < η) :
    ∃ zStar : ιp → ℝ, ∃ γStar : ιm → ℝ, IsLogDomainCentralPath H c A b η zStar γStar := by
  classical
  obtain ⟨z₀, hz₀⟩ := hStrict
  obtain ⟨R_max, hRmaxPos, hNormBound⟩ := barrierObj_sublevel_bounded hH hz₀ hSub hη
  obtain ⟨δ, hδPos, hSlackLower⟩ := barrierObj_slack_lower hH hz₀ hη hRmaxPos
  let K : Set (ιp → ℝ) := Metric.closedBall z₀ R_max ∩ { z : ιp → ℝ | ∀ i : ιm, δ ≤ (A *ᵥ z + b) i }
  have hClosedSlack : IsClosed { z : ιp → ℝ | ∀ i : ιm, δ ≤ (A *ᵥ z + b) i } := by
    rw [show { z : ιp → ℝ | ∀ i : ιm, δ ≤ (A *ᵥ z + b) i } =
      ⋂ i : ιm, (fun z : ιp → ℝ ↦ (A *ᵥ z + b) i) ⁻¹' Set.Ici δ by ext z; simp]
    exact isClosed_iInter fun i ↦
      isClosed_Ici.preimage ((dotCLM (A i)).continuous.add continuous_const)
  have hKCompact : IsCompact K := (isCompact_closedBall z₀ R_max).inter_right hClosedSlack
  have hz₀InK : z₀ ∈ K := ⟨Metric.mem_closedBall_self hRmaxPos.le,
    fun i ↦ (hSlackLower z₀ (by simpa using hRmaxPos.le) hz₀ le_rfl i).le⟩
  have hfCont : ContinuousOn (barrierObj H c A b η) K := by
    have hqCont : Continuous (qpObj H c) :=
      (continuous_const.mul (continuous_id.dotProduct
        (continuous_pi fun i ↦ (dotCLM (H i)).continuous))).add (dotCLM c).continuous
    have hSumEq : (fun x : ιp → ℝ ↦ ∑ i : ιm, Real.log ((A *ᵥ x + b) i)) =
        ∑ i : ιm, fun x : ιp → ℝ ↦ Real.log ((A *ᵥ x + b) i) := by ext x; simp
    have hLogCont : ContinuousOn (fun x : ιp → ℝ ↦ ∑ i : ιm, Real.log ((A *ᵥ x + b) i)) K := by
      rw [hSumEq]
      refine Finset.sum_induction (fun i ↦ fun x : ιp → ℝ ↦ Real.log ((A *ᵥ x + b) i))
        (fun g ↦ ContinuousOn g K) (fun _ _ ha hb ↦ ha.add hb) continuousOn_const
        fun i _ x hx ↦ ?_
      exact ((dotCLM (A i)).continuous.add continuous_const).continuousAt.continuousWithinAt.log
        (hδPos.trans_le (hx.2 i)).ne'
    exact (continuous_const.mul hqCont).continuousOn.sub hLogCont
  obtain ⟨zStar, hzStarInK, hzStarMin⟩ := hKCompact.exists_isMinOn ⟨z₀, hz₀InK⟩ hfCont
  have hzStarPos : ∀ i : ιm, 0 < (A *ᵥ zStar + b) i := fun i ↦ hδPos.trans_le (hzStarInK.2 i)
  have hfzStarLe : barrierObj H c A b η zStar ≤ barrierObj H c A b η z₀ := hzStarMin hz₀InK
  have hOpenSlack : IsOpen { z : ιp → ℝ | ∀ i : ιm, δ < (A *ᵥ z + b) i } := by
    rw [show { z : ιp → ℝ | ∀ i : ιm, δ < (A *ᵥ z + b) i } =
      ⋂ i : ιm, (fun z : ιp → ℝ ↦ (A *ᵥ z + b) i) ⁻¹' Set.Ioi δ by ext z; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioi.preimage ((dotCLM (A i)).continuous.add continuous_const)
  have hzStarInU : zStar ∈ Metric.ball z₀ R_max ∩ { z : ιp → ℝ | ∀ i : ιm, δ < (A *ᵥ z + b) i } :=
    ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hNormBound zStar hzStarPos hfzStarLe,
      hSlackLower zStar (by simpa [dist_eq_norm] using hzStarInK.1) hzStarPos hfzStarLe⟩
  have hLocalMin : IsLocalMin (barrierObj H c A b η) zStar :=
    hzStarMin.isLocalMin (Filter.mem_of_superset
      ((Metric.isOpen_ball.inter hOpenSlack).mem_nhds hzStarInU)
      fun z hz ↦ ⟨Metric.ball_subset_closedBall hz.1, fun i ↦ (hz.2 i).le⟩)
  have hFn : (fun z : ιp → ℝ ↦ ∑ i : ιm, Real.log ((A *ᵥ z + b) i)) =
      ∑ i : ιm, fun z : ιp → ℝ ↦ Real.log ((A *ᵥ z + b) i) := by ext z; simp
  have hLogDeriv : HasFDerivAt (fun z : ιp → ℝ ↦ ∑ i : ιm, Real.log ((A *ᵥ z + b) i))
      (∑ i : ιm, ((A *ᵥ zStar + b) i)⁻¹ • dotCLM (A i)) zStar := by
    rw [hFn]
    exact HasFDerivAt.sum fun i _ ↦
      ((dotCLM (A i)).hasFDerivAt.add_const (b i)).log (hzStarPos i).ne'
  have hCLMZero : (1 / η) • dotCLM (H *ᵥ zStar + c) -
      ∑ i : ιm, ((A *ᵥ zStar + b) i)⁻¹ • dotCLM (A i) = 0 :=
    ((hasFDerivAt_qpObj hH c zStar).const_mul (1 / η)).sub hLogDeriv |>.fderiv.symm.trans
      hLocalMin.fderiv_eq_zero
  let γStar : ιm → ℝ := fun i ↦ -Real.log ((A *ᵥ zStar + b) i / Real.sqrt η)
  refine ⟨zStar, γStar, ?_, ?_⟩
  · ext j
    have hj := congrArg (fun L : (ιp → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) hCLMZero
    simp only [sub_apply, smul_apply, sum_apply, zero_apply, smul_eq_mul, dotCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk] at hj
    have hSingleDot : ∀ w : ιp → ℝ, w ⬝ᵥ Pi.single j (1 : ℝ) = w j := fun w ↦ by
      simp [dotProduct, Pi.single_apply]
    simp_rw [hSingleDot] at hj
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hSumEq : Real.sqrt η * ∑ i : ιm, A i j * Real.exp (γStar i) =
        η * ∑ i : ιm, ((A *ᵥ zStar + b) i)⁻¹ * A i j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hExpI : Real.exp (γStar i) = Real.sqrt η * ((A *ᵥ zStar + b) i)⁻¹ := by
        simp only [γStar]
        rw [Real.exp_neg, Real.exp_log (div_pos (hzStarPos i) (Real.sqrt_pos.mpr hη)), inv_div]
        ring
      calc
        Real.sqrt η * (A i j * Real.exp (γStar i))
            = (Real.sqrt η * Real.sqrt η) * ((A *ᵥ zStar + b) i)⁻¹ * A i j := by rw [hExpI]; ring
        _ = η * (((A *ᵥ zStar + b) i)⁻¹ * A i j) := by rw [Real.mul_self_sqrt hη.le]; ring
    rw [hSumEq]
    have hMulEta := congrArg (fun x ↦ η * x) (sub_eq_zero.mp hj)
    change η * ((1 / η) * (H *ᵥ zStar + c) j) = η * ∑ i : ιm, ((A *ᵥ zStar + b) i)⁻¹ * A i j
      at hMulEta
    rw [← mul_assoc, mul_one_div_cancel hη.ne', one_mul] at hMulEta
    exact hMulEta.symm
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul, γStar, neg_neg,
      Real.exp_log (div_pos (hzStarPos i) (Real.sqrt_pos.mpr hη))]
    exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hη)

end CentralPathExistence

/-! ### 3. Exact Algebraic $\eta$-Stability and Central-Path Uniqueness -/

section StabilityAndUniqueness

variable {ιp ιm : Type*}

private lemma dotProduct_eq_quad_of_mulVec [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ} {u v : ιm → ℝ} {w : ιp → ℝ}
    (hu : Aᵀ *ᵥ u = H *ᵥ w) (hv : v = A *ᵥ w) :
    u ⬝ᵥ v = w ⬝ᵥ (H *ᵥ w) := by
  rw [hv, dotProduct_comm u (A *ᵥ w), ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    dotProduct_comm w (Aᵀ *ᵥ u), hu, dotProduct_comm]

private lemma exp_sub_mul_exp_neg_sub (a b : ℝ) :
    Real.exp a * Real.exp (-b) = Real.exp (a - b) := by
  rw [← Real.exp_add, sub_eq_add_neg]

/-- **Exact algebraic $\eta$-stability of the log-domain central path**: for two central-path
points $(z_1, \gamma_1)$ at $\eta_1 > 0$ and $(z_2, \gamma_2)$ at $\eta_2 > 0$,
$$\Psi(\gamma_1, \gamma_2) \le m \Bigl(\sqrt{\frac{\eta_1}{\eta_2}} +
\sqrt{\frac{\eta_2}{\eta_1}} - 2\Bigr).$$ -/
theorem centralPathPotential_change_le [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    {z₁ z₂ : ιp → ℝ} {γ₁ γ₂ : ιm → ℝ}
    (h₁ : IsLogDomainCentralPath H c A b η₁ z₁ γ₁)
    (h₂ : IsLogDomainCentralPath H c A b η₂ z₂ γ₂) :
    centralPathPotential γ₁ γ₂ ≤
      (Fintype.card ιm : ℝ) * (Real.sqrt (η₁ / η₂) + Real.sqrt (η₂ / η₁) - 2) := by
  let u : ιm → ℝ := (Real.sqrt η₁ • fun i ↦ Real.exp (γ₁ i)) -
    (Real.sqrt η₂ • fun i ↦ Real.exp (γ₂ i))
  let v : ιm → ℝ := (Real.sqrt η₁ • fun i ↦ Real.exp (-γ₁ i)) -
    (Real.sqrt η₂ • fun i ↦ Real.exp (-γ₂ i))
  have huEq : Aᵀ *ᵥ u = H *ᵥ (z₁ - z₂) := by
    change Aᵀ *ᵥ ((Real.sqrt η₁ • fun i ↦ Real.exp (γ₁ i)) -
      (Real.sqrt η₂ • fun i ↦ Real.exp (γ₂ i))) = H *ᵥ (z₁ - z₂)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h₁.1, h₂.1, Matrix.mulVec_sub]
    ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hvEq : v = A *ᵥ (z₁ - z₂) := by
    change (Real.sqrt η₁ • fun i ↦ Real.exp (-γ₁ i)) -
      (Real.sqrt η₂ • fun i ↦ Real.exp (-γ₂ i)) = A *ᵥ (z₁ - z₂)
    rw [h₁.2, h₂.2, Matrix.mulVec_sub]
    ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have huvNonneg : 0 ≤ u ⬝ᵥ v := by
    rw [dotProduct_eq_quad_of_mulVec huEq hvEq]
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (z₁ - z₂)
  have hSqrtProdPos : 0 < Real.sqrt (η₁ * η₂) := Real.sqrt_pos.mpr (mul_pos hη₁ hη₂)
  have hS1 : Real.sqrt (η₁ * η₂) * Real.sqrt (η₁ / η₂) = η₁ := by
    rw [← Real.sqrt_mul (mul_pos hη₁ hη₂).le,
      show η₁ * η₂ * (η₁ / η₂) = η₁ * η₁ by field_simp [hη₂.ne'], Real.sqrt_mul_self hη₁.le]
  have hS2 : Real.sqrt (η₁ * η₂) * Real.sqrt (η₂ / η₁) = η₂ := by
    rw [← Real.sqrt_mul (mul_pos hη₁ hη₂).le,
      show η₁ * η₂ * (η₂ / η₁) = η₂ * η₂ by field_simp [hη₁.ne'], Real.sqrt_mul_self hη₂.le]
  have hS12 : Real.sqrt η₁ * Real.sqrt η₂ = Real.sqrt (η₁ * η₂) := (Real.sqrt_mul hη₁.le η₂).symm
  have hTerm : ∀ i : ιm, u i * v i = Real.sqrt (η₁ * η₂) *
      ((Real.sqrt (η₁ / η₂) + Real.sqrt (η₂ / η₁) - 2) - coshPotential (γ₁ i - γ₂ i)) := fun i ↦ by
    have hRhs : Real.sqrt (η₁ * η₂) *
        ((Real.sqrt (η₁ / η₂) + Real.sqrt (η₂ / η₁) - 2) - coshPotential (γ₁ i - γ₂ i)) =
        η₁ + η₂ - Real.sqrt (η₁ * η₂) *
          (Real.exp (γ₁ i - γ₂ i) + Real.exp (-(γ₁ i - γ₂ i))) := by
      rw [coshPotential_def, mul_sub, mul_sub, mul_add, hS1, hS2]; ring
    rw [hRhs]
    simp only [u, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (Real.sqrt η₁ * Real.exp (γ₁ i) - Real.sqrt η₂ * Real.exp (γ₂ i)) *
        (Real.sqrt η₁ * Real.exp (-γ₁ i) - Real.sqrt η₂ * Real.exp (-γ₂ i)) =
        (Real.sqrt η₁ * Real.sqrt η₁) * (Real.exp (γ₁ i) * Real.exp (-γ₁ i)) +
          (Real.sqrt η₂ * Real.sqrt η₂) * (Real.exp (γ₂ i) * Real.exp (-γ₂ i)) -
          (Real.sqrt η₁ * Real.sqrt η₂) *
            (Real.exp (γ₁ i) * Real.exp (-γ₂ i) + Real.exp (γ₂ i) * Real.exp (-γ₁ i)) by ring,
      Real.mul_self_sqrt hη₁.le, Real.mul_self_sqrt hη₂.le,
      exp_sub_mul_exp_neg_sub (γ₁ i) (γ₁ i), sub_self, Real.exp_zero,
      exp_sub_mul_exp_neg_sub (γ₂ i) (γ₂ i), sub_self, Real.exp_zero,
      exp_sub_mul_exp_neg_sub (γ₁ i) (γ₂ i), exp_sub_mul_exp_neg_sub (γ₂ i) (γ₁ i), neg_sub,
      hS12]
    ring
  have hDotEq : u ⬝ᵥ v = Real.sqrt (η₁ * η₂) *
      ((Fintype.card ιm : ℝ) * (Real.sqrt (η₁ / η₂) + Real.sqrt (η₂ / η₁) - 2) -
        centralPathPotential γ₁ γ₂) := by
    simp only [dotProduct, hTerm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, centralPathPotential_def]
    ring
  rw [hDotEq] at huvNonneg
  linarith [nonneg_of_mul_nonneg_right huvNonneg hSqrtProdPos]

/-- **Uniqueness of the log-domain central path**: for fixed $\eta > 0$, there is at most one
pair $(z^*, \gamma^*)$ satisfying `IsLogDomainCentralPath H c A b η zStar γStar`. -/
theorem unique_isLogDomainCentralPath [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    {η : ℝ} (hη : 0 < η) {z₁ z₂ : ιp → ℝ} {γ₁ γ₂ : ιm → ℝ}
    (h₁ : IsLogDomainCentralPath H c A b η z₁ γ₁)
    (h₂ : IsLogDomainCentralPath H c A b η z₂ γ₂) :
    z₁ = z₂ ∧ γ₁ = γ₂ := by
  have hPotLe := centralPathPotential_change_le hH hη hη h₁ h₂
  rw [div_self hη.ne', Real.sqrt_one] at hPotLe
  have hGamma : γ₁ = γ₂ := (centralPathPotential_eq_zero_iff γ₁ γ₂).mp
    (le_antisymm (by linarith) (centralPathPotential_nonneg γ₁ γ₂))
  subst hGamma
  have hAz : A *ᵥ (z₁ - z₂) = 0 := by
    ext i; have h1i := congrFun h₁.2 i; have h2i := congrFun h₂.2 i
    rw [Matrix.mulVec_sub, Pi.sub_apply,
      Pi.zero_apply]; simp only [Pi.add_apply] at h1i h2i; linarith
  have hHz : H *ᵥ (z₁ - z₂) = 0 := by
    ext j; have h1j := congrFun h₁.1 j; have h2j := congrFun h₂.1 j
    rw [Matrix.mulVec_sub, Pi.sub_apply,
      Pi.zero_apply]; simp only [Pi.add_apply] at h1j h2j; linarith
  have hHAz : (Aᵀ * A + H) *ᵥ (z₁ - z₂) = 0 := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hAz, Matrix.mulVec_zero, hHz, zero_add]
  exact ⟨sub_eq_zero.mp (hHA.mulVec_injective (by simpa using hHAz)), rfl⟩

/-- **Existence and uniqueness of the log-domain central path** for every $\eta > 0$. -/
theorem existsUnique_isLogDomainCentralPath [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef)
    (hStrict : ∃ z₀ : ιp → ℝ, ∀ i : ιm, 0 < (A *ᵥ z₀ + b) i)
    (hSub : ∀ β : ℝ, Bornology.IsBounded
      { z : ιp → ℝ | (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z ≤ β ∧
        ∀ i : ιm, 0 ≤ (A *ᵥ z + b) i })
    (hHA : (Aᵀ * A + H).PosDef)
    {η : ℝ} (hη : 0 < η) :
    ∃! p : (ιp → ℝ) × (ιm → ℝ), IsLogDomainCentralPath H c A b η p.1 p.2 := by
  obtain ⟨zStar, γStar, hCP⟩ := exists_isLogDomainCentralPath hH hStrict hSub hη
  refine ⟨(zStar, γStar), hCP, fun p hp ↦ ?_⟩
  obtain ⟨hz, hγ⟩ := unique_isLogDomainCentralPath hH hHA hη hp hCP
  exact Prod.ext hz hγ

private theorem sqrt_div_add_inv_sub_two_le
    {ηMin η₁ η₂ : ℝ} (hηMin : 0 < ηMin) (hη₁ : ηMin ≤ η₁) (hη₂ : ηMin ≤ η₂) :
    Real.sqrt (η₁ / η₂) + Real.sqrt (η₂ / η₁) - 2 ≤
      (Real.sqrt η₁ - Real.sqrt η₂) ^ 2 / ηMin := by
  have h1Pos : 0 < η₁ := lt_of_lt_of_le hηMin hη₁
  have h2Pos : 0 < η₂ := lt_of_lt_of_le hηMin hη₂
  have hs1 : 0 < Real.sqrt η₁ := Real.sqrt_pos.mpr h1Pos
  have hs2 : 0 < Real.sqrt η₂ := Real.sqrt_pos.mpr h2Pos
  have hEq : Real.sqrt (η₁ / η₂) + Real.sqrt (η₂ / η₁) - 2 =
      (Real.sqrt η₁ - Real.sqrt η₂) ^ 2 / Real.sqrt (η₁ * η₂) := by
    rw [Real.sqrt_div h1Pos.le, Real.sqrt_div h2Pos.le, Real.sqrt_mul h1Pos.le]
    field_simp [hs1.ne', hs2.ne']
    nlinarith [Real.mul_self_sqrt h1Pos.le, Real.mul_self_sqrt h2Pos.le]
  rw [hEq]
  have hProdGe : ηMin ≤ Real.sqrt (η₁ * η₂) :=
    (Real.sqrt_mul_self hηMin.le).symm.trans_le
      (Real.sqrt_le_sqrt (mul_le_mul hη₁ hη₂ hηMin.le h1Pos.le))
  exact div_le_div_of_nonneg_left (sq_nonneg _) hηMin hProdGe

/-- **Uniform $\ell_\infty$ sensitivity of the log-domain central path**:
$\lVert \gamma^*(\eta_1) - \gamma^*(\eta_2) \rVert_\infty \le
\frac{\sqrt{m}}{\sqrt{\eta_{\min}}} \lvert \sqrt{\eta_1} - \sqrt{\eta_2} \rvert$
for all $\eta_1, \eta_2 \ge \eta_{\min} > 0$. -/
theorem norm_sub_centralPath_le [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef) {ηMin η₁ η₂ : ℝ} (hηMin : 0 < ηMin)
    (hη₁ : ηMin ≤ η₁) (hη₂ : ηMin ≤ η₂)
    {z₁ z₂ : ιp → ℝ} {γ₁ γ₂ : ιm → ℝ}
    (h₁ : IsLogDomainCentralPath H c A b η₁ z₁ γ₁)
    (h₂ : IsLogDomainCentralPath H c A b η₂ z₂ γ₂) :
    ‖γ₁ - γ₂‖ ≤
      (Real.sqrt (Fintype.card ιm : ℝ) / Real.sqrt ηMin) * |Real.sqrt η₁ - Real.sqrt η₂| := by
  have h1Pos : 0 < η₁ := lt_of_lt_of_le hηMin hη₁
  have h2Pos : 0 < η₂ := lt_of_lt_of_le hηMin hη₂
  set Δ : ℝ := (Real.sqrt (Fintype.card ιm : ℝ) / Real.sqrt ηMin) * |Real.sqrt η₁ - Real.sqrt η₂|
  have hΔNonneg : 0 ≤ Δ := by positivity
  rw [pi_norm_le_iff_of_nonneg hΔNonneg]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hPotLe : centralPathPotential γ₁ γ₂ ≤ Δ ^ 2 := by
    have hChange := centralPathPotential_change_le hH h1Pos h2Pos h₁ h₂
    have hMul := mul_le_mul_of_nonneg_left (sqrt_div_add_inv_sub_two_le hηMin hη₁ hη₂)
      (Nat.cast_nonneg (Fintype.card ιm))
    have hEqSq : (Fintype.card ιm : ℝ) * ((Real.sqrt η₁ - Real.sqrt η₂) ^ 2 / ηMin) = Δ ^ 2 := by
      simp only [Δ]
      rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hηMin.le, sq_abs]; ring
    linarith
  exact abs_le_of_sq_le_sq ((sq_sub_le_centralPathPotential γ₁ γ₂ i).trans hPotLe) hΔNonneg

/-- **Multiplicative potential bound under $\eta$-updates**: for any
$\gamma \in \mathbb{R}^{\iota_m}$ and central-path points $(z_1, \gamma_1)$ at
$\eta_1 \ge \eta_{\min} > 0$ and $(z_2, \gamma_2)$ at $\eta_2 \ge \eta_{\min} > 0$,
$$\Psi(\gamma, \gamma_2) + 2 m \le
\exp\Bigl(\frac{\sqrt{m}}{\sqrt{\eta_{\min}}} \lvert \sqrt{\eta_1} - \sqrt{\eta_2} \rvert\Bigr)
(\Psi(\gamma, \gamma_1) + 2 m).$$ -/
theorem centralPathPotential_change_shift_le [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef) {ηMin η₁ η₂ : ℝ} (hηMin : 0 < ηMin)
    (hη₁ : ηMin ≤ η₁) (hη₂ : ηMin ≤ η₂)
    {z₁ z₂ : ιp → ℝ} {γ₁ γ₂ : ιm → ℝ}
    (h₁ : IsLogDomainCentralPath H c A b η₁ z₁ γ₁)
    (h₂ : IsLogDomainCentralPath H c A b η₂ z₂ γ₂)
    (γ : ιm → ℝ) :
    centralPathPotential γ γ₂ + 2 * (Fintype.card ιm : ℝ) ≤
      Real.exp ((Real.sqrt (Fintype.card ιm : ℝ) / Real.sqrt ηMin) *
        |Real.sqrt η₁ - Real.sqrt η₂|) *
        (centralPathPotential γ γ₁ + 2 * (Fintype.card ιm : ℝ)) := by
  set Δ : ℝ := (Real.sqrt (Fintype.card ιm : ℝ) / Real.sqrt ηMin) * |Real.sqrt η₁ - Real.sqrt η₂|
  have hNorm : ‖γ₁ - γ₂‖ ≤ Δ := norm_sub_centralPath_le hH hηMin hη₁ hη₂ h₁ h₂
  have hCoord : ∀ i : ιm,
      coshPotential (γ i - γ₂ i) + 2 ≤ Real.exp Δ * (coshPotential (γ i - γ₁ i) + 2) := fun i ↦ by
    have hAdd := coshPotential_add_le (γ i - γ₁ i) (γ₁ i - γ₂ i)
    rw [(by ring : (γ i - γ₁ i) + (γ₁ i - γ₂ i) = γ i - γ₂ i)] at hAdd
    have hiLe : |γ₁ i - γ₂ i| ≤ Δ := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (γ₁ - γ₂) i).trans hNorm
    have hExpLe := Real.exp_le_exp.mpr hiLe
    have hTerm1 := mul_le_mul_of_nonneg_right hExpLe (coshPotential_nonneg (γ i - γ₁ i))
    linarith
  have hSum : ∑ i : ιm, (coshPotential (γ i - γ₂ i) + 2) ≤
      Real.exp Δ * ∑ i : ιm, (coshPotential (γ i - γ₁ i) + 2) :=
    (Finset.sum_le_sum fun i _ ↦ hCoord i).trans_eq (Finset.mul_sum _ _ _).symm
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hSum
  rw [← centralPathPotential_def, ← centralPathPotential_def] at hSum
  linarith

end StabilityAndUniqueness

/-! ### 4. Quadratic Residual Identity and Newton Direction Norm Bound -/

section NewtonDirectionBound

variable {ιp ιm : Type*}

/-- **Quadratic residual identity for the log-domain Newton direction**: at any central-path point
$(z^*, \gamma^*)$ for $\eta > 0$, with $z = z(\gamma, \eta)$, $d = d(\gamma, \eta)$, and
$\delta = \gamma - \gamma^*$,
$$\eta \sum_{i \in \iota_m} \bigl(d_i^2 + (e^{\delta_i} - e^{-\delta_i}) d_i + \psi(\delta_i)\bigr)
= -(z - z^*)^\top H (z - z^*).$$ -/
theorem centralPath_newtonDir_identity [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    {c : ιp → ℝ} {b : ιm → ℝ} {η : ℝ} (hη : 0 < η)
    {zStar : ιp → ℝ} {γStar : ιm → ℝ}
    (hCP : IsLogDomainCentralPath H c A b η zStar γStar)
    (γ : ιm → ℝ) :
    let z := logDomainNewtonPrimal H c A b η γ
    let d := logDomainNewtonDir H c A b η γ
    η * ∑ i : ιm, (d i ^ 2 +
        (Real.exp (γ i - γStar i) - Real.exp (-(γ i - γStar i))) * d i +
        coshPotential (γ i - γStar i)) =
      -((z - zStar) ⬝ᵥ (H *ᵥ (z - zStar))) := by
  intro z d
  obtain ⟨hStep1, hStep2⟩ :=
    (isLogDomainNewtonStep_iff_eq hH hHA hη (c := c) (b := b) (γ := γ)).mpr ⟨rfl, rfl⟩
  let u : ιm → ℝ := (Real.sqrt η • fun i ↦ Real.exp (γ i) + Real.exp (γ i) * d i) -
    (Real.sqrt η • fun i ↦ Real.exp (γStar i))
  let v : ιm → ℝ := (Real.sqrt η • fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * d i) -
    (Real.sqrt η • fun i ↦ Real.exp (-γStar i))
  have huEq : Aᵀ *ᵥ u = H *ᵥ (z - zStar) := by
    change Aᵀ *ᵥ ((Real.sqrt η • fun i ↦ Real.exp (γ i) + Real.exp (γ i) * d i) -
      (Real.sqrt η • fun i ↦ Real.exp (γStar i))) = H *ᵥ (z - zStar)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hStep1, hCP.1, Matrix.mulVec_sub]
    ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hvEq : v = A *ᵥ (z - zStar) := by
    change (Real.sqrt η • fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * d i) -
      (Real.sqrt η • fun i ↦ Real.exp (-γStar i)) = A *ᵥ (z - zStar)
    rw [hStep2, hCP.2, Matrix.mulVec_sub]
    ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have huvQuad : u ⬝ᵥ v = (z - zStar) ⬝ᵥ (H *ᵥ (z - zStar)) :=
    dotProduct_eq_quad_of_mulVec huEq hvEq
  have hTerm : ∀ i : ιm, u i * v i = -(η * (d i ^ 2 +
      (Real.exp (γ i - γStar i) - Real.exp (-(γ i - γStar i))) * d i +
      coshPotential (γ i - γStar i))) := fun i ↦ by
    simp only [u, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coshPotential_def]
    rw [show (Real.sqrt η * (Real.exp (γ i) + Real.exp (γ i) * d i) -
        Real.sqrt η * Real.exp (γStar i)) *
        (Real.sqrt η * (Real.exp (-γ i) - Real.exp (-γ i) * d i) -
          Real.sqrt η * Real.exp (-γStar i)) =
        (Real.sqrt η * Real.sqrt η) *
          ((Real.exp (γ i) * Real.exp (-γ i)) * (1 - d i ^ 2) +
            (Real.exp (γStar i) * Real.exp (-γStar i)) -
            (Real.exp (γ i) * Real.exp (-γStar i)) * (1 + d i) -
            (Real.exp (γStar i) * Real.exp (-γ i)) * (1 - d i)) by ring,
      Real.mul_self_sqrt hη.le,
      exp_sub_mul_exp_neg_sub (γ i) (γ i), sub_self, Real.exp_zero,
      exp_sub_mul_exp_neg_sub (γStar i) (γStar i), sub_self, Real.exp_zero,
      exp_sub_mul_exp_neg_sub (γ i) (γStar i), exp_sub_mul_exp_neg_sub (γStar i) (γ i), neg_sub]
    ring
  have hSumEq : u ⬝ᵥ v = -(η * ∑ i : ιm, (d i ^ 2 +
      (Real.exp (γ i - γStar i) - Real.exp (-(γ i - γStar i))) * d i +
      coshPotential (γ i - γStar i))) := by
    simp only [dotProduct, hTerm, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hSumEq] at huvQuad
  linarith

/-- Nonpositivity of the quadratic Newton-direction residual sum
$\sum_{i \in \iota_m} \bigl(d_i^2 + (e^{\delta_i} - e^{-\delta_i}) d_i + \psi(\delta_i)\bigr) \le
0$. -/
theorem centralPath_newtonDir_sum_le_zero [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    {c : ιp → ℝ} {b : ιm → ℝ} {η : ℝ} (hη : 0 < η)
    {zStar : ιp → ℝ} {γStar : ιm → ℝ}
    (hCP : IsLogDomainCentralPath H c A b η zStar γStar)
    (γ : ιm → ℝ) :
    let d := logDomainNewtonDir H c A b η γ
    ∑ i : ιm, (d i ^ 2 +
        (Real.exp (γ i - γStar i) - Real.exp (-(γ i - γStar i))) * d i +
        coshPotential (γ i - γStar i)) ≤ 0 := by
  intro d
  set z := logDomainNewtonPrimal H c A b η γ
  have hId := centralPath_newtonDir_identity hH hHA hη hCP γ
  dsimp only at hId
  have hQuad : 0 ≤ (z - zStar) ⬝ᵥ (H *ᵥ (z - zStar)) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (z - zStar)
  exact nonpos_of_mul_nonpos_right (by linarith) hη

/-- **Newton direction norm bound in terms of central-path potential**:
$\lVert d(\gamma, \eta) \rVert_\infty \le \sqrt{\frac{\Psi}{2}\bigl(\frac{\Psi}{2} + 2\bigr)} +
\frac{\Psi}{2}$ where $\Psi = \Psi(\gamma, \gamma^*(\eta))$. -/
theorem norm_newtonDir_le_of_potential [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    {c : ιp → ℝ} {b : ιm → ℝ} {η : ℝ} (hη : 0 < η)
    {zStar : ιp → ℝ} {γStar : ιm → ℝ}
    (hCP : IsLogDomainCentralPath H c A b η zStar γStar)
    (γ : ιm → ℝ) :
    let Ψ := centralPathPotential γ γStar
    ‖logDomainNewtonDir H c A b η γ‖ ≤ Real.sqrt ((Ψ / 2) * (Ψ / 2 + 2)) + Ψ / 2 := by
  intro Ψ
  set d := logDomainNewtonDir H c A b η γ
  set s : ιm → ℝ := fun i ↦ Real.exp (γ i - γStar i) - Real.exp (-(γ i - γStar i))
  have hSumLe : ∑ i : ιm, d i ^ 2 + ∑ i : ιm, s i * d i + Ψ ≤ 0 := by
    have h := centralPath_newtonDir_sum_le_zero hH hHA hη hCP γ
    simp only [Finset.sum_add_distrib] at h
    rw [← centralPathPotential_def] at h
    exact h
  have hPsiNonneg : 0 ≤ Ψ := centralPathPotential_nonneg γ γStar
  set R : ℝ := Real.sqrt (Ψ ^ 2 + 4 * Ψ)
  have hRNonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hRSq : R ^ 2 = Ψ ^ 2 + 4 * Ψ := Real.sq_sqrt (by positivity)
  have hSumSSq : ∑ i : ιm, s i ^ 2 ≤ R ^ 2 := by
    have hTerm : ∀ i : ιm, s i ^ 2 =
        coshPotential (γ i - γStar i) ^ 2 + 4 * coshPotential (γ i - γStar i) := fun i ↦ by
      rw [sinh_sq_eq_coshPotential]; ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, ← centralPathPotential_def]
    have hSqSum := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i ↦ coshPotential (γ i - γStar i)) (fun i _ ↦ coshPotential_nonneg _)
    rw [← centralPathPotential_def] at hSqSum
    linarith
  set u : ℝ := Real.sqrt (∑ i : ιm, d i ^ 2)
  have huNonneg : 0 ≤ u := Real.sqrt_nonneg _
  have huSq : u ^ 2 = ∑ i : ιm, d i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hCS : |∑ i : ιm, s i * d i| ≤ R * u := by
    have hProd : (∑ i : ιm, s i ^ 2) * (∑ i : ιm, d i ^ 2) ≤ (R * u) ^ 2 := by
      rw [mul_pow, huSq]
      exact mul_le_mul_of_nonneg_right hSumSSq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact abs_le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s d).trans hProd)
      (mul_nonneg hRNonneg huNonneg)
  have hQuadU : (u - R / 2) ^ 2 ≤ (Ψ / 2) ^ 2 := by
    have hNegLe : -∑ i : ιm, s i * d i ≤ R * u := (neg_le_abs _).trans hCS
    rw [show (u - R / 2) ^ 2 = u ^ 2 - R * u + R ^ 2 / 4 by ring, huSq, hRSq]; linarith
  have huLe : u ≤ R / 2 + Ψ / 2 :=
    by linarith [(abs_le.mp (abs_le_of_sq_le_sq hQuadU (by linarith))).2]
  have hSqrtEq : R / 2 = Real.sqrt ((Ψ / 2) * (Ψ / 2 + 2)) := by
    have hEq : R / 2 = Real.sqrt ((1 / 2) ^ 2 * (Ψ ^ 2 + 4 * Ψ)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]; ring
    rw [hEq]; congr 1; ring
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  have hDiLeU : |d i| ≤ u :=
    abs_le_of_sq_le_sq ((sq_abs (d i)).symm ▸
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (d j)) (Finset.mem_univ i)).trans_eq huSq.symm)
      huNonneg
  linarith

/-- If $\Psi(\gamma, \gamma^*(\eta)) \le 1 / 6$, then
$\lVert d(\gamma, \eta) \rVert_\infty \le 1 / 2$. -/
theorem norm_newtonDir_le_half_of_potential [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    {c : ιp → ℝ} {b : ιm → ℝ} {η : ℝ} (hη : 0 < η)
    {zStar : ιp → ℝ} {γStar : ιm → ℝ}
    (hCP : IsLogDomainCentralPath H c A b η zStar γStar)
    {γ : ιm → ℝ} (hΨ : centralPathPotential γ γStar ≤ 1 / 6) :
    ‖logDomainNewtonDir H c A b η γ‖ ≤ 1 / 2 := by
  set Ψ := centralPathPotential γ γStar
  have hPsiNonneg : 0 ≤ Ψ := centralPathPotential_nonneg γ γStar
  have hBound := norm_newtonDir_le_of_potential hH hHA hη hCP γ
  have hProd : (Ψ / 2) * (Ψ / 2 + 2) ≤ (5 / 12 : ℝ) ^ 2 := by nlinarith
  have hSqrt : Real.sqrt ((Ψ / 2) * (Ψ / 2 + 2)) ≤ 5 / 12 :=
    (Real.sqrt_le_sqrt hProd).trans_eq (Real.sqrt_sq (by norm_num))
  linarith

end NewtonDirectionBound

end Optimization.InteriorPoint
