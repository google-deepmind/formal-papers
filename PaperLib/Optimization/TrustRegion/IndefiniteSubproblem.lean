module

public import PaperLib.Optimization.TrustRegion.CauchyReduction

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Self-Adjoint Indefinite Trust-Region Subproblems, Hölder Taylor Bounds, and Coercive Inverses

Karush–Kuhn–Tucker (Gay–Sorensen) optimality theory for possibly indefinite self-adjoint quadratic
trust-region subproblems on real inner product spaces, fractional Cauchy-point model decrease,
sharp first- and second-order Taylor remainder bounds under Hölder-continuous Hessians on real
Hilbert spaces, and Lax–Milgram coercive operator invertibility via
`ContinuousLinearMap.inverse`.

## Main declarations

- **Gay–Sorensen trust-region KKT characterization**:
  `Optimization.IsSymmBallKKT`, `Optimization.isSymmBallKKT_def`,
  `Optimization.isSymmBallKKT_iff`, `Optimization.IsSymmBallKKT.norm_le`,
  `Optimization.IsSymmBallKKT.radius_nonneg`, `Optimization.IsSymmBallKKT.lam_nonneg`,
  `Optimization.IsSymmBallKKT.stationarity`, `Optimization.IsSymmBallKKT.compl`,
  `Optimization.IsSymmBallKKT.shifted_posSemidef`,
  `Optimization.IsSymmBallKKT.norm_eq_of_pos`, `Optimization.IsSymmBallKKT.lam_eq_zero_of_lt`,
  `Optimization.IsSymmBallKKT.lam_mul_norm_sq_eq`,
  `Optimization.IsSymmBallKKT.grad_add_apply_eq`,
  `Optimization.IsSymmBallKKT.norm_grad_add_apply_eq`,
  `Optimization.quadraticModel_sub_eq_of_isSymmBallKKT`,
  `Optimization.quadraticModel_le_of_isSymmBallKKT`,
  `Optimization.quadraticModel_self_sub_eq_of_isSymmBallKKT`,
  `Optimization.half_lam_mul_norm_sq_le_sub_quadraticModel_of_isSymmBallKKT`,
  `Optimization.isMinOn_closedBall_quadraticModel_iff_exists_isSymmBallKKT`,
  `Optimization.isMinOn_norm_le_quadraticModel_iff_exists_isSymmBallKKT`,
  `Optimization.isMinOn_univ_quadraticModel_of_isMinOn_closedBall_of_lt`,
  `Optimization.exists_isMinOn_closedBall_quadraticModel`,
  `Optimization.exists_isSymmBallKKT`.
- **Fractional Cauchy decrease**:
  `Optimization.sub_quadraticModel_ge_of_isCauchyDecrease`,
  `Optimization.sub_quadraticModel_cauchyPoint_ge`.
- **Sharp Hölder-Hessian Taylor remainder bounds**:
  `Optimization.norm_grad_sub_gradHessian_le_of_holderOn`,
  `Optimization.abs_sub_quadraticModel_gradHessian_le_of_holderOn`,
  `Optimization.norm_grad_sub_gradHessian_le_of_holder`,
  `Optimization.abs_sub_quadraticModel_gradHessian_le_of_holder`,
  `Optimization.abs_sub_quadraticModel_zero_gradHessian_le_of_holder`.
- **Coercive operator invertibility (`ContinuousLinearMap.inverse`)**:
  `Optimization.norm_mul_le_norm_apply_of_coercive`,
  `Optimization.isUnit_of_coercive`,
  `Optimization.isInvertible_of_coercive`,
  `Optimization.exists_continuousLinearEquiv_of_coercive`,
  `Optimization.comp_inverse_of_coercive`,
  `Optimization.apply_inverse_of_coercive`,
  `Optimization.inverse_comp_of_coercive`,
  `Optimization.inverse_apply_of_coercive`,
  `Optimization.norm_inverse_apply_le_of_coercive`,
  `Optimization.norm_inverse_le_of_coercive`.

## References

* Clemens Sirotenko, *On the Universality of Simple Trust-Region Algorithms*, arXiv:2607.19647
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped ContDiff Gradient InnerProductSpace NNReal

namespace Optimization

/-! ### Section 1: Gay–Sorensen Trust-Region Subproblem KKT Characterization -/

section GaySorensenKKT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gay–Sorensen Karush–Kuhn–Tucker (KKT) optimality conditions for a step `s : E` and scalar
Lagrange multiplier `lam : ℝ` of the trust-region subproblem minimizing
`w ↦ quadraticModel f₀ g B 0 w` over `{w : E | ‖w‖ ≤ Δ}`: primal feasibility `‖s‖ ≤ Δ`, dual
nonnegativity `0 ≤ lam`, shifted stationarity `(B + lam • id) s = -g`, complementarity
`lam * (Δ - ‖s‖) = 0`, and positive semidefiniteness of `B + lam • id`. -/
@[expose]
def IsSymmBallKKT (B : E →L[ℝ] E) (g : E) (Δ : ℝ) (s : E) (lam : ℝ) : Prop :=
  ‖s‖ ≤ Δ ∧ 0 ≤ lam ∧ (B + lam • ContinuousLinearMap.id ℝ E) s = -g ∧
    lam * (Δ - ‖s‖) = 0 ∧
    ∀ d : E, 0 ≤ ⟪d, (B + lam • ContinuousLinearMap.id ℝ E) d⟫_ℝ

lemma isSymmBallKKT_def (B : E →L[ℝ] E) (g : E) (Δ : ℝ) (s : E) (lam : ℝ) :
    IsSymmBallKKT B g Δ s lam =
      (‖s‖ ≤ Δ ∧ 0 ≤ lam ∧ (B + lam • ContinuousLinearMap.id ℝ E) s = -g ∧
        lam * (Δ - ‖s‖) = 0 ∧
        ∀ d : E, 0 ≤ ⟪d, (B + lam • ContinuousLinearMap.id ℝ E) d⟫_ℝ) := rfl

@[grind =]
lemma isSymmBallKKT_iff (B : E →L[ℝ] E) (g : E) (Δ : ℝ) (s : E) (lam : ℝ) :
    IsSymmBallKKT B g Δ s lam ↔
      ‖s‖ ≤ Δ ∧ 0 ≤ lam ∧ (B + lam • ContinuousLinearMap.id ℝ E) s = -g ∧
        lam * (Δ - ‖s‖) = 0 ∧
        ∀ d : E, 0 ≤ ⟪d, (B + lam • ContinuousLinearMap.id ℝ E) d⟫_ℝ := Iff.rfl

lemma IsSymmBallKKT.norm_le {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {s : E} {lam : ℝ}
    (h : IsSymmBallKKT B g Δ s lam) : ‖s‖ ≤ Δ := h.1

lemma IsSymmBallKKT.radius_nonneg {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {s : E} {lam : ℝ}
    (h : IsSymmBallKKT B g Δ s lam) : 0 ≤ Δ := (norm_nonneg s).trans h.1

lemma IsSymmBallKKT.lam_nonneg {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {s : E} {lam : ℝ}
    (h : IsSymmBallKKT B g Δ s lam) : 0 ≤ lam := h.2.1

lemma IsSymmBallKKT.stationarity {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {s : E} {lam : ℝ}
    (h : IsSymmBallKKT B g Δ s lam) :
    (B + lam • ContinuousLinearMap.id ℝ E) s = -g := h.2.2.1

lemma IsSymmBallKKT.compl {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {s : E} {lam : ℝ}
    (h : IsSymmBallKKT B g Δ s lam) : lam * (Δ - ‖s‖) = 0 := h.2.2.2.1

lemma IsSymmBallKKT.shifted_posSemidef {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {s : E} {lam : ℝ}
    (h : IsSymmBallKKT B g Δ s lam) (d : E) :
    0 ≤ ⟪d, (B + lam • ContinuousLinearMap.id ℝ E) d⟫_ℝ := h.2.2.2.2 d

/-- If `0 < lam`, complementarity forces `s` onto the trust-region sphere `‖s‖ = Δ`. -/
theorem IsSymmBallKKT.norm_eq_of_pos {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {s : E} {lam : ℝ}
    (h : IsSymmBallKKT B g Δ s lam) (hlam : 0 < lam) : ‖s‖ = Δ := by
  rcases mul_eq_zero.mp h.compl with h0 | hsub
  · exact absurd h0 hlam.ne'
  · linarith

/-- If `‖s‖ < Δ`, complementarity forces the multiplier `lam` to vanish. -/
theorem IsSymmBallKKT.lam_eq_zero_of_lt {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {s : E} {lam : ℝ}
    (h : IsSymmBallKKT B g Δ s lam) (hs : ‖s‖ < Δ) : lam = 0 := by
  rcases mul_eq_zero.mp h.compl with h0 | hsub
  · exact h0
  · linarith

/-- Squared-norm complementarity identity `lam * ‖s‖ ^ 2 = lam * Δ ^ 2`. -/
theorem IsSymmBallKKT.lam_mul_norm_sq_eq {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {s : E} {lam : ℝ}
    (h : IsSymmBallKKT B g Δ s lam) : lam * ‖s‖ ^ 2 = lam * Δ ^ 2 := by
  have hc : (lam * (Δ - ‖s‖)) * (Δ + ‖s‖) = 0 := by rw [h.compl, zero_mul]
  linarith

/-- Model gradient identity `g + B s = -(lam • s)` from KKT stationarity. -/
theorem IsSymmBallKKT.grad_add_apply_eq {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {s : E} {lam : ℝ}
    (h : IsSymmBallKKT B g Δ s lam) : g + B s = -(lam • s) := by
  have hst := h.stationarity
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply] at hst
  calc g + B s = g + (B s + lam • s) - lam • s := by abel
    _ = g + (-g) - lam • s := by rw [hst]
    _ = -(lam • s) := by abel

/-- Model gradient norm identity `‖g + B s‖ = lam * ‖s‖` from KKT stationarity and `0 ≤ lam`. -/
theorem IsSymmBallKKT.norm_grad_add_apply_eq {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {s : E} {lam : ℝ}
    (h : IsSymmBallKKT B g Δ s lam) : ‖g + B s‖ = lam * ‖s‖ := by
  rw [h.grad_add_apply_eq, norm_neg, norm_smul, Real.norm_of_nonneg h.lam_nonneg]

/-- Exact quadratic excess identity around a KKT pair `(s, lam)` for symmetric `B`:
`q(w) - q(s) = (1 / 2) * ⟪w - s, (B + lam • id) (w - s)⟫_ℝ + (lam / 2) * (Δ ^ 2 - ‖w‖ ^ 2)`. -/
theorem quadraticModel_sub_eq_of_isSymmBallKKT (f₀ : ℝ) {B : E →L[ℝ] E} {g : E} {Δ : ℝ}
    {s : E} {lam : ℝ} (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hKKT : IsSymmBallKKT B g Δ s lam) (w : E) :
    quadraticModel f₀ g B 0 w - quadraticModel f₀ g B 0 s =
      (1 / 2 : ℝ) * ⟪w - s, (B + lam • ContinuousLinearMap.id ℝ E) (w - s)⟫_ℝ +
        (lam / 2) * (Δ ^ 2 - ‖w‖ ^ 2) := by
  have hdiff := quadraticModel_diff_eq f₀ g hB 0 w s
  rw [sub_zero] at hdiff
  have hnorm_w : ‖w‖ ^ 2 = ‖s‖ ^ 2 + 2 * ⟪s, w - s⟫_ℝ + ‖w - s‖ ^ 2 := by
    have hw : w = s + (w - s) := by abel
    conv_lhs => rw [hw]
    exact norm_add_sq_real s (w - s)
  have hlam_norm : lam * ‖w‖ ^ 2 =
      lam * ‖s‖ ^ 2 + 2 * (lam * ⟪s, w - s⟫_ℝ) + lam * ‖w - s‖ ^ 2 := by
    linear_combination lam * hnorm_w
  have hlin : ⟪g + B s, w - s⟫_ℝ = -(lam * ⟪s, w - s⟫_ℝ) := by
    rw [hKKT.grad_add_apply_eq, inner_neg_left, inner_smul_left]
    simp only [conj_trivial]
  have hsh : ⟪w - s, (B + lam • ContinuousLinearMap.id ℝ E) (w - s)⟫_ℝ =
      ⟪w - s, B (w - s)⟫_ℝ + lam * ‖w - s‖ ^ 2 := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
  have hcompl_sq := hKKT.lam_mul_norm_sq_eq
  rw [hdiff, hlin, hsh]
  linarith

/-- Global sufficiency of Gay–Sorensen KKT conditions on the trust-region ball: for symmetric `B`,
any `s` admitting `lam` with `IsSymmBallKKT B g Δ s lam` satisfies
`quadraticModel f₀ g B 0 s ≤ quadraticModel f₀ g B 0 w` for all `‖w‖ ≤ Δ`. -/
theorem quadraticModel_le_of_isSymmBallKKT (f₀ : ℝ) {B : E →L[ℝ] E} {g : E} {Δ : ℝ}
    {s : E} {lam : ℝ} (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hKKT : IsSymmBallKKT B g Δ s lam) {w : E} (hw : ‖w‖ ≤ Δ) :
    quadraticModel f₀ g B 0 s ≤ quadraticModel f₀ g B 0 w := by
  have hex := quadraticModel_sub_eq_of_isSymmBallKKT f₀ hB hKKT w
  have hpsd := hKKT.shifted_posSemidef (w - s)
  have hsq : ‖w‖ ^ 2 ≤ Δ ^ 2 := by
    nlinarith [norm_nonneg w, hKKT.radius_nonneg]
  have hpen : 0 ≤ (lam / 2) * (Δ ^ 2 - ‖w‖ ^ 2) :=
    mul_nonneg (div_nonneg hKKT.lam_nonneg zero_le_two) (sub_nonneg.mpr hsq)
  linarith

/-- Exact predicted-decrease identity at a KKT pair `(s, lam)` (symmetry of `B` is not required):
`f₀ - quadraticModel f₀ g B 0 s = (1 / 2) * ⟪s, (B + lam • id) s⟫_ℝ + (1 / 2) * lam * ‖s‖ ^ 2`. -/
theorem quadraticModel_self_sub_eq_of_isSymmBallKKT (f₀ : ℝ) {B : E →L[ℝ] E} {g : E} {Δ : ℝ}
    {s : E} {lam : ℝ} (hKKT : IsSymmBallKKT B g Δ s lam) :
    f₀ - quadraticModel f₀ g B 0 s =
      (1 / 2 : ℝ) * ⟪s, (B + lam • ContinuousLinearMap.id ℝ E) s⟫_ℝ +
        (1 / 2 : ℝ) * lam * ‖s‖ ^ 2 := by
  have hg : g = -(B s + lam • s) := by
    calc g = (g + B s) - B s := by abel
      _ = -(lam • s) - B s := by rw [hKKT.grad_add_apply_eq]
      _ = -(B s + lam • s) := by abel
  rw [quadraticModel_def, sub_zero, hg]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_neg_left,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm (B s) s]
  ring

/-- Lower bound on predicted decrease from KKT conditions:
`(1 / 2) * lam * ‖s‖ ^ 2 ≤ f₀ - quadraticModel f₀ g B 0 s`. -/
theorem half_lam_mul_norm_sq_le_sub_quadraticModel_of_isSymmBallKKT (f₀ : ℝ)
    {B : E →L[ℝ] E} {g : E} {Δ : ℝ} {s : E} {lam : ℝ}
    (hKKT : IsSymmBallKKT B g Δ s lam) :
    (1 / 2 : ℝ) * lam * ‖s‖ ^ 2 ≤ f₀ - quadraticModel f₀ g B 0 s := by
  rw [quadraticModel_self_sub_eq_of_isSymmBallKKT f₀ hKKT]
  linarith [hKKT.shifted_posSemidef s]

private lemma nonneg_of_forall_pos_quadratic_nonneg {a b q : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → 0 ≤ a + b * ε + q * ε ^ 2) : 0 ≤ a := by
  by_contra ha_neg
  push Not at ha_neg
  let M : ℝ := |b| + |q| + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := min 1 ((-a) / (2 * M))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (neg_pos.mpr ha_neg) (by positivity))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_bound : ε * (2 * M) ≤ -a := by
    have hle : ε ≤ (-a) / (2 * M) := min_le_right _ _
    exact (le_div_iff₀ (by positivity)).mp hle
  have hb_le : b * ε ≤ |b| * ε := mul_le_mul_of_nonneg_right (le_abs_self b) hε_pos.le
  have hq_le : q * ε ^ 2 ≤ |q| * ε := by
    calc q * ε ^ 2 ≤ |q| * ε ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self q) (sq_nonneg ε)
      _ ≤ |q| * ε := mul_le_mul_of_nonneg_left (by nlinarith [hε_pos, hε_le_one]) (abs_nonneg q)
  have hval := h ε hε_pos
  have hsum : |b| * ε + |q| * ε < M * ε := by simp only [M]; linarith
  linarith

private lemma isSymmBallKKT_zero_of_isMinOn_of_lt {f₀ : ℝ} {B : E →L[ℝ] E}
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) {g : E} {Δ : ℝ} {s : E}
    (hmin : IsMinOn (quadraticModel f₀ g B 0) (Metric.closedBall (0 : E) Δ) s)
    (hlt : ‖s‖ < Δ) :
    IsSymmBallKKT B g Δ s 0 := by
  have hstep : ∀ v : E, ‖s + v‖ ≤ Δ →
      0 ≤ ⟪g + B s, v⟫_ℝ + (1 / 2 : ℝ) * ⟪v, B v⟫_ℝ := by
    intro v hv
    have hw_mem : s + v ∈ Metric.closedBall (0 : E) Δ := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hle : quadraticModel f₀ g B 0 s ≤ quadraticModel f₀ g B 0 (s + v) := hmin hw_mem
    have hdiff := quadraticModel_diff_eq f₀ g hB 0 (s + v) s
    rw [sub_zero, add_sub_cancel_left] at hdiff
    linarith
  have horth_and_psd : ∀ d : E, ⟪g + B s, d⟫_ℝ = 0 ∧ 0 ≤ ⟪d, B d⟫_ℝ := by
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
      let δ : ℝ := (Δ - ‖s‖) / ‖d‖
      have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) hd_pos
      have hfeas : ∀ t : ℝ, |t| ≤ δ →
          0 ≤ t * ⟪g + B s, d⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 * ⟪d, B d⟫_ℝ := by
        intro t ht
        have hnorm : ‖s + t • d‖ ≤ Δ := by
          calc ‖s + t • d‖ ≤ ‖s‖ + ‖t • d‖ := norm_add_le _ _
            _ = ‖s‖ + |t| * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖s‖ + δ * ‖d‖ := by gcongr
            _ = Δ := by simp [δ, div_mul_cancel₀ _ hd_pos.ne']
        have h := hstep (t • d) hnorm
        rw [map_smul, inner_smul_right, inner_smul_left, inner_smul_right] at h
        simp only [conj_trivial] at h
        linarith
      have ha_nonneg : 0 ≤ ⟪g + B s, d⟫_ℝ := by
        refine nonneg_of_forall_pos_quadratic_nonneg
          (b := (1 / 2 : ℝ) * |⟪d, B d⟫_ℝ|) (q := 0) fun ε hε ↦ ?_
        let t : ℝ := min δ ε
        have ht_pos : 0 < t := lt_min hδ_pos hε
        have ht_le_ε : t ≤ ε := min_le_right _ _
        have h1 := hfeas t (by rw [abs_of_pos ht_pos]; exact min_le_left _ _)
        have h2 : 0 ≤ ⟪g + B s, d⟫_ℝ + (1 / 2 : ℝ) * t * ⟪d, B d⟫_ℝ :=
          nonneg_of_mul_nonneg_right (by linarith) ht_pos
        have habs : ⟪d, B d⟫_ℝ ≤ |⟪d, B d⟫_ℝ| := le_abs_self _
        nlinarith [abs_nonneg ⟪d, B d⟫_ℝ]
      have ha_nonpos : ⟪g + B s, d⟫_ℝ ≤ 0 := by
        have hneg_nn : 0 ≤ -⟪g + B s, d⟫_ℝ := by
          refine nonneg_of_forall_pos_quadratic_nonneg
            (b := (1 / 2 : ℝ) * |⟪d, B d⟫_ℝ|) (q := 0) fun ε hε ↦ ?_
          let t : ℝ := min δ ε
          have ht_pos : 0 < t := lt_min hδ_pos hε
          have ht_le_ε : t ≤ ε := min_le_right _ _
          have h1 := hfeas (-t) (by rw [abs_neg, abs_of_pos ht_pos]; exact min_le_left _ _)
          have h2 : 0 ≤ -⟪g + B s, d⟫_ℝ + (1 / 2 : ℝ) * t * ⟪d, B d⟫_ℝ :=
            nonneg_of_mul_nonneg_right (by nlinarith) ht_pos
          have habs : ⟪d, B d⟫_ℝ ≤ |⟪d, B d⟫_ℝ| := le_abs_self _
          nlinarith [abs_nonneg ⟪d, B d⟫_ℝ]
        linarith
      have ha_eq : ⟪g + B s, d⟫_ℝ = 0 := le_antisymm ha_nonpos ha_nonneg
      refine ⟨ha_eq, ?_⟩
      have hpsd_δ := hfeas δ (by rw [abs_of_pos hδ_pos])
      rw [ha_eq, mul_zero, zero_add] at hpsd_δ
      have hpos_sq : 0 < (1 / 2 : ℝ) * δ ^ 2 := by positivity
      exact nonneg_of_mul_nonneg_right hpsd_δ hpos_sq
  have hgrad_zero : g + B s = 0 := by
    have hself := (horth_and_psd (g + B s)).1
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
  refine ⟨hlt.le, le_rfl, ?_, zero_mul _, fun d ↦ ?_⟩
  · simp only [zero_smul, add_zero]
    exact eq_neg_of_add_eq_zero_right hgrad_zero
  · simpa only [zero_smul, add_zero] using (horth_and_psd d).2

private lemma sphere_reflection_shifted_ineq {f₀ : ℝ} {B : E →L[ℝ] E}
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) {g : E} {Δ : ℝ} (hΔ : 0 < Δ) {s : E}
    (hmin : IsMinOn (quadraticModel f₀ g B 0) (Metric.closedBall (0 : E) Δ) s)
    (hs_eq : ‖s‖ = Δ) (lam : ℝ) {d : E} (hd : d ≠ 0) :
    let B_lam := B + lam • ContinuousLinearMap.id ℝ E
    let r := g + B_lam s
    let c := 2 * ⟪d, s⟫_ℝ / ‖d‖ ^ 2
    0 ≤ -c * ⟪r, d⟫_ℝ + (1 / 2 : ℝ) * c ^ 2 * ⟪d, B_lam d⟫_ℝ := by
  intro B_lam r c
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hd_sq_ne : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 hd_pos.ne'
  let w : E := s - c • d
  have hcd : c * ‖d‖ ^ 2 = 2 * ⟪d, s⟫_ℝ := div_mul_cancel₀ _ hd_sq_ne
  have hw_sq : ‖w‖ ^ 2 = Δ ^ 2 := by
    have h1 : ‖s - c • d‖ ^ 2 = ‖s‖ ^ 2 - 2 * ⟪s, c • d⟫_ℝ + ‖c • d‖ ^ 2 :=
      norm_sub_sq_real s (c • d)
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs_eq,
      real_inner_comm d s] at h1
    calc ‖w‖ ^ 2 = Δ ^ 2 - 2 * c * ⟪d, s⟫_ℝ + c * (c * ‖d‖ ^ 2) := by linear_combination h1
      _ = Δ ^ 2 := by rw [hcd]; ring
  have hw_eq : ‖w‖ = Δ := by nlinarith [norm_nonneg w, hΔ]
  have hw_mem : w ∈ Metric.closedBall (0 : E) Δ := by
    rw [Metric.mem_closedBall, dist_zero_right, hw_eq]
  have hle : 0 ≤ quadraticModel f₀ g B 0 w - quadraticModel f₀ g B 0 s :=
    sub_nonneg.mpr (hmin hw_mem)
  have hnorm_w : ‖w‖ ^ 2 = ‖s‖ ^ 2 + 2 * ⟪s, w - s⟫_ℝ + ‖w - s‖ ^ 2 := by
    have hw_decomp : w = s + (w - s) := by abel
    conv_lhs => rw [hw_decomp]
    exact norm_add_sq_real s (w - s)
  have hinner_ws : ⟪s, w - s⟫_ℝ = -(1 / 2 : ℝ) * ‖w - s‖ ^ 2 := by
    rw [hw_eq, hs_eq] at hnorm_w
    linarith
  have hdiff := quadraticModel_diff_eq f₀ g hB 0 w s
  rw [sub_zero] at hdiff
  have hgBs : g + B s = r - lam • s := by
    simp only [r, B_lam, add_apply, smul_apply, ContinuousLinearMap.id_apply]
    abel
  have hBlam_ws : ⟪w - s, B_lam (w - s)⟫_ℝ = ⟪w - s, B (w - s)⟫_ℝ + lam * ‖w - s‖ ^ 2 := by
    simp only [B_lam, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
  have hsphere_diff : quadraticModel f₀ g B 0 w - quadraticModel f₀ g B 0 s =
      ⟪r, w - s⟫_ℝ + (1 / 2 : ℝ) * ⟪w - s, B_lam (w - s)⟫_ℝ := by
    rw [hdiff, hgBs, inner_sub_left, inner_smul_left, hinner_ws, hBlam_ws]
    simp only [conj_trivial]
    ring
  have hws : w - s = (-c) • d := by simp only [w]; module
  rw [hsphere_diff, hws, map_smul, inner_smul_right, inner_smul_left, inner_smul_right] at hle
  simp only [conj_trivial] at hle
  linarith

private lemma exists_isSymmBallKKT_of_isMinOn_sphere {f₀ : ℝ} {B : E →L[ℝ] E}
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) {g : E} {Δ : ℝ} (hΔ : 0 < Δ) {s : E}
    (hmin : IsMinOn (quadraticModel f₀ g B 0) (Metric.closedBall (0 : E) Δ) s)
    (hs_eq : ‖s‖ = Δ) :
    ∃ lam : ℝ, IsSymmBallKKT B g Δ s lam := by
  have hs_rad : ⟪g + B s, s⟫_ℝ ≤ 0 := by
    have hin : ∀ t : ℝ, 0 < t → t ≤ 1 →
        0 ≤ -t * ⟪g + B s, s⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 * ⟪s, B s⟫_ℝ := by
      intro t ht0 ht1
      let w : E := (1 - t) • s
      have hw_mem : w ∈ Metric.closedBall (0 : E) Δ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr ht1), hs_eq]
        nlinarith
      have hle : quadraticModel f₀ g B 0 s ≤ quadraticModel f₀ g B 0 w := hmin hw_mem
      have hws : w - s = (-t) • s := by simp only [w]; module
      have hdiff := quadraticModel_diff_eq f₀ g hB 0 w s
      rw [sub_zero, hws, map_smul, inner_smul_right, inner_smul_left, inner_smul_right] at hdiff
      simp only [conj_trivial] at hdiff
      linarith
    have hquad : ∀ ε : ℝ, 0 < ε →
        0 ≤ -⟪g + B s, s⟫_ℝ + ((1 / 2 : ℝ) * |⟪s, B s⟫_ℝ|) * ε + 0 * ε ^ 2 := by
      intro ε hε
      rcases le_or_gt ε 1 with hε1 | hε1
      · have h1 := hin ε hε hε1
        have h2 : 0 ≤ -⟪g + B s, s⟫_ℝ + (1 / 2 : ℝ) * ε * ⟪s, B s⟫_ℝ :=
          nonneg_of_mul_nonneg_right (by linarith) hε
        nlinarith [le_abs_self ⟪s, B s⟫_ℝ]
      · nlinarith [hin 1 zero_lt_one le_rfl, le_abs_self ⟪s, B s⟫_ℝ, abs_nonneg ⟪s, B s⟫_ℝ]
    linarith [nonneg_of_forall_pos_quadratic_nonneg hquad]
  let lam : ℝ := -⟪g + B s, s⟫_ℝ / Δ ^ 2
  have hlam_nonneg : 0 ≤ lam := div_nonneg (neg_nonneg.mpr hs_rad) (sq_nonneg Δ)
  let B_lam : E →L[ℝ] E := B + lam • ContinuousLinearMap.id ℝ E
  let r : E := g + B_lam s
  have hrs_orth : ⟪r, s⟫_ℝ = 0 := by
    have hr_eq : r = (g + B s) + lam • s := by
      simp only [r, B_lam, add_apply, smul_apply, ContinuousLinearMap.id_apply]
      abel
    rw [hr_eq, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hs_eq]
    simp only [conj_trivial, lam]
    field_simp [hΔ.ne']
    ring
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
    let ε : ℝ := ‖r‖ ^ 2 / (2 * (Δ ^ 2 * ‖B_lam‖ + 1))
    have hε_pos : 0 < ε := div_pos (pow_pos hr_pos 2) (by positivity)
    let d : E := r + ε • s
    have hd_sq : ‖d‖ ^ 2 = ‖r‖ ^ 2 + ε ^ 2 * Δ ^ 2 := by
      have h1 := norm_add_sq_real r (ε • s)
      rw [inner_smul_right, hrs_orth, mul_zero, norm_smul, Real.norm_of_nonneg hε_pos.le,
        mul_pow, hs_eq] at h1
      linarith
    have hd_sq_pos : 0 < ‖d‖ ^ 2 := by rw [hd_sq]; positivity
    have hd_ne : d ≠ 0 := fun h0 ↦ by simp [h0] at hd_sq_pos
    have hds : ⟪d, s⟫_ℝ = ε * Δ ^ 2 := by
      simp only [d, inner_add_left, inner_smul_left, hrs_orth, zero_add, conj_trivial,
        real_inner_self_eq_norm_sq, hs_eq]
    have hrd : ⟪r, d⟫_ℝ = ‖r‖ ^ 2 := by
      simp only [d, inner_add_right, inner_smul_right, hrs_orth, mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
    let c : ℝ := 2 * ⟪d, s⟫_ℝ / ‖d‖ ^ 2
    have hc_pos : 0 < c := by simp only [c, hds]; positivity
    have hcd_sq : c * ‖d‖ ^ 2 = 2 * ε * Δ ^ 2 := by
      calc c * ‖d‖ ^ 2 = (2 * (ε * Δ ^ 2)) / ‖d‖ ^ 2 * ‖d‖ ^ 2 := by simp only [c, hds]
        _ = 2 * (ε * Δ ^ 2) := div_mul_cancel₀ _ hd_sq_pos.ne'
        _ = 2 * ε * Δ ^ 2 := by ring
    have hstep := sphere_reflection_shifted_ineq hB hΔ hmin hs_eq lam hd_ne
    change 0 ≤ -c * ⟪r, d⟫_ℝ + (1 / 2 : ℝ) * c ^ 2 * ⟪d, B_lam d⟫_ℝ at hstep
    rw [hrd] at hstep
    have hr_le : ‖r‖ ^ 2 ≤ (1 / 2 : ℝ) * c * ⟪d, B_lam d⟫_ℝ := by
      have hmul : 0 ≤ c * (-‖r‖ ^ 2 + (1 / 2 : ℝ) * c * ⟪d, B_lam d⟫_ℝ) := by linarith
      linarith [nonneg_of_mul_nonneg_right hmul hc_pos]
    have hcurv_le : ⟪d, B_lam d⟫_ℝ ≤ ‖B_lam‖ * ‖d‖ ^ 2 := by
      calc ⟪d, B_lam d⟫_ℝ ≤ |⟪d, B_lam d⟫_ℝ| := le_abs_self _
        _ ≤ ‖d‖ * ‖B_lam d‖ := abs_real_inner_le_norm d (B_lam d)
        _ ≤ ‖d‖ * (‖B_lam‖ * ‖d‖) :=
            mul_le_mul_of_nonneg_left (B_lam.le_opNorm d) (norm_nonneg d)
        _ = ‖B_lam‖ * ‖d‖ ^ 2 := by ring
    have hr_le2 : ‖r‖ ^ 2 ≤ ε * (Δ ^ 2 * ‖B_lam‖) := by
      calc ‖r‖ ^ 2 ≤ (1 / 2 : ℝ) * c * (‖B_lam‖ * ‖d‖ ^ 2) :=
            hr_le.trans (mul_le_mul_of_nonneg_left hcurv_le (by positivity))
        _ = (1 / 2 : ℝ) * ‖B_lam‖ * (c * ‖d‖ ^ 2) := by ring
        _ = ε * (Δ ^ 2 * ‖B_lam‖) := by rw [hcd_sq]; ring
    have hε_def : ε * (2 * (Δ ^ 2 * ‖B_lam‖ + 1)) = ‖r‖ ^ 2 :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith [hε_pos, mul_nonneg (sq_nonneg Δ) (ContinuousLinearMap.opNorm_nonneg B_lam)]
  have hpsd : ∀ d : E, 0 ≤ ⟪d, B_lam d⟫_ℝ := by
    have hpsd_ne : ∀ u : E, ⟪u, s⟫_ℝ ≠ 0 → 0 ≤ ⟪u, B_lam u⟫_ℝ := by
      intro u hus
      have hu_ne : u ≠ 0 := fun h0 ↦ hus (by simp [h0])
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let c : ℝ := 2 * ⟪u, s⟫_ℝ / ‖u‖ ^ 2
      have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hus) (pow_ne_zero 2 hu_pos.ne')
      have hc_sq_pos : 0 < (1 / 2 : ℝ) * c ^ 2 := by positivity
      have hstep := sphere_reflection_shifted_ineq hB hΔ hmin hs_eq lam hu_ne
      change 0 ≤ -c * ⟪r, u⟫_ℝ + (1 / 2 : ℝ) * c ^ 2 * ⟪u, B_lam u⟫_ℝ at hstep
      rw [hr_zero, inner_zero_left, mul_zero, zero_add] at hstep
      exact nonneg_of_mul_nonneg_right hstep hc_sq_pos
    intro d
    by_cases hds : ⟪d, s⟫_ℝ ≠ 0
    · exact hpsd_ne d hds
    · push Not at hds
      refine nonneg_of_forall_pos_quadratic_nonneg
        (b := ⟪d, B_lam s⟫_ℝ + ⟪s, B_lam d⟫_ℝ) (q := ⟪s, B_lam s⟫_ℝ) fun ε hε ↦ ?_
      have hus : ⟪d + ε • s, s⟫_ℝ ≠ 0 := by
        rw [inner_add_left, inner_smul_left, hds, zero_add, real_inner_self_eq_norm_sq, hs_eq]
        simp only [conj_trivial]
        positivity
      have h := hpsd_ne (d + ε • s) hus
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right] at h
      simp only [conj_trivial] at h
      linarith
  refine ⟨lam, hs_eq.le, hlam_nonneg, ?_, by rw [hs_eq, sub_self, mul_zero], hpsd⟩
  exact eq_neg_of_add_eq_zero_right hr_zero

/-- **Gay–Sorensen Trust-Region Optimality Theorem (`Metric.closedBall` form)**:
for any symmetric bounded linear operator `B : E →L[ℝ] E` on a real inner product space `E` and
any positive radius `0 < Δ`, a vector `s : E` lies in `Metric.closedBall 0 Δ` and globally
minimizes `quadraticModel f₀ g B 0` over `Metric.closedBall 0 Δ` if and only if there exists a
scalar multiplier `lam : ℝ` satisfying `IsSymmBallKKT B g Δ s lam`. -/
theorem isMinOn_closedBall_quadraticModel_iff_exists_isSymmBallKKT (f₀ : ℝ) {B : E →L[ℝ] E}
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (g : E) {Δ : ℝ} (hΔ : 0 < Δ) (s : E) :
    s ∈ Metric.closedBall (0 : E) Δ ∧
        IsMinOn (quadraticModel f₀ g B 0) (Metric.closedBall (0 : E) Δ) s ↔
      ∃ lam : ℝ, IsSymmBallKKT B g Δ s lam := by
  constructor
  · rintro ⟨hs_mem, hmin⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hs_mem
    rcases hs_mem.lt_or_eq with hlt | heq
    · exact ⟨0, isSymmBallKKT_zero_of_isMinOn_of_lt hB hmin hlt⟩
    · exact exists_isSymmBallKKT_of_isMinOn_sphere hB hΔ hmin heq
  · rintro ⟨lam, hKKT⟩
    refine ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hKKT.norm_le, ?_⟩
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact quadraticModel_le_of_isSymmBallKKT f₀ hB hKKT hw

/-- **Gay–Sorensen Trust-Region Optimality Theorem (`{w | ‖w‖ ≤ Δ}` form)**:
equivalence between global optimality of `s` on `{w : E | ‖w‖ ≤ Δ}` and existence of `lam : ℝ`
satisfying `IsSymmBallKKT B g Δ s lam`, for symmetric `B` and `0 < Δ`. -/
theorem isMinOn_norm_le_quadraticModel_iff_exists_isSymmBallKKT (f₀ : ℝ) {B : E →L[ℝ] E}
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (g : E) {Δ : ℝ} (hΔ : 0 < Δ) (s : E) :
    ‖s‖ ≤ Δ ∧ IsMinOn (quadraticModel f₀ g B 0) {w : E | ‖w‖ ≤ Δ} s ↔
      ∃ lam : ℝ, IsSymmBallKKT B g Δ s lam := by
  have hset : {w : E | ‖w‖ ≤ Δ} = Metric.closedBall (0 : E) Δ := by
    ext w
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [hset, ← isMinOn_closedBall_quadraticModel_iff_exists_isSymmBallKKT f₀ hB g hΔ s,
    Metric.mem_closedBall, dist_zero_right]

/-- **Unconstrained global optimality of interior trust-region minimizers**:
if `B` is symmetric, `s` minimizes `quadraticModel f₀ g B 0` over `Metric.closedBall 0 Δ`, and
`‖s‖ < Δ`, then `B` is automatically positive semidefinite and `s` globally minimizes
`quadraticModel f₀ g B 0` over all of `E`. -/
theorem isMinOn_univ_quadraticModel_of_isMinOn_closedBall_of_lt (f₀ : ℝ) {B : E →L[ℝ] E}
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) {g : E} {Δ : ℝ} {s : E}
    (hmin : IsMinOn (quadraticModel f₀ g B 0) (Metric.closedBall (0 : E) Δ) s)
    (hlt : ‖s‖ < Δ) :
    IsMinOn (quadraticModel f₀ g B 0) Set.univ s := by
  have hKKT := isSymmBallKKT_zero_of_isMinOn_of_lt hB hmin hlt
  rw [isMinOn_iff]
  intro w _
  have hdiff := quadraticModel_diff_eq f₀ g hB 0 w s
  have hgrad := hKKT.grad_add_apply_eq
  rw [zero_smul, neg_zero] at hgrad
  rw [sub_zero, hgrad, inner_zero_left, zero_add] at hdiff
  have hpsd : 0 ≤ ⟪w - s, B (w - s)⟫_ℝ := by
    simpa using hKKT.shifted_posSemidef (w - s)
  linarith

/-- On a finite-dimensional real inner product space `E`, `quadraticModel f₀ g B 0` attains a
global minimum on `Metric.closedBall 0 Δ` for every `0 ≤ Δ`. -/
theorem exists_isMinOn_closedBall_quadraticModel [FiniteDimensional ℝ E]
    (f₀ : ℝ) (g : E) (B : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ s ∈ Metric.closedBall (0 : E) Δ,
      IsMinOn (quadraticModel f₀ g B 0) (Metric.closedBall (0 : E) Δ) s := by
  have hcomp : IsCompact (Metric.closedBall (0 : E) Δ) := isCompact_closedBall (0 : E) Δ
  have hne : (Metric.closedBall (0 : E) Δ).Nonempty := ⟨0, Metric.mem_closedBall_self hΔ⟩
  have hcont : Continuous (quadraticModel f₀ g B 0) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasFDerivAt_quadraticModel_general f₀ g B 0 y).continuousAt
  exact hcomp.exists_isMinOn hne hcont.continuousOn

/-- On a finite-dimensional real inner product space `E`, every symmetric operator `B`, gradient
`g`, and positive radius `0 < Δ` admit a trust-region KKT pair `(s, lam)`. -/
theorem exists_isSymmBallKKT [FiniteDimensional ℝ E]
    {B : E →L[ℝ] E} (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (g : E) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (s : E) (lam : ℝ), IsSymmBallKKT B g Δ s lam := by
  obtain ⟨s, hs_mem, hmin⟩ := exists_isMinOn_closedBall_quadraticModel 0 g B hΔ.le
  obtain ⟨lam, hKKT⟩ :=
    (isMinOn_closedBall_quadraticModel_iff_exists_isSymmBallKKT 0 hB g hΔ s).mp ⟨hs_mem, hmin⟩
  exact ⟨s, lam, hKKT⟩

end GaySorensenKKT

/-! ### Section 2: Fractional Cauchy Decrease -/

section FractionalCauchyDecrease

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Fractional Cauchy decrease bound for any Cauchy-decrease step**:
if `hu : IsCauchyDecrease B g Δ u` (for arbitrary, not necessarily symmetric or positive
semidefinite `B : E →L[ℝ] E`), then
`(1 / 2) * ‖g‖ * min (‖g‖ / (1 + ‖B‖)) Δ ≤ f₀ - quadraticModel f₀ g B 0 u`. -/
theorem sub_quadraticModel_ge_of_isCauchyDecrease (f₀ : ℝ) {B : E →L[ℝ] E} {g : E}
    {Δ : ℝ} {u : E} (hu : IsCauchyDecrease B g Δ u) :
    (1 / 2 : ℝ) * ‖g‖ * min (‖g‖ / (1 + ‖B‖)) Δ ≤
      f₀ - quadraticModel f₀ g B 0 u := by
  have hΔ : 0 ≤ Δ := hu.nonneg
  have hf₀_sub : f₀ - quadraticModel f₀ g B 0 u = -quadraticModel 0 g B 0 u := by
    rw [quadraticModel_def, quadraticModel_def, sub_zero, zero_add]
    ring
  rw [hf₀_sub]
  rcases eq_or_ne g 0 with rfl | hg
  · simp only [norm_zero, mul_zero, zero_mul]
    linarith [hu.nonpos]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hB_den : 0 < 1 + ‖B‖ := by linarith [ContinuousLinearMap.opNorm_nonneg B]
    let m : ℝ := min (‖g‖ / (1 + ‖B‖)) Δ
    have hm_nonneg : 0 ≤ m := le_min (div_nonneg hg_pos.le hB_den.le) hΔ
    have hm_le_Δ : m ≤ Δ := min_le_right _ _
    have hm_le_frac : (1 + ‖B‖) * m ≤ ‖g‖ := by
      have hle : m ≤ ‖g‖ / (1 + ‖B‖) := min_le_left _ _
      exact (mul_comm (1 + ‖B‖) m) ▸ (le_div_iff₀ hB_den).mp hle
    let t : ℝ := m / ‖g‖
    have ht0 : 0 ≤ t := div_nonneg hm_nonneg hg_pos.le
    have htg_norm : ‖(-t) • g‖ ≤ Δ := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg ht0]
      simpa only [t, div_mul_cancel₀ _ hg_pos.ne'] using hm_le_Δ
    have hray := hu.le_ray ht0 htg_norm
    have hval : quadraticModel 0 g B 0 ((-t) • g) =
        -‖g‖ * m + (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ := by
      rw [quadraticModel_def, sub_zero, zero_add, map_smul, inner_smul_right, inner_smul_left,
        inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [conj_trivial, t]
      field_simp [hg_pos.ne']
    have hcurv : ⟪g, B g⟫_ℝ ≤ (1 + ‖B‖) * ‖g‖ ^ 2 := by
      calc ⟪g, B g⟫_ℝ ≤ |⟪g, B g⟫_ℝ| := le_abs_self _
        _ ≤ ‖g‖ * ‖B g‖ := abs_real_inner_le_norm g (B g)
        _ ≤ ‖g‖ * (‖B‖ * ‖g‖) := mul_le_mul_of_nonneg_left (B.le_opNorm g) hg_pos.le
        _ ≤ (1 + ‖B‖) * ‖g‖ ^ 2 := by nlinarith
    have hquad : (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ ≤ (1 / 2 : ℝ) * ‖g‖ * m := by
      calc (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ
          ≤ (1 / 2 : ℝ) * t ^ 2 * ((1 + ‖B‖) * ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcurv (by positivity)
        _ = (1 / 2 : ℝ) * m * ((1 + ‖B‖) * m) := by
            simp only [t]
            field_simp [hg_pos.ne']
        _ ≤ (1 / 2 : ℝ) * m * ‖g‖ :=
            mul_le_mul_of_nonneg_left hm_le_frac (by positivity)
        _ = (1 / 2 : ℝ) * ‖g‖ * m := by ring
    linarith

/-- **Fractional Cauchy decrease bound for `cauchyPoint`**:
for any bounded linear operator `B : E →L[ℝ] E`, gradient `g : E`, scalar `f₀ : ℝ`, and
nonnegative radius `0 ≤ Δ`,
`(1 / 2) * ‖g‖ * min (‖g‖ / (1 + ‖B‖)) Δ ≤ f₀ - quadraticModel f₀ g B 0 (cauchyPoint B g Δ)`. -/
theorem sub_quadraticModel_cauchyPoint_ge (f₀ : ℝ) (B : E →L[ℝ] E) (g : E) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    (1 / 2 : ℝ) * ‖g‖ * min (‖g‖ / (1 + ‖B‖)) Δ ≤
      f₀ - quadraticModel f₀ g B 0 (cauchyPoint B g Δ) :=
  sub_quadraticModel_ge_of_isCauchyDecrease f₀ (isCauchyDecrease_cauchyPoint B g hΔ)

end FractionalCauchyDecrease

/-! ### Section 3: Sharp Hölder-Hessian Taylor Remainder Bounds -/

section HolderTaylorBounds

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma norm_rpow_mul_self_eq {a ν : ℝ} (ha : 0 ≤ a) (hν : 0 ≤ ν) :
    a ^ ν * a = a ^ (1 + ν) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [mul_zero, Real.zero_rpow (by linarith)]
  · rw [Real.rpow_add ha_pos 1 ν, Real.rpow_one, mul_comm]

private lemma norm_mul_rpow_one_add_eq {a ν : ℝ} (ha : 0 ≤ a) (hν : 0 ≤ ν) :
    a * a ^ (1 + ν) = a ^ (2 + ν) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · rw [show (2 : ℝ) + ν = 1 + (1 + ν) by ring, Real.rpow_add ha_pos 1 (1 + ν), Real.rpow_one]

/-- **Sharp first-order Hölder-Hessian Taylor remainder bound on a convex set**:
if `Ω ⊆ X` is convex, `x ∈ Ω`, `x + s ∈ Ω`, `0 ≤ ν`, `gradient L` is differentiable along
`[x, x + s]`, and `gradHessian L` is `(Lν, ν)`-Hölder on `Ω`, then
`‖∇ L (x + s) - ∇ L x - gradHessian L x s‖ ≤ (Lν / (1 + ν)) * ‖s‖ ^ (1 + ν)`. -/
theorem norm_grad_sub_gradHessian_le_of_holderOn {Ω : Set X} {L : X → ℝ} {x s : X}
    {ν Lν : ℝ} (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hxs : x + s ∈ Ω) (hν : 0 ≤ ν)
    (hgrad : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (gradient L) (x + τ • s))
    (hH : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖gradHessian L y - gradHessian L z‖ ≤ Lν * ‖y - z‖ ^ ν) :
    ‖∇ L (x + s) - ∇ L x - gradHessian L x s‖ ≤ (Lν / (1 + ν)) * ‖s‖ ^ (1 + ν) := by
  have h1ν_pos : 0 < 1 + ν := by linarith
  let φ : ℝ → X := fun τ ↦ ∇ L (x + τ • s) - ∇ L x - τ • gradHessian L x s
  let φ' : ℝ → X := fun τ ↦ (gradHessian L (x + τ • s) - gradHessian L x) s
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • s) s t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const s).const_add x
    have h1 := (hasFDerivAt_gradHessian (hgrad t ht)).comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ • gradHessian L x s) (gradHessian L x s) t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (gradHessian L x s)
    exact ((h1.sub_const (∇ L x)).sub h2).congr_deriv (by simp [φ'])
  let B : ℝ → ℝ := fun t ↦ (Lν / (1 + ν)) * ‖s‖ ^ (1 + ν) * t ^ (1 + ν)
  let B' : ℝ → ℝ := fun t ↦ Lν * ‖s‖ ^ (1 + ν) * t ^ ν
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := by
    intro t
    have hrp := Real.hasDerivAt_rpow_const (x := t) (p := 1 + ν) (Or.inr (by linarith))
    convert hrp.const_mul ((Lν / (1 + ν)) * ‖s‖ ^ (1 + ν)) using 1
    simp only [B', add_sub_cancel_left]
    field_simp [h1ν_pos.ne']
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ B' t := by
    intro t ht
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have hseg_mem : x + t • s ∈ Ω := by
      have hconv := hΩ hx hxs (sub_nonneg.mpr ht_cc.2) ht_cc.1 (by ring)
      convert hconv using 1
      module
    have hdiff_H := hH (x + t • s) hseg_mem x hx
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_cc.1,
      Real.mul_rpow ht_cc.1 (norm_nonneg s)] at hdiff_H
    calc ‖φ' t‖ ≤ ‖gradHessian L (x + t • s) - gradHessian L x‖ * ‖s‖ :=
          ContinuousLinearMap.le_opNorm _ s
      _ ≤ (Lν * (t ^ ν * ‖s‖ ^ ν)) * ‖s‖ :=
          mul_le_mul_of_nonneg_right hdiff_H (norm_nonneg s)
      _ = Lν * (‖s‖ ^ ν * ‖s‖) * t ^ ν := by ring
      _ = B' t := by rw [norm_rpow_mul_self_eq (norm_nonneg s) hν]
  have h0 : ‖φ 0‖ ≤ B 0 := by
    simp [φ, B, Real.zero_rpow h1ν_pos.ne']
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    h0 hB_deriv hbound (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [φ, B, one_smul, Real.one_rpow, mul_one] using hres

/-- **Sharp second-order Hölder-Hessian Taylor remainder bound on a convex set**:
under the hypotheses of `norm_grad_sub_gradHessian_le_of_holderOn` together with differentiability
of `L` along `[x, x + s]`,
`|L (x + s) - quadraticModel (L x) (∇ L x) (gradHessian L x) x (x + s)| ≤
  (Lν / ((1 + ν) * (2 + ν))) * ‖s‖ ^ (2 + ν)`. -/
theorem abs_sub_quadraticModel_gradHessian_le_of_holderOn {Ω : Set X} {L : X → ℝ} {x s : X}
    {ν Lν : ℝ} (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hxs : x + s ∈ Ω) (hν : 0 ≤ ν)
    (hL : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (x + τ • s))
    (hgrad : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (gradient L) (x + τ • s))
    (hH : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖gradHessian L y - gradHessian L z‖ ≤ Lν * ‖y - z‖ ^ ν) :
    |L (x + s) - quadraticModel (L x) (∇ L x) (gradHessian L x) x (x + s)| ≤
      (Lν / ((1 + ν) * (2 + ν))) * ‖s‖ ^ (2 + ν) := by
  have h1ν_pos : 0 < 1 + ν := by linarith
  have h2ν_pos : 0 < 2 + ν := by linarith
  let r : ℝ → ℝ := fun τ ↦
    L (x + τ • s) - quadraticModel (L x) (∇ L x) (gradHessian L x) x (x + τ • s)
  let r' : ℝ → ℝ := fun τ ↦ ⟪s, ∇ L (x + τ • s) - ∇ L x - gradHessian L x (τ • s)⟫_ℝ
  have hr_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r' t) t := by
    intro t ht
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • s) s t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const s).const_add x
    have hL_d : HasDerivAt (fun τ ↦ L (x + τ • s)) ⟪∇ L (x + t • s), s⟫_ℝ t := by
      have hfd := (hL t ht).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd
    refine (hL_d.sub
      (hasDerivAt_quadraticModel_line (L x) (∇ L x) (gradHessian L x) x s t)).congr_deriv ?_
    change ⟪∇ L (x + t • s), s⟫_ℝ - (⟪∇ L x, s⟫_ℝ + t * ⟪s, gradHessian L x s⟫_ℝ) = r' t
    simp only [r', map_smul, inner_sub_right, inner_smul_right]
    rw [real_inner_comm (∇ L (x + t • s)) s, real_inner_comm (∇ L x) s]
    ring
  let B : ℝ → ℝ := fun t ↦ (Lν / ((1 + ν) * (2 + ν))) * ‖s‖ ^ (2 + ν) * t ^ (2 + ν)
  let B' : ℝ → ℝ := fun t ↦ (Lν / (1 + ν)) * ‖s‖ ^ (2 + ν) * t ^ (1 + ν)
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := by
    intro t
    have hrp := Real.hasDerivAt_rpow_const (x := t) (p := 2 + ν) (Or.inr (by linarith))
    convert hrp.const_mul ((Lν / ((1 + ν) * (2 + ν))) * ‖s‖ ^ (2 + ν)) using 1
    simp only [B', show (2 : ℝ) + ν - 1 = 1 + ν by ring]
    field_simp [h1ν_pos.ne', h2ν_pos.ne']
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖r' t‖ ≤ B' t := by
    intro t ht
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have hxt_mem : x + t • s ∈ Ω := by
      have hconv := hΩ hx hxs (sub_nonneg.mpr ht_cc.2) ht_cc.1 (by ring)
      convert hconv using 1
      module
    have hgrad_t : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (gradient L) (x + τ • (t • s)) := by
      intro τ hτ
      rw [smul_smul]
      exact hgrad (τ * t) ⟨mul_nonneg hτ.1 ht_cc.1, by nlinarith [hτ.1, hτ.2, ht_cc.1, ht_cc.2]⟩
    have h1 := norm_grad_sub_gradHessian_le_of_holderOn hΩ hx hxt_mem hν hgrad_t hH
    have hcs : ‖r' t‖ ≤ ‖s‖ * ‖∇ L (x + t • s) - ∇ L x - gradHessian L x (t • s)‖ := by
      simpa only [r', Real.norm_eq_abs] using
        abs_real_inner_le_norm s (∇ L (x + t • s) - ∇ L x - gradHessian L x (t • s))
    calc ‖r' t‖
        ≤ ‖s‖ * ((Lν / (1 + ν)) * ‖t • s‖ ^ (1 + ν)) :=
          hcs.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg s))
      _ = (Lν / (1 + ν)) * (‖s‖ * ‖s‖ ^ (1 + ν)) * t ^ (1 + ν) := by
          rw [norm_smul, Real.norm_of_nonneg ht_cc.1,
            Real.mul_rpow ht_cc.1 (norm_nonneg s)]
          ring
      _ = B' t := by rw [norm_mul_rpow_one_add_eq (norm_nonneg s) hν]
  have h0 : ‖r 0‖ ≤ B 0 := by
    simp [r, B, Real.zero_rpow h2ν_pos.ne']
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hr_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hr_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    h0 hB_deriv hbound (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [r, B, one_smul, Real.one_rpow, mul_one, Real.norm_eq_abs] using hres

/-- Global `ContDiff ℝ 2` specialization of `norm_grad_sub_gradHessian_le_of_holderOn`. -/
theorem norm_grad_sub_gradHessian_le_of_holder {L : X → ℝ} (hC2 : ContDiff ℝ 2 L)
    {ν Lν : ℝ} (hν : 0 ≤ ν)
    (hH : ∀ y z : X, ‖gradHessian L y - gradHessian L z‖ ≤ Lν * ‖y - z‖ ^ ν)
    (x s : X) :
    ‖∇ L (x + s) - ∇ L x - gradHessian L x s‖ ≤ (Lν / (1 + ν)) * ‖s‖ ^ (1 + ν) := by
  have hfd : Differentiable ℝ (fderiv ℝ L) :=
    (hC2.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  exact norm_grad_sub_gradHessian_le_of_holderOn convex_univ (mem_univ x) (mem_univ (x + s))
    hν (fun τ _ ↦ differentiableAt_gradient_iff_differentiableAt_fderiv.mpr (hfd _))
    (fun y _ z _ ↦ hH y z)

/-- Global `ContDiff ℝ 2` specialization of `abs_sub_quadraticModel_gradHessian_le_of_holderOn`. -/
theorem abs_sub_quadraticModel_gradHessian_le_of_holder {L : X → ℝ} (hC2 : ContDiff ℝ 2 L)
    {ν Lν : ℝ} (hν : 0 ≤ ν)
    (hH : ∀ y z : X, ‖gradHessian L y - gradHessian L z‖ ≤ Lν * ‖y - z‖ ^ ν)
    (x s : X) :
    |L (x + s) - quadraticModel (L x) (∇ L x) (gradHessian L x) x (x + s)| ≤
      (Lν / ((1 + ν) * (2 + ν))) * ‖s‖ ^ (2 + ν) := by
  have hdiffL : Differentiable ℝ L := hC2.differentiable (by decide)
  have hfd : Differentiable ℝ (fderiv ℝ L) :=
    (hC2.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  exact abs_sub_quadraticModel_gradHessian_le_of_holderOn convex_univ (mem_univ x)
    (mem_univ (x + s)) hν (fun τ _ ↦ hdiffL _)
    (fun τ _ ↦ differentiableAt_gradient_iff_differentiableAt_fderiv.mpr (hfd _))
    (fun y _ z _ ↦ hH y z)

/-- Origin-centered step-form of `abs_sub_quadraticModel_gradHessian_le_of_holder`:
`|L (x + s) - quadraticModel (L x) (∇ L x) (gradHessian L x) 0 s| ≤
  (Lν / ((1 + ν) * (2 + ν))) * ‖s‖ ^ (2 + ν)`. -/
theorem abs_sub_quadraticModel_zero_gradHessian_le_of_holder {L : X → ℝ} (hC2 : ContDiff ℝ 2 L)
    {ν Lν : ℝ} (hν : 0 ≤ ν)
    (hH : ∀ y z : X, ‖gradHessian L y - gradHessian L z‖ ≤ Lν * ‖y - z‖ ^ ν)
    (x s : X) :
    |L (x + s) - quadraticModel (L x) (∇ L x) (gradHessian L x) 0 s| ≤
      (Lν / ((1 + ν) * (2 + ν))) * ‖s‖ ^ (2 + ν) := by
  have heq : quadraticModel (L x) (∇ L x) (gradHessian L x) 0 s =
      quadraticModel (L x) (∇ L x) (gradHessian L x) x (x + s) := by
    rw [quadraticModel_add, quadraticModel_def, sub_zero]
  rw [heq]
  exact abs_sub_quadraticModel_gradHessian_le_of_holder hC2 hν hH x s

end HolderTaylorBounds

/-! ### Section 4: Coercive Operator Invertibility (`ContinuousLinearMap.inverse`) -/

section CoerciveInverse

section PreHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise norm lower bound `μ * ‖v‖ ≤ ‖A v‖` from quadratic-form coercivity
`∀ v, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ` on any real inner product space (without completeness or
finite-dimensionality). -/
theorem norm_mul_le_norm_apply_of_coercive {A : E →L[ℝ] E} {μ : ℝ}
    (hcoerc : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (v : E) :
    μ * ‖v‖ ≤ ‖A v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hcs : μ * ‖v‖ ^ 2 ≤ ‖v‖ * ‖A v‖ :=
      (hcoerc v).trans ((le_abs_self _).trans (abs_real_inner_le_norm v (A v)))
    nlinarith

end PreHilbert

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Lax–Milgram ring-unit invertibility of a coercive bounded linear operator `A : E →L[ℝ] E`
(`0 < μ` and `∀ v, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ`) on a real Hilbert space (including any
finite-dimensional real inner product space). -/
theorem isUnit_of_coercive {A : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) :
    IsUnit A := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A (c := ⟨μ, hμ.le⟩) hμ fun x ↦ ?_
  change ‖x‖ ^ 2 * μ ≤ ‖⟪A x, x⟫_ℝ‖
  rw [real_inner_comm, Real.norm_eq_abs, mul_comm]
  exact (hcoerc x).trans (le_abs_self _)

/-- A `μ`-coercive (`0 < μ`) bounded linear operator on a real Hilbert space satisfies
`ContinuousLinearMap.IsInvertible`. -/
theorem isInvertible_of_coercive {A : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) :
    A.IsInvertible := by
  obtain ⟨u, rfl⟩ := isUnit_of_coercive hμ hcoerc
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ E u, rfl⟩

/-- A `μ`-coercive (`0 < μ`) bounded linear operator on a real Hilbert space arises from a
continuous linear equivalence `e : E ≃L[ℝ] E`. -/
theorem exists_continuousLinearEquiv_of_coercive {A : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A :=
  isInvertible_of_coercive hμ hcoerc

/-- Right-inverse identity `A.comp A.inverse = id` for a `μ`-coercive operator (`0 < μ`). -/
theorem comp_inverse_of_coercive {A : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) :
    A.comp A.inverse = ContinuousLinearMap.id ℝ E :=
  (isInvertible_of_coercive hμ hcoerc).self_comp_inverse

/-- Pointwise right-inverse identity `A (A.inverse v) = v` for a `μ`-coercive operator. -/
theorem apply_inverse_of_coercive {A : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (v : E) :
    A (A.inverse v) = v :=
  (isInvertible_of_coercive hμ hcoerc).self_apply_inverse v

/-- Left-inverse identity `A.inverse.comp A = id` for a `μ`-coercive operator (`0 < μ`). -/
theorem inverse_comp_of_coercive {A : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) :
    A.inverse.comp A = ContinuousLinearMap.id ℝ E :=
  (isInvertible_of_coercive hμ hcoerc).inverse_comp_self

/-- Pointwise left-inverse identity `A.inverse (A v) = v` for a `μ`-coercive operator. -/
theorem inverse_apply_of_coercive {A : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (v : E) :
    A.inverse (A v) = v :=
  (isInvertible_of_coercive hμ hcoerc).inverse_apply_self v

/-- Pointwise inverse norm bound `‖A.inverse v‖ ≤ (1 / μ) * ‖v‖` for a `μ`-coercive operator. -/
theorem norm_inverse_apply_le_of_coercive {A : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) (v : E) :
    ‖A.inverse v‖ ≤ (1 / μ) * ‖v‖ := by
  have h := norm_mul_le_norm_apply_of_coercive hcoerc (A.inverse v)
  rw [apply_inverse_of_coercive hμ hcoerc v] at h
  rw [one_div_mul_eq_div, le_div_iff₀ hμ, mul_comm]
  exact h

/-- Operator-norm bound `‖A.inverse‖ ≤ 1 / μ` for a `μ`-coercive operator (`0 < μ`). -/
theorem norm_inverse_le_of_coercive {A : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) :
    ‖A.inverse‖ ≤ 1 / μ :=
  A.inverse.opNorm_le_bound (by positivity) (norm_inverse_apply_le_of_coercive hμ hcoerc)

end Hilbert

end CoerciveInverse

/-! ### Section 5: Concrete Nontrivial Witnesses -/

section Witnesses

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private def mkVec2 (a b : ℝ) : Vec2 := WithLp.toLp 2 ![a, b]

private lemma mkVec2_inner (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪mkVec2 a₁ b₁, mkVec2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mkVec2, mul_comm]

private lemma mkVec2_norm_sq (a b : ℝ) : ‖mkVec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, mkVec2_inner]
  ring

private lemma mkVec2_norm_eq {a b c : ℝ} (hc : 0 ≤ c) (hsq : a ^ 2 + b ^ 2 = c ^ 2) :
    ‖mkVec2 a b‖ = c := by
  have h := mkVec2_norm_sq a b
  nlinarith [norm_nonneg (mkVec2 a b)]

private noncomputable def diagOp2 (d₀ d₁ : ℝ) : Vec2 →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ mkVec2 (d₀ * v 0) (d₁ * v 1)
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mkVec2, mul_add]
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> (simp [mkVec2]; ring) }

private lemma diagOp2_apply (d₀ d₁ a b : ℝ) :
    diagOp2 d₀ d₁ (mkVec2 a b) = mkVec2 (d₀ * a) (d₁ * b) := by
  ext i; fin_cases i <;> simp [diagOp2, mkVec2]

private lemma diagOp2_isSymmetric (d₀ d₁ : ℝ) :
    (diagOp2 d₀ d₁ : Vec2 →ₗ[ℝ] Vec2).IsSymmetric := by
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  change v 0 * (d₀ * u 0) + v 1 * (d₁ * u 1) = (d₀ * v 0) * u 0 + (d₁ * v 1) * u 1
  ring

/-- **Moré–Sorensen indefinite hard-case witness on `EuclideanSpace ℝ (Fin 2)`**:
for the indefinite symmetric operator `B = diag(-2, 4)` (negative eigenvalue `-2` along `e₀`,
positive eigenvalue `4` along `e₁`), gradient `g = (0, -18 / 5)` orthogonal to the negative
eigenspace (`⟪g, e₀⟫_ℝ = 0`), radius `Δ = 1`, step `s = (4 / 5, 3 / 5)` (`‖s‖ = 1`), and
multiplier `lam = 2`:
1. `B + 2 • id = diag(0, 6)` has nontrivial kernel (`e₀ ≠ 0` and `(B + 2 • id) e₀ = 0`);
2. `IsSymmBallKKT B g 1 s 2` holds;
3. `s` globally minimizes `quadraticModel 0 g B 0` over `Metric.closedBall 0 1` with value
   `-52 / 25`, strictly beating every point on the gradient line. -/
private theorem indefinite_hardCase_isSymmBallKKT_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g s e₀ : EuclideanSpace ℝ (Fin 2)),
      (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      e₀ ≠ 0 ∧
      ⟪e₀, B e₀⟫_ℝ < 0 ∧
      0 < ⟪EuclideanSpace.single 1 (1 : ℝ), B (EuclideanSpace.single 1 (1 : ℝ))⟫_ℝ ∧
      ⟪g, e₀⟫_ℝ = 0 ∧
      (B + (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) e₀ = 0 ∧
      ‖s‖ = 1 ∧
      IsSymmBallKKT B g 1 s 2 ∧
      quadraticModel 0 g B 0 s = -(52 / 25 : ℝ) ∧
      IsMinOn (quadraticModel 0 g B 0) (Metric.closedBall 0 1) s := by
  let B : Vec2 →L[ℝ] Vec2 := diagOp2 (-2) 4
  let g : Vec2 := mkVec2 0 (-18 / 5)
  let s : Vec2 := mkVec2 (4 / 5) (3 / 5)
  let e₀ : Vec2 := mkVec2 1 0
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [e₀, mkVec2] at h0
  have he₁_eq : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = mkVec2 0 1 := by
    ext i; fin_cases i <;> simp [mkVec2]
  have hBe₀ : ⟪e₀, B e₀⟫_ℝ = -2 := by rw [diagOp2_apply, mkVec2_inner]; norm_num
  have hBe₁ : ⟪mkVec2 0 1, B (mkVec2 0 1)⟫_ℝ = 4 := by
    rw [diagOp2_apply, mkVec2_inner]; norm_num
  have hge₀ : ⟪g, e₀⟫_ℝ = 0 := by rw [mkVec2_inner]; norm_num
  have hker : (B + (2 : ℝ) • ContinuousLinearMap.id ℝ Vec2) e₀ = 0 := by
    ext i; fin_cases i <;> simp [B, diagOp2, e₀, mkVec2]
  have hs_norm : ‖s‖ = 1 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hstat : (B + (2 : ℝ) • ContinuousLinearMap.id ℝ Vec2) s = -g := by
    ext i; fin_cases i <;> simp [B, diagOp2, s, g, mkVec2]; norm_num
  have hpsd : ∀ d : Vec2, 0 ≤ ⟪d, (B + (2 : ℝ) • ContinuousLinearMap.id ℝ Vec2) d⟫_ℝ := by
    intro d
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change 0 ≤ (-2 * d 0 + 2 * d 0) * d 0 + (4 * d 1 + 2 * d 1) * d 1
    nlinarith [sq_nonneg (d 1)]
  have hkkt : IsSymmBallKKT B g 1 s 2 :=
    ⟨hs_norm.le, by norm_num, hstat, by rw [hs_norm]; ring, hpsd⟩
  have hqs : quadraticModel 0 g B 0 s = -(52 / 25 : ℝ) := by
    rw [quadraticModel_def, sub_zero, diagOp2_apply, mkVec2_inner, mkVec2_inner]
    norm_num
  have hmin : IsMinOn (quadraticModel 0 g B 0) (Metric.closedBall 0 1) s :=
    ((isMinOn_closedBall_quadraticModel_iff_exists_isSymmBallKKT 0
      (diagOp2_isSymmetric (-2) 4) g zero_lt_one s).mpr ⟨2, hkkt⟩).2
  exact ⟨B, g, s, e₀, diagOp2_isSymmetric (-2) 4, he₀_ne, by linarith,
    by rw [he₁_eq]; linarith, hge₀, hker, hs_norm, hkkt, hqs, hmin⟩

/-- **Sharpness of `B + lam • id ⪰ 0` in Gay–Sorensen**:
on `EuclideanSpace ℝ (Fin 2)`, `B = diag(-2, 4)` (symmetric), `g = (1, 0)`, `Δ = 1`, `s = (1, 0)`,
and `lam = 1` satisfy primal feasibility `‖s‖ ≤ 1`, dual nonnegativity `0 ≤ lam`, stationarity
`(B + lam • id) s = -g`, and complementarity `lam * (1 - ‖s‖) = 0`, yet `B + lam • id = diag(-1, 5)`
has negative curvature along `s` and `s` does not minimize `quadraticModel 0 g B 0` on
`Metric.closedBall 0 1`. -/
private theorem not_isMinOn_of_shifted_indefinite_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g s : EuclideanSpace ℝ (Fin 2)) (lam : ℝ),
      (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      ‖s‖ ≤ 1 ∧
      0 ≤ lam ∧
      (B + lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) s = -g ∧
      lam * (1 - ‖s‖) = 0 ∧
      ⟪s, (B + lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) s⟫_ℝ < 0 ∧
      ¬ IsSymmBallKKT B g 1 s lam ∧
      ¬ IsMinOn (quadraticModel 0 g B 0) (Metric.closedBall 0 1) s := by
  let B : Vec2 →L[ℝ] Vec2 := diagOp2 (-2) 4
  let g : Vec2 := mkVec2 1 0
  let s : Vec2 := mkVec2 1 0
  have hs_norm : ‖s‖ = 1 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hstat : (B + (1 : ℝ) • ContinuousLinearMap.id ℝ Vec2) s = -g := by
    ext i; fin_cases i <;> simp [B, diagOp2, s, g, mkVec2]; norm_num
  have hneg : ⟪s, (B + (1 : ℝ) • ContinuousLinearMap.id ℝ Vec2) s⟫_ℝ = -1 := by
    rw [hstat, show -g = mkVec2 (-1) 0 by ext i; fin_cases i <;> simp [g, mkVec2], mkVec2_inner]
    norm_num
  have hnot_kkt : ¬ IsSymmBallKKT B g 1 s 1 := fun h ↦ by
    linarith [h.shifted_posSemidef s, hneg]
  have hnot_min : ¬ IsMinOn (quadraticModel 0 g B 0) (Metric.closedBall 0 1) s := by
    intro hmin
    have hns_mem : (-s) ∈ Metric.closedBall (0 : Vec2) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, hs_norm]
    have hle : quadraticModel 0 g B 0 s ≤ quadraticModel 0 g B 0 (-s) := hmin hns_mem
    have hqs : quadraticModel 0 g B 0 s = 0 := by
      rw [quadraticModel_def, sub_zero, diagOp2_apply, mkVec2_inner, mkVec2_inner]; norm_num
    have hqns : quadraticModel 0 g B 0 (-s) = -2 := by
      have hns_eq : -s = mkVec2 (-1) 0 := by ext i; fin_cases i <;> simp [s, mkVec2]
      rw [hns_eq, quadraticModel_def, sub_zero, diagOp2_apply, mkVec2_inner, mkVec2_inner]
      norm_num
    linarith
  exact ⟨B, g, s, 1, diagOp2_isSymmetric (-2) 4, hs_norm.le, zero_le_one, hstat,
    by rw [hs_norm]; ring, by linarith, hnot_kkt, hnot_min⟩

/-- **Exact sharpness witness for both Hölder-Hessian Taylor remainder bounds**:
on `ℝ`, the smooth cubic `L t = (1 / 6) * t ^ 3` satisfies `ContDiff ℝ 2 L` and global `(1, 1)`-
Hölder continuity `‖gradHessian L y - gradHessian L z‖ = 1 * ‖y - z‖ ^ (1 : ℝ)`, and at `x = 0`,
`s = 1` attains exact equality `1 / 2` in the first-order bound and `1 / 6` in the second-order
bound. -/
private theorem cubic_holder_taylor_sharpness_witness :
    let L : ℝ → ℝ := fun t ↦ (1 / 6 : ℝ) * t ^ 3
    ContDiff ℝ 2 L ∧
      (∀ y z : ℝ, ‖gradHessian L y - gradHessian L z‖ = 1 * ‖y - z‖ ^ (1 : ℝ)) ∧
      ‖∇ L (0 + 1) - ∇ L 0 - gradHessian L 0 1‖ =
        ((1 : ℝ) / (1 + 1)) * ‖(1 : ℝ)‖ ^ (1 + 1 : ℝ) ∧
      |L (0 + 1) - quadraticModel (L 0) (∇ L 0) (gradHessian L 0) 0 (0 + 1)| =
        ((1 : ℝ) / ((1 + 1) * (2 + 1))) * ‖(1 : ℝ)‖ ^ (2 + 1 : ℝ) := by
  intro L
  have hC2 : ContDiff ℝ 2 L := by
    change ContDiff ℝ 2 (fun t : ℝ ↦ (1 / 6 : ℝ) * t ^ 3)
    fun_prop
  have hgrad : ∀ t : ℝ, ∇ L t = (1 / 2 : ℝ) * t ^ 2 := fun t ↦ by
    have hd : HasDerivAt L ((1 / 2 : ℝ) * t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ) using 1
      ring
    exact hd.hasGradientAt'.gradient
  have hhess : ∀ t : ℝ, gradHessian L t = t • ContinuousLinearMap.id ℝ ℝ := fun t ↦ by
    have hd : HasDerivAt (gradient L) t t := by
      rw [show gradient L = fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2 from funext hgrad]
      convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1
      ring
    have heq : ContinuousLinearMap.toSpanSingleton ℝ t =
        t • ContinuousLinearMap.id ℝ ℝ := by ext; simp [mul_comm]
    rw [gradHessian_eq_of_hasFDerivAt hd.hasFDerivAt, heq]
  have hholder : ∀ y z : ℝ, ‖gradHessian L y - gradHessian L z‖ = 1 * ‖y - z‖ ^ (1 : ℝ) := by
    intro y z
    rw [hhess y, hhess z, ← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.rpow_one, one_mul]
  have h1 : ‖∇ L (0 + 1) - ∇ L 0 - gradHessian L 0 1‖ =
      ((1 : ℝ) / (1 + 1)) * ‖(1 : ℝ)‖ ^ (1 + 1 : ℝ) := by
    rw [hgrad, hgrad, hhess]
    simp only [zero_smul, zero_apply, Real.norm_eq_abs, abs_one, Real.one_rpow]
    norm_num
  have h2 : |L (0 + 1) - quadraticModel (L 0) (∇ L 0) (gradHessian L 0) 0 (0 + 1)| =
      ((1 : ℝ) / ((1 + 1) * (2 + 1))) * ‖(1 : ℝ)‖ ^ (2 + 1 : ℝ) := by
    rw [quadraticModel_add, hgrad 0, hhess 0]
    simp only [L, zero_smul, zero_apply, Real.norm_eq_abs, abs_one, Real.one_rpow,
      inner_zero_right]
    norm_num
  exact ⟨hC2, hholder, h1, h2⟩

/-- **Coercive inverse sharpness witness on `EuclideanSpace ℝ (Fin 2)`**:
`A = diag(2, 5)` is `2`-coercive (`∀ v, 2 * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ`), satisfies `A.inverse =
diag(1 / 2, 1 / 5)`, and attains exact equality `‖A.inverse‖ = 1 / 2` in
`norm_inverse_le_of_coercive`. -/
private theorem coercive_inverse_sharpness_witness :
    ∃ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v : EuclideanSpace ℝ (Fin 2), 2 * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) ∧
      A.IsInvertible ∧
      ‖A.inverse‖ = 1 / 2 := by
  let A : Vec2 →L[ℝ] Vec2 := diagOp2 2 5
  have hcoerc : ∀ v : Vec2, 2 * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ := by
    intro v
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change 2 * (v 0 * v 0 + v 1 * v 1) ≤ (2 * v 0) * v 0 + (5 * v 1) * v 1
    nlinarith [sq_nonneg (v 1)]
  have hinv_le : ‖A.inverse‖ ≤ 1 / 2 := norm_inverse_le_of_coercive two_pos hcoerc
  have he₀_norm : ‖mkVec2 1 0‖ = 1 := mkVec2_norm_eq (by norm_num) (by norm_num)
  have hAe₀ : A (mkVec2 (1 / 2) 0) = mkVec2 1 0 := by
    rw [diagOp2_apply]; congr 1 <;> norm_num
  have hinve₀ : A.inverse (mkVec2 1 0) = mkVec2 (1 / 2) 0 := by
    rw [← hAe₀, inverse_apply_of_coercive two_pos hcoerc]
  have hinv_ge : 1 / 2 ≤ ‖A.inverse‖ := by
    have hle := A.inverse.le_opNorm (mkVec2 1 0)
    rw [hinve₀, he₀_norm, mul_one, mkVec2_norm_eq (c := 1 / 2) (by norm_num) (by norm_num)] at hle
    exact hle
  exact ⟨A, hcoerc, isInvertible_of_coercive two_pos hcoerc, le_antisymm hinv_le hinv_ge⟩

end Witnesses

end Optimization
