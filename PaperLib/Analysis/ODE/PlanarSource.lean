module

public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Planar Sources, Hopf Eigenvalue Crossing, and Inward Radial Trapping

Complements `PaperLib.Analysis.ODE.PlanarEquilibrium` (which treats planar Hurwitz sinks and
negative-determinant saddles) with:

1. **Planar source instability & repulsion** (`0 < M.trace`, `0 < M.det`):
   - Time-reversal asymptotic stability of `-f`
     (`ODE.isLocallyAsymptoticallyStable_neg_of_hasFDerivAt_source`,
     `ODE.isLocallyAsymptoticallyStable_neg_finTwo_of_hasFDerivAt_source`);
   - Unconditional local ball exit and non-convergence
     (`ODE.exists_exit_ball_of_hasFDerivAt_source`) via exponential growth of the explicit
     quadratic Lyapunov form `Q := ODE.planarHurwitzLyapunov (-M)` satisfying
     `Q * M + Mᵀ * Q = (2 * M.trace * M.det) • 1`;
   - $C^1$ and locally Lipschitz Lyapunov instability
     (`ODE.not_isLyapunovStable_of_hasFDerivAt_source_of_locallyLipschitz`,
     `ODE.not_isLyapunovStable_of_contDiffAt_source`,
     `ODE.not_isLyapunovStable_finTwo_of_contDiffAt_source`).
2. **Planar Hopf eigenvalue crossing**:
   - Purely imaginary conjugate spectrum at zero trace
     (`ODE.charpoly_finTwo_purelyImaginary_of_trace_zero`) and general complex conjugate spectrum
     (`ODE.charpoly_finTwo_complexConjugate`);
   - Transversal eigenvalue crossing (`ODE.planar_hopf_eigenvalue_crossing`) and parametric
     sink-to-source stability switching (`ODE.planar_hopf_stability_switch`).
3. **Inward radial trapping & global forward ODE existence**:
   - General real inner-product trapping (`ODE.norm_le_of_isLocalForwardODESol_of_inner_nonpos`,
     `ODE.closedBall_isPositivelyInvariant_of_inner_nonpos`) and finite-dimensional global
     existence and uniqueness (`ODE.existsUnique_globalForwardODESol_of_inner_nonpos`);
   - Planar `ℝ × ℝ` Euclidean-norm disk API (`ODE.euclideanDisk`, `ODE.euclideanDisk_def`,
     `ODE.mem_euclideanDisk_iff`, `ODE.isCompact_euclideanDisk`,
     `ODE.euclideanDisk_isPositivelyInvariant_of_dot_nonpos`,
     `ODE.existsUnique_globalForwardODESol_of_planar_dot_nonpos`).
4. **Active & sharpness witnesses**:
   - Linear radial source vs. rotated sink and traceless center sharpness
     (`ODE.planarSource_linear_witnesses`);
   - Hopf matrix family `[[s, -1], [1, s]]` (`ODE.hopfFamilyMatrix`,
     `ODE.planarHopf_family_witness`);
   - Cubic radial trapping `-(x^2 + y^2)(x, y) + (1, 0)` and outward sharpness
     (`ODE.planarTrapping_cubic_witness`).

## Main declarations

* `ODE.isLocallyAsymptoticallyStable_neg_of_hasFDerivAt_source`,
  `ODE.isLocallyAsymptoticallyStable_neg_finTwo_of_hasFDerivAt_source`,
  `ODE.exists_exit_ball_of_hasFDerivAt_source`,
  `ODE.not_isLyapunovStable_of_hasFDerivAt_source_of_locallyLipschitz`,
  `ODE.not_isLyapunovStable_of_contDiffAt_source`,
  `ODE.not_isLyapunovStable_finTwo_of_contDiffAt_source`.
* `ODE.charpoly_finTwo_complexConjugate`, `ODE.charpoly_finTwo_purelyImaginary_of_trace_zero`,
  `ODE.planar_hopf_eigenvalue_crossing`, `ODE.planar_hopf_stability_switch`.
* `ODE.norm_le_of_isLocalForwardODESol_of_inner_nonpos`,
  `ODE.closedBall_isPositivelyInvariant_of_inner_nonpos`,
  `ODE.existsUnique_globalForwardODESol_of_inner_nonpos`.
* `ODE.euclideanDisk`, `ODE.euclideanDisk_def`, `ODE.mem_euclideanDisk_iff`,
  `ODE.isCompact_euclideanDisk`, `ODE.euclideanDisk_isPositivelyInvariant_of_dot_nonpos`,
  `ODE.existsUnique_globalForwardODESol_of_planar_dot_nonpos`.
* `ODE.hopfFamilyMatrix`, `ODE.hopfFamilyMatrix_trace`, `ODE.hopfFamilyMatrix_det`,
  `ODE.planarSource_linear_witnesses`, `ODE.planarHopf_family_witness`,
  `ODE.planarTrapping_cubic_witness`.

## References

* Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo, *Effects of
  Heterogeneity in Two-Cell Feedforward Networks*, arXiv:2602.12434 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped NNReal InnerProductSpace

namespace ODE

/-! ### 1. Planar Source Instability and Repulsion -/

section PlanarSourceInstability

private lemma prod_norm_sq_le_sum_sq (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  change (max |p.1| |p.2|) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2
  rcases max_cases |p.1| |p.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private lemma sum_sq_le_two_mul_prod_norm_sq (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 : |p.1| ≤ ‖p‖ := le_max_left _ _; have h2 : |p.2| ≤ ‖p‖ := le_max_right _ _
  nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2, norm_nonneg p]

private lemma prod_norm_eq_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (prodMatrixCLM M p) =
      M *ᵥ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm p := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma neg_prodMatrixCLM (M : Matrix (Fin 2) (Fin 2) ℝ) :
    -(prodMatrixCLM M) = prodMatrixCLM (-M) :=
  ContinuousLinearMap.ext fun p ↦ Prod.ext (by simp; ring) (by simp; ring)

private lemma det_neg_finTwo (M : Matrix (Fin 2) (Fin 2) ℝ) : (-M).det = M.det := by
  simp only [Matrix.det_fin_two, Matrix.neg_apply]; ring

private lemma trace_neg_finTwo (M : Matrix (Fin 2) (Fin 2) ℝ) : (-M).trace = -M.trace := by
  simp only [Matrix.trace_fin_two, Matrix.neg_apply]; ring

private lemma trace_transpose_mul_neg_finTwo (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ((-M)ᵀ * (-M)).trace = (Mᵀ * M).trace := by
  simp [trace_transpose_mul_self_finTwo]

private lemma abs_dotProduct_mulVec_le (Q : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℝ × ℝ) :
    |(ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm p ⬝ᵥ
        (Q *ᵥ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm q)| ≤
      (|Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1| + 1) * ‖p‖ * ‖q‖ := by
  have ht : ∀ a b c : ℝ, |a| ≤ ‖p‖ → |c| ≤ ‖q‖ → |a * (b * c)| ≤ |b| * ‖p‖ * ‖q‖ := by
    intro a b c ha hc; rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul ha hc (abs_nonneg c) (norm_nonneg p), abs_nonneg b]
  rw [show (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm p ⬝ᵥ
        (Q *ᵥ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm q) =
      p.1 * (Q 0 0 * q.1) + p.1 * (Q 0 1 * q.2) + p.2 * (Q 1 0 * q.1) + p.2 * (Q 1 1 * q.2) by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  have ha1 := abs_add_le (p.1 * (Q 0 0 * q.1) + p.1 * (Q 0 1 * q.2) + p.2 * (Q 1 0 * q.1))
    (p.2 * (Q 1 1 * q.2))
  nlinarith [ht p.1 (Q 0 0) q.1 (le_max_left _ _) (le_max_left _ _),
    ht p.1 (Q 0 1) q.2 (le_max_left _ _) (le_max_right _ _),
    ht p.2 (Q 1 0) q.1 (le_max_right _ _) (le_max_left _ _),
    ht p.2 (Q 1 1) q.2 (le_max_right _ _) (le_max_right _ _),
    abs_add_le (p.1 * (Q 0 0 * q.1) + p.1 * (Q 0 1 * q.2)) (p.2 * (Q 1 0 * q.1)),
    abs_add_le (p.1 * (Q 0 0 * q.1)) (p.1 * (Q 0 1 * q.2)), norm_nonneg p, norm_nonneg q]

private lemma continuousOn_planarQuadForm (Q : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : ℝ × ℝ)
    {x : ℝ → ℝ × ℝ} {s : Set ℝ} (hx : ContinuousOn x s) :
    ContinuousOn (fun r ↦ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x r - x₀) ⬝ᵥ
      (Q *ᵥ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x r - x₀))) s :=
  (show Continuous fun p : ℝ × ℝ ↦
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (p - x₀) ⬝ᵥ
        (Q *ᵥ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (p - x₀)) by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      ContinuousLinearEquiv.finTwoArrow_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; fun_prop).comp_continuousOn hx

private lemma source_quadForm_deriv {M : Matrix (Fin 2) (Fin 2) ℝ} {f : ℝ × ℝ → ℝ × ℝ}
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ} {t : ℝ} (hx : HasDerivWithinAt x (f (x t)) (Ici t) t) :
    let Q := planarHurwitzLyapunov (-M)
    let w : ℝ → Fin 2 → ℝ := fun s ↦ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x s - x₀)
    let e : Fin 2 → ℝ :=
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (f (x t) - prodMatrixCLM M (x t - x₀))
    HasDerivWithinAt (fun s ↦ w s ⬝ᵥ (Q *ᵥ w s))
      (2 * M.trace * M.det * ((x t - x₀).1 ^ 2 + (x t - x₀).2 ^ 2) + 2 * (e ⬝ᵥ (Q *ᵥ w t)))
      (Ici t) t := by
  intro Q w e
  have hw : HasDerivWithinAt w ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (f (x t)))
      (Ici t) t := by
    simpa only [w, Function.comp_def, ContinuousLinearEquiv.coe_coe] using
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt t
        (hx.sub_const x₀)
  refine (hasDerivWithinAt_dotProduct_mulVec_finTwo Q hw).congr_deriv ?_
  have hsplit : (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (f (x t)) = M *ᵥ w t + e := by
    rw [← prod_norm_eq_mulVec]; simp [e]
  have hQ_id : Q * M + Mᵀ * Q = (2 * M.trace * M.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hneg := planarHurwitzLyapunov_mul_add_transpose_mul (-M)
    change Q * (-M) + (-M)ᵀ * Q =
      (2 * (-M).trace * (-M).det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) at hneg
    rw [trace_neg_finTwo, det_neg_finTwo, Matrix.mul_neg, Matrix.transpose_neg,
      Matrix.neg_mul, ← neg_add, show 2 * -M.trace * M.det = -(2 * M.trace * M.det) by ring,
      neg_smul] at hneg
    exact neg_inj.mp hneg
  have hlin : (M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ (M *ᵥ w t)) =
      2 * M.trace * M.det * ((x t - x₀).1 ^ 2 + (x t - x₀).2 ^ 2) := by
    rw [show (M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ (M *ᵥ w t)) = w t ⬝ᵥ ((Q * M + Mᵀ * Q) *ᵥ w t)
      by simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]; ring, hQ_id]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, w]; ring
  have hsym : w t ⬝ᵥ (Q *ᵥ e) = e ⬝ᵥ (Q *ᵥ w t) := by
    have h01 : Q 0 1 = Q 1 0 := by
      simpa using congrFun (congrFun (planarHurwitzLyapunov_transpose (-M)) 1) 0
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]; ring
  rw [hsplit, add_dotProduct, Matrix.mulVec_add, dotProduct_add, hsym]; linarith

private lemma not_forall_mul_exp_le {v₀ μ a B : ℝ} (hv₀ : 0 < v₀) (hμ : 0 < μ)
    (h : ∀ t ≥ a, v₀ * Real.exp (μ * (t - a)) ≤ B) : False := by
  let t : ℝ := a + (max B 0 / v₀ + 1) / μ
  have ht : a ≤ t := le_add_of_nonneg_right (by positivity)
  have hmul : μ * (t - a) = max B 0 / v₀ + 1 := by
    dsimp [t]; field_simp [hμ.ne']; ring
  have hexp : 1 + (max B 0 / v₀ + 1) ≤ Real.exp (μ * (t - a)) := by
    rw [hmul]; linarith [Real.add_one_le_exp (max B 0 / v₀ + 1)]
  have hval : v₀ * (1 + (max B 0 / v₀ + 1)) = 2 * v₀ + max B 0 := by
    field_simp [hv₀.ne']; ring
  have hle := h t ht
  have hmul_le := mul_le_mul_of_nonneg_left hexp hv₀.le
  rw [hval] at hmul_le
  linarith [le_max_left B 0]

/-- **Time-reversal stability for planar sources**: if `f x₀ = 0` and `f` has Fréchet derivative
`prodMatrixCLM M` at `x₀` with `0 < M.trace` and `0 < M.det`, then `x₀` is locally asymptotically
stable for the time-reversed vector field `fun p ↦ -f p`. -/
theorem isLocallyAsymptoticallyStable_neg_of_hasFDerivAt_source {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (htr : 0 < M.trace) (hdet : 0 < M.det) :
    IsLocallyAsymptoticallyStable (fun p ↦ -f p) x₀ := by
  refine isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (M := -M)
    (by simp [hf0]) ?_ (by rw [trace_neg_finTwo]; linarith) (by rw [det_neg_finTwo]; exact hdet)
  rw [← neg_prodMatrixCLM]
  exact hf'.neg

/-- **Time-reversal stability for planar sources on `Fin 2 → ℝ`**: if `f x₀ = 0` and `f` has
Fréchet derivative `M.mulVecLin.toContinuousLinearMap` at `x₀` with `0 < M.trace` and
`0 < M.det`, then `x₀` is locally asymptotically stable for `fun p ↦ -f p`. -/
theorem isLocallyAsymptoticallyStable_neg_finTwo_of_hasFDerivAt_source
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀)
    (htr : 0 < M.trace) (hdet : 0 < M.det) :
    IsLocallyAsymptoticallyStable (fun p ↦ -f p) x₀ := by
  refine isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz (M := -M)
    (by simp [hf0]) ?_ (by rw [trace_neg_finTwo]; linarith) (by rw [det_neg_finTwo]; exact hdet)
  have hclm : -(M.mulVecLin.toContinuousLinearMap) = (-M).mulVecLin.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun p ↦ by simp
  rw [← hclm]
  exact hf'.neg

/-- **Planar source repulsion and ball exit**: if `f : ℝ × ℝ → ℝ × ℝ` has equilibrium `f x₀ = 0`
and Fréchet derivative `prodMatrixCLM M` at `x₀` with `0 < M.trace` and `0 < M.det`, then there
exists `δ > 0` such that every global forward ODE solution `x` with `x 0 ≠ x₀` and
`‖x 0 - x₀‖ < δ` exits `Metric.ball x₀ δ` at some `t > 0` (`δ ≤ ‖x t - x₀‖`), and therefore
does not converge to `x₀` as `t → +∞`. -/
theorem exists_exit_ball_of_hasFDerivAt_source {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (htr : 0 < M.trace) (hdet : 0 < M.det) :
    ∃ δ > (0 : ℝ), ∀ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol f univ (x 0) x →
      x 0 ≠ x₀ → ‖x 0 - x₀‖ < δ →
        (∃ t > (0 : ℝ), δ ≤ ‖x t - x₀‖) ∧ ¬ Tendsto x atTop (𝓝 x₀) := by
  let Q := planarHurwitzLyapunov (-M)
  have htrF : 0 ≤ (Mᵀ * M).trace := by rw [trace_transpose_mul_self_finTwo]; positivity
  let C : ℝ := M.det + (Mᵀ * M).trace
  have hC : 0 < C := by dsimp [C]; linarith
  let γ : ℝ := M.trace * M.det
  have hγ : 0 < γ := mul_pos htr hdet
  let B : ℝ := |Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1| + 1
  have hB : 0 < B := by positivity
  let η : ℝ := γ / (2 * B)
  let μ : ℝ := γ / C
  have hμ : 0 < μ := div_pos hγ hC
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hf'.isLittleO) (div_pos hγ (by positivity) : 0 < η))
  let δ : ℝ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  let V : (ℝ × ℝ) → ℝ := fun p ↦
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (p - x₀) ⬝ᵥ
      (Q *ᵥ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (p - x₀))
  have hV_low : ∀ p : ℝ × ℝ, M.det * ‖p - x₀‖ ^ 2 ≤ V p := fun p ↦ by
    have hl := planarHurwitzLyapunov_quadForm_lower (-M)
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (p - x₀))
    rw [det_neg_finTwo] at hl
    exact (mul_le_mul_of_nonneg_left (prod_norm_sq_le_sum_sq (p - x₀)) hdet.le).trans hl
  have hV_up : ∀ p : ℝ × ℝ, V p ≤ 2 * C * ‖p - x₀‖ ^ 2 := fun p ↦ by
    have hu := planarHurwitzLyapunov_quadForm_upper (-M)
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (p - x₀))
    rw [det_neg_finTwo, trace_transpose_mul_neg_finTwo] at hu
    simp only [ContinuousLinearEquiv.finTwoArrow_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hu
    exact hu.trans ((mul_le_mul_of_nonneg_left (sum_sq_le_two_mul_prod_norm_sq _) hC.le).trans_eq
      (by ring))
  have hV_zero : V x₀ = 0 := by simp [V]
  have hV_inc : ∀ p : ℝ × ℝ, ‖p - x₀‖ < ρ →
      μ * V p ≤ 2 * M.trace * M.det * ((p - x₀).1 ^ 2 + (p - x₀).2 ^ 2) +
        2 * ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (f p - prodMatrixCLM M (p - x₀)) ⬝ᵥ
          (Q *ᵥ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (p - x₀))) := fun p hp ↦ by
    have hrem : ‖f p - prodMatrixCLM M (p - x₀)‖ ≤ η * ‖p - x₀‖ := by
      simpa only [hf0, sub_zero] using hρ_ball (y := p) (by rwa [dist_eq_norm])
    have h1 := (abs_le.mp (abs_dotProduct_mulVec_le Q (f p - prodMatrixCLM M (p - x₀)) (p - x₀))).1
    have h2 : 2 * (B * (η * ‖p - x₀‖) * ‖p - x₀‖) = γ * ‖p - x₀‖ ^ 2 := by
      dsimp [η]; field_simp [hB.ne']
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrem hB.le) (norm_nonneg (p - x₀))
    have h4 : V p / C ≤ (p - x₀).1 ^ 2 + (p - x₀).2 ^ 2 := by
      have hu := planarHurwitzLyapunov_quadForm_upper (-M)
        ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (p - x₀))
      rw [det_neg_finTwo, trace_transpose_mul_neg_finTwo] at hu
      exact (div_le_iff₀ hC).mpr (by rw [mul_comm]; exact hu)
    have h5 : μ * V p ≤ γ * ((p - x₀).1 ^ 2 + (p - x₀).2 ^ 2) :=
      (by dsimp [μ]; ring : μ * V p = γ * (V p / C)).trans_le
        (mul_le_mul_of_nonneg_left h4 hγ.le)
    nlinarith [mul_le_mul_of_nonneg_left (prod_norm_sq_le_sum_sq (p - x₀)) hγ.le,
      show 2 * M.trace * M.det = 2 * γ by dsimp [γ]; ring]
  have hV_growth : ∀ {x : ℝ → ℝ × ℝ} {a b : ℝ}, IsGlobalForwardODESol f univ (x 0) x →
      0 ≤ a → a ≤ b → (∀ s ∈ Icc a b, ‖x s - x₀‖ < ρ) →
      V (x a) * Real.exp (μ * (b - a)) ≤ V (x b) := by
    intro x a b hx ha hab hball
    have hsub : Icc a b ⊆ Ici 0 := fun s hs ↦ ha.trans hs.1
    have hneg := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun r ↦ -V (x r))
      (lam := -μ) (continuousOn_planarQuadForm Q x₀ (hx.continuousOn.mono hsub)).neg
      (fun s hs ↦ (source_quadForm_deriv (M := M) (x₀ := x₀)
        (hx.hasDerivWithinAt_Ici (ha.trans hs.1))).neg)
      (fun s hs ↦ by
        have hs_in : ‖x s - x₀‖ < ρ := hball s (Ico_subset_Icc_self hs)
        have hinc := hV_inc (x s) hs_in
        dsimp only
        rw [neg_neg]
        linarith)
      ⟨hab, le_rfl⟩
    simp only [neg_mul, neg_neg] at hneg
    linarith
  refine ⟨δ, hδ, fun x hx hx0 hinit ↦ ?_⟩
  have hV0_pos : 0 < V (x 0) :=
    (mul_pos hdet (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx0)))).trans_le (hV_low (x 0))
  have hexit : ∃ t > (0 : ℝ), δ ≤ ‖x t - x₀‖ := by
    by_contra hnot; push Not at hnot
    have hstay : ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < δ := fun t ht ↦
      ht.eq_or_lt.elim (fun h ↦ h ▸ hinit) (hnot t)
    exact not_forall_mul_exp_le (a := 0) (B := 2 * C * δ ^ 2) hV0_pos hμ fun t ht ↦ by
      have hg := hV_growth hx le_rfl ht fun s hs ↦ (hstay s hs.1).trans (half_lt_self hρ)
      have hup : V (x t) ≤ 2 * C * δ ^ 2 :=
        (hV_up (x t)).trans (mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [norm_nonneg (x t - x₀)]) (hstay t ht).le) (by positivity))
      exact hg.trans hup
  have hne : ∀ t ≥ (0 : ℝ), x t ≠ x₀ := by
    intro t ht hxt
    have ht_pos : 0 < t := ht.lt_of_ne (fun h ↦ hx0 (h ▸ hxt))
    let S : Set ℝ := {s ∈ Icc 0 t | δ ≤ ‖x s - x₀‖}
    by_cases hS : S.Nonempty
    · have hS_closed : IsClosed S :=
        ((hx.continuousOn.mono Icc_subset_Ici_self).sub
          continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let t₂ : ℝ := sSup S
      have ht₂_mem : t₂ ∈ S := hS_closed.csSup_mem hS ⟨t, fun _ hs ↦ hs.1.2⟩
      have ht₂_lt : t₂ < t := lt_of_le_of_ne ht₂_mem.1.2 fun h ↦ by
        have hle := ht₂_mem.2; rw [h, hxt, sub_self, norm_zero] at hle; linarith
      have hlt_after : ∀ s ∈ Ioc t₂ t, ‖x s - x₀‖ < δ := fun s hs ↦ by
        by_contra hge; push Not at hge
        exact not_le_of_gt hs.1
          (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩ ⟨⟨ht₂_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩)
      have ht₂_le : ‖x t₂ - x₀‖ ≤ δ := by
        have hcont : ContinuousWithinAt (fun s ↦ ‖x s - x₀‖) (Ioc t₂ t) t₂ :=
          (((hx.continuousOn t₂ ht₂_mem.1.1).sub continuousWithinAt_const).norm).mono
            (fun s hs ↦ ht₂_mem.1.1.trans hs.1.le)
        have hne_flt : (𝓝[Ioc t₂ t] t₂).NeBot := by
          rw [nhdsWithin_Ioc_eq_nhdsGT ht₂_lt]; infer_instance
        exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_after s hs).le)
      have hrho : ∀ s ∈ Icc t₂ t, ‖x s - x₀‖ < ρ := fun s hs ↦
        (hs.1.eq_or_lt.elim (fun h ↦ h ▸ ht₂_le) fun hgt ↦ (hlt_after s ⟨hgt, hs.2⟩).le).trans_lt
          (half_lt_self hρ)
      have hg := hV_growth hx ht₂_mem.1.1 ht₂_lt.le hrho
      have hVt₂_pos : 0 < V (x t₂) :=
        (mul_pos hdet (sq_pos_of_pos (hδ.trans_le ht₂_mem.2))).trans_le (hV_low (x t₂))
      have hVt_zero : V (x t) = 0 := by rw [hxt, hV_zero]
      nlinarith [Real.exp_pos (μ * (t - t₂))]
    · have hrho : ∀ s ∈ Icc 0 t, ‖x s - x₀‖ < ρ := fun s hs ↦ by
        have hlt : ‖x s - x₀‖ < δ := by
          by_contra hge; push Not at hge; exact hS ⟨s, hs, hge⟩
        exact hlt.trans (half_lt_self hρ)
      have hg := hV_growth hx le_rfl ht hrho
      have hVt_zero : V (x t) = 0 := by rw [hxt, hV_zero]
      nlinarith [Real.exp_pos (μ * (t - 0))]
  refine ⟨hexit, fun hlim ↦ ?_⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds x₀ hδ))
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right _ _
  have hVT_pos : 0 < V (x T) :=
    (mul_pos hdet (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne T hT_nonneg))))).trans_le
      (hV_low (x T))
  have hstay_T : ∀ t ≥ T, ‖x t - x₀‖ < δ := fun t ht ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using hT₀ t ((le_max_left T₀ 0).trans ht)
  exact not_forall_mul_exp_le (a := T) (B := 2 * C * δ ^ 2) hVT_pos hμ fun t ht ↦ by
    have hg := hV_growth hx hT_nonneg ht fun s hs ↦
      (hstay_T s hs.1).trans (half_lt_self hρ)
    have hup : V (x t) ≤ 2 * C * δ ^ 2 :=
      (hV_up (x t)).trans (mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [norm_nonneg (x t - x₀)]) (hstay_T t ht).le) (by positivity))
    exact hg.trans hup

/-- **Planar source instability theorem (locally Lipschitz form)**: if `f : ℝ × ℝ → ℝ × ℝ`
satisfies `f x₀ = 0`, is locally Lipschitz near `x₀`, and has Fréchet derivative
`prodMatrixCLM M` at `x₀` with `0 < M.trace` and `0 < M.det`, then `x₀` is not Lyapunov
stable. -/
theorem not_isLyapunovStable_of_hasFDerivAt_source_of_locallyLipschitz {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (htr : 0 < M.trace) (hdet : 0 < M.det) : ¬ IsLyapunovStable f x₀ := by
  intro hstab
  obtain ⟨δ_exit, hδ_exit, hexit⟩ := exists_exit_ball_of_hasFDerivAt_source hf0 hf' htr hdet
  obtain ⟨U, hU, K, hK⟩ := hlip
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min (δ_exit / 2) (R / 2)
  have hε : 0 < ε := lt_min (half_pos hδ_exit) (half_pos hR)
  have hε_lt_exit : ε < δ_exit := (min_le_left _ _).trans_lt (half_lt_self hδ_exit)
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 ε hε
  let s : ℝ := min (δ / 2) (ε / 2)
  have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  let y₀ : ℝ × ℝ := x₀ + (s, 0)
  have hy₀_norm : ‖y₀ - x₀‖ = s := by
    rw [show y₀ - x₀ = (s, 0) by dsimp [y₀]; simp]
    change max |s| |(0 : ℝ)| = s
    rw [abs_of_pos hs, abs_zero, max_eq_left hs.le]
  have hy₀_ne : y₀ ≠ x₀ := by
    intro h; rw [h, sub_self, norm_zero] at hy₀_norm; linarith
  obtain ⟨x, hx_sol, hx_ball⟩ := exists_globalForwardODESol_of_compact_trap
    isOpen_ball (fun z hz ↦ ⟨K, ball x₀ R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz),
      hK.mono hR_sub⟩) (isCompact_closedBall x₀ ε)
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR)))
    (by rw [mem_closedBall, dist_eq_norm, hy₀_norm]
        exact (min_le_right _ _).trans (half_le_self hε.le))
    (fun T hT x hx t ht ↦ by
      have hlt := hδ_stab T hT x (by rw [hx.apply_zero]; exact hx.mono_domain (subset_univ _))
        (by rw [hx.apply_zero, hy₀_norm]
            exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht
      rw [mem_closedBall, dist_eq_norm]; exact hlt.le)
  have hx_univ : IsGlobalForwardODESol f univ (x 0) x := by
    rw [hx_sol.apply_zero]; exact hx_sol.mono_domain (subset_univ _)
  have hx0_lt : ‖x 0 - x₀‖ < δ_exit := by
    rw [hx_sol.apply_zero, hy₀_norm]
    exact ((min_le_right _ _).trans (half_le_self hε.le)).trans_lt hε_lt_exit
  obtain ⟨⟨t, _, ht_exit⟩, _⟩ := hexit x hx_univ (by rw [hx_sol.apply_zero]; exact hy₀_ne) hx0_lt
  have hle : ‖x t - x₀‖ ≤ ε := by
    simpa [mem_closedBall, dist_eq_norm] using hx_ball t (le_of_lt ‹0 < t›)
  linarith

/-- **Planar source instability theorem (`C¹` form)**: if `f : ℝ × ℝ → ℝ × ℝ` satisfies
`f x₀ = 0`, `ContDiffAt ℝ 1 f x₀`, `HasFDerivAt f (prodMatrixCLM M) x₀`, `0 < M.trace`, and
`0 < M.det`, then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_contDiffAt_source {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (htr : 0 < M.trace) (hdet : 0 < M.det) : ¬ IsLyapunovStable f x₀ :=
  let ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  not_isLyapunovStable_of_hasFDerivAt_source_of_locallyLipschitz hf0 ⟨U, hU, K, hK⟩ hf' htr hdet

/-- **Planar source instability theorem on `Fin 2 → ℝ`**: if `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)`
satisfies `f x₀ = 0`, `ContDiffAt ℝ 1 f x₀`, `HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀`,
`0 < M.trace`, and `0 < M.det`, then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_finTwo_of_contDiffAt_source {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀)
    (htr : 0 < M.trace) (hdet : 0 < M.det) : ¬ IsLyapunovStable f x₀ := fun hstab ↦ by
  let e : (Fin 2 → ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ e (f (e.symm p))
  have hf_at : ContDiffAt ℝ 1 f (e.symm (e x₀)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hf_c1
  have hf'_at : HasFDerivAt f M.mulVecLin.toContinuousLinearMap (e.symm (e x₀)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hf'
  have hg' : HasFDerivAt g (prodMatrixCLM M) (e x₀) := by
    have hcomp := e.hasFDerivAt.comp (e x₀) (hf'_at.comp (e x₀) e.symm.hasFDerivAt)
    have hclm : prodMatrixCLM M = (e : (Fin 2 → ℝ) →L[ℝ] (ℝ × ℝ)).comp
        (M.mulVecLin.toContinuousLinearMap.comp (e.symm : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ))) := by
      refine ContinuousLinearMap.ext fun p ↦ ?_
      ext <;> [simpa [e] using congrFun (prod_norm_eq_mulVec M p) 0;
               simpa [e] using congrFun (prod_norm_eq_mulVec M p) 1]
    rw [hclm]; exact hcomp
  exact not_isLyapunovStable_of_contDiffAt_source
    (by simp [g, hf0] : g (e x₀) = 0)
    (e.contDiff.contDiffAt.comp _ (hf_at.comp _ e.symm.contDiff.contDiffAt))
    hg' htr hdet <| (isLyapunovStable_conj_iff e f x₀).mpr hstab

end PlanarSourceInstability

/-! ### 2. Planar Hopf Eigenvalue Crossing -/

section PlanarHopfCrossing

private lemma charpoly_finTwo_eval_eq_zero_iff_roots (M : Matrix (Fin 2) (Fin 2) ℝ) {μ₁ μ₂ : ℂ}
    (hsum : μ₁ + μ₂ = (M.trace : ℂ)) (hprod : μ₁ * μ₂ = (M.det : ℂ)) (μ : ℂ) :
    (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = μ₁ ∨ μ = μ₂ := by
  rw [isPlanarCharRoot_iff_charpoly, isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two,
    show μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = (μ - μ₁) * (μ - μ₂) by
      rw [← hsum, ← hprod]; ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Complex conjugate eigenvalues for `2 × 2` real matrices**: whenever
`M.trace ^ 2 < 4 * M.det`, the characteristic polynomial of `M` over `ℂ` has the two non-real
complex conjugate roots `M.trace / 2 ± i * √(M.det - M.trace ^ 2 / 4)`. -/
theorem charpoly_finTwo_complexConjugate {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : M.trace ^ 2 < 4 * M.det) :
    let ω : ℝ := Real.sqrt (M.det - M.trace ^ 2 / 4)
    let μ₁ : ℂ := ⟨M.trace / 2, ω⟩
    let μ₂ : ℂ := ⟨M.trace / 2, -ω⟩
    0 < ω ∧ μ₁.im ≠ 0 ∧ μ₂.im ≠ 0 ∧ μ₂ = starRingEnd ℂ μ₁ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = μ₁ ∨ μ = μ₂ := by
  intro ω μ₁ μ₂
  have hω_sq : ω ^ 2 = M.det - M.trace ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith)
  refine ⟨hω_pos, hω_pos.ne', neg_ne_zero.mpr hω_pos.ne',
    by apply Complex.ext <;> simp [μ₁, μ₂],
    charpoly_finTwo_eval_eq_zero_iff_roots M (by apply Complex.ext <;> simp [μ₁, μ₂])
      (by apply Complex.ext
          · simp only [Complex.mul_re, Complex.ofReal_re, μ₁, μ₂]; linarith [hω_sq]
          · simp only [Complex.mul_im, Complex.ofReal_im, μ₁, μ₂]; ring)⟩

/-- **Purely imaginary spectrum at zero trace**: if `M : Matrix (Fin 2) (Fin 2) ℝ` satisfies
`M.trace = 0` and `0 < M.det`, then `0 < √M.det` and the complex roots of `M`'s characteristic
polynomial are precisely `± i √M.det`. -/
theorem charpoly_finTwo_purelyImaginary_of_trace_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace = 0) (hdet : 0 < M.det) :
    0 < Real.sqrt M.det ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ⟨0, Real.sqrt M.det⟩ ∨ μ = ⟨0, -Real.sqrt M.det⟩ := by
  have h := charpoly_finTwo_complexConjugate (M := M) (by rw [htr]; nlinarith)
  simp only [htr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero] at h
  exact ⟨h.1, h.2.2.2.2⟩

/-- **Planar Hopf eigenvalue crossing**: for a family `M : ℝ → Matrix (Fin 2) (Fin 2) ℝ` continuous
at `σ₀` with `(M σ₀).trace = 0`, `0 < (M σ₀).det`, and `HasDerivAt (fun s ↦ (M s).trace) d σ₀`
(`d ≠ 0`), there exists `δ > 0` such that on `(σ₀ - δ, σ₀ + δ)`:
1. `4 * (M s).det > (M s).trace ^ 2`, so `M s` has simple non-real conjugate eigenvalues
   `⟨(M s).trace / 2, ±√((M s).det - (M s).trace ^ 2 / 4)⟩`;
2. the eigenvalue real part `(M s).trace / 2` vanishes at `σ₀`, has nonzero derivative `d / 2` at
   `σ₀`, and strictly changes sign across `σ₀`: `(s - σ₀) * d * (M s).trace > 0` for
   `s ∈ (σ₀ - δ, σ₀ + δ) \ {σ₀}`. -/
theorem planar_hopf_eigenvalue_crossing {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {σ₀ d : ℝ}
    (htr0 : (M σ₀).trace = 0) (hdet0 : 0 < (M σ₀).det)
    (hcont : ContinuousAt M σ₀) (hderiv : HasDerivAt (fun s ↦ (M s).trace) d σ₀)
    (hd : d ≠ 0) :
    ∃ δ > (0 : ℝ),
      (M σ₀).trace / 2 = 0 ∧
      HasDerivAt (fun s ↦ (M s).trace / 2) (d / 2) σ₀ ∧
      d / 2 ≠ 0 ∧
      (∀ s ∈ Ioo (σ₀ - δ) (σ₀ + δ),
        (M s).trace ^ 2 < 4 * (M s).det ∧
        let ω : ℝ := Real.sqrt ((M s).det - (M s).trace ^ 2 / 4)
        0 < ω ∧
        ∀ μ : ℂ, ((M s).map Complex.ofReal).charpoly.eval μ = 0 ↔
          μ = ⟨(M s).trace / 2, ω⟩ ∨ μ = ⟨(M s).trace / 2, -ω⟩) ∧
      ∀ s ∈ Ioo (σ₀ - δ) (σ₀ + δ) \ {σ₀}, 0 < (s - σ₀) * d * (M s).trace := by
  have hc : ∀ i j : Fin 2, Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have htr_cont : ContinuousAt (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.trace) (M σ₀) := by
    simp only [Matrix.trace_fin_two]
    exact ((hc 0 0).add (hc 1 1)).continuousAt
  have hdet_cont : ContinuousAt (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.det) (M σ₀) := by
    simp only [Matrix.det_fin_two]
    exact (((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).continuousAt
  have hdisc_cont : ContinuousAt (fun s ↦ 4 * (M s).det - (M s).trace ^ 2) σ₀ :=
    ((continuousAt_const.mul (hdet_cont.comp hcont)).sub ((htr_cont.comp hcont).pow 2))
  have hdisc0 : 0 < 4 * (M σ₀).det - (M σ₀).trace ^ 2 := by rw [htr0]; linarith
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (hdisc_cont.eventually (Ioi_mem_nhds hdisc0))
  have hslope : Tendsto (fun s ↦ d * slope (fun r ↦ (M r).trace) σ₀ s) (𝓝[≠] σ₀) (𝓝 (d * d)) :=
    tendsto_const_nhds.mul (hasDerivAt_iff_tendsto_slope.mp hderiv)
  have hd2_pos : 0 < d * d := mul_self_pos.mpr hd
  have hev_sign : ∀ᶠ s in 𝓝[≠] σ₀, 0 < d * slope (fun r ↦ (M r).trace) σ₀ s :=
    hslope.eventually (Ioi_mem_nhds hd2_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_sign
  obtain ⟨δ₂, hδ₂, hball₂⟩ := hev_sign
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, by rw [htr0, zero_div], hderiv.div_const 2,
    div_ne_zero hd two_ne_zero, fun s hs ↦ ?_, fun s ⟨hs, hsne⟩ ↦ ?_⟩
  · have hs_dist : dist s σ₀ < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, min_le_left δ₁ δ₂], by linarith [hs.2, min_le_left δ₁ δ₂]⟩
    have hdisc_s : (M s).trace ^ 2 < 4 * (M s).det := by
      have hmem := mem_Ioi.mp (hball₁ hs_dist); linarith
    have hc' := charpoly_finTwo_complexConjugate hdisc_s
    exact ⟨hdisc_s, hc'.1, hc'.2.2.2.2⟩
  · have hs_dist : dist s σ₀ < δ₂ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, min_le_right δ₁ δ₂], by linarith [hs.2, min_le_right δ₁ δ₂]⟩
    have hpos_slope : 0 < d * (((M s).trace - (M σ₀).trace) / (s - σ₀)) := by
      simpa [slope_def_field] using hball₂ hs_dist hsne
    rw [htr0, sub_zero] at hpos_slope
    have hsq_pos : 0 < (s - σ₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hsne)
    have hmul_pos := mul_pos hsq_pos hpos_slope
    have heq : (s - σ₀) ^ 2 * (d * ((M s).trace / (s - σ₀))) = (s - σ₀) * d * (M s).trace := by
      field_simp [sub_ne_zero.mpr hsne]
    rwa [heq] at hmul_pos

/-- **Hopf stability-switch corollary**: for a parameterized $C^1$ planar vector field
`f : ℝ → ℝ × ℝ → ℝ × ℝ` with equilibrium `f s x₀ = 0` and linearization `prodMatrixCLM (M s)`
satisfying the Hopf crossing hypotheses at `σ₀`, there exists `δ > 0` such that on
`(σ₀ - δ, σ₀ + δ)`, `x₀` is locally asymptotically stable whenever `(s - σ₀) * d < 0` and
not Lyapunov stable whenever `0 < (s - σ₀) * d`. -/
theorem planar_hopf_stability_switch {f : ℝ → ℝ × ℝ → ℝ × ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {x₀ : ℝ × ℝ} {σ₀ d : ℝ}
    (hf0 : ∀ s, f s x₀ = 0) (hf_c1 : ∀ s, ContDiffAt ℝ 1 (f s) x₀)
    (hf' : ∀ s, HasFDerivAt (f s) (prodMatrixCLM (M s)) x₀)
    (htr0 : (M σ₀).trace = 0) (hdet0 : 0 < (M σ₀).det)
    (hcont : ContinuousAt M σ₀) (hderiv : HasDerivAt (fun s ↦ (M s).trace) d σ₀)
    (hd : d ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (σ₀ - δ) (σ₀ + δ),
      ((s - σ₀) * d < 0 → IsLocallyAsymptoticallyStable (f s) x₀) ∧
      (0 < (s - σ₀) * d → ¬ IsLyapunovStable (f s) x₀) := by
  obtain ⟨δ, hδ, _, _, _, hspec, hsign⟩ :=
    planar_hopf_eigenvalue_crossing htr0 hdet0 hcont hderiv hd
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hdet_s : 0 < (M s).det := by nlinarith [(hspec s hs).1, sq_nonneg (M s).trace]
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · have hsne : s ≠ σ₀ := fun heq ↦ by rw [heq, sub_self, zero_mul] at hneg; exact lt_irrefl 0 hneg
    have htr_neg : (M s).trace < 0 := by
      have hp := hsign s ⟨hs, hsne⟩
      nlinarith
    exact isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (hf0 s) (hf' s) htr_neg hdet_s
  · have hsne : s ≠ σ₀ := fun heq ↦ by rw [heq, sub_self, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have htr_pos : 0 < (M s).trace := by
      have hp := hsign s ⟨hs, hsne⟩
      nlinarith
    exact not_isLyapunovStable_of_contDiffAt_source (hf0 s) (hf_c1 s) (hf' s) htr_pos hdet_s

end PlanarHopfCrossing

/-! ### 3. Inward Radial Trapping and Global Forward ODE Existence -/

section InwardRadialTrapping

private lemma exists_last_nonpos_sq_sub {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {t B : ℝ} (ht : 0 ≤ t) (hx : ContinuousOn x (Icc 0 t))
    (h0 : ‖x 0‖ ^ 2 - B ^ 2 ≤ 0) (hgt : 0 < ‖x t‖ ^ 2 - B ^ 2) :
    ∃ tstar ∈ Ico 0 t, ‖x tstar‖ ^ 2 - B ^ 2 = 0 ∧ ∀ s ∈ Ioc tstar t, 0 < ‖x s‖ ^ 2 - B ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ ‖x s‖ ^ 2 - B ^ 2
  have hg : ContinuousOn g (Icc 0 t) := (hx.norm.pow 2).sub continuousOn_const
  let S : Set ℝ := {s ∈ Icc 0 t | g s ≤ 0}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, h0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hpos : ∀ s ∈ Ioc tstar t, 0 < g s := fun s hs ↦ by
    by_contra hnot; push Not at hnot
    exact not_le_of_gt hs.1 (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hnot⟩)
  have hge : 0 ≤ g tstar := by
    have hcont : ContinuousWithinAt g (Ioc tstar t) tstar :=
      (hg tstar hmem.1).mono (fun _ hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩)
    have hne : (𝓝[Ioc tstar t] tstar).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hpos s hs).le)
  exact ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hmem.2 hge, hpos⟩

/-- **Inward radial norm bound on `[0, T]`**: on a real inner product space `E`, if `0 ≤ R` and
`⟪z, v z⟫_ℝ ≤ 0` whenever `R < ‖z‖`, then every local forward ODE solution `x` on `[0, T]`
starting at `x₀` satisfies `‖x t‖ ≤ max R ‖x₀‖` for all `t ∈ [0, T]`. -/
theorem norm_le_of_isLocalForwardODESol_of_inner_nonpos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E → E} {Ω : Set E} {x₀ : E} {T R : ℝ} {x : ℝ → E}
    (hR : 0 ≤ R) (hin : ∀ z : E, R < ‖z‖ → ⟪z, v z⟫_ℝ ≤ 0)
    (hx : IsLocalForwardODESol v Ω x₀ T x) :
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ max R ‖x₀‖ := by
  let B : ℝ := max R ‖x₀‖
  have hB : 0 ≤ B := le_trans hR (le_max_left _ _)
  intro t ht
  by_contra hnot; push Not at hnot
  have h0 : ‖x 0‖ ^ 2 - B ^ 2 ≤ 0 := by
    rw [hx.apply_zero]
    have hle : ‖x₀‖ ≤ B := le_max_right R ‖x₀‖
    nlinarith [norm_nonneg x₀]
  have hgt : 0 < ‖x t‖ ^ 2 - B ^ 2 := by
    nlinarith [norm_nonneg (x t)]
  obtain ⟨tstar, htstar, hstar_eq, hstar_pos⟩ := exists_last_nonpos_sq_sub ht.1
    (hx.continuousOn.mono (Icc_subset_Icc_right ht.2)) h0 hgt
  let g : ℝ → ℝ := fun s ↦ ‖x s‖ ^ 2 - B ^ 2
  have hg_cont : ContinuousOn g (Icc tstar t) :=
    ((hx.continuousOn.mono (Icc_subset_Icc htstar.1 ht.2)).norm.pow 2).sub
      continuousOn_const
  have hg_deriv : ∀ s ∈ interior (Icc tstar t),
      HasDerivWithinAt g (2 * ⟪x s, v (x s)⟫_ℝ) (interior (Icc tstar t)) s := fun s hs ↦ by
    rw [interior_Icc] at hs
    have hs_oo : s ∈ Ioo 0 T := ⟨htstar.1.trans_lt hs.1, hs.2.trans_le ht.2⟩
    have hxd := hx.hasDerivAt hs_oo
    have hsq : HasDerivAt (fun u ↦ ‖x u‖ ^ 2) (2 * ⟪x s, v (x s)⟫_ℝ) s := by
      have hin_d := hxd.inner ℝ hxd
      simp only [real_inner_self_eq_norm_sq] at hin_d
      exact hin_d.congr_deriv (by rw [real_inner_comm (v (x s)) (x s), two_mul])
    exact (hsq.sub_const (B ^ 2)).hasDerivWithinAt
  have hg_nonpos : ∀ s ∈ interior (Icc tstar t), 2 * ⟪x s, v (x s)⟫_ℝ ≤ 0 := fun s hs ↦ by
    rw [interior_Icc] at hs
    have hpos_s : 0 < ‖x s‖ ^ 2 - B ^ 2 := hstar_pos s ⟨hs.1, hs.2.le⟩
    have hnorm_gt : R < ‖x s‖ := by
      have hB_lt : B < ‖x s‖ := by nlinarith [norm_nonneg (x s)]
      exact (le_max_left R ‖x₀‖).trans_lt hB_lt
    linarith [hin (x s) hnorm_gt]
  have hanti :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc tstar t) hg_cont hg_deriv hg_nonpos
  have hle := hanti (left_mem_Icc.mpr htstar.2.le) (right_mem_Icc.mpr htstar.2.le) htstar.2.le
  change g t ≤ g tstar at hle
  linarith

/-- **Positive invariance of closed balls under inward radial vector fields**: on a real inner
product space `E`, if `0 ≤ R` and `⟪x, v x⟫_ℝ ≤ 0` whenever `R < ‖x‖`, then
`Metric.closedBall 0 R` is positively invariant for `v`. -/
theorem closedBall_isPositivelyInvariant_of_inner_nonpos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E → E} {R : ℝ} (hR : 0 ≤ R) (hin : ∀ x : E, R < ‖x‖ → ⟪x, v x⟫_ℝ ≤ 0) :
    IsPositivelyInvariant v (closedBall 0 R) := by
  intro x hx hx0 t ht
  rw [mem_closedBall_zero_iff] at hx0 ⊢
  have hle :=
    norm_le_of_isLocalForwardODESol_of_inner_nonpos hR hin (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩
  rwa [max_eq_left hx0] at hle

/-- **Global forward ODE existence and uniqueness under inward radial trapping**: on a
finite-dimensional real inner product space `E`, if `v : E → E` is locally Lipschitz on `Set.univ`,
`0 ≤ R`, and `⟪x, v x⟫_ℝ ≤ 0` whenever `R < ‖x‖`, then for every initial state `x₀ : E` there
exists a unique global forward ODE solution `x` on `[0, ∞)`, and `‖x t‖ ≤ max R ‖x₀‖` for all
`t ≥ 0`. -/
theorem existsUnique_globalForwardODESol_of_inner_nonpos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {v : E → E} {R : ℝ} (hv : LocallyLipschitzOn univ v) (hR : 0 ≤ R)
    (hin : ∀ x : E, R < ‖x‖ → ⟪x, v x⟫_ℝ ≤ 0) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalForwardODESol v univ x₀ x ∧ (∀ t ≥ 0, ‖x t‖ ≤ max R ‖x₀‖) ∧
      ∀ y : ℝ → E, IsGlobalForwardODESol v univ x₀ y → EqOn y x (Ici 0) := by
  let B : ℝ := max R ‖x₀‖
  have hB : 0 ≤ B := le_trans hR (le_max_left _ _)
  obtain ⟨x, hx, hxK, huniq⟩ := existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ hv (isCompact_closedBall (0 : E) B) (subset_univ _)
    (by rw [mem_closedBall_zero_iff]; exact le_max_right R ‖x₀‖)
    (fun T _ x hx t ht ↦ by
      rw [mem_closedBall_zero_iff]
      exact norm_le_of_isLocalForwardODESol_of_inner_nonpos hR hin hx t ht)
  exact ⟨x, hx, fun t ht ↦ mem_closedBall_zero_iff.mp (hxK t ht), huniq⟩

private noncomputable def prodEuclidCLE : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

private lemma prodEuclidCLE_apply_zero (p : ℝ × ℝ) : prodEuclidCLE p 0 = p.1 := rfl

private lemma prodEuclidCLE_apply_one (p : ℝ × ℝ) : prodEuclidCLE p 1 = p.2 := rfl

private lemma prodEuclidCLE_symm_apply (z : EuclideanSpace ℝ (Fin 2)) :
    prodEuclidCLE.symm z = (z 0, z 1) := rfl

private lemma prodEuclidCLE_norm_sq (p : ℝ × ℝ) :
    ‖prodEuclidCLE p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [prodEuclidCLE_apply_zero, prodEuclidCLE_apply_one]

private lemma prodEuclidCLE_inner (p q : ℝ × ℝ) :
    ⟪prodEuclidCLE p, prodEuclidCLE q⟫_ℝ = p.1 * q.1 + p.2 * q.2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [prodEuclidCLE_apply_zero, prodEuclidCLE_apply_one, RCLike.inner_apply, mul_comm]

private lemma isGlobalForwardODESol_conj_prodEuclid {v : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsGlobalForwardODESol (fun z ↦ prodEuclidCLE (v (prodEuclidCLE.symm z))) univ
      (prodEuclidCLE x₀) y ↔
      IsGlobalForwardODESol v univ x₀ (fun t ↦ prodEuclidCLE.symm (y t)) := by
  constructor
  · intro hy
    refine ⟨by simp [hy.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using
      prodEuclidCLE.symm.hasFDerivAt.comp_hasDerivWithinAt t (hy.hasDerivWithinAt ht)
  · intro hx
    refine ⟨by simpa using congrArg prodEuclidCLE hx.apply_zero,
      fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using
      prodEuclidCLE.hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)

/-- The closed planar **Euclidean disk** `{p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2}` of radius `R`
in `ℝ × ℝ`. -/
def euclideanDisk (R : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2}

/-- Defining equality for `ODE.euclideanDisk`. -/
theorem euclideanDisk_def (R : ℝ) :
    euclideanDisk R = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} := rfl

@[simp, grind =]
theorem mem_euclideanDisk_iff {R : ℝ} {p : ℝ × ℝ} :
    p ∈ euclideanDisk R ↔ p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 := Iff.rfl

/-- Every planar Euclidean disk `ODE.euclideanDisk R` is compact in `ℝ × ℝ`. -/
theorem isCompact_euclideanDisk (R : ℝ) : IsCompact (euclideanDisk R) := by
  have hclosed : IsClosed (euclideanDisk R) := by
    rw [euclideanDisk_def]
    exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hsub : euclideanDisk R ⊆ closedBall (0 : ℝ × ℝ) |R| := fun p hp ↦ by
    rw [mem_euclideanDisk_iff] at hp
    rw [mem_closedBall_zero_iff]
    change max |p.1| |p.2| ≤ |R|
    have h1 : |p.1| ≤ |R| :=
      le_of_sq_le_sq (by rw [sq_abs, sq_abs]; nlinarith [sq_nonneg p.2]) (abs_nonneg R)
    have h2 : |p.2| ≤ |R| :=
      le_of_sq_le_sq (by rw [sq_abs, sq_abs]; nlinarith [sq_nonneg p.1]) (abs_nonneg R)
    exact max_le h1 h2
  exact (isCompact_closedBall (0 : ℝ × ℝ) |R|).of_isClosed_subset hclosed hsub

/-- **Positive invariance of planar Euclidean disks**: if `0 ≤ R` and
`p.1 * (v p).1 + p.2 * (v p).2 ≤ 0` whenever `R ^ 2 < p.1 ^ 2 + p.2 ^ 2`, then
`ODE.euclideanDisk R` is positively invariant for `v : ℝ × ℝ → ℝ × ℝ`. -/
theorem euclideanDisk_isPositivelyInvariant_of_dot_nonpos {v : ℝ × ℝ → ℝ × ℝ} {R : ℝ}
    (hR : 0 ≤ R)
    (hin : ∀ p : ℝ × ℝ, R ^ 2 < p.1 ^ 2 + p.2 ^ 2 → p.1 * (v p).1 + p.2 * (v p).2 ≤ 0) :
    IsPositivelyInvariant v (euclideanDisk R) := by
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ prodEuclidCLE (v (prodEuclidCLE.symm z))
  have hw_in : ∀ z : EuclideanSpace ℝ (Fin 2), R < ‖z‖ → ⟪z, w z⟫_ℝ ≤ 0 := fun z hz ↦ by
    have hz_sq : R ^ 2 < (prodEuclidCLE.symm z).1 ^ 2 + (prodEuclidCLE.symm z).2 ^ 2 := by
      rw [← prodEuclidCLE_norm_sq, ContinuousLinearEquiv.apply_symm_apply]
      nlinarith
    have hdot := hin (prodEuclidCLE.symm z) hz_sq
    rw [show ⟪z, w z⟫_ℝ = ⟪prodEuclidCLE (prodEuclidCLE.symm z),
        prodEuclidCLE (v (prodEuclidCLE.symm z))⟫_ℝ by simp [w], prodEuclidCLE_inner]
    exact hdot
  have hinv := closedBall_isPositivelyInvariant_of_inner_nonpos hR hw_in
  intro x hx hx0 t ht
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ prodEuclidCLE (x s)
  have hy : IsGlobalForwardODESol w univ (y 0) y := by
    refine isGlobalForwardODESol_conj_prodEuclid.mpr ?_
    simpa only [y, ContinuousLinearEquiv.symm_apply_apply] using hx
  have hy0 : y 0 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
    rw [mem_closedBall_zero_iff]
    refine le_of_sq_le_sq ?_ hR
    rw [prodEuclidCLE_norm_sq]
    exact mem_euclideanDisk_iff.mp hx0
  have hyt := hinv y hy hy0 t ht
  rw [mem_closedBall_zero_iff] at hyt
  rw [mem_euclideanDisk_iff, ← prodEuclidCLE_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hyt 2

/-- **Global forward ODE existence and uniqueness for planar inward-dot fields**: if
`v : ℝ × ℝ → ℝ × ℝ` is locally Lipschitz on `Set.univ`, `0 ≤ R`, and
`p.1 * (v p).1 + p.2 * (v p).2 ≤ 0` whenever `R ^ 2 < p.1 ^ 2 + p.2 ^ 2`, then every initial
state `x₀ : ℝ × ℝ` admits a unique global forward ODE solution `x` on `[0, ∞)`, satisfying
`(x t).1 ^ 2 + (x t).2 ^ 2 ≤ max (R ^ 2) (x₀.1 ^ 2 + x₀.2 ^ 2)` for all `t ≥ 0`. -/
theorem existsUnique_globalForwardODESol_of_planar_dot_nonpos {v : ℝ × ℝ → ℝ × ℝ} {R : ℝ}
    (hv : LocallyLipschitzOn univ v) (hR : 0 ≤ R)
    (hin : ∀ p : ℝ × ℝ, R ^ 2 < p.1 ^ 2 + p.2 ^ 2 → p.1 * (v p).1 + p.2 * (v p).2 ≤ 0)
    (x₀ : ℝ × ℝ) :
    ∃ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol v univ x₀ x ∧
      (∀ t ≥ 0, (x t).1 ^ 2 + (x t).2 ^ 2 ≤ max (R ^ 2) (x₀.1 ^ 2 + x₀.2 ^ 2)) ∧
      ∀ y : ℝ → ℝ × ℝ, IsGlobalForwardODESol v univ x₀ y → EqOn y x (Ici 0) := by
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ prodEuclidCLE (v (prodEuclidCLE.symm z))
  have hw_lip : LocallyLipschitzOn univ w := fun z _ ↦ by
    obtain ⟨K, U, hU, hK⟩ := hv (mem_univ (prodEuclidCLE.symm z))
    rw [nhdsWithin_univ] at hU ⊢
    refine ⟨‖(prodEuclidCLE : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖₊ *
        K * ‖(prodEuclidCLE.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ))‖₊,
      prodEuclidCLE.symm ⁻¹' U, prodEuclidCLE.symm.continuous.continuousAt.preimage_mem_nhds hU,
      ?_⟩
    have hl1 : LipschitzWith
        ‖(prodEuclidCLE : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖₊ prodEuclidCLE :=
      (prodEuclidCLE : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).lipschitzWith
    have hl2 : LipschitzWith
        ‖(prodEuclidCLE.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ))‖₊ prodEuclidCLE.symm :=
      (prodEuclidCLE.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ)).lipschitzWith
    have hcomp := hl1.comp_lipschitzOnWith (hK.comp hl2.lipschitzOnWith (mapsTo_preimage _ _))
    simpa only [w, Function.comp_def, mul_assoc] using hcomp
  have hw_in : ∀ z : EuclideanSpace ℝ (Fin 2), R < ‖z‖ → ⟪z, w z⟫_ℝ ≤ 0 := fun z hz ↦ by
    have hz_sq : R ^ 2 < (prodEuclidCLE.symm z).1 ^ 2 + (prodEuclidCLE.symm z).2 ^ 2 := by
      rw [← prodEuclidCLE_norm_sq, ContinuousLinearEquiv.apply_symm_apply]
      nlinarith
    rw [show ⟪z, w z⟫_ℝ = ⟪prodEuclidCLE (prodEuclidCLE.symm z),
        prodEuclidCLE (v (prodEuclidCLE.symm z))⟫_ℝ by simp [w], prodEuclidCLE_inner]
    exact hin (prodEuclidCLE.symm z) hz_sq
  obtain ⟨y, hy_sol, hy_bd, hy_uniq⟩ :=
    existsUnique_globalForwardODESol_of_inner_nonpos hw_lip hR hw_in (prodEuclidCLE x₀)
  let x : ℝ → ℝ × ℝ := fun t ↦ prodEuclidCLE.symm (y t)
  refine ⟨x, isGlobalForwardODESol_conj_prodEuclid.mp hy_sol, fun t ht ↦ ?_, fun z hz s hs ↦ ?_⟩
  · have hle := hy_bd t ht
    have hsq : ‖y t‖ ^ 2 ≤ (max R ‖prodEuclidCLE x₀‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [show ‖y t‖ ^ 2 = (x t).1 ^ 2 + (x t).2 ^ 2 by
      rw [← prodEuclidCLE_norm_sq, ContinuousLinearEquiv.apply_symm_apply]] at hsq
    rcases le_total R ‖prodEuclidCLE x₀‖ with hle0 | hle0
    · rw [max_eq_right hle0] at hsq
      have hsq0 : ‖prodEuclidCLE x₀‖ ^ 2 = x₀.1 ^ 2 + x₀.2 ^ 2 := prodEuclidCLE_norm_sq x₀
      exact hsq.trans (by rw [hsq0]; exact le_max_right _ _)
    · rw [max_eq_left hle0] at hsq
      exact hsq.trans (le_max_left _ _)
  · have hz_y : IsGlobalForwardODESol w univ (prodEuclidCLE x₀) (fun r ↦ prodEuclidCLE (z r)) :=
      isGlobalForwardODESol_conj_prodEuclid.mpr (by simpa using hz)
    have heq := hy_uniq _ hz_y hs
    dsimp [x]
    rw [← heq, ContinuousLinearEquiv.symm_apply_apply]

end InwardRadialTrapping

/-! ### 4. Active and Sharpness Witnesses -/

section Witnesses

private lemma isLyapunovStable_center_matrix {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) (h0110 : M 0 1 + M 1 0 = 0) :
    IsLyapunovStable (prodMatrixCLM M) 0 := by
  refine ⟨map_zero _, fun ε hε ↦ ⟨ε / 2, half_pos hε, fun T hT x hx hinit t ht ↦ ?_⟩⟩
  let E : ℝ → ℝ := fun s ↦ (x s).1 ^ 2 + (x s).2 ^ 2
  have hE_const : ∀ s ∈ Icc 0 T, E s = E 0 := fun s hs ↦ by
    have hE_deriv : ∀ r ∈ Ico 0 T, HasDerivWithinAt E 0 (Ici r) r := fun r hr ↦ by
      have h1 : HasDerivWithinAt (fun u ↦ (x u).1) (prodMatrixCLM M (x r)).1 (Ici r) r :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r
          (hx.hasDerivWithinAt_Ici hr)
      have h2 : HasDerivWithinAt (fun u ↦ (x u).2) (prodMatrixCLM M (x r)).2 (Ici r) r :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r
          (hx.hasDerivWithinAt_Ici hr)
      refine (((h1.pow 2).add (h2.pow 2)).congr_deriv ?_)
      simp only [Nat.cast_ofNat, prodMatrixCLM_apply, h00, h11, zero_mul, zero_add, add_zero]
      linear_combination 2 * (x r).1 * (x r).2 * h0110
    have hE_cont : ContinuousOn E (Icc 0 s) :=
      (((continuous_fst.comp_continuousOn hx.continuousOn).pow 2).add
        ((continuous_snd.comp_continuousOn hx.continuousOn).pow 2)).mono
        (Icc_subset_Icc_right hs.2)
    have hup := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hE_cont
      (fun r hr ↦ hE_deriv r ⟨hr.1, hr.2.trans_le hs.2⟩) (fun _ _ ↦ by simp) ⟨hs.1, le_rfl⟩
    have hlo := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun r ↦ -E r) (V' := fun _ ↦ 0)
      (lam := 0) hE_cont.neg
      (fun r hr ↦ (hE_deriv r ⟨hr.1, hr.2.trans_le hs.2⟩).neg.congr_deriv (by ring))
      (fun _ _ ↦ by simp) ⟨hs.1, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hup hlo
    linarith
  have hsq : ‖x t - 0‖ ^ 2 ≤ E t := by rw [sub_zero]; exact prod_norm_sq_le_sum_sq (x t)
  have hsq0 : E 0 ≤ 2 * ‖x 0 - 0‖ ^ 2 := by
    rw [sub_zero]; exact sum_sq_le_two_mul_prod_norm_sq (x 0)
  rw [hE_const t ht] at hsq
  have hlt_sq : 2 * ‖x 0 - 0‖ ^ 2 < ε ^ 2 := by
    have : ‖x 0 - 0‖ < ε / 2 := hinit
    nlinarith [norm_nonneg (x 0 - 0)]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hsq.trans_lt (hsq0.trans_lt hlt_sq))

/-- Parametric Hopf matrix family `M(s) = [[s, -1], [1, s]]` with trace `2 * s` and
determinant `s ^ 2 + 1`. -/
def hopfFamilyMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then s else (if i = 0 then -1 else 1)

theorem hopfFamilyMatrix_def (s : ℝ) :
    hopfFamilyMatrix s =
      Matrix.of fun i j ↦ if i = j then s else (if i = 0 then -1 else 1) := rfl

@[simp, grind =]
theorem hopfFamilyMatrix_trace (s : ℝ) : (hopfFamilyMatrix s).trace = 2 * s := by
  simp [hopfFamilyMatrix, Matrix.trace_fin_two]; ring

@[simp, grind =]
theorem hopfFamilyMatrix_det (s : ℝ) : (hopfFamilyMatrix s).det = s ^ 2 + 1 := by
  simp [hopfFamilyMatrix, Matrix.det_fin_two]; ring

/-- **Active & sharpness witnesses for planar sources**:
1. The radial identity source `prodMatrixCLM 1` (`(x, y) ↦ (x, y)`) is unstable at `(0, 0)`, its
   time-reversal `-(prodMatrixCLM 1)` is locally asymptotically stable at `(0, 0)`, and every
   nonzero trajectory starting near `(0, 0)` exits `Metric.ball 0 δ` and fails to converge to `0`.
2. The rotated source `M_rot = [[1, -1], [1, 1]]` is unstable at `(0, 0)` while its time-reversal
   `-M_rot` is locally asymptotically stable at `(0, 0)`.
3. Sharpness of `0 < M.trace`: the traceless center `[[0, -1], [1, 0]]` has `trace = 0`,
   `det = 1 > 0`, and IS Lyapunov stable at `(0, 0)`. -/
theorem planarSource_linear_witnesses :
    (IsLocallyAsymptoticallyStable (fun p ↦ -(prodMatrixCLM 1 p)) 0 ∧
      ¬ IsLyapunovStable (prodMatrixCLM 1) 0 ∧
      ∃ δ > (0 : ℝ), ∀ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol (prodMatrixCLM 1) univ (x 0) x →
        x 0 ≠ 0 → ‖x 0 - 0‖ < δ →
          (∃ t > (0 : ℝ), δ ≤ ‖x t - 0‖) ∧ ¬ Tendsto x atTop (𝓝 0)) ∧
    (let M_rot : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ if i = j then 1 else (if i = 0 then -1 else 1);
      IsLocallyAsymptoticallyStable (fun p ↦ -(prodMatrixCLM M_rot p)) 0 ∧
      ¬ IsLyapunovStable (prodMatrixCLM M_rot) 0) ∧
    (let M_ctr : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ if i = j then 0 else (if i = 0 then -1 else 1);
      M_ctr.trace = 0 ∧ 0 < M_ctr.det ∧ IsLyapunovStable (prodMatrixCLM M_ctr) 0) := by
  let M_rot : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else (if i = 0 then -1 else 1)
  let M_ctr : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 0 else (if i = 0 then -1 else 1)
  have h1_tr : (0 : ℝ) < (1 : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    norm_num [Matrix.trace_fin_two]
  have h1_det : (0 : ℝ) < (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by
    norm_num [Matrix.det_fin_two]
  have hr_tr : 0 < M_rot.trace := by norm_num [M_rot, Matrix.trace_fin_two]
  have hr_det : 0 < M_rot.det := by norm_num [M_rot, Matrix.det_fin_two]
  refine ⟨⟨isLocallyAsymptoticallyStable_neg_of_hasFDerivAt_source (map_zero _)
      (prodMatrixCLM 1).hasFDerivAt h1_tr h1_det,
    not_isLyapunovStable_of_contDiffAt_source (map_zero _)
      (prodMatrixCLM 1).contDiff.contDiffAt (prodMatrixCLM 1).hasFDerivAt h1_tr h1_det,
    exists_exit_ball_of_hasFDerivAt_source (map_zero _) (prodMatrixCLM 1).hasFDerivAt h1_tr h1_det⟩,
    ⟨isLocallyAsymptoticallyStable_neg_of_hasFDerivAt_source (map_zero _)
      (prodMatrixCLM M_rot).hasFDerivAt hr_tr hr_det,
    not_isLyapunovStable_of_contDiffAt_source (map_zero _)
      (prodMatrixCLM M_rot).contDiff.contDiffAt (prodMatrixCLM M_rot).hasFDerivAt hr_tr hr_det⟩,
    ⟨by norm_num [M_ctr, Matrix.trace_fin_two], by norm_num [M_ctr, Matrix.det_fin_two],
    isLyapunovStable_center_matrix (M := M_ctr) (by simp [M_ctr]) (by simp [M_ctr])
      (by simp [M_ctr])⟩⟩

/-- **Active Hopf eigenvalue crossing witness**: for `M(s) = ODE.hopfFamilyMatrix s` at `σ₀ = 0`,
`M(0)` has purely imaginary eigenvalues `±i`, `s ↦ M(s).trace = 2s` crosses `0` with derivative
`d = 2 ≠ 0`, `prodMatrixCLM (M s)` is locally asymptotically stable at `0` for `s < 0` and
unstable for `s > 0`, and at `s = 0` it is Lyapunov stable but not locally asymptotically stable. -/
theorem planarHopf_family_witness :
    (0 < (1 : ℝ) ∧ ∀ μ : ℂ, ((hopfFamilyMatrix 0).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ⟨0, 1⟩ ∨ μ = ⟨0, -1⟩) ∧
    (∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ,
      (s < 0 → IsLocallyAsymptoticallyStable (prodMatrixCLM (hopfFamilyMatrix s)) 0) ∧
      (0 < s → ¬ IsLyapunovStable (prodMatrixCLM (hopfFamilyMatrix s)) 0)) ∧
    IsLyapunovStable (prodMatrixCLM (hopfFamilyMatrix 0)) 0 ∧
    ¬ IsLocallyAsymptoticallyStable (prodMatrixCLM (hopfFamilyMatrix 0)) 0 := by
  have hpure := charpoly_finTwo_purelyImaginary_of_trace_zero
    (M := hopfFamilyMatrix 0) (by simp) (by simp)
  simp only [hopfFamilyMatrix_det, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, Real.sqrt_one] at hpure
  have hcont : ContinuousAt hopfFamilyMatrix 0 := by
    refine (continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_)
    simp only [hopfFamilyMatrix, Matrix.of_apply]
    split_ifs <;> first | exact continuousAt_id | exact continuousAt_const
  have hderiv : HasDerivAt (fun s ↦ (hopfFamilyMatrix s).trace) 2 0 := by
    simp only [hopfFamilyMatrix_trace]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).congr_deriv (by ring)
  obtain ⟨δ, hδ, hsw⟩ := planar_hopf_stability_switch
    (f := fun s ↦ prodMatrixCLM (hopfFamilyMatrix s))
    (fun _ ↦ map_zero _) (fun s ↦ (prodMatrixCLM (hopfFamilyMatrix s)).contDiff.contDiffAt)
    (fun s ↦ (prodMatrixCLM (hopfFamilyMatrix s)).hasFDerivAt)
    (by simp) (by simp) hcont hderiv two_ne_zero
  refine ⟨hpure, ⟨δ, hδ, fun s hs ↦ ?_⟩, ?_, ?_⟩
  · have hs' : s ∈ Ioo ((0 : ℝ) - δ) (0 + δ) := by simpa using hs
    obtain ⟨hs_stab, hs_instab⟩ := hsw s hs'
    exact ⟨fun hlt ↦ hs_stab (by linarith), fun hgt ↦ hs_instab (by linarith)⟩
  · exact isLyapunovStable_center_matrix (M := hopfFamilyMatrix 0)
      (by simp [hopfFamilyMatrix]) (by simp [hopfFamilyMatrix]) (by simp [hopfFamilyMatrix])
  · rintro ⟨_, ρ, hρ, hattr⟩
    let r : ℝ := ρ / 2
    have hr : 0 < r := half_pos hρ
    let x : ℝ → ℝ × ℝ := fun t ↦ (r * Real.cos t, r * Real.sin t)
    have hx_sol : IsGlobalForwardODESol (prodMatrixCLM (hopfFamilyMatrix 0)) univ (x 0) x := by
      refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      have h1 : HasDerivAt (fun s ↦ r * Real.cos s) (-(r * Real.sin t)) t := by
        simpa [mul_comm, mul_neg] using (Real.hasDerivAt_cos t).const_mul r
      have h2 : HasDerivAt (fun s ↦ r * Real.sin s) (r * Real.cos t) t := by
        simpa [mul_comm] using (Real.hasDerivAt_sin t).const_mul r
      have hd : HasDerivAt x (-(r * Real.sin t), r * Real.cos t) t := h1.prodMk h2
      refine hd.hasDerivWithinAt.congr_deriv ?_
      simp [x, prodMatrixCLM_apply, hopfFamilyMatrix]
    have hx0 : ‖x 0 - 0‖ < ρ := by
      rw [sub_zero]
      change max |r * Real.cos 0| |r * Real.sin 0| < ρ
      rw [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, abs_zero, abs_of_pos hr,
        max_eq_left hr.le]
      exact half_lt_self hρ
    have hseq : Tendsto (fun n : ℕ ↦ x (2 * Real.pi * (n : ℝ))) atTop (𝓝 0) :=
      (hattr x hx_sol hx0).comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    have hconst : (fun n : ℕ ↦ x (2 * Real.pi * (n : ℝ))) = fun _ ↦ (r, 0) := by
      ext n
      · simpa [x, zero_add, Real.cos_zero, mul_comm] using
          congrArg (r * ·) (Real.cos_periodic.nat_mul n 0)
      · simpa [x, zero_add, Real.sin_zero, mul_comm] using
          congrArg (r * ·) (Real.sin_periodic.nat_mul n 0)
    rw [hconst] at hseq
    have hr0 : (r, (0 : ℝ)) = 0 := tendsto_nhds_unique tendsto_const_nhds hseq
    have : r = 0 := congrArg Prod.fst hr0
    linarith

/-- **Active & sharpness witnesses for inward radial trapping**:
1. For the cubic field `v(x, y) = (-(x^2 + y^2) x + 1, -(x^2 + y^2) y)`, `ODE.euclideanDisk 1`
   is positively invariant and every initial state `x₀` admits a unique global forward ODE
   solution staying in `ODE.euclideanDisk (max 1 √...)` (squared Euclidean norm bounded by
   `max 1 (x₀.1 ^ 2 + x₀.2 ^ 2)`).
2. Sharpness: the outward radial field `(x, y) ↦ (x, y)` fails positive invariance of
   `ODE.euclideanDisk 1`. -/
theorem planarTrapping_cubic_witness :
    let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-(p.1 ^ 2 + p.2 ^ 2) * p.1 + 1, -(p.1 ^ 2 + p.2 ^ 2) * p.2)
    IsPositivelyInvariant v (euclideanDisk 1) ∧
    (∀ x₀ : ℝ × ℝ, ∃ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol v univ x₀ x ∧
      (∀ t ≥ 0, (x t).1 ^ 2 + (x t).2 ^ 2 ≤ max 1 (x₀.1 ^ 2 + x₀.2 ^ 2)) ∧
      ∀ y : ℝ → ℝ × ℝ, IsGlobalForwardODESol v univ x₀ y → EqOn y x (Ici 0)) ∧
    ¬ IsPositivelyInvariant (fun p : ℝ × ℝ ↦ p) (euclideanDisk 1) := by
  intro v
  have hin : ∀ p : ℝ × ℝ, (1 : ℝ) ^ 2 < p.1 ^ 2 + p.2 ^ 2 →
      p.1 * (v p).1 + p.2 * (v p).2 ≤ 0 := fun p hp ↦ by
    have hdot : p.1 * (v p).1 + p.2 * (v p).2 = -(p.1 ^ 2 + p.2 ^ 2) ^ 2 + p.1 := by
      dsimp [v]; ring
    rw [hdot]
    have hp1 : p.1 ≤ (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
      rcases le_or_gt p.1 1 with hp1_le | hp1_gt
      · norm_num at hp; nlinarith
      · have h1 : p.1 < p.1 ^ 2 := by nlinarith
        have h2 : p.1 ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := le_add_of_nonneg_right (sq_nonneg p.2)
        have h3 : (p.1 ^ 2) ^ 2 ≤ (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by nlinarith
        nlinarith
    linarith
  have hv_c1 : ContDiff ℝ 1 v :=
    (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).neg.mul contDiff_fst |>.add
      contDiff_const).prodMk
      (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).neg.mul contDiff_snd)
  have hv_lip : LocallyLipschitzOn univ v := fun _ _ ↦
    let ⟨K, U, hU, hK⟩ := hv_c1.contDiffAt.exists_lipschitzOnWith
    ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
  refine ⟨euclideanDisk_isPositivelyInvariant_of_dot_nonpos zero_le_one hin, fun x₀ ↦ ?_,
    fun hinv ↦ ?_⟩
  · simpa only [one_pow] using
      existsUnique_globalForwardODESol_of_planar_dot_nonpos hv_lip zero_le_one hin x₀
  · let x : ℝ → ℝ × ℝ := fun t ↦ (Real.exp t, 0)
    have hx_sol : IsGlobalForwardODESol (fun p : ℝ × ℝ ↦ p) univ (x 0) x := by
      refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      have hd : HasDerivAt x (Real.exp t, (0 : ℝ)) t :=
        (Real.hasDerivAt_exp t).prodMk (hasDerivAt_const t (0 : ℝ))
      exact hd.hasDerivWithinAt
    have hmem := hinv x hx_sol (by simp [x]) 1 zero_le_one
    rw [mem_euclideanDisk_iff] at hmem
    simp only [x, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero,
      one_pow] at hmem
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    nlinarith

end Witnesses

end ODE

end
