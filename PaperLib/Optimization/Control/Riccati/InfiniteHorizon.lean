module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.Basic

import PaperLib.Optimization.Control.Controllability.Steering
import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.Riccati.FiniteHorizon
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Topology.Instances.Matrix

/-!
# Infinite-Horizon Stabilizing DARE Theory, Controllable Stabilizability, and `Fin 2` Witnesses

Infinite-horizon discrete-time algebraic Riccati equation (DARE) existence, uniqueness, optimality,
and strict positivity via zero-initialized value iteration, controllable stabilizability and
observable detectability over $\mathbb{R}$, and concrete `Fin 2` golden-ratio and undetectable
witnesses, handling empty index types (`IsEmpty n`, `IsEmpty m`, `IsEmpty p`) without extra
hypotheses.

## Main declarations

- `Matrix.controlTrajectory_closedLoop_feedback`.
- `Matrix.hasSum_stageCost_of_isStabilizingDARE`, `Matrix.summable_stageCost_of_isStabilizingDARE`,
  `Matrix.tsum_stageCost_of_isStabilizingDARE`, `Matrix.le_tsum_stageCost_of_isStabilizingDARE`,
  `Matrix.tsum_stageCost_eq_iff_of_isStabilizingDARE`, `Matrix.eq_of_isStabilizingDARE`,
  `Matrix.posSemidef_sub_riccatiIter_zero_of_isSchurStable`, `Matrix.tendsto_riccatiIter_zero`,
  `Matrix.riccatiStep_loewnerLim_riccatiIter`, `Matrix.isStabilizingDARE_loewnerLim_riccatiIter`,
  `Matrix.existsUnique_isStabilizingDARE`.
- `Matrix.IsControllable.isStabilizable`, `Matrix.IsObservable.isDetectable`,
  `Matrix.posDef_loewnerLim_riccatiIter_of_isObservable`.
- `Matrix.isStabilizingDARE_goldenRatio_smul_one_fin_two`,
  `Matrix.riccatiStep_conjGoldenRatio_smul_one_fin_two`,
  `Matrix.not_isStabilizingDARE_conjGoldenRatio_smul_one_fin_two`,
  `Matrix.exists_isStabilizingDARE_and_not_fin_two`,
  `Matrix.riccatiStep_undetectable_zero_fin_two`.

## References

* Jalal Arabneydi, Mohammad M. Baharloo, Amir G. Aghdam, *Optimal Distributed Control for
  Leader-Follower Networks: A Scalable Design*, arXiv:2012.00239 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Matrix

/-! ### Private matrix positivity, continuity, and augmented-output helpers -/

section PrivateHelpers
private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma eq_of_isSymm_of_forall_dotProduct_mulVec_eq {n : Type*} [Fintype n]
    {M₁ M₂ : Matrix n n ℝ} (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm)
    (h : ∀ x : n → ℝ, x ⬝ᵥ (M₁ *ᵥ x) = x ⬝ᵥ (M₂ *ᵥ x)) : M₁ = M₂ :=
  open scoped MatrixOrder in
  le_antisymm
    (posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg (h₂.sub h₁) fun x ↦ by
      rw [sub_mulVec, dotProduct_sub, h x, sub_self])
    (posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg (h₁.sub h₂) fun x ↦ by
      rw [sub_mulVec, dotProduct_sub, h x, sub_self])

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_transpose_mul_self {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) : (Mᵀ * M).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma closedLoop_step_eq {n m : Type*} [Fintype n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (K : Matrix m n ℝ) (v : n → ℝ) :
    A *ᵥ v + B *ᵥ (-(K *ᵥ v)) = (A - B * K) *ᵥ v := by
  rw [mulVec_neg, sub_mulVec, mulVec_mulVec, sub_eq_add_neg]

private lemma tendsto_pow_mulVec_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (x : n → ℝ) :
    Tendsto (fun k : ℕ ↦ (A ^ k) *ᵥ x) atTop (𝓝 0) := by
  simpa only [Function.comp_def, zero_mulVec] using
    ((by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M *ᵥ x).tendsto 0).comp
      (isSchurStable_iff.mp hA)

private lemma tendsto_quad_zero {n : Type*} [Fintype n] {v : ℕ → n → ℝ}
    (hv : Tendsto v atTop (𝓝 0)) (P : Matrix n n ℝ) :
    Tendsto (fun k : ℕ ↦ v k ⬝ᵥ (P *ᵥ v k)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, mulVec_zero, dotProduct_zero] using
    ((by fun_prop : Continuous fun w : n → ℝ ↦ w ⬝ᵥ (P *ᵥ w)).tendsto 0).comp hv

private lemma exists_pos_posSemidef_sub_smul_one {n : Type*} [Finite n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ (R - μ • (1 : Matrix n n ℝ)).PosSemidef := by
  have := Fintype.ofFinite n
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ R) continuous_const fun _ ↦ hR
  refine ⟨μ, hμ, posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (hR.isHermitian.isSymm.sub (isSymm_one.smul μ)) fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hlo : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R *ᵥ x) := by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1
  simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg] using hlo

private lemma exists_augmented_output_stein {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix m n ℝ) {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hR : R.PosDef) (hstein : steinLinearMap A P = Cᵀ * C + Kᵀ * R * K) :
    ∃ μ : ℝ, 0 < μ ∧ √μ ≠ 0 ∧
      (steinLinearMap A P - (fromRows C (√μ • K))ᵀ * fromRows C (√μ • K)).PosSemidef := by
  classical
  obtain ⟨μ, hμ_pos, hRμ⟩ := exists_pos_posSemidef_sub_smul_one hR
  refine ⟨μ, hμ_pos, (Real.sqrt_pos.mpr hμ_pos).ne', ?_⟩
  have hDTD : (fromRows C (√μ • K))ᵀ * fromRows C (√μ • K) = Cᵀ * C + μ • (Kᵀ * K) := by
    rw [transpose_fromRows, fromCols_mul_fromRows, transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hμ_pos.le]
  have hdiff : steinLinearMap A P - (fromRows C (√μ • K))ᵀ * fromRows C (√μ • K) =
      Kᵀ * (R - μ • 1) * K := by
    rw [hstein, hDTD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
    abel
  rw [hdiff]; exact posSemidef_transpose_mul_mul K hRμ

private lemma tendsto_riccatiStep_of_tendsto {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : ℕ → Matrix n n ℝ} {Pstar : Matrix n n ℝ}
    (hR : R.PosDef) (hPstar : Pstar.PosSemidef) (hlim : Tendsto P atTop (𝓝 Pstar)) :
    Tendsto (fun k ↦ riccatiStep A B Q R (P k)) atTop (𝓝 (riccatiStep A B Q R Pstar)) := by
  have hSinv : ContinuousAt (fun M ↦ (lqrControlHessian B R M)⁻¹) Pstar := by
    simp only [lqrControlHessian_def]
    exact (continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const)).continuousAt.matrix_inv (posDef_lqrControlHessian B hR hPstar).det_pos.ne'
  have hg : Continuous fun p : Matrix n n ℝ × Matrix m m ℝ ↦
      Q + Aᵀ * p.1 * A - Aᵀ * p.1 * B * p.2 * (Bᵀ * p.1 * A) :=
    (continuous_const.add ((continuous_const.matrix_mul continuous_fst).matrix_mul
      continuous_const)).sub
      ((((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const).matrix_mul
        continuous_snd).matrix_mul ((continuous_const.matrix_mul continuous_fst).matrix_mul
          continuous_const))
  simpa only [Function.comp_def, riccatiStep_def] using
    (hg.tendsto (Pstar, (lqrControlHessian B R Pstar)⁻¹)).comp
      (hlim.prodMk_nhds (hSinv.tendsto.comp hlim))
end PrivateHelpers

/-! ### Infinite-horizon stabilizing DARE theory and controllable stabilizability -/

section ClosedLoopTrajectory
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Along the closed-loop feedback control $u^\star(k) = -K A_\star^k x_0$, the state trajectory
`controlTrajectory A B x₀ u^\star k` equals $A_\star^k x_0$. -/
theorem controlTrajectory_closedLoop_feedback (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    controlTrajectory A B x₀ (fun j ↦ -(K *ᵥ (((A - B * K) ^ j) *ᵥ x₀))) k =
      ((A - B * K) ^ k) *ᵥ x₀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [controlTrajectory_succ, ih, closedLoop_step_eq, mulVec_mulVec, ← pow_succ']

end ClosedLoopTrajectory

section InfiniteHorizonDARE
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Infinite-horizon `HasSum` evaluation along the stabilizing DARE feedback**: for any
stabilizing DARE solution `P` of `(A, B, Q, R)`, the closed-loop stage cost has sum
`x₀ ⬝ᵥ (P *ᵥ x₀)`. -/
theorem hasSum_stageCost_of_isStabilizingDARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : IsStabilizingDARE A B Q R P) (x₀ : n → ℝ) :
    let K := lqrGain A B R P
    let Astar := A - B * K
    HasSum (fun k : ℕ ↦
      ((Astar ^ k) *ᵥ x₀) ⬝ᵥ (Q *ᵥ ((Astar ^ k) *ᵥ x₀)) +
        (-(K *ᵥ ((Astar ^ k) *ᵥ x₀))) ⬝ᵥ (R *ᵥ (-(K *ᵥ ((Astar ^ k) *ᵥ x₀)))))
      (x₀ ⬝ᵥ (P *ᵥ x₀)) := by
  intro K Astar
  obtain ⟨hP_psd, hdare, hstab⟩ := isStabilizingDARE_iff.mp hP
  have hstein := steinLinearMap_of_dare hQ hR hP_psd hdare
  have hstage : ∀ k : ℕ,
      ((Astar ^ k) *ᵥ x₀) ⬝ᵥ (Q *ᵥ ((Astar ^ k) *ᵥ x₀)) +
          (-(K *ᵥ ((Astar ^ k) *ᵥ x₀))) ⬝ᵥ (R *ᵥ (-(K *ᵥ ((Astar ^ k) *ᵥ x₀)))) =
        ((Astar ^ k) *ᵥ x₀) ⬝ᵥ (steinLinearMap Astar P *ᵥ ((Astar ^ k) *ᵥ x₀)) := fun k ↦ by
    rw [hstein, add_mulVec, dotProduct_add, dotProduct_transpose_mul_mul_mulVec,
      mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦
    add_nonneg (posSemidef_quad_nonneg hQ _) (posSemidef_quad_nonneg hR.posSemidef _)]
  have hpartial : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        (((Astar ^ k) *ᵥ x₀) ⬝ᵥ (Q *ᵥ ((Astar ^ k) *ᵥ x₀)) +
          (-(K *ᵥ ((Astar ^ k) *ᵥ x₀))) ⬝ᵥ (R *ᵥ (-(K *ᵥ ((Astar ^ k) *ᵥ x₀)))))) =
        x₀ ⬝ᵥ (P *ᵥ x₀) - ((Astar ^ N) *ᵥ x₀) ⬝ᵥ (P *ᵥ ((Astar ^ N) *ᵥ x₀)) := fun N ↦ by
    simp_rw [hstage]; exact sum_dotProduct_steinLinearMap_pow_mulVec Astar P x₀ N
  simp_rw [hpartial]
  simpa using tendsto_const_nhds.sub (tendsto_quad_zero (tendsto_pow_mulVec_zero hstab x₀) P)

/-- Summability of the infinite-horizon stage cost along the stabilizing DARE feedback. -/
theorem summable_stageCost_of_isStabilizingDARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : IsStabilizingDARE A B Q R P) (x₀ : n → ℝ) :
    let K := lqrGain A B R P
    let Astar := A - B * K
    Summable (fun k : ℕ ↦
      ((Astar ^ k) *ᵥ x₀) ⬝ᵥ (Q *ᵥ ((Astar ^ k) *ᵥ x₀)) +
        (-(K *ᵥ ((Astar ^ k) *ᵥ x₀))) ⬝ᵥ (R *ᵥ (-(K *ᵥ ((Astar ^ k) *ᵥ x₀))))) :=
  (hasSum_stageCost_of_isStabilizingDARE hQ hR hP x₀).summable

/-- `tsum` formula for the infinite-horizon stage cost along the stabilizing DARE feedback. -/
theorem tsum_stageCost_of_isStabilizingDARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : IsStabilizingDARE A B Q R P) (x₀ : n → ℝ) :
    let K := lqrGain A B R P
    let Astar := A - B * K
    (∑' k : ℕ,
      (((Astar ^ k) *ᵥ x₀) ⬝ᵥ (Q *ᵥ ((Astar ^ k) *ᵥ x₀)) +
        (-(K *ᵥ ((Astar ^ k) *ᵥ x₀))) ⬝ᵥ (R *ᵥ (-(K *ᵥ ((Astar ^ k) *ᵥ x₀)))))) =
      x₀ ⬝ᵥ (P *ᵥ x₀) :=
  (hasSum_stageCost_of_isStabilizingDARE hQ hR hP x₀).tsum_eq

/-- **Infinite-horizon optimality lower bound**: for any stabilizing DARE solution `P` and any
control `u` driving `controlTrajectory A B x₀ u` to `0` with `Summable` stage cost,
`x₀ ⬝ᵥ (P *ᵥ x₀) ≤ ∑' k, (x_k ⬝ᵥ Q x_k + u k ⬝ᵥ R (u k))`. -/
theorem le_tsum_stageCost_of_isStabilizingDARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : IsStabilizingDARE A B Q R P) {x₀ : n → ℝ} {u : ℕ → m → ℝ}
    (hx_lim : Tendsto (controlTrajectory A B x₀ u) atTop (𝓝 0))
    (hsum : Summable (fun k : ℕ ↦
      controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ controlTrajectory A B x₀ u k) +
        u k ⬝ᵥ (R *ᵥ u k))) :
    x₀ ⬝ᵥ (P *ᵥ x₀) ≤
      ∑' k : ℕ,
        (controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ controlTrajectory A B x₀ u k) +
          u k ⬝ᵥ (R *ᵥ u k)) := by
  obtain ⟨hP_psd, hdare, -⟩ := isStabilizingDARE_iff.mp hP
  have hlow : Tendsto
      (fun N : ℕ ↦ x₀ ⬝ᵥ (P *ᵥ x₀) -
        controlTrajectory A B x₀ u N ⬝ᵥ (P *ᵥ controlTrajectory A B x₀ u N))
      atTop (𝓝 (x₀ ⬝ᵥ (P *ᵥ x₀))) := by
    simpa using tendsto_const_nhds.sub (tendsto_quad_zero hx_lim P)
  refine le_of_tendsto_of_tendsto' hlow hsum.hasSum.tendsto_sum_nat fun N ↦ ?_
  rw [sum_stageCost_eq_of_dare hR hP_psd hdare N x₀ u]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
    posSemidef_quad_nonneg (posDef_lqrControlHessian B hR hP_psd).posSemidef _)

/-- **Infinite-horizon uniqueness of optimal stabilizing feedback**: among controls driving the
state to `0` with summable stage cost, the infinite-horizon cost equals `x₀ ⬝ᵥ (P *ᵥ x₀)` if and
only if $u(k) = -K^\star A_\star^k x_0$ for all $k \in \mathbb{N}$. -/
theorem tsum_stageCost_eq_iff_of_isStabilizingDARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : IsStabilizingDARE A B Q R P)
    {x₀ : n → ℝ} {u : ℕ → m → ℝ}
    (hx_lim : Tendsto (controlTrajectory A B x₀ u) atTop (𝓝 0))
    (hsum : Summable (fun k : ℕ ↦
      controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ controlTrajectory A B x₀ u k) +
        u k ⬝ᵥ (R *ᵥ u k))) :
    (∑' k : ℕ,
        (controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ controlTrajectory A B x₀ u k) +
          u k ⬝ᵥ (R *ᵥ u k))) = x₀ ⬝ᵥ (P *ᵥ x₀) ↔
      ∀ k : ℕ, u k = -(lqrGain A B R P *ᵥ (((A - B * lqrGain A B R P) ^ k) *ᵥ x₀)) := by
  let K := lqrGain A B R P
  let Astar := A - B * K
  let S := lqrControlHessian B R P
  obtain ⟨hP_psd, hdare, -⟩ := isStabilizingDARE_iff.mp hP
  have hS_pos : S.PosDef := posDef_lqrControlHessian B hR hP_psd
  refine ⟨fun heq ↦ ?_, fun hu ↦ ?_⟩
  · let w : ℕ → m → ℝ := fun k ↦ u k + K *ᵥ controlTrajectory A B x₀ u k
    have hw_nn : ∀ k : ℕ, 0 ≤ w k ⬝ᵥ (S *ᵥ w k) := fun k ↦
      posSemidef_quad_nonneg hS_pos.posSemidef (w k)
    have hw_tendsto : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, w k ⬝ᵥ (S *ᵥ w k))
        atTop (𝓝 0) := by
      have hcost_lim := hsum.hasSum.tendsto_sum_nat
      rw [heq] at hcost_lim
      have hconst : Tendsto (fun _ : ℕ ↦ x₀ ⬝ᵥ (P *ᵥ x₀)) atTop (𝓝 (x₀ ⬝ᵥ (P *ᵥ x₀))) :=
        tendsto_const_nhds
      have hcomb := (hcost_lim.sub hconst).add (tendsto_quad_zero hx_lim P)
      rw [sub_self, zero_add] at hcomb
      refine hcomb.congr fun N ↦ ?_
      have htele := sum_stageCost_eq_of_dare hR hP_psd hdare N x₀ u
      dsimp only [w, K, S] at htele ⊢; linarith
    have hw_zero : ∀ k : ℕ, w k = 0 := fun k ↦ by
      have hle0 : w k ⬝ᵥ (S *ᵥ w k) ≤ 0 := by
        refine ge_of_tendsto hw_tendsto ?_
        filter_upwards [eventually_gt_atTop k] with N hNk
        exact Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_range.mpr hNk)
      exact (posDef_quad_eq_zero_iff hS_pos (w k)).mp (le_antisymm hle0 (hw_nn k))
    have htraj : ∀ k : ℕ, controlTrajectory A B x₀ u k = (Astar ^ k) *ᵥ x₀ := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have huk : u k = -(K *ᵥ ((Astar ^ k) *ᵥ x₀)) := by
          have := add_eq_zero_iff_eq_neg.mp (hw_zero k); rwa [ih] at this
        rw [controlTrajectory_succ, ih, huk, closedLoop_step_eq, mulVec_mulVec, ← pow_succ']
    intro k
    have := add_eq_zero_iff_eq_neg.mp (hw_zero k); rwa [htraj k] at this
  · have hu_eq : u = fun k ↦ -(K *ᵥ ((Astar ^ k) *ᵥ x₀)) := funext hu
    have htraj : ∀ k : ℕ, controlTrajectory A B x₀ u k = (Astar ^ k) *ᵥ x₀ := fun k ↦ by
      rw [hu_eq]; exact controlTrajectory_closedLoop_feedback A B K x₀ k
    simp_rw [htraj, hu]
    exact tsum_stageCost_of_isStabilizingDARE hQ hR hP x₀

/-- **Uniqueness of stabilizing DARE solutions**: for $Q \succeq 0$ and $R \succ 0$, at most one
matrix $P$ satisfies `IsStabilizingDARE A B Q R P`. -/
theorem eq_of_isStabilizingDARE {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {P₁ P₂ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (h₁ : IsStabilizingDARE A B Q R P₁) (h₂ : IsStabilizingDARE A B Q R P₂) : P₁ = P₂ := by
  have hle : ∀ {Pa Pb : Matrix n n ℝ},
      IsStabilizingDARE A B Q R Pa → IsStabilizingDARE A B Q R Pb →
        ∀ x₀ : n → ℝ, x₀ ⬝ᵥ (Pa *ᵥ x₀) ≤ x₀ ⬝ᵥ (Pb *ᵥ x₀) := by
    intro Pa Pb hPa hPb x₀
    let Kb := lqrGain A B R Pb
    let Ab := A - B * Kb
    let ub : ℕ → m → ℝ := fun k ↦ -(Kb *ᵥ ((Ab ^ k) *ᵥ x₀))
    have htraj : controlTrajectory A B x₀ ub = fun k ↦ (Ab ^ k) *ᵥ x₀ :=
      funext (controlTrajectory_closedLoop_feedback A B Kb x₀)
    have hx_lim : Tendsto (controlTrajectory A B x₀ ub) atTop (𝓝 0) :=
      htraj ▸ tendsto_pow_mulVec_zero (isStabilizingDARE_iff.mp hPb).2.2 x₀
    have hsum_b : Summable (fun k : ℕ ↦
        controlTrajectory A B x₀ ub k ⬝ᵥ (Q *ᵥ controlTrajectory A B x₀ ub k) +
          ub k ⬝ᵥ (R *ᵥ ub k)) := by
      simp_rw [htraj]; exact summable_stageCost_of_isStabilizingDARE hQ hR hPb x₀
    have htsum_b : (∑' k : ℕ,
        (controlTrajectory A B x₀ ub k ⬝ᵥ (Q *ᵥ controlTrajectory A B x₀ ub k) +
          ub k ⬝ᵥ (R *ᵥ ub k))) = x₀ ⬝ᵥ (Pb *ᵥ x₀) := by
      simp_rw [htraj]; exact tsum_stageCost_of_isStabilizingDARE hQ hR hPb x₀
    rw [← htsum_b]
    exact le_tsum_stageCost_of_isStabilizingDARE hR hPa hx_lim hsum_b
  exact eq_of_isSymm_of_forall_dotProduct_mulVec_eq
    (isStabilizingDARE_iff.mp h₁).1.isHermitian.isSymm
    (isStabilizingDARE_iff.mp h₂).1.isHermitian.isSymm
    fun x₀ ↦ le_antisymm (hle h₁ h₂ x₀) (hle h₂ h₁ x₀)

/-- Any stabilizing state-feedback matrix $\widetilde{K}$ with
$(A - B \widetilde{K}).\mathrm{IsSchurStable}$ yields an explicit Stein-series Loewner upper bound
on all zero-started Riccati iterates `riccatiIter A B Q R 0 k`. -/
theorem posSemidef_sub_riccatiIter_zero_of_isSchurStable {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {K : Matrix m n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hK : (A - B * K).IsSchurStable) (k : ℕ) :
    (steinSeries (A - B * K) (Q + Kᵀ * R * K) - riccatiIter A B Q R 0 k).PosSemidef := by
  let Atil := A - B * K
  let Qtil := Q + Kᵀ * R * K
  let M := steinSeries Atil Qtil
  have hM_psd : M.PosSemidef :=
    hK.posSemidef_steinSeries (hQ.add (posSemidef_transpose_mul_mul K hR.posSemidef))
  have hPk_symm : (riccatiIter A B Q R 0 k).IsSymm :=
    (posSemidef_riccatiIter A B hQ hR PosSemidef.zero k).isHermitian.isSymm
  refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (hM_psd.isHermitian.isSymm.sub hPk_symm) fun x₀ ↦ ?_
  rw [sub_mulVec, dotProduct_sub, sub_nonneg]
  let util : ℕ → m → ℝ := fun j ↦ -(K *ᵥ ((Atil ^ j) *ᵥ x₀))
  have hopt := lqrFiniteCost_lqrOptimalControl_le A B hQ hR PosSemidef.zero k x₀ util
  rw [lqrFiniteCost_lqrOptimalControl A B hQ hR PosSemidef.zero k x₀] at hopt
  refine hopt.trans ?_
  rw [lqrFiniteCost_def, zero_mulVec, dotProduct_zero, add_zero]
  have hcost_eq :
      (∑ j ∈ Finset.range k,
          (controlTrajectory A B x₀ util j ⬝ᵥ (Q *ᵥ controlTrajectory A B x₀ util j) +
            util j ⬝ᵥ (R *ᵥ util j))) =
        x₀ ⬝ᵥ (M *ᵥ x₀) - ((Atil ^ k) *ᵥ x₀) ⬝ᵥ (M *ᵥ ((Atil ^ k) *ᵥ x₀)) := by
    rw [← sum_dotProduct_steinLinearMap_pow_mulVec Atil M x₀ k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [controlTrajectory_closedLoop_feedback A B K x₀ j, hK.steinLinearMap_steinSeries Qtil]
    dsimp only [util, Qtil]
    rw [add_mulVec, dotProduct_add, dotProduct_transpose_mul_mul_mulVec,
      mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [hcost_eq]
  linarith [posSemidef_quad_nonneg hM_psd ((Atil ^ k) *ᵥ x₀)]

/-- Under stabilizability of `(A, B)` and $Q \succeq 0$, $R \succ 0$, the zero-initialized Riccati
iterates `riccatiIter A B Q R 0` converge entrywise to `loewnerLim (riccatiIter A B Q R 0)`. -/
theorem tendsto_riccatiIter_zero {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : IsStabilizable A B) :
    Tendsto (riccatiIter A B Q R 0) atTop (𝓝 (loewnerLim (riccatiIter A B Q R 0))) := by
  obtain ⟨K, hK⟩ := isStabilizable_iff.mp hstab
  exact tendsto_loewnerLim (posSemidef_riccatiIter_succ_sub A B hQ hR)
    (posSemidef_sub_riccatiIter_zero_of_isSchurStable hQ hR hK)

/-- Under stabilizability of `(A, B)`, the limit `loewnerLim (riccatiIter A B Q R 0)` is positive
semidefinite and solves the DARE $\mathcal{T}_{A, B, Q, R}(P_\star) = P_\star$. -/
theorem riccatiStep_loewnerLim_riccatiIter {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : IsStabilizable A B) :
    let Pstar := loewnerLim (riccatiIter A B Q R 0)
    Pstar.PosSemidef ∧ riccatiStep A B Q R Pstar = Pstar := by
  intro Pstar
  obtain ⟨K, hK⟩ := isStabilizable_iff.mp hstab
  have hmono := posSemidef_riccatiIter_succ_sub A B hQ hR
  have hbdd := posSemidef_sub_riccatiIter_zero_of_isSchurStable hQ hR hK
  have hPstar_psd : Pstar.PosSemidef := posSemidef_loewnerLim PosSemidef.zero hmono hbdd
  have hlim : Tendsto (riccatiIter A B Q R 0) atTop (𝓝 Pstar) := tendsto_loewnerLim hmono hbdd
  exact ⟨hPstar_psd, tendsto_nhds_unique
    (tendsto_riccatiStep_of_tendsto hR hPstar_psd hlim) (hlim.comp (tendsto_add_atTop_nat 1))⟩

/-- **Existence of stabilizing DARE solution via zero-initialized value iteration**: if `(A, B)` is
stabilizable, `(A, C)` is detectable, and `R.PosDef`, then
`loewnerLim (riccatiIter A B (Cᵀ * C) R 0)` satisfies `IsStabilizingDARE A B (Cᵀ * C) R`. -/
theorem isStabilizingDARE_loewnerLim_riccatiIter [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : IsStabilizable A B) (hdet : IsDetectable A C) :
    IsStabilizingDARE A B (Cᵀ * C) R (loewnerLim (riccatiIter A B (Cᵀ * C) R 0)) := by
  have hQ : (Cᵀ * C).PosSemidef := posSemidef_transpose_mul_self C
  set Pstar := loewnerLim (riccatiIter A B (Cᵀ * C) R 0)
  obtain ⟨hPstar_psd, hdare⟩ := riccatiStep_loewnerLim_riccatiIter hQ hR hstab
  rw [isStabilizingDARE_iff]
  refine ⟨hPstar_psd, hdare, ?_⟩
  set Kstar := lqrGain A B R Pstar
  set Astar := A - B * Kstar
  have hstein := steinLinearMap_of_dare hQ hR hPstar_psd hdare
  obtain ⟨μ, -, hsqrt_ne, hsteinD⟩ := exists_augmented_output_stein Astar C Kstar hR hstein
  obtain ⟨L, hL⟩ := isDetectable_iff.mp hdet
  have hdetD : IsDetectable Astar (fromRows C (√μ • Kstar)) := by
    rw [isDetectable_iff]
    refine ⟨fromCols L (-(√μ)⁻¹ • B), ?_⟩
    have hLD : fromCols L (-(√μ)⁻¹ • B) * fromRows C (√μ • Kstar) = L * C - B * Kstar := by
      rw [fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul,
        inv_mul_cancel₀ hsqrt_ne, neg_one_smul, sub_eq_add_neg]
    have hcl : Astar - fromCols L (-(√μ)⁻¹ • B) * fromRows C (√μ • Kstar) = A - L * C := by
      rw [hLD]; dsimp only [Astar]; abel
    rwa [hcl]
  exact isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable
    hPstar_psd hsteinD hdetD

/-- **Existence and uniqueness of the stabilizing DARE solution** under `R.PosDef`,
`IsStabilizable A B`, and `IsDetectable A C`. -/
theorem existsUnique_isStabilizingDARE [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : IsStabilizable A B) (hdet : IsDetectable A C) :
    ∃! P : Matrix n n ℝ, IsStabilizingDARE A B (Cᵀ * C) R P :=
  ⟨loewnerLim (riccatiIter A B (Cᵀ * C) R 0),
    isStabilizingDARE_loewnerLim_riccatiIter hR hstab hdet, fun _ hP ↦
      eq_of_isStabilizingDARE (posSemidef_transpose_mul_self C) hR hP
        (isStabilizingDARE_loewnerLim_riccatiIter hR hstab hdet)⟩

end InfiniteHorizonDARE

section ControllableStabilizable
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Controllability implies stabilizability over `ℝ`**: if `(A, B)` is controllable over `ℝ`,
then `(A, B)` is stabilizable via state feedback. -/
theorem IsControllable.isStabilizable {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : IsControllable A B) : IsStabilizable A B := by
  classical
  let d : ℕ := Fintype.card n
  let W : Matrix n n ℝ := controllabilityGramian A B d
  have hW : W.PosDef := isControllable_iff_posDef_controllabilityGramian_card.mp hctrl
  let Q₁ : Matrix n n ℝ := 1
  let R₁ : Matrix m m ℝ := 1
  have hQ₁ : Q₁.PosSemidef := PosDef.one.posSemidef
  have hR₁ : R₁.PosDef := PosDef.one
  let F : ℕ → Matrix m n ℝ := fun j ↦
    if j < d then -(Bᵀ * (Aᵀ ^ (d - 1 - j)) * W⁻¹ * (A ^ d)) else 0
  let G : ℕ → Matrix n n ℝ := fun j ↦ Nat.rec 1 (fun i Gi ↦ A * Gi + B * F i) j
  let M₀ : Matrix n n ℝ := ∑ j ∈ Finset.range d, ((G j)ᵀ * G j + (F j)ᵀ * F j)
  have hM₀_psd : M₀.PosSemidef := posSemidef_sum (Finset.range d) fun j _ ↦
    (posSemidef_transpose_mul_self (G j)).add (posSemidef_transpose_mul_self (F j))
  let uSteer : (n → ℝ) → ℕ → m → ℝ := fun x₀ ↦
    gramianSteeringControl A B d (W⁻¹ *ᵥ (0 - (A ^ d) *ᵥ x₀))
  have huF : ∀ (x₀ : n → ℝ) (j : ℕ), uSteer x₀ j = F j *ᵥ x₀ := fun x₀ j ↦ by
    by_cases hj : j < d
    · simp only [uSteer, F, hj, ↓reduceIte, gramianSteeringControl_of_lt A B d _ hj, zero_sub,
        mulVec_neg, Matrix.neg_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    · simp only [uSteer, F, hj, ↓reduceIte,
        gramianSteeringControl_of_le A B d _ (Nat.le_of_not_lt hj), zero_mulVec]
  have hxG : ∀ (x₀ : n → ℝ) (j : ℕ), controlTrajectory A B x₀ (uSteer x₀) j = G j *ᵥ x₀ := by
    intro x₀ j; induction j with
    | zero => simp [G]
    | succ j ih =>
      change controlTrajectory A B x₀ (uSteer x₀) (j + 1) = (A * G j + B * F j) *ᵥ x₀
      rw [controlTrajectory_succ, ih, huF x₀ j, add_mulVec, mulVec_mulVec, mulVec_mulVec]
  have hx_after_d : ∀ (x₀ : n → ℝ) (j : ℕ), d ≤ j →
      controlTrajectory A B x₀ (uSteer x₀) j = 0 := fun x₀ j hj ↦ by
    have hη : W *ᵥ (W⁻¹ *ᵥ (0 - (A ^ d) *ᵥ x₀)) = 0 - (A ^ d) *ᵥ x₀ := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW.isUnit),
        one_mulVec]
    rw [controlTrajectory_gramianSteeringControl_eq_pow_mulVec_of_le hη hj, mulVec_zero]
  have hbdd : ∀ k : ℕ, (M₀ - riccatiIter A B Q₁ R₁ 0 k).PosSemidef := fun k ↦ by
    have hPk_symm : (riccatiIter A B Q₁ R₁ 0 k).IsSymm :=
      (posSemidef_riccatiIter A B hQ₁ hR₁ PosSemidef.zero k).isHermitian.isSymm
    refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
      (hM₀_psd.isHermitian.isSymm.sub hPk_symm) fun x₀ ↦ ?_
    rw [sub_mulVec, dotProduct_sub, sub_nonneg]
    have hopt := lqrFiniteCost_lqrOptimalControl_le A B hQ₁ hR₁ PosSemidef.zero k x₀ (uSteer x₀)
    rw [lqrFiniteCost_lqrOptimalControl A B hQ₁ hR₁ PosSemidef.zero k x₀] at hopt
    refine hopt.trans ?_
    rw [lqrFiniteCost_def, zero_mulVec, dotProduct_zero, add_zero]
    have hM₀_quad : x₀ ⬝ᵥ (M₀ *ᵥ x₀) =
        ∑ j ∈ Finset.range d, ((G j *ᵥ x₀) ⬝ᵥ (G j *ᵥ x₀) + (F j *ᵥ x₀) ⬝ᵥ (F j *ᵥ x₀)) := by
      simp only [M₀, sum_mulVec, dotProduct_sum, add_mulVec, dotProduct_add, ← mulVec_mulVec,
        dotProduct_mulVec, vecMul_transpose]
    rw [hM₀_quad]
    let stage : ℕ → ℝ := fun j ↦
      controlTrajectory A B x₀ (uSteer x₀) j ⬝ᵥ (Q₁ *ᵥ controlTrajectory A B x₀ (uSteer x₀) j) +
        uSteer x₀ j ⬝ᵥ (R₁ *ᵥ uSteer x₀ j)
    have hstage_eq : ∀ j : ℕ,
        stage j = (G j *ᵥ x₀) ⬝ᵥ (G j *ᵥ x₀) + (F j *ᵥ x₀) ⬝ᵥ (F j *ᵥ x₀) := fun j ↦ by
      simp only [stage, Q₁, R₁, one_mulVec, hxG x₀ j, huF x₀ j]
    have hstage_zero : ∀ j : ℕ, d ≤ j → stage j = 0 := fun j hj ↦ by
      simp only [stage, Q₁, R₁, one_mulVec, hx_after_d x₀ j hj, uSteer,
        gramianSteeringControl_of_le A B d _ hj, zero_dotProduct, add_zero]
    have hstage_nn : ∀ j : ℕ, 0 ≤ stage j := fun j ↦ by
      rw [hstage_eq j]
      exact add_nonneg (dotProduct_self_star_nonneg _) (dotProduct_self_star_nonneg _)
    simp_rw [← hstage_eq]
    by_cases hkd : k ≤ d
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkd) fun j _ _ ↦ hstage_nn j
    · refine le_of_eq (Finset.sum_subset (Finset.range_mono (Nat.le_of_not_ge hkd)) ?_).symm
      intro j _ hjd
      exact hstage_zero j (Nat.le_of_not_lt fun hlt ↦ hjd (Finset.mem_range.mpr hlt))
  have hmono := posSemidef_riccatiIter_succ_sub A B hQ₁ hR₁
  set Pstar := loewnerLim (riccatiIter A B Q₁ R₁ 0)
  have hP₁ : riccatiIter A B Q₁ R₁ 0 1 = 1 := by
    rw [riccatiIter_succ, riccatiIter_zero, riccatiStep_def]; simp [Q₁]
  have hPstar_sub_one : (Pstar - 1).PosSemidef := by
    have hsub1 := posSemidef_loewnerLim_sub hmono hbdd 1; rwa [hP₁] at hsub1
  have hPstar_pos : Pstar.PosDef := posDef_of_posDef_of_posSemidef_sub PosDef.one hPstar_sub_one
  have hlim : Tendsto (riccatiIter A B Q₁ R₁ 0) atTop (𝓝 Pstar) := tendsto_loewnerLim hmono hbdd
  have hdare : riccatiStep A B Q₁ R₁ Pstar = Pstar := tendsto_nhds_unique
    (tendsto_riccatiStep_of_tendsto hR₁ hPstar_pos.posSemidef hlim)
    (hlim.comp (tendsto_add_atTop_nat 1))
  let Kstar := lqrGain A B R₁ Pstar
  have hstein := steinLinearMap_of_dare hQ₁ hR₁ hPstar_pos.posSemidef hdare
  have hRHS_pos : (Q₁ + Kstarᵀ * R₁ * Kstar).PosDef :=
    PosDef.one.add_posSemidef (posSemidef_transpose_mul_mul Kstar hR₁.posSemidef)
  rw [isStabilizable_iff]
  exact ⟨Kstar, isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨Pstar, Q₁ + Kstarᵀ * R₁ * Kstar, hPstar_pos, hRHS_pos, hstein⟩⟩

/-- **Observability implies detectability over `ℝ`**: if `(A, C)` is observable over `ℝ`, then
`(A, C)` is detectable via output injection. -/
theorem IsObservable.isDetectable [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hobs : IsObservable A C) : IsDetectable A C := by
  classical
  exact isDetectable_iff_isStabilizable_transpose.mpr
    (isObservable_iff_isControllable_transpose.mp hobs).isStabilizable

/-- When `(A, B)` is stabilizable, `(A, C)` is observable, and `R.PosDef`, the stabilizing DARE
limit `loewnerLim (riccatiIter A B (Cᵀ * C) R 0)` is strictly positive definite (`PosDef`). -/
theorem posDef_loewnerLim_riccatiIter_of_isObservable [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : IsStabilizable A B) (hobs : IsObservable A C) :
    (loewnerLim (riccatiIter A B (Cᵀ * C) R 0)).PosDef := by
  have hQ : (Cᵀ * C).PosSemidef := posSemidef_transpose_mul_self C
  set Pstar := loewnerLim (riccatiIter A B (Cᵀ * C) R 0)
  obtain ⟨hPstar_psd, hdare, hAstar_stab⟩ := isStabilizingDARE_iff.mp
    (isStabilizingDARE_loewnerLim_riccatiIter hR hstab hobs.isDetectable)
  set Kstar := lqrGain A B R Pstar
  set Astar := A - B * Kstar
  have hstein := steinLinearMap_of_dare hQ hR hPstar_psd hdare
  obtain ⟨μ, -, hsqrt_ne, hsteinD⟩ := exists_augmented_output_stein Astar C Kstar hR hstein
  let D : Matrix (p ⊕ m) n ℝ := fromRows C (√μ • Kstar)
  have hobsD : IsObservable Astar D := by
    rw [isObservable_iff_forall_eq_zero]
    intro x hx
    have hCA_and_KA : ∀ k : ℕ, C *ᵥ ((Astar ^ k) *ᵥ x) = 0 ∧
        Kstar *ᵥ ((Astar ^ k) *ᵥ x) = 0 := fun k ↦ by
      have hDk : D *ᵥ ((Astar ^ k) *ᵥ x) = 0 := by simpa only [mulVec_mulVec] using hx k
      dsimp only [D] at hDk; rw [fromRows_mulVec] at hDk
      have hinl : C *ᵥ ((Astar ^ k) *ᵥ x) = 0 :=
        funext fun i ↦ by simpa using congrFun hDk (Sum.inl i)
      have hinr : (√μ • Kstar) *ᵥ ((Astar ^ k) *ᵥ x) = 0 :=
        funext fun j ↦ by simpa using congrFun hDk (Sum.inr j)
      rw [smul_mulVec] at hinr
      exact ⟨hinl, (smul_eq_zero.mp hinr).resolve_left hsqrt_ne⟩
    have hpow_eq : ∀ k : ℕ, (Astar ^ k) *ᵥ x = (A ^ k) *ᵥ x := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hstep : Astar *ᵥ ((Astar ^ k) *ᵥ x) = A *ᵥ ((Astar ^ k) *ᵥ x) := by
          dsimp only [Astar]
          rw [sub_mulVec, ← mulVec_mulVec, (hCA_and_KA k).2, mulVec_zero, sub_zero]
        rw [pow_succ', ← mulVec_mulVec, hstep, ih, mulVec_mulVec, ← pow_succ']
    refine (isObservable_iff_forall_eq_zero.mp hobs) x fun k ↦ ?_
    rw [← mulVec_mulVec, ← hpow_eq k]; exact (hCA_and_KA k).1
  exact posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub_of_isObservable
    hAstar_stab hPstar_psd hsteinD hobsD

end ControllableStabilizable

/-! ### Concrete `Fin 2` witnesses: golden-ratio DARE vs. negative root and undetectable mode -/

section FinTwoWitnesses

private lemma riccatiStep_smul_one_fin_two {c : ℝ} (hc : 1 + c ≠ 0) (hsq : c ^ 2 = c + 1) :
    riccatiStep
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let : Invertible (1 + c) := invertibleOfNonzero hc
  have hS : lqrControlHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (c • 1) = (1 + c) • 1 := by
    rw [lqrControlHessian_def, transpose_one, Matrix.one_mul, Matrix.mul_one, add_smul, one_smul]
  rw [riccatiStep_def, hS, Matrix.inv_smul (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 + c) (by simp),
    inv_one, invOf_eq_inv]
  simp only [transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul]
  rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) + c • 1 = (1 + c) • 1 by rw [add_smul, one_smul],
    ← sub_smul]
  congr 1; field_simp [hc]; linarith [hsq]

/-- On `Fin 2`, for the unstable decoupled plant `(1, 1, 1, 1)`, the golden-ratio scalar multiple
`((1 + √5) / 2) • 1` is the stabilizing DARE solution (`IsStabilizingDARE 1 1 1 1`). -/
theorem isStabilizingDARE_goldenRatio_smul_one_fin_two :
    IsStabilizingDARE
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (((1 + √5) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  set p : ℝ := (1 + √5) / 2
  have hsqrt_pos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have h1p_ne : 1 + p ≠ 0 := by linarith
  have hp_sq : p ^ 2 = p + 1 := by dsimp [p]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [isStabilizingDARE_iff]
  refine ⟨(PosDef.one.smul hp_pos).posSemidef, riccatiStep_smul_one_fin_two h1p_ne hp_sq, ?_⟩
  let One2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let : Invertible (1 + p) := invertibleOfNonzero h1p_ne
  have hS : lqrControlHessian One2 One2 (p • One2) = (1 + p) • One2 := by
    rw [lqrControlHessian_def, transpose_one, Matrix.one_mul, Matrix.mul_one, add_smul, one_smul]
  have hgain : lqrGain One2 One2 One2 (p • One2) = ((1 + p)⁻¹ * p) • One2 := by
    rw [lqrGain_def, hS, Matrix.inv_smul One2 (1 + p) (by simp [One2]), inv_one, invOf_eq_inv]
    simp only [One2, transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul, mul_comm p]
  have hcl : One2 - One2 * lqrGain One2 One2 One2 (p • One2) = (1 + p)⁻¹ • One2 := by
    rw [Matrix.one_mul, hgain,
      show One2 - ((1 + p)⁻¹ * p) • One2 = (1 - (1 + p)⁻¹ * p) • One2 by rw [sub_smul, one_smul]]
    congr 1; field_simp [h1p_ne]; ring
  change (One2 - One2 * lqrGain One2 One2 One2 (p • One2)).IsSchurStable
  rw [hcl]
  exact isSchurStable_smul_one <|
    (abs_of_pos (by positivity)).trans_lt (inv_lt_one_of_one_lt₀ (by linarith))

/-- On `Fin 2`, the conjugate root `((1 - √5) / 2) • 1` also solves the algebraic Riccati
fixed-point equation `riccatiStep 1 1 1 1 P_neg = P_neg`. -/
theorem riccatiStep_conjGoldenRatio_smul_one_fin_two :
    riccatiStep
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (((1 - √5) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      ((1 - √5) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  set q : ℝ := (1 - √5) / 2
  have hsqrt_lt : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1q_ne : 1 + q ≠ 0 := by dsimp [q]; linarith
  have hq_sq : q ^ 2 = q + 1 := by dsimp [q]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  exact riccatiStep_smul_one_fin_two h1q_ne hq_sq

/-- On `Fin 2`, the negative DARE root `((1 - √5) / 2) • 1` is **not** a stabilizing DARE
solution. -/
theorem not_isStabilizingDARE_conjGoldenRatio_smul_one_fin_two :
    ¬ IsStabilizingDARE
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (((1 - √5) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [isStabilizingDARE_iff]; rintro ⟨hpsd, -, -⟩
  have hdiag : 0 ≤ (((1 - √5) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := hpsd.diag_nonneg
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at hdiag
  have hsqrt_gt : 1 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- Nontrivial positive and negative witnesses for `Matrix.IsStabilizingDARE` on `Fin 2`. -/
theorem exists_isStabilizingDARE_and_not_fin_two :
    (∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        IsStabilizingDARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 P) ∧
      ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        riccatiStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 P = P ∧
          ¬ IsStabilizingDARE (1 : Matrix (Fin 2) (Fin 2) ℝ)
              (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 P :=
  ⟨⟨((1 + √5) / 2 : ℝ) • 1, isStabilizingDARE_goldenRatio_smul_one_fin_two⟩,
    ⟨((1 - √5) / 2 : ℝ) • 1, riccatiStep_conjGoldenRatio_smul_one_fin_two,
      not_isStabilizingDARE_conjGoldenRatio_smul_one_fin_two⟩⟩

/-- **Undetectable neutral-mode witness on `Fin 2`**: for `(A, B, C, R) = (1, 1, 0, 1)`, `(A, B)` is
stabilizable yet `(A, C)` is not detectable, `P = 0` solves `riccatiStep 1 1 0 1 0 = 0`, yet the
closed-loop matrix `1 - 1 * lqrGain 1 1 1 0 = 1` is **not** Schur stable. -/
theorem riccatiStep_undetectable_zero_fin_two :
    let One2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Zero2 : Matrix (Fin 2) (Fin 2) ℝ := 0
    IsStabilizable One2 One2 ∧
      ¬ IsDetectable One2 Zero2 ∧
      riccatiStep One2 One2 Zero2 One2 Zero2 = Zero2 ∧
      (∀ k : ℕ, riccatiIter One2 One2 Zero2 One2 Zero2 k = Zero2) ∧
      ¬ (One2 - One2 * lqrGain One2 One2 One2 Zero2).IsSchurStable := by
  intro One2 Zero2
  have hricc : riccatiStep One2 One2 Zero2 One2 Zero2 = Zero2 := by
    simp [One2, Zero2, riccatiStep_def, lqrControlHessian_def]
  refine ⟨⟨One2, ?_⟩, ?_, hricc, ?_, ?_⟩
  · simpa [One2] using (isSchurStable_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable)
  · rw [isDetectable_iff]; rintro ⟨L, hL⟩
    rw [Matrix.mul_zero, sub_zero] at hL; exact not_isSchurStable_one_fin_two hL
  · intro k; induction k with
    | zero => rfl
    | succ k ih => rw [riccatiIter_succ, ih, hricc]
  · have hgain : lqrGain One2 One2 One2 Zero2 = 0 := by
      simp [One2, Zero2, lqrGain_def, lqrControlHessian_def]
    rw [hgain, Matrix.mul_zero, sub_zero]
    exact not_isSchurStable_one_fin_two

end FinTwoWitnesses

end Matrix
