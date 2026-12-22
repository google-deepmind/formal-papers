module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Nonlinear Discrete-Time Closed-Loop Tracking and Quadratic Taylor Bounds

Foundational tools for local linearization error analysis and closed-loop trajectory tracking
bounds for discrete-time nonlinear control systems:

1. **Sharp first-order quadratic Taylor remainder bounds (`namespace Optimization`)**:
   - `Optimization.norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith`: on any real normed spaces,
     if a Fréchet derivative field `A` is `K`-Lipschitz on a convex set `Ω` containing `x` and
     `x + p`, then `‖g (x + p) - g x - A x p‖ ≤ ((K : ℝ) / 2) * ‖p‖ ^ 2`.
   - `Optimization.norm_sub_fderiv_self_le_half_mul_sq_of_lipschitzOnWith`: specialization to
     `A = fderiv ℝ g`.
2. **Time-varying discrete state-transition matrices and `ℓ²` row/vector bounds
   (`namespace Matrix`)**:
   - `Matrix.ltvStateTransition`: backward-ordered state-transition product
     $\Phi_{s, j} = A_{s-1} \cdots A_j$ for $s > j$ and $I_n$ for $s \le j$, with left/right
     step identities and the cocycle property `Matrix.ltvStateTransition_mul_ltvStateTransition`.
   - `Matrix.l2_opNorm_row_eq_norm_toLp`, `Matrix.l2_opNorm_row_mul_eq_norm_toLp`,
     `Matrix.l2_opNorm_mulVec_toLp_le`, `Matrix.abs_dotProduct_le_norm_row_mul_norm`, and
     `Matrix.norm_toLp_sumElim_sq`.
3. **Perturbed LTV rollouts and nonlinear closed-loop tracking (`namespace Dynamics`)**:
   - `Dynamics.ltvPerturbed_eq_sum`, `Dynamics.norm_toLp_ltvPerturbed_le`, and
     `Dynamics.abs_dotProduct_ltvPerturbed_le`.
   - `Dynamics.norm_toLp_nonlinearTracking_le`, `Dynamics.abs_dotProduct_nonlinearTracking_le`,
     and the inductive ball-invariance tracking theorem
     `Dynamics.norm_toLp_nonlinearTracking_le_of_lipschitzOnWith`.
4. **Non-vacuity and sharpness witnesses**:
   - `Dynamics.exists_fin2_ltvPerturbed_tracking_witness` on `Fin 2`.
   - `Dynamics.exists_nonlinearTracking_ballInvariance_witness` on `Fin 1`.
   - `Dynamics.exists_cubic_local_lipschitz_exit_counterexample` for $g(z, u) = z^3$.

## Main declarations

- `Optimization.norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith`,
  `Optimization.norm_sub_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith`,
  `Optimization.norm_sub_fderiv_self_le_half_mul_sq_of_lipschitzOnWith`,
  `Optimization.norm_sub_sub_fderiv_self_le_half_mul_sq_of_lipschitzOnWith`.
- `Matrix.ltvStateTransition`, `Matrix.ltvStateTransition_def`,
  `Matrix.ltvStateTransition_self`, `Matrix.ltvStateTransition_of_le`,
  `Matrix.ltvStateTransition_succ_left`, `Matrix.ltvStateTransition_succ_self`,
  `Matrix.ltvStateTransition_succ_right`, `Matrix.ltvStateTransition_mul_ltvStateTransition`,
  `Matrix.l2_opNorm_mulVec_toLp_le`, `Matrix.l2_opNorm_row_eq_norm_toLp`,
  `Matrix.l2_opNorm_row_mul_eq_norm_toLp`, `Matrix.abs_dotProduct_mulVec_le`,
  `Matrix.abs_dotProduct_le_norm_row_mul_norm`, `Matrix.norm_toLp_sumElim_sq`.
- `Dynamics.ltvPerturbed_eq_sum`, `Dynamics.norm_toLp_ltvPerturbed_le`,
  `Dynamics.abs_dotProduct_ltvPerturbed_le`, `Dynamics.abs_dotProduct_ltvPerturbed_le_row`,
  `Dynamics.nonlinearStepRemainder`, `Dynamics.norm_toLp_nonlinearTracking_le`,
  `Dynamics.norm_toLp_nonlinearTracking_le_of_nonneg`,
  `Dynamics.abs_dotProduct_nonlinearTracking_le`,
  `Dynamics.abs_dotProduct_nonlinearTracking_le_row`,
  `Dynamics.norm_toLp_nonlinearTracking_le_of_lipschitzOnWith`.
- `Dynamics.exists_fin2_ltvPerturbed_tracking_witness`,
  `Dynamics.exists_nonlinearTracking_ballInvariance_witness`,
  `Dynamics.exists_cubic_local_lipschitz_exit_counterexample`.

## References

* Jihoon Hong, Alice Chan, Qiyue Dai, Julian Skifstad, Glen Chou, *Activation Steering of Video
  Generation Models via Reduced-Order Linear Optimal Control*, arXiv:2606.04775 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-! ## Part 1: Sharp First-Order Quadratic Taylor Remainder Bounds -/

namespace Optimization

section TaylorRemainder

private lemma add_smul_mem_of_convex {X : Type*} [AddCommGroup X] [Module ℝ X]
    {Ω : Set X} (hΩ : Convex ℝ Ω) {x p : X} (hx : x ∈ Ω) (hxp : x + p ∈ Ω)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : x + τ • p ∈ Ω := by
  have heq : x + τ • p = (1 - τ) • x + τ • (x + p) := by
    rw [smul_add, sub_smul, one_smul]
    abel
  rw [heq]
  exact hΩ hx hxp (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)

/-- Sharp first-order quadratic Taylor remainder bound for a `K`-Lipschitz derivative field `A`
on a convex set `Ω` containing `x` and `x + p`:
`‖g (x + p) - g x - A x p‖ ≤ ((K : ℝ) / 2) * ‖p‖ ^ 2`. -/
theorem norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set X} {g : X → Y} {A : X → (X →L[ℝ] Y)} {K : NNReal} {x p : X}
    (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hxp : x + p ∈ Ω)
    (hL : LipschitzOnWith K A Ω)
    (hg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt g (A (x + τ • p)) (x + τ • p)) :
    ‖g (x + p) - g x - A x p‖ ≤ ((K : ℝ) / 2) * ‖p‖ ^ 2 := by
  let r : ℝ → Y := fun τ ↦ g (x + τ • p) - g x - τ • A x p
  let r' : ℝ → Y := fun τ ↦ (A (x + τ • p) - A x) p
  have hr_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r' t) t := by
    intro t ht
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • p) p t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const p).const_add x
    have hg_line : HasDerivAt (fun τ : ℝ ↦ g (x + τ • p)) (A (x + t • p) p) t :=
      (hg t ht).comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ • A x p) (A x p) t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (A x p)
    exact ((hg_line.sub_const (g x)).sub hlin).congr_deriv rfl
  let B : ℝ → ℝ := fun t ↦ ((K : ℝ) / 2) * ‖p‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ (K : ℝ) * ‖p‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert hsq.const_mul (((K : ℝ) / 2) * ‖p‖ ^ 2) using 1
    simp only [B']
    ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖r' t‖ ≤ B' t := by
    intro t ht
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have hmem : x + t • p ∈ Ω := add_smul_mem_of_convex hΩ hx hxp ht_cc
    have hlip : ‖A (x + t • p) - A x‖ ≤ (K : ℝ) * (t * ‖p‖) := by
      have hdist := hL.dist_le_mul (x + t • p) hmem x hx
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_cc.1] at hdist
      exact hdist
    calc ‖r' t‖
        ≤ ‖A (x + t • p) - A x‖ * ‖p‖ := ContinuousLinearMap.le_opNorm _ p
      _ ≤ ((K : ℝ) * (t * ‖p‖)) * ‖p‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg p)
      _ = B' t := by simp only [B']; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hr_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hr_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [r, B]) hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [r, B, one_smul, one_pow, mul_one] using hres

/-- Endpoint-difference form of `Optimization.norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith`
for `x, y ∈ Ω`. -/
theorem norm_sub_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set X} {g : X → Y} {A : X → (X →L[ℝ] Y)} {K : NNReal} {x y : X}
    (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hL : LipschitzOnWith K A Ω)
    (hg : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt g (A (x + τ • (y - x))) (x + τ • (y - x))) :
    ‖g y - g x - A x (y - x)‖ ≤ ((K : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  have hxp : x + (y - x) ∈ Ω := by simpa only [add_sub_cancel] using hy
  simpa only [add_sub_cancel] using
    norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith hΩ hx hxp hL hg

/-- Sharp first-order quadratic Taylor remainder bound for `fderiv ℝ g` when `fderiv ℝ g` is
`K`-Lipschitz on a convex set `Ω` containing `x` and `x + p` and `g` is differentiable along
the connecting line segment. -/
theorem norm_sub_fderiv_self_le_half_mul_sq_of_lipschitzOnWith
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set X} {g : X → Y} {K : NNReal} {x p : X}
    (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hxp : x + p ∈ Ω)
    (hL : LipschitzOnWith K (fderiv ℝ g) Ω)
    (hg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g (x + τ • p)) :
    ‖g (x + p) - g x - fderiv ℝ g x p‖ ≤ ((K : ℝ) / 2) * ‖p‖ ^ 2 :=
  norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith hΩ hx hxp hL
    fun τ hτ ↦ (hg τ hτ).hasFDerivAt

/-- Endpoint-difference form of
`Optimization.norm_sub_fderiv_self_le_half_mul_sq_of_lipschitzOnWith` for `x, y ∈ Ω`. -/
theorem norm_sub_sub_fderiv_self_le_half_mul_sq_of_lipschitzOnWith
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set X} {g : X → Y} {K : NNReal} {x y : X}
    (hΩ : Convex ℝ Ω) (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hL : LipschitzOnWith K (fderiv ℝ g) Ω)
    (hg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g (x + τ • (y - x))) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ ((K : ℝ) / 2) * ‖y - x‖ ^ 2 :=
  norm_sub_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith hΩ hx hy hL
    fun τ hτ ↦ (hg τ hτ).hasFDerivAt

end TaylorRemainder

end Optimization

/-! ## Part 2: Discrete Time-Varying State-Transition Matrix and `ℓ²` Bounds -/

namespace Matrix

section LtvStateTransition

variable {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]

/-- Discrete-time linear time-varying (LTV) state-transition matrix `Φ_{s, j}` for
`A : ℕ → Matrix n n R`: equals `1` when `s ≤ j`, and `A (s - 1) * ⋯ * A j` when `s > j`. -/
def ltvStateTransition (A : ℕ → Matrix n n R) : ℕ → ℕ → Matrix n n R
  | 0, _ => 1
  | k + 1, j => if j ≤ k then A k * ltvStateTransition A k j else 1

/-- Definitional unfolding of `Matrix.ltvStateTransition`. -/
theorem ltvStateTransition_def (A : ℕ → Matrix n n R) (s j : ℕ) :
    ltvStateTransition A s j =
      if j < s then A (s - 1) * ltvStateTransition A (s - 1) j else 1 := by
  cases s with
  | zero => simp [ltvStateTransition]
  | succ k =>
    simp only [ltvStateTransition, Nat.lt_succ_iff, Nat.add_sub_cancel]

/-- When `s ≤ j`, the LTV state-transition matrix `Matrix.ltvStateTransition A s j` equals `1`. -/
theorem ltvStateTransition_of_le (A : ℕ → Matrix n n R) {s j : ℕ} (h : s ≤ j) :
    ltvStateTransition A s j = 1 := by
  rw [ltvStateTransition_def, ite_eq_right]
  intro hlt
  exact (not_lt.mpr h hlt).elim

/-- At equal time indices `j`, `Matrix.ltvStateTransition A j j = 1`. -/
@[simp, grind =]
lemma ltvStateTransition_self (A : ℕ → Matrix n n R) (j : ℕ) :
    ltvStateTransition A j j = 1 :=
  ltvStateTransition_of_le A le_rfl

/-- Left step recurrence for `Matrix.ltvStateTransition`: for `j ≤ s`,
`ltvStateTransition A (s + 1) j = A s * ltvStateTransition A s j`. -/
theorem ltvStateTransition_succ_left (A : ℕ → Matrix n n R) {s j : ℕ} (h : j ≤ s) :
    ltvStateTransition A (s + 1) j = A s * ltvStateTransition A s j := by
  simp [ltvStateTransition, h]

/-- Single-step specialization `Matrix.ltvStateTransition A (j + 1) j = A j`. -/
@[simp, grind =]
lemma ltvStateTransition_succ_self (A : ℕ → Matrix n n R) (j : ℕ) :
    ltvStateTransition A (j + 1) j = A j := by
  rw [ltvStateTransition_succ_left A le_rfl, ltvStateTransition_self, Matrix.mul_one]

/-- Right step recurrence for `Matrix.ltvStateTransition`: for `j < s`,
`ltvStateTransition A s j = ltvStateTransition A s (j + 1) * A j`. -/
theorem ltvStateTransition_succ_right (A : ℕ → Matrix n n R) {s j : ℕ} (h : j < s) :
    ltvStateTransition A s j = ltvStateTransition A s (j + 1) * A j := by
  induction s with
  | zero => exact (Nat.not_lt_zero j h).elim
  | succ k ih =>
    have hjk : j ≤ k := Nat.lt_succ_iff.mp h
    rw [ltvStateTransition_succ_left A hjk]
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp
    · rw [ih hlt, ltvStateTransition_succ_left A hlt, Matrix.mul_assoc]

/-- Semigroup / cocycle identity for `Matrix.ltvStateTransition`: for `j ≤ k` and `k ≤ s`,
`ltvStateTransition A s k * ltvStateTransition A k j = ltvStateTransition A s j`. -/
theorem ltvStateTransition_mul_ltvStateTransition (A : ℕ → Matrix n n R) {s k j : ℕ}
    (hjk : j ≤ k) (hks : k ≤ s) :
    ltvStateTransition A s k * ltvStateTransition A k j = ltvStateTransition A s j := by
  induction s with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hks
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hks with rfl | hkm
    · rw [ltvStateTransition_self, Matrix.one_mul]
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hkm
      rw [ltvStateTransition_succ_left A hkm', Matrix.mul_assoc, ih hkm',
        ltvStateTransition_succ_left A (hjk.trans hkm')]

end LtvStateTransition

section L2NormBounds

open scoped Matrix.Norms.L2Operator InnerProductSpace

/-- Matrix-vector product `ℓ²` norm bound: `‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖`. -/
theorem l2_opNorm_mulVec_toLp_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ :=
  M.l2_opNorm_mulVec (WithLp.toLp 2 x)

private lemma norm_toLp_finOne_eq_abs (c : ℝ) :
    ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖ = |c| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma replicateRow_finOne_mulVec_eq {n : Type*} [Fintype n] (v x : n → ℝ) :
    Matrix.replicateRow (Fin 1) v *ᵥ x = fun _ ↦ v ⬝ᵥ x := by
  ext i
  simp [Matrix.mulVec, Matrix.replicateRow_apply, dotProduct]

/-- The `ℓ²` operator norm of the `1 × n` row matrix `Matrix.replicateRow (Fin 1) v` equals
the Euclidean norm `‖WithLp.toLp 2 v‖`. -/
theorem l2_opNorm_row_eq_norm_toLp {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    ‖Matrix.replicateRow (Fin 1) v‖ = ‖WithLp.toLp 2 v‖ := by
  let R : Matrix (Fin 1) n ℝ := Matrix.replicateRow (Fin 1) v
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) R
  have hT_norm : ‖R‖ = ‖T‖ := Matrix.l2_opNorm_def R
  have hT_apply : ∀ x : EuclideanSpace ℝ n, ‖T x‖ = |⟪WithLp.toLp 2 v, x⟫_ℝ| := by
    intro x
    have hof : T x = WithLp.toLp 2 (R *ᵥ x.ofLp) := rfl
    rw [hof, replicateRow_finOne_mulVec_eq, norm_toLp_finOne_eq_abs,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hT_norm]
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (norm_nonneg (WithLp.toLp 2 v)) fun x ↦ ?_
    rw [hT_apply x]
    exact abs_real_inner_le_norm (WithLp.toLp 2 v) x
  · have hle := T.le_opNorm (WithLp.toLp 2 v)
    rw [hT_apply, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hle
    rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 v)) with h0 | hpos
    · rw [← h0]
      exact norm_nonneg T
    · exact le_of_mul_le_mul_right hle hpos

/-- The `ℓ²` operator norm of `(Matrix.replicateRow (Fin 1) v) * M` equals
`‖WithLp.toLp 2 (Mᵀ *ᵥ v)‖`. -/
theorem l2_opNorm_row_mul_eq_norm_toLp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (v : m → ℝ) (M : Matrix m n ℝ) :
    ‖Matrix.replicateRow (Fin 1) v * M‖ = ‖WithLp.toLp 2 (Mᵀ *ᵥ v)‖ := by
  rw [← Matrix.replicateRow_vecMul, ← Matrix.mulVec_transpose, l2_opNorm_row_eq_norm_toLp]

/-- Cauchy–Schwarz bound for the Euclidean dot product via `WithLp.toLp 2`. -/
theorem abs_dotProduct_le_norm_toLp {n : Type*} [Fintype n] (v x : n → ℝ) :
    |v ⬝ᵥ x| ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 x‖ := by
  have hin : ⟪WithLp.toLp 2 v, WithLp.toLp 2 x⟫_ℝ = v ⬝ᵥ x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [← hin]
  exact abs_real_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 x)

/-- Adjoint Cauchy–Schwarz bound `|v ⬝ᵥ (M *ᵥ x)| ≤ ‖WithLp.toLp 2 (Mᵀ *ᵥ v)‖ * ‖WithLp.toLp 2 x‖`.
-/
theorem abs_dotProduct_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (v : m → ℝ) (M : Matrix m n ℝ) (x : n → ℝ) :
    |v ⬝ᵥ (M *ᵥ x)| ≤ ‖WithLp.toLp 2 (Mᵀ *ᵥ v)‖ * ‖WithLp.toLp 2 x‖ := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact abs_dotProduct_le_norm_toLp (Mᵀ *ᵥ v) x

/-- Linear-functional operator-norm bound via the `1 × n` row product
`‖Matrix.replicateRow (Fin 1) v * M‖`. -/
theorem abs_dotProduct_le_norm_row_mul_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (v : m → ℝ) (M : Matrix m n ℝ) (x : n → ℝ) :
    |v ⬝ᵥ (M *ᵥ x)| ≤ ‖Matrix.replicateRow (Fin 1) v * M‖ * ‖WithLp.toLp 2 x‖ := by
  rw [l2_opNorm_row_mul_eq_norm_toLp]
  exact abs_dotProduct_mulVec_le v M x

/-- Squared Euclidean norm identity for stacked vectors `Sum.elim a b` in
`EuclideanSpace ℝ (n ⊕ m)`. -/
theorem norm_toLp_sumElim_sq {n m : Type*} [Fintype n] [Fintype m]
    (a : n → ℝ) (b : m → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim a b)‖ ^ 2 =
      ‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 b‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  simp

/-- Squared Euclidean norm bound for the feedback-stacked vector `Sum.elim x (-(K *ᵥ x))`. -/
theorem norm_toLp_sumElim_neg_mulVec_sq_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (K : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim x (-(K *ᵥ x)))‖ ^ 2 ≤
      (1 + ‖K‖ ^ 2) * ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [norm_toLp_sumElim_sq, show WithLp.toLp 2 (-(K *ᵥ x)) = -WithLp.toLp 2 (K *ᵥ x) from rfl,
    norm_neg]
  have hk : ‖WithLp.toLp 2 (K *ᵥ x)‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec_toLp_le K x) 2
  nlinarith

/-- Euclidean norm bound for the feedback-stacked vector `Sum.elim x (-(K *ᵥ x))`. -/
theorem norm_toLp_sumElim_neg_mulVec_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (K : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim x (-(K *ᵥ x)))‖ ≤
      Real.sqrt (1 + ‖K‖ ^ 2) * ‖WithLp.toLp 2 x‖ := by
  have hsq : ‖WithLp.toLp 2 (Sum.elim x (-(K *ᵥ x)))‖ ^ 2 ≤
      (Real.sqrt (1 + ‖K‖ ^ 2) * ‖WithLp.toLp 2 x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact norm_toLp_sumElim_neg_mulVec_sq_le K x
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

end L2NormBounds

end Matrix

/-! ## Part 3: Perturbed LTV Rollouts and Nonlinear Closed-Loop Tracking -/

namespace Dynamics

open scoped Matrix

section PerturbedLtv

open scoped Matrix.Norms.L2Operator

private lemma mulVec_sum_finset {R ι n : Type*} [Fintype n] [Semiring R]
    (A : Matrix n n R) (s : Finset ι) (f : ι → n → R) :
    A *ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, A *ᵥ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, Matrix.mulVec_add, ih]

/-- Exact variation-of-constants unrolling identity for a perturbed linear time-varying
recurrence `δz (i + 1) = Ahat i *ᵥ δz i + d i` over `i ∈ [s₀, s)` with `s₀ ≤ s`. -/
theorem ltvPerturbed_eq_sum {R n : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (δz : ℕ → n → R) (Ahat : ℕ → Matrix n n R) (d : ℕ → n → R)
    {s₀ s : ℕ} (hs : s₀ ≤ s)
    (hstep : ∀ i ∈ Finset.Ico s₀ s, δz (i + 1) = Ahat i *ᵥ δz i + d i) :
    δz s = Matrix.ltvStateTransition Ahat s s₀ *ᵥ δz s₀ +
      ∑ i ∈ Finset.Ico s₀ s, Matrix.ltvStateTransition Ahat s (i + 1) *ᵥ d i := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep_k : ∀ i ∈ Finset.Ico s₀ k, δz (i + 1) = Ahat i *ᵥ δz i + d i :=
      fun i hi ↦ hstep i (Finset.Ico_subset_Ico_right (Nat.le_succ k) hi)
    have hlast : δz (k + 1) = Ahat k *ᵥ δz k + d k :=
      hstep k (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_self k⟩)
    rw [hlast, ih hstep_k, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.ltvStateTransition_succ_left Ahat hk, Finset.sum_Ico_succ_top hk,
      Matrix.ltvStateTransition_self, Matrix.one_mulVec, ← add_assoc, mulVec_sum_finset]
    congr 2
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i + 1 ≤ k := (Finset.mem_Ico.mp hi).2
    rw [Matrix.mulVec_mulVec, Matrix.ltvStateTransition_succ_left Ahat hi_le]

/-- Euclidean norm unrolling bound for a perturbed LTV recurrence
`δz (i + 1) = Ahat i *ᵥ δz i + d i` over `i ∈ [s₀, s)`. -/
theorem norm_toLp_ltvPerturbed_le {n : Type*} [Fintype n] [DecidableEq n]
    {δz : ℕ → n → ℝ} {Ahat : ℕ → Matrix n n ℝ} {d : ℕ → n → ℝ}
    {s₀ s : ℕ} (hs : s₀ ≤ s)
    (hstep : ∀ i ∈ Finset.Ico s₀ s, δz (i + 1) = Ahat i *ᵥ δz i + d i) :
    ‖WithLp.toLp 2 (δz s)‖ ≤
      ‖Matrix.ltvStateTransition Ahat s s₀‖ * ‖WithLp.toLp 2 (δz s₀)‖ +
        ∑ i ∈ Finset.Ico s₀ s,
          ‖Matrix.ltvStateTransition Ahat s (i + 1)‖ * ‖WithLp.toLp 2 (d i)‖ := by
  have heq := ltvPerturbed_eq_sum δz Ahat d hs hstep
  have htoLp : WithLp.toLp 2 (δz s) =
      WithLp.toLp 2 (Matrix.ltvStateTransition Ahat s s₀ *ᵥ δz s₀) +
        ∑ i ∈ Finset.Ico s₀ s,
          WithLp.toLp 2 (Matrix.ltvStateTransition Ahat s (i + 1) *ᵥ d i) := by
    rw [heq]
    simp only [WithLp.toLp_add, WithLp.toLp_sum]
  rw [htoLp]
  refine (norm_add_le _ _).trans (add_le_add
    (Matrix.l2_opNorm_mulVec_toLp_le _ _) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact Matrix.l2_opNorm_mulVec_toLp_le _ _

/-- Linear-functional tracking bound `|v ⬝ᵥ δz s|` for a perturbed LTV recurrence via transpose
state-transition products `(Φ_{s, j})ᵀ *ᵥ v`. -/
theorem abs_dotProduct_ltvPerturbed_le {n : Type*} [Fintype n] [DecidableEq n]
    (v : n → ℝ) {δz : ℕ → n → ℝ} {Ahat : ℕ → Matrix n n ℝ} {d : ℕ → n → ℝ}
    {s₀ s : ℕ} (hs : s₀ ≤ s)
    (hstep : ∀ i ∈ Finset.Ico s₀ s, δz (i + 1) = Ahat i *ᵥ δz i + d i) :
    |v ⬝ᵥ δz s| ≤
      ‖WithLp.toLp 2 ((Matrix.ltvStateTransition Ahat s s₀)ᵀ *ᵥ v)‖ *
          ‖WithLp.toLp 2 (δz s₀)‖ +
        ∑ i ∈ Finset.Ico s₀ s,
          ‖WithLp.toLp 2 ((Matrix.ltvStateTransition Ahat s (i + 1))ᵀ *ᵥ v)‖ *
            ‖WithLp.toLp 2 (d i)‖ := by
  have heq := ltvPerturbed_eq_sum δz Ahat d hs hstep
  rw [heq, dotProduct_add, dotProduct_sum]
  refine (abs_add_le _ _).trans (add_le_add (Matrix.abs_dotProduct_mulVec_le v _ _) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact Matrix.abs_dotProduct_mulVec_le v _ _

/-- Linear-functional tracking bound `|v ⬝ᵥ δz s|` expressed in terms of the row-vector operator
norms `‖Matrix.replicateRow (Fin 1) v * Matrix.ltvStateTransition Ahat s j‖`. -/
theorem abs_dotProduct_ltvPerturbed_le_row {n : Type*} [Fintype n] [DecidableEq n]
    (v : n → ℝ) {δz : ℕ → n → ℝ} {Ahat : ℕ → Matrix n n ℝ} {d : ℕ → n → ℝ}
    {s₀ s : ℕ} (hs : s₀ ≤ s)
    (hstep : ∀ i ∈ Finset.Ico s₀ s, δz (i + 1) = Ahat i *ᵥ δz i + d i) :
    |v ⬝ᵥ δz s| ≤
      ‖Matrix.replicateRow (Fin 1) v * Matrix.ltvStateTransition Ahat s s₀‖ *
          ‖WithLp.toLp 2 (δz s₀)‖ +
        ∑ i ∈ Finset.Ico s₀ s,
          ‖Matrix.replicateRow (Fin 1) v * Matrix.ltvStateTransition Ahat s (i + 1)‖ *
            ‖WithLp.toLp 2 (d i)‖ := by
  simpa only [Matrix.l2_opNorm_row_mul_eq_norm_toLp] using
    abs_dotProduct_ltvPerturbed_le v hs hstep

end PerturbedLtv

section NonlinearTracking

open scoped Matrix.Norms.L2Operator

/-- First-order linearization remainder of the time-varying nonlinear transition `g i` around the
nominal trajectory `(zBar i, uBar i)` under perturbations `(dz, du)`. -/
def nonlinearStepRemainder {n m : Type*} [Fintype n] [Fintype m]
    (g : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Atilde : ℕ → Matrix n n ℝ) (Btilde : ℕ → Matrix n m ℝ)
    (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) (i : ℕ) (dz : n → ℝ) (du : m → ℝ) : n → ℝ :=
  g i (zBar i + dz) (uBar i + du) - g i (zBar i) (uBar i) - Atilde i *ᵥ dz - Btilde i *ᵥ du

/-- Curried definitional identity for `Dynamics.nonlinearStepRemainder`. -/
theorem nonlinearStepRemainder_def {n m : Type*} [Fintype n] [Fintype m]
    (g : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Atilde : ℕ → Matrix n n ℝ) (Btilde : ℕ → Matrix n m ℝ)
    (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) (i : ℕ) :
    nonlinearStepRemainder g Atilde Btilde zBar uBar i = fun dz du ↦
      g i (zBar i + dz) (uBar i + du) - g i (zBar i) (uBar i) -
        Atilde i *ᵥ dz - Btilde i *ᵥ du := rfl

/-- Pointwise evaluation of `Dynamics.nonlinearStepRemainder`. -/
@[simp, grind =]
lemma nonlinearStepRemainder_apply {n m : Type*} [Fintype n] [Fintype m]
    (g : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Atilde : ℕ → Matrix n n ℝ) (Btilde : ℕ → Matrix n m ℝ)
    (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) (i : ℕ) (dz : n → ℝ) (du : m → ℝ) :
    nonlinearStepRemainder g Atilde Btilde zBar uBar i dz du =
      g i (zBar i + dz) (uBar i + du) - g i (zBar i) (uBar i) -
        Atilde i *ᵥ dz - Btilde i *ᵥ du := rfl

/-- Exact closed-loop error recurrence linking nominal trajectory `(zBar, uBar)` and realized
feedback trajectory `(z, u, ω)`. -/
theorem nonlinearTracking_step_eq {n m : Type*} [Fintype n] [Fintype m]
    {g : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {Atilde : ℕ → Matrix n n ℝ} {Btilde : ℕ → Matrix n m ℝ} {K : ℕ → Matrix m n ℝ}
    {zBar z ω : ℕ → n → ℝ} {uBar u : ℕ → m → ℝ} {i : ℕ}
    (hzBar : zBar (i + 1) = g i (zBar i) (uBar i))
    (hz : z (i + 1) = g i (z i) (u i) + ω i)
    (hctrl : u i - uBar i = -(K i *ᵥ (z i - zBar i))) :
    (z (i + 1) - zBar (i + 1)) =
      (Atilde i - Btilde i * K i) *ᵥ (z i - zBar i) +
        (nonlinearStepRemainder g Atilde Btilde zBar uBar i (z i - zBar i)
          (-(K i *ᵥ (z i - zBar i))) + ω i) := by
  have hz_eq : z i = zBar i + (z i - zBar i) := (add_sub_cancel (zBar i) (z i)).symm
  have hu_eq : u i = uBar i + -(K i *ᵥ (z i - zBar i)) := by
    rw [← hctrl, add_sub_cancel]
  rw [hz, hzBar, nonlinearStepRemainder_apply]
  nth_rw 1 [hz_eq, hu_eq]
  rw [Matrix.sub_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  abel

private lemma norm_toLp_nonlinear_disturbance_le {n m : Type*} [Fintype n] [Fintype m]
    {g : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {Atilde : ℕ → Matrix n n ℝ} {Btilde : ℕ → Matrix n m ℝ} {K : ℕ → Matrix m n ℝ}
    {zBar z ω : ℕ → n → ℝ} {uBar : ℕ → m → ℝ} {L ξ : ℕ → ℝ} {i : ℕ}
    (hω : ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i)
    (hrem : ‖WithLp.toLp 2 (nonlinearStepRemainder g Atilde Btilde zBar uBar i
      (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ≤
        (L i / 2) * ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) :
    ‖WithLp.toLp 2 (nonlinearStepRemainder g Atilde Btilde zBar uBar i
      (z i - zBar i) (-(K i *ᵥ (z i - zBar i))) + ω i)‖ ≤
      (L i / 2) * ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2 +
        ξ i := by
  rw [WithLp.toLp_add]
  exact (norm_add_le _ _).trans (add_le_add hrem hω)

/-- **Nonlinear closed-loop tracking norm bound** under local quadratic Taylor remainder bounds
and disturbance bounds along `[s₀, s)`. -/
theorem norm_toLp_nonlinearTracking_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {g : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {Atilde : ℕ → Matrix n n ℝ} {Btilde : ℕ → Matrix n m ℝ} {K : ℕ → Matrix m n ℝ}
    {zBar z ω : ℕ → n → ℝ} {uBar u : ℕ → m → ℝ} {L ξ : ℕ → ℝ}
    {s₀ s : ℕ} (hs : s₀ ≤ s)
    (hzBar : ∀ i ∈ Finset.Ico s₀ s, zBar (i + 1) = g i (zBar i) (uBar i))
    (hz : ∀ i ∈ Finset.Ico s₀ s, z (i + 1) = g i (z i) (u i) + ω i)
    (hctrl : ∀ i ∈ Finset.Ico s₀ s, u i - uBar i = -(K i *ᵥ (z i - zBar i)))
    (hω : ∀ i ∈ Finset.Ico s₀ s, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i)
    (hrem : ∀ i ∈ Finset.Ico s₀ s,
      ‖WithLp.toLp 2 (nonlinearStepRemainder g Atilde Btilde zBar uBar i
        (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ≤
          (L i / 2) *
            ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) :
    let Ahat := fun i ↦ Atilde i - Btilde i * K i
    ‖WithLp.toLp 2 (z s - zBar s)‖ ≤
      ‖Matrix.ltvStateTransition Ahat s s₀‖ * ‖WithLp.toLp 2 (z s₀ - zBar s₀)‖ +
        ∑ i ∈ Finset.Ico s₀ s,
          ‖Matrix.ltvStateTransition Ahat s (i + 1)‖ *
            ((L i / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2 +
              ξ i) := by
  intro Ahat
  let δz : ℕ → n → ℝ := fun i ↦ z i - zBar i
  let d : ℕ → n → ℝ := fun i ↦
    nonlinearStepRemainder g Atilde Btilde zBar uBar i (δz i) (-(K i *ᵥ δz i)) + ω i
  have hstep : ∀ i ∈ Finset.Ico s₀ s, δz (i + 1) = Ahat i *ᵥ δz i + d i := fun i hi ↦
    nonlinearTracking_step_eq (hzBar i hi) (hz i hi) (hctrl i hi)
  refine (norm_toLp_ltvPerturbed_le hs hstep).trans (add_le_add le_rfl ?_)
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact norm_toLp_nonlinear_disturbance_le (hω i hi) (hrem i hi)

/-- State-norm-squared corollary of `Dynamics.norm_toLp_nonlinearTracking_le` when `0 ≤ L i`. -/
theorem norm_toLp_nonlinearTracking_le_of_nonneg {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m]
    {g : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {Atilde : ℕ → Matrix n n ℝ} {Btilde : ℕ → Matrix n m ℝ} {K : ℕ → Matrix m n ℝ}
    {zBar z ω : ℕ → n → ℝ} {uBar u : ℕ → m → ℝ} {L ξ : ℕ → ℝ}
    {s₀ s : ℕ} (hs : s₀ ≤ s)
    (hL : ∀ i ∈ Finset.Ico s₀ s, 0 ≤ L i)
    (hzBar : ∀ i ∈ Finset.Ico s₀ s, zBar (i + 1) = g i (zBar i) (uBar i))
    (hz : ∀ i ∈ Finset.Ico s₀ s, z (i + 1) = g i (z i) (u i) + ω i)
    (hctrl : ∀ i ∈ Finset.Ico s₀ s, u i - uBar i = -(K i *ᵥ (z i - zBar i)))
    (hω : ∀ i ∈ Finset.Ico s₀ s, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i)
    (hrem : ∀ i ∈ Finset.Ico s₀ s,
      ‖WithLp.toLp 2 (nonlinearStepRemainder g Atilde Btilde zBar uBar i
        (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ≤
          (L i / 2) *
            ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) :
    let Ahat := fun i ↦ Atilde i - Btilde i * K i
    ‖WithLp.toLp 2 (z s - zBar s)‖ ≤
      ‖Matrix.ltvStateTransition Ahat s s₀‖ * ‖WithLp.toLp 2 (z s₀ - zBar s₀)‖ +
        ∑ i ∈ Finset.Ico s₀ s,
          ‖Matrix.ltvStateTransition Ahat s (i + 1)‖ *
            ((L i / 2) * ((1 + ‖K i‖ ^ 2) * ‖WithLp.toLp 2 (z i - zBar i)‖ ^ 2) + ξ i) := by
  intro Ahat
  refine (norm_toLp_nonlinearTracking_le hs hzBar hz hctrl hω hrem).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_))
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (Matrix.norm_toLp_sumElim_neg_mulVec_sq_le (K i) _)
    (div_nonneg (hL i hi) zero_le_two)

/-- **Nonlinear closed-loop linear-functional tracking bound** `|v ⬝ᵥ (z s - zBar s)|` under
local quadratic Taylor remainder bounds and disturbance bounds along `[s₀, s)`. -/
theorem abs_dotProduct_nonlinearTracking_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (v : n → ℝ)
    {g : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {Atilde : ℕ → Matrix n n ℝ} {Btilde : ℕ → Matrix n m ℝ} {K : ℕ → Matrix m n ℝ}
    {zBar z ω : ℕ → n → ℝ} {uBar u : ℕ → m → ℝ} {L ξ : ℕ → ℝ}
    {s₀ s : ℕ} (hs : s₀ ≤ s)
    (hzBar : ∀ i ∈ Finset.Ico s₀ s, zBar (i + 1) = g i (zBar i) (uBar i))
    (hz : ∀ i ∈ Finset.Ico s₀ s, z (i + 1) = g i (z i) (u i) + ω i)
    (hctrl : ∀ i ∈ Finset.Ico s₀ s, u i - uBar i = -(K i *ᵥ (z i - zBar i)))
    (hω : ∀ i ∈ Finset.Ico s₀ s, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i)
    (hrem : ∀ i ∈ Finset.Ico s₀ s,
      ‖WithLp.toLp 2 (nonlinearStepRemainder g Atilde Btilde zBar uBar i
        (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ≤
          (L i / 2) *
            ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) :
    let Ahat := fun i ↦ Atilde i - Btilde i * K i
    |v ⬝ᵥ (z s - zBar s)| ≤
      ‖WithLp.toLp 2 ((Matrix.ltvStateTransition Ahat s s₀)ᵀ *ᵥ v)‖ *
          ‖WithLp.toLp 2 (z s₀ - zBar s₀)‖ +
        ∑ i ∈ Finset.Ico s₀ s,
          ‖WithLp.toLp 2 ((Matrix.ltvStateTransition Ahat s (i + 1))ᵀ *ᵥ v)‖ *
            ((L i / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2 +
              ξ i) := by
  intro Ahat
  let δz : ℕ → n → ℝ := fun i ↦ z i - zBar i
  let d : ℕ → n → ℝ := fun i ↦
    nonlinearStepRemainder g Atilde Btilde zBar uBar i (δz i) (-(K i *ᵥ δz i)) + ω i
  have hstep : ∀ i ∈ Finset.Ico s₀ s, δz (i + 1) = Ahat i *ᵥ δz i + d i := fun i hi ↦
    nonlinearTracking_step_eq (hzBar i hi) (hz i hi) (hctrl i hi)
  refine (abs_dotProduct_ltvPerturbed_le v hs hstep).trans (add_le_add le_rfl ?_)
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact norm_toLp_nonlinear_disturbance_le (hω i hi) (hrem i hi)

/-- Row-operator-norm version of `Dynamics.abs_dotProduct_nonlinearTracking_le`. -/
theorem abs_dotProduct_nonlinearTracking_le_row {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (v : n → ℝ)
    {g : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {Atilde : ℕ → Matrix n n ℝ} {Btilde : ℕ → Matrix n m ℝ} {K : ℕ → Matrix m n ℝ}
    {zBar z ω : ℕ → n → ℝ} {uBar u : ℕ → m → ℝ} {L ξ : ℕ → ℝ}
    {s₀ s : ℕ} (hs : s₀ ≤ s)
    (hzBar : ∀ i ∈ Finset.Ico s₀ s, zBar (i + 1) = g i (zBar i) (uBar i))
    (hz : ∀ i ∈ Finset.Ico s₀ s, z (i + 1) = g i (z i) (u i) + ω i)
    (hctrl : ∀ i ∈ Finset.Ico s₀ s, u i - uBar i = -(K i *ᵥ (z i - zBar i)))
    (hω : ∀ i ∈ Finset.Ico s₀ s, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i)
    (hrem : ∀ i ∈ Finset.Ico s₀ s,
      ‖WithLp.toLp 2 (nonlinearStepRemainder g Atilde Btilde zBar uBar i
        (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ≤
          (L i / 2) *
            ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2) :
    let Ahat := fun i ↦ Atilde i - Btilde i * K i
    |v ⬝ᵥ (z s - zBar s)| ≤
      ‖Matrix.replicateRow (Fin 1) v * Matrix.ltvStateTransition Ahat s s₀‖ *
          ‖WithLp.toLp 2 (z s₀ - zBar s₀)‖ +
        ∑ i ∈ Finset.Ico s₀ s,
          ‖Matrix.replicateRow (Fin 1) v * Matrix.ltvStateTransition Ahat s (i + 1)‖ *
            ((L i / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2 +
              ξ i) := by
  simpa only [Matrix.l2_opNorm_row_mul_eq_norm_toLp] using
    abs_dotProduct_nonlinearTracking_le v hs hzBar hz hctrl hω hrem

/-- **Sufficient small-disturbance inductive ball-invariance and tracking theorem**:
if at each step `i ∈ [s₀, s)` the stacked perturbation map
`w ↦ WithLp.toLp 2 (g i (zBar i + w.ofLp ∘ Sum.inl) (uBar i + w.ofLp ∘ Sum.inr))`
is differentiable on `Metric.closedBall 0 ρ` (`0 < ρ`), its Fréchet derivative at `0` matches
`(Atilde i, Btilde i)`, its Fréchet derivative is `L i`-Lipschitz on `Metric.closedBall 0 ρ`, and
initial error and disturbance bounds satisfy the explicit closed-loop smallness condition over
`t ∈ [s₀, s]`, then every closed-loop perturbation `(δz t, -K t *ᵥ δz t)` remains in
`Metric.closedBall 0 ρ` for all `t ∈ [s₀, s]` and the sharp quadratic Taylor tracking bound holds
at `s` without assuming trajectory containment a priori. -/
theorem norm_toLp_nonlinearTracking_le_of_lipschitzOnWith
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {g : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ)}
    {Atilde : ℕ → Matrix n n ℝ} {Btilde : ℕ → Matrix n m ℝ} {K : ℕ → Matrix m n ℝ}
    {zBar z ω : ℕ → n → ℝ} {uBar u : ℕ → m → ℝ} {L : ℕ → NNReal} {ξ : ℕ → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) {s₀ s : ℕ} (hs : s₀ ≤ s)
    (hzBar : ∀ i ∈ Finset.Ico s₀ s, zBar (i + 1) = g i (zBar i) (uBar i))
    (hz : ∀ i ∈ Finset.Ico s₀ s, z (i + 1) = g i (z i) (u i) + ω i)
    (hctrl : ∀ i ∈ Finset.Ico s₀ s, u i - uBar i = -(K i *ᵥ (z i - zBar i)))
    (hω : ∀ i ∈ Finset.Ico s₀ s, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i)
    (hdiff : ∀ i ∈ Finset.Ico s₀ s, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (n ⊕ m)) ρ,
      DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (n ⊕ m) ↦
          WithLp.toLp 2 (g i (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))) w)
    (hderiv_zero : ∀ i ∈ Finset.Ico s₀ s, ∀ (dz : n → ℝ) (du : m → ℝ),
      fderiv ℝ
        (fun y : EuclideanSpace ℝ (n ⊕ m) ↦
          WithLp.toLp 2 (g i (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr)))
        0 (WithLp.toLp 2 (Sum.elim dz du)) =
          WithLp.toLp 2 (Atilde i *ᵥ dz + Btilde i *ᵥ du))
    (hlip : ∀ i ∈ Finset.Ico s₀ s,
      LipschitzOnWith (L i)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (n ⊕ m) ↦
          WithLp.toLp 2 (g i (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))))
        (Metric.closedBall (0 : EuclideanSpace ℝ (n ⊕ m)) ρ))
    (hsmall : ∀ t ∈ Finset.Icc s₀ s,
      Real.sqrt (1 + ‖K t‖ ^ 2) *
        (‖Matrix.ltvStateTransition (fun i ↦ Atilde i - Btilde i * K i) t s₀‖ *
            ‖WithLp.toLp 2 (z s₀ - zBar s₀)‖ +
          ∑ i ∈ Finset.Ico s₀ t,
            ‖Matrix.ltvStateTransition (fun i ↦ Atilde i - Btilde i * K i) t (i + 1)‖ *
              (((L i : ℝ) / 2) * ρ ^ 2 + ξ i)) ≤ ρ) :
    let Ahat := fun i ↦ Atilde i - Btilde i * K i
    (∀ t ∈ Finset.Icc s₀ s,
      WithLp.toLp 2 (Sum.elim (z t - zBar t) (-(K t *ᵥ (z t - zBar t)))) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (n ⊕ m)) ρ) ∧
    ‖WithLp.toLp 2 (z s - zBar s)‖ ≤
      ‖Matrix.ltvStateTransition Ahat s s₀‖ * ‖WithLp.toLp 2 (z s₀ - zBar s₀)‖ +
        ∑ i ∈ Finset.Ico s₀ s,
          ‖Matrix.ltvStateTransition Ahat s (i + 1)‖ *
            (((L i : ℝ) / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2 +
              ξ i) := by
  intro Ahat
  let G : ℕ → EuclideanSpace ℝ (n ⊕ m) → EuclideanSpace ℝ n := fun i y ↦
    WithLp.toLp 2 (g i (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))
  let w : ℕ → EuclideanSpace ℝ (n ⊕ m) := fun t ↦
    WithLp.toLp 2 (Sum.elim (z t - zBar t) (-(K t *ᵥ (z t - zBar t))))
  have h0_mem : (0 : EuclideanSpace ℝ (n ⊕ m)) ∈ Metric.closedBall 0 ρ :=
    Metric.mem_closedBall_self hρ.le
  have hrem_ball : ∀ i ∈ Finset.Ico s₀ s, w i ∈ Metric.closedBall 0 ρ →
      ‖WithLp.toLp 2 (nonlinearStepRemainder g Atilde Btilde zBar uBar i
        (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ≤
        ((L i : ℝ) / 2) * ‖w i‖ ^ 2 := by
    intro i hi hwi
    have h0wi : (0 : EuclideanSpace ℝ (n ⊕ m)) + w i ∈ Metric.closedBall 0 ρ := by
      simpa only [zero_add] using hwi
    have hdiff_seg : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (G i) ((0 : EuclideanSpace ℝ (n ⊕ m)) + τ • w i) := fun τ hτ ↦
      hdiff i hi _ (Optimization.add_smul_mem_of_convex (convex_closedBall 0 ρ) h0_mem h0wi hτ)
    have htay := Optimization.norm_sub_fderiv_self_le_half_mul_sq_of_lipschitzOnWith
      (convex_closedBall 0 ρ) h0_mem h0wi (hlip i hi) hdiff_seg
    have hG_eq : G i (0 + w i) - G i 0 - fderiv ℝ (G i) 0 (w i) =
        WithLp.toLp 2 (nonlinearStepRemainder g Atilde Btilde zBar uBar i
          (z i - zBar i) (-(K i *ᵥ (z i - zBar i)))) := by
      rw [zero_add, hderiv_zero i hi]
      have hinl : (w i).ofLp ∘ Sum.inl = z i - zBar i := rfl
      have hinr : (w i).ofLp ∘ Sum.inr = -(K i *ᵥ (z i - zBar i)) := rfl
      have hG0 : G i 0 = WithLp.toLp 2 (g i (zBar i) (uBar i)) := by
        simp [G]
      have hGw : G i (w i) =
          WithLp.toLp 2 (g i (zBar i + (z i - zBar i)) (uBar i + -(K i *ᵥ (z i - zBar i)))) := by
        simp only [G, hinl, hinr]
      rw [hGw, hG0]
      ext j
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Pi.add_apply, nonlinearStepRemainder_apply]
      ring
    rwa [hG_eq] at htay
  have hinv_aux : ∀ t : ℕ, s₀ ≤ t → t ≤ s → w t ∈ Metric.closedBall 0 ρ := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro hs₀t hts
      have hprev : ∀ i ∈ Finset.Ico s₀ t, w i ∈ Metric.closedBall 0 ρ := fun i hi ↦
        ih i (Finset.mem_Ico.mp hi).2 (Finset.mem_Ico.mp hi).1
          ((Finset.mem_Ico.mp hi).2.le.trans hts)
      have hrem_t : ∀ i ∈ Finset.Ico s₀ t,
          ‖WithLp.toLp 2 (nonlinearStepRemainder g Atilde Btilde zBar uBar i
            (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ≤
              ((L i : ℝ) / 2) * ‖w i‖ ^ 2 := fun i hi ↦
        hrem_ball i (Finset.Ico_subset_Ico_right hts hi) (hprev i hi)
      have hsub : Finset.Ico s₀ t ⊆ Finset.Ico s₀ s := Finset.Ico_subset_Ico_right hts
      have htrack := norm_toLp_nonlinearTracking_le hs₀t
        (fun i hi ↦ hzBar i (hsub hi))
        (fun i hi ↦ hz i (hsub hi))
        (fun i hi ↦ hctrl i (hsub hi))
        (fun i hi ↦ hω i (hsub hi))
        hrem_t
      have htrack_ρ : ‖WithLp.toLp 2 (z t - zBar t)‖ ≤
          ‖Matrix.ltvStateTransition Ahat t s₀‖ * ‖WithLp.toLp 2 (z s₀ - zBar s₀)‖ +
            ∑ i ∈ Finset.Ico s₀ t,
              ‖Matrix.ltvStateTransition Ahat t (i + 1)‖ * (((L i : ℝ) / 2) * ρ ^ 2 + ξ i) := by
        refine htrack.trans (add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_))
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (norm_nonneg _)
        have hwi_norm : ‖w i‖ ≤ ρ := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hprev i hi
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hwi_norm 2)
          (div_nonneg (L i).coe_nonneg zero_le_two)
      have hw_norm : ‖w t‖ ≤ ρ := by
        calc ‖w t‖
            ≤ Real.sqrt (1 + ‖K t‖ ^ 2) * ‖WithLp.toLp 2 (z t - zBar t)‖ :=
              Matrix.norm_toLp_sumElim_neg_mulVec_le (K t) (z t - zBar t)
          _ ≤ Real.sqrt (1 + ‖K t‖ ^ 2) *
                (‖Matrix.ltvStateTransition Ahat t s₀‖ * ‖WithLp.toLp 2 (z s₀ - zBar s₀)‖ +
                  ∑ i ∈ Finset.Ico s₀ t,
                    ‖Matrix.ltvStateTransition Ahat t (i + 1)‖ *
                      (((L i : ℝ) / 2) * ρ ^ 2 + ξ i)) :=
              mul_le_mul_of_nonneg_left htrack_ρ (Real.sqrt_nonneg _)
          _ ≤ ρ := hsmall t (Finset.mem_Icc.mpr ⟨hs₀t, hts⟩)
      simpa only [Metric.mem_closedBall, dist_zero_right] using hw_norm
  have hinv : ∀ t ∈ Finset.Icc s₀ s, w t ∈ Metric.closedBall 0 ρ := fun t ht ↦
    hinv_aux t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
  refine ⟨hinv, ?_⟩
  exact norm_toLp_nonlinearTracking_le hs hzBar hz hctrl hω
    fun i hi ↦ hrem_ball i hi (hinv i (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩))

end NonlinearTracking

/-! ## Part 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Non-vacuity witness on `Fin 2`: a perturbed LTV closed-loop trajectory satisfying
`Dynamics.ltvPerturbed_eq_sum`, `Dynamics.norm_toLp_ltvPerturbed_le`, and
`Dynamics.abs_dotProduct_ltvPerturbed_le` with nontrivial state matrix, feedback gain, and
non-zero disturbance. -/
theorem exists_fin2_ltvPerturbed_tracking_witness :
    ∃ (Ahat : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δz d : ℕ → Fin 2 → ℝ) (v : Fin 2 → ℝ),
      δz 0 ≠ 0 ∧ d 0 ≠ 0 ∧ v ≠ 0 ∧
      (∀ i ∈ Finset.Ico 0 2, δz (i + 1) = Ahat i *ᵥ δz i + d i) ∧
      δz 2 = Matrix.ltvStateTransition Ahat 2 0 *ᵥ δz 0 +
        ∑ i ∈ Finset.Ico 0 2, Matrix.ltvStateTransition Ahat 2 (i + 1) *ᵥ d i ∧
      ‖WithLp.toLp 2 (δz 2)‖ ≤
        ‖Matrix.ltvStateTransition Ahat 2 0‖ * ‖WithLp.toLp 2 (δz 0)‖ +
          ∑ i ∈ Finset.Ico 0 2,
            ‖Matrix.ltvStateTransition Ahat 2 (i + 1)‖ * ‖WithLp.toLp 2 (d i)‖ ∧
      |v ⬝ᵥ δz 2| ≤
        ‖Matrix.replicateRow (Fin 1) v * Matrix.ltvStateTransition Ahat 2 0‖ *
            ‖WithLp.toLp 2 (δz 0)‖ +
          ∑ i ∈ Finset.Ico 0 2,
            ‖Matrix.replicateRow (Fin 1) v * Matrix.ltvStateTransition Ahat 2 (i + 1)‖ *
              ‖WithLp.toLp 2 (d i)‖ := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 4], ![0, 1 / 2]]
  let Ahat : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A₀
  let d : ℕ → Fin 2 → ℝ := fun i ↦ if i = 0 then ![1, 0] else ![0, 1]
  let δz : ℕ → Fin 2 → ℝ := fun k ↦
    Nat.rec ![2, 0] (fun i x ↦ Ahat i *ᵥ x + d i) k
  let v : Fin 2 → ℝ := ![1, 1]
  have hstep : ∀ i ∈ Finset.Ico 0 2, δz (i + 1) = Ahat i *ᵥ δz i + d i := fun _ _ ↦ rfl
  have hδ0 : δz 0 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [δz] at h0
  have hd0 : d 0 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [d] at h0
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v] at h0
  exact ⟨Ahat, δz, d, v, hδ0, hd0, hv, hstep,
    ltvPerturbed_eq_sum δz Ahat d (Nat.zero_le 2) hstep,
    norm_toLp_ltvPerturbed_le (Nat.zero_le 2) hstep,
    abs_dotProduct_ltvPerturbed_le_row v (Nat.zero_le 2) hstep⟩

private lemma hasDerivAt_cube (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
  simpa using hasDerivAt_pow 3 x

/-- **Sharpness counterexample (`g(z, u) = z^3`)**: on the scalar state space `Fin 1` with empty
input `Fin 0`, `Atilde = 0`, `K = 0`, and nominal `(zBar, uBar) = (0, 0)`, the Fréchet
derivative of `(dz, du) ↦ g i (0 + dz) (0 + du)` is `6`-Lipschitz on `Metric.ball 0 1`.
However, starting at `δz 1 = 0` with disturbance `ω 1 = 4` (`ω 2 = 0`) drives the trajectory out
of `Metric.ball 0 1` at `i = 2` (`‖δz 2‖ = 4 ≥ 1`), so the naive global `L = 6` tracking bound
gives `48` while the actual error at step `3` is `64 > 48`. -/
theorem exists_cubic_local_lipschitz_exit_counterexample :
    let g : ℕ → (Fin 1 → ℝ) → (Fin 0 → ℝ) → (Fin 1 → ℝ) :=
      fun _ x _ j ↦ (x j) ^ 3
    let G : EuclideanSpace ℝ (Fin 1 ⊕ Fin 0) → EuclideanSpace ℝ (Fin 1) :=
      fun y ↦ WithLp.toLp 2 (fun j : Fin 1 ↦ (y (Sum.inl j)) ^ 3)
    let Atilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let Btilde : ℕ → Matrix (Fin 1) (Fin 0) ℝ := fun _ ↦ 0
    let K : ℕ → Matrix (Fin 0) (Fin 1) ℝ := fun _ ↦ 0
    let Ahat : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ Atilde i - Btilde i * K i
    let zBar : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let uBar : ℕ → Fin 0 → ℝ := fun _ _ ↦ 0
    let ω : ℕ → Fin 1 → ℝ := fun i _ ↦ if i = 1 then 4 else 0
    let ξ : ℕ → ℝ := fun i ↦ if i = 1 then 4 else 0
    let z : ℕ → Fin 1 → ℝ := fun i _ ↦ if i = 2 then 4 else if i = 3 then 64 else 0
    let u : ℕ → Fin 0 → ℝ := fun _ _ ↦ 0
    (LipschitzOnWith 6 (fderiv ℝ G) (Metric.ball (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 0)) 1)) ∧
    (∀ i ∈ Finset.Ico 1 3, zBar (i + 1) = g i (zBar i) (uBar i)) ∧
    (∀ i ∈ Finset.Ico 1 3, z (i + 1) = g i (z i) (u i) + ω i) ∧
    (∀ i ∈ Finset.Ico 1 3, u i - uBar i = -(K i *ᵥ (z i - zBar i))) ∧
    (∀ i ∈ Finset.Ico 1 3, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i) ∧
    (WithLp.toLp 2 (Sum.elim (z 2 - zBar 2) (-(K 2 *ᵥ (z 2 - zBar 2)))) ∉
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 0)) 1) ∧
    ‖WithLp.toLp 2 (z 3 - zBar 3)‖ = 64 ∧
    ‖Matrix.ltvStateTransition Ahat 3 1‖ * ‖WithLp.toLp 2 (z 1 - zBar 1)‖ +
      ∑ i ∈ Finset.Ico 1 3,
        ‖Matrix.ltvStateTransition Ahat 3 (i + 1)‖ *
          (((6 : ℝ) / 2) *
            ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2 +
            ξ i) = 48 ∧
    ((48 : ℝ) < 64) := by
  intro g G Atilde Btilde K Ahat zBar uBar ω ξ z u
  let π₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 0) →L[ℝ] ℝ :=
    EuclideanSpace.proj (Sum.inl (0 : Fin 1))
  let ι₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  have hG_eq : G = fun y ↦ (π₀ y ^ 3) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext y j
    fin_cases j
    simp [G, π₀, EuclideanSpace.single]
  have hG_fderiv : ∀ y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 0),
      fderiv ℝ G y = (3 * (π₀ y) ^ 2) • ι₀.comp π₀ := by
    intro y
    have hpow : HasFDerivAt (fun w ↦ (π₀ w) ^ 3)
        ((3 * (π₀ y) ^ 2) • π₀) y :=
      (hasDerivAt_cube (π₀ y)).comp_hasFDerivAt y π₀.hasFDerivAt
    have hG_fd : HasFDerivAt G ((3 * (π₀ y) ^ 2) • ι₀.comp π₀) y := by
      rw [hG_eq]
      have hs := hpow.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      refine hs.congr_fderiv ?_
      ext v j
      fin_cases j
      simp [ι₀, ContinuousLinearMap.smulRight_apply]
    exact hG_fd.fderiv
  have hcomp_norm : ‖ι₀.comp π₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hπ : |π₀ v| ≤ ‖v‖ := by
      simpa [π₀] using PiLp.norm_apply_le v (Sum.inl (0 : Fin 1))
    have hι : ‖ι₀ (π₀ v)‖ = |π₀ v| := by
      have h1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
        simp [EuclideanSpace.single, PiLp.norm_single]
      simp [ι₀, ContinuousLinearMap.smulRight_apply, norm_smul, h1]
    simpa [one_mul, hι] using hπ
  have hlip : LipschitzOnWith 6 (fderiv ℝ G)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 0)) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm, hG_fderiv x, hG_fderiv y, ← sub_smul, norm_smul]
    have hx_lt : |π₀ x| < 1 := by
      have h1 : |π₀ x| ≤ ‖x‖ := by
        simpa [π₀] using PiLp.norm_apply_le x (Sum.inl (0 : Fin 1))
      exact h1.trans_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
    have hy_lt : |π₀ y| < 1 := by
      have h1 : |π₀ y| ≤ ‖y‖ := by
        simpa [π₀] using PiLp.norm_apply_le y (Sum.inl (0 : Fin 1))
      exact h1.trans_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
    have hdiff_π : |π₀ x - π₀ y| ≤ ‖x - y‖ := by
      simpa [π₀, ← map_sub] using PiLp.norm_apply_le (x - y) (Sum.inl (0 : Fin 1))
    have hfac : |3 * (π₀ x) ^ 2 - 3 * (π₀ y) ^ 2| ≤ 6 * |π₀ x - π₀ y| := by
      have heq : 3 * (π₀ x) ^ 2 - 3 * (π₀ y) ^ 2 = 3 * (π₀ x + π₀ y) * (π₀ x - π₀ y) := by
        ring
      rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hsum : |π₀ x + π₀ y| ≤ 2 := by
        calc |π₀ x + π₀ y| ≤ |π₀ x| + |π₀ y| := abs_add_le _ _
          _ ≤ 1 + 1 := add_le_add hx_lt.le hy_lt.le
          _ = 2 := by norm_num
      nlinarith [abs_nonneg (π₀ x - π₀ y)]
    calc ‖3 * (π₀ x) ^ 2 - 3 * (π₀ y) ^ 2‖ * ‖ι₀.comp π₀‖
        ≤ |3 * (π₀ x) ^ 2 - 3 * (π₀ y) ^ 2| * 1 := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hcomp_norm (abs_nonneg _)
      _ ≤ (6 * |π₀ x - π₀ y|) * 1 := by linarith
      _ ≤ ((6 : NNReal) : ℝ) * ‖x - y‖ := by
          norm_num
          nlinarith
  have hzBar : ∀ i ∈ Finset.Ico 1 3, zBar (i + 1) = g i (zBar i) (uBar i) := by
    intro i _
    ext j
    simp [zBar, g]
  have hz : ∀ i ∈ Finset.Ico 1 3, z (i + 1) = g i (z i) (u i) + ω i := by
    intro i hi
    have hi12 : i = 1 ∨ i = 2 := by
      have h := Finset.mem_Ico.mp hi
      omega
    ext j
    fin_cases j
    rcases hi12 with rfl | rfl <;> norm_num [z, g, ω]
  have hctrl : ∀ i ∈ Finset.Ico 1 3, u i - uBar i = -(K i *ᵥ (z i - zBar i)) := by
    intro i _
    ext j
    exact j.elim0
  have hω : ∀ i ∈ Finset.Ico 1 3, ‖WithLp.toLp 2 (ω i)‖ ≤ ξ i := by
    intro i hi
    have hi12 : i = 1 ∨ i = 2 := by
      have h := Finset.mem_Ico.mp hi
      omega
    rcases hi12 with rfl | rfl
    · rw [Matrix.norm_toLp_finOne_eq_abs]
      norm_num [ω, ξ]
    · rw [Matrix.norm_toLp_finOne_eq_abs]
      norm_num [ω, ξ]
  have hout : WithLp.toLp 2 (Sum.elim (z 2 - zBar 2) (-(K 2 *ᵥ (z 2 - zBar 2)))) ∉
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 0)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, not_lt]
    have hnorm : ‖WithLp.toLp 2 (Sum.elim (z 2 - zBar 2) (-(K 2 *ᵥ (z 2 - zBar 2))))‖ = 4 := by
      have hsq : ‖WithLp.toLp 2 (Sum.elim (z 2 - zBar 2) (-(K 2 *ᵥ (z 2 - zBar 2))))‖ ^ 2 =
          (4 : ℝ) ^ 2 := by
        rw [Matrix.norm_toLp_sumElim_sq, EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq]
        simp [z, zBar]
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    rw [hnorm]
    norm_num
  have hz3 : ‖WithLp.toLp 2 (z 3 - zBar 3)‖ = 64 := by
    have hsub : z 3 - zBar 3 = fun _ : Fin 1 ↦ (64 : ℝ) := by
      ext j
      simp [z, zBar]
    rw [hsub, Matrix.norm_toLp_finOne_eq_abs]
    norm_num
  have hAhat0 : ∀ i, Ahat i = 0 := fun i ↦ by simp [Ahat, Atilde, Btilde, K]
  have hΦ31 : Matrix.ltvStateTransition Ahat 3 1 = 0 := by
    change Matrix.ltvStateTransition Ahat (2 + 1) 1 = 0
    rw [Matrix.ltvStateTransition_succ_left Ahat (by norm_num : 1 ≤ 2), hAhat0 2, Matrix.zero_mul]
  have hΦ32 : Matrix.ltvStateTransition Ahat 3 2 = 0 := by
    change Matrix.ltvStateTransition Ahat (2 + 1) 2 = 0
    rw [Matrix.ltvStateTransition_succ_self, hAhat0 2]
  have hΦ33 : Matrix.ltvStateTransition Ahat 3 3 = 1 := Matrix.ltvStateTransition_self Ahat 3
  have h1_norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp [Pi.norm_def]
  have hsum48 :
      ‖Matrix.ltvStateTransition Ahat 3 1‖ * ‖WithLp.toLp 2 (z 1 - zBar 1)‖ +
        ∑ i ∈ Finset.Ico 1 3,
          ‖Matrix.ltvStateTransition Ahat 3 (i + 1)‖ *
            (((6 : ℝ) / 2) *
              ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2 +
              ξ i) = 48 := by
    rw [hΦ31, norm_zero, zero_mul, zero_add, Finset.sum_Ico_succ_top (by norm_num : 1 ≤ 2),
      Finset.sum_Ico_succ_top (by norm_num : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty, zero_add]
    rw [show (1 + 1 : ℕ) = 2 by norm_num, show (2 + 1 : ℕ) = 3 by norm_num, hΦ32, hΦ33,
      norm_zero, zero_mul, zero_add, h1_norm, one_mul]
    have hsq2 : ‖WithLp.toLp 2 (Sum.elim (z 2 - zBar 2) (-(K 2 *ᵥ (z 2 - zBar 2))))‖ ^ 2 = 16 := by
      rw [Matrix.norm_toLp_sumElim_sq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      simp [z, zBar]
      norm_num
    rw [hsq2]
    norm_num [ξ]
  exact ⟨hlip, hzBar, hz, hctrl, hω, hout, hz3, hsum48, by norm_num⟩

/-- Non-vacuity witness for `Dynamics.norm_toLp_nonlinearTracking_le_of_lipschitzOnWith` on
`Fin 1` with nontrivial quadratic nonlinearity `(1/2) z + (1/2) z^2 + u`, nonzero feedback gain
`K = [[1/2]]`, nonzero initial deviation `1/8`, and nonzero disturbance `1/16`, proving that
every step `t ∈ [0, 2]` stays inside `Metric.closedBall 0 (1 / 2)` and satisfies the sharp
quadratic tracking bound. -/
theorem exists_nonlinearTracking_ballInvariance_witness :
    let g : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun _ x v j ↦ (1 / 2 : ℝ) * x j + (1 / 2 : ℝ) * (x j) ^ 2 + v j
    let Atilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.diagonal (fun _ ↦ 1 / 2)
    let Btilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let K : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.diagonal (fun _ ↦ 1 / 2)
    let Ahat : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ Atilde i - Btilde i * K i
    let zBar : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let uBar : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let ω : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1 / 16
    let z : ℕ → Fin 1 → ℝ :=
      Nat.rec (fun _ ↦ 1 / 8) (fun i x ↦ g i x (-(K i *ᵥ x)) + ω i)
    let u : ℕ → Fin 1 → ℝ := fun i ↦ -(K i *ᵥ z i)
    K 0 ≠ 0 ∧ ω 0 ≠ 0 ∧ z 0 ≠ 0 ∧
      (∀ i ∈ Finset.Ico 0 2, zBar (i + 1) = g i (zBar i) (uBar i) ∧
        z (i + 1) = g i (z i) (u i) + ω i ∧ u i - uBar i = -(K i *ᵥ (z i - zBar i))) ∧
      (∀ t ∈ Finset.Icc 0 2,
        WithLp.toLp 2 (Sum.elim (z t - zBar t) (-(K t *ᵥ (z t - zBar t)))) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (1 / 2)) ∧
      ‖WithLp.toLp 2 (z 2 - zBar 2)‖ ≤
        ‖Matrix.ltvStateTransition Ahat 2 0‖ * ‖WithLp.toLp 2 (z 0 - zBar 0)‖ +
          ∑ i ∈ Finset.Ico 0 2,
            ‖Matrix.ltvStateTransition Ahat 2 (i + 1)‖ *
              ((((1 : NNReal) : ℝ) / 2) *
                ‖WithLp.toLp 2 (Sum.elim (z i - zBar i) (-(K i *ᵥ (z i - zBar i))))‖ ^ 2 +
                (1 / 16 : ℝ)) := by
  intro g Atilde Btilde K Ahat zBar uBar ω z u
  let π₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ :=
    EuclideanSpace.proj (Sum.inl (0 : Fin 1))
  let π₁ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ :=
    EuclideanSpace.proj (Sum.inr (0 : Fin 1))
  let ι₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  let G : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y ↦
    WithLp.toLp 2 (g 0 (zBar 0 + y.ofLp ∘ Sum.inl) (uBar 0 + y.ofLp ∘ Sum.inr))
  have hG_eq : G = fun y ↦
      ((1 / 2 : ℝ) * π₀ y + (1 / 2 : ℝ) * (π₀ y) ^ 2 + π₁ y) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext y j
    fin_cases j
    simp [G, g, zBar, uBar, π₀, π₁, EuclideanSpace.single]
  have hG_hasFDeriv : ∀ y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      HasFDerivAt G (ι₀.comp (((1 / 2 + π₀ y) • π₀) + π₁)) y := by
    intro y
    have h1 : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * π₀ w) ((1 / 2 : ℝ) • π₀) y :=
      π₀.hasFDerivAt.const_mul (1 / 2 : ℝ)
    have h2 : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * (π₀ w) ^ 2) (π₀ y • π₀) y := by
      have hsq : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (π₀ y) (π₀ y) := by
        convert (hasDerivAt_pow 2 (π₀ y)).const_mul (1 / 2 : ℝ) using 1
        ring
      exact hsq.comp_hasFDerivAt y π₀.hasFDerivAt
    have hs := ((h1.add h2).add π₁.hasFDerivAt).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    rw [hG_eq]
    refine hs.congr_fderiv ?_
    ext v j
    fin_cases j
    simp only [ι₀, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, one_apply_eq_self, smul_eq_mul, add_smul]
  have hG_fderiv : ∀ y, fderiv ℝ G y = ι₀.comp (((1 / 2 + π₀ y) • π₀) + π₁) := fun y ↦
    (hG_hasFDeriv y).fderiv
  have hG_indep : ∀ i : ℕ,
      (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        WithLp.toLp 2 (g i (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))) = G :=
    fun _ ↦ rfl
  have hcomp_norm : ‖ι₀.comp π₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hπ : |π₀ v| ≤ ‖v‖ := by
      simpa [π₀] using PiLp.norm_apply_le v (Sum.inl (0 : Fin 1))
    have hι : ‖ι₀ (π₀ v)‖ = |π₀ v| := by
      have h1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
        simp [EuclideanSpace.single, PiLp.norm_single]
      simp [ι₀, ContinuousLinearMap.smulRight_apply, norm_smul, h1]
    simpa [one_mul, hι] using hπ
  have hlip : ∀ i ∈ Finset.Ico 0 2,
      LipschitzOnWith (1 : NNReal)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
          WithLp.toLp 2 (g i (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr))))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (1 / 2)) := by
    intro i _
    rw [hG_indep i, lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    have hdiff_eq : fderiv ℝ G x - fderiv ℝ G y = (π₀ x - π₀ y) • (ι₀.comp π₀) := by
      rw [hG_fderiv x, hG_fderiv y]
      ext v j
      fin_cases j
      simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply, ι₀,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
        PiLp.sub_apply, PiLp.smul_apply]
      ring
    rw [dist_eq_norm, dist_eq_norm, hdiff_eq, norm_smul, Real.norm_eq_abs]
    have hdiff_π : |π₀ x - π₀ y| ≤ ‖x - y‖ := by
      simpa [π₀, ← map_sub] using PiLp.norm_apply_le (x - y) (Sum.inl (0 : Fin 1))
    calc |π₀ x - π₀ y| * ‖ι₀.comp π₀‖
        ≤ |π₀ x - π₀ y| * 1 := mul_le_mul_of_nonneg_left hcomp_norm (abs_nonneg _)
      _ ≤ ((1 : NNReal) : ℝ) * ‖x - y‖ := by
          norm_num
          exact hdiff_π
  have hderiv_zero : ∀ i ∈ Finset.Ico 0 2, ∀ (dz du : Fin 1 → ℝ),
      fderiv ℝ
        (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
          WithLp.toLp 2 (g i (zBar i + y.ofLp ∘ Sum.inl) (uBar i + y.ofLp ∘ Sum.inr)))
        0 (WithLp.toLp 2 (Sum.elim dz du)) =
          WithLp.toLp 2 (Atilde i *ᵥ dz + Btilde i *ᵥ du) := by
    intro i _ dz du
    rw [hG_indep i, hG_fderiv 0]
    ext j
    fin_cases j
    simp [ι₀, π₀, π₁, Atilde, Btilde, ContinuousLinearMap.smulRight_apply, EuclideanSpace.single]
  have hK_norm : ∀ t, ‖K t‖ = 1 / 2 := fun t ↦ by
    rw [show K t = Matrix.diagonal (fun _ ↦ (1 / 2 : ℝ)) from rfl, Matrix.l2_opNorm_diagonal]
    simp [Pi.norm_def]
  have hsqrt_le : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hAhat0 : ∀ i, Ahat i = 0 := fun i ↦ by
    ext a b
    fin_cases a
    fin_cases b
    simp [Ahat, Atilde, Btilde, K]
  have hsmall : ∀ t ∈ Finset.Icc 0 2,
      Real.sqrt (1 + ‖K t‖ ^ 2) *
        (‖Matrix.ltvStateTransition Ahat t 0‖ * ‖WithLp.toLp 2 (z 0 - zBar 0)‖ +
          ∑ i ∈ Finset.Ico 0 t,
            ‖Matrix.ltvStateTransition Ahat t (i + 1)‖ *
              ((((1 : NNReal) : ℝ) / 2) * (1 / 2 : ℝ) ^ 2 + (1 / 16 : ℝ))) ≤ 1 / 2 := by
    intro t ht
    rw [hK_norm t]
    have ht012 : t = 0 ∨ t = 1 ∨ t = 2 := by
      have h := Finset.mem_Icc.mp ht
      omega
    have h1_le : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    rcases ht012 with rfl | rfl | rfl
    · have hz0 : ‖WithLp.toLp 2 (z 0 - zBar 0)‖ = 1 / 8 := by
        have hsub : z 0 - zBar 0 = fun _ : Fin 1 ↦ (1 / 8 : ℝ) := by
          ext j; simp [z, zBar]
        rw [hsub, Matrix.norm_toLp_finOne_eq_abs]
        norm_num
      rw [Matrix.ltvStateTransition_self, Finset.Ico_self, Finset.sum_empty, add_zero, hz0]
      have hprod : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ * (1 / 8 : ℝ) ≤ 1 / 8 := by
        nlinarith [h1_le]
      nlinarith [hsqrt_le, Real.sqrt_nonneg (1 + (1 / 2 : ℝ) ^ 2)]
    · have hΦ10 : Matrix.ltvStateTransition Ahat 1 0 = 0 := by
        rw [Matrix.ltvStateTransition_succ_self, hAhat0 0]
      rw [hΦ10, norm_zero, zero_mul, zero_add,
        Finset.sum_Ico_succ_top (by norm_num : 0 ≤ 0), Finset.Ico_self, Finset.sum_empty,
        zero_add, Matrix.ltvStateTransition_self]
      have hterm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ *
          ((((1 : NNReal) : ℝ) / 2) * (1 / 2 : ℝ) ^ 2 + (1 / 16 : ℝ)) ≤ 3 / 16 := by
        norm_num
      nlinarith [hsqrt_le, Real.sqrt_nonneg (1 + (1 / 2 : ℝ) ^ 2)]
    · have hΦ20 : Matrix.ltvStateTransition Ahat 2 0 = 0 := by
        change Matrix.ltvStateTransition Ahat (1 + 1) 0 = 0
        rw [Matrix.ltvStateTransition_succ_left Ahat (by norm_num : 0 ≤ 1), hAhat0 1,
          Matrix.zero_mul]
      have hΦ21 : Matrix.ltvStateTransition Ahat 2 1 = 0 := by
        change Matrix.ltvStateTransition Ahat (1 + 1) 1 = 0
        rw [Matrix.ltvStateTransition_succ_self, hAhat0 1]
      rw [hΦ20, norm_zero, zero_mul, zero_add,
        Finset.sum_Ico_succ_top (by norm_num : 0 ≤ 1),
        Finset.sum_Ico_succ_top (by norm_num : 0 ≤ 0), Finset.Ico_self, Finset.sum_empty,
        zero_add, show (0 + 1 : ℕ) = 1 by norm_num, show (1 + 1 : ℕ) = 2 by norm_num,
        hΦ21, Matrix.ltvStateTransition_self, norm_zero, zero_mul, zero_add]
      have hterm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ *
          ((((1 : NNReal) : ℝ) / 2) * (1 / 2 : ℝ) ^ 2 + (1 / 16 : ℝ)) ≤ 3 / 16 := by
        norm_num
      nlinarith [hsqrt_le, Real.sqrt_nonneg (1 + (1 / 2 : ℝ) ^ 2)]
  have hmain := norm_toLp_nonlinearTracking_le_of_lipschitzOnWith
    (g := g) (Atilde := Atilde) (Btilde := Btilde) (K := K)
    (zBar := zBar) (uBar := uBar) (z := z) (u := u) (ω := ω)
    (L := fun _ ↦ (1 : NNReal)) (ξ := fun _ ↦ (1 / 16 : ℝ)) (ρ := 1 / 2)
    (by norm_num) (Nat.zero_le 2)
    (fun i _ ↦ by ext j; simp [zBar, uBar, g])
    (fun _ _ ↦ rfl)
    (fun i _ ↦ by ext j; simp [u, uBar, zBar, Matrix.mulVec, dotProduct])
    (fun i _ ↦ by rw [Matrix.norm_toLp_finOne_eq_abs]; norm_num [ω])
    (fun i _ w _ ↦ (hG_hasFDeriv w).differentiableAt)
    hderiv_zero hlip hsmall
  have hK0 : K 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    norm_num [K] at h0
  have hω0 : ω 0 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [ω] at h0
  have hz0 : z 0 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [z] at h0
  have hstep : ∀ i ∈ Finset.Ico 0 2,
      zBar (i + 1) = g i (zBar i) (uBar i) ∧
        z (i + 1) = g i (z i) (u i) + ω i ∧
        u i - uBar i = -(K i *ᵥ (z i - zBar i)) := fun i _ ↦
    ⟨by ext j; simp [zBar, uBar, g], rfl,
      by ext j; simp [u, uBar, zBar, Matrix.mulVec, dotProduct]⟩
  exact ⟨hK0, hω0, hz0, hstep, hmain.1, hmain.2⟩

end Witnesses

end Dynamics
