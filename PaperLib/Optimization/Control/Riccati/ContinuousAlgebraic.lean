module

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester
public import TauCeti.Analysis.SpecialFunctions.Artanh

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Continuous-Time Algebraic Riccati Equations, State-Dependent Sensitivity, and Saturating Penalties

Continuous-time LQR and control-affine HJB theory, continuous-time algebraic Riccati equations
(CARE), state-dependent parameter sensitivity, and saturating control penalties over `ℝ`:
1. Unconstrained quadratic HJB Hamiltonian minimization (`Matrix.quadAffineHamiltonian`,
   `Matrix.quadAffineMinimizer`, completion of squares, `IsLeast`, and `sInf` equivalence).
2. CARE (`Matrix.careResidual`, `Matrix.careGain`, `Matrix.careClosedLoop`,
   `Matrix.IsContinuousARE`, `Matrix.IsStabilizingCARE`), HJB-to-CARE reduction, trajectory
   derivative and `[0, T]` integral completion of squares, difference Sylvester identity,
   uniqueness of `Matrix.IsStabilizingCARE`, state-dependent quadratic form gradient, and smooth
   CARE parameter sensitivity.
3. Saturating `tanh`/`artanh` control penalties (`Real.tanhClamp`, `Real.artanhUnclamp`,
   `Real.artanhPenalty`, `Real.separableArtanhPenalty`, `Real.separableTanhMinimizer`), closed-form
   antiderivative, strict convexity, and Legendre–Pontryagin minimization.
4. Concrete `[Nontrivial]` `Fin 2` and `ℝ` witnesses.

## Main declarations

- `Matrix.quadAffineHamiltonian`, `Matrix.quadAffineMinimizer`,
  `Matrix.quadAffineHamiltonian_eq_completion_of_squares`, `Matrix.quadAffineHamiltonian_minimizer`,
  `Matrix.quadAffineHamiltonian_minimizer_le`, `Matrix.quadAffineHamiltonian_eq_minimizer_iff`,
  `Matrix.isLeast_range_quadAffineHamiltonian`, `Matrix.sInf_range_quadAffineHamiltonian`.
- `Matrix.careResidual`, `Matrix.careGain`, `Matrix.careClosedLoop`, `Matrix.IsContinuousARE`,
  `Matrix.IsStabilizingCARE`, `Matrix.quadAffineMinimizer_two_smul_mulVec`,
  `Matrix.reducedHamiltonian_two_smul_eq_careResidual`,
  `Matrix.hasDerivAt_quadForm_of_hasDerivAt_trajectory`,
  `Matrix.integral_stageCost_eq_of_isContinuousARE`, `Matrix.careClosedLoop_sub_sylvester_eq_zero`,
  `Matrix.eq_of_isStabilizingCARE`, `Matrix.hasDerivAt_update_quadForm`,
  `Matrix.care_sensitivity_sylvester`, `Matrix.care_sensitivity_sylvester_const_stateCost`,
  `Matrix.transpose_sub_mul_eq_careClosedLoop_transpose`,
  `Matrix.existsUnique_care_sensitivity_of_isHurwitzStable`,
  `Matrix.existsUnique_care_sensitivity_of_isStrictlyAccretive`,
  `Matrix.care_sensitivity_eq_zero_of_isHurwitzStable`,
  `Matrix.care_sensitivity_eq_zero_of_isStrictlyAccretive`.
- `Real.tanhClamp`, `Real.artanhUnclamp`, `Real.artanhPenalty`, `Real.strictMono_tanhClamp`,
  `Real.bijOn_tanhClamp`, `Real.hasDerivAt_tanhClamp`, `Real.artanhPenalty_eq_closed_form`,
  `Real.hasDerivAt_artanhPenalty`, `Real.artanhPenalty_nonneg`, `Real.artanhPenalty_eq_zero_iff`,
  `Real.artanhPenalty_neg`, `Real.strictConvexOn_artanhPenalty`, `Real.legendre_artanhPenalty_le`,
  `Real.legendre_artanhPenalty_eq_iff`, `Real.separableArtanhPenalty`,
  `Real.separableTanhMinimizer`, `Real.legendre_separableArtanhPenalty_le`,
  `Real.legendre_separableArtanhPenalty_eq_iff`.
- `Matrix.isStabilizingCARE_sqrtTwo_smul_one_fin_two`,
  `Matrix.isContinuousARE_neg_sqrtTwo_smul_one_fin_two`,
  `Matrix.not_isStabilizingCARE_neg_sqrtTwo_smul_one_fin_two`,
  `Matrix.exists_isStabilizingCARE_and_not_fin_two`,
  `Matrix.care_sensitivity_fin_two_witness`, `Real.artanhPenalty_legendre_witness`.

## References

* Anant Joshi, Amirhossein Taghvaei, Prashant G. Mehta, Sean P. Meyn, *Controlled Interacting
  Particle Algorithms for Simulation-based Reinforcement Learning*, arXiv:2107.01244 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Matrix

section PrivateHelpers

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← hM.eq, vecMul_transpose, dotProduct_comm, hM.eq]

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma posDef_quad_nonneg {m : Type*} [Fintype m] {R : Matrix m m ℝ}
    (hR : R.PosDef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (R *ᵥ v) := by
  simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {R : Matrix m m ℝ}
    (hR : R.PosDef) (v : m → ℝ) : v ⬝ᵥ (R *ᵥ v) = 0 ↔ v = 0 :=
  ⟨fun h ↦ hR.mulVec_injective
    (by simpa using hR.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)),
    fun h ↦ by simp [h]⟩

private lemma hasDerivAt_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ} {df dg : n → ℝ}
    {t : ℝ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (df ⬝ᵥ g t + f t ⬝ᵥ dg) t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

private lemma hasDerivAt_quadForm_curve {n : Type*} [Fintype n] {z : ℝ → n → ℝ} {dz : n → ℝ}
    {P : ℝ → Matrix n n ℝ} {dP : Matrix n n ℝ} {t : ℝ} (hPsymm : (P t).IsSymm)
    (hz : HasDerivAt z dz t) (hP : HasDerivAt P dP t) :
    HasDerivAt (fun τ ↦ z τ ⬝ᵥ (P τ *ᵥ z τ))
      (2 * (dz ⬝ᵥ (P t *ᵥ z t)) + z t ⬝ᵥ (dP *ᵥ z t)) t := by
  have hPz : HasDerivAt (fun τ ↦ P τ *ᵥ z τ) (dP *ᵥ z t + P t *ᵥ dz) t :=
    hasDerivAt_pi.mpr fun i ↦ by
      simpa only [mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using
        HasDerivAt.fun_sum fun j _ ↦
          (hasDerivAt_pi.mp (hasDerivAt_pi.mp hP i) j).mul (hasDerivAt_pi.mp hz j)
  convert hasDerivAt_dotProduct hz hPz using 1
  rw [dotProduct_add, dotProduct_mulVec_symm hPsymm (z t) dz]; ring

private lemma hasDerivAt_matrix_const {n m : Type*} [Finite n] [Finite m]
    (C : Matrix n m ℝ) (s : ℝ) : HasDerivAt (fun _ : ℝ ↦ C) 0 s := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite m
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const s (C i j)

private lemma hasDerivAt_quadForm_const {n : Type*} [Fintype n] {z : ℝ → n → ℝ} {dz : n → ℝ}
    {P : Matrix n n ℝ} {t : ℝ} (hPsymm : P.IsSymm) (hz : HasDerivAt z dz t) :
    HasDerivAt (fun τ ↦ z τ ⬝ᵥ (P *ᵥ z τ)) (2 * (dz ⬝ᵥ (P *ᵥ z t))) t := by
  simpa [zero_mulVec, dotProduct_zero] using
    hasDerivAt_quadForm_curve hPsymm hz (hasDerivAt_matrix_const P t)

private lemma hasDerivAt_matrix_mul {n m p : Type*} [Finite n] [Fintype m] [Finite p]
    {M : ℝ → Matrix n m ℝ} {N : ℝ → Matrix m p ℝ} {M' : Matrix n m ℝ} {N' : Matrix m p ℝ} {s : ℝ}
    (hM : HasDerivAt M M' s) (hN : HasDerivAt N N' s) :
    HasDerivAt (fun t ↦ M t * N t) (M' * N s + M s * N') s := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite p
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun k ↦ ?_
  have hsum : HasDerivAt (fun t ↦ ∑ j, M t i j * N t j k)
      (∑ j, (M' i j * N s j k + M s i j * N' j k)) s :=
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).mul (hasDerivAt_pi.mp (hasDerivAt_pi.mp hN j) k)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

private lemma hasDerivAt_matrix_transpose {n m : Type*} [Finite n] [Finite m]
    {M : ℝ → Matrix n m ℝ} {M' : Matrix n m ℝ} {s : ℝ} (hM : HasDerivAt M M' s) :
    HasDerivAt (fun t ↦ (M t)ᵀ) M'ᵀ s := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite m
  exact hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mpr fun i ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j

private lemma hasDerivAt_matrix_add {n m : Type*} [Finite n] [Finite m]
    {M N : ℝ → Matrix n m ℝ} {M' N' : Matrix n m ℝ} {s : ℝ}
    (hM : HasDerivAt M M' s) (hN : HasDerivAt N N' s) :
    HasDerivAt (fun t ↦ M t + N t) (M' + N') s := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite m
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).add (hasDerivAt_pi.mp (hasDerivAt_pi.mp hN i) j)

private lemma hasDerivAt_matrix_sub {n m : Type*} [Finite n] [Finite m]
    {M N : ℝ → Matrix n m ℝ} {M' N' : Matrix n m ℝ} {s : ℝ}
    (hM : HasDerivAt M M' s) (hN : HasDerivAt N N' s) :
    HasDerivAt (fun t ↦ M t - N t) (M' - N') s := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite m
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).sub (hasDerivAt_pi.mp (hasDerivAt_pi.mp hN i) j)

end PrivateHelpers

/-! ### 1. Unconstrained Control-Affine Quadratic HJB Hamiltonian Minimization -/

section QuadAffineHamiltonian

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The unconstrained control-affine quadratic HJB Hamiltonian
`(f_x + B_x *ᵥ u) ⬝ᵥ p + q_x + u ⬝ᵥ (R *ᵥ u)`. -/
def quadAffineHamiltonian (f_x : n → ℝ) (B_x : Matrix n m ℝ) (q_x : ℝ) (R : Matrix m m ℝ)
    (p : n → ℝ) (u : m → ℝ) : ℝ := (f_x + B_x *ᵥ u) ⬝ᵥ p + q_x + u ⬝ᵥ (R *ᵥ u)

/-- Definitional formula for `Matrix.quadAffineHamiltonian`. -/
theorem quadAffineHamiltonian_def (f_x : n → ℝ) (B_x : Matrix n m ℝ) (q_x : ℝ)
    (R : Matrix m m ℝ) (p : n → ℝ) :
    quadAffineHamiltonian f_x B_x q_x R p = fun u ↦ (f_x + B_x *ᵥ u) ⬝ᵥ p + q_x + u ⬝ᵥ (R *ᵥ u) :=
  rfl

/-- Evaluation of `Matrix.quadAffineHamiltonian` at `u : m → ℝ`. -/
@[simp, grind =] lemma quadAffineHamiltonian_apply (f_x : n → ℝ) (B_x : Matrix n m ℝ)
    (q_x : ℝ) (R : Matrix m m ℝ) (p : n → ℝ) (u : m → ℝ) :
    quadAffineHamiltonian f_x B_x q_x R p u =
      (f_x + B_x *ᵥ u) ⬝ᵥ p + q_x + u ⬝ᵥ (R *ᵥ u) := rfl

section WithDecidableEq

variable [DecidableEq m]

/-- The unconstrained quadratic HJB Hamiltonian minimizer `-(1 / 2 : ℝ) • (R⁻¹ *ᵥ (B_xᵀ *ᵥ p))`. -/
noncomputable def quadAffineMinimizer (B_x : Matrix n m ℝ) (R : Matrix m m ℝ)
    (p : n → ℝ) : m → ℝ := -(1 / 2 : ℝ) • (R⁻¹ *ᵥ (B_xᵀ *ᵥ p))

/-- Definitional formula for `Matrix.quadAffineMinimizer`. -/
theorem quadAffineMinimizer_def (B_x : Matrix n m ℝ) (R : Matrix m m ℝ) (p : n → ℝ) :
    quadAffineMinimizer B_x R p = -(1 / 2 : ℝ) • (R⁻¹ *ᵥ (B_xᵀ *ᵥ p)) := rfl

/-- Coordinatewise evaluation of `Matrix.quadAffineMinimizer`. -/
@[simp, grind =] lemma quadAffineMinimizer_apply (B_x : Matrix n m ℝ) (R : Matrix m m ℝ)
    (p : n → ℝ) (j : m) :
    quadAffineMinimizer B_x R p j = -((1 / 2 : ℝ) * (R⁻¹ *ᵥ (B_xᵀ *ᵥ p)) j) := by
  simp [quadAffineMinimizer_def]

/-- **Exact completion of squares for the control-affine quadratic HJB Hamiltonian**
(`R.PosDef`). -/
theorem quadAffineHamiltonian_eq_completion_of_squares (f_x : n → ℝ) (B_x : Matrix n m ℝ)
    (q_x : ℝ) {R : Matrix m m ℝ} (hR : R.PosDef) (p : n → ℝ) (u : m → ℝ) :
    quadAffineHamiltonian f_x B_x q_x R p u =
      (p ⬝ᵥ f_x - (1 / 4 : ℝ) * (p ⬝ᵥ ((B_x * R⁻¹ * B_xᵀ) *ᵥ p)) + q_x) +
        (u - quadAffineMinimizer B_x R p) ⬝ᵥ (R *ᵥ (u - quadAffineMinimizer B_x R p)) := by
  set uStar := quadAffineMinimizer B_x R p
  have hRu : R *ᵥ uStar = -((1 / 2 : ℝ) • (B_xᵀ *ᵥ p)) := by
    dsimp only [uStar]; rw [quadAffineMinimizer_def, neg_smul, mulVec_neg, mulVec_smul,
      mulVec_mulVec, mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit), one_mulVec]
  have hcross : u ⬝ᵥ (R *ᵥ uStar) = -((1 / 2 : ℝ) * ((B_x *ᵥ u) ⬝ᵥ p)) := by
    rw [hRu, dotProduct_neg, dotProduct_smul, smul_eq_mul, dotProduct_comm u (B_xᵀ *ᵥ p),
      transpose_mulVec_dotProduct, dotProduct_comm p (B_x *ᵥ u)]
  have hquad : uStar ⬝ᵥ (R *ᵥ uStar) = (1 / 4 : ℝ) * (p ⬝ᵥ ((B_x * R⁻¹ * B_xᵀ) *ᵥ p)) := by
    rw [hRu]; dsimp only [uStar]
    rw [quadAffineMinimizer_def, neg_smul, neg_dotProduct, dotProduct_neg, neg_neg,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (R⁻¹ *ᵥ (B_xᵀ *ᵥ p)) (B_xᵀ *ᵥ p), transpose_mulVec_dotProduct]
    simp only [mulVec_mulVec, Matrix.mul_assoc]; ring
  rw [quadAffineHamiltonian_apply, add_dotProduct, dotProduct_comm f_x p, mulVec_sub,
    sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_mulVec_symm hR.isHermitian.isSymm uStar u, hcross, hquad]; ring

/-- Value of `Matrix.quadAffineHamiltonian` at `Matrix.quadAffineMinimizer`. -/
theorem quadAffineHamiltonian_minimizer (f_x : n → ℝ) (B_x : Matrix n m ℝ) (q_x : ℝ)
    {R : Matrix m m ℝ} (hR : R.PosDef) (p : n → ℝ) :
    quadAffineHamiltonian f_x B_x q_x R p (quadAffineMinimizer B_x R p) =
      p ⬝ᵥ f_x - (1 / 4 : ℝ) * (p ⬝ᵥ ((B_x * R⁻¹ * B_xᵀ) *ᵥ p)) + q_x := by
  rw [quadAffineHamiltonian_eq_completion_of_squares f_x B_x q_x hR p]; simp

/-- Global optimality lower bound for `Matrix.quadAffineHamiltonian`. -/
theorem quadAffineHamiltonian_minimizer_le (f_x : n → ℝ) (B_x : Matrix n m ℝ) (q_x : ℝ)
    {R : Matrix m m ℝ} (hR : R.PosDef) (p : n → ℝ) (u : m → ℝ) :
    quadAffineHamiltonian f_x B_x q_x R p (quadAffineMinimizer B_x R p) ≤
      quadAffineHamiltonian f_x B_x q_x R p u := by
  rw [quadAffineHamiltonian_minimizer f_x B_x q_x hR p,
    quadAffineHamiltonian_eq_completion_of_squares f_x B_x q_x hR p u]
  exact le_add_of_nonneg_right (posDef_quad_nonneg hR _)

/-- Strict global optimality: equality with the minimum value holds iff
`u = quadAffineMinimizer`. -/
theorem quadAffineHamiltonian_eq_minimizer_iff (f_x : n → ℝ) (B_x : Matrix n m ℝ) (q_x : ℝ)
    {R : Matrix m m ℝ} (hR : R.PosDef) (p : n → ℝ) (u : m → ℝ) :
    quadAffineHamiltonian f_x B_x q_x R p u =
      quadAffineHamiltonian f_x B_x q_x R p (quadAffineMinimizer B_x R p) ↔
        u = quadAffineMinimizer B_x R p := by
  rw [quadAffineHamiltonian_minimizer f_x B_x q_x hR p,
    quadAffineHamiltonian_eq_completion_of_squares f_x B_x q_x hR p u, add_eq_left,
    posDef_quad_eq_zero_iff hR, sub_eq_zero]

/-- `IsLeast` characterization of `Matrix.quadAffineMinimizer` on the Hamiltonian range. -/
theorem isLeast_range_quadAffineHamiltonian (f_x : n → ℝ) (B_x : Matrix n m ℝ) (q_x : ℝ)
    {R : Matrix m m ℝ} (hR : R.PosDef) (p : n → ℝ) :
    IsLeast (Set.range (quadAffineHamiltonian f_x B_x q_x R p))
      (quadAffineHamiltonian f_x B_x q_x R p (quadAffineMinimizer B_x R p)) :=
  ⟨⟨quadAffineMinimizer B_x R p, rfl⟩,
    by rintro _ ⟨u, rfl⟩; exact quadAffineHamiltonian_minimizer_le f_x B_x q_x hR p u⟩

/-- **Reduced HJB infimum equivalence** for `sInf (Set.range (quadAffineHamiltonian ...))`. -/
theorem sInf_range_quadAffineHamiltonian (f_x : n → ℝ) (B_x : Matrix n m ℝ) (q_x : ℝ)
    {R : Matrix m m ℝ} (hR : R.PosDef) (p : n → ℝ) :
    sInf (Set.range (quadAffineHamiltonian f_x B_x q_x R p)) =
      p ⬝ᵥ f_x - (1 / 4 : ℝ) * (p ⬝ᵥ ((B_x * R⁻¹ * B_xᵀ) *ᵥ p)) + q_x := by
  rw [(isLeast_range_quadAffineHamiltonian f_x B_x q_x hR p).csInf_eq,
    quadAffineHamiltonian_minimizer f_x B_x q_x hR p]

end WithDecidableEq

end QuadAffineHamiltonian

/-! ### 2. Continuous-Time Algebraic Riccati Equation, Trajectory Calculus, and Sensitivity -/

section ContinuousARE

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The continuous-time algebraic Riccati residual `Aᵀ * P + P * A - P * B * R_inv * Bᵀ * P + Q`. -/
def careResidual (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R_inv : Matrix m m ℝ)
    (Q P : Matrix n n ℝ) : Matrix n n ℝ := Aᵀ * P + P * A - P * B * R_inv * Bᵀ * P + Q

/-- Definitional formula for `Matrix.careResidual`. -/
theorem careResidual_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R_inv : Matrix m m ℝ)
    (Q P : Matrix n n ℝ) :
    careResidual A B R_inv Q P = Aᵀ * P + P * A - P * B * R_inv * Bᵀ * P + Q := rfl

/-- Entrywise evaluation of `Matrix.careResidual`. -/
@[simp, grind =] lemma careResidual_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R_inv : Matrix m m ℝ) (Q P : Matrix n n ℝ) (i j : n) :
    careResidual A B R_inv Q P i j = (Aᵀ * P + P * A - P * B * R_inv * Bᵀ * P + Q) i j := rfl

/-- Symmetry preservation of `Matrix.careResidual` when `R_inv`, `Q`, and `P` are symmetric. -/
theorem isSymm_careResidual (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {R_inv : Matrix m m ℝ} {Q P : Matrix n n ℝ}
    (hR : R_inv.IsSymm) (hQ : Q.IsSymm) (hP : P.IsSymm) :
    (careResidual A B R_inv Q P).IsSymm := by
  rw [careResidual_def, IsSymm, transpose_add, transpose_sub, transpose_add]
  simp only [transpose_mul, transpose_transpose, hP.eq, hQ.eq, hR.eq, Matrix.mul_assoc]; abel

section CareGainDefs

variable [DecidableEq m]

/-- The continuous-time LQR feedback gain matrix `R⁻¹ * Bᵀ * P`. -/
noncomputable def careGain (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    Matrix m n ℝ := R⁻¹ * Bᵀ * P

/-- Definitional formula for `Matrix.careGain`. -/
theorem careGain_def (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    careGain B R P = R⁻¹ * Bᵀ * P := rfl

/-- Entrywise evaluation of `Matrix.careGain`. -/
@[simp, grind =] lemma careGain_apply (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (i : m) (j : n) : careGain B R P i j = (R⁻¹ * Bᵀ * P) i j := rfl

/-- The continuous-time closed-loop drift matrix `A - B * careGain B R P`. -/
noncomputable def careClosedLoop (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) : Matrix n n ℝ := A - B * careGain B R P

/-- Definitional formula for `Matrix.careClosedLoop`. -/
theorem careClosedLoop_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) : careClosedLoop A B R P = A - B * careGain B R P := rfl

/-- Entrywise evaluation of `Matrix.careClosedLoop`. -/
@[simp, grind =] lemma careClosedLoop_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (i j : n) :
    careClosedLoop A B R P i j = (A - B * careGain B R P) i j := rfl

/-- `P` solves the **continuous-time algebraic Riccati equation (CARE)** if `P.IsSymm` and
`careResidual A B R⁻¹ Q P = 0`. -/
def IsContinuousARE (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Q P : Matrix n n ℝ) : Prop := P.IsSymm ∧ careResidual A B R⁻¹ Q P = 0

/-- Definitional unfolding of `Matrix.IsContinuousARE`. -/
theorem isContinuousARE_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Q P : Matrix n n ℝ) : IsContinuousARE A B R Q P = (P.IsSymm ∧ careResidual A B R⁻¹ Q P = 0) :=
  rfl

/-- Characterization of `Matrix.IsContinuousARE`. -/
@[simp, grind =] lemma isContinuousARE_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {Q P : Matrix n n ℝ} :
    IsContinuousARE A B R Q P ↔ P.IsSymm ∧ careResidual A B R⁻¹ Q P = 0 := Iff.rfl

/-- `P` is a **stabilizing CARE solution** if `IsContinuousARE A B R Q P` and
`(careClosedLoop A B R P).IsHurwitzStable`. -/
def IsStabilizingCARE [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q P : Matrix n n ℝ) : Prop :=
  IsContinuousARE A B R Q P ∧ (careClosedLoop A B R P).IsHurwitzStable

/-- Definitional unfolding of `Matrix.IsStabilizingCARE`. -/
theorem isStabilizingCARE_def [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q P : Matrix n n ℝ) :
    IsStabilizingCARE A B R Q P =
      (IsContinuousARE A B R Q P ∧ (careClosedLoop A B R P).IsHurwitzStable) := rfl

/-- Characterization of `Matrix.IsStabilizingCARE`. -/
@[simp, grind =] lemma isStabilizingCARE_iff [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {Q P : Matrix n n ℝ} :
    IsStabilizingCARE A B R Q P ↔
      IsContinuousARE A B R Q P ∧ (careClosedLoop A B R P).IsHurwitzStable := Iff.rfl

/-- Under `p = (2 : ℝ) • (P *ᵥ x)`, `quadAffineMinimizer` reduces to `-(careGain B R P *ᵥ x)`. -/
theorem quadAffineMinimizer_two_smul_mulVec (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (x : n → ℝ) :
    quadAffineMinimizer B R ((2 : ℝ) • (P *ᵥ x)) = -(careGain B R P *ᵥ x) := by
  rw [quadAffineMinimizer_def, careGain_def, mulVec_smul, mulVec_smul, smul_smul]
  have hc : -(1 / 2 : ℝ) * 2 = -1 := by norm_num
  rw [hc, neg_one_smul]; simp only [Matrix.mul_assoc, mulVec_mulVec]

/-- **HJB-to-CARE quadratic form identity** for symmetric `P` under `p = (2 : ℝ) • (P *ᵥ x)`. -/
theorem reducedHamiltonian_two_smul_eq_careResidual (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q : Matrix n n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) (x : n → ℝ) :
    ((2 : ℝ) • (P *ᵥ x)) ⬝ᵥ (A *ᵥ x) -
        (1 / 4 : ℝ) * (((2 : ℝ) • (P *ᵥ x)) ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ ((2 : ℝ) • (P *ᵥ x)))) +
        x ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (careResidual A B R⁻¹ Q P *ᵥ x) := by
  have hAtP : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_comm, transpose_mulVec_dotProduct]
  have hPA : x ⬝ᵥ ((P * A) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec_symm hP x (A *ᵥ x), dotProduct_comm]
  have h1 : ((2 : ℝ) • (P *ᵥ x)) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * P) *ᵥ x) + x ⬝ᵥ ((P * A) *ᵥ x) := by
    rw [smul_dotProduct, smul_eq_mul, hAtP, hPA]; ring
  have hquad : (P *ᵥ x) ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ (P *ᵥ x)) = x ⬝ᵥ ((P * B * R⁻¹ * Bᵀ * P) *ᵥ x) := by
    rw [dotProduct_comm, ← dotProduct_mulVec_symm hP x ((B * R⁻¹ * Bᵀ) *ᵥ (P *ᵥ x))]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have h2 : (1 / 4 : ℝ) * (((2 : ℝ) • (P *ᵥ x)) ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ ((2 : ℝ) • (P *ᵥ x)))) =
      x ⬝ᵥ ((P * B * R⁻¹ * Bᵀ * P) *ᵥ x) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hquad]; ring
  rw [h1, h2, careResidual_def, add_mulVec, sub_mulVec, add_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_add]

/-- **Along-trajectory LQR derivative completion of squares** along `x' t = A *ᵥ x t + B *ᵥ u t`. -/
theorem hasDerivAt_quadForm_of_hasDerivAt_trajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hP : P.IsSymm) (hR : R.PosDef)
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {t : ℝ} (hx : HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) :
    HasDerivAt (fun τ ↦ x τ ⬝ᵥ (P *ᵥ x τ))
      (x t ⬝ᵥ (careResidual A B R⁻¹ Q P *ᵥ x t) - (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) +
        (u t + careGain B R P *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + careGain B R P *ᵥ x t))) t := by
  refine (hasDerivAt_quadForm_const hP hx).congr_deriv ?_
  have hH := quadAffineHamiltonian_eq_completion_of_squares
    (A *ᵥ x t) B (x t ⬝ᵥ (Q *ᵥ x t)) hR ((2 : ℝ) • (P *ᵥ x t)) (u t)
  rw [quadAffineHamiltonian_apply, quadAffineMinimizer_two_smul_mulVec, sub_neg_eq_add,
    reducedHamiltonian_two_smul_eq_careResidual A B R Q hP (x t), dotProduct_smul,
    smul_eq_mul] at hH; linarith

/-- **Finite-horizon `[0, T]` integral completion of squares along a CARE solution**. -/
theorem integral_stageCost_eq_of_isContinuousARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {Q P : Matrix n n ℝ} (hcare : IsContinuousARE A B R Q P) (hR : R.PosDef)
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {T : ℝ}
    (hx : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    (hint_stage : IntervalIntegrable
      (fun t ↦ x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) volume 0 T)
    (hint_res : IntervalIntegrable
      (fun t ↦ (u t + careGain B R P *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + careGain B R P *ᵥ x t))) volume 0 T) :
    (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) =
      x 0 ⬝ᵥ (P *ᵥ x 0) - x T ⬝ᵥ (P *ᵥ x T) +
        ∫ t in (0 : ℝ)..T,
          (u t + careGain B R P *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + careGain B R P *ᵥ x t)) := by
  obtain ⟨hPsymm, hres0⟩ := hcare
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun τ ↦ x τ ⬝ᵥ (P *ᵥ x τ))
        ((u t + careGain B R P *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + careGain B R P *ᵥ x t)) -
          (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) t := fun t ht ↦ by
    have hd := hasDerivAt_quadForm_of_hasDerivAt_trajectory A B Q hPsymm hR (hx t ht)
    rw [hres0, zero_mulVec, dotProduct_zero, zero_sub] at hd; exact hd.congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_res.sub hint_stage)
  rw [intervalIntegral.integral_sub hint_res hint_stage] at hftc; linarith

/-- **Closed-loop difference Sylvester identity** for two CARE solutions (`R⁻¹.IsSymm`). -/
theorem careClosedLoop_sub_sylvester_eq_zero {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {Q P₁ P₂ : Matrix n n ℝ}
    (hRinv : R⁻¹.IsSymm) (h₁ : IsContinuousARE A B R Q P₁) (h₂ : IsContinuousARE A B R Q P₂) :
    (careClosedLoop A B R P₁)ᵀ * (P₁ - P₂) + (P₁ - P₂) * careClosedLoop A B R P₂ = 0 := by
  obtain ⟨hP₁, hres₁⟩ := h₁; obtain ⟨_, hres₂⟩ := h₂
  set W : Matrix n n ℝ := B * R⁻¹ * Bᵀ
  have hr₁ : Aᵀ * P₁ + P₁ * A - P₁ * W * P₁ + Q = 0 := by
    simpa only [careResidual_def, W, Matrix.mul_assoc] using hres₁
  have hr₂ : Aᵀ * P₂ + P₂ * A - P₂ * W * P₂ + Q = 0 := by
    simpa only [careResidual_def, W, Matrix.mul_assoc] using hres₂
  have hcl₁ : (careClosedLoop A B R P₁)ᵀ = Aᵀ - P₁ * W := by
    rw [careClosedLoop_def, careGain_def, transpose_sub, transpose_mul, transpose_mul,
      transpose_mul, transpose_transpose, hP₁.eq, hRinv.eq]; simp only [W, Matrix.mul_assoc]
  have hcl₂ : careClosedLoop A B R P₂ = A - W * P₂ := by
    simp only [careClosedLoop_def, careGain_def, W, Matrix.mul_assoc]
  rw [hcl₁, hcl₂]
  calc (Aᵀ - P₁ * W) * (P₁ - P₂) + (P₁ - P₂) * (A - W * P₂)
      = (Aᵀ * P₁ + P₁ * A - P₁ * W * P₁ + Q) -
          (Aᵀ * P₂ + P₂ * A - P₂ * W * P₂ + Q) := by noncomm_ring
    _ = 0 := by rw [hr₁, hr₂, sub_self]

/-- **Uniqueness of stabilizing CARE solutions** when `R.IsSymm` (in particular when `R.PosDef`). -/
theorem eq_of_isStabilizingCARE [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {Q P₁ P₂ : Matrix n n ℝ} (hR : R.IsSymm)
    (h₁ : IsStabilizingCARE A B R Q P₁) (h₂ : IsStabilizingCARE A B R Q P₂) : P₁ = P₂ := by
  have hsylv := careClosedLoop_sub_sylvester_eq_zero hR.inv h₁.1 h₂.1
  set A₁ := careClosedLoop A B R P₁; set A₂ := careClosedLoop A B R P₂; set D := P₁ - P₂
  open scoped Matrix.Norms.L2Operator in
  let Φ : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp (t • A₁ᵀ) * D * NormedSpace.exp (t • A₂)
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ 0 t := fun t ↦ by
    open scoped Matrix.Norms.L2Operator in
    have hd₁ : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A₁ᵀ))
        (NormedSpace.exp (t • A₁ᵀ) * A₁ᵀ) t := by
      let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const A₁ᵀ t
    open scoped Matrix.Norms.L2Operator in
    have hd₂ : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A₂))
        (A₂ * NormedSpace.exp (t • A₂)) t := by
      let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const' A₂ t
    refine (hasDerivAt_matrix_mul
      (hasDerivAt_matrix_mul hd₁ (hasDerivAt_matrix_const D t)) hd₂).congr_deriv ?_
    have hmid : (NormedSpace.exp (t • A₁ᵀ) * A₁ᵀ * D + NormedSpace.exp (t • A₁ᵀ) * 0) *
          NormedSpace.exp (t • A₂) + NormedSpace.exp (t • A₁ᵀ) * D *
          (A₂ * NormedSpace.exp (t • A₂)) =
        NormedSpace.exp (t • A₁ᵀ) * (A₁ᵀ * D + D * A₂) * NormedSpace.exp (t • A₂) := by noncomm_ring
    rw [hmid, hsylv, Matrix.mul_zero, Matrix.zero_mul]
  have hΦ_const : ∀ t : ℝ, Φ t = D := fun t ↦ by
    simpa [Φ] using is_const_of_deriv_eq_zero (fun s ↦ (hΦ_deriv s).differentiableAt)
      (fun s ↦ (hΦ_deriv s).deriv) t 0
  have hΦ_lim : Tendsto Φ atTop (𝓝 0) := by
    simpa [Φ, Matrix.zero_mul, Matrix.mul_zero] using
      (h₁.2.transpose.tendsto_exp_smul_atTop_zero.mul tendsto_const_nhds).mul
        h₂.2.tendsto_exp_smul_atTop_zero
  exact sub_eq_zero.mp (tendsto_const_nhds_iff.mp (hΦ_lim.congr hΦ_const))

end CareGainDefs

end ContinuousARE

section SensitivityAlgebraic

variable {n : Type*} [Fintype n]

/-- **Smooth parameter sensitivity Sylvester equation for CARE** along `(A t, P t, Q t)`. -/
theorem care_sensitivity_sylvester {A P Q : ℝ → Matrix n n ℝ}
    {A' P' Q' W : Matrix n n ℝ} {s : ℝ}
    (hA : HasDerivAt A A' s) (hP : HasDerivAt P P' s) (hQ : HasDerivAt Q Q' s)
    (hcare : ∀ t : ℝ, (A t)ᵀ * P t + P t * A t - P t * W * P t + Q t = 0) :
    P' * (A s - W * P s) + ((A s)ᵀ - P s * W) * P' = -(A'ᵀ * P s + P s * A' + Q') := by
  have hd_lhs : HasDerivAt (fun t ↦ (A t)ᵀ * P t + P t * A t - P t * W * P t + Q t)
      ((A'ᵀ * P s + (A s)ᵀ * P') + (P' * A s + P s * A') -
        ((P' * W + P s * 0) * P s + P s * W * P') + Q') s :=
    hasDerivAt_matrix_add (hasDerivAt_matrix_sub
      (hasDerivAt_matrix_add (hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hA) hP)
        (hasDerivAt_matrix_mul hP hA))
      (hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hP (hasDerivAt_matrix_const W s)) hP)) hQ
  have hd_zero : HasDerivAt (fun t ↦ (A t)ᵀ * P t + P t * A t - P t * W * P t + Q t) 0 s :=
    (funext hcare) ▸ hasDerivAt_matrix_const (0 : Matrix n n ℝ) s
  have heq : (A'ᵀ * P s + (A s)ᵀ * P') + (P' * A s + P s * A') -
      ((P' * W + P s * 0) * P s + P s * W * P') + Q' = 0 := Matrix.ext fun i j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd_lhs i) j).unique
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd_zero i) j)
  calc P' * (A s - W * P s) + ((A s)ᵀ - P s * W) * P'
      = ((A'ᵀ * P s + (A s)ᵀ * P') + (P' * A s + P s * A') -
          ((P' * W + P s * 0) * P s + P s * W * P') + Q') -
        (A'ᵀ * P s + P s * A' + Q') := by noncomm_ring
    _ = -(A'ᵀ * P s + P s * A' + Q') := by rw [heq, zero_sub]

/-- Specialization of `Matrix.care_sensitivity_sylvester` to constant state weight `Q`. -/
theorem care_sensitivity_sylvester_const_stateCost {A P : ℝ → Matrix n n ℝ}
    {A' P' W Q : Matrix n n ℝ} {s : ℝ} (hA : HasDerivAt A A' s) (hP : HasDerivAt P P' s)
    (hcare : ∀ t : ℝ, (A t)ᵀ * P t + P t * A t - P t * W * P t + Q = 0) :
    P' * (A s - W * P s) + ((A s)ᵀ - P s * W) * P' = -(A'ᵀ * P s + P s * A') := by
  simpa only [add_zero] using care_sensitivity_sylvester hA hP (hasDerivAt_matrix_const Q s) hcare

/-- When `P_s` and `W` are symmetric, `A_sᵀ - P_s * W` equals `(A_s - W * P_s)ᵀ`. -/
theorem transpose_sub_mul_eq_careClosedLoop_transpose (A_s : Matrix n n ℝ)
    {W P_s : Matrix n n ℝ} (hW : W.IsSymm) (hP : P_s.IsSymm) :
    A_sᵀ - P_s * W = (A_s - W * P_s)ᵀ := by rw [transpose_sub, transpose_mul, hP.eq, hW.eq]

end SensitivityAlgebraic

section SensitivityDecidable

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Coordinate partial derivative of a state-dependent quadratic form** at `x i`. -/
theorem hasDerivAt_update_quadForm {Pi_mat : (n → ℝ) → Matrix n n ℝ} {Pi_i : Matrix n n ℝ}
    (x : n → ℝ) (i : n) (hPsymm : (Pi_mat x).IsSymm)
    (hPderiv : HasDerivAt (fun s ↦ Pi_mat (Function.update x i s)) Pi_i (x i)) :
    HasDerivAt (fun s ↦ let y := Function.update x i s; y ⬝ᵥ (Pi_mat y *ᵥ y))
      (2 * (Pi_mat x *ᵥ x) i + x ⬝ᵥ (Pi_i *ᵥ x)) (x i) := by
  have hy : HasDerivAt (fun s ↦ Function.update x i s) (Pi.single i 1) (x i) :=
    hasDerivAt_pi.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (x j)
      · simpa only [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using
          hasDerivAt_const (x i) (x j)
  have hPx : (Pi_mat (Function.update x i (x i))).IsSymm := by rwa [Function.update_eq_self]
  refine (hasDerivAt_quadForm_curve (z := fun s ↦ Function.update x i s)
    (P := fun s ↦ Pi_mat (Function.update x i s)) hPx hy hPderiv).congr_deriv ?_
  rw [Function.update_eq_self, single_dotProduct, one_mul]

/-- **Unique solvability of the CARE sensitivity Lyapunov equation under Hurwitz stability**. -/
theorem existsUnique_care_sensitivity_of_isHurwitzStable {A_s W P_s : Matrix n n ℝ}
    (hW : W.IsSymm) (hP : P_s.IsSymm) (hHurw : (A_s - W * P_s).IsHurwitzStable)
    (F : Matrix n n ℝ) :
    ∃! X : Matrix n n ℝ, X * (A_s - W * P_s) + (A_sᵀ - P_s * W) * X = F := by
  set Acl := A_s - W * P_s
  have htr : A_sᵀ - P_s * W = Aclᵀ := transpose_sub_mul_eq_careClosedLoop_transpose A_s hW hP
  have hinj : Function.Injective (sylvesterAddLinearMap Aclᵀ Aclᵀ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro X hX
    rw [LinearMap.mem_ker, sylvesterAddLinearMap_apply, transpose_transpose] at hX
    exact hHurw.transpose.eq_zero_of_mul_add_mul_transpose_eq_zero hX
  have hbij : Function.Bijective (sylvesterAddLinearMap Aclᵀ Aclᵀ) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨X, hX, huniq⟩ := hbij.existsUnique F
  refine ⟨X, ?_, fun Y hY ↦ huniq Y ?_⟩
  · dsimp only; rw [htr, add_comm]
    simpa only [sylvesterAddLinearMap_apply, transpose_transpose] using hX
  · dsimp only at hY ⊢
    rw [sylvesterAddLinearMap_apply, transpose_transpose, add_comm, ← htr]; exact hY

/-- **Unique solvability of the CARE sensitivity Sylvester equation under strict accretivity**. -/
theorem existsUnique_care_sensitivity_of_isStrictlyAccretive {A_s W P_s : Matrix n n ℝ}
    (hW : W.IsSymm) (hP : P_s.IsSymm) (hAcc : (-(A_s - W * P_s)).IsStrictlyAccretive)
    (F : Matrix n n ℝ) :
    ∃! X : Matrix n n ℝ, X * (A_s - W * P_s) + (A_sᵀ - P_s * W) * X = F := by
  set Acl := A_s - W * P_s
  have htr : A_sᵀ - P_s * W = Aclᵀ := transpose_sub_mul_eq_careClosedLoop_transpose A_s hW hP
  have hL : (-Aclᵀ).IsStrictlyAccretive := by rw [← transpose_neg]; exact hAcc.transpose
  obtain ⟨X, hX, huniq⟩ :=
    existsUnique_sylvesterAdd_of_isStrictlyAccretive_left hL hL.isAccretive (-F)
  dsimp only at hX huniq; rw [transpose_neg, transpose_transpose] at hX huniq
  refine ⟨X, ?_, fun Y hY ↦ huniq Y ?_⟩
  · dsimp only; rw [htr]
    exact neg_inj.mp (by rw [← hX, neg_mul, mul_neg, ← neg_add, add_comm])
  · dsimp only at hY; rw [htr] at hY
    rw [neg_mul, mul_neg, ← neg_add, add_comm (Aclᵀ * Y), hY]

/-- Under Hurwitz stability of `A s - W * P s`, `A' = 0` and constant `Q` force `P' = 0`. -/
theorem care_sensitivity_eq_zero_of_isHurwitzStable {A P : ℝ → Matrix n n ℝ}
    {P' W Q : Matrix n n ℝ} {s : ℝ}
    (hW : W.IsSymm) (hPs : (P s).IsSymm) (hHurw : (A s - W * P s).IsHurwitzStable)
    (hA : HasDerivAt A 0 s) (hP : HasDerivAt P P' s)
    (hcare : ∀ t : ℝ, (A t)ᵀ * P t + P t * A t - P t * W * P t + Q = 0) : P' = 0 := by
  have hsylv := care_sensitivity_sylvester_const_stateCost hA hP hcare
  simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, neg_zero] at hsylv
  exact (existsUnique_care_sensitivity_of_isHurwitzStable hW hPs hHurw 0).unique hsylv (by simp)

/-- Under strict accretivity of `-(A s - W * P s)`, `A' = 0` and constant `Q` force `P' = 0`. -/
theorem care_sensitivity_eq_zero_of_isStrictlyAccretive {A P : ℝ → Matrix n n ℝ}
    {P' W Q : Matrix n n ℝ} {s : ℝ}
    (hW : W.IsSymm) (hPs : (P s).IsSymm) (hAcc : (-(A s - W * P s)).IsStrictlyAccretive)
    (hA : HasDerivAt A 0 s) (hP : HasDerivAt P P' s)
    (hcare : ∀ t : ℝ, (A t)ᵀ * P t + P t * A t - P t * W * P t + Q = 0) : P' = 0 := by
  have hsylv := care_sensitivity_sylvester_const_stateCost hA hP hcare
  simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, neg_zero] at hsylv
  exact (existsUnique_care_sensitivity_of_isStrictlyAccretive hW hPs hAcc 0).unique hsylv (by simp)

end SensitivityDecidable

end Matrix

/-! ### 3. Saturating Hyperbolic-Tangent Control Penalty and Legendre Optimality -/

namespace Real

section TanhPenalty

/-- Scaled hyperbolic-tangent saturation map `u_max * Real.tanh (u / u_max)`. -/
noncomputable def tanhClamp (u_max u : ℝ) : ℝ := u_max * Real.tanh (u / u_max)

/-- Definitional formula for `Real.tanhClamp`. -/
theorem tanhClamp_def (u_max : ℝ) : tanhClamp u_max = fun u ↦ u_max * Real.tanh (u / u_max) := rfl

@[simp, grind =] lemma tanhClamp_apply (u_max u : ℝ) :
    tanhClamp u_max u = u_max * Real.tanh (u / u_max) := rfl

lemma tanhClamp_zero (u_max : ℝ) : tanhClamp u_max 0 = 0 := by simp

/-- Inverse hyperbolic-tangent unsaturation map `u_max * Real.artanh (v / u_max)`. -/
noncomputable def artanhUnclamp (u_max v : ℝ) : ℝ := u_max * Real.artanh (v / u_max)

/-- Definitional formula for `Real.artanhUnclamp`. -/
theorem artanhUnclamp_def (u_max : ℝ) :
    artanhUnclamp u_max = fun v ↦ u_max * Real.artanh (v / u_max) := rfl

@[simp, grind =] lemma artanhUnclamp_apply (u_max v : ℝ) :
    artanhUnclamp u_max v = u_max * Real.artanh (v / u_max) := rfl

lemma artanhUnclamp_zero (u_max : ℝ) : artanhUnclamp u_max 0 = 0 := by simp

/-- For `0 < u_max`, `Real.tanhClamp u_max` is strictly increasing on `ℝ`. -/
theorem strictMono_tanhClamp {u_max : ℝ} (hu : 0 < u_max) : StrictMono (tanhClamp u_max) :=
  fun _ _ hab ↦ mul_lt_mul_of_pos_left (tanh_strictMono (div_lt_div_of_pos_right hab hu)) hu

/-- For `0 < u_max`, `Real.tanhClamp u_max u` lies strictly inside `(-u_max, u_max)`. -/
theorem tanhClamp_mem_Ioo {u_max : ℝ} (hu : 0 < u_max) (u : ℝ) :
    tanhClamp u_max u ∈ Ioo (-u_max) u_max := by
  rw [tanhClamp_apply, mem_Ioo]
  exact ⟨by nlinarith [neg_one_lt_tanh (u / u_max)], by nlinarith [tanh_lt_one (u / u_max)]⟩

/-- Left-inverse identity `artanhUnclamp u_max (tanhClamp u_max u) = u` for `0 < u_max`. -/
theorem artanhUnclamp_tanhClamp {u_max : ℝ} (hu : 0 < u_max) (u : ℝ) :
    artanhUnclamp u_max (tanhClamp u_max u) = u := by
  rw [artanhUnclamp_apply, tanhClamp_apply, mul_div_cancel_left₀ _ hu.ne', artanh_tanh,
    mul_div_cancel₀ _ hu.ne']

private lemma div_mem_Ioo_neg_one_one {u_max v : ℝ} (hu : 0 < u_max)
    (hv : v ∈ Ioo (-u_max) u_max) : v / u_max ∈ Ioo (-1 : ℝ) 1 :=
  ⟨(lt_div_iff₀ hu).mpr (by linarith [hv.1]), (div_lt_iff₀ hu).mpr (by linarith [hv.2])⟩

/-- Right-inverse identity `tanhClamp u_max (artanhUnclamp u_max v) = v` on `(-u_max, u_max)`. -/
theorem tanhClamp_artanhUnclamp {u_max v : ℝ} (hu : 0 < u_max) (hv : v ∈ Ioo (-u_max) u_max) :
    tanhClamp u_max (artanhUnclamp u_max v) = v := by
  rw [tanhClamp_apply, artanhUnclamp_apply, mul_div_cancel_left₀ _ hu.ne',
    tanh_artanh (div_mem_Ioo_neg_one_one hu hv), mul_div_cancel₀ _ hu.ne']

/-- For `0 < u_max`, `Real.tanhClamp u_max` maps `Set.univ` bijectively onto `(-u_max, u_max)`. -/
theorem bijOn_tanhClamp {u_max : ℝ} (hu : 0 < u_max) :
    BijOn (tanhClamp u_max) univ (Ioo (-u_max) u_max) :=
  ⟨fun u _ ↦ tanhClamp_mem_Ioo hu u, (strictMono_tanhClamp hu).injective.injOn,
    fun v hv ↦ ⟨artanhUnclamp u_max v, mem_univ _, tanhClamp_artanhUnclamp hu hv⟩⟩

/-- Derivative `HasDerivAt (tanhClamp u_max) (1 / cosh (u / u_max) ^ 2) u` for `0 < u_max`. -/
theorem hasDerivAt_tanhClamp {u_max : ℝ} (hu : 0 < u_max) (u : ℝ) :
    HasDerivAt (tanhClamp u_max) (1 / Real.cosh (u / u_max) ^ 2) u := by
  refine (((hasDerivAt_tanh (u / u_max)).comp u
    ((hasDerivAt_id u).div_const u_max)).const_mul u_max).congr_deriv ?_
  have hc : Real.cosh (u / u_max) ≠ 0 := (cosh_pos _).ne'
  have hu' : u_max ≠ 0 := hu.ne'; field_simp

/-- Saturating inverse-hyperbolic-tangent integral penalty
`2 * r_wt * ∫ μ in 0..v, artanhUnclamp u_max μ`. -/
noncomputable def artanhPenalty (r_wt u_max v : ℝ) : ℝ :=
  2 * r_wt * ∫ μ in (0 : ℝ)..v, artanhUnclamp u_max μ

/-- Definitional formula for `Real.artanhPenalty`. -/
theorem artanhPenalty_def (r_wt u_max v : ℝ) :
    artanhPenalty r_wt u_max v = 2 * r_wt * ∫ μ in (0 : ℝ)..v, artanhUnclamp u_max μ := rfl

@[simp, grind =] lemma artanhPenalty_zero (r_wt u_max : ℝ) : artanhPenalty r_wt u_max 0 = 0 := by
  simp [artanhPenalty_def]

private noncomputable def artanhAntideriv (u_max v : ℝ) : ℝ :=
  u_max * (v * Real.artanh (v / u_max) + (u_max / 2) * Real.log (1 - (v / u_max) ^ 2))

private lemma hasDerivAt_artanhAntideriv {u_max v : ℝ} (hu : 0 < u_max)
    (hv : v ∈ Ioo (-u_max) u_max) :
    HasDerivAt (artanhAntideriv u_max) (artanhUnclamp u_max v) v := by
  have hmem := div_mem_Ioo_neg_one_one hu hv
  have h1sq : 0 < 1 - (v / u_max) ^ 2 := by nlinarith [hmem.1, hmem.2]
  have hd_div : HasDerivAt (fun μ : ℝ ↦ μ / u_max) (1 / u_max) v := by
    simpa using (hasDerivAt_id' v).div_const u_max
  have hd_inner : HasDerivAt (fun μ : ℝ ↦ 1 - (μ / u_max) ^ 2)
      (-(2 * (v / u_max) * (1 / u_max))) v := by simpa using (hd_div.pow 2).const_sub 1
  refine ((((hasDerivAt_id' v).mul (hd_div.artanh hmem)).add
    ((hd_inner.log h1sq.ne').const_mul (u_max / 2))).const_mul u_max).congr_deriv ?_
  rw [artanhUnclamp_apply]
  have hu' : u_max ≠ 0 := hu.ne'; have h1sq' : 1 - (v / u_max) ^ 2 ≠ 0 := h1sq.ne'
  field_simp; ring

private lemma continuousOn_artanhUnclamp {u_max : ℝ} (hu : 0 < u_max) :
    ContinuousOn (artanhUnclamp u_max) (Ioo (-u_max) u_max) :=
  continuousOn_const.mul <|
    continuousOn_artanh.comp (continuousOn_id.div_const u_max) fun _ hv ↦
      div_mem_Ioo_neg_one_one hu hv

/-- **Closed-form elementary antiderivative formula for `Real.artanhPenalty`** on `(-u_max, u_max)`
(`0 < u_max`). -/
theorem artanhPenalty_eq_closed_form (r_wt : ℝ) {u_max v : ℝ} (hu : 0 < u_max)
    (hv : v ∈ Ioo (-u_max) u_max) :
    artanhPenalty r_wt u_max v =
      2 * r_wt * u_max *
        (v * Real.artanh (v / u_max) + (u_max / 2) * Real.log (1 - (v / u_max) ^ 2)) := by
  have hsub : uIcc (0 : ℝ) v ⊆ Ioo (-u_max) u_max :=
    ordConnected_Ioo.uIcc_subset ⟨by linarith, hu⟩ hv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun μ hμ ↦ hasDerivAt_artanhAntideriv hu (hsub hμ))
    ((continuousOn_artanhUnclamp hu).mono hsub).intervalIntegrable
  have hF0 : artanhAntideriv u_max 0 = 0 := by simp [artanhAntideriv]
  rw [artanhPenalty_def, hftc, hF0, sub_zero]; dsimp only [artanhAntideriv]; ring

/-- **Fundamental Theorem of Calculus derivative of `Real.artanhPenalty`** on `(-u_max, u_max)`. -/
theorem hasDerivAt_artanhPenalty (r_wt : ℝ) {u_max v : ℝ} (hu : 0 < u_max)
    (hv : v ∈ Ioo (-u_max) u_max) :
    HasDerivAt (artanhPenalty r_wt u_max) (2 * r_wt * artanhUnclamp u_max v) v := by
  refine ((hasDerivAt_artanhAntideriv hu hv).const_mul (2 * r_wt)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hv] with y hy
  rw [artanhPenalty_eq_closed_form r_wt hu hy]; dsimp only [artanhAntideriv]; ring

/-- Evenness of `Real.artanhPenalty` on `(-u_max, u_max)` (`0 < u_max`). -/
theorem artanhPenalty_neg (r_wt : ℝ) {u_max v : ℝ} (hu : 0 < u_max)
    (hv : v ∈ Ioo (-u_max) u_max) :
    artanhPenalty r_wt u_max (-v) = artanhPenalty r_wt u_max v := by
  have hnv : -v ∈ Ioo (-u_max) u_max := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rw [artanhPenalty_eq_closed_form r_wt hu hnv, artanhPenalty_eq_closed_form r_wt hu hv,
    neg_div, artanh_neg_eq_neg_artanh, neg_sq]; ring

private lemma strictMonoOn_artanhUnclamp {u_max : ℝ} (hu : 0 < u_max) :
    StrictMonoOn (artanhUnclamp u_max) (Ioo (-u_max) u_max) := fun _ ha _ hb hab ↦ by
  rw [artanhUnclamp_apply, artanhUnclamp_apply]
  exact mul_lt_mul_of_pos_left (strictMonoOn_artanh (div_mem_Ioo_neg_one_one hu ha)
    (div_mem_Ioo_neg_one_one hu hb) (div_lt_div_of_pos_right hab hu)) hu

/-- **Strict convexity of `Real.artanhPenalty`** on `(-u_max, u_max)` (`0 < r_wt`, `0 < u_max`). -/
theorem strictConvexOn_artanhPenalty {r_wt u_max : ℝ} (hr : 0 < r_wt) (hu : 0 < u_max) :
    StrictConvexOn ℝ (Ioo (-u_max) u_max) (artanhPenalty r_wt u_max) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo (-u_max) u_max)
    (fun v hv ↦ (hasDerivAt_artanhPenalty r_wt hu hv).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioo.interior_eq]; intro a ha b hb hab
  rw [(hasDerivAt_artanhPenalty r_wt hu ha).deriv, (hasDerivAt_artanhPenalty r_wt hu hb).deriv]
  exact mul_lt_mul_of_pos_left (strictMonoOn_artanhUnclamp hu ha hb hab) (by positivity)

private lemma mvt_lt_of_strictMonoOn_deriv_zero {φ φ' : ℝ → ℝ} {s : Set ℝ} (hs : OrdConnected s)
    (hφ : ∀ w ∈ s, HasDerivAt φ (φ' w) w) (hmono : StrictMonoOn φ' s)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ s) (hx : x ∈ s) (h0 : φ' x₀ = 0) (hne : x ≠ x₀) : φ x₀ < φ x := by
  have hstep : ∀ {a b : ℝ}, a < b → a ∈ s → b ∈ s →
      ∃ ξ ∈ Ioo a b, φ b - φ a = φ' ξ * (b - a) := by
    intro a b hab ha hb
    have hsub : Icc a b ⊆ s := hs.out ha hb
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ hab
      (fun w hw ↦ (hφ w (hsub hw)).continuousAt.continuousWithinAt)
      (fun w hw ↦ (hφ w (hsub (Ioo_subset_Icc_self hw))).differentiableAt.differentiableWithinAt)
    refine ⟨ξ, hξ, ?_⟩
    rw [← (hφ ξ (hsub (Ioo_subset_Icc_self hξ))).deriv, hslope,
      div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨ξ, hξ, heq⟩ := hstep hlt hx hx₀
    have hd : φ' ξ < 0 := h0 ▸ hmono (hs.out hx hx₀ (Ioo_subset_Icc_self hξ)) hx₀ hξ.2
    nlinarith [sub_pos.mpr hlt]
  · obtain ⟨ξ, hξ, heq⟩ := hstep hgt hx₀ hx
    have hd : 0 < φ' ξ := h0 ▸ hmono hx₀ (hs.out hx₀ hx (Ioo_subset_Icc_self hξ)) hξ.1
    nlinarith [sub_pos.mpr hgt]

private lemma legendre_artanhPenalty_lt_of_ne {r_wt u_max : ℝ} (hr : 0 < r_wt) (hu : 0 < u_max)
    (c : ℝ) {v : ℝ} (hv : v ∈ Ioo (-u_max) u_max)
    (hne : v ≠ tanhClamp u_max (-c / (2 * r_wt))) :
    let vStar := tanhClamp u_max (-c / (2 * r_wt))
    c * vStar + artanhPenalty r_wt u_max vStar < c * v + artanhPenalty r_wt u_max v := by
  intro vStar
  refine mvt_lt_of_strictMonoOn_deriv_zero (φ := fun w ↦ c * w + artanhPenalty r_wt u_max w)
    (φ' := fun w ↦ c + 2 * r_wt * artanhUnclamp u_max w) ordConnected_Ioo
    (fun w hw ↦ ?_) (fun a ha b hb hab ↦ ?_) (tanhClamp_mem_Ioo hu _) hv ?_ hne
  · have hc_d : HasDerivAt (fun z : ℝ ↦ c * z) c w := by
      simpa only [mul_one] using (hasDerivAt_id' w).const_mul c
    exact hc_d.add (hasDerivAt_artanhPenalty r_wt hu hw)
  · exact add_lt_add_right
      (mul_lt_mul_of_pos_left (strictMonoOn_artanhUnclamp hu ha hb hab) (by positivity)) c
  · dsimp only [vStar]; rw [artanhUnclamp_tanhClamp hu]
    have hr' : r_wt ≠ 0 := hr.ne'; field_simp; ring

/-- **Exact Legendre–Pontryagin minimization of `Real.artanhPenalty` (inequality)**. -/
theorem legendre_artanhPenalty_le {r_wt u_max : ℝ} (hr : 0 < r_wt) (hu : 0 < u_max)
    (c : ℝ) {v : ℝ} (hv : v ∈ Ioo (-u_max) u_max) :
    let vStar := tanhClamp u_max (-c / (2 * r_wt))
    c * vStar + artanhPenalty r_wt u_max vStar ≤ c * v + artanhPenalty r_wt u_max v := by
  intro vStar; by_cases hne : v = vStar
  · rw [hne]
  · exact (legendre_artanhPenalty_lt_of_ne hr hu c hv hne).le

/-- **Strict uniqueness in Legendre–Pontryagin minimization of `Real.artanhPenalty`**. -/
theorem legendre_artanhPenalty_eq_iff {r_wt u_max : ℝ} (hr : 0 < r_wt) (hu : 0 < u_max)
    (c : ℝ) {v : ℝ} (hv : v ∈ Ioo (-u_max) u_max) :
    let vStar := tanhClamp u_max (-c / (2 * r_wt))
    c * v + artanhPenalty r_wt u_max v = c * vStar + artanhPenalty r_wt u_max vStar ↔
      v = vStar := by
  intro vStar; refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne; exact (legendre_artanhPenalty_lt_of_ne hr hu c hv hne).ne' heq

/-- Nonnegativity `0 ≤ artanhPenalty r_wt u_max v` on `(-u_max, u_max)`. -/
theorem artanhPenalty_nonneg {r_wt u_max v : ℝ} (hr : 0 < r_wt) (hu : 0 < u_max)
    (hv : v ∈ Ioo (-u_max) u_max) : 0 ≤ artanhPenalty r_wt u_max v := by
  simpa using legendre_artanhPenalty_le hr hu 0 hv

/-- Definite vanishing `artanhPenalty r_wt u_max v = 0 ↔ v = 0` on `(-u_max, u_max)`. -/
theorem artanhPenalty_eq_zero_iff {r_wt u_max v : ℝ} (hr : 0 < r_wt) (hu : 0 < u_max)
    (hv : v ∈ Ioo (-u_max) u_max) : artanhPenalty r_wt u_max v = 0 ↔ v = 0 := by
  simpa using legendre_artanhPenalty_eq_iff hr hu 0 hv

/-- Separable multi-input penalty `∑ j, artanhPenalty (r_wt j) (u_max j) (v j)`. -/
noncomputable def separableArtanhPenalty {m : Type*} [Fintype m] (r_wt u_max v : m → ℝ) : ℝ :=
  ∑ j, artanhPenalty (r_wt j) (u_max j) (v j)

/-- Definitional formula for `Real.separableArtanhPenalty`. -/
theorem separableArtanhPenalty_def {m : Type*} [Fintype m] (r_wt u_max : m → ℝ) :
    separableArtanhPenalty r_wt u_max = fun v ↦ ∑ j, artanhPenalty (r_wt j) (u_max j) (v j) := rfl

@[simp, grind =] lemma separableArtanhPenalty_apply {m : Type*} [Fintype m]
    (r_wt u_max v : m → ℝ) :
    separableArtanhPenalty r_wt u_max v = ∑ j, artanhPenalty (r_wt j) (u_max j) (v j) := rfl

/-- Coordinatewise hyperbolic-tangent saturated minimizer
`fun j ↦ tanhClamp (u_max j) (-c j / (2 * r_wt j))`. -/
noncomputable def separableTanhMinimizer {m : Type*} (r_wt u_max c : m → ℝ) : m → ℝ :=
  fun j ↦ tanhClamp (u_max j) (-c j / (2 * r_wt j))

/-- Definitional formula for `Real.separableTanhMinimizer`. -/
theorem separableTanhMinimizer_def {m : Type*} (r_wt u_max c : m → ℝ) :
    separableTanhMinimizer r_wt u_max c = fun j ↦ tanhClamp (u_max j) (-c j / (2 * r_wt j)) := rfl

@[simp, grind =] lemma separableTanhMinimizer_apply {m : Type*} (r_wt u_max c : m → ℝ) (j : m) :
    separableTanhMinimizer r_wt u_max c j = tanhClamp (u_max j) (-c j / (2 * r_wt j)) := rfl

/-- Coordinate membership `separableTanhMinimizer r_wt u_max c j ∈ Ioo (-u_max j) (u_max j)`. -/
theorem separableTanhMinimizer_mem {m : Type*} {u_max : m → ℝ} (hu : ∀ j, 0 < u_max j)
    (r_wt c : m → ℝ) (j : m) :
    separableTanhMinimizer r_wt u_max c j ∈ Ioo (-u_max j) (u_max j) := tanhClamp_mem_Ioo (hu j) _

/-- **Separable multi-input Legendre–Pontryagin minimization (inequality)**. -/
theorem legendre_separableArtanhPenalty_le {m : Type*} [Fintype m]
    {r_wt u_max : m → ℝ} (hr : ∀ j, 0 < r_wt j) (hu : ∀ j, 0 < u_max j)
    (c : m → ℝ) {v : m → ℝ} (hv : ∀ j, v j ∈ Ioo (-u_max j) (u_max j)) :
    let vStar := separableTanhMinimizer r_wt u_max c
    c ⬝ᵥ vStar + separableArtanhPenalty r_wt u_max vStar ≤
      c ⬝ᵥ v + separableArtanhPenalty r_wt u_max v := by
  intro vStar; simp only [dotProduct, separableArtanhPenalty_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ legendre_artanhPenalty_le (hr j) (hu j) (c j) (hv j)

/-- **Separable multi-input Legendre–Pontryagin strict uniqueness**. -/
theorem legendre_separableArtanhPenalty_eq_iff {m : Type*} [Fintype m]
    {r_wt u_max : m → ℝ} (hr : ∀ j, 0 < r_wt j) (hu : ∀ j, 0 < u_max j)
    (c : m → ℝ) {v : m → ℝ} (hv : ∀ j, v j ∈ Ioo (-u_max j) (u_max j)) :
    let vStar := separableTanhMinimizer r_wt u_max c
    c ⬝ᵥ v + separableArtanhPenalty r_wt u_max v =
      c ⬝ᵥ vStar + separableArtanhPenalty r_wt u_max vStar ↔ v = vStar := by
  intro vStar; refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsum_zero : ∑ j, ((c j * v j + artanhPenalty (r_wt j) (u_max j) (v j)) -
      (c j * vStar j + artanhPenalty (r_wt j) (u_max j) (vStar j))) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [dotProduct, separableArtanhPenalty_apply, ← Finset.sum_add_distrib] at heq; linarith
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    sub_nonneg.mpr (legendre_artanhPenalty_le (hr j) (hu j) (c j) (hv j))).mp hsum_zero
  ext j
  exact (legendre_artanhPenalty_eq_iff (hr j) (hu j) (c j) (hv j)).mp
    (sub_eq_zero.mp (hterm_zero j (Finset.mem_univ j)))

end TanhPenalty

end Real

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

namespace Matrix

section FinTwoCAREWitnesses

private abbrev oneFin2 : Matrix (Fin 2) (Fin 2) ℝ := 1

private lemma careResidual_smul_oneFin2 {c : ℝ} (hc : c ^ 2 = 2 * c + 1) :
    careResidual oneFin2 oneFin2 oneFin2⁻¹ oneFin2 (c • oneFin2) = 0 := by
  rw [careResidual_def, oneFin2, inv_one, transpose_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

private lemma careClosedLoop_smul_oneFin2 (c : ℝ) :
    careClosedLoop oneFin2 oneFin2 oneFin2 (c • oneFin2) = (1 - c) • oneFin2 := by
  rw [careClosedLoop_def, careGain_def, oneFin2, inv_one, transpose_one, Matrix.one_mul,
    Matrix.one_mul, Matrix.one_mul]; ext i j; simp; ring

/-- **Positive stabilizing CARE witness on `Fin 2`**: `((1 + √2) : ℝ) • 1` solves
`IsStabilizingCARE 1 1 1 1`. -/
theorem isStabilizingCARE_sqrtTwo_smul_one_fin_two :
    IsStabilizingCARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 + Real.sqrt 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  set p : ℝ := 1 + Real.sqrt 2
  have hp_sq : p ^ 2 = 2 * p + 1 := by
    dsimp [p]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨⟨isSymm_one.smul p, careResidual_smul_oneFin2 hp_sq⟩, ?_⟩
  change (careClosedLoop oneFin2 oneFin2 oneFin2 (p • oneFin2)).IsHurwitzStable
  rw [careClosedLoop_smul_oneFin2, isHurwitzStable_smul_one_iff]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  dsimp [p]; linarith

/-- **Non-stabilizing algebraic CARE root on `Fin 2`**: `((1 - √2) : ℝ) • 1` solves
`IsContinuousARE 1 1 1 1`. -/
theorem isContinuousARE_neg_sqrtTwo_smul_one_fin_two :
    IsContinuousARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 - Real.sqrt 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  set q : ℝ := 1 - Real.sqrt 2
  have hq_sq : q ^ 2 = 2 * q + 1 := by
    dsimp [q]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨isSymm_one.smul q, careResidual_smul_oneFin2 hq_sq⟩

/-- `((1 - √2) : ℝ) • 1` is **not** a stabilizing CARE solution on `Fin 2`. -/
theorem not_isStabilizingCARE_neg_sqrtTwo_smul_one_fin_two :
    ¬ IsStabilizingCARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 - Real.sqrt 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rintro ⟨-, hstab⟩
  change (careClosedLoop oneFin2 oneFin2 oneFin2 ((1 - Real.sqrt 2 : ℝ) • oneFin2)).IsHurwitzStable
    at hstab
  rw [careClosedLoop_smul_oneFin2, isHurwitzStable_smul_one_iff] at hstab
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Combined `[Nontrivial]` positive and negative CARE witnesses on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_isStabilizingCARE_and_not_fin_two :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        IsStabilizingCARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) P) ∧
      (∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        IsContinuousARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) P ∧
          ¬ IsStabilizingCARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
              (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) P) :=
  ⟨⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h (0 : Fin 2) (0 : Fin 2))⟩⟩,
    ⟨(1 + Real.sqrt 2 : ℝ) • 1, isStabilizingCARE_sqrtTwo_smul_one_fin_two⟩,
    ⟨(1 - Real.sqrt 2 : ℝ) • 1, isContinuousARE_neg_sqrtTwo_smul_one_fin_two,
      not_isStabilizingCARE_neg_sqrtTwo_smul_one_fin_two⟩⟩

/-- **Concrete `Fin 2` parameter sensitivity witness** with unique nonzero solution `(-1/2) • 1`. -/
theorem care_sensitivity_fin_two_witness :
    let A_s : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let XStar : Matrix (Fin 2) (Fin 2) ℝ := (-1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (A_s - 1 * 1).IsHurwitzStable ∧ XStar ≠ 0 ∧
      XStar * (A_s - 1 * 1) + (A_sᵀ - 1 * 1) * XStar = -((-1)ᵀ * 1 + 1 * (-1)) ∧
      ∃! X : Matrix (Fin 2) (Fin 2) ℝ,
        X * (A_s - 1 * 1) + (A_sᵀ - 1 * 1) * X = -((-1)ᵀ * 1 + 1 * (-1)) := by
  intro A_s XStar
  have hcl : A_s - 1 * 1 = (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; simp [A_s]; ring
  have hHurw : (A_s - 1 * 1).IsHurwitzStable := by rw [hcl, isHurwitzStable_smul_one_iff]; norm_num
  refine ⟨hHurw, fun h0 ↦ ?_, ?_,
    existsUnique_care_sensitivity_of_isHurwitzStable isSymm_one isSymm_one hHurw _⟩
  · have hval : (-1 / 2 : ℝ) = 0 := by simpa [XStar] using congr_fun₂ h0 0 0
    norm_num at hval
  · ext i j; simp [XStar, A_s]; ring

end FinTwoCAREWitnesses

end Matrix

namespace Real

/-- **Concrete Legendre optimality witness for `Real.artanhPenalty`** at `r_wt = u_max = 1`,
`c = -2`. -/
theorem artanhPenalty_legendre_witness :
    let vStar := tanhClamp 1 (-(-2 : ℝ) / (2 * 1))
    vStar = Real.tanh 1 ∧ vStar ∈ Ioo (-1 : ℝ) 1 ∧
      (-2 : ℝ) * vStar + artanhPenalty 1 1 vStar = Real.log (1 - Real.tanh 1 ^ 2) ∧
      (-2 : ℝ) * vStar + artanhPenalty 1 1 vStar < (-2 : ℝ) * 0 + artanhPenalty 1 1 0 := by
  intro vStar
  have hvStar_eq : vStar = Real.tanh 1 := by simp [vStar, tanhClamp_apply]
  have hvStar_mem : vStar ∈ Ioo (-1 : ℝ) 1 := tanhClamp_mem_Ioo one_pos _
  have hval : (-2 : ℝ) * vStar + artanhPenalty 1 1 vStar = Real.log (1 - Real.tanh 1 ^ 2) := by
    rw [hvStar_eq, artanhPenalty_eq_closed_form 1 one_pos (hvStar_eq ▸ hvStar_mem)]
    simp only [div_one, artanh_tanh]; ring
  have hne : (0 : ℝ) ≠ vStar := by
    rw [hvStar_eq]
    exact (by simpa only [tanh_zero] using tanh_strictMono one_pos : 0 < tanh 1).ne
  have hlt : (-2 : ℝ) * vStar + artanhPenalty 1 1 vStar < (-2 : ℝ) * 0 + artanhPenalty 1 1 0 :=
    lt_of_le_of_ne (legendre_artanhPenalty_le one_pos one_pos (-2) (v := 0) ⟨by norm_num, one_pos⟩)
      fun heq ↦ hne ((legendre_artanhPenalty_eq_iff one_pos one_pos (-2)
        (v := 0) ⟨by norm_num, one_pos⟩).mp heq.symm)
  exact ⟨hvStar_eq, hvStar_mem, hval, hlt⟩

end Real
