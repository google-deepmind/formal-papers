module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Polynomial Smoothers, Horner/Richardson Recursions, and Shifted Chebyshev Residuals

General theory of fixed polynomial smoothers $p(M^{-1} A) M^{-1} b$, their Horner and
non-stationary preconditioned Richardson evaluations, weighted Jacobi specialization, and shifted
Chebyshev residual polynomials on $[\alpha, \beta]$ ($0 < \alpha < \beta$) with their exact nodal
product factorization and uniform minimax bound.

## Main declarations

- `Matrix.polySmootherApply`, `Matrix.sub_polySmootherApply_eq_residualPoly`,
  `Matrix.inv_mulVec_sub_polySmootherApply`.
- `Matrix.hornerSmootherIter`, `Matrix.hornerSmootherIter_eq_sum`,
  `Matrix.hornerSmootherIter_eq_aeval`.
- `Matrix.richardsonSmootherIter`, `Matrix.richardsonCorrectionPoly`,
  `Matrix.richardsonCorrectionPoly_mem_degreeLT`,
  `Matrix.one_sub_X_mul_richardsonCorrectionPoly`,
  `Matrix.richardsonSmootherIter_eq_polySmootherApply`,
  `Matrix.sub_richardsonSmootherIter_eq_aeval_prod`,
  `Matrix.sub_richardsonSmootherIter_eq_noncommProd`,
  `Matrix.sub_richardsonSmootherIter_const`.
- `Polynomial.chebyshevAffineMap`, `Polynomial.chebyshevResidualPoly`,
  `Polynomial.chebyshevRoot`, `Polynomial.chebyshevWeight`,
  `Polynomial.one_lt_chebyshev_T_eval_ratio`,
  `Polynomial.chebyshevResidualPoly_eval_zero`,
  `Polynomial.natDegree_chebyshevResidualPoly`,
  `Polynomial.chebyshevResidualPoly_mem_residualPolySet`,
  `Polynomial.chebyshevRoot_mem_Ioo`, `Polynomial.chebyshevRoot_pos`,
  `Polynomial.chebyshevRoot_injOn`,
  `Polynomial.chebyshevResidualPoly_eval_chebyshevRoot`,
  `Polynomial.chebyshevResidualPoly_eq_prod`,
  `Polynomial.chebyshevResidualPoly_ratio_eq_prod`,
  `Polynomial.abs_eval_chebyshevResidualPoly_le`.
- `Polynomial.chebyshevResidualPoly_deg_two_witness`,
  `Matrix.chebyshev_richardson_smoother_fin_two_witness`.

## References

* Anton Schiela, Matthias Stöcklein, Martin Weiser, *A primal dual projection algorithm for
  efficient constraint preconditioning*, arXiv:2012.01848 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Matrix

open Polynomial

section HornerDef

variable {I R : Type*} [Fintype I] [Semiring R]

/-- Horner evaluation recursion for a polynomial smoother of degree `< ν` with coefficient sequence
`a` evaluated at `B` and applied to `z`:
$y_0 = 0$, $y_{t+1} = B y_t + a_{\nu - (t+1)} z$. -/
def hornerSmootherIter (B : Matrix I I R) (z : I → R) (ν : ℕ) (a : ℕ → R) : ℕ → I → R
  | 0 => 0
  | t + 1 => B *ᵥ hornerSmootherIter B z ν a t + a (ν - (t + 1)) • z

/-- Definitional expansion of `Matrix.hornerSmootherIter` at step `0`. -/
@[simp, grind =]
theorem hornerSmootherIter_zero (B : Matrix I I R) (z : I → R) (ν : ℕ) (a : ℕ → R) :
    hornerSmootherIter B z ν a 0 = 0 := rfl

/-- Definitional expansion of `Matrix.hornerSmootherIter` at step `t + 1`. -/
@[simp, grind =]
theorem hornerSmootherIter_succ (B : Matrix I I R) (z : I → R) (ν : ℕ) (a : ℕ → R) (t : ℕ) :
    hornerSmootherIter B z ν a (t + 1) =
      B *ᵥ hornerSmootherIter B z ν a t + a (ν - (t + 1)) • z := rfl

end HornerDef

section HornerEval

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommSemiring R]

/-- Closed-form sum for the `t`-th Horner smoother iterate when `t ≤ ν`:
$y_t = \sum_{j=0}^{t-1} a_{\nu - t + j} B^j z$. -/
theorem hornerSmootherIter_eq_sum (B : Matrix I I R) (z : I → R) (ν : ℕ) (a : ℕ → R) {t : ℕ}
    (ht : t ≤ ν) :
    hornerSmootherIter B z ν a t =
      ∑ j ∈ Finset.range t, a (ν - t + j) • ((B ^ j) *ᵥ z) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hornerSmootherIter_succ, ih (Nat.le_of_succ_le ht), mulVec_sum, Finset.sum_range_succ']
    simp only [pow_zero, one_mulVec, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < t := Finset.mem_range.mp hj
    have hidx : ν - t + j = ν - (t + 1) + (j + 1) := by omega
    rw [mulVec_smul, mulVec_mulVec, ← pow_succ', hidx]

/-- Exact equivalence between `ν` steps of Horner evaluation and matrix polynomial evaluation
$p(B) z$ for any polynomial $p \in R[X]$ of degree `< ν`. -/
theorem hornerSmootherIter_eq_aeval (B : Matrix I I R) (z : I → R) {ν : ℕ} {p : Polynomial R}
    (hp : p ∈ Polynomial.degreeLT R ν) :
    hornerSmootherIter B z ν p.coeff ν = (Polynomial.aeval B p) *ᵥ z := by
  rw [hornerSmootherIter_eq_sum B z ν p.coeff le_rfl]
  simp only [Nat.sub_self, zero_add]
  have hdeg : p.natDegree < ν ∨ p = 0 := by
    rcases eq_or_ne p 0 with rfl | hp0
    · exact Or.inr rfl
    · left
      have hlt : p.degree < (ν : WithBot ℕ) := Polynomial.mem_degreeLT.mp hp
      rw [Polynomial.degree_eq_natDegree hp0] at hlt
      exact_mod_cast hlt
  have hpoly : Polynomial.aeval B p = ∑ j ∈ Finset.range ν, p.coeff j • (B ^ j) := by
    rcases hdeg with hlt | rfl
    · exact Polynomial.aeval_eq_sum_range' (x := B) hlt
    · simp
  rw [hpoly, sum_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mulVec]

end HornerEval

section RichardsonPoly

variable {R : Type*} [CommRing R]

/-- Correction polynomial $q_\nu(X)$ associated with `ν` steps of non-stationary Richardson
iteration with weights `ω`, satisfying $q_0 = 0$ and
$q_{t+1}(X) = (1 - \omega_t X) q_t(X) + \omega_t$. -/
noncomputable def richardsonCorrectionPoly (ω : ℕ → R) : ℕ → Polynomial R
  | 0 => 0
  | t + 1 => (1 - Polynomial.C (ω t) * Polynomial.X) * richardsonCorrectionPoly ω t +
      Polynomial.C (ω t)

/-- Definitional expansion of `Matrix.richardsonCorrectionPoly` at step `0`. -/
@[simp, grind =]
theorem richardsonCorrectionPoly_zero (ω : ℕ → R) :
    richardsonCorrectionPoly ω 0 = 0 := rfl

/-- Definitional expansion of `Matrix.richardsonCorrectionPoly` at step `t + 1`. -/
@[simp, grind =]
theorem richardsonCorrectionPoly_succ (ω : ℕ → R) (t : ℕ) :
    richardsonCorrectionPoly ω (t + 1) =
      (1 - Polynomial.C (ω t) * Polynomial.X) * richardsonCorrectionPoly ω t +
        Polynomial.C (ω t) := rfl

/-- The `ν`-step Richardson correction polynomial has degree strictly less than `ν`. -/
theorem richardsonCorrectionPoly_mem_degreeLT (ω : ℕ → R) (ν : ℕ) :
    richardsonCorrectionPoly ω ν ∈ Polynomial.degreeLT R ν := by
  induction ν with
  | zero => simp
  | succ t ih =>
    rw [richardsonCorrectionPoly_succ, Polynomial.mem_degreeLT]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · have hlin : (1 - Polynomial.C (ω t) * Polynomial.X).degree ≤ 1 := by
        refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le 1))
        · exact Polynomial.degree_C_mul_X_le (ω t)
      rcases eq_or_ne (richardsonCorrectionPoly ω t) 0 with h0 | hne
      · simp [h0]
      · obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp (mt Polynomial.degree_eq_bot.mp hne)
        have hmt : m < t := WithBot.coe_lt_coe.mp (hm ▸ Polynomial.mem_degreeLT.mp ih)
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        rw [← hm]
        have hstep : (1 : WithBot ℕ) + (m : WithBot ℕ) < ((t + 1 : ℕ) : WithBot ℕ) := by
          exact_mod_cast (by omega : 1 + m < t + 1)
        exact (add_le_add hlin le_rfl).trans_lt hstep
    · exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.succ_pos t))

/-- Residual polynomial factorization for `ν` steps of non-stationary Richardson iteration:
$1 - X q_\nu(X) = \prod_{t=0}^{\nu-1} (1 - \omega_t X)$. -/
theorem one_sub_X_mul_richardsonCorrectionPoly (ω : ℕ → R) (ν : ℕ) :
    1 - Polynomial.X * richardsonCorrectionPoly ω ν =
      ∏ t ∈ Finset.range ν, (1 - Polynomial.C (ω t) * Polynomial.X) := by
  induction ν with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, ← ih, richardsonCorrectionPoly_succ]
    ring

end RichardsonPoly

section PolynomialSmoother

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Fixed polynomial smoother action $p(M^{-1} A) M^{-1} b$ for preconditioned linear systems
$A u = b$ with preconditioner $M$. -/
noncomputable def polySmootherApply (A M : Matrix I I R) (p : Polynomial R) (b : I → R) : I → R :=
  (Polynomial.aeval (M⁻¹ * A) p) *ᵥ (M⁻¹ *ᵥ b)

/-- Definitional expansion of `Matrix.polySmootherApply`. -/
theorem polySmootherApply_def (A M : Matrix I I R) (p : Polynomial R) (b : I → R) :
    polySmootherApply A M p b = (Polynomial.aeval (M⁻¹ * A) p) *ᵥ (M⁻¹ *ᵥ b) := rfl

@[simp, grind =]
theorem polySmootherApply_zero_poly (A M : Matrix I I R) (b : I → R) :
    polySmootherApply A M 0 b = 0 := by
  simp [polySmootherApply_def]

@[simp, grind =]
theorem polySmootherApply_zero_vec (A M : Matrix I I R) (p : Polynomial R) :
    polySmootherApply A M p 0 = 0 := by
  simp [polySmootherApply_def]

@[simp, grind =]
theorem polySmootherApply_one_poly (A M : Matrix I I R) (b : I → R) :
    polySmootherApply A M 1 b = M⁻¹ *ᵥ b := by
  simp [polySmootherApply_def]

/-- Error propagation identity for a fixed polynomial smoother: for every vector `u`,
$u - p(M^{-1} A) M^{-1} (A u) = (1 - X p)(M^{-1} A) u$. -/
theorem sub_polySmootherApply_eq_residualPoly (A M : Matrix I I R) (p : Polynomial R) (u : I → R) :
    u - polySmootherApply A M p (A *ᵥ u) =
      (Polynomial.aeval (M⁻¹ * A) (1 - Polynomial.X * p)) *ᵥ u := by
  rw [polySmootherApply_def, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, map_sub, map_one,
    map_mul, aeval_X, sub_mulVec, one_mulVec]
  have hcomm : (M⁻¹ * A) * Polynomial.aeval (M⁻¹ * A) p =
      Polynomial.aeval (M⁻¹ * A) p * (M⁻¹ * A) := by
    have h1 := map_mul (Polynomial.aeval (M⁻¹ * A)) Polynomial.X p
    have h2 := map_mul (Polynomial.aeval (M⁻¹ * A)) p Polynomial.X
    rw [mul_comm Polynomial.X p] at h1
    simpa [aeval_X] using h1.symm.trans h2
  rw [hcomm]

/-- Error identity in terms of the exact solution $A^{-1} b$ when `A` is invertible:
$A^{-1} b - p(M^{-1} A) M^{-1} b = (1 - X p)(M^{-1} A) (A^{-1} b)$. -/
theorem inv_mulVec_sub_polySmootherApply {A : Matrix I I R} (hA : IsUnit A) (M : Matrix I I R)
    (p : Polynomial R) (b : I → R) :
    A⁻¹ *ᵥ b - polySmootherApply A M p b =
      (Polynomial.aeval (M⁻¹ * A) (1 - Polynomial.X * p)) *ᵥ (A⁻¹ *ᵥ b) := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hAb : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  simpa [hAb] using sub_polySmootherApply_eq_residualPoly A M p (A⁻¹ *ᵥ b)

/-- Non-stationary preconditioned Richardson iteration starting from $x_0 = 0$:
$x_{t+1} = x_t + \omega_t M^{-1}(b - A x_t)$. -/
noncomputable def richardsonSmootherIter (A M : Matrix I I R) (ω : ℕ → R) (b : I → R) :
    ℕ → I → R
  | 0 => 0
  | t + 1 =>
    let x := richardsonSmootherIter A M ω b t
    x + ω t • (M⁻¹ *ᵥ (b - A *ᵥ x))

/-- Definitional expansion of `Matrix.richardsonSmootherIter` at step `0`. -/
@[simp, grind =]
theorem richardsonSmootherIter_zero (A M : Matrix I I R) (ω : ℕ → R) (b : I → R) :
    richardsonSmootherIter A M ω b 0 = 0 := rfl

/-- Definitional expansion of `Matrix.richardsonSmootherIter` at step `t + 1`. -/
@[simp, grind =]
theorem richardsonSmootherIter_succ (A M : Matrix I I R) (ω : ℕ → R) (b : I → R) (t : ℕ) :
    richardsonSmootherIter A M ω b (t + 1) =
      richardsonSmootherIter A M ω b t +
        ω t • (M⁻¹ *ᵥ (b - A *ᵥ richardsonSmootherIter A M ω b t)) := rfl

/-- Every `ν`-step non-stationary Richardson iterate coincides with applying the fixed polynomial
smoother for `richardsonCorrectionPoly ω ν`. -/
theorem richardsonSmootherIter_eq_polySmootherApply (A M : Matrix I I R) (ω : ℕ → R)
    (b : I → R) (ν : ℕ) :
    richardsonSmootherIter A M ω b ν =
      polySmootherApply A M (richardsonCorrectionPoly ω ν) b := by
  induction ν with
  | zero => simp
  | succ t ih =>
    rw [richardsonSmootherIter_succ, ih, polySmootherApply_def, polySmootherApply_def,
      richardsonCorrectionPoly_succ]
    set B : Matrix I I R := M⁻¹ * A
    set Q : Matrix I I R := Polynomial.aeval B (richardsonCorrectionPoly ω t)
    set z : I → R := M⁻¹ *ᵥ b
    have hstep : M⁻¹ *ᵥ (b - A *ᵥ (Q *ᵥ z)) = z - (B * Q) *ᵥ z := by
      rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    have hrhs : Polynomial.aeval B
        ((1 - Polynomial.C (ω t) * Polynomial.X) * richardsonCorrectionPoly ω t +
          Polynomial.C (ω t)) = Q - ω t • (B * Q) + ω t • 1 := by
      simp only [map_add, map_mul, map_sub, aeval_C, aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_mul, Q]
    rw [hstep, hrhs, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, smul_sub]
    abel

/-- Error identity for `ν` steps of non-stationary Richardson smoothing in polynomial product form:
$u - x_\nu = \bigl(\prod_{t=0}^{\nu-1} (1 - \omega_t X)\bigr)(M^{-1} A) u$. -/
theorem sub_richardsonSmootherIter_eq_aeval_prod (A M : Matrix I I R) (ω : ℕ → R)
    (u : I → R) (ν : ℕ) :
    u - richardsonSmootherIter A M ω (A *ᵥ u) ν =
      (Polynomial.aeval (M⁻¹ * A)
        (∏ t ∈ Finset.range ν, (1 - Polynomial.C (ω t) * Polynomial.X))) *ᵥ u := by
  rw [richardsonSmootherIter_eq_polySmootherApply, sub_polySmootherApply_eq_residualPoly,
    one_sub_X_mul_richardsonCorrectionPoly]

/-- Pairwise commutativity of the linear Richardson error factors $I - \omega_t M^{-1} A$. -/
theorem commute_one_sub_smul_mul (A M : Matrix I I R) (ω : ℕ → R) (s t : ℕ) :
    Commute (1 - ω s • (M⁻¹ * A)) (1 - ω t • (M⁻¹ * A)) := by
  have h : ∀ k, 1 - ω k • (M⁻¹ * A) =
      Polynomial.aeval (M⁻¹ * A) (1 - Polynomial.C (ω k) * Polynomial.X) := fun k ↦ by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [h s, h t, Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

/-- Error identity for `ν` steps of non-stationary Richardson smoothing as the commuting matrix
product $\bigl(\prod_{t=0}^{\nu-1} (I - \omega_t M^{-1} A)\bigr) u$. -/
theorem sub_richardsonSmootherIter_eq_noncommProd (A M : Matrix I I R) (ω : ℕ → R)
    (u : I → R) (ν : ℕ) :
    u - richardsonSmootherIter A M ω (A *ᵥ u) ν =
      ((Finset.range ν).noncommProd (fun t ↦ 1 - ω t • (M⁻¹ * A))
        (fun s _ t _ _ ↦ commute_one_sub_smul_mul A M ω s t)) *ᵥ u := by
  rw [sub_richardsonSmootherIter_eq_aeval_prod]
  congr 1
  have hcomm_poly : Set.Pairwise (↑(Finset.range ν) : Set ℕ) fun s t ↦
      Commute (1 - Polynomial.C (ω s) * Polynomial.X) (1 - Polynomial.C (ω t) * Polynomial.X) :=
    fun _ _ _ _ _ ↦ Commute.all _ _
  have hprod_eq : (∏ t ∈ Finset.range ν, (1 - Polynomial.C (ω t) * Polynomial.X)) =
      (Finset.range ν).noncommProd (fun t ↦ 1 - Polynomial.C (ω t) * Polynomial.X) hcomm_poly :=
    (Finset.noncommProd_eq_prod _ _).symm
  rw [hprod_eq, Finset.map_noncommProd (Finset.range ν) _ hcomm_poly (Polynomial.aeval (M⁻¹ * A))]
  refine Finset.noncommProd_congr rfl (fun t _ ↦ ?_) _
  simp [Algebra.algebraMap_eq_smul_one]

/-- Stationary weighted Jacobi / Richardson specialization ($\omega_t \equiv \omega_0$):
residual polynomial $(1 - \omega_0 X)^\nu$ and error matrix $(I - \omega_0 M^{-1} A)^\nu$. -/
theorem sub_richardsonSmootherIter_const (A M : Matrix I I R) (ω₀ : R) (u : I → R) (ν : ℕ) :
    u - richardsonSmootherIter A M (fun _ ↦ ω₀) (A *ᵥ u) ν =
      ((1 - ω₀ • (M⁻¹ * A)) ^ ν) *ᵥ u ∧
    1 - Polynomial.X * richardsonCorrectionPoly (fun _ ↦ ω₀) ν =
      (1 - Polynomial.C ω₀ * Polynomial.X) ^ ν := by
  have hpoly : 1 - Polynomial.X * richardsonCorrectionPoly (fun _ ↦ ω₀) ν =
      (1 - Polynomial.C ω₀ * Polynomial.X) ^ ν := by
    rw [one_sub_X_mul_richardsonCorrectionPoly, Finset.prod_const, Finset.card_range]
  refine ⟨?_, hpoly⟩
  rw [richardsonSmootherIter_eq_polySmootherApply, sub_polySmootherApply_eq_residualPoly, hpoly,
    map_pow]
  simp [Algebra.algebraMap_eq_smul_one]

end PolynomialSmoother

end Matrix

namespace Polynomial

section ShiftedChebyshev

/-- Affine change of variables mapping $[\alpha, \beta]$ onto $[-1, 1]$ with $\alpha \mapsto 1$
and $\beta \mapsto -1$: $\psi_{\alpha,\beta}(X) = \frac{\beta + \alpha}{\beta - \alpha}
- \frac{2}{\beta - \alpha} X$. -/
noncomputable def chebyshevAffineMap (α β : ℝ) : Polynomial ℝ :=
  C ((β + α) / (β - α)) - C (2 / (β - α)) * X

/-- Definitional expansion of `Polynomial.chebyshevAffineMap`. -/
theorem chebyshevAffineMap_def (α β : ℝ) :
    chebyshevAffineMap α β = C ((β + α) / (β - α)) - C (2 / (β - α)) * X := rfl

/-- Evaluation formula for `Polynomial.chebyshevAffineMap` when `α ≠ β`:
$\psi_{\alpha,\beta}(\mu) = \frac{\beta + \alpha - 2\mu}{\beta - \alpha}$. -/
theorem chebyshevAffineMap_eval {α β : ℝ} (hαβ : α ≠ β) (μ : ℝ) :
    (chebyshevAffineMap α β).eval μ = (β + α - 2 * μ) / (β - α) := by
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr hαβ.symm
  simp only [chebyshevAffineMap_def, eval_sub, eval_C, eval_mul, eval_X]
  field_simp [hsub]

@[simp, grind =]
theorem chebyshevAffineMap_eval_zero (α β : ℝ) :
    (chebyshevAffineMap α β).eval 0 = (β + α) / (β - α) := by
  simp [chebyshevAffineMap_def]

/-- Shifted and normalized Chebyshev residual polynomial on $[\alpha, \beta]$:
$r_\nu(\mu) = T_\nu(\psi_{\alpha,\beta}(\mu)) / T_\nu((\beta + \alpha)/(\beta - \alpha))$. -/
noncomputable def chebyshevResidualPoly (ν : ℕ) (α β : ℝ) : Polynomial ℝ :=
  C (((Chebyshev.T ℝ ν).eval ((β + α) / (β - α)))⁻¹) *
    (Chebyshev.T ℝ ν).comp (chebyshevAffineMap α β)

/-- Definitional expansion of `Polynomial.chebyshevResidualPoly`. -/
theorem chebyshevResidualPoly_def (ν : ℕ) (α β : ℝ) :
    chebyshevResidualPoly ν α β =
      C (((Chebyshev.T ℝ ν).eval ((β + α) / (β - α)))⁻¹) *
        (Chebyshev.T ℝ ν).comp (chebyshevAffineMap α β) := rfl

/-- The `t`-th shifted Chebyshev root on $[\alpha, \beta]$:
$\mu_t = \frac{\beta + \alpha}{2} - \frac{\beta - \alpha}{2}
\cos\bigl(\frac{(2t + 1)\pi}{2\nu}\bigr)$. -/
noncomputable def chebyshevRoot (ν : ℕ) (α β : ℝ) (t : ℕ) : ℝ :=
  (β + α) / 2 - ((β - α) / 2) * Real.cos ((2 * (t : ℝ) + 1) * Real.pi / (2 * (ν : ℝ)))

/-- Definitional expansion of `Polynomial.chebyshevRoot`. -/
theorem chebyshevRoot_def (ν : ℕ) (α β : ℝ) (t : ℕ) :
    chebyshevRoot ν α β t =
      (β + α) / 2 - ((β - α) / 2) * Real.cos ((2 * (t : ℝ) + 1) * Real.pi / (2 * (ν : ℝ))) := rfl

/-- The `t`-th reciprocal-root Chebyshev smoothing weight $\omega_t = \mu_t^{-1}$. -/
noncomputable def chebyshevWeight (ν : ℕ) (α β : ℝ) (t : ℕ) : ℝ :=
  (chebyshevRoot ν α β t)⁻¹

/-- Definitional expansion of `Polynomial.chebyshevWeight`. -/
theorem chebyshevWeight_def (ν : ℕ) (α β : ℝ) (t : ℕ) :
    chebyshevWeight ν α β t = (chebyshevRoot ν α β t)⁻¹ := rfl

/-- For $\nu \ge 1$ and $0 < \alpha < \beta$, the normalization denominator
$T_\nu((\beta + \alpha)/(\beta - \alpha))$ strictly exceeds $1$. -/
theorem one_lt_chebyshev_T_eval_ratio {ν : ℕ} (hν : 1 ≤ ν) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) :
    1 < (Chebyshev.T ℝ ν).eval ((β + α) / (β - α)) := by
  have hsub : 0 < β - α := sub_pos.mpr hαβ
  have hratio : 1 < (β + α) / (β - α) := by
    rw [one_lt_div hsub]
    linarith
  have hνz : (ν : ℤ) ≠ 0 := by omega
  exact Chebyshev.one_lt_eval_T_real hνz hratio

/-- Pointwise evaluation formula for `Polynomial.chebyshevResidualPoly` when `α ≠ β`. -/
theorem chebyshevResidualPoly_eval (ν : ℕ) {α β : ℝ} (hαβ : α ≠ β) (μ : ℝ) :
    (chebyshevResidualPoly ν α β).eval μ =
      ((Chebyshev.T ℝ ν).eval ((β + α) / (β - α)))⁻¹ *
        (Chebyshev.T ℝ ν).eval ((β + α - 2 * μ) / (β - α)) := by
  rw [chebyshevResidualPoly_def, eval_mul, eval_C, eval_comp, chebyshevAffineMap_eval hαβ]

/-- Normalization at the origin: $r_\nu(0) = 1$ for $\nu \ge 1$ and $0 < \alpha < \beta$. -/
@[simp, grind =]
theorem chebyshevResidualPoly_eval_zero {ν : ℕ} (hν : 1 ≤ ν) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) :
    (chebyshevResidualPoly ν α β).eval 0 = 1 := by
  have hT_pos : 0 < (Chebyshev.T ℝ ν).eval ((β + α) / (β - α)) :=
    lt_trans zero_lt_one (one_lt_chebyshev_T_eval_ratio hν hα hαβ)
  rw [chebyshevResidualPoly_def, eval_mul, eval_C, eval_comp, chebyshevAffineMap_eval_zero,
    inv_mul_cancel₀ hT_pos.ne']

private lemma natDegree_chebyshevAffineMap {α β : ℝ} (hαβ : α ≠ β) :
    (chebyshevAffineMap α β).natDegree = 1 := by
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr hαβ.symm
  have hc : -(2 / (β - α)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero two_ne_zero hsub)
  have hform : chebyshevAffineMap α β =
      C (-(2 / (β - α))) * X + C ((β + α) / (β - α)) := by
    rw [chebyshevAffineMap_def, map_neg]
    ring
  have h1 : (C (-(2 / (β - α))) * X).natDegree = 1 := natDegree_C_mul_X _ hc
  have h0 : (C ((β + α) / (β - α))).natDegree < (C (-(2 / (β - α))) * X).natDegree := by
    rw [natDegree_C, h1]
    exact Nat.zero_lt_one
  rw [hform, natDegree_add_eq_left_of_natDegree_lt h0, h1]

/-- Exact natural degree of `Polynomial.chebyshevResidualPoly` for $\nu \ge 1$ and
$0 < \alpha < \beta$: $\deg(r_\nu) = \nu$. -/
theorem natDegree_chebyshevResidualPoly {ν : ℕ} (hν : 1 ≤ ν) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) :
    (chebyshevResidualPoly ν α β).natDegree = ν := by
  have hT_pos : 0 < (Chebyshev.T ℝ ν).eval ((β + α) / (β - α)) :=
    lt_trans zero_lt_one (one_lt_chebyshev_T_eval_ratio hν hα hαβ)
  have hpsi : (chebyshevAffineMap α β).natDegree = 1 := natDegree_chebyshevAffineMap hαβ.ne
  rw [chebyshevResidualPoly_def, natDegree_C_mul (inv_ne_zero hT_pos.ne'), natDegree_comp,
    Chebyshev.natDegree_T ℝ ν, Int.natAbs_natCast, hpsi, mul_one]

/-- Membership of `chebyshevResidualPoly ν α β` in `Polynomial.residualPolySet ℝ ν` for
$\nu \ge 1$ and $0 < \alpha < \beta$. -/
theorem chebyshevResidualPoly_mem_residualPolySet {ν : ℕ} (hν : 1 ≤ ν) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) :
    chebyshevResidualPoly ν α β ∈ Polynomial.residualPolySet ℝ ν := by
  rw [Polynomial.mem_residualPolySet_iff]
  refine ⟨Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le ?_),
    chebyshevResidualPoly_eval_zero hν hα hαβ⟩
  rw [natDegree_chebyshevResidualPoly hν hα hαβ]

/-- Every shifted Chebyshev root $\mu_t$ ($t < \nu$) lies strictly inside $(\alpha, \beta)$. -/
theorem chebyshevRoot_mem_Ioo {ν t : ℕ} (ht : t < ν) {α β : ℝ} (hαβ : α < β) :
    chebyshevRoot ν α β t ∈ Set.Ioo α β := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ht)
  have hθ_pos : 0 < (2 * (t : ℝ) + 1) * Real.pi / (2 * (ν : ℝ)) := by positivity
  have hθ_lt : (2 * (t : ℝ) + 1) * Real.pi / (2 * (ν : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (ν : ℝ))]
    have h2t : (2 * (t : ℝ) + 1) < 2 * (ν : ℝ) := by exact_mod_cast (by omega : 2 * t + 1 < 2 * ν)
    nlinarith [Real.pi_pos]
  have hcos_gt : -1 < Real.cos ((2 * (t : ℝ) + 1) * Real.pi / (2 * (ν : ℝ))) := by
    simpa [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos.le le_rfl hθ_lt
  have hcos_lt : Real.cos ((2 * (t : ℝ) + 1) * Real.pi / (2 * (ν : ℝ))) < 1 := by
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ_lt.le hθ_pos
  have hsub : 0 < (β - α) / 2 := by linarith
  rw [chebyshevRoot_def, Set.mem_Ioo]
  constructor <;> nlinarith

/-- Every shifted Chebyshev root $\mu_t$ ($t < \nu$) on $[\alpha, \beta]$ ($0 < \alpha < \beta$)
is strictly positive. -/
theorem chebyshevRoot_pos {ν t : ℕ} (ht : t < ν) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    0 < chebyshevRoot ν α β t :=
  lt_trans hα (chebyshevRoot_mem_Ioo ht hαβ).1

/-- Distinct indices $t < \nu$ produce distinct shifted Chebyshev roots on $[\alpha, \beta]$
($\alpha < \beta$). -/
theorem chebyshevRoot_injOn (ν : ℕ) {α β : ℝ} (hαβ : α < β) :
    Set.InjOn (chebyshevRoot ν α β) (Finset.range ν) := by
  have hnodup := (Finset.range ν).nodup_map_iff_injOn.mp (Chebyshev.roots_T_real_nodup ν)
  intro s hs t ht hst
  simp only [chebyshevRoot_def] at hst
  have hsub : (β - α) / 2 ≠ 0 := by linarith
  have hcos : Real.cos ((2 * (s : ℝ) + 1) * Real.pi / (2 * (ν : ℝ))) =
      Real.cos ((2 * (t : ℝ) + 1) * Real.pi / (2 * (ν : ℝ))) := by
    apply mul_left_cancel₀ hsub
    linarith
  exact hnodup hs ht hcos

/-- Each shifted Chebyshev node $\mu_t$ ($t < \nu$) is a root of `chebyshevResidualPoly ν α β`. -/
@[simp, grind =]
theorem chebyshevResidualPoly_eval_chebyshevRoot {ν t : ℕ} (ht : t < ν) {α β : ℝ}
    (hαβ : α < β) :
    (chebyshevResidualPoly ν α β).eval (chebyshevRoot ν α β t) = 0 := by
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr hαβ.ne'
  rw [chebyshevResidualPoly_eval ν hαβ.ne]
  have harg : (β + α - 2 * chebyshevRoot ν α β t) / (β - α) =
      Real.cos ((2 * (t : ℝ) + 1) * Real.pi / (2 * (ν : ℝ))) := by
    rw [chebyshevRoot_def]
    field_simp [hsub]
    ring
  rw [harg, Chebyshev.T_real_cos]
  have hν_ne : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt ht))
  have hmul : ((ν : ℤ) : ℝ) * ((2 * (t : ℝ) + 1) * Real.pi / (2 * (ν : ℝ))) =
      (t : ℝ) * Real.pi + Real.pi / 2 := by
    push_cast
    field_simp [hν_ne]
  rw [hmul, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero]

/-- Exact nodal product factorization of the shifted Chebyshev residual polynomial on
$[\alpha, \beta]$ ($0 < \alpha < \beta$, $\nu \ge 1$):
$$r_\nu(X) = \prod_{t=0}^{\nu-1} \bigl(1 - \omega_t X\bigr), \qquad \omega_t = \mu_t^{-1}.$$ -/
theorem chebyshevResidualPoly_eq_prod {ν : ℕ} (hν : 1 ≤ ν) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) :
    chebyshevResidualPoly ν α β =
      ∏ t ∈ Finset.range ν, (1 - C (chebyshevWeight ν α β t) * X) := by
  let P : Polynomial ℝ := chebyshevResidualPoly ν α β
  let Q : Polynomial ℝ := ∏ t ∈ Finset.range ν, (1 - C (chebyshevWeight ν α β t) * X)
  have hP_deg : P.natDegree = ν := natDegree_chebyshevResidualPoly hν hα hαβ
  have hP0 : P.eval 0 = 1 := chebyshevResidualPoly_eval_zero hν hα hαβ
  have hQ0 : Q.eval 0 = 1 := by
    simp [Q, eval_prod]
  have hQ_deg : Q.natDegree ≤ ν := by
    calc
      Q.natDegree ≤ ∑ t ∈ Finset.range ν, (1 - C (chebyshevWeight ν α β t) * X).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _t ∈ Finset.range ν, 1 := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      _ = ν := by simp
  have hQ_root : ∀ t ∈ Finset.range ν, Q.eval (chebyshevRoot ν α β t) = 0 := by
    intro t ht
    rw [eval_prod]
    refine Finset.prod_eq_zero ht ?_
    have hpos : 0 < chebyshevRoot ν α β t := chebyshevRoot_pos (Finset.mem_range.mp ht) hα hαβ
    simp [chebyshevWeight_def, inv_mul_cancel₀ hpos.ne']
  have hdiff_root : ∀ t ∈ Finset.range ν, (P - Q).eval (chebyshevRoot ν α β t) = 0 := by
    intro t ht
    rw [eval_sub, chebyshevResidualPoly_eval_chebyshevRoot (Finset.mem_range.mp ht) hαβ,
      hQ_root t ht, sub_self]
  have hdiff_zero : (P - Q).eval 0 = 0 := by
    rw [eval_sub, hP0, hQ0, sub_self]
  have hdiff_deg : (P - Q).natDegree ≤ ν :=
    (Polynomial.natDegree_sub_le P Q).trans (max_le hP_deg.le hQ_deg)
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℝ := insert 0 ((Finset.range ν).image (chebyshevRoot ν α β))
  have h0_not_mem : (0 : ℝ) ∉ (Finset.range ν).image (chebyshevRoot ν α β) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨t, ht, h0⟩
    linarith [chebyshevRoot_pos (Finset.mem_range.mp ht) hα hαβ]
  have hS_card : S.card = ν + 1 := by
    rw [Finset.card_insert_of_notMem h0_not_mem,
      Finset.card_image_of_injOn (chebyshevRoot_injOn ν hαβ), Finset.card_range]
  have hS_sub : S.val ⊆ (P - Q).roots := by
    intro x hx
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot]
    rcases Finset.mem_insert.mp (Finset.mem_val.mp hx) with rfl | hx_img
    · exact hdiff_zero
    · rcases Finset.mem_image.mp hx_img with ⟨t, ht, rfl⟩
      exact hdiff_root t ht
  have hle : S.val.card ≤ (P - Q).roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hS_sub)
  have hroots_le : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
  have : ν + 1 ≤ ν := by
    calc
      ν + 1 = S.card := hS_card.symm
      _ = S.val.card := rfl
      _ ≤ (P - Q).roots.card := hle
      _ ≤ (P - Q).natDegree := hroots_le
      _ ≤ ν := hdiff_deg
  omega

/-- Specialization of the Chebyshev nodal product factorization to spectral intervals
$[\lambda / q, \lambda]$ ($\lambda > 0$, $q > 1$), matching center
$\theta = (\lambda + \lambda / q) / 2$ and half-width $\delta = (\lambda - \lambda / q) / 2$. -/
theorem chebyshevResidualPoly_ratio_eq_prod {ν : ℕ} (hν : 1 ≤ ν) {lam q : ℝ} (hlam : 0 < lam)
    (hq : 1 < q) :
    let θ := (lam + lam / q) / 2
    let δ := (lam - lam / q) / 2
    chebyshevResidualPoly ν (lam / q) lam =
      ∏ t ∈ Finset.range ν,
        (1 - C ((θ - δ * Real.cos ((2 * (t : ℝ) + 1) * Real.pi / (2 * (ν : ℝ))))⁻¹) * X) := by
  dsimp only
  have hα : 0 < lam / q := div_pos hlam (lt_trans zero_lt_one hq)
  have hαβ : lam / q < lam := (div_lt_iff₀ (lt_trans zero_lt_one hq)).mpr (by nlinarith)
  rw [chebyshevResidualPoly_eq_prod hν hα hαβ]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  simp [chebyshevWeight_def, chebyshevRoot_def]

/-- Uniform minimax bound for the shifted Chebyshev residual polynomial on $[\alpha, \beta]$:
for $\nu \ge 1$, $0 < \alpha < \beta$, and $\mu \in [\alpha, \beta]$,
$|r_\nu(\mu)| \le T_\nu((\beta + \alpha)/(\beta - \alpha))^{-1}$. -/
theorem abs_eval_chebyshevResidualPoly_le {ν : ℕ} (hν : 1 ≤ ν) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) {μ : ℝ} (hμ : μ ∈ Set.Icc α β) :
    |(chebyshevResidualPoly ν α β).eval μ| ≤
      ((Chebyshev.T ℝ ν).eval ((β + α) / (β - α)))⁻¹ := by
  have hT_pos : 0 < (Chebyshev.T ℝ ν).eval ((β + α) / (β - α)) :=
    lt_trans zero_lt_one (one_lt_chebyshev_T_eval_ratio hν hα hαβ)
  have hsub : 0 < β - α := sub_pos.mpr hαβ
  rw [chebyshevResidualPoly_eval ν hαβ.ne, abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
  have harg : |(β + α - 2 * μ) / (β - α)| ≤ 1 := by
    rw [abs_div, abs_of_pos hsub, div_le_one hsub, abs_le]
    rcases hμ with ⟨h1, h2⟩
    constructor <;> linarith
  have hT_le : |(Chebyshev.T ℝ ν).eval ((β + α - 2 * μ) / (β - α))| ≤ 1 :=
    Chebyshev.abs_eval_T_real_le_one ν harg
  calc
    ((Chebyshev.T ℝ ν).eval ((β + α) / (β - α)))⁻¹ *
        |(Chebyshev.T ℝ ν).eval ((β + α - 2 * μ) / (β - α))|
      ≤ ((Chebyshev.T ℝ ν).eval ((β + α) / (β - α)))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hT_le (inv_nonneg.mpr hT_pos.le)
    _ = ((Chebyshev.T ℝ ν).eval ((β + α) / (β - α)))⁻¹ := mul_one _

/-- Concrete degree-2 shifted Chebyshev witness on $[1, 3]$:
$T_2(2) = 7$, uniform bound $|r_2(\mu)| \le 1 / 7$ for all $\mu \in [1, 3]$, and exact 2-factor
nodal product factorization. -/
theorem chebyshevResidualPoly_deg_two_witness :
    (Chebyshev.T ℝ 2).eval ((3 + 1 : ℝ) / (3 - 1)) = 7 ∧
    (∀ μ ∈ Set.Icc (1 : ℝ) 3, |(chebyshevResidualPoly 2 1 3).eval μ| ≤ (7 : ℝ)⁻¹) ∧
    chebyshevResidualPoly 2 1 3 =
      (1 - C (chebyshevWeight 2 1 3 0) * X) * (1 - C (chebyshevWeight 2 1 3 1) * X) := by
  have hT2 : (Chebyshev.T ℝ 2).eval ((3 + 1 : ℝ) / (3 - 1)) = 7 := by
    rw [Chebyshev.T_two]
    norm_num
  refine ⟨hT2, fun μ hμ ↦ ?_, ?_⟩
  · simpa [hT2] using
      abs_eval_chebyshevResidualPoly_le (ν := 2) (by decide) (by norm_num) (by norm_num) hμ
  · rw [chebyshevResidualPoly_eq_prod (ν := 2) (by decide) (by norm_num) (by norm_num),
      Finset.prod_range_succ, Finset.prod_range_one]

end ShiftedChebyshev

end Polynomial

namespace Matrix

/-- Concrete `Fin 2` diagonal matrix witness contrasting non-stationary Chebyshev-Richardson
smoothing (which contracts the error on $[1, 3]$ by a factor $\le 1/7$) with the zero-weight
iteration $\omega \equiv 0$ (which leaves the initial error unchanged). -/
theorem chebyshev_richardson_smoother_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let u : Fin 2 → ℝ := ![1, 1]
    (∀ i : Fin 2,
      |(u - richardsonSmootherIter A M (Polynomial.chebyshevWeight 2 1 3) (A *ᵥ u) 2) i| ≤
        (7 : ℝ)⁻¹) ∧
    u - richardsonSmootherIter A M (fun _ ↦ 0) (A *ᵥ u) 2 = u := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
  set M : Matrix (Fin 2) (Fin 2) ℝ := 1
  set u : Fin 2 → ℝ := ![1, 1]
  have hMA : M⁻¹ * A = A := by simp [M]
  have hzero : u - richardsonSmootherIter A M (fun _ ↦ 0) (A *ᵥ u) 2 = u := by
    rw [(sub_richardsonSmootherIter_const A M 0 u 2).1]
    simp
  refine ⟨fun i ↦ ?_, hzero⟩
  rw [sub_richardsonSmootherIter_eq_aeval_prod, hMA,
    ← Polynomial.chebyshevResidualPoly_eq_prod (ν := 2) (by decide) (by norm_num) (by norm_num)]
  have hdiag : Polynomial.aeval A (Polynomial.chebyshevResidualPoly 2 1 3) =
      Matrix.diagonal
        (fun j : Fin 2 ↦ (Polynomial.chebyshevResidualPoly 2 1 3).eval (![1, 3] j)) := by
    simp [A]
  rw [hdiag, mulVec_diagonal]
  have hu : u i = 1 := by fin_cases i <;> rfl
  rw [hu, mul_one]
  have hmem : (![1, 3] : Fin 2 → ℝ) i ∈ Set.Icc (1 : ℝ) 3 := by
    fin_cases i <;> simp
  exact (Polynomial.chebyshevResidualPoly_deg_two_witness).2.1 _ hmem

end Matrix
