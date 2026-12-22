module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Linear Multistep Methods: Core Definitions, Consistency, and Taylor Defect Bounds

Core definitions for $k$-step linear multistep integrators on vector and Banach spaces—generating
polynomials $\rho, \sigma$, algebraic error constants, companion matrices, zero-stability, the
Dahlquist root condition, and multistep $A$-stability—together with the polynomial exactness
characterization of order-$p$ consistency and the $C^{p+1}$ Banach-space Taylor integral-remainder
defect bound.

## Main declarations

- `LinearMultistep`, `LinearMultistep.rhoPoly`, `LinearMultistep.sigmaPoly`,
  `LinearMultistep.IsNormalized`, `LinearMultistep.IsExplicit`,
  `LinearMultistep.multistepDefect`, `LinearMultistep.errorConstant`,
  `LinearMultistep.IsConsistent`, `LinearMultistep.IsConsistentOfOrder`,
  `LinearMultistep.companionMatrix`, `LinearMultistep.matrixInfNorm`,
  `LinearMultistep.IsZeroStable`, `LinearMultistep.SatisfiesDahlquistRootCondition`,
  `LinearMultistep.stabilityPoly`, `LinearMultistep.IsMultistepAStable`: core multistep
  structures, stability polynomials, and predicates.
- `LinearMultistep.errorConstant_zero_eq_eval_one`,
  `LinearMultistep.errorConstant_one_eq_deriv_sub_eval_one`, `LinearMultistep.isConsistent_iff`,
  `LinearMultistep.isConsistentOfOrder_iff_polynomial_defect_eq_zero`,
  `LinearMultistep.norm_multistepDefect_le_of_isConsistentOfOrder`: algebraic and polynomial
  consistency characterizations and Banach-space Taylor defect bound.

## References

* Wei Guo, Jannatul Ferdous Ema, Jing-Mei Qiu, *A Local Macroscopic Conservative (LoMaC) low
  rank tensor method with the discontinuous Galerkin method for the Vlasov dynamics*,
  arXiv:2210.07208 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial

/-- A $k$-step linear multistep method $(\alpha, \beta)$ on $\mathrm{Fin}\,(k + 1)$. -/
@[ext] structure LinearMultistep (k : ℕ) where
  /-- Step-state coefficients $(\alpha_0, \dots, \alpha_k) \in \mathbb{R}^{k+1}$. -/
  alpha : Fin (k + 1) → ℝ
  /-- Step-derivative coefficients $(\beta_0, \dots, \beta_k) \in \mathbb{R}^{k+1}$. -/
  beta : Fin (k + 1) → ℝ

namespace LinearMultistep

section CoreDefs
variable {k : ℕ}

/-- First generating polynomial $\rho(\zeta) = \sum_{j=0}^k \alpha_j \zeta^j$. -/
noncomputable def rhoPoly (M : LinearMultistep k) : ℝ[X] := ∑ j, C (M.alpha j) * X ^ (j : ℕ)

/-- Definitional unfolding of `rhoPoly`. -/
lemma rhoPoly_def (M : LinearMultistep k) : M.rhoPoly = ∑ j, C (M.alpha j) * X ^ (j : ℕ) := rfl

/-- Second generating polynomial $\sigma(\zeta) = \sum_{j=0}^k \beta_j \zeta^j$. -/
noncomputable def sigmaPoly (M : LinearMultistep k) : ℝ[X] := ∑ j, C (M.beta j) * X ^ (j : ℕ)

/-- Definitional unfolding of `sigmaPoly`. -/
lemma sigmaPoly_def (M : LinearMultistep k) :
    M.sigmaPoly = ∑ j, C (M.beta j) * X ^ (j : ℕ) := rfl

private lemma coeff_fin_poly (c : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    (∑ i : Fin (k + 1), C (c i) * X ^ (i : ℕ)).coeff (j : ℕ) = c j := by
  rw [Polynomial.finsetSum_coeff]; simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]; · simp
  · intro i _ hi; simp [show (j : ℕ) ≠ (i : ℕ) from fun h ↦ hi (Fin.ext h.symm)]
  · intro h; exact False.elim (h (Finset.mem_univ j))

/-- The $j$-th coefficient of $\rho$ is $\alpha_j$. -/
@[simp, grind =] lemma coeff_rhoPoly (M : LinearMultistep k) (j : Fin (k + 1)) :
    M.rhoPoly.coeff (j : ℕ) = M.alpha j := coeff_fin_poly M.alpha j

/-- The $j$-th coefficient of $\sigma$ is $\beta_j$. -/
@[simp, grind =] lemma coeff_sigmaPoly (M : LinearMultistep k) (j : Fin (k + 1)) :
    M.sigmaPoly.coeff (j : ℕ) = M.beta j := coeff_fin_poly M.beta j

/-- A $k$-step linear multistep method is normalized if $\alpha_k = 1$. -/
def IsNormalized (M : LinearMultistep k) : Prop := M.alpha (Fin.last k) = 1

/-- Definitional equality unfolding `IsNormalized`. -/
lemma isNormalized_def (M : LinearMultistep k) : M.IsNormalized = (M.alpha (Fin.last k) = 1) := rfl

/-- Characterization of `IsNormalized` as $\alpha_k = 1$. -/
@[simp, grind =] lemma isNormalized_iff {M : LinearMultistep k} :
    M.IsNormalized ↔ M.alpha (Fin.last k) = 1 := Iff.rfl

/-- A $k$-step linear multistep method is explicit if $\beta_k = 0$. -/
def IsExplicit (M : LinearMultistep k) : Prop := M.beta (Fin.last k) = 0

/-- Definitional equality unfolding `IsExplicit`. -/
lemma isExplicit_def (M : LinearMultistep k) : M.IsExplicit = (M.beta (Fin.last k) = 0) := rfl

/-- Characterization of `IsExplicit` as $\beta_k = 0$. -/
@[simp, grind =] lemma isExplicit_iff {M : LinearMultistep k} :
    M.IsExplicit ↔ M.beta (Fin.last k) = 0 := Iff.rfl

/-- Coefficients of $\rho$ vanish for all degrees strictly greater than $k$. -/
lemma coeff_rhoPoly_of_gt (M : LinearMultistep k) {m : ℕ} (hm : k < m) :
    M.rhoPoly.coeff m = 0 := by
  rw [rhoPoly, Polynomial.finsetSum_coeff]; exact Finset.sum_eq_zero fun j _ ↦ by
    simp [coeff_C_mul, coeff_X_pow, show m ≠ (j : ℕ) by have := j.isLt; omega]

/-- A normalized $k$-step method has $\mathrm{natDegree}(\rho) = k$. -/
lemma IsNormalized.natDegree_rhoPoly {M : LinearMultistep k} (hM : M.IsNormalized) :
    M.rhoPoly.natDegree = k := by
  have hck : M.rhoPoly.coeff k = 1 := M.coeff_rhoPoly (Fin.last k) |>.trans hM
  exact le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦ M.coeff_rhoPoly_of_gt hm)
    (le_natDegree_of_ne_zero (hck.symm ▸ one_ne_zero))

/-- A normalized $k$-step method has a monic first generating polynomial $\rho$. -/
lemma IsNormalized.monic_rhoPoly {M : LinearMultistep k} (hM : M.IsNormalized) : M.rhoPoly.Monic :=
  by rw [Monic, leadingCoeff, hM.natDegree_rhoPoly]; exact M.coeff_rhoPoly (Fin.last k) |>.trans hM

/-- A normalized $k$-step method has $\deg(\rho) = k$. -/
lemma IsNormalized.degree_rhoPoly {M : LinearMultistep k} (hM : M.IsNormalized) :
    M.rhoPoly.degree = k := by
  rw [degree_eq_natDegree hM.monic_rhoPoly.ne_zero, hM.natDegree_rhoPoly]

/-- Multistep truncation defect $\mathcal{L}_{\mathcal{M}}[y, y'; t, h] =
\sum_{j=0}^k (\alpha_j y(t + j h) - h \beta_j y'(t + j h))$. -/
def multistepDefect {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : LinearMultistep k) (y y' : ℝ → E) (t h : ℝ) : E :=
  ∑ j : Fin (k + 1),
    (M.alpha j • y (t + (j : ℝ) * h) - (h * M.beta j) • y' (t + (j : ℝ) * h))

/-- Evaluation formula for `multistepDefect`. -/
@[simp, grind =] lemma multistepDefect_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : LinearMultistep k) (y y' : ℝ → E) (t h : ℝ) :
    M.multistepDefect y y' t h =
      ∑ j,
        (M.alpha j • y (t + (j : ℝ) * h) - (h * M.beta j) • y' (t + (j : ℝ) * h)) := rfl

/-- Algebraic error constants $(C_q(\mathcal{M}))_{q \ge 0}$ of a $k$-step multistep method. -/
noncomputable def errorConstant (M : LinearMultistep k) : ℕ → ℝ
  | 0 => ∑ j : Fin (k + 1), M.alpha j
  | q + 1 => ∑ j : Fin (k + 1),
      ((((j : ℕ) : ℝ) ^ (q + 1) / ((q + 1).factorial : ℝ)) * M.alpha j -
        (((j : ℕ) : ℝ) ^ q / (q.factorial : ℝ)) * M.beta j)

/-- Definitional unfolding of `errorConstant`. -/
lemma errorConstant_def (M : LinearMultistep k) (q : ℕ) : M.errorConstant q = match q with
  | 0 => ∑ j : Fin (k + 1), M.alpha j
  | r + 1 => ∑ j : Fin (k + 1),
      ((((j : ℕ) : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ)) * M.alpha j -
        (((j : ℕ) : ℝ) ^ r / (r.factorial : ℝ)) * M.beta j) := rfl

/-- Zeroth error constant $C_0(\mathcal{M}) = \sum_{j=0}^k \alpha_j$. -/
@[simp, grind =] lemma errorConstant_zero (M : LinearMultistep k) :
    M.errorConstant 0 = ∑ j : Fin (k + 1), M.alpha j := rfl

/-- Error constant $C_{q+1}(\mathcal{M})$ for $q \in \mathbb{N}$. -/
@[simp, grind =] lemma errorConstant_succ (M : LinearMultistep k) (q : ℕ) :
    M.errorConstant (q + 1) = ∑ j : Fin (k + 1),
      ((((j : ℕ) : ℝ) ^ (q + 1) / ((q + 1).factorial : ℝ)) * M.alpha j -
        (((j : ℕ) : ℝ) ^ q / (q.factorial : ℝ)) * M.beta j) := rfl

/-- A $k$-step method is consistent if $C_0(\mathcal{M}) = C_1(\mathcal{M}) = 0$. -/
def IsConsistent (M : LinearMultistep k) : Prop := M.errorConstant 0 = 0 ∧ M.errorConstant 1 = 0

/-- Definitional equality unfolding `IsConsistent`. -/
lemma isConsistent_def (M : LinearMultistep k) :
    M.IsConsistent = (M.errorConstant 0 = 0 ∧ M.errorConstant 1 = 0) := rfl

/-- Consistency of order at least $p$: $C_q(\mathcal{M}) = 0$ for all $0 \le q \le p$. -/
def IsConsistentOfOrder (M : LinearMultistep k) (p : ℕ) : Prop :=
  ∀ q ≤ p, M.errorConstant q = 0

/-- Definitional equality unfolding `IsConsistentOfOrder`. -/
lemma isConsistentOfOrder_def (M : LinearMultistep k) (p : ℕ) :
    M.IsConsistentOfOrder p = (∀ q ≤ p, M.errorConstant q = 0) := rfl

/-- Characterization of `IsConsistentOfOrder p` via vanishing of $C_q$ for $q \le p$. -/
@[simp, grind =] lemma isConsistentOfOrder_iff {M : LinearMultistep k} {p : ℕ} :
    M.IsConsistentOfOrder p ↔ ∀ q ≤ p, M.errorConstant q = 0 := Iff.rfl

/-- Frobenius companion matrix $C_\rho \in \mathbb{R}^{k \times k}$ of a $k$-step method. -/
def companionMatrix (M : LinearMultistep k) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r s ↦
  if (r : ℕ) + 1 < k then (if (s : ℕ) = (r : ℕ) + 1 then 1 else 0)
  else -M.alpha (Fin.castSucc s)

/-- Definitional unfolding of `companionMatrix`. -/
lemma companionMatrix_def (M : LinearMultistep k) : M.companionMatrix = Matrix.of
  (fun r s : Fin k ↦ if (r : ℕ) + 1 < k then (if (s : ℕ) = (r : ℕ) + 1 then 1 else 0)
    else -M.alpha (Fin.castSucc s)) := rfl

/-- Entrywise evaluation of `companionMatrix`. -/
@[simp, grind =] lemma companionMatrix_apply (M : LinearMultistep k) (r s : Fin k) :
    M.companionMatrix r s = if (r : ℕ) + 1 < k then (if (s : ℕ) = (r : ℕ) + 1 then 1 else 0)
      else -M.alpha (Fin.castSucc s) := rfl

/-- Row-sum ($\ell^\infty$) matrix norm $\|B\|_\infty = \max_{r \in [k]} \sum_{s} |B_{rs}|$. -/
def matrixInfNorm (B : Matrix (Fin k) (Fin k) ℝ) : ℝ := if hk : 0 < k then
  Finset.univ.sup' ⟨(⟨0, hk⟩ : Fin k), Finset.mem_univ _⟩ fun r ↦ ∑ s, |B r s| else 0

/-- Definitional unfolding of `matrixInfNorm`. -/
lemma matrixInfNorm_def (B : Matrix (Fin k) (Fin k) ℝ) :
    matrixInfNorm B = if hk : 0 < k then
      Finset.univ.sup' ⟨(⟨0, hk⟩ : Fin k), Finset.mem_univ _⟩ fun r ↦ ∑ s, |B r s|
    else 0 := rfl

/-- The row-sum matrix norm $\|B\|_\infty$ is non-negative. -/
lemma matrixInfNorm_nonneg (B : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ matrixInfNorm B := by
  rw [matrixInfNorm]; split_ifs with hk; swap; · exact le_rfl
  exact le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.le_sup' (fun r : Fin k ↦ ∑ s, |B r s|) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))

/-- Every row's absolute entry sum is bounded above by `matrixInfNorm B`. -/
lemma row_sum_le_matrixInfNorm (B : Matrix (Fin k) (Fin k) ℝ) (r : Fin k) :
    ∑ s : Fin k, |B r s| ≤ matrixInfNorm B := by
  rw [matrixInfNorm, dite_eq_left (Nat.zero_lt_of_lt r.isLt)]
  exact Finset.le_sup' (fun i : Fin k ↦ ∑ s, |B i s|) (Finset.mem_univ r)

/-- Upper-bound characterization of `matrixInfNorm B ≤ C` for $C \ge 0$. -/
lemma matrixInfNorm_le_iff {B : Matrix (Fin k) (Fin k) ℝ} {C : ℝ} (hC : 0 ≤ C) :
    matrixInfNorm B ≤ C ↔ ∀ r : Fin k, ∑ s : Fin k, |B r s| ≤ C := by
  refine ⟨fun h r ↦ (row_sum_le_matrixInfNorm B r).trans h, fun h ↦ ?_⟩
  rw [matrixInfNorm]; split_ifs with hk; · exact Finset.sup'_le _ _ fun r _ ↦ h r
  exact hC

/-- A $k$-step method is zero-stable if $\exists K \ge 1, \forall n, \|C_\rho^n\|_\infty \le K$. -/
def IsZeroStable (M : LinearMultistep k) : Prop :=
  ∃ K ≥ (1 : ℝ), ∀ n : ℕ, matrixInfNorm (M.companionMatrix ^ n) ≤ K

/-- Definitional equality unfolding `IsZeroStable`. -/
lemma isZeroStable_def (M : LinearMultistep k) :
    M.IsZeroStable =
      (∃ K ≥ (1 : ℝ), ∀ n : ℕ, matrixInfNorm (M.companionMatrix ^ n) ≤ K) := rfl

/-- Characterization of `IsZeroStable` via uniform boundedness of companion matrix powers. -/
@[simp, grind =] lemma isZeroStable_iff {M : LinearMultistep k} :
    M.IsZeroStable ↔
      ∃ K ≥ (1 : ℝ), ∀ n : ℕ, matrixInfNorm (M.companionMatrix ^ n) ≤ K := Iff.rfl

/-- Dahlquist root condition over $\mathbb{C}$ for polynomials over any commutative semiring $R$
making $\mathbb{C}$ an $R$-algebra (including $\mathbb{C}[\zeta]$ and $\mathbb{R}[\zeta]$):
$|\zeta| \le 1$ and unit roots are simple. -/
def SatisfiesDahlquistRootCondition {R : Type*} [CommSemiring R] [Algebra R ℂ]
    (P : R[X]) : Prop :=
  ∀ ζ : ℂ, aeval ζ P = 0 → ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → aeval ζ P.derivative ≠ 0)

/-- Definitional equality unfolding `SatisfiesDahlquistRootCondition`. -/
lemma satisfiesDahlquistRootCondition_def {R : Type*} [CommSemiring R] [Algebra R ℂ] (P : R[X]) :
    SatisfiesDahlquistRootCondition P =
      (∀ ζ : ℂ, aeval ζ P = 0 →
        ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → aeval ζ P.derivative ≠ 0)) := rfl

/-- Characterization of `SatisfiesDahlquistRootCondition` via complex roots and simplicity on the
unit circle. -/
@[simp, grind =] lemma satisfiesDahlquistRootCondition_iff {R : Type*} [CommSemiring R]
    [Algebra R ℂ] {P : R[X]} :
    SatisfiesDahlquistRootCondition P ↔
      ∀ ζ : ℂ, aeval ζ P = 0 →
        ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → aeval ζ P.derivative ≠ 0) := Iff.rfl

/-- Multistep stability polynomial $\pi_{\mathcal{M}}(\zeta; q) = \rho(\zeta) - q \sigma(\zeta)$. -/
noncomputable def stabilityPoly (M : LinearMultistep k) (q : ℂ) : ℂ[X] :=
  M.rhoPoly.map (algebraMap ℝ ℂ) - C q * M.sigmaPoly.map (algebraMap ℝ ℂ)

/-- Definitional unfolding of `stabilityPoly`. -/
lemma stabilityPoly_def (M : LinearMultistep k) (q : ℂ) : M.stabilityPoly q =
  M.rhoPoly.map (algebraMap ℝ ℂ) - C q * M.sigmaPoly.map (algebraMap ℝ ℂ) := rfl

/-- Evaluation of the multistep stability polynomial at $\zeta \in \mathbb{C}$. -/
@[simp, grind =] lemma eval_stabilityPoly (M : LinearMultistep k) (q ζ : ℂ) :
    (M.stabilityPoly q).eval ζ = aeval ζ M.rhoPoly - q * aeval ζ M.sigmaPoly := by
  simp [stabilityPoly, aeval_def, eval_map]

/-- Multistep $A$-stability on $\{\mathrm{Re}\, q < 0\}$: $\alpha_k - q\beta_k \ne 0$ and
$|\zeta| < 1$. -/
def IsMultistepAStable (M : LinearMultistep k) : Prop := ∀ q : ℂ, q.re < 0 →
  ((M.alpha (Fin.last k) : ℂ) - q * (M.beta (Fin.last k) : ℂ)) ≠ 0 ∧
    ∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ‖ζ‖ < 1

/-- Definitional equality unfolding `IsMultistepAStable`. -/
lemma isMultistepAStable_def (M : LinearMultistep k) :
    M.IsMultistepAStable = (∀ q : ℂ, q.re < 0 →
      ((M.alpha (Fin.last k) : ℂ) - q * (M.beta (Fin.last k) : ℂ)) ≠ 0 ∧
        ∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ‖ζ‖ < 1) := rfl

/-- Characterization of `IsMultistepAStable` on the open left half-plane $\mathrm{Re}\,q < 0$. -/
@[simp, grind =] lemma isMultistepAStable_iff {M : LinearMultistep k} :
    M.IsMultistepAStable ↔ ∀ q : ℂ, q.re < 0 →
      ((M.alpha (Fin.last k) : ℂ) - q * (M.beta (Fin.last k) : ℂ)) ≠ 0 ∧
        ∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ‖ζ‖ < 1 := Iff.rfl

end CoreDefs

section ConsistencyAndTaylor
variable {k : ℕ}

/-- The zeroth error constant $C_0(\mathcal{M})$ equals $\rho(1)$. -/
theorem errorConstant_zero_eq_eval_one (M : LinearMultistep k) :
    M.errorConstant 0 = M.rhoPoly.eval 1 := by simp [rhoPoly, eval_finsetSum]

private lemma rhoPoly_deriv_eval_one (M : LinearMultistep k) :
    M.rhoPoly.derivative.eval 1 = ∑ j : Fin (k + 1), M.alpha j * (j : ℝ) := by
  simp only [rhoPoly, derivative_sum, eval_finsetSum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | _
  · simp [hj0]
  · rw [derivative_C_mul_X_pow]; simp

/-- The first error constant $C_1(\mathcal{M})$ equals $\rho'(1) - \sigma(1)$. -/
theorem errorConstant_one_eq_deriv_sub_eval_one (M : LinearMultistep k) :
    M.errorConstant 1 = M.rhoPoly.derivative.eval 1 - M.sigmaPoly.eval 1 := by
  simp only [errorConstant_succ, Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    pow_zero, Nat.factorial_zero, Finset.sum_sub_distrib, rhoPoly_deriv_eval_one, sigmaPoly,
    eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, one_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Algebraic characterization of consistency: $\rho(1) = 0$ and $\rho'(1) = \sigma(1)$. -/
@[simp, grind =] theorem isConsistent_iff {M : LinearMultistep k} :
    M.IsConsistent ↔
      M.rhoPoly.eval 1 = 0 ∧ M.rhoPoly.derivative.eval 1 = M.sigmaPoly.eval 1 := by
  rw [isConsistent_def, errorConstant_zero_eq_eval_one, errorConstant_one_eq_deriv_sub_eval_one,
    sub_eq_zero]

private lemma multistepDefect_monomial (M : LinearMultistep k) :
    ∀ q : ℕ, M.multistepDefect (fun τ : ℝ ↦ (X ^ q : ℝ[X]).eval τ)
      (fun τ : ℝ ↦ (X ^ q : ℝ[X]).derivative.eval τ) 0 1 =
        (q.factorial : ℝ) * M.errorConstant q
  | 0 => by simp [multistepDefect, errorConstant_zero, Finset.mul_sum]
  | q + 1 => by
    have hfac : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hfac1 : ((q + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + 1))
    simp only [multistepDefect, zero_add, mul_one, eval_pow, eval_X, derivative_X_pow,
      eval_mul, eval_C, smul_eq_mul, one_mul, errorConstant_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp [hfac, hfac1]

/-- Polynomial exactness characterization of order-$p$ consistency: $\mathcal{M}$ is consistent of
order at least $p$ iff $\mathcal{L}_{\mathcal{M}}[P, P'; 0, 1] = 0$ for every real polynomial $P$
of degree at most $p$. -/
theorem isConsistentOfOrder_iff_polynomial_defect_eq_zero (M : LinearMultistep k) {p : ℕ} :
    M.IsConsistentOfOrder p ↔ ∀ P : ℝ[X], P.degree ≤ p →
      M.multistepDefect (fun τ ↦ P.eval τ) (fun τ ↦ P.derivative.eval τ) 0 1 = 0 := by
  refine ⟨fun hM P hPdeg ↦ ?_, fun hpoly q hq ↦ ?_⟩
  · by_cases hP0 : P = 0
    · simp [hP0, multistepDefect]
    · have hnat : P.natDegree ≤ p := natDegree_le_iff_degree_le.mpr hPdeg
      have hexp : P = ∑ q ∈ Finset.range (p + 1), C (P.coeff q) * X ^ q := by
        simpa [C_mul_X_pow_eq_monomial] using as_sum_range' P (p + 1) (Nat.lt_succ_of_le hnat)
      have hevP : ∀ τ, P.eval τ =
          ∑ q ∈ Finset.range (p + 1), P.coeff q * (X ^ q : ℝ[X]).eval τ :=
        fun τ ↦ by simpa using eval_eq_sum_range' (Nat.lt_succ_of_le hnat) τ
      have hevP' : ∀ τ, P.derivative.eval τ =
          ∑ q ∈ Finset.range (p + 1), P.coeff q * (X ^ q : ℝ[X]).derivative.eval τ := by
        intro τ
        conv_lhs => rw [hexp]; rw [derivative_sum, eval_finsetSum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [derivative_C_mul, eval_mul, eval_C]
      have hlin : M.multistepDefect (fun τ ↦ P.eval τ) (fun τ ↦ P.derivative.eval τ) 0 1 =
          ∑ q ∈ Finset.range (p + 1), P.coeff q * M.multistepDefect
            (fun τ ↦ (X ^ q : ℝ[X]).eval τ)
            (fun τ ↦ (X ^ q : ℝ[X]).derivative.eval τ) 0 1 := by
        simp only [multistepDefect, hevP, hevP', smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlin]; exact Finset.sum_eq_zero fun q hq ↦ by
        rw [multistepDefect_monomial, hM q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]; ring
  · have h0 := hpoly (X ^ q) (by rw [degree_X_pow]; exact_mod_cast hq)
    rw [multistepDefect_monomial] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q))

private lemma global_taylor_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (y : ℝ → E) (n : ℕ) (t x : ℝ) (hy : ContDiff ℝ (n + 1 : ℕ) y) :
    y x =
      ∑ q ∈ Finset.range (n + 1),
        (((x - t) ^ q / (q.factorial : ℝ)) • iteratedDeriv q y t) +
      ∫ s in t..x, ((x - s) ^ n / (n.factorial : ℝ)) • iteratedDeriv (n + 1) y s := by
  rcases eq_or_ne t x with rfl | htx
  · simp [Finset.sum_range_succ']
  have hu : UniqueDiffOn ℝ (Set.uIcc t x) := uniqueDiffOn_uIcc htx
  have hrem := taylor_integral_remainder (x₀ := t) (x := x) (n := n) hy.contDiffOn
  have hpoly : taylorWithinEval y n (Set.uIcc t x) t x =
      ∑ q ∈ Finset.range (n + 1),
        (((x - t) ^ q / (q.factorial : ℝ)) • iteratedDeriv q y t) := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_le : (q : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)).trans (Nat.le_succ n)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hy.contDiffAt.of_le hq_le) Set.left_mem_uIcc,
      div_eq_inv_mul]
  rw [hpoly, intervalIntegral.integral_congr fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hy.contDiffAt hs]] at hrem
  exact eq_add_of_sub_eq' hrem

private lemma norm_taylor_rem_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (n : ℕ) (t x B : ℝ) (htx : t ≤ x)
    (hg_bound : ∀ s ∈ Set.Icc t x, ‖g s‖ ≤ B) :
    ‖∫ s in t..x, ((x - s) ^ n / (n.factorial : ℝ)) • g s‖ ≤
      B * (x - t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hint : IntervalIntegrable (fun s ↦ ((x - s) ^ n / (n.factorial : ℝ)) * B)
      MeasureTheory.volume t x := Continuous.intervalIntegrable (by fun_prop) t x
  have hdom : ∀ s ∈ Set.Ioc t x,
      ‖((x - s) ^ n / (n.factorial : ℝ)) • g s‖ ≤
        ((x - s) ^ n / (n.factorial : ℝ)) * B := by
    intro s hs; have hs0 : 0 ≤ x - s := sub_nonneg.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg_bound s (Set.Ioc_subset_Icc_self hs)) (by positivity)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le htx
    (Filter.Eventually.of_forall hdom) hint
  have hint_pow : ∫ s in t..x, (x - s) ^ n / (n.factorial : ℝ) =
      (x - t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) x,
      sub_self, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, div_div,
      Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  rw [intervalIntegral.integral_mul_const, hint_pow] at h1; exact h1.trans_eq (by ring)

/-- Banach-space $C^{p+1}$ Taylor integral-remainder defect bound: if $\mathcal{M}$ is consistent
of order at least $p$ ($p \ge 1$) and $y : \mathbb{R} \to E$ is $C^{p+1}$ with
$\|y^{(p+1)}(s)\| \le M_{p+1}$ on $[t, t + k h]$ ($h \ge 0$), then
$\|\mathcal{L}_{\mathcal{M}}[y, y'; t, h]\| \le M_{p+1} h^{p+1} \sum_{j=0}^k
(\frac{j^{p+1}}{(p+1)!}|\alpha_j| + \frac{j^p}{p!}|\beta_j|)$. -/
theorem norm_multistepDefect_le_of_isConsistentOfOrder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (M : LinearMultistep k) {p : ℕ} (hp : 1 ≤ p) (hcons : M.IsConsistentOfOrder p)
    {y : ℝ → E} (hy : ContDiff ℝ (p + 1 : ℕ) y) {t h M_bound : ℝ} (hh : 0 ≤ h)
    (hy_bound : ∀ s ∈ Set.Icc t (t + (k : ℝ) * h),
      ‖iteratedDeriv (p + 1) y s‖ ≤ M_bound) :
    ‖M.multistepDefect y (deriv y) t h‖ ≤ M_bound * h ^ (p + 1) *
      ∑ j : Fin (k + 1),
        ((((j : ℕ) : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ)) * |M.alpha j| +
          (((j : ℕ) : ℝ) ^ p / (p.factorial : ℝ)) * |M.beta j|) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hy_cd := contDiff_nat_iff_iteratedDeriv.mp hy
  have hy' : ContDiff ℝ (m + 1 : ℕ) (deriv y) := contDiff_nat_iff_iteratedDeriv.mpr
    ⟨fun r hr ↦ by rw [← iteratedDeriv_succ']; exact hy_cd.1 (r + 1) (by omega),
     fun r hr ↦ by rw [← iteratedDeriv_succ']; exact hy_cd.2 (r + 1) (by omega)⟩
  let R (d : ℕ) (j : Fin (k + 1)) : E := ∫ s in t..(t + (j : ℝ) * h),
    ((t + (j : ℝ) * h - s) ^ d / (d.factorial : ℝ)) • iteratedDeriv (m + 2) y s
  have hdefect_eq : M.multistepDefect y (deriv y) t h =
      ∑ j : Fin (k + 1), (M.alpha j • R (m + 1) j - (h * M.beta j) • R m j) := by
    simp only [multistepDefect]
    have hexp_y (j : Fin (k + 1)) : y (t + (j : ℝ) * h) = (∑ q ∈ Finset.range (m + 2),
        ((((j : ℝ) * h) ^ q / (q.factorial : ℝ)) • iteratedDeriv q y t)) + R (m + 1) j := by
      simpa [R, add_sub_cancel_left] using global_taylor_integral y (m + 1) t (t + (j : ℝ) * h) hy
    have hexp_y' (j : Fin (k + 1)) : deriv y (t + (j : ℝ) * h) = (∑ r ∈ Finset.range (m + 1),
        ((((j : ℝ) * h) ^ r / (r.factorial : ℝ)) • iteratedDeriv (r + 1) y t)) + R m j := by
      simpa only [← iteratedDeriv_succ', add_sub_cancel_left] using
        global_taylor_integral (deriv y) m t (t + (j : ℝ) * h) hy'
    rw [show ∑ j : Fin (k + 1), (M.alpha j • y (t + (j : ℝ) * h) -
          (h * M.beta j) • deriv y (t + (j : ℝ) * h)) =
        (∑ j, M.alpha j • ∑ q ∈ Finset.range (m + 2),
          (((j : ℝ) * h) ^ q / (q.factorial : ℝ)) • iteratedDeriv q y t) -
        (∑ j, (h * M.beta j) • ∑ r ∈ Finset.range (m + 1),
          (((j : ℝ) * h) ^ r / (r.factorial : ℝ)) • iteratedDeriv (r + 1) y t) +
        ∑ j, (M.alpha j • R (m + 1) j - (h * M.beta j) • R m j) by
      simp only [hexp_y, hexp_y', smul_add, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by abel]
    have hS1 : (∑ j : Fin (k + 1), M.alpha j • ∑ q ∈ Finset.range (m + 2),
          (((j : ℝ) * h) ^ q / (q.factorial : ℝ)) • iteratedDeriv q y t) =
        M.errorConstant 0 • y t + ∑ r ∈ Finset.range (m + 1),
          (∑ j, M.alpha j * (((j : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ)) * h ^ (r + 1))) •
            iteratedDeriv (r + 1) y t := by
      simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm, Finset.sum_range_succ', add_comm]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, iteratedDeriv_zero,
        ← Finset.sum_smul, errorConstant_zero]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ congrArg (· • _)
        (Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring)
    have hS2 : (∑ j : Fin (k + 1), (h * M.beta j) • ∑ r ∈ Finset.range (m + 1),
          (((j : ℝ) * h) ^ r / (r.factorial : ℝ)) • iteratedDeriv (r + 1) y t) =
        ∑ r ∈ Finset.range (m + 1),
          (∑ j, M.beta j * (((j : ℝ) ^ r / (r.factorial : ℝ)) * h ^ (r + 1))) •
            iteratedDeriv (r + 1) y t := by
      simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_smul]; exact congrArg (· • _)
          (Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring)
    rw [hS1, hS2, hcons 0 (Nat.zero_le _), zero_smul, zero_add, ← Finset.sum_sub_distrib,
        Finset.sum_eq_zero fun r hr ↦ by
          rw [← sub_smul, show (∑ j : Fin (k + 1), M.alpha j * (((j : ℝ) ^ (r + 1) /
                ((r + 1).factorial : ℝ)) * h ^ (r + 1))) - ∑ j, M.beta j *
                (((j : ℝ) ^ r / (r.factorial : ℝ)) * h ^ (r + 1)) =
              h ^ (r + 1) * M.errorConstant (r + 1) by
            rw [errorConstant_succ, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring,
            hcons (r + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hr)), mul_zero, zero_smul],
        zero_add]
  rw [hdefect_eq, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Fin.is_le j
  have htj : t ≤ t + (j : ℝ) * h := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)
  have hsub : Set.Icc t (t + (j : ℝ) * h) ⊆ Set.Icc t (t + (k : ℝ) * h) :=
    Set.Icc_subset_Icc_right (by linarith [mul_le_mul_of_nonneg_right hj_le hh])
  have hR_le (d : ℕ) :
      ‖R d j‖ ≤ M_bound * ((j : ℝ) * h) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    simpa [R, add_sub_cancel_left] using norm_taylor_rem_le (iteratedDeriv (m + 2) y) d
      t (t + (j : ℝ) * h) M_bound htj fun s hs ↦ hy_bound s (hsub hs)
  calc ‖M.alpha j • R (m + 1) j - (h * M.beta j) • R m j‖
      ≤ |M.alpha j| * ‖R (m + 1) j‖ + (h * |M.beta j|) * ‖R m j‖ :=
        (norm_sub_le _ _).trans_eq <| by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh]
    _ ≤ |M.alpha j| * (M_bound * ((j : ℝ) * h) ^ (m + 2) / ((m + 2).factorial : ℝ)) +
          (h * |M.beta j|) * (M_bound * ((j : ℝ) * h) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hR_le (m + 1)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hR_le m) (by positivity))
    _ = M_bound * h ^ (m + 2) *
          ((((j : ℕ) : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) * |M.alpha j| +
            (((j : ℕ) : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * |M.beta j|) := by
        rw [mul_pow, mul_pow, pow_succ h (m + 1)]; ring

end ConsistencyAndTaylor

end LinearMultistep
