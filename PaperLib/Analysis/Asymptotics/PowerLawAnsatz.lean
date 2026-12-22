module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Compact

/-!
# Singular Inverse-Power-Law Approximations: Exponential (Hulthén) and Hyperbolic Ansätze

This module develops the analytic theory of the exponential (Hulthén-type) and hyperbolic
singular-potential approximations to inverse powers $u_k(r) = r^{-k}$ for $1 \le k \le 6$
and general power-law potentials $V(r) = \sum_{k=1}^n a_k r^{-k}$ on $(0, \infty)$:

- **Exponential (Hulthén) ansatz basis** $v_1, \dots, v_6$ expressed as polynomials in
  $X(\lambda, r) = (e^{\lambda r} - 1)^{-1}$ scaled by $\lambda^k$.
- **Hyperbolic ansatz basis** $w_1, \dots, w_6$ expressed as polynomials in
  $Y(\lambda, r) = (\sinh(\lambda r))^{-1}$ scaled by $\lambda^k$.
- **Exact singularity cancellation and asymptotic order**: via the exact entire numerator
  decomposition $P_k(X(z)) - z^{-k} = F_k(z) / (z^k (e^z - 1)^k)$ and
  $Q_k(Y(z)) - z^{-k} = G_k(z) / (z^k (2\sinh z)^k)$, we prove for every $1 \le k \le 6$ that
  $P_k(X(z)) - z^{-k} = O(z)$ (odd $k$) and $P_k(X(z)) - z^{-k} = O(z^2)$ (even $k$) as
  $z \to 0$, and identically for $Q_k(Y(z)) - z^{-k}$.
- **Regularity at the origin and pointwise $\lambda \to 0$ convergence**: for every $1 \le k \le 6$
  and every $\lambda \ne 0$, $\lim_{r \to 0} (v_k(\lambda, r) - r^{-k}) = 0$ and
  $\lim_{r \to 0} (w_k(\lambda, r) - r^{-k}) = 0$; for every $r \ne 0$,
  $\lim_{\lambda \to 0} (v_k(\lambda, r) - r^{-k}) = 0$ and
  $\lim_{\lambda \to 0} (w_k(\lambda, r) - r^{-k}) = 0$.
- **Global uniform $L^\infty((0,\infty))$ perturbation bounds**: for every $1 \le k \le 6$, there
  exist constants $C_k, D_k \ge 0$ such that for all $\lambda > 0$ and $r > 0$,
  $|v_k(\lambda, r) - r^{-k}| \le C_k \lambda^k$ and
  $|w_k(\lambda, r) - r^{-k}| \le D_k \lambda^k$. Consequently, for any power-law potential
  $V(r) = \sum_{k=1}^n a_k r^{-k}$ with $n \le 6$, the perturbation
  $U_\lambda = V - \mathcal{V}_0(\lambda, \cdot)$ is globally bounded on $(0, \infty)$ with
  $\sup_{r > 0} |U_\lambda(r)| \to 0$ as $\lambda \to 0^+$.

## Main declarations

* `Real.hulthenVar`, `Real.hypAnsatzVar`, `Real.expAnsatzPoly`, `Real.hypAnsatzPoly`,
  `Real.expAnsatzBasis`, `Real.hypAnsatzBasis`: basis polynomials and scaled basis functions
  $v_k, w_k$ ($1 \le k \le 6$).
* `Real.powerLawPotential`, `Real.expAnsatzPotential`, `Real.hypAnsatzPotential`:
  general power-law potential $V(r) = \sum_{k=1}^n a_k r^{-k}$ and its exponential and hyperbolic
  ansatz approximations.
* `Real.isBigO_expAnsatzPoly_sub_inv_pow`, `Real.isBigO_hypAnsatzPoly_sub_inv_pow`:
  asymptotic $O(z)$ (odd $k$) and $O(z^2)$ (even $k$) error estimates at $z = 0$ for all
  $1 \le k \le 6$.
* `Real.tendsto_expAnsatzBasis_sub_inv_pow_origin`,
  `Real.tendsto_expAnsatzBasis_sub_inv_pow_lam`,
  `Real.tendsto_hypAnsatzBasis_sub_inv_pow_origin`,
  `Real.tendsto_hypAnsatzBasis_sub_inv_pow_lam`:
  origin regularity ($r \to 0$) and small-parameter convergence ($\lambda \to 0$).
* `Real.exists_uniform_bound_expAnsatzBasis`, `Real.exists_uniform_bound_hypAnsatzBasis`,
  `Real.exists_uniform_bound_expAnsatzPotential`,
  `Real.exists_uniform_bound_hypAnsatzPotential`:
  global $L^\infty((0, \infty))$ uniform bounds of order $O(\lambda^k)$ termwise and uniform
  convergence to $0$ as $\lambda \to 0^+$ for general power-law potentials ($n \le 6$).

## References

* A. J. Sous, Ibsal Assi, Nasser Saad, *An Accurate Zeroth-Order Perturbation Theory for Solving
  Power-Law Potentials within the Framework of the Asymptotic Iteration Method*,
  arXiv:2610.24805 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Set Filter Asymptotics Finset
open scoped Topology Nat

namespace Real

/-! ### 1. Exponential (Hulthén) and Hyperbolic Ansatz Basis Functions -/

section BasisDefs

/-- The dimensionless exponential (Hulthén) variable `X(z) = (exp z - 1)⁻¹`. -/
def hulthenVar (z : ℝ) : ℝ := (Real.exp z - 1)⁻¹

/-- Definitional unfolding of `Real.hulthenVar`. -/
theorem hulthenVar_def (z : ℝ) : hulthenVar z = (Real.exp z - 1)⁻¹ := rfl

@[simp, grind =]
theorem hulthenVar_apply (z : ℝ) : hulthenVar z = (Real.exp z - 1)⁻¹ := rfl

/-- The dimensionless hyperbolic variable `Y(z) = (sinh z)⁻¹`. -/
def hypAnsatzVar (z : ℝ) : ℝ := (Real.sinh z)⁻¹

/-- Definitional unfolding of `Real.hypAnsatzVar`. -/
theorem hypAnsatzVar_def (z : ℝ) : hypAnsatzVar z = (Real.sinh z)⁻¹ := rfl

@[simp, grind =]
theorem hypAnsatzVar_apply (z : ℝ) : hypAnsatzVar z = (Real.sinh z)⁻¹ := rfl

/-- Dimensionless exponential (Hulthén) basis polynomials $P_k(X)$ ($1 \le k \le 6$) matching
the principal part and constant term of $z^{-k}$ at $z = 0$ (and `0` for other `k`). -/
def expAnsatzPoly : ℕ → ℝ → ℝ
  | 1, X => X + 1 / 2
  | 2, X => X ^ 2 + X + 1 / 12
  | 3, X => X ^ 3 + 3 / 2 * X ^ 2 + 1 / 2 * X
  | 4, X => X ^ 4 + 2 * X ^ 3 + 7 / 6 * X ^ 2 + 1 / 6 * X - 1 / 720
  | 5, X => X ^ 5 + 5 / 2 * X ^ 4 + 25 / 12 * X ^ 3 + 15 / 24 * X ^ 2 + 1 / 24 * X
  | 6, X => X ^ 6 + 3 * X ^ 5 + 13 / 4 * X ^ 4 + 3 / 2 * X ^ 3 +
      31 / 120 * X ^ 2 + 1 / 120 * X + 1 / 30240
  | _, _ => 0

/-- Dimensionless hyperbolic basis polynomials $Q_k(Y)$ ($1 \le k \le 6$) matching the
principal part and constant term of $z^{-k}$ at $z = 0$ (and `0` for other `k`). -/
def hypAnsatzPoly : ℕ → ℝ → ℝ
  | 1, Y => Y
  | 2, Y => Y ^ 2 + 1 / 3
  | 3, Y => Y ^ 3 + 1 / 2 * Y
  | 4, Y => Y ^ 4 + 2 / 3 * Y ^ 2 - 1 / 45
  | 5, Y => Y ^ 5 + 5 / 6 * Y ^ 3 + (5 / 12 - 3 / 8) * Y
  | 6, Y => Y ^ 6 + Y ^ 4 + 2 / 15 * Y ^ 2 + 2 / 945
  | _, _ => 0

/-- Scaled exponential (Hulthén) ansatz basis function
`v_k(lam, r) = lam^k * expAnsatzPoly k (hulthenVar (lam * r))`. -/
def expAnsatzBasis (k : ℕ) (lam r : ℝ) : ℝ :=
  lam ^ k * expAnsatzPoly k (hulthenVar (lam * r))

/-- Scaled hyperbolic ansatz basis function
`w_k(lam, r) = lam^k * hypAnsatzPoly k (hypAnsatzVar (lam * r))`. -/
def hypAnsatzBasis (k : ℕ) (lam r : ℝ) : ℝ :=
  lam ^ k * hypAnsatzPoly k (hypAnsatzVar (lam * r))

/-- Definitional unfolding of `Real.expAnsatzBasis`. -/
theorem expAnsatzBasis_def (k : ℕ) (lam r : ℝ) :
    expAnsatzBasis k lam r = lam ^ k * expAnsatzPoly k (hulthenVar (lam * r)) := rfl

/-- Definitional unfolding of `Real.hypAnsatzBasis`. -/
theorem hypAnsatzBasis_def (k : ℕ) (lam r : ℝ) :
    hypAnsatzBasis k lam r = lam ^ k * hypAnsatzPoly k (hypAnsatzVar (lam * r)) := rfl

@[simp, grind =]
theorem expAnsatzPoly_one (X : ℝ) : expAnsatzPoly 1 X = X + 1 / 2 := rfl

@[simp, grind =]
theorem expAnsatzPoly_two (X : ℝ) : expAnsatzPoly 2 X = X ^ 2 + X + 1 / 12 := rfl

@[simp, grind =]
theorem expAnsatzPoly_three (X : ℝ) : expAnsatzPoly 3 X = X ^ 3 + 3 / 2 * X ^ 2 + 1 / 2 * X := rfl

@[simp, grind =]
theorem expAnsatzPoly_four (X : ℝ) :
    expAnsatzPoly 4 X = X ^ 4 + 2 * X ^ 3 + 7 / 6 * X ^ 2 + 1 / 6 * X - 1 / 720 := rfl

@[simp, grind =]
theorem expAnsatzPoly_five (X : ℝ) :
    expAnsatzPoly 5 X =
      X ^ 5 + 5 / 2 * X ^ 4 + 25 / 12 * X ^ 3 + 15 / 24 * X ^ 2 + 1 / 24 * X := rfl

@[simp, grind =]
theorem expAnsatzPoly_six (X : ℝ) :
    expAnsatzPoly 6 X = X ^ 6 + 3 * X ^ 5 + 13 / 4 * X ^ 4 + 3 / 2 * X ^ 3 +
      31 / 120 * X ^ 2 + 1 / 120 * X + 1 / 30240 := rfl

@[simp, grind =]
theorem hypAnsatzPoly_one (Y : ℝ) : hypAnsatzPoly 1 Y = Y := rfl

@[simp, grind =]
theorem hypAnsatzPoly_two (Y : ℝ) : hypAnsatzPoly 2 Y = Y ^ 2 + 1 / 3 := rfl

@[simp, grind =]
theorem hypAnsatzPoly_three (Y : ℝ) : hypAnsatzPoly 3 Y = Y ^ 3 + 1 / 2 * Y := rfl

@[simp, grind =]
theorem hypAnsatzPoly_four (Y : ℝ) : hypAnsatzPoly 4 Y = Y ^ 4 + 2 / 3 * Y ^ 2 - 1 / 45 := rfl

@[simp, grind =]
theorem hypAnsatzPoly_five (Y : ℝ) :
    hypAnsatzPoly 5 Y = Y ^ 5 + 5 / 6 * Y ^ 3 + (5 / 12 - 3 / 8) * Y := rfl

@[simp, grind =]
theorem hypAnsatzPoly_six (Y : ℝ) :
    hypAnsatzPoly 6 Y = Y ^ 6 + Y ^ 4 + 2 / 15 * Y ^ 2 + 2 / 945 := rfl

/-- General inverse-power-law potential `V(r) = ∑ k ∈ Icc 1 n, a k / r ^ k`. -/
def powerLawPotential (n : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, a k * (r ^ k)⁻¹

/-- General exponential (Hulthén) ansatz potential
`V₀^EA(lam, r) = ∑ k ∈ Icc 1 n, a k * v_k(lam, r)`. -/
def expAnsatzPotential (n : ℕ) (a : ℕ → ℝ) (lam r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, a k * expAnsatzBasis k lam r

/-- General hyperbolic ansatz potential `V₀^HA(lam, r) = ∑ k ∈ Icc 1 n, a k * w_k(lam, r)`. -/
def hypAnsatzPotential (n : ℕ) (a : ℕ → ℝ) (lam r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, a k * hypAnsatzBasis k lam r

/-- Definitional unfolding of `Real.powerLawPotential`. -/
theorem powerLawPotential_def (n : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    powerLawPotential n a r = ∑ k ∈ Finset.Icc 1 n, a k * (r ^ k)⁻¹ := rfl

/-- Definitional unfolding of `Real.expAnsatzPotential`. -/
theorem expAnsatzPotential_def (n : ℕ) (a : ℕ → ℝ) (lam r : ℝ) :
    expAnsatzPotential n a lam r = ∑ k ∈ Finset.Icc 1 n, a k * expAnsatzBasis k lam r := rfl

/-- Definitional unfolding of `Real.hypAnsatzPotential`. -/
theorem hypAnsatzPotential_def (n : ℕ) (a : ℕ → ℝ) (lam r : ℝ) :
    hypAnsatzPotential n a lam r = ∑ k ∈ Finset.Icc 1 n, a k * hypAnsatzBasis k lam r := rfl

end BasisDefs

/-! ### 2. Scaling Identities and General Exponential-Sum Taylor Cancellation Engine -/

section TaylorEngine

/-- Scaling identity for the exponential ansatz:
`v_k(lam, r) - r^{-k} = lam^k * (P_k(X(lam * r)) - (lam * r)^{-k})` for `lam ≠ 0`. -/
theorem expAnsatzBasis_sub_inv_pow_eq (k : ℕ) {lam r : ℝ} (hlam : lam ≠ 0) :
    expAnsatzBasis k lam r - (r ^ k)⁻¹ =
      lam ^ k * (expAnsatzPoly k (hulthenVar (lam * r)) - ((lam * r) ^ k)⁻¹) := by
  rw [expAnsatzBasis_def, mul_sub, mul_pow, mul_inv]
  have h1 : lam ^ k * ((lam ^ k)⁻¹ * (r ^ k)⁻¹) = (r ^ k)⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hlam), one_mul]
  rw [h1]

/-- Scaling identity for the hyperbolic ansatz for `lam ≠ 0`. -/
theorem hypAnsatzBasis_sub_inv_pow_eq (k : ℕ) {lam r : ℝ} (hlam : lam ≠ 0) :
    hypAnsatzBasis k lam r - (r ^ k)⁻¹ =
      lam ^ k * (hypAnsatzPoly k (hypAnsatzVar (lam * r)) - ((lam * r) ^ k)⁻¹) := by
  rw [hypAnsatzBasis_def, mul_sub, mul_pow, mul_inv]
  have h1 : lam ^ k * ((lam ^ k)⁻¹ * (r ^ k)⁻¹) = (r ^ k)⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hlam), one_mul]
  rw [h1]

private def expTaylorSum (M : ℕ) (c z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, (c * z) ^ j / (j ! : ℝ)

private lemma isBigO_exp_mul_sub_taylor (M : ℕ) (c : ℝ) :
    (fun z : ℝ ↦ Real.exp (c * z) - expTaylorSum M c z) =O[𝓝 0] (fun z : ℝ ↦ z ^ M) := by
  have h0 := Real.exp_sub_sum_range_isBigO_pow M
  have hcomp : (fun z : ℝ ↦ Real.exp (c * z) - expTaylorSum M c z) =O[𝓝 0]
      (fun z : ℝ ↦ (c * z) ^ M) := by
    have ht : Tendsto (fun z : ℝ ↦ c * z) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun z : ℝ ↦ c * z) := continuous_const.mul continuous_id
      simpa using hc.continuousAt (x := (0 : ℝ)).tendsto
    simpa [expTaylorSum, Function.comp_def] using h0.comp_tendsto ht
  have hpow : (fun z : ℝ ↦ (c * z) ^ M) =O[𝓝 0] (fun z : ℝ ↦ z ^ M) := by
    refine IsBigO.of_bound (|c| ^ M) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
  exact hcomp.trans hpow

private lemma isBigO_pow_mul_exp_mul_sub_taylor (k M : ℕ) (c : ℝ) :
    (fun z : ℝ ↦ z ^ k * Real.exp (c * z) - z ^ k * expTaylorSum M c z) =O[𝓝 0]
      (fun z : ℝ ↦ z ^ (k + M)) := by
  have h1 := isBigO_exp_mul_sub_taylor M c
  have h2 := (isBigO_refl (fun z : ℝ ↦ z ^ k) (𝓝 0)).mul h1
  refine h2.congr' (Filter.Eventually.of_forall fun z ↦ by dsimp only; ring)
    (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [pow_add])

private lemma isBigO_exp_combo_of_taylor_eq_zero {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a c : ι → ℝ) (b d : κ → ℝ) (k N : ℕ) (hkN : k ≤ N)
    (hvanish : ∀ z : ℝ,
      (∑ i ∈ s, a i * (z ^ k * expTaylorSum (N - k) (c i) z)) +
      (∑ j ∈ t, b j * expTaylorSum N (d j) z) = 0) :
    (fun z : ℝ ↦ (∑ i ∈ s, a i * (z ^ k * Real.exp (c i * z))) +
      (∑ j ∈ t, b j * Real.exp (d j * z))) =O[𝓝 0] (fun z : ℝ ↦ z ^ N) := by
  have hsum1 : (fun z : ℝ ↦ ∑ i ∈ s, a i * (z ^ k * Real.exp (c i * z) -
      z ^ k * expTaylorSum (N - k) (c i) z)) =O[𝓝 0] (fun z : ℝ ↦ z ^ N) := by
    have hs : (∑ i ∈ s, fun z : ℝ ↦ a i * (z ^ k * Real.exp (c i * z) -
        z ^ k * expTaylorSum (N - k) (c i) z)) =O[𝓝 0] (fun z : ℝ ↦ z ^ N) := by
      refine IsBigO.sum fun i _ ↦ ?_
      have hi := (isBigO_pow_mul_exp_mul_sub_taylor k (N - k) (c i)).const_mul_left (a i)
      rwa [Nat.add_sub_of_le hkN] at hi
    exact hs.congr' (Filter.Eventually.of_forall fun z ↦ by simp [Finset.sum_apply])
      Filter.EventuallyEq.rfl
  have hsum2 : (fun z : ℝ ↦ ∑ j ∈ t, b j * (Real.exp (d j * z) -
      expTaylorSum N (d j) z)) =O[𝓝 0] (fun z : ℝ ↦ z ^ N) := by
    have ht : (∑ j ∈ t, fun z : ℝ ↦ b j * (Real.exp (d j * z) -
        expTaylorSum N (d j) z)) =O[𝓝 0] (fun z : ℝ ↦ z ^ N) :=
      IsBigO.sum fun j _ ↦ (isBigO_exp_mul_sub_taylor N (d j)).const_mul_left (b j)
    exact ht.congr' (Filter.Eventually.of_forall fun z ↦ by simp [Finset.sum_apply])
      Filter.EventuallyEq.rfl
  refine (hsum1.add hsum2).congr' (Filter.Eventually.of_forall fun z ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  have hsplit1 : ∑ i ∈ s, a i * (z ^ k * Real.exp (c i * z) -
      z ^ k * expTaylorSum (N - k) (c i) z) =
      (∑ i ∈ s, a i * (z ^ k * Real.exp (c i * z))) -
      (∑ i ∈ s, a i * (z ^ k * expTaylorSum (N - k) (c i) z)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hsplit2 : ∑ j ∈ t, b j * (Real.exp (d j * z) - expTaylorSum N (d j) z) =
      (∑ j ∈ t, b j * Real.exp (d j * z)) - (∑ j ∈ t, b j * expTaylorSum N (d j) z) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith [hvanish z]

private lemma list_sum_eq_fin_sum {α : Type*} [AddCommMonoid α] (l : List α) :
    l.sum = ∑ i : Fin l.length, l.get i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    congr 1

/-- List-based rational Taylor-cancellation lemma avoiding `Matrix.vecCons` simp issues. -/
private lemma isBigO_exp_list_of_rat_coeff (l₁ l₂ : List (ℚ × ℚ)) (k N : ℕ) (hkN : k ≤ N)
    (hcoeff : ∀ m : Fin N,
      (if k ≤ m.val then (l₁.map fun p ↦ p.1 * p.2 ^ (m.val - k) / ((m.val - k)! : ℚ)).sum else 0) +
      (l₂.map fun p ↦ p.1 * p.2 ^ m.val / (m.val ! : ℚ)).sum = 0) :
    (fun z : ℝ ↦
      (l₁.map fun p ↦ (p.1 : ℝ) * (z ^ k * Real.exp ((p.2 : ℝ) * z))).sum +
      (l₂.map fun p ↦ (p.1 : ℝ) * Real.exp ((p.2 : ℝ) * z)).sum) =O[𝓝 0] (fun z : ℝ ↦ z ^ N) := by
  let a : Fin l₁.length → ℚ := fun i ↦ (l₁.get i).1
  let c : Fin l₁.length → ℚ := fun i ↦ (l₁.get i).2
  let b : Fin l₂.length → ℚ := fun j ↦ (l₂.get j).1
  let d : Fin l₂.length → ℚ := fun j ↦ (l₂.get j).2
  have hbase : (fun z : ℝ ↦
      (∑ i : Fin l₁.length, (a i : ℝ) * (z ^ k * Real.exp ((c i : ℝ) * z))) +
      (∑ j : Fin l₂.length, (b j : ℝ) * Real.exp ((d j : ℝ) * z))) =O[𝓝 0] (fun z : ℝ ↦ z ^ N) := by
    refine isBigO_exp_combo_of_taylor_eq_zero Finset.univ Finset.univ
      (fun i ↦ (a i : ℝ)) (fun i ↦ (c i : ℝ))
      (fun j ↦ (b j : ℝ)) (fun j ↦ (d j : ℝ)) k N hkN fun z ↦ ?_
    have h1 : ∑ i : Fin l₁.length, (a i : ℝ) * (z ^ k * expTaylorSum (N - k) (c i : ℝ) z) =
        ∑ m ∈ Finset.range N,
          (if k ≤ m then ∑ i : Fin l₁.length, (a i : ℝ) * (c i : ℝ) ^ (m - k) / ((m - k)! : ℝ)
            else 0) * z ^ m := by
      simp only [expTaylorSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hshift : ∑ r ∈ Finset.range (N - k),
          ∑ i : Fin l₁.length, (a i : ℝ) * (z ^ k * (((c i : ℝ) * z) ^ r / (r ! : ℝ))) =
          ∑ r ∈ Finset.range (N - k),
            (∑ i : Fin l₁.length, (a i : ℝ) * (c i : ℝ) ^ r / (r ! : ℝ)) * z ^ (k + r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_pow, pow_add]; ring
      rw [hshift]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun m ↦ k ≤ m)]
      have hzero : ∑ m ∈ (Finset.range N).filter (fun m ↦ ¬ k ≤ m),
          (if k ≤ m then ∑ i : Fin l₁.length, (a i : ℝ) * (c i : ℝ) ^ (m - k) / ((m - k)! : ℝ)
            else 0) * z ^ m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        simp [(Finset.mem_filter.mp hm).2]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun m _ ↦ m - k) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ h
        rw [Finset.mem_filter] at hm₁ hm₂; omega
      · intro r hr
        have hr' : r < N - k := Finset.mem_range.mp hr
        refine ⟨k + r, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, Nat.le_add_right k r⟩
      · intro m hm
        rw [Finset.mem_filter] at hm
        simp [hm.2, Nat.add_sub_of_le hm.2]
    have h2 : ∑ j : Fin l₂.length, (b j : ℝ) * expTaylorSum N (d j : ℝ) z =
        ∑ m ∈ Finset.range N, (∑ j : Fin l₂.length, (b j : ℝ) * (d j : ℝ) ^ m / (m ! : ℝ)) *
          z ^ m := by
      simp only [expTaylorSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]; ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmN : m < N := Finset.mem_range.mp hm
    have hq0 := hcoeff ⟨m, hmN⟩
    have hl1 : (l₁.map fun p ↦ p.1 * p.2 ^ (m - k) / ((m - k)! : ℚ)).sum =
        ∑ i : Fin l₁.length, a i * c i ^ (m - k) / ((m - k)! : ℚ) := by
      rw [list_sum_eq_fin_sum]
      refine Finset.sum_equiv (finCongr (List.length_map _)) (by simp) fun i _ ↦ ?_
      simp [a, c]
    have hl2 : (l₂.map fun p ↦ p.1 * p.2 ^ m / (m ! : ℚ)).sum =
        ∑ j : Fin l₂.length, b j * d j ^ m / (m ! : ℚ) := by
      rw [list_sum_eq_fin_sum]
      refine Finset.sum_equiv (finCongr (List.length_map _)) (by simp) fun j _ ↦ ?_
      simp [b, d]
    rw [hl1, hl2] at hq0
    have hcast :
        (if k ≤ m then ∑ i : Fin l₁.length, (a i : ℝ) * (c i : ℝ) ^ (m - k) / ((m - k)! : ℝ)
          else 0) +
        (∑ j : Fin l₂.length, (b j : ℝ) * (d j : ℝ) ^ m / (m ! : ℝ)) = 0 := by
      have hq := congrArg (Rat.cast (K := ℝ)) hq0
      simpa [apply_ite (Rat.cast (K := ℝ))] using hq
    rw [← add_mul, hcast, zero_mul]
  refine hbase.congr' (Filter.Eventually.of_forall fun z ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  have h1 : (l₁.map fun p ↦ (p.1 : ℝ) * (z ^ k * Real.exp ((p.2 : ℝ) * z))).sum =
      ∑ i : Fin l₁.length, (a i : ℝ) * (z ^ k * Real.exp ((c i : ℝ) * z)) := by
    rw [list_sum_eq_fin_sum]
    refine Finset.sum_equiv (finCongr (List.length_map _)) (by simp) fun i _ ↦ ?_
    simp [a, c]
  have h2 : (l₂.map fun p ↦ (p.1 : ℝ) * Real.exp ((p.2 : ℝ) * z)).sum =
      ∑ j : Fin l₂.length, (b j : ℝ) * Real.exp ((d j : ℝ) * z) := by
    rw [list_sum_eq_fin_sum]
    refine Finset.sum_equiv (finCongr (List.length_map _)) (by simp) fun j _ ↦ ?_
    simp [b, d]
  rw [h1, h2]

private lemma abs_exp_sub_one_ge_half_abs {z : ℝ} (hz : |z| ≤ 1) :
    |z| / 2 ≤ |Real.exp z - 1| := by
  by_cases h0 : 0 ≤ z
  · have hge : z ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
    rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hge)]
    linarith
  · push Not at h0
    have hneg : -1 ≤ z := (abs_le.mp hz).1
    have hpos : 0 < 1 - z := by linarith
    have hexp_inv : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    have hexp_le : Real.exp z ≤ (1 - z)⁻¹ := by
      have h1 : (Real.exp (-z))⁻¹ ≤ (1 - z)⁻¹ := inv_anti₀ hpos hexp_inv
      rwa [Real.exp_neg, inv_inv] at h1
    have hfrac : (1 - z)⁻¹ - 1 ≤ z / 2 := by
      have h2 : (1 - z)⁻¹ - 1 - z / 2 = z * (1 + z) / (2 * (1 - z)) := by
        field_simp [hpos.ne']; ring
      have hnum : z * (1 + z) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le (by linarith)
      have hden : 0 < 2 * (1 - z) := by linarith
      linarith [div_nonpos_of_nonpos_of_nonneg hnum hden.le]
    have hle : Real.exp z - 1 ≤ z / 2 := by linarith
    rw [abs_of_neg h0, abs_of_nonpos (by linarith)]
    linarith

private lemma self_le_sinh_of_nonneg {z : ℝ} (hz : 0 ≤ z) : z ≤ Real.sinh z := by
  have hmono : MonotoneOn (fun t ↦ Real.sinh t - t) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (Real.differentiable_sinh.sub differentiable_id).differentiableOn
      fun t _ ↦ by
        have hd : HasDerivAt (fun x ↦ Real.sinh x - x) (Real.cosh t - 1) t :=
          (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
        rw [hd.deriv]
        linarith [Real.one_le_cosh t]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hz hz
  simpa using h0

private lemma abs_le_abs_sinh (z : ℝ) : |z| ≤ |Real.sinh z| := by
  by_cases h0 : 0 ≤ z
  · have h1 := self_le_sinh_of_nonneg h0
    rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
    exact h1
  · push Not at h0
    have h1 := self_le_sinh_of_nonneg (neg_nonneg.mpr h0.le)
    rw [Real.sinh_neg] at h1
    rw [abs_of_neg h0, abs_of_nonpos (by linarith)]
    linarith

private lemma isBigO_div_pow_exp_sub_one {F : ℝ → ℝ} {k r : ℕ}
    (hF : F =O[𝓝 0] (fun z : ℝ ↦ z ^ (2 * k + r))) :
    (fun z : ℝ ↦ F z / (z ^ k * (Real.exp z - 1) ^ k)) =O[𝓝 0] (fun z : ℝ ↦ z ^ r) := by
  obtain ⟨C, hC⟩ := hF.bound
  refine IsBigO.of_bound (max C 0 * 2 ^ k) ?_
  have hnhds : {z : ℝ | |z| ≤ 1} ∈ 𝓝 (0 : ℝ) := by
    have : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    exact Filter.mem_of_superset this fun z hz ↦ abs_le.mpr ⟨hz.1.le, hz.2.le⟩
  filter_upwards [hC, hnhds] with z hFz hz1
  by_cases hz0 : z = 0
  · subst hz0
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, div_one, mul_zero, zero_add] at hFz ⊢
      exact hFz.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
    | succ k' =>
      simp only [zero_pow (Nat.succ_ne_zero k'), zero_mul, div_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (le_max_right C 0) (by positivity)) (norm_nonneg _)
  · have he_ge : |z| / 2 ≤ |Real.exp z - 1| := abs_exp_sub_one_ge_half_abs hz1
    have hpos_z : 0 < |z| := abs_pos.mpr hz0
    have hpos_e : 0 < |Real.exp z - 1| := lt_of_lt_of_le (by positivity) he_ge
    have hden_ge : |z| ^ (2 * k) / 2 ^ k ≤ |z ^ k * (Real.exp z - 1) ^ k| := by
      rw [abs_mul, abs_pow, abs_pow]
      have hpow : (|z| / 2) ^ k ≤ |Real.exp z - 1| ^ k :=
        pow_le_pow_left₀ (by positivity) he_ge k
      rw [div_pow] at hpow
      calc |z| ^ (2 * k) / 2 ^ k
          = |z| ^ k * (|z| ^ k / 2 ^ k) := by rw [two_mul, pow_add, mul_div_assoc]
        _ ≤ |z| ^ k * |Real.exp z - 1| ^ k := mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, pow_add] at hFz
    have hden_pos : 0 < |z ^ k * (Real.exp z - 1) ^ k| := by
      rw [abs_mul, abs_pow, abs_pow]; positivity
    rw [div_le_iff₀ hden_pos]
    calc |F z|
        ≤ C * (|z| ^ (2 * k) * |z| ^ r) := hFz
      _ ≤ max C 0 * (|z| ^ (2 * k) * |z| ^ r) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
      _ = max C 0 * 2 ^ k * |z| ^ r * (|z| ^ (2 * k) / 2 ^ k) := by field_simp
      _ ≤ max C 0 * 2 ^ k * |z| ^ r * |z ^ k * (Real.exp z - 1) ^ k| :=
          mul_le_mul_of_nonneg_left hden_ge
            (mul_nonneg (mul_nonneg (le_max_right C 0) (by positivity)) (by positivity))

private lemma isBigO_div_pow_two_sinh {F : ℝ → ℝ} {k r : ℕ}
    (hF : F =O[𝓝 0] (fun z : ℝ ↦ z ^ (2 * k + r))) :
    (fun z : ℝ ↦ F z / (z ^ k * (2 * Real.sinh z) ^ k)) =O[𝓝 0] (fun z : ℝ ↦ z ^ r) := by
  obtain ⟨C, hC⟩ := hF.bound
  refine IsBigO.of_bound (max C 0) ?_
  filter_upwards [hC] with z hFz
  by_cases hz0 : z = 0
  · subst hz0
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, div_one, mul_zero, zero_add] at hFz ⊢
      exact hFz.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
    | succ k' =>
      simp only [zero_pow (Nat.succ_ne_zero k'), zero_mul, div_zero, norm_zero]
      exact mul_nonneg (le_max_right C 0) (norm_nonneg _)
  · have hs_ge : |z| ≤ |Real.sinh z| := abs_le_abs_sinh z
    have hpos_z : 0 < |z| := abs_pos.mpr hz0
    have hden_ge : |z| ^ (2 * k) ≤ |z ^ k * (2 * Real.sinh z) ^ k| := by
      rw [abs_mul, abs_pow, abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |z| ≤ 2 * |Real.sinh z| := by linarith
      have hpow : |z| ^ k ≤ (2 * |Real.sinh z|) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      rw [two_mul, pow_add]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, pow_add] at hFz
    have hden_pos : 0 < |z ^ k * (2 * Real.sinh z) ^ k| := lt_of_lt_of_le (by positivity) hden_ge
    rw [div_le_iff₀ hden_pos]
    calc |F z|
        ≤ C * (|z| ^ (2 * k) * |z| ^ r) := hFz
      _ ≤ max C 0 * (|z| ^ (2 * k) * |z| ^ r) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
      _ = max C 0 * |z| ^ r * |z| ^ (2 * k) := by ring
      _ ≤ max C 0 * |z| ^ r * |z ^ k * (2 * Real.sinh z) ^ k| :=
          mul_le_mul_of_nonneg_left hden_ge (mul_nonneg (le_max_right C 0) (by positivity))

end TaylorEngine

/-! ### 3. Exact Singularity Cancellation for `k = 1, …, 6` (EA and HA) -/

section AsymptoticsOneToSix

private lemma exp_sub_one_ne_zero {z : ℝ} (hz : z ≠ 0) : Real.exp z - 1 ≠ 0 := by
  intro h
  have : Real.exp z = Real.exp 0 := by simpa [Real.exp_zero] using sub_eq_zero.mp h
  exact hz (Real.exp_injective this)

private lemma exp_mul_nat (n : ℕ) (z : ℝ) : Real.exp ((n : ℝ) * z) = Real.exp z ^ n := by
  rw [← exp_natCast_mul]

private lemma exp_neg_mul_nat (n : ℕ) (z : ℝ) : Real.exp (-(n : ℝ) * z) = (Real.exp z ^ n)⁻¹ := by
  rw [neg_mul, Real.exp_neg, exp_natCast_mul]

private lemma isBigO_div_pow_exp_sub_one_within {F : ℝ → ℝ} {k r : ℕ}
    (hF : F =O[𝓝 0] (fun z : ℝ ↦ z ^ (2 * k + r))) :
    (fun z : ℝ ↦ F z / (z ^ k * (Real.exp z - 1) ^ k)) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ r) :=
  (isBigO_div_pow_exp_sub_one hF).mono nhdsWithin_le_nhds

private lemma isBigO_div_pow_two_sinh_within {F : ℝ → ℝ} {k r : ℕ}
    (hF : F =O[𝓝 0] (fun z : ℝ ↦ z ^ (2 * k + r))) :
    (fun z : ℝ ↦ F z / (z ^ k * (2 * Real.sinh z) ^ k)) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ r) :=
  (isBigO_div_pow_two_sinh hF).mono nhdsWithin_le_nhds

private lemma isBigO_of_exp_list_div {f : ℝ → ℝ} (l₁ l₂ : List (ℚ × ℚ)) (k r : ℕ)
    (hcoeff : ∀ m : Fin (2 * k + r),
      (if k ≤ m.val then (l₁.map fun p ↦ p.1 * p.2 ^ (m.val - k) / ((m.val - k)! : ℚ)).sum else 0) +
      (l₂.map fun p ↦ p.1 * p.2 ^ m.val / (m.val ! : ℚ)).sum = 0)
    (heq : ∀ z : ℝ, z ≠ 0 → Real.exp z - 1 ≠ 0 →
      ((l₁.map fun p ↦ (p.1 : ℝ) * (z ^ k * Real.exp ((p.2 : ℝ) * z))).sum +
       (l₂.map fun p ↦ (p.1 : ℝ) * Real.exp ((p.2 : ℝ) * z)).sum) /
        (z ^ k * (Real.exp z - 1) ^ k) = f z) :
    f =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ r) := by
  have hnum := isBigO_exp_list_of_rat_coeff l₁ l₂ k (2 * k + r) (by omega) hcoeff
  refine (isBigO_div_pow_exp_sub_one_within (k := k) (r := r) hnum).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ ?_) Filter.EventuallyEq.rfl
  have hz' : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
  exact heq z hz' (exp_sub_one_ne_zero hz')

private lemma exp_sq_sub_one_ne_zero {z : ℝ} (hz : z ≠ 0) : Real.exp z ^ 2 - 1 ≠ 0 := by
  intro h
  have h1 : Real.exp (2 * z) = Real.exp 0 := by
    rw [show (2 : ℝ) * z = z + z by ring, Real.exp_add, ← sq, Real.exp_zero]
    exact sub_eq_zero.mp h
  have h2 := Real.exp_injective h1
  exact hz (by linarith)

private lemma isBigO_of_sinh_list_div {f : ℝ → ℝ} (l₁ l₂ : List (ℚ × ℚ)) (k r : ℕ)
    (hcoeff : ∀ m : Fin (2 * k + r),
      (if k ≤ m.val then (l₁.map fun p ↦ p.1 * p.2 ^ (m.val - k) / ((m.val - k)! : ℚ)).sum else 0) +
      (l₂.map fun p ↦ p.1 * p.2 ^ m.val / (m.val ! : ℚ)).sum = 0)
    (heq : ∀ z : ℝ, z ≠ 0 → Real.exp z ≠ 0 → Real.exp z ^ 2 - 1 ≠ 0 →
      ((l₁.map fun p ↦ (p.1 : ℝ) * (z ^ k * Real.exp ((p.2 : ℝ) * z))).sum +
       (l₂.map fun p ↦ (p.1 : ℝ) * Real.exp ((p.2 : ℝ) * z)).sum) /
        (z ^ k * (2 * Real.sinh z) ^ k) = f z) :
    f =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ r) := by
  have hnum := isBigO_exp_list_of_rat_coeff l₁ l₂ k (2 * k + r) (by omega) hcoeff
  refine (isBigO_div_pow_two_sinh_within (k := k) (r := r) hnum).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ ?_) Filter.EventuallyEq.rfl
  have hz' : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
  exact heq z hz' (Real.exp_pos z).ne' (exp_sq_sub_one_ne_zero hz')

/-- Exact asymptotic error `expAnsatzPoly 1 (hulthenVar z) - z⁻¹ = O(z)` on `𝓝[≠] 0`. -/
theorem isBigO_expAnsatzPoly_one :
    (fun z : ℝ ↦ expAnsatzPoly 1 (hulthenVar z) - (z ^ 1)⁻¹) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ 1) := by
  refine isBigO_of_exp_list_div [(1 / 2, 0), (1 / 2, 1)] [(1, 0), (-1, 1)] 1 1
    (fun m ↦ by fin_cases m <;> norm_num [Nat.factorial]) fun z hz he ↦ ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_neg, zero_mul,
    Real.exp_zero, one_mul, expAnsatzPoly_one, hulthenVar_apply, pow_one]
  field_simp [hz, he]; ring

/-- Exact asymptotic error `expAnsatzPoly 2 (hulthenVar z) - z⁻² = O(z²)` on `𝓝[≠] 0`. -/
theorem isBigO_expAnsatzPoly_two :
    (fun z : ℝ ↦ expAnsatzPoly 2 (hulthenVar z) - (z ^ 2)⁻¹) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ 2) := by
  refine isBigO_of_exp_list_div [(1 / 12, 0), (5 / 6, 1), (1 / 12, 2)] [(-1, 0), (2, 1), (-1, 2)]
    2 2 (fun m ↦ by fin_cases m <;> norm_num [Nat.factorial]) fun z hz he ↦ ?_
  have he2 : Real.exp (2 * z) = Real.exp z ^ 2 := by simpa using exp_mul_nat 2 z
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_neg, zero_mul,
    Real.exp_zero, one_mul, he2, expAnsatzPoly_two, hulthenVar_apply]
  field_simp [hz, he]; ring

/-- Exact asymptotic error `expAnsatzPoly 3 (hulthenVar z) - z⁻³ = O(z)` on `𝓝[≠] 0`. -/
theorem isBigO_expAnsatzPoly_three :
    (fun z : ℝ ↦ expAnsatzPoly 3 (hulthenVar z) - (z ^ 3)⁻¹) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ 1) := by
  refine isBigO_of_exp_list_div [(1 / 2, 1), (1 / 2, 2)] [(1, 0), (-3, 1), (3, 2), (-1, 3)]
    3 1 (fun m ↦ by fin_cases m <;> norm_num [Nat.factorial]) fun z hz he ↦ ?_
  have he2 : Real.exp (2 * z) = Real.exp z ^ 2 := by simpa using exp_mul_nat 2 z
  have he3 : Real.exp (3 * z) = Real.exp z ^ 3 := by simpa using exp_mul_nat 3 z
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_neg, zero_mul,
    Real.exp_zero, one_mul, he2, he3, expAnsatzPoly_three, hulthenVar_apply]
  field_simp [hz, he]; ring

/-- Exact asymptotic error `expAnsatzPoly 4 (hulthenVar z) - z⁻⁴ = O(z²)` on `𝓝[≠] 0`. -/
theorem isBigO_expAnsatzPoly_four :
    (fun z : ℝ ↦ expAnsatzPoly 4 (hulthenVar z) - (z ^ 4)⁻¹) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ 2) := by
  refine isBigO_of_exp_list_div
    [(-1 / 720, 0), (31 / 180, 1), (79 / 120, 2), (31 / 180, 3), (-1 / 720, 4)]
    [(-1, 0), (4, 1), (-6, 2), (4, 3), (-1, 4)] 4 2
    (fun m ↦ by fin_cases m <;> norm_num [Nat.factorial]) fun z hz he ↦ ?_
  have he2 : Real.exp (2 * z) = Real.exp z ^ 2 := by simpa using exp_mul_nat 2 z
  have he3 : Real.exp (3 * z) = Real.exp z ^ 3 := by simpa using exp_mul_nat 3 z
  have he4 : Real.exp (4 * z) = Real.exp z ^ 4 := by simpa using exp_mul_nat 4 z
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_neg, zero_mul,
    Real.exp_zero, one_mul, he2, he3, he4, expAnsatzPoly_four, hulthenVar_apply]
  field_simp [hz, he]; ring

/-- Exact asymptotic error `expAnsatzPoly 5 (hulthenVar z) - z⁻⁵ = O(z)` on `𝓝[≠] 0`. -/
theorem isBigO_expAnsatzPoly_five :
    (fun z : ℝ ↦ expAnsatzPoly 5 (hulthenVar z) - (z ^ 5)⁻¹) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ 1) := by
  refine isBigO_of_exp_list_div [(1 / 24, 1), (11 / 24, 2), (11 / 24, 3), (1 / 24, 4)]
    [(1, 0), (-5, 1), (10, 2), (-10, 3), (5, 4), (-1, 5)] 5 1
    (fun m ↦ by fin_cases m <;> norm_num [Nat.factorial]) fun z hz he ↦ ?_
  have he2 : Real.exp (2 * z) = Real.exp z ^ 2 := by simpa using exp_mul_nat 2 z
  have he3 : Real.exp (3 * z) = Real.exp z ^ 3 := by simpa using exp_mul_nat 3 z
  have he4 : Real.exp (4 * z) = Real.exp z ^ 4 := by simpa using exp_mul_nat 4 z
  have he5 : Real.exp (5 * z) = Real.exp z ^ 5 := by simpa using exp_mul_nat 5 z
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_neg, zero_mul,
    Real.exp_zero, one_mul, he2, he3, he4, he5, expAnsatzPoly_five, hulthenVar_apply]
  field_simp [hz, he]; ring

/-- Exact asymptotic error `expAnsatzPoly 6 (hulthenVar z) - z⁻⁶ = O(z²)` on `𝓝[≠] 0`. -/
theorem isBigO_expAnsatzPoly_six :
    (fun z : ℝ ↦ expAnsatzPoly 6 (hulthenVar z) - (z ^ 6)⁻¹) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ 2) := by
  refine isBigO_of_exp_list_div
    [(1 / 30240, 0), (41 / 5040, 1), (2189 / 10080, 2), (4153 / 7560, 3), (2189 / 10080, 4),
      (41 / 5040, 5), (1 / 30240, 6)]
    [(-1, 0), (6, 1), (-15, 2), (20, 3), (-15, 4), (6, 5), (-1, 6)] 6 2
    (fun m ↦ by fin_cases m <;> norm_num [Nat.factorial]) fun z hz he ↦ ?_
  have he2 : Real.exp (2 * z) = Real.exp z ^ 2 := by simpa using exp_mul_nat 2 z
  have he3 : Real.exp (3 * z) = Real.exp z ^ 3 := by simpa using exp_mul_nat 3 z
  have he4 : Real.exp (4 * z) = Real.exp z ^ 4 := by simpa using exp_mul_nat 4 z
  have he5 : Real.exp (5 * z) = Real.exp z ^ 5 := by simpa using exp_mul_nat 5 z
  have he6 : Real.exp (6 * z) = Real.exp z ^ 6 := by simpa using exp_mul_nat 6 z
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_neg, zero_mul,
    Real.exp_zero, one_mul, he2, he3, he4, he5, he6, expAnsatzPoly_six, hulthenVar_apply]
  field_simp [hz, he]; ring

/-- Unified asymptotic order for `expAnsatzPoly k (hulthenVar z) - z^{-k}` (`1 ≤ k ≤ 6`) on
`𝓝[≠] 0`: `O(z)` for odd `k` and `O(z^2)` for even `k`. -/
theorem isBigO_expAnsatzPoly_sub_inv_pow {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    (fun z : ℝ ↦ expAnsatzPoly k (hulthenVar z) - (z ^ k)⁻¹) =O[𝓝[≠] 0]
      (fun z : ℝ ↦ z ^ (if k % 2 = 0 then 2 else 1)) := by
  match k with
  | 1 => exact isBigO_expAnsatzPoly_one
  | 2 => exact isBigO_expAnsatzPoly_two
  | 3 => exact isBigO_expAnsatzPoly_three
  | 4 => exact isBigO_expAnsatzPoly_four
  | 5 => exact isBigO_expAnsatzPoly_five
  | 6 => exact isBigO_expAnsatzPoly_six
  | 0 | _ + 7 => omega

private lemma sinh_eq_sub_div {z : ℝ} :
    Real.sinh z = (Real.exp z ^ 2 - 1) / (2 * Real.exp z) := by
  have hexp : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp [hexp]

/-- Exact asymptotic error `hypAnsatzPoly 1 (hypAnsatzVar z) - z⁻¹ = O(z)` on `𝓝[≠] 0`. -/
theorem isBigO_hypAnsatzPoly_one :
    (fun z : ℝ ↦ hypAnsatzPoly 1 (hypAnsatzVar z) - (z ^ 1)⁻¹) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ 1) := by
  refine isBigO_of_sinh_list_div [(2, 0)] [(1, -1), (-1, 1)] 1 1
    (fun m ↦ by fin_cases m <;> norm_num [Nat.factorial]) fun z hz hexp hsq ↦ ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, zero_mul, Real.exp_zero,
    one_mul, neg_one_mul, Real.exp_neg, hypAnsatzPoly_one, hypAnsatzVar_apply, pow_one,
    sinh_eq_sub_div]
  field_simp [hz, hexp, hsq]; ring

/-- Exact asymptotic error `hypAnsatzPoly 2 (hypAnsatzVar z) - z⁻² = O(z²)` on `𝓝[≠] 0`. -/
theorem isBigO_hypAnsatzPoly_two :
    (fun z : ℝ ↦ hypAnsatzPoly 2 (hypAnsatzVar z) - (z ^ 2)⁻¹) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ 2) := by
  refine isBigO_of_sinh_list_div [(1 / 3, -2), (10 / 3, 0), (1 / 3, 2)]
    [(-1, -2), (2, 0), (-1, 2)] 2 2
    (fun m ↦ by fin_cases m <;> norm_num [Nat.factorial]) fun z hz hexp hsq ↦ ?_
  have he2 : Real.exp (2 * z) = Real.exp z ^ 2 := by simpa using exp_mul_nat 2 z
  have hem2 : Real.exp (-(2 : ℝ) * z) = (Real.exp z ^ 2)⁻¹ := by simpa using exp_neg_mul_nat 2 z
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_neg, zero_mul,
    Real.exp_zero, he2, hem2, hypAnsatzPoly_two, hypAnsatzVar_apply, sinh_eq_sub_div]
  field_simp [hz, hexp, hsq]; ring

/-- Exact asymptotic error `hypAnsatzPoly 3 (hypAnsatzVar z) - z⁻³ = O(z)` on `𝓝[≠] 0`. -/
theorem isBigO_hypAnsatzPoly_three :
    (fun z : ℝ ↦ hypAnsatzPoly 3 (hypAnsatzVar z) - (z ^ 3)⁻¹) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ 1) := by
  refine isBigO_of_sinh_list_div [(1, -2), (6, 0), (1, 2)]
    [(1, -3), (-3, -1), (3, 1), (-1, 3)] 3 1
    (fun m ↦ by fin_cases m <;> norm_num [Nat.factorial]) fun z hz hexp hsq ↦ ?_
  have he2 : Real.exp (2 * z) = Real.exp z ^ 2 := by simpa using exp_mul_nat 2 z
  have he3 : Real.exp (3 * z) = Real.exp z ^ 3 := by simpa using exp_mul_nat 3 z
  have hem2 : Real.exp (-(2 : ℝ) * z) = (Real.exp z ^ 2)⁻¹ := by simpa using exp_neg_mul_nat 2 z
  have hem3 : Real.exp (-(3 : ℝ) * z) = (Real.exp z ^ 3)⁻¹ := by simpa using exp_neg_mul_nat 3 z
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_neg, zero_mul,
    Real.exp_zero, one_mul, neg_one_mul, Real.exp_neg, he2, he3, hem2, hem3,
    hypAnsatzPoly_three, hypAnsatzVar_apply, sinh_eq_sub_div]
  field_simp [hz, hexp, hsq]; ring

/-- Exact asymptotic error `hypAnsatzPoly 4 (hypAnsatzVar z) - z⁻⁴ = O(z²)` on `𝓝[≠] 0`. -/
theorem isBigO_hypAnsatzPoly_four :
    (fun z : ℝ ↦ hypAnsatzPoly 4 (hypAnsatzVar z) - (z ^ 4)⁻¹) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ 2) := by
  refine isBigO_of_sinh_list_div
    [(-1 / 45, -4), (124 / 45, -2), (158 / 15, 0), (124 / 45, 2), (-1 / 45, 4)]
    [(-1, -4), (4, -2), (-6, 0), (4, 2), (-1, 4)] 4 2
    (fun m ↦ by fin_cases m <;> norm_num [Nat.factorial]) fun z hz hexp hsq ↦ ?_
  have he2 : Real.exp (2 * z) = Real.exp z ^ 2 := by simpa using exp_mul_nat 2 z
  have he4 : Real.exp (4 * z) = Real.exp z ^ 4 := by simpa using exp_mul_nat 4 z
  have hem2 : Real.exp (-(2 : ℝ) * z) = (Real.exp z ^ 2)⁻¹ := by simpa using exp_neg_mul_nat 2 z
  have hem4 : Real.exp (-(4 : ℝ) * z) = (Real.exp z ^ 4)⁻¹ := by simpa using exp_neg_mul_nat 4 z
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_neg, zero_mul,
    Real.exp_zero, he2, he4, hem2, hem4, hypAnsatzPoly_four, hypAnsatzVar_apply, sinh_eq_sub_div]
  field_simp [hz, hexp, hsq]; ring

/-- Exact asymptotic error `hypAnsatzPoly 5 (hypAnsatzVar z) - z⁻⁵ = O(z)` on `𝓝[≠] 0`. -/
theorem isBigO_hypAnsatzPoly_five :
    (fun z : ℝ ↦ hypAnsatzPoly 5 (hypAnsatzVar z) - (z ^ 5)⁻¹) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ 1) := by
  refine isBigO_of_sinh_list_div
    [(1 / 12, -4), (19 / 3, -2), (115 / 6, 0), (19 / 3, 2), (1 / 12, 4)]
    [(1, -5), (-5, -3), (10, -1), (-10, 1), (5, 3), (-1, 5)] 5 1
    (fun m ↦ by fin_cases m <;> norm_num [Nat.factorial]) fun z hz hexp hsq ↦ ?_
  have he2 : Real.exp (2 * z) = Real.exp z ^ 2 := by simpa using exp_mul_nat 2 z
  have he3 : Real.exp (3 * z) = Real.exp z ^ 3 := by simpa using exp_mul_nat 3 z
  have he4 : Real.exp (4 * z) = Real.exp z ^ 4 := by simpa using exp_mul_nat 4 z
  have he5 : Real.exp (5 * z) = Real.exp z ^ 5 := by simpa using exp_mul_nat 5 z
  have hem2 : Real.exp (-(2 : ℝ) * z) = (Real.exp z ^ 2)⁻¹ := by simpa using exp_neg_mul_nat 2 z
  have hem3 : Real.exp (-(3 : ℝ) * z) = (Real.exp z ^ 3)⁻¹ := by simpa using exp_neg_mul_nat 3 z
  have hem4 : Real.exp (-(4 : ℝ) * z) = (Real.exp z ^ 4)⁻¹ := by simpa using exp_neg_mul_nat 4 z
  have hem5 : Real.exp (-(5 : ℝ) * z) = (Real.exp z ^ 5)⁻¹ := by simpa using exp_neg_mul_nat 5 z
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_neg, zero_mul,
    Real.exp_zero, one_mul, neg_one_mul, Real.exp_neg, he2, he3, he4, he5,
    hem2, hem3, hem4, hem5, hypAnsatzPoly_five, hypAnsatzVar_apply, sinh_eq_sub_div]
  field_simp [hz, hexp, hsq]; ring

/-- Exact asymptotic error `hypAnsatzPoly 6 (hypAnsatzVar z) - z⁻⁶ = O(z²)` on `𝓝[≠] 0`. -/
theorem isBigO_hypAnsatzPoly_six :
    (fun z : ℝ ↦ hypAnsatzPoly 6 (hypAnsatzVar z) - (z ^ 6)⁻¹) =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ 2) := by
  refine isBigO_of_sinh_list_div
    [(2 / 945, -6), (164 / 315, -4), (4378 / 315, -2), (33224 / 945, 0),
      (4378 / 315, 2), (164 / 315, 4), (2 / 945, 6)]
    [(-1, -6), (6, -4), (-15, -2), (20, 0), (-15, 2), (6, 4), (-1, 6)] 6 2
    (fun m ↦ by fin_cases m <;> norm_num [Nat.factorial]) fun z hz hexp hsq ↦ ?_
  have he2 : Real.exp (2 * z) = Real.exp z ^ 2 := by simpa using exp_mul_nat 2 z
  have he4 : Real.exp (4 * z) = Real.exp z ^ 4 := by simpa using exp_mul_nat 4 z
  have he6 : Real.exp (6 * z) = Real.exp z ^ 6 := by simpa using exp_mul_nat 6 z
  have hem2 : Real.exp (-(2 : ℝ) * z) = (Real.exp z ^ 2)⁻¹ := by simpa using exp_neg_mul_nat 2 z
  have hem4 : Real.exp (-(4 : ℝ) * z) = (Real.exp z ^ 4)⁻¹ := by simpa using exp_neg_mul_nat 4 z
  have hem6 : Real.exp (-(6 : ℝ) * z) = (Real.exp z ^ 6)⁻¹ := by simpa using exp_neg_mul_nat 6 z
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_neg, zero_mul,
    Real.exp_zero, he2, he4, he6, hem2, hem4, hem6, hypAnsatzPoly_six, hypAnsatzVar_apply,
    sinh_eq_sub_div]
  field_simp [hz, hexp, hsq]; ring

/-- Unified asymptotic order for `hypAnsatzPoly k (hypAnsatzVar z) - z^{-k}` (`1 ≤ k ≤ 6`) on
`𝓝[≠] 0`: `O(z)` for odd `k` and `O(z^2)` for even `k`. -/
theorem isBigO_hypAnsatzPoly_sub_inv_pow {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    (fun z : ℝ ↦ hypAnsatzPoly k (hypAnsatzVar z) - (z ^ k)⁻¹) =O[𝓝[≠] 0]
      (fun z : ℝ ↦ z ^ (if k % 2 = 0 then 2 else 1)) := by
  match k with
  | 1 => exact isBigO_hypAnsatzPoly_one
  | 2 => exact isBigO_hypAnsatzPoly_two
  | 3 => exact isBigO_hypAnsatzPoly_three
  | 4 => exact isBigO_hypAnsatzPoly_four
  | 5 => exact isBigO_hypAnsatzPoly_five
  | 6 => exact isBigO_hypAnsatzPoly_six
  | 0 | _ + 7 => omega

end AsymptoticsOneToSix

/-! ### 4. Origin Regularity, Pointwise `λ → 0` Limits, and Global Uniform `L∞` Bounds -/

section LimitsAndUniformBounds

private lemma tendsto_zero_of_isBigO_pow_within {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (h : f =O[𝓝[≠] 0] (fun z : ℝ ↦ z ^ m)) : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
  have hp : Tendsto (fun z : ℝ ↦ z ^ m) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun z : ℝ ↦ z ^ m) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ m)) :=
      (continuous_pow m).continuousAt.tendsto
    rw [zero_pow (by omega : m ≠ 0)] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact h.trans_tendsto hp

/-- Dimensionless origin limit `lim_{z → 0, z ≠ 0} (P_k(X(z)) - z^{-k}) = 0` for `1 ≤ k ≤ 6`. -/
theorem tendsto_expAnsatzPoly_sub_inv_pow_zero {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    Tendsto (fun z : ℝ ↦ expAnsatzPoly k (hulthenVar z) - (z ^ k)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have hm : 1 ≤ (if k % 2 = 0 then 2 else 1) := by split_ifs <;> omega
  exact tendsto_zero_of_isBigO_pow_within hm (isBigO_expAnsatzPoly_sub_inv_pow hk1 hk6)

/-- Dimensionless origin limit `lim_{z → 0, z ≠ 0} (Q_k(Y(z)) - z^{-k}) = 0` for `1 ≤ k ≤ 6`. -/
theorem tendsto_hypAnsatzPoly_sub_inv_pow_zero {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    Tendsto (fun z : ℝ ↦ hypAnsatzPoly k (hypAnsatzVar z) - (z ^ k)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have hm : 1 ≤ (if k % 2 = 0 then 2 else 1) := by split_ifs <;> omega
  exact tendsto_zero_of_isBigO_pow_within hm (isBigO_hypAnsatzPoly_sub_inv_pow hk1 hk6)

private lemma tendsto_const_mul_nhdsWithin_ne {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ ↦ c * x) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun x : ℝ ↦ c * x) (𝓝 (0 : ℝ)) (𝓝 (c * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ mul_ne_zero hc hx

/-- **Origin regularity (EA)**: for fixed `lam ≠ 0` and `1 ≤ k ≤ 6`,
`lim_{r → 0, r ≠ 0} (v_k(lam, r) - r^{-k}) = 0`, so the perturbation `U_λ` has a removable
singularity vanishing at `r = 0`. -/
theorem tendsto_expAnsatzBasis_sub_inv_pow_origin {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    {lam : ℝ} (hlam : lam ≠ 0) :
    Tendsto (fun r : ℝ ↦ expAnsatzBasis k lam r - (r ^ k)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have hscale : (fun r : ℝ ↦ expAnsatzBasis k lam r - (r ^ k)⁻¹) =
      fun r ↦ lam ^ k * (expAnsatzPoly k (hulthenVar (lam * r)) - ((lam * r) ^ k)⁻¹) :=
    funext fun _ ↦ expAnsatzBasis_sub_inv_pow_eq k hlam
  rw [hscale]
  have ht := (tendsto_expAnsatzPoly_sub_inv_pow_zero hk1 hk6).comp
    (tendsto_const_mul_nhdsWithin_ne hlam)
  simpa using ht.const_mul (lam ^ k)

/-- **Origin regularity (HA)**: for fixed `lam ≠ 0` and `1 ≤ k ≤ 6`,
`lim_{r → 0, r ≠ 0} (w_k(lam, r) - r^{-k}) = 0`. -/
theorem tendsto_hypAnsatzBasis_sub_inv_pow_origin {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    {lam : ℝ} (hlam : lam ≠ 0) :
    Tendsto (fun r : ℝ ↦ hypAnsatzBasis k lam r - (r ^ k)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have hscale : (fun r : ℝ ↦ hypAnsatzBasis k lam r - (r ^ k)⁻¹) =
      fun r ↦ lam ^ k * (hypAnsatzPoly k (hypAnsatzVar (lam * r)) - ((lam * r) ^ k)⁻¹) :=
    funext fun _ ↦ hypAnsatzBasis_sub_inv_pow_eq k hlam
  rw [hscale]
  have ht := (tendsto_hypAnsatzPoly_sub_inv_pow_zero hk1 hk6).comp
    (tendsto_const_mul_nhdsWithin_ne hlam)
  simpa using ht.const_mul (lam ^ k)

/-- **Small-parameter convergence (EA)**: for fixed `r ≠ 0` and `1 ≤ k ≤ 6`,
`lim_{λ → 0, λ ≠ 0} (v_k(λ, r) - r^{-k}) = 0`. -/
theorem tendsto_expAnsatzBasis_sub_inv_pow_lam {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun lam : ℝ ↦ expAnsatzBasis k lam r - (r ^ k)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have hev : (fun lam : ℝ ↦ expAnsatzBasis k lam r - (r ^ k)⁻¹) =ᶠ[𝓝[≠] 0]
      fun lam ↦ lam ^ k * (expAnsatzPoly k (hulthenVar (lam * r)) - ((lam * r) ^ k)⁻¹) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun lam hlam ↦
      expAnsatzBasis_sub_inv_pow_eq k hlam
  rw [tendsto_congr' hev]
  have ht1 : Tendsto (fun lam : ℝ ↦ lam ^ k) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ ↦ lam ^ k) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ k)) :=
      (continuous_pow k).continuousAt.tendsto
    rw [zero_pow (by omega : k ≠ 0)] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun lam : ℝ ↦ lam * r) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    simpa [mul_comm] using tendsto_const_mul_nhdsWithin_ne hr
  have ht2 := (tendsto_expAnsatzPoly_sub_inv_pow_zero hk1 hk6).comp hm
  simpa using ht1.mul ht2

/-- **Small-parameter convergence (HA)**: for fixed `r ≠ 0` and `1 ≤ k ≤ 6`,
`lim_{λ → 0, λ ≠ 0} (w_k(λ, r) - r^{-k}) = 0`. -/
theorem tendsto_hypAnsatzBasis_sub_inv_pow_lam {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun lam : ℝ ↦ hypAnsatzBasis k lam r - (r ^ k)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have hev : (fun lam : ℝ ↦ hypAnsatzBasis k lam r - (r ^ k)⁻¹) =ᶠ[𝓝[≠] 0]
      fun lam ↦ lam ^ k * (hypAnsatzPoly k (hypAnsatzVar (lam * r)) - ((lam * r) ^ k)⁻¹) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun lam hlam ↦
      hypAnsatzBasis_sub_inv_pow_eq k hlam
  rw [tendsto_congr' hev]
  have ht1 : Tendsto (fun lam : ℝ ↦ lam ^ k) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ ↦ lam ^ k) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ k)) :=
      (continuous_pow k).continuousAt.tendsto
    rw [zero_pow (by omega : k ≠ 0)] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun lam : ℝ ↦ lam * r) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    simpa [mul_comm] using tendsto_const_mul_nhdsWithin_ne hr
  have ht2 := (tendsto_hypAnsatzPoly_sub_inv_pow_zero hk1 hk6).comp hm
  simpa using ht1.mul ht2

private lemma continuous_expAnsatzPoly (k : ℕ) : Continuous (expAnsatzPoly k) := by
  match k with
  | 1 => change Continuous (fun X : ℝ ↦ X + 1 / 2); fun_prop
  | 2 => change Continuous (fun X : ℝ ↦ X ^ 2 + X + 1 / 12); fun_prop
  | 3 => change Continuous (fun X : ℝ ↦ X ^ 3 + 3 / 2 * X ^ 2 + 1 / 2 * X); fun_prop
  | 4 => change Continuous (fun X : ℝ ↦ X ^ 4 + 2 * X ^ 3 + 7 / 6 * X ^ 2 +
      1 / 6 * X - 1 / 720); fun_prop
  | 5 => change Continuous (fun X : ℝ ↦ X ^ 5 + 5 / 2 * X ^ 4 + 25 / 12 * X ^ 3 +
      15 / 24 * X ^ 2 + 1 / 24 * X); fun_prop
  | 6 => change Continuous (fun X : ℝ ↦ X ^ 6 + 3 * X ^ 5 + 13 / 4 * X ^ 4 + 3 / 2 * X ^ 3 +
      31 / 120 * X ^ 2 + 1 / 120 * X + 1 / 30240); fun_prop
  | 0 | _ + 7 => exact continuous_const

private lemma continuous_hypAnsatzPoly (k : ℕ) : Continuous (hypAnsatzPoly k) := by
  match k with
  | 1 => change Continuous (fun Y : ℝ ↦ Y); fun_prop
  | 2 => change Continuous (fun Y : ℝ ↦ Y ^ 2 + 1 / 3); fun_prop
  | 3 => change Continuous (fun Y : ℝ ↦ Y ^ 3 + 1 / 2 * Y); fun_prop
  | 4 => change Continuous (fun Y : ℝ ↦ Y ^ 4 + 2 / 3 * Y ^ 2 - 1 / 45); fun_prop
  | 5 => change Continuous (fun Y : ℝ ↦ Y ^ 5 + 5 / 6 * Y ^ 3 + (5 / 12 - 3 / 8) * Y); fun_prop
  | 6 => change Continuous (fun Y : ℝ ↦ Y ^ 6 + Y ^ 4 + 2 / 15 * Y ^ 2 + 2 / 945); fun_prop
  | 0 | _ + 7 => exact continuous_const

private lemma exists_bound_Ioi_of_continuous_tendsto {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Ioi 0)) {L₀ L₁ : ℝ}
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 L₀)) (hinf : Tendsto g atTop (𝓝 L₁)) :
    ∃ M ≥ 0, ∀ z > 0, |g z| ≤ M := by
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ z ∈ Set.Ioo (0 : ℝ) δ, |g z| ≤ |L₀| + 1 := by
    have hmem : {z : ℝ | |g z - L₀| < 1} ∈ 𝓝[>] (0 : ℝ) :=
      h0 (Metric.ball_mem_nhds L₀ one_pos)
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨δ, hδ_pos, hsub⟩ := hmem
    refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
    have hball : z ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 := by
      refine ⟨?_, hz.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz.1]
      exact hz.2
    have hlt : |g z - L₀| < 1 := hsub hball
    have htri := abs_add_le (g z - L₀) L₀
    rw [sub_add_cancel] at htri
    linarith
  obtain ⟨R, hR_ge, hR⟩ : ∃ R ≥ δ, ∀ z ≥ R, |g z| ≤ |L₁| + 1 := by
    have hmem : {z : ℝ | |g z - L₁| < 1} ∈ atTop := hinf (Metric.ball_mem_nhds L₁ one_pos)
    rw [Filter.mem_atTop_sets] at hmem
    obtain ⟨R₀, hR₀⟩ := hmem
    refine ⟨max R₀ δ, le_max_right R₀ δ, fun z hz ↦ ?_⟩
    have hlt : |g z - L₁| < 1 := hR₀ z ((le_max_left R₀ δ).trans hz)
    have htri := abs_add_le (g z - L₁) L₁
    rw [sub_add_cancel] at htri
    linarith
  have hsub : Set.Icc δ R ⊆ Set.Ioi 0 := fun z hz ↦ lt_of_lt_of_le hδ_pos hz.1
  have hcomp : IsCompact (Set.Icc δ R) := isCompact_Icc
  have hcont_abs : ContinuousOn (fun z ↦ |g z|) (Set.Icc δ R) := (hcont.mono hsub).abs
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, ∀ z ∈ Set.Icc δ R, |g z| ≤ M₁ := by
    obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hcont_abs
    exact ⟨M₁, fun z hz ↦ by simpa [Real.norm_eq_abs, abs_abs] using hM₁ z hz⟩
  refine ⟨max (max (|L₀| + 1) (|L₁| + 1)) (max M₁ 0),
    le_trans (le_max_right M₁ 0) (le_max_right _ _), fun z hz ↦ ?_⟩
  by_cases h1 : z < δ
  · exact (hδ z ⟨hz, h1⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · push Not at h1
    by_cases h2 : z ≤ R
    · exact (hM₁ z ⟨h1, h2⟩).trans ((le_max_left M₁ 0).trans (le_max_right _ _))
    · push Not at h2
      exact (hR z h2.le).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- **Global $L^\infty((0, \infty))$ uniform bound for the exponential (Hulthén) basis**:
for every `1 ≤ k ≤ 6`, there exists a constant `C ≥ 0` such that for all `lam > 0` and `r > 0`,
`|v_k(lam, r) - r^{-k}| ≤ C * lam^k`. -/
theorem exists_uniform_bound_expAnsatzBasis {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    ∃ C ≥ 0, ∀ lam > 0, ∀ r > 0, |expAnsatzBasis k lam r - (r ^ k)⁻¹| ≤ C * lam ^ k := by
  let g : ℝ → ℝ := fun z ↦ expAnsatzPoly k (hulthenVar z) - (z ^ k)⁻¹
  have hcont : ContinuousOn g (Set.Ioi 0) := by
    have hX : ContinuousOn hulthenVar (Set.Ioi 0) :=
      (Real.continuous_exp.sub continuous_const).continuousOn.inv₀ fun z hz ↦
        exp_sub_one_ne_zero (Set.mem_Ioi.mp hz).ne'
    have h1 : ContinuousOn (fun z ↦ expAnsatzPoly k (hulthenVar z)) (Set.Ioi 0) :=
      (continuous_expAnsatzPoly k).comp_continuousOn hX
    have h2 : ContinuousOn (fun z : ℝ ↦ (z ^ k)⁻¹) (Set.Ioi 0) :=
      (continuous_pow k).continuousOn.inv₀ fun z hz ↦ pow_ne_zero k (Set.mem_Ioi.mp hz).ne'
    exact h1.sub h2
  have h0 : Tendsto g (𝓝[>] 0) (𝓝 0) :=
    (tendsto_expAnsatzPoly_sub_inv_pow_zero hk1 hk6).mono_left
      (nhdsWithin_mono 0 fun z (hz : (0 : ℝ) < z) ↦ hz.ne')
  have hX_inf : Tendsto hulthenVar atTop (𝓝 0) := by
    have hsub : Tendsto (fun z : ℝ ↦ Real.exp z - 1) atTop atTop :=
      Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hsub
  have hpow_inf : Tendsto (fun z : ℝ ↦ (z ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : k ≠ 0))
  have hinf : Tendsto g atTop (𝓝 (expAnsatzPoly k 0 - 0)) :=
    (((continuous_expAnsatzPoly k).tendsto 0).comp hX_inf).sub hpow_inf
  obtain ⟨M, hM0, hM⟩ := exists_bound_Ioi_of_continuous_tendsto hcont h0 hinf
  refine ⟨M, hM0, fun lam hlam r hr ↦ ?_⟩
  rw [expAnsatzBasis_sub_inv_pow_eq k hlam.ne', abs_mul, abs_of_pos (pow_pos hlam k), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM (lam * r) (mul_pos hlam hr)) (pow_nonneg hlam.le k)

/-- **Global $L^\infty((0, \infty))$ uniform bound for the hyperbolic basis**:
for every `1 ≤ k ≤ 6`, there exists a constant `D ≥ 0` such that for all `lam > 0` and `r > 0`,
`|w_k(lam, r) - r^{-k}| ≤ D * lam^k`. -/
theorem exists_uniform_bound_hypAnsatzBasis {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    ∃ D ≥ 0, ∀ lam > 0, ∀ r > 0, |hypAnsatzBasis k lam r - (r ^ k)⁻¹| ≤ D * lam ^ k := by
  let g : ℝ → ℝ := fun z ↦ hypAnsatzPoly k (hypAnsatzVar z) - (z ^ k)⁻¹
  have hcont : ContinuousOn g (Set.Ioi 0) := by
    have hY : ContinuousOn hypAnsatzVar (Set.Ioi 0) :=
      Real.continuous_sinh.continuousOn.inv₀ fun z hz ↦
        Real.sinh_ne_zero.mpr (Set.mem_Ioi.mp hz).ne'
    have h1 : ContinuousOn (fun z ↦ hypAnsatzPoly k (hypAnsatzVar z)) (Set.Ioi 0) :=
      (continuous_hypAnsatzPoly k).comp_continuousOn hY
    have h2 : ContinuousOn (fun z : ℝ ↦ (z ^ k)⁻¹) (Set.Ioi 0) :=
      (continuous_pow k).continuousOn.inv₀ fun z hz ↦ pow_ne_zero k (Set.mem_Ioi.mp hz).ne'
    exact h1.sub h2
  have h0 : Tendsto g (𝓝[>] 0) (𝓝 0) :=
    (tendsto_hypAnsatzPoly_sub_inv_pow_zero hk1 hk6).mono_left
      (nhdsWithin_mono 0 fun z (hz : (0 : ℝ) < z) ↦ hz.ne')
  have hY_inf : Tendsto hypAnsatzVar atTop (𝓝 0) := by
    have hsh : Tendsto Real.sinh atTop atTop := by
      have hge : ∀ᶠ z : ℝ in atTop, z ≤ Real.sinh z :=
        Filter.eventually_atTop.mpr ⟨0, fun z hz ↦ self_le_sinh_of_nonneg hz⟩
      exact tendsto_atTop_mono' atTop hge tendsto_id
    exact tendsto_inv_atTop_zero.comp hsh
  have hpow_inf : Tendsto (fun z : ℝ ↦ (z ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : k ≠ 0))
  have hinf : Tendsto g atTop (𝓝 (hypAnsatzPoly k 0 - 0)) :=
    (((continuous_hypAnsatzPoly k).tendsto 0).comp hY_inf).sub hpow_inf
  obtain ⟨M, hM0, hM⟩ := exists_bound_Ioi_of_continuous_tendsto hcont h0 hinf
  refine ⟨M, hM0, fun lam hlam r hr ↦ ?_⟩
  rw [hypAnsatzBasis_sub_inv_pow_eq k hlam.ne', abs_mul, abs_of_pos (pow_pos hlam k), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM (lam * r) (mul_pos hlam hr)) (pow_nonneg hlam.le k)

/-- **Global $L^\infty((0, \infty))$ uniform perturbation bound for power-law potentials (EA)**:
for any `n ≤ 6` and any coefficients `a : ℕ → ℝ`, there exists `C ≥ 0` such that for all
`0 < lam ≤ 1` and all `r > 0`,
`|powerLawPotential n a r - expAnsatzPotential n a lam r| ≤ C * lam`. -/
theorem exists_uniform_bound_expAnsatzPotential {n : ℕ} (hn : n ≤ 6) (a : ℕ → ℝ) :
    ∃ C ≥ 0, ∀ lam, 0 < lam → lam ≤ 1 → ∀ r > 0,
      |powerLawPotential n a r - expAnsatzPotential n a lam r| ≤ C * lam := by
  have hex : ∀ k ∈ Finset.Icc 1 n,
      ∃ Ck ≥ 0, ∀ lam > 0, ∀ r > 0, |expAnsatzBasis k lam r - (r ^ k)⁻¹| ≤ Ck * lam ^ k :=
    fun k hk ↦ exists_uniform_bound_expAnsatzBasis (Finset.mem_Icc.mp hk).1
      ((Finset.mem_Icc.mp hk).2.trans hn)
  choose Ck hCk0 hCk using hex
  refine ⟨∑ k ∈ Finset.Icc 1 n, |a k| * (if hk : k ∈ Finset.Icc 1 n then Ck k hk else 0),
    Finset.sum_nonneg fun k hk ↦ by
      simp only [hk, dite_true]; exact mul_nonneg (abs_nonneg _) (hCk0 k hk),
    fun lam hlam0 hlam1 r hr ↦ ?_⟩
  rw [powerLawPotential_def, expAnsatzPotential_def, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  simp only [hk, dite_true, ← mul_sub, abs_mul]
  rw [abs_sub_comm]
  have hpow : lam ^ k ≤ lam := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    calc lam ^ k ≤ lam ^ 1 := pow_le_pow_of_le_one hlam0.le hlam1 hk1
      _ = lam := pow_one lam
  calc |a k| * |expAnsatzBasis k lam r - (r ^ k)⁻¹|
      ≤ |a k| * (Ck k hk * lam ^ k) :=
          mul_le_mul_of_nonneg_left (hCk k hk lam hlam0 r hr) (abs_nonneg _)
    _ ≤ |a k| * (Ck k hk * lam) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (hCk0 k hk)) (abs_nonneg _)
    _ = |a k| * Ck k hk * lam := by ring

/-- **Global $L^\infty((0, \infty))$ uniform perturbation bound for power-law potentials (HA)**:
for any `n ≤ 6` and any coefficients `a : ℕ → ℝ`, there exists `D ≥ 0` such that for all
`0 < lam ≤ 1` and all `r > 0`,
`|powerLawPotential n a r - hypAnsatzPotential n a lam r| ≤ D * lam`. -/
theorem exists_uniform_bound_hypAnsatzPotential {n : ℕ} (hn : n ≤ 6) (a : ℕ → ℝ) :
    ∃ D ≥ 0, ∀ lam, 0 < lam → lam ≤ 1 → ∀ r > 0,
      |powerLawPotential n a r - hypAnsatzPotential n a lam r| ≤ D * lam := by
  have hex : ∀ k ∈ Finset.Icc 1 n,
      ∃ Dk ≥ 0, ∀ lam > 0, ∀ r > 0, |hypAnsatzBasis k lam r - (r ^ k)⁻¹| ≤ Dk * lam ^ k :=
    fun k hk ↦ exists_uniform_bound_hypAnsatzBasis (Finset.mem_Icc.mp hk).1
      ((Finset.mem_Icc.mp hk).2.trans hn)
  choose Dk hDk0 hDk using hex
  refine ⟨∑ k ∈ Finset.Icc 1 n, |a k| * (if hk : k ∈ Finset.Icc 1 n then Dk k hk else 0),
    Finset.sum_nonneg fun k hk ↦ by
      simp only [hk, dite_true]; exact mul_nonneg (abs_nonneg _) (hDk0 k hk),
    fun lam hlam0 hlam1 r hr ↦ ?_⟩
  rw [powerLawPotential_def, hypAnsatzPotential_def, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  simp only [hk, dite_true, ← mul_sub, abs_mul]
  rw [abs_sub_comm]
  have hpow : lam ^ k ≤ lam := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    calc lam ^ k ≤ lam ^ 1 := pow_le_pow_of_le_one hlam0.le hlam1 hk1
      _ = lam := pow_one lam
  calc |a k| * |hypAnsatzBasis k lam r - (r ^ k)⁻¹|
      ≤ |a k| * (Dk k hk * lam ^ k) :=
          mul_le_mul_of_nonneg_left (hDk k hk lam hlam0 r hr) (abs_nonneg _)
    _ ≤ |a k| * (Dk k hk * lam) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (hDk0 k hk)) (abs_nonneg _)
    _ = |a k| * Dk k hk * lam := by ring

end LimitsAndUniformBounds

end Real
