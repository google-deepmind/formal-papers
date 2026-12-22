module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace

import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Multivariate Markov and Bernstein Inequalities on Convex Bodies and the Euclidean Ball

This module lifts the univariate trigonometric and algebraic Markov, Bernstein, and Schur
inequalities to sharp directional and Euclidean gradient bounds for multivariate polynomials on
convex sets, centrally symmetric convex bodies, and Euclidean balls (Kellogg, Wilhelmsen,
Sarantopoulos), together with ridge Chebyshev sharpness witnesses and a bridge to
`TauCeti.polynomialsDegLE`.

## Main declarations

* `MvPolynomial.euclideanGrad`, `MvPolynomial.inner_euclideanGrad_eq_fderiv`,
  `MvPolynomial.gradient_eval_euclidean_eq_euclideanGrad`:
  Euclidean formal gradient and identification with Fréchet derivative and Hilbert gradient.
* `MvPolynomial.abs_inner_euclideanGrad_le_on_chord`,
  `MvPolynomial.sqrt_mul_abs_inner_euclideanGrad_le_on_chord`,
  `MvPolynomial.abs_inner_euclideanGrad_le_of_symm_segment`,
  `MvPolynomial.abs_inner_euclideanGrad_zero_le_of_symm`,
  `MvPolynomial.abs_inner_euclideanGrad_le_of_orthogonal_closedBall`,
  `MvPolynomial.sqrt_one_sub_norm_sq_mul_abs_inner_euclideanGrad_le`,
  `MvPolynomial.sqrt_one_sub_norm_sq_mul_norm_euclideanGrad_le`:
  chord, symmetric-body, tangential, and weighted Bernstein bounds on convex sets and unit balls.
* `MvPolynomial.abs_inner_euclideanGrad_le_closedBall`,
  `MvPolynomial.norm_euclideanGrad_le_closedBall_one`,
  `MvPolynomial.norm_euclideanGrad_le_closedBall`,
  `TauCeti.norm_gradient_le_of_mem_polynomialsDegLE`, `MvPolynomial.chebyshevRidge`,
  `MvPolynomial.totalDegree_chebyshevRidge`, `MvPolynomial.abs_eval_chebyshevRidge_le_one`,
  `MvPolynomial.norm_euclideanGrad_chebyshevRidge_self`,
  `MvPolynomial.sqrt_mul_norm_euclideanGrad_chebyshevRidge_eq`,
  `MvPolynomial.chebyshevRidge_fin_two_deg_two_witness`:
  Kellogg–Sarantopoulos ball Markov inequalities, ridge Chebyshev polynomials, and 2D witnesses.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Polynomial RealInnerProductSpace Gradient

/-! ### Multivariate Euclidean gradient, chord bounds, Bernstein, and Markov -/

namespace MvPolynomial

section EuclideanGradBasic
variable {σ : Type*}

/-- The formal Euclidean gradient $\nabla P(x) \in \ell^2(\sigma, \mathbb{R})$ of $P$ at $x$, with
$i$-th coordinate $(\partial_i P)(x)$. -/
def euclideanGrad (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) : EuclideanSpace ℝ σ :=
  WithLp.toLp 2 fun i ↦ eval x (pderiv i P)

/-- Definitional representation of `MvPolynomial.euclideanGrad` via `WithLp.toLp 2`. -/
theorem euclideanGrad_def (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    P.euclideanGrad x = WithLp.toLp 2 fun i ↦ eval x (pderiv i P) := rfl

/-- Coordinate formula $(\nabla P(x))_i = (\partial_i P)(x)$ for `MvPolynomial.euclideanGrad`. -/
@[simp, grind =]
theorem euclideanGrad_apply (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) (i : σ) :
    P.euclideanGrad x i = eval x (pderiv i P) := rfl

/-- The Euclidean gradient of a constant multivariate polynomial vanishes. -/
@[simp]
theorem euclideanGrad_C (a : ℝ) (x : EuclideanSpace ℝ σ) :
    (C a : MvPolynomial σ ℝ).euclideanGrad x = 0 := by ext i; simp

/-- The Euclidean gradient of the zero multivariate polynomial vanishes. -/
@[simp]
theorem euclideanGrad_zero (x : EuclideanSpace ℝ σ) :
    (0 : MvPolynomial σ ℝ).euclideanGrad x = 0 := by ext i; simp

/-- Additivity of `MvPolynomial.euclideanGrad` in the polynomial argument. -/
@[simp]
theorem euclideanGrad_add (P Q : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    (P + Q).euclideanGrad x = P.euclideanGrad x + Q.euclideanGrad x := by ext i; simp

/-- Real scalar homogeneity of `MvPolynomial.euclideanGrad` in the polynomial argument. -/
@[simp]
theorem euclideanGrad_smul (a : ℝ) (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    (a • P).euclideanGrad x = a • P.euclideanGrad x := by ext i; simp [Algebra.smul_def]

private lemma natDegree_lineRestriction_le (P : MvPolynomial σ ℝ) (c w : EuclideanSpace ℝ σ) :
    (aeval (fun i ↦ Polynomial.C (c i) + Polynomial.C (w i) * Polynomial.X) P).natDegree ≤
      P.totalDegree := by
  simpa only [aeval_def, Polynomial.algebraMap_eq, RingHom.comp_id, coe_eval₂Hom] using
    natDegree_eval₂_C_add_C_mul_X_le P (RingHom.id ℝ) (c : σ → ℝ) (w : σ → ℝ)

private lemma isTrigPolyDegLE_eval_cos_sin {d : ℕ} {P : MvPolynomial σ ℝ} (hP : P.totalDegree ≤ d)
    (x u : EuclideanSpace ℝ σ) :
    Complex.IsTrigPolyDegLE d
      (fun θ ↦ (eval (Real.cos θ • x + Real.sin θ • u : EuclideanSpace ℝ σ) P : ℂ)) := by
  classical
  have hcoord (i : σ) :
      Complex.IsTrigPolyDegLE 1 (fun θ ↦ ((Real.cos θ * x i + Real.sin θ * u i : ℝ) : ℂ)) :=
    (Complex.isTrigPolyDegLE_cos_sin (k := 1) (d := 1) le_rfl (x i) (u i)).congr fun _ ↦ by
      simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
  refine (Complex.isTrigPolyDegLE_finsetSum P.support
    (F := fun m θ ↦ (P.coeff m : ℂ) *
      ∏ i ∈ m.support, ((Real.cos θ * x i + Real.sin θ * u i : ℝ) : ℂ) ^ m i) fun m hm ↦ ?_).congr
    fun θ ↦ by
      rw [eval_eq]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hprod : ∀ s : Finset σ, Complex.IsTrigPolyDegLE (∑ i ∈ s, m i)
      (fun θ ↦ ∏ i ∈ s, ((Real.cos θ * x i + Real.sin θ * u i : ℝ) : ℂ) ^ m i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using Complex.isTrigPolyDegLE_const 1 0
    | insert i s hi ih =>
      rw [sum_insert hi]
      exact ((by simpa using (hcoord i).pow (m i) : Complex.IsTrigPolyDegLE (m i) _).mul ih).congr
        fun _ ↦ by simp [prod_insert hi]
  exact (((hprod m.support).mono ((le_totalDegree hm).trans hP)).smul (P.coeff m : ℂ)).congr
    fun _ ↦ rfl

end EuclideanGradBasic

section Multivariate
variable {σ : Type*} [Fintype σ]

private lemma norm_sq_smul_add_smul_of_inner_eq_zero {x u : EuclideanSpace ℝ σ}
    (hxu : ⟪x, u⟫ = 0) (a b : ℝ) :
    ‖a • x + b • u‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hxu, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [starRingEnd_apply, star_trivial, mul_zero, mul_pow, sq_abs, add_zero]

/-- Pairing `MvPolynomial.euclideanGrad` with a direction $v$ equals the analytic Fréchet
derivative of polynomial evaluation along $v$. -/
theorem inner_euclideanGrad_eq_fderiv (P : MvPolynomial σ ℝ) (x v : EuclideanSpace ℝ σ) :
    ⟪P.euclideanGrad x, v⟫ = fderiv ℝ (fun y : EuclideanSpace ℝ σ ↦ eval y P) x v := by
  rw [fderiv_eval_euclidean_apply, PiLp.inner_apply]
  exact sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- The Hilbert gradient `∇` of polynomial evaluation agrees with `MvPolynomial.euclideanGrad`. -/
theorem gradient_eval_euclidean_eq_euclideanGrad (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    ∇ (fun y : EuclideanSpace ℝ σ ↦ eval y P) x = P.euclideanGrad x :=
  ext_inner_right ℝ fun v ↦ by rw [inner_gradient_left, inner_euclideanGrad_eq_fderiv]

private lemma eval_derivative_lineRestriction_euclidean (P : MvPolynomial σ ℝ)
    (c w : EuclideanSpace ℝ σ) (t : ℝ) :
    (Polynomial.derivative
      (aeval (fun i ↦ Polynomial.C (c i) + Polynomial.C (w i) * Polynomial.X) P)).eval t =
      ⟪P.euclideanGrad (c + t • w), w⟫ := by
  let q : ℝ[X] := aeval (fun i ↦ Polynomial.C (c i) + Polynomial.C (w i) * Polynomial.X) P
  have hq_eval (s : ℝ) : q.eval s = eval (c + s • w : EuclideanSpace ℝ σ) P :=
    eval_aeval_C_add_C_mul_X P (c : σ → ℝ) (w : σ → ℝ) s
  have hline : HasDerivAt (fun s : ℝ ↦ c + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add c
  have hdP := ((P.hasFDerivAt_eval (EuclideanSpace.equiv σ ℝ (c + t • w))).comp (c + t • w)
    (EuclideanSpace.equiv σ ℝ).hasFDerivAt).differentiableAt.hasFDerivAt
  rw [inner_euclideanGrad_eq_fderiv]
  have hd2 : HasDerivAt (fun s : ℝ ↦ eval (c + s • w : EuclideanSpace ℝ σ) P)
      (fderiv ℝ (fun y : EuclideanSpace ℝ σ ↦ eval y P) (c + t • w) w) t :=
    (HasFDerivAt.comp_hasDerivAt t hdP hline).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact (Polynomial.hasDerivAt q t).unique
    (hd2.congr_of_eventuallyEq (Filter.Eventually.of_forall hq_eval))

/-! #### (1) Symmetric convex body and chord bounds -/

/-- **Chord Markov Bound**: if $\deg(P) \le d$, $\lvert P \rvert \le M$ on $K$, and $c + [-1, 1] w
\subseteq K$, then $\lvert \langle \nabla P(c + t w), w \rangle \rvert \le d^2 M$ on $[-1, 1]$. -/
theorem abs_inner_euclideanGrad_le_on_chord {d : ℕ} {M : ℝ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ d) {K : Set (EuclideanSpace ℝ σ)}
    (hM : ∀ y ∈ K, |eval y P| ≤ M) {c w : EuclideanSpace ℝ σ}
    (hchord : ∀ s ∈ Set.Icc (-1 : ℝ) 1, c + s • w ∈ K) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |⟪P.euclideanGrad (c + t • w), w⟫| ≤ (d : ℝ) ^ 2 * M := by
  rw [← eval_derivative_lineRestriction_euclidean P c w t]
  exact Polynomial.abs_eval_derivative_le ((natDegree_lineRestriction_le P c w).trans hP)
    (fun s hs ↦ by rw [eval_aeval_C_add_C_mul_X]; exact hM _ (hchord s hs)) ht

/-- **Chord Bernstein Bound**: if $\deg(P) \le d$, $\lvert P \rvert \le M$ on $K$, and $c + [-1, 1]
w \subseteq K$, then $\sqrt{1 - t^2}\,\lvert \langle \nabla P(c + t w), w \rangle \rvert \le d M$ on
$[-1, 1]$. -/
theorem sqrt_mul_abs_inner_euclideanGrad_le_on_chord {d : ℕ} {M : ℝ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ d) {K : Set (EuclideanSpace ℝ σ)}
    (hM : ∀ y ∈ K, |eval y P| ≤ M) {c w : EuclideanSpace ℝ σ}
    (hchord : ∀ s ∈ Set.Icc (-1 : ℝ) 1, c + s • w ∈ K) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (1 - t ^ 2) * |⟪P.euclideanGrad (c + t • w), w⟫| ≤ d * M := by
  rw [← eval_derivative_lineRestriction_euclidean P c w t]
  exact Polynomial.sqrt_one_sub_sq_mul_abs_deriv_le ((natDegree_lineRestriction_le P c w).trans hP)
    (fun s hs ↦ by rw [eval_aeval_C_add_C_mul_X]; exact hM _ (hchord s hs)) ht

/-- **Symmetric Segment Bernstein Bound**: if $K \subseteq E_\sigma$ is convex, $P$ has total
degree at most $d$ with $\lvert P \rvert \le M$ on $K$, and $x \pm r v \in K$ for $r > 0$, then
$\lvert \langle \nabla P(x), v \rangle \rvert \le d M / r$. -/
theorem abs_inner_euclideanGrad_le_of_symm_segment {d : ℕ} {M r : ℝ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ d) {K : Set (EuclideanSpace ℝ σ)} (hK : Convex ℝ K)
    (hM : ∀ y ∈ K, |eval y P| ≤ M) {x v : EuclideanSpace ℝ σ}
    (hr : 0 < r) (hpos : x + r • v ∈ K) (hneg : x - r • v ∈ K) :
    |⟪P.euclideanGrad x, v⟫| ≤ d * M / r := by
  have hchord : ∀ s ∈ Set.Icc (-1 : ℝ) 1, x + s • (r • v) ∈ K := fun s hs ↦ by
    have hcomb : ((1 + s) / 2) • (x + r • v) + ((1 - s) / 2) • (x - r • v) = x + s • (r • v) := by
      ext i; simp; ring
    exact hcomb ▸ hK hpos hneg (by linarith [hs.1]) (by linarith [hs.2]) (by ring)
  have h0 := sqrt_mul_abs_inner_euclideanGrad_le_on_chord hP hM hchord
    (t := 0) ⟨by norm_num, by norm_num⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one,
    one_mul, zero_smul, add_zero, inner_smul_right, abs_mul, abs_of_pos hr] at h0
  rwa [le_div_iff₀ hr, mul_comm]

/-- **Centrally Symmetric Convex-Body Origin Bound** (Wilhelmsen): if $K \subseteq E_\sigma$ is
convex and centrally symmetric ($-K \subseteq K$), and $\lvert P \rvert \le M$ on $K$ with
$\deg(P) \le d$, then $\lvert \langle \nabla P(0), v \rangle \rvert \le d M$ for all $v \in K$. -/
theorem abs_inner_euclideanGrad_zero_le_of_symm {d : ℕ} {M : ℝ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ d) {K : Set (EuclideanSpace ℝ σ)} (hK : Convex ℝ K)
    (hsym : ∀ y ∈ K, -y ∈ K) (hM : ∀ y ∈ K, |eval y P| ≤ M)
    {v : EuclideanSpace ℝ σ} (hv : v ∈ K) :
    |⟪P.euclideanGrad 0, v⟫| ≤ d * M := by
  simpa using abs_inner_euclideanGrad_le_of_symm_segment hP hK hM one_pos
    (x := 0) (by simpa using hv) (by simpa using hsym v hv)

/-! #### (2) Interior and tangential Bernstein inequalities on the Euclidean unit ball -/

/-- **Tangential Bernstein Inequality on the Unit Ball**: if $\deg(P) \le d$ and $\lvert P \rvert
\le M$ on $\overline{B}(0, 1)$, then $\lvert \langle \nabla P(x), u \rangle \rvert \le d M$ for all
$x \in \overline{B}(0, 1)$ and unit vectors $u \perp x$. -/
theorem abs_inner_euclideanGrad_le_of_orthogonal_closedBall {d : ℕ} {M : ℝ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ d)
    (hM : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1, |eval y P| ≤ M)
    {x u : EuclideanSpace ℝ σ} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1)
    (hu : ‖u‖ = 1) (hxu : ⟪x, u⟫ = 0) :
    |⟪P.euclideanGrad x, u⟫| ≤ d * M := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  let γ : ℝ → EuclideanSpace ℝ σ := fun θ ↦ Real.cos θ • x + Real.sin θ • u
  have hγ_ball (θ : ℝ) : γ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖γ θ‖ ^ 2 ≤ 1 := by
      dsimp [γ]; rw [norm_sq_smul_add_smul_of_inner_eq_zero hxu, hu]
      have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]
    nlinarith [norm_nonneg (γ θ)]
  have hγ0 : γ 0 = x := by simp [γ]
  have hdγ : HasDerivAt γ u 0 :=
    ((((Real.hasDerivAt_cos 0).smul_const x).add
      ((Real.hasDerivAt_sin 0).smul_const u)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  have hdP := ((P.hasFDerivAt_eval (EuclideanSpace.equiv σ ℝ (γ 0))).comp (γ 0)
    (EuclideanSpace.equiv σ ℝ).hasFDerivAt).differentiableAt.hasFDerivAt
  have hdf : HasDerivAt (fun θ ↦ eval (γ θ) P) ⟪P.euclideanGrad x, u⟫ 0 := by
    rw [inner_euclideanGrad_eq_fderiv, ← hγ0]
    exact (HasFDerivAt.comp_hasDerivAt 0 hdP hdγ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hbern := Real.abs_deriv_le_of_isTrigPolyDegLE (isTrigPolyDegLE_eval_cos_sin hP x u)
    (fun θ ↦ hM (γ θ) (hγ_ball θ)) 0
  rwa [hdf.deriv] at hbern

/-- **Global Weighted Bernstein Inequality on the Unit Ball**: if $\deg(P) \le d$ and $\lvert P
\rvert \le M$ on $\overline{B}(0, 1)$, then $\sqrt{1 - \lVert x \rVert_2^2}\,\lvert \langle \nabla
P(x), v \rangle \rvert \le d M \lVert v \rVert_2$ for all $x \in \overline{B}(0, 1)$ and $v$. -/
theorem sqrt_one_sub_norm_sq_mul_abs_inner_euclideanGrad_le {d : ℕ} {M : ℝ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ d)
    (hM : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1, |eval y P| ≤ M)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1)
    (v : EuclideanSpace ℝ σ) :
    Real.sqrt (1 - ‖x‖ ^ 2) * |⟪P.euclideanGrad x, v⟫| ≤ d * M * ‖v‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg (eval 0 P)).trans (hM 0 (by simp))
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  by_cases hv0 : v = 0; · simp [hv0]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  rcases eq_or_lt_of_le hx with hx_eq | hx_lt
  · rw [hx_eq, one_pow, sub_self, Real.sqrt_zero, zero_mul]; positivity
  let u : EuclideanSpace ℝ σ := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  let s : ℝ := ⟪x, u⟫
  let y : EuclideanSpace ℝ σ := x - s • u
  have hyu : ⟪y, u⟫ = 0 := by simp [y, s, inner_sub_left, real_inner_smul_left, hu]
  have hpythag : ‖x‖ ^ 2 = ‖y‖ ^ 2 + s ^ 2 := by
    conv_lhs => rw [show x = y + s • u by simp [y], ← one_smul ℝ y]
    rw [norm_sq_smul_add_smul_of_inner_eq_zero hyu, hu]; ring
  have hx2_lt : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hy2_lt : ‖y‖ ^ 2 < 1 := by nlinarith [sq_nonneg s]
  let r : ℝ := Real.sqrt (1 - ‖y‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt (by linarith)
  have hchord : ∀ t ∈ Set.Icc (-1 : ℝ) 1, y + t • (r • u) ∈ Metric.closedBall 0 1 := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_t : ‖y + t • (r • u)‖ ^ 2 ≤ 1 := by
      conv_lhs => rw [← one_smul ℝ y, smul_smul]
      rw [norm_sq_smul_add_smul_of_inner_eq_zero hyu, hu, one_pow, one_mul, mul_one, mul_pow, hr_sq]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith [sq_nonneg ‖y‖]
    nlinarith [norm_nonneg (y + t • (r • u))]
  let t₀ : ℝ := s / r
  have ht₀_mem : t₀ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, le_div_iff₀ hr_pos, div_le_iff₀ hr_pos]
    have habs : |s| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr_pos.le]; exact Real.sqrt_le_sqrt (by linarith)
    exact ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have hbern_u := sqrt_mul_abs_inner_euclideanGrad_le_on_chord hP hM hchord ht₀_mem
  rw [show y + t₀ • (r • u) = x by simp [t₀, y, smul_smul, div_mul_cancel₀ s hr_pos.ne'],
    inner_smul_right, abs_mul, abs_of_pos hr_pos] at hbern_u
  have hsqrt_rel : Real.sqrt (1 - t₀ ^ 2) * r = Real.sqrt (1 - ‖x‖ ^ 2) := by
    rw [← Real.sqrt_sq hr_pos.le, ← Real.sqrt_mul (by nlinarith [ht₀_mem.1, ht₀_mem.2])]
    congr 1; dsimp [t₀]
    rw [show (1 - (s / r) ^ 2) * r ^ 2 = r ^ 2 - s ^ 2 by field_simp [hr_pos.ne'], hr_sq, hpythag]
    ring
  have hu_bound : Real.sqrt (1 - ‖x‖ ^ 2) * |⟪P.euclideanGrad x, u⟫| ≤ d * M := by
    linarith [show Real.sqrt (1 - ‖x‖ ^ 2) * |⟪P.euclideanGrad x, u⟫| =
      Real.sqrt (1 - t₀ ^ 2) * (r * |⟪P.euclideanGrad x, u⟫|) by rw [← hsqrt_rel]; ring]
  conv_lhs => rw [show v = ‖v‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']]
  rw [inner_smul_right, abs_mul, abs_of_pos hv_pos]
  exact (mul_le_mul_of_nonneg_right hu_bound hv_pos.le).trans_eq' (by ring)

/-- **Global Weighted Gradient Bernstein Inequality on the Unit Ball**: if $\deg(P) \le d$ and
$\lvert P \rvert \le M$ on $\overline{B}(0, 1)$, then $\sqrt{1 - \lVert x \rVert_2^2}\,\lVert
\nabla P(x) \rVert_2 \le d M$ on $\overline{B}(0, 1)$. -/
theorem sqrt_one_sub_norm_sq_mul_norm_euclideanGrad_le {d : ℕ} {M : ℝ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ d)
    (hM : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1, |eval y P| ≤ M)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1) :
    Real.sqrt (1 - ‖x‖ ^ 2) * ‖P.euclideanGrad x‖ ≤ d * M := by
  by_cases hg : P.euclideanGrad x = 0
  · have hM0 : 0 ≤ M := (abs_nonneg (eval 0 P)).trans (hM 0 (by simp))
    rw [hg, norm_zero, mul_zero]; positivity
  · have h := sqrt_one_sub_norm_sq_mul_abs_inner_euclideanGrad_le hP hM hx (P.euclideanGrad x)
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
    exact le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using h) (norm_pos_iff.mpr hg)

/-! #### (3) Kellogg–Sarantopoulos Markov inequality on Euclidean balls -/

/-- **Kellogg–Sarantopoulos Directional Markov Inequality on the Unit Ball**: if $\deg(P) \le d$ and
$\lvert P \rvert \le M$ on $\overline{B}(0, 1)$, then $\lvert \langle \nabla P(x), v \rangle \rvert
\le d^2 M \lVert v \rVert_2$ on $\overline{B}(0, 1)$. -/
theorem abs_inner_euclideanGrad_le_closedBall {d : ℕ} {M : ℝ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ d)
    (hM : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1, |eval y P| ≤ M)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1)
    (v : EuclideanSpace ℝ σ) :
    |⟪P.euclideanGrad x, v⟫| ≤ (d : ℝ) ^ 2 * M * ‖v‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP), euclideanGrad_C]; simp
  by_cases hv0 : v = 0; · simp [hv0]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : EuclideanSpace ℝ σ := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  let Q : MvPolynomial σ ℝ := ∑ i : σ, C (u i) * pderiv i P
  have hQ_deg : Q.totalDegree ≤ d - 1 := totalDegree_finsetSum_le fun i _ ↦
    (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pderiv_le i P).trans (Nat.sub_le_sub_right hP 1))
  have hQ_eval (y : EuclideanSpace ℝ σ) : eval y Q = ⟪P.euclideanGrad y, u⟫ := by
    rw [eval_sum, PiLp.inner_apply]; exact sum_congr rfl fun _ _ ↦ by simp
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  let e : EuclideanSpace ℝ σ := if x = 0 then u else ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by by_cases hx0 : x = 0 <;> simp [e, hx0, hu, norm_smul]
  let R : ℝ[X] := aeval (fun i ↦ Polynomial.C ((0 : EuclideanSpace ℝ σ) i) +
    Polynomial.C (e i) * Polynomial.X) Q
  have hR_eval (s : ℝ) : R.eval s = eval (s • e : EuclideanSpace ℝ σ) Q :=
    (eval_aeval_C_add_C_mul_X Q _ _ s).trans (congrArg (fun p ↦ eval p Q) (by ext i; simp))
  have hR_weighted : ∀ s ∈ Set.Icc (-1 : ℝ) 1, Real.sqrt (1 - s ^ 2) * |R.eval s| ≤ d * M :=
    fun s hs ↦ by
      have hse : s • e ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1 := by
        simp [Metric.mem_closedBall, norm_smul, he, abs_le.mpr hs]
      rw [hR_eval s, show s ^ 2 = ‖s • e‖ ^ 2 by simp [norm_smul, he], hQ_eval]
      simpa [hu] using sqrt_one_sub_norm_sq_mul_abs_inner_euclideanGrad_le hP hM hse u
  have hschur := Polynomial.abs_eval_le_of_sqrt_one_sub_sq_mul_le
    ((natDegree_lineRestriction_le Q 0 e).trans hQ_deg) hR_weighted
    ⟨by linarith [norm_nonneg x], hx⟩
  rw [hR_eval ‖x‖, show ‖x‖ • e = x by by_cases hx0 : x = 0 <;> simp [e, hx0, smul_smul], hQ_eval,
    show ((d - 1 : ℕ) : ℝ) + 1 = d by exact_mod_cast Nat.sub_add_cancel hd] at hschur
  conv_lhs => rw [show v = ‖v‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']]
  rw [inner_smul_right, abs_mul, abs_of_pos hv_pos, mul_comm ‖v‖]
  exact (mul_le_mul_of_nonneg_right hschur hv_pos.le).trans_eq (by ring)

/-- **Kellogg–Sarantopoulos Gradient Markov Inequality on the Unit Ball**: if $P$ has total degree
at most $d$ and $\lvert P(y) \rvert \le M$ on $\overline{B}(0, 1)$, then
$\lVert \nabla P(x) \rVert_2 \le d^2 M$ for all $x \in \overline{B}(0, 1)$. -/
theorem norm_euclideanGrad_le_closedBall_one {d : ℕ} {M : ℝ} {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ d)
    (hM : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1, |eval y P| ≤ M)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1) :
    ‖P.euclideanGrad x‖ ≤ (d : ℝ) ^ 2 * M := by
  by_cases hg : P.euclideanGrad x = 0
  · have hM0 : 0 ≤ M := (abs_nonneg (eval 0 P)).trans (hM 0 (by simp))
    rw [hg, norm_zero]; positivity
  · refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hg)
    simpa [real_inner_self_eq_norm_sq, sq] using
      abs_inner_euclideanGrad_le_closedBall hP hM hx (P.euclideanGrad x)

/-- **Kellogg–Sarantopoulos Gradient Markov Inequality on $\overline{B}(x_0, R)$**: for $R > 0$, if
$P$ has total degree at most $d$ and $\lvert P(y) \rvert \le M$ on $\overline{B}(x_0, R)$, then
$\lVert \nabla P(x) \rVert_2 \le d^2 M / R$ for all $x \in \overline{B}(x_0, R)$. -/
theorem norm_euclideanGrad_le_closedBall {d : ℕ} {M R : ℝ} (hR : 0 < R) {P : MvPolynomial σ ℝ}
    (hP : P.totalDegree ≤ d) {x₀ : EuclideanSpace ℝ σ}
    (hM : ∀ y ∈ Metric.closedBall x₀ R, |eval y P| ≤ M)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ Metric.closedBall x₀ R) :
    ‖P.euclideanGrad x‖ ≤ (d : ℝ) ^ 2 * M / R := by
  let S : MvPolynomial σ ℝ := aeval (fun i ↦ C (x₀ i) + C R * X i) P
  have hS_deg : S.totalDegree ≤ d := (mem_restrictTotalDegree σ d S).mp
    (aeval_mem_restrictTotalDegree P (fun i _ ↦ (totalDegree_add _ _).trans (max_le (by simp)
      ((totalDegree_mul _ _).trans (by simp [totalDegree_C]))))
      ((mem_restrictTotalDegree σ d P).mpr hP))
  have hS_eval (z : EuclideanSpace ℝ σ) : eval z S = eval (x₀ + R • z : EuclideanSpace ℝ σ) P := by
    have hcomp := comp_aeval_apply (f := fun i ↦ C (x₀ i) + C R * X i)
      (MvPolynomial.aeval (z : σ → ℝ)) P
    simp only [aeval_eq_eval] at hcomp
    exact hcomp.trans (congrArg (fun p ↦ eval p P) (by ext i; simp))
  have hS_bound : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1, |eval z S| ≤ M :=
    fun z hz ↦ hS_eval z ▸ hM (x₀ + R • z) (by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_le_of_le_one_right hR.le hz)
  let z₀ : EuclideanSpace ℝ σ := R⁻¹ • (x - x₀)
  have hz₀_ball : z₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR]
    simpa [Metric.mem_closedBall, dist_eq_norm, mul_comm] using hx
  have hz₀_pt : x₀ + R • z₀ = x := by simp [z₀, smul_smul, mul_inv_cancel₀ hR.ne']
  have hgrad_rel : S.euclideanGrad z₀ = R • P.euclideanGrad x := ext_inner_right ℝ fun v ↦ by
    have hS0 := eval_derivative_lineRestriction_euclidean S z₀ v 0
    have hP0 := eval_derivative_lineRestriction_euclidean P x (R • v) 0
    simp only [zero_smul, add_zero] at hS0 hP0
    rw [← hS0, real_inner_smul_left, ← inner_smul_right, ← hP0]
    congr 2; apply Polynomial.funext; intro t
    rw [eval_aeval_C_add_C_mul_X, eval_aeval_C_add_C_mul_X]
    change eval (z₀ + t • v : EuclideanSpace ℝ σ) S = _; rw [hS_eval (z₀ + t • v)]
    have harg : ((x₀ + R • (z₀ + t • v) : EuclideanSpace ℝ σ) : σ → ℝ) =
        (x : σ → ℝ) + t • ((R • v : EuclideanSpace ℝ σ) : σ → ℝ) := by
      ext i
      have hx_i : x₀ i + R * z₀ i = x i := by
        simpa using congrArg (fun u : EuclideanSpace ℝ σ ↦ u i) hz₀_pt
      simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    rw [harg]
  have hmarkov_S := norm_euclideanGrad_le_closedBall_one hS_deg hS_bound hz₀_ball
  rw [hgrad_rel, norm_smul, Real.norm_of_nonneg hR.le] at hmarkov_S
  rwa [le_div_iff₀ hR, mul_comm]

/-! #### (4) Ridge Chebyshev polynomial and sharpness on $E_\sigma$ -/

/-- The ridge Chebyshev polynomial $P_{d, e}(X) = T_d\bigl(\sum_{i \in \sigma} e_i X_i\bigr)$ on
$E_\sigma$ along a vector $e \in E_\sigma$. -/
def chebyshevRidge (d : ℕ) (e : EuclideanSpace ℝ σ) : MvPolynomial σ ℝ :=
  Polynomial.aeval (∑ i, C (e i) * X i) (Polynomial.Chebyshev.T ℝ d)

/-- Definitional formula for `MvPolynomial.chebyshevRidge` via `Polynomial.aeval`. -/
theorem chebyshevRidge_def (d : ℕ) (e : EuclideanSpace ℝ σ) :
    chebyshevRidge d e = Polynomial.aeval (∑ i, C (e i) * X i) (Polynomial.Chebyshev.T ℝ d) := rfl

/-- Evaluating `MvPolynomial.chebyshevRidge d e` at $x$ yields $T_d(\langle e, x \rangle)$. -/
@[simp, grind =]
theorem eval_chebyshevRidge (d : ℕ) (e x : EuclideanSpace ℝ σ) :
    eval x (chebyshevRidge d e) = (Polynomial.Chebyshev.T ℝ d).eval ⟪e, x⟫ := by
  have hlin : eval (x : σ → ℝ) (∑ i, C (e i) * X i) = ⟪e, x⟫ := by
    rw [eval_sum, PiLp.inner_apply]; exact sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [chebyshevRidge]
  induction (Polynomial.Chebyshev.T ℝ d) using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, hlin]

/-- Upper bound $\deg(P_{d, e}) \le d$ for every $e \in E_\sigma$. -/
theorem totalDegree_chebyshevRidge_le (d : ℕ) (e : EuclideanSpace ℝ σ) :
    (chebyshevRidge d e).totalDegree ≤ d := by
  have hlin : (∑ i : σ, C (e i) * X i).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul _ _).trans (by simp [totalDegree_C])
  rw [chebyshevRidge, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    show (Polynomial.Chebyshev.T ℝ d).natDegree = d by simp]
  refine totalDegree_finsetSum_le fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  exact (totalDegree_smul_le _ _).trans ((totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left k hlin).trans (by omega)))

/-- For any nonzero vector $e \in E_\sigma$ (in particular any unit vector), the ridge Chebyshev
polynomial $P_{d, e}$ has exact total degree $d$. -/
theorem totalDegree_chebyshevRidge (d : ℕ) {e : EuclideanSpace ℝ σ} (he : e ≠ 0) :
    (chebyshevRidge d e).totalDegree = d := by
  apply le_antisymm (totalDegree_chebyshevRidge_le d e)
  have he_norm : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  let q : ℝ[X] := eval₂Hom (Polynomial.C.comp (RingHom.id ℝ))
    (fun i ↦ Polynomial.C (0 : ℝ) + Polynomial.C (e i) * Polynomial.X) (chebyshevRidge d e)
  have hq_le : q.natDegree ≤ (chebyshevRidge d e).totalDegree :=
    natDegree_eval₂_C_add_C_mul_X_le (chebyshevRidge d e) (RingHom.id ℝ)
      (fun _ : σ ↦ (0 : ℝ)) (fun i : σ ↦ e i)
  have hq_eq : q = (Polynomial.Chebyshev.T ℝ d).comp (Polynomial.C (‖e‖ ^ 2) * Polynomial.X) := by
    apply Polynomial.funext; intro t
    rw [show q = aeval (fun i ↦ Polynomial.C (0 : ℝ) + Polynomial.C (e i) * Polynomial.X)
      (chebyshevRidge d e) by simp [q, aeval_def], eval_aeval_C_add_C_mul_X,
      show (fun _ : σ ↦ (0 : ℝ)) + t • (fun i : σ ↦ e i) =
        ((t • e : EuclideanSpace ℝ σ) : σ → ℝ) by ext i; simp,
      eval_chebyshevRidge, inner_smul_right, real_inner_self_eq_norm_sq,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  have hq_deg : q.natDegree = d := by
    rw [hq_eq, Polynomial.natDegree_comp,
      Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr he_norm) Polynomial.X_ne_zero]; simp
  omega

/-- On the closed unit ball $\overline{B}(0, 1)$, for any vector $e$ with $\lVert e \rVert_2 \le 1$,
the ridge Chebyshev polynomial satisfies $\lvert P_{d, e}(x) \rvert \le 1$. -/
theorem abs_eval_chebyshevRidge_le_one (d : ℕ) {e x : EuclideanSpace ℝ σ}
    (he : ‖e‖ ≤ 1) (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1) :
    |eval x (chebyshevRidge d e)| ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx; rw [eval_chebyshevRidge]
  exact Polynomial.Chebyshev.abs_eval_T_real_le_one_on_Icc d
    (abs_le.mp ((abs_real_inner_le_norm e x).trans
      (by simpa using mul_le_mul he hx (norm_nonneg x) zero_le_one)))

/-- Formula for the Euclidean gradient of the ridge Chebyshev polynomial:
$\nabla P_{d, e}(x) = T_d'(\langle e, x \rangle)\, e$. -/
@[simp]
theorem euclideanGrad_chebyshevRidge (d : ℕ) (e x : EuclideanSpace ℝ σ) :
    (chebyshevRidge d e).euclideanGrad x =
      (Polynomial.derivative (Polynomial.Chebyshev.T ℝ d)).eval ⟪e, x⟫ • e := by
  apply ext_inner_right ℝ; intro v
  have h0 := eval_derivative_lineRestriction_euclidean (chebyshevRidge d e) x v 0
  simp only [zero_smul, add_zero] at h0; rw [← h0]
  have hq : aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X)
      (chebyshevRidge d e) = (Polynomial.Chebyshev.T ℝ d).comp
        (Polynomial.C ⟪e, x⟫ + Polynomial.C ⟪e, v⟫ * Polynomial.X) := by
    apply Polynomial.funext; intro t
    rw [eval_aeval_C_add_C_mul_X,
      show (x : σ → ℝ) + t • (v : σ → ℝ) =
        ((x + t • v : EuclideanSpace ℝ σ) : σ → ℝ) by ext i; simp,
      eval_chebyshevRidge, inner_add_right, inner_smul_right,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_X, mul_comm t]
  rw [hq, Polynomial.derivative_comp]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
    Polynomial.derivative_X, mul_one, zero_mul, zero_add, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, mul_zero,
    add_zero, real_inner_smul_left]
  ring

/-- For a unit vector $e \in E_\sigma$, the ridge Chebyshev polynomial attains the Kellogg–Markov
bound $\lVert \nabla P_{d, e}(e) \rVert_2 = d^2$ on the unit sphere. -/
theorem norm_euclideanGrad_chebyshevRidge_self (d : ℕ) {e : EuclideanSpace ℝ σ} (he : ‖e‖ = 1) :
    ‖(chebyshevRidge d e).euclideanGrad e‖ = (d : ℝ) ^ 2 := by
  rw [euclideanGrad_chebyshevRidge, show ⟪e, e⟫ = 1 by rw [real_inner_self_eq_norm_sq, he, one_pow],
    Polynomial.Chebyshev.eval_derivative_T_one, Int.cast_natCast, norm_smul, he, mul_one,
    Real.norm_of_nonneg (sq_nonneg _)]

/-- For $d \ge 1$ and a unit vector $e \in E_\sigma$, at $x_0 = \cos(\pi / (2 d))\, e \in
\overline{B}(0, 1)$, the ridge Chebyshev polynomial attains the weighted Bernstein bound
$\sqrt{1 - \lVert x_0 \rVert_2^2}\,\lVert \nabla P_{d, e}(x_0) \rVert_2 = d$. -/
theorem sqrt_mul_norm_euclideanGrad_chebyshevRidge_eq {d : ℕ} (hd : 1 ≤ d)
    {e : EuclideanSpace ℝ σ} (he : ‖e‖ = 1) :
    let x₀ := Real.cos (Real.pi / (2 * d)) • e
    Real.sqrt (1 - ‖x₀‖ ^ 2) * ‖(chebyshevRidge d e).euclideanGrad x₀‖ = d := by
  intro x₀
  rw [show ‖x₀‖ ^ 2 = Real.cos (Real.pi / (2 * d)) ^ 2 by simp [x₀, norm_smul, he],
    euclideanGrad_chebyshevRidge, show ⟪e, x₀⟫ = Real.cos (Real.pi / (2 * d)) by
      simp [x₀, inner_smul_right, he], norm_smul, he, mul_one, Real.norm_eq_abs]
  exact Polynomial.Chebyshev.sqrt_one_sub_sq_mul_abs_deriv_T_cos hd

end Multivariate

/-! #### Explicit 2D separating witness (`Fin 2`, $d = 2$) -/

/-- Explicit polynomial expansion $P_{2, e_0}(X_0, X_1) = 2 X_0^2 - 1$ on $\mathbb{R}^2$ for
$e_0 = (1, 0)$. -/
theorem chebyshevRidge_fin_two_deg_two_eq :
    chebyshevRidge 2 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      2 * X (0 : Fin 2) ^ 2 - 1 := by
  rw [chebyshevRidge_def, show (∑ i : Fin 2, C ((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) i) *
      X i : MvPolynomial (Fin 2) ℝ) = X 0 by rw [Fin.sum_univ_two]; simp,
    show Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ) = 2 * Polynomial.X ^ 2 - 1 from
      Polynomial.Chebyshev.T_two ℝ]
  simp only [map_sub, map_mul, map_ofNat, map_pow, Polynomial.aeval_X, map_one]

/-- Separating witness on $\mathbb{R}^2$ (`Fin 2`, $d = 2$, $e_0 = (1, 0)$): $P_{2, e_0} = 2 X_0^2
- 1$ has degree $2$ and supremum $1$ on $\overline{B}(0, 1)$, with gradient norms $0$ at $0$, $2$
at $\frac{1}{2} e_0$, and $4 > 2$ at $e_0$, separating the $d^2$ boundary Markov growth from $d$. -/
theorem chebyshevRidge_fin_two_deg_two_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let P : MvPolynomial (Fin 2) ℝ := chebyshevRidge 2 e₀
    P.totalDegree = 2 ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, |eval x P| ≤ 1) ∧
      eval e₀ P = 1 ∧
      ‖P.euclideanGrad 0‖ = 0 ∧
      ‖P.euclideanGrad ((1 / 2 : ℝ) • e₀)‖ = 2 ∧
      ‖P.euclideanGrad e₀‖ = 4 := by
  intro e₀ P
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hee₀ : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have hderiv_T2 : Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)) =
      4 * Polynomial.X := by
    rw [Polynomial.Chebyshev.T_derivative_eq_U, show ((2 : ℕ) : ℤ) - 1 = 1 by rfl,
      Polynomial.Chebyshev.U_one]; push_cast; ring
  refine ⟨totalDegree_chebyshevRidge 2 (norm_ne_zero_iff.mp (he₀.trans_ne one_ne_zero)),
    fun x hx ↦ abs_eval_chebyshevRidge_le_one 2 he₀.le hx,
    by rw [eval_chebyshevRidge, hee₀, Polynomial.Chebyshev.T_eval_one],
    by rw [euclideanGrad_chebyshevRidge, inner_zero_right, hderiv_T2]; simp,
    by rw [euclideanGrad_chebyshevRidge, inner_smul_right, hee₀, mul_one, hderiv_T2]
       norm_num [norm_smul, he₀],
    (norm_euclideanGrad_chebyshevRidge_self 2 he₀).trans (by norm_num)⟩

end MvPolynomial

namespace TauCeti

/-- Kellogg–Sarantopoulos Markov inequality on `TauCeti.polynomialsDegLE`: if $f$ has degree $\le d$
and $\lvert f \rvert \le M$ on $\overline{B}(0, 1)$, then $\lVert \nabla f(x) \rVert_2 \le d^2 M$ on
$\overline{B}(0, 1)$. -/
theorem norm_gradient_le_of_mem_polynomialsDegLE {σ : Type*} [Fintype σ] {d : ℕ} {M : ℝ}
    {f : EuclideanSpace ℝ σ → ℝ} (hf : f ∈ polynomialsDegLE σ d)
    (hM : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1, |f y| ≤ M)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ σ) 1) :
    ‖∇ f x‖ ≤ (d : ℝ) ^ 2 * M := by
  obtain ⟨P, hP_deg, rfl⟩ := (mem_polynomialsDegLE_iff σ).mp hf
  have hfeq : (polynomialEvalₗ σ P : EuclideanSpace ℝ σ → ℝ) =
      fun y : EuclideanSpace ℝ σ ↦ MvPolynomial.eval y P := funext (polynomialEvalₗ_apply σ P)
  rw [hfeq] at hM ⊢
  rw [MvPolynomial.gradient_eval_euclidean_eq_euclideanGrad]
  exact MvPolynomial.norm_euclideanGrad_le_closedBall_one hP_deg hM hx

end TauCeti
end
end
