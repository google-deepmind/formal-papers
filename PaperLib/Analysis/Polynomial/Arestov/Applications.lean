module

public import PaperLib.Analysis.Polynomial.Arestov.IntegralInequality
public import PaperLib.Analysis.Polynomial.RahmanOperator

import Mathlib.Analysis.Complex.Polynomial.GaussLucas

/-!
# Applications of Arestov's Integral Inequality

This module derives the principal operator and derivative inequalities from Arestov's integral
inequality (`PaperLib.Analysis.Polynomial.Arestov.IntegralInequality`):

1. **Arestov's $H^q$ Bernstein–Zygmund derivative inequality ($0 \le q < \infty$)**: the
   multiplier $\gamma_k = k$ is closed-disk admissible via Gauss–Lucas with
   `multiplierNormConst n (fun k ↦ (k : ℂ)) = n`, yielding
   `p.derivative.circleHardyNorm q ≤ n * p.circleHardyNorm q` for all $p$ of degree at most $n$
   and all $0 \le q < \infty$.
2. **Rahman $\mathcal{B}_n$ differential operators on $H^q(\mathbb{T})$ ($0 \le q < \infty$)**:
   every `B : RahmanOperator n` induces an admissible degree-$n$ multiplier `B.coeffMultiplier`
   with boundary norm constant `‖B.charPoly.eval ((n : ℂ) / 2)‖`, giving
   `(B p).circleHardyNorm q ≤ ‖B.charPoly.eval ((n : ℂ) / 2)‖ * p.circleHardyNorm q` for all
   $p$ of degree at most $n$ and all $0 \le q < \infty$.
3. **Exterior nonvanishing admissibility criterion and sharpness counterexample**: a general
   criterion `Polynomial.isAdmissibleMultiplier_of_nonvanishing_ball` for exterior root
   confinement, plus the explicit witness
   `Polynomial.exists_not_isAdmissibleMultiplier_circleHardyNorm_gt` showing failure of the $H^q$
   contraction bound when admissibility is violated.

## Main declarations

- `Polynomial.multiplierNormConst_natCast_eq`, `Polynomial.multiplierOp_natCast_eq`,
  `Polynomial.isAdmissibleMultiplier_natCast`, `Polynomial.circleHardyNorm_derivative_le`.
- `Polynomial.RahmanOperator.coeffMultiplier`, `Polynomial.RahmanOperator.coeffMultiplier_def`,
  `Polynomial.RahmanOperator.coeffMultiplier_zero`,
  `Polynomial.RahmanOperator.coeffMultiplier_self`,
  `Polynomial.RahmanOperator.coeff_apply_eq_coeffMultiplier`,
  `Polynomial.RahmanOperator.norm_c₀_le_norm_eval_charPoly_half`,
  `Polynomial.multiplierNormConst_rahmanOperator`,
  `Polynomial.multiplierOp_rahmanOperator_eq`,
  `Polynomial.isAdmissibleMultiplier_rahmanOperator`,
  `Polynomial.circleHardyNorm_rahmanOperator_le`.
- `Polynomial.isAdmissibleMultiplier_of_nonvanishing_ball`,
  `Polynomial.exists_not_isAdmissibleMultiplier_circleHardyNorm_gt`.

## References

* Nisar. A. Rather, Suhail Gulzar, K. A. Thakur, *Zygmund-type inequalities for an operator
  preserving inequalities between polynomials*, arXiv:1304.0444 (2013) (source licensed under
  CC-PDDC).
-/

public section

noncomputable section

open scoped Polynomial Real Topology

namespace Polynomial

/-! ### Arestov's $H^q$ Bernstein–Zygmund Derivative Inequality -/

/-- For the derivative multiplier sequence $\gamma_k = k$, Arestov's boundary constant equals
$\max(|0|, |n|) = n$. -/
@[simp, grind =]
theorem multiplierNormConst_natCast_eq (n : ℕ) :
    multiplierNormConst n (fun k : ℕ ↦ (k : ℂ)) = (n : ℝ) := by
  simp [multiplierNormConst_def]

/-- On polynomials of degree at most $n$, `multiplierOp n (fun k ↦ (k : ℂ))` acts as
$p \mapsto X p'$. -/
theorem multiplierOp_natCast_eq {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    multiplierOp n (fun k : ℕ ↦ (k : ℂ)) p = X * p.derivative := by
  ext k
  rw [coeff_multiplierOp]
  rcases k with _ | j
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    by_cases hj : j + 1 ≤ n
    · simp [hj, mul_comm]
    · have hgt : p.natDegree < j + 1 := lt_of_le_of_lt hp (by omega)
      simp [hj, coeff_eq_zero_of_natDegree_lt hgt]

/-- The derivative multiplier sequence $\gamma_k = k$ is admissible in Arestov's sense: for $n = 0$
it vanishes on $\{0\}$, and for $n \ge 1$ it preserves root confinement to $\{|z| \le 1\}$ by the
Gauss–Lucas theorem. -/
theorem isAdmissibleMultiplier_natCast (n : ℕ) :
    IsAdmissibleMultiplier n (fun k : ℕ ↦ (k : ℂ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left
    intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp
  · right; left
    intro p hp_deg hp_roots z hz
    have hp_nat : p.natDegree = n := natDegree_eq_of_degree_eq_some hp_deg
    have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp_deg
    have h0 : 0 < p.degree := by rw [hp_deg]; exact Nat.cast_pos.mpr hn
    rw [multiplierOp_natCast_eq hp_nat.le, IsRoot.def, eval_mul, eval_X, mul_eq_zero] at hz
    rcases hz with hzX | hzd
    · simp [hzX]
    · have hz_cm : z ∈ convexHull ℝ (p.roots.toFinset : Set ℂ) := by
        rw [eq_centerMass_of_eval_derivative_eq_zero h0 hzd]
        exact Finset.centerMass_mem_convexHull _
          (fun w _ ↦ derivRootWeight_nonneg p z w) (sum_derivRootWeight_pos h0 z)
          fun _ hw ↦ hw
      have hsub : (p.roots.toFinset : Set ℂ) ⊆ Metric.closedBall (0 : ℂ) 1 := by
        intro w hw
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hp_roots w ((mem_roots hp0).mp (Multiset.mem_toFinset.mp hw))
      have hball : z ∈ Metric.closedBall (0 : ℂ) 1 :=
        (convexHull_min hsub (convex_closedBall (0 : ℂ) 1)) hz_cm
      simpa [Metric.mem_closedBall, dist_zero_right] using hball

private lemma circleLpNorm_X_mul (p : ℂ[X]) (q : ℝ) :
    (X * p).circleLpNorm q = p.circleLpNorm q := by
  simp only [circleLpNorm_def]
  congr 1
  rw [Real.circleAverage_def, Real.circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hcm : ‖circleMap 0 1 θ‖ = 1 := by
    rw [norm_circleMap_zero, abs_one]
  simp [eval_mul, eval_X, hcm]

/-- **Arestov's $H^q$ Bernstein–Zygmund derivative inequality ($0 \le q < \infty$)**: for every
$p \in \mathbb{C}[X]$ of degree at most $n$ and every real exponent $q \ge 0$,
$\|p'\|_{H^q(\mathbb{T})} \le n \|p\|_{H^q(\mathbb{T})}$. -/
theorem circleHardyNorm_derivative_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    {q : ℝ} (hq : 0 ≤ q) :
    p.derivative.circleHardyNorm q ≤ (n : ℝ) * p.circleHardyNorm q := by
  have hX : p.derivative.circleHardyNorm q = (X * p.derivative).circleHardyNorm q := by
    rcases eq_or_lt_of_le hq with rfl | hq_pos
    · have hmX : (X : ℂ[X]).mahlerMeasure = 1 := by
        rw [← circleHardyNorm_zero_exp, circleHardyNorm_X]
      rw [circleHardyNorm_zero_exp, circleHardyNorm_zero_exp, mahlerMeasure_mul, hmX, one_mul]
    · simp only [circleHardyNorm_of_pos _ hq_pos, circleLpNorm_X_mul]
  rw [hX, ← multiplierOp_natCast_eq hp]
  have hle := circleHardyNorm_multiplierOp_le (isAdmissibleMultiplier_natCast n) hp hq
  simpa [multiplierNormConst_natCast_eq] using hle

/-! ### Rahman Differential Operators on $H^q(\mathbb{T})$ ($0 \le q < \infty$) -/

/-- The monomial multiplier sequence of a Rahman operator `B : RahmanOperator n`:
$\mu_k = c_0 + \frac{c_1 n}{2} k + \frac{c_2 (n / 2)^2}{2} k(k - 1)$. -/
def RahmanOperator.coeffMultiplier {n : ℕ} (B : RahmanOperator n) (k : ℕ) : ℂ :=
  B.c₀ + (B.c₁ * (n : ℂ) / 2) * (k : ℂ) +
    (B.c₂ * ((n : ℂ) / 2) ^ 2 / 2) * (((k * (k - 1) : ℕ) : ℂ))

/-- Unfolding equation for `Polynomial.RahmanOperator.coeffMultiplier`. -/
theorem RahmanOperator.coeffMultiplier_def {n : ℕ} (B : RahmanOperator n) (k : ℕ) :
    B.coeffMultiplier k =
      B.c₀ + (B.c₁ * (n : ℂ) / 2) * (k : ℂ) +
        (B.c₂ * ((n : ℂ) / 2) ^ 2 / 2) * (((k * (k - 1) : ℕ) : ℂ)) := by rfl

/-- At `k = 0`, `B.coeffMultiplier 0` equals `B.c₀`. -/
@[simp, grind =]
theorem RahmanOperator.coeffMultiplier_zero {n : ℕ} (B : RahmanOperator n) :
    B.coeffMultiplier 0 = B.c₀ := by
  simp [RahmanOperator.coeffMultiplier_def]

/-- At `k = n`, `B.coeffMultiplier n` equals the leading eigenvalue
`B.charPoly.eval ((n : ℂ) / 2)`. -/
@[simp, grind =]
theorem RahmanOperator.coeffMultiplier_self {n : ℕ} (B : RahmanOperator n) :
    B.coeffMultiplier n = B.charPoly.eval ((n : ℂ) / 2) := by
  rw [RahmanOperator.coeffMultiplier_def, B.eval_charPoly]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Monomial coefficient action of `B : RahmanOperator n` expressed via `B.coeffMultiplier`. -/
theorem RahmanOperator.coeff_apply_eq_coeffMultiplier {n : ℕ} (B : RahmanOperator n) (p : ℂ[X])
    (k : ℕ) : (B p).coeff k = B.coeffMultiplier k * p.coeff k :=
  B.coeff_apply p k

/-- Boundary domination `‖B.c₀‖ ≤ ‖B.charPoly.eval ((n : ℂ) / 2)‖` for every
`B : RahmanOperator n`, obtained by applying conjugate-reciprocal exterior comparison to `1`. -/
theorem RahmanOperator.norm_c₀_le_norm_eval_charPoly_half {n : ℕ} (B : RahmanOperator n) :
    ‖B.c₀‖ ≤ ‖B.charPoly.eval ((n : ℂ) / 2)‖ := by
  have h1 := B.norm_eval_apply_le_norm_eval_apply_conjReverse (p := (1 : ℂ[X]))
    (by simp) (fun _ _ ↦ by simp) (z := 1) (by simp)
  simpa [conjReverse_one] using h1

/-- For every `B : RahmanOperator n`, Arestov's boundary norm constant equals
`‖B.charPoly.eval ((n : ℂ) / 2)‖`. -/
@[simp, grind =]
theorem multiplierNormConst_rahmanOperator {n : ℕ} (B : RahmanOperator n) :
    multiplierNormConst n B.coeffMultiplier = ‖B.charPoly.eval ((n : ℂ) / 2)‖ := by
  rw [multiplierNormConst_def, B.coeffMultiplier_zero, B.coeffMultiplier_self]
  exact max_eq_right B.norm_c₀_le_norm_eval_charPoly_half

/-- On polynomials of degree at most $n$, `multiplierOp n B.coeffMultiplier` coincides with `B`. -/
theorem multiplierOp_rahmanOperator_eq {n : ℕ} (B : RahmanOperator n) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) : multiplierOp n B.coeffMultiplier p = B p := by
  ext k
  rw [coeff_multiplierOp, B.coeff_apply_eq_coeffMultiplier]
  by_cases hk : k ≤ n
  · simp [hk]
  · have hp_gt : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
    simp [hk, hp_gt]

/-- Every operator `B : RahmanOperator n` induces an admissible multiplier in Arestov's sense. -/
theorem isAdmissibleMultiplier_rahmanOperator {n : ℕ} (B : RahmanOperator n) :
    IsAdmissibleMultiplier n B.coeffMultiplier := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hc₀ : B.c₀ = 0
    · left
      intro k hk
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      simp [hc₀]
    · right; left
      intro p hp_deg _ z hz
      have hp_nat : p.natDegree = 0 := natDegree_eq_of_degree_eq_some hp_deg
      have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp_deg
      have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp_nat
      have hpc0 : p.coeff 0 ≠ 0 := fun h ↦ hp0 (by rw [hpC, h, C_0])
      rw [multiplierOp_rahmanOperator_eq B hp_nat.le] at hz
      conv_lhs at hz => rw [hpC]
      rw [IsRoot.def, B.apply_C, eval_C] at hz
      exact absurd hz (mul_ne_zero hc₀ hpc0)
  · right; left
    intro p hp_deg hp_roots z hz
    have hp_nat : p.natDegree = n := natDegree_eq_of_degree_eq_some hp_deg
    rw [multiplierOp_rahmanOperator_eq B hp_nat.le] at hz
    exact B.norm_le_of_eval_apply_eq_zero hn hp_deg hp_roots hz

/-- **$H^q(\mathbb{T})$ norm contraction for Rahman $\mathcal{B}_n$ operators**
($0 \le q < \infty$): for every `B : RahmanOperator n`, polynomial `p` of degree at most `n`, and
real exponent `q ≥ 0`,
`‖B p‖_{H^q(\mathbb{T})} ≤ ‖B.charPoly.eval (n / 2)‖ * ‖p‖_{H^q(\mathbb{T})}`. -/
theorem circleHardyNorm_rahmanOperator_le {n : ℕ} (B : RahmanOperator n) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) {q : ℝ} (hq : 0 ≤ q) :
    (B p).circleHardyNorm q ≤ ‖B.charPoly.eval ((n : ℂ) / 2)‖ * p.circleHardyNorm q := by
  rw [← multiplierOp_rahmanOperator_eq B hp]
  have hle := circleHardyNorm_multiplierOp_le (isAdmissibleMultiplier_rahmanOperator B) hp hq
  simpa [multiplierNormConst_rahmanOperator] using hle

/-! ### Exterior Nonvanishing Criterion and Sharpness Counterexample -/

/-- Any multiplier sequence `γ : ℕ → ℂ` for which `multiplierOp n γ p` never vanishes on the open
unit disk `{‖z‖ < 1}` whenever `p.degree = n` has no zeros in `{‖z‖ < 1}` satisfies
`IsAdmissibleMultiplier n γ`. -/
theorem isAdmissibleMultiplier_of_nonvanishing_ball {n : ℕ} {γ : ℕ → ℂ}
    (h : ∀ p : ℂ[X], p.degree = n → (∀ z : ℂ, ‖z‖ < 1 → p.eval z ≠ 0) →
      ∀ z : ℂ, ‖z‖ < 1 → (multiplierOp n γ p).eval z ≠ 0) :
    IsAdmissibleMultiplier n γ := by
  right; right
  intro p hp_deg hp_roots z hz
  by_contra! hz_lt
  refine h p hp_deg (fun w hw_lt hw0 ↦ ?_) z hz_lt (by simpa [IsRoot.def] using hz)
  exact hw_lt.not_ge (hp_roots w hw0)

/-- **Sharpness counterexample**: for every degree $n \ge 2$ and exponent $q \ge 0$, there exist
a non-admissible multiplier $\gamma$ and a polynomial $p$ of degree at most $n$ that strictly
violate Arestov's $H^q$ contraction bound. -/
theorem exists_not_isAdmissibleMultiplier_circleHardyNorm_gt {n : ℕ} (hn : 2 ≤ n)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ γ : ℕ → ℂ, ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ¬ IsAdmissibleMultiplier n γ ∧
      multiplierNormConst n γ * p.circleHardyNorm q <
        (multiplierOp n γ p).circleHardyNorm q := by
  let γ : ℕ → ℂ := fun k ↦ if k = 1 then 4 else if k = 0 then 1 else 0
  let p : ℂ[X] := X
  have hp_deg : p.natDegree ≤ n := by
    rw [natDegree_X]
    omega
  have hγ_const : multiplierNormConst n γ = 1 := by
    rw [multiplierNormConst_def]
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    simp [γ, hn0, hn1]
  have hmp : multiplierOp n γ p = (4 : ℂ) • X := by
    ext k
    rw [coeff_multiplierOp, AddMonoidAlgebra.coeff_smul_apply]
    rcases k with _ | _ | k
    · simp [γ, p]
    · simp [γ, p, show 1 ≤ n by omega]
    · by_cases hk : k + 2 ≤ n <;> simp [γ, p, hk, coeff_X]
  have hlt : multiplierNormConst n γ * p.circleHardyNorm q <
      (multiplierOp n γ p).circleHardyNorm q := by
    rw [hγ_const, hmp, circleHardyNorm_smul, show p = (X : ℂ[X]) from rfl,
      circleHardyNorm_X, mul_one, mul_one, Complex.norm_ofNat]
    norm_num
  refine ⟨γ, p, hp_deg, fun hadm ↦ ?_, hlt⟩
  exact hlt.not_ge (circleHardyNorm_multiplierOp_le hadm hp_deg hq)

end Polynomial

end
