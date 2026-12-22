module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Monic Orthogonal Polynomial Systems on Arbitrary Real Sets

This module develops the general theory of monic orthogonal polynomial sequences
$\{P_n\}_{n \ge 0}$ with respect to a real weight function $w : \mathbb{R} \to \mathbb{R}$ on an
arbitrary subset $s \subseteq \mathbb{R}$, together with the Pearson differential equation,
weight potential, three-term recurrence, subleading-coefficient telescoping identity,
Christoffel--Darboux kernel formula, and constructive Gram--Schmidt existence.

## Main declarations

* `Polynomial.SatisfiesPearsonEquation`, `Polynomial.weightPotential`,
  `Polynomial.subleadingCoeff`: the Pearson differential equation $(\sigma w)' = \tau w$, the
  external potential $v = -\log w$, and the subleading coefficient $p_1(n)$ of a polynomial
  sequence.
* `Polynomial.IsMonicOrthogonalOn`: `Prop`-valued structure predicate characterizing a monic
  orthogonal polynomial sequence $\{P_n\}_{n \ge 0}$ with strictly positive squared norms
  $\{h_n\}_{n \ge 0}$ on $s$ with respect to $w$.
* `Polynomial.monicRecAlpha`, `Polynomial.monicRecBeta`,
  `Polynomial.christoffelDarbouxKernel`: recurrence coefficients $\alpha_n, \beta_n$ and the
  Christoffel--Darboux reproducing kernel $K_n(z, y)$.
* `Polynomial.IsMonicOrthogonalOn.eq_of_isMonicOrthogonalOn`,
  `Polynomial.IsMonicOrthogonalOn.three_term_recurrence`,
  `Polynomial.IsMonicOrthogonalOn.sum_monicRecAlpha_eq_neg_subleadingCoeff`,
  `Polynomial.IsMonicOrthogonalOn.christoffelDarboux`: uniqueness, three-term recurrence,
  subleading-coefficient telescoping, and Christoffel--Darboux identities.
* `Polynomial.gramSchmidtMonicPoly`, `Polynomial.gramSchmidtNormSq`,
  `Polynomial.isMonicOrthogonalOn_gramSchmidt`: constructive Gram--Schmidt orthogonalization.
* `Polynomial.isMonicOrthogonalOn_Ioo_zero_one_const_one`,
  `Polynomial.not_isMonicOrthogonalOn_zero_weight`,
  `Polynomial.satisfiesPearsonEquation_exp_neg`,
  `Polynomial.not_satisfiesPearsonEquation_const_one`: positive and negative non-vacuity
  witnesses.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Polynomial

namespace Polynomial

/-! ### Pearson equation, weight potential, and subleading coefficients -/

/-- A weight function `w : ℝ → ℝ` satisfies the Pearson differential equation on `s : Set ℝ`
with coefficients `σ, τ : ℝ → ℝ` if `(σ · w)'(x) = τ(x) · w(x)` at every `x ∈ s`. -/
def SatisfiesPearsonEquation (s : Set ℝ) (w σ τ : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, HasDerivAt (fun y ↦ σ y * w y) (τ x * w x) x

theorem satisfiesPearsonEquation_def (s : Set ℝ) (w σ τ : ℝ → ℝ) :
    SatisfiesPearsonEquation s w σ τ =
      ∀ x ∈ s, HasDerivAt (fun y ↦ σ y * w y) (τ x * w x) x :=
  rfl

@[simp, grind =]
theorem satisfiesPearsonEquation_iff {s : Set ℝ} {w σ τ : ℝ → ℝ} :
    SatisfiesPearsonEquation s w σ τ ↔
      ∀ x ∈ s, HasDerivAt (fun y ↦ σ y * w y) (τ x * w x) x :=
  Iff.rfl

/-- The external potential `v(x) = -log(w(x))` associated with a real weight `w : ℝ → ℝ`.
On the positivity locus `{x | 0 < w x}`, one recovers `w x = Real.exp (-weightPotential w x)`. -/
noncomputable def weightPotential (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -Real.log (w x)

theorem weightPotential_def (w : ℝ → ℝ) :
    weightPotential w = fun x ↦ -Real.log (w x) :=
  rfl

@[simp, grind =]
theorem weightPotential_apply (w : ℝ → ℝ) (x : ℝ) :
    weightPotential w x = -Real.log (w x) :=
  rfl

/-- On `{x | 0 < w x}`, the weight `w` is recovered from its external potential as
`exp (-weightPotential w x) = w x`. -/
theorem exp_neg_weightPotential {w : ℝ → ℝ} {x : ℝ} (hw : 0 < w x) :
    Real.exp (-weightPotential w x) = w x := by
  simp [weightPotential_apply, Real.exp_log hw]

/-- The subleading coefficient `p₁(n)` of a polynomial sequence `P : ℕ → ℝ[X]`, equal to the
coefficient of `X ^ (n - 1)` in `P n` for `n ≥ 1`, and `0` for `n = 0`. -/
def subleadingCoeff (P : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (P n).coeff (n - 1)

theorem subleadingCoeff_def (P : ℕ → ℝ[X]) (n : ℕ) :
    subleadingCoeff P n = if n = 0 then 0 else (P n).coeff (n - 1) :=
  rfl

@[simp, grind =]
theorem subleadingCoeff_zero (P : ℕ → ℝ[X]) :
    subleadingCoeff P 0 = 0 :=
  rfl

@[simp, grind =]
theorem subleadingCoeff_succ (P : ℕ → ℝ[X]) (n : ℕ) :
    subleadingCoeff P (n + 1) = (P (n + 1)).coeff n := by
  simp [subleadingCoeff_def]

/-! ### Monic orthogonal polynomial sequences and recurrence data -/

/-- A sequence `P : ℕ → ℝ[X]` is a *monic orthogonal polynomial sequence* on `s : Set ℝ` with
respect to a weight `w : ℝ → ℝ` and squared-norm sequence `h : ℕ → ℝ` if each `P n` is monic of
degree `n`, all weighted products `(P m)(x) (P n)(x) w(x)` and `x (P m)(x) (P n)(x) w(x)` are
integrable on `s`, every `h n` is strictly positive, and
`∫ x in s, (P m).eval x * (P n).eval x * w x = if m = n then h n else 0`. -/
structure IsMonicOrthogonalOn (s : Set ℝ) (w : ℝ → ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) : Prop where
  /-- Each polynomial `P n` is monic. -/
  monic : ∀ n, (P n).Monic
  /-- Each polynomial `P n` has degree `n`. -/
  natDegree : ∀ n, (P n).natDegree = n
  /-- Weighted products `(P m)(x) (P n)(x) w(x)` are integrable on `s`. -/
  integrable : ∀ m n, MeasureTheory.IntegrableOn (fun x ↦ (P m).eval x * (P n).eval x * w x) s
  /-- Weighted products `x (P m)(x) (P n)(x) w(x)` are integrable on `s`. -/
  integrable_mul_x :
    ∀ m n, MeasureTheory.IntegrableOn (fun x ↦ x * (P m).eval x * (P n).eval x * w x) s
  /-- Every squared norm `h n` is strictly positive. -/
  normSq_pos : ∀ n, 0 < h n
  /-- Orthogonality and squared-norm normalization on `s`. -/
  ortho : ∀ m n, ∫ x in s, (P m).eval x * (P n).eval x * w x = if m = n then h n else 0

/-- The diagonal three-term recurrence coefficient
`α_n = (∫ x in s, x * (P_n(x))^2 * w(x)) / h_n` of a monic orthogonal polynomial sequence. -/
noncomputable def monicRecAlpha (s : Set ℝ) (w : ℝ → ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  (∫ x in s, x * ((P n).eval x) ^ 2 * w x) / h n

theorem monicRecAlpha_def (s : Set ℝ) (w : ℝ → ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) :
    monicRecAlpha s w P h n = (∫ x in s, x * ((P n).eval x) ^ 2 * w x) / h n :=
  rfl

/-- The off-diagonal three-term recurrence coefficient `β_n = h_n / h_{n-1}` for `n ≥ 1`, and
`β_0 = 0`. -/
noncomputable def monicRecBeta (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else h n / h (n - 1)

theorem monicRecBeta_def (h : ℕ → ℝ) (n : ℕ) :
    monicRecBeta h n = if n = 0 then 0 else h n / h (n - 1) :=
  rfl

@[simp, grind =]
theorem monicRecBeta_zero (h : ℕ → ℝ) :
    monicRecBeta h 0 = 0 :=
  rfl

@[simp, grind =]
theorem monicRecBeta_succ (h : ℕ → ℝ) (n : ℕ) :
    monicRecBeta h (n + 1) = h (n + 1) / h n := by
  simp [monicRecBeta_def]

/-- For strictly positive squared norms `h`, the off-diagonal recurrence coefficient `β_n` is
strictly positive for every `n ≠ 0`. -/
theorem monicRecBeta_pos {h : ℕ → ℝ} (hh : ∀ k, 0 < h k) {n : ℕ} (hn : n ≠ 0) :
    0 < monicRecBeta h n := by
  rw [monicRecBeta_def, ite_eq_right hn]
  exact div_pos (hh n) (hh (n - 1))

/-- The `n`-th Christoffel--Darboux reproducing kernel
`K_n(z, y) = ∑_{j=0}^{n-1} P_j(z) P_j(y) / h_j`. -/
noncomputable def christoffelDarbouxKernel (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (z y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (P j).eval z * (P j).eval y / h j

theorem christoffelDarbouxKernel_def (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (z y : ℝ) :
    christoffelDarbouxKernel P h n z y =
      ∑ j ∈ Finset.range n, (P j).eval z * (P j).eval y / h j :=
  rfl

@[simp, grind =]
theorem christoffelDarbouxKernel_zero (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (z y : ℝ) :
    christoffelDarbouxKernel P h 0 z y = 0 := by
  simp [christoffelDarbouxKernel_def]

@[simp, grind =]
theorem christoffelDarbouxKernel_succ (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (z y : ℝ) :
    christoffelDarbouxKernel P h (n + 1) z y =
      christoffelDarbouxKernel P h n z y + (P n).eval z * (P n).eval y / h n := by
  simp [christoffelDarbouxKernel_def, Finset.sum_range_succ]

/-- The Christoffel--Darboux kernel is symmetric in `(z, y)`. -/
theorem christoffelDarbouxKernel_comm (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) (z y : ℝ) :
    christoffelDarbouxKernel P h n z y = christoffelDarbouxKernel P h n y z := by
  simp only [christoffelDarbouxKernel_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Private algebraic helpers -/

private lemma monic_sub_eq_zero_or_natDegree_lt {p q : ℝ[X]} {n : ℕ}
    (hp : p.Monic) (hdp : p.natDegree = n) (hq : q.Monic) (hdq : q.natDegree = n) :
    p - q = 0 ∨ (p - q).natDegree < n := by
  by_cases h0 : p - q = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have hcoeff : ∀ k, n ≤ k → (p - q).coeff k = 0 := by
      intro k hk
      rw [coeff_sub]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · have hp1 : p.coeff p.natDegree = 1 := hp.coeff_natDegree
        have hq1 : q.coeff q.natDegree = 1 := hq.coeff_natDegree
        rw [hdp] at hp1
        rw [hdq] at hq1
        rw [hp1, hq1, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hdp ▸ hlt),
          coeff_eq_zero_of_natDegree_lt (hdq ▸ hlt), sub_self]
    by_contra hle
    push Not at hle
    have hlc : (p - q).leadingCoeff = 0 := by
      rw [leadingCoeff]
      exact hcoeff _ hle
    exact (leadingCoeff_ne_zero.mpr h0) hlc

private lemma natDegree_sub_eq_zero_or_le_pred {p q : ℝ[X]} {n : ℕ}
    (hp : p.Monic) (hdp : p.natDegree = n) (hq : q.Monic) (hdq : q.natDegree = n) :
    (p - q).natDegree ≤ n - 1 := by
  rcases monic_sub_eq_zero_or_natDegree_lt hp hdp hq hdq with h0 | hlt
  · rw [h0, natDegree_zero]
    exact Nat.zero_le _
  · omega

/-! ### Theory of monic orthogonal polynomial sequences -/

namespace IsMonicOrthogonalOn

section Basic

variable {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
  (hO : IsMonicOrthogonalOn s w P h)

include hO

/-- The degree-zero monic orthogonal polynomial is `1`. -/
theorem poly_zero_eq_one : P 0 = 1 :=
  eq_one_of_monic_natDegree_zero (hO.monic 0) (hO.natDegree 0)

/-- Every squared norm `h n` is nonzero. -/
theorem normSq_ne_zero (n : ℕ) : h n ≠ 0 :=
  (hO.normSq_pos n).ne'

/-- The weighted `L²` norm squared of `P n` on `s` equals `h n`. -/
theorem integral_sq_eq (n : ℕ) :
    ∫ x in s, ((P n).eval x) ^ 2 * w x = h n := by
  simp_rw [sq]
  simpa using hO.ortho n n

/-- Distinct monic orthogonal polynomials are orthogonal on `s` with respect to `w`. -/
theorem integral_mul_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in s, (P m).eval x * (P n).eval x * w x = 0 := by
  simpa [hmn] using hO.ortho m n

/-- Every polynomial `Q` of degree at most `d` is a linear combination of `P 0, ..., P d`. -/
theorem exists_sum_repr (Q : ℝ[X]) (d : ℕ) (hd : Q.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, Q = ∑ j ∈ Finset.range (d + 1), C (c j) * P j := by
  induction d generalizing Q with
  | zero =>
    refine ⟨fun _ ↦ Q.coeff 0, ?_⟩
    rw [Finset.sum_range_one, hO.poly_zero_eq_one, mul_one]
    exact eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd)
  | succ d ih =>
    let a : ℝ := Q.coeff (d + 1)
    let R : ℝ[X] := Q - C a * P (d + 1)
    have hR : R.natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [R, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
      · have hP1 : (P (d + 1)).coeff (d + 1) = 1 := by
          have := (hO.monic (d + 1)).coeff_natDegree
          rwa [hO.natDegree (d + 1)] at this
        simp [a, hP1]
      · have hQk : Q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hlt)
        have hPk : (P (d + 1)).coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree (d + 1)]; exact hlt)
        simp [hQk, hPk]
    obtain ⟨c', hc'⟩ := ih R hR
    refine ⟨fun j ↦ if j = d + 1 then a else c' j, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ j ∈ Finset.range (d + 1), C (if j = d + 1 then a else c' j) * P j = R := by
      rw [hc']
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ d + 1 := Nat.ne_of_lt (Finset.mem_range.mp hj)
      simp [hne]
    rw [hsum]
    simp [R]

/-- For any two polynomials `Q, R`, the weighted product `Q(x) R(x) w(x)` is integrable on `s`. -/
theorem integrableOn_eval_mul_eval_mul_weight (Q R : ℝ[X]) :
    MeasureTheory.IntegrableOn (fun x ↦ Q.eval x * R.eval x * w x) s := by
  obtain ⟨a, ha⟩ := hO.exists_sum_repr Q Q.natDegree le_rfl
  obtain ⟨b, hb⟩ := hO.exists_sum_repr R R.natDegree le_rfl
  have hfun : (fun x ↦ Q.eval x * R.eval x * w x) =
      fun x ↦ ∑ i ∈ Finset.range (Q.natDegree + 1), ∑ j ∈ Finset.range (R.natDegree + 1),
        (a i * b j) * ((P i).eval x * (P j).eval x * w x) := by
    ext x
    conv_lhs => rw [ha, hb]
    simp only [eval_finsetSum, eval_mul, eval_C]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun]
  refine MeasureTheory.integrable_finsetSum _ fun i _ ↦ ?_
  refine MeasureTheory.integrable_finsetSum _ fun j _ ↦ ?_
  exact (hO.integrable i j).const_mul (a i * b j)

/-- For any polynomial `Q`, `Q(x) w(x)` is integrable on `s`. -/
theorem integrableOn_eval_mul_weight (Q : ℝ[X]) :
    MeasureTheory.IntegrableOn (fun x ↦ Q.eval x * w x) s := by
  simpa using hO.integrableOn_eval_mul_eval_mul_weight Q 1

/-- Every monomial moment integrand `x ^ k * w x` is integrable on `s`. -/
theorem integrableOn_pow_mul_weight (k : ℕ) :
    MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s := by
  simpa using hO.integrableOn_eval_mul_weight (X ^ k)

/-- Orthogonal projection expansion: every polynomial `Q` of degree at most `d` equals
`∑_{j=0}^{d} ((∫ x in s, Q(x) P_j(x) w(x)) / h_j) P_j`. -/
theorem eq_sum_proj (Q : ℝ[X]) (d : ℕ) (hd : Q.natDegree ≤ d) :
    Q = ∑ j ∈ Finset.range (d + 1),
      C ((∫ x in s, Q.eval x * (P j).eval x * w x) / h j) * P j := by
  obtain ⟨c, hc⟩ := hO.exists_sum_repr Q d hd
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  congr 2
  have hint : ∫ x in s, Q.eval x * (P j).eval x * w x = c j * h j := by
    have hfun : (fun x ↦ Q.eval x * (P j).eval x * w x) =
        fun x ↦ ∑ i ∈ Finset.range (d + 1), c i * ((P i).eval x * (P j).eval x * w x) := by
      ext x
      conv_lhs => rw [hc]
      simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hfun, MeasureTheory.integral_finsetSum]
    · simp_rw [MeasureTheory.integral_const_mul, hO.ortho]
      simp [hj]
    · intro i _
      exact (hO.integrable i j).const_mul (c i)
  rw [hint, mul_div_cancel_right₀ _ (hO.normSq_ne_zero j)]

/-- Every polynomial `Q` that is zero or has degree strictly less than `n` is orthogonal to `P n`
on `s` with respect to `w`. -/
theorem integral_eval_mul_eq_zero_of_natDegree_lt {Q : ℝ[X]} {n : ℕ}
    (hQ : Q = 0 ∨ Q.natDegree < n) :
    ∫ x in s, Q.eval x * (P n).eval x * w x = 0 := by
  rcases hQ with rfl | hdeg
  · simp
  · obtain ⟨c, hc⟩ := hO.exists_sum_repr Q Q.natDegree le_rfl
    have hfun : (fun x ↦ Q.eval x * (P n).eval x * w x) =
        fun x ↦ ∑ j ∈ Finset.range (Q.natDegree + 1),
          c j * ((P j).eval x * (P n).eval x * w x) := by
      ext x
      conv_lhs => rw [hc]
      simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfun, MeasureTheory.integral_finsetSum]
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjn : j ≠ n := by
        have hlt : j < Q.natDegree + 1 := Finset.mem_range.mp hj
        omega
      rw [MeasureTheory.integral_const_mul, hO.integral_mul_eq_zero hjn, mul_zero]
    · intro j _
      exact (hO.integrable j n).const_mul (c j)

/-- Every monomial `x ^ k` with `k < n` is orthogonal to `P n` on `s` with respect to `w`. -/
theorem integral_pow_mul_eq_zero_of_lt {k n : ℕ} (hkn : k < n) :
    ∫ x in s, x ^ k * (P n).eval x * w x = 0 := by
  have hQ : (X ^ k : ℝ[X]) = 0 ∨ (X ^ k : ℝ[X]).natDegree < n := Or.inr (by simpa using hkn)
  simpa using hO.integral_eval_mul_eq_zero_of_natDegree_lt hQ

/-- The `n`-th monomial projection against `P n` equals the squared norm `h n`. -/
theorem integral_pow_mul_eq_normSq (n : ℕ) :
    ∫ x in s, x ^ n * (P n).eval x * w x = h n := by
  have hR : (X ^ n - P n) = 0 ∨ (X ^ n - P n).natDegree < n :=
    monic_sub_eq_zero_or_natDegree_lt (monic_X_pow n) (natDegree_X_pow n)
      (hO.monic n) (hO.natDegree n)
  have hzero := hO.integral_eval_mul_eq_zero_of_natDegree_lt hR
  have hfun : (fun x ↦ (X ^ n - P n).eval x * (P n).eval x * w x) =
      fun x ↦ x ^ n * (P n).eval x * w x - ((P n).eval x) ^ 2 * w x := by
    ext x
    simp only [eval_sub, eval_pow, eval_X]
    ring
  rw [hfun, MeasureTheory.integral_sub] at hzero
  · rw [hO.integral_sq_eq n] at hzero
    linarith
  · have h1 : (fun x ↦ x ^ n * (P n).eval x * w x) =
        fun x ↦ (X ^ n).eval x * (P n).eval x * w x := by
      ext x; simp only [eval_pow, eval_X]
    rw [h1]
    exact hO.integrableOn_eval_mul_eval_mul_weight (X ^ n) (P n)
  · have h2 : (fun x ↦ ((P n).eval x) ^ 2 * w x) =
        fun x ↦ (P n).eval x * (P n).eval x * w x := by
      ext x; ring
    rw [h2]
    exact hO.integrable n n

/-- Uniqueness of monic orthogonal polynomial sequences: two monic orthogonal sequences for the
same set `s` and weight `w` have identical polynomials and identical squared norms. -/
theorem eq_of_isMonicOrthogonalOn {Q : ℕ → ℝ[X]} {h' : ℕ → ℝ}
    (hO' : IsMonicOrthogonalOn s w Q h') :
    P = Q ∧ h = h' := by
  have hPQ : ∀ n, P n = Q n := by
    intro n
    cases n with
    | zero =>
      rw [hO.poly_zero_eq_one, hO'.poly_zero_eq_one]
    | succ m =>
      have hdeg : (P (m + 1) - Q (m + 1)).natDegree ≤ m :=
        natDegree_sub_eq_zero_or_le_pred (hO.monic (m + 1)) (hO.natDegree (m + 1))
          (hO'.monic (m + 1)) (hO'.natDegree (m + 1))
      have hproj := hO.eq_sum_proj (P (m + 1) - Q (m + 1)) m hdeg
      have hzero : P (m + 1) - Q (m + 1) = 0 := by
        rw [hproj]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        have hint : ∫ x in s, (P (m + 1) - Q (m + 1)).eval x * (P j).eval x * w x = 0 := by
          have hsub :
              (fun x ↦ (P (m + 1) - Q (m + 1)).eval x * (P j).eval x * w x) =
                fun x ↦ (P (m + 1)).eval x * (P j).eval x * w x -
                  (P j).eval x * (Q (m + 1)).eval x * w x := by
            ext x
            simp only [eval_sub]
            ring
          rw [hsub, MeasureTheory.integral_sub]
          · have h1 : ∫ x in s, (P (m + 1)).eval x * (P j).eval x * w x = 0 :=
              hO.integral_mul_eq_zero (Nat.ne_of_gt hjm)
            have h2 : ∫ x in s, (P j).eval x * (Q (m + 1)).eval x * w x = 0 :=
              hO'.integral_eval_mul_eq_zero_of_natDegree_lt
                (Or.inr (by rw [hO.natDegree j]; exact hjm))
            rw [h1, h2, sub_self]
          · exact hO.integrable (m + 1) j
          · exact hO.integrableOn_eval_mul_eval_mul_weight (P j) (Q (m + 1))
        rw [hint]
        simp
      exact sub_eq_zero.mp hzero
  refine ⟨_root_.funext hPQ, _root_.funext fun n ↦ ?_⟩
  rw [← hO.integral_sq_eq n, ← hO'.integral_sq_eq n, hPQ n]

/-- Off-diagonal shift integral:
`∫ x in s, x * P_{n+1}(x) * P_n(x) * w(x) = h_{n+1}`. -/
theorem integral_x_mul_poly_succ_mul (n : ℕ) :
    ∫ x in s, x * (P (n + 1)).eval x * (P n).eval x * w x = h (n + 1) := by
  have hXP_monic : (X * P n).Monic := monic_X.mul (hO.monic n)
  have hXP_deg : (X * P n).natDegree = n + 1 := by
    rw [natDegree_X_mul (hO.monic n).ne_zero, hO.natDegree n]
  have hR : (X * P n - P (n + 1)) = 0 ∨ (X * P n - P (n + 1)).natDegree < n + 1 :=
    monic_sub_eq_zero_or_natDegree_lt hXP_monic hXP_deg
      (hO.monic (n + 1)) (hO.natDegree (n + 1))
  have hzero := hO.integral_eval_mul_eq_zero_of_natDegree_lt hR
  have hfun : (fun x ↦ (X * P n - P (n + 1)).eval x * (P (n + 1)).eval x * w x) =
      fun x ↦ x * (P (n + 1)).eval x * (P n).eval x * w x -
        ((P (n + 1)).eval x) ^ 2 * w x := by
    ext x
    simp only [eval_sub, eval_mul, eval_X]
    ring
  rw [hfun, MeasureTheory.integral_sub] at hzero
  · rw [hO.integral_sq_eq (n + 1)] at hzero
    linarith
  · exact hO.integrable_mul_x (n + 1) n
  · have h2 : (fun x ↦ ((P (n + 1)).eval x) ^ 2 * w x) =
        fun x ↦ (P (n + 1)).eval x * (P (n + 1)).eval x * w x := by
      ext x; ring
    rw [h2]
    exact hO.integrable (n + 1) (n + 1)

/-- Three-term recurrence relation for monic orthogonal polynomials:
`X * P n = P (n + 1) + C (α_n) * P n + C (β_n) * P (n - 1)`. -/
theorem three_term_recurrence (n : ℕ) :
    X * P n = P (n + 1) + C (monicRecAlpha s w P h n) * P n +
      C (monicRecBeta h n) * P (n - 1) := by
  have hdeg : (X * P n).natDegree ≤ n + 1 := by
    rw [natDegree_X_mul (hO.monic n).ne_zero, hO.natDegree n]
  have hproj := hO.eq_sum_proj (X * P n) (n + 1) hdeg
  have htop : (∫ x in s, (X * P n).eval x * (P (n + 1)).eval x * w x) / h (n + 1) = 1 := by
    have heq : (fun x ↦ (X * P n).eval x * (P (n + 1)).eval x * w x) =
        fun x ↦ x * (P (n + 1)).eval x * (P n).eval x * w x := by
      ext x; simp only [eval_mul, eval_X]; ring
    rw [heq, hO.integral_x_mul_poly_succ_mul n, div_self (hO.normSq_ne_zero (n + 1))]
  have hdiag : (∫ x in s, (X * P n).eval x * (P n).eval x * w x) / h n =
      monicRecAlpha s w P h n := by
    rw [monicRecAlpha_def]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [eval_mul, eval_X]
    ring
  cases n with
  | zero =>
    rw [hproj, Finset.sum_range_succ, Finset.sum_range_one]
    rw [htop, hdiag, monicRecBeta_zero]
    simp [add_comm]
  | succ m =>
    rw [hproj, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [htop, hdiag]
    have hsub :
        (∫ x in s, (X * P (m + 1)).eval x * (P m).eval x * w x) / h m =
          monicRecBeta h (m + 1) := by
      rw [monicRecBeta_succ]
      congr 1
      have heq : (fun x ↦ (X * P (m + 1)).eval x * (P m).eval x * w x) =
          fun x ↦ x * (P (m + 1)).eval x * (P m).eval x * w x := by
        ext x; simp only [eval_mul, eval_X]
      rw [heq, hO.integral_x_mul_poly_succ_mul m]
    have hlow : ∑ j ∈ Finset.range m,
        C ((∫ x in s, (X * P (m + 1)).eval x * (P j).eval x * w x) / h j) * P j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hXPj_deg : (X * P j).natDegree < m + 1 := by
        rw [natDegree_X_mul (hO.monic j).ne_zero, hO.natDegree j]
        omega
      have hint : ∫ x in s, (X * P (m + 1)).eval x * (P j).eval x * w x = 0 := by
        have heq : (fun x ↦ (X * P (m + 1)).eval x * (P j).eval x * w x) =
            fun x ↦ (X * P j).eval x * (P (m + 1)).eval x * w x := by
          ext x; simp only [eval_mul, eval_X]; ring
        rw [heq]
        exact hO.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inr hXPj_deg)
      rw [hint]
      simp
    rw [hlow, hsub, zero_add]
    simp only [Nat.add_sub_cancel, map_one, one_mul]
    ring

/-- Pointwise evaluation of the three-term recurrence relation at `x : ℝ`. -/
theorem three_term_recurrence_eval (n : ℕ) (x : ℝ) :
    x * (P n).eval x = (P (n + 1)).eval x + monicRecAlpha s w P h n * (P n).eval x +
      monicRecBeta h n * (P (n - 1)).eval x := by
  have hrec := congrArg (Polynomial.eval x) (hO.three_term_recurrence n)
  simpa using hrec

/-- Each diagonal recurrence coefficient equals the difference of consecutive subleading
coefficients: `α_n = p₁(n) - p₁(n + 1)`. -/
theorem monicRecAlpha_eq_subleadingCoeff_sub (n : ℕ) :
    monicRecAlpha s w P h n = subleadingCoeff P n - subleadingCoeff P (n + 1) := by
  have hcoeff := congrArg (fun Q : ℝ[X] ↦ Q.coeff n) (hO.three_term_recurrence n)
  simp only [coeff_add, coeff_C_mul] at hcoeff
  have hLHS : (X * P n).coeff n = subleadingCoeff P n := by
    cases n with
    | zero => simp
    | succ m => simp
  have hPn : (P n).coeff n = 1 := by
    have := (hO.monic n).coeff_natDegree
    rwa [hO.natDegree n] at this
  have hPrev : monicRecBeta h n * (P (n - 1)).coeff n = 0 := by
    cases n with
    | zero => simp
    | succ m =>
      have hlt : (P m).natDegree < m + 1 := by
        rw [hO.natDegree m]
        exact Nat.lt_succ_self m
      simp [coeff_eq_zero_of_natDegree_lt hlt]
  rw [hLHS, hPn, mul_one, hPrev, add_zero, ← subleadingCoeff_succ P n] at hcoeff
  linarith

/-- Telescoping sum of diagonal recurrence coefficients:
`∑_{j=0}^{n-1} α_j = -p₁(n)`. -/
theorem sum_monicRecAlpha_eq_neg_subleadingCoeff (n : ℕ) :
    ∑ j ∈ Finset.range n, monicRecAlpha s w P h j = -subleadingCoeff P n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hO.monicRecAlpha_eq_subleadingCoeff_sub n]
    ring

/-- The Christoffel--Darboux identity for `K_{n+1}(z, y)`:
`(z - y) * K_{n+1}(z, y) = (P_{n+1}(z) P_n(y) - P_n(z) P_{n+1}(y)) / h_n`. -/
theorem christoffelDarboux (n : ℕ) (z y : ℝ) :
    (z - y) * christoffelDarbouxKernel P h (n + 1) z y =
      ((P (n + 1)).eval z * (P n).eval y - (P n).eval z * (P (n + 1)).eval y) / h n := by
  induction n with
  | zero =>
    have hz := hO.three_term_recurrence_eval 0 z
    have hy := hO.three_term_recurrence_eval 0 y
    rw [hO.poly_zero_eq_one, monicRecBeta_zero] at hz hy
    simp only [eval_one, mul_one, add_zero] at hz hy
    have hdiff : (P 1).eval z - (P 1).eval y = z - y := by linarith
    rw [christoffelDarbouxKernel_succ, christoffelDarbouxKernel_zero, zero_add,
      hO.poly_zero_eq_one]
    simp only [eval_one, mul_one, one_mul, hdiff]
    ring
  | succ n ih =>
    rw [christoffelDarbouxKernel_succ, mul_add, ih]
    have hz := hO.three_term_recurrence_eval (n + 1) z
    have hy := hO.three_term_recurrence_eval (n + 1) y
    simp only [monicRecBeta_succ, Nat.add_sub_cancel] at hz hy
    have hstep :
        (z - y) * ((P (n + 1)).eval z * (P (n + 1)).eval y) =
          ((P (n + 2)).eval z * (P (n + 1)).eval y -
            (P (n + 1)).eval z * (P (n + 2)).eval y) +
            h (n + 1) / h n *
              ((P n).eval z * (P (n + 1)).eval y -
                (P (n + 1)).eval z * (P n).eval y) := by
      have h1 : z * (P (n + 1)).eval z * (P (n + 1)).eval y -
          y * (P (n + 1)).eval y * (P (n + 1)).eval z =
          (z - y) * ((P (n + 1)).eval z * (P (n + 1)).eval y) := by ring
      rw [← h1, hz, hy]
      ring
    have hn : h n ≠ 0 := hO.normSq_ne_zero n
    have hn1 : h (n + 1) ≠ 0 := hO.normSq_ne_zero (n + 1)
    have hmul : (z - y) * ((P (n + 1)).eval z * (P (n + 1)).eval y / h (n + 1)) =
        (z - y) * ((P (n + 1)).eval z * (P (n + 1)).eval y) / h (n + 1) := by ring
    rw [hmul, hstep]
    field_simp [hn, hn1]
    ring

/-- The Christoffel--Darboux identity for arbitrary `n : ℕ` (including `n = 0`). -/
theorem christoffelDarboux_general (n : ℕ) (z y : ℝ) :
    (z - y) * christoffelDarbouxKernel P h n z y =
      if n = 0 then 0
      else ((P n).eval z * (P (n - 1)).eval y - (P (n - 1)).eval z * (P n).eval y) /
        h (n - 1) := by
  cases n with
  | zero => simp
  | succ m => simpa using hO.christoffelDarboux m z y

end Basic

end IsMonicOrthogonalOn

/-! ### Constructive Gram--Schmidt existence -/

/-- The `n`-th monic orthogonal polynomial constructed by Gram--Schmidt orthogonalization of the
monomial basis `{X^n}` on `s : Set ℝ` with respect to the weight `w : ℝ → ℝ`. -/
noncomputable def gramSchmidtMonicPoly (s : Set ℝ) (w : ℝ → ℝ) : ℕ → ℝ[X] :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec ↦
    X ^ n - ∑ j ∈ (Finset.range n).attach,
      C ((∫ x in s, x ^ n * (rec j.val (Finset.mem_range.mp j.property)).eval x * w x) /
        (∫ x in s, ((rec j.val (Finset.mem_range.mp j.property)).eval x) ^ 2 * w x)) *
      rec j.val (Finset.mem_range.mp j.property)

/-- The `n`-th Gram--Schmidt squared norm `∫ x in s, (P_n(x))^2 * w(x)`. -/
noncomputable def gramSchmidtNormSq (s : Set ℝ) (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in s, ((gramSchmidtMonicPoly s w n).eval x) ^ 2 * w x

/-- Unfolding recurrence for `gramSchmidtMonicPoly` at index `n`. -/
theorem gramSchmidtMonicPoly_eq (s : Set ℝ) (w : ℝ → ℝ) (n : ℕ) :
    gramSchmidtMonicPoly s w n =
      X ^ n - ∑ j ∈ Finset.range n,
        C ((∫ x in s, x ^ n * (gramSchmidtMonicPoly s w j).eval x * w x) /
          (∫ x in s, ((gramSchmidtMonicPoly s w j).eval x) ^ 2 * w x)) *
        gramSchmidtMonicPoly s w j := by
  conv_lhs => rw [gramSchmidtMonicPoly, WellFounded.fix_eq]
  congr 1
  rw [← Finset.sum_attach (Finset.range n)]
  rfl

@[simp, grind =]
theorem gramSchmidtMonicPoly_zero (s : Set ℝ) (w : ℝ → ℝ) :
    gramSchmidtMonicPoly s w 0 = 1 := by
  rw [gramSchmidtMonicPoly_eq]
  simp

/-- Unfolding equation for `gramSchmidtNormSq`. -/
theorem gramSchmidtNormSq_eq (s : Set ℝ) (w : ℝ → ℝ) (n : ℕ) :
    gramSchmidtNormSq s w n =
      ∫ x in s, ((gramSchmidtMonicPoly s w n).eval x) ^ 2 * w x :=
  rfl

private lemma gramSchmidtMonicPoly_monic_and_natDegree (s : Set ℝ) (w : ℝ → ℝ) (n : ℕ) :
    (gramSchmidtMonicPoly s w n).Monic ∧ (gramSchmidtMonicPoly s w n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [gramSchmidtMonicPoly_eq]
    set S : ℝ[X] := ∑ j ∈ Finset.range n,
      C ((∫ x in s, x ^ n * (gramSchmidtMonicPoly s w j).eval x * w x) /
        (∫ x in s, ((gramSchmidtMonicPoly s w j).eval x) ^ 2 * w x)) *
      gramSchmidtMonicPoly s w j
    have hdeg_lt : S.degree < (X ^ n : ℝ[X]).degree := by
      refine Finset.sum_induction _ (fun q : ℝ[X] ↦ q.degree < (X ^ n : ℝ[X]).degree)
        (fun _ _ ha hb ↦ lt_of_le_of_lt (degree_add_le _ _) (max_lt ha hb))
        (by rw [degree_zero, degree_X_pow]; exact WithBot.bot_lt_coe n) ?_
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hd : (gramSchmidtMonicPoly s w j).natDegree = j := (ih j hjn).2
      rw [degree_X_pow]
      calc
        (C _ * gramSchmidtMonicPoly s w j).degree
            ≤ (C _).degree + (gramSchmidtMonicPoly s w j).degree := degree_mul_le _ _
        _ ≤ 0 + (gramSchmidtMonicPoly s w j).degree := by gcongr; exact degree_C_le
        _ = (gramSchmidtMonicPoly s w j).degree := zero_add _
        _ ≤ ((gramSchmidtMonicPoly s w j).natDegree : WithBot ℕ) := degree_le_natDegree
        _ = (j : WithBot ℕ) := by rw [hd]
        _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr hjn
    refine ⟨(monic_X_pow n).sub_of_left hdeg_lt, ?_⟩
    have hdeg_eq : (X ^ n - S).degree = (X ^ n : ℝ[X]).degree :=
      degree_sub_eq_left_of_degree_lt hdeg_lt
    rw [degree_X_pow] at hdeg_eq
    exact natDegree_eq_of_degree_eq_some hdeg_eq

/-- Every Gram--Schmidt polynomial `gramSchmidtMonicPoly s w n` is monic. -/
theorem gramSchmidtMonicPoly_monic (s : Set ℝ) (w : ℝ → ℝ) (n : ℕ) :
    (gramSchmidtMonicPoly s w n).Monic :=
  (gramSchmidtMonicPoly_monic_and_natDegree s w n).1

/-- Every Gram--Schmidt polynomial `gramSchmidtMonicPoly s w n` has degree `n`. -/
theorem gramSchmidtMonicPoly_natDegree (s : Set ℝ) (w : ℝ → ℝ) (n : ℕ) :
    (gramSchmidtMonicPoly s w n).natDegree = n :=
  (gramSchmidtMonicPoly_monic_and_natDegree s w n).2

private lemma integrableOn_eval_mul_weight_of_pow {s : Set ℝ} {w : ℝ → ℝ}
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s) (Q : ℝ[X]) :
    MeasureTheory.IntegrableOn (fun x ↦ Q.eval x * w x) s := by
  have hfun : (fun x ↦ Q.eval x * w x) =
      fun x ↦ ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * (x ^ k * w x) := by
    ext x
    rw [Q.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfun]
  exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hInt k).const_mul (Q.coeff k)

/-- Existence of monic orthogonal polynomials via Gram--Schmidt orthogonalization: if every
monomial `x ^ k * w x` is integrable on `s` and `∫ x in s, (Q.eval x)^2 * w x > 0` for every
nonzero polynomial `Q`, then `gramSchmidtMonicPoly s w` and `gramSchmidtNormSq s w` satisfy
`IsMonicOrthogonalOn s w`. -/
theorem isMonicOrthogonalOn_gramSchmidt (s : Set ℝ) (w : ℝ → ℝ)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s)
    (hPos : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x in s, (Q.eval x) ^ 2 * w x) :
    IsMonicOrthogonalOn s w (gramSchmidtMonicPoly s w) (gramSchmidtNormSq s w) := by
  set P := gramSchmidtMonicPoly s w
  set h := gramSchmidtNormSq s w
  have hint_prod : ∀ Q R : ℝ[X],
      MeasureTheory.IntegrableOn (fun x ↦ Q.eval x * R.eval x * w x) s := fun Q R ↦ by
    have hfun : (fun x ↦ Q.eval x * R.eval x * w x) = fun x ↦ (Q * R).eval x * w x := by
      ext x; simp only [eval_mul]
    rw [hfun]
    exact integrableOn_eval_mul_weight_of_pow hInt (Q * R)
  have hint_x : ∀ m n : ℕ,
      MeasureTheory.IntegrableOn (fun x ↦ x * (P m).eval x * (P n).eval x * w x) s := fun m n ↦ by
    have hfun : (fun x ↦ x * (P m).eval x * (P n).eval x * w x) =
        fun x ↦ (X * P m * P n).eval x * w x := by
      ext x; simp only [eval_mul, eval_X]
    rw [hfun]
    exact integrableOn_eval_mul_weight_of_pow hInt (X * P m * P n)
  have hnorm_pos : ∀ n : ℕ, 0 < h n := fun n ↦
    hPos (P n) (gramSchmidtMonicPoly_monic s w n).ne_zero
  have hortho_lt : ∀ n : ℕ, ∀ m < n,
      ∫ x in s, (P m).eval x * (P n).eval x * w x = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m hmn
      have hsymm : ∀ j < n, j ≠ m → ∫ x in s, (P j).eval x * (P m).eval x * w x = 0 := by
        intro j hjn hne
        rcases lt_or_gt_of_ne hne with hjm | hmj
        · exact ih m hmn j hjm
        · have hcomm : (fun x ↦ (P j).eval x * (P m).eval x * w x) =
              fun x ↦ (P m).eval x * (P j).eval x * w x := by
            ext x; ring
          rw [hcomm]
          exact ih j hjn m hmj
      have hcomm_mn : (fun x ↦ (P m).eval x * (P n).eval x * w x) =
          fun x ↦ (P n).eval x * (P m).eval x * w x := by
        ext x; ring
      rw [hcomm_mn]
      set c : ℕ → ℝ := fun j ↦
        (∫ x in s, x ^ n * (P j).eval x * w x) / (∫ x in s, ((P j).eval x) ^ 2 * w x)
      have hPn : P n = X ^ n - ∑ j ∈ Finset.range n, C (c j) * P j :=
        gramSchmidtMonicPoly_eq s w n
      have hfun : (fun x ↦ (P n).eval x * (P m).eval x * w x) =
          fun x ↦ x ^ n * (P m).eval x * w x -
            ∑ j ∈ Finset.range n, c j * ((P j).eval x * (P m).eval x * w x) := by
        ext x
        rw [hPn]
        simp only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, sub_mul,
          Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hfun, MeasureTheory.integral_sub]
      · rw [MeasureTheory.integral_finsetSum]
        · have hsum : ∑ j ∈ Finset.range n,
              ∫ x in s, c j * ((P j).eval x * (P m).eval x * w x) =
                ∫ x in s, x ^ n * (P m).eval x * w x := by
            rw [Finset.sum_eq_single m]
            · rw [MeasureTheory.integral_const_mul]
              have hsq : ∫ x in s, (P m).eval x * (P m).eval x * w x = h m := by
                simp_rw [← sq]
                rfl
              rw [hsq]
              have hm0 : h m ≠ 0 := (hnorm_pos m).ne'
              exact div_mul_cancel₀ _ hm0
            · intro j hj hne
              rw [MeasureTheory.integral_const_mul, hsymm j (Finset.mem_range.mp hj) hne, mul_zero]
            · intro hm_not
              exact absurd (Finset.mem_range.mpr hmn) hm_not
          rw [hsum, sub_self]
        · intro j _
          exact (hint_prod (P j) (P m)).const_mul (c j)
      · have h1 : (fun x ↦ x ^ n * (P m).eval x * w x) =
            fun x ↦ (X ^ n).eval x * (P m).eval x * w x := by
          ext x; simp only [eval_pow, eval_X]
        rw [h1]
        exact hint_prod (X ^ n) (P m)
      · exact MeasureTheory.integrable_finsetSum _ fun j _ ↦
          (hint_prod (P j) (P m)).const_mul (c j)
  refine
    { monic := gramSchmidtMonicPoly_monic s w
      natDegree := gramSchmidtMonicPoly_natDegree s w
      integrable := fun m n ↦ hint_prod (P m) (P n)
      integrable_mul_x := hint_x
      normSq_pos := hnorm_pos
      ortho := fun m n ↦ ?_ }
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · simp [Nat.ne_of_lt hlt, hortho_lt n m hlt]
  · simp only [↓reduceIte, h, gramSchmidtNormSq_eq]
    simp_rw [sq]
    rfl
  · have hcomm : (fun x ↦ (P m).eval x * (P n).eval x * w x) =
        fun x ↦ (P n).eval x * (P m).eval x * w x := by
      ext x; ring
    rw [ite_eq_right (Nat.ne_of_gt hgt), hcomm]
    exact hortho_lt m n hgt

/-! ### Non-vacuity witnesses -/

/-- Positive non-vacuity witness for `IsMonicOrthogonalOn`: the Gram--Schmidt monic orthogonal
polynomials for the constant weight `w = 1` on `Set.Ioo (0 : ℝ) 1`. -/
theorem isMonicOrthogonalOn_Ioo_zero_one_const_one :
    IsMonicOrthogonalOn (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1)
      (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))
      (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1)) := by
  refine isMonicOrthogonalOn_gramSchmidt (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) ?_ ?_
  · intro k
    have hcont : Continuous (fun x : ℝ ↦ x ^ k * (1 : ℝ)) :=
      (continuous_pow k).mul continuous_const
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · intro Q hQ
    have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
    have hdiff : ((Set.Ioo (0 : ℝ) 1) \ (Q.roots.toFinset : Set ℝ)).Nonempty :=
      (hinf.sdiff Q.roots.toFinset.finite_toSet).nonempty
    obtain ⟨x₀, hx₀_mem, hx₀_not_root⟩ := hdiff
    have hx₀_ne : Q.eval x₀ ≠ 0 := by
      intro heval
      apply hx₀_not_root
      simp [Multiset.mem_toFinset, mem_roots hQ, heval]
    have hpos_x₀ : 0 < (Q.eval x₀) ^ 2 * (1 : ℝ) := by
      rw [mul_one]
      exact sq_pos_of_ne_zero hx₀_ne
    have hcont : Continuous (fun x : ℝ ↦ (Q.eval x) ^ 2 * (1 : ℝ)) :=
      (Q.continuous.pow 2).mul continuous_const
    have hint_pos : 0 < ∫ x in (0 : ℝ)..1, (Q.eval x) ^ 2 * (1 : ℝ) :=
      intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
        (fun x _ ↦ by positivity) ⟨x₀, Set.Ioo_subset_Icc_self hx₀_mem, hpos_x₀⟩
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      at hint_pos
    exact hint_pos

/-- Negative non-vacuity witness for `IsMonicOrthogonalOn`: the identically zero weight admits no
monic orthogonal polynomial sequence on any set `s`. -/
theorem not_isMonicOrthogonalOn_zero_weight (s : Set ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) :
    ¬ IsMonicOrthogonalOn s (fun _ ↦ 0) P h := by
  intro hO
  have hpos := hO.normSq_pos 0
  have hzero : h 0 = 0 := by
    have h0 := hO.integral_sq_eq 0
    simp at h0
    exact h0.symm
  linarith

/-- Positive non-vacuity witness for `SatisfiesPearsonEquation`: the exponential weight
`w(x) = exp (-x)` satisfies `(1 · w)' = (-1) · w` on `Set.Ioi 0`. -/
theorem satisfiesPearsonEquation_exp_neg :
    SatisfiesPearsonEquation (Set.Ioi (0 : ℝ)) (fun x ↦ Real.exp (-x))
      (fun _ ↦ 1) (fun _ ↦ -1) := by
  intro x _
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)

/-- Negative non-vacuity witness for `SatisfiesPearsonEquation`: the constant weight `w = 1` does
not satisfy `(1 · w)' = 1 · w` on `Set.Ioi 0`. -/
theorem not_satisfiesPearsonEquation_const_one :
    ¬ SatisfiesPearsonEquation (Set.Ioi (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro hP
  have hd := hP 1 zero_lt_one
  have h0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ) * 1) 0 1 := hasDerivAt_const 1 _
  have heq : (0 : ℝ) = 1 * 1 := h0.unique hd
  norm_num at heq

end Polynomial

end
