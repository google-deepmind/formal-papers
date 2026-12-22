module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Lattice

import PaperLib.Analysis.Polynomial.Bernstein

/-!
# Bernstein–Kantorovich Polynomial Operators

Algebraic and order-theoretic foundations of the Bernstein–Kantorovich polynomial operators
`PaperLib.Polynomial.bernsteinKantorovich` on `ℝ[X]` and their bundled positive linear operator
representation `PaperLib.Approximation.bernsteinKantorovichPosLinearMap` on `C(unitInterval, ℝ)`.

For `n : ℕ` and `f : ℝ → ℝ`, the `n`-th Bernstein–Kantorovich polynomial replaces nodal evaluations
of `f` in the Bernstein polynomial by cell averages `(n + 1) * ∫ t in k/(n+1)..(k+1)/(n+1), f t`
against the Bernstein basis `bernsteinPolynomial ℝ n k`. We establish:
- Evaluation expansions, `[0, 1]` congruence invariance, and polynomial degree bound `≤ n` in
  `WithBot ℕ`.
- Constant reproduction, scalar homogeneity, negation, and `L¹([0, 1])` additivity/subtractivity.
- Positivity, monotonicity, pointwise absolute-value domination, and uniform boundedness on
  `Set.Icc (0 : ℝ) 1`.
- Exact `L¹([0, 1])` integral preservation
  `∫ x in 0..1, (PaperLib.Polynomial.bernsteinKantorovich n f).eval x = ∫ t in 0..1, f t`.
- Bundling on `C(unitInterval, ℝ)` as a positive linear operator
  `PaperLib.Approximation.bernsteinKantorovichPosLinearMap` fixing `1` with operator norm bound
  `‖PaperLib.Approximation.bernsteinKantorovichPosLinearMap n g‖ ≤ ‖g‖`.

## Main definitions

- `PaperLib.Polynomial.bernsteinKantorovich`: the `n`-th Bernstein–Kantorovich polynomial operator
  mapping `f : ℝ → ℝ` to `ℝ[X]`.
- `PaperLib.Approximation.bernsteinKantorovichPosLinearMap`: bundled positive linear map
  `C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)`.

## Main results

- `PaperLib.Polynomial.bernsteinKantorovich_def`,
  `PaperLib.Polynomial.eval_bernsteinKantorovich_eq_sum_bernsteinPolynomial`,
  `PaperLib.Polynomial.eval_bernsteinKantorovich`,
  `PaperLib.Polynomial.bernsteinKantorovich_congr`,
  `PaperLib.Polynomial.degree_bernsteinKantorovich_le`.
- `PaperLib.Polynomial.bernsteinKantorovich_zero`,
  `PaperLib.Polynomial.bernsteinKantorovich_const`,
  `PaperLib.Polynomial.bernsteinKantorovich_one`,
  `PaperLib.Polynomial.bernsteinKantorovich_const_mul`,
  `PaperLib.Polynomial.bernsteinKantorovich_smul`,
  `PaperLib.Polynomial.bernsteinKantorovich_neg`,
  `PaperLib.Polynomial.bernsteinKantorovich_add`,
  `PaperLib.Polynomial.bernsteinKantorovich_sub`.
- `PaperLib.Polynomial.eval_bernsteinKantorovich_nonneg`,
  `PaperLib.Polynomial.eval_bernsteinKantorovich_mono`,
  `PaperLib.Polynomial.abs_eval_bernsteinKantorovich_le`,
  `PaperLib.Polynomial.abs_eval_bernsteinKantorovich_le_of_bdd`,
  `PaperLib.Polynomial.integral_eval_bernsteinKantorovich`.
- `PaperLib.Approximation.bernsteinKantorovichPosLinearMap_def`,
  `PaperLib.Approximation.bernsteinKantorovichPosLinearMap_apply`,
  `PaperLib.Approximation.bernsteinKantorovichPosLinearMap_restrict`,
  `PaperLib.Approximation.bernsteinKantorovichPosLinearMap_one`,
  `PaperLib.Approximation.norm_bernsteinKantorovichPosLinearMap_le`.

## References

- L. V. Kantorovich (1930).
- R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993,
  `doi:10.1007/978-3-662-02888-9`.
- F. Altomare and M. Campiti, *Korovkin-type Approximation Theory and its Applications*,
  De Gruyter, 1994, `doi:10.1515/9783110884586`.
- Z. Ditzian and V. Totik, *Moduli of Smoothness*, Springer, 1987,
  `doi:10.1007/978-1-4612-4778-4`.
- C. P. May, *Saturation and Inverse Theorems for Combinations of a Class of Exponential-Type
  Operators*, *Canad. J. Math.* 28 (1976), 1224–1250, `doi:10.4153/cjm-1976-123-8`.
* Sorin G. Gal, *Semi-discrete Gruss-Voronovskaya-type and Gruss-type estimates for
  Bernstein-Kantorovich polynomials*, arXiv:2010.02697 (2020) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped _root_.Polynomial unitInterval

namespace PaperLib.Polynomial

open _root_.Polynomial

private lemma bk_subinterval_le (n k : ℕ) :
    (k : ℝ) / ((n : ℝ) + 1) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) :=
  div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma bk_subinterval_Icc_subset {n k : ℕ} (hk : k ≤ n) :
    Set.Icc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rintro t ⟨ht0, ht1⟩
  exact ⟨(div_nonneg (Nat.cast_nonneg k) hn1.le).trans ht0,
    ht1.trans ((div_le_one hn1).mpr (by exact_mod_cast Nat.succ_le_succ hk))⟩

private lemma bk_subinterval_uIcc_subset {n k : ℕ} (hk : k ≤ n) :
    Set.uIcc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [Set.uIcc_of_le (bk_subinterval_le n k)]
  exact bk_subinterval_Icc_subset hk

private lemma bk_intervalIntegrable {n k : ℕ} (hk : k ≤ n) {f : ℝ → ℝ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable f volume
      ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) :=
  (hf.mono_set (bk_subinterval_uIcc_subset hk)).intervalIntegrable

private lemma degree_one_sub_X_pow_le (m : ℕ) :
    ((1 - _root_.Polynomial.X : ℝ[X]) ^ m).degree ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hsub : (1 - _root_.Polynomial.X : ℝ[X]).degree ≤ 1 :=
      (degree_sub_le 1 _root_.Polynomial.X).trans (by simp)
    refine (degree_mul_le _ _).trans ((add_le_add ih hsub).trans ?_)
    exact_mod_cast le_rfl

private lemma degree_bernsteinPolynomial_real_le (n k : ℕ) :
    (bernsteinPolynomial ℝ n k).degree ≤ n := by
  by_cases hkn : k ≤ n
  · rw [bernsteinPolynomial]
    have h1 : ((n.choose k : ℝ[X]) * _root_.Polynomial.X ^ k).degree ≤ (k : WithBot ℕ) :=
      (degree_mul_le _ _).trans
        ((add_le_add (degree_natCast_le (n.choose k)) (degree_X_pow_le k)).trans (by simp))
    refine (degree_mul_le _ _).trans ((add_le_add h1 (degree_one_sub_X_pow_le (n - k))).trans ?_)
    exact_mod_cast (Nat.add_sub_of_le hkn).le
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hkn), degree_zero]
    exact bot_le

/-- The `n`-th Bernstein–Kantorovich polynomial operator $K_n(f) \in \mathbb{R}[X]$, replacing
pointwise nodal evaluations in the Bernstein polynomial by cell averages of $f$ over
$[k / (n + 1), (k + 1) / (n + 1)]$ for $0 \le k \le n$. -/
noncomputable def bernsteinKantorovich (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    _root_.Polynomial.C (((n : ℝ) + 1) *
      ∫ t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1), f t) *
      bernsteinPolynomial ℝ n k

/-- Definitional equation for `PaperLib.Polynomial.bernsteinKantorovich`. -/
lemma bernsteinKantorovich_def (n : ℕ) (f : ℝ → ℝ) :
    bernsteinKantorovich n f =
      ∑ k ∈ Finset.range (n + 1),
        _root_.Polynomial.C (((n : ℝ) + 1) *
          ∫ t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1), f t) *
          bernsteinPolynomial ℝ n k :=
  by rfl

/-- Pointwise evaluation of `PaperLib.Polynomial.bernsteinKantorovich n f` in terms of
`bernsteinPolynomial ℝ n k`. -/
theorem eval_bernsteinKantorovich_eq_sum_bernsteinPolynomial (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (bernsteinKantorovich n f).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (bernsteinPolynomial ℝ n k).eval x *
          (((n : ℝ) + 1) *
            ∫ t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1), f t) := by
  rw [bernsteinKantorovich_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, mul_comm]

/-- Pointwise binomial expansion of `(PaperLib.Polynomial.bernsteinKantorovich n f).eval x` at
`x : ℝ`. -/
@[simp, grind =]
theorem eval_bernsteinKantorovich (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (bernsteinKantorovich n f).eval x =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) *
          (((n : ℝ) + 1) *
            ∫ t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1), f t) := by
  rw [eval_bernsteinKantorovich_eq_sum_bernsteinPolynomial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [bernsteinPolynomial]

/-- `PaperLib.Polynomial.bernsteinKantorovich n f` depends only on the values of `f` on
`Set.Icc (0 : ℝ) 1`. -/
theorem bernsteinKantorovich_congr {n : ℕ} {f g : ℝ → ℝ}
    (h : Set.EqOn f g (Set.Icc (0 : ℝ) 1)) :
    bernsteinKantorovich n f = bernsteinKantorovich n g := by
  rw [bernsteinKantorovich_def, bernsteinKantorovich_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [intervalIntegral.integral_congr (h.mono (bk_subinterval_uIcc_subset hkn))]

/-- The polynomial `PaperLib.Polynomial.bernsteinKantorovich n f` has degree at most `n` in
`WithBot ℕ`. -/
theorem degree_bernsteinKantorovich_le (n : ℕ) (f : ℝ → ℝ) :
    (bernsteinKantorovich n f).degree ≤ (n : WithBot ℕ) := by
  rw [bernsteinKantorovich_def]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
  exact (degree_mul_le _ _).trans
    ((add_le_add degree_C_le (degree_bernsteinPolynomial_real_le n k)).trans (by simp))

/-- `PaperLib.Polynomial.bernsteinKantorovich n` maps the zero function to `0`. -/
@[simp, grind =]
theorem bernsteinKantorovich_zero (n : ℕ) : bernsteinKantorovich n 0 = 0 := by
  simp [bernsteinKantorovich_def]

/-- `PaperLib.Polynomial.bernsteinKantorovich n` reproduces every constant function `fun _ ↦ c`
as `_root_.Polynomial.C c`. -/
@[simp]
theorem bernsteinKantorovich_const (n : ℕ) (c : ℝ) :
    bernsteinKantorovich n (fun _ ↦ c) = _root_.Polynomial.C c := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [bernsteinKantorovich_def]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n : ℝ) + 1) *
        (∫ _t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1), c) = c := fun k _ ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hn1]
    ring
  calc
    ∑ k ∈ Finset.range (n + 1),
        _root_.Polynomial.C (((n : ℝ) + 1) *
          ∫ _t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1), c) *
          bernsteinPolynomial ℝ n k
      = ∑ k ∈ Finset.range (n + 1), _root_.Polynomial.C c * bernsteinPolynomial ℝ n k :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hterm k hk]
    _ = _root_.Polynomial.C c * ∑ k ∈ Finset.range (n + 1), bernsteinPolynomial ℝ n k := by
          rw [← Finset.mul_sum]
    _ = _root_.Polynomial.C c := by rw [bernsteinPolynomial.sum, mul_one]

/-- `PaperLib.Polynomial.bernsteinKantorovich n` maps the constant function `1` to `1`. -/
@[simp, grind =]
theorem bernsteinKantorovich_one (n : ℕ) : bernsteinKantorovich n 1 = 1 := by
  rw [Pi.one_def, bernsteinKantorovich_const, map_one]

/-- Left multiplication of `f` by a constant `c` pulls out of
`PaperLib.Polynomial.bernsteinKantorovich n` as `_root_.Polynomial.C c`. -/
theorem bernsteinKantorovich_const_mul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    bernsteinKantorovich n (fun t ↦ c * f t) =
      _root_.Polynomial.C c * bernsteinKantorovich n f := by
  rw [bernsteinKantorovich_def, bernsteinKantorovich_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, mul_left_comm ((n : ℝ) + 1) c, map_mul, mul_assoc]

/-- Real scalar homogeneity of `PaperLib.Polynomial.bernsteinKantorovich n`. -/
theorem bernsteinKantorovich_smul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    bernsteinKantorovich n (c • f) = c • bernsteinKantorovich n f := by
  rw [Pi.smul_def]
  simp_rw [smul_eq_mul]
  rw [bernsteinKantorovich_const_mul, Algebra.smul_def, C_eq_algebraMap]

/-- Negation commutes with `PaperLib.Polynomial.bernsteinKantorovich n`. -/
theorem bernsteinKantorovich_neg (n : ℕ) (f : ℝ → ℝ) :
    bernsteinKantorovich n (-f) = -bernsteinKantorovich n f := by
  simpa [Pi.neg_def] using bernsteinKantorovich_const_mul n (-1) f

/-- Additivity of `PaperLib.Polynomial.bernsteinKantorovich n` for functions integrable on
`Set.Icc (0 : ℝ) 1`. -/
theorem bernsteinKantorovich_add {n : ℕ} {f g : ℝ → ℝ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1))
    (hg : MeasureTheory.IntegrableOn g (Set.Icc (0 : ℝ) 1)) :
    bernsteinKantorovich n (f + g) = bernsteinKantorovich n f + bernsteinKantorovich n g := by
  rw [bernsteinKantorovich_def, bernsteinKantorovich_def, bernsteinKantorovich_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  change _root_.Polynomial.C (((n : ℝ) + 1) *
      ∫ t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1), (f t + g t)) *
      bernsteinPolynomial ℝ n k = _
  rw [intervalIntegral.integral_add (bk_intervalIntegrable hkn hf) (bk_intervalIntegrable hkn hg),
    mul_add, map_add, add_mul]

/-- Subtractivity of `PaperLib.Polynomial.bernsteinKantorovich n` for functions integrable on
`Set.Icc (0 : ℝ) 1`. -/
theorem bernsteinKantorovich_sub {n : ℕ} {f g : ℝ → ℝ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1))
    (hg : MeasureTheory.IntegrableOn g (Set.Icc (0 : ℝ) 1)) :
    bernsteinKantorovich n (f - g) = bernsteinKantorovich n f - bernsteinKantorovich n g := by
  rw [sub_eq_add_neg, bernsteinKantorovich_add hf hg.neg, bernsteinKantorovich_neg,
    ← sub_eq_add_neg]

/-- Positivity of `PaperLib.Polynomial.bernsteinKantorovich n`: if `0 ≤ f t` on `[0, 1]`, then
`0 ≤ (PaperLib.Polynomial.bernsteinKantorovich n f).eval x` for all `x ∈ [0, 1]`. -/
theorem eval_bernsteinKantorovich_nonneg {n : ℕ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (bernsteinKantorovich n f).eval x := by
  rw [eval_bernsteinKantorovich_eq_sum_bernsteinPolynomial]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine mul_nonneg (bernsteinPolynomial_eval_nonneg hx.1 hx.2) (mul_nonneg (by positivity) ?_)
  exact intervalIntegral.integral_nonneg (bk_subinterval_le n k) fun t ht ↦
    hf t (bk_subinterval_Icc_subset hkn ht)

/-- Pointwise monotonicity of `(PaperLib.Polynomial.bernsteinKantorovich n ·).eval x` on `[0, 1]`
for integrable functions satisfying `f ≤ g` on `[0, 1]`. -/
theorem eval_bernsteinKantorovich_mono {n : ℕ} {f g : ℝ → ℝ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1))
    (hg : MeasureTheory.IntegrableOn g (Set.Icc (0 : ℝ) 1))
    (hfg : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ g t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (bernsteinKantorovich n f).eval x ≤ (bernsteinKantorovich n g).eval x := by
  rw [← sub_nonneg, ← eval_sub, ← bernsteinKantorovich_sub hg hf]
  exact eval_bernsteinKantorovich_nonneg (fun t ht ↦ sub_nonneg.mpr (hfg t ht)) hx

/-- Pointwise absolute-value domination `|(PaperLib.Polynomial.bernsteinKantorovich n f).eval x| ≤
(PaperLib.Polynomial.bernsteinKantorovich n |f|).eval x` on `[0, 1]` for integrable `f`. -/
theorem abs_eval_bernsteinKantorovich_le {n : ℕ} {f : ℝ → ℝ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(bernsteinKantorovich n f).eval x| ≤ (bernsteinKantorovich n (fun t ↦ |f t|)).eval x := by
  have hf_abs : MeasureTheory.IntegrableOn (fun t ↦ |f t|) (Set.Icc (0 : ℝ) 1) := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using hf.norm
  refine abs_le.mpr ⟨?_, eval_bernsteinKantorovich_mono hf hf_abs (fun t _ ↦ le_abs_self (f t)) hx⟩
  have hneg := eval_bernsteinKantorovich_mono (n := n) hf_abs.neg hf (fun t _ ↦ neg_abs_le (f t)) hx
  rwa [bernsteinKantorovich_neg, eval_neg] at hneg

/-- Pointwise uniform bound `|(PaperLib.Polynomial.bernsteinKantorovich n f).eval x| ≤ M` on
`[0, 1]` when `|f t| ≤ M` on `[0, 1]` and `f` is integrable on `[0, 1]`. -/
theorem abs_eval_bernsteinKantorovich_le_of_bdd {n : ℕ} {f : ℝ → ℝ} {M : ℝ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(bernsteinKantorovich n f).eval x| ≤ M := by
  have hf_abs : MeasureTheory.IntegrableOn (fun t ↦ |f t|) (Set.Icc (0 : ℝ) 1) := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using hf.norm
  have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ M) (Set.Icc (0 : ℝ) 1) :=
    MeasureTheory.integrableOn_const isCompact_Icc.measure_ne_top
  refine (abs_eval_bernsteinKantorovich_le hf hx).trans ?_
  exact (eval_bernsteinKantorovich_mono hf_abs hconst hM hx).trans_eq (by simp)

/-- Exact `L¹([0, 1])` integral preservation:
`∫ x in 0..1, (PaperLib.Polynomial.bernsteinKantorovich n f).eval x = ∫ t in 0..1, f t` for
integrable `f`. -/
theorem integral_eval_bernsteinKantorovich {n : ℕ} {f : ℝ → ℝ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, (bernsteinKantorovich n f).eval x) = ∫ t in (0 : ℝ)..1, f t := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / ((n : ℝ) + 1)
  simp_rw [eval_bernsteinKantorovich_eq_sum_bernsteinPolynomial n f]
  have hint_poly : ∀ k ∈ Finset.range (n + 1),
      IntervalIntegrable
        (fun x : ℝ ↦
          (bernsteinPolynomial ℝ n k).eval x *
            (((n : ℝ) + 1) * ∫ t in a k..((k : ℝ) + 1) / ((n : ℝ) + 1), f t))
        volume 0 1 := fun k _ ↦
    ((bernsteinPolynomial ℝ n k).continuous.mul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hint_poly]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (∫ x in (0 : ℝ)..1,
        (bernsteinPolynomial ℝ n k).eval x *
          (((n : ℝ) + 1) * ∫ t in a k..((k : ℝ) + 1) / ((n : ℝ) + 1), f t)) =
        ∫ t in a k..a (k + 1), f t := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_mul_const, integral_eval_bernsteinPolynomial n k hkn,
      one_div, inv_mul_cancel_left₀ hn1]
    simp [a, Nat.cast_add_one]
  rw [Finset.sum_congr rfl hterm,
    intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ by
      simpa only [a, Nat.cast_add_one] using bk_intervalIntegrable (Nat.lt_succ_iff.mp hk) hf]
  simp [a, div_self hn1]

end PaperLib.Polynomial

namespace PaperLib.Approximation

private lemma integrableOn_comp_projIcc (g : C(unitInterval, ℝ)) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ g (Set.projIcc 0 1 zero_le_one t))
      (Set.Icc (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    ((g.continuous.comp continuous_projIcc).intervalIntegrable 0 1)

/-- The `n`-th Bernstein–Kantorovich operator bundled as a positive linear map on
`C(unitInterval, ℝ)`. -/
noncomputable def bernsteinKantorovichPosLinearMap (n : ℕ) :
    C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun g :=
        (PaperLib.Polynomial.bernsteinKantorovich n
          (fun t ↦ g (Set.projIcc 0 1 zero_le_one t))).toContinuousMapOn unitInterval
      map_add' f g := by
        have hadd :
            (fun t : ℝ ↦ (f + g) (Set.projIcc 0 1 zero_le_one t)) =
              (fun t ↦ f (Set.projIcc 0 1 zero_le_one t)) +
                fun t ↦ g (Set.projIcc 0 1 zero_le_one t) := rfl
        rw [hadd, PaperLib.Polynomial.bernsteinKantorovich_add
          (integrableOn_comp_projIcc f) (integrableOn_comp_projIcc g)]
        ext x
        simp [_root_.Polynomial.toContinuousMapOn, _root_.Polynomial.toContinuousMap]
      map_smul' c g := by
        have hsmul :
            (fun t : ℝ ↦ (c • g) (Set.projIcc 0 1 zero_le_one t)) =
              c • fun t ↦ g (Set.projIcc 0 1 zero_le_one t) := rfl
        rw [hsmul, PaperLib.Polynomial.bernsteinKantorovich_smul]
        ext x
        simp [_root_.Polynomial.toContinuousMapOn, _root_.Polynomial.toContinuousMap] }
    fun g hg ↦ ContinuousMap.le_def.mpr fun x ↦
      PaperLib.Polynomial.eval_bernsteinKantorovich_nonneg (fun t _ ↦ hg _) x.property

/-- Definitional equation for `PaperLib.Approximation.bernsteinKantorovichPosLinearMap`. -/
lemma bernsteinKantorovichPosLinearMap_def (n : ℕ) (g : C(unitInterval, ℝ)) :
    bernsteinKantorovichPosLinearMap n g =
      (PaperLib.Polynomial.bernsteinKantorovich n
        (fun t ↦ g (Set.projIcc 0 1 zero_le_one t))).toContinuousMapOn unitInterval :=
  by rfl

/-- Pointwise evaluation of `PaperLib.Approximation.bernsteinKantorovichPosLinearMap n g` at
`x : unitInterval`. -/
@[simp, grind =]
theorem bernsteinKantorovichPosLinearMap_apply (n : ℕ) (g : C(unitInterval, ℝ))
    (x : unitInterval) :
    bernsteinKantorovichPosLinearMap n g x =
      (PaperLib.Polynomial.bernsteinKantorovich n
        (fun t ↦ g (Set.projIcc 0 1 zero_le_one t))).eval (x : ℝ) :=
  by rfl

/-- Bridge identifying `PaperLib.Approximation.bernsteinKantorovichPosLinearMap n` on the
continuous restriction of `f : ℝ → ℝ` to `unitInterval` with
`(PaperLib.Polynomial.bernsteinKantorovich n f).eval`. -/
theorem bernsteinKantorovichPosLinearMap_restrict (n : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (x : unitInterval) :
    bernsteinKantorovichPosLinearMap n ⟨unitInterval.domRestrict f, hf.domRestrict⟩ x =
      (PaperLib.Polynomial.bernsteinKantorovich n f).eval (x : ℝ) := by
  rw [bernsteinKantorovichPosLinearMap_apply]
  refine congrArg (_root_.Polynomial.eval (x : ℝ))
    (PaperLib.Polynomial.bernsteinKantorovich_congr fun t ht ↦ ?_)
  simp [Set.projIcc_of_mem zero_le_one ht]

/-- `PaperLib.Approximation.bernsteinKantorovichPosLinearMap n` fixes the constant function `1`. -/
@[simp, grind =]
theorem bernsteinKantorovichPosLinearMap_one (n : ℕ) :
    bernsteinKantorovichPosLinearMap n 1 = 1 := by
  ext x
  simp

/-- Uniform contractive operator-norm bound
`‖PaperLib.Approximation.bernsteinKantorovichPosLinearMap n g‖ ≤ ‖g‖` on `C(unitInterval, ℝ)`. -/
theorem norm_bernsteinKantorovichPosLinearMap_le (n : ℕ) (g : C(unitInterval, ℝ)) :
    ‖bernsteinKantorovichPosLinearMap n g‖ ≤ ‖g‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦ ?_
  rw [bernsteinKantorovichPosLinearMap_apply, Real.norm_eq_abs]
  exact PaperLib.Polynomial.abs_eval_bernsteinKantorovich_le_of_bdd (integrableOn_comp_projIcc g)
    (fun t _ ↦ g.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one t)) x.property

end PaperLib.Approximation
