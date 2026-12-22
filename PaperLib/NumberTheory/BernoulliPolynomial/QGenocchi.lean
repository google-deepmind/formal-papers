module

public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Field and Real $q$-Brackets, Weighted $q$-Bernstein Operators, and Generalized $(h, q)$-Genocchi

This module develops field-level $q$-brackets `qBracket` for integer arguments, real analytic
$q$-brackets `Real.qBracket`, weighted $q$-Bernstein polynomials `Real.weightedQBernstein` and
linear operators `Real.weightedQBernsteinOp` on $C([0, 1], \mathbb{R})$, and generalized
$(h, q)$-Genocchi numbers `hqGenocchiNumber` and $q$-Genocchi numbers `qGenocchiNumber` over
arbitrary fields, together with specialization bridges back to Mathlib's `bernsteinPolynomial` /
`bernstein` and `genocchiNumber`:
* `qBracket`: signed $q$-bracket over any `[Field K]` extending `QAnalogue.qInt` to negative
  integers (matching `QAnalogue.signedQInt` for `q ≠ 0`), satisfying `[x]_1 = x` in every
  characteristic and `qBracket q⁻¹ (1 - x) = -q * qBracket q (x - 1)` without requiring `q ≠ 1`;
* `Real.qBracket`, `Real.weightedQBernstein`, `Real.weightedQBernsteinMap`,
  `Real.weightedQBernsteinOp`: real $q$-bracket, weighted $q$-Bernstein polynomials
  $B_{k,n}^{(\alpha)}(x \mid q) = \binom{n}{k}[x]_{q^\alpha}^k [1 - x]_{q^{-\alpha}}^{n-k}$,
  symmetry $B_{k,n}^{(\alpha)}(x \mid q) = B_{n-k,n}^{(\alpha)}(1 - x \mid q^{-1})$, partition of
  unity, and reduction to Mathlib's `bernsteinPolynomial` and `bernstein` at $q = 1$ and
  $\alpha = 0$;
* `hqGenocchiNumber`, `qGenocchiNumber`: recursive $(h, q)$-Genocchi numbers $G_{n,q}^{(h)}$ and
  $q$-Genocchi numbers $G_{n,q} = G_{n,q}^{(1)}$, umbral recurrence and uniqueness, specialization
  at $q = 1$ to `genocchiNumber`, and explicit positive and negative witnesses.

## Main declarations

- `qBracket`, `qBracket_eq_signedQInt`, `qBracket_one_left`, `one_sub_mul_qBracket`,
  `qBracket_eq_div`, `qBracket_add`, `qBracket_neg`, `qBracket_inv_one_sub`, `map_qBracket`:
  field-level integer $q$-brackets and their algebraic identities
- `Real.qBracket`, `Real.qBracket_intCast`, `Real.qBracket_nonneg`, `Real.qBracket_add`,
  `Real.qBracket_one_sub_inv`, `Real.qBracket_inv_one_sub_rpow`, `Real.continuous_qBracket`:
  real $q$-brackets and analytic properties
- `Real.weightedQBernstein`, `Real.weightedQBernsteinMap`, `Real.weightedQBernsteinOp`,
  `Real.weightedQBernstein_nonneg`, `Real.weightedQBernstein_symm`, `Real.sum_weightedQBernstein`,
  `Real.weightedQBernstein_one_left`, `Real.weightedQBernstein_alpha_zero`,
  `Real.weightedQBernsteinMap_one_left`: weighted $q$-Bernstein polynomials, linear operators on
  $C([0, 1], \mathbb{R})$, symmetry, partition of unity, and classical Bernstein bridges
- `hqGenocchiNumber`, `qGenocchiNumber`, `hqGenocchiNumber_one`, `hqGenocchiNumber_umbral`,
  `eq_hqGenocchiNumber_of_umbral`, `qGenocchiNumber_umbral`, `hqGenocchiNumber_one_left`,
  `qGenocchiNumber_one_left`: generalized $(h, q)$-Genocchi and $q$-Genocchi numbers, umbral
  recurrence and uniqueness, and bridge to classical `genocchiNumber`

## References

* Serkan Araci, Mehmet Acikgoz, Aynur Gursul, *Analytic Continuation of weighted q-Genocchi
  numbers and polynomials*, arXiv:1204.1996 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

section FieldQBracket

variable {K : Type*} [Field K]

/-- Field-level integer $q$-bracket $[x]_q \in K$ for $q \in K$ and $x \in \mathbb{Z}$, extending
`QAnalogue.qInt` on $\mathbb{N}$ by $[-(n + 1)]_q = -(q^{-1})^{n + 1} [n + 1]_q$ for $q \neq 0$
(and $0$ at $q = 0$). -/
noncomputable def qBracket (q : K) : ℤ → K
  | Int.ofNat n => QAnalogue.qInt q n
  | Int.negSucc n =>
    @ite K (q = 0) (Classical.propDecidable _) 0 (-((q⁻¹) ^ (n + 1) * QAnalogue.qInt q (n + 1)))

/-- Structural unfolding of `qBracket`. -/
theorem qBracket_def (q : K) (x : ℤ) :
    qBracket q x =
      match x with
      | Int.ofNat n => QAnalogue.qInt q n
      | Int.negSucc n =>
        @ite K (q = 0) (Classical.propDecidable _) 0
          (-((q⁻¹) ^ (n + 1) * QAnalogue.qInt q (n + 1))) := by
  cases x <;> rfl

/-- On natural numbers $n \in \mathbb{N}$, `qBracket` coincides with `QAnalogue.qInt`. -/
@[simp, grind =] theorem qBracket_natCast (q : K) (n : ℕ) :
    qBracket q (n : ℤ) = QAnalogue.qInt q n := rfl

/-- Base case $[0]_q = 0$ for `qBracket`. -/
@[simp, grind =] theorem qBracket_zero (q : K) : qBracket q 0 = 0 :=
  QAnalogue.qInt_zero q

/-- Evaluation $[1]_q = 1$ for `qBracket`. -/
@[simp, grind =] theorem qBracket_one (q : K) : qBracket q 1 = 1 :=
  QAnalogue.qInt_one_right q

/-- Evaluation $[2]_q = 1 + q$ for `qBracket`. -/
theorem qBracket_two (q : K) : qBracket q 2 = 1 + q := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, qBracket_natCast, QAnalogue.qInt_succ',
    QAnalogue.qInt_one_right, mul_one]

/-- For nonzero $q \in K$, `qBracket q x` coincides with `QAnalogue.signedQInt` at
`Units.mk0 q hq`. -/
theorem qBracket_eq_signedQInt {q : K} (hq : q ≠ 0) (x : ℤ) :
    qBracket q x = QAnalogue.signedQInt (Units.mk0 q hq) x := by
  cases x with
  | ofNat n =>
    change qBracket q (n : ℤ) = QAnalogue.signedQInt (Units.mk0 q hq) (n : ℤ)
    rw [qBracket_natCast, QAnalogue.signedQInt_natCast, Units.val_mk0]
  | negSucc n =>
    rw [qBracket_def]
    simp [hq, QAnalogue.signedQInt_negSucc]

/-- Specialization $[x]_1 = x$ at $q = 1$ for all $x \in \mathbb{Z}$ over any field `K` (in
arbitrary characteristic). -/
@[simp, grind =] theorem qBracket_one_left (x : ℤ) : qBracket (1 : K) x = (x : K) := by
  rw [qBracket_eq_signedQInt (one_ne_zero : (1 : K) ≠ 0), Units.mk0_one,
    QAnalogue.signedQInt_one_left]

/-- Left telescoping identity $(1 - q) [x]_q = 1 - q^x$ for $q \neq 0$ and $x \in \mathbb{Z}$. -/
theorem one_sub_mul_qBracket {q : K} (hq : q ≠ 0) (x : ℤ) :
    (1 - q) * qBracket q x = 1 - q ^ x := by
  simpa [qBracket_eq_signedQInt hq] using QAnalogue.one_sub_mul_signedQInt (Units.mk0 q hq) x

/-- Explicit rational formula $[x]_q = (1 - q^x) / (1 - q)$ for $q \neq 0$ and $q \neq 1$. -/
theorem qBracket_eq_div {q : K} (hq : q ≠ 0) (hq1 : q ≠ 1) (x : ℤ) :
    qBracket q x = (1 - q ^ x) / (1 - q) := by
  refine (eq_div_iff (sub_ne_zero.mpr (Ne.symm hq1))).mpr ?_
  rw [mul_comm, one_sub_mul_qBracket hq x]

/-- Addition law $[x + y]_q = [x]_q + q^x [y]_q$ for $q \neq 0$ and $x, y \in \mathbb{Z}$. -/
theorem qBracket_add {q : K} (hq : q ≠ 0) (x y : ℤ) :
    qBracket q (x + y) = qBracket q x + q ^ x * qBracket q y := by
  simpa [qBracket_eq_signedQInt hq] using QAnalogue.signedQInt_add (Units.mk0 q hq) x y

/-- Negation law $[-x]_q = -(q^{-x} [x]_q)$ for $q \neq 0$ and $x \in \mathbb{Z}$. -/
theorem qBracket_neg {q : K} (hq : q ≠ 0) (x : ℤ) :
    qBracket q (-x) = -(q ^ (-x) * qBracket q x) := by
  simpa [qBracket_eq_signedQInt hq] using QAnalogue.signedQInt_neg (Units.mk0 q hq) x

/-- Evaluation $[-1]_q = -q^{-1}$ for $q \neq 0$. -/
theorem qBracket_neg_one {q : K} (hq : q ≠ 0) : qBracket q (-1) = -q⁻¹ := by
  rw [qBracket_neg hq 1, qBracket_one, mul_one, zpow_neg_one]

/-- Successor recurrence $[x + 1]_q = [x]_q + q^x$ for $q \neq 0$ and $x \in \mathbb{Z}$. -/
theorem qBracket_succ {q : K} (hq : q ≠ 0) (x : ℤ) :
    qBracket q (x + 1) = qBracket q x + q ^ x := by
  simpa [qBracket_eq_signedQInt hq] using QAnalogue.signedQInt_succ (Units.mk0 q hq) x

/-- Predecessor recurrence $[x - 1]_q = [x]_q - q^{x - 1}$ for $q \neq 0$ and $x \in \mathbb{Z}$. -/
theorem qBracket_sub_one {q : K} (hq : q ≠ 0) (x : ℤ) :
    qBracket q (x - 1) = qBracket q x - q ^ (x - 1) := by
  simpa [qBracket_eq_signedQInt hq] using QAnalogue.signedQInt_sub_one (Units.mk0 q hq) x

/-- Reflection identity $[1 - x]_{q^{-1}} = -q [x - 1]_q$ for $q \neq 0$ and $x \in \mathbb{Z}$
(valid without assuming $q \neq 1$). -/
theorem qBracket_inv_one_sub {q : K} (hq : q ≠ 0) (x : ℤ) :
    qBracket q⁻¹ (1 - x) = -q * qBracket q (x - 1) := by
  by_cases hq1 : q = 1
  · subst hq1; simp only [inv_one, qBracket_one_left, Int.cast_sub, Int.cast_one]; ring
  · have hqinv : q⁻¹ ≠ 0 := inv_ne_zero hq
    have hqinv1 : q⁻¹ ≠ 1 := inv_ne_one.mpr hq1
    rw [qBracket_eq_div hqinv hqinv1, qBracket_eq_div hq hq1, inv_zpow, ← zpow_neg, neg_sub]
    have h1q : (1 : K) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    have h1qi : (1 : K) - q⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hqinv1)
    field_simp
    ring

/-- Every ring homomorphism between fields preserves `qBracket` for nonzero $q$. -/
theorem map_qBracket {L : Type*} [Field L] (f : K →+* L) {q : K} (hq : q ≠ 0) (x : ℤ) :
    f (qBracket q x) = qBracket (f q) x := by
  have hfq : f q ≠ 0 := (map_ne_zero f).mpr hq
  rw [qBracket_eq_signedQInt hq, qBracket_eq_signedQInt hfq, QAnalogue.map_signedQInt]
  congr 1; exact Units.ext rfl

end FieldQBracket

namespace Real

section RealQBracket

/-- Real $q$-bracket $[x]_q \in \mathbb{R}$ for $q, x \in \mathbb{R}$, given by $x$ at $q = 1$
and $(1 - q^x)/(1 - q)$ otherwise. -/
noncomputable def qBracket (q x : ℝ) : ℝ :=
  if q = 1 then x else (1 - q ^ x) / (1 - q)

/-- Unfolding of `Real.qBracket`. -/
theorem qBracket_def (q x : ℝ) :
    Real.qBracket q x = if q = 1 then x else (1 - q ^ x) / (1 - q) := rfl

/-- Specialization $[x]_1 = x$ at $q = 1$ on $\mathbb{R}$. -/
@[simp, grind =] theorem qBracket_one_left (x : ℝ) : Real.qBracket 1 x = x := by
  simp [qBracket_def]

/-- Base case $[0]_q = 0$ for `Real.qBracket`. -/
@[simp, grind =] theorem qBracket_zero (q : ℝ) : Real.qBracket q 0 = 0 := by
  by_cases hq1 : q = 1 <;> simp [qBracket_def, hq1]

/-- Evaluation $[1]_q = 1$ for `Real.qBracket`. -/
@[simp, grind =] theorem qBracket_one (q : ℝ) : Real.qBracket q 1 = 1 := by
  by_cases hq1 : q = 1
  · simp [hq1]
  · simp [qBracket_def, hq1, div_self (sub_ne_zero.mpr (Ne.symm hq1))]

/-- On integers $x \in \mathbb{Z}$, `Real.qBracket q x` agrees with `_root_.qBracket q x` for
$q > 0$. -/
theorem qBracket_intCast {q : ℝ} (hq : 0 < q) (x : ℤ) :
    Real.qBracket q x = _root_.qBracket q x := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · simp only [qBracket_def, hq1, ↓reduceIte]
    rw [_root_.qBracket_eq_div hq.ne' hq1, Real.rpow_intCast]

/-- Nonnegativity $[x]_q \ge 0$ for $q > 0$ and $x \ge 0$. -/
theorem qBracket_nonneg {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) : 0 ≤ Real.qBracket q x := by
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · simp only [qBracket_def, hlt.ne, ↓reduceIte]
    exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_one hq.le hlt.le hx)) (sub_nonneg.mpr hlt.le)
  · simp [hx]
  · have hgt1 : q ≠ 1 := hgt.ne'
    simp only [qBracket_def, hgt1, ↓reduceIte]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.one_le_rpow hgt.le hx))
      (sub_nonpos.mpr hgt.le)

/-- Addition law $[x + y]_q = [x]_q + q^x [y]_q$ for $q > 0$ and $x, y \in \mathbb{R}$. -/
theorem qBracket_add {q : ℝ} (hq : 0 < q) (x y : ℝ) :
    Real.qBracket q (x + y) = Real.qBracket q x + q ^ x * Real.qBracket q y := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    simp only [qBracket_def, hq1, ↓reduceIte]
    rw [Real.rpow_add hq]
    field_simp [h1q]; ring

/-- Reflection identity $[1 - x]_{q^{-1}} = 1 - [x]_q$ for $q > 0$ and $x \in \mathbb{R}$. -/
theorem qBracket_one_sub_inv {q : ℝ} (hq : 0 < q) (x : ℝ) :
    Real.qBracket q⁻¹ (1 - x) = 1 - Real.qBracket q x := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have hqi : q⁻¹ ≠ 1 := inv_ne_one.mpr hq1
    have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    have h1qi : (1 : ℝ) - q⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hqi)
    simp only [qBracket_def, hqi, hq1, ↓reduceIte]
    rw [Real.inv_rpow hq.le, Real.rpow_sub hq, Real.rpow_one]
    field_simp [hq.ne', h1q, h1qi]; ring

/-- Weighted reflection identity $[1 - x]_{q^{-\alpha}} = 1 - [x]_{q^{\alpha}}$ for $q > 0$. -/
theorem qBracket_inv_one_sub_rpow {q : ℝ} (hq : 0 < q) (α x : ℝ) :
    Real.qBracket (q ^ (-α)) (1 - x) = 1 - Real.qBracket (q ^ α) x := by
  rw [Real.rpow_neg hq.le]
  exact qBracket_one_sub_inv (Real.rpow_pos_of_pos hq α) x

/-- Weighted negated-shift reflection $[1 - x]_{q^{-\alpha}} = -q^{\alpha} [x - 1]_{q^{\alpha}}$
for $q > 0$. -/
theorem qBracket_inv_one_sub_rpow_eq_neg_mul {q : ℝ} (hq : 0 < q) (α x : ℝ) :
    Real.qBracket (q ^ (-α)) (1 - x) = -(q ^ α) * Real.qBracket (q ^ α) (x - 1) := by
  have hr : 0 < q ^ α := Real.rpow_pos_of_pos hq α
  rw [qBracket_inv_one_sub_rpow hq]
  by_cases hr1 : q ^ α = 1
  · rw [hr1]; simp only [qBracket_one_left]; ring
  · have h1r : (1 : ℝ) - q ^ α ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
    simp only [qBracket_def, hr1, ↓reduceIte]
    rw [Real.rpow_sub hr, Real.rpow_one]
    field_simp [hr.ne', h1r]; ring

/-- Continuity of $x \mapsto [x]_q$ on $\mathbb{R}$ for $q > 0$. -/
theorem continuous_qBracket {q : ℝ} (hq : 0 < q) : Continuous (Real.qBracket q) := by
  by_cases hq1 : q = 1
  · subst hq1
    rw [show Real.qBracket 1 = id from funext qBracket_one_left]
    exact continuous_id
  · have hfun : Real.qBracket q = fun x ↦ (1 - q ^ x) / (1 - q) :=
      funext fun x ↦ by simp only [qBracket_def, hq1, ↓reduceIte]
    rw [hfun]
    exact (continuous_const.sub
      (continuous_const.rpow continuous_id fun _ ↦ Or.inl hq.ne')).div_const (1 - q)

end RealQBracket

section WeightedQBernstein

open scoped unitInterval

/-- Weighted $q$-Bernstein polynomial
$B_{k,n}^{(\alpha)}(x \mid q) = \binom{n}{k} [x]_{q^{\alpha}}^k [1 - x]_{q^{-\alpha}}^{n - k}$
over $\mathbb{R}$. -/
noncomputable def weightedQBernstein (α : ℝ) (k n : ℕ) (q x : ℝ) : ℝ :=
  (n.choose k : ℝ) * (Real.qBracket (q ^ α) x) ^ k *
    (Real.qBracket (q ^ (-α)) (1 - x)) ^ (n - k)

/-- Unfolding of `Real.weightedQBernstein`. -/
theorem weightedQBernstein_def (α : ℝ) (k n : ℕ) (q x : ℝ) :
    weightedQBernstein α k n q x =
      (n.choose k : ℝ) * (Real.qBracket (q ^ α) x) ^ k *
        (Real.qBracket (q ^ (-α)) (1 - x)) ^ (n - k) := rfl

/-- Weighted $q$-Bernstein polynomial $B_{k,n}^{(\alpha)}(\cdot \mid q)$ bundled as a continuous
function on `unitInterval` ($[0, 1]$) for $q > 0$. -/
noncomputable def weightedQBernsteinMap (α : ℝ) (k n : ℕ) {q : ℝ} (hq : 0 < q) :
    C(unitInterval, ℝ) where
  toFun x := weightedQBernstein α k n q x
  continuous_toFun := by
    simp only [weightedQBernstein_def]
    have h1 : Continuous fun x : unitInterval ↦ Real.qBracket (q ^ α) (x : ℝ) :=
      (continuous_qBracket (Real.rpow_pos_of_pos hq α)).comp continuous_subtypeVal
    have h2 : Continuous fun x : unitInterval ↦ Real.qBracket (q ^ (-α)) (1 - (x : ℝ)) :=
      (continuous_qBracket (Real.rpow_pos_of_pos hq (-α))).comp
        (continuous_const.sub continuous_subtypeVal)
    exact (continuous_const.mul (h1.pow k)).mul (h2.pow (n - k))

/-- Pointwise evaluation of `Real.weightedQBernsteinMap`. -/
@[simp, grind =] theorem weightedQBernsteinMap_apply (α : ℝ) (k n : ℕ) {q : ℝ} (hq : 0 < q)
    (x : unitInterval) :
    weightedQBernsteinMap α k n hq x = weightedQBernstein α k n q x := rfl

/-- The $n$-th weighted $q$-Bernstein linear operator on $C([0, 1], \mathbb{R})$ sending
$f \mapsto \sum_{k=0}^n f(k / n)\, B_{k,n}^{(\alpha)}(\cdot \mid q)$. -/
noncomputable def weightedQBernsteinOp (α : ℝ) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    C(unitInterval, ℝ) →ₗ[ℝ] C(unitInterval, ℝ) where
  toFun f := ∑ k : Fin (n + 1), f (bernstein.z k) • weightedQBernsteinMap α k n hq
  map_add' f g := by ext x; simp [Finset.sum_add_distrib, add_smul]
  map_smul' c f := by ext x; simp [Finset.smul_sum, smul_smul]

/-- Unfolding of `Real.weightedQBernsteinOp`. -/
theorem weightedQBernsteinOp_def (α : ℝ) (n : ℕ) {q : ℝ} (hq : 0 < q) (f : C(unitInterval, ℝ)) :
    weightedQBernsteinOp α n hq f =
      ∑ k : Fin (n + 1), f (bernstein.z k) • weightedQBernsteinMap α k n hq := rfl

/-- Pointwise evaluation of `Real.weightedQBernsteinOp`. -/
@[simp, grind =] theorem weightedQBernsteinOp_apply (α : ℝ) (n : ℕ) {q : ℝ} (hq : 0 < q)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    weightedQBernsteinOp α n hq f x =
      ∑ k : Fin (n + 1), f (bernstein.z k) * weightedQBernstein α k n q x := by
  simp [weightedQBernsteinOp_def]

/-- Reduction of `Real.weightedQBernstein` to evaluating Mathlib's `bernsteinPolynomial` at
$[x]_{q^{\alpha}}$ for $q > 0$. -/
theorem weightedQBernstein_eq_eval_bernsteinPolynomial (α : ℝ) (k n : ℕ) {q : ℝ} (hq : 0 < q)
    (x : ℝ) :
    weightedQBernstein α k n q x = (bernsteinPolynomial ℝ n k).eval (Real.qBracket (q ^ α) x) := by
  rw [weightedQBernstein_def, qBracket_inv_one_sub_rpow hq α x]
  simp [bernsteinPolynomial]

/-- Nonnegativity of `Real.weightedQBernstein α k n q x` for $q > 0$ and $x \in [0, 1]$. -/
theorem weightedQBernstein_nonneg (α : ℝ) (k n : ℕ) {q : ℝ} (hq : 0 < q) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    0 ≤ weightedQBernstein α k n q x := by
  rw [weightedQBernstein_def]
  have h1 : 0 ≤ Real.qBracket (q ^ α) x :=
    qBracket_nonneg (Real.rpow_pos_of_pos hq α) hx.1
  have h2 : 0 ≤ Real.qBracket (q ^ (-α)) (1 - x) :=
    qBracket_nonneg (Real.rpow_pos_of_pos hq (-α)) (sub_nonneg.mpr hx.2)
  positivity

/-- Reflection symmetry $B_{k,n}^{(\alpha)}(x \mid q) = B_{n-k,n}^{(\alpha)}(1 - x \mid q^{-1})$
for $q > 0$ and $k \le n$. -/
theorem weightedQBernstein_symm (α : ℝ) {k n : ℕ} (hk : k ≤ n) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    weightedQBernstein α k n q x = weightedQBernstein α (n - k) n q⁻¹ (1 - x) := by
  rw [weightedQBernstein_def, weightedQBernstein_def, Nat.choose_symm hk, Nat.sub_sub_self hk,
    sub_sub_cancel, Real.inv_rpow hq.le α, Real.inv_rpow hq.le (-α), ← Real.rpow_neg hq.le α,
    ← Real.rpow_neg hq.le (-α), neg_neg]
  ring

/-- Partition of unity $\sum_{k=0}^n B_{k,n}^{(\alpha)}(x \mid q) = 1$ for $q > 0$ and
$x \in \mathbb{R}$. -/
theorem sum_weightedQBernstein (α : ℝ) (n : ℕ) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), weightedQBernstein α k n q x = 1 := by
  have h := congr_arg (Polynomial.evalRingHom (Real.qBracket (q ^ α) x))
    (bernsteinPolynomial.sum ℝ n)
  rw [map_sum, map_one] at h
  simpa [weightedQBernstein_eq_eval_bernsteinPolynomial α _ n hq x] using h

/-- Classical Bernstein polynomial specialization at $q = 1$:
$B_{k,n}^{(\alpha)}(x \mid 1) = B_{k,n}(x)$. -/
theorem weightedQBernstein_one_left (α : ℝ) (k n : ℕ) (x : ℝ) :
    weightedQBernstein α k n 1 x = (bernsteinPolynomial ℝ n k).eval x := by
  rw [weightedQBernstein_eq_eval_bernsteinPolynomial α k n one_pos x, Real.one_rpow,
    qBracket_one_left]

/-- Classical Bernstein polynomial specialization at weight $\alpha = 0$ (for $q > 0$):
$B_{k,n}^{(0)}(x \mid q) = B_{k,n}(x)$. -/
theorem weightedQBernstein_alpha_zero (k n : ℕ) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    weightedQBernstein 0 k n q x = (bernsteinPolynomial ℝ n k).eval x := by
  rw [weightedQBernstein_eq_eval_bernsteinPolynomial 0 k n hq x, Real.rpow_zero, qBracket_one_left]

/-- Identification of `Real.weightedQBernsteinMap` at $q = 1$ with Mathlib's `bernstein`. -/
theorem weightedQBernsteinMap_one_left (α : ℝ) (k n : ℕ) :
    weightedQBernsteinMap α k n one_pos = bernstein n k := by
  ext x
  rw [weightedQBernsteinMap_apply, weightedQBernstein_one_left, bernstein_apply]
  simp [bernsteinPolynomial]

/-- Identification of `Real.weightedQBernsteinOp` at $q = 1$ with Mathlib's
`bernsteinApproximation`. -/
theorem weightedQBernsteinOp_one_left (α : ℝ) (n : ℕ) (f : C(unitInterval, ℝ)) :
    weightedQBernsteinOp α n one_pos f = bernsteinApproximation n f := by
  ext x
  rw [weightedQBernsteinOp_apply, bernsteinApproximation.apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, mul_comm, weightedQBernstein_one_left, bernstein_apply]
  simp [bernsteinPolynomial]

/-- Positive witness: $B_{1,2}^{(1)}(1 / 2 \mid 2) \neq 0$. -/
theorem weightedQBernstein_one_one_two_two_one_half_ne_zero :
    weightedQBernstein 1 1 2 2 (1 / 2) ≠ 0 := by
  rw [weightedQBernstein_def]
  have hq2 : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hqb1 : 0 < Real.qBracket ((2 : ℝ) ^ (1 : ℝ)) (1 / 2) := by
    rw [Real.rpow_one, qBracket_def]
    simp only [show (2 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
    exact div_pos_of_neg_of_neg (sub_neg.mpr hq2) (by norm_num)
  have hqb2 : 0 < Real.qBracket ((2 : ℝ) ^ (-1 : ℝ)) (1 - 1 / 2) := by
    have hlt : ((2 : ℝ) ^ (-1 : ℝ)) ^ (1 - 1 / 2 : ℝ) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    rw [qBracket_def]
    simp only [show (2 : ℝ) ^ (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
    exact div_pos (sub_pos.mpr hlt) (by norm_num)
  have hc : (0 : ℝ) < (Nat.choose 2 1 : ℝ) := by norm_num
  positivity

/-- Negative witness showing the $[0, 1]$-domain hypothesis in `Real.weightedQBernstein_nonneg`
is sharp: at $x = 2 \notin [0, 1]$, $B_{1,2}^{(1)}(2 \mid 2) < 0$. -/
theorem weightedQBernstein_one_one_two_two_two_neg :
    weightedQBernstein 1 1 2 2 2 < 0 := by
  rw [weightedQBernstein_def, Real.rpow_one, Real.rpow_neg (by norm_num), Real.rpow_one]
  have h1 : Real.qBracket 2 2 = 3 := by
    rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, qBracket_intCast (by norm_num), qBracket_two]
    norm_num
  have h2 : Real.qBracket (2 : ℝ)⁻¹ (1 - 2) = -2 := by
    rw [qBracket_one_sub_inv (by norm_num) 2, show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num,
      qBracket_intCast (by norm_num), qBracket_two]
    norm_num
  rw [h1, h2]
  norm_num

end WeightedQBernstein

end Real

section HQGenocchiNumbers

variable {K : Type*} [Field K]

/-- The generalized $(h, q)$-Genocchi numbers $G_{n,q}^{(h)} \in K$ ($n \in \mathbb{N}$,
$h \in \mathbb{Z}$, $q \in K$), defined recursively by $G_{0,q}^{(h)} = 0$ and
$G_{m+1,q}^{(h)} = (1 + q^{h+m})^{-1}\bigl(\delta_{m,0}(1 + q) - q^{h-1}\sum_{k=0}^m
\binom{m+1}{k} q^k G_{k,q}^{(h)}\bigr)$. -/
def hqGenocchiNumber (q : K) (h : ℤ) : ℕ → K
  | 0 => 0
  | m + 1 =>
    (1 + q ^ (h + (m : ℤ)))⁻¹ *
      ((if m = 0 then 1 + q else 0) -
        q ^ (h - 1) * ∑ k : Fin (m + 1),
          ((m + 1).choose k : K) * q ^ (k : ℕ) * hqGenocchiNumber q h k)

/-- At $n = 0$, the zeroth $(h, q)$-Genocchi number vanishes: $G_{0,q}^{(h)} = 0$. -/
@[simp, grind =] theorem hqGenocchiNumber_zero (q : K) (h : ℤ) :
    hqGenocchiNumber q h 0 = 0 := by
  rw [hqGenocchiNumber]

/-- Step recurrence for `hqGenocchiNumber` over `Finset.range (m + 1)`. -/
@[grind =] theorem hqGenocchiNumber_succ (q : K) (h : ℤ) (m : ℕ) :
    hqGenocchiNumber q h (m + 1) =
      (1 + q ^ (h + (m : ℤ)))⁻¹ *
        ((if m = 0 then 1 + q else 0) -
          q ^ (h - 1) * ∑ k ∈ Finset.range (m + 1),
            ((m + 1).choose k : K) * q ^ k * hqGenocchiNumber q h k) := by
  rw [hqGenocchiNumber, ← Fin.sum_univ_eq_sum_range]

/-- Unfolded recursive characterization of `hqGenocchiNumber` over `Finset.range`. -/
theorem hqGenocchiNumber_def (q : K) (h : ℤ) (n : ℕ) :
    hqGenocchiNumber q h n =
      match n with
      | 0 => 0
      | m + 1 =>
        (1 + q ^ (h + (m : ℤ)))⁻¹ *
          ((if m = 0 then 1 + q else 0) -
            q ^ (h - 1) * ∑ k ∈ Finset.range (m + 1),
              ((m + 1).choose k : K) * q ^ k * hqGenocchiNumber q h k) := by
  cases n with
  | zero => exact hqGenocchiNumber_zero q h
  | succ m => exact hqGenocchiNumber_succ q h m

/-- First $(h, q)$-Genocchi number $G_{1,q}^{(h)} = (1 + q) / (1 + q^h)$ when $1 + q^h \neq 0$. -/
theorem hqGenocchiNumber_one {q : K} {h : ℤ} (hden : 1 + q ^ h ≠ 0) :
    hqGenocchiNumber q h 1 = (1 + q) / (1 + q ^ h) := by
  refine eq_div_of_mul_eq hden ?_
  rw [hqGenocchiNumber_succ]
  simp only [↓reduceIte, Int.ofNat_zero, add_zero, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, hqGenocchiNumber_zero, mul_zero, sub_zero]
  rw [mul_right_comm, inv_mul_cancel₀ hden, one_mul]

/-- The $q$-Genocchi numbers $G_{n,q} := G_{n,q}^{(1)} \in K$ ($n \in \mathbb{N}$). -/
def qGenocchiNumber (q : K) (n : ℕ) : K :=
  hqGenocchiNumber q 1 n

/-- Definitional unfolding of `qGenocchiNumber` as `hqGenocchiNumber q 1`. -/
theorem qGenocchiNumber_def (q : K) (n : ℕ) :
    qGenocchiNumber q n = hqGenocchiNumber q 1 n := rfl

/-- At $n = 0$, the zeroth $q$-Genocchi number vanishes: $G_{0,q} = 0$. -/
@[simp, grind =] theorem qGenocchiNumber_zero (q : K) : qGenocchiNumber q 0 = 0 :=
  hqGenocchiNumber_zero q 1

/-- At $n = 1$, $G_{1,q} = 1$ whenever $1 + q \neq 0$. -/
theorem qGenocchiNumber_one {q : K} (hq1 : 1 + q ≠ 0) : qGenocchiNumber q 1 = 1 := by
  have hden : 1 + q ^ (1 : ℤ) ≠ 0 := by simpa only [zpow_one] using hq1
  rw [qGenocchiNumber_def, hqGenocchiNumber_one hden, zpow_one, div_self hq1]

/-- Umbral recurrence for generalized $(h, q)$-Genocchi numbers: for $q \neq 0$ and
$1 + q^{h + k} \neq 0$ ($k + 1 \le n$),
$q^{h - 1} \sum_{k=0}^n \binom{n}{k} q^k G_{k,q}^{(h)} + G_{n,q}^{(h)} = \delta_{n,1} [2]_q$. -/
theorem hqGenocchiNumber_umbral {q : K} (hq : q ≠ 0) {h : ℤ} {n : ℕ}
    (hden : ∀ k : ℕ, k + 1 ≤ n → 1 + q ^ (h + (k : ℤ)) ≠ 0) :
    q ^ (h - 1) * (∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * q ^ k * hqGenocchiNumber q h k) +
      hqGenocchiNumber q h n = if n = 1 then qBracket q 2 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hdenm : 1 + q ^ (h + (m : ℤ)) ≠ 0 := hden m (le_refl (m + 1))
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, hqGenocchiNumber_succ]
    have hpow : q ^ (h - 1) * q ^ (m + 1) = q ^ (h + (m : ℤ)) := by
      rw [← zpow_natCast q (m + 1), ← zpow_add₀ hq]; congr 1; omega
    set S := ∑ k ∈ Finset.range (m + 1),
      ((m + 1).choose k : K) * q ^ k * hqGenocchiNumber q h k
    set c := (if m = 0 then 1 + q else 0) - q ^ (h - 1) * S
    have hmul : q ^ (h - 1) * (S + q ^ (m + 1) * ((1 + q ^ (h + (m : ℤ)))⁻¹ * c)) +
        (1 + q ^ (h + (m : ℤ)))⁻¹ * c =
        q ^ (h - 1) * S + (1 + q ^ (h + (m : ℤ))) * ((1 + q ^ (h + (m : ℤ)))⁻¹ * c) := by
      rw [mul_add, ← mul_assoc, hpow]; ring
    rw [hmul, mul_inv_cancel_left₀ hdenm]
    rcases eq_or_ne m 0 with rfl | hm <;> simp [c, qBracket_two, *]

/-- Uniqueness of `hqGenocchiNumber` from the $(h, q)$-umbral recurrence up to index $n$. -/
theorem eq_hqGenocchiNumber_of_umbral {q : K} (hq : q ≠ 0) {h : ℤ} {n : ℕ}
    (hden : ∀ k : ℕ, k + 1 ≤ n → 1 + q ^ (h + (k : ℤ)) ≠ 0) {g : ℕ → K} (hg0 : g 0 = 0)
    (hg : ∀ m : ℕ, m ≤ n →
      q ^ (h - 1) * (∑ k ∈ Finset.range (m + 1), (m.choose k : K) * q ^ k * g k) + g m =
        if m = 1 then qBracket q 2 else 0) :
    g n = hqGenocchiNumber q h n := by
  have hstrong : ∀ m : ℕ, m ≤ n → g m = hqGenocchiNumber q h m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmn
      cases m with
      | zero => exact hg0.trans (hqGenocchiNumber_zero q h).symm
      | succ r =>
        have hdenr : ∀ k : ℕ, k + 1 ≤ r + 1 → 1 + q ^ (h + (k : ℤ)) ≠ 0 :=
          fun k hk ↦ hden k (hk.trans hmn)
        have hgm := hg (r + 1) hmn
        have hhqm := hqGenocchiNumber_umbral hq hdenr
        have hsum :
            ∑ k ∈ Finset.range (r + 1), ((r + 1).choose k : K) * q ^ k * g k =
              ∑ k ∈ Finset.range (r + 1),
                ((r + 1).choose k : K) * q ^ k * hqGenocchiNumber q h k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkr : k < r + 1 := Finset.mem_range.mp hk
            rw [ih k hkr (le_trans (Nat.le_of_lt hkr) hmn)]
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hgm hhqm
        rw [hsum] at hgm
        have hpow : q ^ (h - 1) * q ^ (r + 1) = q ^ (h + (r : ℤ)) := by
          rw [← zpow_natCast q (r + 1), ← zpow_add₀ hq]; congr 1; omega
        refine mul_left_cancel₀ (hdenr r (le_refl (r + 1))) ?_
        linear_combination hgm - hhqm -
          (g (r + 1) - hqGenocchiNumber q h (r + 1)) * hpow
  exact hstrong n (le_refl n)

/-- Umbral recurrence for $q$-Genocchi numbers: for $q \neq 0$ and $1 + q^{k + 1} \neq 0$
($k + 1 \le n$),
$\sum_{k=0}^n \binom{n}{k} q^k G_{k,q} + G_{n,q} = \delta_{n,1} [2]_q$. -/
theorem qGenocchiNumber_umbral {q : K} (hq : q ≠ 0) {n : ℕ}
    (hden : ∀ k : ℕ, k + 1 ≤ n → 1 + q ^ (k + 1) ≠ 0) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : K) * q ^ k * qGenocchiNumber q k) +
        qGenocchiNumber q n =
      if n = 1 then qBracket q 2 else 0 := by
  have hden1 : ∀ k : ℕ, k + 1 ≤ n → 1 + q ^ ((1 : ℤ) + (k : ℤ)) ≠ 0 := fun k hk ↦ by
    have hpow : q ^ ((1 : ℤ) + (k : ℤ)) = q ^ (k + 1) := by
      rw [show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast]
    simpa only [hpow] using hden k hk
  simpa [qGenocchiNumber_def] using hqGenocchiNumber_umbral hq (h := 1) hden1

/-- Every ring homomorphism between fields preserves `hqGenocchiNumber`. -/
theorem map_hqGenocchiNumber {L : Type*} [Field L] (f : K →+* L) (q : K) (h : ℤ) (n : ℕ) :
    f (hqGenocchiNumber q h n) = hqGenocchiNumber (f q) h n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [hqGenocchiNumber_succ, hqGenocchiNumber_succ, map_mul, map_inv₀, map_add, map_one,
        map_zpow₀, map_sub, map_mul, map_zpow₀, map_sum]
      have hite : f (if m = 0 then 1 + q else 0) = if m = 0 then 1 + f q else 0 := by
        split_ifs <;> simp
      rw [hite]
      congr 2
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [map_mul, map_mul, map_natCast, map_pow, ih k (Finset.mem_range.mp hk)]

/-- Specialization bridge: over any field `K` that is a $\mathbb{Q}$-algebra,
$G_{n,1}^{(h)} = G_n$ in $K$. -/
theorem hqGenocchiNumber_one_left [Algebra ℚ K] (h : ℤ) (n : ℕ) :
    hqGenocchiNumber (1 : K) h n = algebraMap ℚ K (genocchiNumber n) := by
  have htwo : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_zero (algebraMap ℚ K)]
    exact (algebraMap ℚ K).injective.ne (by norm_num : (2 : ℚ) ≠ 0)
  have hden : ∀ k : ℕ, k + 1 ≤ n → 1 + (1 : K) ^ (h + (k : ℤ)) ≠ 0 := fun k _ ↦ by
    simpa only [one_zpow, one_add_one_eq_two] using htwo
  symm
  refine eq_hqGenocchiNumber_of_umbral (one_ne_zero : (1 : K) ≠ 0) hden
    (g := fun k ↦ algebraMap ℚ K (genocchiNumber k)) (by simp) fun m _ ↦ ?_
  have hsum :
      (∑ k ∈ Finset.range (m + 1),
          (m.choose k : K) * (1 : K) ^ k * algebraMap ℚ K (genocchiNumber k)) +
        algebraMap ℚ K (genocchiNumber m) =
      algebraMap ℚ K ((∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℚ) * genocchiNumber k) + genocchiNumber m) := by
    rw [map_add, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, map_mul, map_natCast]
  rw [one_zpow, one_mul, hsum, sum_choose_genocchiNumber_add_genocchiNumber]
  split_ifs with hm
  · simp [qBracket_two, one_add_one_eq_two]
  · simp

/-- Specialization bridge: over any field `K` that is a $\mathbb{Q}$-algebra,
$G_{n,1} = G_n$ in $K$. -/
theorem qGenocchiNumber_one_left [Algebra ℚ K] (n : ℕ) :
    qGenocchiNumber (1 : K) n = algebraMap ℚ K (genocchiNumber n) :=
  hqGenocchiNumber_one_left 1 n

/-- Positive witness: $G_{1,2}^{(1)} = 1$ in $\mathbb{Q}$. -/
theorem hqGenocchiNumber_two_one_one : hqGenocchiNumber (2 : ℚ) 1 1 = 1 := by
  rw [hqGenocchiNumber_one (by norm_num)]; norm_num

/-- Positive witness: $G_{1,2}^{(2)} = 3 / 5$ in $\mathbb{Q}$. -/
theorem hqGenocchiNumber_two_two_one : hqGenocchiNumber (2 : ℚ) 2 1 = 3 / 5 := by
  rw [hqGenocchiNumber_one (by norm_num)]; norm_num

/-- Positive witness: $G_{2,2}^{(1)} = -4 / 5$ in $\mathbb{Q}$. -/
theorem hqGenocchiNumber_two_one_two : hqGenocchiNumber (2 : ℚ) 1 2 = -4 / 5 := by
  rw [hqGenocchiNumber_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hqGenocchiNumber_zero,
    hqGenocchiNumber_two_one_one]
  norm_num

/-- Negative denominator witness: at $q = -1$ and $h = 0$, the index-$2$ denominator
$1 + q^{h + 1}$ vanishes. -/
theorem one_add_neg_one_zpow_zero_add_one : 1 + (-1 : ℚ) ^ ((0 : ℤ) + (1 : ℤ)) = 0 := by norm_num

/-- Negative sharpness witness: at $q = -1$ and $h = 0$, the denominator condition in
`eq_hqGenocchiNumber_of_umbral` fails at $n = 2$ and uniqueness fails: $g(m) = \delta_{m,2}$
satisfies the $(0, -1)$-umbral recurrence for all $m \le 2$ while $g(2) = 1 \neq 0 =
G_{2,-1}^{(0)}$. -/
theorem exists_umbral_ne_hqGenocchiNumber_neg_one_zero :
    ∃ g : ℕ → ℚ, g 0 = 0 ∧
      (∀ m : ℕ, m ≤ 2 →
        (-1 : ℚ) ^ ((0 : ℤ) - 1) *
            (∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * (-1 : ℚ) ^ k * g k) + g m =
          if m = 1 then qBracket (-1 : ℚ) 2 else 0) ∧
      g 2 ≠ hqGenocchiNumber (-1 : ℚ) 0 2 := by
  refine ⟨fun m ↦ if m = 2 then 1 else 0, by simp, fun m hm ↦ ?_, ?_⟩
  · interval_cases m <;> simp [qBracket_two]
  · have hval : hqGenocchiNumber (-1 : ℚ) 0 2 = 0 := by rw [hqGenocchiNumber_succ]; simp
    simp [hval]

end HQGenocchiNumbers
