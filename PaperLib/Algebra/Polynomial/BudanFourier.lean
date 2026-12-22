module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic

import PaperLib.Algebra.Polynomial.Budan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Data.List.SignVariations.Basic

/-!
# Order-`n` Derivative Sign Variations and Budan–Fourier Interface

This module defines the order-`n` derivative sign-variation count `Polynomial.derivSignVariations`
and factors the Taylor-shift, Budan–Fourier interval, and Descartes parity results onto the
canonical `Polynomial.budanVariations` API in `PaperLib.Algebra.Polynomial.Budan`.

## Main declarations

* `Polynomial.derivSignVariations`, `Polynomial.derivSignVariations_def`,
  `Polynomial.derivSignVariations_zero`, `Polynomial.derivSignVariations_C`,
  `Polynomial.derivSignVariations_neg`, `Polynomial.derivSignVariations_C_mul`,
  `Polynomial.derivSignVariations_eq_of_natDegree_le`,
  `Polynomial.derivSignVariations_eq_signVariations_taylor`,
  `Polynomial.derivSignVariations_zero_eq_signVariations`,
  `Polynomial.derivSignVariations_comp_add_C`: order-`n` derivative sign variations at a point and
  their identities with Taylor shifts and coefficient sign variations.
* `Polynomial.derivSignVariations_eq_zero_eventually`: for every polynomial over a strictly
  ordered field, derivative sign variations vanish for all sufficiently large points.
* `Polynomial.budanFourier_Ioc`, `Polynomial.budanFourier_Ioc_int`: the Budan–Fourier theorem on
  half-open intervals `(a, b]` over a real closed ordered field.
* `Polynomial.budanFourier_Ioo_of_eval_ne_zero`,
  `Polynomial.budanFourier_Ioo_int_of_eval_ne_zero`: the open-interval Budan–Fourier theorem when
  the upper endpoint is not a root.
* `Polynomial.descartes_rule_of_signs_of_isRealClosed`: parity form of Descartes' rule of signs over
  a real closed ordered field.

## References

* Melvyn B. Nathanson, *Gauss's proof of Descartes's rule of signs*, arXiv:2205.04249 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

/-! ### 1. Order-`n` Derivative Sign Variations and Reduction to `budanVariations` -/

section Semiring

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- The number of sign variations in the derivative sequence
`[p(x), p'(x), …, p^{(n)}(x)]` of a polynomial `p` up to order `n` at a point `x`. -/
noncomputable def derivSignVariations (p : R[X]) (n : ℕ) (x : R) : ℕ :=
  ((List.range (n + 1)).map fun k ↦ (derivative^[k] p).eval x).signVariations

/-- Definitional formula for `Polynomial.derivSignVariations`. -/
theorem derivSignVariations_def (p : R[X]) (n : ℕ) (x : R) :
    p.derivSignVariations n x =
      ((List.range (n + 1)).map fun k ↦ (derivative^[k] p).eval x).signVariations := by
  rfl

/-- The zero polynomial has zero derivative sign variations at every point and order. -/
@[simp]
theorem derivSignVariations_zero (n : ℕ) (x : R) :
    (0 : R[X]).derivSignVariations n x = 0 := by
  rw [derivSignVariations_def]
  apply List.signVariations_eq_zero_of_forall_eq_zero
  intro y hy
  rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
  simp

/-- A constant polynomial has zero derivative sign variations at every point and order. -/
@[simp]
theorem derivSignVariations_C (c : R) (n : ℕ) (x : R) :
    (C c).derivSignVariations n x = 0 := by
  rw [derivSignVariations_def]
  have hlist :
      ((List.range (n + 1)).map fun k ↦ (derivative^[k] (C c)).eval x) =
        c :: List.replicate n 0 := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    cases i with
    | zero => simp
    | succ j =>
      simp [Function.iterate_succ_apply, List.getElem_cons_succ, List.getElem_replicate]
  rw [hlist, List.signVariations_cons_replicate_zero]

/-- Increasing the order `n` beyond `p.natDegree` does not change `p.derivSignVariations n x`,
because all higher formal derivatives vanish identically. -/
theorem derivSignVariations_eq_of_natDegree_le {p : R[X]} {m n : ℕ} (hm : p.natDegree ≤ m)
    (hmn : m ≤ n) (x : R) :
    p.derivSignVariations n x = p.derivSignVariations m x := by
  rw [derivSignVariations_def, derivSignVariations_def]
  have hrange :
      ((List.range (n + 1)).map fun k ↦ (derivative^[k] p).eval x) =
        ((List.range (m + 1)).map fun k ↦ (derivative^[k] p).eval x) ++
          List.replicate (n - m) (0 : R) := by
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    by_cases him : i < m + 1
    · rw [List.getElem_append_left (by simpa using him)]
      simp
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt him)]
      simp only [List.getElem_replicate]
      have hgt : p.natDegree < i := by omega
      rw [iterate_derivative_eq_zero hgt, eval_zero]
  rw [hrange, List.signVariations_append_replicate_zero]

private lemma derivSignVariations_eq_budanVariations {p : R[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    (x : R) :
    p.derivSignVariations n x = budanVariations p x := by
  rw [derivSignVariations_eq_of_natDegree_le le_rfl hn x, derivSignVariations_def,
    budanVariations_def, budanSeq_def, List.map_map]
  rfl

end Semiring

section OrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Negating a polynomial leaves its derivative sign variations unchanged. -/
@[simp]
theorem derivSignVariations_neg (p : R[X]) (n : ℕ) (x : R) :
    (-p).derivSignVariations n x = p.derivSignVariations n x := by
  rw [derivSignVariations_def, derivSignVariations_def]
  have hmap :
      ((List.range (n + 1)).map fun k ↦ (derivative^[k] (-p)).eval x) =
        (((List.range (n + 1)).map fun k ↦ (derivative^[k] p).eval x)).map (- ·) := by
    rw [List.map_map]
    refine List.map_congr_left fun k _ ↦ ?_
    simp
  rw [hmap]
  exact List.signVariations_map_of_sign_eq_neg Left.sign_neg _

end OrderedRing

section StrictOrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Scaling a polynomial by a nonzero constant preserves its derivative sign variations. -/
@[simp]
theorem derivSignVariations_C_mul (p : R[X]) {c : R} (hc : c ≠ 0) (n : ℕ) (x : R) :
    (C c * p).derivSignVariations n x = p.derivSignVariations n x := by
  rw [derivSignVariations_def, derivSignVariations_def]
  have hmap :
      ((List.range (n + 1)).map fun k ↦ (derivative^[k] (C c * p)).eval x) =
        (((List.range (n + 1)).map fun k ↦ (derivative^[k] p).eval x)).map (c * ·) := by
    rw [List.map_map]
    refine List.map_congr_left fun k _ ↦ ?_
    simp
  rw [hmap]
  exact List.signVariations_map_mul_left _ hc

end StrictOrderedRing

section CommStrictOrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma iterate_derivative_comp_X_add_C (p : R[X]) (a : R) (k : ℕ) :
    derivative^[k] (p.comp (X + C a)) = (derivative^[k] p).comp (X + C a) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_comp]
    simp [ih]

omit [IsStrictOrderedRing R] in
/-- Shifting a polynomial by `a` turns its derivative sign variations at `0` into the original
polynomial's derivative sign variations at `a`. -/
theorem derivSignVariations_comp_add_C (p : R[X]) (n : ℕ) (a : R) :
    (p.comp (X + C a)).derivSignVariations n 0 = p.derivSignVariations n a := by
  rw [derivSignVariations_def, derivSignVariations_def]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  rw [iterate_derivative_comp_X_add_C, eval_comp]
  simp

/-- For any order `n ≥ p.natDegree`, the derivative sign variations of `p` at `x` equal the
coefficient sign variations of the Taylor shift `Polynomial.taylor x p`. -/
theorem derivSignVariations_eq_signVariations_taylor {p : R[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    (x : R) :
    p.derivSignVariations n x = (taylor x p).signVariations := by
  rw [derivSignVariations_eq_budanVariations hn x, budanVariations_eq_signVariations_taylor]

/-- For any order `n ≥ p.natDegree`, `p.derivSignVariations n 0` equals `p.signVariations`. -/
theorem derivSignVariations_zero_eq_signVariations {p : R[X]} {n : ℕ} (hn : p.natDegree ≤ n) :
    p.derivSignVariations n 0 = p.signVariations := by
  rw [derivSignVariations_eq_budanVariations hn 0, budanVariations_zero_right]

end CommStrictOrderedRing

/-! ### 2. Eventual Vanishing at Positive Infinity -/

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma signVariations_replicate {α : Type*} [Zero α] [LinearOrder α] (m : ℕ) (a : α) :
    (List.replicate m a).signVariations = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · cases m with
      | zero => simp
      | succ m =>
        rw [List.replicate_succ, List.signVariations_cons_cons_of_ne_zero _ ha ha]
        simp only [↓reduceIte, add_zero]
        rwa [← List.replicate_succ]

private lemma sign_leadingCoeff_iterate_derivative {p : R[X]} (hp : p ≠ 0) {k : ℕ}
    (hk : k ≤ p.natDegree) :
    SignType.sign (derivative^[k] p).leadingCoeff = SignType.sign p.leadingCoeff := by
  have hhasse := congrFun (factorial_smul_hasseDeriv (R := R) (k := k)) p
  have hcoeff :
      (derivative^[k] p).coeff (p.natDegree - k) =
        (Nat.factorial k : R) * ((p.natDegree.choose k : R) * p.leadingCoeff) := by
    rw [← hhasse, LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul,
      hasseDeriv_coeff, Nat.sub_add_cancel hk, leadingCoeff]
  have hne : (derivative^[k] p).coeff (p.natDegree - k) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
        (leadingCoeff_ne_zero.mpr hp))
  have hdeg : (derivative^[k] p).natDegree = p.natDegree - k :=
    le_antisymm (natDegree_iterate_derivative p k) (le_natDegree_of_ne_zero hne)
  rw [leadingCoeff, hdeg, hcoeff, sign_mul, sign_mul,
    sign_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
    sign_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)), one_mul, one_mul]

/-- Over a strictly ordered field, every polynomial has zero derivative sign
variations at all sufficiently large points. -/
theorem derivSignVariations_eq_zero_eventually (p : R[X]) (n : ℕ) :
    ∃ B : R, ∀ x, B < x → p.derivSignVariations n x = 0 := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨0, fun x _ ↦ derivSignVariations_zero n x⟩
  by_cases hnp : p.natDegree ≤ n
  · obtain ⟨B, hB⟩ := exists_atTop_budanVariations_eq_zero p
    exact ⟨B, fun x hx ↦ (derivSignVariations_eq_budanVariations hnp x).trans (hB x hx)⟩
  let cs : List R[X] := (List.range (n + 1)).map fun k ↦ derivative^[k] p
  obtain ⟨B, hB⟩ := List.exists_signs_atTop cs
  refine ⟨B, fun x hx ↦ ?_⟩
  rw [derivSignVariations_def]
  have hmap :
      (((List.range (n + 1)).map fun k ↦ (derivative^[k] p).eval x)).map SignType.sign =
        List.replicate (n + 1) (SignType.sign p.leadingCoeff) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    have hin : i < n + 1 := by simpa using hi₁
    have hip : i ≤ p.natDegree := by omega
    have hmem : derivative^[i] p ∈ cs := List.mem_map.mpr ⟨i, List.mem_range.mpr hin, rfl⟩
    rw [hB _ hmem x hx, sign_leadingCoeff_iterate_derivative hp hip]
  rw [← List.signVariations_map_sign, hmap, signVariations_replicate]

end OrderedField

/-! ### 3. The Budan–Fourier Theorem and Descartes Parity Corollaries -/

section RealClosed

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Budan–Fourier Theorem (half-open interval `(a, b]`, additive `ℕ` form)**: for every
polynomial `p` over a real closed ordered field, every `n ≥ p.natDegree`, and all `a < b`, the
drop `p.derivSignVariations n a - p.derivSignVariations n b` exceeds the number of roots of `p` in
`(a, b]` (counted with multiplicity) by a nonnegative even integer. -/
theorem budanFourier_Ioc (p : R[X]) {n : ℕ} (hn : p.natDegree ≤ n) {a b : R} (hab : a < b) :
    ∃ ν : ℕ, Even ν ∧
      p.roots.countP (fun r ↦ a < r ∧ r ≤ b) + ν + p.derivSignVariations n b =
        p.derivSignVariations n a := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_add_eq_budanVariations p hab.le
  refine ⟨2 * d, even_two_mul d, ?_⟩
  simpa only [derivSignVariations_eq_budanVariations hn a,
    derivSignVariations_eq_budanVariations hn b] using hd

/-- **Budan–Fourier Theorem (half-open interval `(a, b]`, `ℤ` subtraction form)**: for every
polynomial `p` over a real closed ordered field, every `n ≥ p.natDegree`, and all `a < b`, there
exists a nonnegative even integer `ν` such that
`Z_p(a, b] = V_p^{(n)}(a) - V_p^{(n)}(b) - ν`. -/
theorem budanFourier_Ioc_int (p : R[X]) {n : ℕ} (hn : p.natDegree ≤ n) {a b : R} (hab : a < b) :
    ∃ ν : ℕ, Even ν ∧
      (p.roots.countP (fun r ↦ a < r ∧ r ≤ b) : ℤ) =
        (p.derivSignVariations n a : ℤ) - (p.derivSignVariations n b : ℤ) - (ν : ℤ) := by
  obtain ⟨ν, hν, hEq⟩ := budanFourier_Ioc p hn hab
  exact ⟨ν, hν, by omega⟩

/-- **Budan–Fourier Theorem (open interval `(a, b)` with `p.eval b ≠ 0`, `ℕ` form)**: when the
upper endpoint `b` is not a root of `p`, the half-open interval `(a, b]` has the same root count as
the open interval `(a, b)`. -/
theorem budanFourier_Ioo_of_eval_ne_zero (p : R[X]) {n : ℕ} (hn : p.natDegree ≤ n) {a b : R}
    (hab : a < b) (hb : p.eval b ≠ 0) :
    ∃ ν : ℕ, Even ν ∧
      p.roots.countP (fun r ↦ a < r ∧ r < b) + ν + p.derivSignVariations n b =
        p.derivSignVariations n a := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_add_eq_budanVariations_Ioo p hab.le hb
  refine ⟨2 * d, even_two_mul d, ?_⟩
  simpa only [derivSignVariations_eq_budanVariations hn a,
    derivSignVariations_eq_budanVariations hn b] using hd

/-- **Budan–Fourier Theorem (open interval `(a, b)` with `p.eval b ≠ 0`, `ℤ` form)**: when
`p.eval b ≠ 0`, there exists a nonnegative even integer `ν` such that
`Z_p(a, b) = V_p^{(n)}(a) - V_p^{(n)}(b) - ν`. -/
theorem budanFourier_Ioo_int_of_eval_ne_zero (p : R[X]) {n : ℕ} (hn : p.natDegree ≤ n) {a b : R}
    (hab : a < b) (hb : p.eval b ≠ 0) :
    ∃ ν : ℕ, Even ν ∧
      (p.roots.countP (fun r ↦ a < r ∧ r < b) : ℤ) =
        (p.derivSignVariations n a : ℤ) - (p.derivSignVariations n b : ℤ) - (ν : ℤ) := by
  obtain ⟨ν, hν, hEq⟩ := budanFourier_Ioo_of_eval_ne_zero p hn hab hb
  exact ⟨ν, hν, by omega⟩

/-- **Descartes' rule of signs (parity form) over a real closed ordered field**: deduced from the
Budan–Fourier theorem via `Polynomial.exists_add_two_mul_eq_signVariations_of_isRealClosed`. -/
theorem descartes_rule_of_signs_of_isRealClosed (p : R[X]) :
    ∃ ν : ℕ, Even ν ∧ p.roots.countP (0 < ·) + ν = p.signVariations := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_eq_signVariations_of_isRealClosed p
  exact ⟨2 * d, even_two_mul d, hd⟩

end RealClosed

end Polynomial
