module

public import PaperLib.RingTheory.Derivation.Polynomial
public import TauCeti.Algebra.MvPolynomial.PDeriv

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Univariate Variable-Slice Coefficients and Linear Slice Decomposition

This module develops univariate variable-slice coefficients on `MvPolynomial σ R` and variable-set
preservation for coefficient derivations:

- **Univariate variable-slice coefficients (`MvPolynomial.coeffOf`)**: extracts the polynomial
  coefficient $c_{u, d}(P)$ of $X_u^d$ in $P$ without requiring `[DecidableEq σ]`, establishing
  monomial-coefficient formulas, algebraic linearity, generator and variable-exclusion laws, partial
  degree bounds, finite univariate slice reconstruction
  `∑ d ∈ Finset.range (P.degreeOf u + 1), coeffOf u P d * X u ^ d = P`, partial-derivative
  expansions `pderiv_eq_sum_coeffOf`, and the linear slice decomposition
  `linear_slice_decomposition` for $P = A X_u + B$.
- **Derivation variable bounds (`MvPolynomial.vars_coeffDerivation_subset`)**: shows that
  coefficient derivation along `d : Derivation k R R` introduces no new polynomial indeterminates
  (while `MvPolynomial.vars_pderiv_subset` is provided upstream by
  `TauCeti.Algebra.MvPolynomial.PDeriv`).

## Main declarations

- `MvPolynomial.coeffOf`, `MvPolynomial.coeffOf_def`, `MvPolynomial.coeff_coeffOf`: univariate
  slice coefficient extraction and monomial-coefficient characterization.
- `MvPolynomial.notMem_vars_coeffOf`, `MvPolynomial.mem_vars_coeffOf_imp`,
  `MvPolynomial.degreeOf_coeffOf_le`, `MvPolynomial.coeffOf_eq_zero_of_degreeOf_lt`,
  `MvPolynomial.coeffOf_degreeOf_ne_zero_of_mem_vars`: variable exclusion, support inclusions, and
  degree/nonvanishing properties.
- `MvPolynomial.sum_coeffOf_mul_X_pow`, `MvPolynomial.pderiv_eq_sum_coeffOf`,
  `MvPolynomial.pderiv_eq_coeffOf_one_of_degreeOf_eq_one`,
  `MvPolynomial.linear_slice_decomposition`: finite reconstruction, formal partial derivative
  expansion, and linear slice decomposition.
- `MvPolynomial.vars_coeffDerivation_subset`: variable-set inclusion under `coeffDerivation`.

## References

* C. Valencia-Negrete, J. Flores, M. Perez, M. Romero de Terreros, M. Favela, *A Differential
  Algebraic Framework for Boundary Layer $α$-Models*, arXiv:2609.16442 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

/-! ### Univariate variable-slice coefficients and linear slice decomposition -/

section CoeffOf

variable {R σ : Type*} [CommSemiring R]

private lemma mem_vars_X_eq {q v : σ} (hv : v ∈ (X q : MvPolynomial σ R).vars) : v = q := by
  obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)] at hmv
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hmv)

/-- The $d$-th univariate variable-slice coefficient $c_{u, d}(P) \in R[X_\sigma]$ of a
multivariate polynomial $P \in R[X_\sigma]$ along $X_u$, collecting all monomials of $P$ with
exponent $d$ at $u$ and stripping the factor $X_u^d$. -/
noncomputable def coeffOf (u : σ) (P : MvPolynomial σ R) (d : ℕ) : MvPolynomial σ R :=
  ∑ s ∈ P.support with s u = d, monomial (s.erase u) (P.coeff s)

/-- Definitional unfolding of `MvPolynomial.coeffOf`. -/
theorem coeffOf_def (u : σ) (P : MvPolynomial σ R) (d : ℕ) :
    coeffOf u P d = ∑ s ∈ P.support with s u = d, monomial (s.erase u) (P.coeff s) := rfl

/-- Monomial-coefficient formula for `MvPolynomial.coeffOf`: at a multi-index $m$, the coefficient
equals `P.coeff (m + Finsupp.single u d)` when $m(u) = 0$ and vanishes when $m(u) \ne 0$. -/
@[simp, grind =]
theorem coeff_coeffOf (u : σ) (P : MvPolynomial σ R) (d : ℕ) (m : σ →₀ ℕ) :
    (coeffOf u P d).coeff m = if m u = 0 then P.coeff (m + Finsupp.single u d) else 0 := by
  classical
  rw [coeffOf_def, coeff_sum]
  split_ifs with hmu
  · by_cases hmem : m + Finsupp.single u d ∈ P.support
    · rw [Finset.sum_eq_single (m + Finsupp.single u d)]
      · have herase : (m + Finsupp.single u d).erase u = m := by
          ext v; by_cases hvu : v = u
          · subst hvu; simp [hmu]
          · simp [Finsupp.erase_ne hvu]
        rw [herase, coeff_monomial, ite_eq_left rfl]
      · intro s hs hne
        rw [coeff_monomial, ite_eq_right]; intro heq; apply hne
        rw [heq, ← (Finset.mem_filter.mp hs).2, Finsupp.erase_add_single]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨hmem, by simp [hmu]⟩))
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [coeff_monomial, ite_eq_right]; intro heq; apply hmem
      have hsu : s = m + Finsupp.single u d := by
        rw [heq, ← (Finset.mem_filter.mp hs).2, Finsupp.erase_add_single]
      exact hsu ▸ (Finset.mem_filter.mp hs).1
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [coeff_monomial, ite_eq_right]; intro heq; apply hmu
    rw [heq, Finsupp.erase_same]

@[simp, grind =]
theorem coeffOf_zero (u : σ) (d : ℕ) : coeffOf u (0 : MvPolynomial σ R) d = 0 := by ext m; simp

@[simp, grind =]
theorem coeffOf_add (u : σ) (P Q : MvPolynomial σ R) (d : ℕ) :
    coeffOf u (P + Q) d = coeffOf u P d + coeffOf u Q d := by
  ext m; simp only [coeff_coeffOf, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem coeffOf_C_mul (u : σ) (r : R) (P : MvPolynomial σ R) (d : ℕ) :
    coeffOf u (C r * P) d = C r * coeffOf u P d := by
  ext m; simp only [coeff_coeffOf, coeff_C_mul]; split_ifs <;> simp

/-- When $u \notin \mathrm{vars}(P)$, `coeffOf u P d` equals $P$ at $d = 0$ and `0` for
$d \ne 0$. -/
theorem coeffOf_eq_of_notMem_vars {u : σ} {P : MvPolynomial σ R} (hu : u ∉ P.vars) (d : ℕ) :
    coeffOf u P d = if d = 0 then P else 0 := by
  by_cases hd : d = 0
  · subst hd; ext m
    simp only [coeff_coeffOf, Finsupp.single_zero, add_zero, ↓reduceIte]
    split_ifs with hmu
    · rfl
    · symm; by_contra hne
      exact hmu (mem_support_notMem_vars_zero (mem_support_iff.mpr hne) hu)
  · ext m
    simp only [coeff_coeffOf, ite_eq_right hd, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
      Pi.zero_apply]
    split_ifs with hmu
    · by_contra hne
      have hzero := mem_support_notMem_vars_zero (mem_support_iff.mpr hne) hu
      simp [hmu, hd] at hzero
    · rfl

/-- When $u \notin \mathrm{vars}(P)$, the $0$-th slice coefficient along $X_u$ is $P$ itself. -/
theorem coeffOf_zero_of_notMem_vars {u : σ} {P : MvPolynomial σ R} (hu : u ∉ P.vars) :
    coeffOf u P 0 = P := by rw [coeffOf_eq_of_notMem_vars hu 0, ite_eq_left rfl]

/-- When $u \notin \mathrm{vars}(P)$ and $d \ne 0$, `coeffOf u P d = 0`. -/
theorem coeffOf_of_notMem_vars_of_ne_zero {u : σ} {P : MvPolynomial σ R} (hu : u ∉ P.vars)
    {d : ℕ} (hd : d ≠ 0) : coeffOf u P d = 0 := by
  rw [coeffOf_eq_of_notMem_vars hu d, ite_eq_right hd]

/-- Index-shift formula for `coeffOf` after multiplying by $X_u^k$. -/
theorem coeffOf_mul_X_pow (u : σ) (P : MvPolynomial σ R) (k d : ℕ) :
    coeffOf u (P * X u ^ k) d = if k ≤ d then coeffOf u P (d - k) else 0 := by
  classical
  by_cases hkd : k ≤ d
  · rw [ite_eq_left hkd]; ext m; simp only [coeff_coeffOf]
    split_ifs with hmu
    · rw [X_pow_eq_monomial, coeff_mul_monomial', mul_one, ite_eq_left]
      · congr 1; ext v
        simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply]
        split_ifs with huv
        · subst huv; omega
        · simp
      · intro v; simp only [Finsupp.single_apply, add_apply]
        split_ifs with huv
        · subst huv; omega
        · exact Nat.zero_le _
    · rfl
  · rw [ite_eq_right hkd]; ext m
    simp only [coeff_coeffOf, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
    split_ifs with hmu
    · rw [X_pow_eq_monomial, coeff_mul_monomial', ite_eq_right]; intro hle
      have hu := hle u; simp [hmu] at hu; omega
    · rfl

/-- Index-shift formula for `coeffOf` after multiplying by $X_u$. -/
theorem coeffOf_mul_X (u : σ) (P : MvPolynomial σ R) (d : ℕ) :
    coeffOf u (P * X u) d = if 1 ≤ d then coeffOf u P (d - 1) else 0 := by
  simpa using coeffOf_mul_X_pow u P 1 d

@[simp, grind =]
theorem coeffOf_C (u : σ) (r : R) (d : ℕ) :
    coeffOf u (C r : MvPolynomial σ R) d = if d = 0 then C r else 0 :=
  coeffOf_eq_of_notMem_vars (by simp) d

@[simp, grind =]
theorem coeffOf_X_self (u : σ) (d : ℕ) :
    coeffOf u (X u : MvPolynomial σ R) d = if d = 1 then 1 else 0 := by
  rw [← one_mul (X u : MvPolynomial σ R), coeffOf_mul_X, ← C_1, coeffOf_C]
  by_cases hd : d = 1
  · subst hd; simp
  · by_cases h1 : 1 ≤ d
    · have hd1 : d - 1 ≠ 0 := by omega
      simp [hd, h1, hd1]
    · simp [hd, h1]

@[simp, grind =]
theorem coeffOf_X_of_ne {u v : σ} (h : v ≠ u) (d : ℕ) :
    coeffOf u (X v : MvPolynomial σ R) d = if d = 0 then X v else 0 :=
  coeffOf_eq_of_notMem_vars (fun hu ↦ h (mem_vars_X_eq hu).symm) d

/-- The distinguished variable $u$ never appears in `coeffOf u P d`. -/
@[simp]
theorem notMem_vars_coeffOf (u : σ) (P : MvPolynomial σ R) (d : ℕ) :
    u ∉ (coeffOf u P d).vars := by
  intro hu
  obtain ⟨m, hm, hmu⟩ := (mem_vars_iff_mem_support u).mp hu
  have hne : (coeffOf u P d).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_coeffOf, ite_eq_right (Finsupp.mem_support_iff.mp hmu)] at hne
  exact hne rfl

/-- Every variable appearing in `coeffOf u P d` already appears in `P` and is distinct from `u`. -/
theorem mem_vars_coeffOf_imp {u v : σ} {P : MvPolynomial σ R} {d : ℕ}
    (hv : v ∈ (coeffOf u P d).vars) : v ∈ P.vars ∧ v ≠ u := by
  refine ⟨?_, fun hvu ↦ notMem_vars_coeffOf u P d (hvu ▸ hv)⟩
  obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
  have hcoeff : (coeffOf u P d).coeff m ≠ 0 := mem_support_iff.mp hm
  by_cases hmu : m u = 0
  · rw [coeff_coeffOf, ite_eq_left hmu] at hcoeff
    refine (mem_vars_iff_mem_support v).mpr ⟨m + Finsupp.single u d, mem_support_iff.mpr hcoeff, ?_⟩
    rw [Finsupp.mem_support_iff, add_apply]
    have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)
    omega
  · rw [coeff_coeffOf, ite_eq_right hmu] at hcoeff; exact False.elim (hcoeff rfl)

/-- Slice extraction never increases partial degree in any variable $v$. -/
theorem degreeOf_coeffOf_le (u v : σ) (P : MvPolynomial σ R) (d : ℕ) :
    (coeffOf u P d).degreeOf v ≤ P.degreeOf v := by
  rw [degreeOf_le_iff]; intro m hm
  have hcoeff : (coeffOf u P d).coeff m ≠ 0 := mem_support_iff.mp hm
  by_cases hmu : m u = 0
  · rw [coeff_coeffOf, ite_eq_left hmu] at hcoeff
    exact (Nat.le_add_right (m v) _).trans (monomial_le_degreeOf v (mem_support_iff.mpr hcoeff))
  · rw [coeff_coeffOf, ite_eq_right hmu] at hcoeff; exact False.elim (hcoeff rfl)

/-- `coeffOf u P d` vanishes whenever $\deg_u(P) < d$. -/
theorem coeffOf_eq_zero_of_degreeOf_lt {u : σ} {P : MvPolynomial σ R} {d : ℕ}
    (h : P.degreeOf u < d) : coeffOf u P d = 0 := by
  ext m
  simp only [coeff_coeffOf, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
  split_ifs with hmu
  · exact notMem_support_iff.mp (notMem_support_of_degreeOf_lt u (by simpa [hmu] using h))
  · rfl

/-- When $u \in \mathrm{vars}(P)$, the top slice coefficient `coeffOf u P (P.degreeOf u)` is
nonzero. -/
theorem coeffOf_degreeOf_ne_zero_of_mem_vars {u : σ} {P : MvPolynomial σ R} (hu : u ∈ P.vars) :
    coeffOf u P (P.degreeOf u) ≠ 0 := by
  have hP : P ≠ 0 := ne_zero_of_degreeOf_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hu)
  obtain ⟨s, hs, hsu⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr hP) fun m ↦ m u
  rw [← degreeOf_eq_sup u P] at hsu
  intro hzero
  have hc := congrArg (fun Q ↦ Q.coeff (s.erase u)) hzero
  simp only [coeff_coeffOf, Finsupp.erase_same, ↓reduceIte, AddMonoidAlgebra.coeff_zero,
    FunLike.coe_zero, Pi.zero_apply] at hc
  rw [hsu, Finsupp.erase_add_single] at hc
  exact mem_support_iff.mp hs hc

/-- Finite univariate slice reconstruction:
$\sum_{d=0}^{\deg_u(P)} c_{u, d}(P)\, X_u^d = P$. -/
theorem sum_coeffOf_mul_X_pow (u : σ) (P : MvPolynomial σ R) :
    ∑ d ∈ Finset.range (P.degreeOf u + 1), coeffOf u P d * X u ^ d = P := by
  classical
  conv_rhs =>
    rw [P.as_sum, ← Finset.sum_fiberwise_of_maps_to (g := fun s ↦ s u)
      (t := Finset.range (P.degreeOf u + 1))
      fun s hs ↦ Finset.mem_range_succ_iff.mpr (monomial_le_degreeOf u hs)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [coeffOf_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [← (Finset.mem_filter.mp hs).2, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
    Finsupp.erase_add_single]

/-- Formal partial derivative expansion of `P` along $X_u$ in terms of `coeffOf`. -/
theorem pderiv_eq_sum_coeffOf (u : σ) (P : MvPolynomial σ R) :
    pderiv u P = ∑ d ∈ Finset.range (P.degreeOf u),
      (d + 1) • (coeffOf u P (d + 1) * X u ^ d) := by
  conv_lhs => rw [← sum_coeffOf_mul_X_pow u P]
  rw [map_sum, Finset.sum_range_succ']
  have hzero : pderiv u (coeffOf u P 0 * X u ^ 0) = 0 := by
    rw [pow_zero, mul_one]; exact pderiv_eq_zero_of_notMem_vars (notMem_vars_coeffOf u P 0)
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [pderiv_mul, pderiv_eq_zero_of_notMem_vars (notMem_vars_coeffOf u P (d + 1)), zero_mul,
    zero_add, pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_left_comm]

/-- When $\deg_u(P) = 1$, the formal partial derivative $\partial_{X_u}(P)$ equals `coeffOf u P 1`.
-/
theorem pderiv_eq_coeffOf_one_of_degreeOf_eq_one {u : σ} {P : MvPolynomial σ R}
    (hdeg : P.degreeOf u = 1) : pderiv u P = coeffOf u P 1 := by
  rw [pderiv_eq_sum_coeffOf u P, hdeg, Finset.sum_range_one, zero_add, one_smul, pow_zero, mul_one]

/-- First slice coefficient of $P = A X_u + B$ with $u \notin \mathrm{vars}(A) \cup
\mathrm{vars}(B)$. -/
theorem coeffOf_linear_one {u : σ} {P A B : MvPolynomial σ R} (hP : P = A * X u + B)
    (huA : u ∉ A.vars) (huB : u ∉ B.vars) : coeffOf u P 1 = A := by
  rw [hP, coeffOf_add, coeffOf_mul_X, ite_eq_left le_rfl, Nat.sub_self,
    coeffOf_zero_of_notMem_vars huA, coeffOf_of_notMem_vars_of_ne_zero huB one_ne_zero, add_zero]

/-- Constant slice coefficient of $P = A X_u + B$ with $u \notin \mathrm{vars}(B)$. -/
theorem coeffOf_linear_zero {u : σ} {P A B : MvPolynomial σ R} (hP : P = A * X u + B)
    (huB : u ∉ B.vars) : coeffOf u P 0 = B := by
  rw [hP, coeffOf_add, coeffOf_mul_X, ite_eq_right (by omega), zero_add,
    coeffOf_zero_of_notMem_vars huB]

/-- Formal partial derivative of $P = A X_u + B$ with $u \notin \mathrm{vars}(A) \cup
\mathrm{vars}(B)$. -/
theorem pderiv_linear {u : σ} {P A B : MvPolynomial σ R} (hP : P = A * X u + B)
    (huA : u ∉ A.vars) (huB : u ∉ B.vars) : pderiv u P = A := by
  rw [hP, map_add, pderiv_mul, pderiv_eq_zero_of_notMem_vars huA,
    pderiv_eq_zero_of_notMem_vars huB, pderiv_X_self, zero_mul, mul_one, zero_add, add_zero]

/-- Degree along $u$ of $P = A X_u + B$ with $A \ne 0$ and $u \notin \mathrm{vars}(A) \cup
\mathrm{vars}(B)$. -/
theorem degreeOf_linear {u : σ} {P A B : MvPolynomial σ R} (hP : P = A * X u + B) (hA : A ≠ 0)
    (huA : u ∉ A.vars) (huB : u ∉ B.vars) : P.degreeOf u = 1 := by
  have hdegA : A.degreeOf u = 0 := not_not.mp (huA ∘ mem_vars_iff_degreeOf_ne_zero.mpr)
  have hdegB : B.degreeOf u = 0 := not_not.mp (huB ∘ mem_vars_iff_degreeOf_ne_zero.mpr)
  have hle : P.degreeOf u ≤ 1 := by
    rw [hP]; refine (degreeOf_add_le u (A * X u) B).trans (max_le ?_ (by omega))
    exact (degreeOf_mul_X_self u A).trans (by omega)
  have hge : 1 ≤ P.degreeOf u := by
    by_contra hlt; push Not at hlt
    exact hA ((coeffOf_linear_one hP huA huB).symm.trans (coeffOf_eq_zero_of_degreeOf_lt hlt))
  exact le_antisymm hle hge

/-- Variable membership $u \in \mathrm{vars}(P)$ for $P = A X_u + B$ with $A \ne 0$ and
$u \notin \mathrm{vars}(A) \cup \mathrm{vars}(B)$. -/
theorem mem_vars_linear {u : σ} {P A B : MvPolynomial σ R} (hP : P = A * X u + B) (hA : A ≠ 0)
    (huA : u ∉ A.vars) (huB : u ∉ B.vars) : u ∈ P.vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_linear hP hA huA huB]; exact one_ne_zero

/-- Complete univariate linear slice decomposition: if $P = A X_u + B$ with $A \ne 0$,
$u \notin \mathrm{vars}(A)$, and $u \notin \mathrm{vars}(B)$, then $u \in \mathrm{vars}(P)$,
$\deg_u(P) = 1$, $c_{u, 1}(P) = A$, $c_{u, 0}(P) = B$, and $\partial_{X_u}(P) = A$. -/
theorem linear_slice_decomposition {u : σ} {P A B : MvPolynomial σ R} (hP : P = A * X u + B)
    (hA : A ≠ 0) (huA : u ∉ A.vars) (huB : u ∉ B.vars) :
    u ∈ P.vars ∧ P.degreeOf u = 1 ∧ coeffOf u P 1 = A ∧ coeffOf u P 0 = B ∧ pderiv u P = A :=
  ⟨mem_vars_linear hP hA huA huB, degreeOf_linear hP hA huA huB,
    coeffOf_linear_one hP huA huB, coeffOf_linear_zero hP huB, pderiv_linear hP huA huB⟩

end CoeffOf

section CoeffOfRing

variable {R σ : Type*} [CommRing R]

@[simp, grind =]
theorem coeffOf_neg (u : σ) (P : MvPolynomial σ R) (d : ℕ) :
    coeffOf u (-P) d = -coeffOf u P d := by
  ext m
  simp only [coeff_coeffOf, AddMonoidAlgebra.coeff_neg, FunLike.coe_neg, Pi.neg_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem coeffOf_sub (u : σ) (P Q : MvPolynomial σ R) (d : ℕ) :
    coeffOf u (P - Q) d = coeffOf u P d - coeffOf u Q d := by
  ext m
  simp only [coeff_coeffOf, AddMonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply]
  split_ifs <;> simp

end CoeffOfRing

section CoeffDerivationVars

/-- Applying `MvPolynomial.coeffDerivation` never introduces new variables. -/
theorem vars_coeffDerivation_subset {k R σ : Type*} [CommSemiring k] [CommSemiring R]
    [Algebra k R] (d : Derivation k R R) (P : MvPolynomial σ R) :
    (coeffDerivation σ d P).vars ⊆ P.vars := by
  intro v hv
  obtain ⟨s, hs, hsv⟩ := (mem_vars_iff_mem_support v).mp hv
  rw [mem_support_iff, coeff_coeffDerivation] at hs
  exact (mem_vars_iff_mem_support v).mpr
    ⟨s, mem_support_iff.mpr (fun h0 ↦ hs (by rw [h0, map_zero])), hsv⟩

end CoeffDerivationVars

end MvPolynomial
