module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import Mathlib.Algebra.Polynomial.Div
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Laurent Polynomial Symbols and Formal Bilateral Laurent Series for Subdivision Schemes

This module develops the algebraic foundations of univariate binary subdivision schemes via Laurent
polynomial symbols in `R[T;T⁻¹]` and formal bilateral Laurent series over `ℤ`:

1. **Mask symbols and unit evaluations (`PaperLib.LaurentPolynomial`)**: construction of Laurent
   polynomial symbols `PaperLib.LaurentPolynomial.ofMask` from finitely supported integer masks
   `a : ℤ → R`, unit evaluation formulas using `TauCeti.laurentEval`, even- and
   odd-index coefficient sums `PaperLib.LaurentPolynomial.evenCoeffSum` and
   `PaperLib.LaurentPolynomial.oddCoeffSum`, and the parity characterization of
   `evenCoeffSum = 1 ∧ oddCoeffSum = 1` via
   `TauCeti.laurentEval 1 = 2 ∧ TauCeti.laurentEval (-1) = 0` whenever `2` is a
   unit (in particular over `ℝ`).
2. **Exact `(1 + T 1)`-factorization and support contraction (`PaperLib.LaurentPolynomial`)**:
   injectivity of multiplication by `1 + T 1` over arbitrary rings (without domain hypotheses),
   characterization of divisibility `p = (1 + T 1) * q` over arbitrary commutative rings by
   `TauCeti.laurentEval (-1) p = 0`, canonical quotient `PaperLib.LaurentPolynomial.divOneAddT`,
   unit-sum halving `TauCeti.laurentEval 1 ((1 + T 1) * q) = 2 * TauCeti.laurentEval 1 q`, and
   support contraction from `[L, U + 1]` to `[L, U]`.
3. **Formal bilateral Laurent series (`PaperLib.Subdivision.BilateralSeries`)**: bi-infinite formal
   series $\sum_{i \in \mathbb{Z}} c_i z^i$ equipped with their left `R[T;T⁻¹]`-module structure
   under discrete Cauchy convolution, canonical embeddings `ofSeq`, `ofLaurentPoly`, and `ofLp`
   (from `lp (fun _ : ℤ ↦ ℝ) ∞`), dyadic upsampling `compSq` ($\hat{c}(z) \mapsto \hat{c}(z^2)$),
   upsampled Cauchy convolution identities (both finite-sum and `tsum` forms, plus `ℓ^∞(ℤ)`
   boundedness), and the discrete Heaviside step series characterizing `p = (1 + T 1) * q` via
   `p • H.compSq = q • H`.
4. **Benchmarks and sharpness witnesses**: explicit factorizations `1 - T 2 = (1 + T 1) * (1 - T 1)`
   and scaled binomial symbols $2^{-d} (1 + z)^{d + 1}$, non-divisibility of `1 + T 2` by `1 + T 1`
   over `ℝ`, and characteristic-`2` sharpness of `IsUnit (2 : R)` in the parity equivalence.

## Main declarations

* `PaperLib.LaurentPolynomial.ofMask`, `PaperLib.LaurentPolynomial.coeff_ofMask`,
  `PaperLib.LaurentPolynomial.support_ofMask_subset`, `PaperLib.LaurentPolynomial.ofMask_zero`,
  `PaperLib.LaurentPolynomial.ofMask_add`, `PaperLib.LaurentPolynomial.ofMask_smul`
* `PaperLib.LaurentPolynomial.laurentEval_eq_sum`,
  `PaperLib.LaurentPolynomial.laurentEval_one_ofMask_eq_sum`,
  `PaperLib.LaurentPolynomial.laurentEval_neg_one_apply`
* `PaperLib.LaurentPolynomial.evenCoeffSum`, `PaperLib.LaurentPolynomial.oddCoeffSum`,
  `PaperLib.LaurentPolynomial.laurentEval_one_eq_evenCoeffSum_add_oddCoeffSum`,
  `PaperLib.LaurentPolynomial.laurentEval_neg_one_eq_evenCoeffSum_sub_oddCoeffSum`,
  `PaperLib.LaurentPolynomial.evenCoeffSum_eq_one_and_oddCoeffSum_eq_one_iff`,
  `PaperLib.LaurentPolynomial.evenCoeffSum_eq_one_and_oddCoeffSum_eq_one_real_iff`
* `PaperLib.LaurentPolynomial.mul_one_add_T_coeff`,
  `PaperLib.LaurentPolynomial.one_add_T_mul_right_injective`,
  `PaperLib.LaurentPolynomial.exists_eq_one_add_T_mul_iff`,
  `PaperLib.LaurentPolynomial.existsUnique_eq_one_add_T_mul_of_laurentEval_neg_one_eq_zero`,
  `PaperLib.LaurentPolynomial.divOneAddT`,
  `PaperLib.LaurentPolynomial.laurentEval_one_of_eq_one_add_T_mul`,
  `PaperLib.LaurentPolynomial.coeff_eq_zero_outside_Icc_of_one_add_T_mul`
* `PaperLib.Subdivision.BilateralSeries`, `PaperLib.Subdivision.BilateralSeries.ofSeq`,
  `PaperLib.Subdivision.BilateralSeries.ofLaurentPoly`, `PaperLib.Subdivision.BilateralSeries.ofLp`,
  `PaperLib.Subdivision.BilateralSeries.compSq`
* `PaperLib.Subdivision.BilateralSeries.smul_compSq_coeff_eq_tsum`,
  `PaperLib.Subdivision.BilateralSeries.smul_coeff_eq_tsum`,
  `PaperLib.Subdivision.BilateralSeries.tsum_mul_coeff_eq_of_smul_compSq_eq`,
  `PaperLib.Subdivision.BilateralSeries.tsum_lp_mul_mask_eq_of_smul_compSq_eq`,
  `PaperLib.Subdivision.BilateralSeries.norm_compSq_ofLp_le`,
  `PaperLib.Subdivision.BilateralSeries.norm_smul_ofLp_le`
* `PaperLib.Subdivision.heavisideSeq`, `PaperLib.Subdivision.heavisideLp`,
  `PaperLib.Subdivision.one_add_T_smul_compSq_heavisideSeq`,
  `PaperLib.Subdivision.smul_compSq_heavisideSeq_eq_smul_iff`,
  `PaperLib.Subdivision.smul_compSq_heavisideLp_eq_smul_iff`
* `PaperLib.LaurentPolynomial.one_sub_T_two_eq_one_add_T_mul_one_sub_T`,
  `PaperLib.LaurentPolynomial.not_exists_one_add_T_two_eq_one_add_T_mul`,
  `PaperLib.LaurentPolynomial.binomialSymbol_parity_and_factorization`,
  `PaperLib.LaurentPolynomial.exists_laurentEval_zmod_two_sharpness`

## References

* A. S. Cavaretta, W. Dahmen, and C. A. Micchelli, *Stationary subdivision*,
  Mem. Amer. Math. Soc. **93** (1991), no. 453, DOI: `10.1090/memo/0453`.
* N. Dyn, *Subdivision Schemes in Computer-Aided Geometric Design*, in *Advances in Numerical
  Analysis, Vol. II*, Oxford Univ. Press, 1992, pp. 36–104,
  DOI: `10.1093/oso/9780198534396.003.0002`.
* N. Dyn and D. Levin, *Subdivision schemes in geometric modelling*, Acta Numer. **11** (2002),
  73–144, DOI: `10.1017/s0962492902000028`.
* N. Dyn, K. Hormann, M. A. Sabin, and Z. Shen, *Polynomial reproduction by symmetric subdivision
  schemes*, J. Approx. Theory **155** (2008), 28–42, DOI: `10.1016/j.jat.2008.04.008`.
* C. Conti and K. Hormann, *Polynomial reproduction for univariate subdivision schemes of any
  arity*, J. Approx. Theory **163** (2010), 413–437, DOI: `10.1016/j.jat.2010.11.002`.
* I. J. Schoenberg, *Cardinal Spline Interpolation*, SIAM, 1973, DOI: `10.1137/1.9781611970555`.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993,
  DOI: `10.1007/978-3-662-02888-9`.
* Sergio López-Ureña, *Activation functions enabling the addition of neurons and layers without
  altering outcomes*, arXiv:2410.12625 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped ENNReal LaurentPolynomial Polynomial

namespace PaperLib.LaurentPolynomial

open _root_.LaurentPolynomial

/-! ### 1. Finitely supported integer masks and Laurent polynomial symbols -/

section Mask

variable {R : Type*} [Semiring R]

/-- Laurent polynomial symbol $\hat{a}(z) = \sum_{i \in \mathbb{Z}} a_i z^i \in R[T;T⁻¹]$
associated to a finitely supported integer mask `a : ℤ → R`. -/
noncomputable def ofMask (a : ℤ → R) (ha : (Function.support a).Finite) : R[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset ha.toFinset a fun _ hi ↦ ha.mem_toFinset.mpr hi)

/-- Definitional unfolding of `PaperLib.LaurentPolynomial.ofMask`. -/
theorem ofMask_def (a : ℤ → R) (ha : (Function.support a).Finite) :
    ofMask a ha =
      AddMonoidAlgebra.ofCoeff
        (Finsupp.onFinset ha.toFinset a fun _ hi ↦ ha.mem_toFinset.mpr hi) := by
  rfl

/-- The `i`-th coefficient of `ofMask a ha` equals `a i`. -/
@[simp, grind =]
theorem coeff_ofMask (a : ℤ → R) (ha : (Function.support a).Finite) (i : ℤ) :
    (ofMask a ha).coeff i = a i := by
  simp [ofMask_def]

/-- Exact `Finset` support of `ofMask a ha`. -/
theorem support_ofMask_eq (a : ℤ → R) (ha : (Function.support a).Finite) :
    (ofMask a ha).coeff.support = ha.toFinset := by
  ext i
  simp

/-- If `a` vanishes outside a finite set `s`, the coefficient support of `ofMask a ha` is contained
in `s`. -/
theorem support_ofMask_subset {a : ℤ → R} (ha : (Function.support a).Finite) {s : Finset ℤ}
    (hs : ∀ i, a i ≠ 0 → i ∈ s) : (ofMask a ha).coeff.support ⊆ s := by
  intro i hi
  simp only [Finsupp.mem_support_iff, coeff_ofMask] at hi
  exact hs i hi

/-- Laurent polynomial symbol of the zero mask is `0`. -/
@[simp, grind =]
theorem ofMask_zero (h0 : (Function.support (0 : ℤ → R)).Finite := by simp) :
    ofMask (0 : ℤ → R) h0 = 0 := by
  ext i
  simp

/-- `ofMask` commutes with pointwise mask addition. -/
theorem ofMask_add {a b : ℤ → R} (ha : (Function.support a).Finite)
    (hb : (Function.support b).Finite)
    (hab : (Function.support (a + b)).Finite := (ha.union hb).subset (Function.support_add a b)) :
    ofMask (a + b) hab = ofMask a ha + ofMask b hb := by
  ext i
  simp

/-- `ofMask` commutes with scalar multiplication. -/
theorem ofMask_smul {S : Type*} [SMulZeroClass S R] (c : S) {a : ℤ → R}
    (ha : (Function.support a).Finite)
    (hca : (Function.support (c • a)).Finite :=
      ha.subset fun _ hi h0 ↦ hi (by simp [Pi.smul_apply, h0])) :
    ofMask (c • a) hca = c • ofMask a ha := by
  ext i
  simp

@[simp, grind =]
theorem ofMask_coeff (p : R[T;T⁻¹])
    (hp : (Function.support p.coeff).Finite :=
      p.coeff.support.finite_toSet.subset fun _ hi ↦ Finsupp.mem_support_iff.mpr hi) :
    ofMask p.coeff hp = p := by
  ext i
  simp

end Mask

section MaskRing

variable {R : Type*} [Ring R]

/-- `ofMask` commutes with pointwise mask negation. -/
theorem ofMask_neg {a : ℤ → R} (ha : (Function.support a).Finite)
    (hna : (Function.support (-a)).Finite := by simpa [Function.support_neg] using ha) :
    ofMask (-a) hna = -ofMask a ha := by
  ext i
  simp

/-- `ofMask` commutes with pointwise mask subtraction. -/
theorem ofMask_sub {a b : ℤ → R} (ha : (Function.support a).Finite)
    (hb : (Function.support b).Finite)
    (hab : (Function.support (a - b)).Finite := (ha.union hb).subset (Function.support_sub a b)) :
    ofMask (a - b) hab = ofMask a ha - ofMask b hb := by
  ext i
  simp

end MaskRing

/-! ### 2. Unit evaluation homomorphisms and parity coefficient sums -/

section EvalUnitCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Explicit `Finsupp.sum` formula for `TauCeti.laurentEval`. -/
theorem laurentEval_eq_sum (u : Rˣ) (p : R[T;T⁻¹]) :
    TauCeti.laurentEval u p = p.coeff.sum fun n r ↦ r * (u ^ n : Rˣ) := by
  rw [TauCeti.laurentEval_eq_eval₂, eval₂_eq_smeval, smeval_eq_sum]
  rfl

/-- Evaluating `ofMask a ha` at `1 : Rˣ` over any `Finset` containing `Function.support a`. -/
theorem laurentEval_one_ofMask_eq_sum {a : ℤ → R} (ha : (Function.support a).Finite) {s : Finset ℤ}
    (hs : ∀ i, a i ≠ 0 → i ∈ s) :
    TauCeti.laurentEval (1 : Rˣ) (ofMask a ha) = ∑ i ∈ s, a i := by
  rw [_root_.LaurentPolynomial.laurentEval_one_eq_sum, Finsupp.sum]
  refine (Finset.sum_subset (support_ofMask_subset ha hs) ?_).trans ?_
  · intro i _ hi
    simpa using hi
  · exact Finset.sum_congr rfl fun i _ ↦ coeff_ofMask a ha i

end EvalUnitCommSemiring

section EvalUnitCommRing

variable {R : Type*} [CommRing R]

private lemma neg_one_unit_zpow_val (n : ℤ) :
    (((-1 : Rˣ) ^ n : Rˣ) : R) = if Even n then 1 else -1 := by
  have hsq : (-1 : Rˣ) ^ (2 : ℤ) = 1 := by ext; simp
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left (even_two_mul k), zpow_mul (-1 : Rˣ) 2 k, hsq, one_zpow, Units.val_one]
  · have hodd : ¬Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
    rw [ite_eq_right hodd, zpow_add, zpow_one, zpow_mul (-1 : Rˣ) 2 k, hsq, one_zpow, one_mul,
      Units.val_neg, Units.val_one]

/-- Evaluating a Laurent polynomial at `-1 : Rˣ` computes its alternating coefficient sum. -/
@[grind =]
theorem laurentEval_neg_one_apply (p : R[T;T⁻¹]) :
    TauCeti.laurentEval (-1 : Rˣ) p = p.coeff.sum fun n r ↦ if Even n then r else -r := by
  rw [laurentEval_eq_sum, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [neg_one_unit_zpow_val]
  split_ifs <;> simp

end EvalUnitCommRing

section ParitySums

/-- Sum $\sum_{j \in \mathbb{Z}} p_{2j}$ of the even-indexed coefficients of `p : R[T;T⁻¹]`. -/
def evenCoeffSum {R : Type*} [Semiring R] (p : R[T;T⁻¹]) : R :=
  ∑ i ∈ p.coeff.support with Even i, p.coeff i

/-- Sum $\sum_{j \in \mathbb{Z}} p_{2j+1}$ of the odd-indexed coefficients of `p : R[T;T⁻¹]`. -/
def oddCoeffSum {R : Type*} [Semiring R] (p : R[T;T⁻¹]) : R :=
  ∑ i ∈ p.coeff.support with Odd i, p.coeff i

/-- Definitional formula for `PaperLib.LaurentPolynomial.evenCoeffSum`. -/
theorem evenCoeffSum_def {R : Type*} [Semiring R] (p : R[T;T⁻¹]) :
    evenCoeffSum p = ∑ i ∈ p.coeff.support with Even i, p.coeff i := by rfl

/-- Definitional formula for `PaperLib.LaurentPolynomial.oddCoeffSum`. -/
theorem oddCoeffSum_def {R : Type*} [Semiring R] (p : R[T;T⁻¹]) :
    oddCoeffSum p = ∑ i ∈ p.coeff.support with Odd i, p.coeff i := by rfl

@[simp, grind =]
theorem evenCoeffSum_zero {R : Type*} [Semiring R] : evenCoeffSum (0 : R[T;T⁻¹]) = 0 := by
  simp [evenCoeffSum_def]

@[simp, grind =]
theorem oddCoeffSum_zero {R : Type*} [Semiring R] : oddCoeffSum (0 : R[T;T⁻¹]) = 0 := by
  simp [oddCoeffSum_def]

/-- Finite-sum reindexing `evenCoeffSum p = ∑ j ∈ s, p.coeff (2 * j)` whenever `s` contains all
active half-indices. -/
theorem evenCoeffSum_eq_sum_mul_two {R : Type*} [Semiring R] (p : R[T;T⁻¹]) {s : Finset ℤ}
    (hs : ∀ j, p.coeff (2 * j) ≠ 0 → j ∈ s) :
    evenCoeffSum p = ∑ j ∈ s, p.coeff (2 * j) := by
  classical
  rw [evenCoeffSum_def]
  have hsub : ∑ j ∈ {j ∈ s | p.coeff (2 * j) ≠ 0}, p.coeff (2 * j) =
      ∑ j ∈ s, p.coeff (2 * j) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    simp only [Finset.mem_filter, hj, true_and, not_not] at hnot
    exact hnot
  rw [← hsub]
  refine Finset.sum_bij' (fun i _ ↦ i / 2) (fun j _ ↦ 2 * j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hi ⊢
    obtain ⟨k, rfl⟩ := hi.2
    have hk : (k + k) / 2 = k := by omega
    rw [hk]
    have hne : p.coeff (2 * k) ≠ 0 := by simpa [two_mul] using hi.1
    exact ⟨hs k hne, hne⟩
  · intro j hj
    simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hj ⊢
    exact ⟨hj.2, even_two_mul j⟩
  · intro i hi
    simp only [Finset.mem_filter] at hi
    obtain ⟨k, rfl⟩ := hi.2
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_filter] at hi
    obtain ⟨k, rfl⟩ := hi.2
    have h2 : 2 * ((k + k) / 2) = k + k := by omega
    rw [h2]

/-- Finite-sum reindexing `oddCoeffSum p = ∑ j ∈ s, p.coeff (2 * j + 1)` whenever `s` contains all
active odd half-indices. -/
theorem oddCoeffSum_eq_sum_mul_two_add_one {R : Type*} [Semiring R] (p : R[T;T⁻¹]) {s : Finset ℤ}
    (hs : ∀ j, p.coeff (2 * j + 1) ≠ 0 → j ∈ s) :
    oddCoeffSum p = ∑ j ∈ s, p.coeff (2 * j + 1) := by
  classical
  rw [oddCoeffSum_def]
  have hsub : ∑ j ∈ {j ∈ s | p.coeff (2 * j + 1) ≠ 0}, p.coeff (2 * j + 1) =
      ∑ j ∈ s, p.coeff (2 * j + 1) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    simp only [Finset.mem_filter, hj, true_and, not_not] at hnot
    exact hnot
  rw [← hsub]
  refine Finset.sum_bij' (fun i _ ↦ (i - 1) / 2) (fun j _ ↦ 2 * j + 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hi ⊢
    obtain ⟨k, rfl⟩ := hi.2
    have hk : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hk]
    exact ⟨hs k hi.1, hi.1⟩
  · intro j hj
    simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hj ⊢
    exact ⟨hj.2, ⟨j, rfl⟩⟩
  · intro i hi
    simp only [Finset.mem_filter] at hi
    obtain ⟨k, rfl⟩ := hi.2
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_filter] at hi
    obtain ⟨k, rfl⟩ := hi.2
    have h2 : 2 * ((2 * k + 1 - 1) / 2) + 1 = 2 * k + 1 := by omega
    rw [h2]

/-- `tsum` characterization `evenCoeffSum p = ∑' j : ℤ, p.coeff (2 * j)`. -/
theorem evenCoeffSum_eq_tsum {R : Type*} [Semiring R] [TopologicalSpace R] (p : R[T;T⁻¹]) :
    evenCoeffSum p = ∑' j : ℤ, p.coeff (2 * j) := by
  let s : Finset ℤ := p.coeff.support.image fun i ↦ i / 2
  have hs : ∀ j, p.coeff (2 * j) ≠ 0 → j ∈ s := by
    intro j hj
    exact Finset.mem_image.mpr ⟨2 * j, Finsupp.mem_support_iff.mpr hj, by omega⟩
  rw [evenCoeffSum_eq_sum_mul_two p hs, tsum_eq_sum]
  intro j hj
  by_contra hne
  exact hj (hs j hne)

/-- `tsum` characterization `oddCoeffSum p = ∑' j : ℤ, p.coeff (2 * j + 1)`. -/
theorem oddCoeffSum_eq_tsum {R : Type*} [Semiring R] [TopologicalSpace R] (p : R[T;T⁻¹]) :
    oddCoeffSum p = ∑' j : ℤ, p.coeff (2 * j + 1) := by
  let s : Finset ℤ := p.coeff.support.image fun i ↦ (i - 1) / 2
  have hs : ∀ j, p.coeff (2 * j + 1) ≠ 0 → j ∈ s := by
    intro j hj
    exact Finset.mem_image.mpr ⟨2 * j + 1, Finsupp.mem_support_iff.mpr hj, by omega⟩
  rw [oddCoeffSum_eq_sum_mul_two_add_one p hs, tsum_eq_sum]
  intro j hj
  by_contra hne
  exact hj (hs j hne)

/-- Evaluating at `1` decomposes into the sum of even- and odd-index coefficient sums. -/
theorem laurentEval_one_eq_evenCoeffSum_add_oddCoeffSum {R : Type*} [CommSemiring R]
    (p : R[T;T⁻¹]) :
    TauCeti.laurentEval (1 : Rˣ) p = evenCoeffSum p + oddCoeffSum p := by
  rw [_root_.LaurentPolynomial.laurentEval_one_eq_sum, Finsupp.sum, evenCoeffSum_def,
    oddCoeffSum_def]
  have hodd : ({i ∈ p.coeff.support | Odd i} : Finset ℤ) =
      {i ∈ p.coeff.support | ¬Even i} := by
    ext i
    simp [Int.not_even_iff_odd]
  rw [hodd, Finset.sum_filter_add_sum_filter_not]

/-- Evaluating at `-1` decomposes into the difference of even- and odd-index coefficient sums. -/
theorem laurentEval_neg_one_eq_evenCoeffSum_sub_oddCoeffSum {R : Type*} [CommRing R]
    (p : R[T;T⁻¹]) :
    TauCeti.laurentEval (-1 : Rˣ) p = evenCoeffSum p - oddCoeffSum p := by
  rw [laurentEval_neg_one_apply, Finsupp.sum, evenCoeffSum_def, oddCoeffSum_def, sub_eq_add_neg]
  have hodd : ({i ∈ p.coeff.support | Odd i} : Finset ℤ) =
      {i ∈ p.coeff.support | ¬Even i} := by
    ext i
    simp [Int.not_even_iff_odd]
  rw [hodd, ← Finset.sum_neg_distrib,
    ← Finset.sum_filter_add_sum_filter_not p.coeff.support (Even ·)
      (fun i ↦ if Even i then p.coeff i else -p.coeff i)]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left (Finset.mem_filter.mp hi).2]
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.mem_filter.mp hi).2]

/-- Whenever `2` is a unit in `R`, both even- and odd-index coefficient sums equal `1` if and only
if `TauCeti.laurentEval (1 : Rˣ) p = 2` and `TauCeti.laurentEval (-1 : Rˣ) p = 0`. -/
theorem evenCoeffSum_eq_one_and_oddCoeffSum_eq_one_iff {R : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) (p : R[T;T⁻¹]) :
    evenCoeffSum p = 1 ∧ oddCoeffSum p = 1 ↔
      TauCeti.laurentEval (1 : Rˣ) p = 2 ∧ TauCeti.laurentEval (-1 : Rˣ) p = 0 := by
  rw [laurentEval_one_eq_evenCoeffSum_add_oddCoeffSum,
    laurentEval_neg_one_eq_evenCoeffSum_sub_oddCoeffSum]
  constructor
  · rintro ⟨he, ho⟩
    rw [he, ho, sub_self]
    exact ⟨one_add_one_eq_two, rfl⟩
  · rintro ⟨hadd, hsub⟩
    have heq : evenCoeffSum p = oddCoeffSum p := sub_eq_zero.mp hsub
    rw [← heq] at hadd
    have h2e : (2 : R) * evenCoeffSum p = (2 : R) * 1 := by
      rw [two_mul, mul_one, hadd]
    have he : evenCoeffSum p = 1 := h2.mul_left_cancel h2e
    exact ⟨he, heq.symm.trans he⟩

/-- Over `ℝ`, both even- and odd-index coefficient sums of `p : ℝ[T;T⁻¹]` equal `1` if and only if
`TauCeti.laurentEval (1 : ℝˣ) p = 2` and `TauCeti.laurentEval (-1 : ℝˣ) p = 0`. -/
theorem evenCoeffSum_eq_one_and_oddCoeffSum_eq_one_real_iff (p : ℝ[T;T⁻¹]) :
    evenCoeffSum p = 1 ∧ oddCoeffSum p = 1 ↔
      TauCeti.laurentEval (1 : ℝˣ) p = 2 ∧ TauCeti.laurentEval (-1 : ℝˣ) p = 0 :=
  evenCoeffSum_eq_one_and_oddCoeffSum_eq_one_iff (isUnit_iff_ne_zero.mpr two_ne_zero) p

end ParitySums

/-! ### 3. Exact `(1 + T 1)`-factorization and support contraction -/

section DivOneAddT

/-- Coefficient formula for left multiplication by `1 + T 1` over any semiring. -/
theorem mul_one_add_T_coeff {R : Type*} [Semiring R] (q : R[T;T⁻¹]) (i : ℤ) :
    ((1 + T 1) * q).coeff i = q.coeff i + q.coeff (i - 1) := by
  rw [add_mul, one_mul, AddMonoidAlgebra.coeff_add, add_apply, T_mul, coeff_mul_T]

/-- Multiplication by `1 + T 1` on `R[T;T⁻¹]` is injective over any ring `R` (without requiring
`[IsDomain R]`). -/
theorem one_add_T_mul_right_injective {R : Type*} [Ring R] :
    Function.Injective (fun q : R[T;T⁻¹] ↦ (1 + T 1) * q) := by
  intro q₁ q₂ h
  dsimp only at h
  have h0 : (1 + T 1) * (q₁ - q₂) = 0 := by rw [mul_sub, h, sub_self]
  suffices q₁ - q₂ = 0 by exact sub_eq_zero.mp this
  by_contra hne
  have hsupp : (q₁ - q₂).coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_eq_zero.not.mpr hne)
  let M := (q₁ - q₂).coeff.support.max' hsupp
  have hM : (q₁ - q₂).coeff M ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
  have hM1 : (q₁ - q₂).coeff (M + 1) = 0 := by
    rw [← Finsupp.notMem_support_iff]
    intro hm
    have hle := Finset.le_max' _ _ hm
    omega
  have hc := congrArg (fun r : R[T;T⁻¹] ↦ r.coeff (M + 1)) h0
  rw [mul_one_add_T_coeff, add_sub_cancel_right, hM1, zero_add,
    AddMonoidAlgebra.coeff_zero, zero_apply] at hc
  exact hM hc

/-- Over any commutative ring `R`, a Laurent polynomial `p : R[T;T⁻¹]` factors as `(1 + T 1) * q`
if and only if `TauCeti.laurentEval (-1 : Rˣ) p = 0`. -/
theorem exists_eq_one_add_T_mul_iff {R : Type*} [CommRing R] (p : R[T;T⁻¹]) :
    (∃ q : R[T;T⁻¹], p = (1 + T 1) * q) ↔ TauCeti.laurentEval (-1 : Rˣ) p = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_add, map_one, TauCeti.laurentEval_T, zpow_one, Units.val_neg, Units.val_one,
      add_neg_cancel, zero_mul]
  · intro hp
    obtain ⟨n, f, hf⟩ := p.exists_T_pow
    have hroot : f.IsRoot (-1) := by
      rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_id,
        show (-1 : R) = ((-1 : Rˣ) : R) by simp, ← eval₂_toLaurent, ← Algebra.algebraMap_self,
        ← TauCeti.laurentEval_eq_eval₂, hf, map_mul, hp, zero_mul]
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨g.toLaurent * T (-n), ?_⟩
    have h1 : (Polynomial.X - Polynomial.C (-1 : R)).toLaurent = (1 + T 1 : R[T;T⁻¹]) := by
      rw [map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, map_neg, map_one,
        sub_neg_eq_add, add_comm]
    have h2 : p * T n = (1 + T 1) * g.toLaurent := by
      rw [← hf, hg, map_mul, h1]
    calc
      p = p * T n * T (-n) := by rw [mul_T_assoc, add_neg_cancel, T_zero, mul_one]
      _ = (1 + T 1) * g.toLaurent * T (-n) := by rw [h2]
      _ = (1 + T 1) * (g.toLaurent * T (-n)) := mul_assoc _ _ _

/-- Existence and uniqueness of the `(1 + T 1)`-quotient when
`TauCeti.laurentEval (-1 : Rˣ) p = 0`. -/
theorem existsUnique_eq_one_add_T_mul_of_laurentEval_neg_one_eq_zero {R : Type*} [CommRing R]
    {p : R[T;T⁻¹]} (hp : TauCeti.laurentEval (-1 : Rˣ) p = 0) :
    ∃! q : R[T;T⁻¹], p = (1 + T 1) * q := by
  obtain ⟨q, hq⟩ := (exists_eq_one_add_T_mul_iff p).mpr hp
  exact ⟨q, hq, fun q' hq' ↦ one_add_T_mul_right_injective (hq'.symm.trans hq)⟩

/-- Canonical `(1 + T 1)`-quotient `q : R[T;T⁻¹]` satisfying `p = (1 + T 1) * q` when
`TauCeti.laurentEval (-1 : Rˣ) p = 0`. -/
noncomputable def divOneAddT {R : Type*} [CommRing R] (p : R[T;T⁻¹])
    (hp : TauCeti.laurentEval (-1 : Rˣ) p = 0) : R[T;T⁻¹] :=
  ((exists_eq_one_add_T_mul_iff p).mpr hp).choose

/-- Defining identity `(1 + T 1) * divOneAddT p hp = p`. -/
@[simp, grind =]
theorem one_add_T_mul_divOneAddT {R : Type*} [CommRing R] (p : R[T;T⁻¹])
    (hp : TauCeti.laurentEval (-1 : Rˣ) p = 0) :
    (1 + T 1) * divOneAddT p hp = p :=
  ((exists_eq_one_add_T_mul_iff p).mpr hp).choose_spec.symm

/-- Uniqueness characterization of `PaperLib.LaurentPolynomial.divOneAddT`. -/
theorem eq_divOneAddT_iff {R : Type*} [CommRing R] {p q : R[T;T⁻¹]}
    (hp : TauCeti.laurentEval (-1 : Rˣ) p = 0) :
    q = divOneAddT p hp ↔ p = (1 + T 1) * q :=
  ⟨fun h ↦ h ▸ (one_add_T_mul_divOneAddT p hp).symm,
    fun h ↦ one_add_T_mul_right_injective
      (h.symm.trans (one_add_T_mul_divOneAddT p hp).symm)⟩

/-- Evaluating `(1 + T 1) * q` at `1` multiplies `TauCeti.laurentEval (1 : Rˣ) q` by `2`. -/
theorem laurentEval_one_one_add_T_mul {R : Type*} [CommSemiring R] (q : R[T;T⁻¹]) :
    TauCeti.laurentEval (1 : Rˣ) ((1 + T 1) * q) = 2 * TauCeti.laurentEval (1 : Rˣ) q := by
  rw [map_mul, map_add, map_one, TauCeti.laurentEval_T, one_zpow, Units.val_one,
    one_add_one_eq_two]

/-- If `2` is a unit in `R`, `p = (1 + T 1) * q`, and `TauCeti.laurentEval (1 : Rˣ) p = 2`, then
`TauCeti.laurentEval (1 : Rˣ) q = 1`. -/
theorem laurentEval_one_of_eq_one_add_T_mul_of_isUnit_two {R : Type*} [CommSemiring R]
    (h2 : IsUnit (2 : R)) {p q : R[T;T⁻¹]} (hpq : p = (1 + T 1) * q)
    (hp1 : TauCeti.laurentEval (1 : Rˣ) p = 2) :
    TauCeti.laurentEval (1 : Rˣ) q = 1 := by
  rw [hpq, laurentEval_one_one_add_T_mul] at hp1
  exact h2.mul_left_cancel (hp1.trans (mul_one (2 : R)).symm)

/-- Over `ℝ`, if `p = (1 + T 1) * q` and `TauCeti.laurentEval (1 : ℝˣ) p = 2`, then
`TauCeti.laurentEval (1 : ℝˣ) q = 1`. -/
theorem laurentEval_one_of_eq_one_add_T_mul {p q : ℝ[T;T⁻¹]} (hpq : p = (1 + T 1) * q)
    (hp1 : TauCeti.laurentEval (1 : ℝˣ) p = 2) :
    TauCeti.laurentEval (1 : ℝˣ) q = 1 :=
  laurentEval_one_of_eq_one_add_T_mul_of_isUnit_two (isUnit_iff_ne_zero.mpr two_ne_zero) hpq hp1

/-- Support contraction under division by `1 + T 1`: if `p = (1 + T 1) * q` has support contained
in `[L, U + 1]`, then `q` has support contained in `[L, U]`. -/
theorem coeff_eq_zero_outside_Icc_of_one_add_T_mul {R : Type*} [Ring R] {p q : R[T;T⁻¹]}
    {L U : ℤ} (hpq : p = (1 + T 1) * q) (hp : ∀ i, p.coeff i ≠ 0 → L ≤ i ∧ i ≤ U + 1)
    {i : ℤ} (hqi : q.coeff i ≠ 0) :
    L ≤ i ∧ i ≤ U := by
  have hsupp : q.coeff.support.Nonempty := ⟨i, Finsupp.mem_support_iff.mpr hqi⟩
  let m := q.coeff.support.min' hsupp
  let M := q.coeff.support.max' hsupp
  have hm_mem : m ∈ q.coeff.support := Finset.min'_mem _ hsupp
  have hM_mem : M ∈ q.coeff.support := Finset.max'_mem _ hsupp
  have hm_prev : q.coeff (m - 1) = 0 := by
    rw [← Finsupp.notMem_support_iff]
    intro hm'
    have hle := Finset.min'_le _ _ hm'
    omega
  have hM_next : q.coeff (M + 1) = 0 := by
    rw [← Finsupp.notMem_support_iff]
    intro hM'
    have hle := Finset.le_max' _ _ hM'
    omega
  have hpm : p.coeff m ≠ 0 := by
    rw [hpq, mul_one_add_T_coeff, hm_prev, add_zero]
    exact Finsupp.mem_support_iff.mp hm_mem
  have hpM : p.coeff (M + 1) ≠ 0 := by
    rw [hpq, mul_one_add_T_coeff, add_sub_cancel_right, hM_next, zero_add]
    exact Finsupp.mem_support_iff.mp hM_mem
  have hLm : L ≤ m := (hp m hpm).1
  have hMU : M ≤ U := by
    have h1 := (hp (M + 1) hpM).2
    omega
  have hi_mem : i ∈ q.coeff.support := Finsupp.mem_support_iff.mpr hqi
  exact ⟨hLm.trans (Finset.min'_le _ _ hi_mem), (Finset.le_max' _ _ hi_mem).trans hMU⟩

/-- Set-level support contraction `Function.support q.coeff ⊆ Set.Icc L U` from
`Function.support p.coeff ⊆ Set.Icc L (U + 1)` when `p = (1 + T 1) * q`. -/
theorem support_subset_Icc_of_one_add_T_mul {R : Type*} [Ring R] {p q : R[T;T⁻¹]} {L U : ℤ}
    (hpq : p = (1 + T 1) * q) (hp : Function.support p.coeff ⊆ Set.Icc L (U + 1)) :
    Function.support q.coeff ⊆ Set.Icc L U :=
  fun _ hi ↦ coeff_eq_zero_outside_Icc_of_one_add_T_mul hpq (fun _ hj ↦ hp hj) hi

end DivOneAddT

/-! ### 4. Benchmarks and hypothesis-sharpness witnesses -/

section Benchmarks

/-- Explicit difference-of-squares factorization `1 - T 2 = (1 + T 1) * (1 - T 1)` in `R[T;T⁻¹]`. -/
theorem one_sub_T_two_eq_one_add_T_mul_one_sub_T {R : Type*} [CommRing R] :
    (1 - T 2 : R[T;T⁻¹]) = (1 + T 1) * (1 - T 1) := by
  have hT2 : (T 2 : R[T;T⁻¹]) = T 1 * T 1 := T_add 1 1
  rw [hT2]
  ring

/-- Binomial symbol factorization `(1 + T 1)^(d + 1) = (1 + T 1) * (1 + T 1)^d`. -/
theorem one_add_T_pow_succ_eq_mul {R : Type*} [Semiring R] (d : ℕ) :
    (1 + T 1 : R[T;T⁻¹]) ^ (d + 1) = (1 + T 1) * (1 + T 1) ^ d :=
  pow_succ' (1 + T 1) d

/-- Negative witness: `1 + T 2` is not divisible by `1 + T 1` in `ℝ[T;T⁻¹]`. -/
theorem not_exists_one_add_T_two_eq_one_add_T_mul :
    ¬∃ q : ℝ[T;T⁻¹], (1 + T 2 : ℝ[T;T⁻¹]) = (1 + T 1) * q := by
  rw [exists_eq_one_add_T_mul_iff]
  rw [map_add, map_one, TauCeti.laurentEval_T]
  have hsq : ((-1 : ℝˣ) ^ (2 : ℤ) : ℝˣ) = 1 := by ext; norm_num
  rw [hsq, Units.val_one]
  norm_num

/-- Positive benchmark on the degree-`d` cardinal B-spline subdivision symbol
`C ((2 : ℝ)⁻¹ ^ d) * (1 + T 1) ^ (d + 1)`: unit evaluations, parity sums, and
`(1 + T 1)`-quotient. -/
theorem binomialSymbol_parity_and_factorization (d : ℕ) :
    let p : ℝ[T;T⁻¹] := C ((2 : ℝ)⁻¹ ^ d) * (1 + T 1) ^ (d + 1)
    let q : ℝ[T;T⁻¹] := C ((2 : ℝ)⁻¹ ^ d) * (1 + T 1) ^ d
    p = (1 + T 1) * q ∧ TauCeti.laurentEval (1 : ℝˣ) p = 2 ∧
      TauCeti.laurentEval (-1 : ℝˣ) p = 0 ∧
      evenCoeffSum p = 1 ∧ oddCoeffSum p = 1 ∧ TauCeti.laurentEval (1 : ℝˣ) q = 1 := by
  intro p q
  have hpq : p = (1 + T 1) * q := by
    dsimp [p, q]
    rw [one_add_T_pow_succ_eq_mul]
    ring
  have hq1 : TauCeti.laurentEval (1 : ℝˣ) q = 1 := by
    dsimp [q]
    rw [map_mul, AlgHom.apply_laurentPolynomial_C_self, map_pow, map_add, map_one,
      TauCeti.laurentEval_T, one_zpow, Units.val_one, one_add_one_eq_two, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero d two_ne_zero)]
  have hp1 : TauCeti.laurentEval (1 : ℝˣ) p = 2 := by
    rw [hpq, laurentEval_one_one_add_T_mul, hq1, mul_one]
  have hpm1 : TauCeti.laurentEval (-1 : ℝˣ) p = 0 := (exists_eq_one_add_T_mul_iff p).mp ⟨q, hpq⟩
  have hpar := (evenCoeffSum_eq_one_and_oddCoeffSum_eq_one_real_iff p).mpr ⟨hp1, hpm1⟩
  exact ⟨hpq, hp1, hpm1, hpar.1, hpar.2, hq1⟩

/-- Sharpness of `IsUnit (2 : R)` in `evenCoeffSum_eq_one_and_oddCoeffSum_eq_one_iff`: in
`ZMod 2`, `p = 0` satisfies `TauCeti.laurentEval (1 : (ZMod 2)ˣ) p = 2` and
`TauCeti.laurentEval (-1 : (ZMod 2)ˣ) p = 0` while `evenCoeffSum p ≠ 1`. -/
theorem exists_laurentEval_zmod_two_sharpness :
    TauCeti.laurentEval (1 : (ZMod 2)ˣ) (0 : (ZMod 2)[T;T⁻¹]) = 2 ∧
      TauCeti.laurentEval (-1 : (ZMod 2)ˣ) (0 : (ZMod 2)[T;T⁻¹]) = 0 ∧
      evenCoeffSum (0 : (ZMod 2)[T;T⁻¹]) ≠ 1 := by
  refine ⟨?_, map_zero _, ?_⟩
  · rw [map_zero]
    exact (ZMod.natCast_self 2).symm
  · rw [evenCoeffSum_zero]
    exact zero_ne_one

end Benchmarks

end PaperLib.LaurentPolynomial

/-! ### 5. Formal bilateral Laurent series, dyadic upsampling, and Heaviside step series -/

namespace PaperLib.Subdivision

open _root_.LaurentPolynomial hiding ext

/-- Formal bilateral Laurent series $\sum_{i \in \mathbb{Z}} c_i z^i$ over `R`, represented by its
bi-infinite coefficient sequence `coeff : ℤ → R`. -/
structure BilateralSeries (R : Type*) where
  /-- The `i`-th coefficient of the formal bilateral Laurent series
  $\sum_{i \in \mathbb{Z}} c_i z^i$. -/
  coeff : ℤ → R

namespace BilateralSeries

section AlgebraicStructure

variable {R : Type*}

/-- Extensionality of `BilateralSeries` by pointwise coefficients. -/
@[ext]
theorem ext {s t : BilateralSeries R} (h : ∀ i, s.coeff i = t.coeff i) : s = t := by
  cases s; cases t
  congr
  exact funext h

/-- Injectivity of `BilateralSeries.coeff`. -/
theorem coeff_injective : Function.Injective (coeff (R := R)) :=
  fun _ _ h ↦ ext (congrFun h)

/-- Zero formal bilateral Laurent series. -/
instance instZero [Zero R] : Zero (BilateralSeries R) := ⟨⟨0⟩⟩

@[simp, grind =]
theorem zero_coeff [Zero R] (i : ℤ) : (0 : BilateralSeries R).coeff i = 0 := rfl

/-- Pointwise addition of formal bilateral Laurent series. -/
instance instAdd [Add R] : Add (BilateralSeries R) := ⟨fun s t ↦ ⟨s.coeff + t.coeff⟩⟩

@[simp, grind =]
theorem add_coeff [Add R] (s t : BilateralSeries R) (i : ℤ) :
    (s + t).coeff i = s.coeff i + t.coeff i := rfl

/-- Pointwise negation of formal bilateral Laurent series. -/
instance instNeg [Neg R] : Neg (BilateralSeries R) := ⟨fun s ↦ ⟨-s.coeff⟩⟩

@[simp, grind =]
theorem neg_coeff [Neg R] (s : BilateralSeries R) (i : ℤ) : (-s).coeff i = -s.coeff i := rfl

/-- Pointwise subtraction of formal bilateral Laurent series. -/
instance instSub [Sub R] : Sub (BilateralSeries R) := ⟨fun s t ↦ ⟨s.coeff - t.coeff⟩⟩

@[simp, grind =]
theorem sub_coeff [Sub R] (s t : BilateralSeries R) (i : ℤ) :
    (s - t).coeff i = s.coeff i - t.coeff i := rfl

/-- Additive commutative monoid structure on `BilateralSeries R`. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (BilateralSeries R) where
  add_assoc a b c := ext fun i ↦ add_assoc (a.coeff i) (b.coeff i) (c.coeff i)
  zero_add a := ext fun i ↦ zero_add (a.coeff i)
  add_zero a := ext fun i ↦ add_zero (a.coeff i)
  nsmul n s := ⟨n • s.coeff⟩
  nsmul_zero s := ext fun i ↦ zero_nsmul (s.coeff i)
  nsmul_succ n s := ext fun i ↦ succ_nsmul (s.coeff i) n
  add_comm a b := ext fun i ↦ add_comm (a.coeff i) (b.coeff i)

/-- Additive commutative group structure on `BilateralSeries R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (BilateralSeries R) where
  toAddCommMonoid := instAddCommMonoid
  sub_eq_add_neg a b := ext fun i ↦ sub_eq_add_neg (a.coeff i) (b.coeff i)
  zsmul n s := ⟨n • s.coeff⟩
  zsmul_zero' s := ext fun i ↦ zero_zsmul (s.coeff i)
  zsmul_succ' n s := ext fun i ↦ SubNegMonoid.zsmul_succ' n (s.coeff i)
  zsmul_neg' n s := ext fun i ↦ SubNegMonoid.zsmul_neg' n (s.coeff i)
  neg_add_cancel a := ext fun i ↦ neg_add_cancel (a.coeff i)

/-- Coefficientwise `R`-scalar multiplication on `BilateralSeries R`. -/
instance instSMulCoeff [Semiring R] : SMul R (BilateralSeries R) :=
  ⟨fun r s ↦ ⟨r • s.coeff⟩⟩

@[simp, grind =]
theorem smul_coeff [Semiring R] (r : R) (s : BilateralSeries R) (i : ℤ) :
    (r • s).coeff i = r * s.coeff i := rfl

/-- Coefficientwise `R`-module structure on `BilateralSeries R`. -/
instance instModuleCoeff [Semiring R] : Module R (BilateralSeries R) where
  one_smul s := ext fun i ↦ one_mul (s.coeff i)
  mul_smul r₁ r₂ s := ext fun i ↦ mul_assoc r₁ r₂ (s.coeff i)
  smul_zero r := ext fun _ ↦ mul_zero r
  smul_add r s t := ext fun i ↦ mul_add r (s.coeff i) (t.coeff i)
  add_smul r₁ r₂ s := ext fun i ↦ add_mul r₁ r₂ (s.coeff i)
  zero_smul s := ext fun i ↦ zero_mul (s.coeff i)

/-- Discrete Cauchy convolution action of `R[T;T⁻¹]` on `BilateralSeries R`:
`(p • s).coeff i = p.coeff.sum fun k a ↦ a * s.coeff (i - k)`. -/
noncomputable instance instSMulLaurent [Semiring R] : SMul R[T;T⁻¹] (BilateralSeries R) where
  smul p s := ⟨fun i ↦ p.coeff.sum fun k a ↦ a * s.coeff (i - k)⟩

/-- Explicit coefficient formula for the `R[T;T⁻¹]`-action on `BilateralSeries R`. -/
theorem laurent_smul_coeff [Semiring R] (p : R[T;T⁻¹]) (s : BilateralSeries R) (i : ℤ) :
    (p • s).coeff i = p.coeff.sum fun k a ↦ a * s.coeff (i - k) := rfl

private lemma C_mul_T_smul_coeff_aux [Semiring R] (a : R) (k : ℤ) (s : BilateralSeries R)
    (i : ℤ) :
    ((C a * T k) • s).coeff i = a * s.coeff (i - k) := by
  rw [laurent_smul_coeff, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_mul _)]

private lemma add_laurent_smul_aux [Semiring R] (p q : R[T;T⁻¹]) (s : BilateralSeries R) :
    (p + q) • s = p • s + q • s := by
  ext i
  rw [add_coeff, laurent_smul_coeff, laurent_smul_coeff, laurent_smul_coeff,
    AddMonoidAlgebra.coeff_add,
    Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]

private lemma laurent_smul_add_aux [Semiring R] (p : R[T;T⁻¹]) (s t : BilateralSeries R) :
    p • (s + t) = p • s + p • t := by
  ext i
  rw [add_coeff, laurent_smul_coeff, laurent_smul_coeff, laurent_smul_coeff,
    Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ mul_add (p.coeff k) (s.coeff (i - k)) (t.coeff (i - k))

/-- Left `R[T;T⁻¹]`-module structure on `BilateralSeries R` given by discrete Cauchy convolution. -/
noncomputable instance instModuleLaurent [Semiring R] : Module R[T;T⁻¹] (BilateralSeries R) where
  one_smul s := by
    ext i
    simpa [sub_zero] using C_mul_T_smul_coeff_aux (1 : R) 0 s i
  mul_smul p q s := by
    induction p using _root_.LaurentPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [add_mul, add_laurent_smul_aux, add_laurent_smul_aux, hp₁, hp₂]
    | C_mul_T k₁ a₁ =>
      induction q using _root_.LaurentPolynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [mul_add, add_laurent_smul_aux, add_laurent_smul_aux, hq₁, hq₂, laurent_smul_add_aux]
      | C_mul_T k₂ a₂ =>
        have hmul :
            (C a₁ * T k₁) *
              (C a₂ * T k₂) =
            C (a₁ * a₂) * T (k₁ + k₂) := by
          rw [mul_assoc, ← mul_assoc (T k₁),
            T_mul k₁ (C a₂), mul_assoc,
            ← T_add, ← mul_assoc, ← map_mul]
        ext i
        rw [hmul, C_mul_T_smul_coeff_aux, C_mul_T_smul_coeff_aux, C_mul_T_smul_coeff_aux,
          mul_assoc, sub_sub]
  smul_zero p := by
    ext i
    rw [laurent_smul_coeff, zero_coeff, Finsupp.sum]
    exact Finset.sum_eq_zero fun k _ ↦ mul_zero (p.coeff k)
  smul_add p s t := by exact laurent_smul_add_aux p s t
  add_smul p q s := by exact add_laurent_smul_aux p q s
  zero_smul s := by
    ext i
    rw [laurent_smul_coeff, zero_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

@[simp, grind =]
theorem C_mul_T_smul_coeff [Semiring R] (a : R) (k : ℤ) (s : BilateralSeries R) (i : ℤ) :
    ((C a * T k) • s).coeff i = a * s.coeff (i - k) :=
  C_mul_T_smul_coeff_aux a k s i

@[simp, grind =]
theorem C_smul_coeff [Semiring R] (a : R) (s : BilateralSeries R) (i : ℤ) :
    (C a • s).coeff i = a * s.coeff i := by
  simpa using C_mul_T_smul_coeff a 0 s i

@[simp, grind =]
theorem T_smul_coeff [Semiring R] (k : ℤ) (s : BilateralSeries R) (i : ℤ) :
    ((T k : R[T;T⁻¹]) • s).coeff i = s.coeff (i - k) := by
  simpa using C_mul_T_smul_coeff (1 : R) k s i

/-- Action of `1 + T 1` on `BilateralSeries R` adds consecutive coefficients. -/
theorem one_add_T_smul_coeff [Semiring R] (s : BilateralSeries R) (i : ℤ) :
    ((1 + T 1 : R[T;T⁻¹]) • s).coeff i = s.coeff i + s.coeff (i - 1) := by
  rw [add_smul, one_smul, add_coeff, T_smul_coeff]

/-- Scalar tower compatibility between `R`, `R[T;T⁻¹]`, and `BilateralSeries R`. -/
instance instIsScalarTowerCoeffLaurent [Semiring R] :
    IsScalarTower R R[T;T⁻¹] (BilateralSeries R) where
  smul_assoc r p s := by
    rw [smul_eq_C_mul, mul_smul]
    ext i
    rw [C_smul_coeff, smul_coeff]

end AlgebraicStructure

/-! ### 6. Canonical embeddings (`ofSeq`, `ofLaurentPoly`, `ofLp`) and dyadic upsampling -/

section EmbeddingsAndUpsampling

variable {R : Type*} [Semiring R]

/-- `R`-linear equivalence identifying bi-infinite sequences `ℤ → R` with `BilateralSeries R`. -/
def ofSeq : (ℤ → R) ≃ₗ[R] BilateralSeries R where
  toFun f := ⟨f⟩
  invFun s := s.coeff
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.Subdivision.BilateralSeries.ofSeq`. -/
theorem ofSeq_def (f : ℤ → R) : ofSeq f = ⟨f⟩ := by rfl

@[simp, grind =]
theorem ofSeq_coeff (f : ℤ → R) (i : ℤ) : (ofSeq f).coeff i = f i := by rfl

@[simp, grind =]
theorem ofSeq_symm_apply (s : BilateralSeries R) : ofSeq.symm s = s.coeff := by rfl

@[simp, grind =]
theorem ofSeq_coeff_self (s : BilateralSeries R) : ofSeq s.coeff = s := by rfl

/-- Canonical `R[T;T⁻¹]`-linear embedding of `R[T;T⁻¹]` into `BilateralSeries R`. -/
noncomputable def ofLaurentPoly : R[T;T⁻¹] →ₗ[R[T;T⁻¹]] BilateralSeries R where
  toFun p := ⟨p.coeff⟩
  map_add' p q := by
    ext i
    simp
  map_smul' p q := by
    change (⟨(p * q).coeff⟩ : BilateralSeries R) = p • ⟨q.coeff⟩
    induction p using _root_.LaurentPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      have h1 : (⟨((p₁ + p₂) * q).coeff⟩ : BilateralSeries R) =
          ⟨(p₁ * q).coeff⟩ + ⟨(p₂ * q).coeff⟩ := by
        ext i
        simp [add_mul]
      rw [h1, hp₁, hp₂, add_smul]
    | C_mul_T k a =>
      ext i
      rw [C_mul_T_smul_coeff]
      change ((C a * T k) * q).coeff i = _
      rw [mul_assoc, coeff_C_mul, T_mul, coeff_mul_T]

/-- Definitional unfolding of `PaperLib.Subdivision.BilateralSeries.ofLaurentPoly`. -/
theorem ofLaurentPoly_def (p : R[T;T⁻¹]) : ofLaurentPoly p = ⟨p.coeff⟩ := by rfl

@[simp, grind =]
theorem ofLaurentPoly_coeff (p : R[T;T⁻¹]) (i : ℤ) :
    (ofLaurentPoly p).coeff i = p.coeff i := by rfl

/-- `PaperLib.Subdivision.BilateralSeries.ofLaurentPoly` is injective. -/
theorem ofLaurentPoly_injective : Function.Injective (ofLaurentPoly (R := R)) :=
  fun _ _ h ↦ _root_.LaurentPolynomial.ext fun i ↦ congrArg (fun s ↦ s.coeff i) h

@[simp]
theorem ofLaurentPoly_inj {p q : R[T;T⁻¹]} :
    ofLaurentPoly p = ofLaurentPoly q ↔ p = q :=
  ofLaurentPoly_injective.eq_iff

/-- `ofLaurentPoly` intertwines Laurent polynomial multiplication with the module action. -/
theorem ofLaurentPoly_mul (p q : R[T;T⁻¹]) :
    ofLaurentPoly (p * q) = p • ofLaurentPoly q :=
  ofLaurentPoly.map_smul p q

/-- `ofLaurentPoly` maps `PaperLib.LaurentPolynomial.ofMask a ha` to `ofSeq a`. -/
@[simp, grind =]
theorem ofLaurentPoly_ofMask (a : ℤ → R) (ha : (Function.support a).Finite) :
    ofLaurentPoly (PaperLib.LaurentPolynomial.ofMask a ha) = ofSeq a := by
  ext i
  simp

/-- Canonical injective `ℝ`-linear embedding of `lp (fun _ : ℤ ↦ ℝ) ∞` into `BilateralSeries ℝ`. -/
def ofLp : lp (fun _ : ℤ ↦ ℝ) ∞ →ₗ[ℝ] BilateralSeries ℝ where
  toFun c := ⟨fun i ↦ c i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.Subdivision.BilateralSeries.ofLp`. -/
theorem ofLp_def (c : lp (fun _ : ℤ ↦ ℝ) ∞) : ofLp c = ⟨fun i ↦ c i⟩ := by rfl

@[simp, grind =]
theorem ofLp_coeff (c : lp (fun _ : ℤ ↦ ℝ) ∞) (i : ℤ) : (ofLp c).coeff i = c i := by rfl

/-- `PaperLib.Subdivision.BilateralSeries.ofLp` is injective. -/
theorem ofLp_injective : Function.Injective ofLp := by
  intro c d h
  ext i
  exact congrArg (fun s ↦ s.coeff i) h

@[simp]
theorem ofLp_inj {c d : lp (fun _ : ℤ ↦ ℝ) ∞} : ofLp c = ofLp d ↔ c = d :=
  ofLp_injective.eq_iff

/-- Dyadic upsampling `R`-linear operator $\hat{c}(z) \mapsto \hat{c}(z^2)$ on
`BilateralSeries R`. -/
def compSq : BilateralSeries R →ₗ[R] BilateralSeries R where
  toFun s := ⟨fun i ↦ if Even i then s.coeff (i / 2) else 0⟩
  map_add' s t := by
    ext i
    change (if Even i then (s + t).coeff (i / 2) else 0) =
      (if Even i then s.coeff (i / 2) else 0) + (if Even i then t.coeff (i / 2) else 0)
    split_ifs
    · rfl
    · exact (add_zero 0).symm
  map_smul' r s := by
    ext i
    change (if Even i then (r • s).coeff (i / 2) else 0) =
      r * (if Even i then s.coeff (i / 2) else 0)
    split_ifs
    · rfl
    · exact (mul_zero r).symm

/-- Explicit coefficient formula for `PaperLib.Subdivision.BilateralSeries.compSq`. -/
theorem compSq_coeff (s : BilateralSeries R) (i : ℤ) :
    s.compSq.coeff i = if Even i then s.coeff (i / 2) else 0 := by rfl

/-- Even-index coefficient of `s.compSq` recovers `s.coeff m`. -/
@[simp, grind =]
theorem compSq_coeff_mul_two (s : BilateralSeries R) (m : ℤ) :
    s.compSq.coeff (2 * m) = s.coeff m := by
  rw [compSq_coeff, ite_eq_left (even_two_mul m)]
  congr 1
  omega

/-- Odd-index coefficient of `s.compSq` vanishes. -/
@[simp, grind =]
theorem compSq_coeff_mul_two_add_one (s : BilateralSeries R) (m : ℤ) :
    s.compSq.coeff (2 * m + 1) = 0 := by
  rw [compSq_coeff, ite_eq_right (Int.not_even_iff_odd.mpr ⟨m, rfl⟩)]

/-- Dyadic upsampling `PaperLib.Subdivision.BilateralSeries.compSq` is injective. -/
theorem compSq_injective : Function.Injective (compSq (R := R)) := by
  intro s t h
  ext m
  simpa using congrArg (fun x ↦ x.coeff (2 * m)) h

end EmbeddingsAndUpsampling

/-! ### 7. Upsampled Cauchy convolution and `ℓ^∞(ℤ)` boundedness -/

section UpsampledConvolution

/-- Finite-sum formula for `(p • s).coeff i` over any `Finset` containing `p.coeff.support`. -/
theorem smul_coeff_eq_sum {R : Type*} [Semiring R] (p : R[T;T⁻¹]) (s : BilateralSeries R)
    (i : ℤ) {F : Finset ℤ} (hF : ∀ m, p.coeff m ≠ 0 → m ∈ F) :
    (p • s).coeff i = ∑ m ∈ F, p.coeff m * s.coeff (i - m) := by
  rw [laurent_smul_coeff, Finsupp.sum]
  refine Finset.sum_subset (fun m hm ↦ hF m (Finsupp.mem_support_iff.mp hm)) fun m _ hm ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hm, zero_mul]

/-- `tsum` formula `(p • s).coeff i = ∑' m : ℤ, p.coeff m * s.coeff (i - m)`. -/
theorem smul_coeff_eq_tsum {R : Type*} [Semiring R] [TopologicalSpace R] (p : R[T;T⁻¹])
    (s : BilateralSeries R) (i : ℤ) :
    (p • s).coeff i = ∑' m : ℤ, p.coeff m * s.coeff (i - m) := by
  rw [smul_coeff_eq_sum p s i (F := p.coeff.support) (fun m hm ↦ Finsupp.mem_support_iff.mpr hm),
    tsum_eq_sum]
  intro m hm
  rw [Finsupp.notMem_support_iff.mp hm, zero_mul]

/-- Finite-sum formula `(p • s.compSq).coeff i = ∑ m ∈ F, s.coeff m * p.coeff (i - 2 * m)` over a
commutative semiring whenever `F` contains all indices `m` with `p.coeff (i - 2 * m) ≠ 0`. -/
theorem smul_compSq_coeff_eq_sum {R : Type*} [CommSemiring R] (p : R[T;T⁻¹])
    (s : BilateralSeries R) (i : ℤ) {F : Finset ℤ}
    (hF : ∀ m, p.coeff (i - 2 * m) ≠ 0 → m ∈ F) :
    (p • s.compSq).coeff i = ∑ m ∈ F, s.coeff m * p.coeff (i - 2 * m) := by
  classical
  rw [laurent_smul_coeff, Finsupp.sum]
  have hsplit :
      ∑ k ∈ p.coeff.support, p.coeff k * s.compSq.coeff (i - k) =
        ∑ k ∈ {k ∈ p.coeff.support | Even (i - k)}, p.coeff k * s.compSq.coeff (i - k) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_).symm
    simp only [Finset.mem_filter, hk, true_and] at hnot
    rw [compSq_coeff, ite_eq_right hnot, mul_zero]
  rw [hsplit]
  have hsub :
      ∑ m ∈ {m ∈ F | p.coeff (i - 2 * m) ≠ 0}, s.coeff m * p.coeff (i - 2 * m) =
        ∑ m ∈ F, s.coeff m * p.coeff (i - 2 * m) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_
    simp only [Finset.mem_filter, hm, true_and, not_not] at hnot
    rw [hnot, mul_zero]
  rw [← hsub]
  refine Finset.sum_bij' (fun k _ ↦ (i - k) / 2) (fun m _ ↦ i - 2 * m) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hk ⊢
    obtain ⟨m, hm⟩ := hk.2
    have hdiv : (i - k) / 2 = m := by omega
    have hk_eq : i - 2 * m = k := by omega
    rw [hdiv]
    have hpm : p.coeff (i - 2 * m) ≠ 0 := by rw [hk_eq]; exact hk.1
    exact ⟨hF m hpm, hpm⟩
  · intro m hm
    simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hm ⊢
    exact ⟨hm.2, ⟨m, by omega⟩⟩
  · intro k hk
    simp only [Finset.mem_filter] at hk
    obtain ⟨m, hm⟩ := hk.2
    omega
  · intro m _
    omega
  · intro k hk
    simp only [Finset.mem_filter] at hk
    obtain ⟨m, hm⟩ := hk.2
    have hdiv : (i - k) / 2 = m := by omega
    have hk_eq : i - 2 * m = k := by omega
    have hik : i - k = 2 * m := by omega
    rw [hdiv, hik, compSq_coeff_mul_two, hk_eq, mul_comm]

/-- `tsum` formula `(p • s.compSq).coeff i = ∑' m : ℤ, s.coeff m * p.coeff (i - 2 * m)`. -/
theorem smul_compSq_coeff_eq_tsum {R : Type*} [CommSemiring R] [TopologicalSpace R]
    (p : R[T;T⁻¹]) (s : BilateralSeries R) (i : ℤ) :
    (p • s.compSq).coeff i = ∑' m : ℤ, s.coeff m * p.coeff (i - 2 * m) := by
  let F : Finset ℤ := p.coeff.support.image fun k ↦ (i - k) / 2
  have hF : ∀ m, p.coeff (i - 2 * m) ≠ 0 → m ∈ F := by
    intro m hm
    exact Finset.mem_image.mpr ⟨i - 2 * m, Finsupp.mem_support_iff.mpr hm, by omega⟩
  rw [smul_compSq_coeff_eq_sum p s i hF, tsum_eq_sum]
  intro m hm
  have hp0 : p.coeff (i - 2 * m) = 0 := by
    by_contra hne
    exact hm (hF m hne)
  rw [hp0, mul_zero]

/-- Coefficientwise equality of upsampled and ordinary Cauchy convolutions when
`p • s.compSq = q • s`. -/
theorem tsum_mul_coeff_eq_of_smul_compSq_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {p q : R[T;T⁻¹]} {s : BilateralSeries R} (h : p • s.compSq = q • s) (i : ℤ) :
    (∑' m : ℤ, s.coeff m * p.coeff (i - 2 * m)) = ∑' m : ℤ, q.coeff m * s.coeff (i - m) := by
  rw [← smul_compSq_coeff_eq_tsum, ← smul_coeff_eq_tsum, h]

/-- Dyadic upsampling of a bounded sequence `c : lp (fun _ : ℤ ↦ ℝ) ∞` remains in `ℓ^∞(ℤ)`. -/
theorem memℓp_infty_compSq_ofLp (c : lp (fun _ : ℤ ↦ ℝ) ∞) :
    Memℓp (ofLp c).compSq.coeff ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨‖c‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [compSq_coeff]
  split_ifs
  · exact lp.norm_apply_le_norm ENNReal.top_ne_zero c (i / 2)
  · simp

/-- Discrete Cauchy convolution of `p : ℝ[T;T⁻¹]` with `s : BilateralSeries ℝ` preserves bounded
coefficients whenever `Memℓp s.coeff ∞`. -/
theorem memℓp_infty_smul {p : ℝ[T;T⁻¹]} {s : BilateralSeries ℝ} (hs : Memℓp s.coeff ∞) :
    Memℓp (p • s).coeff ∞ := by
  rw [memℓp_infty_iff] at hs ⊢
  obtain ⟨M, hM⟩ := hs
  refine ⟨(∑ k ∈ p.coeff.support, ‖p.coeff k‖) * max M 0, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [laurent_smul_coeff, Finsupp.sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (hM ⟨i - k, rfl⟩).trans (le_max_left M 0)

/-- Discrete Cauchy convolution `p • ofLp c` has coefficients in `ℓ^∞(ℤ)`. -/
theorem memℓp_infty_smul_ofLp (p : ℝ[T;T⁻¹]) (c : lp (fun _ : ℤ ↦ ℝ) ∞) :
    Memℓp (p • ofLp c).coeff ∞ :=
  memℓp_infty_smul (lp.memℓp c)

/-- Upsampled Cauchy convolution `p • (ofLp c).compSq` has coefficients in `ℓ^∞(ℤ)`. -/
theorem memℓp_infty_smul_compSq_ofLp (p : ℝ[T;T⁻¹]) (c : lp (fun _ : ℤ ↦ ℝ) ∞) :
    Memℓp (p • (ofLp c).compSq).coeff ∞ :=
  memℓp_infty_smul (memℓp_infty_compSq_ofLp c)

/-- Quantitative `ℓ^∞(ℤ)` operator-norm bound `‖U₂ c‖_∞ ≤ ‖c‖_∞` for dyadic upsampling. -/
theorem norm_compSq_ofLp_le (c : lp (fun _ : ℤ ↦ ℝ) ∞) :
    ‖(⟨(ofLp c).compSq.coeff, memℓp_infty_compSq_ofLp c⟩ : lp (fun _ : ℤ ↦ ℝ) ∞)‖ ≤ ‖c‖ := by
  refine lp.norm_le_of_forall_le (norm_nonneg c) fun i ↦ ?_
  change ‖(ofLp c).compSq.coeff i‖ ≤ ‖c‖
  rw [compSq_coeff]
  split_ifs
  · exact lp.norm_apply_le_norm ENNReal.top_ne_zero c (i / 2)
  · simp

/-- Quantitative `ℓ^∞(ℤ)` operator-norm bound `‖p • c‖_∞ ≤ (∑ k ∈ supp p, |p_k|) * ‖c‖_∞` for
discrete Cauchy convolution by `p : ℝ[T;T⁻¹]`. -/
theorem norm_smul_ofLp_le (p : ℝ[T;T⁻¹]) (c : lp (fun _ : ℤ ↦ ℝ) ∞) :
    ‖(⟨(p • ofLp c).coeff, memℓp_infty_smul_ofLp p c⟩ : lp (fun _ : ℤ ↦ ℝ) ∞)‖ ≤
      (∑ k ∈ p.coeff.support, |p.coeff k|) * ‖c‖ := by
  refine lp.norm_le_of_forall_le
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg c)) fun i ↦ ?_
  change ‖(p • ofLp c).coeff i‖ ≤ (∑ k ∈ p.coeff.support, |p.coeff k|) * ‖c‖
  rw [laurent_smul_coeff, Finsupp.sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [ofLp_coeff, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero c (i - k))
    (abs_nonneg _)

/-- Coefficient formula for `(ofMask a ha) • (ofLp c).compSq` on `c : lp (fun _ : ℤ ↦ ℝ) ∞`. -/
theorem ofMask_smul_compSq_ofLp_coeff {a : ℤ → ℝ} (ha : (Function.support a).Finite)
    (c : lp (fun _ : ℤ ↦ ℝ) ∞) (i : ℤ) :
    ((PaperLib.LaurentPolynomial.ofMask a ha) • (ofLp c).compSq).coeff i =
      ∑' m : ℤ, c m * a (i - 2 * m) := by
  simpa using smul_compSq_coeff_eq_tsum (PaperLib.LaurentPolynomial.ofMask a ha) (ofLp c) i

/-- Coefficient formula for `(ofMask b hb) • ofLp c` on `c : lp (fun _ : ℤ ↦ ℝ) ∞`. -/
theorem ofMask_smul_ofLp_coeff {b : ℤ → ℝ} (hb : (Function.support b).Finite)
    (c : lp (fun _ : ℤ ↦ ℝ) ∞) (i : ℤ) :
    ((PaperLib.LaurentPolynomial.ofMask b hb) • ofLp c).coeff i =
      ∑' m : ℤ, b m * c (i - m) := by
  simpa using smul_coeff_eq_tsum (PaperLib.LaurentPolynomial.ofMask b hb) (ofLp c) i

/-- Specialization of upsampled Cauchy convolution equality to finitely supported real masks
`a, b : ℤ → ℝ` and a bounded sequence `c : lp (fun _ : ℤ ↦ ℝ) ∞`. -/
theorem tsum_lp_mul_mask_eq_of_smul_compSq_eq {a b : ℤ → ℝ}
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite)
    {c : lp (fun _ : ℤ ↦ ℝ) ∞}
    (h : (PaperLib.LaurentPolynomial.ofMask a ha) • (ofLp c).compSq =
      (PaperLib.LaurentPolynomial.ofMask b hb) • ofLp c)
    (i : ℤ) :
    (∑' m : ℤ, c m * a (i - 2 * m)) = ∑' m : ℤ, b m * c (i - m) := by
  simpa using tsum_mul_coeff_eq_of_smul_compSq_eq h i

end UpsampledConvolution

end BilateralSeries

/-! ### 8. Discrete Heaviside step sequence and `(1 + T 1)`-characterization -/

section Heaviside

/-- Discrete Heaviside step sequence `h_m = 1` for `0 ≤ m` and `0` for `m < 0`. -/
def heavisideSeq {R : Type*} [Zero R] [One R] : ℤ → R :=
  fun m ↦ if 0 ≤ m then 1 else 0

/-- Definitional unfolding of `PaperLib.Subdivision.heavisideSeq`. -/
theorem heavisideSeq_def {R : Type*} [Zero R] [One R] (m : ℤ) :
    heavisideSeq (R := R) m = if 0 ≤ m then 1 else 0 := by rfl

@[simp, grind =]
theorem heavisideSeq_of_nonneg {R : Type*} [Zero R] [One R] {m : ℤ} (hm : 0 ≤ m) :
    heavisideSeq (R := R) m = 1 :=
  ite_eq_left hm

@[simp, grind =]
theorem heavisideSeq_of_neg {R : Type*} [Zero R] [One R] {m : ℤ} (hm : m < 0) :
    heavisideSeq (R := R) m = 0 :=
  ite_eq_right (not_le.mpr hm)

/-- The real discrete Heaviside sequence belongs to `ℓ^∞(ℤ)`. -/
theorem memℓp_infty_heavisideSeq : Memℓp (heavisideSeq (R := ℝ)) ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩
  dsimp only
  rw [heavisideSeq_def]
  split_ifs <;> norm_num

/-- Bundled discrete Heaviside step sequence in `lp (fun _ : ℤ ↦ ℝ) ∞`. -/
noncomputable def heavisideLp : lp (fun _ : ℤ ↦ ℝ) ∞ :=
  ⟨heavisideSeq, memℓp_infty_heavisideSeq⟩

/-- Definitional unfolding of `PaperLib.Subdivision.heavisideLp`. -/
theorem heavisideLp_def :
    heavisideLp = ⟨heavisideSeq, memℓp_infty_heavisideSeq⟩ := by rfl

@[simp, grind =]
theorem heavisideLp_apply (m : ℤ) : heavisideLp m = heavisideSeq m := by rfl

@[simp, grind =]
theorem ofLp_heavisideLp :
    BilateralSeries.ofLp heavisideLp = BilateralSeries.ofSeq (heavisideSeq (R := ℝ)) := by
  ext m
  simp

/-- Fundamental Heaviside upsampling identity `(1 + z) \hat{h}(z^2) = \hat{h}(z)` over any
semiring `R`. -/
theorem one_add_T_smul_compSq_heavisideSeq {R : Type*} [Semiring R] :
    ((1 + T 1 : R[T;T⁻¹]) •
      (BilateralSeries.ofSeq (heavisideSeq (R := R))).compSq) =
    BilateralSeries.ofSeq (heavisideSeq (R := R)) := by
  ext i
  rw [BilateralSeries.one_add_T_smul_coeff, BilateralSeries.ofSeq_coeff]
  rcases Int.even_or_odd' i with ⟨m, rfl | rfl⟩
  · have hodd : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
    rw [BilateralSeries.compSq_coeff_mul_two, hodd, BilateralSeries.compSq_coeff_mul_two_add_one,
      add_zero, BilateralSeries.ofSeq_coeff, heavisideSeq_def, heavisideSeq_def]
    split_ifs <;> first | rfl | omega
  · rw [BilateralSeries.compSq_coeff_mul_two_add_one, add_sub_cancel_right,
      BilateralSeries.compSq_coeff_mul_two, zero_add, BilateralSeries.ofSeq_coeff,
      heavisideSeq_def, heavisideSeq_def]
    split_ifs <;> first | rfl | omega

/-- Over any ring `R`, the map `p ↦ p • (ofSeq heavisideSeq).compSq` is injective on `R[T;T⁻¹]`. -/
theorem smul_compSq_heavisideSeq_injective {R : Type*} [Ring R] :
    Function.Injective (fun p : R[T;T⁻¹] ↦
      p • (BilateralSeries.ofSeq (heavisideSeq (R := R))).compSq) := by
  intro p₁ p₂ h
  dsimp only at h
  have h0 : (p₁ - p₂) • (BilateralSeries.ofSeq (heavisideSeq (R := R))).compSq = 0 := by
    rw [sub_smul, h, sub_self]
  suffices p₁ - p₂ = 0 by exact sub_eq_zero.mp this
  by_contra hne
  have hsupp : (p₁ - p₂).coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_eq_zero.not.mpr hne)
  let m := (p₁ - p₂).coeff.support.min' hsupp
  have hm_mem : m ∈ (p₁ - p₂).coeff.support := Finset.min'_mem _ hsupp
  have hc := congrArg (fun s ↦ s.coeff m) h0
  rw [BilateralSeries.laurent_smul_coeff, Finsupp.sum, BilateralSeries.zero_coeff] at hc
  have hsingle :
      ∑ k ∈ (p₁ - p₂).coeff.support,
        (p₁ - p₂).coeff k *
          (BilateralSeries.ofSeq (heavisideSeq (R := R))).compSq.coeff (m - k) =
      (p₁ - p₂).coeff m := by
    rw [Finset.sum_eq_single m]
    · have hzero : m - m = 2 * 0 := by omega
      rw [hzero, BilateralSeries.compSq_coeff_mul_two, BilateralSeries.ofSeq_coeff,
        heavisideSeq_of_nonneg le_rfl, mul_one]
    · intro k hk hkm
      have hlt : m < k := lt_of_le_of_ne (Finset.min'_le _ _ hk) hkm.symm
      rw [BilateralSeries.compSq_coeff]
      split_ifs
      · rw [BilateralSeries.ofSeq_coeff, heavisideSeq_of_neg (by omega), mul_zero]
      · rw [mul_zero]
    · intro hm_not
      exact absurd hm_mem hm_not
  rw [hsingle] at hc
  exact (Finsupp.mem_support_iff.mp hm_mem) hc

/-- Over any ring `R`, the map `p ↦ p • ofSeq heavisideSeq` is injective on `R[T;T⁻¹]`. -/
theorem smul_heavisideSeq_injective {R : Type*} [Ring R] :
    Function.Injective (fun p : R[T;T⁻¹] ↦
      p • BilateralSeries.ofSeq (heavisideSeq (R := R))) := by
  intro p₁ p₂ h
  dsimp only at h
  rw [← one_add_T_smul_compSq_heavisideSeq, ← mul_smul, ← mul_smul] at h
  have h1 := smul_compSq_heavisideSeq_injective h
  have hcomm : ∀ r : R[T;T⁻¹],
      r * (1 + T 1) = (1 + T 1) * r :=
    fun r ↦ by rw [mul_add, add_mul, mul_one, one_mul, T_mul]
  rw [hcomm, hcomm] at h1
  exact PaperLib.LaurentPolynomial.one_add_T_mul_right_injective h1

/-- Discrete Heaviside characterization of `(1 + T 1)`-factorization over any ring `R`:
`p • (ofSeq heavisideSeq).compSq = q • ofSeq heavisideSeq` holds if and only if
`p = (1 + T 1) * q`. -/
theorem smul_compSq_heavisideSeq_eq_smul_iff {R : Type*} [Ring R] (p q : R[T;T⁻¹]) :
    p • (BilateralSeries.ofSeq (heavisideSeq (R := R))).compSq =
      q • BilateralSeries.ofSeq (heavisideSeq (R := R)) ↔
    p = (1 + T 1) * q := by
  have hcomm : q * (1 + T 1) = (1 + T 1) * q := by
    rw [mul_add, add_mul, mul_one, one_mul, T_mul]
  have hq : q • BilateralSeries.ofSeq (heavisideSeq (R := R)) =
      ((1 + T 1) * q) •
        (BilateralSeries.ofSeq (heavisideSeq (R := R))).compSq := by
    rw [← hcomm, mul_smul, one_add_T_smul_compSq_heavisideSeq]
  rw [hq]
  exact (smul_compSq_heavisideSeq_injective (R := R)).eq_iff

/-- Specialization of the discrete Heaviside `(1 + T 1)`-characterization to `heavisideLp` in
`lp (fun _ : ℤ ↦ ℝ) ∞`. -/
theorem smul_compSq_heavisideLp_eq_smul_iff (p q : ℝ[T;T⁻¹]) :
    p • (BilateralSeries.ofLp heavisideLp).compSq =
      q • BilateralSeries.ofLp heavisideLp ↔
    p = (1 + T 1) * q := by
  rw [ofLp_heavisideLp]
  exact smul_compSq_heavisideSeq_eq_smul_iff p q

end Heaviside

end PaperLib.Subdivision
