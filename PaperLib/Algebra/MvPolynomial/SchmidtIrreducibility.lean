module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Weighted Degree Multiplicativity and Schmidt's Criterion for Absolute Irreducibility

Weighted-degree multiplicativity for multivariate polynomials over integral domains (building on
`MvPolynomial.weightInitialForm` from `TauCeti.RingTheory.MvPolynomial.Initial.Weight`) and a
characteristic-free proof of Schmidt's weighted-corner criterion for absolute irreducibility of
bivariate polynomials.

1. **Weighted total degree multiplicativity and units**: over any commutative semiring `R` with
   `[NoZeroDivisors R]`, `weightedTotalDegree w` is additive on nonzero products (deduced from
   `MvPolynomial.weightInitialForm` and `weightedHomogeneousComponent_weightedTotalDegree_add`).
   When every `w i ≠ 0`, vanishing weighted total degree coincides with vanishing total degree, so
   nonzero units over a field coincide with polynomials of weighted degree `0`.
2. **Weighted-corner criterion (`MvPolynomial.irreducible_of_weighted_corners`,
   `MvPolynomial.isAbsolutelyIrreducible_of_weighted_corners`)**: over any field `K` (arbitrary
   characteristic), if `1 ≤ m`, `1 ≤ d`, `Nat.Coprime m d`, `f.coeff (Finsupp.single 0 m) ≠ 0`,
   `f.coeff (Finsupp.single 1 d) ≠ 0`, and `d * s 0 + m * s 1 ≤ m * d` on `f.support`, then for any
   factorization `f = g * h`, the two corners in `weightInitialForm ![d, m] (g * h)` force both
   `m` and `d` to divide `g.weightedTotalDegree ![d, m]`, hence `g` or `h` is a unit. Base change
   to `AlgebraicClosure K` yields absolute irreducibility.
3. **Separated polynomials `P(X₀) ± Q(X₁)`**: exact unconditional total degree
   `max P.natDegree Q.natDegree` and absolute irreducibility when `P, Q` have positive coprime
   degrees.
4. **Bivariate `K[X][Y]` formulation**: via `Polynomial.Bivariate.equivMvPolynomial`, relating
   `((equivMvPolynomial R).symm f).coeff i |>.coeff j` to
   `f.coeff (Finsupp.single 0 j + Finsupp.single 1 i)` yields Schmidt's degree-slope criteria on
   `MvPolynomial (Fin 2) K` and `K[X][Y]`.
5. **Non-vacuity and sharpness witnesses**: positive witnesses `X₀³ - X₁²`, `X₀³ - X₁⁵`, and
   `X₀³ + X₀ X₁ - X₁²`, plus negative sharpness witnesses refuting absolute irreducibility when
   coprimality (`X₀² - X₁²`), the `X₁^d` corner (`X₀ (X₀² + X₁²)`), or the upper weight bound
   (`(X₀³ + 1)(X₁² + 1)`) is dropped.

## Main declarations

* `MvPolynomial.weightedTotalDegree_mul`,
  `MvPolynomial.weightedTotalDegree_eq_zero_iff_totalDegree_eq_zero`,
  `MvPolynomial.isUnit_iff_weightedTotalDegree_eq_zero`.
* `MvPolynomial.weight_fin_two_eq_mul_iff_of_coprime`,
  `MvPolynomial.weightInitialForm_of_weighted_corners`,
  `MvPolynomial.irreducible_of_weighted_corners`,
  `MvPolynomial.isAbsolutelyIrreducible_of_weighted_corners`.
* `MvPolynomial.coeff_aeval_X`, `MvPolynomial.coeff_aeval_X_single`,
  `MvPolynomial.coeff_aeval_X_single_of_ne`,
  `MvPolynomial.totalDegree_aeval_X_zero_add_aeval_X_one`,
  `MvPolynomial.totalDegree_aeval_X_zero_sub_aeval_X_one`,
  `MvPolynomial.isAbsolutelyIrreducible_aeval_X_zero_sub_aeval_X_one_of_coprime`,
  `MvPolynomial.irreducible_aeval_X_zero_sub_aeval_X_one_of_coprime`,
  `MvPolynomial.isAbsolutelyIrreducible_aeval_X_zero_add_aeval_X_one_of_coprime`,
  `MvPolynomial.irreducible_aeval_X_zero_add_aeval_X_one_of_coprime`.
* `MvPolynomial.coeff_coeff_equivMvPolynomial_symm`, `MvPolynomial.coeff_equivMvPolynomial`,
  `MvPolynomial.isAbsolutelyIrreducible_of_schmidt_criterion`,
  `MvPolynomial.isAbsolutelyIrreducible_of_schmidt_criterion_strict`,
  `MvPolynomial.isAbsolutelyIrreducible_equivMvPolynomial_of_schmidt`,
  `Polynomial.Bivariate.irreducible_of_schmidt_criterion`.
* Positive and sharpness witnesses: `MvPolynomial.isAbsolutelyIrreducible_X_zero_cube_sub_X_one_sq`,
  `MvPolynomial.isAbsolutelyIrreducible_X_zero_cube_sub_X_one_pow_five`,
  `MvPolynomial.isAbsolutelyIrreducible_X_zero_cube_add_X_zero_mul_X_one_sub_X_one_sq`,
  `MvPolynomial.not_isAbsolutelyIrreducible_X_zero_sq_sub_X_one_sq`,
  `MvPolynomial.schmidt_coprime_sharpness_witness`,
  `MvPolynomial.not_isAbsolutelyIrreducible_X_zero_mul_X_zero_sq_add_X_one_sq`,
  `MvPolynomial.schmidt_corner_sharpness_witness`,
  `MvPolynomial.not_isAbsolutelyIrreducible_X_zero_cube_add_one_mul_X_one_sq_add_one`,
  `MvPolynomial.schmidt_weight_bound_sharpness_witness`.

## References

* A. Grebennikov, A. Sagdeev, A. Semchankau, A. Vasilevskii, *On the sequence $n! \bmod p$*,
  arXiv:2204.01153 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Weighted total degree multiplicativity and units -/

section WeightedTotalDegree

variable {σ R : Type*} [CommSemiring R]

/-- Over a commutative semiring with no zero divisors, weighted total degree is additive on nonzero
products. -/
theorem weightedTotalDegree_mul [NoZeroDivisors R] (w : σ → ℕ) {p q : MvPolynomial σ R}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).weightedTotalDegree w = p.weightedTotalDegree w + q.weightedTotalDegree w := by
  refine le_antisymm (weightedTotalDegree_mul_le w p q) ?_
  have hmul : weightInitialForm w p * weightInitialForm w q ≠ 0 :=
    mul_ne_zero (mt (weightInitialForm_eq_zero_iff w p).mp hp)
      (mt (weightInitialForm_eq_zero_iff w q).mp hq)
  rw [weightInitialForm_def, weightInitialForm_def,
    ← weightedHomogeneousComponent_weightedTotalDegree_add] at hmul
  obtain ⟨c, hc⟩ := exists_coeff_ne_zero hmul
  rw [coeff_weightedHomogeneousComponent] at hc
  split_ifs at hc with hwc
  · rw [← hwc]; exact le_weightedTotalDegree w (mem_support_iff.mpr hc)
  · exact absurd rfl hc

/-- For a weight function with all positive entries, vanishing weighted total degree is equivalent
to vanishing total degree. -/
theorem weightedTotalDegree_eq_zero_iff_totalDegree_eq_zero {w : σ → ℕ}
    (hw : ∀ i : σ, w i ≠ 0) (p : MvPolynomial σ R) :
    p.weightedTotalDegree w = 0 ↔ p.totalDegree = 0 := by
  rw [weightedTotalDegree_eq_zero_iff (nonTorsionWeight_of hw), totalDegree_eq_zero_iff]

/-- Over a field, for any positive weight function `w : σ → ℕ`, a nonzero polynomial is a unit if
and only if its weighted total degree is `0`. -/
theorem isUnit_iff_weightedTotalDegree_eq_zero {K : Type*} [Field K] {w : σ → ℕ}
    (hw : ∀ i : σ, w i ≠ 0) {p : MvPolynomial σ K} (hp : p ≠ 0) :
    IsUnit p ↔ p.weightedTotalDegree w = 0 := by
  rw [isUnit_iff_totalDegree_eq_zero hp, weightedTotalDegree_eq_zero_iff_totalDegree_eq_zero hw]

end WeightedTotalDegree

/-! ### 2. Bivariate coprime weight line and Schmidt's weighted-corner criterion -/

section WeightedCorners

private lemma fin_two_decomp (s : Fin 2 →₀ ℕ) :
    s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
  ext i; fin_cases i <;> simp

private lemma weight_fin_two (d m : ℕ) (s : Fin 2 →₀ ℕ) :
    Finsupp.weight ![d, m] s = d * s 0 + m * s 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  ring

private lemma weight_vec_ne_zero {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∀ i : Fin 2, (![d, m] : Fin 2 → ℕ) i ≠ 0 := by
  intro i; fin_cases i <;> simp <;> omega

/-- When `1 ≤ m`, `1 ≤ d`, and `Nat.Coprime m d`, the only multi-indices `s : Fin 2 →₀ ℕ` lying on
the weight line `d * s 0 + m * s 1 = m * d` are the two corners `Finsupp.single 0 m` and
`Finsupp.single 1 d`. -/
theorem weight_fin_two_eq_mul_iff_of_coprime {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hcop : Nat.Coprime m d) (s : Fin 2 →₀ ℕ) :
    d * s 0 + m * s 1 = m * d ↔ s = Finsupp.single 0 m ∨ s = Finsupp.single 1 d := by
  constructor
  · intro h
    have hdvd : d ∣ m * s 1 :=
      (Nat.dvd_add_right (dvd_mul_right d (s 0))).mp (by rw [h]; exact ⟨m, mul_comm m d⟩)
    have hdb : d ∣ s 1 := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hle : s 1 ≤ d :=
      Nat.le_of_mul_le_mul_left (by rw [← h]; exact Nat.le_add_left _ _) (by omega)
    rcases Nat.eq_zero_or_pos (s 1) with hb0 | hbpos
    · left
      have ha : s 0 = m := by
        rw [hb0, mul_zero, add_zero] at h
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (by rw [h, mul_comm])
      ext i; fin_cases i <;> simp [ha, hb0]
    · right
      have hbd : s 1 = d := le_antisymm hle (Nat.le_of_dvd hbpos hdb)
      have ha : s 0 = 0 := by
        rw [hbd] at h
        have h0 : d * s 0 = 0 := Nat.add_right_cancel (h.trans (zero_add (m * d)).symm)
        exact (mul_eq_zero.mp h0).resolve_left (by omega)
      ext i; fin_cases i <;> simp [ha, hbd]
  · rintro (rfl | rfl) <;> simp [mul_comm]

/-- For coprime positive weights `![d, m]`, if every monomial of `f` has weight at most `m * d` and
`f` has a nonzero `X₀^m` term, then its weight initial form is the binomial supported on
`Finsupp.single 0 m` and `Finsupp.single 1 d`. -/
theorem weightInitialForm_of_weighted_corners {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin 2) R} {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hcop : Nat.Coprime m d)
    (hX₀ : f.coeff (Finsupp.single 0 m) ≠ 0)
    (hsupp : ∀ s ∈ f.support, d * s 0 + m * s 1 ≤ m * d) :
    weightInitialForm ![d, m] f =
      monomial (Finsupp.single 0 m) (f.coeff (Finsupp.single 0 m)) +
        monomial (Finsupp.single 1 d) (f.coeff (Finsupp.single 1 d)) := by
  classical
  have hdeg : f.weightedTotalDegree ![d, m] = m * d := le_antisymm
    (Finset.sup_le fun s hs ↦ by simpa [weight_fin_two] using hsupp s hs)
    (by simpa [weight_fin_two, mul_comm] using
      le_weightedTotalDegree ![d, m] (mem_support_iff.mpr hX₀))
  have hne : Finsupp.single (0 : Fin 2) m ≠ Finsupp.single 1 d := by
    intro h; have h0 := congrArg (· 0) h; simp at h0; omega
  ext s
  rw [coeff_weightInitialForm, hdeg, weight_fin_two, AddMonoidAlgebra.coeff_add,
    add_apply, coeff_monomial, coeff_monomial]
  by_cases h0 : s = Finsupp.single 0 m
  · subst h0; simp [mul_comm, hne]
  · by_cases h1 : s = Finsupp.single 1 d
    · subst h1; simp [Ne.symm hne]
    · have hnw : d * s 0 + m * s 1 ≠ m * d := fun hw ↦ by
        rcases (weight_fin_two_eq_mul_iff_of_coprime hm hd hcop s).mp hw with rfl | rfl <;>
          contradiction
      simp [hnw, h0, h1]

/-- **Schmidt's weighted-corner irreducibility criterion**: over any field `K` (of arbitrary
characteristic), if `1 ≤ m`, `1 ≤ d`, `Nat.Coprime m d`, `f : MvPolynomial (Fin 2) K` has nonzero
coefficients at `X₀^m` and `X₁^d`, and every monomial `X₀^a X₁^b` in `f` satisfies
`d * a + m * b ≤ m * d`, then `f` is irreducible in `K[X₀, X₁]`. -/
theorem irreducible_of_weighted_corners {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hcop : Nat.Coprime m d)
    (hX₀ : f.coeff (Finsupp.single 0 m) ≠ 0)
    (hX₁ : f.coeff (Finsupp.single 1 d) ≠ 0)
    (hsupp : ∀ s ∈ f.support, d * s 0 + m * s 1 ≤ m * d) :
    Irreducible f := by
  classical
  let w : Fin 2 → ℕ := ![d, m]
  have hw_pos : ∀ i : Fin 2, w i ≠ 0 := weight_vec_ne_zero hd hm
  have hf0 : f ≠ 0 := fun h ↦ hX₀ (by simp [h])
  have hwf : f.weightedTotalDegree w = m * d := le_antisymm
    (Finset.sup_le fun s hs ↦ by simpa [w, weight_fin_two] using hsupp s hs)
    (by simpa [w, weight_fin_two, mul_comm] using
      le_weightedTotalDegree w (mem_support_iff.mpr hX₀))
  refine ⟨by rw [isUnit_iff_weightedTotalDegree_eq_zero hw_pos hf0, hwf]; exact
    Nat.mul_ne_zero (by omega) (by omega), ?_⟩
  intro g h hgh
  have hg0 : g ≠ 0 := fun hg ↦ hf0 (by simp [hgh, hg])
  have hh0 : h ≠ 0 := fun hh ↦ hf0 (by simp [hgh, hh])
  have hdeg_add : g.weightedTotalDegree w + h.weightedTotalDegree w = m * d := by
    rw [← weightedTotalDegree_mul w hg0 hh0, ← hgh, hwf]
  have hlead : weightInitialForm w f = weightInitialForm w g * weightInitialForm w h := by
    rw [hgh, weightInitialForm_mul]
  have hm_dvd : m ∣ g.weightedTotalDegree w := by
    have hne1 : (weightInitialForm w g * weightInitialForm w h).coeff (Finsupp.single 1 d) ≠
        0 := by
      rw [← hlead, coeff_weightInitialForm, hwf, ite_eq_left (by simp [w, weight_fin_two])]
      exact hX₁
    rw [coeff_mul] at hne1
    obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
    have ha0 : a 0 = 0 := by
      have h0 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) (Finset.mem_antidiagonal.mp hab)
      simp at h0; omega
    have hwa := isWeightedHomogeneous_weightInitialForm w g (left_ne_zero_of_mul hterm)
    rw [weight_fin_two, ha0, mul_zero, zero_add] at hwa
    exact ⟨a 1, hwa.symm⟩
  have hd_dvd : d ∣ g.weightedTotalDegree w := by
    have hne0 : (weightInitialForm w g * weightInitialForm w h).coeff (Finsupp.single 0 m) ≠
        0 := by
      rw [← hlead, coeff_weightInitialForm, hwf,
        ite_eq_left (by simp [w, weight_fin_two, mul_comm])]
      exact hX₀
    rw [coeff_mul] at hne0
    obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have ha1 : a 1 = 0 := by
      have h1 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) (Finset.mem_antidiagonal.mp hab)
      simp at h1; omega
    have hwa := isWeightedHomogeneous_weightInitialForm w g (left_ne_zero_of_mul hterm)
    rw [weight_fin_two, ha1, mul_zero, add_zero] at hwa
    exact ⟨a 0, hwa.symm⟩
  rcases Nat.eq_zero_or_pos (g.weightedTotalDegree w) with hdg0 | hdg_pos
  · exact Or.inl ((isUnit_iff_weightedTotalDegree_eq_zero hw_pos hg0).mpr hdg0)
  · have hle : m * d ≤ g.weightedTotalDegree w :=
      Nat.le_of_dvd hdg_pos (hcop.mul_dvd_of_dvd_of_dvd hm_dvd hd_dvd)
    exact Or.inr ((isUnit_iff_weightedTotalDegree_eq_zero hw_pos hh0).mpr (by omega))

/-- **Schmidt's weighted-corner criterion for absolute irreducibility**: over any field `K` (of
arbitrary characteristic), if `1 ≤ m`, `1 ≤ d`, `Nat.Coprime m d`, `f : MvPolynomial (Fin 2) K`
has nonzero coefficients at `X₀^m` and `X₁^d`, and every monomial `X₀^a X₁^b` in `f` satisfies
`d * a + m * b ≤ m * d`, then `f` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_of_weighted_corners {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hcop : Nat.Coprime m d)
    (hX₀ : f.coeff (Finsupp.single 0 m) ≠ 0)
    (hX₁ : f.coeff (Finsupp.single 1 d) ≠ 0)
    (hsupp : ∀ s ∈ f.support, d * s 0 + m * s 1 ≤ m * d) :
    f.IsAbsolutelyIrreducible := by
  rw [isAbsolutelyIrreducible_iff]
  let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  refine irreducible_of_weighted_corners hm hd hcop ?_ ?_ ?_
  · rw [coeff_map]; exact (map_ne_zero_iff φ φ.injective).mpr hX₀
  · rw [coeff_map]; exact (map_ne_zero_iff φ φ.injective).mpr hX₁
  · intro s hs; rw [support_map_of_injective f φ.injective] at hs; exact hsupp s hs

end WeightedCorners

/-! ### 3. Separated polynomials `P(X₀) ± Q(X₁)` and exact total degree -/

section SeparatedPolynomials

/-- Coefficient formula for a univariate polynomial `P : Polynomial R` evaluated at an indeterminate
`X i : MvPolynomial σ R`. -/
theorem coeff_aeval_X {σ R : Type*} [DecidableEq σ] [CommSemiring R] (i : σ) (P : Polynomial R)
    (s : σ →₀ ℕ) :
    (Polynomial.aeval (X i : MvPolynomial σ R) P).coeff s =
      if s = Finsupp.single i (s i) then P.coeff (s i) else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]
    split_ifs <;> simp
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, mul_one,
      coeff_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases h1 : s = Finsupp.single i n
    · subst h1; simp
    · rw [ite_eq_right h1]
      split_ifs with h2 h3
      · exfalso; exact h1 (by rw [h2, h3])
      · rfl
      · rfl

@[simp, grind =]
theorem coeff_aeval_X_single {σ R : Type*} [CommSemiring R] (i : σ) (P : Polynomial R) (k : ℕ) :
    (Polynomial.aeval (X i : MvPolynomial σ R) P).coeff (Finsupp.single i k) = P.coeff k := by
  classical simp [coeff_aeval_X]

@[simp]
theorem coeff_aeval_X_single_of_ne {σ R : Type*} [CommSemiring R] {i j : σ} (hij : i ≠ j)
    (P : Polynomial R) {k : ℕ} (hk : k ≠ 0) :
    (Polynomial.aeval (X i : MvPolynomial σ R) P).coeff (Finsupp.single j k) = 0 := by
  classical
  rw [coeff_aeval_X, ite_eq_right]
  intro h
  have hj := congrArg (fun u : σ →₀ ℕ ↦ u j) h
  simp only [Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right hij.symm] at hj
  exact hk hj

private lemma totalDegree_aeval_X_le {σ R : Type*} [CommSemiring R] (i : σ) (P : Polynomial R) :
    (Polynomial.aeval (X i : MvPolynomial σ R) P).totalDegree ≤ P.natDegree := by
  classical
  refine Finset.sup_le fun s hs ↦ ?_
  rw [mem_support_iff, coeff_aeval_X] at hs
  split_ifs at hs with heq
  · have hsum : s.sum (fun _ e ↦ e) = s i := by
      conv_lhs => rw [heq]
      exact Finsupp.sum_single_index rfl
    rw [hsum]
    exact Polynomial.le_natDegree_of_ne_zero hs
  · exact absurd rfl hs

/-- Exact total degree of a separated sum `P(X₀) + Q(X₁)` over any commutative semiring:
`(aeval (X 0) P + aeval (X 1) Q).totalDegree = max P.natDegree Q.natDegree`. -/
theorem totalDegree_aeval_X_zero_add_aeval_X_one {R : Type*} [CommSemiring R]
    (P Q : Polynomial R) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) P +
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) R) Q).totalDegree =
      max P.natDegree Q.natDegree := by
  apply le_antisymm
  · exact (totalDegree_add _ _).trans
      (max_le_max (totalDegree_aeval_X_le 0 P) (totalDegree_aeval_X_le 1 Q))
  · refine max_le ?_ ?_
    · rcases Nat.eq_zero_or_pos P.natDegree with hP0 | hPpos
      · simp [hP0]
      · have hPne : P ≠ 0 := fun h ↦ by simp [h] at hPpos
        have hcoeff : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) P +
            Polynomial.aeval (X 1 : MvPolynomial (Fin 2) R) Q).coeff
              (Finsupp.single 0 P.natDegree) ≠ 0 := by
          rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_aeval_X_single,
            coeff_aeval_X_single_of_ne (by decide : (1 : Fin 2) ≠ 0) Q hPpos.ne', add_zero]
          exact Polynomial.leadingCoeff_ne_zero.mpr hPne
        simpa using add_le_totalDegree_of_mem_support (mem_support_iff.mpr hcoeff)
    · rcases Nat.eq_zero_or_pos Q.natDegree with hQ0 | hQpos
      · simp [hQ0]
      · have hQne : Q ≠ 0 := fun h ↦ by simp [h] at hQpos
        have hcoeff : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) P +
            Polynomial.aeval (X 1 : MvPolynomial (Fin 2) R) Q).coeff
              (Finsupp.single 1 Q.natDegree) ≠ 0 := by
          rw [AddMonoidAlgebra.coeff_add, add_apply,
            coeff_aeval_X_single_of_ne (by decide : (0 : Fin 2) ≠ 1) P hQpos.ne',
            coeff_aeval_X_single, zero_add]
          exact Polynomial.leadingCoeff_ne_zero.mpr hQne
        simpa using add_le_totalDegree_of_mem_support (mem_support_iff.mpr hcoeff)

/-- Exact total degree of a separated difference `P(X₀) - Q(X₁)` over any commutative ring:
`(aeval (X 0) P - aeval (X 1) Q).totalDegree = max P.natDegree Q.natDegree`. -/
theorem totalDegree_aeval_X_zero_sub_aeval_X_one {R : Type*} [CommRing R]
    (P Q : Polynomial R) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) P -
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) R) Q).totalDegree =
      max P.natDegree Q.natDegree := by
  rw [sub_eq_add_neg, ← map_neg, totalDegree_aeval_X_zero_add_aeval_X_one, Polynomial.natDegree_neg]

/-- Over any field `K`, if `P, Q : K[X]` have positive coprime degrees, then `P(X₀) - Q(X₁)` is
absolutely irreducible in `K[X₀, X₁]`. -/
theorem isAbsolutelyIrreducible_aeval_X_zero_sub_aeval_X_one_of_coprime {K : Type*} [Field K]
    {P Q : Polynomial K} (hP : 1 ≤ P.natDegree) (hQ : 1 ≤ Q.natDegree)
    (hcop : Nat.Coprime P.natDegree Q.natDegree) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) P -
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) Q).IsAbsolutelyIrreducible := by
  have hPne : P ≠ 0 := fun h ↦ by simp [h] at hP
  have hQne : Q ≠ 0 := fun h ↦ by simp [h] at hQ
  refine isAbsolutelyIrreducible_of_weighted_corners hP hQ hcop ?_ ?_ ?_
  · rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_aeval_X_single,
      coeff_aeval_X_single_of_ne (by decide : (1 : Fin 2) ≠ 0) Q (by omega), sub_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hPne
  · rw [AddMonoidAlgebra.coeff_sub, sub_apply,
      coeff_aeval_X_single_of_ne (by decide : (0 : Fin 2) ≠ 1) P (by omega),
      coeff_aeval_X_single, zero_sub, neg_ne_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQne
  · intro s hs
    rw [mem_support_iff, AddMonoidAlgebra.coeff_sub, sub_apply] at hs
    by_cases h0 : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) P).coeff s ≠ 0
    · rw [coeff_aeval_X] at h0
      split_ifs at h0 with heq
      · have hs1 : s 1 = 0 := by simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) heq
        rw [hs1, mul_zero, add_zero, mul_comm P.natDegree Q.natDegree]
        exact Nat.mul_le_mul_left Q.natDegree (Polynomial.le_natDegree_of_ne_zero h0)
      · exact absurd rfl h0
    · push Not at h0
      have h1 : (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) Q).coeff s ≠ 0 :=
        fun hQ0 ↦ hs (by simp [h0, hQ0])
      rw [coeff_aeval_X] at h1
      split_ifs at h1 with heq
      · have hs0 : s 0 = 0 := by simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) heq
        rw [hs0, mul_zero, zero_add]
        exact Nat.mul_le_mul_left P.natDegree (Polynomial.le_natDegree_of_ne_zero h1)
      · exact absurd rfl h1

/-- Over any field `K`, if `P, Q : K[X]` have positive coprime degrees, then `P(X₀) - Q(X₁)` is
irreducible in `K[X₀, X₁]`. -/
theorem irreducible_aeval_X_zero_sub_aeval_X_one_of_coprime {K : Type*} [Field K]
    {P Q : Polynomial K} (hP : 1 ≤ P.natDegree) (hQ : 1 ≤ Q.natDegree)
    (hcop : Nat.Coprime P.natDegree Q.natDegree) :
    Irreducible (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) P -
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) Q) :=
  (isAbsolutelyIrreducible_aeval_X_zero_sub_aeval_X_one_of_coprime hP hQ hcop).irreducible

/-- Over any field `K`, if `P, Q : K[X]` have positive coprime degrees, then `P(X₀) + Q(X₁)` is
absolutely irreducible in `K[X₀, X₁]`. -/
theorem isAbsolutelyIrreducible_aeval_X_zero_add_aeval_X_one_of_coprime {K : Type*} [Field K]
    {P Q : Polynomial K} (hP : 1 ≤ P.natDegree) (hQ : 1 ≤ Q.natDegree)
    (hcop : Nat.Coprime P.natDegree Q.natDegree) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) P +
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) Q).IsAbsolutelyIrreducible := by
  rw [← sub_neg_eq_add, ← map_neg]
  exact isAbsolutelyIrreducible_aeval_X_zero_sub_aeval_X_one_of_coprime hP
    (by simpa [Polynomial.natDegree_neg] using hQ)
    (by simpa [Polynomial.natDegree_neg] using hcop)

/-- Over any field `K`, if `P, Q : K[X]` have positive coprime degrees, then `P(X₀) + Q(X₁)` is
irreducible in `K[X₀, X₁]`. -/
theorem irreducible_aeval_X_zero_add_aeval_X_one_of_coprime {K : Type*} [Field K]
    {P Q : Polynomial K} (hP : 1 ≤ P.natDegree) (hQ : 1 ≤ Q.natDegree)
    (hcop : Nat.Coprime P.natDegree Q.natDegree) :
    Irreducible (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) P +
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) Q) :=
  (isAbsolutelyIrreducible_aeval_X_zero_add_aeval_X_one_of_coprime hP hQ hcop).irreducible

end SeparatedPolynomials

/-! ### 4. Classical bivariate `K[X][Y]` Schmidt criterion -/

section BivariateSchmidt

open scoped Polynomial.Bivariate

/-- Reading `f ∈ R[X₀, X₁]` as a polynomial in `Y` over `R[X]` via
`Polynomial.Bivariate.equivMvPolynomial`, the `X^j`-coefficient of its `Y^i`-coefficient equals
`f.coeff (Finsupp.single 0 j + Finsupp.single 1 i)`. -/
@[simp]
theorem coeff_coeff_equivMvPolynomial_symm {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 2) R) (i j : ℕ) :
    (((Polynomial.Bivariate.equivMvPolynomial R).symm f).coeff i).coeff j =
      f.coeff (Finsupp.single 0 j + Finsupp.single 1 i) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial s c =>
    rw [Polynomial.Bivariate.equivMvPolynomial_symm_monomial, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hi
    · rw [Polynomial.coeff_C_mul_X_pow, coeff_monomial]
      split_ifs with hj hs hs
      · rfl
      · exfalso; exact hs (by ext k; fin_cases k <;> simp [hi, hj])
      · exfalso
        exact hj (by simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) hs)
      · rfl
    · rw [Polynomial.coeff_zero, coeff_monomial, ite_eq_right]
      intro hs
      exact (hi (by simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) hs)).elim

/-- Under `Polynomial.Bivariate.equivMvPolynomial`, the monomial coefficient at `s : Fin 2 →₀ ℕ`
equals `(p.coeff (s 1)).coeff (s 0)`. -/
@[simp]
theorem coeff_equivMvPolynomial {R : Type*} [CommSemiring R] (p : R[X][Y]) (s : Fin 2 →₀ ℕ) :
    (Polynomial.Bivariate.equivMvPolynomial R p).coeff s = (p.coeff (s 1)).coeff (s 0) := by
  have h := coeff_coeff_equivMvPolynomial_symm (Polynomial.Bivariate.equivMvPolynomial R p)
    (s 1) (s 0)
  rw [AlgEquiv.symm_apply_apply, ← fin_two_decomp s] at h
  exact h.symm

/-- **Schmidt's criterion in bivariate `K[X][Y]` form**: viewing `f ∈ K[X₀, X₁]` as a polynomial
`p = (Polynomial.Bivariate.equivMvPolynomial K).symm f` in `Y` over `K[X]`, if `p` has
`Y`-degree `d ≥ 1`, `p.coeff 0` has `X`-degree `m ≥ 1`, `Nat.Coprime m d`, and every nonzero
coefficient `p.coeff i` (`i ≤ d`) satisfies `d * (p.coeff i).natDegree ≤ (d - i) * m` (in
particular, `p.coeff d` is a nonzero constant), then `f` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_of_schmidt_criterion {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hcop : Nat.Coprime m d)
    (hdegY : ((Polynomial.Bivariate.equivMvPolynomial K).symm f).natDegree = d)
    (hdegX : (((Polynomial.Bivariate.equivMvPolynomial K).symm f).coeff 0).natDegree = m)
    (hbound : ∀ i ≤ d, ((Polynomial.Bivariate.equivMvPolynomial K).symm f).coeff i ≠ 0 →
      d * (((Polynomial.Bivariate.equivMvPolynomial K).symm f).coeff i).natDegree ≤
        (d - i) * m) :
    f.IsAbsolutelyIrreducible := by
  set p := (Polynomial.Bivariate.equivMvPolynomial K).symm f
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdegY; omega
  have hp0_ne : p.coeff 0 ≠ 0 := fun h ↦ by simp [h] at hdegX; omega
  have hpd_ne : p.coeff d ≠ 0 := by rw [← hdegY]; exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  have hpd_deg : (p.coeff d).natDegree = 0 := by
    have hle := hbound d le_rfl hpd_ne; simp at hle; exact hle.resolve_left (by omega)
  refine isAbsolutelyIrreducible_of_weighted_corners hm hd hcop ?_ ?_ ?_
  · have h := coeff_coeff_equivMvPolynomial_symm f 0 m
    simp only [Finsupp.single_zero, add_zero] at h
    rw [← h, ← hdegX]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0_ne
  · have h := coeff_coeff_equivMvPolynomial_symm f d 0
    simp only [Finsupp.single_zero, zero_add] at h
    rw [← h, ← hpd_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hpd_ne
  · intro s hs
    have hcoeff : (p.coeff (s 1)).coeff (s 0) ≠ 0 := by
      rw [coeff_coeff_equivMvPolynomial_symm, ← fin_two_decomp s]
      exact mem_support_iff.mp hs
    have hpi_ne : p.coeff (s 1) ≠ 0 := fun h0 ↦ hcoeff (by simp [h0])
    have hs1_le : s 1 ≤ d := by rw [← hdegY]; exact Polynomial.le_natDegree_of_ne_zero hpi_ne
    have hmul : d * s 0 ≤ (d - s 1) * m :=
      (Nat.mul_le_mul_left d (Polynomial.le_natDegree_of_ne_zero hcoeff)).trans
        (hbound (s 1) hs1_le hpi_ne)
    calc
      d * s 0 + m * s 1 ≤ (d - s 1) * m + m * s 1 := Nat.add_le_add_right hmul _
      _ = (d - s 1 + s 1) * m := by rw [mul_comm m (s 1), Nat.add_mul]
      _ = m * d := by rw [Nat.sub_add_cancel hs1_le, mul_comm]

/-- **Schmidt's criterion with strict intermediate degree-slope inequalities**: if
`p = (Polynomial.Bivariate.equivMvPolynomial K).symm f` has `Y`-degree `d ≥ 1`, constant leading
coefficient `(p.coeff d).natDegree = 0`, constant `Y`-term `X`-degree `m ≥ 1` coprime to `d`, and
`d * (p.coeff i).natDegree < (d - i) * m` for all `0 < i < d` with `p.coeff i ≠ 0`, then `f` is
absolutely irreducible. -/
theorem isAbsolutelyIrreducible_of_schmidt_criterion_strict {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hcop : Nat.Coprime m d)
    (hdegY : ((Polynomial.Bivariate.equivMvPolynomial K).symm f).natDegree = d)
    (hlead : (((Polynomial.Bivariate.equivMvPolynomial K).symm f).coeff d).natDegree = 0)
    (hdegX : (((Polynomial.Bivariate.equivMvPolynomial K).symm f).coeff 0).natDegree = m)
    (hmid : ∀ i, 0 < i → i < d →
      ((Polynomial.Bivariate.equivMvPolynomial K).symm f).coeff i ≠ 0 →
      d * (((Polynomial.Bivariate.equivMvPolynomial K).symm f).coeff i).natDegree <
        (d - i) * m) :
    f.IsAbsolutelyIrreducible := by
  refine isAbsolutelyIrreducible_of_schmidt_criterion hm hd hcop hdegY hdegX ?_
  intro i hid hi_ne
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp [hdegX]
  · rcases eq_or_lt_of_le hid with rfl | hi_lt
    · simp [hlead]
    · exact (hmid i hi_pos hi_lt hi_ne).le

/-- **Schmidt's criterion directly on `p : K[X][Y]`**: `Polynomial.Bivariate.equivMvPolynomial K p`
is absolutely irreducible whenever `p` satisfies the bivariate degree-slope bounds. -/
theorem isAbsolutelyIrreducible_equivMvPolynomial_of_schmidt {K : Type*} [Field K]
    {p : K[X][Y]} {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hcop : Nat.Coprime m d)
    (hdegY : p.natDegree = d) (hdegX : (p.coeff 0).natDegree = m)
    (hbound : ∀ i ≤ d, p.coeff i ≠ 0 → d * (p.coeff i).natDegree ≤ (d - i) * m) :
    (Polynomial.Bivariate.equivMvPolynomial K p).IsAbsolutelyIrreducible :=
  isAbsolutelyIrreducible_of_schmidt_criterion hm hd hcop
    (by simpa using hdegY) (by simpa using hdegX) (by simpa using hbound)

end BivariateSchmidt

/-! ### 5. Positive non-vacuity and negative sharpness witnesses -/

section Witnesses

private lemma coeff_X_zero_pow_mul_X_one_pow_eq {R : Type*} [CommSemiring R] (r m : ℕ)
    (s : Fin 2 →₀ ℕ) :
    (X 0 ^ r * X 1 ^ m : MvPolynomial (Fin 2) R).coeff s =
      if r = s 0 ∧ m = s 1 then 1 else 0 := by
  conv_lhs => rw [fin_two_decomp s]
  exact coeff_X_zero_pow_mul_X_one_pow (s 0) (s 1) r m

private lemma coeff_X_zero_pow {R : Type*} [CommSemiring R] (r : ℕ) (s : Fin 2 →₀ ℕ) :
    (X 0 ^ r : MvPolynomial (Fin 2) R).coeff s = if r = s 0 ∧ 0 = s 1 then 1 else 0 := by
  simpa using coeff_X_zero_pow_mul_X_one_pow_eq (R := R) r 0 s

private lemma coeff_X_one_pow {R : Type*} [CommSemiring R] (m : ℕ) (s : Fin 2 →₀ ℕ) :
    (X 1 ^ m : MvPolynomial (Fin 2) R).coeff s = if 0 = s 0 ∧ m = s 1 then 1 else 0 := by
  simpa using coeff_X_zero_pow_mul_X_one_pow_eq (R := R) 0 m s

private lemma not_isUnit_of_coeff_ne_zero {K : Type*} [Field K] {f : MvPolynomial (Fin 2) K}
    {s : Fin 2 →₀ ℕ} (hs : s ≠ 0) (hc : f.coeff s ≠ 0) : ¬ IsUnit f := by
  rw [isUnit_iff_totalDegree_eq_zero (fun h ↦ hc (by simp [h]))]
  intro hdeg
  have hle : s 0 + s 1 ≤ 0 := hdeg ▸ add_le_totalDegree_of_mem_support (mem_support_iff.mpr hc)
  exact hs (by ext i; fin_cases i <;> simp <;> omega)

/-- Positive non-vacuity witness: the cuspidal cubic `X₀³ - X₁²` is absolutely irreducible over
every field `K` (of arbitrary characteristic). -/
theorem isAbsolutelyIrreducible_X_zero_cube_sub_X_one_sq {K : Type*} [Field K] :
    (X 0 ^ 3 - X 1 ^ 2 : MvPolynomial (Fin 2) K).IsAbsolutelyIrreducible := by
  have heq : (X 0 ^ 3 - X 1 ^ 2 : MvPolynomial (Fin 2) K) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (Polynomial.X ^ 3 : Polynomial K) -
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) (Polynomial.X ^ 2 : Polynomial K) := by
    simp
  rw [heq]
  refine isAbsolutelyIrreducible_aeval_X_zero_sub_aeval_X_one_of_coprime (by simp) (by simp) ?_
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
  decide

/-- Positive non-vacuity witness: `X₀³ - X₁⁵` is absolutely irreducible over every field `K`. -/
theorem isAbsolutelyIrreducible_X_zero_cube_sub_X_one_pow_five {K : Type*} [Field K] :
    (X 0 ^ 3 - X 1 ^ 5 : MvPolynomial (Fin 2) K).IsAbsolutelyIrreducible := by
  have heq : (X 0 ^ 3 - X 1 ^ 5 : MvPolynomial (Fin 2) K) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (Polynomial.X ^ 3 : Polynomial K) -
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) (Polynomial.X ^ 5 : Polynomial K) := by
    simp
  rw [heq]
  refine isAbsolutelyIrreducible_aeval_X_zero_sub_aeval_X_one_of_coprime (by simp) (by simp) ?_
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
  decide

/-- Positive non-separated witness: `X₀³ + X₀ X₁ - X₁²` (with interior cross term `X₀ X₁` of weight
`5 < 6`) is absolutely irreducible over every field `K` of arbitrary characteristic. -/
theorem isAbsolutelyIrreducible_X_zero_cube_add_X_zero_mul_X_one_sub_X_one_sq {K : Type*}
    [Field K] :
    (X 0 ^ 3 + X 0 * X 1 - X 1 ^ 2 : MvPolynomial (Fin 2) K).IsAbsolutelyIrreducible := by
  have hcoeff (s : Fin 2 →₀ ℕ) :
      (X 0 ^ 3 + X 0 * X 1 - X 1 ^ 2 : MvPolynomial (Fin 2) K).coeff s =
        (if 3 = s 0 ∧ 0 = s 1 then 1 else 0) + (if 1 = s 0 ∧ 1 = s 1 then 1 else 0) -
          (if 0 = s 0 ∧ 2 = s 1 then 1 else 0) := by
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, AddMonoidAlgebra.coeff_add,
      add_apply, coeff_X_zero_pow, coeff_X_one_pow]
    simpa only [pow_one] using
      congrArg (fun x ↦ _ + x - _) (coeff_X_zero_pow_mul_X_one_pow_eq (R := K) 1 1 s)
  refine isAbsolutelyIrreducible_of_weighted_corners (m := 3) (d := 2)
    (by decide) (by decide) (by decide) ?_ ?_ ?_
  · rw [hcoeff]; simp
  · rw [hcoeff]; simp
  · intro s hs
    rw [mem_support_iff, hcoeff] at hs
    clear hcoeff
    split_ifs at hs <;> first | omega | simp at hs

/-- Negative sharpness witness: `X₀² - X₁²` is NOT absolutely irreducible over any field `K`,
showing that the coprimality hypothesis `Nat.Coprime m d` cannot be dropped. -/
theorem not_isAbsolutelyIrreducible_X_zero_sq_sub_X_one_sq {K : Type*} [Field K] :
    ¬ (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) K).IsAbsolutelyIrreducible := by
  intro hirr
  have hfac : (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) K) = (X 0 - X 1) * (X 0 + X 1) := by ring
  have hnu₁ : ¬ IsUnit (X 0 - X 1 : MvPolynomial (Fin 2) K) :=
    not_isUnit_of_coeff_ne_zero (s := Finsupp.single 0 1) (by simp) (by
      rw [AddMonoidAlgebra.coeff_sub, sub_apply]; simp)
  have hnu₂ : ¬ IsUnit (X 0 + X 1 : MvPolynomial (Fin 2) K) :=
    not_isUnit_of_coeff_ne_zero (s := Finsupp.single 0 1) (by simp) (by
      rw [AddMonoidAlgebra.coeff_add, add_apply]; simp)
  exact (hirr.irreducible.isUnit_or_isUnit hfac).elim hnu₁ hnu₂

/-- Full coprimality-sharpness witness: `f = X₀² - X₁²` satisfies all non-coprimality hypotheses of
Schmidt's weighted-corner criterion with `m = 2, d = 2`, fails `Nat.Coprime 2 2`, and fails
absolute irreducibility over every field `K`. -/
theorem schmidt_coprime_sharpness_witness {K : Type*} [Field K] :
    let f : MvPolynomial (Fin 2) K := X 0 ^ 2 - X 1 ^ 2
    1 ≤ 2 ∧ ¬ Nat.Coprime 2 2 ∧
      f.coeff (Finsupp.single 0 2) ≠ 0 ∧
      f.coeff (Finsupp.single 1 2) ≠ 0 ∧
      (∀ s ∈ f.support, 2 * s 0 + 2 * s 1 ≤ 2 * 2) ∧
      ¬ f.IsAbsolutelyIrreducible := by
  have hcoeff (s : Fin 2 →₀ ℕ) : (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) K).coeff s =
      (if 2 = s 0 ∧ 0 = s 1 then 1 else 0) - (if 0 = s 0 ∧ 2 = s 1 then 1 else 0) := by
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_X_zero_pow, coeff_X_one_pow]
  refine ⟨by decide, by decide, ?_, ?_, ?_, not_isAbsolutelyIrreducible_X_zero_sq_sub_X_one_sq⟩
  · rw [hcoeff]; simp
  · rw [hcoeff]; simp
  · intro s hs
    rw [mem_support_iff, hcoeff] at hs
    clear hcoeff
    split_ifs at hs <;> first | omega | simp at hs

/-- Negative sharpness witness: `X₀ * (X₀² + X₁²)` is NOT absolutely irreducible over any field
`K`, showing that the nonzero `X₁^d` corner hypothesis cannot be dropped. -/
theorem not_isAbsolutelyIrreducible_X_zero_mul_X_zero_sq_add_X_one_sq {K : Type*} [Field K] :
    ¬ (X 0 * (X 0 ^ 2 + X 1 ^ 2) : MvPolynomial (Fin 2) K).IsAbsolutelyIrreducible := by
  intro hirr
  have hnu₁ : ¬ IsUnit (X 0 : MvPolynomial (Fin 2) K) :=
    not_isUnit_of_coeff_ne_zero (s := Finsupp.single 0 1) (by simp) (by simp [coeff_X])
  have hnu₂ : ¬ IsUnit (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) K) :=
    not_isUnit_of_coeff_ne_zero (s := Finsupp.single 0 2) (by simp) (by
      rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_X_zero_pow, coeff_X_one_pow]; simp)
  exact (hirr.irreducible.isUnit_or_isUnit rfl).elim hnu₁ hnu₂

/-- Full corner-sharpness witness: `f = X₀ * (X₀² + X₁²)` satisfies `1 ≤ 3`, `1 ≤ 4`,
`Nat.Coprime 3 4`, `f.coeff (Finsupp.single 0 3) ≠ 0`, and `4 * s 0 + 3 * s 1 ≤ 3 * 4` for all
`s ∈ f.support`, fails only `f.coeff (Finsupp.single 1 4) ≠ 0`, and is not absolutely irreducible
over any field `K`. -/
theorem schmidt_corner_sharpness_witness {K : Type*} [Field K] :
    let f : MvPolynomial (Fin 2) K := X 0 * (X 0 ^ 2 + X 1 ^ 2)
    Nat.Coprime 3 4 ∧
      f.coeff (Finsupp.single 0 3) ≠ 0 ∧
      f.coeff (Finsupp.single 1 4) = 0 ∧
      (∀ s ∈ f.support, 4 * s 0 + 3 * s 1 ≤ 3 * 4) ∧
      ¬ f.IsAbsolutelyIrreducible := by
  have hcoeff (s : Fin 2 →₀ ℕ) : (X 0 * (X 0 ^ 2 + X 1 ^ 2) : MvPolynomial (Fin 2) K).coeff s =
      (if 3 = s 0 ∧ 0 = s 1 then 1 else 0) + (if 1 = s 0 ∧ 2 = s 1 then 1 else 0) := by
    have h : (X 0 * (X 0 ^ 2 + X 1 ^ 2) : MvPolynomial (Fin 2) K) = X 0 ^ 3 + X 0 * X 1 ^ 2 := by
      ring
    rw [h, AddMonoidAlgebra.coeff_add, add_apply, coeff_X_zero_pow]
    simpa only [pow_one] using
      congrArg (fun x ↦ _ + x) (coeff_X_zero_pow_mul_X_one_pow_eq (R := K) 1 2 s)
  refine ⟨by decide, ?_, ?_, ?_,
    not_isAbsolutelyIrreducible_X_zero_mul_X_zero_sq_add_X_one_sq⟩
  · rw [hcoeff]; simp
  · rw [hcoeff]; simp
  · intro s hs
    rw [mem_support_iff, hcoeff] at hs
    clear hcoeff
    split_ifs at hs <;> first | omega | simp at hs

/-- Negative sharpness witness: `(X₀³ + 1) * (X₁² + 1)` is NOT absolutely irreducible over any field
`K`, showing that the upper weight-bound hypothesis cannot be dropped. -/
theorem not_isAbsolutelyIrreducible_X_zero_cube_add_one_mul_X_one_sq_add_one {K : Type*} [Field K] :
    ¬ ((X 0 ^ 3 + 1) * (X 1 ^ 2 + 1) : MvPolynomial (Fin 2) K).IsAbsolutelyIrreducible := by
  intro hirr
  have hnu₁ : ¬ IsUnit (X 0 ^ 3 + 1 : MvPolynomial (Fin 2) K) :=
    not_isUnit_of_coeff_ne_zero (s := Finsupp.single 0 3) (by simp) (by
      rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_X_zero_pow, coeff_one]
      simp)
  have hnu₂ : ¬ IsUnit (X 1 ^ 2 + 1 : MvPolynomial (Fin 2) K) :=
    not_isUnit_of_coeff_ne_zero (s := Finsupp.single 1 2) (by simp) (by
      rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_X_one_pow, coeff_one]
      simp)
  exact (hirr.irreducible.isUnit_or_isUnit rfl).elim hnu₁ hnu₂

/-- Full weight-bound sharpness witness: `f = (X₀³ + 1) * (X₁² + 1)` satisfies `Nat.Coprime 3 2` and
has nonzero corner coefficients at `(3, 0)` and `(0, 2)`, violates the upper weight bound at
`(3, 2)` (`2 * 3 + 3 * 2 = 12 > 6`), and is not absolutely irreducible over any field `K`. -/
theorem schmidt_weight_bound_sharpness_witness {K : Type*} [Field K] :
    let f : MvPolynomial (Fin 2) K := (X 0 ^ 3 + 1) * (X 1 ^ 2 + 1)
    Nat.Coprime 3 2 ∧
      f.coeff (Finsupp.single 0 3) ≠ 0 ∧
      f.coeff (Finsupp.single 1 2) ≠ 0 ∧
      (∃ s ∈ f.support, 3 * 2 < 2 * s 0 + 3 * s 1) ∧
      ¬ f.IsAbsolutelyIrreducible := by
  have hcoeff (s : Fin 2 →₀ ℕ) :
      ((X 0 ^ 3 + 1) * (X 1 ^ 2 + 1) : MvPolynomial (Fin 2) K).coeff s =
        (if 3 = s 0 ∧ 2 = s 1 then 1 else 0) + (if 3 = s 0 ∧ 0 = s 1 then 1 else 0) +
          (if 0 = s 0 ∧ 2 = s 1 then 1 else 0) + (if s = 0 then 1 else 0) := by
    have h : ((X 0 ^ 3 + 1) * (X 1 ^ 2 + 1) : MvPolynomial (Fin 2) K) =
        X 0 ^ 3 * X 1 ^ 2 + X 0 ^ 3 + X 1 ^ 2 + 1 := by ring
    rw [h, AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_add,
      add_apply, AddMonoidAlgebra.coeff_add, add_apply,
      coeff_X_zero_pow_mul_X_one_pow_eq, coeff_X_zero_pow, coeff_X_one_pow, coeff_one]
  refine ⟨by decide, ?_, ?_, ⟨Finsupp.single 0 3 + Finsupp.single 1 2, ?_, by simp⟩,
    not_isAbsolutelyIrreducible_X_zero_cube_add_one_mul_X_one_sq_add_one⟩
  · rw [hcoeff]; simp
  · rw [hcoeff]; simp
  · rw [mem_support_iff, hcoeff]
    have hne0 : Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 2 ≠ 0 := by
      intro h; have := congrArg (· 0) h; simp at this
    simp [hne0]

end Witnesses

end MvPolynomial

namespace Polynomial.Bivariate

open scoped Polynomial.Bivariate

/-- **Schmidt's criterion in `K[X][Y]`**: if `p : K[X][Y]` over a field `K` has `Y`-degree
`d ≥ 1`, constant `Y`-term `X`-degree `m ≥ 1` coprime to `d`, and every nonzero coefficient
`p.coeff i` (`i ≤ d`) satisfies `d * (p.coeff i).natDegree ≤ (d - i) * m`, then `p` is irreducible
in `K[X][Y]`. -/
theorem irreducible_of_schmidt_criterion {K : Type*} [Field K] {p : K[X][Y]} {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hcop : Nat.Coprime m d)
    (hdegY : p.natDegree = d) (hdegX : (p.coeff 0).natDegree = m)
    (hbound : ∀ i ≤ d, p.coeff i ≠ 0 → d * (p.coeff i).natDegree ≤ (d - i) * m) :
    Irreducible p :=
  (MulEquiv.irreducible_iff (equivMvPolynomial K).toMulEquiv).mp
    (MvPolynomial.isAbsolutelyIrreducible_equivMvPolynomial_of_schmidt
      hm hd hcop hdegY hdegX hbound).irreducible

end Polynomial.Bivariate
