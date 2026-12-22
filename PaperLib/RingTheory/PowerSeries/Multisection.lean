module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Multi-Section of Formal Power Series and Vandermonde Root-of-Unity Inversion

This module develops the $m$-section (arithmetic-progression extraction) operators on univariate
formal power series `R⟦X⟧`, their fundamental direct-sum decomposition, root-of-unity rescaling
and discrete Fourier projection identities, recurrence denominator transfer for rational series, and
the explicit elementary-symmetric Vandermonde cofactor inverse.

## Main declarations

* `PowerSeries.multisection`, `PowerSeries.multisection_def`, `PowerSeries.coeff_multisection`,
  `PowerSeries.multisection_one_zero`, `PowerSeries.multisection_zero`,
  `PowerSeries.multisection_one`, `PowerSeries.multisection_add`, `PowerSeries.multisection_sum`,
  `PowerSeries.multisection_smul`, `PowerSeries.multisection_C_mul`, `PowerSeries.multisection_C`,
  `PowerSeries.multisection_X_of_lt`, `PowerSeries.multisection_X_pow_mul`,
  `PowerSeries.multisection_X_pow_mul_of_le`, `PowerSeries.multisection_map`: the $m$-section
  operator `f.multisection m l = ∑ n, coeff (m * n + l) f * X ^ n` over commutative semirings.
* `PowerSeries.multisection_expand_mul_left`, `PowerSeries.multisection_expand_mul`,
  `PowerSeries.multisection_X_pow_mul_expand`, `PowerSeries.sum_X_pow_mul_expand_multisection`,
  `PowerSeries.eq_multisection_of_sum_eq`, `PowerSeries.existsUnique_sum_X_pow_mul_expand`:
  expansion-semilinearity, orthogonality, fundamental $m$-section decomposition
  `∑ l ∈ range m, X ^ l * expand m hm (f.multisection m l) = f`, and uniqueness.
* `PowerSeries.rescale_expand_eq_self`, `PowerSeries.sum_X_pow_mul_expand_multisection_rescale`,
  `PowerSeries.sum_pow_mul_rescale_eq_of_sum_pow_eq_zero`, `PowerSeries.sum_pow_mul_rescale_eq`,
  `PowerSeries.sum_rescale_eq`, `PowerSeries.eq_expand_multisection_zero_of_rescale_eq`: rescaling
  invariance, the Vandermonde linear system, and discrete Fourier $m$-section projections.
* `PowerSeries.mul_multisection_eq_of_mul_eq`,
  `PowerSeries.prod_rescale_eq_expand_of_isPrimitiveRoot`: rationality and recurrence denominator
  transfer under $m$-section.
* `Matrix.vandermondeScaled`, `Matrix.vandermondeCofactorNum`,
  `Matrix.vandermondeCofactorDenom`, `Matrix.sum_vandermondeScaled_mul_vandermondeCofactorNum`,
  `Matrix.vandermondeCofactorDenom_eq_of_prod_X_sub_C`,
  `Matrix.vandermondeCofactorNum_eq_of_prod_X_sub_C`,
  `Matrix.vandermondeCofactorDenom_eq_of_isPrimitiveRoot`,
  `Matrix.vandermondeCofactorNum_eq_of_isPrimitiveRoot`, `Matrix.vandermondeCofactorInv`,
  `Matrix.vandermondeCofactorDenom_ne_zero`, `Matrix.vandermondeCofactorNum_div_denom_eq`,
  `Matrix.vandermondeScaled_mul_cofactorInv_eq_one`,
  `Matrix.cofactorInv_mul_vandermondeScaled_eq_one`,
  `PowerSeries.vandermondeCofactorInv_sum_rescale`: explicit elementary-symmetric Vandermonde
  cofactor inverse and its closed form at primitive roots of unity.
* `PowerSeries.fibSeries`, `PowerSeries.quadSeries`, and concrete non-vacuity and sharpness
  witnesses over `ZMod 7`, `CyclotomicField 3 ℚ`, `ℤ`, `ℚ`, and `ZMod 8`.

## References

* Gary Detlefs, Wolfdieter Lang, *Improved Formula for the Multi-Section of the Linear
  Three-Term Recurrence Sequence*, arXiv:2304.12937 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PowerSeries

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The `(m, l)`-multisection of a formal power series `f : R⟦X⟧`, extracting the coefficients
in the arithmetic progression `m * n + l` (`n ∈ ℕ`):
`f.multisection m l = ∑ n ≥ 0, ([X^(m * n + l)] f) * X ^ n`. -/
noncomputable def multisection (m l : ℕ) (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (m * n + l) f

/-- Unfolding formula for `PowerSeries.multisection`. -/
theorem multisection_def (m l : ℕ) (f : R⟦X⟧) :
    f.multisection m l = PowerSeries.mk fun n ↦ PowerSeries.coeff (m * n + l) f :=
  rfl

/-- Coefficient formula for `PowerSeries.multisection`: the `n`-th coefficient of
`f.multisection m l` is the `(m * n + l)`-th coefficient of `f`. -/
@[simp, grind =]
theorem coeff_multisection (m l n : ℕ) (f : R⟦X⟧) :
    coeff n (f.multisection m l) = coeff (m * n + l) f :=
  coeff_mk n _

/-- Extensionality for `PowerSeries.multisection`: two series have the same `(m, l)`-multisection
whenever their coefficients agree along `m * n + l`. -/
theorem multisection_ext {m l : ℕ} {f g : R⟦X⟧}
    (h : ∀ n, coeff (m * n + l) f = coeff (m * n + l) g) :
    f.multisection m l = g.multisection m l := by
  ext n
  simp [h n]

/-- The `(1, 0)`-multisection is the identity on `R⟦X⟧`. -/
@[simp]
theorem multisection_one_zero (f : R⟦X⟧) : f.multisection 1 0 = f := by
  ext n
  simp

/-- The `(m, l)`-multisection of `0` is `0`. -/
@[simp]
theorem multisection_zero (m l : ℕ) : (0 : R⟦X⟧).multisection m l = 0 := by
  ext n
  simp

/-- For `m ≠ 0`, the `(m, l)`-multisection of `1` is `1` when `l = 0` and `0` otherwise. -/
theorem multisection_one {m : ℕ} (hm : m ≠ 0) (l : ℕ) :
    (1 : R⟦X⟧).multisection m l = if l = 0 then 1 else 0 := by
  ext n
  split_ifs with hl
  · subst hl
    simp [coeff_one, hm]
  · simp [coeff_one, hl]

/-- For `m ≠ 0`, the `(m, 0)`-multisection of `1` is `1`. -/
theorem multisection_one_zero_of_ne_zero {m : ℕ} (hm : m ≠ 0) :
    (1 : R⟦X⟧).multisection m 0 = 1 := by
  simp [multisection_one hm 0]

/-- Additivity of `PowerSeries.multisection`. -/
theorem multisection_add (m l : ℕ) (f g : R⟦X⟧) :
    (f + g).multisection m l = f.multisection m l + g.multisection m l := by
  ext n
  simp

/-- Finite-sum compatibility of `PowerSeries.multisection`. -/
theorem multisection_sum {ι : Type*} (s : Finset ι) (m l : ℕ) (f : ι → R⟦X⟧) :
    (∑ i ∈ s, f i).multisection m l = ∑ i ∈ s, (f i).multisection m l := by
  ext n
  simp

/-- Scalar-multiplication compatibility of `PowerSeries.multisection`. -/
theorem multisection_smul (m l : ℕ) (a : R) (f : R⟦X⟧) :
    (a • f).multisection m l = a • f.multisection m l := by
  ext n
  simp

/-- Constant-series multiplication compatibility of `PowerSeries.multisection`. -/
theorem multisection_C_mul (m l : ℕ) (a : R) (f : R⟦X⟧) :
    (C a * f).multisection m l = C a * f.multisection m l := by
  ext n
  simp

/-- For `m ≠ 0`, the `(m, l)`-multisection of `C a` is `C a` when `l = 0` and `0` otherwise. -/
theorem multisection_C {m : ℕ} (hm : m ≠ 0) (l : ℕ) (a : R) :
    (C a : R⟦X⟧).multisection m l = if l = 0 then C a else 0 := by
  ext n
  split_ifs with hl
  · subst hl
    simp [coeff_C, hm]
  · simp [coeff_C, hl]

/-- For `l ≠ 0`, the `(m, l)`-multisection of `C a` vanishes for every `m`. -/
theorem multisection_C_of_ne_zero (m : ℕ) {l : ℕ} (hl : l ≠ 0) (a : R) :
    (C a : R⟦X⟧).multisection m l = 0 := by
  ext n
  simp [coeff_C, hl]

/-- For `1 < m`, the `(m, l)`-multisection of `X` is `1` when `l = 1` and `0` otherwise. -/
theorem multisection_X_of_lt {m l : ℕ} (hm : 1 < m) :
    (X : R⟦X⟧).multisection m l = if l = 1 then 1 else 0 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_X]
  · have hgt : 1 < m * n + l := by
      have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have h2 : 2 ≤ m * n := by nlinarith
      omega
    split_ifs with h
    · simp [coeff_X, coeff_one, hn, hgt.ne']
    · simp [coeff_X, hgt.ne']

/-- For `1 < m`, the `(m, 1)`-multisection of `X` is `1`. -/
theorem multisection_X_one {m : ℕ} (hm : 1 < m) : (X : R⟦X⟧).multisection m 1 = 1 := by
  simp [multisection_X_of_lt hm]

/-- For `1 < m`, the `(m, 0)`-multisection of `X` is `0`. -/
theorem multisection_X_zero {m : ℕ} (hm : 1 < m) : (X : R⟦X⟧).multisection m 0 = 0 := by
  simp [multisection_X_of_lt hm]

/-- For `1 < l`, the `(m, l)`-multisection of `X` vanishes for every `m`. -/
theorem multisection_X_of_one_lt (m : ℕ) {l : ℕ} (hl : 1 < l) :
    (X : R⟦X⟧).multisection m l = 0 := by
  ext n
  have hgt : m * n + l ≠ 1 := by omega
  simp [coeff_X, hgt]

/-- For `k < m` and `l < m`, the `(m, l)`-multisection of `X ^ k` is `1` when `k = l` and `0`
otherwise. -/
theorem multisection_X_pow_of_lt {m k l : ℕ} (hk : k < m) (hl : l < m) :
    (X ^ k : R⟦X⟧).multisection m l = if k = l then 1 else 0 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · split_ifs with h
    · subst h
      simp
    · simp [coeff_X_pow, Ne.symm h]
  · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have h2 : m ≤ m * n := Nat.le_mul_of_pos_right m h1
    have hgt : m * n + l ≠ k := by omega
    split_ifs with h
    · simp [coeff_X_pow, coeff_one, hn, hgt]
    · simp [coeff_X_pow, hgt]

/-- Shifting by `X ^ (m * k)` when `l < m` multiplies the `(m, l)`-multisection by `X ^ k`. -/
theorem multisection_X_pow_mul {m k l : ℕ} (hl : l < m) (f : R⟦X⟧) :
    (X ^ (m * k) * f).multisection m l = X ^ k * f.multisection m l := by
  ext n
  rw [coeff_multisection, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hn : k ≤ n
  · have hmk : m * k ≤ m * n + l := by nlinarith
    rw [ite_eq_left hmk, ite_eq_left hn, coeff_multisection]
    congr 1
    rw [Nat.mul_sub_left_distrib, Nat.sub_add_comm (Nat.mul_le_mul_left m hn)]
  · have hlt : m * n + l < m * k := by nlinarith
    rw [ite_eq_right (not_le_of_gt hlt), ite_eq_right hn]

/-- Shifting by `X ^ m` when `l < m` multiplies the `(m, l)`-multisection by `X`. -/
theorem multisection_X_mul {m l : ℕ} (hl : l < m) (f : R⟦X⟧) :
    (X ^ m * f).multisection m l = X * f.multisection m l := by
  simpa using multisection_X_pow_mul (k := 1) hl f

/-- Shifting by `X ^ r` with `r ≤ l` shifts the remainder index from `l` to `l - r`. -/
theorem multisection_X_pow_mul_of_le (m : ℕ) {l r : ℕ} (hr : r ≤ l) (f : R⟦X⟧) :
    (X ^ r * f).multisection m l = f.multisection m (l - r) := by
  ext n
  have hr' : r ≤ m * n + l := le_trans hr (Nat.le_add_left l (m * n))
  rw [coeff_multisection, coeff_X_pow_mul', ite_eq_left hr', coeff_multisection,
    Nat.add_sub_assoc hr (m * n)]

/-- Shifting by `X ^ l` reduces the `(m, l)`-multisection to the `(m, 0)`-multisection. -/
theorem multisection_X_pow_mul_self (m l : ℕ) (f : R⟦X⟧) :
    (X ^ l * f).multisection m l = f.multisection m 0 := by
  simpa using multisection_X_pow_mul_of_le m (le_refl l) f

/-- Ring homomorphisms commute with `PowerSeries.multisection`. -/
theorem multisection_map {S : Type*} [CommSemiring S] (φ : R →+* S) (m l : ℕ) (f : R⟦X⟧) :
    (f.map φ).multisection m l = (f.multisection m l).map φ := by
  ext n
  simp

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Negation compatibility of `PowerSeries.multisection`. -/
theorem multisection_neg (m l : ℕ) (f : R⟦X⟧) :
    (-f).multisection m l = -f.multisection m l := by
  ext n
  simp

/-- Subtraction compatibility of `PowerSeries.multisection`. -/
theorem multisection_sub (m l : ℕ) (f g : R⟦X⟧) :
    (f - g).multisection m l = f.multisection m l - g.multisection m l := by
  ext n
  simp

/-- `expand m hm`-semilinearity of `PowerSeries.multisection`: for `l < m`, multiplying `f` on the
left by `expand m hm g` multiplies `f.multisection m l` on the left by `g`. -/
theorem multisection_expand_mul_left {m : ℕ} (hm : m ≠ 0) {l : ℕ} (hl : l < m) (g f : R⟦X⟧) :
    (expand m hm g * f).multisection m l = g * f.multisection m l := by
  ext n
  rw [coeff_multisection, coeff_mul, coeff_mul]
  let φ : ℕ × ℕ → ℕ × ℕ := fun q ↦ (m * q.1, m * q.2 + l)
  refine (Finset.sum_of_injOn φ ?_ ?_ ?_ ?_).symm
  · intro q₁ _ q₂ _ hq
    have h1 : m * q₁.1 = m * q₂.1 := congrArg Prod.fst hq
    have h2 : m * q₁.2 + l = m * q₂.2 + l := congrArg Prod.snd hq
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    exact Prod.ext (Nat.mul_left_cancel hm_pos h1)
      (Nat.mul_left_cancel hm_pos (Nat.add_right_cancel h2))
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_antidiagonal] at hq ⊢
    dsimp [φ]
    nlinarith
  · intro p hp hp_not
    rw [Finset.mem_antidiagonal] at hp
    by_cases hdvd : m ∣ p.1
    · obtain ⟨a, ha⟩ := hdvd
      have han : a ≤ n := by nlinarith
      exfalso
      apply hp_not
      refine ⟨(a, n - a), Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le han), ?_⟩
      ext
      · exact ha.symm
      · dsimp [φ]
        zify [han]
        linarith
    · rw [coeff_expand_of_not_dvd m hm g hdvd, zero_mul]
  · intro q _
    dsimp [φ]
    rw [coeff_expand_mul, coeff_multisection]

/-- Orthogonality of `expand` and `multisection`: for `l < m` and `k < m`, the
`(m, k)`-multisection of `expand m hm f * X ^ l` is `f` if `k = l` and `0` otherwise. -/
theorem multisection_expand_mul {m : ℕ} (hm : m ≠ 0) {l k : ℕ} (hl : l < m) (hk : k < m)
    (f : R⟦X⟧) :
    (expand m hm f * X ^ l).multisection m k = if k = l then f else 0 := by
  rw [multisection_expand_mul_left hm hk f (X ^ l), multisection_X_pow_of_lt hl hk]
  by_cases hkl : k = l
  · simp [hkl]
  · simp [hkl, Ne.symm hkl]

/-- Left-shifted orthogonality: `(X ^ l * expand m hm f).multisection m l = f` for `l < m`. -/
theorem multisection_X_pow_mul_expand {m : ℕ} (hm : m ≠ 0) {l : ℕ} (hl : l < m) (f : R⟦X⟧) :
    (X ^ l * expand m hm f).multisection m l = f := by
  rw [mul_comm, multisection_expand_mul hm hl hl f, ite_eq_left rfl]

/-- Right-shifted orthogonality: `(expand m hm f * X ^ l).multisection m l = f` for `l < m`. -/
theorem multisection_expand_mul_self {m : ℕ} (hm : m ≠ 0) {l : ℕ} (hl : l < m) (f : R⟦X⟧) :
    (expand m hm f * X ^ l).multisection m l = f := by
  rw [multisection_expand_mul hm hl hl f, ite_eq_left rfl]

/-- **Fundamental $m$-section decomposition**: for any `m ≠ 0`, every formal power series
`f : R⟦X⟧` decomposes as `∑ l ∈ Finset.range m, X ^ l * expand m hm (f.multisection m l)`. -/
theorem sum_X_pow_mul_expand_multisection {m : ℕ} (hm : m ≠ 0) (f : R⟦X⟧) :
    ∑ l ∈ Finset.range m, X ^ l * expand m hm (f.multisection m l) = f := by
  ext n
  rw [map_sum]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  set q := n / m
  set r := n % m
  have hr : r < m := Nat.mod_lt n hm_pos
  have hqr : m * q + r = n := Nat.div_add_mod n m
  rw [Finset.sum_eq_single r]
  · rw [← hqr, coeff_X_pow_mul, coeff_expand_mul, coeff_multisection]
  · intro l hl hlr
    rw [Finset.mem_range] at hl
    rw [coeff_X_pow_mul']
    split_ifs with hln
    · have hndvd : ¬ m ∣ (n - l) := by
        intro ⟨t, ht⟩
        have h1 : m * t + l = m * q + r := by omega
        have h2 : (m * t + l) % m = (m * q + r) % m := congrArg (· % m) h1
        have h2' : l = r := by simpa [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] using h2
        exact hlr h2'
      exact coeff_expand_of_not_dvd m hm _ hndvd
    · rfl
  · intro hmem
    exact (hmem (Finset.mem_range.mpr hr)).elim

/-- `Fin m`-indexed version of `PowerSeries.sum_X_pow_mul_expand_multisection`. -/
theorem sum_fin_X_pow_mul_expand_multisection {m : ℕ} (hm : m ≠ 0) (f : R⟦X⟧) :
    ∑ l : Fin m, X ^ (l : ℕ) * expand m hm (f.multisection m l) = f := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ X ^ l * expand m hm (f.multisection m l))]
  exact sum_X_pow_mul_expand_multisection hm f

/-- **Uniqueness of the $m$-section decomposition**: if
`∑ l ∈ Finset.range m, X ^ l * expand m hm (g l) = f`, then `g l = f.multisection m l` for all
`l < m`. -/
theorem eq_multisection_of_sum_eq {m : ℕ} (hm : m ≠ 0) {g : ℕ → R⟦X⟧} {f : R⟦X⟧}
    (h : ∑ l ∈ Finset.range m, X ^ l * expand m hm (g l) = f) {l : ℕ} (hl : l < m) :
    g l = f.multisection m l := by
  have hsec := congrArg (multisection m l) h
  rw [multisection_sum] at hsec
  have hsingle :
      ∑ k ∈ Finset.range m, (X ^ k * expand m hm (g k)).multisection m l = g l := by
    rw [Finset.sum_eq_single l]
    · exact multisection_X_pow_mul_expand hm hl (g l)
    · intro k hk hkl
      rw [Finset.mem_range] at hk
      rw [mul_comm, multisection_expand_mul hm hk hl (g k), ite_eq_right hkl.symm]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr hl)).elim
  exact hsingle.symm.trans hsec

/-- Existence and uniqueness of `Fin m`-indexed $m$-section components. -/
theorem existsUnique_sum_X_pow_mul_expand {m : ℕ} (hm : m ≠ 0) (f : R⟦X⟧) :
    ∃! g : Fin m → R⟦X⟧, ∑ l : Fin m, X ^ (l : ℕ) * expand m hm (g l) = f := by
  refine ⟨fun l ↦ f.multisection m l, sum_fin_X_pow_mul_expand_multisection hm f, fun g hg ↦ ?_⟩
  ext1 l
  have hg' : ∑ k ∈ Finset.range m,
      X ^ k * expand m hm (if hk : k < m then g ⟨k, hk⟩ else 0) = f := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa using hg
  have hval := eq_multisection_of_sum_eq hm hg' l.isLt
  simpa [l.isLt] using hval

/-- **Rescaling invariance on expanded series**: whenever `a ^ m = 1`, `expand m hm f` is fixed
by `rescale a`. -/
theorem rescale_expand_eq_self {m : ℕ} (hm : m ≠ 0) {a : R} (ha : a ^ m = 1) (f : R⟦X⟧) :
    (expand m hm f).rescale a = expand m hm f := by
  ext n
  rw [coeff_rescale]
  by_cases hdvd : m ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    rw [pow_mul, ha, one_pow, one_mul]
  · rw [coeff_expand_of_not_dvd m hm f hdvd, mul_zero]

/-- **Vandermonde / root-of-unity linear system**: whenever `ζ ^ m = 1`, evaluating `f` at
`ζ ^ k * X` expresses `f.rescale (ζ ^ k)` as a linear combination of
`expand m hm (f.multisection m l)`. -/
theorem sum_X_pow_mul_expand_multisection_rescale {m : ℕ} (hm : m ≠ 0) {ζ : R} (hζ : ζ ^ m = 1)
    (f : R⟦X⟧) (k : ℕ) :
    ∑ l ∈ Finset.range m, (C (ζ ^ k) * X) ^ l * expand m hm (f.multisection m l) =
      f.rescale (ζ ^ k) := by
  have h := congrArg (rescale (ζ ^ k)) (sum_X_pow_mul_expand_multisection hm f)
  simp_rw [map_sum, map_mul, map_pow, rescale_X] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hzk : (ζ ^ k) ^ m = 1 := by rw [← pow_mul, mul_comm k m, pow_mul, hζ, one_pow]
  rw [rescale_expand_eq_self hm hzk]

/-- `Fin m`-indexed Vandermonde linear system for `f.rescale (ζ ^ (k : ℕ))`. -/
theorem sum_fin_X_pow_mul_expand_multisection_rescale {m : ℕ} (hm : m ≠ 0) {ζ : R}
    (hζ : ζ ^ m = 1) (f : R⟦X⟧) (k : Fin m) :
    ∑ l : Fin m, C ((ζ ^ (k : ℕ)) ^ (l : ℕ)) * X ^ (l : ℕ) *
        expand m hm (f.multisection m l) =
      f.rescale (ζ ^ (k : ℕ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦
    C ((ζ ^ (k : ℕ)) ^ l) * X ^ l * expand m hm (f.multisection m l))]
  have h := sum_X_pow_mul_expand_multisection_rescale hm hζ f k
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_pow, ← map_pow]

/-- **General discrete Fourier $m$-section projection** over any commutative ring `R` equipped
with an $m$-th root of unity `ζ` satisfying character orthogonality `∑ j < m, ζ ^ (j * d) = 0`
for `0 < d < m`. -/
theorem sum_pow_mul_rescale_eq_of_sum_pow_eq_zero {m : ℕ} (hm : m ≠ 0) {ζ : R} (hζ : ζ ^ m = 1)
    (horth : ∀ d : ℕ, 0 < d → d < m → ∑ j ∈ Finset.range m, ζ ^ (j * d) = 0)
    {l : ℕ} (hl : l < m) (f : R⟦X⟧) :
    ∑ j ∈ Finset.range m, C (ζ ^ (j * (m - l))) * f.rescale (ζ ^ j) =
      C (m : R) * X ^ l * expand m hm (f.multisection m l) := by
  ext n
  rw [map_sum]
  simp_rw [coeff_C_mul, coeff_rescale, ← mul_assoc, ← Finset.sum_mul, ← pow_mul, ← pow_add]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  set q := n / m
  set r := n % m
  have hr : r < m := Nat.mod_lt n hm_pos
  have hqr : m * q + r = n := Nat.div_add_mod n m
  have hpow_red : ∀ j : ℕ, ζ ^ (j * (m - l) + j * n) = ζ ^ (j * (m - l + r)) := by
    intro j
    have hexp : j * (m - l) + j * n = m * (j * q) + j * (m - l + r) := by
      zify [hl.le]
      rw [← hqr]
      push_cast
      ring
    rw [hexp, pow_add, pow_mul, hζ, one_pow, one_mul]
  simp_rw [hpow_red]
  by_cases hrl : r = l
  · subst hrl
    have hml : m - r + r = m := Nat.sub_add_cancel hl.le
    have h1 : ∀ j : ℕ, ζ ^ (j * (m - r + r)) = 1 := fun j ↦ by
      rw [hml, mul_comm, pow_mul, hζ, one_pow]
    have hsum : ∑ j ∈ Finset.range m, ζ ^ (j * (m - r + r)) = (m : R) := by
      simp [h1]
    rw [hsum, mul_assoc, ← hqr, coeff_C_mul, coeff_X_pow_mul, coeff_expand_mul, coeff_multisection]
  · have hsum_zero : ∑ j ∈ Finset.range m, ζ ^ (j * (m - l + r)) = 0 := by
      rcases lt_or_gt_of_ne hrl with hlt | hgt
      · have hd_pos : 0 < m - l + r := by omega
        have hd_lt : m - l + r < m := by omega
        exact horth (m - l + r) hd_pos hd_lt
      · have hd_pos : 0 < r - l := by omega
        have hd_lt : r - l < m := by omega
        have hstep : ∀ j : ℕ, ζ ^ (j * (m - l + r)) = ζ ^ (j * (r - l)) := by
          intro j
          have hexp : j * (m - l + r) = m * j + j * (r - l) := by
            zify [hl.le, hgt.le]
            ring
          rw [hexp, pow_add, pow_mul, hζ, one_pow, one_mul]
        simp_rw [hstep]
        exact horth (r - l) hd_pos hd_lt
    rw [hsum_zero, zero_mul, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hln
    · have hndvd : ¬ m ∣ (n - l) := by
        intro ⟨t, ht⟩
        have h1 : m * t + l = m * q + r := by omega
        have h2 : (m * t + l) % m = (m * q + r) % m := congrArg (· % m) h1
        have h2' : l = r := by simpa [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] using h2
        exact hrl h2'.symm
      rw [coeff_expand_of_not_dvd m hm _ hndvd, mul_zero]
    · rw [mul_zero]

/-- **Fourier multisection projection**: over an integral domain `R`, if `ζ` is a primitive
`m`-th root of unity (`m ≠ 0`) and `l < m`, then
`∑ j ∈ Finset.range m, C (ζ ^ (j * (m - l))) * f.rescale (ζ ^ j) =
  C (m : R) * X ^ l * expand m hm (f.multisection m l)`. -/
theorem sum_pow_mul_rescale_eq [IsDomain R] {m : ℕ} (hm : m ≠ 0) {ζ : R}
    (hζ : IsPrimitiveRoot ζ m) {l : ℕ} (hl : l < m) (f : R⟦X⟧) :
    ∑ j ∈ Finset.range m, C (ζ ^ (j * (m - l))) * f.rescale (ζ ^ j) =
      C (m : R) * X ^ l * expand m hm (f.multisection m l) := by
  refine sum_pow_mul_rescale_eq_of_sum_pow_eq_zero hm hζ.pow_eq_one (fun d hd0 hdm ↦ ?_) hl f
  have h1 : ζ ^ d - 1 ≠ 0 := sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hd0.ne' hdm)
  refine (mul_eq_zero.mp ?_).resolve_left h1
  have hcomm : ∀ j : ℕ, ζ ^ (j * d) = (ζ ^ d) ^ j := fun j ↦ by rw [mul_comm, pow_mul]
  simp_rw [hcomm]
  rw [mul_geom_sum, ← pow_mul, mul_comm d m, pow_mul, hζ.pow_eq_one, one_pow, sub_self]

/-- Special case `l = 0` of `PowerSeries.sum_pow_mul_rescale_eq`:
`∑ j ∈ Finset.range m, f.rescale (ζ ^ j) = C (m : R) * expand m hm (f.multisection m 0)`. -/
theorem sum_rescale_eq [IsDomain R] {m : ℕ} (hm : m ≠ 0) {ζ : R}
    (hζ : IsPrimitiveRoot ζ m) (f : R⟦X⟧) :
    ∑ j ∈ Finset.range m, f.rescale (ζ ^ j) =
      C (m : R) * expand m hm (f.multisection m 0) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have h := sum_pow_mul_rescale_eq hm hζ hm_pos f
  rw [Nat.sub_zero, pow_zero, mul_one] at h
  simp_rw [mul_comm _ m, pow_mul, hζ.pow_eq_one, one_pow, map_one, one_mul] at h
  exact h

/-- In an integral domain `R`, if `ζ` is a primitive `m`-th root of unity (`m ≠ 0`) and `f` is
invariant under `rescale ζ`, then `f = expand m hm (f.multisection m 0)`. -/
theorem eq_expand_multisection_zero_of_rescale_eq [IsDomain R] {m : ℕ} (hm : m ≠ 0) {ζ : R}
    (hζ : IsPrimitiveRoot ζ m) {f : R⟦X⟧} (hf : f.rescale ζ = f) :
    f = expand m hm (f.multisection m 0) := by
  ext n
  by_cases hdvd : m ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    rw [coeff_expand_mul, coeff_multisection, add_zero]
  · rw [coeff_expand_of_not_dvd m hm _ hdvd]
    have hcoeff : ζ ^ n * coeff n f = coeff n f := by
      simpa [coeff_rescale] using congrArg (coeff n) hf
    have hmul : (ζ ^ n - 1) * coeff n f = 0 := by linear_combination hcoeff
    have hne : ζ ^ n - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hdvd ((hζ.pow_eq_one_iff_dvd n).mp h))
    exact (mul_eq_zero.mp hmul).resolve_left hne

/-- **Rationality / recurrence denominator transfer under $m$-section**: if
`(Q : R⟦X⟧) * f = (P : R⟦X⟧)` and `(M : R⟦X⟧) * (Q : R⟦X⟧) = expand m hm (R_m : R⟦X⟧)`
with `m ≠ 0`, then for every `l < m`,
`(R_m : R⟦X⟧) * f.multisection m l = ((M * P : Polynomial R) : R⟦X⟧).multisection m l`. -/
theorem mul_multisection_eq_of_mul_eq {m : ℕ} (hm : m ≠ 0) {Q P M R_m : Polynomial R}
    {f : R⟦X⟧} (hf : (Q : R⟦X⟧) * f = (P : R⟦X⟧))
    (hMQ : (M : R⟦X⟧) * (Q : R⟦X⟧) = expand m hm (R_m : R⟦X⟧))
    {l : ℕ} (hl : l < m) :
    (R_m : R⟦X⟧) * f.multisection m l =
      ((M * P : Polynomial R) : R⟦X⟧).multisection m l := by
  have h1 : expand m hm (R_m : R⟦X⟧) * f = ((M * P : Polynomial R) : R⟦X⟧) := by
    calc
      expand m hm (R_m : R⟦X⟧) * f
        = ((M : R⟦X⟧) * (Q : R⟦X⟧)) * f := by rw [hMQ]
      _ = (M : R⟦X⟧) * ((Q : R⟦X⟧) * f) := by rw [mul_assoc]
      _ = (M : R⟦X⟧) * (P : R⟦X⟧) := by rw [hf]
      _ = ((M * P : Polynomial R) : R⟦X⟧) := by norm_cast
  have h2 := congrArg (multisection m l) h1
  rwa [multisection_expand_mul_left hm hl (R_m : R⟦X⟧) f] at h2

/-- Product of `rescale (ζ ^ j)` over `j < m` for a primitive `m`-th root of unity `ζ` in an
integral domain equals `expand m hm` of its `0`-th multisection. -/
theorem prod_rescale_eq_expand_of_isPrimitiveRoot [IsDomain R] {m : ℕ} (hm : m ≠ 0) {ζ : R}
    (hζ : IsPrimitiveRoot ζ m) (f : R⟦X⟧) :
    ∏ j ∈ Finset.range m, f.rescale (ζ ^ j) =
      expand m hm ((∏ j ∈ Finset.range m, f.rescale (ζ ^ j)).multisection m 0) := by
  refine eq_expand_multisection_zero_of_rescale_eq hm hζ ?_
  rcases eq_or_ne m 1 with rfl | hm1
  · have hζ1 : ζ = 1 := by simpa using hζ.pow_eq_one
    simp [hζ1]
  · have hm1' : 1 < m := by omega
    have : NeZero m := ⟨hm⟩
    rw [map_prod, Finset.prod_range, Finset.prod_range]
    simp_rw [rescale_rescale, ← pow_succ]
    refine Fintype.prod_equiv (Equiv.addRight (1 : Fin m)) _ _ fun j ↦ ?_
    dsimp
    have h1 : ((1 : Fin m) : ℕ) = 1 := Nat.mod_eq_of_lt hm1'
    by_cases hj : (j : ℕ) + 1 < m
    · have hval : ((j + 1 : Fin m) : ℕ) = (j : ℕ) + 1 := by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt hj]
      rw [hval]
    · have hj_eq : (j : ℕ) + 1 = m := by omega
      have hval : ((j + 1 : Fin m) : ℕ) = 0 := by
        rw [Fin.val_add, h1, hj_eq, Nat.mod_self]
      rw [hj_eq, hval, hζ.pow_eq_one, pow_zero]

end CommRing

end PowerSeries

namespace Matrix

section VandermondeCofactor

/-- Scaled Vandermonde matrix `V_m(ζ, x)` with `(k, l)` entry `(ζ ^ k * x) ^ l`. -/
def vandermondeScaled {R : Type*} [CommSemiring R] (ζ x : R) (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun k l : Fin m ↦ (ζ ^ (k : ℕ) * x) ^ (l : ℕ)

/-- Unfolding formula for `Matrix.vandermondeScaled`. -/
theorem vandermondeScaled_def {R : Type*} [CommSemiring R] (ζ x : R) (m : ℕ) :
    vandermondeScaled ζ x m = Matrix.of fun k l : Fin m ↦ (ζ ^ (k : ℕ) * x) ^ (l : ℕ) :=
  rfl

/-- Entry formula for `Matrix.vandermondeScaled`. -/
@[simp]
theorem vandermondeScaled_apply {R : Type*} [CommSemiring R] (ζ x : R) (m : ℕ) (k l : Fin m) :
    vandermondeScaled ζ x m k l = (ζ ^ (k : ℕ) * x) ^ (l : ℕ) :=
  rfl

/-- `Matrix.vandermondeScaled ζ x m` coincides with `Matrix.vandermonde (fun k ↦ ζ ^ k * x)`. -/
theorem vandermondeScaled_eq_vandermonde {R : Type*} [CommRing R] (ζ x : R) (m : ℕ) :
    vandermondeScaled ζ x m = Matrix.vandermonde fun k : Fin m ↦ ζ ^ (k : ℕ) * x :=
  rfl

/-- Deleted-root elementary symmetric cofactor numerator for `Matrix.vandermondeScaled`:
`(-1) ^ l * x ^ (m - 1 - l) * esymm (m - 1 - l) {ζ ^ i | i ≠ j}`. -/
def vandermondeCofactorNum {R : Type*} [CommRing R] (ζ x : R) {m : ℕ} (l j : Fin m) : R :=
  (-1 : R) ^ (l : ℕ) * x ^ (m - 1 - (l : ℕ)) *
    (((Finset.univ : Finset (Fin m)).erase j).val.map fun i : Fin m ↦ ζ ^ (i : ℕ)).esymm
      (m - 1 - (l : ℕ))

/-- Unfolding formula for `Matrix.vandermondeCofactorNum`. -/
theorem vandermondeCofactorNum_def {R : Type*} [CommRing R] (ζ x : R) {m : ℕ} (l j : Fin m) :
    vandermondeCofactorNum ζ x l j =
      (-1 : R) ^ (l : ℕ) * x ^ (m - 1 - (l : ℕ)) *
        (((Finset.univ : Finset (Fin m)).erase j).val.map
          fun i : Fin m ↦ ζ ^ (i : ℕ)).esymm (m - 1 - (l : ℕ)) :=
  rfl

/-- Deleted-root Vandermonde cofactor denominator for `Matrix.vandermondeScaled`:
`x ^ (m - 1) * ∏ i ≠ j, (ζ ^ i - ζ ^ j)`. -/
def vandermondeCofactorDenom {R : Type*} [CommRing R] (ζ x : R) {m : ℕ} (j : Fin m) : R :=
  x ^ (m - 1) * ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (ζ ^ (i : ℕ) - ζ ^ (j : ℕ))

/-- Unfolding formula for `Matrix.vandermondeCofactorDenom`. -/
theorem vandermondeCofactorDenom_def {R : Type*} [CommRing R] (ζ x : R) {m : ℕ} (j : Fin m) :
    vandermondeCofactorDenom ζ x j =
      x ^ (m - 1) *
        ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (ζ ^ (i : ℕ) - ζ ^ (j : ℕ)) :=
  rfl

/-- **Cleared-denominator Vieta identity**: for any `ζ x : R` in a commutative ring `R` and any
`k, j : Fin m`,
`∑ l : Fin m, vandermondeScaled ζ x m k l * vandermondeCofactorNum ζ x l j =
  if k = j then vandermondeCofactorDenom ζ x j else 0`. -/
theorem sum_vandermondeScaled_mul_vandermondeCofactorNum
    {R : Type*} [CommRing R] (ζ x : R) {m : ℕ} (k j : Fin m) :
    ∑ l : Fin m, vandermondeScaled ζ x m k l * vandermondeCofactorNum ζ x l j =
      if k = j then vandermondeCofactorDenom ζ x j else 0 := by
  let s : Multiset R :=
    ((Finset.univ : Finset (Fin m)).erase j).val.map fun i : Fin m ↦ ζ ^ (i : ℕ)
  have hm_pos : 0 < m := j.pos
  have hcard : Multiset.card s = m - 1 := by
    simp [s]
  have hvieta := congrArg (Polynomial.eval (-(ζ ^ (k : ℕ))))
    (Multiset.prod_X_add_C_eq_sum_esymm s)
  rw [hcard, Nat.sub_add_cancel hm_pos] at hvieta
  have hlhs :
      Polynomial.eval (-(ζ ^ (k : ℕ))) (s.map fun r ↦ Polynomial.X + Polynomial.C r).prod =
        if k = j then
          ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (ζ ^ (i : ℕ) - ζ ^ (j : ℕ))
        else 0 := by
    rw [Polynomial.eval_multiset_prod]
    have hmap :
        ((s.map fun r ↦ Polynomial.X + Polynomial.C r).map
            (Polynomial.eval (-(ζ ^ (k : ℕ))))) =
          ((Finset.univ : Finset (Fin m)).erase j).val.map
            fun i : Fin m ↦ ζ ^ (i : ℕ) - ζ ^ (k : ℕ) := by
      dsimp [s]
      rw [Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ ↦ ?_
      simp [sub_eq_add_neg, add_comm]
    rw [hmap]
    change (∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (ζ ^ (i : ℕ) - ζ ^ (k : ℕ))) = _
    split_ifs with hkj
    · subst hkj
      rfl
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) (sub_self _)
  have hrhs :
      Polynomial.eval (-(ζ ^ (k : ℕ)))
        (∑ d ∈ Finset.range m, Polynomial.C (s.esymm d) * Polynomial.X ^ (m - 1 - d)) =
        ∑ l : Fin m,
          (-1 : R) ^ (l : ℕ) * (ζ ^ (k : ℕ)) ^ (l : ℕ) * s.esymm (m - 1 - (l : ℕ)) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← Finset.sum_range_reflect (fun d ↦ s.esymm d * (-(ζ ^ (k : ℕ))) ^ (m - 1 - d)) m]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsub : m - 1 - (m - 1 - (l : ℕ)) = (l : ℕ) := by omega
    rw [hsub, neg_eq_neg_one_mul, mul_pow]
    ring
  have hpoly :
      (if k = j then
        x ^ (m - 1) * ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (ζ ^ (i : ℕ) - ζ ^ (j : ℕ))
      else 0) =
      ∑ l : Fin m,
        x ^ (m - 1) *
          ((-1 : R) ^ (l : ℕ) * (ζ ^ (k : ℕ)) ^ (l : ℕ) * s.esymm (m - 1 - (l : ℕ))) := by
    have hmul := congrArg (x ^ (m - 1) * ·) (hlhs.symm.trans (hvieta.trans hrhs))
    rw [Finset.mul_sum] at hmul
    convert hmul using 1
    split_ifs <;> simp
  refine Eq.trans ?_ hpoly.symm
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [vandermondeScaled_apply, vandermondeCofactorNum_def]
  have hxp : x ^ (m - 1) = x ^ (l : ℕ) * x ^ (m - 1 - (l : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt l.isLt)]
  rw [mul_pow, hxp]
  dsimp [s]
  ring

/-- Over an integral domain `R`, a primitive `m`-th root of unity `ζ` (`0 < m`) splits `X ^ m - 1`
as `∏ k ∈ Finset.range m, (X - C (ζ ^ k)) = X ^ m - 1`. -/
theorem prod_X_sub_C_eq_X_pow_sub_one_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) :
    ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) = Polynomial.X ^ m - 1 := by
  have hroots :
      (Polynomial.X ^ m - 1 : Polynomial R).roots = (Multiset.range m).map (ζ ^ ·) := by
    have h1 := hζ.nthRoots_eq (one_pow m)
    simpa [Polynomial.nthRoots] using h1
  have hdeg : (Polynomial.X ^ m - 1 : Polynomial R).natDegree = m := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hcard : Multiset.card (Polynomial.X ^ m - 1 : Polynomial R).roots =
      (Polynomial.X ^ m - 1 : Polynomial R).natDegree := by
    rw [hroots, Multiset.card_map, Multiset.card_range, hdeg]
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hlead : (Polynomial.X ^ m - 1 : Polynomial R).leadingCoeff = 1 :=
    Polynomial.monic_X_pow_sub_C 1 hm.ne'
  rw [hlead, map_one, one_mul, hroots, Multiset.map_map] at hsplit
  rw [Finset.prod_eq_multiset_prod, Finset.range_val]
  exact hsplit

/-- Closed form for `Matrix.vandermondeCofactorDenom` over any commutative ring `R` whenever
`∏ k ∈ Finset.range m, (X - C (ζ ^ k)) = X ^ m - 1`. -/
theorem vandermondeCofactorDenom_eq_of_prod_X_sub_C {R : Type*} [CommRing R] {ζ : R} (x : R)
    {m : ℕ}
    (hsplit : ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) = Polynomial.X ^ m - 1)
    (j : Fin m) :
    vandermondeCofactorDenom ζ x j =
      (-1 : R) ^ (m - 1) * (m : R) * (ζ ^ (j : ℕ)) ^ (m - 1) * x ^ (m - 1) := by
  have huniv :
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (ζ ^ (i : ℕ))) = Polynomial.X ^ m - 1 := by
    rw [← Finset.prod_range fun i ↦ Polynomial.X - Polynomial.C (ζ ^ i)]
    exact hsplit
  let Q : Polynomial R := ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j,
    (Polynomial.X - Polynomial.C (ζ ^ (i : ℕ)))
  have hfac : (Polynomial.X - Polynomial.C (ζ ^ (j : ℕ))) * Q = Polynomial.X ^ m - 1 := by
    rw [← huniv]
    exact Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
      (fun i ↦ Polynomial.X - Polynomial.C (ζ ^ (i : ℕ))) (Finset.mem_univ j)
  have hder := congrArg Polynomial.derivative hfac
  rw [Polynomial.derivative_mul, map_sub, Polynomial.derivative_X, Polynomial.derivative_C,
    sub_zero, one_mul, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
    sub_zero] at hder
  have hev := congrArg (Polynomial.eval (ζ ^ (j : ℕ))) hder
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_pow] at hev
  have hprod_rev :
      ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (ζ ^ (j : ℕ) - ζ ^ (i : ℕ)) =
        (m : R) * (ζ ^ (j : ℕ)) ^ (m - 1) := by
    simpa [Q, Polynomial.eval_prod] using hev
  have hprod_sign :
      ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, (ζ ^ (i : ℕ) - ζ ^ (j : ℕ)) =
        (-1 : R) ^ (m - 1) * (m : R) * (ζ ^ (j : ℕ)) ^ (m - 1) := by
    have hneg : ∀ i : Fin m, ζ ^ (i : ℕ) - ζ ^ (j : ℕ) = (-1 : R) * (ζ ^ (j : ℕ) - ζ ^ (i : ℕ)) :=
      fun i ↦ by ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [hprod_rev, mul_assoc]
  rw [vandermondeCofactorDenom_def, hprod_sign]
  ring

/-- Closed form for `Matrix.vandermondeCofactorNum` over any commutative ring `R` whenever
`∏ k ∈ Finset.range m, (X - C (ζ ^ k)) = X ^ m - 1`. -/
theorem vandermondeCofactorNum_eq_of_prod_X_sub_C {R : Type*} [CommRing R] {ζ : R} (x : R)
    {m : ℕ}
    (hsplit : ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) = Polynomial.X ^ m - 1)
    (l j : Fin m) :
    vandermondeCofactorNum ζ x l j =
      (-1 : R) ^ (m - 1) * x ^ (m - 1 - (l : ℕ)) * (ζ ^ (j : ℕ)) ^ (m - 1 - (l : ℕ)) := by
  have huniv :
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (ζ ^ (i : ℕ))) = Polynomial.X ^ m - 1 := by
    rw [← Finset.prod_range fun i ↦ Polynomial.X - Polynomial.C (ζ ^ i)]
    exact hsplit
  set a : R := ζ ^ (j : ℕ)
  have ham : a ^ m = 1 := by
    have hev := congrArg (Polynomial.eval a) huniv
    have hzero : (∏ i : Fin m, (a - ζ ^ (i : ℕ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (sub_self a)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one] at hev
    rw [hzero] at hev
    exact sub_eq_zero.mp hev.symm
  let Q : Polynomial R := ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j,
    (Polynomial.X - Polynomial.C (ζ ^ (i : ℕ)))
  let T : Polynomial R :=
    ∑ r ∈ Finset.range m, Polynomial.C (a ^ (m - 1 - r)) * Polynomial.X ^ r
  have hfacQ : (Polynomial.X - Polynomial.C a) * Q = Polynomial.X ^ m - 1 := by
    rw [← huniv]
    exact Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
      (fun i ↦ Polynomial.X - Polynomial.C (ζ ^ (i : ℕ))) (Finset.mem_univ j)
  have hfacT : (Polynomial.X - Polynomial.C a) * T = Polynomial.X ^ m - 1 := by
    let F : ℕ → Polynomial R := fun r ↦ Polynomial.C (a ^ (m - r)) * Polynomial.X ^ r
    have hterm : ∀ r ∈ Finset.range m,
        (Polynomial.X - Polynomial.C a) * (Polynomial.C (a ^ (m - 1 - r)) * Polynomial.X ^ r) =
          F (r + 1) - F r := by
      intro r hr
      rw [Finset.mem_range] at hr
      have h1 : m - (r + 1) = m - 1 - r := by omega
      have h2 : a * a ^ (m - 1 - r) = a ^ (m - r) := by
        rw [← pow_succ']
        congr 1
        omega
      dsimp [F]
      rw [h1, ← h2]
      simp only [map_mul]
      ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_range_sub F m]
    dsimp [F]
    simp [ham]
  have hQT : Q = T :=
    (Polynomial.monic_X_sub_C a).isRegular.left (hfacQ.trans hfacT.symm)
  have hcoeff := congrArg (fun p : Polynomial R ↦ p.coeff (l : ℕ)) hQT
  let s : Multiset R :=
    ((Finset.univ : Finset (Fin m)).erase j).val.map fun i : Fin m ↦ ζ ^ (i : ℕ)
  have hcard : Multiset.card s = m - 1 := by
    simp [s]
  have hl_le : (l : ℕ) ≤ Multiset.card s := by
    rw [hcard]
    exact Nat.le_sub_one_of_lt l.isLt
  have hQ_coeff :
      Q.coeff (l : ℕ) = (-1 : R) ^ (m - 1 - (l : ℕ)) * s.esymm (m - 1 - (l : ℕ)) := by
    have hv := Multiset.prod_X_sub_C_coeff s hl_le
    rw [hcard] at hv
    have hprod : (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod = Q := by
      simp only [s, Multiset.map_map, Function.comp_apply, Q, Finset.prod_eq_multiset_prod]
    rwa [hprod] at hv
  have hT_coeff : T.coeff (l : ℕ) = a ^ (m - 1 - (l : ℕ)) := by
    dsimp [T]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (l : ℕ)]
    · simp
    · intro r _ hrl
      exact ite_eq_right hrl.symm
    · intro hmem
      exact (hmem (Finset.mem_range.mpr l.isLt)).elim
  have hesymm :
      s.esymm (m - 1 - (l : ℕ)) = (-1 : R) ^ (m - 1 - (l : ℕ)) * a ^ (m - 1 - (l : ℕ)) := by
    have hmul := congrArg ((-1 : R) ^ (m - 1 - (l : ℕ)) * ·)
      (hQ_coeff.symm.trans (hcoeff.trans hT_coeff))
    have hsq : (-1 : R) ^ (m - 1 - (l : ℕ)) * (-1 : R) ^ (m - 1 - (l : ℕ)) = 1 := by
      rw [← mul_pow]
      simp
    rwa [← mul_assoc, hsq, one_mul] at hmul
  rw [vandermondeCofactorNum_def]
  change (-1 : R) ^ (l : ℕ) * x ^ (m - 1 - (l : ℕ)) * s.esymm (m - 1 - (l : ℕ)) = _
  rw [hesymm]
  have hsign : (-1 : R) ^ (l : ℕ) * (-1 : R) ^ (m - 1 - (l : ℕ)) = (-1 : R) ^ (m - 1) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt l.isLt)]
  calc
    (-1 : R) ^ (l : ℕ) * x ^ (m - 1 - (l : ℕ)) *
        ((-1 : R) ^ (m - 1 - (l : ℕ)) * a ^ (m - 1 - (l : ℕ)))
      = ((-1 : R) ^ (l : ℕ) * (-1 : R) ^ (m - 1 - (l : ℕ))) *
          x ^ (m - 1 - (l : ℕ)) * a ^ (m - 1 - (l : ℕ)) := by ring
    _ = (-1 : R) ^ (m - 1) * x ^ (m - 1 - (l : ℕ)) * (ζ ^ (j : ℕ)) ^ (m - 1 - (l : ℕ)) := by
          rw [hsign]

/-- Closed form for `Matrix.vandermondeCofactorDenom` at a primitive `m`-th root of unity `ζ`
(`0 < m`) in an integral domain `R`:
`vandermondeCofactorDenom ζ x j = (-1) ^ (m - 1) * m * (ζ ^ j) ^ (m - 1) * x ^ (m - 1)`. -/
theorem vandermondeCofactorDenom_eq_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (x : R) {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (j : Fin m) :
    vandermondeCofactorDenom ζ x j =
      (-1 : R) ^ (m - 1) * (m : R) * (ζ ^ (j : ℕ)) ^ (m - 1) * x ^ (m - 1) :=
  vandermondeCofactorDenom_eq_of_prod_X_sub_C x
    (prod_X_sub_C_eq_X_pow_sub_one_of_isPrimitiveRoot hζ hm) j

/-- Closed form for `Matrix.vandermondeCofactorNum` at a primitive `m`-th root of unity `ζ`
(`0 < m`) in an integral domain `R`:
`vandermondeCofactorNum ζ x l j = (-1) ^ (m - 1) * x ^ (m - 1 - l) * (ζ ^ j) ^ (m - 1 - l)`. -/
theorem vandermondeCofactorNum_eq_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (x : R) {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (l j : Fin m) :
    vandermondeCofactorNum ζ x l j =
      (-1 : R) ^ (m - 1) * x ^ (m - 1 - (l : ℕ)) * (ζ ^ (j : ℕ)) ^ (m - 1 - (l : ℕ)) :=
  vandermondeCofactorNum_eq_of_prod_X_sub_C x
    (prod_X_sub_C_eq_X_pow_sub_one_of_isPrimitiveRoot hζ hm) l j

/-- Explicit cofactor inverse matrix of `Matrix.vandermondeScaled ζ x m` over a field `K`. -/
def vandermondeCofactorInv {K : Type*} [Field K] (ζ x : K) (m : ℕ) :
    Matrix (Fin m) (Fin m) K :=
  Matrix.of fun l j : Fin m ↦ vandermondeCofactorNum ζ x l j / vandermondeCofactorDenom ζ x j

/-- Unfolding formula for `Matrix.vandermondeCofactorInv`. -/
theorem vandermondeCofactorInv_def {K : Type*} [Field K] (ζ x : K) (m : ℕ) :
    vandermondeCofactorInv ζ x m =
      Matrix.of fun l j : Fin m ↦
        vandermondeCofactorNum ζ x l j / vandermondeCofactorDenom ζ x j :=
  rfl

/-- Entry formula for `Matrix.vandermondeCofactorInv`. -/
@[simp]
theorem vandermondeCofactorInv_apply {K : Type*} [Field K] (ζ x : K) (m : ℕ) (l j : Fin m) :
    vandermondeCofactorInv ζ x m l j =
      vandermondeCofactorNum ζ x l j / vandermondeCofactorDenom ζ x j :=
  rfl

/-- Non-vanishing of `Matrix.vandermondeCofactorDenom` over a field `K` when `ζ` is a primitive
`m`-th root of unity (`0 < m`), `NeZero (m : K)`, and `x ≠ 0`. -/
theorem vandermondeCofactorDenom_ne_zero {K : Type*} [Field K] {ζ : K} (x : K) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) [NeZero (m : K)] (hx : x ≠ 0) (j : Fin m) :
    vandermondeCofactorDenom ζ x j ≠ 0 := by
  rw [vandermondeCofactorDenom_eq_of_isPrimitiveRoot x hζ hm j]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (NeZero.ne (m : K))) ?_) ?_
  · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  · exact pow_ne_zero _ (pow_ne_zero _ (hζ.ne_zero hm.ne'))
  · exact pow_ne_zero _ hx

/-- Closed form for `vandermondeCofactorNum ζ x l j / vandermondeCofactorDenom ζ x j` over a
field `K`: `(m : K)⁻¹ * x⁻¹ ^ (l : ℕ) * (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ))`. -/
theorem vandermondeCofactorNum_div_denom_eq {K : Type*} [Field K] {ζ : K} (x : K) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) [NeZero (m : K)] (hx : x ≠ 0) (l j : Fin m) :
    vandermondeCofactorNum ζ x l j / vandermondeCofactorDenom ζ x j =
      (m : K)⁻¹ * x⁻¹ ^ (l : ℕ) * (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ)) := by
  rw [vandermondeCofactorNum_eq_of_isPrimitiveRoot x hζ hm l j,
    vandermondeCofactorDenom_eq_of_isPrimitiveRoot x hζ hm j]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hm0 : (m : K) ≠ 0 := NeZero.ne (m : K)
  have hl_le : (l : ℕ) ≤ m - 1 := Nat.le_sub_one_of_lt l.isLt
  have hxp : x ^ (m - 1) = x ^ (m - 1 - (l : ℕ)) * x ^ (l : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hl_le]
  have hzp : (ζ ^ (j : ℕ)) ^ (m - 1) =
      (ζ ^ (j : ℕ)) ^ (m - 1 - (l : ℕ)) * (ζ ^ (j : ℕ)) ^ (l : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hl_le]
  rw [hxp, hzp, ← pow_mul ζ (j : ℕ) (l : ℕ), inv_pow, inv_pow]
  field_simp [hm0, hx, hζ0]

/-- Entrywise closed form for `Matrix.vandermondeCofactorInv` over a field `K`. -/
theorem vandermondeCofactorInv_eq_of_isPrimitiveRoot {K : Type*} [Field K] {ζ : K} (x : K) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) [NeZero (m : K)] (hx : x ≠ 0) :
    vandermondeCofactorInv ζ x m =
      Matrix.of fun l j : Fin m ↦ (m : K)⁻¹ * x⁻¹ ^ (l : ℕ) * (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ)) := by
  ext l j
  exact vandermondeCofactorNum_div_denom_eq x hζ hm hx l j

/-- Right-inverse identity: `vandermondeScaled ζ x m * vandermondeCofactorInv ζ x m = 1`. -/
theorem vandermondeScaled_mul_cofactorInv_eq_one {K : Type*} [Field K] {ζ : K} (x : K) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) [NeZero (m : K)] (hx : x ≠ 0) :
    vandermondeScaled ζ x m * vandermondeCofactorInv ζ x m = 1 := by
  ext k j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [vandermondeCofactorInv_apply, mul_div_assoc', div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_vandermondeScaled_mul_vandermondeCofactorNum ζ x k j]
  split_ifs with hkj
  · subst hkj
    rw [← div_eq_mul_inv]
    exact div_self (vandermondeCofactorDenom_ne_zero x hζ hm hx k)
  · simp

/-- Left-inverse identity: `vandermondeCofactorInv ζ x m * vandermondeScaled ζ x m = 1`. -/
theorem cofactorInv_mul_vandermondeScaled_eq_one {K : Type*} [Field K] {ζ : K} (x : K) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) [NeZero (m : K)] (hx : x ≠ 0) :
    vandermondeCofactorInv ζ x m * vandermondeScaled ζ x m = 1 := by
  ext l k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hm0 : (m : K) ≠ 0 := NeZero.ne (m : K)
  have hterm : ∀ j : Fin m,
      vandermondeCofactorInv ζ x m l j * vandermondeScaled ζ x m j k =
        (m : K)⁻¹ * x⁻¹ ^ (l : ℕ) * x ^ (k : ℕ) *
          ((ζ⁻¹) ^ ((j : ℕ) * (l : ℕ)) * ζ ^ ((j : ℕ) * (k : ℕ))) := by
    intro j
    rw [vandermondeCofactorInv_apply, vandermondeCofactorNum_div_denom_eq x hζ hm hx l j,
      vandermondeScaled_apply, mul_pow, ← pow_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hlk : l = k
  · subst hlk
    have hsum :
        ∑ j : Fin m, (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ)) * ζ ^ ((j : ℕ) * (l : ℕ)) = (m : K) := by
      have h1 : ∀ j : Fin m,
          (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ)) * ζ ^ ((j : ℕ) * (l : ℕ)) = 1 := by
        intro j
        rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum, ite_eq_left rfl, mul_assoc (m : K)⁻¹, ← mul_pow, inv_mul_cancel₀ hx, one_pow,
      mul_one, inv_mul_cancel₀ hm0]
  · rw [ite_eq_right hlk]
    have hsum0 :
        ∑ j : Fin m, (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ)) * ζ ^ ((j : ℕ) * (k : ℕ)) = 0 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hlk) with hlt | hgt
      · have hred : ∀ j : Fin m,
            (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ)) * ζ ^ ((j : ℕ) * (k : ℕ)) =
              (ζ ^ ((k : ℕ) - (l : ℕ))) ^ (j : ℕ) := by
          intro j
          have hk : (j : ℕ) * (k : ℕ) = (j : ℕ) * (l : ℕ) + (j : ℕ) * ((k : ℕ) - (l : ℕ)) := by
            zify [hlt.le]
            ring
          rw [hk, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ0, one_pow, one_mul,
            ← pow_mul ζ, mul_comm (j : ℕ)]
        simp_rw [hred]
        have hd_pos : 0 < (k : ℕ) - (l : ℕ) := by omega
        have hd_lt : (k : ℕ) - (l : ℕ) < m := by omega
        have h1 : ζ ^ ((k : ℕ) - (l : ℕ)) - 1 ≠ 0 :=
          sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hd_pos.ne' hd_lt)
        refine (mul_eq_zero.mp ?_).resolve_left h1
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ (ζ ^ ((k : ℕ) - (l : ℕ))) ^ j), mul_geom_sum,
          ← pow_mul, mul_comm _ m, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
      · have hred : ∀ j : Fin m,
            (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ)) * ζ ^ ((j : ℕ) * (k : ℕ)) =
              ((ζ⁻¹) ^ ((l : ℕ) - (k : ℕ))) ^ (j : ℕ) := by
          intro j
          have hl' : (j : ℕ) * (l : ℕ) = (j : ℕ) * (k : ℕ) + (j : ℕ) * ((l : ℕ) - (k : ℕ)) := by
            zify [hgt.le]
            ring
          rw [hl', pow_add, mul_assoc, mul_comm ((ζ⁻¹) ^ ((j : ℕ) * ((l : ℕ) - (k : ℕ)))),
            ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ0, one_pow, one_mul, ← pow_mul (ζ⁻¹),
            mul_comm (j : ℕ)]
        simp_rw [hred]
        have hd_pos : 0 < (l : ℕ) - (k : ℕ) := by omega
        have hd_lt : (l : ℕ) - (k : ℕ) < m := by omega
        have h1 : (ζ⁻¹) ^ ((l : ℕ) - (k : ℕ)) - 1 ≠ 0 :=
          sub_ne_zero.mpr (hζ.inv.pow_ne_one_of_pos_of_lt hd_pos.ne' hd_lt)
        refine (mul_eq_zero.mp ?_).resolve_left h1
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((ζ⁻¹) ^ ((l : ℕ) - (k : ℕ))) ^ j), mul_geom_sum,
          ← pow_mul, mul_comm _ m, pow_mul, hζ.inv.pow_eq_one, one_pow, sub_self]
    rw [hsum0, mul_zero]

end VandermondeCofactor

end Matrix

namespace PowerSeries

section VandermondeBridge

/-- Extracting the `l`-th multisection of `f : K⟦X⟧` over a field `K` directly from the
rescaled values `f.rescale (ζ ^ j)` via `Matrix.vandermondeCofactorInv ζ x m`. -/
theorem vandermondeCofactorInv_sum_rescale {K : Type*} [Field K] {ζ : K} (x : K) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) [NeZero (m : K)] (hx : x ≠ 0) (l : Fin m)
    (f : K⟦X⟧) :
    ∑ j : Fin m, C (x ^ (l : ℕ) * Matrix.vandermondeCofactorInv ζ x m l j) *
        f.rescale (ζ ^ (j : ℕ)) =
      X ^ (l : ℕ) * expand m hm.ne' (f.multisection m l) := by
  have hm0 : (m : K) ≠ 0 := NeZero.ne (m : K)
  have hterm : ∀ j : Fin m,
      x ^ (l : ℕ) * Matrix.vandermondeCofactorInv ζ x m l j =
        (m : K)⁻¹ * ζ ^ ((j : ℕ) * (m - (l : ℕ))) := by
    intro j
    rw [Matrix.vandermondeCofactorInv_apply,
      Matrix.vandermondeCofactorNum_div_denom_eq x hζ hm hx l j]
    have hxp : x ^ (l : ℕ) * x⁻¹ ^ (l : ℕ) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    have hzp : (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ)) = ζ ^ ((j : ℕ) * (m - (l : ℕ))) := by
      have hexp : (j : ℕ) * (l : ℕ) + (j : ℕ) * (m - (l : ℕ)) = m * (j : ℕ) := by
        zify [l.isLt.le]
        ring
      have hmul :
          ζ ^ ((j : ℕ) * (l : ℕ)) * ζ ^ ((j : ℕ) * (m - (l : ℕ))) = 1 := by
        rw [← pow_add, hexp, pow_mul, hζ.pow_eq_one, one_pow]
      exact inv_pow ζ ((j : ℕ) * (l : ℕ)) ▸ (eq_inv_of_mul_eq_one_right hmul).symm
    calc
      x ^ (l : ℕ) * ((m : K)⁻¹ * x⁻¹ ^ (l : ℕ) * (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ)))
        = (m : K)⁻¹ * (x ^ (l : ℕ) * x⁻¹ ^ (l : ℕ)) * (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ)) := by ring
      _ = (m : K)⁻¹ * ζ ^ ((j : ℕ) * (m - (l : ℕ))) := by rw [hxp, mul_one, hzp]
  simp_rw [hterm, map_mul, mul_assoc, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ C (ζ ^ (j * (m - (l : ℕ)))) * f.rescale (ζ ^ j))]
  rw [sum_pow_mul_rescale_eq hm.ne' hζ l.isLt f]
  have hmc : C (m : K)⁻¹ * C (m : K) = (1 : K⟦X⟧) := by
    rw [← map_mul, inv_mul_cancel₀ hm0, map_one]
  rw [← mul_assoc, ← mul_assoc, hmc, one_mul]

end VandermondeBridge

section Witnesses

/-- Generating series `(1 - X - X ^ 2)⁻¹` of the Fibonacci sequence over `R`. -/
noncomputable def fibSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  Ring.inverse (1 - X - X ^ 2)

/-- Unfolding formula for `PowerSeries.fibSeries`. -/
theorem fibSeries_def (R : Type*) [CommRing R] :
    fibSeries R = Ring.inverse (1 - X - X ^ 2) :=
  rfl

/-- Defining relation `(1 - X - X ^ 2) * fibSeries R = 1` over any commutative ring `R`. -/
theorem one_sub_X_sub_X_sq_mul_fibSeries (R : Type*) [CommRing R] :
    (1 - X - X ^ 2 : R⟦X⟧) * fibSeries R = 1 := by
  refine Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr ?_)
  simp

/-- Parametric quadratic generating series `(1 - C y * X + X ^ 2)⁻¹` over `R`. -/
noncomputable def quadSeries {R : Type*} [CommRing R] (y : R) : R⟦X⟧ :=
  Ring.inverse (1 - C y * X + X ^ 2)

/-- Unfolding formula for `PowerSeries.quadSeries`. -/
theorem quadSeries_def {R : Type*} [CommRing R] (y : R) :
    quadSeries y = Ring.inverse (1 - C y * X + X ^ 2) :=
  rfl

/-- Defining relation `(1 - C y * X + X ^ 2) * quadSeries y = 1` over any commutative ring
`R`. -/
theorem one_sub_C_mul_X_add_X_sq_mul_quadSeries {R : Type*} [CommRing R] (y : R) :
    (1 - C y * X + X ^ 2 : R⟦X⟧) * quadSeries y = 1 := by
  refine Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr ?_)
  simp

private lemma multisection_two_quad {R : Type*} [CommRing R] (a₀ a₁ a₂ : R) :
    (C a₀ + C a₁ * X + C a₂ * X ^ 2 : R⟦X⟧).multisection 2 0 = C a₀ + C a₂ * X ∧
      (C a₀ + C a₁ * X + C a₂ * X ^ 2 : R⟦X⟧).multisection 2 1 = C a₁ := by
  have hX2 : (X ^ 2 : R⟦X⟧) = X ^ (2 * 1) * 1 := by simp
  refine ⟨?_, ?_⟩ <;>
  · rw [multisection_add, multisection_add, multisection_C (by decide), multisection_C_mul,
      multisection_X_of_lt (by decide), multisection_C_mul, hX2,
      multisection_X_pow_mul (by decide), multisection_one (by decide)]
    simp

private lemma multisection_three_quartic {R : Type*} [CommRing R] (a₀ a₁ a₂ a₃ a₄ : R) :
    (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 : R⟦X⟧).multisection 3 0 =
        C a₀ + C a₃ * X ∧
      (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 : R⟦X⟧).multisection 3 1 =
        C a₁ + C a₄ * X ∧
      (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 : R⟦X⟧).multisection 3 2 =
        C a₂ := by
  have hX3 : (X ^ 3 : R⟦X⟧) = X ^ (3 * 1) * 1 := by simp
  have hX4 : (X ^ 4 : R⟦X⟧) = X ^ (3 * 1) * X := by
    rw [show (4 : ℕ) = 3 * 1 + 1 from rfl, pow_add, pow_one]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp_rw [multisection_add, multisection_C_mul]
    rw [multisection_C (by decide), multisection_X_of_lt (by decide),
      multisection_X_pow_of_lt (by decide) (by decide), hX3, multisection_X_pow_mul (by decide),
      multisection_one (by decide), hX4, multisection_X_pow_mul (by decide),
      multisection_X_of_lt (by decide)]
    simp

/-- Bisection (`m = 2`) recurrence denominator transfer for the Fibonacci generating series:
`(1 - 3 * X + X ^ 2) * (fibSeries R).multisection 2 0 = 1 - X` and
`(1 - 3 * X + X ^ 2) * (fibSeries R).multisection 2 1 = 1`. -/
theorem fibSeries_bisection_equations (R : Type*) [CommRing R] :
    (1 - 3 * X + X ^ 2 : R⟦X⟧) * (fibSeries R).multisection 2 0 = 1 - X ∧
      (1 - 3 * X + X ^ 2 : R⟦X⟧) * (fibSeries R).multisection 2 1 = 1 := by
  let Q : Polynomial R := 1 - Polynomial.X - Polynomial.X ^ 2
  let P : Polynomial R := 1
  let M : Polynomial R := 1 + Polynomial.X - Polynomial.X ^ 2
  let R2 : Polynomial R := 1 - Polynomial.C 3 * Polynomial.X + Polynomial.X ^ 2
  have hQ : (Q : R⟦X⟧) = 1 - X - X ^ 2 := by simp [Q]
  have hP : (P : R⟦X⟧) = 1 := by simp [P]
  have hM : (M : R⟦X⟧) = C 1 + C 1 * X + C (-1 : R) * X ^ 2 := by
    simp only [M, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
      Polynomial.coe_pow, map_one, map_neg, one_mul, neg_mul]
    ring
  have hR2 : (R2 : R⟦X⟧) = 1 - 3 * X + X ^ 2 := by
    dsimp [R2]
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, map_ofNat]
  have hf : (Q : R⟦X⟧) * fibSeries R = (P : R⟦X⟧) := by
    rw [hQ, hP]
    exact one_sub_X_sub_X_sq_mul_fibSeries R
  have hMQ : (M : R⟦X⟧) * (Q : R⟦X⟧) = expand 2 (by decide) (R2 : R⟦X⟧) := by
    rw [hM, hQ, hR2]
    simp only [map_add, map_sub, map_one, map_neg, map_mul, map_ofNat, map_pow, expand_X]
    ring
  obtain ⟨hsec0, hsec1⟩ := multisection_two_quad (1 : R) 1 (-1)
  have hMP : ((M * P : Polynomial R) : R⟦X⟧) = C 1 + C 1 * X + C (-1 : R) * X ^ 2 := by
    rw [mul_one, hM]
  constructor
  · have h0 := mul_multisection_eq_of_mul_eq (by decide) hf hMQ (by decide : 0 < 2)
    rw [hR2, hMP, hsec0] at h0
    simpa [sub_eq_add_neg] using h0
  · have h1 := mul_multisection_eq_of_mul_eq (by decide) hf hMQ (by decide : 1 < 2)
    rw [hR2, hMP, hsec1] at h1
    simpa using h1

/-- Trisection (`m = 3`) recurrence denominator transfer for the Fibonacci generating series:
`(1 - 4 * X - X ^ 2) * (fibSeries R).multisection 3 0 = 1 - X`,
`(1 - 4 * X - X ^ 2) * (fibSeries R).multisection 3 1 = 1 + X`, and
`(1 - 4 * X - X ^ 2) * (fibSeries R).multisection 3 2 = 2`. -/
theorem fibSeries_trisection_equations (R : Type*) [CommRing R] :
    (1 - 4 * X - X ^ 2 : R⟦X⟧) * (fibSeries R).multisection 3 0 = 1 - X ∧
      (1 - 4 * X - X ^ 2 : R⟦X⟧) * (fibSeries R).multisection 3 1 = 1 + X ∧
      (1 - 4 * X - X ^ 2 : R⟦X⟧) * (fibSeries R).multisection 3 2 = 2 := by
  let Q : Polynomial R := 1 - Polynomial.X - Polynomial.X ^ 2
  let P : Polynomial R := 1
  let M : Polynomial R :=
    1 + Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4
  let R3 : Polynomial R := 1 - Polynomial.C 4 * Polynomial.X - Polynomial.X ^ 2
  have hQ : (Q : R⟦X⟧) = 1 - X - X ^ 2 := by simp [Q]
  have hP : (P : R⟦X⟧) = 1 := by simp [P]
  have hM :
      (M : R⟦X⟧) = C 1 + C 1 * X + C 2 * X ^ 2 + C (-1 : R) * X ^ 3 + C 1 * X ^ 4 := by
    simp only [M, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, map_one, map_neg]
    ring
  have hR3 : (R3 : R⟦X⟧) = 1 - 4 * X - X ^ 2 := by
    dsimp [R3]
    rw [Polynomial.coe_sub, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, map_ofNat]
  have hf : (Q : R⟦X⟧) * fibSeries R = (P : R⟦X⟧) := by
    rw [hQ, hP]
    exact one_sub_X_sub_X_sq_mul_fibSeries R
  have hMQ : (M : R⟦X⟧) * (Q : R⟦X⟧) = expand 3 (by decide) (R3 : R⟦X⟧) := by
    rw [hM, hQ, hR3]
    simp only [map_sub, map_one, map_neg, map_mul, map_ofNat, map_pow, expand_X]
    ring
  obtain ⟨hsec0, hsec1, hsec2⟩ := multisection_three_quartic (1 : R) 1 2 (-1) 1
  have hMP :
      ((M * P : Polynomial R) : R⟦X⟧) =
        C 1 + C 1 * X + C 2 * X ^ 2 + C (-1 : R) * X ^ 3 + C 1 * X ^ 4 := by
    rw [mul_one, hM]
  refine ⟨?_, ?_, ?_⟩
  · have h0 := mul_multisection_eq_of_mul_eq (by decide) hf hMQ (by decide : 0 < 3)
    rw [hR3, hMP, hsec0] at h0
    simpa [sub_eq_add_neg] using h0
  · have h1 := mul_multisection_eq_of_mul_eq (by decide) hf hMQ (by decide : 1 < 3)
    rw [hR3, hMP, hsec1] at h1
    simpa using h1
  · have h2 := mul_multisection_eq_of_mul_eq (by decide) hf hMQ (by decide : 2 < 3)
    rw [hR3, hMP, hsec2, map_ofNat] at h2
    exact h2

/-- Bisection (`m = 2`) recurrence denominator transfer for the parametric quadratic generating
series `quadSeries y`:
`(1 + C (2 - y ^ 2) * X + X ^ 2) * (quadSeries y).multisection 2 0 = 1 + X` and
`(1 + C (2 - y ^ 2) * X + X ^ 2) * (quadSeries y).multisection 2 1 = C y`. -/
theorem quadSeries_bisection_equations {R : Type*} [CommRing R] (y : R) :
    (1 + C (2 - y ^ 2) * X + X ^ 2 : R⟦X⟧) * (quadSeries y).multisection 2 0 = 1 + X ∧
      (1 + C (2 - y ^ 2) * X + X ^ 2 : R⟦X⟧) * (quadSeries y).multisection 2 1 = C y := by
  let Q : Polynomial R := 1 - Polynomial.C y * Polynomial.X + Polynomial.X ^ 2
  let P : Polynomial R := 1
  let M : Polynomial R := 1 + Polynomial.C y * Polynomial.X + Polynomial.X ^ 2
  let R2 : Polynomial R := 1 + Polynomial.C (2 - y ^ 2) * Polynomial.X + Polynomial.X ^ 2
  have hQ : (Q : R⟦X⟧) = 1 - C y * X + X ^ 2 := by simp [Q]
  have hP : (P : R⟦X⟧) = 1 := by simp [P]
  have hM : (M : R⟦X⟧) = C 1 + C y * X + C 1 * X ^ 2 := by simp [M]
  have hR2 : (R2 : R⟦X⟧) = 1 + C (2 - y ^ 2) * X + X ^ 2 := by simp [R2]
  have hf : (Q : R⟦X⟧) * quadSeries y = (P : R⟦X⟧) := by
    rw [hQ, hP]
    exact one_sub_C_mul_X_add_X_sq_mul_quadSeries y
  have hMQ : (M : R⟦X⟧) * (Q : R⟦X⟧) = expand 2 (by decide) (R2 : R⟦X⟧) := by
    rw [hM, hQ, hR2]
    simp only [map_add, map_sub, map_one, map_mul, expand_C, map_pow, expand_X, map_ofNat]
    ring
  obtain ⟨hsec0, hsec1⟩ := multisection_two_quad (1 : R) y 1
  have hMP : ((M * P : Polynomial R) : R⟦X⟧) = C 1 + C y * X + C 1 * X ^ 2 := by
    rw [mul_one, hM]
  constructor
  · have h0 := mul_multisection_eq_of_mul_eq (by decide) hf hMQ (by decide : 0 < 2)
    rw [hR2, hMP, hsec0] at h0
    simpa using h0
  · have h1 := mul_multisection_eq_of_mul_eq (by decide) hf hMQ (by decide : 1 < 2)
    rw [hR2, hMP, hsec1] at h1
    exact h1

/-- Trisection (`m = 3`) recurrence denominator transfer for the parametric quadratic generating
series `quadSeries y`:
`(1 - C (y ^ 3 - 3 * y) * X + X ^ 2) * (quadSeries y).multisection 3 0 = 1 + C y * X`,
`(1 - C (y ^ 3 - 3 * y) * X + X ^ 2) * (quadSeries y).multisection 3 1 = C y + X`, and
`(1 - C (y ^ 3 - 3 * y) * X + X ^ 2) * (quadSeries y).multisection 3 2 = C (y ^ 2 - 1)`. -/
theorem quadSeries_trisection_equations {R : Type*} [CommRing R] (y : R) :
    (1 - C (y ^ 3 - 3 * y) * X + X ^ 2 : R⟦X⟧) * (quadSeries y).multisection 3 0 =
        1 + C y * X ∧
      (1 - C (y ^ 3 - 3 * y) * X + X ^ 2 : R⟦X⟧) * (quadSeries y).multisection 3 1 =
        C y + X ∧
      (1 - C (y ^ 3 - 3 * y) * X + X ^ 2 : R⟦X⟧) * (quadSeries y).multisection 3 2 =
        C (y ^ 2 - 1) := by
  let Q : Polynomial R := 1 - Polynomial.C y * Polynomial.X + Polynomial.X ^ 2
  let P : Polynomial R := 1
  let M : Polynomial R :=
    1 + Polynomial.C y * Polynomial.X + Polynomial.C (y ^ 2 - 1) * Polynomial.X ^ 2 +
      Polynomial.C y * Polynomial.X ^ 3 + Polynomial.X ^ 4
  let R3 : Polynomial R := 1 - Polynomial.C (y ^ 3 - 3 * y) * Polynomial.X + Polynomial.X ^ 2
  have hQ : (Q : R⟦X⟧) = 1 - C y * X + X ^ 2 := by simp [Q]
  have hP : (P : R⟦X⟧) = 1 := by simp [P]
  have hM :
      (M : R⟦X⟧) = C 1 + C y * X + C (y ^ 2 - 1) * X ^ 2 + C y * X ^ 3 + C 1 * X ^ 4 := by
    simp [M]
  have hR3 : (R3 : R⟦X⟧) = 1 - C (y ^ 3 - 3 * y) * X + X ^ 2 := by simp [R3]
  have hf : (Q : R⟦X⟧) * quadSeries y = (P : R⟦X⟧) := by
    rw [hQ, hP]
    exact one_sub_C_mul_X_add_X_sq_mul_quadSeries y
  have hMQ : (M : R⟦X⟧) * (Q : R⟦X⟧) = expand 3 (by decide) (R3 : R⟦X⟧) := by
    rw [hM, hQ, hR3]
    simp only [map_add, map_sub, map_one, map_mul, expand_C, map_pow, expand_X, map_ofNat]
    ring
  obtain ⟨hsec0, hsec1, hsec2⟩ := multisection_three_quartic (1 : R) y (y ^ 2 - 1) y 1
  have hMP :
      ((M * P : Polynomial R) : R⟦X⟧) =
        C 1 + C y * X + C (y ^ 2 - 1) * X ^ 2 + C y * X ^ 3 + C 1 * X ^ 4 := by
    rw [mul_one, hM]
  refine ⟨?_, ?_, ?_⟩
  · have h0 := mul_multisection_eq_of_mul_eq (by decide) hf hMQ (by decide : 0 < 3)
    rw [hR3, hMP, hsec0] at h0
    simpa using h0
  · have h1 := mul_multisection_eq_of_mul_eq (by decide) hf hMQ (by decide : 1 < 3)
    rw [hR3, hMP, hsec1] at h1
    simpa using h1
  · have h2 := mul_multisection_eq_of_mul_eq (by decide) hf hMQ (by decide : 2 < 3)
    rw [hR3, hMP, hsec2] at h2
    exact h2

/-- Concrete Fibonacci initial coefficients for `fibSeries ℤ` bisection and trisection. -/
theorem fibSeries_initial_coeffs_int :
    coeff 0 ((fibSeries ℤ).multisection 2 0) = 1 ∧
      coeff 1 ((fibSeries ℤ).multisection 2 0) = 2 ∧
      coeff 2 ((fibSeries ℤ).multisection 2 0) = 5 ∧
      coeff 0 ((fibSeries ℤ).multisection 2 1) = 1 ∧
      coeff 1 ((fibSeries ℤ).multisection 2 1) = 3 ∧
      coeff 2 ((fibSeries ℤ).multisection 2 1) = 8 ∧
      coeff 0 ((fibSeries ℤ).multisection 3 0) = 1 ∧
      coeff 1 ((fibSeries ℤ).multisection 3 0) = 3 ∧
      coeff 2 ((fibSeries ℤ).multisection 3 0) = 13 := by
  have hrel := one_sub_X_sub_X_sq_mul_fibSeries ℤ
  have hc : ∀ n : ℕ,
      coeff n ((1 - X - X ^ 2 : ℤ⟦X⟧) * fibSeries ℤ) = coeff n (1 : ℤ⟦X⟧) :=
    fun n ↦ congrArg (coeff n) hrel
  have hrec : ∀ n : ℕ,
      coeff (n + 2) (fibSeries ℤ) =
        coeff (n + 1) (fibSeries ℤ) + coeff n (fibSeries ℤ) := by
    intro n
    have h := hc (n + 2)
    rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_succ_X_mul (n + 1),
      coeff_X_pow_mul] at h
    simp only [coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte] at h
    omega
  have h0 : coeff 0 (fibSeries ℤ) = 1 := by
    have h := hc 0
    simp only [coeff_mul] at h
    simpa [← coeff_zero_eq_constantCoeff] using h
  have h1 : coeff 1 (fibSeries ℤ) = 1 := by
    have h := hc 1
    rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_succ_X_mul 0, coeff_X_pow_mul'] at h
    simp only [Nat.not_ofNat_le_one, ↓reduceIte, sub_zero, coeff_one, one_ne_zero] at h
    omega
  have h2 : coeff 2 (fibSeries ℤ) = 2 := by simpa [h0, h1] using hrec 0
  have h3 : coeff 3 (fibSeries ℤ) = 3 := by simpa [h1, h2] using hrec 1
  have h4 : coeff 4 (fibSeries ℤ) = 5 := by simpa [h2, h3] using hrec 2
  have h5 : coeff 5 (fibSeries ℤ) = 8 := by simpa [h3, h4] using hrec 3
  have h6 : coeff 6 (fibSeries ℤ) = 13 := by simpa [h4, h5] using hrec 4
  simp only [coeff_multisection]
  exact ⟨h0, h2, h4, h1, h3, h5, h0, h3, h6⟩

/-- Concrete `m = 2` square-root-of-unity witness over `ℚ` (`ζ = -1`, `x = 5`):
verifies `IsPrimitiveRoot (-1 : ℚ) 2`, `vandermondeCofactorDenom`, `vandermondeCofactorNum`,
and two-sided Vandermonde matrix inversion. -/
theorem vandermonde_neg_one_witness_rat :
    let ζ : ℚ := -1
    let x : ℚ := 5
    IsPrimitiveRoot ζ 2 ∧
      (∀ j : Fin 2,
        Matrix.vandermondeCofactorDenom ζ x j =
          (-1 : ℚ) * 2 * (ζ ^ (j : ℕ)) * x) ∧
      (∀ l j : Fin 2,
        Matrix.vandermondeCofactorNum ζ x l j / Matrix.vandermondeCofactorDenom ζ x j =
          (2 : ℚ)⁻¹ * x⁻¹ ^ (l : ℕ) * (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ))) ∧
      Matrix.vandermondeScaled ζ x 2 * Matrix.vandermondeCofactorInv ζ x 2 = 1 ∧
      Matrix.vandermondeCofactorInv ζ x 2 * Matrix.vandermondeScaled ζ x 2 = 1 := by
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := by
    refine IsPrimitiveRoot.mk_of_lt (-1) (by decide) (by norm_num) fun l hl0 hl2 ↦ ?_
    interval_cases l
    norm_num
  refine ⟨hζ, fun j ↦ ?_, fun l j ↦ ?_, ?_, ?_⟩
  · simpa using Matrix.vandermondeCofactorDenom_eq_of_isPrimitiveRoot (5 : ℚ) hζ (by decide) j
  · exact Matrix.vandermondeCofactorNum_div_denom_eq (5 : ℚ) hζ (by decide) (by norm_num) l j
  · exact Matrix.vandermondeScaled_mul_cofactorInv_eq_one (5 : ℚ) hζ (by decide) (by norm_num)
  · exact Matrix.cofactorInv_mul_vandermondeScaled_eq_one (5 : ℚ) hζ (by decide) (by norm_num)

/-- Characteristic-zero `m = 3` cube-root-of-unity witness in `CyclotomicField 3 ℚ`:
verifies existence of a primitive cube root `ζ`, `vandermondeCofactorDenom`,
`vandermondeCofactorNum`, ratio formula, and two-sided matrix inversion at `x = 5`. -/
theorem vandermonde_cube_root_witness_cyclotomic :
    ∃ ζ : CyclotomicField 3 ℚ,
      let K := CyclotomicField 3 ℚ
      let x : K := 5
      IsPrimitiveRoot ζ 3 ∧
        (∀ j : Fin 3,
          Matrix.vandermondeCofactorDenom ζ x j = 75 * (ζ ^ (j : ℕ)) ^ 2) ∧
        (∀ l j : Fin 3,
          Matrix.vandermondeCofactorNum ζ x l j =
            5 ^ (2 - (l : ℕ)) * (ζ ^ (j : ℕ)) ^ (2 - (l : ℕ))) ∧
        (∀ l j : Fin 3,
          Matrix.vandermondeCofactorNum ζ x l j / Matrix.vandermondeCofactorDenom ζ x j =
            (3 : K)⁻¹ * x⁻¹ ^ (l : ℕ) * (ζ⁻¹) ^ ((j : ℕ) * (l : ℕ))) ∧
        Matrix.vandermondeScaled ζ x 3 * Matrix.vandermondeCofactorInv ζ x 3 = 1 ∧
        Matrix.vandermondeCofactorInv ζ x 3 * Matrix.vandermondeScaled ζ x 3 = 1 := by
  have hcyc := CyclotomicField.isCyclotomicExtension 3 ℚ
  obtain ⟨ζ, hζ⟩ := hcyc.exists_isPrimitiveRoot (Set.mem_singleton 3) (by decide)
  refine ⟨ζ, ?_⟩
  dsimp only
  have hx : (5 : CyclotomicField 3 ℚ) ≠ 0 := by norm_num
  refine ⟨hζ, fun j ↦ ?_, fun l j ↦ ?_, fun l j ↦ ?_, ?_, ?_⟩
  · rw [Matrix.vandermondeCofactorDenom_eq_of_isPrimitiveRoot (5 : CyclotomicField 3 ℚ) hζ
      (by decide) j]
    ring
  · rw [Matrix.vandermondeCofactorNum_eq_of_isPrimitiveRoot (5 : CyclotomicField 3 ℚ) hζ
      (by decide) l j]
    ring
  · exact Matrix.vandermondeCofactorNum_div_denom_eq (5 : CyclotomicField 3 ℚ) hζ (by decide) hx l j
  · exact Matrix.vandermondeScaled_mul_cofactorInv_eq_one (5 : CyclotomicField 3 ℚ) hζ
      (by decide) hx
  · exact Matrix.cofactorInv_mul_vandermondeScaled_eq_one (5 : CyclotomicField 3 ℚ) hζ
      (by decide) hx

/-- Sharpness witness for `PowerSeries.sum_pow_mul_rescale_eq`: when `ζ = 1 : ℚ` and `m = 2`,
`ζ ^ 2 = 1` holds, `¬ IsPrimitiveRoot (1 : ℚ) 2`, and the Fourier projection identity fails at
`l = 1`, `f = 1`. -/
theorem sum_pow_mul_rescale_sharp_nonprimitive :
    let hm : (2 : ℕ) ≠ 0 := by decide
    (1 : ℚ) ^ 2 = 1 ∧
      ¬ IsPrimitiveRoot (1 : ℚ) 2 ∧
      ∑ j ∈ Finset.range 2,
          C ((1 : ℚ) ^ (j * (2 - 1))) * (1 : ℚ⟦X⟧).rescale ((1 : ℚ) ^ j) ≠
        C (2 : ℚ) * X ^ 1 * expand 2 hm ((1 : ℚ⟦X⟧).multisection 2 1) := by
  intro hm
  refine ⟨one_pow 2, fun h ↦ ?_, fun heq ↦ ?_⟩
  · have h1 : (1 : ℚ) ^ 1 = 1 := one_pow 1
    have hdvd := h.dvd_of_pow_eq_one 1 h1
    omega
  · have hc := congrArg constantCoeff heq
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hc
    simp only [map_add, map_mul, map_one, one_pow, rescale_one, constantCoeff_C,
      constantCoeff_X, pow_one, mul_zero, zero_mul] at hc
    norm_num at hc

/-- Sharpness witness showing that `[IsDomain R]` cannot be dropped from
`PowerSeries.sum_rescale_eq` or `Matrix.vandermondeCofactorDenom_eq_of_isPrimitiveRoot`:
in `R = ZMod 8`, `ζ = 3` satisfies `IsPrimitiveRoot (3 : ZMod 8) 2`, yet both identities fail. -/
theorem isDomain_sharp_zmod8 :
    let hm : (2 : ℕ) ≠ 0 := by decide
    IsPrimitiveRoot (3 : ZMod 8) 2 ∧
      ∑ j ∈ Finset.range 2, (X : (ZMod 8)⟦X⟧).rescale ((3 : ZMod 8) ^ j) ≠
        C (2 : ZMod 8) * expand 2 hm ((X : (ZMod 8)⟦X⟧).multisection 2 0) ∧
      Matrix.vandermondeCofactorDenom (3 : ZMod 8) 1 (0 : Fin 2) ≠
        (-1 : ZMod 8) ^ (2 - 1) * (2 : ZMod 8) * ((3 : ZMod 8) ^ 0) ^ (2 - 1) *
          (1 : ZMod 8) ^ (2 - 1) := by
  intro hm
  refine ⟨?_, fun heq ↦ ?_, ?_⟩
  · refine IsPrimitiveRoot.mk_of_lt 3 (by decide) (by decide) fun l hl0 hl2 ↦ ?_
    interval_cases l
    decide
  · have hc := congrArg (coeff 1) heq
    rw [Finset.sum_range_succ, Finset.sum_range_one,
      multisection_X_zero (R := ZMod 8) (m := 2) (by decide), map_zero, mul_zero,
      map_add, coeff_rescale, coeff_rescale, pow_zero, pow_one, map_zero] at hc
    simp only [coeff_X, ↓reduceIte, mul_one] at hc
    revert hc
    decide
  · rw [Matrix.vandermondeCofactorDenom_def]
    decide

end Witnesses

end PowerSeries
