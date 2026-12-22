module

public import PaperLib.FieldTheory.Finite.MultivariatePerm
public import PaperLib.NumberTheory.ArithmeticGeometry.DiagonalHypersurface
public import PaperLib.NumberTheory.MulChar.MultiJacobi

import PaperLib.FieldTheory.Finite.PowerWaring

/-!
# Diagonal Power-Sum Polynomials, $(p, r)$-Admissible Integers, and Quadratic and Bivariate Fibers

This module develops the arithmetic of $(p, r)$-admissible integers, closed-form parity formulas
for balanced zero-sum tuple counts $M_k(d)$, and the fiber and permutation theory of multivariate
diagonal power-sum polynomials $\sigma_\ell(X_1, \dots, X_k) = \sum_{i=1}^k X_i^\ell$ over finite
fields:

1. **$(p, r)$-admissible integers (`Nat.IsPAdmissible`) and balanced zero-sum parity formulas**:
   an integer $d$ is $(p, r)$-admissible if $r > 0$ is minimal with $d \mid (p^r + 1)$. For
   $d > 2$, $p$ has multiplicative order $2r$ in $(\mathbb{Z}/d\mathbb{Z})^\times$, so
   $d \mid (p^s - 1) \iff 2r \mid s$, forcing $s$ to be even. We also establish the exact parity
   quotients for `Nat.balancedZeroSumCount d k`, characterize its vanishing for $d, k \ge 2$ as
   `Odd k ∧ d = 2`, and deduce strict positivity for $d > 2$ and $k > 2$.
2. **Multivariate diagonal power sums and coordinate slices (`MvPolynomial.diagPowerSum`)**:
   evaluation, univariate slice expansion $X^\ell + C(\sum_{j \neq i} a_j^\ell)$, characterization
   of local permutation diagonal power sums over finite fields by $\gcd(\ell, |F| - 1) = 1$, and
   identification of global permutation fibers on `Fin k` with `MulChar.diagonalPointCount` and
   `FiniteField.affineDiagonalCount`.
3. **Jacobi-sum fiber expansion and GCD exponent reduction**:
   parameterizing nontrivial $\ell$-torsion characters via any character $\chi_0$ of exact order
   $d = \gcd(\ell, |F| - 1)$ yields
   $N(\sigma_\ell = b) = |F|^{k-1} + \sum_{u \in \{1, \dots, d-1\}^k} J_b(\chi_0^{u_1}, \dots,
   \chi_0^{u_k})$ and the exponent reduction $N(\sigma_\ell = b) = N(\sigma_d = b)$.
4. **Quadratic case $d = 2$ and bivariate case $k = 2$**:
   Lidl–Niederreiter's explicit nonzero-fiber formulas for $N(\sigma_2 = b)$ across even and odd
   $k$, non-permutation whenever $\gcd(\ell, |F| - 1) = 2$, the exact bivariate zero-fiber formula
   governed by $(-1)^{(|F| - 1)/d} = 1$ (with sharpness witness on `ZMod 5` at $d = 4$), and the
   complete bivariate permutation criterion $\sigma_\ell(X_0, X_1) \text{ is a PP} \iff
   \gcd(\ell, |F| - 1) = 1$.

## Main declarations

- `Nat.IsPAdmissible`, `Nat.IsPAdmissible.orderOf_zmod`,
  `Nat.IsPAdmissible.dvd_pow_sub_one_iff`, `Nat.IsPAdmissible.even_of_dvd_pow_sub_one`,
  `Nat.isPAdmissible_one`, `Nat.not_isPAdmissible_zero_middle`: $(p, r)$-admissibility predicate,
  order modulo $d$, even-degree criterion, and boundary benchmarks.
- `Nat.balancedZeroSumCount_eq_div_of_even`, `Nat.balancedZeroSumCount_of_even`,
  `Nat.balancedZeroSumCount_of_odd`, `Nat.balancedZeroSumCount_eq_zero_iff`,
  `Nat.balancedZeroSumCount_pos`: closed-form parity quotients and positivity for $M_k(d)$.
- `MvPolynomial.diagPowerSum`, `MvPolynomial.slicePoly_diagPowerSum`,
  `MvPolynomial.isLocalPermutation_diagPowerSum_iff`,
  `MvPolynomial.isPermutation_diagPowerSum_of_gcd_eq_one`,
  `MvPolynomial.isPermutation_diagPowerSum_iff_diagonalPointCount`: diagonal power-sum carrier,
  coordinate slices, local permutation characterization, and point-count bridge.
- `FiniteField.orderOf_apply_gen_eq_of_orderOf`, `FiniteField.nontrivialTorsionFinset_eq_image`,
  `FiniteField.exists_mulChar_orderOf_eq_gcd`,
  `FiniteField.diagonalPointCount_diagPowerSum_eq_affineDiagonalCount`,
  `FiniteField.diagonalPointCount_diagPowerSum_eq_sum_multiJacobiFiber`,
  `FiniteField.diagonalPointCount_diagPowerSum_eq_gcd`: torsion parameterization, Jacobi-sum
  expansion, and GCD reduction.
- `FiniteField.diagonalPointCount_diagPowerSum_two_of_even`,
  `FiniteField.diagonalPointCount_diagPowerSum_two_of_odd`,
  `FiniteField.not_isPermutation_diagPowerSum_of_gcd_eq_two`: quadratic $d = 2$ fiber counts and
  non-permutation theorem.
- `FiniteField.diagonalPointCount_diagPowerSum_fin_two_zero`,
  `FiniteField.diagonalPointCount_diagPowerSum_fin_two_zero_of_even`,
  `FiniteField.diagonalPointCount_diagPowerSum_fin_two_zero_of_odd`,
  `FiniteField.diagonalPointCount_diagPowerSum_fin_two_zero_zmod_five`,
  `FiniteField.isPermutation_diagPowerSum_fin_two_iff`: bivariate zero-fiber dichotomy, sharpness
  witness over $\mathbb{F}_5$, and complete bivariate permutation equivalence.

## References

* Neranga Fernando, Bhitali Kousik, *A further study of polynomial $g_{n,q}$ over finite
  fields*, arXiv:2606.01037 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Polynomial

/-! ### 1. $(p, r)$-Admissible Integers and Balanced Zero-Sum Parity Formulas -/

namespace Nat

/-- A natural number `d` is `(p, r)`-admissible if `r > 0` is minimal with `d ∣ p ^ r + 1`. -/
def IsPAdmissible (p r d : ℕ) : Prop :=
  0 < r ∧ d ∣ p ^ r + 1 ∧ ∀ r' : ℕ, 0 < r' → d ∣ p ^ r' + 1 → r ≤ r'

/-- Definitional unfolding of `Nat.IsPAdmissible`. -/
theorem isPAdmissible_def (p r d : ℕ) :
    IsPAdmissible p r d =
      (0 < r ∧ d ∣ p ^ r + 1 ∧ ∀ r' : ℕ, 0 < r' → d ∣ p ^ r' + 1 → r ≤ r') :=
  rfl

/-- Equivalence characterization of `Nat.IsPAdmissible`. -/
@[grind =]
theorem isPAdmissible_iff (p r d : ℕ) :
    IsPAdmissible p r d ↔
      0 < r ∧ d ∣ p ^ r + 1 ∧ ∀ r' : ℕ, 0 < r' → d ∣ p ^ r' + 1 → r ≤ r' :=
  Iff.rfl

/-- Positivity of `r` for a `(p, r)`-admissible integer `d`. -/
theorem IsPAdmissible.pos {p r d : ℕ} (h : IsPAdmissible p r d) : 0 < r :=
  h.1

/-- Divisibility `d ∣ p ^ r + 1` for a `(p, r)`-admissible integer `d`. -/
theorem IsPAdmissible.dvd {p r d : ℕ} (h : IsPAdmissible p r d) : d ∣ p ^ r + 1 :=
  h.2.1

/-- Minimality of `r` for a `(p, r)`-admissible integer `d`. -/
theorem IsPAdmissible.min {p r d : ℕ} (h : IsPAdmissible p r d) {r' : ℕ} (hr' : 0 < r')
    (hdvd : d ∣ p ^ r' + 1) : r ≤ r' :=
  h.2.2 r' hr' hdvd

/-- Positive boundary benchmark: `d = 1` is `(p, 1)`-admissible for every `p : ℕ`. -/
@[simp]
theorem isPAdmissible_one (p : ℕ) : IsPAdmissible p 1 1 :=
  ⟨one_pos, one_dvd _, fun _ hr' _ ↦ hr'⟩

/-- Negative boundary benchmark: no `d` is `(p, 0)`-admissible because `r > 0` is required. -/
@[simp]
theorem not_isPAdmissible_zero_middle (p d : ℕ) : ¬ IsPAdmissible p 0 d :=
  fun h ↦ (lt_irrefl 0) h.pos

/-- If `d > 2` is `(p, r)`-admissible, then `p` has multiplicative order `2 * r` modulo `d`. -/
theorem IsPAdmissible.orderOf_zmod {p r d : ℕ} (h : IsPAdmissible p r d) (hd : 2 < d) :
    orderOf (p : ZMod d) = 2 * r := by
  have : NeZero d := ⟨by omega⟩
  have hpr : (p : ZMod d) ^ r = -1 := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add,
      ZMod.natCast_eq_zero_iff]
    exact h.dvd
  have hm_dvd : orderOf (p : ZMod d) ∣ 2 * r :=
    orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, hpr, neg_one_sq])
  have hm_not_dvd : ¬ orderOf (p : ZMod d) ∣ r := by
    intro hdvd
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    rw [hpr] at h1
    have h2 : ((2 : ℕ) : ZMod d) = 0 := by
      calc ((2 : ℕ) : ZMod d) = (1 : ZMod d) - (-1 : ZMod d) := by norm_num
        _ = 0 := by rw [h1, sub_self]
    exact absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 d).mp h2)) (by omega)
  obtain ⟨q, hq⟩ := hm_dvd
  have hq_odd : Odd q := Nat.odd_iff.mpr (by
    by_contra hmod
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : q % 2 = 0)
    have hmul : 2 * r = 2 * (orderOf (p : ZMod d) * k) := by rw [hq]; ring
    exact hm_not_dvd ⟨k, by omega⟩)
  obtain ⟨k, rfl⟩ := hq_odd
  have hm_even : Even (orderOf (p : ZMod d)) := by
    by_contra hnot
    obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hnot
    have hmul : 2 * r = 2 * (2 * a * k + a + k) + 1 := by rw [hq, ha]; ring
    omega
  obtain ⟨r', hr'⟩ := hm_even
  have hm_eq : orderOf (p : ZMod d) = 2 * r' := by omega
  have hr_eq : r = r' * (2 * k + 1) := by
    have h2 : 2 * r = 2 * (r' * (2 * k + 1)) := by rw [hq, hm_eq]; ring
    omega
  have hr'_pos : 0 < r' := by
    by_contra h0
    obtain rfl : r' = 0 := by omega
    simp only [zero_mul] at hr_eq
    exact h.pos.ne' hr_eq
  set z : ZMod d := (p : ZMod d) ^ r'
  have hz2 : z ^ 2 = 1 := by
    dsimp [z]; rw [← pow_mul, mul_comm r' 2, ← hm_eq, pow_orderOf_eq_one]
  have hz_eq : z = -1 := by
    calc z = z ^ (2 * k + 1) := by rw [pow_add, pow_mul, hz2, one_pow, one_mul, pow_one]
      _ = (p : ZMod d) ^ r := by dsimp [z]; rw [← pow_mul, ← hr_eq]
      _ = -1 := hpr
  have hdvd' : d ∣ p ^ r' + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    change z + 1 = 0
    rw [hz_eq, neg_add_cancel]
  have hle1 : r ≤ r' := h.min hr'_pos hdvd'
  have hle2 : orderOf (p : ZMod d) ≤ 2 * r :=
    Nat.le_of_dvd (Nat.mul_pos two_pos h.pos) ⟨2 * k + 1, hq⟩
  omega

/-- For `(p, r)`-admissible `d > 2`, `d ∣ p ^ s - 1` if and only if `2 * r ∣ s`. -/
theorem IsPAdmissible.dvd_pow_sub_one_iff {p r d : ℕ} (h : IsPAdmissible p r d) (hd : 2 < d)
    (s : ℕ) : d ∣ p ^ s - 1 ↔ 2 * r ∣ s := by
  have : NeZero d := ⟨by omega⟩
  have hp_pos : 0 < p := by
    rcases eq_or_ne p 0 with rfl | hp_ne
    · have hdvd := h.dvd
      rw [zero_pow h.pos.ne', zero_add] at hdvd
      exact absurd (Nat.le_of_dvd one_pos hdvd) (by omega)
    · exact Nat.pos_of_ne_zero hp_ne
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow s p hp_pos), Nat.cast_pow,
    Nat.cast_one, sub_eq_zero, ← orderOf_dvd_iff_pow_eq_one, h.orderOf_zmod hd]

/-- For `(p, r)`-admissible `d > 2`, if `d ∣ p ^ s - 1`, then `s` is even. -/
theorem IsPAdmissible.even_of_dvd_pow_sub_one {p r d s : ℕ} (h : IsPAdmissible p r d)
    (hd : 2 < d) (hs : d ∣ p ^ s - 1) : Even s := by
  obtain ⟨t, ht⟩ := (h.dvd_pow_sub_one_iff hd s).mp hs
  exact ⟨r * t, by rw [ht]; ring⟩

/-- For `1 ≤ d` and even `k ≥ 1`, the balanced zero-sum count satisfies
`balancedZeroSumCount d k = ((d - 1) ^ k + (d - 1)) / d`. -/
theorem balancedZeroSumCount_eq_div_of_even {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (heven : Even k) :
    balancedZeroSumCount d k = ((d - 1) ^ k + (d - 1)) / d := by
  have h := mul_balancedZeroSumCount_int hd hk
  rw [heven.neg_one_pow, one_mul] at h
  have hnat : d * balancedZeroSumCount d k = (d - 1) ^ k + (d - 1) := by
    zify [hd] at h ⊢
    exact h
  rw [← hnat, Nat.mul_div_cancel_left _ (by omega)]

/-- For `2 ≤ d` and even `k ≥ 1`, the balanced zero-sum count satisfies Lidl–Niederreiter's
closed form `balancedZeroSumCount d k = 1 + ((d - 1) ^ k - 1) / d`. -/
theorem balancedZeroSumCount_of_even {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (heven : Even k) :
    balancedZeroSumCount d k = 1 + ((d - 1) ^ k - 1) / d := by
  have hpow : 1 ≤ (d - 1) ^ k := Nat.one_le_pow k (d - 1) (by omega)
  rw [balancedZeroSumCount_eq_div_of_even (by omega) hk heven,
    show (d - 1) ^ k + (d - 1) = ((d - 1) ^ k - 1) + d by omega,
    Nat.add_div_right _ (by omega), add_comm]

/-- For `1 ≤ d` and odd `k`, the balanced zero-sum count satisfies Lidl–Niederreiter's closed
form `balancedZeroSumCount d k = ((d - 1) ^ k + 1) / d - 1`. -/
theorem balancedZeroSumCount_of_odd {d k : ℕ} (hd : 1 ≤ d) (hodd : Odd k) :
    balancedZeroSumCount d k = ((d - 1) ^ k + 1) / d - 1 := by
  have hk : 1 ≤ k := by obtain ⟨m, rfl⟩ := hodd; omega
  have h := mul_balancedZeroSumCount_int hd hk
  rw [hodd.neg_one_pow, neg_one_mul] at h
  have hnat : (d - 1) ^ k + 1 = d * (balancedZeroSumCount d k + 1) := by
    zify [hd] at h ⊢
    linarith
  rw [hnat, Nat.mul_div_cancel_left _ (by omega), Nat.add_sub_cancel]

/-- For `2 ≤ d` and `2 ≤ k`, `Nat.balancedZeroSumCount d k = 0` if and only if `k` is odd and
`d = 2`. -/
theorem balancedZeroSumCount_eq_zero_iff {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    balancedZeroSumCount d k = 0 ↔ Odd k ∧ d = 2 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rcases even_or_odd k with heven | hodd
    · rw [balancedZeroSumCount_of_even hd (by omega) heven] at h0
      simp at h0
    · refine ⟨hodd, ?_⟩
      by_contra hd_ne
      have hd3 : 3 ≤ d := by omega
      have hk3 : 3 ≤ k := by obtain ⟨m, rfl⟩ := hodd; omega
      have h := mul_balancedZeroSumCount_int (by omega : 1 ≤ d) (by omega : 1 ≤ k)
      rw [h0, Nat.cast_zero, mul_zero, hodd.neg_one_pow, neg_one_mul] at h
      set x : ℤ := (d : ℤ) - 1
      have hx : 2 ≤ x := by omega
      have hpow3 : x ^ 3 ≤ x ^ k := pow_le_pow_right₀ (by omega) hk3
      have hx2 : 4 ≤ x * x := by nlinarith
      have hx3 : x ^ 3 = x * (x * x) := by ring
      nlinarith
  · rintro ⟨hodd, rfl⟩
    rw [balancedZeroSumCount_of_odd (by omega) hodd]
    simp

/-- For `2 < d` and `2 < k`, `Nat.balancedZeroSumCount d k` is strictly positive. -/
theorem balancedZeroSumCount_pos {d k : ℕ} (hd : 2 < d) (hk : 2 < k) :
    0 < balancedZeroSumCount d k :=
  pos_of_ne_zero fun h0 ↦ by
    have := (balancedZeroSumCount_eq_zero_iff (by omega) (by omega)).mp h0
    omega

end Nat

/-! ### 2. Multivariate Diagonal Power Sums and Coordinate Slices -/

namespace MvPolynomial

/-- Diagonal power-sum polynomial $\sigma_\ell(X_1, \dots, X_k) = \sum_{i \in \sigma} X_i^\ell$. -/
noncomputable def diagPowerSum (σ R : Type*) [CommSemiring R] [Fintype σ] (ℓ : ℕ) :
    MvPolynomial σ R :=
  ∑ i : σ, X i ^ ℓ

/-- Definitional unfolding of `MvPolynomial.diagPowerSum`. -/
theorem diagPowerSum_def (σ R : Type*) [CommSemiring R] [Fintype σ] (ℓ : ℕ) :
    diagPowerSum σ R ℓ = ∑ i : σ, X i ^ ℓ :=
  rfl

/-- Evaluation of `MvPolynomial.diagPowerSum σ R ℓ` at `x : σ → R`. -/
@[simp, grind =]
theorem eval_diagPowerSum {σ R : Type*} [CommSemiring R] [Fintype σ] (ℓ : ℕ) (x : σ → R) :
    eval x (diagPowerSum σ R ℓ) = ∑ i : σ, x i ^ ℓ := by
  simp [diagPowerSum]

/-- At exponent `1`, `MvPolynomial.diagPowerSum σ R 1` is `∑ i, X i`. -/
@[simp, grind =]
theorem diagPowerSum_one {σ R : Type*} [CommSemiring R] [Fintype σ] :
    diagPowerSum σ R 1 = ∑ i : σ, X i := by
  simp [diagPowerSum]

/-- Slicing `MvPolynomial.diagPowerSum σ R ℓ` along coordinate `i` at base point `a` yields the
shifted monomial `X ^ ℓ + C (∑ j ∈ univ.erase i, a j ^ ℓ)`. -/
theorem slicePoly_diagPowerSum {σ R : Type*} [CommSemiring R] [Fintype σ] [DecidableEq σ]
    (ℓ : ℕ) (i : σ) (a : σ → R) :
    slicePoly (diagPowerSum σ R ℓ) i a =
      Polynomial.X ^ ℓ + Polynomial.C (∑ j ∈ Finset.univ.erase i, a j ^ ℓ) := by
  rw [slicePoly_def, diagPowerSum_def, eval₂_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), eval₂_pow, eval₂_X, ite_eq_left rfl, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [eval₂_pow, eval₂_X, ite_eq_right (Finset.mem_erase.mp hj).1, map_pow]

/-- Over a finite field `F` with nonempty index type `σ` and `0 < ℓ`,
`MvPolynomial.diagPowerSum σ F ℓ` is a local permutation polynomial if and only if
`Nat.gcd ℓ (Fintype.card F - 1) = 1`. -/
theorem isLocalPermutation_diagPowerSum_iff {σ F : Type*} [Field F] [Fintype F] [Fintype σ]
    [Nonempty σ] {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (diagPowerSum σ F ℓ).IsLocalPermutation ↔ Nat.gcd ℓ (Fintype.card F - 1) = 1 := by
  classical
  have hshift : ∀ c : F,
      (Polynomial.X ^ ℓ + Polynomial.C c : F[X]).IsPermutation ↔
        (Polynomial.X ^ ℓ : F[X]).IsPermutation := fun c ↦ by
    rw [Polynomial.isPermutation_iff, Polynomial.isPermutation_iff]
    have heq : (fun x : F ↦ (Polynomial.X ^ ℓ + Polynomial.C c).eval x) =
        (Equiv.addRight c) ∘ (fun x : F ↦ (Polynomial.X ^ ℓ : F[X]).eval x) := by
      ext x; simp
    rw [heq]
    exact (Equiv.addRight c).bijective.of_comp_iff' _
  rw [isLocalPermutation_iff]
  simp_rw [slicePoly_diagPowerSum, hshift, FiniteField.isPermutation_X_pow_iff hℓ,
    Nat.card_eq_fintype_card, Nat.coprime_iff_gcd_eq_one]
  exact ⟨fun h ↦ h (Classical.arbitrary σ) 0, fun h _ _ ↦ h⟩

/-- Over a finite field `F` with nonempty finite index type `σ` and `0 < ℓ`, if
`Nat.gcd ℓ (Fintype.card F - 1) = 1`, then `MvPolynomial.diagPowerSum σ F ℓ` is a permutation
polynomial. -/
theorem isPermutation_diagPowerSum_of_gcd_eq_one {σ F : Type*} [Field F] [Fintype F] [Fintype σ]
    [Nonempty σ] {ℓ : ℕ} (hℓ : 0 < ℓ) (hgcd : Nat.gcd ℓ (Fintype.card F - 1) = 1) :
    (diagPowerSum σ F ℓ).IsPermutation :=
  ((isLocalPermutation_diagPowerSum_iff hℓ).mpr hgcd).isPermutation

/-- `MvPolynomial.diagPowerSum (Fin k) F ℓ` is a permutation polynomial over `F` if and only if
`MulChar.diagonalPointCount (fun _ ↦ 1) (fun _ ↦ ℓ) b = |F| ^ (k - 1)` for every `b : F`. -/
theorem isPermutation_diagPowerSum_iff_diagonalPointCount {F : Type*} [Field F] [Fintype F]
    (k ℓ : ℕ) :
    (diagPowerSum (Fin k) F ℓ).IsPermutation ↔
      ∀ b : F, MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ ℓ) b =
        Fintype.card F ^ (k - 1) := by
  classical
  rw [isPermutation_iff_card_filter, Fintype.card_fin]
  refine forall_congr' fun b ↦ ?_
  rw [MulChar.diagonalPointCount_def]
  exact Iff.of_eq (congrArg (fun n ↦ n = Fintype.card F ^ (k - 1))
    (congrArg Finset.card (Finset.filter_congr fun x _ ↦ by
      simp only [eval_diagPowerSum, one_mul])))

end MvPolynomial

/-! ### 3. Jacobi-Sum Fiber Formula and GCD Exponent Reduction -/

namespace FiniteField

section OrderGen

variable {F : Type*} [Field F]

/-- If `χ₀ : MulChar F ℂ` has finite order `d > 0` and `g` generates `Fˣ`, then `χ₀ g` has
multiplicative order `d` in `ℂ`. -/
theorem orderOf_apply_gen_eq_of_orderOf {d : ℕ} (hd : 0 < d) {χ₀ : MulChar F ℂ}
    (hord : orderOf χ₀ = d) {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) :
    orderOf (χ₀ (g : F)) = d := by
  rw [orderOf_eq_iff hd]
  refine ⟨by rw [← MulChar.pow_apply_coe, ← hord, pow_orderOf_eq_one, MulChar.one_apply_coe],
    fun m hm hm0 hpow ↦ ?_⟩
  have hpow_char : χ₀ ^ m = 1 := (MulChar.eq_iff hg _ _).mpr (by
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]; exact hpow)
  exact ((Nat.le_of_dvd hm0 (hord ▸ orderOf_dvd_of_pow_eq_one hpow_char)).trans_lt hm).false

end OrderGen

section JacobiAndGcd

variable {F : Type*} [Field F] [Fintype F]

/-- Given any multiplicative character `χ₀ : MulChar F ℂ` of order `d = gcd(ℓ, |F| - 1)` (`ℓ > 0`),
the nontrivial `ℓ`-torsion finset `MulChar.nontrivialTorsionFinset F ℂ ℓ` is the image of
`Finset.Ico 1 d` under `u ↦ χ₀ ^ u`. -/
theorem nontrivialTorsionFinset_eq_image [DecidableEq (MulChar F ℂ)] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {χ₀ : MulChar F ℂ} (hord : orderOf χ₀ = Nat.gcd ℓ (Fintype.card F - 1)) :
    MulChar.nontrivialTorsionFinset F ℂ ℓ =
      (Finset.Ico 1 (Nat.gcd ℓ (Fintype.card F - 1))).image (fun u ↦ χ₀ ^ u) := by
  classical
  set d := Nat.gcd ℓ (Fintype.card F - 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (Fintype.card F - 1) hℓ
  ext χ
  simp only [MulChar.mem_nontrivialTorsionFinset, Finset.mem_image, Finset.mem_Ico]
  refine ⟨fun ⟨hχℓ, hχ1⟩ ↦ ?_, ?_⟩
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hg_ord : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have h1 : χ (g : F) ^ ℓ = 1 := by rw [← MulChar.pow_apply_coe, hχℓ, MulChar.one_apply_coe]
    have h2 : χ (g : F) ^ (Fintype.card F - 1) = 1 := by
      rw [← hg_ord, ← map_pow, ← Units.val_pow_eq_pow_val g (orderOf g), pow_orderOf_eq_one,
        Units.val_one, map_one]
    have hdvd_d : orderOf (χ (g : F)) ∣ d :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
    have : NeZero d := ⟨hd_pos.ne'⟩
    have hprim : IsPrimitiveRoot (χ₀ (g : F)) d :=
      (orderOf_apply_gen_eq_of_orderOf hd_pos hord hg) ▸ IsPrimitiveRoot.orderOf (χ₀ (g : F))
    obtain ⟨u, hu_lt, hu_eq⟩ := hprim.eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.mp hdvd_d)
    have hχ_eq : χ = χ₀ ^ u := (MulChar.eq_iff hg _ _).mpr (by rw [MulChar.pow_apply_coe, hu_eq])
    rcases u with _ | u
    · exact (hχ1 (by simpa using hχ_eq)).elim
    · exact ⟨u + 1, ⟨by omega, hu_lt⟩, hχ_eq.symm⟩
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_left ℓ (Fintype.card F - 1)
    have hχ₀_d : χ₀ ^ d = 1 := hord ▸ pow_orderOf_eq_one χ₀
    exact ⟨by rw [← pow_mul, show u * ℓ = d * (u * m) by rw [hm]; ring, pow_mul, hχ₀_d, one_pow],
      fun hpow ↦ Nat.not_dvd_of_pos_of_lt hu1 hu2 (hord ▸ orderOf_dvd_of_pow_eq_one hpow)⟩

/-- Over any finite field `F` and `0 < ℓ`, there exists a complex multiplicative character
`χ₀ : MulChar F ℂ` of exact order `Nat.gcd ℓ (Fintype.card F - 1)`. -/
theorem exists_mulChar_orderOf_eq_gcd {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ χ₀ : MulChar F ℂ, orderOf χ₀ = Nat.gcd ℓ (Fintype.card F - 1) := by
  classical
  set d := Nat.gcd ℓ (Fintype.card F - 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (Fintype.card F - 1) hℓ
  have hd_dvd : d ∣ Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.gcd_dvd_right ℓ (Fintype.card F - 1)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  exact ⟨orderPowChar hd_pos hd_dvd hg, orderOf_orderPowChar hd_pos hd_dvd hg⟩

/-- Identification of `MulChar.diagonalPointCount` with `FiniteField.affineDiagonalCount` for unit
coefficients `1`. -/
theorem diagonalPointCount_diagPowerSum_eq_affineDiagonalCount (k ℓ : ℕ) (b : F) :
    MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ ℓ) b =
      affineDiagonalCount (fun _ : Fin k ↦ (1 : Fˣ)) (fun _ ↦ ℓ) b := by
  classical
  rw [MulChar.diagonalPointCount_def, affineDiagonalCount_def, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 1

/-- Jacobi-sum expansion of diagonal power-sum fibers: for `0 < k`, `0 < ℓ`, `b : F`, and any
multiplicative character `χ₀ : MulChar F ℂ` of order `d = Nat.gcd ℓ (Fintype.card F - 1)`,
`N(σ_ℓ = b) = |F|^{k-1} + ∑_{u ∈ {1,...,d-1}^k} J_b(χ₀^{u_0}, ..., χ₀^{u_{k-1}})`. -/
theorem diagonalPointCount_diagPowerSum_eq_sum_multiJacobiFiber {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (b : F) {χ₀ : MulChar F ℂ} (hord : orderOf χ₀ = Nat.gcd ℓ (Fintype.card F - 1)) :
    (MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ ℓ) b : ℂ) =
      (Fintype.card F : ℂ) ^ (k - 1) +
        ∑ u ∈ Fintype.piFinset
            (fun _ : Fin k ↦ Finset.Ico 1 (Nat.gcd ℓ (Fintype.card F - 1))),
          MulChar.multiJacobiFiber b (fun m ↦ χ₀ ^ u m) := by
  classical
  set d := Nat.gcd ℓ (Fintype.card F - 1)
  rw [MulChar.diagonalPointCount_eq hk (fun _ ↦ one_ne_zero) (fun _ ↦ hℓ) b]
  congr 1
  have hinj : Set.InjOn (fun u ↦ χ₀ ^ u) (Finset.Ico 1 d) := fun _ hu₁ _ hu₂ heq ↦
    pow_injOn_Iio_orderOf (hord.symm ▸ (Finset.mem_Ico.mp hu₁).2)
      (hord.symm ▸ (Finset.mem_Ico.mp hu₂).2) heq
  rw [nontrivialTorsionFinset_eq_image hℓ hord,
    Fintype.piFinset_image (fun (_ : Fin k) (u : ℕ) ↦ χ₀ ^ u) (fun _ ↦ Finset.Ico 1 d),
    Finset.sum_image]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [map_one, Finset.prod_const_one, one_mul]
  · intro u₁ hu₁ u₂ hu₂ heq
    ext m
    exact hinj (Fintype.mem_piFinset.mp hu₁ m) (Fintype.mem_piFinset.mp hu₂ m) (congrFun heq m)

/-- Exponent GCD reduction for diagonal power sums: for `0 < ℓ`, the solution count of
`x_0^ℓ + ... + x_{k-1}^ℓ = b` equals the solution count of `x_0^d + ... + x_{k-1}^d = b`
where `d = Nat.gcd ℓ (Fintype.card F - 1)`. -/
theorem diagonalPointCount_diagPowerSum_eq_gcd (k : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (b : F) :
    MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ ℓ) b =
      MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F))
        (fun _ ↦ Nat.gcd ℓ (Fintype.card F - 1)) b := by
  rcases k with _ | k
  · classical simp [MulChar.diagonalPointCount_def]
  · set d := Nat.gcd ℓ (Fintype.card F - 1)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (Fintype.card F - 1) hℓ
    obtain ⟨χ₀, hord⟩ := exists_mulChar_orderOf_eq_gcd (F := F) hℓ
    have hord_d : orderOf χ₀ = Nat.gcd d (Fintype.card F - 1) := by
      rw [hord, Nat.gcd_eq_left (Nat.gcd_dvd_right ℓ (Fintype.card F - 1))]
    apply Nat.cast_injective (R := ℂ)
    rw [diagonalPointCount_diagPowerSum_eq_sum_multiJacobiFiber (Nat.succ_pos k) hℓ b hord,
      diagonalPointCount_diagPowerSum_eq_sum_multiJacobiFiber (Nat.succ_pos k) hd_pos b hord_d]
    dsimp [d]
    simp only [Nat.gcd_eq_left (Nat.gcd_dvd_right ℓ (Fintype.card F - 1))]

end JacobiAndGcd

/-! ### 4. Quadratic Case $d = 2$ and Bivariate Case $k = 2$ -/

section QuadraticAndBivariate

variable {F : Type*} [Field F] [Fintype F]

private theorem multiJacobiSum_const_quadratic {η : MulChar F ℂ} (hη_ne : η ≠ 1) (hη2 : η ^ 2 = 1) :
    ∀ k : ℕ, 1 ≤ k →
      (if Even k then
        MulChar.multiJacobiSum (fun _ : Fin k ↦ η) =
          -(Fintype.card F : ℂ) ^ ((k - 2) / 2) * η ((-1 : F) ^ (k / 2))
      else
        MulChar.multiJacobiSum (fun _ : Fin k ↦ η) =
          (Fintype.card F : ℂ) ^ ((k - 1) / 2) * η ((-1 : F) ^ ((k - 1) / 2))) := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [show ¬ Even 1 by decide, ↓reduceIte, Nat.sub_self, Nat.zero_div, pow_zero,
        map_one, mul_one]
      exact MulChar.multiJacobiSum_one_tuple (fun _ : Fin 1 ↦ η)
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
      have hsucc := MulChar.multiJacobiSum_succ (fun _ : Fin (n + 2) ↦ η)
      change MulChar.multiJacobiSum (fun _ : Fin (n + 2) ↦ η) =
        MulChar.homogJacobiSum (fun _ : Fin (n + 1) ↦ η) +
          jacobiSum (∏ _ : Fin (n + 1), η) η *
            MulChar.multiJacobiSum (fun _ : Fin (n + 1) ↦ η) at hsucc
      have hprod_eq : (∏ _ : Fin (n + 1), η) = η ^ (n + 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_eq] at hsucc
      have hih := ih (n + 1) (by omega) (by omega)
      by_cases hn_even : Even (n + 2)
      · rw [ite_eq_left hn_even]
        have hn1_odd : ¬ Even (n + 1) := by obtain ⟨m, hm⟩ := hn_even; rw [Nat.even_iff]; omega
        rw [ite_eq_right hn1_odd] at hih
        obtain ⟨m, hm⟩ := hn_even
        have hpow_odd : η ^ (n + 1) = η := by
          rw [show n + 1 = 2 * (m - 1) + 1 by omega, pow_add, pow_mul, hη2, one_pow, one_mul,
            pow_one]
        have hhom0 : MulChar.homogJacobiSum (fun _ : Fin (n + 1) ↦ η) = 0 :=
          MulChar.homogJacobiSum_eq_zero_of_prod_ne_one (by rw [hprod_eq, hpow_odd]; exact hη_ne)
        have hjac : jacobiSum η η = -η (-1) :=
          MulChar.jacobiSum_of_mul_eq_one (by rw [← sq, hη2]) hη_ne
        rw [hhom0, zero_add, hpow_odd, hjac, hih] at hsucc
        have hd1 : (n + 1 - 1) / 2 = m - 1 := by omega
        have hd2 : (n + 2 - 2) / 2 = m - 1 := by omega
        have hd3 : (n + 2) / 2 = m := by omega
        have hm_pow : (-1 : F) ^ m = (-1 : F) ^ (m - 1) * (-1 : F) := by
          rw [← pow_succ, show m - 1 + 1 = m by omega]
        rw [hd1] at hsucc
        rw [hsucc, hd2, hd3, hm_pow, map_mul]
        ring
      · rw [ite_eq_right hn_even]
        have hn1_even : Even (n + 1) := by rw [Nat.even_iff] at hn_even ⊢; omega
        rw [ite_eq_left hn1_even] at hih
        obtain ⟨m, hm⟩ := hn1_even
        have hpow_even : η ^ (n + 1) = 1 := by rw [hm, ← two_mul, pow_mul, hη2, one_pow]
        have hhom_eq : MulChar.homogJacobiSum (fun _ : Fin (n + 1) ↦ η) =
            η (-1) * ((Fintype.card F : ℂ) - 1) *
              MulChar.multiJacobiSum (fun _ : Fin n ↦ η) := by
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          exact MulChar.homogJacobiSum_of_prod_eq_one_sub (χ := fun _ : Fin (n' + 2) ↦ η)
            (by simpa [Finset.prod_const, Fintype.card_fin] using hpow_even)
        have hjac_one : jacobiSum (1 : MulChar F ℂ) η = -1 := jacobiSum_one_nontrivial hη_ne
        have hn_odd : ¬ Even n := by rw [Nat.even_iff]; omega
        have hih_n := ih n (by omega) (by omega)
        rw [ite_eq_right hn_odd] at hih_n
        rw [hhom_eq, hih_n, hpow_even, hjac_one, hih] at hsucc
        have hd1 : (n - 1) / 2 = m - 1 := by omega
        have hd2 : (n + 1 - 2) / 2 = m - 1 := by omega
        have hd3 : (n + 1) / 2 = m := by omega
        have hd4 : (n + 2 - 1) / 2 = m := by omega
        have hm_pow : (-1 : F) ^ m = (-1 : F) ^ (m - 1) * (-1 : F) := by
          rw [← pow_succ, show m - 1 + 1 = m by omega]
        have hQ_pow : (Fintype.card F : ℂ) ^ m =
            (Fintype.card F : ℂ) ^ (m - 1) * (Fintype.card F : ℂ) := by
          rw [← pow_succ, show m - 1 + 1 = m by omega]
        rw [hd1, hd2, hd3, hm_pow, map_mul] at hsucc
        rw [hd4, hQ_pow, hm_pow, map_mul]
        linear_combination hsucc

private lemma diagonalPointCount_two_eq_sum_quadratic {k : ℕ} (hk : 0 < k)
    (h2 : 2 ∣ Fintype.card F - 1) {b : F} (hb : b ≠ 0) {η : MulChar F ℂ} (hord : orderOf η = 2) :
    (MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ 2) b : ℂ) =
      (Fintype.card F : ℂ) ^ (k - 1) + η b ^ k * MulChar.multiJacobiSum (fun _ : Fin k ↦ η) := by
  have hg2 : Nat.gcd 2 (Fintype.card F - 1) = 2 := Nat.gcd_eq_left h2
  rw [diagonalPointCount_diagPowerSum_eq_sum_multiJacobiFiber hk two_pos b (by rw [hord, hg2]),
    hg2]
  have hpi : (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico 1 2) = {fun _ : Fin k ↦ 1} := by
    ext u
    simp only [Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_singleton, funext_iff]
    exact ⟨fun h i ↦ by have := h i; omega, fun h i ↦ by rw [h i]; omega⟩
  rw [hpi, Finset.sum_singleton]
  simp only [pow_one]
  let bu : Fˣ := Units.mk0 b hb
  rw [show b = (bu : F) from rfl, MulChar.multiJacobiFiber_unit_eq bu (fun _ : Fin k ↦ η),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Lidl–Niederreiter quadratic diagonal fiber formula for even `k`: when `2 ∣ |F| - 1`,
`Even k` (`0 < k`), `b ≠ 0`, and `η : MulChar F ℂ` has order `2`,
`N(σ_2 = b) = |F|^{k-1} - |F|^{(k-2)/2} η((-1)^{k/2})`. -/
theorem diagonalPointCount_diagPowerSum_two_of_even {k : ℕ} (hk : 0 < k) (hk_even : Even k)
    (h2 : 2 ∣ Fintype.card F - 1) {b : F} (hb : b ≠ 0)
    {η : MulChar F ℂ} (hord : orderOf η = 2) :
    (MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ 2) b : ℂ) =
      (Fintype.card F : ℂ) ^ (k - 1) -
        (Fintype.card F : ℂ) ^ ((k - 2) / 2) * η ((-1 : F) ^ (k / 2)) := by
  have hη2 : η ^ 2 = 1 := hord ▸ pow_orderOf_eq_one η
  have hη_ne : η ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hord; omega
  rw [diagonalPointCount_two_eq_sum_quadratic hk h2 hb hord]
  obtain ⟨m, hm⟩ := id hk_even
  let bu : Fˣ := Units.mk0 b hb
  have hb_pow : η b ^ k = 1 := by
    rw [show b = (bu : F) from rfl, hm, ← two_mul, pow_mul, ← MulChar.pow_apply_coe, hη2,
      MulChar.one_apply_coe, one_pow]
  have hJ := multiJacobiSum_const_quadratic hη_ne hη2 k hk
  rw [ite_eq_left hk_even] at hJ
  rw [hb_pow, one_mul, hJ]
  ring

/-- Lidl–Niederreiter quadratic diagonal fiber formula for odd `k`: when `2 ∣ |F| - 1`,
`Odd k`, `b ≠ 0`, and `η : MulChar F ℂ` has order `2`,
`N(σ_2 = b) = |F|^{k-1} + |F|^{(k-1)/2} η((-1)^{(k-1)/2} b)`. -/
theorem diagonalPointCount_diagPowerSum_two_of_odd {k : ℕ} (hk_odd : Odd k)
    (h2 : 2 ∣ Fintype.card F - 1) {b : F} (hb : b ≠ 0)
    {η : MulChar F ℂ} (hord : orderOf η = 2) :
    (MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ 2) b : ℂ) =
      (Fintype.card F : ℂ) ^ (k - 1) +
        (Fintype.card F : ℂ) ^ ((k - 1) / 2) * η ((-1 : F) ^ ((k - 1) / 2) * b) := by
  have hk_pos : 0 < k := by obtain ⟨m, rfl⟩ := id hk_odd; omega
  have hk_not_even : ¬ Even k := Nat.not_even_iff_odd.mpr hk_odd
  have hη2 : η ^ 2 = 1 := hord ▸ pow_orderOf_eq_one η
  have hη_ne : η ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hord; omega
  rw [diagonalPointCount_two_eq_sum_quadratic hk_pos h2 hb hord]
  obtain ⟨m, hm⟩ := id hk_odd
  let bu : Fˣ := Units.mk0 b hb
  have hb_pow : η b ^ k = η b := by
    rw [show b = (bu : F) from rfl, hm, pow_add, pow_mul, ← MulChar.pow_apply_coe, hη2,
      MulChar.one_apply_coe, one_pow, one_mul, pow_one]
  have hJ := multiJacobiSum_const_quadratic hη_ne hη2 k hk_pos
  rw [ite_eq_right hk_not_even] at hJ
  rw [hb_pow, hJ, map_mul]
  ring

/-- If `Nat.gcd ℓ (Fintype.card F - 1) = 2` with `0 < k` and `0 < ℓ`, then
`MvPolynomial.diagPowerSum (Fin k) F ℓ` is not a permutation polynomial over `F`. -/
theorem not_isPermutation_diagPowerSum_of_gcd_eq_two {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hgcd : Nat.gcd ℓ (Fintype.card F - 1) = 2) :
    ¬ (MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation := by
  intro hperm
  rw [MvPolynomial.isPermutation_diagPowerSum_iff_diagonalPointCount] at hperm
  have hcount := hperm 1
  rw [diagonalPointCount_diagPowerSum_eq_gcd k hℓ 1, hgcd] at hcount
  have h2_dvd : 2 ∣ Fintype.card F - 1 := hgcd ▸ Nat.gcd_dvd_right ℓ (Fintype.card F - 1)
  obtain ⟨η, hord_gcd⟩ := exists_mulChar_orderOf_eq_gcd (F := F) two_pos
  have hord : orderOf η = 2 := by rw [hord_gcd, Nat.gcd_eq_left h2_dvd]
  have hη2 : η ^ 2 = 1 := hord ▸ pow_orderOf_eq_one η
  have hunit_pm1 : ∀ u : Fˣ, η (u : F) = 1 ∨ η (u : F) = -1 := fun u ↦
    sq_eq_one_iff.mp (by rw [← MulChar.pow_apply_coe, hη2, MulChar.one_apply_coe])
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · have hC := diagonalPointCount_diagPowerSum_two_of_even hk hk_even h2_dvd
      (one_ne_zero : (1 : F) ≠ 0) hord
    rw [hcount] at hC
    push_cast at hC
    have hsub : (Fintype.card F : ℂ) ^ ((k - 2) / 2) * η ((-1 : F) ^ (k / 2)) = 0 := by
      linear_combination hC
    rcases mul_eq_zero.mp hsub with hpow | hηv
    · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hpow
    · have hu : IsUnit ((-1 : F) ^ (k / 2)) := isUnit_one.neg.pow (k / 2)
      rw [← hu.unit_spec] at hηv
      rcases hunit_pm1 hu.unit with h1 | h1 <;> rw [h1] at hηv <;> norm_num at hηv
  · have hC := diagonalPointCount_diagPowerSum_two_of_odd hk_odd h2_dvd
      (one_ne_zero : (1 : F) ≠ 0) hord
    rw [hcount] at hC
    push_cast at hC
    have hsub : (Fintype.card F : ℂ) ^ ((k - 1) / 2) * η ((-1 : F) ^ ((k - 1) / 2) * 1) = 0 := by
      linear_combination -hC
    rcases mul_eq_zero.mp hsub with hpow | hηv
    · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hpow
    · have hu : IsUnit ((-1 : F) ^ ((k - 1) / 2) * (1 : F)) :=
        (isUnit_one.neg.pow ((k - 1) / 2)).mul isUnit_one
      rw [← hu.unit_spec] at hηv
      rcases hunit_pm1 hu.unit with h1 | h1 <;> rw [h1] at hηv <;> norm_num at hηv

/-- Bivariate zero-fiber count for `x_0^d + x_1^d = 0` (`0 < d`, `d ∣ |F| - 1`):
`N(x_0^d + x_1^d = 0) = |F| + (|F| - 1) * (d - 1)` when `(-1) ^ ((|F| - 1) / d) = 1`, and `1`
otherwise. -/
theorem diagonalPointCount_diagPowerSum_fin_two_zero [DecidableEq F] {d : ℕ} (hd : 0 < d)
    (hdQ : d ∣ Fintype.card F - 1) :
    MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : F)) (fun _ ↦ d) 0 =
      if (-1 : F) ^ ((Fintype.card F - 1) / d) = 1 then
        Fintype.card F + (Fintype.card F - 1) * (d - 1)
      else 1 := by
  set Q := Fintype.card F
  have hQ_gt : 1 < Q := Fintype.one_lt_card
  obtain ⟨χ₀, hord_gcd⟩ := exists_mulChar_orderOf_eq_gcd (F := F) hd
  have hord : orderOf χ₀ = d := by rw [hord_gcd, Nat.gcd_eq_left hdQ]
  have hfib := diagonalPointCount_diagPowerSum_eq_sum_multiJacobiFiber two_pos hd (0 : F)
    (by rw [hord, Nat.gcd_eq_left hdQ])
  rw [Nat.gcd_eq_left hdQ] at hfib
  have hneg_coe : (-1 : F) = ((-1 : Fˣ) : F) := by simp
  have hsum : (∑ u ∈ Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Ico 1 d),
      MulChar.multiJacobiFiber (0 : F) (fun m ↦ χ₀ ^ u m)) =
      ∑ j ∈ Finset.Ico 1 d, (χ₀ ^ j) (-1) * ((Q : ℂ) - 1) := by
    have hsplit : (∑ u ∈ Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Ico 1 d),
        MulChar.homogJacobiSum (fun m ↦ χ₀ ^ u m)) =
        ∑ j₁ ∈ Finset.Ico 1 d, ∑ j₂ ∈ Finset.Ico 1 d,
          MulChar.homogJacobiSum ![χ₀ ^ j₁, χ₀ ^ j₂] := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij' (fun u _ ↦ (u 0, u 1)) (fun p _ ↦ ![p.1, p.2])
        (fun u hu ↦ Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mp hu 0, Fintype.mem_piFinset.mp hu 1⟩)
        (fun p hp ↦ Fintype.mem_piFinset.mpr fun m ↦ by
          fin_cases m <;> simp [(Finset.mem_product.mp hp).1, (Finset.mem_product.mp hp).2])
        (fun u _ ↦ by ext m; fin_cases m <;> rfl) (fun _ _ ↦ by ext <;> rfl)
        (fun u _ ↦ by congr 1; ext m; fin_cases m <;> rfl)
    simp_rw [← MulChar.homogJacobiSum_def]
    rw [hsplit]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    obtain ⟨hj1, hjd⟩ := Finset.mem_Ico.mp hj₁
    have hcomp : d - j₁ ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ hcomp]
    have h0 : (∑ j₂ ∈ (Finset.Ico 1 d).erase (d - j₁),
        MulChar.homogJacobiSum ![χ₀ ^ j₁, χ₀ ^ j₂]) = 0 := by
      refine Finset.sum_eq_zero fun j₂ hj₂ ↦ MulChar.homogJacobiSum_eq_zero_of_prod_ne_one ?_
      obtain ⟨hj2_ne, hj2_mem⟩ := Finset.mem_erase.mp hj₂
      obtain ⟨hj2_1, hj2_d⟩ := Finset.mem_Ico.mp hj2_mem
      rw [Fin.prod_univ_two]
      dsimp
      rw [← pow_add]
      intro hpow1
      have hdvd := hord ▸ orderOf_dvd_of_pow_eq_one hpow1
      obtain ⟨q, hq⟩ := hdvd
      rcases q with _ | _ | q
      · rw [mul_zero] at hq; omega
      · simp only [zero_add, mul_one] at hq; omega
      · have hmul : d * (q + 2) = d * q + 2 * d := by ring
        rw [hmul] at hq; omega
    rw [h0, add_zero]
    have hprod1 : (∏ m : Fin 2, (![χ₀ ^ j₁, χ₀ ^ (d - j₁)] : Fin 2 → MulChar F ℂ) m) = 1 := by
      rw [Fin.prod_univ_two]
      dsimp
      rw [← pow_add, Nat.add_sub_cancel' hjd.le, ← hord, pow_orderOf_eq_one]
    have hhom2 := MulChar.homogJacobiSum_of_prod_eq_one_sub
      (χ := ![χ₀ ^ j₁, χ₀ ^ (d - j₁)]) hprod1
    have h1 : MulChar.multiJacobiSum
        (Fin.init (![χ₀ ^ j₁, χ₀ ^ (d - j₁)] : Fin 2 → MulChar F ℂ)) = 1 :=
      MulChar.multiJacobiSum_one_tuple _
    rw [h1, mul_one] at hhom2
    have hneg_eq : (χ₀ ^ (d - j₁)) (-1) = (χ₀ ^ j₁) (-1) := by
      have hmul1 : (χ₀ ^ j₁) (-1) * (χ₀ ^ (d - j₁)) (-1) = 1 := by
        rw [← MulChar.mul_apply, ← pow_add, Nat.add_sub_cancel' hjd.le, ← hord,
          pow_orderOf_eq_one, MulChar.one_apply isUnit_one.neg]
      have hsq1 : (χ₀ ^ j₁) (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
      linear_combination (χ₀ ^ j₁) (-1) * hmul1 - (χ₀ ^ (d - j₁)) (-1) * hsq1
    simpa [hneg_eq] using hhom2
  rw [hsum, show (2 - 1 : ℕ) = 1 by rfl, pow_one] at hfib
  have hneg_iff : χ₀ (-1) = 1 ↔ (-1 : F) ^ ((Q - 1) / d) = 1 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hg_ord : orderOf g = Q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have : NeZero d := ⟨hd.ne'⟩
    have hprim : IsPrimitiveRoot (χ₀ (g : F)) d :=
      (orderOf_apply_gen_eq_of_orderOf hd hord hg) ▸ IsPrimitiveRoot.orderOf (χ₀ (g : F))
    obtain ⟨m, hm_lt, hm_eq⟩ : ∃ m < Q - 1, (-1 : Fˣ) = g ^ m := by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (-1))
      have hord_pos : 0 < orderOf g := hg_ord ▸ (by omega)
      have hneg_le : -m ≤ (m.natAbs : ℤ) := (neg_le_abs m).trans_eq (Int.abs_eq_natAbs m)
      have hord_ge1 : (1 : ℤ) ≤ orderOf g := by exact_mod_cast hord_pos
      obtain ⟨k, hk⟩ : ∃ k : ℤ, 0 ≤ (orderOf g : ℤ) * k + m :=
        ⟨m.natAbs, by nlinarith [Nat.cast_nonneg (α := ℤ) m.natAbs]⟩
      set n := ((orderOf g : ℤ) * k + m).toNat
      have hn : g ^ n = -1 := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hk, zpow_add, zpow_mul, zpow_natCast,
          pow_orderOf_eq_one, one_zpow, one_mul, hm]
      refine ⟨n % (Q - 1), Nat.mod_lt _ (by omega), ?_⟩
      rw [← hn, ← hg_ord, pow_mod_orderOf]
    have hcoe : (-1 : F) = (g : F) ^ m := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hm_eq
    rw [hcoe, map_pow, ← pow_mul, mul_comm m ((Q - 1) / d), pow_mul]
    have hpow_g : ((g : F) ^ ((Q - 1) / d)) ^ d = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hdQ, ← Units.val_pow_eq_pow_val, ← hg_ord,
        pow_orderOf_eq_one, Units.val_one]
    have h1 : χ₀ (g : F) ^ m = 1 ↔ d ∣ m := hprim.pow_eq_one_iff_dvd m
    have h2 : ((g : F) ^ ((Q - 1) / d)) ^ m = 1 ↔ d ∣ m := by
      constructor
      · intro hpm
        have hdvd_ord : orderOf ((g : F) ^ ((Q - 1) / d)) ∣ m := orderOf_dvd_of_pow_eq_one hpm
        have hord_g' : orderOf ((g : F) ^ ((Q - 1) / d)) = d := by
          refine (orderOf_eq_iff hd).mpr ⟨hpow_g, fun a ha_lt ha_pos ha_pow ↦ ?_⟩
          obtain ⟨q', hq'⟩ := hdQ
          have hq'_pos : 0 < q' := by
            rcases eq_or_ne q' 0 with rfl | hq_ne
            · rw [mul_zero] at hq'; omega
            · exact Nat.pos_of_ne_zero hq_ne
          have hunit_pow : g ^ (q' * a) = 1 := Units.ext (by
            rw [Units.val_pow_eq_pow_val, Units.val_one]
            have hdiv : (Q - 1) / d = q' := by rw [hq', Nat.mul_div_cancel_left _ hd]
            rwa [← hdiv, pow_mul])
          have hdvd_qa := hg_ord ▸ orderOf_dvd_of_pow_eq_one hunit_pow
          exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hq'_pos ha_pos)
            (by rw [hq', mul_comm d q']; exact Nat.mul_lt_mul_of_pos_left ha_lt hq'_pos) hdvd_qa
        rwa [hord_g'] at hdvd_ord
      · rintro ⟨t, rfl⟩
        rw [pow_mul, hpow_g, one_pow]
    exact h1.trans h2.symm
  split_ifs with hneg1
  · have hχ_neg1 : χ₀ (-1) = 1 := hneg_iff.mpr hneg1
    have hsum1 : (∑ j ∈ Finset.Ico 1 d, (χ₀ ^ j) (-1) * ((Q : ℂ) - 1)) =
        ((d - 1 : ℕ) : ℂ) * ((Q : ℂ) - 1) := by
      have hpow_j : ∀ j : ℕ, (χ₀ ^ j) (-1) = 1 := fun j ↦ by
        rw [hneg_coe, MulChar.pow_apply_coe, ← hneg_coe, hχ_neg1, one_pow]
      simp_rw [hpow_j, one_mul, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hsum1] at hfib
    apply Nat.cast_injective (R := ℂ)
    push_cast [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 1 ≤ Q)] at hfib ⊢
    dsimp only [Q] at hfib ⊢
    linear_combination hfib
  · have hχ_neg1 : χ₀ (-1) = -1 := by
      have hsq : χ₀ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
      exact (sq_eq_one_iff.mp hsq).resolve_left (fun h1 ↦ hneg1 (hneg_iff.mp h1))
    have hsum_neg : (∑ j ∈ Finset.Ico 1 d, (χ₀ ^ j) (-1) * ((Q : ℂ) - 1)) =
        -((Q : ℂ) - 1) := by
      rw [← Finset.sum_mul]
      have hd_even : Even d := by
        by_contra hd_odd
        have hpow_neg : χ₀ (-1) ^ d = -1 := by
          rw [hχ_neg1, (Nat.not_even_iff_odd.mp hd_odd).neg_one_pow]
        have hpow_one : χ₀ (-1) ^ d = 1 := by
          rw [hneg_coe, ← MulChar.pow_apply_coe, ← hord, pow_orderOf_eq_one, MulChar.one_apply_coe]
        rw [hpow_one] at hpow_neg
        norm_num at hpow_neg
      have hgeom : (∑ j ∈ Finset.range d, (-1 : ℂ) ^ j) * (-1 - 1) = 0 := by
        rw [geom_sum_mul, hd_even.neg_one_pow, sub_self]
      rw [Finset.sum_range_eq_add_Ico (fun j ↦ (-1 : ℂ) ^ j) hd, pow_zero] at hgeom
      have h1 : (∑ j ∈ Finset.Ico 1 d, (-1 : ℂ) ^ j) = -1 := by
        linear_combination (mul_eq_zero.mp hgeom).resolve_right (by norm_num)
      have hpow_j : ∀ j : ℕ, (χ₀ ^ j) (-1) = (-1 : ℂ) ^ j := fun j ↦ by
        rw [hneg_coe, MulChar.pow_apply_coe, ← hneg_coe, hχ_neg1]
      simp_rw [hpow_j]
      rw [h1]
      ring
    rw [hsum_neg] at hfib
    apply Nat.cast_injective (R := ℂ)
    push_cast [Nat.cast_sub (by omega : 1 ≤ Q)] at hfib ⊢
    dsimp only [Q] at hfib ⊢
    linear_combination hfib

/-- Bivariate zero-fiber count when `(|F| - 1) / d` is even (`0 < d`, `d ∣ |F| - 1`):
`N(x_0^d + x_1^d = 0) = |F| + (|F| - 1) * (d - 1)`. -/
theorem diagonalPointCount_diagPowerSum_fin_two_zero_of_even {d : ℕ} (hd : 0 < d)
    (hdQ : d ∣ Fintype.card F - 1) (heven : Even ((Fintype.card F - 1) / d)) :
    MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : F)) (fun _ ↦ d) 0 =
      Fintype.card F + (Fintype.card F - 1) * (d - 1) := by
  classical
  rw [diagonalPointCount_diagPowerSum_fin_two_zero hd hdQ, ite_eq_left heven.neg_one_pow]

/-- Bivariate zero-fiber count when `(|F| - 1) / d` is odd and `ringChar F ≠ 2`
(`0 < d`, `d ∣ |F| - 1`): `N(x_0^d + x_1^d = 0) = 1`. -/
theorem diagonalPointCount_diagPowerSum_fin_two_zero_of_odd {d : ℕ} (hd : 0 < d)
    (hdQ : d ∣ Fintype.card F - 1) (hodd : Odd ((Fintype.card F - 1) / d))
    (hchar : ringChar F ≠ 2) :
    MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : F)) (fun _ ↦ d) 0 = 1 := by
  classical
  rw [diagonalPointCount_diagPowerSum_fin_two_zero hd hdQ, ite_eq_right]
  intro h1
  rw [hodd.neg_one_pow] at h1
  have h2 : ((2 : ℕ) : F) = 0 := by
    calc ((2 : ℕ) : F) = (1 : F) - (-1 : F) := by norm_num
      _ = 0 := by rw [h1, sub_self]
  rcases (Nat.dvd_prime Nat.prime_two).mp ((ringChar.spec F 2).mp h2) with h1' | h2'
  · exact absurd h1' (CharP.char_is_prime F (ringChar F)).ne_one
  · exact hchar h2'

local instance instFactPrimeFiveDiagonalPowerSum : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Sharpness witness for the parity condition `(-1) ^ ((|F| - 1) / d) = 1`: over `ZMod 5` at
`d = 4` (`4 ∣ 5 - 1`, quotient `(5 - 1) / 4 = 1` odd), `x_0^4 + x_1^4 = 0` has `1` solution
rather than `5 + 4 * 3 = 17`. -/
theorem diagonalPointCount_diagPowerSum_fin_two_zero_zmod_five :
    MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : ZMod 5)) (fun _ ↦ 4) 0 = 1 ∧
      MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : ZMod 5)) (fun _ ↦ 4) 0 ≠
        Fintype.card (ZMod 5) + (Fintype.card (ZMod 5) - 1) * (4 - 1) := by
  have h1 : MulChar.diagonalPointCount (fun _ : Fin 2 ↦ (1 : ZMod 5)) (fun _ ↦ 4) 0 = 1 :=
    diagonalPointCount_diagPowerSum_fin_two_zero_of_odd (F := ZMod 5) (d := 4)
      (by decide) (by decide) (by decide) (by rw [ZMod.ringChar_zmod_n]; decide)
  refine ⟨h1, ?_⟩
  rw [h1, ZMod.card]
  decide

/-- Complete bivariate diagonal power-sum permutation criterion: for `0 < ℓ`,
`MvPolynomial.diagPowerSum (Fin 2) F ℓ` is a permutation polynomial over `F` if and only if
`Nat.gcd ℓ (Fintype.card F - 1) = 1`. -/
theorem isPermutation_diagPowerSum_fin_two_iff {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (MvPolynomial.diagPowerSum (Fin 2) F ℓ).IsPermutation ↔
      Nat.gcd ℓ (Fintype.card F - 1) = 1 := by
  classical
  set Q := Fintype.card F
  have hQ_gt : 1 < Q := Fintype.one_lt_card
  set d := Nat.gcd ℓ (Q - 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (Q - 1) hℓ
  have hdQ : d ∣ Q - 1 := Nat.gcd_dvd_right ℓ (Q - 1)
  constructor
  · intro hperm
    rw [MvPolynomial.isPermutation_diagPowerSum_iff_diagonalPointCount] at hperm
    have h0 := hperm 0
    rw [diagonalPointCount_diagPowerSum_eq_gcd 2 hℓ 0,
      diagonalPointCount_diagPowerSum_fin_two_zero hd_pos hdQ,
      show (2 - 1 : ℕ) = 1 by rfl, pow_one] at h0
    split_ifs at h0 with hneg
    · rcases mul_eq_zero.mp (Nat.add_eq_left.mp h0) with hQ1 | hd1 <;> omega
    · omega
  · exact MvPolynomial.isPermutation_diagPowerSum_of_gcd_eq_one hℓ

end QuadraticAndBivariate

end FiniteField
