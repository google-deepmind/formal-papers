module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Basic

/-!
# Reciprocal Weil Polynomials and Archimedean $q$-Weil Polynomials

This module develops the algebraic theory of monic $q$-reciprocal ($q$-palindromic) polynomials of
genus $g$ over commutative semirings, quadratic reverse Frobenius product polynomials over
commutative rings, and archimedean $q$-Weil polynomials of genus $g$ over $\mathbb{Z}$.

Specifically, we formalize:
1. The genus-$g$ reciprocal Weil polynomial $\widetilde{h}_{q, g}(X) =
   \sum_{i=0}^{2g} a_{2g-i} q^{2g-i} X^i$ (`Polynomial.reciprocalWeilPoly`) and the predicate
   `Polynomial.IsQReciprocalPoly` characterizing monic degree-$2g$ polynomials satisfying
   $\widetilde{h}_{q, g}(X) = q^g h(X)$, together with coefficient symmetry, functional equations
   along Frobenius--Verschiebung pairs $\pi \bar{\pi} = q$, and multiplicative closure across
   additive genera.
2. Canonical genus-$1$ quadratic Weil polynomials $X^2 - a X + q \in \mathbb{Z}[X]$
   (`Polynomial.quadraticWeilPoly`) and products of reverse Frobenius quadratic factors
   $\prod_{i \in s} (1 - a_i X + d_i X^2)$ (`Polynomial.prodFrobPoly`).
3. Archimedean $q$-Weil polynomials over $\mathbb{Z}$ (`Polynomial.IsWeilPolynomial`), their root
   and complex norm characterizations, multiplicative closure, the genus-$1$ Hasse--Weil
   discriminant equivalence $a_1^2 \le 4q$ ($|a_1| \le 2\sqrt{q}$), standard families in arbitrary
   genus, supersingular quadratic and biquadratic families over $\mathbb{F}_4$, and separation of
   monic $q$-reciprocal polynomials from $q$-Weil polynomials via $(X - 1)(X - 4)$.

## Main declarations

- `Polynomial.reciprocalWeilPoly`: genus-$g$ reciprocal Weil polynomial
  $\sum_{i=0}^{2g} a_{2g-i} q^{2g-i} X^i \in R[X]$.
- `Polynomial.IsQReciprocalPoly`: predicate for monic $q$-reciprocal polynomials of genus $g$.
- `Polynomial.reciprocalWeilPoly_mul`, `Polynomial.IsQReciprocalPoly.mul`: multiplicativity of
  reciprocal Weil polynomials and closure of monic $q$-reciprocal polynomials across genera
  $g_1 + g_2$.
- `Polynomial.quadraticWeilPoly`: canonical quadratic polynomial $X^2 - a X + q \in \mathbb{Z}[X]$.
- `Polynomial.prodFrobPoly`: finite product $\prod_{i \in s} (1 - a_i X + d_i X^2)$ of reverse
  Frobenius quadratic polynomials.
- `Polynomial.IsWeilPolynomial`: predicate for integer $q$-Weil polynomials of genus $g$ whose
  complex roots satisfy $|z|^2 = q$.
- `Polynomial.IsWeilPolynomial.mul`: product closure of $q$-Weil polynomials across genera
  $g_1 + g_2$.
- `Polynomial.isWeilPolynomial_genus_one_iff`,
  `Polynomial.isWeilPolynomial_quadraticWeilPoly_iff`: genus-$1$ Hasse--Weil discriminant
  characterizations $a_1^2 \le 4q$.
- `Polynomial.supersingularQuadraticMinus`, `Polynomial.supersingularQuadraticPlus`,
  `Polynomial.supersingularBiquadratic`: supersingular $4$-Weil polynomials of genera $1$ and $2$.
-/

@[expose] public section

namespace Polynomial

open scoped BigOperators

section ReciprocalPolynomials

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Given $q \in R$, $g \in \mathbb{N}$, and $h(X) = \sum_i a_i X^i \in R[X]$, the genus-$g$
reciprocal Weil polynomial with respect to $q$ is
$\widetilde{h}_{q, g}(X) = \sum_{i=0}^{2g} a_{2g-i} q^{2g-i} X^i \in R[X]$. -/
noncomputable def reciprocalWeilPoly (q : R) (g : ℕ) (h : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (2 * g + 1), monomial i (h.coeff (2 * g - i) * q ^ (2 * g - i))

/-- Explicit monomial-sum expansion of `Polynomial.reciprocalWeilPoly`. -/
lemma reciprocalWeilPoly_def (q : R) (g : ℕ) (h : R[X]) :
    reciprocalWeilPoly q g h =
      ∑ i ∈ Finset.range (2 * g + 1), monomial i (h.coeff (2 * g - i) * q ^ (2 * g - i)) :=
  rfl

/-- The $i$-th coefficient of `Polynomial.reciprocalWeilPoly q g h` equals $a_{2g-i} q^{2g-i}$
for $i \le 2g$ and $0$ otherwise. -/
@[simp, grind =]
lemma coeff_reciprocalWeilPoly (q : R) (g : ℕ) (h : R[X]) (i : ℕ) :
    (reciprocalWeilPoly q g h).coeff i =
      if i ≤ 2 * g then h.coeff (2 * g - i) * q ^ (2 * g - i) else 0 := by
  rw [reciprocalWeilPoly_def, finsetSum_coeff]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- The genus-$g$ reciprocal Weil polynomial of $0$ is $0$. -/
@[simp]
lemma reciprocalWeilPoly_zero (q : R) (g : ℕ) :
    reciprocalWeilPoly q g (0 : R[X]) = 0 := by
  ext i
  simp

/-- Additivity of `Polynomial.reciprocalWeilPoly` in the polynomial argument. -/
theorem reciprocalWeilPoly_add (q : R) (g : ℕ) (h₁ h₂ : R[X]) :
    reciprocalWeilPoly q g (h₁ + h₂) =
      reciprocalWeilPoly q g h₁ + reciprocalWeilPoly q g h₂ := by
  ext i
  simp only [coeff_add, coeff_reciprocalWeilPoly]
  split_ifs <;> ring

/-- Finite-sum linearity of `Polynomial.reciprocalWeilPoly` in the polynomial argument. -/
theorem reciprocalWeilPoly_sum {ι : Type*} (q : R) (g : ℕ) (s : Finset ι) (f : ι → R[X]) :
    reciprocalWeilPoly q g (∑ x ∈ s, f x) = ∑ x ∈ s, reciprocalWeilPoly q g (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, reciprocalWeilPoly_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, reciprocalWeilPoly_add, ih, Finset.sum_insert ha]

/-- Image of a monomial $a X^j$ ($j \le 2g$) under `Polynomial.reciprocalWeilPoly`. -/
theorem reciprocalWeilPoly_monomial (q : R) (g : ℕ) {j : ℕ} (hj : j ≤ 2 * g) (a : R) :
    reciprocalWeilPoly q g (monomial j a) = monomial (2 * g - j) (a * q ^ j) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
  rw [coeff_reciprocalWeilPoly, coeff_monomial_apply, coeff_monomial_apply]
  by_cases hi : i ≤ 2 * g
  · simp only [hi, ↓reduceIte]
    by_cases hij : 2 * g - i = j
    · subst hij
      simp only [Nat.sub_sub_self hi, ↓reduceIte]
    · have hij' : ¬ (i = 2 * g - j) := by omega
      simp only [hij, hij', ↓reduceIte, zero_mul]
  · have hij' : ¬ (i = 2 * g - j) := by omega
    simp only [hi, hij', ↓reduceIte]

/-- For $\mathrm{natDegree}(h_1) \le 2 g_1$ and $\mathrm{natDegree}(h_2) \le 2 g_2$,
$\widetilde{h_1 h_2}_{q, g_1 + g_2} = \widetilde{h_1}_{q, g_1} \cdot \widetilde{h_2}_{q, g_2}$. -/
theorem reciprocalWeilPoly_mul (q : R) {g₁ g₂ : ℕ} {h₁ h₂ : R[X]}
    (hd₁ : h₁.natDegree ≤ 2 * g₁) (hd₂ : h₂.natDegree ≤ 2 * g₂) :
    reciprocalWeilPoly q (g₁ + g₂) (h₁ * h₂) =
      reciprocalWeilPoly q g₁ h₁ * reciprocalWeilPoly q g₂ h₂ := by
  have hs₁ := as_sum_range' h₁ (2 * g₁ + 1) (Nat.lt_succ_of_le hd₁)
  have hs₂ := as_sum_range' h₂ (2 * g₂ + 1) (Nat.lt_succ_of_le hd₂)
  conv_lhs => rw [hs₁, hs₂]
  rw [Finset.sum_mul_sum, reciprocalWeilPoly_sum]
  conv_rhs => rw [hs₁, hs₂]
  rw [reciprocalWeilPoly_sum, reciprocalWeilPoly_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [reciprocalWeilPoly_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hjle : j ≤ 2 * g₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hkle : k ≤ 2 * g₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [monomial_mul_monomial, reciprocalWeilPoly_monomial q (g₁ + g₂) (by omega),
    reciprocalWeilPoly_monomial q g₁ hjle, reciprocalWeilPoly_monomial q g₂ hkle,
    monomial_mul_monomial]
  have hsub : 2 * (g₁ + g₂) - (j + k) = 2 * g₁ - j + (2 * g₂ - k) := by omega
  rw [hsub, pow_add]
  exact congr_arg (monomial (2 * g₁ - j + (2 * g₂ - k))) (by ring)

/-- A polynomial $h \in R[X]$ is a monic $q$-reciprocal ($q$-palindromic) polynomial of genus $g$
if $h$ is monic, $\mathrm{natDegree}(h) = 2g$, and $\widetilde{h}_{q, g}(X) = q^g h(X)$. -/
def IsQReciprocalPoly (q : R) (g : ℕ) (h : R[X]) : Prop :=
  h.Monic ∧ h.natDegree = 2 * g ∧ reciprocalWeilPoly q g h = C (q ^ g) * h

/-- Unfolding equivalence characterizing `Polynomial.IsQReciprocalPoly`. -/
@[simp, grind =]
lemma isQReciprocalPoly_iff (q : R) (g : ℕ) (h : R[X]) :
    h.IsQReciprocalPoly q g ↔
      h.Monic ∧ h.natDegree = 2 * g ∧ reciprocalWeilPoly q g h = C (q ^ g) * h :=
  Iff.rfl

namespace IsQReciprocalPoly

variable {q : R} {g : ℕ} {h : R[X]}

/-- Every monic $q$-reciprocal polynomial is monic. -/
lemma monic (hh : h.IsQReciprocalPoly q g) : h.Monic :=
  let ⟨hm, _, _⟩ := hh; hm

/-- Every monic $q$-reciprocal polynomial of genus $g$ has natural degree $2g$. -/
lemma natDegree_eq (hh : h.IsQReciprocalPoly q g) : h.natDegree = 2 * g :=
  let ⟨_, hd, _⟩ := hh; hd

/-- Functional equation $\widetilde{h}_{q, g} = q^g h$ for `Polynomial.IsQReciprocalPoly`. -/
lemma reciprocalWeilPoly_eq (hh : h.IsQReciprocalPoly q g) :
    reciprocalWeilPoly q g h = C (q ^ g) * h :=
  let ⟨_, _, hr⟩ := hh; hr

end IsQReciprocalPoly

/-- A polynomial $h \in R[X]$ is monic $q$-reciprocal of genus $g$ if and only if $h$ is monic of
degree $2g$ and $a_i q^i = q^g a_{2g-i}$ for all $0 \le i \le 2g$. -/
theorem isQReciprocalPoly_iff_coeff (q : R) (g : ℕ) (h : R[X]) :
    h.IsQReciprocalPoly q g ↔ h.Monic ∧ h.natDegree = 2 * g ∧
      ∀ i ≤ 2 * g, h.coeff i * q ^ i = q ^ g * h.coeff (2 * g - i) := by
  refine ⟨fun ⟨hmon, hdeg, hrec⟩ ↦ ⟨hmon, hdeg, fun i hi ↦ ?_⟩,
    fun ⟨hmon, hdeg, hcoeff⟩ ↦ ⟨hmon, hdeg, AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)⟩⟩
  · simpa only [coeff_reciprocalWeilPoly, Nat.sub_le, ↓reduceIte, Nat.sub_sub_self hi,
      coeff_C_mul] using congr_arg (fun p : R[X] ↦ p.coeff (2 * g - i)) hrec
  · rw [coeff_C_mul, coeff_reciprocalWeilPoly]
    split_ifs with hi
    · simpa only [Nat.sub_sub_self hi] using hcoeff (2 * g - i) (Nat.sub_le _ _)
    · simp [coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < i)]

/-- Every monic $q$-reciprocal polynomial $h$ of genus $g$ has top coefficient $a_{2g} = 1$. -/
theorem IsQReciprocalPoly.coeff_two_mul_eq_one {q : R} {g : ℕ} {h : R[X]}
    (hh : h.IsQReciprocalPoly q g) : h.coeff (2 * g) = 1 :=
  hh.natDegree_eq ▸ hh.monic.leadingCoeff

/-- Every monic $q$-reciprocal polynomial $h$ of genus $g$ has constant term $a_0 = q^g$. -/
theorem IsQReciprocalPoly.coeff_zero_eq_pow {q : R} {g : ℕ} {h : R[X]}
    (hh : h.IsQReciprocalPoly q g) : h.coeff 0 = q ^ g := by
  obtain ⟨_, _, hcoeff⟩ := (isQReciprocalPoly_iff_coeff q g h).mp hh
  simpa only [pow_zero, mul_one, Nat.sub_zero, hh.coeff_two_mul_eq_one] using
    hcoeff 0 (Nat.zero_le (2 * g))

/-- Symmetry reduction: a monic polynomial $h \in R[X]$ of degree $2g$ is monic $q$-reciprocal of
genus $g$ if $a_i q^i = q^g a_{2g-i}$ holds for all $i < g$. -/
theorem isQReciprocalPoly_of_lt_genus (q : R) (g : ℕ) (h : R[X]) (hmon : h.Monic)
    (hdeg : h.natDegree = 2 * g)
    (hpal : ∀ i < g, h.coeff i * q ^ i = q ^ g * h.coeff (2 * g - i)) :
    h.IsQReciprocalPoly q g := by
  rw [isQReciprocalPoly_iff_coeff]
  refine ⟨hmon, hdeg, fun i hi ↦ ?_⟩
  rcases lt_trichotomy i g with hlt | rfl | hgt
  · exact hpal i hlt
  · rw [Nat.two_mul, Nat.add_sub_cancel, mul_comm]
  · have hj := hpal (2 * g - i) (by omega)
    rw [Nat.sub_sub_self hi] at hj
    calc h.coeff i * q ^ i = (q ^ g * h.coeff i) * q ^ (i - g) := by
          rw [mul_comm (q ^ g), mul_assoc, ← pow_add, Nat.add_sub_of_le hgt.le]
      _ = q ^ g * h.coeff (2 * g - i) := by
          rw [← hj, mul_assoc, ← pow_add, show 2 * g - i + (i - g) = g by omega, mul_comm]

/-- If $\mathrm{natDegree}(h) \le 2g$ and $\pi \bar{\pi} = q$, then
$\widetilde{h}_{q, g}(\bar{\pi}) = \bar{\pi}^{2g} h(\pi)$. -/
theorem eval_reciprocalWeilPoly_right (q : R) (g : ℕ) (h : R[X]) (hdeg : h.natDegree ≤ 2 * g)
    {π πBar : R} (hπ : π * πBar = q) :
    (reciprocalWeilPoly q g h).eval πBar = πBar ^ (2 * g) * h.eval π := by
  rw [reciprocalWeilPoly_def, eval_finsetSum]
  simp only [eval_monomial]
  have hterm : ∀ i ∈ Finset.range (2 * g + 1),
      h.coeff (2 * g - i) * q ^ (2 * g - i) * πBar ^ i =
        πBar ^ (2 * g) * (h.coeff (2 * g - i) * π ^ (2 * g - i)) := fun i hi ↦ by
    have hle : i ≤ 2 * g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      h.coeff (2 * g - i) * q ^ (2 * g - i) * πBar ^ i
        = h.coeff (2 * g - i) * π ^ (2 * g - i) * (πBar ^ (2 * g - i) * πBar ^ i) := by
          rw [← hπ]
          ring
      _ = πBar ^ (2 * g) * (h.coeff (2 * g - i) * π ^ (2 * g - i)) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
          ring
  have hrefl := Finset.sum_range_reflect (fun j ↦ h.coeff j * π ^ j) (2 * g + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hrefl,
    eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]

/-- If $\mathrm{natDegree}(h) \le 2g$ and $\pi \bar{\pi} = q$, then
$\widetilde{h}_{q, g}(\pi) = \pi^{2g} h(\bar{\pi})$. -/
theorem eval_reciprocalWeilPoly_left (q : R) (g : ℕ) (h : R[X]) (hdeg : h.natDegree ≤ 2 * g)
    {π πBar : R} (hπ : π * πBar = q) :
    (reciprocalWeilPoly q g h).eval π = π ^ (2 * g) * h.eval πBar :=
  eval_reciprocalWeilPoly_right q g h hdeg (mul_comm π πBar ▸ hπ)

/-- If $h$ is monic $q$-reciprocal of genus $g$ and $\pi \bar{\pi} = q$, then
$q^g h(\bar{\pi}) = \bar{\pi}^{2g} h(\pi)$. -/
theorem IsQReciprocalPoly.pow_mul_eval_right {q : R} {g : ℕ} {h : R[X]}
    (hh : h.IsQReciprocalPoly q g) {π πBar : R} (hπ : π * πBar = q) :
    q ^ g * h.eval πBar = πBar ^ (2 * g) * h.eval π := by
  have heval := eval_reciprocalWeilPoly_right q g h (le_of_eq hh.natDegree_eq) hπ
  rwa [hh.reciprocalWeilPoly_eq, eval_mul, eval_C] at heval

/-- Over a commutative semiring without zero divisors, if $h$ is monic $q$-reciprocal of genus $g$,
$q \ne 0$, $\pi \bar{\pi} = q$, and $h(\pi) = 0$, then $h(\bar{\pi}) = 0$. -/
theorem IsQReciprocalPoly.eval_right_eq_zero_of_eval_left_eq_zero [NoZeroDivisors R]
    {q : R} (hq : q ≠ 0) {g : ℕ} {h : R[X]} (hh : h.IsQReciprocalPoly q g)
    {π πBar : R} (hπ : π * πBar = q) (hroot : h.eval π = 0) : h.eval πBar = 0 := by
  have heq := hh.pow_mul_eval_right hπ
  rw [hroot, mul_zero] at heq
  exact (mul_eq_zero.mp heq).resolve_left (pow_ne_zero g hq)

/-- The product of monic $q$-reciprocal polynomials of genera $g_1$ and $g_2$ is monic
$q$-reciprocal of genus $g_1 + g_2$. -/
theorem IsQReciprocalPoly.mul {q : R} {g₁ g₂ : ℕ} {h₁ h₂ : R[X]}
    (hh₁ : h₁.IsQReciprocalPoly q g₁) (hh₂ : h₂.IsQReciprocalPoly q g₂) :
    (h₁ * h₂).IsQReciprocalPoly q (g₁ + g₂) := by
  refine ⟨hh₁.monic.mul hh₂.monic, ?_, ?_⟩
  · rw [hh₁.monic.natDegree_mul hh₂.monic, hh₁.natDegree_eq, hh₂.natDegree_eq]
    ring
  · rw [reciprocalWeilPoly_mul q (le_of_eq hh₁.natDegree_eq) (le_of_eq hh₂.natDegree_eq),
      hh₁.reciprocalWeilPoly_eq, hh₂.reciprocalWeilPoly_eq, pow_add, C_mul]
    ring

/-- The constant polynomial $1 \in R[X]$ is a monic $q$-reciprocal polynomial of genus $0$. -/
theorem isQReciprocalPoly_one (q : R) : (1 : R[X]).IsQReciprocalPoly q 0 :=
  isQReciprocalPoly_of_lt_genus q 0 1 monic_one natDegree_one fun _ hi ↦
    (Nat.not_lt_zero _ hi).elim

/-- Over a nontrivial commutative semiring $R$, for $g > 0$, $X^{2g} + q^g$ is monic $q$-reciprocal
of genus $g$. -/
theorem isQReciprocalPoly_X_pow_add_C_pow [Nontrivial R] (q : R) {g : ℕ} (hg : 0 < g) :
    (X ^ (2 * g) + C (q ^ g)).IsQReciprocalPoly q g := by
  refine ⟨monic_X_pow_add_C (q ^ g) (by omega), natDegree_X_pow_add_C, ?_⟩
  have h1 : (X ^ (2 * g) + C (q ^ g) : R[X]) = monomial (2 * g) 1 + monomial 0 (q ^ g) := by
    rw [monomial_one_right_eq_X_pow, monomial_zero_left]
  rw [h1, reciprocalWeilPoly_add, reciprocalWeilPoly_monomial q g (le_refl (2 * g)),
    reciprocalWeilPoly_monomial q g (Nat.zero_le (2 * g))]
  simp only [Nat.sub_self, Nat.sub_zero, one_mul, pow_zero, mul_one,
    ← C_mul_X_pow_eq_monomial, map_one]
  have hpow : q ^ (2 * g) = q ^ g * q ^ g := by rw [← pow_add, Nat.two_mul]
  rw [hpow, C_mul]
  ring

/-- Over a nontrivial commutative semiring $R$, $0 \in R[X]$ is never monic $q$-reciprocal of
genus $g$. -/
theorem not_isQReciprocalPoly_zero [Nontrivial R] (q : R) (g : ℕ) :
    ¬ (0 : R[X]).IsQReciprocalPoly q g :=
  fun hh ↦ hh.monic.ne_zero rfl

end CommSemiring

section QuadraticWeilPoly

/-- Canonical quadratic polynomial $X^2 - a X + q \in \mathbb{Z}[X]$ associated to $(q, a)$. -/
noncomputable def quadraticWeilPoly (q : ℕ) (a : ℤ) : ℤ[X] :=
  X ^ 2 - C a * X + C (q : ℤ)

/-- Explicit polynomial expansion $X^2 - a X + q$ of `Polynomial.quadraticWeilPoly`. -/
lemma quadraticWeilPoly_def (q : ℕ) (a : ℤ) :
    quadraticWeilPoly q a = X ^ 2 - C a * X + C (q : ℤ) :=
  rfl

/-- The canonical quadratic Weil polynomial $X^2 - a X + q$ is monic. -/
@[simp]
theorem monic_quadraticWeilPoly (q : ℕ) (a : ℤ) : (quadraticWeilPoly q a).Monic := by
  rw [quadraticWeilPoly_def]
  monicity!

/-- The canonical quadratic Weil polynomial $X^2 - a X + q$ has `natDegree` equal to $2$. -/
@[simp]
theorem natDegree_quadraticWeilPoly (q : ℕ) (a : ℤ) :
    (quadraticWeilPoly q a).natDegree = 2 := by
  rw [quadraticWeilPoly_def]
  compute_degree!

/-- The canonical quadratic Weil polynomial $X^2 - a X + q$ has `degree` equal to $2$. -/
@[simp]
theorem degree_quadraticWeilPoly (q : ℕ) (a : ℤ) :
    (quadraticWeilPoly q a).degree = 2 := by
  rw [degree_eq_natDegree (monic_quadraticWeilPoly q a).ne_zero, natDegree_quadraticWeilPoly]
  rfl

/-- The canonical quadratic Weil polynomial $X^2 - a X + q$ has leading coefficient $1$. -/
@[grind =]
theorem leadingCoeff_quadraticWeilPoly (q : ℕ) (a : ℤ) :
    (quadraticWeilPoly q a).leadingCoeff = 1 :=
  (monic_quadraticWeilPoly q a).leadingCoeff

/-- Quadratic coefficient of `Polynomial.quadraticWeilPoly q a`, equal to $1$. -/
@[simp]
lemma coeff_two_quadraticWeilPoly (q : ℕ) (a : ℤ) :
    (quadraticWeilPoly q a).coeff 2 = 1 := by
  rw [← natDegree_quadraticWeilPoly q a]
  exact (monic_quadraticWeilPoly q a).leadingCoeff

/-- Linear coefficient of `Polynomial.quadraticWeilPoly q a`, equal to $-a$. -/
@[simp]
lemma coeff_one_quadraticWeilPoly (q : ℕ) (a : ℤ) :
    (quadraticWeilPoly q a).coeff 1 = -a := by
  simp [quadraticWeilPoly_def, coeff_X_pow]

/-- Constant coefficient of `Polynomial.quadraticWeilPoly q a`, equal to $q$. -/
@[simp]
lemma coeff_zero_quadraticWeilPoly (q : ℕ) (a : ℤ) :
    (quadraticWeilPoly q a).coeff 0 = ↑q := by
  simp [quadraticWeilPoly_def, coeff_X_pow]

/-- Evaluation of `Polynomial.quadraticWeilPoly` at $x \in \mathbb{Z}$. -/
@[simp]
theorem eval_quadraticWeilPoly (q : ℕ) (a x : ℤ) :
    (quadraticWeilPoly q a).eval x = x ^ 2 - a * x + ↑q := by
  simp [quadraticWeilPoly_def]

/-- Image of `Polynomial.quadraticWeilPoly` under a ring homomorphism $f : \mathbb{Z} \to+* S$. -/
@[simp]
theorem map_quadraticWeilPoly {S : Type*} [Ring S] (f : ℤ →+* S) (q : ℕ) (a : ℤ) :
    (quadraticWeilPoly q a).map f = X ^ 2 - C (f a) * X + C (q : S) := by
  simp [quadraticWeilPoly_def]

/-- Algebra evaluation of `Polynomial.quadraticWeilPoly` in any commutative ring $S$. -/
@[simp, grind =]
theorem aeval_quadraticWeilPoly {S : Type*} [CommRing S] (q : ℕ) (a : ℤ) (z : S) :
    aeval z (quadraticWeilPoly q a) = z ^ 2 - a * z + q := by
  simp [quadraticWeilPoly_def]

/-- For every $q \in \mathbb{N}$ and $a \in \mathbb{Z}$, $X^2 - a X + q \in \mathbb{Z}[X]$ is a
monic $q$-reciprocal polynomial of genus $1$. -/
theorem isQReciprocalPoly_quadraticWeilPoly (q : ℕ) (a : ℤ) :
    (quadraticWeilPoly q a).IsQReciprocalPoly (q : ℤ) 1 := by
  refine isQReciprocalPoly_of_lt_genus (q : ℤ) 1 _ (monic_quadraticWeilPoly q a)
    (natDegree_quadraticWeilPoly q a) fun i hi ↦ ?_
  obtain rfl : i = 0 := by omega
  simp

/-- Every monic $q$-reciprocal integer polynomial $P \in \mathbb{Z}[X]$ of genus $1$ equals
$X^2 + a_1 X + q = \mathrm{quadraticWeilPoly}(q, -a_1)$. -/
theorem IsQReciprocalPoly.eq_quadraticWeilPoly {q : ℕ} {P : ℤ[X]}
    (hrec : P.IsQReciprocalPoly (q : ℤ) 1) :
    P = quadraticWeilPoly q (-P.coeff 1) := by
  ext i
  rcases i with _ | _ | _ | i
  · simpa only [pow_one, coeff_zero_quadraticWeilPoly] using hrec.coeff_zero_eq_pow
  · simp
  · have h2 : P.coeff 2 = 1 := hrec.coeff_two_mul_eq_one
    rw [h2, coeff_two_quadraticWeilPoly]
  · have hd₁ : P.natDegree < i + 3 := by have := hrec.natDegree_eq; omega
    have hd₂ : (quadraticWeilPoly q (-P.coeff 1)).natDegree < i + 3 := by
      rw [natDegree_quadraticWeilPoly]; omega
    rw [coeff_eq_zero_of_natDegree_lt hd₁, coeff_eq_zero_of_natDegree_lt hd₂]

end QuadraticWeilPoly

section FrobeniusProductPolynomials

/-- Product of quadratic reverse Frobenius characteristic polynomials
$\prod_{i \in s} (1 - a_i X + d_i X^2)$ over a finite index set $s$. -/
noncomputable def prodFrobPoly {ι R : Type*} [CommRing R] (s : Finset ι)
    (a d : ι → R) : R[X] :=
  ∏ i ∈ s, (1 - C (a i) * X + C (d i) * X ^ 2)

/-- Explicit finite-product expansion of `Polynomial.prodFrobPoly`. -/
lemma prodFrobPoly_def {ι R : Type*} [CommRing R] (s : Finset ι)
    (a d : ι → R) :
    prodFrobPoly s a d = ∏ i ∈ s, (1 - C (a i) * X + C (d i) * X ^ 2) :=
  rfl

/-- Evaluating `Polynomial.prodFrobPoly` at $X = 0$ yields $1$. -/
@[simp, grind =]
theorem prodFrobPoly_eval_zero {ι R : Type*} [CommRing R] (s : Finset ι)
    (a d : ι → R) :
    (prodFrobPoly s a d).eval 0 = 1 := by
  rw [prodFrobPoly_def, Polynomial.eval_prod]
  exact Finset.prod_eq_one fun _ _ ↦ by simp

/-- Over a nontrivial commutative domain $R$, if $d_i \neq 0$ for every $i \in s$, then
`Polynomial.prodFrobPoly` has degree $2|s|$. -/
theorem natDegree_prodFrobPoly {ι R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    (s : Finset ι) (a d : ι → R) (hd : ∀ i ∈ s, d i ≠ 0) :
    (prodFrobPoly s a d).natDegree = 2 * s.card := by
  have hfactor_deg : ∀ i ∈ s, (1 - C (a i) * X + C (d i) * X ^ 2).natDegree = 2 := by
    intro i hi
    have h_eq : (1 - C (a i) * X + C (d i) * X ^ 2 : R[X]) =
        C (d i) * X ^ 2 + (1 - C (a i) * X) := add_comm _ _
    rw [h_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow 2 (d i) (hd i hi)
    · have hcx : (C (a i) * X : R[X]).natDegree ≤ 1 := by
        calc
          (C (a i) * X : R[X]).natDegree ≤
              (C (a i) : R[X]).natDegree + (X : R[X]).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 1 := by simp
      calc
        (1 - C (a i) * X).natDegree ≤ max (1 : R[X]).natDegree (C (a i) * X).natDegree :=
          Polynomial.natDegree_sub_le _ _
        _ ≤ 1 := by simpa using hcx
        _ < (C (d i) * X ^ 2).natDegree := by
          rw [Polynomial.natDegree_C_mul_X_pow 2 (d i) (hd i hi)]
          omega
  have hfactor_ne : ∀ i ∈ s, (1 - C (a i) * X + C (d i) * X ^ 2 : R[X]) ≠ 0 := by
    intro i hi h0
    have hdeg := hfactor_deg i hi
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  rw [prodFrobPoly_def, Polynomial.natDegree_prod s _ hfactor_ne, Finset.sum_congr rfl hfactor_deg,
    Finset.sum_const, smul_eq_mul, mul_comm]

end FrobeniusProductPolynomials

end ReciprocalPolynomials

section ArchimedeanWeilPolynomials

/-- An integer polynomial $P \in \mathbb{Z}[X]$ is a $q$-Weil polynomial of genus $g$ if $q > 0$,
$P$ is monic $q$-reciprocal of genus $g$, and every complex root $z \in \mathbb{C}$ of $P$
satisfies $|z|^2 = q$. -/
def IsWeilPolynomial (q g : ℕ) (P : ℤ[X]) : Prop :=
  0 < q ∧ P.IsQReciprocalPoly (q : ℤ) g ∧ ∀ z : ℂ, aeval z P = 0 → Complex.normSq z = q

/-- Explicit conjunction characterizing `Polynomial.IsWeilPolynomial`. -/
@[simp, grind =]
lemma isWeilPolynomial_iff (q g : ℕ) (P : ℤ[X]) :
    P.IsWeilPolynomial q g ↔
      0 < q ∧ P.IsQReciprocalPoly (q : ℤ) g ∧ ∀ z : ℂ, aeval z P = 0 → Complex.normSq z = q :=
  Iff.rfl

/-- Characterization of $q$-Weil polynomials via complex polynomial roots of the mapped polynomial
in $\mathbb{C}[X]$. -/
theorem isWeilPolynomial_iff_isRoot (q g : ℕ) (P : ℤ[X]) :
    P.IsWeilPolynomial q g ↔ 0 < q ∧ P.IsQReciprocalPoly (q : ℤ) g ∧
      ∀ z : ℂ, (P.map (algebraMap ℤ ℂ)).IsRoot z → Complex.normSq z = q := by
  simp only [isWeilPolynomial_iff, IsRoot.def, eval_map, aeval_def]

/-- Characterization of $q$-Weil polynomials via the complex norm $\|z\| = \sqrt{q}$. -/
theorem isWeilPolynomial_iff_norm (q g : ℕ) (P : ℤ[X]) :
    P.IsWeilPolynomial q g ↔
      0 < q ∧ P.IsQReciprocalPoly (q : ℤ) g ∧ ∀ z : ℂ, aeval z P = 0 → ‖z‖ = Real.sqrt q := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun z ↦ imp_congr_right
    fun _ ↦ ⟨fun h ↦ by rw [Complex.norm_def, h], fun h ↦ ?_⟩
  rw [Complex.normSq_eq_norm_sq, h, Real.sq_sqrt (Nat.cast_nonneg q)]

namespace IsWeilPolynomial

variable {q g : ℕ} {P : ℤ[X]}

/-- Base-parameter positivity $0 < q$ for a $q$-Weil polynomial. -/
lemma pos (hP : P.IsWeilPolynomial q g) : 0 < q :=
  let ⟨hq, _, _⟩ := hP; hq

/-- Every $q$-Weil polynomial of genus $g$ is a monic $q$-reciprocal polynomial of genus $g$. -/
theorem isQReciprocalPoly (hP : P.IsWeilPolynomial q g) : P.IsQReciprocalPoly (q : ℤ) g :=
  let ⟨_, hr, _⟩ := hP; hr

/-- Every complex root $z \in \mathbb{C}$ of a $q$-Weil polynomial satisfies $|z|^2 = q$. -/
lemma normSq_eq (hP : P.IsWeilPolynomial q g) {z : ℂ} (hz : aeval z P = 0) :
    Complex.normSq z = q :=
  let ⟨_, _, hn⟩ := hP; hn z hz

/-- Every complex root $z \in \mathbb{C}$ of a $q$-Weil polynomial satisfies $\|z\| = \sqrt{q}$. -/
theorem norm_eq_sqrt (hP : P.IsWeilPolynomial q g) {z : ℂ} (hz : aeval z P = 0) :
    ‖z‖ = Real.sqrt q := by
  rw [Complex.norm_def, hP.normSq_eq hz]

/-- Product closure: if $P_1, P_2 \in \mathbb{Z}[X]$ are $q$-Weil polynomials of genera $g_1, g_2$,
then $P_1 P_2$ is a $q$-Weil polynomial of genus $g_1 + g_2$. -/
theorem mul {g₁ g₂ : ℕ} {P₁ P₂ : ℤ[X]} (h₁ : P₁.IsWeilPolynomial q g₁)
    (h₂ : P₂.IsWeilPolynomial q g₂) : (P₁ * P₂).IsWeilPolynomial q (g₁ + g₂) := by
  refine ⟨h₁.pos, h₁.isQReciprocalPoly.mul h₂.isQReciprocalPoly, fun z hz ↦ ?_⟩
  rw [map_mul, mul_eq_zero] at hz
  exact hz.elim h₁.normSq_eq h₂.normSq_eq

end IsWeilPolynomial

/-- Integer discriminant Hasse--Weil bound: every $q$-Weil polynomial $P$ of genus $1$ satisfies
$a_1^2 \le 4q$. -/
theorem IsWeilPolynomial.sq_coeff_one_le_four_mul {q : ℕ} {P : ℤ[X]}
    (hP : P.IsWeilPolynomial q 1) : P.coeff 1 ^ 2 ≤ 4 * (q : ℤ) := by
  have hP_eq := hP.isQReciprocalPoly.eq_quadraticWeilPoly
  set a := P.coeff 1
  by_contra hgt
  push Not at hgt
  have hd_pos : (0 : ℝ) < (a : ℝ) ^ 2 - 4 * (q : ℝ) := by
    have hlt : 4 * (q : ℝ) < (a : ℝ) ^ 2 := by exact_mod_cast hgt
    linarith
  set s := Real.sqrt ((a : ℝ) ^ 2 - 4 * (q : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
  have hs_sq : s ^ 2 = (a : ℝ) ^ 2 - 4 * (q : ℝ) := Real.sq_sqrt hd_pos.le
  set r : ℝ := if 0 ≤ (a : ℝ) then (-(a : ℝ) - s) / 2 else (-(a : ℝ) + s) / 2
  have hr_root : aeval (r : ℂ) P = 0 := by
    rw [hP_eq, aeval_quadraticWeilPoly, Int.cast_neg, neg_mul, sub_neg_eq_add]
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.intCast_re, Complex.intCast_im, Complex.natCast_re, mul_zero, sub_zero,
        Complex.zero_re]
      dsimp only [r]
      split_ifs <;> nlinarith [hs_sq]
    · simp [sq]
  have hnorm := hP.normSq_eq hr_root
  rw [Complex.normSq_ofReal] at hnorm
  dsimp only [r] at hnorm
  split_ifs at hnorm <;> nlinarith [hs_sq, hs_pos]

private lemma sq_le_four_mul_iff_abs_le_two_mul_sqrt (q : ℕ) (a : ℤ) :
    a ^ 2 ≤ 4 * (q : ℤ) ↔ |(a : ℝ)| ≤ 2 * Real.sqrt q := by
  have h2q : (0 : ℝ) ≤ 2 * Real.sqrt q := by positivity
  rw [← sq_le_sq₀ (abs_nonneg _) h2q, sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
  norm_num
  norm_cast

/-- Genus-$1$ Hasse--Weil trace bound: every $q$-Weil polynomial $P$ of genus $1$ satisfies
$|a_1| \le 2\sqrt{q}$. -/
theorem IsWeilPolynomial.abs_coeff_one_le_two_mul_sqrt {q : ℕ} {P : ℤ[X]}
    (hP : P.IsWeilPolynomial q 1) : |(P.coeff 1 : ℝ)| ≤ 2 * Real.sqrt q :=
  (sq_le_four_mul_iff_abs_le_two_mul_sqrt q (P.coeff 1)).mp hP.sq_coeff_one_le_four_mul

/-- Discriminant characterization of genus-$1$ $q$-Weil polynomials: an integer polynomial
$P \in \mathbb{Z}[X]$ is a $q$-Weil polynomial of genus $1$ if and only if $q > 0$, $P$ is monic
$q$-reciprocal of genus $1$, and $a_1^2 \le 4q$. -/
theorem isWeilPolynomial_genus_one_iff {q : ℕ} {P : ℤ[X]} :
    P.IsWeilPolynomial q 1 ↔
      0 < q ∧ P.IsQReciprocalPoly (q : ℤ) 1 ∧ P.coeff 1 ^ 2 ≤ 4 * (q : ℤ) := by
  refine ⟨fun hP ↦ ⟨hP.pos, hP.isQReciprocalPoly, hP.sq_coeff_one_le_four_mul⟩,
    fun ⟨hq, hrec, ha⟩ ↦ ⟨hq, hrec, fun z hz ↦ ?_⟩⟩
  rw [hrec.eq_quadraticWeilPoly, aeval_quadraticWeilPoly, Int.cast_neg, neg_mul, sub_neg_eq_add]
    at hz
  set a := P.coeff 1
  have him : (z ^ 2 + (a : ℂ) * z + (q : ℂ)).im = 0 := by rw [hz, Complex.zero_im]
  have hre : (z ^ 2 + (a : ℂ) * z + (q : ℂ)).re = 0 := by rw [hz, Complex.zero_re]
  simp only [sq, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.natCast_im, zero_mul, add_zero, Complex.add_re, Complex.mul_re,
    Complex.natCast_re, sub_zero] at him hre
  have hfac : z.im * (2 * z.re + (a : ℝ)) = 0 := by linarith
  have ha_real : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast ha
  rw [Complex.normSq_apply]
  rcases mul_eq_zero.mp hfac with hy | hx
  · rw [hy, mul_zero] at hre ⊢
    rw [sub_zero] at hre
    rw [add_zero]
    have hsq : (2 * z.re + (a : ℝ)) ^ 2 + (4 * (q : ℝ) - (a : ℝ) ^ 2) = 0 := by
      linear_combination 4 * hre
    have h2x : 2 * z.re + (a : ℝ) = 0 := by nlinarith [sq_nonneg (2 * z.re + (a : ℝ))]
    linear_combination -hre + z.re * h2x
  · linear_combination -hre + z.re * hx

/-- For any $q \in \mathbb{N}$ and $a \in \mathbb{Z}$, the canonical quadratic polynomial
$X^2 - a X + q$ is a $q$-Weil polynomial of genus $1$ if and only if $0 < q$ and $a^2 \le 4q$. -/
theorem isWeilPolynomial_quadraticWeilPoly_iff (q : ℕ) (a : ℤ) :
    (quadraticWeilPoly q a).IsWeilPolynomial q 1 ↔ 0 < q ∧ a ^ 2 ≤ 4 * (q : ℤ) := by
  rw [isWeilPolynomial_genus_one_iff, coeff_one_quadraticWeilPoly, neg_sq]
  exact ⟨fun ⟨hq, _, ha⟩ ↦ ⟨hq, ha⟩,
    fun ⟨hq, ha⟩ ↦ ⟨hq, isQReciprocalPoly_quadraticWeilPoly q a, ha⟩⟩

/-- For $q > 0$, $1 \in \mathbb{Z}[X]$ is a $q$-Weil polynomial of genus $0$. -/
theorem isWeilPolynomial_one {q : ℕ} (hq : 0 < q) : (1 : ℤ[X]).IsWeilPolynomial q 0 :=
  ⟨hq, isQReciprocalPoly_one (q : ℤ), fun _ hz ↦ by simp at hz⟩

/-- For $q > 0$ and $g > 0$, $X^{2g} + q^g \in \mathbb{Z}[X]$ is a $q$-Weil polynomial of
genus $g$. -/
theorem isWeilPolynomial_X_pow_add_C_pow {q g : ℕ} (hq : 0 < q) (hg : 0 < g) :
    (X ^ (2 * g) + C ((q : ℤ) ^ g)).IsWeilPolynomial q g := by
  refine ⟨hq, isQReciprocalPoly_X_pow_add_C_pow (q : ℤ) hg, fun z hz ↦ ?_⟩
  simp only [map_add, map_pow, aeval_X, map_natCast] at hz
  have hpow : z ^ (2 * g) = -((q : ℂ) ^ g) := eq_neg_of_add_eq_zero_left hz
  have hnsq : (Complex.normSq z) ^ (2 * g) = (q : ℝ) ^ (2 * g) := by
    calc (Complex.normSq z) ^ (2 * g)
        = Complex.normSq (z ^ (2 * g)) := (map_pow Complex.normSq z (2 * g)).symm
      _ = Complex.normSq (-((q : ℂ) ^ g)) := by rw [hpow]
      _ = (q : ℝ) ^ (2 * g) := by rw [Complex.normSq_neg, map_pow, Complex.normSq_natCast]; ring
  exact (pow_left_inj₀ (Complex.normSq_nonneg z) (Nat.cast_nonneg q) (by omega)).mp hnsq

/-- For every $q > 0$ and $g \in \mathbb{N}$, there exists a $q$-Weil polynomial of genus $g$. -/
theorem exists_isWeilPolynomial {q : ℕ} (hq : 0 < q) (g : ℕ) :
    ∃ P : ℤ[X], P.IsWeilPolynomial q g := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact ⟨1, isWeilPolynomial_one hq⟩
  · exact ⟨X ^ (2 * g) + C ((q : ℤ) ^ g),
      isWeilPolynomial_X_pow_add_C_pow hq (Nat.pos_of_ne_zero hg)⟩

/-- Zero is never a $q$-Weil polynomial of genus $g$. -/
theorem not_isWeilPolynomial_zero (q g : ℕ) : ¬ (0 : ℤ[X]).IsWeilPolynomial q g :=
  fun h ↦ not_isQReciprocalPoly_zero (q : ℤ) g h.isQReciprocalPoly

/-- Non-tautology witness: for every $q, g \in \mathbb{N}$, there exists $P \in \mathbb{Z}[X]$ that
is not a $q$-Weil polynomial of genus $g$. -/
theorem exists_not_isWeilPolynomial (q g : ℕ) : ∃ P : ℤ[X], ¬ P.IsWeilPolynomial q g :=
  ⟨0, not_isWeilPolynomial_zero q g⟩

/-- The elliptic curve polynomial $X^2 - X + 2 \in \mathbb{Z}[X]$ is a $2$-Weil polynomial of
genus $1$. -/
theorem isWeilPolynomial_X_sq_sub_X_add_two : (X ^ 2 - X + C 2 : ℤ[X]).IsWeilPolynomial 2 1 := by
  have heq : (X ^ 2 - X + C 2 : ℤ[X]) = quadraticWeilPoly 2 1 := by
    simp [quadraticWeilPoly_def]
  rw [heq, isWeilPolynomial_quadraticWeilPoly_iff]
  decide

/-- The quadratic $X^2 - 2X + 4 \in \mathbb{Z}[X]$ of supersingular elliptic curves over
$\mathbb{F}_4$. -/
noncomputable def supersingularQuadraticMinus : ℤ[X] :=
  quadraticWeilPoly 4 2

/-- Definitional unfolding of `Polynomial.supersingularQuadraticMinus`. -/
lemma supersingularQuadraticMinus_def : supersingularQuadraticMinus = quadraticWeilPoly 4 2 :=
  rfl

/-- Algebra evaluation of `Polynomial.supersingularQuadraticMinus` at $z \in S$. -/
@[simp, grind =]
lemma aeval_supersingularQuadraticMinus {S : Type*} [CommRing S] (z : S) :
    aeval z supersingularQuadraticMinus = z ^ 2 - 2 * z + 4 := by
  simp [supersingularQuadraticMinus_def]

/-- The polynomial $X^2 - 2X + 4$ is a $4$-Weil polynomial of genus $1$. -/
theorem isWeilPolynomial_supersingularQuadraticMinus :
    supersingularQuadraticMinus.IsWeilPolynomial 4 1 := by
  rw [supersingularQuadraticMinus_def, isWeilPolynomial_quadraticWeilPoly_iff]
  decide

/-- The quadratic $X^2 + 2X + 4 \in \mathbb{Z}[X]$ of the quadratic twist over $\mathbb{F}_4$. -/
noncomputable def supersingularQuadraticPlus : ℤ[X] :=
  quadraticWeilPoly 4 (-2)

/-- Definitional unfolding of `Polynomial.supersingularQuadraticPlus`. -/
lemma supersingularQuadraticPlus_def :
    supersingularQuadraticPlus = quadraticWeilPoly 4 (-2) :=
  rfl

/-- Algebra evaluation of `Polynomial.supersingularQuadraticPlus` at $z \in S$. -/
@[simp, grind =]
lemma aeval_supersingularQuadraticPlus {S : Type*} [CommRing S] (z : S) :
    aeval z supersingularQuadraticPlus = z ^ 2 + 2 * z + 4 := by
  simp [supersingularQuadraticPlus_def]

/-- The polynomial $X^2 + 2X + 4$ is a $4$-Weil polynomial of genus $1$. -/
theorem isWeilPolynomial_supersingularQuadraticPlus :
    supersingularQuadraticPlus.IsWeilPolynomial 4 1 := by
  rw [supersingularQuadraticPlus_def, isWeilPolynomial_quadraticWeilPoly_iff]
  decide

/-- The biquadratic $X^4 + 4X^2 + 16 \in \mathbb{Z}[X]$ of supersingular abelian surfaces over
$\mathbb{F}_4$. -/
noncomputable def supersingularBiquadratic : ℤ[X] :=
  X ^ 4 + C 4 * X ^ 2 + C 16

/-- Definitional unfolding of `Polynomial.supersingularBiquadratic`. -/
lemma supersingularBiquadratic_def :
    supersingularBiquadratic = X ^ 4 + C 4 * X ^ 2 + C 16 :=
  rfl

/-- Algebra evaluation of `Polynomial.supersingularBiquadratic` at $z \in S$. -/
@[simp, grind =]
lemma aeval_supersingularBiquadratic {S : Type*} [CommRing S] (z : S) :
    aeval z supersingularBiquadratic = z ^ 4 + 4 * z ^ 2 + 16 := by
  simp [supersingularBiquadratic_def, map_ofNat]

/-- Factorization $X^4 + 4X^2 + 16 = (X^2 - 2X + 4)(X^2 + 2X + 4)$ in $\mathbb{Z}[X]$. -/
theorem supersingularBiquadratic_eq_mul :
    supersingularBiquadratic = supersingularQuadraticMinus * supersingularQuadraticPlus := by
  rw [supersingularBiquadratic_def, supersingularQuadraticMinus_def,
    supersingularQuadraticPlus_def, quadraticWeilPoly_def, quadraticWeilPoly_def]
  simp only [map_ofNat, map_natCast, map_neg]
  ring

/-- The biquadratic $X^4 + 4X^2 + 16$ is a $4$-Weil polynomial of genus $2$. -/
theorem isWeilPolynomial_supersingularBiquadratic :
    supersingularBiquadratic.IsWeilPolynomial 4 2 := by
  rw [supersingularBiquadratic_eq_mul]
  exact isWeilPolynomial_supersingularQuadraticMinus.mul
    isWeilPolynomial_supersingularQuadraticPlus

/-- Separation witness (positive $q$-reciprocal part): $(X - 1)(X - 4) = X^2 - 5X + 4 \in
\mathbb{Z}[X]$ is a monic $4$-reciprocal polynomial of genus $1$. -/
theorem isQReciprocalPoly_X_sub_one_mul_X_sub_four :
    ((X - 1) * (X - 4) : ℤ[X]).IsQReciprocalPoly 4 1 := by
  have heq : ((X - 1) * (X - 4) : ℤ[X]) = quadraticWeilPoly 4 5 := by
    rw [quadraticWeilPoly_def]
    simp only [map_ofNat, map_natCast]
    ring
  rw [heq]
  exact isQReciprocalPoly_quadraticWeilPoly 4 5

/-- Separation witness (negative Weil part): $(X - 1)(X - 4) \in \mathbb{Z}[X]$ is not a $4$-Weil
polynomial of genus $1$ because its complex roots $1$ and $4$ fail $|z|^2 = 4$. -/
theorem not_isWeilPolynomial_X_sub_one_mul_X_sub_four :
    ¬ ((X - 1) * (X - 4) : ℤ[X]).IsWeilPolynomial 4 1 := by
  intro hP
  have hnsq := hP.normSq_eq (z := 1) (by simp)
  norm_num at hnsq

end ArchimedeanWeilPolynomials

end Polynomial
