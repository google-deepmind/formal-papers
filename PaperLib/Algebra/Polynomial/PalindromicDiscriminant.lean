module

public import PaperLib.Algebra.Polynomial.JoukowskyLift
public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Quasipalindromic Polynomials and Palindromic Discriminants

This module develops the algebraic theory of quasipalindromic univariate polynomials, their
odd-degree factorizations and even-degree Joukowsky trace polynomials, odd-hyperelliptic and
degree-`4` discriminant identities, and Dubickas's palindromic discriminant formulas.

## Main declarations

* `Polynomial.IsQuasipalindromic`, `Polynomial.isQuasipalindromic_def`,
  `Polynomial.isQuasipalindromic_iff`, `Polynomial.isQuasipalindromic_one_iff`,
  `Polynomial.isQuasipalindromic_iff_isSelfReciprocal_scale`,
  `Polynomial.IsQuasipalindromic.eval_div_eq`, `Polynomial.IsQuasipalindromic.eval_sq_div_eq`:
  quasipalindromic polynomials, scaling bridges, and evaluation functional equations.
* `Polynomial.IsQuasipalindromic.eval_neg_eq_zero_of_odd`,
  `Polynomial.IsQuasipalindromic.existsUnique_eq_X_add_C_mul_of_odd_of_isRegular`,
  `Polynomial.IsQuasipalindromic.existsUnique_eq_X_add_C_mul_of_odd`: odd-degree root `-c`,
  unique `(X + C c)` factorization, and zero-divisor sharpness over `ZMod 4`.
* `Polynomial.quasipalindromicTrace`, `Polynomial.quasipalindromicTrace_def`,
  `Polynomial.eval_eq_mul_eval_quasipalindromicTrace`, `Polynomial.quasipalindromicTrace_unique`,
  `Polynomial.quasipalindromicTrace_unique_of_infinite`: even-degree quasipalindromic trace
  polynomial, Joukowsky evaluation identity, and uniqueness.
* `Polynomial.discr_map_of_monic`, `Polynomial.discr_mul_of_monic`, `Polynomial.discr_comp_X_sq`,
  `Polynomial.discr_X_mul_comp_X_sq`, `Polynomial.discr_of_degree_eq_four_eq_quarticPolyDisc`:
  base change and multiplicativity of `discr`, even/odd hyperelliptic discriminants, and agreement
  with `quarticPolyDisc` in degree `4`.
* `Polynomial.discr_reciprocalLift`, `Polynomial.discr_X_add_one_mul_reciprocalLift`,
  `Polynomial.two_mul_eval_one_of_X_add_one_mul`, `Polynomial.eval_neg_one_of_X_add_one_mul`,
  `Polynomial.IsSelfReciprocal.discr_of_even_natDegree`: Dubickas's even/odd palindromic
  discriminant formulas and `[Nontrivial]` witnesses over `ℤ` and `ℚ`.

## References

* Mohammed Seddik, *Index, Prime Ideal Factorization in simplest Quartic Fields and counting
  their discriminants*, arXiv:1801.02232 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section QuasipalindromicSemiring

variable {R : Type*} [CommSemiring R] {c : R} {g : ℕ} {h : R[X]}

/-- A polynomial `h : R[X]` over a commutative semiring `R` is *quasipalindromic* of degree `g`
with respect to `c : R` if `h` is monic of natural degree `g` and satisfies
`h.coeff k * c ^ k = h.coeff (g - k) * c ^ (g - k)` for all `k ≤ g`. -/
def IsQuasipalindromic (c : R) (g : ℕ) (h : R[X]) : Prop :=
  h.Monic ∧ h.natDegree = g ∧ ∀ k ≤ g, h.coeff k * c ^ k = h.coeff (g - k) * c ^ (g - k)

/-- Definitional unfolding of `Polynomial.IsQuasipalindromic`. -/
theorem isQuasipalindromic_def (c : R) (g : ℕ) (h : R[X]) :
    h.IsQuasipalindromic c g =
      (h.Monic ∧ h.natDegree = g ∧ ∀ k ≤ g, h.coeff k * c ^ k = h.coeff (g - k) * c ^ (g - k)) :=
  rfl

/-- Characterization of `IsQuasipalindromic` by monicity, degree, and coefficient symmetry. -/
@[simp, grind =] theorem isQuasipalindromic_iff :
    h.IsQuasipalindromic c g ↔
      h.Monic ∧ h.natDegree = g ∧ ∀ k ≤ g, h.coeff k * c ^ k = h.coeff (g - k) * c ^ (g - k) :=
  Iff.rfl

/-- Every quasipalindromic polynomial is monic. -/
theorem IsQuasipalindromic.monic (hh : h.IsQuasipalindromic c g) : h.Monic := hh.1

/-- Every quasipalindromic polynomial of parameter `g` has natural degree `g`. -/
theorem IsQuasipalindromic.natDegree_eq (hh : h.IsQuasipalindromic c g) : h.natDegree = g := hh.2.1

/-- Weighted coefficient symmetry for `h.IsQuasipalindromic c g`. -/
theorem IsQuasipalindromic.coeff_mul_pow (hh : h.IsQuasipalindromic c g) {k : ℕ} (hk : k ≤ g) :
    h.coeff k * c ^ k = h.coeff (g - k) * c ^ (g - k) := hh.2.2 k hk

/-- Constant coefficient `h.coeff 0 = c ^ g` for `h.IsQuasipalindromic c g`. -/
theorem IsQuasipalindromic.coeff_zero_eq_pow (hh : h.IsQuasipalindromic c g) :
    h.coeff 0 = c ^ g := by
  have h0 := hh.coeff_mul_pow (Nat.zero_le g)
  have hcg : h.coeff g = 1 := hh.natDegree_eq ▸ hh.monic.leadingCoeff
  rwa [pow_zero, mul_one, Nat.sub_zero, hcg, one_mul] at h0

/-- Evaluation at zero `h.eval 0 = c ^ g` for `h.IsQuasipalindromic c g`. -/
theorem IsQuasipalindromic.eval_zero_eq_pow (hh : h.IsQuasipalindromic c g) : h.eval 0 = c ^ g := by
  rw [← coeff_zero_eq_eval_zero, hh.coeff_zero_eq_pow]

/-- At scale `c = 1`, `h.IsQuasipalindromic 1 g` is equivalent to monicity, natural degree `g`, and
`h.IsSelfReciprocal`. -/
theorem isQuasipalindromic_one_iff :
    h.IsQuasipalindromic 1 g ↔ h.Monic ∧ h.natDegree = g ∧ h.IsSelfReciprocal := by
  rw [isQuasipalindromic_iff, isSelfReciprocal_iff_coeff]
  refine and_congr_right fun _ ↦ and_congr_right fun hdeg ↦ ?_
  subst hdeg; simp only [one_pow, mul_one]

/-- The unit polynomial `1 : R[X]` is quasipalindromic of degree `0` with respect to any `c : R`. -/
theorem isQuasipalindromic_one_poly (c : R) : (1 : R[X]).IsQuasipalindromic c 0 :=
  ⟨monic_one, natDegree_one, fun k hk ↦ by obtain rfl := Nat.eq_zero_of_le_zero hk; rfl⟩

/-- Over a nontrivial commutative semiring, `X + C c` satisfies `IsQuasipalindromic c 1`. -/
theorem isQuasipalindromic_X_add_C [Nontrivial R] (c : R) : (X + C c).IsQuasipalindromic c 1 := by
  refine ⟨monic_X_add_C c, natDegree_X_add_C c, fun k hk ↦ ?_⟩
  interval_cases k <;> simp [coeff_X, coeff_C]

/-- For `g ≠ 0` over a nontrivial commutative semiring, `X ^ g + C (c ^ g)` is quasipalindromic. -/
theorem isQuasipalindromic_X_pow_add_C_pow [Nontrivial R] (c : R) {g : ℕ} (hg : g ≠ 0) :
    (X ^ g + C (c ^ g)).IsQuasipalindromic c g := by
  refine ⟨monic_X_pow_add_C (c ^ g) hg, natDegree_X_pow_add_C, fun k hk ↦ ?_⟩
  simp only [coeff_add, coeff_X_pow, coeff_C]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hg, Ne.symm hg]
  · rcases eq_or_ne k g with rfl | hkg
    · simp [hg, Ne.symm hg]
    · rw [ite_eq_right hkg, ite_eq_right hk0, ite_eq_right (by omega : g - k ≠ g),
        ite_eq_right (by omega : g - k ≠ 0), zero_add, zero_mul, zero_mul]

/-- Base change into a nontrivial commutative semiring preserves `IsQuasipalindromic`. -/
theorem IsQuasipalindromic.map {S : Type*} [CommSemiring S] [Nontrivial S] (φ : R →+* S)
    (hh : h.IsQuasipalindromic c g) : (h.map φ).IsQuasipalindromic (φ c) g :=
  ⟨hh.monic.map φ, (hh.monic.natDegree_map φ).trans hh.natDegree_eq, fun _ hk ↦ by
    simpa only [coeff_map, ← map_pow, ← map_mul] using congr_arg φ (hh.coeff_mul_pow hk)⟩

private lemma coeff_comp_C_mul_X (c : R) (p : R[X]) (k : ℕ) :
    (p.comp (C c * X)).coeff k = p.coeff k * c ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [add_comp, coeff_add, coeff_add, ihp, ihq, add_mul]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow,
      coeff_monomial]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [Ne.symm hnk]

private lemma natDegree_comp_C_mul_X_le (c : R) (p : R[X]) :
    (p.comp (C c * X)).natDegree ≤ p.natDegree := by
  have hd : (C c * X : R[X]).natDegree ≤ 1 := by simpa [pow_one] using natDegree_C_mul_X_pow_le c 1
  exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hd).trans_eq (Nat.mul_one _))

private lemma reflect_comp_C_mul_X_eq_iff (c : R) (g : ℕ) (p : R[X]) :
    (p.comp (C c * X)).reflect g = p.comp (C c * X) ↔
      ∀ k ≤ g, p.coeff k * c ^ k = p.coeff (g - k) * c ^ (g - k) := by
  refine ⟨fun href k hk ↦ ?_, fun hsym ↦ ?_⟩
  · have hc := congr_arg (fun f ↦ f.coeff (g - k)) href
    rwa [coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hk,
      coeff_comp_C_mul_X, coeff_comp_C_mul_X] at hc
  · ext i
    by_cases hi : i ≤ g
    · rw [coeff_reflect, revAt_le hi, coeff_comp_C_mul_X, coeff_comp_C_mul_X, ← hsym i hi]
    · rw [coeff_reflect, revAt_eq_self_of_lt (not_le.mp hi)]

/-- Over a commutative semiring, `IsQuasipalindromic` is closed under multiplication. -/
theorem IsQuasipalindromic.mul {p q : R[X]} {d : ℕ}
    (hp : p.IsQuasipalindromic c g) (hq : q.IsQuasipalindromic c d) :
    (p * q).IsQuasipalindromic c (g + d) := by
  refine ⟨hp.monic.mul hq.monic, ?_, (reflect_comp_C_mul_X_eq_iff c (g + d) (p * q)).mp ?_⟩
  · rw [hp.monic.natDegree_mul hq.monic, hp.natDegree_eq, hq.natDegree_eq]
  · rw [mul_comp, reflect_mul _ _ (hp.natDegree_eq ▸ natDegree_comp_C_mul_X_le c p)
      (hq.natDegree_eq ▸ natDegree_comp_C_mul_X_le c q),
      (reflect_comp_C_mul_X_eq_iff c g p).mpr hp.2.2,
      (reflect_comp_C_mul_X_eq_iff c d q).mpr hq.2.2]

end QuasipalindromicSemiring

section QuasipalindromicCommRing

variable {R : Type*} [CommRing R] {c : R} {g : ℕ} {h : R[X]}

/-- Over any commutative ring, an odd-degree quasipalindromic polynomial vanishes at `-c`. -/
theorem IsQuasipalindromic.eval_neg_eq_zero_of_odd (hh : h.IsQuasipalindromic c g)
    (hodd : Odd g) : h.eval (-c) = 0 := by
  obtain ⟨k, hk⟩ := hodd
  have hk2 : h.natDegree + 1 = (k + 1) + (k + 1) := by rw [hh.natDegree_eq]; omega
  rw [eval_eq_sum_range, hk2, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun i ↦ h.coeff (k + 1 + i) * (-c) ^ (k + 1 + i)) (k + 1),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hsign : (-1 : R) ^ (g - i) = -((-1 : R) ^ i) := by
    calc (-1 : R) ^ (g - i)
        = (-1 : R) ^ (g - i + i) * (-1 : R) ^ i := by
          rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = -((-1 : R) ^ i) := by
          rw [show g - i + i = 2 * k + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
            pow_one, neg_one_mul]
  rw [show k + 1 + (k + 1 - 1 - i) = g - i by omega, neg_pow c, neg_pow c]
  linear_combination ((-1 : R) ^ i) * (hh.coeff_mul_pow (by omega : i ≤ g)) +
    (h.coeff (g - i) * c ^ (g - i)) * hsign

/-- Over a commutative ring, an odd-degree quasipalindromic polynomial is divisible by `X + C c`. -/
theorem IsQuasipalindromic.X_add_C_dvd_of_odd (hh : h.IsQuasipalindromic c g) (hodd : Odd g) :
    X + C c ∣ h := by
  rw [show (X + C c : R[X]) = X - C (-c) by simp [sub_eq_add_neg], dvd_iff_isRoot]
  exact hh.eval_neg_eq_zero_of_odd hodd

/-- Over any commutative ring, an odd-degree quasipalindromic polynomial has a unique quotient
`h₀ : R[X]` satisfying `h = (X + C c) * h₀`. -/
theorem IsQuasipalindromic.existsUnique_eq_X_add_C_mul_of_odd_commRing
    (hh : h.IsQuasipalindromic c g) (hodd : Odd g) : ∃! h₀ : R[X], h = (X + C c) * h₀ := by
  obtain ⟨h₀, hh₀⟩ := hh.X_add_C_dvd_of_odd hodd
  refine ⟨h₀, hh₀, fun q hq ↦ sub_eq_zero.mp ?_⟩
  apply (isUnit_leadingCoeff_mul_right_eq_zero_iff
    ((monic_X_add_C c).leadingCoeff.symm ▸ isUnit_one)).mp
  rw [mul_sub, ← hq, ← hh₀, sub_self]

/-- Over any commutative ring, when `IsRegular c`, an odd-degree quasipalindromic polynomial factors
uniquely as `h = (X + C c) * h₀` with `h₀.IsQuasipalindromic c (g - 1)`. -/
theorem IsQuasipalindromic.existsUnique_eq_X_add_C_mul_of_odd_of_isRegular
    (hh : h.IsQuasipalindromic c g) (hodd : Odd g) (hc : IsRegular c) :
    ∃! h₀ : R[X], h = (X + C c) * h₀ ∧ h₀.IsQuasipalindromic c (g - 1) := by
  have hne0 : h ≠ 0 := by
    rintro rfl; have hg0 : 0 = g := hh.natDegree_eq; exact Nat.not_odd_zero (hg0 ▸ hodd)
  have : Nontrivial R :=
    (subsingleton_or_nontrivial R).resolve_left fun _ ↦ hne0 (Subsingleton.elim _ _)
  obtain ⟨h₀, hh₀⟩ := hh.X_add_C_dvd_of_odd hodd
  have hmonX : (X + C c).Monic := monic_X_add_C c
  have hdeg_mul : h.natDegree = (X + C c).natDegree + h₀.natDegree := by
    rw [hh₀, hmonX.natDegree_mul' (right_ne_zero_of_mul (hh₀ ▸ hne0))]
  rw [hh.natDegree_eq, natDegree_X_add_C] at hdeg_mul
  have hh₀_deg : h₀.natDegree = g - 1 := by omega
  have hh₀_qp : h₀.IsQuasipalindromic c (g - 1) := by
    refine ⟨hmonX.of_mul_monic_left (hh₀ ▸ hh.monic), hh₀_deg,
      (reflect_comp_C_mul_X_eq_iff c (g - 1) h₀).mp ?_⟩
    set m := g - 1
    have hg_eq : g = m + 1 := by obtain ⟨k, hk⟩ := hodd; omega
    have href_Xc : (C c * X + C c : R[X]).reflect 1 = C c * X + C c := by
      ext i; rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · rcases eq_or_ne i 1 with rfl | hi1
        · simp
        · rw [coeff_reflect, revAt_eq_self_of_lt (by omega)]
    have href_h : (h.comp (C c * X)).reflect (m + 1) = h.comp (C c * X) :=
      hg_eq ▸ (reflect_comp_C_mul_X_eq_iff c g h).mpr hh.2.2
    have hcomp_prod : h.comp (C c * X) = (C c * X + C c) * h₀.comp (C c * X) := by
      rw [hh₀, mul_comp, add_comp, X_comp, C_comp]
    have href_prod :
        (C c * X + C c) * ((h₀.comp (C c * X)).reflect m - h₀.comp (C c * X)) = 0 := by
      rw [mul_sub, ← href_Xc]
      nth_rw 1 [← reflect_mul (C c * X + C c) (h₀.comp (C c * X)) (by compute_degree!)
        (hh₀_deg ▸ natDegree_comp_C_mul_X_le c h₀)]
      rw [← hcomp_prod, add_comm 1 m, href_h, href_Xc, hcomp_prod, sub_self]
    set D := (h₀.comp (C c * X)).reflect m - h₀.comp (C c * X)
    suffices hD : D = 0 from sub_eq_zero.mp hD
    have hmon1 : (X + 1 : R[X]).Monic := by rw [← C_1]; exact monic_X_add_C 1
    have hCcD : C c * D = 0 :=
      (isUnit_leadingCoeff_mul_right_eq_zero_iff (hmon1.leadingCoeff.symm ▸ isUnit_one)).mp
        (by linear_combination href_prod)
    ext j; rw [coeff_zero]; apply hc.left
    have hcj := congr_arg (fun p ↦ p.coeff j) hCcD
    rwa [coeff_C_mul, coeff_zero, ← mul_zero c] at hcj
  refine ⟨h₀, ⟨hh₀, hh₀_qp⟩, fun q ⟨hq_eq, _⟩ ↦ sub_eq_zero.mp ?_⟩
  apply (isUnit_leadingCoeff_mul_right_eq_zero_iff (hmonX.leadingCoeff.symm ▸ isUnit_one)).mp
  rw [mul_sub, ← hq_eq, ← hh₀, sub_self]

/-- Over any commutative ring, when `IsUnit c`, an odd-degree quasipalindromic polynomial factors
uniquely as `h = (X + C c) * h₀` with `h₀.IsQuasipalindromic c (g - 1)`. -/
theorem IsQuasipalindromic.existsUnique_eq_X_add_C_mul_of_odd_of_isUnit
    (hh : h.IsQuasipalindromic c g) (hodd : Odd g) (hc : IsUnit c) :
    ∃! h₀ : R[X], h = (X + C c) * h₀ ∧ h₀.IsQuasipalindromic c (g - 1) :=
  hh.existsUnique_eq_X_add_C_mul_of_odd_of_isRegular hodd hc.isRegular

/-- Over an integral domain, for `c ≠ 0`, an odd-degree quasipalindromic polynomial factors uniquely
as `h = (X + C c) * h₀` with `h₀.IsQuasipalindromic c (g - 1)`. -/
theorem IsQuasipalindromic.existsUnique_eq_X_add_C_mul_of_odd [IsDomain R]
    (hh : h.IsQuasipalindromic c g) (hodd : Odd g) (hc : c ≠ 0) :
    ∃! h₀ : R[X], h = (X + C c) * h₀ ∧ h₀.IsQuasipalindromic c (g - 1) :=
  hh.existsUnique_eq_X_add_C_mul_of_odd_of_isRegular hodd (IsRegular.of_ne_zero hc)

/-- Sharpness witness over `ZMod 4`: for the zero divisor `c = 2`, `X ^ 3 + C 2 * X` satisfies
`IsQuasipalindromic 2 3`, while its unique quotient `X ^ 2 - C 2 * X + C 2` by `X + C 2` fails
`IsQuasipalindromic 2 2`. -/
theorem exists_odd_isQuasipalindromic_quotient_not_isQuasipalindromic :
    ∃ (c : ZMod 4) (h h₀ : (ZMod 4)[X]),
      h.IsQuasipalindromic c 3 ∧ h = (X + C c) * h₀ ∧ ¬ h₀.IsQuasipalindromic c 2 := by
  have : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨2, X ^ 3 + C 2 * X, X ^ 2 - C 2 * X + C 2, ?_, ?_, fun hh₀ ↦ ?_⟩
  · have hdeg : (X ^ 3 + C 2 * X : (ZMod 4)[X]).natDegree = 3 := by compute_degree!
    refine ⟨by rw [Monic, leadingCoeff, hdeg]; simp [coeff_X_pow], hdeg, fun k hk ↦ ?_⟩
    interval_cases k <;> simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X] <;> decide
  · have h4 : (4 : ZMod 4) = 0 := by decide
    calc (X ^ 3 + C 2 * X : (ZMod 4)[X])
        = X ^ 3 + C 2 * X - C (4 : ZMod 4) * X + C (4 : ZMod 4) := by simp [h4]
      _ = (X + C 2) * (X ^ 2 - C 2 * X + C 2) := by simp only [C_ofNat]; ring
  · have hc0 := hh₀.coeff_zero_eq_pow
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc0
    exact absurd hc0 (by decide)

end QuasipalindromicCommRing

section QuasipalindromicField

variable {K : Type*} [Field K] {c : K} {g k : ℕ} {h : K[X]}

/-- Over a field `K` with `c ≠ 0`, if `h.natDegree = g`, then `C (c⁻¹ ^ g) * h.comp (C c * X)` has
natural degree `g`. -/
theorem natDegree_C_inv_pow_mul_comp_C_mul_X (hc : c ≠ 0) (hdeg : h.natDegree = g) :
    (C (c⁻¹ ^ g) * h.comp (C c * X)).natDegree = g := by
  rw [natDegree_C_mul (pow_ne_zero g (inv_ne_zero hc)), natDegree_comp, hdeg,
    natDegree_mul_X (C_ne_zero.mpr hc), natDegree_C, zero_add, mul_one]

/-- Over a field `K` with `c ≠ 0`, if `h` is monic of degree `g`, then
`C (c⁻¹ ^ g) * h.comp (C c * X)` is monic. -/
theorem monic_C_inv_pow_mul_comp_C_mul_X (hc : c ≠ 0) (hmon : h.Monic) (hdeg : h.natDegree = g) :
    (C (c⁻¹ ^ g) * h.comp (C c * X)).Monic := by
  have hcg : h.coeff g = 1 := hdeg ▸ hmon.leadingCoeff
  rw [Monic, leadingCoeff, natDegree_C_inv_pow_mul_comp_C_mul_X hc hdeg, coeff_C_mul,
    coeff_comp_C_mul_X, hcg, one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero g hc)]

/-- Scaling bridge over a field `K` (`c ≠ 0`): `h.IsQuasipalindromic c g` iff `h` is monic of degree
`g` and `C (c⁻¹ ^ g) * h.comp (C c * X)` is self-reciprocal. -/
theorem isQuasipalindromic_iff_isSelfReciprocal_scale (hc : c ≠ 0) :
    h.IsQuasipalindromic c g ↔
      h.Monic ∧ h.natDegree = g ∧ (C (c⁻¹ ^ g) * h.comp (C c * X)).IsSelfReciprocal := by
  rw [isQuasipalindromic_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hdeg ↦ ?_
  rw [isSelfReciprocal_iff_coeff, natDegree_C_inv_pow_mul_comp_C_mul_X hc hdeg]
  refine forall₂_congr fun i _ ↦ ?_
  rw [coeff_C_mul, coeff_C_mul, coeff_comp_C_mul_X, coeff_comp_C_mul_X,
    mul_right_inj' (pow_ne_zero g (inv_ne_zero hc))]

/-- Functional equation `x ^ g * h(c / x) = h(c * x)` over a field `K` at `x ≠ 0`. -/
theorem IsQuasipalindromic.eval_div_eq (hh : h.IsQuasipalindromic c g) {x : K} (hx : x ≠ 0) :
    x ^ g * h.eval (c / x) = h.eval (c * x) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_div, zero_mul, hh.eval_zero_eq_pow]
    rcases eq_or_ne g 0 with rfl | hg <;> simp [zero_pow, *]
  · have hPsr := ((isQuasipalindromic_iff_isSelfReciprocal_scale hc).mp hh).2.2
    have hu := hPsr.pow_mul_eval_unit_inv (Units.mk0 x hx)
    rw [natDegree_C_inv_pow_mul_comp_C_mul_X hc hh.natDegree_eq, Units.val_mk0,
      show (((Units.mk0 x hx)⁻¹ : Kˣ) : K) = x⁻¹ from rfl] at hu
    simp only [eval_mul, eval_C, eval_comp, eval_X, ← div_eq_mul_inv] at hu
    exact mul_left_cancel₀ (pow_ne_zero g (inv_ne_zero hc)) (by linear_combination hu)

/-- Functional equation `x ^ g * h(c ^ 2 / x) = c ^ g * h(x)` over a field `K` at `x ≠ 0`. -/
theorem IsQuasipalindromic.eval_sq_div_eq (hh : h.IsQuasipalindromic c g) {x : K} (hx : x ≠ 0) :
    x ^ g * h.eval (c ^ 2 / x) = c ^ g * h.eval x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rcases eq_or_ne g 0 with rfl | hg
    · obtain rfl := eq_one_of_monic_natDegree_zero hh.monic hh.natDegree_eq; simp
    · rw [zero_pow two_ne_zero, zero_div, zero_pow hg, zero_mul, hh.eval_zero_eq_pow,
        zero_pow hg, mul_zero]
  · have h1 := hh.eval_div_eq (div_ne_zero hx hc)
    rw [div_pow, show c / (x / c) = c ^ 2 / x by field_simp, mul_div_cancel₀ x hc] at h1
    exact mul_right_cancel₀ (inv_ne_zero (pow_ne_zero g hc))
      (calc x ^ g * h.eval (c ^ 2 / x) * (c ^ g)⁻¹
          = x ^ g / c ^ g * h.eval (c ^ 2 / x) := by rw [div_eq_mul_inv]; ring
        _ = h.eval x := h1
        _ = c ^ g * h.eval x * (c ^ g)⁻¹ := by
            rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero g hc), one_mul])

/-- The *quasipalindromic trace polynomial* of `h : K[X]` of even formal degree `2 * k` with
respect to `c : K`. -/
noncomputable def quasipalindromicTrace (c : K) (k : ℕ) (h : K[X]) : K[X] :=
  reciprocalTrace k (C (c⁻¹ ^ (2 * k)) * h.comp (C c * X))

/-- Definitional expansion of `Polynomial.quasipalindromicTrace`. -/
theorem quasipalindromicTrace_def (c : K) (k : ℕ) (h : K[X]) :
    quasipalindromicTrace c k h = reciprocalTrace k (C (c⁻¹ ^ (2 * k)) * h.comp (C c * X)) := rfl

/-- When `c ≠ 0` and `h.IsQuasipalindromic c (2 * k)`, `quasipalindromicTrace c k h` has
degree `k`. -/
theorem natDegree_quasipalindromicTrace (hc : c ≠ 0) (hh : h.IsQuasipalindromic c (2 * k)) :
    (quasipalindromicTrace c k h).natDegree = k :=
  natDegree_reciprocalTrace (natDegree_C_inv_pow_mul_comp_C_mul_X hc hh.natDegree_eq)

/-- For `c ≠ 0` and `h.IsQuasipalindromic c (2 * k)`, `quasipalindromicTrace c k h` is monic. -/
theorem monic_quasipalindromicTrace (hc : c ≠ 0) (hh : h.IsQuasipalindromic c (2 * k)) :
    (quasipalindromicTrace c k h).Monic :=
  monic_reciprocalTrace (monic_C_inv_pow_mul_comp_C_mul_X hc hh.monic hh.natDegree_eq)
    (natDegree_C_inv_pow_mul_comp_C_mul_X hc hh.natDegree_eq)

/-- Polynomial lift identity recovering `h` from `quasipalindromicTrace c k h` (`c ≠ 0`). -/
theorem C_pow_mul_reciprocalLift_quasipalindromicTrace_comp (hc : c ≠ 0)
    (hh : h.IsQuasipalindromic c (2 * k)) :
    C (c ^ (2 * k)) * (reciprocalLift k (quasipalindromicTrace c k h)).comp (C c⁻¹ * X) = h := by
  rw [quasipalindromicTrace_def, reciprocalLift_reciprocalTrace
    (((isQuasipalindromic_iff_isSelfReciprocal_scale hc).mp hh).2.2)
    (natDegree_C_inv_pow_mul_comp_C_mul_X hc hh.natDegree_eq)]
  simp only [mul_comp, C_comp, comp_assoc, X_comp, ← mul_assoc, ← C_mul]
  rw [mul_inv_cancel₀ hc, C_1, one_mul, comp_X, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hc),
    C_1, one_mul]

/-- Joukowsky evaluation identity: for `c ≠ 0`, `h.IsQuasipalindromic c (2 * k)`, and `x ≠ 0`,
`h.eval x = (c * x) ^ k * (quasipalindromicTrace c k h).eval (x / c + c / x)`. -/
theorem eval_eq_mul_eval_quasipalindromicTrace (hc : c ≠ 0)
    (hh : h.IsQuasipalindromic c (2 * k)) {x : K} (hx : x ≠ 0) :
    h.eval x = (c * x) ^ k * (quasipalindromicTrace c k h).eval (x / c + c / x) := by
  conv_lhs => rw [← C_pow_mul_reciprocalLift_quasipalindromicTrace_comp hc hh]
  rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
    eval_reciprocalLift (natDegree_quasipalindromicTrace hc hh).le
      (mul_ne_zero (inv_ne_zero hc) hx),
    show c⁻¹ * x + (c⁻¹ * x)⁻¹ = x / c + c / x by
      rw [mul_inv_rev, inv_inv, div_eq_mul_inv, div_eq_mul_inv, mul_comm c⁻¹ x, mul_comm x⁻¹ c],
    ← mul_assoc]
  congr 1
  rw [two_mul, pow_add, mul_pow, mul_pow, inv_pow, ← mul_assoc, mul_assoc (c ^ k),
    mul_inv_cancel₀ (pow_ne_zero k hc), mul_one]

/-- Uniqueness of `quasipalindromicTrace` from its rescaled Joukowsky lift (`c ≠ 0`). -/
theorem quasipalindromicTrace_unique (hc : c ≠ 0) {Q : K[X]} (hQ_deg : Q.natDegree ≤ k)
    (hQ_lift : C (c ^ (2 * k)) * (reciprocalLift k Q).comp (C c⁻¹ * X) = h) :
    Q = quasipalindromicTrace c k h := by
  have hlift_eq : reciprocalLift k Q = C (c⁻¹ ^ (2 * k)) * h.comp (C c * X) := by
    rw [← hQ_lift]; simp only [mul_comp, C_comp, comp_assoc, X_comp, ← mul_assoc, ← C_mul]
    rw [inv_mul_cancel₀ hc, C_1, one_mul, comp_X, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hc),
      C_1, one_mul]
  rw [quasipalindromicTrace_def, ← hlift_eq, reciprocalTrace_reciprocalLift hQ_deg]

/-- Uniqueness of `quasipalindromicTrace` from its evaluation identity over an infinite field. -/
theorem quasipalindromicTrace_unique_of_infinite [Infinite K] (hc : c ≠ 0)
    (hh : h.IsQuasipalindromic c (2 * k)) {Q : K[X]}
    (hQ_eval : ∀ x : K, x ≠ 0 → h.eval x = (c * x) ^ k * Q.eval (x / c + c / x)) :
    Q = quasipalindromicTrace c k h := by
  classical
  set D := Q - quasipalindromicTrace c k h
  suffices hD : D = 0 from sub_eq_zero.mp hD
  by_contra hD0
  have hmem_roots : ∀ t : K, t ≠ 0 → t + t⁻¹ ∈ D.roots := fun t ht ↦ by
    rw [mem_roots hD0, IsRoot.def, eval_sub, sub_eq_zero]
    have hx : c * t ≠ 0 := mul_ne_zero hc ht
    have h3 := (hQ_eval (c * t) hx).symm.trans (eval_eq_mul_eval_quasipalindromicTrace hc hh hx)
    rw [mul_div_cancel_left₀ t hc, div_mul_eq_div_div, div_self hc, one_div] at h3
    exact mul_left_cancel₀ (pow_ne_zero k (mul_ne_zero hc hx)) h3
  set S : Finset K :=
    insert 0 (D.roots.toFinset.biUnion fun u ↦ (X ^ 2 - C u * X + 1).roots.toFinset)
  obtain ⟨t, htS⟩ := Infinite.exists_notMem_finset S
  have ht0 : t ≠ 0 := fun h0 ↦ htS (h0 ▸ Finset.mem_insert_self 0 _)
  have hquad_ne : (X ^ 2 - C (t + t⁻¹) * X + 1 : K[X]) ≠ 0 := fun hz ↦ by
    have hd : (X ^ 2 - C (t + t⁻¹) * X + 1 : K[X]).natDegree = 2 := by compute_degree!
    rw [hz, natDegree_zero] at hd; omega
  have ht_quad : t ∈ (X ^ 2 - C (t + t⁻¹) * X + 1 : K[X]).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hquad_ne, IsRoot.def]
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_one]
    linear_combination -(mul_inv_cancel₀ ht0)
  exact htS (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨t + t⁻¹, Multiset.mem_toFinset.mpr (hmem_roots t ht0), ht_quad⟩))

end QuasipalindromicField

section OddHyperellipticAndQuarticDiscriminant

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Base change of `Polynomial.discr` along `φ : R →+* S` for monic `f : R[X]`. -/
theorem discr_map_of_monic (φ : R →+* S) {f : R[X]} (hf : f.Monic) :
    (f.map φ).discr = φ f.discr := hf.discr_map φ

/-- Multiplicativity of `Polynomial.discr` for monic `f, g : R[X]`:
`discr (f * g) = discr f * discr g * resultant f g ^ 2`. -/
theorem discr_mul_of_monic {f g : R[X]} (hf : f.Monic) (hg : g.Monic) :
    (f * g).discr = f.discr * g.discr * (f.resultant g) ^ 2 := hf.discr_mul hg

private lemma monic_comp_X_sq {h : R[X]} (hh : h.Monic) : (h.comp (X ^ 2)).Monic := by
  nontriviality R
  exact hh.comp (monic_X_pow 2) (by rw [natDegree_X_pow]; exact two_ne_zero)

private noncomputable def univMonicPoly (n : ℕ) : (MvPolynomial (Fin n) ℤ)[X] :=
  X ^ n + ∑ i : Fin n, C (MvPolynomial.X i) * X ^ (i : ℕ)

private lemma natDegree_sum_univMonicPoly_lt {n : ℕ} (hn : 0 < n) :
    (∑ i : Fin n, C (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) * X ^ (i : ℕ)).natDegree < n := by
  refine (natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_).trans_lt (Nat.sub_one_lt_of_lt hn)
  exact (natDegree_C_mul_X_pow_le (MvPolynomial.X i) (i : ℕ)).trans (Nat.le_sub_one_of_lt i.isLt)

private lemma degree_sum_univMonicPoly_lt (n : ℕ) :
    (∑ i : Fin n, C (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) * X ^ (i : ℕ)).degree <
      (n : WithBot ℕ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (natDegree_sum_univMonicPoly_lt hn))

private lemma monic_univMonicPoly (n : ℕ) : (univMonicPoly n).Monic :=
  monic_X_pow_add (degree_sum_univMonicPoly_lt n)

private lemma natDegree_univMonicPoly (n : ℕ) : (univMonicPoly n).natDegree = n :=
  natDegree_eq_of_degree_eq_some ((degree_add_eq_left_of_degree_lt
    (by rw [degree_X_pow]; exact degree_sum_univMonicPoly_lt n)).trans (degree_X_pow n))

private lemma map_univMonicPoly {n : ℕ} {f : R[X]} (hf : f.Monic) (hdeg : f.natDegree = n) :
    (univMonicPoly n).map (MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i : Fin n ↦ f.coeff i)) =
      f := by
  nontriviality R
  have hmap : (univMonicPoly n).map
      (MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i : Fin n ↦ f.coeff i)) =
      X ^ n + ∑ i : Fin n, C (f.coeff i) * X ^ (i : ℕ) := by
    simp [univMonicPoly, Polynomial.map_sum]
  rw [hmap]; ext k; rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, zero_add, Finset.sum_eq_single ⟨k, hlt⟩]
    · simp [coeff_X_pow]
    · intro j _ hjk
      simp [coeff_X_pow, (show (j : ℕ) ≠ k from fun h ↦ hjk (Fin.ext h)).symm]
    · intro hk_abs; exact (hk_abs (Finset.mem_univ _)).elim
  · rw [ite_eq_left rfl, Finset.sum_eq_zero, add_zero, ← hdeg, coeff_natDegree, hf.leadingCoeff]
    intro j _; simp [coeff_X_pow, j.isLt.ne']
  · rw [ite_eq_right hgt.ne', zero_add, Finset.sum_eq_zero,
      coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)]
    intro j _; simp [coeff_X_pow, (j.isLt.trans hgt).ne']

private lemma exists_algClosed_root_prod_univMonicPoly (n : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (ψ : MvPolynomial (Fin n) ℤ →+* K)
      (r : Fin n → K), Function.Injective ψ ∧
      (univMonicPoly n).map ψ = ∏ i : Fin n, (X - C (r i)) := by
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  let ψ : A →+* K := (algebraMap (FractionRing A) K).comp (algebraMap A (FractionRing A))
  have hψ : Function.Injective ψ :=
    (RingHom.injective (algebraMap (FractionRing A) K)).comp
      (IsFractionRing.injective A (FractionRing A))
  set UK := (univMonicPoly n).map ψ
  have hUK_mon : UK.Monic := (monic_univMonicPoly n).map ψ
  have hUK_deg : UK.natDegree = n := by
    rw [(monic_univMonicPoly n).natDegree_map ψ, natDegree_univMonicPoly]
  obtain ⟨r, hr⟩ := (exists_isRootEnumeration_iff_splits
    (R := K) (f := UK) (L := K) (ι := Fin n) (by simp [hUK_deg])).2
    (by simpa using IsAlgClosed.splits UK)
  refine ⟨K, inferInstance, inferInstance, ψ, r, hψ, ?_⟩
  simpa [hUK_mon.leadingCoeff] using hr.eq_C_mul_prod_X_sub_C (by simp [hUK_deg])

private lemma discr_comp_X_sq_prod_X_sub_C {K : Type*} [Field K] [IsAlgClosed K] {g : ℕ}
    (r : Fin g → K) :
    ((∏ i : Fin g, (X - C (r i))).comp (X ^ 2)).discr =
      (-4 : K) ^ g * (∏ i : Fin g, (X - C (r i))).eval 0 *
        (∏ i : Fin g, (X - C (r i))).discr ^ 2 := by
  induction g with
  | zero =>
    have h1 : (1 : K[X]).discr = 1 := by simpa using discr_C (R := K) 1
    simp [h1]
  | succ g ih =>
    set r' : Fin g → K := fun i ↦ r i.castSucc
    set H : K[X] := ∏ i : Fin g, (X - C (r' i))
    set a := r (Fin.last g)
    have hsplit : (∏ i : Fin (g + 1), (X - C (r i))) = (X - C a) * H := by
      rw [Fin.prod_univ_castSucc, mul_comm]
    have hH_mon : H.Monic := monic_prod_X_sub_C r' Finset.univ
    have hlin_mon : (X - C a : K[X]).Monic := monic_X_sub_C a
    have hquad_eq : (X - C a : K[X]).comp (X ^ 2) = X ^ 2 - C a := by rw [sub_comp, X_comp, C_comp]
    have hquad_mon : (X ^ 2 - C a : K[X]).Monic := monic_X_pow_sub_C a two_ne_zero
    have hquad_discr : (X ^ 2 - C a : K[X]).discr = 4 * a := by rw [discr_X_pow_sub_C]; norm_num
    have hres_lin : (X - C a).resultant H = H.eval a := by
      rw [← hlin_mon.resultant_of_le le_rfl, natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
    obtain ⟨b, hb_root⟩ := IsAlgClosed.exists_root (X ^ 2 - C a : K[X])
      (by rw [degree_X_pow_sub_C (by decide : 0 < 2)]; decide)
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hb_root
    have hquad_fact : (X ^ 2 - C a : K[X]) = (X - C b) * (X - C (-b)) := by
      rw [← hb_root]; simp only [C_neg, C_pow]; ring
    have hres_quad : (X ^ 2 - C a).resultant (H.comp (X ^ 2)) = (H.eval a) ^ 2 := by
      have hd_prod : ((X - C b) * (X - C (-b))).natDegree = 2 := by
        rw [← hquad_fact, natDegree_X_pow_sub_C]
      rw [hquad_fact, ← ((monic_X_sub_C b).mul (monic_X_sub_C (-b))).resultant_of_le le_rfl,
        hd_prod, show (2 : ℕ) = (X - C b).natDegree + (X - C (-b)).natDegree by
          rw [natDegree_X_sub_C, natDegree_X_sub_C],
        resultant_mul_left _ _ _ _ le_rfl, natDegree_X_sub_C, natDegree_X_sub_C,
        resultant_X_sub_C_left _ _ _ le_rfl, resultant_X_sub_C_left _ _ _ le_rfl,
        show (H.comp (X ^ 2)).eval b = H.eval a by rw [eval_comp, eval_pow, eval_X, hb_root],
        show (H.comp (X ^ 2)).eval (-b) = H.eval a by
          rw [eval_comp, eval_pow, eval_X, neg_sq, hb_root], sq]
    rw [hsplit, mul_comp, hquad_eq, hquad_mon.discr_mul (monic_comp_X_sq hH_mon),
      hlin_mon.discr_mul hH_mon, hquad_discr, discr_of_degree_eq_one (degree_X_sub_C a), one_mul,
      hres_lin, hres_quad, ih r', eval_mul, eval_sub, eval_X, eval_C, zero_sub]; ring

/-- Discriminant of `h(X ^ 2)` for monic `h : R[X]` of degree `g`:
`(h.comp (X ^ 2)).discr = (-4) ^ g * h.eval 0 * h.discr ^ 2`. -/
theorem discr_comp_X_sq {g : ℕ} {h : R[X]} (hh : h.Monic) (hdeg : h.natDegree = g) :
    (h.comp (X ^ 2)).discr = (-4 : R) ^ g * h.eval 0 * h.discr ^ 2 := by
  suffices huniv : ∀ n : ℕ, ((univMonicPoly n).comp (X ^ 2)).discr =
      (-4) ^ n * (univMonicPoly n).eval 0 * (univMonicPoly n).discr ^ 2 by
    set φ := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i : Fin g ↦ h.coeff i)
    have hmap : (univMonicPoly g).map φ = h := map_univMonicPoly hh hdeg
    have hcomp_map : ((univMonicPoly g).comp (X ^ 2)).map φ = h.comp (X ^ 2) := by
      rw [Polynomial.map_comp, Polynomial.map_pow, map_X, hmap]
    have hev : φ ((univMonicPoly g).eval 0) = h.eval 0 := by rw [← eval_map_apply, hmap, map_zero]
    rw [← hcomp_map, (monic_comp_X_sq (monic_univMonicPoly g)).discr_map φ, huniv g]
    simp only [map_mul, map_pow, map_neg, map_ofNat, hev, ← (monic_univMonicPoly g).discr_map φ,
      hmap]
  intro n
  obtain ⟨K, _, _, ψ, r, hψ, hUK_prod⟩ := exists_algClosed_root_prod_univMonicPoly n
  apply hψ
  set U := univMonicPoly n
  have hcomp_map : (U.comp (X ^ 2)).map ψ = (U.map ψ).comp (X ^ 2) := by simp [Polynomial.map_comp]
  have hev : ψ (U.eval 0) = (U.map ψ).eval 0 := by rw [← eval_map_apply, map_zero]
  simp only [map_mul, map_pow, map_neg, map_ofNat, hev]
  rw [← (monic_comp_X_sq (monic_univMonicPoly n)).discr_map ψ, hcomp_map,
    ← (monic_univMonicPoly n).discr_map ψ, hUK_prod]
  exact discr_comp_X_sq_prod_X_sub_C r

/-- Odd-hyperelliptic discriminant formula for monic `h : R[X]` of degree `g`:
`(X * h.comp (X ^ 2)).discr = (-4) ^ g * h.eval 0 ^ 3 * h.discr ^ 2`. -/
theorem discr_X_mul_comp_X_sq {g : ℕ} {h : R[X]} (hh : h.Monic) (hdeg : h.natDegree = g) :
    (X * h.comp (X ^ 2)).discr = (-4 : R) ^ g * h.eval 0 ^ 3 * h.discr ^ 2 := by
  nontriviality R
  have hX0 : (X : R[X]) = X - C 0 := by simp
  have hresX : X.resultant (h.comp (X ^ 2)) = h.eval 0 := by
    rw [← monic_X.resultant_of_le le_rfl, natDegree_X]
    have hr := resultant_X_sub_C_left (h.comp (X ^ 2)) (h.comp (X ^ 2)).natDegree (0 : R) le_rfl
    rwa [← hX0, eval_comp, eval_pow, eval_X, zero_pow two_ne_zero] at hr
  rw [monic_X.discr_mul (monic_comp_X_sq hh), discr_of_degree_eq_one degree_X, one_mul,
    discr_comp_X_sq hh hdeg, hresX]; ring

/-- Universal agreement of `Polynomial.discr` and `Polynomial.quarticPolyDisc` in degree `4`. -/
theorem discr_of_degree_eq_four_eq_quarticPolyDisc {f : R[X]} (hf : f.degree = 4) :
    f.discr = f.quarticPolyDisc := by
  have hnat : f.natDegree = 4 := natDegree_eq_of_degree_eq_some hf
  set B := MvPolynomial (Fin 5) ℤ
  set P : B[X] := quarticPoly (MvPolynomial.X 4) (MvPolynomial.X 3) (MvPolynomial.X 2)
    (MvPolynomial.X 1) (MvPolynomial.X 0)
  have ha4_ne : (MvPolynomial.X 4 : B) ≠ 0 := MvPolynomial.X_ne_zero 4
  have hP_deg : P.natDegree = 4 := natDegree_quarticPoly_of_ne_zero ha4_ne _ _ _ _
  let K := AlgebraicClosure (FractionRing B)
  let ψ : B →+* K := (algebraMap (FractionRing B) K).comp (algebraMap B (FractionRing B))
  have hψ_inj : Function.Injective ψ :=
    (RingHom.injective (algebraMap (FractionRing B) K)).comp
      (IsFractionRing.injective B (FractionRing B))
  have hP_eq : P.discr = P.quarticPolyDisc := by
    apply hψ_inj
    have hPK_deg : (P.map ψ).natDegree = 4 := by rw [natDegree_map_eq_of_injective hψ_inj, hP_deg]
    rw [← discr_map_of_natDegree_eq ψ (natDegree_map_eq_of_injective hψ_inj P),
      ← quarticPolyDisc_map ψ P]
    obtain ⟨r₁, r₂, r₃, r₄, _, hPK_prod⟩ :=
      exists_eq_C_mul_prod_four_roots_of_splits hPK_deg (IsAlgClosed.splits (P.map ψ))
    have hc4 : (P.map ψ).coeff 4 ≠ 0 := by
      rw [coeff_map, coeff_quarticPoly_four]; exact (map_ne_zero_iff ψ hψ_inj).mpr ha4_ne
    rw [hPK_prod, quarticPolyDisc_C_mul_prod_X_sub_C]
    have hprod_assoc : C ((P.map ψ).coeff 4) * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) =
        C ((P.map ψ).coeff 4) * (∏ i : Fin 4, (X - C (![r₁, r₂, r₃, r₄] i))) := by
      simp [Fin.prod_univ_four]; ring
    have hd_four : (∏ i : Fin 4, (X - C (![r₁, r₂, r₃, r₄] i))).natDegree = 4 := by simp
    rw [hprod_assoc, TauCeti.discr_C_mul _ hc4, hd_four, discr_prod_X_sub_C_eq_sq]
    congr 2; simp [Fin.prod_univ_succ, Fin.prod_Ioi_succ]; ring
  let φ : B →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    ![f.coeff 0, f.coeff 1, f.coeff 2, f.coeff 3, f.coeff 4]
  have hφX : ∀ i : Fin 5, φ (MvPolynomial.X i) =
      (![f.coeff 0, f.coeff 1, f.coeff 2, f.coeff 3, f.coeff 4] : Fin 5 → R) i :=
    MvPolynomial.eval₂Hom_X' (Int.castRingHom R) _
  have hmapP : P.map φ = f := by
    rw [eq_quarticPoly_of_natDegree_le_four (natDegree_map_le.trans (by rw [hP_deg]))]
    conv_rhs => rw [eq_quarticPoly_of_natDegree_le_four hnat.le]
    simp only [coeff_map, P, coeff_quarticPoly_four, coeff_quarticPoly_three,
      coeff_quarticPoly_two, coeff_quarticPoly_one, coeff_quarticPoly_zero, hφX]; rfl
  rw [← hmapP, discr_map_of_natDegree_eq φ (by rw [hmapP, hnat, hP_deg]), quarticPolyDisc_map φ P,
    hP_eq]

end OddHyperellipticAndQuarticDiscriminant

section DubickasPalindromicDiscriminant

variable {R : Type*} [CommRing R]

private lemma discr_reciprocalLift_prod_X_sub_C {K : Type*} [Field K] [IsAlgClosed K] {k : ℕ}
    (u : Fin k → K) :
    (reciprocalLift k (∏ i : Fin k, (X - C (u i)))).discr =
      (-1 : K) ^ k * (reciprocalLift k (∏ i : Fin k, (X - C (u i)))).eval 1 *
        (reciprocalLift k (∏ i : Fin k, (X - C (u i)))).eval (-1) *
        (∏ i : Fin k, (X - C (u i))).discr ^ 2 := by
  induction k with
  | zero =>
    have h1 : (1 : K[X]).discr = 1 := by simpa using discr_C (R := K) 1
    simp [h1]
  | succ k ih =>
    set u' : Fin k → K := fun i ↦ u i.castSucc
    set Q' : K[X] := ∏ i : Fin k, (X - C (u' i))
    set a := u (Fin.last k)
    have hQ_split : (∏ i : Fin (k + 1), (X - C (u i))) = (X - C a) * Q' := by
      rw [Fin.prod_univ_castSucc, mul_comm]
    have hQ'_deg : Q'.natDegree = k := by simp [Q']
    have hQ'_mon : Q'.Monic := monic_prod_X_sub_C u' Finset.univ
    have hlin_deg : (X - C a : K[X]).natDegree = 1 := natDegree_X_sub_C a
    have hlin_mon : (X - C a : K[X]).Monic := monic_X_sub_C a
    have hlift_lin : reciprocalLift 1 (X - C a) = X ^ 2 - C a * X + 1 := by
      rw [reciprocalLift_one, show (X - C a : K[X]).coeff 1 = 1 by simp [coeff_X],
        show (X - C a : K[X]).coeff 0 = -a by simp [coeff_X, coeff_C], C_1, C_neg]; ring
    have hlift_mul : reciprocalLift (k + 1) ((X - C a) * Q') =
        (X ^ 2 - C a * X + 1) * reciprocalLift k Q' := by
      rw [add_comm k 1, reciprocalLift_mul hlin_deg.le hQ'_deg.le, hlift_lin]
    set P' := reciprocalLift k Q'
    have hquad_mon : (X ^ 2 - C a * X + 1 : K[X]).Monic :=
      hlift_lin ▸ monic_reciprocalLift hlin_mon hlin_deg
    have hquad_discr : (X ^ 2 - C a * X + 1 : K[X]).discr = a ^ 2 - 4 := by
      rw [discr_of_degree_eq_two (by compute_degree! : (X ^ 2 - C a * X + 1 : K[X]).degree = 2),
        show (X ^ 2 - C a * X + 1 : K[X]).coeff 1 = -a by simp [coeff_X_pow, coeff_one],
        show (X ^ 2 - C a * X + 1 : K[X]).coeff 0 = 1 by simp [coeff_X_pow],
        show (X ^ 2 - C a * X + 1 : K[X]).coeff 2 = 1 by simp [coeff_X_pow, coeff_one]]; ring
    obtain ⟨α, hα0, hsum, _⟩ := exists_joukowsky_preimage a
    have hquad_fact : (X ^ 2 - C a * X + 1 : K[X]) = (X - C α) * (X - C α⁻¹) := by
      calc (X ^ 2 - C a * X + 1 : K[X])
          = X ^ 2 - C (α + α⁻¹) * X + C (α * α⁻¹) := by rw [hsum, mul_inv_cancel₀ hα0, C_1]
        _ = (X - C α) * (X - C α⁻¹) := by simp only [C_add, C_mul]; ring
    have hres_quad : (X ^ 2 - C a * X + 1).resultant P' = (Q'.eval a) ^ 2 := by
      have hd2 : ((X - C α) * (X - C α⁻¹)).natDegree = 2 := by
        rw [(monic_X_sub_C α).natDegree_mul (monic_X_sub_C α⁻¹), natDegree_X_sub_C,
          natDegree_X_sub_C]
      rw [hquad_fact, ← ((monic_X_sub_C α).mul (monic_X_sub_C α⁻¹)).resultant_of_le le_rfl,
        hd2, show (2 : ℕ) = (X - C α).natDegree + (X - C α⁻¹).natDegree by
          rw [natDegree_X_sub_C, natDegree_X_sub_C],
        resultant_mul_left _ _ _ _ le_rfl, natDegree_X_sub_C, natDegree_X_sub_C,
        resultant_X_sub_C_left _ _ _ le_rfl, resultant_X_sub_C_left _ _ _ le_rfl,
        eval_reciprocalLift hQ'_deg.le hα0, eval_reciprocalLift hQ'_deg.le (inv_ne_zero hα0),
        inv_inv, add_comm α⁻¹ α, hsum]
      calc (α ^ k * Q'.eval a) * ((α⁻¹) ^ k * Q'.eval a)
          = (α * α⁻¹) ^ k * (Q'.eval a) ^ 2 := by rw [mul_pow]; ring
        _ = (Q'.eval a) ^ 2 := by rw [mul_inv_cancel₀ hα0, one_pow, one_mul]
    have hres_lin : (X - C a).resultant Q' = Q'.eval a := by
      rw [← hlin_mon.resultant_of_le le_rfl, natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
    have hev1 : (X ^ 2 - C a * X + 1 : K[X]).eval 1 = 2 - a := by
      simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_one]; ring
    have hevm1 : (X ^ 2 - C a * X + 1 : K[X]).eval (-1) = 2 + a := by
      simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_one]; ring
    rw [hQ_split, hlift_mul, hquad_mon.discr_mul (monic_reciprocalLift hQ'_mon hQ'_deg),
      hlin_mon.discr_mul hQ'_mon, hquad_discr, discr_of_degree_eq_one (degree_X_sub_C a), one_mul,
      hres_quad, hres_lin, ih u', eval_mul, eval_mul, hev1, hevm1, pow_succ]
    ring

/-- **Dubickas even palindromic discriminant formula**: for monic `Q : R[X]` of degree `k`,
`(reciprocalLift k Q).discr =
  (-1) ^ k * (reciprocalLift k Q).eval 1 * (reciprocalLift k Q).eval (-1) * Q.discr ^ 2`. -/
theorem discr_reciprocalLift {k : ℕ} {Q : R[X]} (hmon : Q.Monic) (hQ : Q.natDegree = k) :
    (reciprocalLift k Q).discr =
      (-1 : R) ^ k * (reciprocalLift k Q).eval 1 * (reciprocalLift k Q).eval (-1) *
        Q.discr ^ 2 := by
  suffices huniv : ∀ n : ℕ, (reciprocalLift n (univMonicPoly n)).discr =
      (-1) ^ n * (reciprocalLift n (univMonicPoly n)).eval 1 *
        (reciprocalLift n (univMonicPoly n)).eval (-1) * (univMonicPoly n).discr ^ 2 by
    set φ := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i : Fin k ↦ Q.coeff i)
    have hmap : (univMonicPoly k).map φ = Q := map_univMonicPoly hmon hQ
    have hlift_map : (reciprocalLift k (univMonicPoly k)).map φ = reciprocalLift k Q := by
      rw [reciprocalLift_map, hmap]
    have hd1 :=
      (monic_reciprocalLift (monic_univMonicPoly k) (natDegree_univMonicPoly k)).discr_map φ
    have hev1 : φ ((reciprocalLift k (univMonicPoly k)).eval 1) = (reciprocalLift k Q).eval 1 := by
      rw [← eval_map_apply, hlift_map, map_one]
    have hevm1 : φ ((reciprocalLift k (univMonicPoly k)).eval (-1)) =
        (reciprocalLift k Q).eval (-1) := by rw [← eval_map_apply, hlift_map, map_neg, map_one]
    conv_lhs => rw [← hlift_map]
    rw [hd1, huniv k]
    simp only [map_mul, map_pow, map_neg, map_one, hev1, hevm1,
      ← (monic_univMonicPoly k).discr_map φ, hmap]
  intro n
  obtain ⟨K, _, _, ψ, u, hψ, hUK_prod⟩ := exists_algClosed_root_prod_univMonicPoly n
  apply hψ
  set U := univMonicPoly n
  have hlift_map : (reciprocalLift n U).map ψ = reciprocalLift n (U.map ψ) :=
    reciprocalLift_map ψ n U
  have hd1 := (monic_reciprocalLift (monic_univMonicPoly n) (natDegree_univMonicPoly n)).discr_map ψ
  have hev1 : ψ ((reciprocalLift n U).eval 1) = (reciprocalLift n (U.map ψ)).eval 1 := by
    rw [← eval_map_apply, hlift_map, map_one]
  have hevm1 : ψ ((reciprocalLift n U).eval (-1)) = (reciprocalLift n (U.map ψ)).eval (-1) := by
    rw [← eval_map_apply, hlift_map, map_neg, map_one]
  simp only [map_mul, map_pow, map_neg, map_one, hev1, hevm1]
  rw [← hd1, hlift_map, ← (monic_univMonicPoly n).discr_map ψ, hUK_prod]
  exact discr_reciprocalLift_prod_X_sub_C u

/-- **Dubickas odd palindromic discriminant formula**: for monic `Q : R[X]` of degree `k` and
`h₀ := reciprocalLift k Q`,
`((X + 1) * h₀).discr = (-1) ^ k * h₀.eval 1 * h₀.eval (-1) ^ 3 * Q.discr ^ 2`. -/
theorem discr_X_add_one_mul_reciprocalLift {k : ℕ} {Q : R[X]} (hmon : Q.Monic)
    (hQ : Q.natDegree = k) :
    ((X + 1) * reciprocalLift k Q).discr =
      (-1 : R) ^ k * (reciprocalLift k Q).eval 1 * (reciprocalLift k Q).eval (-1) ^ 3 *
        Q.discr ^ 2 := by
  nontriviality R
  set h₀ := reciprocalLift k Q
  have hmon1 : (X + 1 : R[X]).Monic := by rw [← C_1]; exact monic_X_add_C 1
  have hdeg1 : (X + 1 : R[X]).degree = 1 := by rw [← C_1]; exact degree_X_add_C 1
  have hndeg1 : (X + 1 : R[X]).natDegree = 1 := by rw [← C_1]; exact natDegree_X_add_C 1
  have hres : (X + 1).resultant h₀ = h₀.eval (-1) := by
    rw [← hmon1.resultant_of_le le_rfl, hndeg1, ← C_1, resultant_X_add_C_left _ _ _ le_rfl]
  rw [hmon1.discr_mul (monic_reciprocalLift hmon hQ), discr_of_degree_eq_one hdeg1, one_mul, hres,
    discr_reciprocalLift hmon hQ]; ring

/-- For `h = (X + 1) * h₀` in `R[X]`, `2 * h₀.eval 1 = h.eval 1`. -/
theorem two_mul_eval_one_of_X_add_one_mul {h h₀ : R[X]} (hh : h = (X + 1) * h₀) :
    2 * h₀.eval 1 = h.eval 1 := by
  rw [hh, eval_mul, eval_add, eval_X, eval_one, one_add_one_eq_two]

/-- For `h = (X + 1) * h₀` in `R[X]`, `h₀.eval (-1) = h.derivative.eval (-1)`. -/
theorem eval_neg_one_of_X_add_one_mul {h h₀ : R[X]} (hh : h = (X + 1) * h₀) :
    h₀.eval (-1) = h.derivative.eval (-1) := by
  rw [hh, derivative_mul, derivative_add, derivative_X, derivative_one, add_zero, one_mul,
    eval_add, eval_mul, eval_add, eval_X, eval_one, neg_add_cancel, zero_mul, add_zero]

/-- Direct even-degree self-reciprocal discriminant formula: for monic self-reciprocal `P : R[X]`
of degree `2 * k`,
`P.discr = (-1) ^ k * P.eval 1 * P.eval (-1) * (reciprocalTrace k P).discr ^ 2`. -/
theorem IsSelfReciprocal.discr_of_even_natDegree {k : ℕ} {P : R[X]} (hP : P.IsSelfReciprocal)
    (hmon : P.Monic) (hdeg : P.natDegree = 2 * k) :
    P.discr = (-1 : R) ^ k * P.eval 1 * P.eval (-1) * (reciprocalTrace k P).discr ^ 2 := by
  have hlift := reciprocalLift_reciprocalTrace hP hdeg
  conv_lhs => rw [← hlift]
  rw [discr_reciprocalLift (monic_reciprocalTrace hmon hdeg) (natDegree_reciprocalTrace hdeg),
    hlift]

end DubickasPalindromicDiscriminant

section NontrivialWitnesses

/-- Positive witness over a nontrivial commutative ring: `X ^ 2 + C c * X + C (c ^ 2)` satisfies
`IsQuasipalindromic c 2`. -/
theorem isQuasipalindromic_quadratic_witness {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
    (X ^ 2 + C c * X + C (c ^ 2)).IsQuasipalindromic c 2 := by
  have hdeg : (X ^ 2 + C c * X + C (c ^ 2) : R[X]).natDegree = 2 := by compute_degree!
  have hmon : (X ^ 2 + C c * X + C (c ^ 2) : R[X]).Monic := by
    rw [Monic, leadingCoeff, hdeg]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  refine ⟨hmon, hdeg, fun k hk ↦ ?_⟩
  interval_cases k <;>
    simp only [Nat.sub_zero, Nat.reduceSub, pow_zero, pow_one, mul_one, coeff_add, coeff_X_pow,
      coeff_C_mul, coeff_X, coeff_C, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat,
      zero_ne_one, (by decide : (2 : ℕ) ≠ 1), zero_add, add_zero, one_mul, mul_zero]

/-- Positive witness over `ℤ`: `X ^ 2 + C 2 * X + C 4` satisfies `IsQuasipalindromic 2 2`. -/
theorem exists_isQuasipalindromic_int : ∃ h : ℤ[X], h.IsQuasipalindromic 2 2 :=
  ⟨X ^ 2 + C 2 * X + C 4, by simpa using isQuasipalindromic_quadratic_witness (2 : ℤ)⟩

/-- Negative witness over `ℤ`: `X ^ 2 + X + 1` fails `IsQuasipalindromic 2 2`. -/
theorem exists_not_isQuasipalindromic_int :
    ∃ h : ℤ[X], h.Monic ∧ h.natDegree = 2 ∧ ¬ h.IsQuasipalindromic 2 2 := by
  refine ⟨X ^ 2 + X + 1, ?_, by compute_degree!, fun hh ↦ ?_⟩
  · rw [Monic, leadingCoeff, (by compute_degree! : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2)]
    simp [coeff_X_pow, coeff_X, coeff_one]
  · have hc0 := hh.coeff_zero_eq_pow
    simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one] at hc0; omega

/-- Positive witness over `ℚ`: `X ^ 2 + C (1 / 2) * X + C (1 / 4)` satisfies
`IsQuasipalindromic (1 / 2) 2` with quasipalindromic trace `X + 1`. -/
theorem exists_isQuasipalindromic_rat_with_trace :
    ∃ h : ℚ[X], h.IsQuasipalindromic (1 / 2) 2 ∧ quasipalindromicTrace (1 / 2) 1 h = X + 1 := by
  set h : ℚ[X] := X ^ 2 + C (1 / 2 : ℚ) * X + C ((1 / 2 : ℚ) ^ 2)
  refine ⟨h, isQuasipalindromic_quadratic_witness (1 / 2 : ℚ), ?_⟩
  rw [quasipalindromicTrace_def, reciprocalTrace_one]
  have hc2 : (C ((1 / 2 : ℚ)⁻¹ ^ (2 * 1)) * h.comp (C (1 / 2) * X)).coeff 2 = 1 := by
    simp only [h, coeff_C_mul, coeff_comp_C_mul_X, coeff_add, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc1 : (C ((1 / 2 : ℚ)⁻¹ ^ (2 * 1)) * h.comp (C (1 / 2) * X)).coeff 1 = 1 := by
    simp only [h, coeff_C_mul, coeff_comp_C_mul_X, coeff_add, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  rw [hc2, hc1, C_1, one_mul]

/-- Negative witness over `ℚ`: `X ^ 2 + X + 1` fails `IsQuasipalindromic (1 / 2) 2`. -/
theorem exists_not_isQuasipalindromic_rat :
    ∃ h : ℚ[X], h.Monic ∧ h.natDegree = 2 ∧ ¬ h.IsQuasipalindromic (1 / 2) 2 := by
  refine ⟨X ^ 2 + X + 1, ?_, by compute_degree!, fun hh ↦ ?_⟩
  · rw [Monic, leadingCoeff, (by compute_degree! : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2)]
    simp [coeff_X_pow, coeff_X, coeff_one]
  · have hc0 := hh.coeff_zero_eq_pow
    simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one] at hc0; norm_num at hc0

/-- Non-vacuity witness over `ℤ` for Dubickas's palindromic discriminant formula: the cyclotomic
quartic `X ^ 4 + X ^ 3 + X ^ 2 + X + 1 = reciprocalLift 2 (X ^ 2 + X - 1)` has `discr = 125`. -/
theorem discr_cyclotomic_five_int :
    (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℤ[X]).discr = 125 := by
  have hQ_deg : (X ^ 2 + X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hQ_deg' : (X ^ 2 + X - 1 : ℤ[X]).degree = 2 := by compute_degree!
  set Q : ℤ[X] := X ^ 2 + X - 1
  have hQ_mon : Q.Monic := by
    rw [Monic, leadingCoeff, hQ_deg]; simp [Q, coeff_X_pow, coeff_X, coeff_one]
  have hc2 : Q.coeff 2 = 1 := by simp [Q, coeff_X_pow, coeff_X, coeff_one]
  have hc1 : Q.coeff 1 = 1 := by simp [Q, coeff_X_pow, coeff_X, coeff_one]
  have hc0 : Q.coeff 0 = -1 := by simp [Q, coeff_X_pow, coeff_X]
  have hlift : reciprocalLift 2 Q = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    rw [reciprocalLift_two, hc2, hc1, hc0]; simp only [C_1, C_neg, C_add, C_mul, C_ofNat]; ring
  have hQ_discr : Q.discr = 5 := by rw [discr_of_degree_eq_two hQ_deg', hc2, hc1, hc0]; norm_num
  rw [← hlift, discr_reciprocalLift hQ_mon hQ_deg, hlift, hQ_discr]
  simp only [eval_add, eval_pow, eval_X, eval_one]; norm_num

end NontrivialWitnesses

end Polynomial
