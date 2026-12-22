module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.FieldTheory.Finite.EulerCriterion
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Quadratic Frobenius Automorphisms, Hermitian Inner Products, and Hermitian Dual Codes

This module develops the finite-field and linear-coding foundations for Hermitian duality over
quadratic finite fields $\mathbb{F}_{q^2}$:

1. **Quadratic Frobenius and norm map on $\mathbb{F}_{q^2}$** (`FiniteField`):
   prime-power extraction from `Nat.card F = q ^ 2` (`one_lt_of_natCard_eq_sq`,
   `ne_zero_of_natCard_eq_sq`, `isPrimePow_of_natCard_eq_sq`), the involutive $q$-power Frobenius
   ring automorphism `qFrobeniusEquiv F q hq` sending $x \mapsto x^q$ (with power-involution and
   additivity corollaries `pow_sq_eq_self_of_natCard_eq_sq` and `add_pow_of_natCard_eq_sq`),
   surjectivity of the norm equation $t^{q+1} = a$ onto $\mathbb{F}_q$
   (`exists_pow_succ_eq_of_pow_eq`, `exists_pow_succ_eq_of_pow_eq_ne_zero`), and exact fiber
   cardinality `natCard_pow_succ_eq_of_ne_zero` ($|\{t \in \mathbb{F}_{q^2} : t^{q+1} = a\}| =
   q + 1$ for $a \in \mathbb{F}_q^\times$).
2. **Hermitian inner product** (`CodingTheory.hermitianInner`):
   sesquilinear pairing $\langle x, y \rangle_H = \sum_i x_i^q y_i$ on `ι → F`, zero/additivity/
   subtraction/negation/scaling laws, conjugate symmetry (`hermitianInner_symm`), fixed-point
   property of self-pairings (`hermitianInner_self_pow_eq`), orthogonality symmetry
   (`hermitianInner_eq_zero_comm`), and the orthogonal line norm expansion
   `hermitianInner_smul_add_self_of_eq_zero`.
3. **Hermitian dual, self-orthogonal, self-dual, and Hermitian LCD linear codes** (`Submodule`):
   `Submodule.hermitianDual`, complete lattice, generator--kernel duality
   (`hermitianDual_range_vecMulLinear`, `range_vecMulLinear_eq_iff_ker_map_eq_hermitianDual`), and
   dimension API (`mem_hermitianDual`, `mem_hermitianDual'`, `hermitianDual_antitone`,
   `hermitianDual_bot`, `hermitianDual_top`, `hermitianDual_sup`, `hermitianDual_inf`,
   `hermitianDual_hermitianDual`, `finrank_add_finrank_hermitianDual`),
   `Submodule.IsHermitianSelfOrthogonal` and `Submodule.IsHermitianSelfDual` with dimension bounds,
   one-dimensional isotropic extension (`isHermitianSelfOrthogonal_sup_span_singleton`),
   `Submodule.IsHermitianLCD` with complementarity and duality invariance, subcode minimum-distance
   monotonicity (`Set.hammingMinDist_le_of_subcode`), repetition-code Hermitian LCD criteria, and
   concrete finite-field witnesses.

## Main declarations

* `FiniteField.one_lt_of_natCard_eq_sq`, `FiniteField.ne_zero_of_natCard_eq_sq`,
  `FiniteField.isPrimePow_of_natCard_eq_sq`: basic arithmetic structure of `q` when
  `Nat.card F = q ^ 2`.
* `FiniteField.qFrobeniusEquiv`, `FiniteField.qFrobeniusEquiv_apply`,
  `FiniteField.qFrobeniusEquiv_involutive`, `FiniteField.qFrobeniusEquiv_symm_eq`,
  `FiniteField.mul_qFrobeniusEquiv_self`, `FiniteField.pow_sq_eq_self_of_natCard_eq_sq`,
  `FiniteField.add_pow_of_natCard_eq_sq`: the involutive $q$-power Frobenius automorphism
  $x \mapsto x^q$ on a finite field of order $q^2$.
* `FiniteField.exists_pow_succ_eq_of_pow_eq`,
  `FiniteField.exists_pow_succ_eq_of_pow_eq_ne_zero`,
  `FiniteField.natCard_pow_succ_eq_of_ne_zero`:
  solvability and fiber cardinality of the norm equation $t^{q+1} = a$ for $a^q = a$.
* `CodingTheory.hermitianInner`, `CodingTheory.hermitianInner_def`,
  `CodingTheory.hermitianInner_zero_left`, `CodingTheory.hermitianInner_zero_right`,
  `CodingTheory.hermitianInner_add_left`, `CodingTheory.hermitianInner_add_right`,
  `CodingTheory.hermitianInner_sub_left`, `CodingTheory.hermitianInner_sub_right`,
  `CodingTheory.hermitianInner_neg_left`, `CodingTheory.hermitianInner_neg_right`,
  `CodingTheory.hermitianInner_smul_left`, `CodingTheory.hermitianInner_smul_right`,
  `CodingTheory.hermitianInner_symm`, `CodingTheory.hermitianInner_self_pow_eq`,
  `CodingTheory.hermitianInner_eq_zero_comm`,
  `CodingTheory.hermitianInner_smul_add_self_of_eq_zero`:
  Hermitian inner product $\sum_i x_i^q y_i$ and its algebraic and symmetry properties.
* `Submodule.hermitianDual`, `Submodule.hermitianDual_def`, `Submodule.mem_hermitianDual`,
  `Submodule.mem_hermitianDual'`, `Submodule.hermitianDual_antitone`,
  `Submodule.hermitianDual_bot`, `Submodule.hermitianDual_top`, `Submodule.hermitianDual_sup`,
  `Submodule.hermitianDual_inf`, `Submodule.hermitianDual_hermitianDual`,
  `Submodule.le_hermitianDual_comm`, `Submodule.hermitianDual_le_hermitianDual_iff`,
  `Submodule.hermitianDual_injective`, `Submodule.finrank_add_finrank_hermitianDual`,
  `Submodule.hermitianDual_range_vecMulLinear`,
  `Submodule.range_vecMulLinear_eq_iff_ker_map_eq_hermitianDual`: Hermitian dual of a linear code
  and its lattice, matrix-kernel, and dimension laws.
* `Submodule.IsHermitianSelfOrthogonal`, `Submodule.IsHermitianSelfDual`,
  `Submodule.isHermitianSelfOrthogonal_def`, `Submodule.isHermitianSelfOrthogonal_iff`,
  `Submodule.isHermitianSelfDual_def`, `Submodule.isHermitianSelfDual_iff`,
  `Submodule.IsHermitianSelfOrthogonal.le_hermitianDual`,
  `Submodule.IsHermitianSelfDual.hermitianDual_eq`,
  `Submodule.IsHermitianSelfDual.isHermitianSelfOrthogonal`,
  `Submodule.IsHermitianSelfOrthogonal.two_mul_finrank_le_card`,
  `Submodule.IsHermitianSelfDual.two_mul_finrank_eq_card`,
  `Submodule.IsHermitianSelfOrthogonal.isHermitianSelfDual_of_card_le_two_mul_finrank`,
  `Submodule.isHermitianSelfDual_iff_isHermitianSelfOrthogonal_and_two_mul_finrank_eq`,
  `Submodule.IsHermitianSelfOrthogonal.mono`, `Submodule.isHermitianSelfOrthogonal_bot`,
  `Submodule.isHermitianSelfOrthogonal_sup_span_singleton`,
  `Submodule.IsHermitianSelfOrthogonal.sup_span_singleton`:
  Hermitian self-orthogonal and self-dual codes and isotropic line extension.
* `Submodule.IsHermitianLCD`, `Submodule.isHermitianLCD_def`,
  `Submodule.isHermitianLCD_iff_inf_eq_bot`, `Submodule.IsHermitianLCD.disjoint`,
  `Submodule.IsHermitianLCD.eq_zero_of_mem_of_mem_hermitianDual`,
  `Submodule.isHermitianLCD_iff`, `Submodule.isHermitianLCD_bot`, `Submodule.isHermitianLCD_top`,
  `Submodule.isHermitianLCD_hermitianDual_iff`, `Submodule.IsHermitianLCD.hermitianDual`,
  `Submodule.isHermitianLCD_iff_sup_hermitianDual_eq_top`,
  `Submodule.IsHermitianLCD.sup_hermitianDual_eq_top`, `Submodule.isHermitianLCD_iff_isCompl`,
  `Submodule.IsHermitianLCD.isCompl`,
  `Submodule.IsHermitianLCD.eq_bot_of_isHermitianSelfOrthogonal`:
  Hermitian linear complementary dual (Hermitian LCD) codes and lattice complementarity.
* `Set.hammingMinDist_le_of_subcode`, `CodingTheory.isHermitianLCD_repetitionCode_iff`,
  `CodingTheory.isHermitianSelfDual_span_one_galoisField_two_two`,
  `CodingTheory.not_isHermitianSelfOrthogonal_span_one_galoisField_three_two`,
  `CodingTheory.isHermitianLCD_repetitionCode_gf4_fin_three`,
  `CodingTheory.not_isHermitianLCD_repetitionCode_gf4_fin_two`:
  subcode distance monotonicity, repetition-code Hermitian LCD criterion, and concrete witnesses.

## References

* Jon-Lark Kim, Hongwei Liu, Jinquan Luo, *How to Expand a Self-orthogonal Code*,
  arXiv:2511.17503 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### Quadratic Frobenius and norm map on $\mathbb{F}_{q^2}$ -/

namespace FiniteField

section QuadraticFrobenius

/-- In a finite field of cardinality `q ^ 2`, one has `1 < q`. -/
theorem one_lt_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) : 1 < q := by
  have hF : 1 < Nat.card F := Finite.one_lt_card
  rw [hq] at hF
  nlinarith

/-- In a finite field of cardinality `q ^ 2`, one has `q ≠ 0`. -/
theorem ne_zero_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) : q ≠ 0 :=
  Nat.ne_zero_of_lt (one_lt_of_natCard_eq_sq hq)

private lemma exists_prime_pow_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) :
    ∃ (p m : ℕ), Nat.Prime p ∧ CharP F p ∧ 0 < m ∧ q = p ^ m ∧ Nat.card F = p ^ (2 * m) := by
  let := Fintype.ofFinite F
  obtain ⟨k, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hcard' : Nat.card F = ringChar F ^ (k : ℕ) := Nat.card_eq_fintype_card.trans hcard
  have hdvd : q ∣ ringChar F ^ (k : ℕ) := ⟨q, by rw [← hcard', hq, sq]⟩
  obtain ⟨m, _, hqm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have h1 := one_lt_of_natCard_eq_sq hq
      simp [hqm] at h1
    · exact hm0
  refine ⟨ringChar F, m, hp, inferInstance, hm0, hqm, ?_⟩
  rw [hq, hqm, ← pow_mul, mul_comm]

/-- In a finite field of cardinality `q ^ 2`, `q` is a prime power. -/
theorem isPrimePow_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) : IsPrimePow q := by
  obtain ⟨p, m, hp, _, hm0, rfl, _⟩ := exists_prime_pow_of_natCard_eq_sq hq
  exact hp.isPrimePow.pow hm0.ne'

/-- The involutive $q$-power Frobenius ring automorphism `x ↦ x ^ q` on a finite field of
cardinality `q ^ 2`. -/
def qFrobeniusEquiv (F : Type*) [Field F] [Finite F] (q : ℕ)
    (hq : Nat.card F = q ^ 2) : F ≃+* F where
  toFun x := x ^ q
  invFun x := x ^ q
  left_inv x := by
    let := Fintype.ofFinite F
    dsimp only
    rw [← pow_mul, ← sq, ← hq, Nat.card_eq_fintype_card, FiniteField.pow_card]
  right_inv x := by
    let := Fintype.ofFinite F
    dsimp only
    rw [← pow_mul, ← sq, ← hq, Nat.card_eq_fintype_card, FiniteField.pow_card]
  map_mul' x y := by exact mul_pow x y q
  map_add' x y := by
    obtain ⟨p, m, hp, hchar, _, rfl, _⟩ := exists_prime_pow_of_natCard_eq_sq hq
    have : Fact p.Prime := ⟨hp⟩
    simpa only [iterateFrobenius_def] using map_add (iterateFrobenius F p m) x y

/-- Applying `qFrobeniusEquiv F q hq` raises an element to the `q`-th power. -/
@[simp]
theorem qFrobeniusEquiv_apply {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (x : F) :
    qFrobeniusEquiv F q hq x = x ^ q := by
  rfl

/-- On a finite field of cardinality `q ^ 2`, `qFrobeniusEquiv F q hq` is an involution. -/
theorem qFrobeniusEquiv_involutive {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) :
    Function.Involutive (qFrobeniusEquiv F q hq) :=
  (qFrobeniusEquiv F q hq).left_inv

/-- The inverse of `qFrobeniusEquiv F q hq` equals itself. -/
@[simp]
theorem qFrobeniusEquiv_symm_eq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) :
    (qFrobeniusEquiv F q hq).symm = qFrobeniusEquiv F q hq := by
  ext _
  rfl

/-- Multiplying `x` by its $q$-Frobenius conjugate yields the norm `x ^ (q + 1)`. -/
theorem mul_qFrobeniusEquiv_self {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (x : F) :
    x * qFrobeniusEquiv F q hq x = x ^ (q + 1) := by
  rw [qFrobeniusEquiv_apply, pow_succ']

/-- In a finite field of cardinality `q ^ 2`, raising to the `q`-th power is an involution. -/
theorem pow_sq_eq_self_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (x : F) : (x ^ q) ^ q = x :=
  qFrobeniusEquiv_involutive hq x

/-- In a finite field of cardinality `q ^ 2`, raising to the `q`-th power is additive. -/
theorem add_pow_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (x y : F) : (x + y) ^ q = x ^ q + y ^ q :=
  (qFrobeniusEquiv F q hq).map_add x y

/-- In a finite field of cardinality `q ^ 2`, every element `a` satisfying `a ^ q = a` is a
`(q + 1)`-st power. -/
theorem exists_pow_succ_eq_of_pow_eq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {a : F} (ha : a ^ q = a) :
    ∃ t : F, t ^ (q + 1) = a := by
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨0, zero_pow (Nat.succ_ne_zero q)⟩
  · have hq1 : 1 < q := one_lt_of_natCard_eq_sq hq
    have hmul : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      zify [hq1.le, show 1 ≤ q ^ 2 by nlinarith]
      ring
    have hdvd : q + 1 ∣ Nat.card F - 1 := ⟨q - 1, by rw [hq, hmul]⟩
    have hdiv : (Nat.card F - 1) / (q + 1) = q - 1 := by
      rw [hq, hmul, Nat.mul_div_cancel_left _ (Nat.succ_pos q)]
    have hapow : a ^ (q - 1) = 1 := by
      have hmul_a : a ^ (q - 1) * a = 1 * a := by
        rw [← pow_succ, Nat.sub_add_cancel hq1.le, ha, one_mul]
      exact mul_right_cancel₀ ha0 hmul_a
    exact (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hdvd ha0).mpr
      (hdiv ▸ hapow)

/-- In a finite field of cardinality `q ^ 2`, every nonzero element `a` satisfying `a ^ q = a` is
the `(q + 1)`-st power of a nonzero element. -/
theorem exists_pow_succ_eq_of_pow_eq_ne_zero {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {a : F} (ha : a ^ q = a) (ha0 : a ≠ 0) :
    ∃ t : F, t ≠ 0 ∧ t ^ (q + 1) = a := by
  obtain ⟨t, ht⟩ := exists_pow_succ_eq_of_pow_eq hq ha
  refine ⟨t, ?_, ht⟩
  rintro rfl
  exact ha0 (by simpa [zero_pow (Nat.succ_ne_zero q)] using ht.symm)

/-- In a finite field of cardinality `q ^ 2`, every nonzero `a` with `a ^ q = a` has exactly
`q + 1` preimages under `t ↦ t ^ (q + 1)`. -/
theorem natCard_pow_succ_eq_of_ne_zero {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {a : F} (ha0 : a ≠ 0) (ha : a ^ q = a) :
    Nat.card {t : F // t ^ (q + 1) = a} = q + 1 := by
  obtain ⟨t₀, ht₀0, ht₀⟩ := exists_pow_succ_eq_of_pow_eq_ne_zero hq ha ha0
  let u₀ : Fˣ := Units.mk0 t₀ ht₀0
  let K := (powMonoidHom (q + 1) : Fˣ →* Fˣ).ker
  have ht_ne : ∀ t : F, t ^ (q + 1) = a → t ≠ 0 := by
    rintro t ht rfl
    exact ha0 (by simpa [zero_pow (Nat.succ_ne_zero q)] using ht.symm)
  let e : {t : F // t ^ (q + 1) = a} ≃ K :=
    { toFun := fun ⟨t, ht⟩ ↦
        ⟨Units.mk0 t (ht_ne t ht) / u₀, by
          rw [MonoidHom.mem_ker, powMonoidHom_apply, div_pow, div_eq_one]
          exact Units.ext (by simp [u₀, ht, ht₀])⟩
      invFun := fun ⟨v, hv⟩ ↦
        ⟨((v * u₀ : Fˣ) : F), by
          rw [MonoidHom.mem_ker, powMonoidHom_apply] at hv
          have hpow : (v * u₀) ^ (q + 1) = u₀ ^ (q + 1) := by
            rw [mul_pow, hv, one_mul]
          simpa [u₀, ht₀] using congrArg Units.val hpow⟩
      left_inv := fun ⟨t, ht⟩ ↦ Subtype.ext (by simp [u₀])
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (Units.ext (by simp [u₀])) }
  have hq1 : 1 < q := one_lt_of_natCard_eq_sq hq
  have hmul : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [hq1.le, show 1 ≤ q ^ 2 by nlinarith]
    ring
  have hdvd : q + 1 ∣ Nat.card Fˣ := by
    rw [Nat.card_units, hq, hmul]
    exact ⟨q - 1, rfl⟩
  rw [Nat.card_congr e, IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hdvd]

end QuadraticFrobenius

end FiniteField

/-! ### Hermitian inner product on coordinate spaces -/

namespace CodingTheory

section HermitianInner

/-- The Hermitian inner product `∑ i, (x i) ^ q * y i` on a finite coordinate space `ι → F`. -/
def hermitianInner {F ι : Type*} [CommSemiring F] [Fintype ι] (q : ℕ) (x y : ι → F) : F :=
  ∑ i, (x i) ^ q * y i

/-- Definitional formula for `CodingTheory.hermitianInner`. -/
theorem hermitianInner_def {F ι : Type*} [CommSemiring F] [Fintype ι] (q : ℕ)
    (x y : ι → F) :
    hermitianInner q x y = ∑ i, (x i) ^ q * y i := by
  rfl

/-- Over a finite field of order `q ^ 2`, the Hermitian inner product with `0` on the left is `0`.
-/
@[simp]
theorem hermitianInner_zero_left {F ι : Type*} [Field F] [Finite F] [Fintype ι] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (y : ι → F) :
    hermitianInner q 0 y = 0 := by
  have hq0 : q ≠ 0 := FiniteField.ne_zero_of_natCard_eq_sq hq
  simp [hermitianInner_def, zero_pow hq0]

/-- The Hermitian inner product with `0` on the right is `0`. -/
@[simp]
theorem hermitianInner_zero_right {F ι : Type*} [CommSemiring F] [Fintype ι] (q : ℕ)
    (x : ι → F) :
    hermitianInner q x 0 = 0 := by
  simp [hermitianInner_def]

/-- Over a finite field of order `q ^ 2`, `hermitianInner` is additive in the left argument. -/
theorem hermitianInner_add_left {F ι : Type*} [Field F] [Finite F] [Fintype ι] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (x y z : ι → F) :
    hermitianInner q (x + y) z = hermitianInner q x z + hermitianInner q y z := by
  let σ := FiniteField.qFrobeniusEquiv F q hq
  simp only [hermitianInner_def, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadd : (x i + y i) ^ q = (x i) ^ q + (y i) ^ q := map_add σ (x i) (y i)
  rw [hadd, add_mul]

/-- `hermitianInner` is additive in the right argument. -/
theorem hermitianInner_add_right {F ι : Type*} [CommSemiring F] [Fintype ι] (q : ℕ)
    (x y z : ι → F) :
    hermitianInner q x (y + z) = hermitianInner q x y + hermitianInner q x z := by
  simp only [hermitianInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Over a finite field of order `q ^ 2`, `hermitianInner` preserves subtraction in the left
argument. -/
theorem hermitianInner_sub_left {F ι : Type*} [Field F] [Finite F] [Fintype ι] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (x y z : ι → F) :
    hermitianInner q (x - y) z = hermitianInner q x z - hermitianInner q y z := by
  let σ := FiniteField.qFrobeniusEquiv F q hq
  simp only [hermitianInner_def, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : (x i - y i) ^ q = (x i) ^ q - (y i) ^ q := map_sub σ (x i) (y i)
  rw [hsub, sub_mul]

/-- `hermitianInner` preserves subtraction in the right argument. -/
theorem hermitianInner_sub_right {F ι : Type*} [CommRing F] [Fintype ι] (q : ℕ)
    (x y z : ι → F) :
    hermitianInner q x (y - z) = hermitianInner q x y - hermitianInner q x z := by
  simp only [hermitianInner_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Over a finite field of order `q ^ 2`, `hermitianInner` preserves negation in the left
argument. -/
theorem hermitianInner_neg_left {F ι : Type*} [Field F] [Finite F] [Fintype ι] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (x y : ι → F) :
    hermitianInner q (-x) y = -hermitianInner q x y := by
  let σ := FiniteField.qFrobeniusEquiv F q hq
  simp only [hermitianInner_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : (-x i) ^ q = -((x i) ^ q) := map_neg σ (x i)
  rw [hneg, neg_mul]

/-- `hermitianInner` preserves negation in the right argument. -/
theorem hermitianInner_neg_right {F ι : Type*} [CommRing F] [Fintype ι] (q : ℕ)
    (x y : ι → F) :
    hermitianInner q x (-y) = -hermitianInner q x y := by
  simp only [hermitianInner_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Scaling the left argument of `hermitianInner q` scales the inner product by `c ^ q`. -/
theorem hermitianInner_smul_left {F ι : Type*} [CommSemiring F] [Fintype ι] (q : ℕ)
    (c : F) (x y : ι → F) :
    hermitianInner q (c • x) y = c ^ q * hermitianInner q x y := by
  simp only [hermitianInner_def, Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc, Finset.mul_sum]

/-- Scaling the right argument of `hermitianInner q` scales the inner product by `c`. -/
@[simp]
theorem hermitianInner_smul_right {F ι : Type*} [CommSemiring F] [Fintype ι] (q : ℕ)
    (c : F) (x y : ι → F) :
    hermitianInner q x (c • y) = c * hermitianInner q x y := by
  simp only [hermitianInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Over a finite field of cardinality `q ^ 2`, swapping the arguments of `hermitianInner q`
applies the $q$-Frobenius automorphism `x ↦ x ^ q`. -/
theorem hermitianInner_symm {F ι : Type*} [Field F] [Finite F] [Fintype ι] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (x y : ι → F) :
    hermitianInner q y x = (hermitianInner q x y) ^ q := by
  let σ := FiniteField.qFrobeniusEquiv F q hq
  change hermitianInner q y x = σ (hermitianInner q x y)
  rw [hermitianInner_def, hermitianInner_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, ← FiniteField.qFrobeniusEquiv_apply hq (x i),
    FiniteField.qFrobeniusEquiv_involutive hq (x i),
    FiniteField.qFrobeniusEquiv_apply hq (y i), mul_comm]

/-- Over a finite field of cardinality `q ^ 2`, the self-pairing `hermitianInner q x x` lies in
the fixed field of `x ↦ x ^ q`. -/
theorem hermitianInner_self_pow_eq {F ι : Type*} [Field F] [Finite F] [Fintype ι] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (x : ι → F) :
    (hermitianInner q x x) ^ q = hermitianInner q x x :=
  (hermitianInner_symm hq x x).symm

/-- Over a finite field of cardinality `q ^ 2`, Hermitian orthogonality is symmetric. -/
theorem hermitianInner_eq_zero_comm {F ι : Type*} [Field F] [Finite F] [Fintype ι] {q : ℕ}
    (hq : Nat.card F = q ^ 2) (x y : ι → F) :
    hermitianInner q x y = 0 ↔ hermitianInner q y x = 0 := by
  constructor <;> intro h
  · rw [hermitianInner_symm hq, h]
    exact map_zero (FiniteField.qFrobeniusEquiv F q hq)
  · rw [hermitianInner_symm hq] at h
    exact (pow_eq_zero_iff (FiniteField.ne_zero_of_natCard_eq_sq hq)).mp h

/-- Norm expansion along an orthogonal pair `γ₁, γ₂`: when `hermitianInner q γ₁ γ₂ = 0`,
`hermitianInner q (t • γ₁ + γ₂) (t • γ₁ + γ₂)` equals
`hermitianInner q γ₁ γ₁ * t ^ (q + 1) + hermitianInner q γ₂ γ₂`. -/
theorem hermitianInner_smul_add_self_of_eq_zero {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {γ₁ γ₂ : ι → F} (h : hermitianInner q γ₁ γ₂ = 0) (t : F) :
    hermitianInner q (t • γ₁ + γ₂) (t • γ₁ + γ₂) =
      hermitianInner q γ₁ γ₁ * t ^ (q + 1) + hermitianInner q γ₂ γ₂ := by
  have h21 : hermitianInner q γ₂ γ₁ = 0 := (hermitianInner_eq_zero_comm hq γ₁ γ₂).mp h
  rw [hermitianInner_add_left hq, hermitianInner_add_right, hermitianInner_add_right,
    hermitianInner_smul_left, hermitianInner_smul_left,
    hermitianInner_smul_right, hermitianInner_smul_right, h, h21]
  simp only [mul_zero, add_zero, zero_add]
  ring

end HermitianInner

end CodingTheory

/-! ### Hermitian dual, self-orthogonal, and self-dual linear codes -/

namespace Submodule

section HermitianDual

variable {F ι : Type*} [Field F] [Finite F] [Fintype ι]

/-- The Hermitian dual of a linear code over a finite field of order `q ^ 2`, defined as the
Galois dual with respect to the involutive $q$-power Frobenius automorphism `x ↦ x ^ q`. -/
noncomputable def hermitianDual (q : ℕ) (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) : Submodule F (ι → F) :=
  (FiniteField.qFrobeniusEquiv F q hq).galoisDual C

/-- Definitional characterization of `Submodule.hermitianDual` via `RingEquiv.galoisDual`. -/
theorem hermitianDual_def {q : ℕ} (hq : Nat.card F = q ^ 2) (C : Submodule F (ι → F)) :
    hermitianDual q hq C = (FiniteField.qFrobeniusEquiv F q hq).galoisDual C := by
  rfl

/-- Membership in the Hermitian dual means being Hermitian orthogonal to every codeword. -/
@[simp]
theorem mem_hermitianDual {q : ℕ} (hq : Nat.card F = q ^ 2) {C : Submodule F (ι → F)}
    {y : ι → F} :
    y ∈ hermitianDual q hq C ↔ ∀ x ∈ C, CodingTheory.hermitianInner q y x = 0 := by
  rw [hermitianDual_def, RingEquiv.mem_galoisDual]
  refine forall₂_congr fun x _ ↦ ?_
  simp [CodingTheory.hermitianInner_def, mul_comm]

/-- Membership in the Hermitian dual with the codeword in the first argument. -/
theorem mem_hermitianDual' {q : ℕ} (hq : Nat.card F = q ^ 2) {C : Submodule F (ι → F)}
    {y : ι → F} :
    y ∈ hermitianDual q hq C ↔ ∀ x ∈ C, CodingTheory.hermitianInner q x y = 0 := by
  rw [mem_hermitianDual]
  exact forall₂_congr fun x _ ↦ CodingTheory.hermitianInner_eq_zero_comm hq y x

/-- Hermitian duality reverses inclusion. -/
theorem hermitianDual_antitone {q : ℕ} (hq : Nat.card F = q ^ 2) :
    Antitone (hermitianDual (ι := ι) q hq) :=
  RingEquiv.galoisDual_antitone _

/-- The Hermitian dual of the zero code is the ambient word space. -/
@[simp]
theorem hermitianDual_bot {q : ℕ} (hq : Nat.card F = q ^ 2) :
    hermitianDual q hq (⊥ : Submodule F (ι → F)) = ⊤ :=
  RingEquiv.galoisDual_bot _

/-- The Hermitian dual of the ambient word space is the zero code. -/
@[simp]
theorem hermitianDual_top {q : ℕ} (hq : Nat.card F = q ^ 2) :
    hermitianDual q hq (⊤ : Submodule F (ι → F)) = ⊥ :=
  RingEquiv.galoisDual_top _

/-- The Hermitian dual of a sum is the intersection of the Hermitian duals. -/
@[simp]
theorem hermitianDual_sup {q : ℕ} (hq : Nat.card F = q ^ 2) (C D : Submodule F (ι → F)) :
    hermitianDual q hq (C ⊔ D) = hermitianDual q hq C ⊓ hermitianDual q hq D :=
  RingEquiv.galoisDual_sup _ C D

/-- The Hermitian dual of an intersection is the sum of the Hermitian duals. -/
@[simp]
theorem hermitianDual_inf {q : ℕ} (hq : Nat.card F = q ^ 2) (C D : Submodule F (ι → F)) :
    hermitianDual q hq (C ⊓ D) = hermitianDual q hq C ⊔ hermitianDual q hq D :=
  RingEquiv.galoisDual_inf _ C D

/-- Taking the Hermitian dual twice recovers the original linear code. -/
@[simp]
theorem hermitianDual_hermitianDual {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    hermitianDual q hq (hermitianDual q hq C) = C :=
  RingEquiv.galoisDual_galoisDual _ (FiniteField.qFrobeniusEquiv_involutive hq) C

/-- Hermitian orthogonality between two linear codes is symmetric. -/
theorem le_hermitianDual_comm {q : ℕ} (hq : Nat.card F = q ^ 2)
    {C D : Submodule F (ι → F)} :
    C ≤ hermitianDual q hq D ↔ D ≤ hermitianDual q hq C := by
  simp only [le_iff_mem_imp_mem, mem_hermitianDual]
  exact ⟨fun h y hy x hx ↦ (CodingTheory.hermitianInner_eq_zero_comm hq y x).mpr (h hx y hy),
    fun h x hx y hy ↦ (CodingTheory.hermitianInner_eq_zero_comm hq x y).mpr (h hy x hx)⟩

/-- Inclusion of Hermitian duals reverses inclusion of the underlying codes. -/
theorem hermitianDual_le_hermitianDual_iff {q : ℕ} (hq : Nat.card F = q ^ 2)
    {C D : Submodule F (ι → F)} :
    hermitianDual q hq C ≤ hermitianDual q hq D ↔ D ≤ C :=
  ⟨fun h ↦ by simpa only [hermitianDual_hermitianDual] using hermitianDual_antitone hq h,
    fun h ↦ hermitianDual_antitone hq h⟩

/-- Two linear codes have the same Hermitian dual if and only if they are equal. -/
theorem hermitianDual_injective {q : ℕ} (hq : Nat.card F = q ^ 2) :
    Function.Injective (hermitianDual (ι := ι) q hq) := by
  intro C D h
  simpa only [hermitianDual_hermitianDual] using congrArg (hermitianDual q hq) h

/-- The dimensions of a linear code and its Hermitian dual sum to the block length. -/
theorem finrank_add_finrank_hermitianDual {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    Module.finrank F C + Module.finrank F (hermitianDual q hq C) = Fintype.card ι :=
  RingEquiv.finrank_add_finrank_galoisDual _ C

/-- The Hermitian dual of the row space of `G` is the kernel of
`G.map (FiniteField.qFrobeniusEquiv F q hq)`. -/
theorem hermitianDual_range_vecMulLinear {q : ℕ} (hq : Nat.card F = q ^ 2)
    {ρ : Type*} [Fintype ρ] (G : Matrix ρ ι F) :
    hermitianDual q hq (LinearMap.range G.vecMulLinear) =
      LinearMap.ker (G.map (FiniteField.qFrobeniusEquiv F q hq)).mulVecLin := by
  rw [hermitianDual_def]
  exact RingEquiv.galoisDual_range_vecMulLinear_of_involutive _
    (FiniteField.qFrobeniusEquiv_involutive hq) G

/-- A matrix `G` generates `C` exactly when its entrywise `q`-power conjugate checks
`hermitianDual q hq C`. -/
theorem range_vecMulLinear_eq_iff_ker_map_eq_hermitianDual {q : ℕ}
    (hq : Nat.card F = q ^ 2) {ρ : Type*} [Fintype ρ] (G : Matrix ρ ι F)
    (C : Submodule F (ι → F)) :
    LinearMap.range G.vecMulLinear = C ↔
      LinearMap.ker (G.map (FiniteField.qFrobeniusEquiv F q hq)).mulVecLin =
        hermitianDual q hq C := by
  rw [hermitianDual_def]
  exact RingEquiv.range_vecMulLinear_eq_iff_ker_map_eq_galoisDual_of_involutive _
    (FiniteField.qFrobeniusEquiv_involutive hq) G C

/-- A linear code is *Hermitian self-orthogonal* when it is contained in its Hermitian dual. -/
def IsHermitianSelfOrthogonal (q : ℕ) (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) : Prop :=
  C ≤ hermitianDual q hq C

/-- A linear code is *Hermitian self-dual* when it equals its Hermitian dual. -/
def IsHermitianSelfDual (q : ℕ) (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) : Prop :=
  C = hermitianDual q hq C

/-- Definitional characterization of `Submodule.IsHermitianSelfOrthogonal`. -/
theorem isHermitianSelfOrthogonal_def {q : ℕ} (hq : Nat.card F = q ^ 2)
    {C : Submodule F (ι → F)} :
    IsHermitianSelfOrthogonal q hq C ↔ C ≤ hermitianDual q hq C := by
  rfl

/-- A linear code is Hermitian self-orthogonal if and only if any two of its codewords have zero
Hermitian inner product. -/
theorem isHermitianSelfOrthogonal_iff {q : ℕ} (hq : Nat.card F = q ^ 2)
    {C : Submodule F (ι → F)} :
    IsHermitianSelfOrthogonal q hq C ↔
      ∀ x ∈ C, ∀ y ∈ C, CodingTheory.hermitianInner q x y = 0 := by
  rw [isHermitianSelfOrthogonal_def]
  constructor
  · intro h x hx y hy
    exact (mem_hermitianDual' hq).mp (h hy) x hx
  · intro h y hy
    exact (mem_hermitianDual' hq).mpr fun x hx ↦ h x hx y hy

/-- Definitional characterization of `Submodule.IsHermitianSelfDual`. -/
theorem isHermitianSelfDual_def {q : ℕ} (hq : Nat.card F = q ^ 2)
    {C : Submodule F (ι → F)} :
    IsHermitianSelfDual q hq C ↔ C = hermitianDual q hq C := by
  rfl

/-- A linear code is Hermitian self-dual if and only if it equals its Hermitian dual. -/
theorem isHermitianSelfDual_iff {q : ℕ} (hq : Nat.card F = q ^ 2)
    {C : Submodule F (ι → F)} :
    IsHermitianSelfDual q hq C ↔ C = hermitianDual q hq C := by
  rfl

/-- A Hermitian self-orthogonal code is contained in its Hermitian dual. -/
theorem IsHermitianSelfOrthogonal.le_hermitianDual {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : Submodule F (ι → F)} (hC : IsHermitianSelfOrthogonal q hq C) :
    C ≤ hermitianDual q hq C := by
  exact hC

/-- The Hermitian dual of a Hermitian self-dual code is the code itself. -/
theorem IsHermitianSelfDual.hermitianDual_eq {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : Submodule F (ι → F)} (hC : IsHermitianSelfDual q hq C) :
    hermitianDual q hq C = C := by
  exact hC.symm

/-- Every Hermitian self-dual code is Hermitian self-orthogonal. -/
theorem IsHermitianSelfDual.isHermitianSelfOrthogonal {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : Submodule F (ι → F)} (hC : IsHermitianSelfDual q hq C) :
    IsHermitianSelfOrthogonal q hq C := by
  exact hC.le

/-- A Hermitian self-orthogonal code has dimension at most half the block length. -/
theorem IsHermitianSelfOrthogonal.two_mul_finrank_le_card {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : Submodule F (ι → F)} (hC : IsHermitianSelfOrthogonal q hq C) :
    2 * Module.finrank F C ≤ Fintype.card ι := by
  rw [two_mul, ← finrank_add_finrank_hermitianDual hq C]
  exact Nat.add_le_add_left (Submodule.finrank_mono hC.le_hermitianDual) _

/-- A Hermitian self-dual code has twice its dimension equal to the block length. -/
theorem IsHermitianSelfDual.two_mul_finrank_eq_card {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : Submodule F (ι → F)} (hC : IsHermitianSelfDual q hq C) :
    2 * Module.finrank F C = Fintype.card ι := by
  have h := finrank_add_finrank_hermitianDual hq C
  rw [hC.hermitianDual_eq] at h
  simpa only [two_mul] using h

/-- A Hermitian self-orthogonal code whose dimension is at least half the block length is
Hermitian self-dual. -/
theorem IsHermitianSelfOrthogonal.isHermitianSelfDual_of_card_le_two_mul_finrank
    {q : ℕ} {hq : Nat.card F = q ^ 2} {C : Submodule F (ι → F)}
    (hC : IsHermitianSelfOrthogonal q hq C) (hdim : Fintype.card ι ≤ 2 * Module.finrank F C) :
    IsHermitianSelfDual q hq C := by
  apply Submodule.eq_of_le_of_finrank_le hC.le_hermitianDual
  rw [← Nat.add_le_add_iff_left (n := Module.finrank F C), finrank_add_finrank_hermitianDual hq C]
  simpa only [two_mul] using hdim

/-- A linear code is Hermitian self-dual if and only if it is Hermitian self-orthogonal and has
dimension equal to half the block length. -/
theorem isHermitianSelfDual_iff_isHermitianSelfOrthogonal_and_two_mul_finrank_eq
    {q : ℕ} (hq : Nat.card F = q ^ 2) {C : Submodule F (ι → F)} :
    IsHermitianSelfDual q hq C ↔
      IsHermitianSelfOrthogonal q hq C ∧ 2 * Module.finrank F C = Fintype.card ι := by
  constructor
  · intro hC
    exact ⟨hC.isHermitianSelfOrthogonal, hC.two_mul_finrank_eq_card⟩
  · rintro ⟨hC, hdim⟩
    exact hC.isHermitianSelfDual_of_card_le_two_mul_finrank hdim.symm.le

/-- Hermitian self-orthogonality passes to subcodes. -/
theorem IsHermitianSelfOrthogonal.mono {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C D : Submodule F (ι → F)} (hD : IsHermitianSelfOrthogonal q hq D) (hCD : C ≤ D) :
    IsHermitianSelfOrthogonal q hq C :=
  hCD.trans (hD.le_hermitianDual.trans (hermitianDual_antitone hq hCD))

/-- The zero code is Hermitian self-orthogonal. -/
@[simp]
theorem isHermitianSelfOrthogonal_bot {q : ℕ} (hq : Nat.card F = q ^ 2) :
    IsHermitianSelfOrthogonal q hq (⊥ : Submodule F (ι → F)) :=
  bot_le

/-- Adjoining an isotropic vector from the Hermitian dual preserves Hermitian self-orthogonality.
-/
theorem isHermitianSelfOrthogonal_sup_span_singleton {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : Submodule F (ι → F)} (hC : IsHermitianSelfOrthogonal q hq C) {v : ι → F}
    (hv : v ∈ hermitianDual q hq C) (hvv : CodingTheory.hermitianInner q v v = 0) :
    IsHermitianSelfOrthogonal q hq (C ⊔ Submodule.span F {v}) := by
  rw [isHermitianSelfOrthogonal_iff]
  intro x hx y hy
  rw [Submodule.mem_sup] at hx hy
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
  rw [CodingTheory.hermitianInner_add_left hq, CodingTheory.hermitianInner_add_right,
    CodingTheory.hermitianInner_add_right, CodingTheory.hermitianInner_smul_left,
    CodingTheory.hermitianInner_smul_right, CodingTheory.hermitianInner_smul_right,
    CodingTheory.hermitianInner_smul_left]
  have h11 : CodingTheory.hermitianInner q x₁ y₁ = 0 :=
    (isHermitianSelfOrthogonal_iff hq).mp hC x₁ hx₁ y₁ hy₁
  have h1v : CodingTheory.hermitianInner q x₁ v = 0 :=
    (mem_hermitianDual' hq).mp hv x₁ hx₁
  have hv1 : CodingTheory.hermitianInner q v y₁ = 0 :=
    (mem_hermitianDual hq).mp hv y₁ hy₁
  rw [h11, h1v, hv1, hvv]
  ring

/-- Dot-notation version of `Submodule.isHermitianSelfOrthogonal_sup_span_singleton`. -/
theorem IsHermitianSelfOrthogonal.sup_span_singleton {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : Submodule F (ι → F)} (hC : IsHermitianSelfOrthogonal q hq C) {v : ι → F}
    (hv : v ∈ hermitianDual q hq C) (hvv : CodingTheory.hermitianInner q v v = 0) :
    IsHermitianSelfOrthogonal q hq (C ⊔ Submodule.span F {v}) :=
  isHermitianSelfOrthogonal_sup_span_singleton hC hv hvv

/-- A linear code `C ≤ ι → F` over a finite field `F` of cardinality `q ^ 2` is *Hermitian
linear complementary dual* (*Hermitian LCD*) when it is disjoint from its Hermitian dual
`hermitianDual q hq C`. -/
def IsHermitianLCD (q : ℕ) (hq : Nat.card F = q ^ 2) (C : Submodule F (ι → F)) : Prop :=
  Disjoint C (hermitianDual q hq C)

/-- Definitional characterization of `Submodule.IsHermitianLCD`. -/
theorem isHermitianLCD_def {q : ℕ} (hq : Nat.card F = q ^ 2) (C : Submodule F (ι → F)) :
    IsHermitianLCD q hq C ↔ Disjoint C (hermitianDual q hq C) :=
  Iff.rfl

/-- A code is Hermitian LCD if and only if `C ⊓ hermitianDual q hq C = ⊥`. -/
theorem isHermitianLCD_iff_inf_eq_bot {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    IsHermitianLCD q hq C ↔ C ⊓ hermitianDual q hq C = ⊥ :=
  disjoint_iff

/-- A Hermitian LCD code is disjoint from its Hermitian dual. -/
theorem IsHermitianLCD.disjoint {q : ℕ} {hq : Nat.card F = q ^ 2} {C : Submodule F (ι → F)}
    (hC : IsHermitianLCD q hq C) : Disjoint C (hermitianDual q hq C) :=
  hC

/-- Zero is the only word belonging both to a Hermitian LCD code and to its Hermitian dual. -/
theorem IsHermitianLCD.eq_zero_of_mem_of_mem_hermitianDual {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : Submodule F (ι → F)} (hC : IsHermitianLCD q hq C) {x : ι → F} (hx : x ∈ C)
    (hx' : x ∈ hermitianDual q hq C) : x = 0 :=
  (Submodule.mem_bot F).mp (hC.disjoint.le_bot ⟨hx, hx'⟩)

/-- Unfolded membership criterion for `Submodule.IsHermitianLCD`. -/
theorem isHermitianLCD_iff {q : ℕ} (hq : Nat.card F = q ^ 2) (C : Submodule F (ι → F)) :
    IsHermitianLCD q hq C ↔
      ∀ x ∈ C, (∀ y ∈ C, CodingTheory.hermitianInner q y x = 0) → x = 0 := by
  rw [isHermitianLCD_iff_inf_eq_bot, eq_bot_iff]
  constructor
  · intro h x hx hinner
    exact (Submodule.mem_bot F).mp (h ⟨hx, (mem_hermitianDual' hq).mpr hinner⟩)
  · rintro h x ⟨hx, hx'⟩
    exact (Submodule.mem_bot F).mpr (h x hx ((mem_hermitianDual' hq).mp hx'))

/-- The zero code is Hermitian LCD. -/
@[simp]
theorem isHermitianLCD_bot {q : ℕ} (hq : Nat.card F = q ^ 2) :
    IsHermitianLCD q hq (⊥ : Submodule F (ι → F)) :=
  (isHermitianLCD_def hq _).mpr disjoint_bot_left

/-- The ambient word space is Hermitian LCD. -/
@[simp]
theorem isHermitianLCD_top {q : ℕ} (hq : Nat.card F = q ^ 2) :
    IsHermitianLCD q hq (⊤ : Submodule F (ι → F)) := by
  rw [isHermitianLCD_def, hermitianDual_top]
  exact disjoint_bot_right

/-- The Hermitian dual of `C` is Hermitian LCD if and only if `C` is Hermitian LCD. -/
@[simp]
theorem isHermitianLCD_hermitianDual_iff {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    IsHermitianLCD q hq (hermitianDual q hq C) ↔ IsHermitianLCD q hq C := by
  rw [isHermitianLCD_def, isHermitianLCD_def, hermitianDual_hermitianDual, disjoint_comm]

/-- The Hermitian dual of a Hermitian LCD code is Hermitian LCD. -/
theorem IsHermitianLCD.hermitianDual {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : Submodule F (ι → F)} (hC : IsHermitianLCD q hq C) :
    IsHermitianLCD q hq (Submodule.hermitianDual q hq C) :=
  (isHermitianLCD_hermitianDual_iff hq C).mpr hC

/-- A code over `𝔽_{q²}` is Hermitian LCD if and only if it and its Hermitian dual span the
ambient word space. -/
theorem isHermitianLCD_iff_sup_hermitianDual_eq_top {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    IsHermitianLCD q hq C ↔ C ⊔ Submodule.hermitianDual q hq C = ⊤ := by
  have hsum :
      Module.finrank F ↥(C ⊔ Submodule.hermitianDual q hq C) +
          Module.finrank F ↥(C ⊓ Submodule.hermitianDual q hq C) =
        Fintype.card ι :=
    (Submodule.finrank_sup_add_finrank_inf_eq C (Submodule.hermitianDual q hq C)).trans
      (finrank_add_finrank_hermitianDual hq C)
  rw [isHermitianLCD_iff_inf_eq_bot]
  constructor
  · intro hinf
    rw [hinf, finrank_bot, add_zero] at hsum
    exact Submodule.eq_top_of_finrank_eq
      (hsum.trans (Module.finrank_fintype_fun_eq_card F).symm)
  · intro hsup
    rw [hsup, finrank_top, Module.finrank_fintype_fun_eq_card] at hsum
    have hzero : Module.finrank F ↥(C ⊓ Submodule.hermitianDual q hq C) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hzero

/-- A Hermitian LCD code and its Hermitian dual span the ambient word space. -/
theorem IsHermitianLCD.sup_hermitianDual_eq_top {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : Submodule F (ι → F)} (hC : IsHermitianLCD q hq C) :
    C ⊔ Submodule.hermitianDual q hq C = ⊤ :=
  (isHermitianLCD_iff_sup_hermitianDual_eq_top hq C).mp hC

/-- A code over `𝔽_{q²}` is Hermitian LCD if and only if `IsCompl C (hermitianDual q hq C)`. -/
theorem isHermitianLCD_iff_isCompl {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    IsHermitianLCD q hq C ↔ IsCompl C (hermitianDual q hq C) := by
  rw [isCompl_iff, codisjoint_iff, ← isHermitianLCD_def,
    ← isHermitianLCD_iff_sup_hermitianDual_eq_top, and_self]

/-- A Hermitian LCD code and its Hermitian dual are lattice complements. -/
theorem IsHermitianLCD.isCompl {q : ℕ} {hq : Nat.card F = q ^ 2} {C : Submodule F (ι → F)}
    (hC : IsHermitianLCD q hq C) : IsCompl C (Submodule.hermitianDual q hq C) :=
  (isHermitianLCD_iff_isCompl hq C).mp hC

/-- Any code that is simultaneously Hermitian LCD and Hermitian self-orthogonal is the zero code. -/
theorem IsHermitianLCD.eq_bot_of_isHermitianSelfOrthogonal {q : ℕ} {hq : Nat.card F = q ^ 2}
    {C : Submodule F (ι → F)} (hC : IsHermitianLCD q hq C)
    (hSO : IsHermitianSelfOrthogonal q hq C) : C = ⊥ :=
  le_bot_iff.mp (hC.disjoint le_rfl hSO.le_hermitianDual)

end HermitianDual

end Submodule

/-! ### Subcode monotonicity for nonzero linear codes and concrete witnesses -/

namespace Set

/-- Inclusion of nonzero linear codes reverses minimum Hamming distance. -/
theorem hammingMinDist_le_of_subcode {F ι : Type*} [Semiring F] [DecidableEq F] [Fintype ι]
    {C D : Submodule F (ι → F)} (hC : C ≠ ⊥) (hCD : C ≤ D) :
    hammingMinDist (D : Set (ι → F)) ≤ hammingMinDist (C : Set (ι → F)) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  exact hammingMinDist_le_of_subset ⟨0, C.zero_mem, x, hx, hx0.symm⟩ hCD

end Set

namespace CodingTheory

section RepetitionHermitianLCD

/-- Over a nonempty coordinate set, `TauCeti.repetitionCode K ι` is Hermitian LCD over `𝔽_{q²}` if
and only if the length `Fintype.card ι` is nonzero in `K`. -/
theorem isHermitianLCD_repetitionCode_iff {K ι : Type*} [Field K] [Finite K] [Fintype ι]
    [Nonempty ι] {q : ℕ} (hK : Nat.card K = q ^ 2) :
    Submodule.IsHermitianLCD q hK (TauCeti.repetitionCode K ι) ↔ (Fintype.card ι : K) ≠ 0 := by
  rw [Submodule.isHermitianLCD_iff hK]
  constructor
  · intro h hcard
    have h1 : Function.const ι (1 : K) ∈ TauCeti.repetitionCode K ι :=
      (TauCeti.mem_repetitionCode K ι).mpr ⟨1, rfl⟩
    have hbot : Function.const ι (1 : K) = 0 := h _ h1 fun y hy ↦ by
      obtain ⟨c, rfl⟩ := (TauCeti.mem_repetitionCode K ι).mp hy
      simp [hermitianInner_def, hcard]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact one_ne_zero (congrFun hbot i₀)
  · intro hcard x hx hxorth
    obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode K ι).mp hx
    have hdot := hxorth (Function.const ι (1 : K))
      ((TauCeti.mem_repetitionCode K ι).mpr ⟨1, rfl⟩)
    have haq : (Fintype.card ι : K) * a = 0 := by
      simpa [hermitianInner_def] using hdot
    have ha0 : a = 0 := (mul_eq_zero.mp haq).resolve_left hcard
    simp [ha0]

end RepetitionHermitianLCD

section Witnesses

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Positive Hermitian self-duality witness: over `GaloisField 2 2` ($q = 2$), the length-`2`
repetition code spanned by `(1, 1)` is Hermitian self-dual. -/
theorem isHermitianSelfDual_span_one_galoisField_two_two :
    ∃ hq : Nat.card (GaloisField 2 2) = 2 ^ 2,
      Submodule.IsHermitianSelfDual 2 hq
        (Submodule.span (GaloisField 2 2) {![(1 : GaloisField 2 2), 1]}) := by
  have hq : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by decide)
  refine ⟨hq, ?_⟩
  rw [Submodule.isHermitianSelfDual_iff_isHermitianSelfOrthogonal_and_two_mul_finrank_eq hq]
  have hv : (![(1 : GaloisField 2 2), 1] : Fin 2 → GaloisField 2 2) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 0)
  have hinner :
      hermitianInner 2 (![(1 : GaloisField 2 2), 1] : Fin 2 → GaloisField 2 2) ![1, 1] = 0 := by
    simp only [hermitianInner_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, one_mul, one_add_one_eq_two]
    exact CharP.cast_eq_zero (GaloisField 2 2) 2
  refine ⟨?_, ?_⟩
  · rw [Submodule.isHermitianSelfOrthogonal_iff hq]
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [hermitianInner_smul_left, hermitianInner_smul_right, hinner, mul_zero, mul_zero]
  · rw [finrank_span_singleton hv, Fintype.card_fin]

/-- Negative Hermitian self-orthogonality witness: over `GaloisField 3 2` ($q = 3$), the length-`2`
code spanned by `(1, 1)` is not Hermitian self-orthogonal since `1 ^ 3 * 1 + 1 ^ 3 * 1 = 2 ≠ 0`. -/
theorem not_isHermitianSelfOrthogonal_span_one_galoisField_three_two :
    ∃ hq : Nat.card (GaloisField 3 2) = 3 ^ 2,
      ¬ Submodule.IsHermitianSelfOrthogonal 3 hq
        (Submodule.span (GaloisField 3 2) {![(1 : GaloisField 3 2), 1]}) := by
  have hq : Nat.card (GaloisField 3 2) = 3 ^ 2 := GaloisField.card 3 2 (by decide)
  refine ⟨hq, fun hSO ↦ ?_⟩
  have hmem : (![(1 : GaloisField 3 2), 1] : Fin 2 → GaloisField 3 2) ∈
      Submodule.span (GaloisField 3 2) {![(1 : GaloisField 3 2), 1]} :=
    Submodule.mem_span_singleton_self _
  have hinner := (Submodule.isHermitianSelfOrthogonal_iff hq).mp hSO _ hmem _ hmem
  have htwo : (2 : GaloisField 3 2) = 0 := by
    simpa [hermitianInner_def, Fin.sum_univ_two, one_add_one_eq_two] using hinner
  have hchar : (3 : GaloisField 3 2) = 0 := CharP.cast_eq_zero (GaloisField 3 2) 3
  exact one_ne_zero (by linear_combination hchar - htwo : (1 : GaloisField 3 2) = 0)

/-- Positive Hermitian LCD witness: the `[3, 1]_4` repetition code over `𝔽_4` is Hermitian LCD. -/
theorem isHermitianLCD_repetitionCode_gf4_fin_three :
    Submodule.IsHermitianLCD 2 (GaloisField.card 2 2 (by omega))
      (TauCeti.repetitionCode (GaloisField 2 2) (Fin 3)) := by
  rw [isHermitianLCD_repetitionCode_iff]
  simp only [Fintype.card_fin, ne_eq]
  change ((2 + 1 : ℕ) : GaloisField 2 2) ≠ 0
  rw [Nat.cast_add, CharP.cast_eq_zero (GaloisField 2 2) 2, zero_add, Nat.cast_one]
  exact one_ne_zero

/-- Negative Hermitian LCD witness: the `[2, 1]_4` repetition code over `𝔽_4` is not Hermitian
LCD. -/
theorem not_isHermitianLCD_repetitionCode_gf4_fin_two :
    ¬ Submodule.IsHermitianLCD 2 (GaloisField.card 2 2 (by omega))
      (TauCeti.repetitionCode (GaloisField 2 2) (Fin 2)) := by
  rw [isHermitianLCD_repetitionCode_iff]
  simp only [Fintype.card_fin, ne_eq, not_not]
  exact CharP.cast_eq_zero (GaloisField 2 2) 2

end Witnesses

end CodingTheory
