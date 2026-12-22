module

public import TauCeti.LinearAlgebra.QuadraticForm.FiniteField
public import TauCeti.LinearAlgebra.QuadraticForm.UInvariant

public import PaperLib.FieldTheory.QuadraticForm.PythagorasLevel

import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Kaplansky's General $u$-Invariant and Universal Binary Capacity over Finite Fields

This module complements `TauCeti.LinearAlgebra.QuadraticForm.UInvariant` (`TauCeti.uInvariant`,
`RingEquiv.uInvariant_eq`, `TauCeti.uInvariant_of_isAlgClosed`, `TauCeti.uInvariant_of_finite`)
and `TauCeti.LinearAlgebra.QuadraticForm.FiniteField` (`QuadraticForm.not_anisotropic_of_finite`,
`QuadraticForm.exists_anisotropic_fin_two_of_finite`,
`QuadraticForm.represents_of_two_le_finrank_of_finite`,
`QuadraticForm.unitValueSet_eq_top_of_two_le_finrank_of_finite`) with additional results:

- `Field.exists_anisotropic_finrank_eq_iff`: coordinate-free dimension transfer for existence of
  anisotropic quadratic forms.
- `TauCeti.uInvariant_of_isFormallyReal`: `TauCeti.uInvariant K = ⊤` for any formally real field
  (strictly more general than `TauCeti.uInvariant_eq_top_of_isStrictOrderedRing`).
- `QuadraticForm.exists_ne_zero_eq_zero_of_finite_of_finrank_ge_three`,
  `QuadraticForm.not_anisotropic_of_finite_of_finrank_ge_three`: explicit isotropic-vector witness
  and compatibility signature in dimension at least $3$ over finite fields.
- `FiniteField.exists_mul_sq_add_mul_sq_eq`, `FiniteField.exists_sq_add_sq_eq`,
  `FiniteField.not_forall_isSquare`, `FiniteField.isSquare_neg_one_iff_natCard_mod_four_eq_one`,
  `FiniteField.not_isSquare_neg_one_iff_natCard_mod_four_eq_three`: explicit binary diagonal
  representation, sums of two squares, and the `-1` square modulo $4$ dichotomy over finite fields
  of odd characteristic.
- `Ring.pythagorasNumber_of_finite`, `Ring.stufe_of_finite_of_natCard_mod_four_eq_one`,
  `Ring.stufe_of_finite_of_not_isSquare_neg_one`,
  `Ring.stufe_of_finite_of_natCard_mod_four_eq_three`, `Ring.stufe_of_finite_eq_one_or_two`,
  `Ring.stufe_of_finite_eq_one_iff`, `Ring.stufe_of_finite_eq_two_iff`, `Ring.stufe_of_charTwo`,
  `Ring.pythagorasNumber_of_charTwo`: Pythagoras number `p(K) = 2` and level `s(K) ∈ {1, 2}` modulo
  $4$ over finite fields of odd characteristic (with `TauCeti.kaplanskyRadical_eq_top_of_finite`
  re-exported from `PaperLib.NumberTheory.HilbertSymbol.KaplanskyRadical`), plus `s(K) = 1` and
  `p(K) = 1` in characteristic $2$.
- `TauCeti.uInvariant_zmod_two`: concrete characteristic-$2$ finite-field witness over `ZMod 2`.
-/

public section

open QuadraticMap TauCeti

/-! ### Additional results on Kaplansky's general $u$-invariant -/

section UInvariant

universe u v

/-- An anisotropic quadratic form on a finite-dimensional $K$-vector space $V$ of dimension $m$
exists if and only if an anisotropic quadratic form exists on $K^m$. -/
theorem Field.exists_anisotropic_finrank_eq_iff {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {m : ℕ}
    (hV : Module.finrank K V = m) :
    (∃ Q : QuadraticForm K V, Q.Anisotropic) ↔
      ∃ Q : QuadraticForm K (Fin m → K), Q.Anisotropic := by
  let e : V ≃ₗ[K] (Fin m → K) := (Module.finBasisOfFinrankEq K V hV).equivFun
  exact ⟨fun ⟨Q, hQ⟩ ↦ ⟨Q.comp e.symm.toLinearMap,
      fun x hx ↦ e.symm.injective ((hQ _ hx).trans e.symm.map_zero.symm)⟩,
    fun ⟨Q, hQ⟩ ↦ ⟨Q.comp e.toLinearMap,
      fun x hx ↦ e.injective ((hQ _ hx).trans e.map_zero.symm)⟩⟩

/-- Over any formally real field $K$, the standard sum of $n$ squares on $K^n$ is anisotropic for
every $n \in \mathbb{N}$, so $u(K) = \infty$. -/
@[simp]
theorem TauCeti.uInvariant_of_isFormallyReal (K : Type*) [Field K] [IsFormallyReal K] :
    TauCeti.uInvariant K = ⊤ := by
  rw [TauCeti.uInvariant_eq_top_iff]
  intro n
  refine ⟨QuadraticMap.weightedSumSquares K (1 : Fin n → K), fun x hx ↦ ?_⟩
  ext i
  rw [QuadraticMap.weightedSumSquares_apply] at hx
  have hi : x i * x i = 0 := IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self (x i))
    (IsSumSq.sum fun j _ ↦ IsSumSq.mul_self (x j))
    ((Finset.add_sum_erase Finset.univ (fun j ↦ x j * x j) (Finset.mem_univ i)).trans
      (by simpa using hx))
  exact mul_self_eq_zero.mp hi

/-- **Chevalley–Warning Isotropy over Finite Fields**: Over any finite field $K$ (of arbitrary
characteristic, including $\mathrm{char}(K) = 2$), every quadratic form on a $K$-vector space $V$
with $3 \le \mathrm{finrank}_K V$ admits a nonzero isotropic vector. -/
theorem QuadraticForm.exists_ne_zero_eq_zero_of_finite_of_finrank_ge_three {K V : Type*}
    [Field K] [Finite K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (hV : 3 ≤ Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ Q v = 0 :=
  (QuadraticMap.not_anisotropic_iff_exists Q).mp (QuadraticForm.not_anisotropic_of_finite Q hV)

/-- Over any finite field $K$ (of arbitrary characteristic, including $\mathrm{char}(K) = 2$), no
quadratic form on a $K$-vector space $V$ with $3 \le \mathrm{finrank}_K V$ is anisotropic. -/
theorem QuadraticForm.not_anisotropic_of_finite_of_finrank_ge_three {K V : Type*}
    [Field K] [Finite K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (hV : 3 ≤ Module.finrank K V) :
    ¬ Q.Anisotropic :=
  QuadraticForm.not_anisotropic_of_finite Q hV

end UInvariant

/-! ### Universal binary representation and classification in odd characteristic -/

section OddCharacteristicFiniteFields

private lemma ringChar_ne_two_of_invertible_two {K : Type*} [Field K] [Invertible (2 : K)] :
    ringChar K ≠ 2 :=
  fun h ↦ not_ringChar_dvd_of_invertible (R := K) (t := 2) h.dvd

/-- Over any finite field $K$, $-1$ is not a square in $K$ if and only if
$|K| \equiv 3 \pmod{4}$. -/
theorem FiniteField.not_isSquare_neg_one_iff_natCard_mod_four_eq_three {K : Type*}
    [Field K] [Finite K] :
    ¬ IsSquare (-1 : K) ↔ Nat.card K % 4 = 3 := by
  cases nonempty_fintype K
  rw [_root_.FiniteField.isSquare_neg_one_iff, not_ne_iff, Nat.card_eq_fintype_card]

section UniversalBinary

variable {K : Type*} [Field K] [Finite K] [Invertible (2 : K)]

/-- **Universal Binary Diagonal Representation over Finite Fields**: Over a finite field $K$ with
$2 \in K^\times$, for any units $a, b \in K^\times$ and any scalar $c \in K$, there exist
$x, y \in K$ with $a x^2 + b y^2 = c$. -/
theorem FiniteField.exists_mul_sq_add_mul_sq_eq (a b : Kˣ) (c : K) :
    ∃ x y : K, (a : K) * x ^ 2 + (b : K) * y ^ 2 = c := by
  cases nonempty_fintype K
  have hodd : Fintype.card K % 2 = 1 :=
    _root_.FiniteField.odd_card_of_char_ne_two (ringChar_ne_two_of_invertible_two (K := K))
  let f : Polynomial K := Polynomial.C (a : K) * Polynomial.X ^ 2
  let g : Polynomial K := Polynomial.C (b : K) * Polynomial.X ^ 2 - Polynomial.C c
  have hf : f.degree = 2 := by dsimp [f]; compute_degree!
  have hg : g.degree = 2 := by dsimp [g]; compute_degree!
  obtain ⟨x, y, hxy⟩ := _root_.FiniteField.exists_root_sum_quadratic hf hg hodd
  refine ⟨x, y, ?_⟩
  simp only [f, g, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X] at hxy
  linear_combination hxy

/-- Every element of a finite field $K$ with $2 \in K^\times$ is a sum of two squares in $K$. -/
theorem FiniteField.exists_sq_add_sq_eq (c : K) :
    ∃ x y : K, x ^ 2 + y ^ 2 = c := by
  obtain ⟨x, y, hxy⟩ := FiniteField.exists_mul_sq_add_mul_sq_eq (1 : Kˣ) (1 : Kˣ) c
  exact ⟨x, y, by simpa using hxy⟩

/-- Over a finite field $K$ with $2 \in K^\times$, not every element of $K$ is a square
(witnessing $p(K) = 2 > 1$). -/
theorem FiniteField.not_forall_isSquare : ¬ ∀ c : K, IsSquare c := by
  obtain ⟨c, hc⟩ :=
    _root_.FiniteField.exists_nonsquare (ringChar_ne_two_of_invertible_two (K := K))
  exact fun h ↦ hc (h c)

/-- Over a finite field $K$ with $2 \in K^\times$, $-1$ is a square in $K$ if and only if
$|K| \equiv 1 \pmod{4}$. -/
theorem FiniteField.isSquare_neg_one_iff_natCard_mod_four_eq_one :
    IsSquare (-1 : K) ↔ Nat.card K % 4 = 1 := by
  cases nonempty_fintype K
  have hodd : Fintype.card K % 2 = 1 :=
    _root_.FiniteField.odd_card_of_char_ne_two (ringChar_ne_two_of_invertible_two (K := K))
  rw [_root_.FiniteField.isSquare_neg_one_iff, Nat.card_eq_fintype_card]
  omega

/-- Over a finite field $K$ with $2 \in K^\times$, the Pythagoras number equals $2$. -/
@[simp]
theorem Ring.pythagorasNumber_of_finite : Ring.pythagorasNumber K = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.pythagorasNumber_eq_nat_iff]
  refine ⟨by omega, fun c _ ↦ ?_, fun k hk1 hk2 hsub ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := FiniteField.exists_sq_add_sq_eq c
    exact Ring.mem_sumSqBounded_two_iff.mpr ⟨x, y, hxy.symm⟩
  · obtain rfl : k = 1 := by omega
    exact FiniteField.not_forall_isSquare (K := K) fun c ↦ by
      obtain ⟨x, y, rfl⟩ := FiniteField.exists_sq_add_sq_eq c
      exact Ring.mem_sumSqBounded_one_iff.mp (hsub (Subsemiring.mem_sumSq.mpr
        ((IsSquare.sq x).isSumSq.add (IsSquare.sq y).isSumSq)))

/-- Over a finite field $K$ with $2 \in K^\times$ and $|K| \equiv 1 \pmod{4}$, the level satisfies
$s(K) = 1$. -/
theorem Ring.stufe_of_finite_of_natCard_mod_four_eq_one (h : Nat.card K % 4 = 1) :
    Ring.stufe K = 1 :=
  Ring.stufe_eq_one_iff_isSquare_neg_one.mpr
    (FiniteField.isSquare_neg_one_iff_natCard_mod_four_eq_one.mpr h)

/-- Over a finite field $K$ with $2 \in K^\times$ and $-1 \notin (K^\times)^2$, the level satisfies
$s(K) = 2$. -/
theorem Ring.stufe_of_finite_of_not_isSquare_neg_one (h : ¬ IsSquare (-1 : K)) :
    Ring.stufe K = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.stufe_eq_nat_iff]
  obtain ⟨x, y, hxy⟩ := FiniteField.exists_sq_add_sq_eq (-1 : K)
  refine ⟨by omega, Ring.mem_sumSqBounded_two_iff.mpr ⟨x, y, hxy.symm⟩, fun k hk1 hk2 hmem ↦ ?_⟩
  obtain rfl : k = 1 := by omega
  exact h (Ring.mem_sumSqBounded_one_iff.mp hmem)

/-- Over a finite field $K$ with $2 \in K^\times$ and $|K| \equiv 3 \pmod{4}$, the level satisfies
$s(K) = 2$. -/
theorem Ring.stufe_of_finite_of_natCard_mod_four_eq_three (h : Nat.card K % 4 = 3) :
    Ring.stufe K = 2 :=
  Ring.stufe_of_finite_of_not_isSquare_neg_one
    (FiniteField.not_isSquare_neg_one_iff_natCard_mod_four_eq_three.mpr h)

/-- Over a finite field $K$ with $2 \in K^\times$, either $-1$ is a square and $s(K) = 1$, or $-1$
is a nonsquare and $s(K) = 2$. -/
theorem Ring.stufe_of_finite_eq_one_or_two :
    (IsSquare (-1 : K) ∧ Ring.stufe K = 1) ∨ (¬ IsSquare (-1 : K) ∧ Ring.stufe K = 2) := by
  by_cases h : IsSquare (-1 : K)
  · exact Or.inl ⟨h, Ring.stufe_eq_one_iff_isSquare_neg_one.mpr h⟩
  · exact Or.inr ⟨h, Ring.stufe_of_finite_of_not_isSquare_neg_one h⟩

/-- Over a finite field $K$ with $2 \in K^\times$, the level equals $1$ if and only if
$|K| \equiv 1 \pmod{4}$. -/
@[simp]
theorem Ring.stufe_of_finite_eq_one_iff :
    Ring.stufe K = 1 ↔ Nat.card K % 4 = 1 :=
  Ring.stufe_eq_one_iff_isSquare_neg_one.trans
    FiniteField.isSquare_neg_one_iff_natCard_mod_four_eq_one

/-- Over a finite field $K$ with $2 \in K^\times$, the level equals $2$ if and only if
$|K| \equiv 3 \pmod{4}$. -/
@[simp]
theorem Ring.stufe_of_finite_eq_two_iff :
    Ring.stufe K = 2 ↔ Nat.card K % 4 = 3 := by
  rw [← FiniteField.not_isSquare_neg_one_iff_natCard_mod_four_eq_three]
  exact ⟨fun h2 hsq ↦ absurd ((Ring.stufe_eq_one_iff_isSquare_neg_one.mpr hsq).symm.trans h2)
    (by decide), Ring.stufe_of_finite_of_not_isSquare_neg_one⟩

end UniversalBinary

/-- Over any field $K$ of characteristic $2$, $-1 = 1 = 1^2$, so the level satisfies $s(K) = 1$. -/
@[simp]
theorem Ring.stufe_of_charTwo (K : Type*) [Field K] [CharP K 2] :
    Ring.stufe K = 1 :=
  Ring.stufe_eq_one_iff_isSquare_neg_one.mpr (by rw [CharTwo.neg_eq]; exact IsSquare.one)

/-- Over any field $K$ of characteristic $2$, every sum of squares is a square, so the Pythagoras
number satisfies $p(K) = 1$. -/
@[simp]
theorem Ring.pythagorasNumber_of_charTwo (K : Type*) [Field K] [CharP K 2] :
    Ring.pythagorasNumber K = 1 :=
  isPythagorean_iff_pythagorasNumber_eq_one.mp inferInstance

end OddCharacteristicFiniteFields

/-! ### Characteristic-$2$ finite-field witness -/

section ConcreteWitnesses

/-- Characteristic-$2$ finite-field witness: `TauCeti.uInvariant (ZMod 2) = 2`. -/
theorem TauCeti.uInvariant_zmod_two : TauCeti.uInvariant (ZMod 2) = 2 :=
  TauCeti.uInvariant_of_finite (ZMod 2)

end ConcreteWitnesses

end
