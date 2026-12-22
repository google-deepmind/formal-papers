module

public import PaperLib.KnotTheory.JonesPolynomial.ConnectedSum

/-!
# Two-Strand Torus Links, the Figure-Eight Knot, and the Borromean Rings

This module computes closed-form Jones polynomials, closure component counts, mirror and
amphicheirality properties, and Markov-inequivalence classifications for the family of two-strand
braids `β₂(m) = (1, σ₀^m)` (`m: ℤ`) as well as the classical Hopf links, trefoils, granny and
square knots, figure-eight knot, and Borromean rings.

## Main declarations

- `TauCeti.MarkovBraid.twoStrand`: two-strand Markov braid `(1, σ₀^m)` with integer crossing
  exponent `m: ℤ`, together with `MarkovBraid.twoStrand_def`,
  `MarkovBraid.predStrands_twoStrand`, `MarkovBraid.braid_twoStrand`,
  `MarkovBraid.mirror_twoStrand`, `MarkovBraid.reverse_twoStrand`,
  `MarkovBraid.jonesPolynomial_twoStrand_neg`, `MarkovBraid.componentCount_twoStrand`,
  `MarkovBraid.componentCount_twoStrand_eq_one_iff`, and `MarkovBraid.isKnot_twoStrand_iff`.
- `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_add_two`,
  `TauCeti.MarkovBraid.mul_jonesPolynomial_twoStrand`,
  `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_natCast`,
  `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_odd`: second-order skein recurrence and
  division-free closed-form formulas for `V(β₂(m))`, together with extremal-coefficient and
  classification theorems (`MarkovBraid.coeff_jonesPolynomial_twoStrand_odd_min`,
  `MarkovBraid.coeff_jonesPolynomial_twoStrand_odd_max`,
  `MarkovBraid.coeff_jonesPolynomial_twoStrand_odd_eq_zero_of_lt`,
  `MarkovBraid.coeff_jonesPolynomial_twoStrand_odd_eq_zero_of_gt`,
  `MarkovBraid.not_markovEquiv_twoStrand_odd`, `MarkovBraid.not_markovEquiv_twoStrand_odd_neg`,
  `MarkovBraid.not_isAmphicheiral_twoStrand_odd`,
  `MarkovBraid.not_markovEquiv_twoStrand_odd_unknot`).
- `TauCeti.MarkovBraid.grannyKnot`, `TauCeti.MarkovBraid.squareKnot`: connected-sum presentations
  of the granny knot and square knot on three strands, their Jones polynomials, and their Markov
  inequivalence (`MarkovBraid.not_markovEquiv_grannyKnot_squareKnot`,
  `MarkovBraid.not_isAmphicheiral_grannyKnot`, `MarkovBraid.isAmphicheiral_squareKnot`).
- `TauCeti.MarkovBraid.figureEightBraid`, `TauCeti.MarkovBraid.borromeanBraid`: three-strand braid
  presentations of the amphicheiral figure-eight knot and the three-component Borromean rings,
  their amphicheirality via three-strand half-twist conjugation, their exact Jones polynomials, and
  their inequivalence from trivial and trefoil links.

## Source correspondence

- `TauCeti.MarkovBraid.twoStrand`,
  `TauCeti.MarkovBraid.grannyKnot`, `TauCeti.MarkovBraid.squareKnot`,
  `TauCeti.MarkovBraid.figureEightBraid`, `TauCeti.MarkovBraid.borromeanBraid`.
- `TauCeti.MarkovBraid.twoStrand`,
  `TauCeti.MarkovBraid.twoStrand_def`, `TauCeti.MarkovBraid.mirror_twoStrand`,
  `TauCeti.MarkovBraid.reverse_twoStrand`, `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_neg`,
  `TauCeti.MarkovBraid.componentCount_twoStrand`,
  `TauCeti.MarkovBraid.componentCount_twoStrand_eq_one_iff`,
  `TauCeti.MarkovBraid.isKnot_twoStrand_iff`,
  `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_zero`,
  `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_one`,
  `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_neg_one`,
  `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_add_two`,
  `TauCeti.MarkovBraid.mul_jonesPolynomial_twoStrand`,
  `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_natCast`,
  `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_odd`,
  `TauCeti.MarkovBraid.coeff_jonesPolynomial_twoStrand_odd_min`,
  `TauCeti.MarkovBraid.coeff_jonesPolynomial_twoStrand_odd_max`,
  `TauCeti.MarkovBraid.coeff_jonesPolynomial_twoStrand_odd_eq_zero_of_lt`,
  `TauCeti.MarkovBraid.coeff_jonesPolynomial_twoStrand_odd_eq_zero_of_gt`,
  `TauCeti.MarkovBraid.not_markovEquiv_twoStrand_odd`,
  `TauCeti.MarkovBraid.not_markovEquiv_twoStrand_odd_neg`,
  `TauCeti.MarkovBraid.not_isAmphicheiral_twoStrand_odd`,
  `TauCeti.MarkovBraid.not_markovEquiv_twoStrand_odd_unknot`.
-
  `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_two`,
  `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_neg_two`,
  `TauCeti.MarkovBraid.not_markovEquiv_hopf_mirror`, `TauCeti.MarkovBraid.not_isAmphicheiral_hopf`,
  `TauCeti.MarkovBraid.not_markovEquiv_hopf_two_unlink`,
  `TauCeti.MarkovBraid.not_markovEquiv_neg_hopf_two_unlink`,
  `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_three`,
  `TauCeti.MarkovBraid.jonesPolynomial_twoStrand_neg_three`,
  `TauCeti.MarkovBraid.grannyKnot`, `TauCeti.MarkovBraid.squareKnot`,
  `TauCeti.MarkovBraid.isKnot_grannyKnot`, `TauCeti.MarkovBraid.isKnot_squareKnot`,
  `TauCeti.MarkovBraid.jonesPolynomial_grannyKnot`,
  `TauCeti.MarkovBraid.jonesPolynomial_squareKnot`,
  `TauCeti.MarkovBraid.jonesPolynomial_grannyKnot_ne_squareKnot`,
  `TauCeti.MarkovBraid.not_markovEquiv_grannyKnot_squareKnot`,
  `TauCeti.MarkovBraid.not_isAmphicheiral_grannyKnot`,
  `TauCeti.MarkovBraid.isAmphicheiral_squareKnot`, `TauCeti.MarkovBraid.figureEightBraid`,
  `TauCeti.MarkovBraid.isKnot_figureEightBraid`,
  `TauCeti.MarkovBraid.isAmphicheiral_figureEightBraid`,
  `TauCeti.MarkovBraid.jonesPolynomial_figureEightBraid`,
  `TauCeti.MarkovBraid.not_markovEquiv_figureEightBraid_unknot`,
  `TauCeti.MarkovBraid.not_markovEquiv_figureEightBraid_trefoil`,
  `TauCeti.MarkovBraid.not_markovEquiv_figureEightBraid_neg_trefoil`,
  `TauCeti.MarkovBraid.borromeanBraid`, `TauCeti.MarkovBraid.componentCount_borromeanBraid`,
  `TauCeti.MarkovBraid.not_isKnot_borromeanBraid`,
  `TauCeti.MarkovBraid.isAmphicheiral_borromeanBraid`,
  `TauCeti.MarkovBraid.jonesPolynomial_borromeanBraid`,
  `TauCeti.MarkovBraid.not_markovEquiv_borromeanBraid_three_unlink`.

## References

* Anwesh Ray, *On the distribution of Alexander polynomials in certain families of closed
  braids*, arXiv:2212.10689 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped LaurentPolynomial

namespace TauCeti

namespace MarkovBraid

open BraidGroup LaurentPolynomial

/-! ### Laurent polynomial coefficient and skein arithmetic helpers -/

private lemma T_mul_T (a b : ℤ) : (T a : ℤ[T;T⁻¹]) * T b = T (a + b) := (T_add a b).symm

private lemma coeff_T_eq (a d : ℤ) : (T a : ℤ[T;T⁻¹]).coeff d = if d = a then 1 else 0 :=
  T_apply d a

private lemma coeff_one_eq (d : ℤ) : (1 : ℤ[T;T⁻¹]).coeff d = if d = 0 then 1 else 0 := by
  rw [← T_zero, T_apply]

private lemma coeff_add_eq (f g : ℤ[T;T⁻¹]) (d : ℤ) : (f + g).coeff d = f.coeff d + g.coeff d := by
  rw [AddMonoidAlgebra.coeff_add, add_apply]

private lemma coeff_sub_eq (f g : ℤ[T;T⁻¹]) (d : ℤ) : (f - g).coeff d = f.coeff d - g.coeff d := by
  rw [AddMonoidAlgebra.coeff_sub, sub_apply]

private lemma coeff_neg_eq (f : ℤ[T;T⁻¹]) (d : ℤ) : (-f).coeff d = -f.coeff d := by
  rw [AddMonoidAlgebra.coeff_neg, neg_apply]

private lemma coeff_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℤ[T;T⁻¹]) (d : ℤ) :
    (∑ x ∈ s, f x).coeff d = ∑ x ∈ s, (f x).coeff d := by
  rw [AddMonoidAlgebra.coeff_sum, sum_apply]

private lemma coeff_invert_eq (f : ℤ[T;T⁻¹]) (d : ℤ) :
    (LaurentPolynomial.invert f).coeff d = f.coeff (-d) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add_eq, coeff_add_eq, hp, hq]
  | C_mul_T b a =>
    rw [map_mul, invert_C, invert_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> omega

private lemma T_one_add_T_neg_one_ne_zero : (T 1 + T (-1) : ℤ[T;T⁻¹]) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 1) h
  rw [coeff_add_eq, coeff_T_eq, coeff_T_eq] at hc; norm_num at hc

private lemma not_markovEquiv_of_coeff_ne {β γ : MarkovBraid} (d : ℤ)
    (h : β.jonesPolynomial.coeff d ≠ γ.jonesPolynomial.coeff d) : ¬ MarkovEquiv β γ :=
  fun heq ↦ h (congrArg (fun p ↦ p.coeff d) heq.jonesPolynomial_eq)

private lemma eq_of_jones_skein {A B C : ℤ[T;T⁻¹]}
    (h : T (-2) * A - T 2 * B = (T 1 - T (-1)) * C) :
    B = T (-4) * A - (T (-1) - T (-3)) * C := by
  have hm := congrArg ((T (-2) : ℤ[T;T⁻¹]) * ·) h
  have h1 : (T (-2) : ℤ[T;T⁻¹]) * (T (-2) * A - T 2 * B) = T (-4) * A - B := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, T_mul_T, T_mul_T]; norm_num
  have h2 : (T (-2) : ℤ[T;T⁻¹]) * ((T 1 - T (-1)) * C) = (T (-1) - T (-3)) * C := by
    rw [← mul_assoc, mul_sub, T_mul_T, T_mul_T]; norm_num
  rw [h1, h2] at hm
  linear_combination -hm

/-! ### Two-strand braids and `(2, m)` torus links -/

/-- The two-strand Markov braid `(1, σ₀^m)` with integer crossing exponent `m : ℤ`, whose closure
presents the `(2, m)` torus knot when `m` is odd and the two-component `(2, m)` torus link when `m`
is even. -/
@[expose] def twoStrand (m : ℤ) : MarkovBraid := ⟨1, sigma 0 ^ m⟩

/-- Defining equation for `MarkovBraid.twoStrand`. -/
theorem twoStrand_def (m : ℤ) : twoStrand m = ⟨1, sigma 0 ^ m⟩ := (rfl)

/-- Every two-strand braid `twoStrand m` has `predStrands = 1` (two strands). -/
@[simp, grind =]
theorem predStrands_twoStrand (m : ℤ) : (twoStrand m).predStrands = 1 := (rfl)

/-- The underlying braid of `twoStrand m` is `σ₀^m` in `BraidGroup 2`. -/
@[simp, grind =]
theorem braid_twoStrand (m : ℤ) : (twoStrand m).braid = sigma (n := 2) 0 ^ m := (rfl)

/-- Mirror reflection negates the crossing exponent of `twoStrand m`. -/
@[simp, grind =]
theorem mirror_twoStrand (m : ℤ) : (twoStrand m).mirror = twoStrand (-m) := by
  rw [twoStrand_def, twoStrand_def, mirror_mk, map_zpow, BraidGroup.mirror_sigma, inv_zpow,
    ← zpow_neg]

/-- Every two-strand braid `twoStrand m` is fixed by reversal. -/
@[simp, grind =]
theorem reverse_twoStrand (m : ℤ) : (twoStrand m).reverse = twoStrand m := by
  rw [twoStrand_def, reverse_mk, BraidGroup.reverse_zpow, BraidGroup.reverse_sigma]

/-- Mirroring a two-strand braid negates its crossing exponent and inverts `T` in its Jones
polynomial. -/
theorem jonesPolynomial_twoStrand_neg (m : ℤ) :
    (twoStrand (-m)).jonesPolynomial = LaurentPolynomial.invert (twoStrand m).jonesPolynomial := by
  rw [← mirror_twoStrand, jonesPolynomial_mirror]

/-- The closure of `twoStrand m` has `1` component when `m` is odd and `2` components when `m` is
even. -/
@[grind =]
theorem componentCount_twoStrand (m : ℤ) :
    (twoStrand m).componentCount = if Odd m then 1 else 2 := by
  rw [twoStrand_def, componentCount_eq_orbitCount]
  change orbitCount (permHom 2 (sigma 0 ^ m)) = if Odd m then 1 else 2
  split_ifs with hm
  · obtain ⟨k, rfl⟩ := hm
    have heven : permHom 2 (sigma (0 : Fin 1) ^ (2 * k)) = 1 :=
      mem_pureSubgroup.mp ((sigma_zpow_mem_pureSubgroup_iff 0 (2 * k)).mpr (even_two_mul k))
    have hperm : permHom 2 (sigma (0 : Fin 1) ^ (2 * k + 1)) = Equiv.swap 0 1 := by
      rw [zpow_add, zpow_one, map_mul, heven, one_mul, permHom_sigma,
        transposition_eq_swap_castSucc_succ]; rfl
    rw [hperm]
    refine orbitCount_eq_one_of_forall_sameCycle ?_
    rw [Fin.forall_fin_two]
    exact ⟨Fin.forall_fin_two.mpr ⟨Equiv.Perm.SameCycle.refl _ _, ⟨1, by simp⟩⟩,
      Fin.forall_fin_two.mpr ⟨⟨1, by simp⟩, Equiv.Perm.SameCycle.refl _ _⟩⟩
  · have hperm : permHom 2 (sigma (0 : Fin 1) ^ m) = 1 :=
      mem_pureSubgroup.mp
        ((sigma_zpow_mem_pureSubgroup_iff 0 m).mpr (Int.not_odd_iff_even.mp hm))
    rw [hperm, orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The closure of `twoStrand m` has one component if and only if `m` is odd. -/
@[simp, grind =]
theorem componentCount_twoStrand_eq_one_iff (m : ℤ) :
    (twoStrand m).componentCount = 1 ↔ Odd m := by
  rw [componentCount_twoStrand]
  split_ifs with h <;> simp [h]

/-- A two-strand braid `twoStrand m` presents a knot if and only if `m` is odd. -/
@[grind =]
theorem isKnot_twoStrand_iff (m : ℤ) : (twoStrand m).IsKnot ↔ Odd m := by
  rw [isKnot_iff, componentCount_twoStrand_eq_one_iff]

/-- The two-component unlink `twoStrand 0` has Jones polynomial `-(T + T⁻¹)`. -/
@[simp]
theorem jonesPolynomial_twoStrand_zero : (twoStrand 0).jonesPolynomial = -(T 1 + T (-1)) := by
  rw [twoStrand_def, zpow_zero, jonesPolynomial_one, pow_one]

/-- The positive single-twist unknot `twoStrand 1` has Jones polynomial `1`. -/
@[simp]
theorem jonesPolynomial_twoStrand_one : (twoStrand 1).jonesPolynomial = 1 := by
  rw [twoStrand_def, zpow_one, jonesPolynomial_sigma]

/-- The negative single-twist unknot `twoStrand (-1)` has Jones polynomial `1`. -/
@[simp]
theorem jonesPolynomial_twoStrand_neg_one : (twoStrand (-1)).jonesPolynomial = 1 := by
  simpa using jonesPolynomial_twoStrand_neg 1

/-- Second-order skein recurrence for two-strand braids:
`V(β₂(m + 2)) = (T³ - T) V(β₂(m + 1)) + T⁴ V(β₂(m))`. -/
theorem jonesPolynomial_twoStrand_add_two (m : ℤ) :
    (twoStrand (m + 2)).jonesPolynomial =
      (T 3 - T 1) * (twoStrand (m + 1)).jonesPolynomial +
        T 4 * (twoStrand m).jonesPolynomial := by
  have hp : (1 : BraidGroup 2) * sigma 0 * sigma 0 ^ (m + 1) = sigma 0 ^ (m + 2) := by group
  have hn : (1 : BraidGroup 2) * (sigma 0)⁻¹ * sigma 0 ^ (m + 1) = sigma 0 ^ m := by group
  have hsk := jonesPolynomial_skein (n := 1) 1 (sigma 0 ^ (m + 1)) 0
  rw [hp, hn, one_mul, ← twoStrand_def, ← twoStrand_def, ← twoStrand_def] at hsk
  have hm := congrArg ((T 2 : ℤ[T;T⁻¹]) * ·) hsk
  have h1 : (T 2 : ℤ[T;T⁻¹]) *
      (T (-2) * (twoStrand (m + 2)).jonesPolynomial - T 2 * (twoStrand m).jonesPolynomial) =
      (twoStrand (m + 2)).jonesPolynomial - T 4 * (twoStrand m).jonesPolynomial := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, T_mul_T, T_mul_T]; norm_num
  have h2 : (T 2 : ℤ[T;T⁻¹]) * ((T 1 - T (-1)) * (twoStrand (m + 1)).jonesPolynomial) =
      (T 3 - T 1) * (twoStrand (m + 1)).jonesPolynomial := by
    rw [← mul_assoc, mul_sub, T_mul_T, T_mul_T]; norm_num
  rw [h1, h2] at hm
  linear_combination hm

private lemma mul_jonesPolynomial_twoStrand_natCast (k : ℕ) :
    (T 1 + T (-1)) * (twoStrand k).jonesPolynomial =
      -T (3 * (k : ℤ)) -
        (-1 : ℤ[T;T⁻¹]) ^ k * (T ((k : ℤ) + 2) + T (k : ℤ) + T ((k : ℤ) - 2)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, jonesPolynomial_twoStrand_zero]
    simp only [mul_zero, zero_add, zero_sub, pow_zero, one_mul, T_zero, mul_neg, add_mul, mul_add,
      T_mul_T]
    norm_num
    ring
  | one =>
    rw [Nat.cast_one, jonesPolynomial_twoStrand_one]
    norm_num
    ring
  | more k ih0 ih1 =>
    have hrec := congrArg ((T 1 + T (-1) : ℤ[T;T⁻¹]) * ·)
      (jonesPolynomial_twoStrand_add_two (k : ℤ))
    have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := Nat.cast_add_one k
    have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; rfl
    rw [hk1] at ih1
    rw [mul_add, mul_left_comm (T 1 + T (-1)), ih1, mul_left_comm (T 1 + T (-1)), ih0] at hrec
    rw [hk2, hrec]
    have h31 : (T (3 * ((k : ℤ) + 1)) : ℤ[T;T⁻¹]) = T (3 * (k : ℤ)) * T 3 := by
      rw [T_mul_T]; exact congrArg T (by omega)
    have h32 : (T (3 * ((k : ℤ) + 2)) : ℤ[T;T⁻¹]) = T (3 * (k : ℤ)) * T 6 := by
      rw [T_mul_T]; exact congrArg T (by omega)
    have hq (m : ℤ) : (T (m + 2) + T m + T (m - 2) : ℤ[T;T⁻¹]) = T m * (T 2 + 1 + T (-2)) := by
      rw [mul_add, mul_add, mul_one, T_mul_T, T_mul_T, show m + -2 = m - 2 by omega]
    have ht1 : (T ((k : ℤ) + 1) : ℤ[T;T⁻¹]) = T (k : ℤ) * T 1 := (T_mul_T _ _).symm
    have ht2 : (T ((k : ℤ) + 2) : ℤ[T;T⁻¹]) = T (k : ℤ) * T 2 := (T_mul_T _ _).symm
    have heig1 : (T 3 - T 1 : ℤ[T;T⁻¹]) * T 3 + T 4 = T 6 := by
      rw [sub_mul, T_mul_T, T_mul_T]; norm_num
    have heig2 : (T 3 - T 1 : ℤ[T;T⁻¹]) * (-T 1) + T 4 = T 2 := by
      rw [mul_neg, sub_mul, T_mul_T, T_mul_T]; norm_num
    rw [h31, h32, hq ((k : ℤ) + 2), hq ((k : ℤ) + 1), hq (k : ℤ), ht1, ht2,
      pow_succ (-1 : ℤ[T;T⁻¹]) (k + 1), pow_succ (-1 : ℤ[T;T⁻¹]) k]
    linear_combination
      -(T (3 * (k : ℤ)) : ℤ[T;T⁻¹]) * heig1 -
        (-1 : ℤ[T;T⁻¹]) ^ k * T (k : ℤ) * (T 2 + 1 + T (-2)) * heig2

/-- Closed-form identity for `(T + T⁻¹) V(β₂(m))` valid for every integer `m : ℤ`. -/
theorem mul_jonesPolynomial_twoStrand (m : ℤ) :
    (T 1 + T (-1)) * (twoStrand m).jonesPolynomial =
      -T (3 * m) - (-1 : ℤ[T;T⁻¹]) ^ m.natAbs * (T (m + 2) + T m + T (m - 2)) := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa only [Int.natAbs_natCast] using mul_jonesPolynomial_twoStrand_natCast k
  · have hinv := congrArg LaurentPolynomial.invert (mul_jonesPolynomial_twoStrand_natCast k)
    have hloop : LaurentPolynomial.invert (T 1 + T (-1) : ℤ[T;T⁻¹]) = T 1 + T (-1) := by
      rw [map_add, invert_T, invert_T, neg_neg, add_comm]
    rw [map_mul, hloop, ← jonesPolynomial_twoStrand_neg] at hinv
    rw [hinv, Int.natAbs_neg, Int.natAbs_natCast]
    simp only [map_sub, map_neg, map_mul, map_pow, map_one, map_add, invert_T]
    rw [show (-(3 * (k : ℤ)) : ℤ) = 3 * -(k : ℤ) by omega,
      show (-((k : ℤ) + 2) : ℤ) = -(k : ℤ) - 2 by omega,
      show (-((k : ℤ) - 2) : ℤ) = -(k : ℤ) + 2 by omega]
    ring

private lemma mul_alternating_T_sum (n : ℕ) (a : ℤ) :
    (T 1 + T (-1) : ℤ[T;T⁻¹]) *
        ∑ j ∈ Finset.range n, (-1 : ℤ[T;T⁻¹]) ^ j * T (a + 2 * (j : ℤ)) =
      (-1 : ℤ[T;T⁻¹]) ^ (n + 1) * T (a + 2 * (n : ℤ) - 1) + T (a - 1) := by
  induction n with
  | zero => simp [pow_one, sub_eq_add_neg]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hterm : (T 1 + T (-1) : ℤ[T;T⁻¹]) * ((-1 : ℤ[T;T⁻¹]) ^ n * T (a + 2 * (n : ℤ))) =
        (-1 : ℤ[T;T⁻¹]) ^ n * (T (a + 2 * ((n + 1 : ℕ) : ℤ) - 1) +
          T (a + 2 * (n : ℤ) - 1)) := by
      rw [mul_left_comm, add_mul, T_mul_T, T_mul_T]
      congr 2 <;> (congr 1; push_cast; omega)
    rw [hterm, pow_succ (-1 : ℤ[T;T⁻¹]) (n + 1), pow_succ (-1 : ℤ[T;T⁻¹]) n]
    ring

/-- Division-free closed form for the Jones polynomial of `twoStrand k` (`k : ℕ`). -/
theorem jonesPolynomial_twoStrand_natCast (k : ℕ) :
    (twoStrand k).jonesPolynomial =
      -((-1 : ℤ[T;T⁻¹]) ^ k * (T ((k : ℤ) + 1) + T ((k : ℤ) - 1)) +
        ∑ j ∈ Finset.range k,
          (-1 : ℤ[T;T⁻¹]) ^ (k + 1 + j) * T ((k : ℤ) + 1 + 2 * (j : ℤ))) := by
  apply mul_left_cancel₀ T_one_add_T_neg_one_ne_zero
  rw [mul_jonesPolynomial_twoStrand_natCast k]
  have hsum :
      (∑ j ∈ Finset.range k,
        (-1 : ℤ[T;T⁻¹]) ^ (k + 1 + j) * T ((k : ℤ) + 1 + 2 * (j : ℤ))) =
        (-1 : ℤ[T;T⁻¹]) ^ (k + 1) *
          ∑ j ∈ Finset.range k, (-1 : ℤ[T;T⁻¹]) ^ j * T ((k : ℤ) + 1 + 2 * (j : ℤ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, mul_assoc]
  have htail :
      (T 1 + T (-1) : ℤ[T;T⁻¹]) *
        ((-1 : ℤ[T;T⁻¹]) ^ (k + 1) *
          ∑ j ∈ Finset.range k, (-1 : ℤ[T;T⁻¹]) ^ j * T ((k : ℤ) + 1 + 2 * (j : ℤ))) =
        T (3 * (k : ℤ)) + (-1 : ℤ[T;T⁻¹]) ^ (k + 1) * T (k : ℤ) := by
    rw [mul_left_comm, mul_alternating_T_sum k ((k : ℤ) + 1), mul_add, ← mul_assoc]
    have hsign : (-1 : ℤ[T;T⁻¹]) ^ (k + 1) * (-1 : ℤ[T;T⁻¹]) ^ (k + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hsign, one_mul, show ((k : ℤ) + 1 + 2 * (k : ℤ) - 1 : ℤ) = 3 * (k : ℤ) by omega,
      show ((k : ℤ) + 1 - 1 : ℤ) = k by omega]
  have hhead : (T 1 + T (-1) : ℤ[T;T⁻¹]) *
      ((-1 : ℤ[T;T⁻¹]) ^ k * (T ((k : ℤ) + 1) + T ((k : ℤ) - 1))) =
      (-1 : ℤ[T;T⁻¹]) ^ k * (T ((k : ℤ) + 2) + 2 * T (k : ℤ) + T ((k : ℤ) - 2)) := by
    have hp : (T 1 + T (-1) : ℤ[T;T⁻¹]) * (T ((k : ℤ) + 1) + T ((k : ℤ) - 1)) =
        T ((k : ℤ) + 2) + 2 * T (k : ℤ) + T ((k : ℤ) - 2) := by
      rw [add_mul, mul_add, mul_add, T_mul_T, T_mul_T, T_mul_T, T_mul_T,
        show (1 + ((k : ℤ) + 1) : ℤ) = (k : ℤ) + 2 by omega,
        show (1 + ((k : ℤ) - 1) : ℤ) = k by omega,
        show (-1 + ((k : ℤ) + 1) : ℤ) = k by omega,
        show (-1 + ((k : ℤ) - 1) : ℤ) = (k : ℤ) - 2 by omega]
      ring
    rw [mul_left_comm, hp]
  conv_rhs => rw [hsum, mul_neg, mul_add, hhead, htail]
  rw [pow_succ (-1 : ℤ[T;T⁻¹]) k]
  ring

private lemma mul_odd_T_sum (r : ℕ) (a : ℤ) :
    (T 1 + T (-1) : ℤ[T;T⁻¹]) *
        ∑ j ∈ Finset.range r, (T (a + 4 * (j : ℤ) + 4) - T (a + 4 * (j : ℤ) + 6)) =
      T (a + 3) - T (a + 4 * (r : ℤ) + 3) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hterm : (T 1 + T (-1) : ℤ[T;T⁻¹]) *
        (T (a + 4 * (r : ℤ) + 4) - T (a + 4 * (r : ℤ) + 6)) =
        T (a + 4 * (r : ℤ) + 3) - T (a + 4 * ((r + 1 : ℕ) : ℤ) + 3) := by
      rw [mul_sub, add_mul, add_mul, T_mul_T, T_mul_T, T_mul_T, T_mul_T,
        show (1 + (a + 4 * (r : ℤ) + 4) : ℤ) = a + 4 * (r : ℤ) + 5 by omega,
        show (-1 + (a + 4 * (r : ℤ) + 4) : ℤ) = a + 4 * (r : ℤ) + 3 by omega,
        show (1 + (a + 4 * (r : ℤ) + 6) : ℤ) = a + 4 * ((r + 1 : ℕ) : ℤ) + 3 by push_cast; omega,
        show (-1 + (a + 4 * (r : ℤ) + 6) : ℤ) = a + 4 * (r : ℤ) + 5 by omega]
      ring
    rw [hterm]
    ring

/-- Closed-form Jones polynomial of the `(2, 2r + 1)` torus knot `twoStrand (2r + 1)` (`r : ℕ`). -/
theorem jonesPolynomial_twoStrand_odd (r : ℕ) :
    (twoStrand (2 * (r : ℤ) + 1)).jonesPolynomial =
      T (2 * (r : ℤ)) +
        ∑ j ∈ Finset.range r,
          (T (2 * (r : ℤ) + 4 * (j : ℤ) + 4) - T (2 * (r : ℤ) + 4 * (j : ℤ) + 6)) := by
  apply mul_left_cancel₀ T_one_add_T_neg_one_ne_zero
  have hm := mul_jonesPolynomial_twoStrand (2 * (r : ℤ) + 1)
  have hnat : (2 * (r : ℤ) + 1).natAbs = 2 * r + 1 := by omega
  have hpow : (-1 : ℤ[T;T⁻¹]) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [hnat, hpow] at hm
  rw [hm]
  conv_rhs => rw [mul_add, add_mul, T_mul_T, T_mul_T, mul_odd_T_sum r (2 * (r : ℤ))]
  rw [show (3 * (2 * (r : ℤ) + 1) : ℤ) = 6 * (r : ℤ) + 3 by omega,
    show (2 * (r : ℤ) + 1 + 2 : ℤ) = 2 * (r : ℤ) + 3 by omega,
    show (2 * (r : ℤ) + 1 - 2 : ℤ) = 2 * (r : ℤ) - 1 by omega,
    show (1 + 2 * (r : ℤ) : ℤ) = 2 * (r : ℤ) + 1 by omega,
    show (-1 + 2 * (r : ℤ) : ℤ) = 2 * (r : ℤ) - 1 by omega,
    show (2 * (r : ℤ) + 4 * (r : ℤ) + 3 : ℤ) = 6 * (r : ℤ) + 3 by omega]
  ring

private lemma coeff_odd_tail_sum_eq_zero (n : ℕ) (a d : ℤ)
    (h : ∀ j < n, a + 4 * (j : ℤ) + 4 ≠ d ∧ a + 4 * (j : ℤ) + 6 ≠ d) :
    (∑ j ∈ Finset.range n,
      (T (a + 4 * (j : ℤ) + 4) - T (a + 4 * (j : ℤ) + 6) : ℤ[T;T⁻¹])).coeff d = 0 := by
  rw [coeff_sum_eq]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  obtain ⟨h1, h2⟩ := h j (Finset.mem_range.mp hj)
  rw [coeff_sub_eq, coeff_T_eq, coeff_T_eq]
  split_ifs <;> omega

/-- Every Laurent exponent strictly below `2r` has coefficient zero in the Jones polynomial of
`twoStrand (2r + 1)`. -/
theorem coeff_jonesPolynomial_twoStrand_odd_eq_zero_of_lt {r : ℕ} {d : ℤ}
    (hd : d < 2 * (r : ℤ)) :
    (twoStrand (2 * (r : ℤ) + 1)).jonesPolynomial.coeff d = 0 := by
  rw [jonesPolynomial_twoStrand_odd, coeff_add_eq, coeff_T_eq,
    coeff_odd_tail_sum_eq_zero r (2 * (r : ℤ)) d fun j _ ↦ ⟨by omega, by omega⟩]
  split_ifs <;> omega

/-- The minimum-degree coefficient of `V(twoStrand (2r + 1))`, at `T^(2r)`, equals `1`. -/
theorem coeff_jonesPolynomial_twoStrand_odd_min (r : ℕ) :
    (twoStrand (2 * (r : ℤ) + 1)).jonesPolynomial.coeff (2 * (r : ℤ)) = 1 := by
  rw [jonesPolynomial_twoStrand_odd, coeff_add_eq, coeff_T_eq,
    coeff_odd_tail_sum_eq_zero r (2 * (r : ℤ)) (2 * (r : ℤ)) fun j _ ↦ ⟨by omega, by omega⟩]
  simp

/-- Every Laurent exponent strictly above `6r + 2` has coefficient zero in the Jones polynomial of
`twoStrand (2r + 1)`. -/
theorem coeff_jonesPolynomial_twoStrand_odd_eq_zero_of_gt {r : ℕ} {d : ℤ}
    (hd : 6 * (r : ℤ) + 2 < d) :
    (twoStrand (2 * (r : ℤ) + 1)).jonesPolynomial.coeff d = 0 := by
  rw [jonesPolynomial_twoStrand_odd, coeff_add_eq, coeff_T_eq,
    coeff_odd_tail_sum_eq_zero r (2 * (r : ℤ)) d fun j hj ↦ ⟨by omega, by omega⟩]
  split_ifs <;> omega

/-- For `1 ≤ r`, the maximum-degree coefficient of `V(twoStrand (2r + 1))`, at `T^(6r + 2)`, equals
`-1`. -/
theorem coeff_jonesPolynomial_twoStrand_odd_max {r : ℕ} (hr : 1 ≤ r) :
    (twoStrand (2 * (r : ℤ) + 1)).jonesPolynomial.coeff (6 * (r : ℤ) + 2) = -1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := Nat.cast_add_one m
  rw [jonesPolynomial_twoStrand_odd, hm1, coeff_add_eq, coeff_T_eq, Finset.sum_range_succ,
    coeff_add_eq,
    coeff_odd_tail_sum_eq_zero m (2 * ((m : ℤ) + 1)) (6 * ((m : ℤ) + 1) + 2)
      fun j hj ↦ ⟨by omega, by omega⟩,
    coeff_sub_eq, coeff_T_eq, coeff_T_eq]
  split_ifs <;> omega

/-- Two-strand odd torus knots `twoStrand (2r₁ + 1)` and `twoStrand (2r₂ + 1)` with `r₁ ≠ r₂` are
pairwise Markov-inequivalent. -/
theorem not_markovEquiv_twoStrand_odd {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    ¬ MarkovEquiv (twoStrand (2 * (r₁ : ℤ) + 1)) (twoStrand (2 * (r₂ : ℤ) + 1)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine not_markovEquiv_of_coeff_ne (2 * (r₁ : ℤ)) ?_
    rw [coeff_jonesPolynomial_twoStrand_odd_min,
      coeff_jonesPolynomial_twoStrand_odd_eq_zero_of_lt (by omega)]
    exact one_ne_zero
  · refine not_markovEquiv_of_coeff_ne (2 * (r₂ : ℤ)) ?_
    rw [coeff_jonesPolynomial_twoStrand_odd_eq_zero_of_lt (by omega),
      coeff_jonesPolynomial_twoStrand_odd_min]
    exact zero_ne_one

/-- For `1 ≤ r`, the `(2, 2r + 1)` torus knot is not Markov equivalent to its mirror image
`twoStrand (-(2r + 1))`. -/
theorem not_markovEquiv_twoStrand_odd_neg {r : ℕ} (hr : 1 ≤ r) :
    ¬ MarkovEquiv (twoStrand (2 * (r : ℤ) + 1)) (twoStrand (-(2 * (r : ℤ) + 1))) := by
  refine not_markovEquiv_of_coeff_ne (2 * (r : ℤ)) ?_
  rw [coeff_jonesPolynomial_twoStrand_odd_min, jonesPolynomial_twoStrand_neg, coeff_invert_eq,
    coeff_jonesPolynomial_twoStrand_odd_eq_zero_of_lt (by omega)]
  exact one_ne_zero

/-- For `1 ≤ r`, the `(2, 2r + 1)` torus knot is chiral (not amphicheiral). -/
theorem not_isAmphicheiral_twoStrand_odd {r : ℕ} (hr : 1 ≤ r) :
    ¬ (twoStrand (2 * (r : ℤ) + 1)).IsAmphicheiral := by
  rw [isAmphicheiral_iff, mirror_twoStrand]; exact not_markovEquiv_twoStrand_odd_neg hr

/-- For `1 ≤ r`, the `(2, 2r + 1)` torus knot is not Markov equivalent to the one-strand unknot. -/
theorem not_markovEquiv_twoStrand_odd_unknot {r : ℕ} (hr : 1 ≤ r) :
    ¬ MarkovEquiv (twoStrand (2 * (r : ℤ) + 1)) ⟨0, 1⟩ := by
  refine not_markovEquiv_of_coeff_ne (2 * (r : ℤ)) ?_
  rw [coeff_jonesPolynomial_twoStrand_odd_min, jonesPolynomial_one_strand, coeff_one_eq]
  split_ifs <;> omega

/-! ### Positive and negative Hopf links -/

/-- The positive Hopf link `twoStrand 2` has Jones polynomial `-T - T⁵`. -/
@[simp]
theorem jonesPolynomial_twoStrand_two : (twoStrand 2).jonesPolynomial = -T 1 - T 5 := by
  have h := jonesPolynomial_twoStrand_add_two 0
  rw [zero_add, zero_add, jonesPolynomial_twoStrand_one, jonesPolynomial_twoStrand_zero] at h
  rw [h, mul_one, mul_neg, mul_add, T_mul_T, T_mul_T]
  norm_num
  ring

/-- The negative Hopf link `twoStrand (-2)` has Jones polynomial `-T⁻¹ - T⁻⁵`. -/
@[simp]
theorem jonesPolynomial_twoStrand_neg_two :
    (twoStrand (-2)).jonesPolynomial = -T (-1) - T (-5) := by
  simpa only [jonesPolynomial_twoStrand_two, map_sub, map_neg, invert_T] using
    jonesPolynomial_twoStrand_neg 2

/-- The positive and negative Hopf links are not Markov equivalent. -/
theorem not_markovEquiv_hopf_mirror : ¬ MarkovEquiv (twoStrand 2) (twoStrand (-2)) := by
  refine not_markovEquiv_of_coeff_ne 5 ?_
  rw [jonesPolynomial_twoStrand_two, jonesPolynomial_twoStrand_neg_two]
  simp only [coeff_sub_eq, coeff_neg_eq, coeff_T_eq]
  norm_num

/-- The positive Hopf link is chiral (not amphicheiral). -/
theorem not_isAmphicheiral_hopf : ¬ (twoStrand 2).IsAmphicheiral := by
  rw [isAmphicheiral_iff, mirror_twoStrand]; exact not_markovEquiv_hopf_mirror

/-- The positive Hopf link is not Markov equivalent to the two-component unlink `(1, 1)`. -/
theorem not_markovEquiv_hopf_two_unlink : ¬ MarkovEquiv (twoStrand 2) ⟨1, 1⟩ := by
  refine not_markovEquiv_of_coeff_ne 5 ?_
  rw [jonesPolynomial_twoStrand_two, jonesPolynomial_one, pow_one]
  simp only [coeff_sub_eq, coeff_neg_eq, coeff_add_eq, coeff_T_eq]
  norm_num

/-- The negative Hopf link is not Markov equivalent to the two-component unlink `(1, 1)`. -/
theorem not_markovEquiv_neg_hopf_two_unlink : ¬ MarkovEquiv (twoStrand (-2)) ⟨1, 1⟩ := by
  refine not_markovEquiv_of_coeff_ne (-5) ?_
  rw [jonesPolynomial_twoStrand_neg_two, jonesPolynomial_one, pow_one]
  simp only [coeff_sub_eq, coeff_neg_eq, coeff_add_eq, coeff_T_eq]
  norm_num

/-! ### Three-strand half-twist conjugation and stabilization helpers -/

private def halfTwistThree : BraidGroup 3 := sigma 0 * sigma 1 * sigma 0

private lemma conj_halfTwistThree_sigma_zero :
    halfTwistThree * sigma (n := 3) 0 * halfTwistThree⁻¹ = sigma 1 := by
  have hb : sigma (n := 3) 0 * sigma 1 * sigma 0 = sigma 1 * sigma 0 * sigma 1 :=
    sigma_braid (Or.inl rfl)
  calc
    halfTwistThree * sigma 0 * halfTwistThree⁻¹
        = (sigma 1 * sigma 0 * sigma 1) * sigma 0 * halfTwistThree⁻¹ := by
            rw [← hb]; rfl
    _ = sigma 1 * halfTwistThree * halfTwistThree⁻¹ := by simp only [halfTwistThree, mul_assoc]
    _ = sigma 1 := mul_inv_cancel_right (sigma 1) halfTwistThree

private lemma conj_halfTwistThree_sigma_one :
    halfTwistThree * sigma (n := 3) 1 * halfTwistThree⁻¹ = sigma 0 := by
  have hb : sigma (n := 3) 0 * sigma 1 * sigma 0 = sigma 1 * sigma 0 * sigma 1 :=
    sigma_braid (Or.inl rfl)
  calc
    halfTwistThree * sigma 1 * halfTwistThree⁻¹
        = sigma 0 * (sigma 1 * sigma 0 * sigma 1) * halfTwistThree⁻¹ := by
            simp only [halfTwistThree, mul_assoc]
    _ = sigma 0 * halfTwistThree * halfTwistThree⁻¹ := by rw [← hb]; rfl
    _ = sigma 0 := mul_inv_cancel_right (sigma 0) halfTwistThree

private lemma conj_halfTwistThree_sigma_zero_inv :
    halfTwistThree * (sigma (n := 3) 0)⁻¹ * halfTwistThree⁻¹ = (sigma 1)⁻¹ := by
  calc
    halfTwistThree * (sigma 0)⁻¹ * halfTwistThree⁻¹
        = (halfTwistThree * sigma 0 * halfTwistThree⁻¹)⁻¹ := by group
    _ = (sigma 1)⁻¹ := by rw [conj_halfTwistThree_sigma_zero]

private lemma conj_sigma_one_mul_halfTwistThree :
    (sigma (n := 3) 1 * halfTwistThree) * ((sigma 0)⁻¹ * sigma 1) *
        (sigma 1 * halfTwistThree)⁻¹ =
      sigma 0 * (sigma 1)⁻¹ := by
  calc
    (sigma (n := 3) 1 * halfTwistThree) * ((sigma 0)⁻¹ * sigma 1) * (sigma 1 * halfTwistThree)⁻¹
        = sigma 1 * ((halfTwistThree * (sigma 0)⁻¹ * halfTwistThree⁻¹) *
            (halfTwistThree * sigma 1 * halfTwistThree⁻¹)) * (sigma 1)⁻¹ := by group
    _ = sigma 1 * ((sigma 1)⁻¹ * sigma 0) * (sigma 1)⁻¹ := by
          rw [conj_halfTwistThree_sigma_zero_inv, conj_halfTwistThree_sigma_one]
    _ = sigma 0 * (sigma 1)⁻¹ := by group

private lemma sigma_zero_zpow_two : sigma (n := 3) 0 ^ (2 : ℤ) = sigma 0 * sigma 0 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, sq]

private lemma sigma_zero_zpow_three :
    sigma (n := 3) 0 ^ (3 : ℤ) = sigma 0 * sigma 0 * sigma 0 := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, pow_succ, sq]

private lemma strandIncl_sigma_zero_zpow (m : ℤ) :
    strandIncl (sigma (n := 2) 0 ^ m) = sigma (n := 3) 0 ^ m := by
  rw [map_zpow, strandIncl_sigma]; rfl

private lemma jonesPolynomial_three_sigma_zero_zpow_mul_sigma_one (m : ℤ) :
    jonesPolynomial ⟨2, sigma (n := 3) 0 ^ m * sigma 1⟩ = (twoStrand m).jonesPolynomial := by
  rw [← strandIncl_sigma_zero_zpow, show (1 : Fin 2) = Fin.last 1 from rfl,
    (IsMarkovMove.stabilize _).jonesPolynomial_eq, ← twoStrand_def]

private lemma jonesPolynomial_three_sigma_zero_zpow_mul_sigma_one_inv (m : ℤ) :
    jonesPolynomial ⟨2, sigma (n := 3) 0 ^ m * (sigma 1)⁻¹⟩ = (twoStrand m).jonesPolynomial := by
  rw [← strandIncl_sigma_zero_zpow, show (1 : Fin 2) = Fin.last 1 from rfl,
    (IsMarkovMove.stabilizeInv _).jonesPolynomial_eq, ← twoStrand_def]

private lemma jonesPolynomial_three_sigma_zero_zpow (m : ℤ) :
    jonesPolynomial ⟨2, sigma (n := 3) 0 ^ m⟩ =
      -(T 1 + T (-1)) * (twoStrand m).jonesPolynomial := by
  rw [← strandIncl_sigma_zero_zpow, jonesPolynomial_strandIncl, ← twoStrand_def]

/-! ### Trefoils, granny knot, and square knot -/

/-- The right-handed trefoil `twoStrand 3` has Jones polynomial `T² + T⁶ - T⁸`. -/
@[simp]
theorem jonesPolynomial_twoStrand_three : (twoStrand 3).jonesPolynomial = T 2 + T 6 - T 8 := by
  rw [twoStrand_def, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast,
    jonesPolynomial_sigma_pow_three]

/-- The left-handed trefoil `twoStrand (-3)` has Jones polynomial `T⁻² + T⁻⁶ - T⁻⁸`. -/
@[simp]
theorem jonesPolynomial_twoStrand_neg_three :
    (twoStrand (-3)).jonesPolynomial = T (-2) + T (-6) - T (-8) := by
  simpa only [jonesPolynomial_twoStrand_three, map_sub, map_add, invert_T] using
    jonesPolynomial_twoStrand_neg 3

/-- The granny knot Markov braid `(1, σ₀³) # (1, σ₀³)`, connected sum of two right-handed trefoil
braids on three strands. -/
@[expose] def grannyKnot : MarkovBraid := (twoStrand 3).connectedSum (twoStrand 3)

/-- Defining equation for `MarkovBraid.grannyKnot`. -/
theorem grannyKnot_def : grannyKnot = (twoStrand 3).connectedSum (twoStrand 3) := (rfl)

@[simp, grind =]
theorem predStrands_grannyKnot : grannyKnot.predStrands = 2 := (rfl)

@[simp, grind =]
theorem braid_grannyKnot :
    grannyKnot.braid =
      BraidGroup.castAdd 1 (sigma (n := 2) 0 ^ (3 : ℤ)) *
        BraidGroup.natAdd 1 (sigma (n := 2) 0 ^ (3 : ℤ)) := (rfl)

/-- The square knot Markov braid `(1, σ₀³) # (1, σ₀⁻³)`, connected sum of a right-handed trefoil
braid and a left-handed trefoil braid on three strands. -/
@[expose] def squareKnot : MarkovBraid := (twoStrand 3).connectedSum (twoStrand (-3))

/-- Defining equation for `MarkovBraid.squareKnot`. -/
theorem squareKnot_def : squareKnot = (twoStrand 3).connectedSum (twoStrand (-3)) := (rfl)

@[simp, grind =]
theorem predStrands_squareKnot : squareKnot.predStrands = 2 := (rfl)

@[simp, grind =]
theorem braid_squareKnot :
    squareKnot.braid =
      BraidGroup.castAdd 1 (sigma (n := 2) 0 ^ (3 : ℤ)) *
        BraidGroup.natAdd 1 (sigma (n := 2) 0 ^ (-3 : ℤ)) := (rfl)

/-- The granny knot braid has `1` closure component. -/
@[simp]
theorem componentCount_grannyKnot : grannyKnot.componentCount = 1 := by
  rw [grannyKnot_def, componentCount_connectedSum_eq_one_iff, componentCount_twoStrand_eq_one_iff]
  exact ⟨⟨1, by omega⟩, ⟨1, by omega⟩⟩

/-- The granny knot braid presents a knot. -/
theorem isKnot_grannyKnot : grannyKnot.IsKnot :=
  (isKnot_iff _).mpr componentCount_grannyKnot

/-- The square knot braid has `1` closure component. -/
@[simp]
theorem componentCount_squareKnot : squareKnot.componentCount = 1 := by
  simp only [squareKnot_def, componentCount_connectedSum_eq_one_iff,
    componentCount_twoStrand_eq_one_iff]
  exact ⟨⟨1, by omega⟩, ⟨-2, by omega⟩⟩

/-- The square knot braid presents a knot. -/
theorem isKnot_squareKnot : squareKnot.IsKnot :=
  (isKnot_iff _).mpr componentCount_squareKnot

/-- The granny knot has Jones polynomial `(T² + T⁶ - T⁸)²`. -/
@[simp]
theorem jonesPolynomial_grannyKnot : grannyKnot.jonesPolynomial = (T 2 + T 6 - T 8) ^ 2 := by
  rw [grannyKnot_def, jonesPolynomial_connectedSum, jonesPolynomial_twoStrand_three, sq]

/-- The square knot has Jones polynomial `(T² + T⁶ - T⁸) (T⁻² + T⁻⁶ - T⁻⁸)`. -/
@[simp]
theorem jonesPolynomial_squareKnot :
    squareKnot.jonesPolynomial = (T 2 + T 6 - T 8) * (T (-2) + T (-6) - T (-8)) := by
  rw [squareKnot_def, jonesPolynomial_connectedSum, jonesPolynomial_twoStrand_three,
    jonesPolynomial_twoStrand_neg_three]

/-- The granny knot and square knot have distinct Jones polynomials (separated at `T¹⁶`). -/
theorem jonesPolynomial_grannyKnot_ne_squareKnot :
    grannyKnot.jonesPolynomial ≠ squareKnot.jonesPolynomial := by
  intro h
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 16) h
  rw [jonesPolynomial_grannyKnot, jonesPolynomial_squareKnot, sq] at hc
  simp only [mul_sub, sub_mul, mul_add, add_mul, T_mul_T, coeff_add_eq, coeff_sub_eq,
    coeff_T_eq] at hc
  norm_num at hc

/-- The granny knot and square knot are not Markov equivalent. -/
theorem not_markovEquiv_grannyKnot_squareKnot : ¬ MarkovEquiv grannyKnot squareKnot :=
  fun h ↦ jonesPolynomial_grannyKnot_ne_squareKnot h.jonesPolynomial_eq

/-- The granny knot is chiral (not amphicheiral). -/
theorem not_isAmphicheiral_grannyKnot : ¬ grannyKnot.IsAmphicheiral := by
  intro h
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff (-16)) h.invert_jonesPolynomial
  rw [coeff_invert_eq, neg_neg, jonesPolynomial_grannyKnot, sq] at hc
  simp only [mul_sub, sub_mul, mul_add, add_mul, T_mul_T, coeff_add_eq, coeff_sub_eq,
    coeff_T_eq] at hc
  norm_num at hc

/-- The square knot is amphicheiral: conjugation by `σ₁³ Δ` in `B₃` sends its mirror image back to
itself. -/
theorem isAmphicheiral_squareKnot : squareKnot.IsAmphicheiral := by
  rw [isAmphicheiral_iff]
  have hcast : BraidGroup.castAdd 1 (sigma (n := 2) 0 ^ (3 : ℤ)) = sigma (n := 3) 0 ^ 3 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, map_pow, castAdd_sigma]; rfl
  have hnat : BraidGroup.natAdd 1 (sigma (n := 2) 0 ^ (-3 : ℤ)) =
      (sigma (n := 3) 1)⁻¹ ^ 3 := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, map_inv, map_pow,
      natAdd_sigma, inv_pow]; rfl
  have hsq : squareKnot = ⟨2, sigma (n := 3) 0 ^ 3 * (sigma 1)⁻¹ ^ 3⟩ := by
    rw [squareKnot_def, twoStrand_def, twoStrand_def, connectedSum_mk, hcast, hnat]
  have hmir : squareKnot.mirror = ⟨2, (sigma (n := 3) 0)⁻¹ ^ 3 * sigma 1 ^ 3⟩ := by
    rw [hsq, mirror_mk, map_mul, map_pow, map_pow, map_inv, mirror_sigma, mirror_sigma, inv_inv]
  let c : BraidGroup 3 := sigma 1 ^ 3 * halfTwistThree
  have h0 : halfTwistThree * (sigma (n := 3) 0)⁻¹ ^ 3 * halfTwistThree⁻¹ = (sigma 1)⁻¹ ^ 3 := by
    rw [← conj_pow, conj_halfTwistThree_sigma_zero_inv]
  have h1 : halfTwistThree * sigma (n := 3) 1 ^ 3 * halfTwistThree⁻¹ = sigma 0 ^ 3 := by
    rw [← conj_pow, conj_halfTwistThree_sigma_one]
  have hconj : c * ((sigma (n := 3) 0)⁻¹ ^ 3 * sigma 1 ^ 3) * c⁻¹ =
      sigma 0 ^ 3 * (sigma 1)⁻¹ ^ 3 := by
    calc
      c * ((sigma 0)⁻¹ ^ 3 * sigma 1 ^ 3) * c⁻¹
          = sigma 1 ^ 3 * ((halfTwistThree * (sigma 0)⁻¹ ^ 3 * halfTwistThree⁻¹) *
              (halfTwistThree * sigma 1 ^ 3 * halfTwistThree⁻¹)) * (sigma 1 ^ 3)⁻¹ := by
                simp only [c]; group
      _ = sigma 1 ^ 3 * ((sigma 1)⁻¹ ^ 3 * sigma 0 ^ 3) * (sigma 1 ^ 3)⁻¹ := by rw [h0, h1]
      _ = sigma 0 ^ 3 * (sigma 1)⁻¹ ^ 3 := by group
  rw [hmir, hsq, ← hconj]
  exact (IsMarkovMove.conj _ c).markovEquiv

/-! ### Amphicheiral figure-eight knot and Borromean rings -/

private lemma permHom_sigma_zero_mul_sigma_one_inv_apply :
    (permHom 3 (sigma 0 * (sigma 1)⁻¹) 0 = 1) ∧
      (permHom 3 (sigma 0 * (sigma 1)⁻¹) 1 = 2) ∧
      (permHom 3 (sigma 0 * (sigma 1)⁻¹) 2 = 0) := by
  have hp : permHom 3 (sigma (n := 3) 0 * (sigma 1)⁻¹) =
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := by
    rw [map_mul, map_inv, permHom_sigma, permHom_sigma, transposition_eq_swap_castSucc_succ,
      transposition_eq_swap_castSucc_succ, Equiv.swap_inv]; rfl
  rw [hp]
  decide

/-- The figure-eight knot Markov braid `β_{4_1} = (2, σ₀ σ₁⁻¹ σ₀ σ₁⁻¹)` on three strands. -/
@[expose] def figureEightBraid : MarkovBraid :=
  ⟨2, sigma 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹⟩

/-- Defining equation for `MarkovBraid.figureEightBraid`. -/
theorem figureEightBraid_def :
    figureEightBraid = ⟨2, sigma 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹⟩ := (rfl)

@[simp, grind =]
theorem predStrands_figureEightBraid : figureEightBraid.predStrands = 2 := (rfl)

@[simp, grind =]
theorem braid_figureEightBraid :
    figureEightBraid.braid = sigma (n := 3) 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹ := (rfl)

/-- The figure-eight knot braid has `1` closure component. -/
@[simp]
theorem componentCount_figureEightBraid : figureEightBraid.componentCount = 1 := by
  rw [figureEightBraid_def, componentCount_eq_orbitCount]
  change orbitCount (permHom 3 (sigma 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹)) = 1
  obtain ⟨h0, h1, h2⟩ := permHom_sigma_zero_mul_sigma_one_inv_apply
  set τ := permHom 3 (sigma (n := 3) 0 * (sigma 1)⁻¹)
  have hsq : permHom 3 (sigma (n := 3) 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹) = τ ^ 2 := by
    rw [mul_assoc (sigma 0 * (sigma 1)⁻¹), map_mul, ← sq]
  have hs02 : (τ ^ 2).SameCycle 0 2 := ⟨1, by rw [zpow_one, sq, Equiv.Perm.mul_apply, h0, h1]⟩
  have hs21 : (τ ^ 2).SameCycle 2 1 := ⟨1, by rw [zpow_one, sq, Equiv.Perm.mul_apply, h2, h0]⟩
  have hs01 : (τ ^ 2).SameCycle 0 1 := hs02.trans hs21
  rw [hsq]
  refine orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
  have hx0 : ∀ z : Fin 3, (τ ^ 2).SameCycle 0 z := fun z ↦ by
    fin_cases z
    · exact Equiv.Perm.SameCycle.refl _ 0
    · exact hs01
    · exact hs02
  exact (hx0 x).symm.trans (hx0 y)

/-- The three-strand figure-eight braid `figureEightBraid` presents a knot. -/
theorem isKnot_figureEightBraid : figureEightBraid.IsKnot :=
  (isKnot_iff _).mpr componentCount_figureEightBraid

/-- The figure-eight braid is amphicheiral: conjugation by `σ₁ Δ` in `B₃` carries its mirror image
to itself. -/
theorem isAmphicheiral_figureEightBraid : figureEightBraid.IsAmphicheiral := by
  rw [isAmphicheiral_iff, figureEightBraid_def, mirror_mk]
  have hmir : BraidGroup.mirror (sigma (n := 3) 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹) =
      ((sigma 0)⁻¹ * sigma 1) ^ 2 := by simp [sq, mul_assoc]
  let c : BraidGroup 3 := sigma 1 * halfTwistThree
  have hconj : c * ((sigma (n := 3) 0)⁻¹ * sigma 1) ^ 2 * c⁻¹ =
      sigma 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹ := by
    rw [← conj_pow, conj_sigma_one_mul_halfTwistThree, sq, ← mul_assoc]
  rw [hmir, ← hconj]
  exact (IsMarkovMove.conj _ c).markovEquiv

/-- The figure-eight knot has palindromic Jones polynomial `T⁻⁴ - T⁻² + 1 - T² + T⁴`. -/
@[simp]
theorem jonesPolynomial_figureEightBraid :
    figureEightBraid.jonesPolynomial = T (-4) - T (-2) + 1 - T 2 + T 4 := by
  have hsk := jonesPolynomial_skein (n := 2) (sigma 0) (sigma 0 * (sigma 1)⁻¹) 1
  have hpos_braid : sigma (n := 3) 0 * sigma 1 * (sigma 0 * (sigma 1)⁻¹) =
      sigma 1 * (sigma 0 ^ (1 : ℤ) * sigma 1) * (sigma 1)⁻¹ := by
    calc
      sigma (n := 3) 0 * sigma 1 * (sigma 0 * (sigma 1)⁻¹)
          = (sigma 0 * sigma 1 * sigma 0) * (sigma 1)⁻¹ := by group
      _ = (sigma 1 * sigma 0 * sigma 1) * (sigma 1)⁻¹ := by rw [sigma_braid (Or.inl rfl)]
      _ = sigma 1 * (sigma 0 ^ (1 : ℤ) * sigma 1) * (sigma 1)⁻¹ := by rw [zpow_one]; group
  have hpos : jonesPolynomial ⟨2, sigma (n := 3) 0 * sigma 1 * (sigma 0 * (sigma 1)⁻¹)⟩ = 1 := by
    rw [hpos_braid, (IsMarkovMove.conj _ _).jonesPolynomial_eq,
      jonesPolynomial_three_sigma_zero_zpow_mul_sigma_one, jonesPolynomial_twoStrand_one]
  have hneg : jonesPolynomial ⟨2, sigma (n := 3) 0 * (sigma 1)⁻¹ * (sigma 0 * (sigma 1)⁻¹)⟩ =
      figureEightBraid.jonesPolynomial := by
    rw [figureEightBraid_def]; congr 1; group
  have hzero : jonesPolynomial ⟨2, sigma (n := 3) 0 * (sigma 0 * (sigma 1)⁻¹)⟩ = -T 1 - T 5 := by
    have hb : sigma (n := 3) 0 * (sigma 0 * (sigma 1)⁻¹) = sigma 0 ^ (2 : ℤ) * (sigma 1)⁻¹ := by
      rw [sigma_zero_zpow_two, mul_assoc]
    rw [hb, jonesPolynomial_three_sigma_zero_zpow_mul_sigma_one_inv, jonesPolynomial_twoStrand_two]
  rw [hpos, hneg, hzero] at hsk
  rw [eq_of_jones_skein hsk]
  simp only [mul_one, mul_sub, sub_mul, mul_neg, T_mul_T]
  norm_num
  ring

/-- The figure-eight knot is not Markov equivalent to the one-strand unknot. -/
theorem not_markovEquiv_figureEightBraid_unknot : ¬ MarkovEquiv figureEightBraid ⟨0, 1⟩ := by
  refine not_markovEquiv_of_coeff_ne 4 ?_
  rw [jonesPolynomial_figureEightBraid, jonesPolynomial_one_strand]
  simp only [coeff_add_eq, coeff_sub_eq, coeff_one_eq, coeff_T_eq]; norm_num

/-- The figure-eight knot is not Markov equivalent to the right-handed trefoil `twoStrand 3`. -/
theorem not_markovEquiv_figureEightBraid_trefoil :
    ¬ MarkovEquiv figureEightBraid (twoStrand 3) := by
  refine not_markovEquiv_of_coeff_ne 8 ?_
  rw [jonesPolynomial_figureEightBraid, jonesPolynomial_twoStrand_three]
  simp only [coeff_add_eq, coeff_sub_eq, coeff_one_eq, coeff_T_eq]; norm_num

/-- The figure-eight knot is not Markov equivalent to the left-handed trefoil `twoStrand (-3)`. -/
theorem not_markovEquiv_figureEightBraid_neg_trefoil :
    ¬ MarkovEquiv figureEightBraid (twoStrand (-3)) := by
  refine not_markovEquiv_of_coeff_ne (-8) ?_
  rw [jonesPolynomial_figureEightBraid, jonesPolynomial_twoStrand_neg_three]
  simp only [coeff_add_eq, coeff_sub_eq, coeff_one_eq, coeff_T_eq]; norm_num

/-- The Borromean rings Markov braid `β_Borr = (2, (σ₀ σ₁⁻¹)³)` on three strands. -/
@[expose] def borromeanBraid : MarkovBraid := ⟨2, (sigma 0 * (sigma 1)⁻¹) ^ 3⟩

/-- Defining equation for `MarkovBraid.borromeanBraid`. -/
theorem borromeanBraid_def : borromeanBraid = ⟨2, (sigma 0 * (sigma 1)⁻¹) ^ 3⟩ := (rfl)

@[simp, grind =]
theorem predStrands_borromeanBraid : borromeanBraid.predStrands = 2 := (rfl)

@[simp, grind =]
theorem braid_borromeanBraid : borromeanBraid.braid = (sigma (n := 3) 0 * (sigma 1)⁻¹) ^ 3 := (rfl)

/-- The Borromean rings braid has `3` closure components. -/
@[simp]
theorem componentCount_borromeanBraid : borromeanBraid.componentCount = 3 := by
  rw [borromeanBraid_def, componentCount_eq_orbitCount]
  change orbitCount (permHom 3 ((sigma 0 * (sigma 1)⁻¹) ^ 3)) = 3
  set τ := permHom 3 (sigma (n := 3) 0 * (sigma 1)⁻¹)
  obtain ⟨h0, h1, h2⟩ : τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0 :=
    permHom_sigma_zero_mul_sigma_one_inv_apply
  have hcube : permHom 3 ((sigma (n := 3) 0 * (sigma 1)⁻¹) ^ 3) = 1 := by
    rw [map_pow]
    refine Equiv.ext fun x ↦ ?_
    change τ (τ (τ x)) = x
    rcases x with ⟨_ | _ | _ | n, hn⟩
    · exact (congrArg (fun z ↦ τ (τ z)) h0).trans ((congrArg τ h1).trans h2)
    · exact (congrArg (fun z ↦ τ (τ z)) h1).trans ((congrArg τ h2).trans h0)
    · exact (congrArg (fun z ↦ τ (τ z)) h2).trans ((congrArg τ h0).trans h1)
    · omega
  rw [hcube, orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The Borromean rings braid does not present a knot. -/
theorem not_isKnot_borromeanBraid : ¬ borromeanBraid.IsKnot := by
  rw [isKnot_iff, componentCount_borromeanBraid]; decide

/-- The Borromean rings braid is amphicheiral: conjugation by `σ₁ Δ` in `B₃` carries its mirror
image to itself. -/
theorem isAmphicheiral_borromeanBraid : borromeanBraid.IsAmphicheiral := by
  rw [isAmphicheiral_iff, borromeanBraid_def, mirror_mk]
  have hmir : BraidGroup.mirror ((sigma (n := 3) 0 * (sigma 1)⁻¹) ^ 3) =
      ((sigma 0)⁻¹ * sigma 1) ^ 3 := by simp
  let c : BraidGroup 3 := sigma 1 * halfTwistThree
  have hconj : c * ((sigma (n := 3) 0)⁻¹ * sigma 1) ^ 3 * c⁻¹ = (sigma 0 * (sigma 1)⁻¹) ^ 3 := by
    rw [← conj_pow, conj_sigma_one_mul_halfTwistThree]
  rw [hmir, ← hconj]
  exact (IsMarkovMove.conj _ c).markovEquiv

/-- The Borromean rings have Jones polynomial
`-T⁻⁶ + 3 T⁻⁴ - 2 T⁻² + 4 - 2 T² + 3 T⁴ - T⁶`. -/
@[simp]
theorem jonesPolynomial_borromeanBraid :
    borromeanBraid.jonesPolynomial =
      -T (-6) + 3 * T (-4) - 2 * T (-2) + 4 - 2 * T 2 + 3 * T 4 - T 6 := by
  let w₂ : BraidGroup 3 := sigma 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹
  have hsk2 := jonesPolynomial_skein (n := 2) (sigma 0 ^ (2 : ℤ)) (sigma 0 * (sigma 1)⁻¹) 1
  have h2_pos_braid : sigma (n := 3) 0 ^ (2 : ℤ) * sigma 1 * (sigma 0 * (sigma 1)⁻¹) =
      (sigma 0)⁻¹ * (sigma 0 ^ (2 : ℤ) * sigma 1) * ((sigma 0)⁻¹)⁻¹ := by
    calc
      sigma (n := 3) 0 ^ (2 : ℤ) * sigma 1 * (sigma 0 * (sigma 1)⁻¹)
          = sigma 0 * (sigma 0 * sigma 1 * sigma 0) * (sigma 1)⁻¹ := by
              rw [sigma_zero_zpow_two]; group
      _ = sigma 0 * (sigma 1 * sigma 0 * sigma 1) * (sigma 1)⁻¹ := by rw [sigma_braid (Or.inl rfl)]
      _ = (sigma 0)⁻¹ * (sigma 0 ^ (2 : ℤ) * sigma 1) * ((sigma 0)⁻¹)⁻¹ := by
            rw [sigma_zero_zpow_two]; group
  have h2_pos : jonesPolynomial ⟨2,
      sigma (n := 3) 0 ^ (2 : ℤ) * sigma 1 * (sigma 0 * (sigma 1)⁻¹)⟩ = -T 1 - T 5 := by
    rw [h2_pos_braid, (IsMarkovMove.conj _ _).jonesPolynomial_eq,
      jonesPolynomial_three_sigma_zero_zpow_mul_sigma_one, jonesPolynomial_twoStrand_two]
  have h2_neg_braid : sigma (n := 3) 0 ^ (2 : ℤ) * (sigma 1)⁻¹ * (sigma 0 * (sigma 1)⁻¹) =
      sigma 0 * w₂ := by rw [sigma_zero_zpow_two]; simp only [w₂, mul_assoc]
  have h2_zero : jonesPolynomial ⟨2, sigma (n := 3) 0 ^ (2 : ℤ) * (sigma 0 * (sigma 1)⁻¹)⟩ =
      T 2 + T 6 - T 8 := by
    have hb : sigma (n := 3) 0 ^ (2 : ℤ) * (sigma 0 * (sigma 1)⁻¹) =
        sigma 0 ^ (3 : ℤ) * (sigma 1)⁻¹ := by
      rw [sigma_zero_zpow_two, sigma_zero_zpow_three]; group
    rw [hb, jonesPolynomial_three_sigma_zero_zpow_mul_sigma_one_inv,
      jonesPolynomial_twoStrand_three]
  rw [h2_pos, h2_neg_braid, h2_zero] at hsk2
  have hgamma := eq_of_jones_skein hsk2
  have hsk1 := jonesPolynomial_skein (n := 2) (sigma 0) w₂ 1
  have h1_pos_braid : sigma (n := 3) 0 * sigma 1 * w₂ =
      sigma 1 * sigma 0 ^ (2 : ℤ) * (sigma 1)⁻¹ := by
    calc
      sigma (n := 3) 0 * sigma 1 * w₂
          = (sigma 0 * sigma 1 * sigma 0) * ((sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹) := by
              simp only [w₂, mul_assoc]
      _ = (sigma 1 * sigma 0 * sigma 1) * ((sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹) := by
            rw [sigma_braid (Or.inl rfl)]
      _ = sigma 1 * sigma 0 ^ (2 : ℤ) * (sigma 1)⁻¹ := by rw [sigma_zero_zpow_two]; group
  have h1_pos : jonesPolynomial ⟨2, sigma (n := 3) 0 * sigma 1 * w₂⟩ =
      -(T 1 + T (-1)) * (-T 1 - T 5) := by
    rw [h1_pos_braid, (IsMarkovMove.conj _ _).jonesPolynomial_eq,
      jonesPolynomial_three_sigma_zero_zpow, jonesPolynomial_twoStrand_two]
  have h1_neg : jonesPolynomial ⟨2, sigma (n := 3) 0 * (sigma 1)⁻¹ * w₂⟩ =
      borromeanBraid.jonesPolynomial := by
    rw [borromeanBraid_def]; congr 1
    simp only [w₂, pow_succ, pow_zero, one_mul, mul_assoc]
  rw [h1_pos, h1_neg, hgamma] at hsk1
  rw [eq_of_jones_skein hsk1]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_add_rev, neg_sub, neg_neg,
    T_mul_T]
  norm_num
  ring

/-- The Borromean rings are not Markov equivalent to the three-component unlink `(2, 1)`. -/
theorem not_markovEquiv_borromeanBraid_three_unlink : ¬ MarkovEquiv borromeanBraid ⟨2, 1⟩ := by
  refine not_markovEquiv_of_coeff_ne 0 ?_
  have h21 : (⟨2, 1⟩ : MarkovBraid).jonesPolynomial = T (-2) + (1 + 1) + T 2 := by
    rw [jonesPolynomial_one, sq]
    simp only [neg_mul, mul_neg, mul_add, add_mul, T_mul_T]
    norm_num
    ring
  have hb : borromeanBraid.jonesPolynomial =
      -T (-6) + (1 + 1 + 1) * T (-4) - (1 + 1) * T (-2) + (1 + 1 + 1 + 1) -
        (1 + 1) * T 2 + (1 + 1 + 1) * T 4 - T 6 := by
    rw [jonesPolynomial_borromeanBraid]; ring
  rw [hb, h21]
  simp only [add_mul, one_mul, coeff_add_eq, coeff_sub_eq, coeff_neg_eq, coeff_one_eq, coeff_T_eq]
  norm_num

end MarkovBraid

end TauCeti
