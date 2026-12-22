module

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.NonAssoc.Series

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Left Novikov Series, Osborn's Lemma, Shestakov–Zhang Theorems, and Towers' Radical

Characteristic-free structural theory of nilpotency and solvability for left Novikov algebras over
arbitrary commutative rings and fields:

1. **Osborn's lemma and ideal closure** (`LeftNovikovAlgebra`):
   - `isTwoSidedIdealSubmodule_mulSubmodule`: the product `B * C` of two two-sided ideals is a
     two-sided ideal, whence all `subLowerPower`, `subRightPower`, `subLeftPower`, and
     `subDerivedSeries` terms of a two-sided ideal remain two-sided ideals, and the sum of two
     nilpotent two-sided ideals is nilpotent (`isNilpotent_sup`).
2. **Shestakov–Zhang equivalence and Itô's theorem**:
   - Concise lower central series recursion (`subLowerPower_succ_eq_for_submodule`) and
     `subLowerPower_square_le_rightPower`: `(A²)^m ≤ A_L^{m+1}`.
   - `subRightPower_three_pow_le_derivedSeries`: `(A^{(m)})_L^{3^n} ≤ A^{(m+n)}`.
   - `nilpotent_solvable_tfae` (Shestakov–Zhang Theorem 3.3): `A` is right-nilpotent iff `A²` is
     nilpotent iff `A` is solvable; plus `isNilpotent_iff_isSolvable_and_isLeftNilpotent`.
   - `ito_derivedSeries_two_eq_bot` / `ito_four_mul_eq_zero`: Shestakov–Zhang Itô's theorem for
     `A = S + T` with `S * S = ⊥` and `T * T = ⊥`.
3. **Towers' nilpotent radical and separation witnesses**:
   - `exists_greatest_nilpotent_ideal`, `nilpotentRadical`, and
     `isNilpotent_iff_nilpotentRadical_eq_top` for finite-dimensional left Novikov algebras.
   - Two-dimensional witnesses over `ℚ`: `nonNilpotentSolvableMul` (right-nilpotent and solvable,
     not nilpotent) and `nilpotentTwoDimMul` (nilpotent of index 3).

## Main declarations

- `LeftNovikovAlgebra.isTwoSidedIdealSubmodule_mulSubmodule`,
  `LeftNovikovAlgebra.isTwoSidedIdealSubmodule_subLowerPower`, `LeftNovikovAlgebra.isNilpotent_sup`,
  `LeftNovikovAlgebra.subRightPower_three_pow_le_derivedSeries`,
  `LeftNovikovAlgebra.subLowerPower_square_le_rightPower`,
  `LeftNovikovAlgebra.nilpotent_solvable_tfae`,
  `LeftNovikovAlgebra.ito_derivedSeries_two_eq_bot`, `LeftNovikovAlgebra.ito_four_mul_eq_zero`,
  `LeftNovikovAlgebra.exists_greatest_nilpotent_ideal`, `LeftNovikovAlgebra.nilpotentRadical`,
  `LeftNovikovAlgebra.isNilpotent_iff_nilpotentRadical_eq_top`
- `LeftNovikovAlgebra.nonNilpotentSolvableMul`, `LeftNovikovAlgebra.nilpotentTwoDimMul`

## References

* Jiarou Jin, Yanyong Hong, *Solvability and nilpotency of transposed Novikov-Poisson algebras*,
  arXiv:2607.00323 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace LeftNovikovAlgebra

open NonAssocAlgebra

/-! ### 1. Osborn's lemma and ideal closure -/

section Ideals
variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

/-- **Osborn's lemma** (characteristic-free): the product `B * C` of two two-sided ideals of a
left Novikov algebra is again a two-sided ideal. -/
theorem isTwoSidedIdealSubmodule_mulSubmodule {B C : Submodule R A}
    (hB : IsTwoSidedIdealSubmodule R B) (hC : IsTwoSidedIdealSubmodule R C) :
    IsTwoSidedIdealSubmodule R (mulSubmodule R B C) := by
  refine ⟨fun a z hz ↦ ?_, fun z hz a ↦ ?_⟩
  · induction hz using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨b, hb, c, hc, rfl⟩
      have hass := LeftPreLieRing.assoc_symm a b c
      simp only [associator_apply] at hass
      have heq : a * (b * c) = (a * b) * c - (b * a) * c + b * (a * c) := by grind
      rw [heq]
      exact (mulSubmodule R B C).add_mem
        ((mulSubmodule R B C).sub_mem (mul_mem_mulSubmodule (hB.1 a b hb) hc)
          (mul_mem_mulSubmodule (hB.2 b hb a) hc))
        (mul_mem_mulSubmodule hb (hC.1 a c hc))
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
    | smul r _ _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
  · induction hz using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨b, hb, c, hc, rfl⟩
      rw [LeftNovikovRing.mul_right_comm]; exact mul_mem_mulSubmodule (hB.2 b hb a) hc
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
    | smul r _ _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

/-- Every lower power of a two-sided ideal of a left Novikov algebra is a two-sided ideal. -/
theorem isTwoSidedIdealSubmodule_subLowerPower {I : Submodule R A}
    (hI : IsTwoSidedIdealSubmodule R I) (k : ℕ) :
    IsTwoSidedIdealSubmodule R (subLowerPower R I k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simpa using hI
    · simpa using hI
    · rw [subLowerPower_eq_iSup R I (by omega)]
      refine IsTwoSidedIdealSubmodule.biSup (fun i ↦ i ∈ Finset.Ico 1 (k + 2)) _ fun i hi ↦ ?_
      simp only [Finset.mem_Ico] at hi
      exact isTwoSidedIdealSubmodule_mulSubmodule (ih i (by omega)) (ih (k + 2 - i) (by omega))

theorem isTwoSidedIdealSubmodule_subRightPower {I : Submodule R A}
    (hI : IsTwoSidedIdealSubmodule R I) (k : ℕ) :
    IsTwoSidedIdealSubmodule R (subRightPower R I k) := by
  rcases k with _ | _ | k
  · exact hI
  · exact hI
  · induction k with
    | zero => exact isTwoSidedIdealSubmodule_mulSubmodule hI hI
    | succ k ih =>
      rw [subRightPower_succ R I (by omega)]; exact isTwoSidedIdealSubmodule_mulSubmodule ih hI

theorem isTwoSidedIdealSubmodule_subLeftPower {I : Submodule R A}
    (hI : IsTwoSidedIdealSubmodule R I) (k : ℕ) :
    IsTwoSidedIdealSubmodule R (subLeftPower R I k) := by
  rcases k with _ | _ | k
  · exact hI
  · exact hI
  · induction k with
    | zero => exact isTwoSidedIdealSubmodule_mulSubmodule hI hI
    | succ k ih =>
      rw [subLeftPower_succ R I (by omega)]; exact isTwoSidedIdealSubmodule_mulSubmodule hI ih

theorem isTwoSidedIdealSubmodule_subDerivedSeries {I : Submodule R A}
    (hI : IsTwoSidedIdealSubmodule R I) (m : ℕ) :
    IsTwoSidedIdealSubmodule R (subDerivedSeries R I m) := by
  induction m with
  | zero => exact hI
  | succ m ih => rw [subDerivedSeries_succ]; exact isTwoSidedIdealSubmodule_mulSubmodule ih ih

theorem isTwoSidedIdealSubmodule_rightPower (k : ℕ) :
    IsTwoSidedIdealSubmodule R (rightPower R A k) := by
  rw [← subRightPower_top R k]
  exact isTwoSidedIdealSubmodule_subRightPower (isTwoSidedIdealSubmodule_top R) k

theorem isTwoSidedIdealSubmodule_leftPower (k : ℕ) :
    IsTwoSidedIdealSubmodule R (leftPower R A k) := by
  rw [← subLeftPower_top R k]
  exact isTwoSidedIdealSubmodule_subLeftPower (isTwoSidedIdealSubmodule_top R) k

theorem isTwoSidedIdealSubmodule_derivedSeries (m : ℕ) :
    IsTwoSidedIdealSubmodule R (derivedSeries R A m) := by
  rw [← subDerivedSeries_top R m]
  exact isTwoSidedIdealSubmodule_subDerivedSeries (isTwoSidedIdealSubmodule_top R) m

/-- In a left Novikov algebra, the sum of two nilpotent two-sided ideals is nilpotent. -/
theorem isNilpotent_sup {I J : Submodule R A}
    (hI : IsTwoSidedIdealSubmodule R I) (hJ : IsTwoSidedIdealSubmodule R J)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hIa : subLowerPower R I a = ⊥) (hJb : subLowerPower R J b = ⊥) :
    subLowerPower R (I ⊔ J) (a + b - 1) = ⊥ :=
  isNilpotent_sup_of_subLowerPower_ideal
    (fun k _ ↦ isTwoSidedIdealSubmodule_subLowerPower hI k)
    (fun k _ ↦ isTwoSidedIdealSubmodule_subLowerPower hJ k) ha hb hIa hJb

end Ideals

/-! ### 2. Shestakov–Zhang equivalence -/

section ShestakovZhangTFAE
variable (R A : Type*) [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

private theorem subLowerPower_succ_eq_step1 {S : Submodule R A}
    {m i : ℕ} (him : i + 2 ≤ m)
    (hrec : subLowerPower R S (i + 2) =
      mulSubmodule R S (subLowerPower R S (i + 1)) ⊔
      mulSubmodule R (subLowerPower R S (i + 1)) S)
    (hprev : mulSubmodule R (subLowerPower R S (i + 1)) (subLowerPower R S (m - i)) ≤
      mulSubmodule R S (subLowerPower R S m) ⊔ mulSubmodule R (subLowerPower R S m) S) :
    mulSubmodule R (subLowerPower R S (i + 2)) (subLowerPower R S (m + 1 - (i + 2))) ≤
      mulSubmodule R S (subLowerPower R S m) ⊔ mulSubmodule R (subLowerPower R S m) S := by
  let T := mulSubmodule R S (subLowerPower R S m) ⊔ mulSubmodule R (subLowerPower R S m) S
  rw [hrec]
  have hL1 : mulSubmodule R (mulSubmodule R S (subLowerPower R S (i + 1)))
      (subLowerPower R S (m + 1 - (i + 2))) ≤ T := by
    rw [mulSubmodule_le_iff]; intro u hu y hy
    induction hu using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, ha, b, hb, rfl⟩
      have hass := LeftPreLieRing.assoc_symm a b y
      simp only [associator_apply] at hass
      have heq : (a * b) * y = a * (b * y) + (b * y) * a - b * (a * y) := by
        have hrc := LeftNovikovRing.mul_right_comm b a y; grind
      have hby0 : b * y ∈ subLowerPower R S ((i + 1) + (m + 1 - (i + 2))) :=
        mul_mem_subLowerPower (by omega) (by omega) hb hy
      have hby : b * y ∈ subLowerPower R S m := by
        rwa [show (i + 1) + (m + 1 - (i + 2)) = m by omega] at hby0
      have hay0 : a * y ∈ subLowerPower R S (1 + (m + 1 - (i + 2))) :=
        mul_mem_subLowerPower le_rfl (by omega) (by simpa [subLowerPower_one] using ha) hy
      have hay : a * y ∈ subLowerPower R S (m - i) := by
        rwa [show 1 + (m + 1 - (i + 2)) = m - i by omega] at hay0
      rw [heq]
      exact T.sub_mem (T.add_mem (Submodule.mem_sup_left (mul_mem_mulSubmodule ha hby))
        (Submodule.mem_sup_right (mul_mem_mulSubmodule hby ha)))
        (hprev (mul_mem_mulSubmodule hb hay))
    | zero => rw [zero_mul]; exact T.zero_mem
    | add _ _ _ _ hu hv => rw [add_mul]; exact T.add_mem hu hv
    | smul r _ _ hu => rw [smul_mul_assoc]; exact T.smul_mem r hu
  have hL2 : mulSubmodule R (mulSubmodule R (subLowerPower R S (i + 1)) S)
      (subLowerPower R S (m + 1 - (i + 2))) ≤ T := by
    rw [mulSubmodule_le_iff]; intro u hu y hy
    induction hu using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨b, hb, a, ha, rfl⟩
      rw [LeftNovikovRing.mul_right_comm]
      have hby0 : b * y ∈ subLowerPower R S ((i + 1) + (m + 1 - (i + 2))) :=
        mul_mem_subLowerPower (by omega) (by omega) hb hy
      have hby : b * y ∈ subLowerPower R S m := by
        rwa [show (i + 1) + (m + 1 - (i + 2)) = m by omega] at hby0
      exact Submodule.mem_sup_right (mul_mem_mulSubmodule hby ha)
    | zero => rw [zero_mul]; exact T.zero_mem
    | add _ _ _ _ hu hv => rw [add_mul]; exact T.add_mem hu hv
    | smul r _ _ hu => rw [smul_mul_assoc]; exact T.smul_mem r hu
  exact mulSubmodule_sup_left_le hL1 hL2

private theorem subLowerPower_succ_eq_all (S : Submodule R A) {m : ℕ}
    (hih : ∀ j, 1 ≤ j → j < m → subLowerPower R S (j + 1) =
      mulSubmodule R S (subLowerPower R S j) ⊔ mulSubmodule R (subLowerPower R S j) S)
    {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    mulSubmodule R (subLowerPower R S i) (subLowerPower R S (m + 1 - i)) ≤
      mulSubmodule R S (subLowerPower R S m) ⊔ mulSubmodule R (subLowerPower R S m) S := by
  induction i using Nat.strong_induction_on with
  | ind i ihi =>
    rcases i with _ | _ | i
    · omega
    · rw [subLowerPower_one, show m + 1 - 1 = m by omega]; exact le_sup_left
    · have hrec := hih (i + 1) (by omega) (by omega)
      have hprev : mulSubmodule R (subLowerPower R S (i + 1)) (subLowerPower R S (m - i)) ≤
          mulSubmodule R S (subLowerPower R S m) ⊔ mulSubmodule R (subLowerPower R S m) S := by
        rw [show m - i = m + 1 - (i + 1) by omega]
        exact ihi (i + 1) (by omega) (by omega) (by omega)
      exact subLowerPower_succ_eq_step1 R A him hrec hprev

theorem subLowerPower_succ_eq_for_submodule (S : Submodule R A) {k : ℕ} (hk : 1 ≤ k) :
    subLowerPower R S (k + 1) =
      mulSubmodule R S (subLowerPower R S k) ⊔ mulSubmodule R (subLowerPower R S k) S := by
  have hmain : ∀ m : ℕ, ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 →
      subLowerPower R S (j + 1) =
        mulSubmodule R S (subLowerPower R S j) ⊔ mulSubmodule R (subLowerPower R S j) S := by
    intro m
    induction m with
    | zero =>
      intro j hj1 hjle
      have : j = 1 := by omega
      subst this; simp
    | succ m ih =>
      intro j hj1 hjle
      by_cases hj : j = m + 2
      · subst hj
        have h1 : mulSubmodule R S (subLowerPower R S (m + 2)) ≤
            subLowerPower R S (m + 2 + 1) := by
          have h := mulSubmodule_subLowerPower_le (S := S) (i := 1) (j := m + 2) le_rfl (by omega)
          rw [subLowerPower_one] at h
          rwa [show 1 + (m + 2) = m + 2 + 1 by omega] at h
        have h2 : mulSubmodule R (subLowerPower R S (m + 2)) S ≤
            subLowerPower R S (m + 2 + 1) := by
          have h := mulSubmodule_subLowerPower_le (S := S) (i := m + 2) (j := 1) (by omega) le_rfl
          rwa [subLowerPower_one] at h
        refine le_antisymm ?_ (sup_le h1 h2)
        rw [subLowerPower_eq_iSup R S (by omega)]
        refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
        exact subLowerPower_succ_eq_all R A S (m := m + 2)
          (fun r hr1 hrm ↦ ih r hr1 (by omega)) hi.1 (by omega)
      · exact ih j hj1 (by omega)
  exact hmain (k - 1) k hk (by omega)

private theorem subRightPower_four_derivedSeries_le (m : ℕ) :
    subRightPower R (derivedSeries R A m) 4 ≤
      mulSubmodule R (derivedSeries R A m) (derivedSeries R A (m + 1)) := by
  have hS₁ideal : IsTwoSidedIdealSubmodule R (derivedSeries R A (m + 1)) :=
    isTwoSidedIdealSubmodule_derivedSeries (m + 1)
  have hS₁le : derivedSeries R A (m + 1) ≤ derivedSeries R A m := by
    rw [← subDerivedSeries_top R (m + 1), ← subDerivedSeries_top R m]
    exact subDerivedSeries_antitone R le_top (Nat.le_succ m)
  have hmul : ∀ a ∈ derivedSeries R A m, ∀ b ∈ derivedSeries R A m,
      ∀ c ∈ derivedSeries R A m, ∀ d ∈ derivedSeries R A m,
      ((a * b) * c) * d ∈ mulSubmodule R (derivedSeries R A m) (derivedSeries R A (m + 1)) := by
    intro a ha b hb c hc d hd
    have hass := LeftPreLieRing.assoc_symm (a * b) c d
    have hrc := LeftNovikovRing.mul_right_comm c (a * b) d
    simp only [associator_apply] at hass
    have heq : ((a * b) * c) * d = (a * b) * (c * d) + (c * d) * (a * b) - c * ((a * b) * d) := by
      grind
    have hab : a * b ∈ derivedSeries R A (m + 1) := mul_mem_mulSubmodule ha hb
    have hcd : c * d ∈ derivedSeries R A (m + 1) := mul_mem_mulSubmodule hc hd
    rw [heq]
    exact (mulSubmodule R (derivedSeries R A m) (derivedSeries R A (m + 1))).sub_mem
      ((mulSubmodule R (derivedSeries R A m) (derivedSeries R A (m + 1))).add_mem
        (mul_mem_mulSubmodule (hS₁le hab) hcd) (mul_mem_mulSubmodule (hS₁le hcd) hab))
      (mul_mem_mulSubmodule hc (hS₁ideal.2 _ hab d))
  have h3 : subRightPower R (derivedSeries R A m) 3 ≤
      mulSubmodule R (derivedSeries R A (m + 1)) (derivedSeries R A m) := by
    change mulSubmodule R (mulSubmodule R (derivedSeries R A m) (derivedSeries R A m))
      (derivedSeries R A m) ≤ mulSubmodule R (derivedSeries R A (m + 1)) (derivedSeries R A m)
    rw [derivedSeries_succ]
  rw [subRightPower_succ R (derivedSeries R A m) (by omega)]
  refine le_trans (mulSubmodule_mono h3 le_rfl) ?_
  rw [mulSubmodule_le_iff]; intro u hu d hd
  induction hu using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨v, hv, c, hc, rfl⟩; rw [derivedSeries_succ] at hv
    induction hv using Submodule.span_induction with
    | mem _ h' => rcases h' with ⟨a, ha, b, hb, rfl⟩; exact hmul a ha b hb c hc d hd
    | zero => rw [zero_mul, zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [add_mul, add_mul]; exact Submodule.add_mem _ hx hy
    | smul r _ _ hx => rw [smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

theorem subRightPower_derivedSeries_le (m : ℕ) {q : ℕ} (hq : 4 ≤ q) :
    subRightPower R (derivedSeries R A m) q ≤
      mulSubmodule R (subRightPower R (derivedSeries R A m) (q - 3))
        (derivedSeries R A (m + 1)) := by
  let S := derivedSeries R A m
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq; clear hq
  induction k with
  | zero => simpa using subRightPower_four_derivedSeries_le R A m
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, show k + 1 + 4 - 3 = (k + 4 - 3) + 1 by omega,
      subRightPower_succ R S (by omega)]
    refine le_trans (mulSubmodule_mono ih le_rfl) ?_
    rw [mulSubmodule_le_iff]; intro u hu c hc
    induction hu using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨x, hx, y, hy, rfl⟩; rw [LeftNovikovRing.mul_right_comm]
      have hx' : x * c ∈ subRightPower R S (k + 4 - 3 + 1) := by
        rw [subRightPower_succ R S (by omega)]; exact mul_mem_mulSubmodule hx hc
      exact mul_mem_mulSubmodule hx' hy
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ hp hq' => rw [add_mul]; exact Submodule.add_mem _ hp hq'
    | smul r _ _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hp

theorem subRightPower_three_mul_derivedSeries_le (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    subRightPower R (derivedSeries R A m) (3 * n) ≤
      subRightPower R (derivedSeries R A (m + 1)) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction k with
  | zero =>
    rw [Nat.mul_one, subRightPower_one]
    have hS₁ : IsTwoSidedIdealSubmodule R (derivedSeries R A (m + 1)) :=
      isTwoSidedIdealSubmodule_derivedSeries (m + 1)
    have h2 : subRightPower R (derivedSeries R A m) 2 = derivedSeries R A (m + 1) := by
      rw [subRightPower_succ R _ (by omega), subRightPower_one, derivedSeries_succ]
    rw [subRightPower_succ R _ (by omega), h2]
    exact mulSubmodule_le_iff.mpr fun _ hx y _ ↦ hS₁.2 _ hx y
  | succ k ih =>
    rw [show 3 * (k + 1 + 1) = 3 * (k + 1) + 3 by omega,
      subRightPower_succ R (derivedSeries R A (m + 1)) (by omega)]
    refine le_trans (subRightPower_derivedSeries_le R A m (by omega)) ?_
    rw [show 3 * (k + 1) + 3 - 3 = 3 * (k + 1) by omega]
    exact mulSubmodule_mono ih le_rfl

/-- Characteristic-free Shestakov–Zhang inclusion: `(A^{(m)})_L^{3^n} ≤ A^{(m + n)}`. -/
theorem subRightPower_three_pow_le_derivedSeries (m n : ℕ) :
    subRightPower R (derivedSeries R A m) (3 ^ n) ≤ derivedSeries R A (m + n) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm, show m + (n + 1) = (m + 1) + n by omega]
    exact le_trans (subRightPower_three_mul_derivedSeries_le R A m (Nat.one_le_pow _ _ (by omega)))
      (ih (m + 1))

/-- Characteristic-free inclusion: `(A²)^m ≤ A_L^{m+1}` for all `m ≥ 1`. -/
theorem subLowerPower_square_le_rightPower {m : ℕ} (hm : 1 ≤ m) :
    subLowerPower R (squareSubmodule R A) m ≤ rightPower R A (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero =>
    rw [subLowerPower_one, rightPower_succ R A (by omega), rightPower_one, squareSubmodule_def]
  | succ k ih =>
    rw [subLowerPower_succ_eq_for_submodule R A (squareSubmodule R A) (by omega)]
    have hrhs : mulSubmodule R (subLowerPower R (squareSubmodule R A) (k + 1))
        (squareSubmodule R A) ≤ rightPower R A (k + 1 + 1 + 1) := by
      rw [rightPower_succ R A (by omega)]; exact mulSubmodule_mono ih le_top
    have hlhs : mulSubmodule R (squareSubmodule R A)
        (subLowerPower R (squareSubmodule R A) (k + 1)) ≤ rightPower R A (k + 1 + 1 + 1) := by
      refine le_trans (mulSubmodule_mono le_rfl ih) ?_
      rw [squareSubmodule_def, mulSubmodule_le_iff]; intro u hu z hz
      induction hu using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, _, b, _, rfl⟩
        rw [LeftNovikovRing.mul_right_comm, rightPower_succ R A (by omega)]
        exact mul_mem_mulSubmodule ((isTwoSidedIdealSubmodule_rightPower (k + 1 + 1)).1 a z hz)
          Submodule.mem_top
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add _ _ _ _ hp hq => rw [add_mul]; exact Submodule.add_mem _ hp hq
      | smul r _ _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hp
    exact sup_le hlhs hrhs

/-- **Shestakov–Zhang Theorem 3.3** (characteristic-free): for any left Novikov algebra `A`,
`A` is right-nilpotent iff `A²` is nilpotent iff `A` is solvable. -/
theorem nilpotent_solvable_tfae :
    List.TFAE
      [IsRightNilpotent R A,
       (∃ k ≥ 1, subLowerPower R (squareSubmodule R A) k = ⊥),
       IsSolvable R A] := by
  tfae_have 1 → 2 := fun ⟨k, hk, hbot⟩ ↦
    ⟨k, hk, le_bot_iff.mp (hbot ▸ le_trans (subLowerPower_square_le_rightPower R A hk) (by
      rw [← subRightPower_top R (k + 1), ← subRightPower_top R k]
      exact subRightPower_antitone R le_top hk (by omega)))⟩
  tfae_have 2 → 3 := fun ⟨k, hk1, hk⟩ ↦ by
    refine ⟨k + 1, le_bot_iff.mp ?_⟩
    have hle : ∀ n : ℕ, derivedSeries R A (n + 1) ≤ subDerivedSeries R (squareSubmodule R A) n := by
      intro n; induction n with
      | zero => rw [derivedSeries_one, subDerivedSeries_zero]
      | succ n ih => rw [derivedSeries_succ, subDerivedSeries_succ]; exact mulSubmodule_mono ih ih
    refine le_trans (le_trans (hle k) (subDerivedSeries_le_subLowerPower R (squareSubmodule R A) k))
      ?_
    exact le_trans (subLowerPower_antitone R
      (mulSubmodule_le_iff.mpr fun _ _ _ _ ↦ mul_mem_squareSubmodule _ _)
      hk1 (Nat.le_of_lt Nat.lt_two_pow_self)) hk.le
  tfae_have 3 → 1 := fun ⟨n, hn⟩ ↦ ⟨3 ^ n, Nat.one_le_pow _ _ (by omega), by
    rw [← subRightPower_top R (3 ^ n)]
    have h0 := subRightPower_three_pow_le_derivedSeries R A 0 n
    simp only [derivedSeries_zero, zero_add] at h0
    rw [hn] at h0; exact le_bot_iff.mp h0⟩
  tfae_finish

/-- Equivalence between solvability of `A` and nilpotency of the subalgebra `A²`. -/
theorem isNilpotent_square_iff_isSolvable (S : NonUnitalSubalgebra R A)
    (hS : S.toSubmodule = squareSubmodule R A) : IsNilpotent R S ↔ IsSolvable R A := by
  rw [isNilpotent_subalgebra_iff R S, hS]
  exact (nilpotent_solvable_tfae R A).out 2 3

end ShestakovZhangTFAE

/-! ### 3. Itô's theorem and Towers' nilpotent radical -/

section Ito
variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

private theorem ito_mix {S T : Submodule R A}
    (hS0 : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ * a₂ = 0) (hT0 : ∀ b₁ ∈ T, ∀ b₂ ∈ T, b₁ * b₂ = 0)
    {a₁ a₂ b₁ b₂ : A} (ha₁ : a₁ ∈ S) (_hb₁ : b₁ ∈ T) (_hb₂ : b₂ ∈ T) (ha₂ : a₂ ∈ S) :
    (a₁ * b₁) * (b₂ * a₂) = 0 := by
  have hass := LeftPreLieRing.assoc_symm a₁ b₂ a₂
  simp only [associator_apply] at hass
  have h0 : (a₁ * b₂) * a₂ = 0 := by
    rw [LeftNovikovRing.mul_right_comm, hS0 a₁ ha₁ a₂ ha₂, zero_mul]
  rw [h0, zero_sub, hS0 a₁ ha₁ a₂ ha₂, mul_zero, sub_zero] at hass
  have h1 : a₁ * (b₂ * a₂) = -((b₂ * a₁) * a₂) := by rw [← hass]; abel
  rw [LeftNovikovRing.mul_right_comm a₁ b₁ (b₂ * a₂), h1, neg_mul,
    LeftNovikovRing.mul_right_comm (b₂ * a₁) a₂ b₁,
    LeftNovikovRing.mul_right_comm b₂ a₁ b₁, hT0 b₂ _hb₂ b₁ _hb₁, zero_mul, zero_mul, neg_zero]

private theorem ito_same {S T : Submodule R A}
    (hST : S ⊔ T = ⊤) (hS0 : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ * a₂ = 0)
    (hT0 : ∀ b₁ ∈ T, ∀ b₂ ∈ T, b₁ * b₂ = 0)
    {a₁ a₂ b₁ b₂ : A} (ha₁ : a₁ ∈ S) (_hb₁ : b₁ ∈ T) (ha₂ : a₂ ∈ S) (_hb₂ : b₂ ∈ T) :
    (a₁ * b₁) * (a₂ * b₂) = 0 := by
  have hmem : a₂ * b₂ ∈ S ⊔ T := by rw [hST]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, huv⟩
  have hv_zero : ∀ w : A, v * w = 0 := fun w ↦ by
    have hw : w ∈ S ⊔ T := by rw [hST]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hw with ⟨ws, hws, wt, hwt, rfl⟩
    rw [mul_add, hT0 v hv wt hwt, add_zero, show v = a₂ * b₂ - u from eq_sub_of_add_eq' huv,
      sub_mul, LeftNovikovRing.mul_right_comm a₂ b₂ ws, hS0 a₂ ha₂ ws hws, zero_mul,
      hS0 u hu ws hws, sub_zero]
  rw [← huv, mul_add]
  have h1 : (a₁ * b₁) * u = 0 := by
    rw [LeftNovikovRing.mul_right_comm, hS0 a₁ ha₁ u hu, zero_mul]
  have h2 : (a₁ * b₁) * v = 0 := by
    rw [LeftNovikovRing.mul_right_comm]
    have hass := LeftPreLieRing.assoc_symm a₁ v b₁
    simp only [associator_apply] at hass
    rw [hv_zero b₁, mul_zero, sub_zero, hv_zero a₁, zero_mul, hv_zero (a₁ * b₁), sub_zero] at hass
    exact hass
  rw [h1, h2, add_zero]

/-- **Shestakov–Zhang Itô's theorem** (characteristic-free): if a left Novikov algebra `A`
decomposes as `A = S + T` with `S * S = ⊥` and `T * T = ⊥`, then `A^{(2)} = ⊥`. -/
theorem ito_derivedSeries_two_eq_bot {S T : Submodule R A}
    (hS : mulSubmodule R S S = ⊥) (hT : mulSubmodule R T T = ⊥) (hST : S ⊔ T = ⊤) :
    derivedSeries R A 2 = ⊥ := by
  have hS0 : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ * a₂ = 0 := fun a₁ ha₁ a₂ ha₂ ↦
    (Submodule.mem_bot R).mp (hS ▸ mul_mem_mulSubmodule ha₁ ha₂)
  have hT0 : ∀ b₁ ∈ T, ∀ b₂ ∈ T, b₁ * b₂ = 0 := fun b₁ hb₁ b₂ hb₂ ↦
    (Submodule.mem_bot R).mp (hT ▸ mul_mem_mulSubmodule hb₁ hb₂)
  have hfour : ∀ c₁ c₂ c₃ c₄ : A, (c₁ * c₂) * (c₃ * c₄) = 0 := by
    intro c₁ c₂ c₃ c₄
    have hc₁ : c₁ ∈ S ⊔ T := by rw [hST]; exact Submodule.mem_top
    have hc₂ : c₂ ∈ S ⊔ T := by rw [hST]; exact Submodule.mem_top
    have hc₃ : c₃ ∈ S ⊔ T := by rw [hST]; exact Submodule.mem_top
    have hc₄ : c₄ ∈ S ⊔ T := by rw [hST]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hc₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases Submodule.mem_sup.mp hc₂ with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    rcases Submodule.mem_sup.mp hc₃ with ⟨a₃, ha₃, b₃, hb₃, rfl⟩
    rcases Submodule.mem_sup.mp hc₄ with ⟨a₄, ha₄, b₄, hb₄, rfl⟩
    have hL : (a₁ + b₁) * (a₂ + b₂) = a₁ * b₂ + b₁ * a₂ := by
      rw [add_mul, mul_add, mul_add, hS0 a₁ ha₁ a₂ ha₂, hT0 b₁ hb₁ b₂ hb₂, zero_add, add_zero]
    have hR : (a₃ + b₃) * (a₄ + b₄) = a₃ * b₄ + b₃ * a₄ := by
      rw [add_mul, mul_add, mul_add, hS0 a₃ ha₃ a₄ ha₄, hT0 b₃ hb₃ b₄ hb₄, zero_add, add_zero]
    have hTS : T ⊔ S = ⊤ := (sup_comm T S).trans hST
    rw [hL, hR, add_mul, mul_add, mul_add,
      ito_same hST hS0 hT0 ha₁ hb₂ ha₃ hb₄, ito_mix hS0 hT0 ha₁ hb₂ hb₃ ha₄,
      ito_mix hT0 hS0 hb₁ ha₂ ha₃ hb₄, ito_same hTS hT0 hS0 hb₁ ha₂ hb₃ ha₄]
    simp
  rw [derivedSeries_succ, derivedSeries_one, squareSubmodule_def, eq_bot_iff, mulSubmodule_le_iff]
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨c₁, _, c₂, _, rfl⟩
    induction hy using Submodule.span_induction with
    | mem _ h' =>
      rcases h' with ⟨c₃, _, c₄, _, rfl⟩; rw [hfour c₁ c₂ c₃ c₄]; exact Submodule.zero_mem _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
    | smul r _ _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
  | smul r _ _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

/-- Elementwise form of Shestakov–Zhang Itô's theorem for left Novikov algebras. -/
theorem ito_four_mul_eq_zero {S T : Submodule R A}
    (hS : mulSubmodule R S S = ⊥) (hT : mulSubmodule R T T = ⊥) (hST : S ⊔ T = ⊤)
    (c₁ c₂ c₃ c₄ : A) : (c₁ * c₂) * (c₃ * c₄) = 0 := by
  have h2 := ito_derivedSeries_two_eq_bot hS hT hST
  have hmem : (c₁ * c₂) * (c₃ * c₄) ∈ derivedSeries R A 2 := by
    rw [derivedSeries_succ, derivedSeries_one]
    exact mul_mem_mulSubmodule (mul_mem_squareSubmodule c₁ c₂) (mul_mem_squareSubmodule c₃ c₄)
  rwa [h2, Submodule.mem_bot] at hmem

end Ito

section TowersRadical
variable (K A : Type*) [Field K] [LeftNovikovRing A] [LeftNovikovAlgebra K A]
  [FiniteDimensional K A]

/-- **Towers' radical theorem**: every finite-dimensional left Novikov algebra over a field
possesses a unique greatest nilpotent two-sided ideal. -/
theorem exists_greatest_nilpotent_ideal :
    ∃ M : Submodule K A, IsTwoSidedIdealSubmodule K M ∧ (∃ k ≥ 1, subLowerPower K M k = ⊥) ∧
      ∀ I : Submodule K A, IsTwoSidedIdealSubmodule K I →
        (∃ k ≥ 1, subLowerPower K I k = ⊥) → I ≤ M := by
  let S : Set (Submodule K A) :=
    {I | IsTwoSidedIdealSubmodule K I ∧ ∃ k ≥ 1, subLowerPower K I k = ⊥}
  let F : Set ℕ := (fun I : Submodule K A ↦ Module.finrank K I) '' S
  have hbot : (⊥ : Submodule K A) ∈ S :=
    ⟨isTwoSidedIdealSubmodule_bot K, 1, le_rfl, subLowerPower_one K ⊥⟩
  have hFne : F.Nonempty := ⟨_, ⊥, hbot, rfl⟩
  have hFbd : BddAbove F := ⟨Module.finrank K A, fun _ ⟨I, _, hEq⟩ ↦ hEq ▸ Submodule.finrank_le I⟩
  rcases Nat.sSup_mem hFne hFbd with ⟨M, ⟨hMideal, a, ha, hMa⟩, hMrank⟩
  refine ⟨M, hMideal, ⟨a, ha, hMa⟩, fun I hIideal ⟨b, hb, hIb⟩ ↦ ?_⟩
  have hsup : M ⊔ I ∈ S :=
    ⟨hMideal.sup hIideal, a + b - 1, by omega, isNilpotent_sup hMideal hIideal ha hb hMa hIb⟩
  have hle : Module.finrank K ↥(M ⊔ I) ≤ Module.finrank K ↥M := by
    have hMrank' : Module.finrank K ↥M = sSup F := hMrank
    rw [hMrank']; exact le_csSup hFbd ⟨M ⊔ I, hsup, rfl⟩
  have heq : Module.finrank K ↥M = Module.finrank K ↥(M ⊔ I) :=
    le_antisymm (Submodule.finrank_mono (le_sup_left : M ≤ M ⊔ I)) hle
  exact (le_sup_right : I ≤ M ⊔ I).trans (Submodule.eq_of_le_of_finrank_eq le_sup_left heq).ge

/-- Towers' nilpotent radical (the greatest nilpotent two-sided ideal) of a finite-dimensional
left Novikov algebra over a field. -/
noncomputable def nilpotentRadical : Submodule K A :=
  Classical.choose (exists_greatest_nilpotent_ideal K A)

theorem nilpotentRadical_isTwoSidedIdeal : IsTwoSidedIdealSubmodule K (nilpotentRadical K A) :=
  (Classical.choose_spec (exists_greatest_nilpotent_ideal K A)).1

theorem nilpotentRadical_isNilpotent :
    ∃ k ≥ 1, subLowerPower K (nilpotentRadical K A) k = ⊥ :=
  (Classical.choose_spec (exists_greatest_nilpotent_ideal K A)).2.1

theorem le_nilpotentRadical {I : Submodule K A} (hI : IsTwoSidedIdealSubmodule K I)
    (hnil : ∃ k ≥ 1, subLowerPower K I k = ⊥) : I ≤ nilpotentRadical K A :=
  (Classical.choose_spec (exists_greatest_nilpotent_ideal K A)).2.2 I hI hnil

theorem nilpotentRadical_eq_sSup :
    nilpotentRadical K A =
      sSup {I : Submodule K A | IsTwoSidedIdealSubmodule K I ∧ ∃ k ≥ 1, subLowerPower K I k = ⊥} :=
  le_antisymm
    (le_sSup ⟨nilpotentRadical_isTwoSidedIdeal K A, nilpotentRadical_isNilpotent K A⟩)
    (sSup_le fun _ ⟨hI, hnil⟩ ↦ le_nilpotentRadical K A hI hnil)

theorem isNilpotent_iff_nilpotentRadical_eq_top : IsNilpotent K A ↔ nilpotentRadical K A = ⊤ := by
  refine ⟨fun ⟨k, hk, hbot⟩ ↦ top_le_iff.mp
      (le_nilpotentRadical K A (isTwoSidedIdealSubmodule_top K)
        ⟨k, hk, by rw [subLowerPower_top K hk]; exact hbot⟩),
    fun htop ↦ ?_⟩
  rcases nilpotentRadical_isNilpotent K A with ⟨k, hk, hbot⟩
  rw [htop, subLowerPower_top K hk] at hbot
  exact ⟨k, hk, hbot⟩

end TowersRadical

/-! ### 4. Concrete 2-dimensional witnesses -/

section Witnesses

/-- Non-nilpotent 2-step solvable left Novikov product `(x₀, x₁) * (y₀, y₁) = (0, x₀ * y₁)` on
`ℚ × ℚ`. -/
def nonNilpotentSolvableMul : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  LinearMap.nonAssocLeftSymmMul ℚ

/-- Nilpotent 2-dimensional left Novikov product `(x₀, x₁) * (y₀, y₁) = (x₁ * y₁, 0)` on `ℚ × ℚ`. -/
def nilpotentTwoDimMul : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun x :=
    { toFun := fun y ↦ (x.2 * y.2, 0)
      map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp [add_mul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp [mul_assoc]

@[simp, grind =] theorem nilpotentTwoDimMul_apply (x y : ℚ × ℚ) :
    nilpotentTwoDimMul x y = (x.2 * y.2, 0) := rfl

private theorem nonNilpotentSolvableMul_mul_val (x y : LinearMap.BilinAlg nonNilpotentSolvableMul) :
    (x * y).val = (0, x.val.1 * y.val.2) :=
  rfl

/-- `BilinAlg nonNilpotentSolvableMul` is a left Novikov ring. -/
instance instLeftNovikovRingNonNilpotentSolvable :
    LeftNovikovRing (LinearMap.BilinAlg nonNilpotentSolvableMul) where
  assoc_symm' x y z :=
    (LinearMap.BilinAlg.leftPreLieRing
      (LinearMap.isLeftSymmetric_nonAssocLeftSymmMul ℚ)).assoc_symm' x y z
  mul_right_comm' x y z := LinearMap.BilinAlg.ext <| by
    simp only [nonNilpotentSolvableMul_mul_val, Prod.mk.injEq, true_and]; ring

/-- `BilinAlg nonNilpotentSolvableMul` is a left Novikov `ℚ`-algebra. -/
instance instLeftNovikovAlgebraNonNilpotentSolvable :
    LeftNovikovAlgebra ℚ (LinearMap.BilinAlg nonNilpotentSolvableMul) where
  smul_assoc r x y := LinearMap.BilinAlg.ext <| by
    simp only [nonNilpotentSolvableMul_mul_val, LinearMap.BilinAlg.smul_val, Prod.smul_fst,
      Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and]; ring
  smul_comm r x y := LinearMap.BilinAlg.ext <| by
    simp only [nonNilpotentSolvableMul_mul_val, LinearMap.BilinAlg.smul_val, Prod.smul_snd,
      Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and]; ring

/-- `BilinAlg nilpotentTwoDimMul` is a left Novikov ring. -/
instance instLeftNovikovRingNilpotentTwoDim :
    LeftNovikovRing (LinearMap.BilinAlg nilpotentTwoDimMul) where
  assoc_symm' x y z := by ext <;> simp [associator_apply, nilpotentTwoDimMul_apply]
  mul_right_comm' x y z := by ext <;> simp [nilpotentTwoDimMul_apply]

/-- `BilinAlg nilpotentTwoDimMul` is a left Novikov `ℚ`-algebra. -/
instance instLeftNovikovAlgebraNilpotentTwoDim :
    LeftNovikovAlgebra ℚ (LinearMap.BilinAlg nilpotentTwoDimMul) where
  smul_assoc r x y := by ext <;> simp [nilpotentTwoDimMul_apply]
  smul_comm r x y := by ext <;> simp [nilpotentTwoDimMul_apply]

/-- `BilinAlg nonNilpotentSolvableMul` is right-nilpotent and solvable, yet not nilpotent. -/
theorem nonNilpotentSolvableMul_properties :
    IsSolvable ℚ (LinearMap.BilinAlg nonNilpotentSolvableMul) ∧
    IsRightNilpotent ℚ (LinearMap.BilinAlg nonNilpotentSolvableMul) ∧
    ¬ IsNilpotent ℚ (LinearMap.BilinAlg nonNilpotentSolvableMul) := by
  let S : Submodule ℚ (LinearMap.BilinAlg nonNilpotentSolvableMul) :=
    Submodule.span ℚ {⟨(1, 0)⟩}
  let T : Submodule ℚ (LinearMap.BilinAlg nonNilpotentSolvableMul) :=
    Submodule.span ℚ {⟨(0, 1)⟩}
  have hS : mulSubmodule ℚ S S = ⊥ := by
    rw [eq_bot_iff, mulSubmodule_le_iff]; intro x hx y hy
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    rw [Submodule.mem_bot]
    exact LinearMap.BilinAlg.ext <| by
      simp only [nonNilpotentSolvableMul_mul_val, LinearMap.BilinAlg.smul_val, Prod.smul_mk,
        smul_eq_mul, mul_one, mul_zero]; rfl
  have hT : mulSubmodule ℚ T T = ⊥ := by
    rw [eq_bot_iff, mulSubmodule_le_iff]; intro x hx y hy
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    rw [Submodule.mem_bot]
    exact LinearMap.BilinAlg.ext <| by
      simp only [nonNilpotentSolvableMul_mul_val, LinearMap.BilinAlg.smul_val, Prod.smul_mk,
        smul_eq_mul, mul_zero, zero_mul]; rfl
  have hST : S ⊔ T = ⊤ := by
    rw [eq_top_iff]; intro x _; obtain ⟨⟨x0, x1⟩⟩ := x
    have hsplit : (⟨(x0, x1)⟩ : LinearMap.BilinAlg nonNilpotentSolvableMul) =
        x0 • ⟨(1, 0)⟩ + x1 • ⟨(0, 1)⟩ := by ext <;> simp
    rw [hsplit]
    exact Submodule.add_mem_sup (Submodule.smul_mem S x0 (Submodule.subset_span rfl))
      (Submodule.smul_mem T x1 (Submodule.subset_span rfl))
  have hsol : IsSolvable ℚ (LinearMap.BilinAlg nonNilpotentSolvableMul) :=
    ⟨2, ito_derivedSeries_two_eq_bot hS hT hST⟩
  have hrnil : IsRightNilpotent ℚ (LinearMap.BilinAlg nonNilpotentSolvableMul) :=
    ((nilpotent_solvable_tfae ℚ (LinearMap.BilinAlg nonNilpotentSolvableMul)).out 3 1).mp hsol
  have hnotnil : ¬ IsNilpotent ℚ (LinearMap.BilinAlg nonNilpotentSolvableMul) := by
    rintro ⟨k, hk, hbot⟩
    have hmem : ∀ n ≥ 1,
        (⟨(0, 1)⟩ : LinearMap.BilinAlg nonNilpotentSolvableMul) ∈
          leftPower ℚ (LinearMap.BilinAlg nonNilpotentSolvableMul) n := fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
      induction m with
      | zero => simp
      | succ m ih =>
        rw [leftPower_succ ℚ (LinearMap.BilinAlg nonNilpotentSolvableMul) (by omega)]
        have heq : (⟨(1, 0)⟩ : LinearMap.BilinAlg nonNilpotentSolvableMul) * ⟨(0, 1)⟩ =
            ⟨(0, 1)⟩ := LinearMap.BilinAlg.ext <| by
          simp only [nonNilpotentSolvableMul_mul_val, mul_one]
        rw [← heq]; exact mul_mem_mulSubmodule Submodule.mem_top ih
    have h0 : (⟨(0, 1)⟩ : LinearMap.BilinAlg nonNilpotentSolvableMul) = 0 :=
      (Submodule.mem_bot ℚ).mp (hbot ▸ leftPower_le_lowerPower ℚ _ hk (hmem k hk))
    exact one_ne_zero (congrArg (fun z : LinearMap.BilinAlg nonNilpotentSolvableMul ↦ z.val.2) h0)
  exact ⟨hsol, hrnil, hnotnil⟩

/-- `BilinAlg nilpotentTwoDimMul` is nilpotent (`A³ = ⊥`) and nonzero (`A² ≠ ⊥`). -/
theorem nilpotentTwoDimMul_properties :
    IsNilpotent ℚ (LinearMap.BilinAlg nilpotentTwoDimMul) ∧
    squareSubmodule ℚ (LinearMap.BilinAlg nilpotentTwoDimMul) ≠ ⊥ := by
  refine ⟨⟨3, by omega, ?_⟩, ?_⟩
  · rw [eq_bot_iff, lowerPower_eq_iSup ℚ (LinearMap.BilinAlg nilpotentTwoDimMul) (by omega)]
    refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
    rw [mulSubmodule_le_iff]; intro x hx y hy; rw [Submodule.mem_bot]
    have hsq : ∀ z ∈ squareSubmodule ℚ (LinearMap.BilinAlg nilpotentTwoDimMul), z.val.2 = 0 :=
      fun z hz ↦ by
        rw [squareSubmodule_def] at hz
        induction hz using Submodule.span_induction with
        | mem _ h => rcases h with ⟨_, _, _, _, rfl⟩; simp
        | zero => simp
        | add _ _ _ _ hu hv => simp [hu, hv]
        | smul _ _ _ hu => simp [hu]
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · rw [lowerPower_two] at hy; ext <;> simp [hsq y hy]
    · rw [lowerPower_two] at hx; ext <;> simp [hsq x hx]
  · intro hbot
    have h0 : (⟨(0, 1)⟩ : LinearMap.BilinAlg nilpotentTwoDimMul) * ⟨(0, 1)⟩ = 0 :=
      (Submodule.mem_bot ℚ).mp (hbot ▸ mul_mem_squareSubmodule _ _)
    have h1 : ((⟨(0, 1)⟩ : LinearMap.BilinAlg nilpotentTwoDimMul) * ⟨(0, 1)⟩).val.1 = 0 :=
      congrArg (fun z : LinearMap.BilinAlg nilpotentTwoDimMul ↦ z.val.1) h0
    simp at h1

end Witnesses

end LeftNovikovAlgebra
