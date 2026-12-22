module

public import PaperLib.Combinatorics.LatinSquare.LatinTrade

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# `3`-Orthomorphism Triples, Cyclic Lifting, and Odd-Order `(3, k, k + 1)` Trades

Algebraic construction of `(3, |G|, |G| + 1)` homogeneous Latin trades from `3`-orthomorphism
triples `(g₀, g₁, g₂)` on finite abelian groups `G` with valid offset triples, together with
the `G × ZMod 3` lifting construction, the linear family `[-1, 2, 3]` on `ZMod s` (`gcd(s, 6) = 1`),
the base `3`-orthomorphism triple on `ZMod 9`, and the resulting construction of `(3, k, k + 1)`
homogeneous Latin trades for every odd `k ≥ 9` under standard Lean axioms.

## Main declarations

- `LatinTrade.IsThreeOrthomorphismTriple`, `LatinTrade.isThreeOrthomorphismTriple_def`,
  `LatinTrade.isThreeOrthomorphismTriple_iff`: predicate for a triple of zero-fixing bijections on
  an abelian group whose orthomorphism differences `x ↦ g r x - x` are bijective and which
  disagree at all nonzero elements.
- `LatinTrade.ValidOrthomorphismOffsets`, `LatinTrade.validOrthomorphismOffsets_def`,
  `LatinTrade.validOrthomorphismOffsets_iff`: valid nonzero offset triples `(u₀, u₁, u₂)`
  supporting border adjunction by an infinite point.
- `LatinTrade.nineOrthTable`, `LatinTrade.nineOrthTable_def`: explicit `3`-orthomorphism table on
  `ZMod 9`.
- `LatinTrade.existsHomogeneousLatinTrade_three_succ_of_orthomorphism`: construction of a
  `(3, |G|, |G| + 1)` homogeneous Latin trade from a `3`-orthomorphism triple and valid offsets.
- `LatinTrade.zmod_three_lift_orthomorphism`, `LatinTrade.exists_threeOrthomorphism_mul_three`:
  `G × ZMod 3` lifting of `3`-orthomorphism triples and valid offset triples.
- `LatinTrade.zmod_coprime_six_orthomorphism`: linear `3`-orthomorphism triple
  `x ↦ ![-1, 2, 3] r * x` on `ZMod s` for `Nat.Coprime s 6` and `5 ≤ s`, with valid offsets
  `![-1, 1, 2]` for `11 ≤ s`.
- `LatinTrade.zmod_nine_orthomorphism`: verification of `nineOrthTable` with offsets `![1, 2, 3]`
  on `ZMod 9`.
- `LatinTrade.existsHomogeneousLatinTrade_three_pred_odd`: existence of a `(3, k, k + 1)`
  homogeneous Latin trade for every odd `k ≥ 9`.
- `LatinTrade.existsHomogeneousLatinTrade_three_nine_ten`,
  `LatinTrade.existsHomogeneousLatinTrade_three_eleven_twelve`,
  `LatinTrade.existsHomogeneousLatinTrade_three_fifteen_sixteen`,
  `LatinTrade.not_isThreeOrthomorphismTriple_const_zmodThree`,
  `LatinTrade.not_validOrthomorphismOffsets_zmodFive`: positive and negative finite witnesses.

## References

* Behrooz Bagheri Gh., Diane Donovan, E. S. Mahmoodian, *On the existence of 3-way k-homogeneous
  Latin trades*, arXiv:1207.1969 (2012) (source licensed under CC BY 3.0).
-/

public section

namespace LatinTrade

/-! ### `3`-orthomorphism triples and `(3, |G|, |G| + 1)` construction -/

section Orthomorphism

/-- A triple `g : Fin 3 → G → G` on an abelian group `G` is a `3`-orthomorphism triple when each
`g r` fixes `0`, is bijective, has bijective orthomorphism difference `x ↦ g r x - x`, and
distinct components `g r₁`, `g r₂` disagree at every nonzero element of `G`. -/
@[expose] def IsThreeOrthomorphismTriple {G : Type*} [AddCommGroup G] (g : Fin 3 → G → G) :
    Prop :=
  (∀ r, g r 0 = 0) ∧ (∀ r, Function.Bijective (g r)) ∧
    (∀ r, Function.Bijective fun x ↦ g r x - x) ∧
    ∀ r₁ r₂, r₁ ≠ r₂ → ∀ x, x ≠ 0 → g r₁ x ≠ g r₂ x

/-- Definitional unfolding of `IsThreeOrthomorphismTriple`. -/
lemma isThreeOrthomorphismTriple_def {G : Type*} [AddCommGroup G] (g : Fin 3 → G → G) :
    IsThreeOrthomorphismTriple g =
      ((∀ r, g r 0 = 0) ∧ (∀ r, Function.Bijective (g r)) ∧
        (∀ r, Function.Bijective fun x ↦ g r x - x) ∧
        ∀ r₁ r₂, r₁ ≠ r₂ → ∀ x, x ≠ 0 → g r₁ x ≠ g r₂ x) := rfl

/-- Characterization of `IsThreeOrthomorphismTriple g` by its four defining conditions. -/
lemma isThreeOrthomorphismTriple_iff {G : Type*} [AddCommGroup G] {g : Fin 3 → G → G} :
    IsThreeOrthomorphismTriple g ↔
      (∀ r, g r 0 = 0) ∧ (∀ r, Function.Bijective (g r)) ∧
        (∀ r, Function.Bijective fun x ↦ g r x - x) ∧
        ∀ r₁ r₂, r₁ ≠ r₂ → ∀ x, x ≠ 0 → g r₁ x ≠ g r₂ x := Iff.rfl

/-- An offset triple `u : Fin 3 → G` is valid for `g` when every `u r ≠ 0` and the maps
`r ↦ u r`, `r ↦ g r (u r)`, and `r ↦ g r (u r) - u r` are all injective. -/
@[expose] def ValidOrthomorphismOffsets {G : Type*} [AddCommGroup G]
    (g : Fin 3 → G → G) (u : Fin 3 → G) : Prop :=
  (∀ r, u r ≠ 0) ∧ Function.Injective u ∧
    Function.Injective (fun r ↦ g r (u r)) ∧
    Function.Injective (fun r ↦ g r (u r) - u r)

/-- Definitional unfolding of `ValidOrthomorphismOffsets`. -/
lemma validOrthomorphismOffsets_def {G : Type*} [AddCommGroup G]
    (g : Fin 3 → G → G) (u : Fin 3 → G) :
    ValidOrthomorphismOffsets g u =
      ((∀ r, u r ≠ 0) ∧ Function.Injective u ∧
        Function.Injective (fun r ↦ g r (u r)) ∧
        Function.Injective (fun r ↦ g r (u r) - u r)) := rfl

/-- Characterization of `ValidOrthomorphismOffsets g u` by nonzero offsets and injectivity of `u`,
`r ↦ g r (u r)`, and `r ↦ g r (u r) - u r`. -/
lemma validOrthomorphismOffsets_iff {G : Type*} [AddCommGroup G]
    {g : Fin 3 → G → G} {u : Fin 3 → G} :
    ValidOrthomorphismOffsets g u ↔
      (∀ r, u r ≠ 0) ∧ Function.Injective u ∧
        Function.Injective (fun r ↦ g r (u r)) ∧
        Function.Injective (fun r ↦ g r (u r) - u r) := Iff.rfl

private def threeOrthTrade {G : Type*} [AddCommGroup G] [DecidableEq G]
    (g : Fin 3 → G → G) (u : Fin 3 → G) :
    Fin 3 → Option G → Option G → Option (Option G)
  | r, some x, some y =>
    if y = x then none
    else if y - x = u r then some none
    else some (some (x + g r (y - x)))
  | r, some x, none => some (some (x + g r (u r)))
  | r, none, some y => some (some (y + (g r (u r) - u r)))
  | _, none, none => none

private lemma threeOrthTrade_isSome_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (g : Fin 3 → G → G) (u : Fin 3 → G) (r : Fin 3) (i j : Option G) :
    (threeOrthTrade g u r i j).isSome ↔ i ≠ j := by
  rcases i with _ | x <;> rcases j with _ | y <;> dsimp only [threeOrthTrade]
  · simp
  · simp
  · simp
  · rcases eq_or_ne y x with rfl | hyx
    · simp
    · by_cases hyux : y - x = u r <;> simp [hyx, hyux, hyx.symm]

private lemma threeOrthTrade_some_some_eq_some_none_iff {G : Type*} [AddCommGroup G]
    [DecidableEq G] {g : Fin 3 → G → G} {u : Fin 3 → G} {r : Fin 3} {x y : G} :
    threeOrthTrade g u r (some x) (some y) = some none ↔ y ≠ x ∧ y - x = u r := by
  by_cases hyx : y = x <;> by_cases hyux : y - x = u r <;> simp [threeOrthTrade, hyx, hyux]

private lemma threeOrthTrade_some_some_eq_some_some_iff {G : Type*} [AddCommGroup G]
    [DecidableEq G] {g : Fin 3 → G → G} {u : Fin 3 → G} {r : Fin 3} {x y z : G} :
    threeOrthTrade g u r (some x) (some y) = some (some z) ↔
      y ≠ x ∧ y - x ≠ u r ∧ x + g r (y - x) = z := by
  by_cases hyx : y = x <;> by_cases hyux : y - x = u r <;> simp [threeOrthTrade, hyx, hyux]

/-- Constructing a `(3, |G|, |G| + 1)` homogeneous Latin trade from a `3`-orthomorphism triple
`g` on `G` with valid offset triple `u` by adjoining an infinite point `none : Option G`. -/
theorem existsHomogeneousLatinTrade_three_succ_of_orthomorphism {G : Type*} [AddCommGroup G]
    [Fintype G] {g : Fin 3 → G → G} {u : Fin 3 → G}
    (hg : IsThreeOrthomorphismTriple g) (hu : ValidOrthomorphismOffsets g u) :
    ExistsHomogeneousLatinTrade 3 (Fintype.card G) (Fintype.card G + 1) := by
  classical
  let T := threeOrthTrade g u
  have hg0 : ∀ r, g r 0 = 0 := hg.1
  have hgb : ∀ r, Function.Bijective (g r) := hg.2.1
  have hhb : ∀ r, Function.Bijective fun x ↦ g r x - x := hg.2.2.1
  have hgd : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ x, x ≠ 0 → g r₁ x ≠ g r₂ x := hg.2.2.2
  have hu0 : ∀ r, u r ≠ 0 := hu.1
  have hu_inj : Function.Injective u := hu.2.1
  have hgu_inj : Function.Injective (fun r ↦ g r (u r)) := hu.2.2.1
  have hhu_inj : Function.Injective (fun r ↦ g r (u r) - u r) := hu.2.2.2
  have hshift : ∀ r (x y : G), y + (g r (y - x) - (y - x)) = x + g r (y - x) := fun r x y ↦ by
    rw [← add_sub_assoc, ← sub_add_eq_add_sub, sub_sub_cancel]
  have hrow_sym : ∀ r i s, s ∈ partialRowSymbols (T r) i ↔ s ≠ i := by
    intro r i s
    simp only [mem_partialRowSymbols_iff, T]
    rcases i with _ | x
    · constructor
      · rintro ⟨j, hj⟩ rfl
        rcases j with _ | y <;> simp [threeOrthTrade] at hj
      · intro hs
        rcases s with rfl | z
        · exact absurd rfl hs
        · exact ⟨some (z - (g r (u r) - u r)), by simp [threeOrthTrade]⟩
    · constructor
      · rintro ⟨j, hj⟩ rfl
        rcases j with _ | y
        · simp only [threeOrthTrade, Option.some.injEq] at hj
          have h0 : g r (u r) = 0 := by simpa using congrArg (· - x) hj
          exact hu0 r ((hgb r).injective (h0.trans (hg0 r).symm))
        · obtain ⟨hyx, _, hgx⟩ := threeOrthTrade_some_some_eq_some_some_iff.mp hj
          have h0 : g r (y - x) = 0 := by simpa using congrArg (· - x) hgx
          exact hyx (sub_eq_zero.mp ((hgb r).injective (h0.trans (hg0 r).symm)))
      · intro hs
        rcases s with _ | z
        · refine ⟨some (x + u r), ?_⟩
          have hne : x + u r ≠ x := fun h ↦ hu0 r (by simpa using congrArg (· - x) h)
          simp [threeOrthTrade, hne]
        · have hzx : z ≠ x := fun h ↦ hs (congrArg some h)
          let eg : G ≃ G := Equiv.ofBijective (g r) (hgb r)
          let d : G := eg.symm (z - x)
          have hgd_eq : g r d = z - x := eg.apply_symm_apply (z - x)
          have hd0 : d ≠ 0 := fun h ↦ hzx (sub_eq_zero.mp (by rw [← hgd_eq, h, hg0 r]))
          by_cases hdu : d = u r
          · exact ⟨none, by simp only [threeOrthTrade, ← hdu, hgd_eq, add_sub_cancel]⟩
          · refine ⟨some (x + d), ?_⟩
            have hne : x + d ≠ x := fun h ↦ hd0 (by simpa using congrArg (· - x) h)
            simp [threeOrthTrade, hne, add_sub_cancel_left x d, hdu, hgd_eq]
  have hcol_sym : ∀ r j s, s ∈ partialColSymbols (T r) j ↔ s ≠ j := by
    intro r j s
    simp only [mem_partialColSymbols_iff, T]
    rcases j with _ | y
    · constructor
      · rintro ⟨i, hi⟩ rfl
        rcases i with _ | x <;> simp [threeOrthTrade] at hi
      · intro hs
        rcases s with rfl | z
        · exact absurd rfl hs
        · exact ⟨some (z - g r (u r)), by simp [threeOrthTrade]⟩
    · constructor
      · rintro ⟨i, hi⟩ rfl
        rcases i with _ | x
        · simp only [threeOrthTrade, Option.some.injEq] at hi
          have h0 : g r (u r) - u r = 0 := by simpa using congrArg (· - y) hi
          have h0' : (fun d ↦ g r d - d) (u r) = (fun d ↦ g r d - d) 0 := by
            simp [h0, hg0 r]
          exact hu0 r ((hhb r).injective h0')
        · obtain ⟨hyx, _, hgx⟩ := threeOrthTrade_some_some_eq_some_some_iff.mp hi
          have h0 : g r (y - x) - (y - x) = 0 := by
            have := congrArg (· - y) hgx
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
          have h0' : (fun d ↦ g r d - d) (y - x) = (fun d ↦ g r d - d) 0 := by
            simp [h0, hg0 r]
          exact hyx (sub_eq_zero.mp ((hhb r).injective h0'))
      · intro hs
        rcases s with _ | z
        · refine ⟨some (y - u r), ?_⟩
          have hne : y ≠ y - u r := fun h ↦
            hu0 r (by simpa using (congrArg (y - ·) h).symm)
          simp [threeOrthTrade, hne]
        · have hzy : z ≠ y := fun h ↦ hs (congrArg some h)
          let eh : G ≃ G := Equiv.ofBijective (fun d ↦ g r d - d) (hhb r)
          let d : G := eh.symm (z - y)
          have hhd_eq : g r d - d = z - y := eh.apply_symm_apply (z - y)
          have hd0 : d ≠ 0 :=
            fun h ↦ hzy (sub_eq_zero.mp (by rw [← hhd_eq, h, hg0 r, sub_zero]))
          by_cases hdu : d = u r
          · exact ⟨none, by simp only [threeOrthTrade, ← hdu, hhd_eq, add_sub_cancel]⟩
          · refine ⟨some (y - d), ?_⟩
            have hne : y ≠ y - d := fun h ↦ hd0 (by simpa using (congrArg (y - ·) h).symm)
            have hsub : y - (y - d) = d := sub_sub_cancel y d
            have hval : (y - d) + g r d = z := by
              calc (y - d) + g r d = y + (g r d - d) := by rw [sub_add_eq_add_sub, add_sub_assoc]
                _ = y + (z - y) := by rw [hhd_eq]
                _ = z := add_sub_cancel y z
            dsimp only [threeOrthTrade]
            split_ifs with h1 h2
            · exact absurd h1 hne
            · exact absurd (hsub.symm.trans h2) hdu
            · rw [hsub, hval]
  have hpls : ∀ r, IsPartialLatinSquare (T r) := by
    intro r
    rw [isPartialLatinSquare_iff]
    refine ⟨fun i c₁ c₂ s h₁ h₂ ↦ ?_, fun j r₁ r₂ s h₁ h₂ ↦ ?_⟩
    · rcases i with _ | x
      · rcases c₁ with _ | y₁ <;> rcases c₂ with _ | y₂ <;> simp [T, threeOrthTrade] at h₁ h₂
        exact congrArg some (add_right_cancel (Option.some.inj (h₁.trans h₂.symm)))
      · rcases s with _ | z
        · rcases c₁ with _ | y₁ <;> rcases c₂ with _ | y₂
          · simp [T, threeOrthTrade] at h₁
          · simp [T, threeOrthTrade] at h₁
          · simp [T, threeOrthTrade] at h₂
          · obtain ⟨_, hu1⟩ := threeOrthTrade_some_some_eq_some_none_iff.mp h₁
            obtain ⟨_, hu2⟩ := threeOrthTrade_some_some_eq_some_none_iff.mp h₂
            exact congrArg some (sub_left_inj.mp (hu1.trans hu2.symm))
        · rcases c₁ with _ | y₁ <;> rcases c₂ with _ | y₂
          · rfl
          · simp only [T, threeOrthTrade, Option.some.injEq] at h₁
            obtain ⟨_, hu2, hg2⟩ := threeOrthTrade_some_some_eq_some_some_iff.mp h₂
            exact False.elim (hu2 ((hgb r).injective (add_left_cancel (h₁.trans hg2.symm))).symm)
          · simp only [T, threeOrthTrade, Option.some.injEq] at h₂
            obtain ⟨_, hu1, hg1⟩ := threeOrthTrade_some_some_eq_some_some_iff.mp h₁
            exact False.elim (hu1 ((hgb r).injective (add_left_cancel (hg1.trans h₂.symm))))
          · obtain ⟨_, _, hg1⟩ := threeOrthTrade_some_some_eq_some_some_iff.mp h₁
            obtain ⟨_, _, hg2⟩ := threeOrthTrade_some_some_eq_some_some_iff.mp h₂
            exact congrArg some (sub_left_inj.mp
              ((hgb r).injective (add_left_cancel (hg1.trans hg2.symm))))
    · rcases j with _ | y
      · rcases r₁ with _ | x₁ <;> rcases r₂ with _ | x₂ <;> simp [T, threeOrthTrade] at h₁ h₂
        exact congrArg some (add_right_cancel (Option.some.inj (h₁.trans h₂.symm)))
      · rcases s with _ | z
        · rcases r₁ with _ | x₁ <;> rcases r₂ with _ | x₂
          · simp [T, threeOrthTrade] at h₁
          · simp [T, threeOrthTrade] at h₁
          · simp [T, threeOrthTrade] at h₂
          · obtain ⟨_, hu1⟩ := threeOrthTrade_some_some_eq_some_none_iff.mp h₁
            obtain ⟨_, hu2⟩ := threeOrthTrade_some_some_eq_some_none_iff.mp h₂
            have hx : x₁ = x₂ := by
              simpa [sub_sub_cancel] using congrArg (y - ·) (hu1.trans hu2.symm)
            exact congrArg some hx
        · rcases r₁ with _ | x₁ <;> rcases r₂ with _ | x₂
          · rfl
          · simp only [T, threeOrthTrade, Option.some.injEq] at h₁
            obtain ⟨_, hu2, hg2⟩ := threeOrthTrade_some_some_eq_some_some_iff.mp h₂
            have heq : g r (u r) - u r = g r (y - x₂) - (y - x₂) :=
              add_left_cancel (h₁.trans ((hshift r x₂ y).trans hg2).symm)
            exact False.elim (hu2 ((hhb r).injective heq).symm)
          · simp only [T, threeOrthTrade, Option.some.injEq] at h₂
            obtain ⟨_, hu1, hg1⟩ := threeOrthTrade_some_some_eq_some_some_iff.mp h₁
            have heq : g r (y - x₁) - (y - x₁) = g r (u r) - u r :=
              add_left_cancel (((hshift r x₁ y).trans hg1).trans h₂.symm)
            exact False.elim (hu1 ((hhb r).injective heq))
          · obtain ⟨_, _, hg1⟩ := threeOrthTrade_some_some_eq_some_some_iff.mp h₁
            obtain ⟨_, _, hg2⟩ := threeOrthTrade_some_some_eq_some_some_iff.mp h₂
            have hsub : y - x₁ = y - x₂ := (hhb r).injective
              (add_left_cancel (((hshift r x₁ y).trans hg1).trans
                ((hshift r x₂ y).trans hg2).symm))
            exact congrArg some (by simpa [sub_sub_cancel] using congrArg (y - ·) hsub)
  have hT : IsHomogeneousLatinTrade (Fintype.card G) T := by
    rw [isHomogeneousLatinTrade_iff_decidableEq, isLatinTrade_iff]
    refine ⟨⟨hpls, fun r₁ r₂ i j ↦ ?_, fun r₁ r₂ hr i j s h₁ h₂ ↦ ?_,
        fun r₁ r₂ i ↦ ?_, fun r₁ r₂ j ↦ ?_⟩,
      by simp [Fintype.card_option], fun r i ↦ ?_, fun r j ↦ ?_, fun r s ↦ ?_⟩
    · simp only [T, threeOrthTrade_isSome_iff]
    · rcases i with _ | x <;> rcases j with _ | y
      · simp [T, threeOrthTrade] at h₁
      · simp only [T, threeOrthTrade, Option.some.injEq] at h₁ h₂
        exact hr (hhu_inj (add_left_cancel (Option.some.inj (h₁.trans h₂.symm))))
      · simp only [T, threeOrthTrade, Option.some.injEq] at h₁ h₂
        exact hr (hgu_inj (add_left_cancel (Option.some.inj (h₁.trans h₂.symm))))
      · simp only [T, threeOrthTrade] at h₁ h₂
        split_ifs at h₁ with hyx hyu1 <;> split_ifs at h₂ with hyu2
        · exact hr (hu_inj (hyu1.symm.trans hyu2))
        · cases h₁.trans h₂.symm
        · cases h₁.trans h₂.symm
        · exact hgd r₁ r₂ hr (y - x) (sub_ne_zero.mpr hyx)
            (add_left_cancel (Option.some.inj (Option.some.inj (h₁.trans h₂.symm))))
    · ext s; rw [hrow_sym r₁ i s, hrow_sym r₂ i s]
    · ext s; rw [hcol_sym r₁ j s, hcol_sym r₂ j s]
    · have hflt : (Finset.univ.filter fun j : Option G ↦ (T r i j).isSome) =
          Finset.univ.erase i := by
        ext j; rw [Finset.mem_filter, Finset.mem_erase]
        simp [T, threeOrthTrade_isSome_iff, ne_comm]
      rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_option]
      exact Nat.add_sub_cancel (Fintype.card G) 1
    · have hflt : (Finset.univ.filter fun i : Option G ↦ (T r i j).isSome) =
          Finset.univ.erase j := by
        ext i; rw [Finset.mem_filter, Finset.mem_erase]; simp [T, threeOrthTrade_isSome_iff]
      rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_option]
      exact Nat.add_sub_cancel (Fintype.card G) 1
    · have hcard :
          (Finset.univ.erase s : Finset (Option G)).card =
          (Finset.univ.filter fun p : Option G × Option G ↦ T r p.1 p.2 = some s).card := by
        refine Finset.card_bij (fun i hi ↦ (i, Classical.choose (mem_partialRowSymbols_iff.mp
            ((hrow_sym r i s).mpr (Finset.mem_erase.mp hi).1.symm))))
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Classical.choose_spec (mem_partialRowSymbols_iff.mp
              ((hrow_sym r i s).mpr (Finset.mem_erase.mp hi).1.symm))⟩)
          (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1) (fun p hp ↦ ?_)
        have hp' : T r p.1 p.2 = some s := (Finset.mem_filter.mp hp).2
        have hps : p.1 ≠ s :=
          Ne.symm ((hrow_sym r p.1 s).mp (mem_partialRowSymbols_iff.mpr ⟨p.2, hp'⟩))
        have hj : p.2 = Classical.choose (mem_partialRowSymbols_iff.mp
            ((hrow_sym r p.1 s).mpr hps.symm)) :=
          (isPartialLatinSquare_iff.mp (hpls r)).1 p.1 p.2 _ s hp'
            (Classical.choose_spec (mem_partialRowSymbols_iff.mp ((hrow_sym r p.1 s).mpr hps.symm)))
        exact ⟨p.1, Finset.mem_erase.mpr ⟨hps, Finset.mem_univ _⟩, Prod.ext rfl hj.symm⟩
      rw [← hcard, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ,
        Fintype.card_option]
      exact Nat.add_sub_cancel (Fintype.card G) 1
  exact hT.existsHomogeneousLatinTrade (Fintype.card_fin 3) (by simp [Fintype.card_option])

/-! ### `ZMod 3`-lifting, linear coprime-`6` family, and `ZMod 9` base table -/

private lemma bijective_prod_zmodThree_piecewise {G : Type*} {f₀ f₁ : G → G}
    (hf₀ : Function.Bijective f₀) (hf₁ : Function.Bijective f₁)
    {σ : ZMod 3 → ZMod 3} (hσ : Function.Bijective σ) (hσ0 : σ 0 = 0) :
    Function.Bijective (fun p : G × ZMod 3 ↦
      if p.2 = 0 then (f₀ p.1, (0 : ZMod 3)) else (f₁ p.1, σ p.2)) := by
  have hσ_eq0 : ∀ c : ZMod 3, σ c = 0 ↔ c = 0 := fun c ↦
    ⟨fun h ↦ hσ.injective (h.trans hσ0.symm), fun h ↦ h ▸ hσ0⟩
  constructor
  · rintro ⟨x₁, c₁⟩ ⟨x₂, c₂⟩ heq
    dsimp only at heq
    by_cases hc1 : c₁ = 0 <;> by_cases hc2 : c₂ = 0
    · simp only [hc1, hc2, ↓reduceIte, Prod.mk.injEq, and_true] at heq
      exact Prod.ext (hf₀.injective heq) (hc1.trans hc2.symm)
    · simp only [hc1, hc2, ↓reduceIte, Prod.mk.injEq] at heq
      exact False.elim (hc2 ((hσ_eq0 c₂).mp heq.2.symm))
    · simp only [hc1, hc2, ↓reduceIte, Prod.mk.injEq] at heq
      exact False.elim (hc1 ((hσ_eq0 c₁).mp heq.2))
    · simp only [hc1, hc2, ↓reduceIte, Prod.mk.injEq] at heq
      exact Prod.ext (hf₁.injective heq.1) (hσ.injective heq.2)
  · rintro ⟨y, d⟩
    by_cases hd : d = 0
    · obtain ⟨x, hx⟩ := hf₀.surjective y
      exact ⟨(x, 0), by simp [hd, hx]⟩
    · obtain ⟨x, hx⟩ := hf₁.surjective y
      obtain ⟨c, hc⟩ := hσ.surjective d
      have hc0 : c ≠ 0 := fun h ↦ hd (by rw [← hc, h, hσ0])
      exact ⟨(x, c), by simp [hc0, hx, hc]⟩

/-- **`ZMod 3`-lifting of `3`-orthomorphism triples**: given an injective triple `b : Fin 3 → G`,
nonzero `w : G`, and a `3`-orthomorphism triple `g` on `G`, the piecewise map
`F r (x, c) := if c = 0 then (g r x, 0) else (g 0 x + b r, 2 * c)` on `G × ZMod 3` is a
`3`-orthomorphism triple with valid offset triple `![(0, 1), (0, 2), (w, 0)]`. -/
theorem zmod_three_lift_orthomorphism {G : Type*} [AddCommGroup G] {b : Fin 3 → G}
    (hb : Function.Injective b) {w : G} (hw : w ≠ 0) {g : Fin 3 → G → G}
    (hg : IsThreeOrthomorphismTriple g) :
    IsThreeOrthomorphismTriple
        (fun (r : Fin 3) (p : G × ZMod 3) ↦
          if p.2 = 0 then (g r p.1, 0) else (g 0 p.1 + b r, 2 * p.2)) ∧
      ValidOrthomorphismOffsets
        (fun (r : Fin 3) (p : G × ZMod 3) ↦
          if p.2 = 0 then (g r p.1, 0) else (g 0 p.1 + b r, 2 * p.2))
        ![(0, 1), (0, 2), (w, 0)] := by
  let F : Fin 3 → G × ZMod 3 → G × ZMod 3 := fun r p ↦
    if p.2 = 0 then (g r p.1, 0) else (g 0 p.1 + b r, 2 * p.2)
  have hmul2_bij : Function.Bijective (fun c : ZMod 3 ↦ 2 * c) := by decide
  have hmul2_zero : (2 : ZMod 3) * 0 = 0 := by decide
  have hF_orth : IsThreeOrthomorphismTriple F := by
    rw [isThreeOrthomorphismTriple_iff]
    refine ⟨fun r ↦ by simp [F, hg.1 r], fun r ↦ ?_, fun r ↦ ?_, fun r₁ r₂ hr p hp ↦ ?_⟩
    · exact bijective_prod_zmodThree_piecewise (hg.2.1 r)
        ((Equiv.addRight (b r)).bijective.comp (hg.2.1 0)) hmul2_bij hmul2_zero
    · have hsub : (fun p : G × ZMod 3 ↦ F r p - p) =
          fun p ↦ if p.2 = 0 then (g r p.1 - p.1, (0 : ZMod 3))
            else ((g 0 p.1 - p.1) + b r, p.2) := by
        have hc2 : ∀ c : ZMod 3, 2 * c - c = c := by decide
        funext ⟨x, c⟩
        by_cases hc : c = 0
        · simp [F, hc]
        · simp only [F, hc, ↓reduceIte, Prod.mk_sub_mk]
          exact Prod.ext (add_sub_right_comm _ _ _) (hc2 c)
      rw [hsub]
      exact bijective_prod_zmodThree_piecewise (hg.2.2.1 r)
        ((Equiv.addRight (b r)).bijective.comp (hg.2.2.1 0)) Function.bijective_id rfl
    · rcases p with ⟨x, c⟩
      by_cases hc : c = 0
      · have hx : x ≠ 0 := fun h ↦ hp (Prod.ext h hc)
        simpa [F, hc] using hg.2.2.2 r₁ r₂ hr x hx
      · simp only [F, hc, ↓reduceIte, ne_eq, Prod.mk.injEq, add_right_inj, and_true]
        exact hb.ne hr
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have hsnd_inj : ∀ (φ : Fin 3 → G × ZMod 3),
      (φ 0).2 ≠ (φ 1).2 → (φ 0).2 ≠ (φ 2).2 → (φ 1).2 ≠ (φ 2).2 →
      Function.Injective φ := by
    intro φ h01 h02 h12 r₁ r₂ h
    have h2 : (φ r₁).2 = (φ r₂).2 := congrArg Prod.snd h
    fin_cases r₁ <;> fin_cases r₂ <;>
      first | rfl | exact False.elim (h01 h2) | exact False.elim (h02 h2) |
        exact False.elim (h01 h2.symm) | exact False.elim (h12 h2) |
        exact False.elim (h02 h2.symm) | exact False.elim (h12 h2.symm)
  refine ⟨hF_orth, ?_⟩
  rw [validOrthomorphismOffsets_iff]
  refine ⟨fun r ↦ ?_, hsnd_inj _ (by dsimp; decide) (by dsimp; decide) (by dsimp; decide),
    hsnd_inj _ ?_ ?_ ?_, hsnd_inj _ ?_ ?_ ?_⟩
  · fin_cases r <;> simp [hw, h10, h20]
  · simp only [Fin.isValue, Matrix.cons_val_zero, one_ne_zero, h20, ↓reduceIte, mul_one,
      Matrix.cons_val_one, ne_eq]
    decide
  · simp only [Fin.isValue, Matrix.cons_val_zero, one_ne_zero, h20, ↓reduceIte, mul_one,
      Matrix.cons_val, ne_eq]
    decide
  · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      h20, ↓reduceIte, ne_eq]
    decide
  · simp only [Fin.isValue, Matrix.cons_val_zero, one_ne_zero, h20, ↓reduceIte, mul_one,
      Prod.mk_sub_mk, sub_zero, Matrix.cons_val_one, ne_eq]
    decide
  · simp only [Fin.isValue, Matrix.cons_val_zero, one_ne_zero, ↓reduceIte, mul_one,
      Prod.mk_sub_mk, sub_zero, Matrix.cons_val, sub_self, ne_eq]
    decide
  · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val, h20, ↓reduceIte, Prod.mk_sub_mk, sub_self, ne_eq]
    decide

/-- Applying `ZMod 3`-lifting to any `3`-orthomorphism triple on a finite abelian group `G` of
order `≥ 3` produces a `3`-orthomorphism triple with valid offset triple on `G × ZMod 3`. -/
theorem exists_threeOrthomorphism_mul_three {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : 3 ≤ Fintype.card G) {g : Fin 3 → G → G} (hg : IsThreeOrthomorphismTriple g) :
    ∃ (F : Fin 3 → (G × ZMod 3) → (G × ZMod 3)) (u : Fin 3 → G × ZMod 3),
      IsThreeOrthomorphismTriple F ∧ ValidOrthomorphismOffsets F u := by
  let b : Fin 3 → G := fun i ↦ (Fintype.equivFin G).symm (Fin.castLE hG i)
  have hb : Function.Injective b :=
    (Fintype.equivFin G).symm.injective.comp (Fin.castLE_injective hG)
  have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne (0 : G)
  exact ⟨_, _, zmod_three_lift_orthomorphism hb hw hg⟩

private lemma zmod_isUnit_of_coprime {s : ℕ} (hs : Nat.Coprime s 6) :
    IsUnit (2 : ZMod s) ∧ IsUnit (3 : ZMod s) ∧ IsUnit (4 : ZMod s) ∧ IsUnit (-2 : ZMod s) := by
  have h2 : Nat.Coprime 2 s := Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) hs.symm
  have h3 : Nat.Coprime 3 s := Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 6) hs.symm
  have hu2 : IsUnit (2 : ZMod s) := by
    simpa [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 s).mpr h2
  have hu3 : IsUnit (3 : ZMod s) := by
    simpa [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 3 s).mpr h3
  have hu4 : IsUnit (4 : ZMod s) := by
    rw [show (4 : ZMod s) = 2 * 2 by ring]; exact hu2.mul hu2
  exact ⟨hu2, hu3, hu4, hu2.neg⟩

private lemma zmod_mul_bijective {s : ℕ} {a : ZMod s} (ha : IsUnit a) :
    Function.Bijective (fun x : ZMod s ↦ a * x) := by
  rcases ha with ⟨u, rfl⟩
  let e : ZMod s ≃ ZMod s :=
    { toFun := fun x ↦ (u : ZMod s) * x
      invFun := fun x ↦ (u⁻¹ : (ZMod s)ˣ) * x
      left_inv := fun x ↦ by simp [← mul_assoc]
      right_inv := fun x ↦ by simp [← mul_assoc] }
  exact e.bijective

private lemma zmod_three_injective_of_diffs {s : ℕ} (f : Fin 3 → ZMod s)
    (h01 : f 1 - f 0 ≠ 0) (h02 : f 2 - f 0 ≠ 0) (h12 : f 2 - f 1 ≠ 0) :
    Function.Injective f := by
  intro r₁ r₂ h
  fin_cases r₁ <;> fin_cases r₂
  · rfl
  · exact False.elim (h01 (sub_eq_zero.mpr h.symm))
  · exact False.elim (h02 (sub_eq_zero.mpr h.symm))
  · exact False.elim (h01 (sub_eq_zero.mpr h))
  · rfl
  · exact False.elim (h12 (sub_eq_zero.mpr h.symm))
  · exact False.elim (h02 (sub_eq_zero.mpr h))
  · exact False.elim (h12 (sub_eq_zero.mpr h))
  · rfl

/-- For `s` coprime to `6`, `g r x := ![-1, 2, 3] r * x` on `ZMod s` is a `3`-orthomorphism
triple; when `11 ≤ s`, `u = ![-1, 1, 2]` is a valid offset triple. -/
theorem zmod_coprime_six_orthomorphism {s : ℕ} (hs : Nat.Coprime s 6) (hs5 : 5 ≤ s) :
    IsThreeOrthomorphismTriple (fun (r : Fin 3) (x : ZMod s) ↦ ![-1, 2, 3] r * x) ∧
      (11 ≤ s → ValidOrthomorphismOffsets
        (fun (r : Fin 3) (x : ZMod s) ↦ ![-1, 2, 3] r * x) ![-1, 1, 2]) := by
  have : NeZero s := ⟨by omega⟩
  obtain ⟨hu2, hu3, hu4, hum2⟩ := zmod_isUnit_of_coprime hs
  let g : Fin 3 → ZMod s → ZMod s := fun r x ↦ ![-1, 2, 3] r * x
  have hg_orth : IsThreeOrthomorphismTriple g := by
    rw [isThreeOrthomorphismTriple_iff]
    refine ⟨fun r ↦ by simp [g], fun r ↦ ?_, fun r ↦ ?_, fun r₁ r₂ hr x hx ↦ ?_⟩
    · fin_cases r <;> dsimp [g]
      · exact zmod_mul_bijective isUnit_one.neg
      · exact zmod_mul_bijective hu2
      · exact zmod_mul_bijective hu3
    · fin_cases r <;> dsimp [g]
      · rw [show (fun x : ZMod s ↦ -1 * x - x) = fun x ↦ (-2 : ZMod s) * x by ext x; ring]
        exact zmod_mul_bijective hum2
      · rw [show (fun x : ZMod s ↦ 2 * x - x) = fun x ↦ (1 : ZMod s) * x by ext x; ring]
        exact zmod_mul_bijective isUnit_one
      · rw [show (fun x : ZMod s ↦ 3 * x - x) = fun x ↦ (2 : ZMod s) * x by ext x; ring]
        exact zmod_mul_bijective hu2
    · intro heq
      have hmul : (![-1, 2, 3] r₁ - ![-1, 2, 3] r₂ : ZMod s) * x = 0 := by
        simpa [g, sub_mul] using sub_eq_zero.mpr heq
      have hunit : IsUnit (![-1, 2, 3] r₁ - ![-1, 2, 3] r₂ : ZMod s) := by
        fin_cases r₁ <;> fin_cases r₂ <;> dsimp <;> try exact (hr rfl).elim
        · rw [show (-1 : ZMod s) - 2 = -3 by ring]; exact hu3.neg
        · rw [show (-1 : ZMod s) - 3 = -4 by ring]; exact hu4.neg
        · rw [show (2 : ZMod s) - (-1) = 3 by ring]; exact hu3
        · rw [show (2 : ZMod s) - 3 = -1 by ring]; exact isUnit_one.neg
        · rw [show (3 : ZMod s) - (-1) = 4 by ring]; exact hu4
        · rw [show (3 : ZMod s) - 2 = 1 by ring]; exact isUnit_one
      rcases hunit with ⟨u, hu⟩
      have hx0 : x = 0 := by
        calc x = (u⁻¹ : (ZMod s)ˣ) * ((u : ZMod s) * x) := by simp [← mul_assoc]
          _ = (u⁻¹ : (ZMod s)ˣ) * 0 := by rw [hu, hmul]
          _ = 0 := mul_zero _
      exact hx hx0
  refine ⟨hg_orth, fun hs11 ↦ ?_⟩
  have hcast_ne : ∀ a : ℕ, 1 ≤ a → a ≤ 5 → (a : ZMod s) ≠ 0 := fun a ha1 ha5 heq ↦ by
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have h1 : (1 : ZMod s) ≠ 0 := by simpa using hcast_ne 1 (by decide) (by decide)
  have h2 : (2 : ZMod s) ≠ 0 := by simpa using hcast_ne 2 (by decide) (by decide)
  have h3 : (3 : ZMod s) ≠ 0 := by simpa using hcast_ne 3 (by decide) (by decide)
  have h4 : (4 : ZMod s) ≠ 0 := by simpa using hcast_ne 4 (by decide) (by decide)
  have h5 : (5 : ZMod s) ≠ 0 := by simpa using hcast_ne 5 (by decide) (by decide)
  rw [validOrthomorphismOffsets_iff]
  refine ⟨fun r ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases r <;> dsimp
    · exact neg_ne_zero.mpr h1
    · exact h1
    · exact h2
  · exact zmod_three_injective_of_diffs ![-1, 1, 2]
      (by dsimp; rw [show (1 : ZMod s) - (-1) = 2 by ring]; exact h2)
      (by dsimp; rw [show (2 : ZMod s) - (-1) = 3 by ring]; exact h3)
      (by dsimp; rw [show (2 : ZMod s) - 1 = 1 by ring]; exact h1)
  · exact zmod_three_injective_of_diffs (fun r ↦ g r (![-1, 1, 2] r))
      (by dsimp [g]; rw [show (2 : ZMod s) * 1 - (-1 * -1) = 1 by ring]; exact h1)
      (by dsimp [g]; rw [show (3 : ZMod s) * 2 - (-1 * -1) = 5 by ring]; exact h5)
      (by dsimp [g]; rw [show (3 : ZMod s) * 2 - 2 * 1 = 4 by ring]; exact h4)
  · exact zmod_three_injective_of_diffs (fun r ↦ g r (![-1, 1, 2] r) - ![-1, 1, 2] r)
      (by dsimp [g]; rw [show (2 * 1 - 1) - (-1 * -1 - -1 : ZMod s) = -1 by ring]
          exact neg_ne_zero.mpr h1)
      (by dsimp [g]; rw [show (3 * 2 - 2) - (-1 * -1 - -1 : ZMod s) = 2 by ring]; exact h2)
      (by dsimp [g]; rw [show (3 * 2 - 2) - (2 * 1 - 1 : ZMod s) = 3 by ring]; exact h3)

/-- Explicit `3`-orthomorphism table on `ZMod 9`. -/
@[expose] def nineOrthTable (r : Fin 3) (x : ZMod 9) : ZMod 9 :=
  match r with
  | ⟨0, _⟩ => (![0, 2, 1, 6, 8, 7, 4, 3, 5] : Fin 9 → ZMod 9) x
  | ⟨1, _⟩ => (![0, 3, 5, 7, 1, 4, 2, 8, 6] : Fin 9 → ZMod 9) x
  | ⟨2, _⟩ => (![0, 4, 3, 8, 6, 2, 1, 5, 7] : Fin 9 → ZMod 9) x

/-- Definitional unfolding of `nineOrthTable`. -/
lemma nineOrthTable_def (r : Fin 3) (x : ZMod 9) :
    nineOrthTable r x =
      match r with
      | ⟨0, _⟩ => (![0, 2, 1, 6, 8, 7, 4, 3, 5] : Fin 9 → ZMod 9) x
      | ⟨1, _⟩ => (![0, 3, 5, 7, 1, 4, 2, 8, 6] : Fin 9 → ZMod 9) x
      | ⟨2, _⟩ => (![0, 4, 3, 8, 6, 2, 1, 5, 7] : Fin 9 → ZMod 9) x := rfl

/-- Explicit `3`-orthomorphism triple and valid offset triple `![1, 2, 3]` on `ZMod 9`. -/
theorem zmod_nine_orthomorphism :
    IsThreeOrthomorphismTriple nineOrthTable ∧
      ValidOrthomorphismOffsets nineOrthTable ![1, 2, 3] := by
  have hg : IsThreeOrthomorphismTriple nineOrthTable := by
    rw [isThreeOrthomorphismTriple_iff]
    refine ⟨fun r ↦ by fin_cases r <;> decide,
      fun r ↦ Finite.injective_iff_bijective.mp (by fin_cases r <;> decide),
      fun r ↦ Finite.injective_iff_bijective.mp (by fin_cases r <;> decide),
      fun r₁ r₂ hr x hx ↦ ?_⟩
    fin_cases r₁ <;> fin_cases r₂ <;> first | exact False.elim (hr rfl) | (revert x hx; decide)
  have hu : ValidOrthomorphismOffsets nineOrthTable ![1, 2, 3] := by
    rw [validOrthomorphismOffsets_iff]
    exact ⟨by decide, by decide, by decide, by decide⟩
  exact ⟨hg, hu⟩

/-! ### Odd-order `(3, k, k + 1)` trades (`k ≥ 9`) and finite witnesses -/

private lemma exists_threeOrthomorphism_nine_mul_pow (d : ℕ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G)
      (g : Fin 3 → G → G) (u : Fin 3 → G),
      Fintype.card G = 9 * 3 ^ d ∧
        IsThreeOrthomorphismTriple g ∧ ValidOrthomorphismOffsets g u := by
  induction d with
  | zero =>
    exact ⟨ZMod 9, inferInstance, inferInstance, nineOrthTable, ![1, 2, 3],
      by simp, zmod_nine_orthomorphism⟩
  | succ d ih =>
    obtain ⟨G, _, _, g, u, hcard, hg, _⟩ := ih
    have hG3 : 3 ≤ Fintype.card G := by
      rw [hcard]
      exact le_trans (by decide) (Nat.le_mul_of_pos_right 9 (pow_pos (by decide) d))
    obtain ⟨F, u', hF, hu'⟩ := exists_threeOrthomorphism_mul_three hG3 hg
    refine ⟨G × ZMod 3, inferInstance, inferInstance, F, u', ?_, hF, hu'⟩
    rw [Fintype.card_prod, hcard, ZMod.card, pow_succ, mul_assoc]

private lemma exists_threeOrthomorphism_pow_mul {s : ℕ} (hs : Nat.Coprime s 6) (hs5 : 5 ≤ s)
    (b : ℕ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (g : Fin 3 → G → G),
      Fintype.card G = 3 ^ b * s ∧ IsThreeOrthomorphismTriple g := by
  have : NeZero s := ⟨by omega⟩
  induction b with
  | zero =>
    exact ⟨ZMod s, inferInstance, inferInstance, fun r x ↦ ![-1, 2, 3] r * x,
      by simp [ZMod.card], (zmod_coprime_six_orthomorphism hs hs5).1⟩
  | succ b ih =>
    obtain ⟨G, _, _, g, hcard, hg⟩ := ih
    have hG3 : 3 ≤ Fintype.card G := by
      rw [hcard]
      calc 3 ≤ s := by omega
        _ = 1 * s := (one_mul s).symm
        _ ≤ 3 ^ b * s := Nat.mul_le_mul_right s (Nat.one_le_pow b 3 (by decide))
    obtain ⟨F, _, hF, _⟩ := exists_threeOrthomorphism_mul_three hG3 hg
    refine ⟨G × ZMod 3, inferInstance, inferInstance, F, ?_, hF⟩
    rw [Fintype.card_prod, hcard, ZMod.card]; ring

/-- For every odd natural number `k ≥ 9`, a `(3, k, k + 1)` homogeneous Latin trade exists
via `3`-orthomorphism triples on `ZMod s × (ZMod 3)^a` or `ZMod 9 × (ZMod 3)^(a - 2)`. -/
theorem existsHomogeneousLatinTrade_three_pred_odd {k : ℕ} (hk_odd : k % 2 = 1) (hk : 9 ≤ k) :
    ExistsHomogeneousLatinTrade 3 k (k + 1) := by
  let a := k.factorization 3
  let s := ordCompl[3] k
  have hmul : 3 ^ a * s = k := Nat.ordProj_mul_ordCompl_eq_self k 3
  have hs_pos : 1 ≤ s := Nat.ordCompl_pos 3 (by omega)
  have hs_nd3 : ¬ 3 ∣ s := Nat.not_dvd_ordCompl Nat.prime_three (by omega)
  have hs_nd2 : ¬ 2 ∣ s := fun h2s ↦ by
    have h2k : 2 ∣ k := h2s.trans (Nat.ordCompl_dvd k 3)
    omega
  have hs_cop : Nat.Coprime s 6 :=
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hs_nd2)).mul_right
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hs_nd3))
  have hs_cases : s = 1 ∨ 5 ≤ s := by
    rcases (show s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 5 ≤ s by omega) with
      hs | hs | hs | hs | hs5
    · exact Or.inl hs
    · exact False.elim (hs_nd2 (by rw [hs]))
    · exact False.elim (hs_nd3 (by rw [hs]))
    · exact False.elim (hs_nd2 (by rw [hs]; decide))
    · exact Or.inr hs5
  rcases hs_cases with hs1 | hs5
  · have hk_pow : 3 ^ a = k := by simpa [hs1] using hmul
    have ha2 : 2 ≤ a := by
      by_contra ha_lt
      rcases (show a = 0 ∨ a = 1 by omega) with ha0 | ha1
      · rw [ha0] at hk_pow; simp at hk_pow; omega
      · rw [ha1] at hk_pow; simp at hk_pow; omega
    obtain ⟨G, _, _, g, u, hcard, hg, hu⟩ := exists_threeOrthomorphism_nine_mul_pow (a - 2)
    have htrade := existsHomogeneousLatinTrade_three_succ_of_orthomorphism hg hu
    have hcard_k : Fintype.card G = k := by
      rw [hcard, ← hk_pow, show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add,
        show 2 + (a - 2) = a by omega]
    rwa [hcard_k] at htrade
  · have : NeZero s := ⟨by omega⟩
    rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
    · have hks : s = k := by simpa [ha0] using hmul
      have hs11 : 11 ≤ s := by
        by_contra hlt
        rcases (show s = 9 ∨ s = 10 by omega) with hs9 | hs10
        · exact hs_nd3 (by rw [hs9]; decide)
        · exact hs_nd2 (by rw [hs10]; decide)
      obtain ⟨hg, hu⟩ := zmod_coprime_six_orthomorphism hs_cop hs5
      have htrade := existsHomogeneousLatinTrade_three_succ_of_orthomorphism hg (hu hs11)
      rwa [ZMod.card, hks] at htrade
    · obtain ⟨G, _, _, g, hcard, hg⟩ := exists_threeOrthomorphism_pow_mul hs_cop hs5 (a - 1)
      have hG3 : 3 ≤ Fintype.card G := by
        rw [hcard]
        calc 3 ≤ s := by omega
          _ = 1 * s := (one_mul s).symm
          _ ≤ 3 ^ (a - 1) * s := Nat.mul_le_mul_right s (Nat.one_le_pow (a - 1) 3 (by decide))
      obtain ⟨F, u, hF, hu⟩ := exists_threeOrthomorphism_mul_three hG3 hg
      have htrade := existsHomogeneousLatinTrade_three_succ_of_orthomorphism hF hu
      have hcard_k : Fintype.card (G × ZMod 3) = k := by
        rw [Fintype.card_prod, hcard, ZMod.card, ← hmul,
          show 3 ^ (a - 1) * s * 3 = 3 ^ (a - 1 + 1) * s by rw [pow_succ]; ring,
          Nat.sub_add_cancel ha_pos]
      rwa [hcard_k] at htrade

/-- Concrete `(3, 9, 10)` homogeneous Latin trade from `nineOrthTable` on `ZMod 9`. -/
theorem existsHomogeneousLatinTrade_three_nine_ten : ExistsHomogeneousLatinTrade 3 9 10 :=
  existsHomogeneousLatinTrade_three_pred_odd (by decide) (by decide)

/-- Concrete `(3, 11, 12)` homogeneous Latin trade from the linear family on `ZMod 11`. -/
theorem existsHomogeneousLatinTrade_three_eleven_twelve : ExistsHomogeneousLatinTrade 3 11 12 :=
  existsHomogeneousLatinTrade_three_pred_odd (by decide) (by decide)

/-- Concrete `(3, 15, 16)` homogeneous Latin trade from `ZMod 3`-lifting of `ZMod 5`. -/
theorem existsHomogeneousLatinTrade_three_fifteen_sixteen : ExistsHomogeneousLatinTrade 3 15 16 :=
  existsHomogeneousLatinTrade_three_pred_odd (by decide) (by decide)

/-- Negative witness on `ZMod 3`: repeating `x ↦ 2 * x` across all three components satisfies
zero-fixing and orthomorphism bijectivity individually, but fails `IsThreeOrthomorphismTriple`
because components coincide at nonzero elements. -/
theorem not_isThreeOrthomorphismTriple_const_zmodThree :
    ¬ IsThreeOrthomorphismTriple (fun (_ : Fin 3) (x : ZMod 3) ↦ 2 * x) := fun h ↦
  h.2.2.2 0 1 (by decide) 1 (by decide) rfl

/-- Negative witness on `ZMod 5`: `u = ![-1, 1, 2]` fails `ValidOrthomorphismOffsets` for
`g r x := ![-1, 2, 3] r * x` because `(-1) * (-1) = 3 * 2` in `ZMod 5`. -/
theorem not_validOrthomorphismOffsets_zmodFive :
    ¬ ValidOrthomorphismOffsets (fun (r : Fin 3) (x : ZMod 5) ↦ ![-1, 2, 3] r * x)
      ![-1, 1, 2] := fun h ↦
  (by decide : (0 : Fin 3) ≠ 2) (h.2.2.1 (by decide))

end Orthomorphism

end LatinTrade

end
