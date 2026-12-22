module

public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.Puncture.Basic
public import TauCeti.InformationTheory.Coding.TernaryGolay

import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations
import TauCeti.InformationTheory.Hamming

/-!
# Punctured and Shortened Ternary Golay Codes, Perfection, and Seidel Sums

This module develops the structural, enumerative, packing, and intersection theory of the
single-coordinate punctured and shortened `[12, 6, 6]_3` extended ternary Golay codes
`punctureAt code i` and `shortenAt code i` for every deleted coordinate `i : Fin 12`:

1. **Dimensions, cardinalities, and duality**: `punctureAt code i` is `[11, 6, 5]_3` of
   cardinality `729`, its Euclidean dual is `shortenAt code i`, and `shortenAt code i` is
   `[11, 5, 6]_3` of cardinality `243` with all nonzero weights in `{6, 9}`.
2. **Coordinate-evaluation surjectivity**: since `(shortenAt code i).euclideanDual` equals
   `punctureAt code i` (which has minimum distance `≥ 5`), linear duality implies that restriction
   of `shortenAt code i` to any subset of `≤ 4` coordinates is surjective; in particular
   single-coordinate and pair-coordinate evaluation fibers have exact cardinalities `81` and `27`.
3. **Weight distributions and sporadic `2`-perfection**: double counting determines the exact weight
   distribution `(1, 132, 110)` at weights `(0, 6, 9)` of `shortenAt code i`, proves every
   coordinate `i` is met by a hexad in `code`, establishes exact minimum distance `5`,
   `2`-perfection, and covering radius `2` of `punctureAt code i`, and computes single-coordinate
   weight fibers `(60, 20)` at `0` and `(36, 45)` at `a ≠ 0`.
4. **Ternary weight-coset identity and Seidel intersection counts**: proving the coordinatewise
   ternary identity `wt y + wt (y - z) + wt (y + z) = 2 wt z + 3 #{k | z k = 0 ∧ y k ≠ 0}` and
   analyzing the projection onto the zero set of `z` yields the exact strongly regular intersection
   counts `81` (for `wt z = 6`) and `60` (for `wt z = 9`) and Seidel inner-product sums `41` and
   `-47` on `shortenAt code i`.
5. **Concrete perfection and covering witnesses**: `punctureAt code 0` is `2`-perfect, whereas the
   extended code `code` itself is not `2`-perfect and has covering radius `3`.

## Main declarations

* `TauCeti.TernaryGolay.finrank_punctureAt_code`, `TauCeti.TernaryGolay.natCard_punctureAt_code`,
  `TauCeti.TernaryGolay.euclideanDual_punctureAt_code`,
  `TauCeti.TernaryGolay.euclideanDual_shortenAt_code`,
  `TauCeti.TernaryGolay.finrank_shortenAt_code`, `TauCeti.TernaryGolay.natCard_shortenAt_code`,
  `TauCeti.TernaryGolay.hammingNorm_mem_shortenAt_code`,
  `TauCeti.TernaryGolay.five_le_hammingMinDist_punctureAt_code`.
* `TauCeti.TernaryGolay.natCard_shortenAt_code_apply_eq`,
  `TauCeti.TernaryGolay.natCard_shortenAt_code_apply_pair_eq`.
* `TauCeti.TernaryGolay.weightDistribution_shortenAt_code`,
  `TauCeti.TernaryGolay.hammingMinDist_shortenAt_code`,
  `TauCeti.TernaryGolay.exists_mem_code_hammingNorm_eq_six_and_apply_ne_zero`,
  `TauCeti.TernaryGolay.hammingMinDist_punctureAt_code`,
  `TauCeti.TernaryGolay.parameters_punctureAt_code`,
  `TauCeti.TernaryGolay.natCard_punctureAt_code_mul_hammingBallVolume_two`,
  `TauCeti.TernaryGolay.isPerfectCode_punctureAt_code`,
  `TauCeti.TernaryGolay.coveringRadius_punctureAt_code`.
* `TauCeti.TernaryGolay.natCard_shortenAt_code_apply_zero_hammingNorm_six`,
  `TauCeti.TernaryGolay.natCard_shortenAt_code_apply_zero_hammingNorm_nine`,
  `TauCeti.TernaryGolay.natCard_shortenAt_code_apply_eq_hammingNorm_six`,
  `TauCeti.TernaryGolay.natCard_shortenAt_code_apply_eq_hammingNorm_nine`.
* `TauCeti.TernaryGolay.hammingNorm_add_hammingNorm_sub_add_hammingNorm_add_zmod_three`,
  `TauCeti.TernaryGolay.natCard_inter_hammingNorm_six_of_hammingNorm_six`,
  `TauCeti.TernaryGolay.seidelSum_shortenAt_code_of_hammingNorm_six`,
  `TauCeti.TernaryGolay.natCard_inter_hammingNorm_six_of_hammingNorm_nine`,
  `TauCeti.TernaryGolay.seidelSum_shortenAt_code_of_hammingNorm_nine`.
* `TauCeti.TernaryGolay.isPerfectCode_punctureAt_code_zero`,
  `TauCeti.TernaryGolay.not_isPerfectCode_code_two`,
  `TauCeti.TernaryGolay.coveringRadius_code`.

## References

* Hong-Jun Ge, Jack Koolen, Akihiro Munemasa, *A 2-distance set with 277 points in the Euclidean
  space of dimension 23*, arXiv:2504.18110 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace TauCeti.TernaryGolay

/-! ### Private utility lemmas -/

private lemma card_compl_singleton_fin12 (i : Fin 12) :
    Fintype.card ({i}ᶜ : Set (Fin 12)) = 11 := by
  rw [Fintype.card_compl_set]; simp

private lemma natCard_submodule_subtype_eq {ι R : Type*} [Semiring R]
    (C : Submodule R (ι → R)) (P : (ι → R) → Prop) [DecidablePred P]
    (F : Finset (ι → R)) (hF : ∀ x, x ∈ F ↔ x ∈ C) :
    Nat.card {y : C // P y.val} = (F.filter P).card := by
  classical
  let e : {y : C // P y.val} ≃ {x : ι → R // x ∈ F.filter P} :=
    { toFun := fun y ↦ ⟨y.val.val, Finset.mem_filter.mpr ⟨(hF y.val.val).mpr y.val.property,
        y.property⟩⟩
      invFun := fun x ↦ ⟨⟨x.val, (hF x.val).mp (Finset.mem_filter.mp x.property).1⟩,
        (Finset.mem_filter.mp x.property).2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  refine (Nat.card_congr e).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma sum_hammingNorm_eq_sum_card_filter_ne_zero {ι α : Type*} [Fintype ι] [Zero α]
    [DecidableEq α] (F : Finset (ι → α)) :
    ∑ y ∈ F, hammingNorm y = ∑ j : ι, (F.filter fun y ↦ y j ≠ 0).card := by
  simp_rw [hammingNorm, Finset.card_filter]
  rw [Finset.sum_comm]

private lemma natCard_fiber_eq_of_surjective {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W] [Finite V] [Finite W]
    (f : V →ₗ[ZMod 3] W) (hf : Function.Surjective f) (w : W) :
    Nat.card {v : V // f v = w} * Nat.card W = Nat.card V := by
  obtain ⟨v₀, rfl⟩ := hf w
  have hfiber : Nat.card {v : V // f v = f v₀} = Nat.card (LinearMap.ker f) := by
    refine Nat.card_congr ⟨fun v ↦ ⟨v.val - v₀, by simp [LinearMap.mem_ker, v.property]⟩,
      fun u ↦ ⟨u.val + v₀, by simp [LinearMap.mem_ker.mp u.property]⟩,
      fun _ ↦ Subtype.ext (sub_add_cancel _ _), fun _ ↦ Subtype.ext (add_sub_cancel_right _ _)⟩
  rw [hfiber, Module.natCard_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker f),
    Module.natCard_eq_pow_finrank (K := ZMod 3) (V := W),
    Module.natCard_eq_pow_finrank (K := ZMod 3) (V := V), ← pow_add]
  have hrn := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at hrn
  rw [add_comm, hrn]

private lemma zmod3_trichotomy : ∀ x a : ZMod 3, a ≠ 0 → x = 0 ∨ x = a ∨ x = -a := by decide

private lemma zmod3_ne_neg_self : ∀ a : ZMod 3, a ≠ 0 → a ≠ -a := by decide

private lemma zmod3_coord_coset_id (a b : ZMod 3) :
    ((if a ≠ 0 then 1 else 0) + (if a - b ≠ 0 then 1 else 0) +
        (if a + b ≠ 0 then 1 else 0)) =
      2 * (if b ≠ 0 then 1 else 0) + 3 * (if b = 0 ∧ a ≠ 0 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod3_finset_sum_eq {α : Type*} [AddCommMonoid α] (f : ZMod 3 → α) :
    ∑ a : ZMod 3, f a = f 0 + f 1 + f 2 := by
  have h : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private lemma zmod3_coset_weights_summary (w : ZMod 3 → ℕ) (hw : ∀ a, w a = 6 ∨ w a = 9) :
    (∑ a : ZMod 3, if w a = 6 ∧ w (a - 1) = 6 then 1 else 0) =
        (if w 0 + w 1 + w 2 = 18 then 3 else if w 0 + w 1 + w 2 = 21 then 1 else 0) ∧
      (∑ a : ZMod 3, (if w a = 6 then (1 : ℤ) else -1) *
          (if w (a - 1) = 6 then 1 else -1)) =
        (if w 0 + w 1 + w 2 = 18 then 3
          else if w 0 + w 1 + w 2 = 21 then -1
          else if w 0 + w 1 + w 2 = 24 then -1 else 3) := by
  have h0_1 : (0 : ZMod 3) - 1 = 2 := by decide
  have h1_1 : (1 : ZMod 3) - 1 = 0 := by decide
  have h2_1 : (2 : ZMod 3) - 1 = 1 := by decide
  rw [zmod3_finset_sum_eq, zmod3_finset_sum_eq, h0_1, h1_1, h2_1]
  rcases hw 0 with h0 | h0 <;> rcases hw 1 with h1 | h1 <;> rcases hw 2 with h2 | h2 <;>
    simp [h0, h1, h2]

private lemma spc_fin5_shell_counts :
    let g : (Fin 4 → ZMod 3) → ℕ :=
      fun w ↦ hammingNorm (Fin.cons (-∑ k, w k) w : Fin 5 → ZMod 3)
    ((Finset.univ.filter fun w ↦ g w = 0).card = 1) ∧
      ((Finset.univ.filter fun w ↦ g w = 1).card = 0) ∧
      ((Finset.univ.filter fun w ↦ g w = 2).card = 20) ∧
      ((Finset.univ.filter fun w ↦ g w = 3).card = 20) ∧
      ((Finset.univ.filter fun w ↦ g w = 4).card = 30) ∧
      ((Finset.univ.filter fun w ↦ g w = 5).card = 10) := by
  decide

private lemma fin2_zmod3_shell_counts :
    ((Finset.univ.filter fun w : Fin 2 → ZMod 3 ↦ hammingNorm w = 1).card = 4) ∧
      ((Finset.univ.filter fun w : Fin 2 → ZMod 3 ↦ hammingNorm w = 2).card = 4) := by
  decide

/-! ### Dimensions, duals, weights, and minimum-distance lower bound -/

/-- A punctured ternary Golay code has dimension six. -/
@[simp]
theorem finrank_punctureAt_code (i : Fin 12) :
    Module.finrank (ZMod 3) (punctureAt code i) = 6 := by
  rw [finrank_punctureAt_eq code i (by rw [hammingMinDist_code]; norm_num), finrank_code]

/-- A punctured ternary Golay code has 729 words. -/
@[simp↓]
theorem natCard_punctureAt_code (i : Fin 12) : Nat.card (punctureAt code i) = 729 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3), finrank_punctureAt_code, Nat.card_zmod]
  norm_num

/-- The Euclidean dual of a punctured ternary Golay code is the shortened ternary Golay code at
the same coordinate. -/
@[simp, nolint simpNF]
theorem euclideanDual_punctureAt_code (i : Fin 12) :
    (punctureAt code i).euclideanDual = shortenAt code i := by
  rw [euclideanDual_punctureAt, euclideanDual_code]

/-- The Euclidean dual of a shortened ternary Golay code is the punctured ternary Golay code at
the same coordinate. -/
@[simp, nolint simpNF]
theorem euclideanDual_shortenAt_code (i : Fin 12) :
    (shortenAt code i).euclideanDual = punctureAt code i := by
  rw [euclideanDual_shortenAt, euclideanDual_code]

/-- A shortened ternary Golay code has dimension five. -/
@[simp]
theorem finrank_shortenAt_code (i : Fin 12) :
    Module.finrank (ZMod 3) (shortenAt code i) = 5 := by
  have h := Submodule.finrank_add_finrank_euclideanDual (punctureAt code i)
  rw [finrank_punctureAt_code, euclideanDual_punctureAt_code, card_compl_singleton_fin12] at h
  omega

/-- A shortened ternary Golay code has 243 words. -/
@[simp↓]
theorem natCard_shortenAt_code (i : Fin 12) : Nat.card (shortenAt code i) = 243 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3), finrank_shortenAt_code, Nat.card_zmod]
  norm_num

/-- Every word in a shortened ternary Golay code has Hamming weight `0`, `6`, or `9`. -/
theorem hammingNorm_mem_shortenAt_code {i : Fin 12} {y : ({i}ᶜ : Set (Fin 12)) → ZMod 3}
    (hy : y ∈ shortenAt code i) :
    hammingNorm y ∈ ({0, 6, 9} : Finset ℕ) := by
  obtain ⟨x, hx, hxi, hxy⟩ := mem_shortenAt.mp hy
  have hdom : ({i}ᶜ : Set (Fin 12)).domRestrict x = y := funext hxy
  have hcompl : (({i}ᶜ : Set (Fin 12))ᶜ).domRestrict x = 0 := by
    ext j
    have hj : j.val = i := by simpa using j.property
    simpa [Set.domRestrict_apply, hj] using hxi
  have hwt : hammingNorm x = hammingNorm y := by
    rw [hammingNorm_eq_domRestrict_add_domRestrict_compl ({i}ᶜ : Set (Fin 12)) x, hdom, hcompl,
      hammingNorm_zero, add_zero]
  have hmem := hammingNorm_mem hx
  rw [hwt] at hmem
  have hle : hammingNorm y ≤ 11 := by
    simpa only [card_compl_singleton_fin12] using hammingNorm_le_card_fintype (x := y)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  rcases hmem with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · omega

/-- Deleting one coordinate from the extended ternary Golay code leaves minimum distance at least
five. -/
theorem five_le_hammingMinDist_punctureAt_code (i : Fin 12) :
    5 ≤ Set.hammingMinDist (punctureAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3)) := by
  have h := hammingMinDist_le_hammingMinDist_punctureAt_add_one code i
  rw [hammingMinDist_code] at h
  omega

/-! ### Linear duality and coordinate-evaluation surjectivity -/

private noncomputable def restrictShorten (i : Fin 12) (S : Finset ({i}ᶜ : Set (Fin 12))) :
    shortenAt code i →ₗ[ZMod 3] (S → ZMod 3) where
  toFun y k := y.val k.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma restrictShorten_surjective (i : Fin 12) (S : Finset ({i}ᶜ : Set (Fin 12)))
    (hS : S.card ≤ 4) :
    Function.Surjective (restrictShorten i S) := by
  classical
  by_contra hsurj
  set f := restrictShorten i S
  set R := LinearMap.range f
  have hR_ne_top : R ≠ ⊤ := fun htop ↦ hsurj (LinearMap.range_eq_top.mp htop)
  have hfin_lt : Module.finrank (ZMod 3) R < S.card := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hR_ne_top)
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hlt
  have hdual_pos : 0 < Module.finrank (ZMod 3) R.euclideanDual := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual R
    rw [Fintype.card_coe] at hsum
    omega
  have hdual_ne : R.euclideanDual ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdual_pos; omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual_ne
  let w : ({i}ᶜ : Set (Fin 12)) → ZMod 3 := Subtype.val.extend c 0
  have hw_mem : w ∈ punctureAt code i := by
    rw [← euclideanDual_shortenAt_code, Submodule.mem_euclideanDual]
    intro y hy
    rw [dotProduct_extend_zero Subtype.val_injective y c]
    exact Submodule.mem_euclideanDual.mp hc (f ⟨y, hy⟩) ⟨⟨y, hy⟩, rfl⟩
  have hw0 : w ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hc0
    intro hw
    have hwk : w k.val = 0 := congrFun hw k.val
    have hext : w k.val = c k := Subtype.val_injective.extend_apply c 0 k
    exact hk (hext.symm.trans hwk)
  have hwnorm : hammingNorm w ≤ 4 := by
    have hsub : (Finset.univ.filter fun j : ({i}ᶜ : Set (Fin 12)) ↦ w j ≠ 0) ⊆ S := by
      intro j hj
      by_contra hjS
      have hnot : ¬ ∃ k : S, k.val = j := fun ⟨k, hk⟩ ↦ hjS (hk ▸ k.property)
      have hwj : w j = 0 := Function.extend_apply' c (0 : ({i}ᶜ : Set (Fin 12)) → ZMod 3) j hnot
      exact (Finset.mem_filter.mp hj).2 hwj
    exact (Finset.card_le_card hsub).trans hS
  have hle := Set.hammingMinDist_le_hammingNorm (punctureAt code i).zero_mem hw_mem hw0
  have h5 := five_le_hammingMinDist_punctureAt_code i
  omega

/-- Evaluating `shortenAt code i` at any coordinate `j ≠ i` hits every scalar in `ZMod 3`
equally often (`81` times). -/
theorem natCard_shortenAt_code_apply_eq (i : Fin 12) (j : ({i}ᶜ : Set (Fin 12)))
    (a : ZMod 3) :
    Nat.card {y : shortenAt code i // y.val j = a} = 81 := by
  have hsurj := restrictShorten_surjective i {j} (by simp)
  have hfib := natCard_fiber_eq_of_surjective (restrictShorten i {j}) hsurj (fun _ ↦ a)
  have hcardW : Nat.card (({j} : Finset ({i}ᶜ : Set (Fin 12))) → ZMod 3) = 3 := by
    simp [Nat.card_eq_fintype_card]
  have heq : Nat.card {y : shortenAt code i // y.val j = a} =
      Nat.card {y : shortenAt code i // restrictShorten i {j} y = fun _ ↦ a} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun y ↦ ?_)
    constructor
    · intro hy
      ext k
      have hk : k.val = j := Finset.mem_singleton.mp k.property
      simp [restrictShorten, hk, hy]
    · intro hy
      exact congrFun hy ⟨j, Finset.mem_singleton_self j⟩
  rw [← heq, hcardW, natCard_shortenAt_code] at hfib
  omega

/-- Evaluating `shortenAt code i` at any two distinct coordinates `j₁, j₂ ≠ i` hits every ordered
pair `(a₁, a₂) : ZMod 3 × ZMod 3` equally often (`27` times). -/
theorem natCard_shortenAt_code_apply_pair_eq (i : Fin 12)
    {j₁ j₂ : ({i}ᶜ : Set (Fin 12))} (hj : j₁ ≠ j₂) (a₁ a₂ : ZMod 3) :
    Nat.card {y : shortenAt code i // y.val j₁ = a₁ ∧ y.val j₂ = a₂} = 27 := by
  have hsurj := restrictShorten_surjective i {j₁, j₂} (by rw [Finset.card_pair hj]; norm_num)
  let target : ({j₁, j₂} : Finset ({i}ᶜ : Set (Fin 12))) → ZMod 3 :=
    fun k ↦ if k.val = j₁ then a₁ else a₂
  have hfib := natCard_fiber_eq_of_surjective (restrictShorten i {j₁, j₂}) hsurj target
  have hcardW : Nat.card (({j₁, j₂} : Finset ({i}ᶜ : Set (Fin 12))) → ZMod 3) = 9 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Finset.card_pair hj,
      ZMod.card]
    norm_num
  have heq : Nat.card {y : shortenAt code i // y.val j₁ = a₁ ∧ y.val j₂ = a₂} =
      Nat.card {y : shortenAt code i // restrictShorten i {j₁, j₂} y = target} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun y ↦ ?_)
    constructor
    · rintro ⟨h1, h2⟩
      ext k
      rcases Finset.mem_insert.mp k.property with hk1 | hk2
      · simp [restrictShorten, target, hk1, h1]
      · have hk2' : k.val = j₂ := Finset.mem_singleton.mp hk2
        have hne : j₂ ≠ j₁ := hj.symm
        simp [restrictShorten, target, hk2', hne, h2]
    · intro hy
      exact ⟨by simpa [restrictShorten, target] using congrFun hy ⟨j₁, Finset.mem_insert_self j₁ _⟩,
        by simpa [restrictShorten, target, hj.symm] using
          congrFun hy ⟨j₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)⟩⟩
  rw [← heq, hcardW, natCard_shortenAt_code] at hfib
  omega

/-! ### Weight distribution of `shortenAt code i` and `2`-perfection of `punctureAt code i` -/

/-- The exact weight distribution of a shortened ternary Golay code: `1` word of weight `0`,
`132` words of weight `6`, and `110` words of weight `9`. -/
@[simp]
theorem weightDistribution_shortenAt_code (i : Fin 12) (w : ℕ) :
    (shortenAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3)).weightDistribution w =
      if w = 0 then 1 else if w = 6 then 132 else if w = 9 then 110 else 0 := by
  classical
  set C := (shortenAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3))
  set F := (Set.toFinite C).toFinset
  have hF : ∀ x, x ∈ F ↔ x ∈ shortenAt code i := fun x ↦ by simp [F, C]
  have hvanish : ∀ u, u ≠ 0 → u ≠ 6 → u ≠ 9 → C.weightDistribution u = 0 := by
    intro u hu0 hu6 hu9
    by_contra hu
    obtain ⟨y, hy, hyw⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite C)).mp hu
    have hmem := hammingNorm_mem_shortenAt_code hy
    rw [hyw] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    tauto
  have h0 : C.weightDistribution 0 = 1 := Set.weightDistribution_zero (shortenAt code i).zero_mem
  have hsum_card : ∑ u ∈ Finset.range (11 + 1), C.weightDistribution u = 243 := by
    have hsw := Set.sum_weightDistribution (Set.toFinite C)
    rw [card_compl_singleton_fin12] at hsw
    have hc : Nat.card C = 243 := by
      change Nat.card (shortenAt code i) = 243
      exact natCard_shortenAt_code i
    exact hsw.trans hc
  have hmain12 : (Finset.range (11 + 1)).filter (fun u ↦ u = 0 ∨ u = 6 ∨ u = 9) = {0, 6, 9} := by
    decide
  have hsum_split : ∑ u ∈ Finset.range (11 + 1), C.weightDistribution u =
      C.weightDistribution 0 + C.weightDistribution 6 + C.weightDistribution 9 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range (11 + 1))
      (p := fun u ↦ u = 0 ∨ u = 6 ∨ u = 9)]
    have hrest : ∑ u ∈ (Finset.range (11 + 1)).filter (fun u ↦ ¬ (u = 0 ∨ u = 6 ∨ u = 9)),
        C.weightDistribution u = 0 := Finset.sum_eq_zero fun u hu ↦ by
      have hu' := (Finset.mem_filter.mp hu).2; push Not at hu'
      exact hvanish u hu'.1 hu'.2.1 hu'.2.2
    rw [hrest, add_zero, hmain12]
    simp [add_assoc]
  have hA_sum : C.weightDistribution 6 + C.weightDistribution 9 = 242 := by omega
  have hdouble1 : ∑ y ∈ F, hammingNorm y =
      6 * C.weightDistribution 6 + 9 * C.weightDistribution 9 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := F) (g := hammingNorm)
      (t := Finset.range (11 + 1)) (f := fun y ↦ hammingNorm y)
      (fun y _ ↦ Finset.mem_range.mpr (by
        have hle := hammingNorm_le_card_fintype (x := y)
        rw [card_compl_singleton_fin12] at hle
        omega))
    rw [← hfib]
    have hterm : ∀ u ∈ Finset.range (11 + 1),
        (∑ y ∈ F.filter (fun y ↦ hammingNorm y = u), hammingNorm y) =
          u * C.weightDistribution u := fun u _ ↦ by
      rw [Finset.sum_congr rfl (fun y hy ↦ (Finset.mem_filter.mp hy).2), Finset.sum_const,
        smul_eq_mul, Set.weightDistribution_eq_card_filter (Set.toFinite C) u, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter_add_sum_filter_not
      (s := Finset.range (11 + 1)) (p := fun u ↦ u = 0 ∨ u = 6 ∨ u = 9)]
    have hrest : ∑ u ∈ (Finset.range (11 + 1)).filter (fun u ↦ ¬ (u = 0 ∨ u = 6 ∨ u = 9)),
        u * C.weightDistribution u = 0 := Finset.sum_eq_zero fun u hu ↦ by
      have hu' := (Finset.mem_filter.mp hu).2; push Not at hu'
      rw [hvanish u hu'.1 hu'.2.1 hu'.2.2, mul_zero]
    rw [hrest, add_zero, hmain12]
    simp
  have hdouble2 : ∑ y ∈ F, hammingNorm y = 1782 := by
    rw [sum_hammingNorm_eq_sum_card_filter_ne_zero]
    have hcoord : ∀ j : ({i}ᶜ : Set (Fin 12)), (F.filter fun y ↦ y j ≠ 0).card = 162 := by
      intro j
      have hpart := Finset.card_filter_add_card_filter_not (s := F) (fun y ↦ y j = 0)
      have hF_card : F.card = 243 := by
        rw [← Nat.card_eq_card_finite_toFinset (Set.toFinite C)]
        exact natCard_shortenAt_code i
      have hz : (F.filter fun y ↦ y j = 0).card = 81 := by
        rw [← natCard_submodule_subtype_eq (shortenAt code i) (fun y ↦ y j = 0) F hF]
        exact natCard_shortenAt_code_apply_eq i j 0
      have hne_eq : (F.filter fun y ↦ ¬ y j = 0) = F.filter (fun y ↦ y j ≠ 0) := rfl
      rw [hz, hne_eq, hF_card] at hpart
      omega
    rw [Finset.sum_congr rfl fun j _ ↦ hcoord j, Finset.sum_const, Finset.card_univ,
      card_compl_singleton_fin12]
    norm_num
  have hA6 : C.weightDistribution 6 = 132 := by omega
  have hA9 : C.weightDistribution 9 = 110 := by omega
  by_cases hw0 : w = 0
  · subst w; simp [h0]
  · by_cases hw6 : w = 6
    · subst w; simp [hA6]
    · by_cases hw9 : w = 9
      · subst w; simp [hA9]
      · simp [hw0, hw6, hw9, hvanish w hw0 hw6 hw9]

/-- Every shortened ternary Golay code has minimum distance six. -/
@[simp]
theorem hammingMinDist_shortenAt_code (i : Fin 12) :
    Set.hammingMinDist (shortenAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3)) = 6 := by
  rw [← Submodule.coe_toAddSubgroup,
    Set.hammingMinDist_eq_sInf_weightDistribution (Set.toFinite _), Submodule.coe_toAddSubgroup]
  have hs : {w | 0 < w ∧ (shortenAt code i :
      Set (({i}ᶜ : Set (Fin 12)) → ZMod 3)).weightDistribution w ≠ 0} = ({6, 9} : Set ℕ) := by
    ext w
    simp only [weightDistribution_shortenAt_code, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    split_ifs <;> omega
  rw [hs]
  norm_num

/-- Every coordinate of the extended ternary Golay code is met by a codeword of weight six. -/
theorem exists_mem_code_hammingNorm_eq_six_and_apply_ne_zero (i : Fin 12) :
    ∃ x ∈ code, hammingNorm x = 6 ∧ x i ≠ 0 := by
  by_contra hnone
  push Not at hnone
  let e : {x : Fin 12 → ZMod 3 // x ∈ code ∧ hammingNorm x = 6} ↪
      {y : ({i}ᶜ : Set (Fin 12)) → ZMod 3 // y ∈ shortenAt code i ∧ hammingNorm y = 6} :=
    { toFun := fun x ↦ ⟨({i}ᶜ : Set (Fin 12)).domRestrict x.val, by
        refine ⟨mem_shortenAt.mpr ⟨x.val, x.property.1, hnone x.val x.property.1 x.property.2, fun
            _ ↦ rfl⟩, ?_⟩
        have hxi := hnone x.val x.property.1 x.property.2
        have hcompl : (({i}ᶜ : Set (Fin 12))ᶜ).domRestrict x.val = 0 := by
          ext j
          have hj : j.val = i := by simpa using j.property
          simpa [Set.domRestrict_apply, hj] using hxi
        have hsplit := hammingNorm_eq_domRestrict_add_domRestrict_compl ({i}ᶜ : Set (Fin 12)) x.val
        rw [hcompl, hammingNorm_zero, add_zero] at hsplit
        exact hsplit.symm.trans x.property.2⟩
      inj' := fun x₁ x₂ h ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : j = i
        · subst hj
          exact (hnone x₁.val x₁.property.1 x₁.property.2).trans
              (hnone x₂.val x₂.property.1 x₂.property.2).symm
        · exact congrFun (congrArg Subtype.val h) ⟨j, hj⟩ }
  have hle : (code : Set (Fin 12 → ZMod 3)).weightDistribution 6 ≤
      (shortenAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3)).weightDistribution 6 := by
    rw [Set.weightDistribution_def, Set.weightDistribution_def]
    exact Nat.card_le_card_of_injective e e.injective
  rw [weightDistribution_code, weightDistribution_shortenAt_code] at hle
  norm_num at hle

/-- Every punctured ternary Golay code has minimum distance five. -/
@[simp]
theorem hammingMinDist_punctureAt_code (i : Fin 12) :
    Set.hammingMinDist (punctureAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3)) = 5 := by
  obtain ⟨x, hx, hxw, hxi⟩ := exists_mem_code_hammingNorm_eq_six_and_apply_ne_zero i
  have h := hammingMinDist_punctureAt_add_one_eq code i
    (by rw [hammingMinDist_code]; norm_num) hx (by simpa [hammingMinDist_code] using hxw) hxi
  rw [hammingMinDist_code] at h
  omega

/-- Every punctured ternary Golay code has parameters `[11, 6, 5]_3`. -/
theorem parameters_punctureAt_code (i : Fin 12) :
    (Fintype.card ({i}ᶜ : Set (Fin 12)), Module.finrank (ZMod 3) (punctureAt code i),
      Set.hammingMinDist (punctureAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3))) =
        (11, 6, 5) := by
  rw [card_compl_singleton_fin12, finrank_punctureAt_code, hammingMinDist_punctureAt_code]

/-- Sphere-packing equality `3 ^ 6 * V_3(11, 2) = 3 ^ 11` for the `[11, 6, 5]_3` punctured ternary
Golay code at any deleted coordinate `i : Fin 12`. -/
theorem natCard_punctureAt_code_mul_hammingBallVolume_two (i : Fin 12) :
    Nat.card (punctureAt code i) *
        hammingBallVolume (Fintype.card (ZMod 3)) (Fintype.card ({i}ᶜ : Set (Fin 12))) 2 =
      Fintype.card (ZMod 3) ^ Fintype.card ({i}ᶜ : Set (Fin 12)) := by
  rw [natCard_punctureAt_code, card_compl_singleton_fin12, ZMod.card, hammingBallVolume_def]
  decide

/-- **Sporadic `2`-perfection of the `[11, 6, 5]_3` punctured ternary Golay code**: deleting any
coordinate `i : Fin 12` from the extended ternary Golay code yields a `2`-perfect code. -/
theorem isPerfectCode_punctureAt_code (i : Fin 12) :
    IsPerfectCode (punctureAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3)) 2 := by
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  have hd : 2 * 2 + 1 ≤ Set.hammingMinDist
      (punctureAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3)) := by
    rw [hammingMinDist_punctureAt_code]
  refine ⟨pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist hd, ?_⟩
  rw [SetLike.coe_sort_coe]
  exact natCard_punctureAt_code_mul_hammingBallVolume_two i

/-- The `[11, 6, 5]_3` punctured ternary Golay code has exact covering radius `2`. -/
@[simp]
theorem coveringRadius_punctureAt_code (i : Fin 12) :
    coveringRadius (punctureAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3)) = 2 := by
  have hC : (punctureAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3)).Nontrivial := by
    rw [← Set.hammingMinDist_pos_iff, hammingMinDist_punctureAt_code]
    omega
  have ht : 2 < Fintype.card ({i}ᶜ : Set (Fin 12)) := by
    rw [card_compl_singleton_fin12]
    omega
  exact (isPerfectCode_punctureAt_code i).coveringRadius_eq hC ht

/-! ### Single-coordinate weight counts of `shortenAt code i` -/

private lemma natCard_shortenAt_code_apply_zero_counts (i : Fin 12)
    (j : ({i}ᶜ : Set (Fin 12))) :
    Nat.card {y : shortenAt code i // y.val j = 0 ∧ hammingNorm y.val = 6} = 60 ∧
      Nat.card {y : shortenAt code i // y.val j = 0 ∧ hammingNorm y.val = 9} = 20 := by
  classical
  set C := (shortenAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3))
  set F := (Set.toFinite C).toFinset
  have hF : ∀ x, x ∈ F ↔ x ∈ shortenAt code i := fun x ↦ by simp [F, C]
  set F₀ := F.filter fun y ↦ y j = 0
  have hF₀_card : F₀.card = 81 := by
    rw [← natCard_submodule_subtype_eq (shortenAt code i) (fun y ↦ y j = 0) F hF]
    exact natCard_shortenAt_code_apply_eq i j 0
  have hcount : ∀ w ∈ F₀, hammingNorm w ∈ ({0, 6, 9} : Finset ℕ) := fun w hw ↦
    hammingNorm_mem_shortenAt_code ((hF w).mp (Finset.mem_filter.mp hw).1)
  have hzero : F₀.filter (fun y ↦ hammingNorm y = 0) = {0} := by
    ext y
    simp only [F₀, Finset.mem_filter, hF, hammingNorm_eq_zero, Finset.mem_singleton]
    exact ⟨fun ⟨_, hy⟩ ↦ hy, fun h ↦ by subst h; exact ⟨⟨(shortenAt code i).zero_mem, rfl⟩, rfl⟩⟩
  have h0_card : (F₀.filter fun y ↦ hammingNorm y = 0).card = 1 := by
    rw [hzero, Finset.card_singleton]
  set B6 := (F₀.filter fun y ↦ hammingNorm y = 6).card
  set B9 := (F₀.filter fun y ↦ hammingNorm y = 9).card
  have hB_sum : B6 + B9 = 80 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := F₀) (f := hammingNorm)
      (t := ({0, 6, 9} : Finset ℕ)) (fun w hw ↦ hcount w hw)
    rw [hF₀_card] at hfib
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({6, 9} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({9} : Finset ℕ)), Finset.sum_singleton] at hfib
    change 81 = (F₀.filter fun y ↦ hammingNorm y = 0).card + (B6 + B9) at hfib
    rw [h0_card] at hfib
    omega
  have hdouble1 : ∑ y ∈ F₀, hammingNorm y = 6 * B6 + 9 * B9 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := F₀) (g := hammingNorm)
      (t := ({0, 6, 9} : Finset ℕ)) (f := fun y ↦ hammingNorm y) (fun w hw ↦ hcount w hw)
    rw [← hfib]
    have hterm : ∀ u ∈ ({0, 6, 9} : Finset ℕ),
        (∑ y ∈ F₀.filter (fun y ↦ hammingNorm y = u), hammingNorm y) =
          u * (F₀.filter fun y ↦ hammingNorm y = u).card := fun u _ ↦ by
      rw [Finset.sum_congr rfl (fun y hy ↦ (Finset.mem_filter.mp hy).2), Finset.sum_const,
        smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hterm]
    simp [B6, B9]
  have hdouble2 : ∑ y ∈ F₀, hammingNorm y = 540 := by
    rw [sum_hammingNorm_eq_sum_card_filter_ne_zero]
    have hsum_erase := Finset.add_sum_erase (s := (Finset.univ : Finset ({i}ᶜ : Set (Fin 12))))
      (f := fun k ↦ (F₀.filter fun y ↦ y k ≠ 0).card) (Finset.mem_univ j)
    have hj0 : (F₀.filter fun y ↦ y j ≠ 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy
      exact not_not.mpr (Finset.mem_filter.mp hy).2
    have hother : ∀ k ∈ Finset.univ.erase j, (F₀.filter fun y ↦ y k ≠ 0).card = 54 := by
      intro k hk
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hpart := Finset.card_filter_add_card_filter_not (s := F₀) (fun y ↦ y k = 0)
      have hpair : (F₀.filter fun y ↦ y k = 0).card = 27 := by
        have heq : (F₀.filter fun y ↦ y k = 0) = F.filter (fun y ↦ y j = 0 ∧ y k = 0) := by
          ext y; simp only [F₀, Finset.mem_filter]; tauto
        rw [heq, ← natCard_submodule_subtype_eq (shortenAt code i)
          (fun y ↦ y j = 0 ∧ y k = 0) F hF]
        exact natCard_shortenAt_code_apply_pair_eq i hkj.symm 0 0
      have hne_eq : (F₀.filter fun y ↦ ¬ y k = 0) = F₀.filter (fun y ↦ y k ≠ 0) := rfl
      rw [hpair, hne_eq, hF₀_card] at hpart
      omega
    rw [← hsum_erase, hj0, zero_add, Finset.sum_congr rfl hother, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, card_compl_singleton_fin12]
    norm_num
  have hB6_card : (F.filter fun y ↦ y j = 0 ∧ hammingNorm y = 6).card = B6 := by
    dsimp only [B6, F₀]
    rw [Finset.filter_filter]
  have hB9_card : (F.filter fun y ↦ y j = 0 ∧ hammingNorm y = 9).card = B9 := by
    dsimp only [B9, F₀]
    rw [Finset.filter_filter]
  refine ⟨?_, ?_⟩
  · rw [natCard_submodule_subtype_eq (shortenAt code i) (fun y ↦ y j = 0 ∧ hammingNorm y = 6)
      F hF, hB6_card]
    omega
  · rw [natCard_submodule_subtype_eq (shortenAt code i) (fun y ↦ y j = 0 ∧ hammingNorm y = 9)
      F hF, hB9_card]
    omega

/-- For every coordinate `j ≠ i`, exactly `60` hexads of `shortenAt code i` vanish at `j`. -/
theorem natCard_shortenAt_code_apply_zero_hammingNorm_six (i : Fin 12)
    (j : ({i}ᶜ : Set (Fin 12))) :
    Nat.card {y : shortenAt code i // y.val j = 0 ∧ hammingNorm y.val = 6} = 60 :=
  (natCard_shortenAt_code_apply_zero_counts i j).1

/-- For every coordinate `j ≠ i`, exactly `20` weight-`9` words of `shortenAt code i` vanish at
`j`. -/
theorem natCard_shortenAt_code_apply_zero_hammingNorm_nine (i : Fin 12)
    (j : ({i}ᶜ : Set (Fin 12))) :
    Nat.card {y : shortenAt code i // y.val j = 0 ∧ hammingNorm y.val = 9} = 20 :=
  (natCard_shortenAt_code_apply_zero_counts i j).2

private lemma natCard_shortenAt_code_apply_ne_zero_counts (i : Fin 12)
    (j : ({i}ᶜ : Set (Fin 12))) {a : ZMod 3} (ha : a ≠ 0) (w : ℕ) :
    Nat.card {y : shortenAt code i // y.val j = 0 ∧ hammingNorm y.val = w} +
        2 * Nat.card {y : shortenAt code i // y.val j = a ∧ hammingNorm y.val = w} =
      (shortenAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3)).weightDistribution w := by
  classical
  set C := (shortenAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3))
  set F := (Set.toFinite C).toFinset
  have hF : ∀ x, x ∈ F ↔ x ∈ shortenAt code i := fun x ↦ by simp [F, C]
  have hneg : Nat.card {y : shortenAt code i // y.val j = -a ∧ hammingNorm y.val = w} =
      Nat.card {y : shortenAt code i // y.val j = a ∧ hammingNorm y.val = w} := by
    refine Nat.card_congr ⟨fun y ↦ ⟨-y.val, ?_⟩, fun y ↦ ⟨-y.val, ?_⟩,
      fun _ ↦ Subtype.ext (neg_neg _), fun _ ↦ Subtype.ext (neg_neg _)⟩
    · exact ⟨by simp [y.property.1], by simpa only [Submodule.coe_neg, hammingNorm_neg] using
        y.property.2⟩
    · exact ⟨by simp [y.property.1], by simpa only [Submodule.coe_neg, hammingNorm_neg] using
        y.property.2⟩
  have hpart : (F.filter fun y ↦ hammingNorm y = w).card =
      (F.filter fun y ↦ y j = 0 ∧ hammingNorm y = w).card +
        ((F.filter fun y ↦ y j = a ∧ hammingNorm y = w).card +
          (F.filter fun y ↦ y j = -a ∧ hammingNorm y = w).card) := by
    have hsplit1 := Finset.card_filter_add_card_filter_not
      (s := F.filter fun y ↦ hammingNorm y = w) (fun y ↦ y j = 0)
    have hsplit2 := Finset.card_filter_add_card_filter_not
      (s := (F.filter fun y ↦ hammingNorm y = w).filter fun y ↦ ¬ y j = 0) (fun y ↦ y j = a)
    have heq0 : ((F.filter fun y ↦ hammingNorm y = w).filter fun y ↦ y j = 0) =
        F.filter fun y ↦ y j = 0 ∧ hammingNorm y = w := by
      ext y; simp only [Finset.mem_filter]; tauto
    have heqa : (((F.filter fun y ↦ hammingNorm y = w).filter fun y ↦ ¬ y j = 0).filter
        fun y ↦ y j = a) = F.filter fun y ↦ y j = a ∧ hammingNorm y = w := by
      ext y; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1.1, h3, h1.2⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨⟨⟨h1, h3⟩, by simpa [h2] using ha⟩, h2⟩⟩
    have heqna : (((F.filter fun y ↦ hammingNorm y = w).filter fun y ↦ ¬ y j = 0).filter
        fun y ↦ ¬ y j = a) = F.filter fun y ↦ y j = -a ∧ hammingNorm y = w := by
      ext y; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        rcases zmod3_trichotomy (y j) a ha with h | h | h
        · exact absurd h h3
        · exact absurd h h4
        · exact ⟨h1, h, h2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨⟨h1, h3⟩, by simpa [h2] using ha⟩,
          by rw [h2]; exact (zmod3_ne_neg_self a ha).symm⟩
    rw [heq0] at hsplit1
    rw [heqa, heqna] at hsplit2
    omega
  have hwd : C.weightDistribution w = (F.filter fun y ↦ hammingNorm y = w).card := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite C) w]
  rw [hwd,
    natCard_submodule_subtype_eq (shortenAt code i) (fun y ↦ y j = 0 ∧ hammingNorm y = w) F hF,
    natCard_submodule_subtype_eq (shortenAt code i) (fun y ↦ y j = a ∧ hammingNorm y = w) F hF]
  rw [natCard_submodule_subtype_eq (shortenAt code i) (fun y ↦ y j = -a ∧ hammingNorm y = w) F hF,
    natCard_submodule_subtype_eq (shortenAt code i) (fun y ↦ y j = a ∧ hammingNorm y = w) F hF]
    at hneg
  omega

/-- For every coordinate `j ≠ i` and nonzero scalar `a : ZMod 3`, exactly `36` hexads of
`shortenAt code i` take the value `a` at `j`. -/
theorem natCard_shortenAt_code_apply_eq_hammingNorm_six (i : Fin 12)
    (j : ({i}ᶜ : Set (Fin 12))) {a : ZMod 3} (ha : a ≠ 0) :
    Nat.card {y : shortenAt code i // y.val j = a ∧ hammingNorm y.val = 6} = 36 := by
  have h := natCard_shortenAt_code_apply_ne_zero_counts i j ha 6
  rw [natCard_shortenAt_code_apply_zero_hammingNorm_six, weightDistribution_shortenAt_code] at h
  norm_num at h
  omega

/-- For every coordinate `j ≠ i` and nonzero scalar `a : ZMod 3`, exactly `45` weight-`9` words
of `shortenAt code i` take the value `a` at `j`. -/
theorem natCard_shortenAt_code_apply_eq_hammingNorm_nine (i : Fin 12)
    (j : ({i}ᶜ : Set (Fin 12))) {a : ZMod 3} (ha : a ≠ 0) :
    Nat.card {y : shortenAt code i // y.val j = a ∧ hammingNorm y.val = 9} = 45 := by
  have h := natCard_shortenAt_code_apply_ne_zero_counts i j ha 9
  rw [natCard_shortenAt_code_apply_zero_hammingNorm_nine, weightDistribution_shortenAt_code] at h
  norm_num at h
  omega

/-! ### Ternary weight-coset identity, intersection counts, and Seidel sums -/

/-- **Ternary weight-coset identity**: for any words `y, z : ι → ZMod 3`,
`wt y + wt (y - z) + wt (y + z) = 2 * wt z + 3 * #{k | z k = 0 ∧ y k ≠ 0}`. -/
theorem hammingNorm_add_hammingNorm_sub_add_hammingNorm_add_zmod_three {ι : Type*} [Fintype ι]
    (y z : ι → ZMod 3) :
    hammingNorm y + hammingNorm (y - z) + hammingNorm (y + z) =
      2 * hammingNorm z + 3 * (Finset.univ.filter fun k ↦ z k = 0 ∧ y k ≠ 0).card := by
  classical
  simp only [hammingNorm, Finset.card_filter, Pi.sub_apply, Pi.add_apply]
  calc
    (∑ k : ι, if y k ≠ 0 then 1 else 0) + (∑ k : ι, if y k - z k ≠ 0 then 1 else 0) +
        (∑ k : ι, if y k + z k ≠ 0 then 1 else 0)
        = ∑ k : ι, ((if y k ≠ 0 then 1 else 0) + (if y k - z k ≠ 0 then 1 else 0) +
            (if y k + z k ≠ 0 then 1 else 0)) := by
          simp only [Finset.sum_add_distrib]
    _ = ∑ k : ι, (2 * (if z k ≠ 0 then 1 else 0) +
          3 * (if z k = 0 ∧ y k ≠ 0 then 1 else 0)) :=
          Finset.sum_congr rfl fun k _ ↦ zmod3_coord_coset_id (y k) (z k)
    _ = 2 * (∑ k : ι, if z k ≠ 0 then 1 else 0) +
          3 * (∑ k : ι, if z k = 0 ∧ y k ≠ 0 then 1 else 0) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

private noncomputable def fCount {i : Fin 12} (z y : shortenAt code i) : ℕ :=
  if hammingNorm y.val = 6 ∧ hammingNorm (y.val - z.val) = 6 then 1 else 0

private noncomputable def fSeidel {i : Fin 12} (z y : shortenAt code i) : ℤ :=
  if y ≠ 0 ∧ y ≠ z then
    (if hammingNorm y.val = 6 then (1 : ℤ) else -1) *
      (if hammingNorm (y.val - z.val) = 6 then 1 else -1)
  else 0

private lemma card_filter_eq_zero_of_hammingNorm {i : Fin 12}
    {z : ({i}ᶜ : Set (Fin 12)) → ZMod 3} {w : ℕ} (hz : hammingNorm z = w) :
    (Finset.univ.filter fun k ↦ z k = 0).card = 11 - w := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ({i}ᶜ : Set (Fin 12)))) (fun k ↦ z k = 0)
  rw [Finset.card_univ, card_compl_singleton_fin12] at hpart
  have hne : (Finset.univ.filter fun k ↦ ¬ z k = 0).card = w := by
    simpa only [hammingNorm] using hz
  omega

private lemma hammingNorm_restrictShorten {i : Fin 12} (z y : shortenAt code i) :
    hammingNorm (restrictShorten i (Finset.univ.filter fun k ↦ z.val k = 0) y) =
      (Finset.univ.filter fun k ↦ z.val k = 0 ∧ y.val k ≠ 0).card := by
  classical
  let S₀ : Finset ({i}ᶜ : Set (Fin 12)) := Finset.univ.filter fun k ↦ z.val k = 0
  change (Finset.univ.filter fun k : S₀ ↦ y.val k.val ≠ 0).card =
    (Finset.univ.filter fun k ↦ z.val k = 0 ∧ y.val k ≠ 0).card
  refine Finset.card_bij (fun k _ ↦ k.val)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp k.property).2, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.2⟩, rfl⟩)

private abbrev cosetQuot {i : Fin 12} (z : shortenAt code i) :=
  shortenAt code i ⧸ Submodule.span (ZMod 3) ({z} : Set (shortenAt code i))

private lemma sum_cosets_shortenAt {i : Fin 12} {z : shortenAt code i} (hz : z ≠ 0)
    [Fintype (shortenAt code i)] [Fintype (cosetQuot z)] [DecidableEq (cosetQuot z)]
    {M : Type*} [AddCommMonoid M] (g : shortenAt code i → M) :
    (∑ y : shortenAt code i, g y) =
      (∑ a : ZMod 3, g (a • z)) +
        ∑ c ∈ Finset.univ.erase (0 : cosetQuot z), ∑ a : ZMod 3, g (c.out + a • z) := by
  classical
  let L := Submodule.span (ZMod 3) ({z} : Set (shortenAt code i))
  let q := L.mkQ
  have hfib : (∑ y : shortenAt code i, g y) =
      ∑ c : shortenAt code i ⧸ L, ∑ y ∈ Finset.univ.filter (fun y ↦ q y = c), g y := by
    rw [← Finset.sum_fiberwise Finset.univ q g]
  rw [hfib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : shortenAt code i ⧸ L))]
  have hcoset : ∀ y₀ : shortenAt code i,
      Finset.univ.filter (fun y ↦ q y = q y₀) =
        Finset.univ.image (fun a : ZMod 3 ↦ y₀ + a • z) := by
    intro y₀
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, q]
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ,
      Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by rw [ha, add_sub_cancel]⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha, add_sub_cancel_left]⟩⟩
  have hinj : ∀ y₀ : shortenAt code i, Function.Injective (fun a : ZMod 3 ↦ y₀ + a • z) := by
    intro y₀ a b hab
    have hsub : (a - b) • z = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel hab
    rcases smul_eq_zero.mp hsub with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hz
  congr 1
  · have hq0 : (0 : shortenAt code i ⧸ L) = q 0 := rfl
    rw [hq0, hcoset 0, Finset.sum_image (fun a _ b _ hab ↦ hinj 0 hab)]
    simp
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hqc : q c.out = c := Quotient.out_eq c
    have hfilt : Finset.univ.filter (fun y ↦ q y = c) =
        Finset.univ.filter (fun y ↦ q y = q c.out) := by
      congr 1
      ext y
      simp [hqc]
    rw [hfilt, hcoset c.out, Finset.sum_image (fun a _ b _ hab ↦ hinj c.out hab)]

private lemma sum_zmod3_smul_zero_coset {i : Fin 12} {z : shortenAt code i} (hz : z ≠ 0) :
    (∑ a : ZMod 3, fCount z (a • z)) = (if hammingNorm z.val = 6 then 1 else 0) ∧
      (∑ a : ZMod 3, fSeidel z (a • z)) = 1 := by
  classical
  have h2z_ne0 : (2 : ZMod 3) • z ≠ 0 := fun h ↦
    (smul_eq_zero.mp h).elim (fun h2 ↦ absurd h2 (by decide)) hz
  have h2z_nez : (2 : ZMod 3) • z ≠ z := fun h ↦
    (smul_eq_zero.mp (by rw [sub_smul, one_smul, sub_eq_zero]; exact h :
      ((2 : ZMod 3) - 1) • z = 0)).elim (fun h2 ↦ absurd h2 (by decide)) hz
  have h2 : (2 : ZMod 3) • z.val = -z.val := by
    have h21 : (2 : ZMod 3) = -1 := by decide
    rw [h21, neg_one_smul]
  have h2sub : -z.val - z.val = z.val := by
    have h1 : (-1 : ZMod 3) - 1 = 1 := by decide
    calc -z.val - z.val = (-1 : ZMod 3) • z.val - (1 : ZMod 3) • z.val := by simp
      _ = ((-1 : ZMod 3) - 1) • z.val := by rw [← sub_smul]
      _ = z.val := by rw [h1, one_smul]
  rw [zmod3_finset_sum_eq, zmod3_finset_sum_eq]
  simp only [fCount, fSeidel, zero_smul, one_smul, Submodule.coe_zero, hammingNorm_zero,
    sub_self, Submodule.coe_smul, h2, hammingNorm_neg, h2sub]
  refine ⟨?_, ?_⟩
  · by_cases h6 : hammingNorm z.val = 6 <;> simp [h6]
  · by_cases h6 : hammingNorm z.val = 6 <;> simp [h2z_ne0, h2z_nez, h6]

private lemma nonzero_coset_weights_eval {i : Fin 12} {z : shortenAt code i}
    (c : shortenAt code i ⧸ Submodule.span (ZMod 3) ({z} : Set (shortenAt code i)))
    (hc : c ≠ 0) :
    (∑ a : ZMod 3, fCount z (c.out + a • z)) =
        (if 2 * hammingNorm z.val + 3 * (Finset.univ.filter fun k ↦
              z.val k = 0 ∧ c.out.val k ≠ 0).card = 18 then 3
          else if 2 * hammingNorm z.val + 3 * (Finset.univ.filter fun k ↦
              z.val k = 0 ∧ c.out.val k ≠ 0).card = 21 then 1 else 0) ∧
      (∑ a : ZMod 3, fSeidel z (c.out + a • z)) =
        (if 2 * hammingNorm z.val + 3 * (Finset.univ.filter fun k ↦
              z.val k = 0 ∧ c.out.val k ≠ 0).card = 18 then 3
          else if 2 * hammingNorm z.val + 3 * (Finset.univ.filter fun k ↦
              z.val k = 0 ∧ c.out.val k ≠ 0).card = 21 then -1
          else if 2 * hammingNorm z.val + 3 * (Finset.univ.filter fun k ↦
              z.val k = 0 ∧ c.out.val k ≠ 0).card = 24 then -1 else 3) := by
  let L := Submodule.span (ZMod 3) ({z} : Set (shortenAt code i))
  let q := L.mkQ
  have hz_ker : z ∈ LinearMap.ker q := by rw [Submodule.ker_mkQ]; exact Submodule.subset_span rfl
  have hmem : ∀ a : ZMod 3, c.out + a • z ≠ 0 ∧ c.out + a • z ≠ z := fun a ↦ by
    have hq : q (c.out + a • z) = c := by
      rw [map_add, map_smul, LinearMap.mem_ker.mp hz_ker, smul_zero, add_zero]
      exact Quotient.out_eq c
    exact ⟨fun h0 ↦ hc (by rw [← hq, h0, map_zero]),
      fun h1 ↦ hc (by rw [← hq, h1, LinearMap.mem_ker.mp hz_ker])⟩
  let w : ZMod 3 → ℕ := fun a ↦ hammingNorm (c.out.val + a • z.val)
  have hw : ∀ a, w a = 6 ∨ w a = 9 := fun a ↦ by
    have hmem_wt := hammingNorm_mem_shortenAt_code (c.out + a • z).property
    have hwt_pos : hammingNorm ((c.out + a • z).val) ≠ 0 :=
      fun h0 ↦ (hmem a).1 (Subtype.ext (hammingNorm_eq_zero.mp h0))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_wt
    rcases hmem_wt with h | h | h
    · exact absurd h hwt_pos
    · exact Or.inl h
    · exact Or.inr h
  have hsum_w : w 0 + w 1 + w 2 =
      2 * hammingNorm z.val + 3 * (Finset.univ.filter fun k ↦ z.val k = 0 ∧
          c.out.val k ≠ 0).card := by
    have hid := hammingNorm_add_hammingNorm_sub_add_hammingNorm_add_zmod_three c.out.val z.val
    have h2 : (2 : ZMod 3) • z.val = -z.val := by
      have h21 : (2 : ZMod 3) = -1 := by decide
      rw [h21, neg_one_smul]
    simp only [w, zero_smul, add_zero, one_smul, h2, ← sub_eq_add_neg]
    omega
  have hsub : ∀ a : ZMod 3, (c.out + a • z).val - z.val = c.out.val + (a - 1) • z.val := by
    intro a; simp only [Submodule.coe_add, Submodule.coe_smul, sub_smul, one_smul]; abel
  have hseidel_eq : (∑ a : ZMod 3, fSeidel z (c.out + a • z)) =
      ∑ a : ZMod 3, (if w a = 6 then (1 : ℤ) else -1) *
        (if w (a - 1) = 6 then 1 else -1) := Finset.sum_congr rfl fun a _ ↦ by
    dsimp only [fSeidel]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hmem a) h), hsub a]
    rfl
  have hcnt_eq : (∑ a : ZMod 3, fCount z (c.out + a • z)) =
      ∑ a : ZMod 3, if w a = 6 ∧ w (a - 1) = 6 then 1 else 0 := Finset.sum_congr rfl fun a _ ↦ by
    simp only [fCount, hsub a]; rfl
  obtain ⟨hc1, hc2⟩ := zmod3_coset_weights_summary w hw
  rw [hcnt_eq, hseidel_eq, hc1, hc2, hsum_w]
  exact ⟨rfl, rfl⟩

private lemma natCard_inter_eq_sum_fCount {i : Fin 12} (z : shortenAt code i)
    [Fintype (shortenAt code i)] :
    Nat.card {y : shortenAt code i // hammingNorm y.val = 6 ∧ hammingNorm (y.val - z.val) = 6} =
      ∑ y : shortenAt code i, fCount z y := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_congr rfl fun y _ ↦ rfl

private lemma seidelSum_eq_sum_fSeidel {i : Fin 12} (z : shortenAt code i)
    [Fintype (shortenAt code i)] :
    (∑ y ∈ (Set.toFinite (shortenAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3))).toFinset
        with y ≠ 0 ∧ y ≠ z.val,
      (if hammingNorm y = 6 then (1 : ℤ) else -1) *
        (if hammingNorm (y - z.val) = 6 then 1 else -1)) =
      ∑ y : shortenAt code i, fSeidel z y := by
  classical
  symm
  rw [← Finset.sum_filter_of_ne (p := fun y : shortenAt code i ↦ y ≠ 0 ∧ y ≠ z)
    (fun y _ hy ↦ by_contra fun h ↦ hy (by simp [fSeidel, h]))]
  refine Finset.sum_bij (fun y _ ↦ y.val)
    (fun y hy ↦ Finset.mem_filter.mpr ⟨(Set.toFinite _).mem_toFinset.mpr y.property,
      fun h ↦ (Finset.mem_filter.mp hy).2.1 (Subtype.ext h),
      fun h ↦ (Finset.mem_filter.mp hy).2.2 (Subtype.ext h)⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (Set.toFinite _).mem_toFinset.mp (Finset.mem_filter.mp hy).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h ↦ (Finset.mem_filter.mp hy).2.1 (congrArg Subtype.val h),
        fun h ↦ (Finset.mem_filter.mp hy).2.2 (congrArg Subtype.val h)⟩, rfl⟩)
    (fun y hy ↦ by simp [fSeidel, (Finset.mem_filter.mp hy).2])

private noncomputable def spcFin5Equiv :
    (Fin 4 → ZMod 3) ≃ₗ[ZMod 3] singleParityCheckCode (ZMod 3) (Fin 5) where
  toFun w := ⟨Fin.cons (-∑ k, w k) w, by rw [mem_singleParityCheckCode, Fin.sum_univ_succ]; simp⟩
  invFun u k := u.val k.succ
  map_add' _ _ := Subtype.ext <| by
    ext j
    refine Fin.cases ?_ (fun _ ↦ rfl) j
    simp only [Fin.cons_zero, Pi.add_apply, Finset.sum_add_distrib, Submodule.coe_add]
    ring
  map_smul' _ _ := Subtype.ext <| by
    ext j
    refine Fin.cases ?_ (fun _ ↦ rfl) j
    simp [Finset.mul_sum]
  left_inv _ := by ext k; simp
  right_inv u := Subtype.ext <| by
    ext j
    refine Fin.cases ?_ (fun _ ↦ rfl) j
    have hu := (mem_singleParityCheckCode (ZMod 3) (Fin 5)).mp u.property
    rw [Fin.sum_univ_succ] at hu
    simpa using (eq_neg_of_add_eq_zero_left hu).symm

private noncomputable def rescaleSpcEquiv {S₀ : Type*} [Fintype S₀]
    (e : Fin 5 ≃ S₀) (v : S₀ → ZMod 3) (hv : ∀ k, v k ≠ 0) :
    singleParityCheckCode (ZMod 3) (Fin 5) ≃ₗ[ZMod 3]
      (Submodule.span (ZMod 3) ({v} : Set (S₀ → ZMod 3))).euclideanDual where
  toFun u := ⟨fun k ↦ (v k)⁻¹ * u.val (e.symm k), by
    rw [Submodule.mem_euclideanDual_span]
    rintro w hw
    rw [Set.mem_singleton_iff.mp hw, dotProduct_comm]
    have hdot : (fun k : S₀ ↦ (v k)⁻¹ * u.val (e.symm k)) ⬝ᵥ v = ∑ k : S₀, u.val (e.symm k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, mul_comm (u.val _), ← mul_assoc, inv_mul_cancel₀ (hv k), one_mul]
    rw [hdot, Equiv.sum_comp e.symm (fun j : Fin 5 ↦ u.val j)]
    exact (mem_singleParityCheckCode (ZMod 3) (Fin 5)).mp u.property⟩
  invFun y := ⟨fun j ↦ v (e j) * y.val (e j), by
    rw [mem_singleParityCheckCode, Equiv.sum_comp e (fun k ↦ v k * y.val k)]
    have hy := Submodule.mem_euclideanDual_span.mp y.property (Set.mem_singleton v)
    simpa only [dotProduct] using hy⟩
  map_add' _ _ := Subtype.ext <| by ext _; simp [mul_add]
  map_smul' _ _ := Subtype.ext <| by ext _; simp [smul_eq_mul]; ring
  left_inv _ := Subtype.ext <| by ext j; simp [mul_inv_cancel_left₀ (hv (e j))]
  right_inv _ := Subtype.ext <| by ext k; simp [← mul_assoc, inv_mul_cancel₀ (hv k)]

private lemma sum_erase_zero_eq_of_equiv {Q α : Type*} [Fintype Q] [Fintype α]
    [DecidableEq Q] [DecidableEq α] [Zero Q] [Zero α] (τ : α ≃ Q) (hτ0 : τ 0 = 0)
    {M : Type*} [AddCommMonoid M] (f : Q → M) (g : α → M) (hfg : ∀ w ≠ 0, f (τ w) = g w) :
    ∑ c ∈ Finset.univ.erase 0, f c = ∑ w ∈ Finset.univ.erase 0, g w := by
  refine (Finset.sum_bij (fun w _ ↦ τ w)
    (fun w hw ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hw).1
      (τ.injective (h.trans hτ0.symm)), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ τ.injective h)
    (fun c hc ↦ ⟨τ.symm c, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hc).1
      (by rw [← τ.apply_symm_apply c, h, hτ0]), Finset.mem_univ _⟩, τ.apply_symm_apply c⟩)
    (fun w hw ↦ (hfg w (Finset.mem_erase.mp hw).1).symm)).symm

private lemma sum_fiberwise_range {α M : Type*} [Fintype α] [AddCommMonoid M]
    (g : α → ℕ) (n : ℕ) (hg : ∀ a, g a < n) (f : ℕ → M) :
    ∑ a : α, f (g a) = ∑ k ∈ Finset.range n, (Finset.univ.filter fun a ↦ g a = k).card • f k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := g) (t := Finset.range n)
    (fun a _ ↦ Finset.mem_range.mpr (hg a)) (fun a ↦ f (g a))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2], Finset.sum_const]

private lemma shortenAt_code_inter_seidel_six {i : Fin 12} {z : shortenAt code i}
    (hz : hammingNorm z.val = 6) :
    Nat.card {y : shortenAt code i // hammingNorm y.val = 6 ∧
        hammingNorm (y.val - z.val) = 6} = 81 ∧
      (∑ y ∈ (Set.toFinite (shortenAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3))).toFinset
          with y ≠ 0 ∧ y ≠ z.val,
        (if hammingNorm y = 6 then (1 : ℤ) else -1) *
          (if hammingNorm (y - z.val) = 6 then 1 else -1)) = 41 := by
  classical
  let _ := Fintype.ofFinite (shortenAt code i)
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Submodule.coe_zero, hammingNorm_zero] at hz; omega
  let L := Submodule.span (ZMod 3) ({z} : Set (shortenAt code i))
  let Q := shortenAt code i ⧸ L
  let _ := Fintype.ofFinite Q
  let S₀ : Finset ({i}ᶜ : Set (Fin 12)) := Finset.univ.filter fun k ↦ z.val k = 0
  have hS₀_card : S₀.card = 5 := by
    simpa only [show 11 - 6 = 5 by norm_num] using card_filter_eq_zero_of_hammingNorm hz
  let π := restrictShorten i S₀
  have hker_le : L ≤ LinearMap.ker π := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext k; exact (Finset.mem_filter.mp k.property).2
  let πbar : Q →ₗ[ZMod 3] (S₀ → ZMod 3) := L.liftQ π hker_le
  have hker_eq : LinearMap.ker π = L := by
    refine le_antisymm ?_ hker_le
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have hn0 : (Finset.univ.filter fun k ↦ z.val k = 0 ∧ y.val k ≠ 0).card = 0 := by
      rw [← hammingNorm_restrictShorten z y, hy, hammingNorm_zero]
    have hsum := hammingNorm_add_hammingNorm_sub_add_hammingNorm_add_zmod_three y.val z.val
    rw [hz, hn0, mul_zero, add_zero, ← Submodule.coe_sub, ← Submodule.coe_add] at hsum
    have hy_wt := hammingNorm_mem_shortenAt_code y.property
    have hsub_wt := hammingNorm_mem_shortenAt_code (y - z).property
    have hadd_wt := hammingNorm_mem_shortenAt_code (y + z).property
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_wt hsub_wt hadd_wt
    have hor : hammingNorm y.val = 0 ∨ hammingNorm (y - z).val = 0 ∨
        hammingNorm (y + z).val = 0 := by
      rcases hy_wt with h1 | h1 | h1 <;> rcases hsub_wt with h2 | h2 | h2 <;>
        rcases hadd_wt with h3 | h3 | h3 <;> omega
    rcases hor with h | h | h
    · have hy0 : y = 0 := Subtype.ext (hammingNorm_eq_zero.mp h)
      rw [hy0]; exact L.zero_mem
    · have hyz : y - z = 0 := Subtype.ext (hammingNorm_eq_zero.mp h)
      rw [sub_eq_zero.mp hyz]; exact Submodule.subset_span rfl
    · have hyz : y + z = 0 := Subtype.ext (hammingNorm_eq_zero.mp h)
      rw [eq_neg_of_add_eq_zero_left hyz]; exact L.neg_mem (Submodule.subset_span rfl)
  have hpibar_inj : Function.Injective πbar := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker_eq, Submodule.mkQ_map_self]
  have hfin_Q : Module.finrank (ZMod 3) Q = 4 := by
    have hq := L.finrank_quotient_add_finrank
    change Module.finrank (ZMod 3) Q + Module.finrank (ZMod 3) L =
      Module.finrank (ZMod 3) (shortenAt code i) at hq
    rw [finrank_span_singleton hz0, finrank_shortenAt_code] at hq
    omega
  set R := LinearMap.range πbar
  have hfin_Rdual : Module.finrank (ZMod 3) R.euclideanDual = 1 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual R
    rw [Fintype.card_coe, hS₀_card, LinearMap.finrank_range_of_inj hpibar_inj, hfin_Q] at hsum
    omega
  have hRdual_ne : R.euclideanDual ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hfin_Rdual; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hRdual_ne
  have hR_eq : R = (Submodule.span (ZMod 3) ({v} : Set (S₀ → ZMod 3))).euclideanDual := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · intro u hu
      rw [Submodule.mem_euclideanDual_span]
      rintro w hw
      rw [Set.mem_singleton_iff.mp hw, dotProduct_comm]
      exact Submodule.mem_euclideanDual.mp hv u hu
    · have hR : Module.finrank (ZMod 3) R = 4 := by
        rw [LinearMap.finrank_range_of_inj hpibar_inj, hfin_Q]
      have hdual := Submodule.finrank_add_finrank_euclideanDual
        (Submodule.span (ZMod 3) ({v} : Set (S₀ → ZMod 3)))
      rw [Fintype.card_coe, hS₀_card, finrank_span_singleton hv0] at hdual
      omega
  have hv_nz : ∀ k : S₀, v k ≠ 0 := by
    intro k hvk
    have hsingle_mem : Pi.single k (1 : ZMod 3) ∈ R := by
      rw [hR_eq, Submodule.mem_euclideanDual_span]
      rintro w hw
      rw [Set.mem_singleton_iff.mp hw, dotProduct]
      simp [Pi.single_apply, hvk]
    obtain ⟨c, hc⟩ := hsingle_mem
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      rw [hc0, map_zero] at hc
      have hk1 := congrFun hc.symm k
      simp at hk1
    have hn0_c : (Finset.univ.filter fun j ↦ z.val j = 0 ∧ c.out.val j ≠ 0).card = 1 := by
      have hπ : π c.out = πbar c :=
        (Submodule.liftQ_apply (h := hker_le) L π c.out).trans (congrArg πbar (Quotient.out_eq c))
      rw [← hammingNorm_restrictShorten z c.out, hπ, hc, hammingNorm, Finset.card_eq_one]
      exact ⟨k, by ext j; simp [Pi.single_apply, eq_comm]⟩
    have hsum := hammingNorm_add_hammingNorm_sub_add_hammingNorm_add_zmod_three c.out.val z.val
    rw [hz, hn0_c, ← Submodule.coe_sub, ← Submodule.coe_add] at hsum
    have hmk : L.mkQ c.out = c := Quotient.out_eq c
    have hz_ker : L.mkQ z = 0 := LinearMap.mem_ker.mp ((Submodule.ker_mkQ L).symm ▸
      Submodule.subset_span rfl)
    have h6_of_ne : ∀ y : shortenAt code i, y ≠ 0 → 6 ≤ hammingNorm y.val := fun y hy ↦ by
      have hm := hammingNorm_mem_shortenAt_code y.property
      have h0 : hammingNorm y.val ≠ 0 := fun h ↦ hy (Subtype.ext (hammingNorm_eq_zero.mp h))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    have hw1 := h6_of_ne c.out fun h ↦ hc_ne (by rw [← hmk, h, map_zero])
    have hw2 := h6_of_ne (c.out - z) fun h ↦ hc_ne (by
      have h1 := congrArg L.mkQ h; rwa [map_sub, hmk, hz_ker, sub_zero, map_zero] at h1)
    have hw3 := h6_of_ne (c.out + z) fun h ↦ hc_ne (by
      have h1 := congrArg L.mkQ h; rwa [map_add, hmk, hz_ker, add_zero, map_zero] at h1)
    omega
  have hS₀_ft : Fintype.card S₀ = 5 := (Fintype.card_coe S₀).trans hS₀_card
  let e : Fin 5 ≃ S₀ := ((Fintype.equivFin S₀).trans (Fin.castOrderIso hS₀_ft).toEquiv).symm
  let E₂ := rescaleSpcEquiv e v hv_nz
  let E_R : R ≃ₗ[ZMod 3] (Submodule.span (ZMod 3) ({v} : Set (S₀ → ZMod 3))).euclideanDual :=
    LinearEquiv.ofEq R _ hR_eq
  let τ : (Fin 4 → ZMod 3) ≃ₗ[ZMod 3] Q :=
    spcFin5Equiv.trans ((E₂.trans E_R.symm).trans (LinearEquiv.ofInjective πbar hpibar_inj).symm)
  let g4 : (Fin 4 → ZMod 3) → ℕ :=
    fun w ↦ hammingNorm (Fin.cons (-∑ k, w k) w : Fin 5 → ZMod 3)
  have hnorm_τ : ∀ w : Fin 4 → ZMod 3,
      (Finset.univ.filter fun k ↦ z.val k = 0 ∧ (τ w).out.val k ≠ 0).card = g4 w := fun w ↦ by
    have hπ : π (τ w).out = πbar (τ w) :=
      (Submodule.liftQ_apply (h := hker_le) L π (τ w).out).trans
        (congrArg πbar (Quotient.out_eq (τ w)))
    have hpibar_τ : πbar (τ w) = (E₂ (spcFin5Equiv w)).val := by
      let E₃ := LinearEquiv.ofInjective πbar hpibar_inj
      change (E₃ (E₃.symm (E_R.symm (E₂ (spcFin5Equiv w))))).val = (E₂ (spcFin5Equiv w)).val
      rw [E₃.apply_symm_apply]
      rfl
    rw [← hammingNorm_restrictShorten z (τ w).out, hπ, hpibar_τ]
    have hsub : ∀ k : S₀, ((E₂ (spcFin5Equiv w)).val k ≠ 0) ↔
        ((spcFin5Equiv w).val (e.symm k) ≠ 0) := fun k ↦ by
      change (v k)⁻¹ * (spcFin5Equiv w).val (e.symm k) ≠ 0 ↔ (spcFin5Equiv w).val (e.symm k) ≠ 0
      rw [mul_ne_zero_iff]
      exact and_iff_right (inv_ne_zero (hv_nz k))
    simp only [hammingNorm, Finset.card_filter]
    simp_rw [hsub]
    rw [Equiv.sum_comp e.symm (fun j : Fin 5 ↦ if (spcFin5Equiv w).val j ≠ 0 then 1 else 0)]
    have hspc : (spcFin5Equiv w).val = Fin.cons (-∑ k, w k) w := rfl
    rw [hspc]
    dsimp only [g4]
    rw [hammingNorm, Finset.card_filter]
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := spc_fin5_shell_counts
  have hg4_lt : ∀ w : Fin 4 → ZMod 3, g4 w < 6 := fun w ↦ by
    simpa using Nat.lt_succ_of_le
      (hammingNorm_le_card_fintype (x := (Fin.cons (-∑ k, w k) w : Fin 5 → ZMod 3)))
  have hw0_zero : g4 0 = 0 := by
    rw [hammingNorm_eq_zero]
    ext j
    refine Fin.cases (by simp) (fun _ ↦ rfl) j
  have hcoset_count : (∑ c ∈ Finset.univ.erase (0 : Q), ∑ a : ZMod 3,
      fCount z (c.out + a • z)) = 80 := by
    rw [sum_erase_zero_eq_of_equiv τ.toEquiv τ.map_zero _ (fun w ↦
      if g4 w = 2 then 3 else if g4 w = 3 then 1 else 0) (fun w hw ↦ by
      have hc0 : τ w ≠ 0 := fun h ↦ hw (τ.injective (h.trans τ.map_zero.symm))
      have hce := (nonzero_coset_weights_eval (τ w) hc0).1
      rw [hz, hnorm_τ w] at hce
      dsimp only [LinearEquiv.coe_toEquiv]
      rw [hce]
      split_ifs <;> omega)]
    have hsplit : (∑ w ∈ Finset.univ.erase (0 : Fin 4 → ZMod 3),
          (if g4 w = 2 then 3 else if g4 w = 3 then 1 else 0)) =
        ∑ w : Fin 4 → ZMod 3, (if g4 w = 2 then 3 else if g4 w = 3 then 1 else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4 → ZMod 3))]
      simp [hw0_zero]
    rw [hsplit, sum_fiberwise_range g4 6 hg4_lt
      (fun k ↦ if k = 2 then 3 else if k = 3 then 1 else 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul]
    rw [hs2, hs3]
    norm_num
  have hcoset_seidel : (∑ c ∈ Finset.univ.erase (0 : Q), ∑ a : ZMod 3,
      fSeidel z (c.out + a • z)) = 40 := by
    rw [sum_erase_zero_eq_of_equiv τ.toEquiv τ.map_zero _ (fun w ↦
      if g4 w = 2 then (3 : ℤ) else if g4 w = 3 then -1 else if g4 w = 4 then -1 else 3)
      (fun w hw ↦ by
        have hc0 : τ w ≠ 0 := fun h ↦ hw (τ.injective (h.trans τ.map_zero.symm))
        have hce := (nonzero_coset_weights_eval (τ w) hc0).2
        rw [hz, hnorm_τ w] at hce
        dsimp only [LinearEquiv.coe_toEquiv]
        rw [hce]
        split_ifs <;> omega)]
    have hsub3 : (∑ w ∈ Finset.univ.erase (0 : Fin 4 → ZMod 3),
          (if g4 w = 2 then (3 : ℤ)
          else if g4 w = 3 then -1 else if g4 w = 4 then -1 else 3)) =
        (∑ w : Fin 4 → ZMod 3, (if g4 w = 2 then (3 : ℤ)
          else if g4 w = 3 then -1 else if g4 w = 4 then -1 else 3)) - 3 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4 → ZMod 3))]
      simp [hw0_zero]
    rw [hsub3, sum_fiberwise_range g4 6 hg4_lt
      (fun k ↦ if k = 2 then (3 : ℤ) else if k = 3 then -1 else if k = 4 then -1 else 3)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, nsmul_eq_mul]
    rw [hs0, hs1, hs2, hs3, hs4, hs5]
    norm_num
  obtain ⟨hzc, hzs⟩ := sum_zmod3_smul_zero_coset hz0
  simp only [hz, ↓reduceIte] at hzc
  refine ⟨?_, ?_⟩
  · rw [natCard_inter_eq_sum_fCount, sum_cosets_shortenAt hz0 (fCount z), hzc, hcoset_count]
  · rw [seidelSum_eq_sum_fSeidel, sum_cosets_shortenAt hz0 (fSeidel z), hzs, hcoset_seidel]
    norm_num

/-- For any hexad `z ∈ shortenAt code i`, exactly `81` hexads `y ∈ shortenAt code i` have
difference `y - z` also of weight `6`. -/
theorem natCard_inter_hammingNorm_six_of_hammingNorm_six {i : Fin 12} {z : shortenAt code i}
    (hz : hammingNorm z.val = 6) :
    Nat.card {y : shortenAt code i // hammingNorm y.val = 6 ∧
        hammingNorm (y.val - z.val) = 6} = 81 :=
  (shortenAt_code_inter_seidel_six hz).1

/-- For any hexad `z ∈ shortenAt code i`, the Seidel inner-product sum over
`shortenAt code i \ {0, z}` equals `41`. -/
theorem seidelSum_shortenAt_code_of_hammingNorm_six {i : Fin 12} {z : shortenAt code i}
    (hz : hammingNorm z.val = 6) :
    (∑ y ∈ (Set.toFinite (shortenAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3))).toFinset
        with y ≠ 0 ∧ y ≠ z.val,
      (if hammingNorm y = 6 then (1 : ℤ) else -1) *
        (if hammingNorm (y - z.val) = 6 then 1 else -1)) = 41 :=
  (shortenAt_code_inter_seidel_six hz).2

private lemma shortenAt_code_inter_seidel_nine {i : Fin 12} {z : shortenAt code i}
    (hz : hammingNorm z.val = 9) :
    Nat.card {y : shortenAt code i // hammingNorm y.val = 6 ∧
        hammingNorm (y.val - z.val) = 6} = 60 ∧
      (∑ y ∈ (Set.toFinite (shortenAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3))).toFinset
          with y ≠ 0 ∧ y ≠ z.val,
        (if hammingNorm y = 6 then (1 : ℤ) else -1) *
          (if hammingNorm (y - z.val) = 6 then 1 else -1)) = -47 := by
  classical
  let _ := Fintype.ofFinite (shortenAt code i)
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Submodule.coe_zero, hammingNorm_zero] at hz; omega
  let L := Submodule.span (ZMod 3) ({z} : Set (shortenAt code i))
  let Q := shortenAt code i ⧸ L
  let _ := Fintype.ofFinite Q
  let S₀ : Finset ({i}ᶜ : Set (Fin 12)) := Finset.univ.filter fun k ↦ z.val k = 0
  have hS₀_card : S₀.card = 2 := by
    simpa only [show 11 - 9 = 2 by norm_num] using card_filter_eq_zero_of_hammingNorm hz
  let π := restrictShorten i S₀
  have hker_le : L ≤ LinearMap.ker π := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext k; exact (Finset.mem_filter.mp k.property).2
  let πbar : Q →ₗ[ZMod 3] (S₀ → ZMod 3) := L.liftQ π hker_le
  have hpibar_surj : Function.Surjective πbar := fun u ↦ by
    obtain ⟨y, hy⟩ := restrictShorten_surjective i S₀ (by omega) u
    exact ⟨L.mkQ y, (Submodule.liftQ_apply (h := hker_le) L π y).trans hy⟩
  have hcard_Q : Nat.card Q = 81 := by
    have hq := L.finrank_quotient_add_finrank
    change Module.finrank (ZMod 3) Q + Module.finrank (ZMod 3) L =
      Module.finrank (ZMod 3) (shortenAt code i) at hq
    rw [finrank_span_singleton hz0, finrank_shortenAt_code] at hq
    have hfin_Q : Module.finrank (ZMod 3) Q = 4 := by omega
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3), hfin_Q, Nat.card_zmod]
    norm_num
  have hcard_S₀ : Nat.card (S₀ → ZMod 3) = 9 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, hS₀_card, ZMod.card]
    norm_num
  have hfiber_Q : ∀ u : S₀ → ZMod 3, (Finset.univ.filter fun c : Q ↦ πbar c = u).card = 9 := by
    intro u
    have hfib := natCard_fiber_eq_of_surjective πbar hpibar_surj u
    rw [hcard_S₀, hcard_Q, Nat.card_eq_fintype_card, Fintype.card_subtype] at hfib
    omega
  have hn0_coset : ∀ c : Q,
      (Finset.univ.filter fun k ↦ z.val k = 0 ∧ c.out.val k ≠ 0).card = hammingNorm (πbar c) := by
    intro c
    have hπ : π c.out = πbar c :=
      (Submodule.liftQ_apply (h := hker_le) L π c.out).trans (congrArg πbar (Quotient.out_eq c))
    rw [← hammingNorm_restrictShorten z c.out, hπ]
  have hS₀_ft : Fintype.card S₀ = 2 := (Fintype.card_coe S₀).trans hS₀_card
  let e : Fin 2 ≃ S₀ := ((Fintype.equivFin S₀).trans (Fin.castOrderIso hS₀_ft).toEquiv).symm
  obtain ⟨hc1, hc2⟩ := fin2_zmod3_shell_counts
  have hshell0 : (Finset.univ.filter fun u : S₀ → ZMod 3 ↦ hammingNorm u = 0).card = 1 := by
    rw [Finset.card_eq_one]; exact ⟨0, by ext u; simp⟩
  have hshell_bij : ∀ m, (Finset.univ.filter fun u : S₀ → ZMod 3 ↦ hammingNorm u = m).card =
      (Finset.univ.filter fun w : Fin 2 → ZMod 3 ↦ hammingNorm w = m).card := fun m ↦
    Finset.card_bij (fun u _ ↦ u ∘ e)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [Equiv.hammingNorm_comp] using (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ funext fun k ↦ by simpa using congrFun h (e.symm k))
      (fun w hw ↦ ⟨w ∘ e.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [Equiv.hammingNorm_comp] using (Finset.mem_filter.mp hw).2⟩, by ext j; simp⟩)
  have hshell1 : (Finset.univ.filter fun u : S₀ → ZMod 3 ↦ hammingNorm u = 1).card = 4 :=
    (hshell_bij 1).trans hc1
  have hshell2 : (Finset.univ.filter fun u : S₀ → ZMod 3 ↦ hammingNorm u = 2).card = 4 :=
    (hshell_bij 2).trans hc2
  have hu_lt : ∀ u : S₀ → ZMod 3, hammingNorm u < 3 := fun u ↦ by
    have hle := hammingNorm_le_card_fintype (x := u)
    rw [Fintype.card_coe, hS₀_card] at hle
    omega
  have hcoset_count : (∑ c ∈ Finset.univ.erase (0 : Q), ∑ a : ZMod 3,
      fCount z (c.out + a • z)) = 60 := by
    have hterm : ∀ c ∈ Finset.univ.erase (0 : Q), (∑ a : ZMod 3, fCount z (c.out + a • z)) =
        if hammingNorm (πbar c) = 0 then 3 else if hammingNorm (πbar c) = 1 then 1 else 0 := by
      intro c hc
      have hce := (nonzero_coset_weights_eval c (Finset.mem_erase.mp hc).1).1
      rw [hz, hn0_coset c] at hce
      rw [hce]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hterm]
    have hsub3 : (∑ c ∈ Finset.univ.erase (0 : Q),
          (if hammingNorm (πbar c) = 0 then 3 else if hammingNorm (πbar c) = 1 then 1 else 0)) =
        (∑ c : Q, (if hammingNorm (πbar c) = 0 then 3
          else if hammingNorm (πbar c) = 1 then 1 else 0)) - 3 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Q))]
      simp
    rw [hsub3, ← Finset.sum_fiberwise (Finset.univ : Finset Q) πbar]
    rw [Finset.sum_congr rfl (fun u _ ↦ by
      rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2], Finset.sum_const,
        hfiber_Q u, smul_eq_mul]),
      ← Finset.mul_sum,
      sum_fiberwise_range hammingNorm 3 hu_lt (fun k ↦ if k = 0 then 3 else if k = 1 then 1 else 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul]
    rw [hshell0, hshell1]
    norm_num
  have hcoset_seidel : (∑ c ∈ Finset.univ.erase (0 : Q), ∑ a : ZMod 3,
      fSeidel z (c.out + a • z)) = -48 := by
    have hterm : ∀ c ∈ Finset.univ.erase (0 : Q), (∑ a : ZMod 3, fSeidel z (c.out + a • z)) =
        if hammingNorm (πbar c) = 0 then (3 : ℤ) else -1 := by
      intro c hc
      have hce := (nonzero_coset_weights_eval c (Finset.mem_erase.mp hc).1).2
      rw [hz, hn0_coset c] at hce
      rw [hce]
      have hle : hammingNorm (πbar c) ≤ 2 := by
        simpa [Fintype.card_coe, hS₀_card] using hammingNorm_le_card_fintype (x := πbar c)
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hterm]
    have hsub3 : (∑ c ∈ Finset.univ.erase (0 : Q),
          (if hammingNorm (πbar c) = 0 then (3 : ℤ) else -1)) =
        (∑ c : Q, (if hammingNorm (πbar c) = 0 then (3 : ℤ) else -1)) - 3 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Q))]
      simp
    rw [hsub3, ← Finset.sum_fiberwise (Finset.univ : Finset Q) πbar]
    rw [Finset.sum_congr rfl (fun u _ ↦ by
      rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2], Finset.sum_const,
        hfiber_Q u, nsmul_eq_mul]),
      ← Finset.mul_sum,
      sum_fiberwise_range hammingNorm 3 hu_lt (fun k ↦ if k = 0 then (3 : ℤ) else -1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, nsmul_eq_mul]
    rw [hshell0, hshell1, hshell2]
    norm_num
  obtain ⟨hzc, hzs⟩ := sum_zmod3_smul_zero_coset hz0
  have hz6 : hammingNorm z.val ≠ 6 := by omega
  simp only [hz6, ↓reduceIte] at hzc
  refine ⟨?_, ?_⟩
  · rw [natCard_inter_eq_sum_fCount, sum_cosets_shortenAt hz0 (fCount z), hzc, hcoset_count]
  · rw [seidelSum_eq_sum_fSeidel, sum_cosets_shortenAt hz0 (fSeidel z), hzs, hcoset_seidel]
    norm_num

/-- For any weight-`9` codeword `z ∈ shortenAt code i`, exactly `60` hexads
`y ∈ shortenAt code i` have difference `y - z` also of weight `6`. -/
theorem natCard_inter_hammingNorm_six_of_hammingNorm_nine {i : Fin 12} {z : shortenAt code i}
    (hz : hammingNorm z.val = 9) :
    Nat.card {y : shortenAt code i // hammingNorm y.val = 6 ∧
        hammingNorm (y.val - z.val) = 6} = 60 :=
  (shortenAt_code_inter_seidel_nine hz).1

/-- For any weight-`9` codeword `z ∈ shortenAt code i`, the Seidel inner-product sum over
`shortenAt code i \ {0, z}` equals `-47`. -/
theorem seidelSum_shortenAt_code_of_hammingNorm_nine {i : Fin 12} {z : shortenAt code i}
    (hz : hammingNorm z.val = 9) :
    (∑ y ∈ (Set.toFinite (shortenAt code i : Set (({i}ᶜ : Set (Fin 12)) → ZMod 3))).toFinset
        with y ≠ 0 ∧ y ≠ z.val,
      (if hammingNorm y = 6 then (1 : ℤ) else -1) *
        (if hammingNorm (y - z.val) = 6 then 1 else -1)) = -47 :=
  (shortenAt_code_inter_seidel_nine hz).2

/-! ### Concrete perfection and covering witnesses -/

/-- **Positive `[Nontrivial]` witness for `IsPerfectCode`**: puncturing the extended ternary
Golay code at coordinate `0` yields a `2`-perfect `[11, 6, 5]_3` code. -/
theorem isPerfectCode_punctureAt_code_zero :
    IsPerfectCode (punctureAt code (0 : Fin 12) :
      Set (({(0 : Fin 12)}ᶜ : Set (Fin 12)) → ZMod 3)) 2 :=
  isPerfectCode_punctureAt_code 0

/-- **Negative `[Nontrivial]` witness for `IsPerfectCode`**: the `[12, 6, 6]_3` extended ternary
Golay code itself is not `2`-perfect. -/
theorem not_isPerfectCode_code_two :
    ¬ IsPerfectCode (code : Set (Fin 12 → ZMod 3)) 2 := by
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  rintro ⟨-, heq⟩
  rw [SetLike.coe_sort_coe, natCard_code, Fintype.card_fin, ZMod.card, hammingBallVolume_def]
    at heq
  revert heq
  decide

/-- The `[12, 6, 6]_3` extended ternary Golay code has exact covering radius `3`. -/
@[simp]
theorem coveringRadius_code :
    coveringRadius (code : Set (Fin 12 → ZMod 3)) = 3 := by
  refine le_antisymm ?_ ?_
  · rw [coveringRadius_le_iff ⟨0, code.zero_mem⟩]
    intro y
    let y' : ({(0 : Fin 12)}ᶜ : Set (Fin 12)) → ZMod 3 :=
      ({(0 : Fin 12)}ᶜ : Set (Fin 12)).domRestrict y
    have hcov := (coveringRadius_le_iff ⟨0, (punctureAt code (0 : Fin 12)).zero_mem⟩).mp
      (le_of_eq (coveringRadius_punctureAt_code (0 : Fin 12))) y'
    obtain ⟨c', hc', hdist⟩ := hcov
    obtain ⟨c, hc, hcc'⟩ := mem_punctureAt.mp hc'
    refine ⟨c, hc, mem_hammingBall.mpr ?_⟩
    rw [hammingDist_eq_hammingNorm_sub,
      hammingNorm_eq_domRestrict_add_domRestrict_compl ({(0 : Fin 12)}ᶜ : Set (Fin 12)) (c - y)]
    have hdom : ({(0 : Fin 12)}ᶜ : Set (Fin 12)).domRestrict (c - y) = c' - y' := by
      ext j
      simp [y', hcc' j]
    have hcompl : hammingNorm ((({(0 : Fin 12)}ᶜ : Set (Fin 12))ᶜ).domRestrict (c - y)) ≤ 1 := by
      simpa only [compl_compl, Fintype.card_unique] using
        hammingNorm_le_card_fintype
          (x := (({(0 : Fin 12)}ᶜ : Set (Fin 12))ᶜ).domRestrict (c - y))
    have hdist' : hammingNorm (c' - y') ≤ 2 := by
      simpa only [hammingDist_eq_hammingNorm_sub] using mem_hammingBall.mp hdist
    rw [hdom]
    omega
  · by_contra hlt
    have hle : coveringRadius (code : Set (Fin 12 → ZMod 3)) ≤ 2 := by omega
    have hpack := pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le
      ⟨0, code.zero_mem⟩ hle
    rw [SetLike.coe_sort_coe, natCard_code, Fintype.card_fin, ZMod.card, hammingBallVolume_def]
      at hpack
    revert hpack
    decide

end TauCeti.TernaryGolay
