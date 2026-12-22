module

public import PaperLib.Combinatorics.Additive.SumsetSize.Extremal
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.ValMinAbs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Data.ZMod.ValMinAbs

/-!
# Modular `ℓ∞`-Boxes and Sumset-Size Complexity Thresholds

This module defines centered modular `ℓ∞`-boxes in `(ι → ZMod p)` and the integer sumset-size
complexity threshold `Finset.sumsetSizeThreshold h k` (the least `N : ℕ` such that every
`t ∈ Finset.nsmulSumsetSizeSet ℤ h k` is realized by a `k`-element subset of `[0, N - 1] ∩ ℤ`),
together with exact evaluations and cited small-parameter bounds (`N(h, 1) = 1`, `N(1, k) = k`,
`N(h, 2) = 2`, `N(2, k) ≤ 2 ^ k`, and `N(3, 3) = 5`).

## Main declarations

* `ZMod.piLinfNorm`, `ZMod.piLinfNorm_def`, `ZMod.piLinfNorm_zero`, `ZMod.piLinfNorm_neg`,
  `ZMod.piLinfNorm_add_le`, `ZMod.piLinfNorm_sub_le`.
* `ZMod.piLinfBox`, `ZMod.piLinfBox_def`, `ZMod.mem_piLinfBox_iff`, `ZMod.card_piLinfBox`.
* `Finset.sumsetSizeThreshold`, `Finset.sumsetSizeThreshold_def`,
  `Finset.sumsetSizeThreshold_spec`, `Finset.sumsetSizeSet_int_eq_Ico_sumsetSizeThreshold`,
  `Finset.sumsetSizeThreshold_le`, `Finset.le_sumsetSizeThreshold`.
* `Finset.sumsetSizeThreshold_zero_left`, `Finset.sumsetSizeThreshold_one_left`,
  `Finset.sumsetSizeThreshold_zero_right`, `Finset.sumsetSizeThreshold_one_right`,
  `Finset.sumsetSizeThreshold_two_right`, `Finset.sumsetSizeThreshold_two_left_le`,
  `Finset.sumsetSizeThreshold_three_three`.

## References

* Melvyn B. Nathanson, *Compression and complexity for sumset sizes in additive number theory*,
  arXiv:2505.20998 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Pointwise

namespace ZMod

section ModularBoxes

/-- Coordinatewise `ℓ∞` norm on `ι → ZMod p` via canonical minimum-absolute-value lifts. -/
def piLinfNorm {ι : Type*} [Fintype ι] {p : ℕ} (x : ι → ZMod p) : ℕ :=
  Finset.univ.sup fun i ↦ (x i).valMinAbs.natAbs

theorem piLinfNorm_def {ι : Type*} [Fintype ι] {p : ℕ} (x : ι → ZMod p) :
    piLinfNorm x = Finset.univ.sup (fun i ↦ (x i).valMinAbs.natAbs) := by
  rfl

@[simp] theorem piLinfNorm_zero {ι : Type*} [Fintype ι] {p : ℕ} :
    piLinfNorm (0 : ι → ZMod p) = 0 := by
  simp [piLinfNorm_def]

@[simp] theorem piLinfNorm_neg {ι : Type*} [Fintype ι] {p : ℕ} (x : ι → ZMod p) :
    piLinfNorm (-x) = piLinfNorm x := by
  simp [piLinfNorm_def]

/-- Triangle inequality for the modular `ℓ∞` norm under addition. -/
theorem piLinfNorm_add_le {ι : Type*} [Fintype ι] {p : ℕ} (x y : ι → ZMod p) :
    piLinfNorm (x + y) ≤ piLinfNorm x + piLinfNorm y :=
  Finset.sup_le fun i _ ↦ (ZMod.natAbs_valMinAbs_add_le (x i) (y i)).trans
    ((Int.natAbs_add_le _ _).trans (add_le_add
      (Finset.le_sup (f := fun j : ι ↦ (x j).valMinAbs.natAbs) (mem_univ i))
      (Finset.le_sup (f := fun j : ι ↦ (y j).valMinAbs.natAbs) (mem_univ i))))

/-- Triangle inequality for the modular `ℓ∞` norm under subtraction. -/
theorem piLinfNorm_sub_le {ι : Type*} [Fintype ι] {p : ℕ} (x y : ι → ZMod p) :
    piLinfNorm (x - y) ≤ piLinfNorm x + piLinfNorm y := by
  simpa [sub_eq_add_neg] using piLinfNorm_add_le x (-y)

/-- The `ℓ∞` box `{x + v | ZMod.piLinfNorm v ≤ r}` centered at `x` in `ι → ZMod p`. -/
def piLinfBox {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [NeZero p] (r : ℕ)
    (x : ι → ZMod p) : Finset (ι → ZMod p) :=
  x +ᵥ (Finset.univ.filter fun v : ι → ZMod p ↦ piLinfNorm v ≤ r)

theorem piLinfBox_def {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [NeZero p] (r : ℕ)
    (x : ι → ZMod p) :
    piLinfBox r x = x +ᵥ (Finset.univ.filter fun v : ι → ZMod p ↦ piLinfNorm v ≤ r) := by
  rfl

@[simp, grind =] theorem mem_piLinfBox_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [NeZero p] {r : ℕ} {x y : ι → ZMod p} :
    y ∈ piLinfBox r x ↔ ∃ v : ι → ZMod p, piLinfNorm v ≤ r ∧ x + v = y := by
  simp [piLinfBox_def, mem_vadd_finset]

/-- Cardinality of a modular `ℓ∞` box of radius `r` when `2 * r < p`. -/
theorem card_piLinfBox {ι : Type*} [Fintype ι] [DecidableEq ι] {p r : ℕ} [NeZero p]
    (hr : 2 * r < p) (x : ι → ZMod p) : #(piLinfBox r x) = (2 * r + 1) ^ Fintype.card ι := by
  classical
  rw [piLinfBox_def, card_vadd_finset]
  let S : Finset (ZMod p) := (Finset.Icc (-(r : ℤ)) r).image Int.cast
  have hS_inj : Set.InjOn (Int.cast : ℤ → ZMod p) (Finset.Icc (-(r : ℤ)) r : Set ℤ) :=
    fun a ha b hb hab ↦ by
      rw [mem_coe, mem_Icc] at ha hb
      exact TauCeti.ZMod.eq_of_intCast_eq_of_natAbs_sub_lt (by omega) hab
  have hS_card : #S = 2 * r + 1 := by
    rw [Finset.card_image_of_injOn hS_inj, Int.card_Icc]
    omega
  have hfilter_eq : (Finset.univ.filter fun v : ι → ZMod p ↦ piLinfNorm v ≤ r) =
      Fintype.piFinset fun _ : ι ↦ S := by
    ext v
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, piLinfNorm_def,
      Finset.sup_le_iff, S, mem_image, mem_Icc]
    refine ⟨fun hv i ↦ ⟨(v i).valMinAbs, by have := hv i trivial; constructor <;> omega,
      ZMod.coe_valMinAbs (v i)⟩, fun hv i _ ↦ ?_⟩
    obtain ⟨z, ⟨hz1, hz2⟩, hzv⟩ := hv i
    rw [← hzv, TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt (by omega : 2 * z.natAbs < p)]
    omega
  rw [hfilter_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hS_card]

end ModularBoxes

end ZMod

namespace Finset

section ComplexityThreshold

/-- The sumset-size complexity threshold `N(h, k)`: the least `N` such that every
`t ∈ Finset.nsmulSumsetSizeSet ℤ h k` is realized by a `k`-element subset of `Finset.Ico 0 N`. -/
noncomputable def sumsetSizeThreshold (h k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ t ∈ nsmulSumsetSizeSet ℤ h k,
    ∃ A : Finset ℤ, A ⊆ Finset.Ico 0 N ∧ #A = k ∧ #(h • A) = t}

theorem sumsetSizeThreshold_def (h k : ℕ) :
    sumsetSizeThreshold h k = sInf {N : ℕ | ∀ t ∈ nsmulSumsetSizeSet ℤ h k,
      ∃ A : Finset ℤ, A ⊆ Finset.Ico 0 N ∧ #A = k ∧ #(h • A) = t} := by
  rfl

private lemma nonempty_threshold_witnesses (h k : ℕ) :
    {N : ℕ | ∀ t ∈ nsmulSumsetSizeSet ℤ h k,
      ∃ A : Finset ℤ, A ⊆ Finset.Ico 0 N ∧ #A = k ∧ #(h • A) = t}.Nonempty := by
  classical
  have hfin := finite_sumsetSizeSet ℕ h k
  let f : ℕ → Finset ℕ := fun t ↦
    if ht : t ∈ nsmulSumsetSizeSet ℕ h k then (mem_nsmulSumsetSizeSet_iff.mp ht).choose else ∅
  let N : ℕ := hfin.toFinset.sup fun t ↦ (f t).sup fun m ↦ m + 1
  let emb : ℕ →+ ℤ := Nat.castAddMonoidHom ℤ
  have hemb : Function.Injective emb := fun _ _ h ↦ Int.ofNat.inj h
  refine ⟨N, fun t ht ↦ ?_⟩
  rw [← sumsetSizeSet_nat_eq_int] at ht
  have hf_spec : #(f t) = k ∧ #(h • f t) = t := by
    simpa [f, ht] using (mem_nsmulSumsetSizeSet_iff.mp ht).choose_spec
  refine ⟨(f t).image emb, fun x hx ↦ ?_,
    by rw [Finset.card_image_of_injective _ hemb, hf_spec.1],
    by rw [← image_nsmul emb _ h, Finset.card_image_of_injective _ hemb, hf_spec.2]⟩
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
  have hle : n + 1 ≤ N := (Finset.le_sup (f := fun m : ℕ ↦ m + 1) hn).trans
    (Finset.le_sup (f := fun u ↦ (f u).sup fun m ↦ m + 1) (hfin.mem_toFinset.mpr ht))
  rw [mem_Ico]
  exact ⟨Nat.cast_nonneg n, Nat.cast_lt.mpr (by omega)⟩

/-- Realization property for `Finset.sumsetSizeThreshold h k`: every `t ∈ nsmulSumsetSizeSet ℤ h k`
is attained by a `k`-element subset of `Finset.Ico 0 (sumsetSizeThreshold h k)`. -/
theorem sumsetSizeThreshold_spec (h k : ℕ) : ∀ t ∈ nsmulSumsetSizeSet ℤ h k,
    ∃ A : Finset ℤ, A ⊆ Finset.Ico 0 (sumsetSizeThreshold h k) ∧ #A = k ∧ #(h • A) = t :=
  Nat.sInf_mem (nonempty_threshold_witnesses h k)

/-- Equality between `Finset.nsmulSumsetSizeSet ℤ h k` and sumset cardinalities of `k`-element
subsets of `Finset.Ico 0 (sumsetSizeThreshold h k)`. -/
theorem sumsetSizeSet_int_eq_Ico_sumsetSizeThreshold (h k : ℕ) :
    nsmulSumsetSizeSet ℤ h k = {t : ℕ | ∃ A : Finset ℤ,
      A ⊆ Finset.Ico 0 (sumsetSizeThreshold h k) ∧ #A = k ∧ #(h • A) = t} :=
  Set.Subset.antisymm (sumsetSizeThreshold_spec h k)
    (fun _ ⟨A, _, hA, h⟩ ↦ mem_nsmulSumsetSizeSet_iff.mpr ⟨A, hA, h⟩)

/-- Upper bound criterion for `Finset.sumsetSizeThreshold h k` via realization on
`Finset.Ico 0 N`. -/
theorem sumsetSizeThreshold_le {h k N : ℕ}
    (hN : ∀ t ∈ nsmulSumsetSizeSet ℤ h k,
      ∃ A : Finset ℤ, A ⊆ Finset.Ico 0 N ∧ #A = k ∧ #(h • A) = t) :
    sumsetSizeThreshold h k ≤ N :=
  Nat.sInf_le hN

/-- Trivial lower bound `k ≤ Finset.sumsetSizeThreshold h k`. -/
theorem le_sumsetSizeThreshold (h k : ℕ) : k ≤ sumsetSizeThreshold h k := by
  obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq ℤ k
  obtain ⟨B, hBI, hB, _⟩ := sumsetSizeThreshold_spec h k #(h • A)
    (hA ▸ card_nsmul_mem_sumsetSizeSet h A)
  calc k = #B := hB.symm
    _ ≤ #(Finset.Ico (0 : ℤ) (sumsetSizeThreshold h k)) := Finset.card_le_card hBI
    _ = sumsetSizeThreshold h k := by rw [Int.card_Ico]; omega

@[simp] theorem sumsetSizeThreshold_zero_left (k : ℕ) : sumsetSizeThreshold 0 k = k := by
  refine le_antisymm (sumsetSizeThreshold_le fun t ht ↦ ?_) (le_sumsetSizeThreshold 0 k)
  rw [sumsetSizeSet_zero_left, Set.mem_singleton_iff] at ht
  subst ht
  refine ⟨(Finset.range k).image (Nat.cast : ℕ → ℤ), fun x hx ↦ ?_,
    by rw [Finset.card_image_of_injective _ Nat.cast_injective, card_range], by simp⟩
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
  rw [mem_range] at hn
  rw [mem_Ico]
  exact ⟨Nat.cast_nonneg n, Nat.cast_lt.mpr hn⟩

@[simp] theorem sumsetSizeThreshold_one_left (k : ℕ) : sumsetSizeThreshold 1 k = k := by
  refine le_antisymm (sumsetSizeThreshold_le fun t ht ↦ ?_) (le_sumsetSizeThreshold 1 k)
  rw [sumsetSizeSet_one_left, Set.mem_singleton_iff] at ht
  rw [ht]
  refine ⟨(Finset.range k).image (Nat.cast : ℕ → ℤ), fun x hx ↦ ?_,
    by rw [Finset.card_image_of_injective _ Nat.cast_injective, card_range],
    by simp [Finset.card_image_of_injective _ Nat.cast_injective]⟩
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
  rw [mem_range] at hn
  rw [mem_Ico]
  exact ⟨Nat.cast_nonneg n, Nat.cast_lt.mpr hn⟩

@[simp] theorem sumsetSizeThreshold_zero_right (h : ℕ) : sumsetSizeThreshold h 0 = 0 := by
  refine le_antisymm (sumsetSizeThreshold_le fun t ht ↦ ?_) (Nat.zero_le _)
  rw [sumsetSizeSet_zero_right] at ht
  refine ⟨∅, Finset.empty_subset _, rfl, ?_⟩
  split_ifs at ht with hh <;> simp_all

@[simp] theorem sumsetSizeThreshold_one_right (h : ℕ) : sumsetSizeThreshold h 1 = 1 := by
  refine le_antisymm (sumsetSizeThreshold_le fun t ht ↦ ?_) (le_sumsetSizeThreshold h 1)
  rw [sumsetSizeSet_one_right, Set.mem_singleton_iff] at ht
  subst ht
  exact ⟨{0}, by simp [mem_Ico], rfl, by simp [nsmul_singleton]⟩

@[simp] theorem sumsetSizeThreshold_two_right (h : ℕ) : sumsetSizeThreshold h 2 = 2 := by
  refine le_antisymm (sumsetSizeThreshold_le fun t ht ↦ ?_) (le_sumsetSizeThreshold h 2)
  rw [sumsetSizeSet_int_two_right, Set.mem_singleton_iff] at ht
  subst ht
  have hnsmul : h • Finset.range 2 = Finset.range (h + 1) := by
    induction h with
    | zero => simp [Finset.range_one]; rfl
    | succ m ih =>
      rw [succ_nsmul, ih]; ext z; simp only [mem_add, mem_range]
      refine ⟨by rintro ⟨_, _, _, _, rfl⟩; omega, fun hz ↦ ?_⟩
      by_cases h1 : z < m + 1
      · exact ⟨z, h1, 0, by decide, by omega⟩
      · exact ⟨m, by omega, z - m, by omega, by omega⟩
  have hmem : #(h • Finset.range 2) = h + 1 := by rw [hnsmul, card_range]
  let emb : ℕ →+ ℤ := Nat.castAddMonoidHom ℤ
  have hemb : Function.Injective emb := fun _ _ h ↦ Int.ofNat.inj h
  refine ⟨(Finset.range 2).image emb, fun x hx ↦ ?_,
    by rw [Finset.card_image_of_injective _ hemb, card_range],
    by rw [← image_nsmul emb _ h, Finset.card_image_of_injective _ hemb, hmem]⟩
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
  rw [mem_range] at hn
  rw [mem_Ico]
  exact ⟨Nat.cast_nonneg n, Nat.cast_lt.mpr hn⟩

/-- Nathanson's bound `N(2, k) ≤ 2 ^ k` from interval realization of twofold integer sumsets. -/
theorem sumsetSizeThreshold_two_left_le (k : ℕ) : sumsetSizeThreshold 2 k ≤ 2 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine sumsetSizeThreshold_le fun t ht ↦ ?_
    rw [sumsetSizeSet_int_two_left hk] at ht
    obtain ⟨A, hA_rng, hA_card, hA_sum⟩ := exists_two_nsmul_subset_range_pow hk ht
    let emb : ℕ →+ ℤ := Nat.castAddMonoidHom ℤ
    have hemb : Function.Injective emb := fun _ _ h ↦ Int.ofNat.inj h
    refine ⟨A.image emb, fun x hx ↦ ?_,
      (Finset.card_image_of_injective _ hemb).trans hA_card,
      by rw [← image_nsmul emb _ 2, Finset.card_image_of_injective _ hemb, hA_sum]⟩
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    rw [mem_Ico]
    exact ⟨Nat.cast_nonneg n, Nat.cast_lt.mpr (mem_range.mp (hA_rng hn))⟩

/-- Exact threshold evaluation `Finset.sumsetSizeThreshold 3 3 = 5`. -/
theorem sumsetSizeThreshold_three_three : sumsetSizeThreshold 3 3 = 5 := by
  refine le_antisymm (sumsetSizeThreshold_le fun t ht ↦ ?_) ?_
  · rw [sumsetSizeSet_int_three_three] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨{0, 1, 2}, by decide, by decide, ?_⟩
      simpa using card_three_nsmul_zero_pair (u := 1) (v := 2) (by omega) (by omega)
    · refine ⟨{0, 1, 3}, by decide, by decide, ?_⟩
      simpa using card_three_nsmul_zero_pair (u := 1) (v := 3) (by omega) (by omega)
    · refine ⟨{0, 1, 4}, by decide, by decide, ?_⟩
      simpa using card_three_nsmul_zero_pair (u := 1) (v := 4) (by omega) (by omega)
  · by_contra hlt
    have hle : sumsetSizeThreshold 3 3 ≤ 4 := by omega
    have h10 : 10 ∈ nsmulSumsetSizeSet ℤ 3 3 := by
      rw [sumsetSizeSet_int_three_three]
      simp
    obtain ⟨A, hAI, hA_card, hA_sum⟩ := sumsetSizeThreshold_spec 3 3 10 h10
    let a := A.orderEmbOfFin hA_card
    have hA_eq : A = {a 0, a 1, a 2} := by
      ext x
      rw [← image_orderEmbOfFin_univ A hA_card]
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by
        fin_cases i
        · exact Or.inl hi.symm
        · exact Or.inr (Or.inl hi.symm)
        · exact Or.inr (Or.inr hi.symm), by
        rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
    have ha0 : 0 ≤ a 0 := (mem_Ico.mp (hAI (orderEmbOfFin_mem A hA_card 0))).1
    have ha2 : a 2 < 4 := lt_of_lt_of_le (mem_Ico.mp (hAI (orderEmbOfFin_mem A hA_card 2))).2
      (by exact_mod_cast hle)
    let u : ℤ := a 1 - a 0
    let v : ℤ := a 2 - a 0
    have hu : 0 < u := sub_pos.mpr (a.strictMono (by decide : (0 : Fin 3) < 1))
    have huv : u < v := sub_lt_sub_right (a.strictMono (by decide : (1 : Fin 3) < 2)) (a 0)
    have hv3 : v ≤ 3 := by dsimp [v]; omega
    have hshift : (-a 0) +ᵥ A = {0, u, v} := by
      rw [hA_eq, vadd_finset_insert, vadd_finset_insert, vadd_finset_singleton]
      simp [u, v, sub_eq_neg_add]
    have hcard := card_three_nsmul_zero_pair hu huv
    rw [← hshift, card_nsmul_vadd_finset, hA_sum] at hcard
    have huv_cases : (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) := by omega
    rcases huv_cases with ⟨hu1, hv2⟩ | ⟨hu1, hv3'⟩ | ⟨hu2, hv3'⟩
    · rw [hu1, hv2] at hcard
      norm_num at hcard
    · rw [hu1, hv3'] at hcard
      norm_num at hcard
    · rw [hu2, hv3'] at hcard
      norm_num at hcard

end ComplexityThreshold

end Finset
