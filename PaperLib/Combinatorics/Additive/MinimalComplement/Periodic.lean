/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.MinimalAddComplement.Defs

import Mathlib.Data.Int.Interval
import PaperLib.Combinatorics.Additive.MinimalComplement.Enumeration

/-!
# Minimal Additive Complements: Eventually Periodic Sets and Kiss–Sándor–Yang Criteria

This module develops the normal-form decomposition of bounded-below eventually periodic subsets of
$\mathbb{Z}$ and proves the Kiss–Sándor–Yang necessary and sufficient modulo-$m$ residue criteria
for the existence of minimal additive complements, together with concrete positive and negative
witnesses. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MinimalAddComplement.eventuallyPeriodicSet`: normal-form subset
  $(m\mathbb{N} + X_m) \cup Y_0 \cup Y_1$ of $\mathbb{Z}$ associated to period `m : ℕ`, periodic
  residue representatives `Xm : Set ℤ`, and exceptional subsets `Y₀ Y₁ : Set ℤ`.

## Main results

- `PaperLib.MinimalAddComplement.eventuallyPeriodicSet_def`,
  `PaperLib.MinimalAddComplement.mem_eventuallyPeriodicSet_iff`,
  `PaperLib.MinimalAddComplement.bddBelow_eventuallyPeriodicSet`,
  `PaperLib.MinimalAddComplement.modResidues_eventuallyPeriodicSet`,
  `PaperLib.MinimalAddComplement.isEventuallyPeriodic_eventuallyPeriodicSet`,
  `PaperLib.MinimalAddComplement.IsEventuallyPeriodic.exists_shift_eq_eventuallyPeriodicSet`:
  unfolding, membership, lower-boundedness, residue-class projection, eventual periodicity, and
  translation normal-form reduction of bounded-below eventually periodic subsets of $\mathbb{Z}$.
- `PaperLib.MinimalAddComplement.exists_modResidues_of_hasMinimalAddComplement_eventuallyPeriodic`:
  Kiss–Sándor–Yang necessary modulo-$m$ residue criterion for an eventually periodic subset of
  $\mathbb{Z}$ to admit a minimal additive complement.
- `PaperLib.MinimalAddComplement.hasMinimalAddComplement_of_modResidues_eventuallyPeriodic`:
  Kiss–Sándor–Yang sufficient modulo-$m$ residue criterion for an eventually periodic subset of
  $\mathbb{Z}$ to admit a minimal additive complement.
- `PaperLib.MinimalAddComplement.hasMinimalAddComplement_two_nat_union_one_three`,
  `PaperLib.MinimalAddComplement.not_hasMinimalAddComplement_eventuallyPeriodic_empty_Y₁`: concrete
  positive and negative witnesses on `Set ℤ`.

## References

- S. Z. Kiss, C. Sándor, and Q.-H. Yang, *On minimal additive complements of integers*,
  J. Combin. Theory Ser. A **162** (2019), 344–353, doi:10.1016/j.jcta.2018.11.011.
- Y.-G. Chen and Q.-H. Yang, *On a Problem of Nathanson Related to Minimal Additive Complements*,
  SIAM J. Discrete Math. **26** (2012), no. 4, 1532–1536, doi:10.1137/12087339x.
- M. B. Nathanson, *Problems in Additive Number Theory, IV: Nets in Groups and Shortest Length
  $g$-Adic Representations*, Int. J. Number Theory **7** (2011), no. 8, 1999–2017,
  doi:10.1142/s1793042111004940.
- M. B. Nathanson, *Additive Number Theory*, Springer, 1996, doi:10.1007/978-1-4757-3845-2.
- H. Halberstam and K. F. Roth, *Sequences*, Springer, 1983, doi:10.1007/978-1-4613-8227-0.
* Shi--Qiang Chen, Yuchen Ding, *On a problem of Nathanson on non-minimal additive complements*,
  arXiv:2407.04388 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace PaperLib.MinimalAddComplement

/-! ### 1. Eventually periodic normal form -/

section NormalForm

private lemma emod_mem_Ico {m : ℕ} (hm : 0 < m) (z : ℤ) :
    z % (m : ℤ) ∈ Set.Ico 0 (m : ℤ) := by
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  exact ⟨Int.emod_nonneg z hm_pos.ne', Int.emod_lt_of_pos z hm_pos⟩

private lemma emod_mem_modResidues {m : ℕ} {S : Set ℤ} (hm : 0 < m) {w : ℤ} (hw : w ∈ S) :
    w % (m : ℤ) ∈ modResidues m S :=
  modResidues_eq_image_emod hm S ▸ Set.mem_image_of_mem _ hw

private lemma emod_eq_of_mem_Ico_modEq {m : ℕ} {r a : ℤ}
    (hr : r ∈ Set.Ico 0 (m : ℤ)) (hmod : r ≡ a [ZMOD m]) :
    a % (m : ℤ) = r := by
  rw [← hmod.eq, Int.emod_eq_of_lt hr.1 hr.2]

private lemma mul_add_modEq {m : ℕ} (k a : ℤ) :
    (m : ℤ) * k + a ≡ a [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-k, by rw [mul_neg]; omega⟩

private lemma exists_nat_mul_add_eq_of_modEq_le {m : ℕ} {a b : ℤ}
    (hm : 0 < m) (hmod : a ≡ b [ZMOD m]) (hle : b ≤ a) :
    ∃ n : ℕ, (m : ℤ) * n + b = a := by
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  obtain ⟨q, hq⟩ := hmod.symm.dvd
  have hq_nonneg : 0 ≤ q := by
    by_contra hlt
    push Not at hlt
    have hmul : (m : ℤ) * q < 0 := Int.mul_neg_of_pos_of_neg hm_pos hlt
    omega
  refine ⟨q.toNat, ?_⟩
  rw [Int.toNat_of_nonneg hq_nonneg]
  omega

private lemma exists_modEq_le {m : ℕ} (hm : 0 < m) (a B : ℤ) :
    ∃ t : ℤ, t ≡ a [ZMOD m] ∧ t ≤ B := by
  let k : ℤ := min (B - a) 0
  have hk_nonpos : k ≤ 0 := min_le_right _ _
  have hmk_le : (m : ℤ) * k ≤ k := by
    simpa only [one_mul] using Int.mul_le_mul_of_nonpos_right (by omega : (1 : ℤ) ≤ m) hk_nonpos
  refine ⟨(m : ℤ) * k + a, mul_add_modEq k a, ?_⟩
  have hk_le : k ≤ B - a := min_le_left _ _
  omega

/-- Normal-form subset `(mℕ + Xm) ∪ Y₀ ∪ Y₁` of `ℤ` associated to period `m : ℕ`, periodic
residue representatives `Xm : Set ℤ`, and exceptional subsets `Y₀ Y₁ : Set ℤ`. -/
@[expose] def eventuallyPeriodicSet (m : ℕ) (Xm Y₀ Y₁ : Set ℤ) : Set ℤ :=
  ((fun n : ℕ ↦ (m : ℤ) * n) '' Set.univ + Xm) ∪ Y₀ ∪ Y₁

/-- Definitional unfolding of `eventuallyPeriodicSet`. -/
theorem eventuallyPeriodicSet_def (m : ℕ) (Xm Y₀ Y₁ : Set ℤ) :
    eventuallyPeriodicSet m Xm Y₀ Y₁ =
      ((fun n : ℕ ↦ (m : ℤ) * n) '' Set.univ + Xm) ∪ Y₀ ∪ Y₁ :=
  rfl

/-- Membership characterization for `eventuallyPeriodicSet`. -/
@[grind =]
theorem mem_eventuallyPeriodicSet_iff {m : ℕ} {Xm Y₀ Y₁ : Set ℤ} {z : ℤ} :
    z ∈ eventuallyPeriodicSet m Xm Y₀ Y₁ ↔
      (∃ n : ℕ, ∃ x ∈ Xm, (m : ℤ) * n + x = z) ∨ z ∈ Y₀ ∨ z ∈ Y₁ := by
  rw [eventuallyPeriodicSet_def]
  simp only [Set.mem_union, Set.mem_add, Set.mem_image, Set.mem_univ, true_and, or_assoc]
  constructor
  · rintro (⟨_, ⟨n, rfl⟩, x, hx, rfl⟩ | h)
    · exact Or.inl ⟨n, x, hx, rfl⟩
    · exact Or.inr h
  · rintro (⟨n, x, hx, rfl⟩ | h)
    · exact Or.inl ⟨(m : ℤ) * n, ⟨n, rfl⟩, x, hx, rfl⟩
    · exact Or.inr h

private lemma sub_mem_eventuallyPeriodicSet_of_modEq_le {m : ℕ} {Xm Y₀ Y₁ : Set ℤ}
    {n z c x : ℤ} (hm : 0 < m) (hx : x ∈ Xm) (hn : n ≡ c + x [ZMOD m])
    (hz : z % (m : ℤ) = c) (hle : z ≤ n - x) :
    n - z ∈ eventuallyPeriodicSet m Xm Y₀ Y₁ := by
  have hz_mod : z ≡ c [ZMOD m] := hz ▸ (Int.mod_modEq z (m : ℤ)).symm
  have hdiff_mod : n - z ≡ x [ZMOD m] := by
    simpa [add_sub_cancel_left] using hn.sub hz_mod
  obtain ⟨q, hq⟩ := exists_nat_mul_add_eq_of_modEq_le hm hdiff_mod (by omega)
  exact mem_eventuallyPeriodicSet_iff.mpr (Or.inl ⟨q, x, hx, hq⟩)

/-- `eventuallyPeriodicSet m Xm Y₀ Y₁` is bounded below whenever `Xm`, `Y₀`, and `Y₁` are bounded
below. -/
theorem bddBelow_eventuallyPeriodicSet {m : ℕ} {Xm Y₀ Y₁ : Set ℤ}
    (hXm : BddBelow Xm) (hY₀ : BddBelow Y₀) (hY₁ : BddBelow Y₁) :
    BddBelow (eventuallyPeriodicSet m Xm Y₀ Y₁) := by
  obtain ⟨bx, hbx⟩ := hXm
  obtain ⟨b0, hb0⟩ := hY₀
  obtain ⟨b1, hb1⟩ := hY₁
  refine ⟨min bx (min b0 b1), fun z hz ↦ ?_⟩
  rcases mem_eventuallyPeriodicSet_iff.mp hz with ⟨n, x, hx, rfl⟩ | hz0 | hz1
  · have hmn : 0 ≤ (m : ℤ) * n := Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg n)
    have hxl : bx ≤ x := hbx hx
    omega
  · have hz0l : b0 ≤ z := hb0 hz0
    omega
  · have hz1l : b1 ≤ z := hb1 hz1
    omega

/-- For `0 < m`, `Xm ⊆ [0, m)`, and `modResidues m Y₀ ⊆ Xm`, the modulo-`m` residue set of
`eventuallyPeriodicSet m Xm Y₀ Y₁` equals `Xm ∪ modResidues m Y₁`. -/
theorem modResidues_eventuallyPeriodicSet {m : ℕ} {Xm Y₀ Y₁ : Set ℤ}
    (hm : 0 < m) (hXm : Xm ⊆ Set.Ico 0 (m : ℤ)) (hY₀ : modResidues m Y₀ ⊆ Xm) :
    modResidues m (eventuallyPeriodicSet m Xm Y₀ Y₁) = Xm ∪ modResidues m Y₁ := by
  rw [eventuallyPeriodicSet_def, modResidues_union, modResidues_union]
  have hmain : modResidues m ((fun n : ℕ ↦ (m : ℤ) * n) '' Set.univ + Xm) = Xm := by
    rw [modResidues_eq_image_emod hm]
    ext i
    simp only [Set.mem_image, Set.mem_add, Set.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨_, ⟨n, rfl⟩, x, hx, rfl⟩, rfl⟩
      rwa [emod_eq_of_mem_Ico_modEq (hXm hx) (mul_add_modEq (n : ℤ) x).symm]
    · intro hi
      refine ⟨i, ⟨0, ⟨0, by simp⟩, i, hi, zero_add i⟩, ?_⟩
      exact Int.emod_eq_of_lt (hXm hi).1 (hXm hi).2
  rw [hmain, Set.union_eq_self_of_subset_right hY₀]

/-- For `0 < m` and bounded-above exceptional sets `Y₀` and `Y₁`,
`eventuallyPeriodicSet m Xm Y₀ Y₁` is eventually periodic with period `m`. -/
theorem isEventuallyPeriodic_eventuallyPeriodicSet {m : ℕ} {Xm Y₀ Y₁ : Set ℤ}
    (hm : 0 < m) (hY₀ : BddAbove Y₀) (hY₁ : BddAbove Y₁) :
    IsEventuallyPeriodic m (eventuallyPeriodicSet m Xm Y₀ Y₁) := by
  rw [isEventuallyPeriodic_iff]
  obtain ⟨N₀, hN₀⟩ := hY₀
  obtain ⟨N₁, hN₁⟩ := hY₁
  refine ⟨hm, max N₀ N₁ + 1, fun z hz hle ↦ ?_⟩
  rcases mem_eventuallyPeriodicSet_iff.mp hz with ⟨n, x, hx, rfl⟩ | hz0 | hz1
  · refine mem_eventuallyPeriodicSet_iff.mpr (Or.inl ⟨n + 1, x, hx, ?_⟩)
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    omega
  · have hle0 : z ≤ N₀ := hN₀ hz0
    omega
  · have hle1 : z ≤ N₁ := hN₁ hz1
    omega

/-- Any bounded-below eventually periodic subset `W ⊆ ℤ` of period `m` admits an integer shift
`b +ᵥ W` in normal form `eventuallyPeriodicSet m Xm Y₀ Y₁` with `Xm ⊆ [0, m)`, `Y₀` finite and
strictly negative with `modResidues m Y₀ ⊆ Xm`, and `Y₁` finite with `modResidues m Y₁` disjoint
from `Xm`. -/
theorem IsEventuallyPeriodic.exists_shift_eq_eventuallyPeriodicSet {m : ℕ} {W : Set ℤ}
    (hper : IsEventuallyPeriodic m W) (hbdd : BddBelow W) :
    ∃ (b : ℤ) (Xm Y₀ Y₁ : Set ℤ),
      Xm ⊆ Set.Ico 0 (m : ℤ) ∧
      Y₀.Finite ∧ Y₀ ⊆ {z : ℤ | z < 0} ∧ modResidues m Y₀ ⊆ Xm ∧
      Y₁.Finite ∧ Disjoint (modResidues m Y₁) Xm ∧
      b +ᵥ W = eventuallyPeriodicSet m Xm Y₀ Y₁ := by
  -- Step 1: Close elements of `W` above the periodicity threshold `N` under multiples of `m`.
  rcases isEventuallyPeriodic_iff.mp hper with ⟨hm, N, hN⟩
  obtain ⟨B, hB⟩ := hbdd
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  have hadd_mul : ∀ w ∈ W, N ≤ w → ∀ d : ℕ, w + (m : ℤ) * d ∈ W := by
    intro w hw hNw d
    induction d with
    | zero => simpa using hw
    | succ d ih =>
      have hd_nonneg : 0 ≤ (m : ℤ) * d :=
        Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg d)
      have heq : w + (m : ℤ) * ((d + 1 : ℕ) : ℤ) = (w + (m : ℤ) * d) + m := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        omega
      rw [heq]
      exact hN _ ih (by omega)
  -- Step 2: Define periodic residues `Xm` and minimal representatives `wMin` above `N`.
  let Xm : Set ℤ := {r ∈ Set.Ico 0 (m : ℤ) | ∃ w ∈ W, w % (m : ℤ) = r ∧ N ≤ w}
  have hXm : Xm ⊆ Set.Ico 0 (m : ℤ) := fun _ hr ↦ hr.1
  have hXm_fin : Xm.Finite := (Set.finite_Ico 0 (m : ℤ)).subset hXm
  let wMin : ℤ → ℤ := fun r ↦ sInf {w ∈ W | w % (m : ℤ) = r ∧ N ≤ w}
  have hwMin_spec : ∀ r ∈ Xm, wMin r ∈ W ∧ wMin r % (m : ℤ) = r ∧ N ≤ wMin r := by
    intro r hr
    obtain ⟨w₀, hw₀W, hw₀_mod, hw₀_ge⟩ := hr.2
    exact Int.csInf_mem (s := {w ∈ W | w % (m : ℤ) = r ∧ N ≤ w})
      ⟨w₀, hw₀W, hw₀_mod, hw₀_ge⟩ ⟨N, fun _ hw ↦ hw.2.2⟩
  -- Step 3: Shift by `b = -(m * K)` so every periodic residue begins by `0`, and split `Y₀`, `Y₁`.
  obtain ⟨M, hM⟩ := (hXm_fin.image wMin).bddAbove
  let K : ℤ := max M 0
  let b : ℤ := -((m : ℤ) * K)
  have hb_emod : ∀ w : ℤ, (b + w) % (m : ℤ) = w % (m : ℤ) := by
    intro w
    simpa [b, mul_neg] using (mul_add_modEq (m := m) (-K) w).eq
  let Y₀ : Set ℤ := {z ∈ b +ᵥ W | z % (m : ℤ) ∈ Xm ∧ z < 0}
  let Y₁ : Set ℤ := {z ∈ b +ᵥ W | z % (m : ℤ) ∉ Xm}
  -- Step 4: Verify finiteness, residue inclusion/disjointness, and normal-form equality.
  refine ⟨b, Xm, Y₀, Y₁, hXm, ?_, fun _ hz ↦ hz.2.2, ?_, ?_, ?_, ?_⟩
  · refine (Set.finite_Ico (b + B) 0).subset fun z hz ↦ ?_
    rcases Set.mem_vadd_set.mp hz.1 with ⟨w, hw, rfl⟩
    simp only [vadd_eq_add, Set.mem_Ico]
    have hBw : B ≤ w := hB hw
    exact ⟨by omega, hz.2.2⟩
  · intro i hi
    rcases mem_modResidues_iff.mp hi with ⟨h0, him, z, hz, hmod⟩
    exact emod_eq_of_mem_Ico_modEq ⟨h0, him⟩ hmod ▸ hz.2.1
  · refine (Set.finite_Ico (b + B) (b + N)).subset fun z hz ↦ ?_
    rcases Set.mem_vadd_set.mp hz.1 with ⟨w, hw, rfl⟩
    simp only [vadd_eq_add, Set.mem_Ico]
    refine ⟨by have := hB hw; omega, ?_⟩
    by_contra hge
    have hr_mem : w % (m : ℤ) ∈ Xm := ⟨emod_mem_Ico hm w, w, hw, rfl, by omega⟩
    have hz2 : (b + w) % (m : ℤ) ∉ Xm := hz.2
    rw [hb_emod w] at hz2
    exact hz2 hr_mem
  · rw [Set.disjoint_left]
    intro i hi hix
    rcases mem_modResidues_iff.mp hi with ⟨h0, him, z, hz, hmod⟩
    exact hz.2 (emod_eq_of_mem_Ico_modEq ⟨h0, him⟩ hmod ▸ hix)
  · ext z
    rw [mem_eventuallyPeriodicSet_iff]
    constructor
    · intro hz
      by_cases hzx : z % (m : ℤ) ∈ Xm
      · by_cases hneg : z < 0
        · exact Or.inr (Or.inl ⟨hz, hzx, hneg⟩)
        · push Not at hneg
          have hq : 0 ≤ z / (m : ℤ) := Int.ediv_nonneg hneg hm_pos.le
          refine Or.inl ⟨(z / (m : ℤ)).toNat, z % (m : ℤ), hzx, ?_⟩
          rw [Int.toNat_of_nonneg hq]
          exact Int.mul_ediv_add_emod z (m : ℤ)
      · exact Or.inr (Or.inr ⟨hz, hzx⟩)
    · rintro (⟨n, r, hr, rfl⟩ | hz0 | hz1)
      · obtain ⟨hw_mem, hw_mod, hw_ge⟩ := hwMin_spec r hr
        have hw_le_M : wMin r ≤ M := hM ⟨r, hr, rfl⟩
        have hK_nonneg : 0 ≤ K := le_max_right M 0
        have hmK : K ≤ (m : ℤ) * K := by
          simpa using Int.mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ m) hK_nonneg
        have hw_le : wMin r ≤ (m : ℤ) * K := hw_le_M.trans ((le_max_left M 0).trans hmK)
        let q : ℤ := wMin r / (m : ℤ)
        have hdiv_eq : (m : ℤ) * q + r = wMin r := by
          simpa [q, hw_mod] using Int.mul_ediv_add_emod (wMin r) (m : ℤ)
        have hr0 : 0 ≤ r := (hXm hr).1
        have hq_le : q ≤ K := by
          by_contra hgt
          push Not at hgt
          have hmul : (m : ℤ) * (K + 1) ≤ (m : ℤ) * q :=
            Int.mul_le_mul_of_nonneg_left hgt hm_pos.le
          rw [mul_add, mul_one] at hmul
          omega
        let d : ℕ := (K - q + n).toNat
        have hd : (d : ℤ) = K - q + n := Int.toNat_of_nonneg (by omega)
        refine Set.mem_vadd_set.mpr ⟨wMin r + (m : ℤ) * d, hadd_mul _ hw_mem hw_ge d, ?_⟩
        simp only [vadd_eq_add, b]
        rw [← hdiv_eq, hd, mul_add, mul_sub]
        omega
      · exact hz0.1
      · exact hz1.1

end NormalForm

/-! ### 2. Kiss–Sándor–Yang modulo-`m` residue criteria -/

section KissSandorYang

/-- **Kiss–Sándor–Yang necessary modulo-`m` criterion**: if `eventuallyPeriodicSet m Xm Y₀ Y₁`
admits a minimal additive complement (with `0 < m`, `Xm ⊆ [0, m)`, `Y₀` and `Y₁` finite, and
`modResidues m Y₀ ⊆ Xm`), then there exists `C ⊆ [0, m)` covering `[0, m)` modulo `m` with
`Xm ∪ Y₁` such that every `c ∈ C` admits `y ∈ Y₁` satisfying `c + y ≢ c' + x (mod m)` for all
`c' ∈ C` and `x ∈ Xm`. -/
theorem exists_modResidues_of_hasMinimalAddComplement_eventuallyPeriodic
    {m : ℕ} {Xm Y₀ Y₁ : Set ℤ}
    (hm : 0 < m) (hXm : Xm ⊆ Set.Ico 0 (m : ℤ))
    (hY₀_fin : Y₀.Finite) (hY₀_mod : modResidues m Y₀ ⊆ Xm) (hY₁_fin : Y₁.Finite)
    (hW : HasMinimalAddComplement (eventuallyPeriodicSet m Xm Y₀ Y₁)) :
    ∃ C ⊆ Set.Ico 0 (m : ℤ),
      modResidues m (C + (Xm ∪ Y₁)) = Set.Ico 0 (m : ℤ) ∧
      ∀ c ∈ C, ∃ y ∈ Y₁, ∀ c' ∈ C, ∀ x ∈ Xm, ¬ (c + y ≡ c' + x [ZMOD m]) := by
  -- Step 1: Extract the residues `J ⊆ [0, m)` hit infinitely often by negative elements of `C₀`.
  let W : Set ℤ := eventuallyPeriodicSet m Xm Y₀ Y₁
  obtain ⟨C₀, hC₀⟩ := hasMinimalAddComplement_iff.mp hW
  obtain ⟨hC₀W, hC₀_uniq⟩ := isMinimalAddComplement_iff_exists_unique.mp hC₀
  obtain ⟨bw, hbw⟩ := bddBelow_eventuallyPeriodicSet
    ⟨0, fun _ hx ↦ (hXm hx).1⟩ hY₀_fin.bddBelow hY₁_fin.bddBelow
  let J : Set ℤ := {j ∈ Set.Ico 0 (m : ℤ) | {c ∈ C₀ | c % (m : ℤ) = j ∧ c < 0}.Infinite}
  have hJ_sub : J ⊆ Set.Ico 0 (m : ℤ) := fun _ hj ↦ hj.1
  -- Step 2: Bound `C₀` below outside `J`, and show each class in `J` is unbounded below.
  have hbad_fin : {c ∈ C₀ | c % (m : ℤ) ∉ J ∧ c < 0}.Finite := by
    have hS_fin : (Set.Ico 0 (m : ℤ) \ J).Finite :=
      (Set.finite_Ico 0 (m : ℤ)).subset Set.sdiff_subset
    refine (hS_fin.biUnion fun j hj ↦
      Set.not_infinite.mp fun hinf ↦ hj.2 ⟨hj.1, hinf⟩).subset fun c hc ↦ ?_
    exact Set.mem_biUnion (x := c % (m : ℤ)) ⟨emod_mem_Ico hm c, hc.2.1⟩ ⟨hc.1, rfl, hc.2.2⟩
  obtain ⟨bc, hbc⟩ := hbad_fin.bddBelow
  have hbad_lb : ∀ c ∈ C₀, c % (m : ℤ) ∉ J → min bc 0 ≤ c := by
    intro c hcC hnotJ
    by_cases hneg : c < 0
    · have hle : bc ≤ c := hbc ⟨hcC, hnotJ, hneg⟩
      omega
    · omega
  have hJ_unb :
      ∀ j ∈ J, ∀ (M c_excl : ℤ), ∃ c₁ ∈ C₀, c₁ ≠ c_excl ∧ c₁ % (m : ℤ) = j ∧ c₁ ≤ M := by
    intro j hj M c_excl
    by_contra hno
    push Not at hno
    refine hj.2 (((Set.finite_Ico M 0).insert c_excl).subset fun c hc ↦ ?_)
    by_cases hce : c = c_excl
    · exact Set.mem_insert_iff.mpr (Or.inl hce)
    · refine Set.mem_insert_iff.mpr (Or.inr ⟨?_, hc.2.2⟩)
      have hgt : M < c := hno c hc.1 hce hc.2.1
      omega
  refine ⟨J, hJ_sub, ?_, ?_⟩
  -- Step 3: Cover every residue `i ∈ [0, m)` via a sufficiently negative element congruent to `i`.
  · apply Set.Subset.antisymm (modResidues_subset_Ico m _)
    intro i hi
    obtain ⟨n, hn_mod, hn_le⟩ := exists_modEq_le hm i (min bc 0 + bw - 1)
    obtain ⟨c, hcC, w, hwW, hcw⟩ := isAddComplement_iff.mp hC₀W n
    have hcj : c % (m : ℤ) ∈ J := by
      by_contra hnotJ
      have hcl : min bc 0 ≤ c := hbad_lb c hcC hnotJ
      have hwl : bw ≤ w := hbw hwW
      omega
    have hw_mod : w % (m : ℤ) ∈ Xm ∪ modResidues m Y₁ := by
      rw [← modResidues_eventuallyPeriodicSet hm hXm hY₀_mod]
      exact emod_mem_modResidues hm hwW
    have hin_mod : i ≡ c + w [ZMOD m] := hcw ▸ hn_mod.symm
    have hc_mod : c ≡ c % (m : ℤ) [ZMOD m] := (Int.mod_modEq c (m : ℤ)).symm
    rcases hw_mod with hwx | hwy
    · refine mem_modResidues_iff.mpr
        ⟨hi.1, hi.2, c % (m : ℤ) + w % (m : ℤ),
          Set.mem_add.mpr ⟨c % (m : ℤ), hcj, w % (m : ℤ), Or.inl hwx, rfl⟩, ?_⟩
      exact hin_mod.trans (hc_mod.add (Int.mod_modEq w (m : ℤ)).symm)
    · rcases mem_modResidues_iff.mp hwy with ⟨_, _, y, hy, hwy_mod⟩
      refine mem_modResidues_iff.mpr
        ⟨hi.1, hi.2, c % (m : ℤ) + y,
          Set.mem_add.mpr ⟨c % (m : ℤ), hcj, y, Or.inr hy, rfl⟩, ?_⟩
      exact hin_mod.trans (hc_mod.add ((Int.mod_modEq w (m : ℤ)).symm.trans hwy_mod))
  -- Step 4: Use unique representation of a negative element in class `c ∈ J` to produce `y ∈ Y₁`.
  · intro c hc
    obtain ⟨c₀, hc₀_mem⟩ := hc.2.nonempty
    obtain ⟨n₀, w₀, hw₀W, hnw₀, huniq⟩ := hC₀_uniq c₀ hc₀_mem.1
    have hc₀_mod : c₀ ≡ c [ZMOD m] := hc₀_mem.2.1 ▸ (Int.mod_modEq c₀ (m : ℤ)).symm
    have hnot_mod : ∀ c' ∈ J, ∀ x ∈ Xm, ¬ (n₀ ≡ c' + x [ZMOD m]) := by
      intro c' hc' x hx hmod
      obtain ⟨c₁, hc₁C, hc₁_ne, hc₁_rem, hc₁_le⟩ := hJ_unb c' hc' (n₀ - x) c₀
      have hw₁W : n₀ - c₁ ∈ W :=
        sub_mem_eventuallyPeriodicSet_of_modEq_le hm hx hmod hc₁_rem hc₁_le
      exact huniq c₁ hc₁C hc₁_ne (n₀ - c₁) hw₁W (add_sub_cancel c₁ n₀).symm
    rcases mem_eventuallyPeriodicSet_iff.mp hw₀W with ⟨k, x, hx, rfl⟩ | hw₀Y₀ | hw₀Y₁
    · exact absurd (hnw₀ ▸ hc₀_mod.add (mul_add_modEq (k : ℤ) x)) (hnot_mod c hc x hx)
    · have hx_mem : w₀ % (m : ℤ) ∈ Xm := hY₀_mod (emod_mem_modResidues hm hw₀Y₀)
      exact absurd (hnw₀ ▸ hc₀_mod.add (Int.mod_modEq w₀ (m : ℤ)).symm)
        (hnot_mod c hc (w₀ % (m : ℤ)) hx_mem)
    · refine ⟨w₀, hw₀Y₁, fun c' hc' x hx hmod ↦ hnot_mod c' hc' x hx ?_⟩
      rw [hnw₀]
      exact (hc₀_mod.add Int.ModEq.rfl).trans hmod

/-- **Kiss–Sándor–Yang sufficient modulo-`m` criterion**: if `0 < m`, `Xm ⊆ [0, m)`,
`modResidues m Y₀ ⊆ Xm`, `Y₁` is finite, `modResidues m Y₁` is disjoint from `Xm`, and there
exists `C ⊆ [0, m)` covering `[0, m)` modulo `m` with `Xm ∪ Y₁` such that every `c ∈ C` admits
`y ∈ Y₁` satisfying `c + y ≢ c' + x (mod m)` for all `c' ∈ C \ {c}` and `x ∈ Xm ∪ Y₁`, then
`eventuallyPeriodicSet m Xm Y₀ Y₁` admits a minimal additive complement. -/
theorem hasMinimalAddComplement_of_modResidues_eventuallyPeriodic
    {m : ℕ} {Xm Y₀ Y₁ : Set ℤ}
    (hm : 0 < m) (hXm : Xm ⊆ Set.Ico 0 (m : ℤ))
    (hY₀_mod : modResidues m Y₀ ⊆ Xm) (hY₁_fin : Y₁.Finite)
    (hdisj : Disjoint (modResidues m Y₁) Xm)
    (hC : ∃ C ⊆ Set.Ico 0 (m : ℤ),
      modResidues m (C + (Xm ∪ Y₁)) = Set.Ico 0 (m : ℤ) ∧
      ∀ c ∈ C, ∃ y ∈ Y₁, ∀ c' ∈ C \ {c}, ∀ x ∈ Xm ∪ Y₁, ¬ (c + y ≡ c' + x [ZMOD m])) :
    HasMinimalAddComplement (eventuallyPeriodicSet m Xm Y₀ Y₁) := by
  -- Step 1: Cover the residual classes `R = [0, m) \ modResidues m (C + Xm)` via `C₀ + Y₁` and
  -- apply Zorn-minimality (`exists_minimal_cover_of_finite`) to obtain `Cstar ⊆ C₀`.
  rcases hC with ⟨C, hC_sub, hC_cov_mod, hC_sep⟩
  let R : Set ℤ := Set.Ico 0 (m : ℤ) \ modResidues m (C + Xm)
  let C₀ : Set ℤ := {z : ℤ | z % (m : ℤ) ∈ C}
  let T : Set ℤ := {z : ℤ | z % (m : ℤ) ∈ R}
  have hcov : T ⊆ C₀ + Y₁ := by
    intro t ht
    have ht_union : t % (m : ℤ) ∈ modResidues m (C + Xm) ∪ modResidues m (C + Y₁) := by
      rw [← modResidues_union, ← Set.add_union, hC_cov_mod]
      exact ht.1
    have ht_CY : t % (m : ℤ) ∈ modResidues m (C + Y₁) := ht_union.resolve_left ht.2
    rcases mem_modResidues_iff.mp ht_CY with ⟨_, _, s, hs, hs_mod⟩
    rcases Set.mem_add.mp hs with ⟨c, hc, y, hy, rfl⟩
    have hty_mod : c ≡ t - y [ZMOD m] := by
      have ht_mod : t ≡ c + y [ZMOD m] := (Int.mod_modEq t (m : ℤ)).symm.trans hs_mod
      simpa [add_sub_cancel_right] using (ht_mod.sub_right y).symm
    have hty_C₀ : t - y ∈ C₀ := by
      change (t - y) % (m : ℤ) ∈ C
      rwa [emod_eq_of_mem_Ico_modEq (hC_sub hc) hty_mod]
    exact Set.mem_add.mpr ⟨t - y, hty_C₀, y, hy, sub_add_cancel t y⟩
  obtain ⟨Cstar, hCstar_sub, hCstar_cov, hCstar_min⟩ :=
    exists_minimal_cover_of_finite hY₁_fin hcov
  -- Step 2: Show `Cstar` contains arbitrarily negative elements in every residue class `c ∈ C`.
  have hCstar_unb : ∀ c ∈ C, ∀ B : ℤ, ∃ z ∈ Cstar, z % (m : ℤ) = c ∧ z ≤ B := by
    intro c hc B
    obtain ⟨yc, hyc, hsep⟩ := hC_sep c hc
    have hrc : (c + yc) % (m : ℤ) ∈ R := by
      refine ⟨emod_mem_Ico hm _, fun hmem ↦ ?_⟩
      rcases mem_modResidues_iff.mp hmem with ⟨_, _, s, hs, hs_mod⟩
      rcases Set.mem_add.mp hs with ⟨c', hc', x, hx, rfl⟩
      have hmod : c + yc ≡ c' + x [ZMOD m] :=
        (Int.mod_modEq (c + yc) (m : ℤ)).symm.trans hs_mod
      by_cases hce : c' = c
      · rw [hce] at hmod
        have hyx : x ≡ yc [ZMOD m] := by
          simpa [add_sub_cancel_left] using (hmod.sub_left c).symm
        have hxY₁ : x ∈ modResidues m Y₁ :=
          mem_modResidues_iff.mpr ⟨(hXm hx).1, (hXm hx).2, yc, hyc, hyx⟩
        exact Set.disjoint_left.mp hdisj hxY₁ hx
      · exact hsep c' ⟨hc', hce⟩ x (Or.inl hx) hmod
    obtain ⟨by1, hby1⟩ := hY₁_fin.bddBelow
    obtain ⟨t, ht_mod, ht_le⟩ := exists_modEq_le hm (c + yc) (B + by1)
    have htT : t ∈ T := by
      change t % (m : ℤ) ∈ R
      rwa [ht_mod.eq]
    obtain ⟨z, hzCstar, y', hy', hzy'⟩ := Set.mem_add.mp (hCstar_cov htT)
    have hzc : z % (m : ℤ) = c := by
      have hzC : z % (m : ℤ) ∈ C := hCstar_sub hzCstar
      by_contra hne
      refine hsep (z % (m : ℤ)) ⟨hzC, hne⟩ y' (Or.inr hy') ?_
      refine ht_mod.symm.trans ?_
      rw [← hzy']
      exact (Int.mod_modEq z (m : ℤ)).symm.add Int.ModEq.rfl
    have hyl : by1 ≤ y' := hby1 hy'
    exact ⟨z, hzCstar, hzc, by omega⟩
  -- Step 3: Verify `Cstar + W = ℤ` (`T` via `Y₁`, and `ℤ \ T` via `mℕ + Xm`).
  refine ⟨Cstar, isMinimalAddComplement_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isAddComplement_iff]
    intro n
    by_cases hnR : n % (m : ℤ) ∈ R
    · obtain ⟨z, hz, y, hy, hzy⟩ := Set.mem_add.mp (hCstar_cov hnR)
      exact ⟨z, hz, y, mem_eventuallyPeriodicSet_iff.mpr (Or.inr (Or.inr hy)), hzy⟩
    · have hn_CX : n % (m : ℤ) ∈ modResidues m (C + Xm) := by
        by_contra hnot
        exact hnR ⟨emod_mem_Ico hm n, hnot⟩
      rcases mem_modResidues_iff.mp hn_CX with ⟨_, _, s, hs, hs_mod⟩
      rcases Set.mem_add.mp hs with ⟨c, hc, x, hx, rfl⟩
      obtain ⟨z, hz, hzc, hzl⟩ := hCstar_unb c hc (n - x)
      have hn_mod : n ≡ c + x [ZMOD m] := (Int.mod_modEq n (m : ℤ)).symm.trans hs_mod
      exact ⟨z, hz, n - z,
        sub_mem_eventuallyPeriodicSet_of_modEq_le hm hx hn_mod hzc hzl, add_sub_cancel z n⟩
  -- Step 4: Verify minimality of `Cstar` by forcing any sub-complement `C' ⊂ Cstar` to cover `T`.
  · intro C' hC' hC'W
    refine hCstar_min C' hC' fun t ht ↦ ?_
    obtain ⟨z, hzC', w, hwW, hzw⟩ := isAddComplement_iff.mp hC'W t
    have hzC : z % (m : ℤ) ∈ C := hCstar_sub (hC'.1 hzC')
    have hz_mod : z ≡ z % (m : ℤ) [ZMOD m] := (Int.mod_modEq z (m : ℤ)).symm
    rcases mem_eventuallyPeriodicSet_iff.mp hwW with ⟨k, x, hx, rfl⟩ | hwY₀ | hwY₁
    · exfalso
      refine ht.2 (mem_modResidues_iff.mpr
        ⟨ht.1.1, ht.1.2, z % (m : ℤ) + x, Set.mem_add.mpr ⟨z % (m : ℤ), hzC, x, hx, rfl⟩, ?_⟩)
      exact (Int.mod_modEq t (m : ℤ)).trans
        (hzw ▸ hz_mod.add (mul_add_modEq (k : ℤ) x))
    · exfalso
      have hx_mem : w % (m : ℤ) ∈ Xm := hY₀_mod (emod_mem_modResidues hm hwY₀)
      refine ht.2 (mem_modResidues_iff.mpr
        ⟨ht.1.1, ht.1.2, z % (m : ℤ) + w % (m : ℤ),
          Set.mem_add.mpr ⟨z % (m : ℤ), hzC, w % (m : ℤ), hx_mem, rfl⟩, ?_⟩)
      exact (Int.mod_modEq t (m : ℤ)).trans
        (hzw ▸ hz_mod.add (Int.mod_modEq w (m : ℤ)).symm)
    · exact Set.mem_add.mpr ⟨z, hzC', w, hwY₁, hzw⟩

end KissSandorYang

/-! ### 3. Positive and negative concrete witnesses -/

section Witnesses

/-- Positive witness: `eventuallyPeriodicSet 2 {0} ∅ {1, 3} = 2ℕ ∪ {1, 3}` admits a minimal
additive complement by the Kiss–Sándor–Yang sufficient modulo-`m` criterion with `C = {0}`. -/
theorem hasMinimalAddComplement_two_nat_union_one_three :
    HasMinimalAddComplement (eventuallyPeriodicSet 2 {0} ∅ {1, 3}) := by
  refine hasMinimalAddComplement_of_modResidues_eventuallyPeriodic (by decide) ?_ ?_ (by simp) ?_ ?_
  · rintro _ rfl
    simp
  · simp
  · rw [Set.disjoint_left]
    rintro _ hi rfl
    rcases mem_modResidues_iff.mp hi with ⟨_, _, y, hy, hmod⟩
    rw [Int.ModEq] at hmod
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> omega
  · refine ⟨{0}, by rintro _ rfl; simp, ?_, ?_⟩
    · apply Set.Subset.antisymm (modResidues_subset_Ico 2 _)
      intro i hi
      rcases Set.mem_Ico.mp hi with ⟨h0, h2⟩
      have hi_cases : i = 0 ∨ i = 1 := by omega
      rcases hi_cases with rfl | rfl
      · exact mem_modResidues_iff.mpr
          ⟨le_rfl, by omega, 0, Set.mem_add.mpr ⟨0, rfl, 0, Or.inl rfl, by omega⟩, Int.ModEq.rfl⟩
      · exact mem_modResidues_iff.mpr
          ⟨by omega, by omega, 1, Set.mem_add.mpr ⟨0, rfl, 1, Or.inr (Or.inl rfl), by omega⟩,
            Int.ModEq.rfl⟩
    · rintro _ rfl
      exact ⟨1, Or.inl rfl, fun _ hc' _ _ ↦ (hc'.2 hc'.1).elim⟩

/-- Negative witness: when `Y₁ = ∅` (with `0 < m`, `Xm ⊆ [0, m)`, `Y₀` finite, and
`modResidues m Y₀ ⊆ Xm`), `eventuallyPeriodicSet m Xm Y₀ ∅` admits no minimal additive
complement by the Kiss–Sándor–Yang necessary modulo-`m` criterion. -/
theorem not_hasMinimalAddComplement_eventuallyPeriodic_empty_Y₁
    {m : ℕ} {Xm Y₀ : Set ℤ}
    (hm : 0 < m) (hXm : Xm ⊆ Set.Ico 0 (m : ℤ))
    (hY₀_fin : Y₀.Finite) (hY₀_mod : modResidues m Y₀ ⊆ Xm) :
    ¬ HasMinimalAddComplement (eventuallyPeriodicSet m Xm Y₀ ∅) := by
  intro hW
  obtain ⟨C, -, hcov, hsep⟩ :=
    exists_modResidues_of_hasMinimalAddComplement_eventuallyPeriodic hm hXm hY₀_fin hY₀_mod
      Set.finite_empty hW
  have h0 : (0 : ℤ) ∈ modResidues m (C + (Xm ∪ ∅)) := by
    rw [hcov]
    exact ⟨le_rfl, Int.natCast_pos.mpr hm⟩
  rcases mem_modResidues_iff.mp h0 with ⟨_, _, s, hs, _⟩
  rcases Set.mem_add.mp hs with ⟨c, hc, _, _, _⟩
  obtain ⟨y, hy, -⟩ := hsep c hc
  exact hy

end Witnesses

end PaperLib.MinimalAddComplement
