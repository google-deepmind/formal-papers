module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Basic.Real.Basic

import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Threshold Matroids, Separable Matroids, and Uniform Asummability

Combinatorial and polyhedral foundations of threshold matroids, separable matroids, and
`ℓ`-uniform asummability on arbitrary ground types, proved completely under standard Lean axioms:

1. **Definitions**: `Matroid.IsThresholdWeight`, `Matroid.IsThreshold`, `Matroid.IsSeparableWeight`,
   `Matroid.IsSeparable`, `Matroid.IsUniformAsummable`, and `Matroid.IsAllUniformAsummable`
   (guarded by `Matroid.RankFinite`, with zero typeclasses on `α`).
2. **Isomorphism & divisibility**: transfer across `Matroid.Iso` / `Matroid.IsIso` and
   `Matroid.IsUniformAsummable.of_dvd`.
3. **Threshold vs separable**: rank-`0` separation and `Matroid.isThreshold_iff_isSeparable`.
4. **Uniform matroids, loop deletion & duality**: `Matroid.isThreshold_unifOn`,
   `Matroid.isThreshold_unif`, `Matroid.isThreshold_freeOn`, `Matroid.isThreshold_delete_loops_iff`,
   `Matroid.isThreshold_dual_iff`, and `Matroid.isSeparable_dual_iff`.
5. **Klivans–Reiner theorem (`Matroid.isThreshold_iff_isAllUniformAsummable`)**: proved over `ℚ`
   via `Matrix.exists_mulVec_le_iff_not_exists_dual` and denominator clearing.
6. **Witnesses**: `unif 2 3`, rank-`0` `unif 0 2`, and `(unif 1 2).sum (unif 1 2)`.

## Main declarations

- `Matroid.IsThresholdWeight`, `Matroid.IsThreshold`, `Matroid.IsSeparableWeight`,
  `Matroid.IsSeparable`, `Matroid.IsUniformAsummable`, `Matroid.IsAllUniformAsummable`.
- `Matroid.IsThreshold.iso`, `Matroid.IsSeparable.iso`, `Matroid.IsUniformAsummable.iso`,
  `Matroid.IsAllUniformAsummable.iso`, `Matroid.IsUniformAsummable.of_dvd`.
- `Matroid.not_isThreshold_of_rank_eq_zero`, `Matroid.IsThreshold.rank_pos`,
  `Matroid.isSeparable_of_rank_eq_zero`, `Matroid.isThreshold_iff_isSeparable`,
  `Matroid.isThreshold_unifOn`, `Matroid.isThreshold_unif`, `Matroid.isThreshold_freeOn`,
  `Matroid.isThreshold_delete_loops_iff`, `Matroid.isThreshold_dual_iff`,
  `Matroid.isSeparable_dual_iff`, `Matroid.isThreshold_iff_isAllUniformAsummable`.

## References

* Ethan Partida, *Shifted and Threshold Matroids*, arXiv:2408.07810 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Set

namespace Matroid

/-! ### Section 1: Canonical Definitions and Basic API -/

section Defs
variable {α : Type*}

/-- A real weight function `w : α → ℝ` is a *threshold weight* for `M` if `M` has finite rank and
`0 < ∑ b ∈ B, w b` characterizes bases among `M.rank`-element subsets of `M.E`. -/
def IsThresholdWeight (M : Matroid α) (w : α → ℝ) : Prop :=
  M.RankFinite ∧ ∀ B : Finset α, (B : Set α) ⊆ M.E → B.card = M.rank →
    (M.IsBase (B : Set α) ↔ 0 < ∑ b ∈ B, w b)

/-- Unfolded definition of `Matroid.IsThresholdWeight`. -/
theorem isThresholdWeight_def (M : Matroid α) (w : α → ℝ) :
    M.IsThresholdWeight w = (M.RankFinite ∧ ∀ B : Finset α, (B : Set α) ⊆ M.E →
      B.card = M.rank → (M.IsBase (B : Set α) ↔ 0 < ∑ b ∈ B, w b)) := by rfl

/-- Equivalence characterization of `Matroid.IsThresholdWeight`. -/
theorem isThresholdWeight_iff {M : Matroid α} {w : α → ℝ} :
    M.IsThresholdWeight w ↔ M.RankFinite ∧ ∀ B : Finset α, (B : Set α) ⊆ M.E →
      B.card = M.rank → (M.IsBase (B : Set α) ↔ 0 < ∑ b ∈ B, w b) := by rfl

/-- Characterization of `Matroid.IsThresholdWeight` when `M` has finite rank. -/
@[simp] theorem isThresholdWeight_iff_of_rankFinite (M : Matroid α) [M.RankFinite] (w : α → ℝ) :
    M.IsThresholdWeight w ↔ ∀ B : Finset α, (B : Set α) ⊆ M.E → B.card = M.rank →
      (M.IsBase (B : Set α) ↔ 0 < ∑ b ∈ B, w b) := by
  rw [isThresholdWeight_iff, and_iff_right ‹M.RankFinite›]

/-- A matroid `M` is *threshold* if it admits a threshold weight function `w : α → ℝ`. -/
def IsThreshold (M : Matroid α) : Prop := ∃ w : α → ℝ, M.IsThresholdWeight w

/-- Unfolded definition of `Matroid.IsThreshold`. -/
theorem isThreshold_def (M : Matroid α) :
    M.IsThreshold = ∃ w : α → ℝ, M.IsThresholdWeight w := by rfl

/-- Equivalence characterization of `Matroid.IsThreshold`. -/
theorem isThreshold_iff {M : Matroid α} :
    M.IsThreshold ↔ ∃ w : α → ℝ, M.IsThresholdWeight w := by rfl

/-- Every threshold matroid has finite rank. -/
theorem rankFinite_of_isThreshold {M : Matroid α} (h : M.IsThreshold) : M.RankFinite := by
  obtain ⟨_, hw, _⟩ := h; exact hw

/-- A real weight function `w : α → ℝ` is a *separable weight* for `M` if `M` has finite rank and
`0 ≤ ∑ b ∈ B, w b` characterizes bases among `M.rank`-element subsets of `M.E`. -/
def IsSeparableWeight (M : Matroid α) (w : α → ℝ) : Prop :=
  M.RankFinite ∧ ∀ B : Finset α, (B : Set α) ⊆ M.E → B.card = M.rank →
    (M.IsBase (B : Set α) ↔ 0 ≤ ∑ b ∈ B, w b)

/-- Unfolded definition of `Matroid.IsSeparableWeight`. -/
theorem isSeparableWeight_def (M : Matroid α) (w : α → ℝ) :
    M.IsSeparableWeight w = (M.RankFinite ∧ ∀ B : Finset α, (B : Set α) ⊆ M.E →
      B.card = M.rank → (M.IsBase (B : Set α) ↔ 0 ≤ ∑ b ∈ B, w b)) := by rfl

/-- Equivalence characterization of `Matroid.IsSeparableWeight`. -/
theorem isSeparableWeight_iff {M : Matroid α} {w : α → ℝ} :
    M.IsSeparableWeight w ↔ M.RankFinite ∧ ∀ B : Finset α, (B : Set α) ⊆ M.E →
      B.card = M.rank → (M.IsBase (B : Set α) ↔ 0 ≤ ∑ b ∈ B, w b) := by rfl

/-- Characterization of `Matroid.IsSeparableWeight` when `M` has finite rank. -/
@[simp] theorem isSeparableWeight_iff_of_rankFinite (M : Matroid α) [M.RankFinite] (w : α → ℝ) :
    M.IsSeparableWeight w ↔ ∀ B : Finset α, (B : Set α) ⊆ M.E → B.card = M.rank →
      (M.IsBase (B : Set α) ↔ 0 ≤ ∑ b ∈ B, w b) := by
  rw [isSeparableWeight_iff, and_iff_right ‹M.RankFinite›]

/-- A matroid `M` is *separable* if it admits a separable weight function `w : α → ℝ`. -/
def IsSeparable (M : Matroid α) : Prop := ∃ w : α → ℝ, M.IsSeparableWeight w

/-- Unfolded definition of `Matroid.IsSeparable`. -/
theorem isSeparable_def (M : Matroid α) :
    M.IsSeparable = ∃ w : α → ℝ, M.IsSeparableWeight w := by rfl

/-- Equivalence characterization of `Matroid.IsSeparable`. -/
theorem isSeparable_iff {M : Matroid α} :
    M.IsSeparable ↔ ∃ w : α → ℝ, M.IsSeparableWeight w := by rfl

/-- Every separable matroid has finite rank. -/
theorem rankFinite_of_isSeparable {M : Matroid α} (h : M.IsSeparable) : M.RankFinite := by
  obtain ⟨_, hw, _⟩ := h; exact hw

/-- A matroid `M` is *`ℓ`-uniform asummable* if `M` has finite rank and no `ℓ` bases of `M` can
have the same multiset sum as `ℓ` non-bases of cardinality `M.rank` in `M.E`. -/
def IsUniformAsummable (M : Matroid α) (ℓ : ℕ) : Prop :=
  M.RankFinite ∧ ∀ (B D : Fin ℓ → Finset α), (∀ r, M.IsBase (B r : Set α)) →
    (∀ r, (D r : Set α) ⊆ M.E ∧ (D r).card = M.rank ∧ ¬ M.IsBase (D r : Set α)) →
    ∑ r, (B r).val ≠ ∑ r, (D r).val

/-- Unfolded definition of `Matroid.IsUniformAsummable`. -/
theorem isUniformAsummable_def (M : Matroid α) (ℓ : ℕ) :
    M.IsUniformAsummable ℓ = (M.RankFinite ∧ ∀ (B D : Fin ℓ → Finset α),
      (∀ r, M.IsBase (B r : Set α)) →
      (∀ r, (D r : Set α) ⊆ M.E ∧ (D r).card = M.rank ∧ ¬ M.IsBase (D r : Set α)) →
      ∑ r, (B r).val ≠ ∑ r, (D r).val) := by rfl

/-- Equivalence characterization of `Matroid.IsUniformAsummable`. -/
theorem isUniformAsummable_iff {M : Matroid α} {ℓ : ℕ} :
    M.IsUniformAsummable ℓ ↔ M.RankFinite ∧ ∀ (B D : Fin ℓ → Finset α),
      (∀ r, M.IsBase (B r : Set α)) →
      (∀ r, (D r : Set α) ⊆ M.E ∧ (D r).card = M.rank ∧ ¬ M.IsBase (D r : Set α)) →
      ∑ r, (B r).val ≠ ∑ r, (D r).val := by rfl

/-- Characterization of `Matroid.IsUniformAsummable` when `M` has finite rank. -/
@[simp] theorem isUniformAsummable_iff_of_rankFinite (M : Matroid α) [M.RankFinite] (ℓ : ℕ) :
    M.IsUniformAsummable ℓ ↔ ∀ (B D : Fin ℓ → Finset α), (∀ r, M.IsBase (B r : Set α)) →
      (∀ r, (D r : Set α) ⊆ M.E ∧ (D r).card = M.rank ∧ ¬ M.IsBase (D r : Set α)) →
      ∑ r, (B r).val ≠ ∑ r, (D r).val := by
  rw [isUniformAsummable_iff, and_iff_right ‹M.RankFinite›]

/-- Every `ℓ`-uniform asummable matroid has finite rank. -/
theorem rankFinite_of_isUniformAsummable {M : Matroid α} {ℓ : ℕ}
    (h : M.IsUniformAsummable ℓ) : M.RankFinite := by exact h.1

/-- A matroid `M` is *uniform asummable* (`IsAllUniformAsummable`) if `M` has finite rank and is
`ℓ`-uniform asummable for every positive integer `ℓ`. -/
def IsAllUniformAsummable (M : Matroid α) : Prop :=
  M.RankFinite ∧ ∀ ℓ : ℕ, 0 < ℓ → M.IsUniformAsummable ℓ

/-- Unfolded definition of `Matroid.IsAllUniformAsummable`. -/
theorem isAllUniformAsummable_def (M : Matroid α) :
    M.IsAllUniformAsummable = (M.RankFinite ∧ ∀ ℓ : ℕ, 0 < ℓ → M.IsUniformAsummable ℓ) := by rfl

/-- Equivalence characterization of `Matroid.IsAllUniformAsummable`. -/
theorem isAllUniformAsummable_iff {M : Matroid α} :
    M.IsAllUniformAsummable ↔ M.RankFinite ∧ ∀ ℓ : ℕ, 0 < ℓ → M.IsUniformAsummable ℓ := by rfl

/-- Characterization of `Matroid.IsAllUniformAsummable` when `M` has finite rank. -/
@[simp] theorem isAllUniformAsummable_iff_of_rankFinite (M : Matroid α) [M.RankFinite] :
    M.IsAllUniformAsummable ↔ ∀ ℓ : ℕ, 0 < ℓ → M.IsUniformAsummable ℓ := by
  rw [isAllUniformAsummable_iff, and_iff_right ‹M.RankFinite›]

/-- Every uniform asummable matroid has finite rank. -/
theorem rankFinite_of_isAllUniformAsummable {M : Matroid α}
    (h : M.IsAllUniformAsummable) : M.RankFinite := by exact h.1

end Defs

/-! ### Section 2: Isomorphism Transfer and Divisibility Monotonicity -/

section IsoAndDvd
variable {α β : Type*} {M : Matroid α} {N : Matroid β}

private lemma iso_rankFinite (e : M.Iso N) (hM : M.RankFinite) : N.RankFinite := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBN : N.IsBase (e.image B) := (e.isBase_image_iff hB.subset_ground).mpr hB
  refine hBN.rankFinite_of_finite ?_
  rw [← encard_lt_top_iff, e.encard_image hB.subset_ground, encard_lt_top_iff]; exact hB.finite

private def isoPullFinset (e : M.Iso N) (S : Finset β) (hS : (S : Set β) ⊆ N.E) : Finset α :=
  S.attach.map ⟨fun (y : {x // x ∈ S}) ↦ (e.toEquiv.symm ⟨y.val, hS y.property⟩).val,
    fun (_ : {x // x ∈ S}) (_ : {x // x ∈ S}) h ↦ Subtype.ext <|
      congrArg (fun z : N.E ↦ z.val) (e.toEquiv.symm.injective (Subtype.ext h))⟩

private lemma isoPullFinset_card (e : M.Iso N) (S : Finset β) (hS : (S : Set β) ⊆ N.E) :
    (isoPullFinset e S hS).card = S.card := by simp [isoPullFinset]

private lemma coe_isoPullFinset (e : M.Iso N) (S : Finset β) (hS : (S : Set β) ⊆ N.E) :
    ((isoPullFinset e S hS : Finset α) : Set α) = e.symm.image (S : Set β) := by
  ext x
  simp only [isoPullFinset, Iso.image_def, Iso.symm_toEquiv, Finset.mem_coe, Finset.mem_map,
    Finset.mem_attach, true_and, mem_image, mem_preimage]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨e.toEquiv.symm ⟨y.val, hS y.property⟩, ⟨⟨y.val, hS y.property⟩,
      y.property, rfl⟩, hy⟩,
    fun ⟨_, ⟨z, hzS, rfl⟩, hz⟩ ↦ ⟨⟨z.val, hzS⟩, hz⟩⟩

private lemma mem_isoPullFinset_iff (e : M.Iso N) (S : Finset β) (hS : (S : Set β) ⊆ N.E)
    {x : α} (hx : x ∈ M.E) :
    x ∈ isoPullFinset e S hS ↔ (e.toEquiv ⟨x, hx⟩).val ∈ S := by
  simp only [isoPullFinset, Finset.mem_map, Finset.mem_attach, true_and]
  refine ⟨fun ⟨y, hyx⟩ ↦ ?_, fun hyS ↦ ⟨⟨(e.toEquiv ⟨x, hx⟩).val, hyS⟩, ?_⟩⟩
  · have heq : e.toEquiv ⟨x, hx⟩ = ⟨y.val, hS y.property⟩ :=
      e.toEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Subtype.ext hyx.symm)
    exact congrArg Subtype.val heq ▸ y.property
  · change (e.toEquiv.symm ⟨(e.toEquiv ⟨x, hx⟩).val, hS hyS⟩).val = x
    rw [show (⟨(e.toEquiv ⟨x, hx⟩).val, hS hyS⟩ : N.E) = e.toEquiv ⟨x, hx⟩ from Subtype.ext rfl,
      Equiv.symm_apply_apply]

private lemma isoPullFinset_sum (e : M.Iso N) (w : α → ℝ) (B : Finset β)
    (hBE : (B : Set β) ⊆ N.E) :
    ∑ a ∈ isoPullFinset e B hBE, w a =
      ∑ b ∈ B, (by classical exact if hb : b ∈ N.E then w (e.toEquiv.symm ⟨b, hb⟩).val else 0) := by
  classical
  let wN : β → ℝ := fun b ↦ if hb : b ∈ N.E then w (e.toEquiv.symm ⟨b, hb⟩).val else 0
  change ∑ a ∈ isoPullFinset e B hBE, w a = ∑ b ∈ B, wN b
  rw [isoPullFinset, Finset.sum_map, ← Finset.sum_attach B wN]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only [wN]; split_ifs with hb; exacts [rfl, (hb (hBE y.property)).elim]

/-- Thresholdness is preserved along bundled matroid isomorphisms. -/
theorem IsThreshold.iso (hM : M.IsThreshold) (e : M.Iso N) : N.IsThreshold := by
  classical
  obtain ⟨w, hrf, hw⟩ := hM
  refine ⟨fun b ↦ if hb : b ∈ N.E then w (e.toEquiv.symm ⟨b, hb⟩).val else 0,
    iso_rankFinite e hrf, fun B hBE hBcard ↦ ?_⟩
  let B' := isoPullFinset e B hBE
  have hB'coe : (B' : Set α) = e.symm.image (B : Set β) := coe_isoPullFinset e B hBE
  rw [← e.symm.isBase_image_iff hBE, ← hB'coe,
    hw B' (hB'coe ▸ e.symm.image_subset_ground _) (by rw [isoPullFinset_card, hBcard, e.rank_eq]),
    isoPullFinset_sum e w B hBE]

/-- Bundled matroid isomorphisms preserve `Matroid.IsThreshold`. -/
theorem Iso.isThreshold_iff (e : M.Iso N) : M.IsThreshold ↔ N.IsThreshold :=
  ⟨fun h ↦ h.iso e, fun h ↦ h.iso e.symm⟩

/-- Isomorphic matroids satisfy `Matroid.IsThreshold` simultaneously. -/
theorem IsIso.isThreshold_iff (h : M.IsIso N) : M.IsThreshold ↔ N.IsThreshold := by
  obtain ⟨e⟩ := h; exact e.isThreshold_iff

/-- Separability is preserved along bundled matroid isomorphisms. -/
theorem IsSeparable.iso (hM : M.IsSeparable) (e : M.Iso N) : N.IsSeparable := by
  classical
  obtain ⟨w, hrf, hw⟩ := hM
  refine ⟨fun b ↦ if hb : b ∈ N.E then w (e.toEquiv.symm ⟨b, hb⟩).val else 0,
    iso_rankFinite e hrf, fun B hBE hBcard ↦ ?_⟩
  let B' := isoPullFinset e B hBE
  have hB'coe : (B' : Set α) = e.symm.image (B : Set β) := coe_isoPullFinset e B hBE
  rw [← e.symm.isBase_image_iff hBE, ← hB'coe,
    hw B' (hB'coe ▸ e.symm.image_subset_ground _) (by rw [isoPullFinset_card, hBcard, e.rank_eq]),
    isoPullFinset_sum e w B hBE]

/-- Bundled matroid isomorphisms preserve `Matroid.IsSeparable`. -/
theorem Iso.isSeparable_iff (e : M.Iso N) : M.IsSeparable ↔ N.IsSeparable :=
  ⟨fun h ↦ h.iso e, fun h ↦ h.iso e.symm⟩

/-- Isomorphic matroids satisfy `Matroid.IsSeparable` simultaneously. -/
theorem IsIso.isSeparable_iff (h : M.IsIso N) : M.IsSeparable ↔ N.IsSeparable := by
  obtain ⟨e⟩ := h; exact e.isSeparable_iff

private lemma count_finset_val_ite {γ : Type*} [DecidableEq γ] (s : Finset γ) (x : γ) :
    s.val.count x = if x ∈ s then 1 else 0 := by
  split_ifs with h
  · exact Multiset.count_eq_one_of_mem s.nodup h
  · exact Multiset.count_eq_zero.mpr (by simpa using h)

/-- `ℓ`-uniform asummability is preserved along bundled matroid isomorphisms. -/
theorem IsUniformAsummable.iso {ℓ : ℕ} (hM : M.IsUniformAsummable ℓ) (e : M.Iso N) :
    N.IsUniformAsummable ℓ := by
  classical
  obtain ⟨hrf, hasum⟩ := hM
  refine ⟨iso_rankFinite e hrf, fun B D hB hD heq ↦ ?_⟩
  let B' : Fin ℓ → Finset α := fun r ↦ isoPullFinset e (B r) (hB r).subset_ground
  let D' : Fin ℓ → Finset α := fun r ↦ isoPullFinset e (D r) (hD r).1
  have hB' : ∀ r, M.IsBase (B' r : Set α) := fun r ↦ by
    rw [coe_isoPullFinset, e.symm.isBase_image_iff (hB r).subset_ground]; exact hB r
  have hD' : ∀ r, (D' r : Set α) ⊆ M.E ∧ (D' r).card = M.rank ∧ ¬ M.IsBase (D' r : Set α) :=
    fun r ↦ ⟨coe_isoPullFinset e (D r) (hD r).1 ▸ e.symm.image_subset_ground _,
      by rw [isoPullFinset_card, (hD r).2.1, e.rank_eq],
      by rw [coe_isoPullFinset, e.symm.isBase_image_iff (hD r).1]; exact (hD r).2.2⟩
  refine hasum B' D' hB' hD' ?_
  rw [Multiset.ext]; intro x; rw [Multiset.count_sum', Multiset.count_sum']
  by_cases hx : x ∈ M.E
  · let y : β := (e.toEquiv ⟨x, hx⟩).val
    have hcnt := congrArg (fun m : Multiset β ↦ m.count y) heq
    rw [Multiset.count_sum', Multiset.count_sum'] at hcnt
    have hL : ∀ r, (B' r).val.count x = (B r).val.count y := fun r ↦ by
      rw [count_finset_val_ite, count_finset_val_ite]
      simp only [B', mem_isoPullFinset_iff e (B r) (hB r).subset_ground hx, y]
    have hR : ∀ r, (D' r).val.count x = (D r).val.count y := fun r ↦ by
      rw [count_finset_val_ite, count_finset_val_ite]
      simp only [D', mem_isoPullFinset_iff e (D r) (hD r).1 hx, y]
    simp_rw [hL, hR]; exact hcnt
  · have hL : ∀ r, (B' r).val.count x = 0 := fun r ↦
      Multiset.count_eq_zero.mpr fun hmem ↦ hx ((hB' r).subset_ground hmem)
    have hR : ∀ r, (D' r).val.count x = 0 := fun r ↦
      Multiset.count_eq_zero.mpr fun hmem ↦ hx ((hD' r).1 hmem)
    simp [hL, hR]

/-- Bundled matroid isomorphisms preserve `Matroid.IsUniformAsummable`. -/
theorem Iso.isUniformAsummable_iff (e : M.Iso N) {ℓ : ℕ} :
    M.IsUniformAsummable ℓ ↔ N.IsUniformAsummable ℓ :=
  ⟨fun h ↦ h.iso e, fun h ↦ h.iso e.symm⟩

/-- Isomorphic matroids satisfy `Matroid.IsUniformAsummable` simultaneously. -/
theorem IsIso.isUniformAsummable_iff (h : M.IsIso N) {ℓ : ℕ} :
    M.IsUniformAsummable ℓ ↔ N.IsUniformAsummable ℓ := by
  obtain ⟨e⟩ := h; exact e.isUniformAsummable_iff

/-- Uniform asummability across all `ℓ ≥ 1` is preserved along bundled matroid isomorphisms. -/
theorem IsAllUniformAsummable.iso (hM : M.IsAllUniformAsummable) (e : M.Iso N) :
    N.IsAllUniformAsummable :=
  ⟨iso_rankFinite e hM.1, fun _ hℓ ↦ (hM.2 _ hℓ).iso e⟩

/-- Bundled matroid isomorphisms preserve `Matroid.IsAllUniformAsummable`. -/
theorem Iso.isAllUniformAsummable_iff (e : M.Iso N) :
    M.IsAllUniformAsummable ↔ N.IsAllUniformAsummable :=
  ⟨fun h ↦ h.iso e, fun h ↦ h.iso e.symm⟩

/-- Isomorphic matroids satisfy `Matroid.IsAllUniformAsummable` simultaneously. -/
theorem IsIso.isAllUniformAsummable_iff (h : M.IsIso N) :
    M.IsAllUniformAsummable ↔ N.IsAllUniformAsummable := by
  obtain ⟨e⟩ := h; exact e.isAllUniformAsummable_iff

/-- **Divisibility monotonicity of uniform asummability**: if `0 < d`, `d ∣ ℓ`, and `M` is
`ℓ`-uniform asummable, then `M` is `d`-uniform asummable. -/
theorem IsUniformAsummable.of_dvd {d ℓ : ℕ} (hd : 0 < d) (hdvd : d ∣ ℓ)
    (h : M.IsUniformAsummable ℓ) : M.IsUniformAsummable d := by
  obtain ⟨q, rfl⟩ := hdvd
  refine ⟨h.1, fun B D hB hD heq ↦ ?_⟩
  let idx : Fin (d * q) → Fin d := fun i ↦ ⟨i.val % d, Nat.mod_lt i.val hd⟩
  have hsum_eq : ∀ F : Fin d → Finset α,
      ∑ i : Fin (d * q), (F (idx i)).val = q • ∑ r : Fin d, (F r).val := fun F ↦ by
    let eqv : Fin q × Fin d ≃ Fin (d * q) :=
      { toFun := fun ⟨j, r⟩ ↦ ⟨d * j.val + r.val, by
          calc
            d * j.val + r.val < d * j.val + d := by omega
            _ = d * (j.val + 1) := by ring
            _ ≤ d * q := Nat.mul_le_mul_left d j.isLt⟩
        invFun := fun i ↦ (⟨i.val / d, Nat.div_lt_of_lt_mul i.isLt⟩, idx i)
        left_inv := fun ⟨j, r⟩ ↦ Prod.ext
          (Fin.ext (by simp [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt]))
          (Fin.ext (by simp [idx, Nat.mod_eq_of_lt r.isLt]))
        right_inv := fun i ↦ Fin.ext (Nat.div_add_mod i.val d) }
    rw [← Equiv.sum_comp eqv (fun i ↦ (F (idx i)).val), Fintype.sum_prod_type]
    have hinner : ∀ j : Fin q, ∀ r : Fin d, idx (eqv (j, r)) = r := fun j r ↦
      Fin.ext (by simp [eqv, idx, Nat.mod_eq_of_lt r.isLt])
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact h.2 (fun i ↦ B (idx i)) (fun i ↦ D (idx i)) (fun i ↦ hB (idx i)) (fun i ↦ hD (idx i))
    (by rw [hsum_eq B, hsum_eq D, heq])

end IsoAndDvd

/-! ### Section 3: Positive-Rank Equivalence of Threshold and Separable Matroids -/

section ThresholdVsSeparable

variable {α : Type*} {M : Matroid α}

private lemma isBase_empty_of_rank_eq_zero [M.RankFinite] (h0 : M.rank = 0) :
    M.IsBase (∅ : Set α) := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hcard : B.ncard = 0 := by rw [hB.ncard_eq_rank, h0]
  rwa [(Set.ncard_eq_zero hB.finite).mp hcard] at hB

/-- No matroid of rank `0` is threshold under the strict inequality convention `0 < w(B)`. -/
theorem not_isThreshold_of_rank_eq_zero (h0 : M.rank = 0) : ¬ M.IsThreshold := by
  rintro ⟨w, hrf, hw⟩
  have : M.RankFinite := hrf
  have hpos := (hw ∅ (by simp) (by simp [h0])).mp (by simpa using isBase_empty_of_rank_eq_zero h0)
  simp at hpos

/-- Every threshold matroid has strictly positive rank. -/
theorem IsThreshold.rank_pos (h : M.IsThreshold) : 0 < M.rank :=
  Nat.pos_of_ne_zero fun h0 ↦ not_isThreshold_of_rank_eq_zero h0 h

/-- Every finite-rank matroid of rank `0` is separable (witnessed by `w = 0`). -/
theorem isSeparable_of_rank_eq_zero [M.RankFinite] (h0 : M.rank = 0) : M.IsSeparable := by
  refine ⟨0, ‹M.RankFinite›, fun B _ hBcard ↦ ?_⟩
  rw [h0, Finset.card_eq_zero] at hBcard; subst hBcard; simp [isBase_empty_of_rank_eq_zero h0]

/-- Every finite-rank matroid of rank `0` is vacuously `ℓ`-uniform asummable for all `ℓ ≥ 1`. -/
theorem isAllUniformAsummable_of_rank_eq_zero [M.RankFinite] (h0 : M.rank = 0) :
    M.IsAllUniformAsummable := by
  refine ⟨‹M.RankFinite›, fun ℓ hℓ ↦ ⟨‹M.RankFinite›, fun B D _ hD _ ↦ ?_⟩⟩
  let r₀ : Fin ℓ := ⟨0, hℓ⟩
  have hempty : D r₀ = ∅ := Finset.card_eq_zero.mp ((hD r₀).2.1.trans h0)
  exact ((hD r₀).2.2 (by simpa [hempty] using isBase_empty_of_rank_eq_zero h0)).elim

/-- **Equivalence of threshold and separable matroids for positive rank**: a finite matroid `M`
with `0 < M.rank` is threshold if and only if it is separable. -/
theorem isThreshold_iff_isSeparable [M.Finite] (hk : 0 < M.rank) :
    M.IsThreshold ↔ M.IsSeparable := by
  classical
  let E_fin : Finset α := M.ground_finite.toFinset
  let S_k : Finset (Finset α) := E_fin.powersetCard M.rank
  have hmem_Sk : ∀ B : Finset α, B ∈ S_k ↔ (B : Set α) ⊆ M.E ∧ B.card = M.rank := fun B ↦ by
    rw [Finset.mem_powersetCard, ← Finset.coe_subset, Finite.coe_toFinset]
  have hk_real : (0 : ℝ) < (M.rank : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · rintro ⟨w, _, hw⟩
    let Bases : Finset (Finset α) := S_k.filter fun B ↦ M.IsBase (B : Set α)
    have hBases_ne : Bases.Nonempty := by
      obtain ⟨B₀, hB₀⟩ := M.exists_isBase
      have hB₀fin : B₀.Finite := M.ground_finite.subset hB₀.subset_ground
      refine ⟨hB₀fin.toFinset, Finset.mem_filter.mpr ⟨(hmem_Sk _).mpr ?_, ?_⟩⟩
      · rw [Finite.coe_toFinset, ← Set.ncard_coe_finset, Finite.coe_toFinset]
        exact ⟨hB₀.subset_ground, hB₀.ncard_eq_rank⟩
      · rwa [Finite.coe_toFinset]
    let vals : Finset ℝ := Bases.image fun B ↦ ∑ b ∈ B, w b
    let m : ℝ := vals.min' (hBases_ne.image _)
    have hm_pos : 0 < m := by
      obtain ⟨B, hB, hBm⟩ := Finset.mem_image.mp (vals.min'_mem (hBases_ne.image _))
      have hB_mem := Finset.mem_filter.mp hB
      have hB_sk := (hmem_Sk B).mp hB_mem.1
      linarith [(hw B hB_sk.1 hB_sk.2).mp hB_mem.2, show ∑ b ∈ B, w b = m from hBm]
    let ε : ℝ := m / (2 * (M.rank : ℝ))
    refine ⟨fun e ↦ w e - ε, inferInstance, fun B hBE hBcard ↦ ?_⟩
    have hsum : ∑ b ∈ B, (w b - ε) = (∑ b ∈ B, w b) - m / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hBcard]
      dsimp only [ε]; field_simp [hk_real.ne']
    rw [hsum]
    refine ⟨fun hB ↦ ?_, fun hge ↦ (hw B hBE hBcard).mpr (by linarith)⟩
    have hB_in : B ∈ Bases := Finset.mem_filter.mpr ⟨(hmem_Sk B).mpr ⟨hBE, hBcard⟩, hB⟩
    linarith [vals.min'_le _ (Finset.mem_image_of_mem _ hB_in)]
  · rintro ⟨w, _, hw⟩
    let NonBases : Finset (Finset α) := S_k.filter fun D ↦ ¬ M.IsBase (D : Set α)
    by_cases hNB : NonBases.Nonempty
    · let vals : Finset ℝ := NonBases.image fun D ↦ -∑ b ∈ D, w b
      let m : ℝ := vals.min' (hNB.image _)
      have hm_pos : 0 < m := by
        obtain ⟨D, hD, hDm⟩ := Finset.mem_image.mp (vals.min'_mem (hNB.image _))
        have hD_mem := Finset.mem_filter.mp hD
        have hD_sk := (hmem_Sk D).mp hD_mem.1
        linarith [lt_of_not_ge ((hw D hD_sk.1 hD_sk.2).not.mp hD_mem.2),
          show -∑ b ∈ D, w b = m from hDm]
      let δ : ℝ := m / (2 * (M.rank : ℝ))
      refine ⟨fun e ↦ w e + δ, inferInstance, fun B hBE hBcard ↦ ?_⟩
      have hsum : ∑ b ∈ B, (w b + δ) = (∑ b ∈ B, w b) + m / 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hBcard]
        dsimp only [δ]; field_simp [hk_real.ne']
      rw [hsum]
      refine ⟨fun hB ↦ by linarith [(hw B hBE hBcard).mp hB], fun hpos ↦ ?_⟩
      by_contra hnot
      have hB_in : B ∈ NonBases := Finset.mem_filter.mpr ⟨(hmem_Sk B).mpr ⟨hBE, hBcard⟩, hnot⟩
      linarith [vals.min'_le _ (Finset.mem_image_of_mem _ hB_in)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hNB
      refine ⟨fun _ ↦ 1, inferInstance, fun B hBE hBcard ↦ ?_⟩
      have hBase : M.IsBase (B : Set α) := by
        by_contra hnot
        have hB_in : B ∈ NonBases := Finset.mem_filter.mpr ⟨(hmem_Sk B).mpr ⟨hBE, hBcard⟩, hnot⟩
        rw [hNB] at hB_in; exact Finset.notMem_empty B hB_in
      have hsum : ∑ _b ∈ B, (1 : ℝ) = (M.rank : ℝ) := by simp [hBcard]
      rw [hsum]; exact iff_of_true hBase hk_real

end ThresholdVsSeparable

/-! ### Section 4: Uniform Matroids, Loop Deletion, and Matroid Duality -/

section UniformLoopsAndDuality
variable {α : Type*}

/-- Every uniform matroid `unifOn E k` on a finite ground set `E` with `0 < k ≤ E.ncard` is
threshold. -/
theorem isThreshold_unifOn {E : Set α} (hE : E.Finite) {k : ℕ} (hk : 0 < k)
    (hke : k ≤ E.ncard) : (unifOn E k).IsThreshold := by
  have hrank : (unifOn E k).rank = k := by
    rw [← rk_ground, unifOn_ground, unifOn_rk_eq hE k E, inter_self, Nat.min_eq_right hke]
  have hk_enc : (k : ℕ∞) ≤ E.encard := hE.cast_ncard_eq ▸ Nat.cast_le.mpr hke
  refine ⟨fun _ ↦ 1, inferInstance, fun B hBE hBcard ↦ ?_⟩
  rw [unifOn_ground] at hBE; rw [hrank] at hBcard
  rw [unifOn_isBase_iff_of_le hk_enc, Set.encard_coe_eq_coe_finsetCard, hBcard]
  have hsum : ∑ _b ∈ B, (1 : ℝ) = (k : ℝ) := by simp [hBcard]
  rw [hsum]; exact iff_of_true ⟨hBE, rfl⟩ (Nat.cast_pos.mpr hk)

/-- Every canonical uniform matroid `unif k n` with `0 < k ≤ n` is threshold. -/
theorem isThreshold_unif {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) : (unif k n).IsThreshold := by
  rw [unif_def]; exact isThreshold_unifOn finite_univ hk (by simpa using hkn)

/-- Every free matroid `freeOn E` on a nonempty finite ground set `E` is threshold. -/
theorem isThreshold_freeOn {E : Set α} (hE : E.Finite) (hne : E.Nonempty) :
    (freeOn E).IsThreshold := by
  have heq : unifOn E E.ncard = freeOn E := unifOn_eq_freeOn (by rw [← hE.cast_ncard_eq])
  exact heq ▸ isThreshold_unifOn hE ((Set.ncard_pos hE).mpr hne) le_rfl

private lemma delete_loops_isBase_iff {M : Matroid α} {L B : Set α}
    (hL : ∀ e ∈ L, M.IsLoop e) : (M ＼ L).IsBase B ↔ M.IsBase B := by
  rw [delete_isBase_iff]
  refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
  · rw [isBase_iff_maximal_indep, maximal_subset_iff]
    refine ⟨hB.indep, fun I hI hBI ↦ hB.eq_of_subset_indep hI hBI (subset_sdiff.mpr
      ⟨hI.subset_ground, disjoint_left.mpr fun e heI heL ↦ (hL e heL).not_indep_of_mem heI hI⟩)⟩
  · refine hB.indep.isBasis_of_subset_of_subset_closure (subset_sdiff.mpr ⟨hB.subset_ground,
      disjoint_left.mpr fun e heB heL ↦ (hL e heL).not_indep_of_mem heB hB.indep⟩) ?_
    rw [hB.closure_eq]; exact sdiff_subset

private lemma delete_loops_rank_eq {M : Matroid α} {L : Set α}
    (hL : ∀ e ∈ L, M.IsLoop e) : (M ＼ L).rank = M.rank := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  rw [← ((delete_loops_isBase_iff hL).mpr hB).ncard_eq_rank, hB.ncard_eq_rank]

/-- **Loop deletion invariance**: for any finite matroid `M` and set `L` consisting of loops of
`M`, `(M ＼ L).IsThreshold ↔ M.IsThreshold`. -/
theorem isThreshold_delete_loops_iff {M : Matroid α} [M.Finite] {L : Set α}
    (hL : ∀ e ∈ L, M.IsLoop e) : (M ＼ L).IsThreshold ↔ M.IsThreshold := by
  classical
  have hrk : (M ＼ L).rank = M.rank := delete_loops_rank_eq hL
  constructor
  · rintro ⟨w, _, hw⟩
    let E_diff : Finset α := (M ＼ L).ground_finite.toFinset
    let C : ℝ := (∑ x ∈ E_diff, |w x|) + 1
    let w' : α → ℝ := fun x ↦ if x ∈ L then -C else w x
    refine ⟨w', inferInstance, fun B hBE hBcard ↦ ?_⟩
    by_cases hBL : Disjoint (B : Set α) L
    · have hBsub : (B : Set α) ⊆ (M ＼ L).E := delete_ground M L ▸ subset_sdiff.mpr ⟨hBE, hBL⟩
      have hsum : ∑ b ∈ B, w' b = ∑ b ∈ B, w b := Finset.sum_congr rfl fun b hb ↦
        ite_eq_right_iff.mpr fun hbL ↦ (disjoint_left.mp hBL hb hbL).elim
      rw [← delete_loops_isBase_iff hL, hw B hBsub (hBcard.trans hrk.symm), hsum]
    · rw [Set.not_disjoint_iff] at hBL; obtain ⟨e₀, he₀B, he₀L⟩ := hBL
      have hnotBase : ¬ M.IsBase (B : Set α) := fun hB ↦
        (hL e₀ he₀L).not_indep_of_mem he₀B hB.indep
      have hsum_neg : ∑ b ∈ B, w' b < 0 := by
        let B₁ := B.filter (· ∈ L); let B₂ := B.filter (· ∉ L)
        have hsplit : ∑ b ∈ B, w' b = (∑ b ∈ B₁, w' b) + (∑ b ∈ B₂, w' b) :=
          (Finset.sum_filter_add_sum_filter_not B (· ∈ L) w').symm
        have hB₁_card : 1 ≤ B₁.card := Finset.one_le_card.mpr
          ⟨e₀, Finset.mem_filter.mpr ⟨he₀B, he₀L⟩⟩
        have hC_pos : 0 < C := by
          have : 0 ≤ ∑ x ∈ E_diff, |w x| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          linarith [show C = (∑ x ∈ E_diff, |w x|) + 1 from rfl]
        have hB₁_le : ∑ b ∈ B₁, w' b ≤ -C := by
          have heq1 : ∑ b ∈ B₁, w' b = ∑ _b ∈ B₁, (-C) := Finset.sum_congr rfl fun b hb ↦
            ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mp hb).2).elim
          rw [heq1, Finset.sum_const, nsmul_eq_mul]
          nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hB₁_card]
        have hB₂_sub : B₂ ⊆ E_diff := fun b hb ↦ by
          have hb_mem := Finset.mem_filter.mp hb
          rw [Finite.mem_toFinset, delete_ground]; exact ⟨hBE hb_mem.1, hb_mem.2⟩
        have hB₂_le : ∑ b ∈ B₂, w' b ≤ ∑ x ∈ E_diff, |w x| := calc
          ∑ b ∈ B₂, w' b = ∑ b ∈ B₂, w b := Finset.sum_congr rfl fun b hb ↦
            ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp hb).2 h).elim
          _ ≤ ∑ b ∈ B₂, |w b| := Finset.sum_le_sum fun b _ ↦ le_abs_self (w b)
          _ ≤ ∑ x ∈ E_diff, |w x| :=
            Finset.sum_le_sum_of_subset_of_nonneg hB₂_sub fun _ _ _ ↦ abs_nonneg _
        linarith [show C = (∑ x ∈ E_diff, |w x|) + 1 from rfl]
      exact iff_of_false hnotBase (not_lt_of_ge hsum_neg.le)
  · rintro ⟨w, _, hw⟩
    refine ⟨w, inferInstance, fun B hBE hBcard ↦ ?_⟩
    rw [delete_ground] at hBE; rw [delete_loops_isBase_iff hL]
    exact hw B (hBE.trans sdiff_subset) (hBcard.trans hrk)

private lemma isThreshold_dual_of_isThreshold {M : Matroid α} [M.Finite]
    (hkd : 0 < M✶.rank) (h : M.IsThreshold) : M✶.IsThreshold := by
  classical
  obtain ⟨w, _, hw⟩ := h
  let E_fin : Finset α := M.ground_finite.toFinset
  let W : ℝ := ∑ e ∈ E_fin, w e
  let wd : α → ℝ := fun x ↦ W / (M✶.rank : ℝ) - w x
  have hkd_ne : (M✶.rank : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkd.ne'
  refine ⟨wd, inferInstance, fun Bd hBdE hBdcard ↦ ?_⟩
  rw [dual_ground] at hBdE
  have hBd_sub : Bd ⊆ E_fin := by rw [← Finset.coe_subset, Finite.coe_toFinset]; exact hBdE
  let B : Finset α := E_fin \ Bd
  have hB_coe : (B : Set α) = M.E \ (Bd : Set α) := by rw [Finset.coe_sdiff, Finite.coe_toFinset]
  have hBcard : B.card = M.rank := by
    have hEcard : E_fin.card = M.E.ncard := by rw [← Set.ncard_coe_finset, Finite.coe_toFinset]
    have := M.rank_add_dual_rank; rw [Finset.card_sdiff_of_subset hBd_sub, hEcard, hBdcard]; omega
  have hsum : ∑ x ∈ Bd, wd x = ∑ x ∈ B, w x := by
    dsimp only [wd]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hBdcard,
      mul_div_cancel₀ W hkd_ne, ← Finset.sum_sdiff_eq_sub hBd_sub]
  rw [dual_isBase_iff hBdE, ← hB_coe, hw B (hB_coe ▸ sdiff_subset) hBcard, hsum]

/-- **Duality for threshold matroids**: if `M` is a finite matroid with `0 < M.rank` and
`0 < M✶.rank`, then `M✶.IsThreshold ↔ M.IsThreshold`. -/
theorem isThreshold_dual_iff {M : Matroid α} [M.Finite] (hk : 0 < M.rank)
    (hkd : 0 < M✶.rank) : M✶.IsThreshold ↔ M.IsThreshold :=
  ⟨fun hd ↦ by simpa [dual_dual] using
      isThreshold_dual_of_isThreshold (by simpa [dual_dual] using hk) hd,
    isThreshold_dual_of_isThreshold hkd⟩

private lemma isSeparable_of_dual_rank_eq_zero {M : Matroid α} [M.Finite]
    (h0 : M✶.rank = 0) : M.IsSeparable := by
  have hbaseE : M.IsBase M.E := by
    have h0d : M✶.IsBase (∅ : Set α) := isBase_empty_of_rank_eq_zero h0
    rwa [dual_isBase_iff (empty_subset _), sdiff_empty] at h0d
  have hrank : M.rank = M.E.ncard := by have := M.rank_add_dual_rank; omega
  refine ⟨0, inferInstance, fun B hBE hBcard ↦ ?_⟩
  have hBncard : (B : Set α).ncard = M.E.ncard := by rw [Set.ncard_coe_finset, hBcard, hrank]
  simp [Set.eq_of_subset_of_ncard_le hBE hBncard.ge M.ground_finite, hbaseE]

/-- **Unconditional duality for separable matroids**: for every finite matroid `M`,
`M✶.IsSeparable ↔ M.IsSeparable`. -/
theorem isSeparable_dual_iff {M : Matroid α} [M.Finite] : M✶.IsSeparable ↔ M.IsSeparable := by
  rcases Nat.eq_zero_or_pos M.rank with h0 | hk
  · exact iff_of_true (isSeparable_of_dual_rank_eq_zero (by simpa [dual_dual] using h0))
      (isSeparable_of_rank_eq_zero h0)
  · rcases Nat.eq_zero_or_pos M✶.rank with h0d | hkd
    · exact iff_of_true (isSeparable_of_rank_eq_zero h0d) (isSeparable_of_dual_rank_eq_zero h0d)
    · rw [← isThreshold_iff_isSeparable hkd, ← isThreshold_iff_isSeparable hk,
        isThreshold_dual_iff hk hkd]

end UniformLoopsAndDuality

/-! ### Section 5: Klivans–Reiner Characterization via Uniform Asummability -/

section KlivansReiner
open scoped Matrix
variable {α : Type*}

private lemma sum_sum_eq_multiset_map_sum {ι : Type*} (s : Finset ι)
    (F : ι → Finset α) (w : α → ℝ) :
    ∑ r ∈ s, ∑ b ∈ F r, w b = ((∑ r ∈ s, (F r).val).map w).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Multiset.map_add, Multiset.sum_add, ih]; rfl

/-- Every threshold matroid is `ℓ`-uniform asummable for every `ℓ ≥ 1`. -/
theorem IsThreshold.isUniformAsummable {M : Matroid α} (hM : M.IsThreshold) {ℓ : ℕ}
    (hℓ : 0 < ℓ) : M.IsUniformAsummable ℓ := by
  obtain ⟨w, hrf, hw⟩ := hM
  refine ⟨hrf, fun B D hB hD heq ↦ ?_⟩
  have hB_pos : ∀ r : Fin ℓ, 0 < ∑ b ∈ B r, w b := fun r ↦
    (hw (B r) (hB r).subset_ground (by rw [← Set.ncard_coe_finset, (hB r).ncard_eq_rank])).mp (hB r)
  have hD_nonpos : ∀ r : Fin ℓ, ∑ b ∈ D r, w b ≤ 0 := fun r ↦
    le_of_not_gt ((hw (D r) (hD r).1 (hD r).2.1).not.mp (hD r).2.2)
  have hsumB_pos : 0 < ∑ r : Fin ℓ, ∑ b ∈ B r, w b := Finset.sum_pos (fun r _ ↦ hB_pos r)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hℓ))
  have hsumD_le : ∑ r : Fin ℓ, ∑ b ∈ D r, w b ≤ 0 := Finset.sum_nonpos fun r _ ↦ hD_nonpos r
  have hsum_eq : ∑ r : Fin ℓ, ∑ b ∈ B r, w b = ∑ r : Fin ℓ, ∑ b ∈ D r, w b := by
    rw [sum_sum_eq_multiset_map_sum, sum_sum_eq_multiset_map_sum, heq]
  linarith

/-- Every threshold matroid is uniform asummable across all `ℓ ≥ 1`. -/
theorem IsThreshold.isAllUniformAsummable {M : Matroid α} (hM : M.IsThreshold) :
    M.IsAllUniformAsummable :=
  ⟨rankFinite_of_isThreshold hM, fun _ hℓ ↦ hM.isUniformAsummable hℓ⟩

private lemma exists_fin_family_of_sum_finset {ι : Type*} (s : Finset ι)
    (c : ι → ℕ) (f : ι → Finset α) :
    ∃ g : Fin (∑ i ∈ s, c i) → Finset α,
      (∀ r, ∃ i ∈ s, g r = f i) ∧ ∑ r, (g r).val = ∑ i ∈ s, c i • (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Fin.elim0, fun r ↦ Fin.elim0 (r.cast (by simp)), by simp⟩
  | @insert a s has ih =>
    obtain ⟨g₀, hg₀_mem, hg₀_sum⟩ := ih
    let g_add : Fin (c a + ∑ i ∈ s, c i) → Finset α := Fin.addCases (fun _ ↦ f a) g₀
    have hsum_ins : ∑ i ∈ insert a s, c i = c a + ∑ i ∈ s, c i := Finset.sum_insert has
    refine ⟨fun r ↦ g_add (r.cast hsum_ins), fun r ↦ ?_, ?_⟩
    · refine Fin.addCases (m := c a) (n := ∑ i ∈ s, c i)
        (motive := fun p ↦ ∃ i ∈ insert a s, Fin.addCases (fun _ ↦ f a) g₀ p = f i)
        (fun _ ↦ ⟨a, Finset.mem_insert_self a s, by simp⟩) (fun j ↦ ?_) (r.cast hsum_ins)
      obtain ⟨i, hi, hgi⟩ := hg₀_mem j
      exact ⟨i, Finset.mem_insert_of_mem hi, by simpa using hgi⟩
    · have hcast : ∑ r : Fin (∑ i ∈ insert a s, c i), (g_add (r.cast hsum_ins)).val =
          ∑ p : Fin (c a + ∑ i ∈ s, c i), (g_add p).val :=
        Fintype.sum_equiv (Fin.castOrderIso hsum_ins).toEquiv _ _ fun _ ↦ rfl
      rw [hcast, Fin.sum_univ_add]
      simp only [g_add, Fin.addCases_left, Fin.addCases_right, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, hg₀_sum, Finset.sum_insert has]

private lemma exists_fin_family_of_sum_eq {ι : Type*} [Fintype ι]
    (c : ι → ℕ) (f : ι → Finset α) {ℓ : ℕ} (hℓ : ∑ i : ι, c i = ℓ) :
    ∃ g : Fin ℓ → Finset α,
      (∀ r : Fin ℓ, ∃ i : ι, g r = f i) ∧ ∑ r : Fin ℓ, (g r).val = ∑ i : ι, c i • (f i).val := by
  obtain ⟨g₀, hg₀_mem, hg₀_sum⟩ := exists_fin_family_of_sum_finset (Finset.univ : Finset ι) c f
  refine ⟨fun r ↦ g₀ (r.cast hℓ.symm), fun r ↦ ?_, ?_⟩
  · obtain ⟨i, _, hi⟩ := hg₀_mem (r.cast hℓ.symm); exact ⟨i, hi⟩
  · rw [← hg₀_sum]; exact Fintype.sum_equiv (Fin.castOrderIso hℓ.symm).toEquiv _ _ fun _ ↦ rfl

private lemma sum_col_ite_eq {E_fin S : Finset α} [DecidableEq α] (hS : S ⊆ E_fin)
    (f : {e // e ∈ E_fin} → ℚ) :
    ∑ e : {e // e ∈ E_fin}, (if e.val ∈ S then f e else 0) =
      ∑ a ∈ S, (if ha : a ∈ E_fin then f ⟨a, ha⟩ else 0) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun e _ ↦ e.val) (fun e he ↦ (Finset.mem_filter.mp he).2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, hS ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
    (fun e _ ↦ by simp [e.property])

/-- **Klivans–Reiner characterization of threshold matroids**: a finite matroid `M` of positive
rank `0 < M.rank` is threshold if and only if it is `ℓ`-uniform asummable for every `ℓ ≥ 1`. -/
theorem isThreshold_iff_isAllUniformAsummable {M : Matroid α} [M.Finite]
    (hk : 0 < M.rank) : M.IsThreshold ↔ M.IsAllUniformAsummable := by
  refine ⟨IsThreshold.isAllUniformAsummable, fun hAll ↦ ?_⟩
  classical
  let E_fin : Finset α := M.ground_finite.toFinset
  let S_k : Finset (Finset α) := E_fin.powersetCard M.rank
  have hmem_Sk : ∀ S : Finset α, S ∈ S_k ↔ (S : Set α) ⊆ M.E ∧ S.card = M.rank := fun S ↦ by
    rw [Finset.mem_powersetCard, ← Finset.coe_subset, Finite.coe_toFinset]
  let BasesFin : Finset (Finset α) := S_k.filter fun B ↦ M.IsBase (B : Set α)
  let NonBasesFin : Finset (Finset α) := S_k.filter fun D ↦ ¬ M.IsBase (D : Set α)
  let Bases := {B // B ∈ BasesFin}; let NonBases := {D // D ∈ NonBasesFin}
  let Col := {e // e ∈ E_fin}
  let Dmat : Matrix (Bases ⊕ NonBases) Col ℚ := Matrix.of fun row e ↦ match row with
    | Sum.inl B => if e.val ∈ B.val then -1 else 0
    | Sum.inr D => if e.val ∈ D.val then 1 else 0
  let dvec : (Bases ⊕ NonBases) → ℚ := fun | Sum.inl _ => -1 | Sum.inr _ => 0
  by_cases hfeas : ∃ x : Col → ℚ, Dmat *ᵥ x ≤ dvec
  · obtain ⟨x, hx⟩ := hfeas
    let w : α → ℝ := fun a ↦ if ha : a ∈ E_fin then (x ⟨a, ha⟩ : ℝ) else 0
    refine ⟨w, inferInstance, fun S hSE hScard ↦ ?_⟩
    have hS_sub : S ⊆ E_fin := by rw [← Finset.coe_subset, Finite.coe_toFinset]; exact hSE
    have hw_sum : ∑ a ∈ S, w a =
        ((∑ a ∈ S, (if ha : a ∈ E_fin then x ⟨a, ha⟩ else 0) : ℚ) : ℝ) := by
      rw [Rat.cast_sum]; exact Finset.sum_congr rfl fun a ha ↦ by simp [w, hS_sub ha]
    rw [hw_sum]
    by_cases hBase : M.IsBase (S : Set α)
    · have hS_in : S ∈ BasesFin := Finset.mem_filter.mpr ⟨(hmem_Sk S).mpr ⟨hSE, hScard⟩, hBase⟩
      have hrow := hx (Sum.inl ⟨S, hS_in⟩)
      simp only [Matrix.mulVec, dotProduct, Dmat, Matrix.of_apply, dvec] at hrow
      have hrow' : -(∑ e : Col, if e.val ∈ S then x e else 0) ≤ -1 := by
        have heq : (∑ e : Col, (if e.val ∈ S then (-1 : ℚ) else 0) * x e) =
            -(∑ e : Col, if e.val ∈ S then x e else 0) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
        linarith
      rw [sum_col_ite_eq hS_sub x] at hrow'
      have h1 : (1 : ℚ) ≤ ∑ a ∈ S, if ha : a ∈ E_fin then x ⟨a, ha⟩ else 0 := by linarith
      exact iff_of_true hBase (by exact_mod_cast lt_of_lt_of_le zero_lt_one h1)
    · have hS_in : S ∈ NonBasesFin := Finset.mem_filter.mpr ⟨(hmem_Sk S).mpr ⟨hSE, hScard⟩, hBase⟩
      have hrow := hx (Sum.inr ⟨S, hS_in⟩)
      simp only [Matrix.mulVec, dotProduct, Dmat, Matrix.of_apply, dvec] at hrow
      have hrow' : (∑ e : Col, if e.val ∈ S then x e else 0) ≤ 0 := by
        have heq : (∑ e : Col, (if e.val ∈ S then (1 : ℚ) else 0) * x e) =
            ∑ e : Col, if e.val ∈ S then x e else 0 :=
          Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
        linarith
      rw [sum_col_ite_eq hS_sub x] at hrow'
      exact iff_of_false hBase (not_lt_of_ge (by exact_mod_cast hrow'))
  · exfalso
    have hdual := (Dmat.exists_mulVec_le_iff_not_exists_dual dvec).not.mp hfeas
    push Not at hdual; obtain ⟨u, hu_nonneg, hu_ker, hu_neg⟩ := hdual
    have hu_sum_pos : 0 < ∑ B : Bases, u (Sum.inl B) := by
      simp only [dotProduct, Fintype.sum_sum_type, dvec, mul_neg, mul_one, mul_zero,
        Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib] at hu_neg
      linarith
    let Q : ℕ := ∏ i : Bases ⊕ NonBases, (u i).den
    have hQ_pos : 0 < Q := Finset.prod_pos fun i _ ↦ (u i).den_pos
    let m : (Bases ⊕ NonBases) → ℕ := fun i ↦ (Q / (u i).den) * (u i).num.toNat
    have hm_eq : ∀ i : Bases ⊕ NonBases, ((m i : ℕ) : ℚ) = (Q : ℚ) * u i := fun i ↦ by
      have hmul : (u i).den * (Q / (u i).den) = Q :=
        Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      have hnum_cast : (((u i).num.toNat : ℕ) : ℚ) = ((u i).num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hu_nonneg i))
      have hden_ne : ((u i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u i).den_nz
      calc
        ((m i : ℕ) : ℚ) = ((Q / (u i).den : ℕ) : ℚ) * ((u i).num : ℚ) := by simp [m, hnum_cast]
        _ = (((u i).den : ℚ) * ((Q / (u i).den : ℕ) : ℚ)) *
              (((u i).num : ℚ) / ((u i).den : ℚ)) := by field_simp [hden_ne]
        _ = (Q : ℚ) * u i := by rw [← Nat.cast_mul, hmul, Rat.num_div_den]
    let p : Bases → ℕ := fun B ↦ m (Sum.inl B); let q : NonBases → ℕ := fun D ↦ m (Sum.inr D)
    have hp_pos : 0 < ∑ B : Bases, p B := Nat.cast_pos (α := ℚ) |>.mp <| by
      rw [Nat.cast_sum]; simp_rw [p, hm_eq, ← Finset.mul_sum]
      exact mul_pos (Nat.cast_pos.mpr hQ_pos) hu_sum_pos
    have hcol_eq : ∀ e : Col,
        (∑ B : Bases, if e.val ∈ B.val then p B else 0) =
          ∑ D : NonBases, if e.val ∈ D.val then q D else 0 := fun e ↦ by
      have hker_e := congrFun hu_ker e
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
        Dmat, Matrix.of_apply, Pi.zero_apply] at hker_e
      refine Nat.cast_inj (R := ℚ) |>.mp ?_
      rw [Nat.cast_sum, Nat.cast_sum]
      have hL : (∑ B : Bases, ((if e.val ∈ B.val then p B else 0 : ℕ) : ℚ)) =
          -(Q : ℚ) * ∑ B : Bases, (if e.val ∈ B.val then (-1 : ℚ) else 0) * u (Sum.inl B) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ ↦ ?_
        split_ifs; exacts [by have := hm_eq (Sum.inl B); dsimp only [p]; linarith, by simp]
      have hR : (∑ D : NonBases, ((if e.val ∈ D.val then q D else 0 : ℕ) : ℚ)) =
          (Q : ℚ) * ∑ D : NonBases, (if e.val ∈ D.val then (1 : ℚ) else 0) * u (Sum.inr D) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D _ ↦ ?_
        split_ifs; exacts [by have := hm_eq (Sum.inr D); dsimp only [q]; linarith, by simp]
      rw [hL, hR, eq_neg_of_add_eq_zero_left hker_e]; ring
    have hmultiset_eq : (∑ B : Bases, p B • B.val.val) = ∑ D : NonBases, q D • D.val.val := by
      rw [Multiset.ext]; intro a; rw [Multiset.count_sum', Multiset.count_sum']
      simp_rw [Multiset.count_nsmul, count_finset_val_ite, mul_ite, mul_one, mul_zero]
      by_cases ha : a ∈ E_fin
      · exact hcol_eq ⟨a, ha⟩
      · have hL : ∀ B : Bases, a ∉ B.val := fun B haB ↦ ha <|
          M.ground_finite.mem_toFinset.mpr (((hmem_Sk B.val).mp
              (Finset.mem_filter.mp B.property).1).1 haB)
        have hR : ∀ D : NonBases, a ∉ D.val := fun D haD ↦ ha <|
          M.ground_finite.mem_toFinset.mpr (((hmem_Sk D.val).mp
              (Finset.mem_filter.mp D.property).1).1 haD)
        simp [hL, hR]
    let ℓ : ℕ := ∑ B : Bases, p B
    have hq_eq : ∑ D : NonBases, q D = ℓ := by
      have hcard := congrArg Multiset.card hmultiset_eq
      simp only [Multiset.card_sum, Multiset.card_nsmul, Finset.card_val] at hcard
      have hB_card : ∀ B : Bases, B.val.card = M.rank := fun B ↦
        ((hmem_Sk B.val).mp (Finset.mem_filter.mp B.property).1).2
      have hD_card : ∀ D : NonBases, D.val.card = M.rank := fun D ↦
        ((hmem_Sk D.val).mp (Finset.mem_filter.mp D.property).1).2
      simp_rw [hB_card, hD_card, ← Finset.sum_mul] at hcard
      exact (Nat.eq_of_mul_eq_mul_right hk hcard).symm
    obtain ⟨B_fam, hB_mem, hB_sum⟩ :=
      exists_fin_family_of_sum_eq p (fun B : Bases ↦ B.val) (rfl : ∑ B : Bases, p B = ℓ)
    obtain ⟨D_fam, hD_mem, hD_sum⟩ :=
      exists_fin_family_of_sum_eq q (fun D : NonBases ↦ D.val) hq_eq
    refine (hAll.2 ℓ hp_pos).2 B_fam D_fam (fun r ↦ ?_) (fun r ↦ ?_)
      (by rw [hB_sum, hD_sum, hmultiset_eq])
    · obtain ⟨B, hB⟩ := hB_mem r; rw [hB]; exact (Finset.mem_filter.mp B.property).2
    · obtain ⟨D, hD⟩ := hD_mem r; rw [hD]
      have hDf := Finset.mem_filter.mp D.property
      exact ⟨((hmem_Sk D.val).mp hDf.1).1, ((hmem_Sk D.val).mp hDf.1).2, hDf.2⟩

end KlivansReiner

/-! ### Section 6: Concrete Witnesses -/

section Witnesses

/-- Positive witness: `unif 2 3` is threshold, separable, and uniform asummable across all
`ℓ ≥ 1`. -/
theorem isThreshold_unif_two_three_witness :
    (unif 2 3).IsThreshold ∧ (unif 2 3).IsSeparable ∧ (unif 2 3).IsAllUniformAsummable := by
  have hT : (unif 2 3).IsThreshold := isThreshold_unif (by decide) (by decide)
  exact ⟨hT, (isThreshold_iff_isSeparable (by simp)).mp hT, hT.isAllUniformAsummable⟩

/-- Rank-`0` sharpness witness: `unif 0 2` is both separable and uniform asummable across all
`ℓ ≥ 1`, yet is not threshold. -/
theorem not_isThreshold_unif_zero_two_witness :
    ¬ (unif 0 2).IsThreshold ∧ (unif 0 2).IsSeparable ∧ (unif 0 2).IsAllUniformAsummable := by
  have hr0 : (unif 0 2).rank = 0 := by simp
  exact ⟨not_isThreshold_of_rank_eq_zero hr0, isSeparable_of_rank_eq_zero hr0,
    isAllUniformAsummable_of_rank_eq_zero hr0⟩

/-- Positive-rank non-threshold witness: the rank-`2` direct sum `(unif 1 2).sum (unif 1 2)`
fails `2`-uniform asummability (hence is neither threshold nor separable). -/
theorem not_isThreshold_unif_one_two_sum_witness :
    ((unif 1 2).sum (unif 1 2)).rank = 2 ∧
      ¬ ((unif 1 2).sum (unif 1 2)).IsUniformAsummable 2 ∧
      ¬ ((unif 1 2).sum (unif 1 2)).IsThreshold ∧
      ¬ ((unif 1 2).sum (unif 1 2)).IsSeparable := by
  let M := (unif 1 2).sum (unif 1 2)
  let B : Fin 2 → Finset (Fin 2 ⊕ Fin 2) := ![{Sum.inl 0, Sum.inr 0}, {Sum.inl 1, Sum.inr 1}]
  let D : Fin 2 → Finset (Fin 2 ⊕ Fin 2) := ![{Sum.inl 0, Sum.inl 1}, {Sum.inr 0, Sum.inr 1}]
  have hB : ∀ r : Fin 2, M.IsBase (B r : Set (Fin 2 ⊕ Fin 2)) := fun r ↦ by
    rw [sum_isBase_iff, unif_isBase_iff (by decide), unif_isBase_iff (by decide)]
    fin_cases r
    · rw [Fin.zero_eta]
      have h1 : Sum.inl ⁻¹' (B 0 : Set (Fin 2 ⊕ Fin 2)) = {(0 : Fin 2)} := by ext x; simp [B]
      have h2 : Sum.inr ⁻¹' (B 0 : Set (Fin 2 ⊕ Fin 2)) = {(0 : Fin 2)} := by ext x; simp [B]
      simp [h1, h2]
    · rw [Fin.mk_one]
      have h1 : Sum.inl ⁻¹' (B 1 : Set (Fin 2 ⊕ Fin 2)) = {(1 : Fin 2)} := by ext x; simp [B]
      have h2 : Sum.inr ⁻¹' (B 1 : Set (Fin 2 ⊕ Fin 2)) = {(1 : Fin 2)} := by ext x; simp [B]
      simp [h1, h2]
  have hrank : M.rank = 2 := by rw [← (hB 0).ncard_eq_rank, Set.ncard_coe_finset]; decide
  have hnot2 : ¬ M.IsUniformAsummable 2 := by
    rintro ⟨_, hasum⟩
    have hD : ∀ r : Fin 2, (D r : Set (Fin 2 ⊕ Fin 2)) ⊆ M.E ∧
        (D r).card = M.rank ∧ ¬ M.IsBase (D r : Set (Fin 2 ⊕ Fin 2)) := fun r ↦ by
      have hground : M.E = Set.univ := by simp [M, sum_ground]
      fin_cases r
      · rw [Fin.zero_eta]
        refine ⟨by simp [hground], by rw [hrank]; decide, fun hbase ↦ ?_⟩
        have h1 := (unif_isBase_iff (by decide)).mp (sum_isBase_iff.mp hbase).1
        have hp : Sum.inl ⁻¹' (D 0 : Set (Fin 2 ⊕ Fin 2)) = {0, 1} := by ext x; simp [D]
        rw [hp, Set.encard_pair (by decide)] at h1; exact absurd h1 (by decide)
      · rw [Fin.mk_one]
        refine ⟨by simp [hground], by rw [hrank]; decide, fun hbase ↦ ?_⟩
        have h2 := (unif_isBase_iff (by decide)).mp (sum_isBase_iff.mp hbase).2
        have hp : Sum.inr ⁻¹' (D 1 : Set (Fin 2 ⊕ Fin 2)) = {0, 1} := by ext x; simp [D]
        rw [hp, Set.encard_pair (by decide)] at h2; exact absurd h2 (by decide)
    exact hasum B D hB hD (by rw [Fin.sum_univ_two, Fin.sum_univ_two]; decide)
  have hnotT : ¬ M.IsThreshold := fun hT ↦ hnot2 (hT.isUniformAsummable (by decide))
  exact ⟨hrank, hnot2, hnotT, fun hS ↦ hnotT ((isThreshold_iff_isSeparable (by omega)).mpr hS)⟩

end Witnesses

end Matroid
