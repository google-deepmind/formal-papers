/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Group.RaimiPartition
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# The Circle Raimi Theorem on `AddCircle T`

This module constructs an explicit dyadic-annulus `r`-partition
`PaperLib.MeasureTheory.circleRaimiSet T r` of the additive circle `AddCircle T` (`T > 0`) for
every integer `r ≥ 1`, proves uniform local Haar-density lower bounds near `0`, and proves
Kang–Koh–Tran's strong and standard circle Raimi theorems via Mathlib's Lebesgue density theorem
for uniformly locally doubling measures. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a positive integer `r`, we subdivide each dyadic annulus
`[T * 2⁻¹ ^ (k + 2), T * 2⁻¹ ^ (k + 1)) ⊆ (0, T / 2)` into `r` equal half-open subintervals,
project them to `AddCircle T` for positive indices `1 ≤ j < r`, and take the complement in
`AddCircle T` at index `0`. Every piece has uniform positive Haar density inside every small closed
ball around `0`, yielding `PaperLib.MeasureTheory.isStrongRaimiPartition_circleRaimiSet` and
`PaperLib.MeasureTheory.isRaimiPartition_circleRaimiSet`.

## Main definitions

* `PaperLib.MeasureTheory.circleRaimiInterval`: the `j`-th equal half-open subinterval of the
  `k`-th dyadic annulus `[T * 2⁻¹ ^ (k + 2), T * 2⁻¹ ^ (k + 1))` in `ℝ`.
* `PaperLib.MeasureTheory.circleRaimiSubSet`: projected image in `AddCircle T` of the union of
  `circleRaimiInterval T r j k` over `k : ℕ`.
* `PaperLib.MeasureTheory.circleRaimiSet`: explicit dyadic-annulus `r`-partition of `AddCircle T`.

## Main results

* `PaperLib.MeasureTheory.circleRaimiInterval_subset_dyadic`,
  `PaperLib.MeasureTheory.circleRaimiInterval_subset_Ioo`: containment of dyadic subintervals in
  `(0, T / 2)`.
* `PaperLib.MeasureTheory.measurableSet_circleRaimiInterval`,
  `PaperLib.MeasureTheory.measurableSet_circleRaimiSubSet`,
  `PaperLib.MeasureTheory.measurableSet_circleRaimiSet`,
  `PaperLib.MeasureTheory.isMeasurableFinPartition_circleRaimiSet`: measurability hooks and the
  measurable finite `r`-partition property on `AddCircle T` for `1 ≤ r`.
* `PaperLib.MeasureTheory.haarAddCircle_circleRaimiSet_inter_closedBall_gt`: lower bound on
  `AddCircle.haarAddCircle (circleRaimiSet T r i ∩ closedBall 0 δ)` for `0 < δ ≤ T / 2`.
* `PaperLib.MeasureTheory.isStrongRaimiPartition_circleRaimiSet`,
  `PaperLib.MeasureTheory.isRaimiPartition_circleRaimiSet`: strong Raimi and Raimi partition
  theorems on `AddCircle T` under translation.
* `PaperLib.MeasureTheory.exists_raimiPartition_addCircle_two`,
  `PaperLib.MeasureTheory.not_isRaimiPartition_trivial_addCircle`: positive and negative
  `2`-partition theorems on `AddCircle T`.

## References

* Hunseok Kang, Doowon Koh, and Dung The Tran, *Raimi’s theorem for the n-dimensional torus*,
  Research in the Mathematical Sciences (2026), `doi:10.1007/s40687-026-00658-3`,
  `arXiv:2512.00935`.
* Ralph A. Raimi, *Translation properties of finite partitions of the positive integers*,
  Fundamenta Mathematicae **61** (1967), no. 3, 253–256, `doi:10.4064/fm-61-3-253-256`.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, `ISBN 978-3-540-34513-8`.
* Pertti Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  Cambridge, 1995, `doi:10.1017/cbo9780511623813`, `ISBN 0-521-46576-1`.
* Dung The Tran, *Raimi's theorem for manifolds with circle symmetry*, arXiv:2512.08676 (2025)
  (source licensed under CC BY 4.0).

## Tags

Raimi partition, additive circle, Haar measure, Lebesgue density
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory Pointwise Topology

namespace PaperLib.MeasureTheory

/-! ### Dyadic-Annulus Construction on `AddCircle T` -/

section CircleConstruction

/-- The `j`-th equal half-open subinterval of the `k`-th dyadic annulus
`[T * 2⁻¹ ^ (k + 2), T * 2⁻¹ ^ (k + 1)) ⊆ (0, T / 2)`:
`[T * 2⁻¹ ^ (k + 2) * (1 + j / r), T * 2⁻¹ ^ (k + 2) * (1 + (j + 1) / r))`. -/
@[expose] noncomputable def circleRaimiInterval (T : ℝ) (r : ℕ) (j : Fin r) (k : ℕ) : Set ℝ :=
  Set.Ico (T * (2⁻¹ : ℝ) ^ (k + 2) * (1 + (j.val : ℝ) / (r : ℝ)))
    (T * (2⁻¹ : ℝ) ^ (k + 2) * (1 + ((j.val : ℝ) + 1) / (r : ℝ)))

/-- Equational unfolding of `circleRaimiInterval`. -/
theorem circleRaimiInterval_def (T : ℝ) (r : ℕ) (j : Fin r) (k : ℕ) :
    circleRaimiInterval T r j k =
      Set.Ico (T * (2⁻¹ : ℝ) ^ (k + 2) * (1 + (j.val : ℝ) / (r : ℝ)))
        (T * (2⁻¹ : ℝ) ^ (k + 2) * (1 + ((j.val : ℝ) + 1) / (r : ℝ))) :=
  rfl

/-- Membership characterization for `circleRaimiInterval`. -/
@[grind =]
theorem mem_circleRaimiInterval_iff {T : ℝ} {r : ℕ} {j : Fin r} {k : ℕ} {x : ℝ} :
    x ∈ circleRaimiInterval T r j k ↔
      T * (2⁻¹ : ℝ) ^ (k + 2) * (1 + (j.val : ℝ) / (r : ℝ)) ≤ x ∧
        x < T * (2⁻¹ : ℝ) ^ (k + 2) * (1 + ((j.val : ℝ) + 1) / (r : ℝ)) :=
  Iff.rfl

/-- Every dyadic subinterval `circleRaimiInterval T r j k` is measurable. -/
@[measurability]
theorem measurableSet_circleRaimiInterval (T : ℝ) (r : ℕ) (j : Fin r) (k : ℕ) :
    MeasurableSet (circleRaimiInterval T r j k) :=
  measurableSet_Ico

/-- Image in `AddCircle T` of the union over `k : ℕ` of the dyadic subintervals
`circleRaimiInterval T r j k`. -/
@[expose] noncomputable def circleRaimiSubSet (T : ℝ) (r : ℕ) (j : Fin r) : Set (AddCircle T) :=
  ((↑) : ℝ → AddCircle T) '' (⋃ k : ℕ, circleRaimiInterval T r j k)

/-- Equational unfolding of `circleRaimiSubSet`. -/
theorem circleRaimiSubSet_def (T : ℝ) (r : ℕ) (j : Fin r) :
    circleRaimiSubSet T r j =
      ((↑) : ℝ → AddCircle T) '' (⋃ k : ℕ, circleRaimiInterval T r j k) :=
  rfl

/-- Membership characterization for `circleRaimiSubSet`. -/
@[grind =]
theorem mem_circleRaimiSubSet_iff {T : ℝ} {r : ℕ} {j : Fin r} {z : AddCircle T} :
    z ∈ circleRaimiSubSet T r j ↔
      ∃ t : ℝ, (∃ k : ℕ, t ∈ circleRaimiInterval T r j k) ∧ (t : AddCircle T) = z := by
  rw [circleRaimiSubSet_def]
  simp only [Set.mem_image, Set.mem_iUnion]

/-- Explicit dyadic-annulus `r`-partition of `AddCircle T`: for `0 < i.val`, `circleRaimiSet T r i`
is `circleRaimiSubSet T r i`, whereas at `i.val = 0` it is the complement of the union of
`circleRaimiSubSet T r j` over `0 < j.val` (which contains `circleRaimiSubSet T r 0`). -/
@[expose] noncomputable def circleRaimiSet (T : ℝ) (r : ℕ) (i : Fin r) : Set (AddCircle T) :=
  if i.val = 0 then
    (⋃ j : Fin r, if 0 < j.val then circleRaimiSubSet T r j else ∅)ᶜ
  else
    circleRaimiSubSet T r i

/-- Equational unfolding of `circleRaimiSet`. -/
theorem circleRaimiSet_def (T : ℝ) (r : ℕ) (i : Fin r) :
    circleRaimiSet T r i =
      if i.val = 0 then
        (⋃ j : Fin r, if 0 < j.val then circleRaimiSubSet T r j else ∅)ᶜ
      else
        circleRaimiSubSet T r i :=
  rfl

/-- At any index `i` with `i.val = 0`, `circleRaimiSet T r i` is the complement of the union of the
positive-index dyadic pieces. -/
theorem circleRaimiSet_of_val_eq_zero (T : ℝ) {r : ℕ} {i : Fin r} (hi : i.val = 0) :
    circleRaimiSet T r i =
      (⋃ j : Fin r, if 0 < j.val then circleRaimiSubSet T r j else ∅)ᶜ := by
  rw [circleRaimiSet_def]
  simp only [hi, ↓reduceIte]

/-- At any index `i` with `0 < i.val`, `circleRaimiSet T r i` equals `circleRaimiSubSet T r i`. -/
theorem circleRaimiSet_of_val_pos (T : ℝ) {r : ℕ} {i : Fin r} (hi : 0 < i.val) :
    circleRaimiSet T r i = circleRaimiSubSet T r i := by
  rw [circleRaimiSet_def]
  simp only [hi.ne', ↓reduceIte]

/-- Membership characterization for `circleRaimiSet`. -/
@[grind =]
theorem mem_circleRaimiSet_iff {T : ℝ} {r : ℕ} {i : Fin r} {z : AddCircle T} :
    z ∈ circleRaimiSet T r i ↔
      if i.val = 0 then
        ∀ j : Fin r, 0 < j.val → z ∉ circleRaimiSubSet T r j
      else
        z ∈ circleRaimiSubSet T r i := by
  rw [circleRaimiSet_def]
  split_ifs with hi
  · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    refine ⟨fun h j hj hz ↦ h j (by simpa [hj] using hz), fun h j hz ↦ ?_⟩
    by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceIte] at hz
      exact h j hj hz
    · simp only [hj, ↓reduceIte] at hz
      exact hz.elim
  · rfl

end CircleConstruction

/-! ### Partition Properties, Ball Lower Bounds, and the Circle Raimi Theorem -/

section CircleRaimiTheorem

variable (T : ℝ) [hT : Fact (0 < T)]

/-- Every dyadic subinterval `circleRaimiInterval T r j k` lies inside
`[T * 2⁻¹ ^ (k + 2), T * 2⁻¹ ^ (k + 1))`. -/
theorem circleRaimiInterval_subset_dyadic {r : ℕ} (j : Fin r) (k : ℕ) :
    circleRaimiInterval T r j k ⊆
      Set.Ico (T * (2⁻¹ : ℝ) ^ (k + 2)) (T * (2⁻¹ : ℝ) ^ (k + 1)) := by
  intro x hx
  have hT₀ : 0 < T := hT.out
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr j.pos
  have hj_nonneg : 0 ≤ (j.val : ℝ) / (r : ℝ) := div_nonneg (Nat.cast_nonneg _) hr.le
  have hj_le_one : ((j.val : ℝ) + 1) / (r : ℝ) ≤ 1 := by
    rw [div_le_one hr]
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hpow : 0 < T * (2⁻¹ : ℝ) ^ (k + 2) := by positivity
  rw [mem_circleRaimiInterval_iff] at hx
  refine ⟨?_, ?_⟩
  · calc
      T * (2⁻¹ : ℝ) ^ (k + 2) = T * (2⁻¹ : ℝ) ^ (k + 2) * 1 := (mul_one _).symm
      _ ≤ T * (2⁻¹ : ℝ) ^ (k + 2) * (1 + (j.val : ℝ) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hpow.le
      _ ≤ x := hx.1
  · calc
      x < T * (2⁻¹ : ℝ) ^ (k + 2) * (1 + ((j.val : ℝ) + 1) / (r : ℝ)) := hx.2
      _ ≤ T * (2⁻¹ : ℝ) ^ (k + 2) * 2 := mul_le_mul_of_nonneg_left (by linarith) hpow.le
      _ = T * (2⁻¹ : ℝ) ^ (k + 1) := by ring

/-- Every dyadic subinterval `circleRaimiInterval T r j k` is contained in `Set.Ioo 0 (T / 2)`. -/
theorem circleRaimiInterval_subset_Ioo {r : ℕ} (j : Fin r) (k : ℕ) :
    circleRaimiInterval T r j k ⊆ Set.Ioo 0 (T / 2) := by
  intro x hx
  have hT₀ : 0 < T := hT.out
  have hdyad := circleRaimiInterval_subset_dyadic T j k hx
  have hlo : 0 < T * (2⁻¹ : ℝ) ^ (k + 2) := by positivity
  have hhi : T * (2⁻¹ : ℝ) ^ (k + 1) ≤ T / 2 := by
    have hpow : (2⁻¹ : ℝ) ^ (k + 1) ≤ 2⁻¹ := by
      simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
        (Nat.succ_le_succ (Nat.zero_le k))
    calc
      T * (2⁻¹ : ℝ) ^ (k + 1) ≤ T * 2⁻¹ := mul_le_mul_of_nonneg_left hpow hT₀.le
      _ = T / 2 := by ring
  exact ⟨hlo.trans_le hdyad.1, hdyad.2.trans_le hhi⟩

private lemma disjoint_circleRaimiInterval {r : ℕ} {j₁ j₂ : Fin r} {k₁ k₂ : ℕ}
    (hne : (j₁, k₁) ≠ (j₂, k₂)) :
    Disjoint (circleRaimiInterval T r j₁ k₁) (circleRaimiInterval T r j₂ k₂) := by
  have hT₀ : 0 < T := hT.out
  rcases ne_or_eq k₁ k₂ with hk | rfl
  · wlog hk_lt : k₁ < k₂ generalizing j₁ j₂ k₁ k₂
    · exact (this (Ne.symm hne) hk.symm (hk.lt_or_gt.resolve_left hk_lt)).symm
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hdyad₁ := circleRaimiInterval_subset_dyadic T j₁ k₁ hx₁
    have hdyad₂ := circleRaimiInterval_subset_dyadic T j₂ k₂ hx₂
    have hpow : (2⁻¹ : ℝ) ^ (k₂ + 1) ≤ (2⁻¹ : ℝ) ^ (k₁ + 2) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hle : T * (2⁻¹ : ℝ) ^ (k₂ + 1) ≤ T * (2⁻¹ : ℝ) ^ (k₁ + 2) :=
      mul_le_mul_of_nonneg_left hpow hT₀.le
    linarith [hdyad₁.1, hdyad₂.2, hle]
  · have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext h rfl)
    clear hne
    wlog hj_lt : j₁.val < j₂.val generalizing j₁ j₂
    · exact (this hj.symm ((Fin.val_ne_of_ne hj).lt_or_gt.resolve_left hj_lt)).symm
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr j₁.pos
    have hpow : 0 < T * (2⁻¹ : ℝ) ^ (k₁ + 2) := by positivity
    rw [mem_circleRaimiInterval_iff] at hx₁ hx₂
    have hstep : ((j₁.val : ℝ) + 1) / (r : ℝ) ≤ (j₂.val : ℝ) / (r : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hr.le
      exact_mod_cast Nat.succ_le_of_lt hj_lt
    have hle :
        T * (2⁻¹ : ℝ) ^ (k₁ + 2) * (1 + ((j₁.val : ℝ) + 1) / (r : ℝ)) ≤
          T * (2⁻¹ : ℝ) ^ (k₁ + 2) * (1 + (j₂.val : ℝ) / (r : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hpow.le
    linarith [hx₁.2, hx₂.1, hle]

private lemma measurableSet_coe_image_of_subset_Ico {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Set.Ico 0 T) : MeasurableSet (((↑) : ℝ → AddCircle T) '' S) := by
  have hemb : MeasurableEmbedding (AddCircle.measurableEquivIco T 0).symm :=
    (AddCircle.measurableEquivIco T 0).symm.measurableEmbedding
  have himg :
      ((↑) : ℝ → AddCircle T) '' S =
        (AddCircle.measurableEquivIco T 0).symm ''
          ((Subtype.val : Set.Ico 0 (0 + T) → ℝ) ⁻¹' S) := by
    ext z
    simp only [Set.mem_image, Subtype.exists, Set.mem_preimage]
    refine ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨x, by simpa using hsub hx, hx, hxz⟩,
      fun ⟨x, _, hx, hxz⟩ ↦ ⟨x, hx, hxz⟩⟩
  rw [himg]
  exact hemb.measurableSet_image.mpr (measurable_subtypeVal hS)

private lemma volume_coe_image_of_subset_Ioo {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Set.Ioo 0 (T / 2)) :
    volume (((↑) : ℝ → AddCircle T) '' S) = volume S := by
  have hT₀ : 0 < T := hT.out
  have hsub_Ico : S ⊆ Set.Ico 0 T := fun x hx ↦
    ⟨(hsub hx).1.le, (hsub hx).2.trans (by linarith)⟩
  have hsub_Ioc : S ⊆ Set.Ioc 0 (0 + T) := fun x hx ↦
    ⟨(hsub hx).1, (hsub hx).2.le.trans (by linarith)⟩
  have hmeas_img : MeasurableSet (((↑) : ℝ → AddCircle T) '' S) :=
    measurableSet_coe_image_of_subset_Ico T hS hsub_Ico
  rw [AddCircle.add_projection_respects_measure T 0 hmeas_img]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
  refine ⟨fun ⟨⟨y, hy, hyx⟩, hx_Ioc⟩ ↦ ?_, fun hx ↦ ⟨⟨x, hx, rfl⟩, hsub_Ioc hx⟩⟩
  exact ((AddCircle.coe_eq_coe_iff_of_mem_Ioc (hsub_Ioc hy) hx_Ioc).mp hyx) ▸ hy

/-- Every projected dyadic piece `circleRaimiSubSet T r j` is measurable in `AddCircle T`. -/
@[measurability]
theorem measurableSet_circleRaimiSubSet {r : ℕ} (j : Fin r) :
    MeasurableSet (circleRaimiSubSet T r j) := by
  have hT₀ : 0 < T := hT.out
  rw [circleRaimiSubSet_def]
  refine measurableSet_coe_image_of_subset_Ico T
    (MeasurableSet.iUnion fun k ↦ measurableSet_circleRaimiInterval T r j k) ?_
  refine Set.iUnion_subset fun k x hx ↦ ?_
  have hIoo := circleRaimiInterval_subset_Ioo T j k hx
  exact ⟨hIoo.1.le, hIoo.2.trans (by linarith)⟩

/-- Every piece `circleRaimiSet T r i` of the dyadic-annulus partition is measurable in
`AddCircle T`. -/
@[measurability]
theorem measurableSet_circleRaimiSet {r : ℕ} (i : Fin r) :
    MeasurableSet (circleRaimiSet T r i) := by
  rw [circleRaimiSet_def]
  split_ifs
  · refine (MeasurableSet.iUnion fun j ↦ ?_).compl
    split_ifs
    · exact measurableSet_circleRaimiSubSet T j
    · exact MeasurableSet.empty
  · exact measurableSet_circleRaimiSubSet T i

private lemma disjoint_circleRaimiSubSet {r : ℕ} {j₁ j₂ : Fin r} (hj : j₁ ≠ j₂) :
    Disjoint (circleRaimiSubSet T r j₁) (circleRaimiSubSet T r j₂) := by
  have hT₀ : 0 < T := hT.out
  rw [Set.disjoint_left]
  rintro z hz₁ hz₂
  rw [mem_circleRaimiSubSet_iff] at hz₁ hz₂
  obtain ⟨x₁, ⟨k₁, hk₁⟩, hx₁_eq⟩ := hz₁
  obtain ⟨x₂, ⟨k₂, hk₂⟩, hx₂_eq⟩ := hz₂
  have hx₁_Ico : x₁ ∈ Set.Ico 0 (0 + T) := by
    have h := circleRaimiInterval_subset_Ioo T j₁ k₁ hk₁
    rw [zero_add]
    exact ⟨h.1.le, h.2.trans (by linarith)⟩
  have hx₂_Ico : x₂ ∈ Set.Ico 0 (0 + T) := by
    have h := circleRaimiInterval_subset_Ioo T j₂ k₂ hk₂
    rw [zero_add]
    exact ⟨h.1.le, h.2.trans (by linarith)⟩
  have heq : x₁ = x₂ :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hx₁_Ico hx₂_Ico).mp (hx₁_eq.trans hx₂_eq.symm)
  exact Set.disjoint_left.mp
    (disjoint_circleRaimiInterval T (fun h ↦ hj (congrArg Prod.fst h))) hk₁ (heq ▸ hk₂)

/-- Every dyadic piece `circleRaimiSubSet T r i` is contained in the partition piece
`circleRaimiSet T r i` (with equality for `0 < i.val`, and inclusion at `i.val = 0`). -/
theorem circleRaimiSubSet_subset_circleRaimiSet {r : ℕ} (i : Fin r) :
    circleRaimiSubSet T r i ⊆ circleRaimiSet T r i := by
  intro z hz
  rw [mem_circleRaimiSet_iff]
  split_ifs with hi
  · intro j hj hzj
    have hne : i ≠ j := fun h ↦ by omega
    exact Set.disjoint_left.mp (disjoint_circleRaimiSubSet T hne) hz hzj
  · exact hz

/-- For every integer `r ≥ 1`, `circleRaimiSet T r` is a measurable finite `r`-partition of
`AddCircle T`. -/
theorem isMeasurableFinPartition_circleRaimiSet {r : ℕ} (hr : 1 ≤ r) :
    IsMeasurableFinPartition (circleRaimiSet T r) := by
  rw [isMeasurableFinPartition_iff]
  refine ⟨fun i ↦ measurableSet_circleRaimiSet T i, ?_, ?_⟩
  · intro i₁ i₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    rw [mem_circleRaimiSet_iff] at hz₁ hz₂
    by_cases hi₁ : i₁.val = 0
    · simp only [hi₁, ↓reduceIte] at hz₁
      have hi₂_pos : 0 < i₂.val :=
        Nat.pos_of_ne_zero fun hi₂ ↦ hne (Fin.ext (hi₁.trans hi₂.symm))
      simp only [hi₂_pos.ne', ↓reduceIte] at hz₂
      exact hz₁ i₂ hi₂_pos hz₂
    · have hi₁_pos : 0 < i₁.val := Nat.pos_of_ne_zero hi₁
      simp only [hi₁, ↓reduceIte] at hz₁
      by_cases hi₂ : i₂.val = 0
      · simp only [hi₂, ↓reduceIte] at hz₂
        exact hz₂ i₁ hi₁_pos hz₁
      · simp only [hi₂, ↓reduceIte] at hz₂
        exact Set.disjoint_left.mp (disjoint_circleRaimiSubSet T hne) hz₁ hz₂
  · ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hex : ∃ j : Fin r, 0 < j.val ∧ z ∈ circleRaimiSubSet T r j
    · obtain ⟨j, hj, hzj⟩ := hex
      exact ⟨j, (circleRaimiSet_of_val_pos T hj).symm ▸ hzj⟩
    · push Not at hex
      refine ⟨⟨0, hr⟩, ?_⟩
      rw [mem_circleRaimiSet_iff]
      simp only [↓reduceIte]
      exact hex

private lemma haarAddCircle_eq_of_volume_eq {S : Set (AddCircle T)} {c : ℝ}
    (hvol : (volume : Measure (AddCircle T)) S = ENNReal.ofReal (T * c)) :
    AddCircle.haarAddCircle S = ENNReal.ofReal c := by
  have hT₀ : 0 < T := hT.out
  have hsmul := congrArg (fun ν : Measure (AddCircle T) ↦ ν S)
    (AddCircle.volume_eq_smul_haarAddCircle (T := T))
  simp only [smul_apply, smul_eq_mul] at hsmul
  rw [hvol, ENNReal.ofReal_mul hT₀.le] at hsmul
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hT₀).ne'
    ENNReal.ofReal_ne_top).mp hsmul.symm

private lemma ofReal_le_haarAddCircle_of_mul_lt_volume {S : Set (AddCircle T)} {c : ℝ}
    (hlt : ENNReal.ofReal (T * c) < (volume : Measure (AddCircle T)) S) :
    ENNReal.ofReal c ≤ AddCircle.haarAddCircle S := by
  have hT₀ : 0 < T := hT.out
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
    ENNReal.ofReal_mul hT₀.le] at hlt
  exact ((ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hT₀).ne'
    ENNReal.ofReal_ne_top).mp hlt).le

private lemma exists_dyadic_le_and_half_lt {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ T / 2) :
    ∃ k₀ : ℕ, T * (2⁻¹ : ℝ) ^ (k₀ + 1) ≤ δ ∧ δ / 2 < T * (2⁻¹ : ℝ) ^ (k₀ + 1) := by
  classical
  have hT₀ : 0 < T := hT.out
  have hex : ∃ k : ℕ, T * (2⁻¹ : ℝ) ^ (k + 1) ≤ δ := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hT₀) (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨k, ?_⟩
    have hk' : T * (2⁻¹ : ℝ) ^ k < δ := (lt_div_iff₀' hT₀).mp hk
    have hle : T * (2⁻¹ : ℝ) ^ (k + 1) ≤ T * (2⁻¹ : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)) hT₀.le
    exact hle.trans hk'.le
  let k₀ : ℕ := Nat.find hex
  have hk₀_le : T * (2⁻¹ : ℝ) ^ (k₀ + 1) ≤ δ := Nat.find_spec hex
  refine ⟨k₀, hk₀_le, ?_⟩
  rcases eq_or_ne k₀ 0 with hk₀ | hk₀
  · rw [hk₀] at hk₀_le ⊢
    norm_num at hk₀_le ⊢
    linarith
  · obtain ⟨m, hm⟩ : ∃ m, k₀ = m + 1 := Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero hk₀)
    have hmin : ¬ T * (2⁻¹ : ℝ) ^ (m + 1) ≤ δ := Nat.find_min hex (by omega)
    push Not at hmin
    rw [hm]
    have hpow_half : T * (2⁻¹ : ℝ) ^ (m + 1 + 1) = T * (2⁻¹ : ℝ) ^ (m + 1) / 2 := by ring
    linarith

/-- Uniform Haar-density lower bound near `0` on `AddCircle T`: for every `0 < δ ≤ T / 2` and
every `i : Fin r`, `circleRaimiSet T r i ∩ Metric.closedBall 0 δ` has normalized Haar measure
strictly greater than `δ / (8 * T * r)`. -/
theorem haarAddCircle_circleRaimiSet_inter_closedBall_gt {r : ℕ} (i : Fin r) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ T / 2) :
    ENNReal.ofReal (δ / (8 * T * (r : ℝ))) <
      AddCircle.haarAddCircle (circleRaimiSet T r i ∩ Metric.closedBall 0 δ) := by
  have hT₀ : 0 < T := hT.out
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr i.pos
  -- Step 1: Choose `k₀` with `T * 2⁻¹ ^ (k₀ + 1) ∈ (δ / 2, δ]` and place `π_T(J)` inside the ball.
  obtain ⟨k₀, hk₀_le, hk₀_gt⟩ := exists_dyadic_le_and_half_lt T hδ_pos hδ_le
  let J : Set ℝ := circleRaimiInterval T r i k₀
  have hJ_sub_ball : ((↑) : ℝ → AddCircle T) '' J ⊆
      circleRaimiSet T r i ∩ Metric.closedBall 0 δ := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨circleRaimiSubSet_subset_circleRaimiSet T i
        (mem_circleRaimiSubSet_iff.mpr ⟨t, ⟨k₀, ht⟩, rfl⟩), ?_⟩
    have hdyad := circleRaimiInterval_subset_dyadic T i k₀ ht
    have ht_pos : 0 < t := (by positivity : 0 < T * (2⁻¹ : ℝ) ^ (k₀ + 2)).trans_le hdyad.1
    have ht_le : t ≤ δ := hdyad.2.le.trans hk₀_le
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖(t : AddCircle T)‖ = |t| := by
      rw [AddCircle.norm_coe_eq_abs_iff (p := T) hT₀.ne', abs_of_pos ht_pos, abs_of_pos hT₀]
      exact ht_le.trans hδ_le
    rw [hnorm, abs_of_pos ht_pos]
    exact ht_le
  -- Step 2: Evaluate the normalized Haar measure of `π_T(J)` via injectivity on `(0, T / 2)`.
  have hvol_J : volume (((↑) : ℝ → AddCircle T) '' J) =
      ENNReal.ofReal (T * ((2⁻¹ : ℝ) ^ (k₀ + 2) / (r : ℝ))) := by
    rw [volume_coe_image_of_subset_Ioo T (measurableSet_circleRaimiInterval T r i k₀)
        (circleRaimiInterval_subset_Ioo T i k₀), circleRaimiInterval_def, Real.volume_Ico]
    congr 1
    ring
  have hhaar_J : AddCircle.haarAddCircle (((↑) : ℝ → AddCircle T) '' J) =
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k₀ + 2) / (r : ℝ)) :=
    haarAddCircle_eq_of_volume_eq T hvol_J
  -- Step 3: Compare `δ / (8 * T * r) < 2⁻¹ ^ (k₀ + 2) / r` and lift by monotonicity.
  have hstrict : δ / (8 * T * (r : ℝ)) < (2⁻¹ : ℝ) ^ (k₀ + 2) / (r : ℝ) := by
    have h1 : δ / (4 * T) < (2⁻¹ : ℝ) ^ (k₀ + 2) := by
      have h2 : δ / 4 < T * (2⁻¹ : ℝ) ^ (k₀ + 2) := by
        linarith [show T * (2⁻¹ : ℝ) ^ (k₀ + 2) = (T * (2⁻¹ : ℝ) ^ (k₀ + 1)) / 2 by ring]
      rw [div_lt_iff₀ (by positivity : 0 < 4 * T)]
      linarith
    have h2 : δ / (8 * T) < (2⁻¹ : ℝ) ^ (k₀ + 2) :=
      (div_lt_div_of_pos_left hδ_pos (by positivity) (by linarith)).trans h1
    calc
      δ / (8 * T * (r : ℝ)) = (δ / (8 * T)) / (r : ℝ) := by ring
      _ < (2⁻¹ : ℝ) ^ (k₀ + 2) / (r : ℝ) := div_lt_div_of_pos_right h2 hr_pos
  calc
    ENNReal.ofReal (δ / (8 * T * (r : ℝ)))
        < ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k₀ + 2) / (r : ℝ)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict
    _ = AddCircle.haarAddCircle (((↑) : ℝ → AddCircle T) '' J) := hhaar_J.symm
    _ ≤ AddCircle.haarAddCircle (circleRaimiSet T r i ∩ Metric.closedBall 0 δ) :=
        measure_mono hJ_sub_ball

private lemma haarAddCircle_closedBall_zero {δ : ℝ} (hδ_le : δ ≤ T / 2) :
    AddCircle.haarAddCircle (closedBall (0 : AddCircle T) δ) = ENNReal.ofReal (2 * δ / T) := by
  have hT₀ : 0 < T := hT.out
  have hvol_B :
      (volume : Measure (AddCircle T)) (closedBall (0 : AddCircle T) δ) =
        ENNReal.ofReal (T * (2 * δ / T)) := by
    rw [AddCircle.volume_closedBall, min_eq_right (by linarith)]
    congr 1
    field_simp
  exact haarAddCircle_eq_of_volume_eq T hvol_B

private lemma exists_vadd_inter_closedBall_ge {F : Set (AddCircle T)}
    (hF_pos : 0 < AddCircle.haarAddCircle F) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ (θ₀ : AddCircle T) (δ : ℝ), 0 < δ ∧ δ ≤ T / 2 ∧
      ENNReal.ofReal ((1 - ε) * (2 * δ / T)) ≤
        AddCircle.haarAddCircle (((fun x ↦ θ₀ +ᵥ x) '' F) ∩ closedBall 0 δ) := by
  have hT₀ : 0 < T := hT.out
  have hμF_ne : (volume : Measure (AddCircle T)) F ≠ 0 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr hT₀).ne' hF_pos.ne'
  obtain ⟨x₀, -, hx₀_dens⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμF_ne
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure (AddCircle T)) F 0)
  have htend :
      Tendsto
        (fun δ : ℝ ↦
          (volume : Measure (AddCircle T)) (F ∩ closedBall x₀ δ) /
            (volume : Measure (AddCircle T)) (closedBall x₀ δ))
        (𝓝[>] 0) (𝓝 1) :=
    hx₀_dens (fun _ ↦ x₀) id tendsto_id (Eventually.of_forall fun _ ↦ by simp)
  have h1_lt : ENNReal.ofReal (1 - ε) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have hev₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioo 0 (T / 2) := Ioo_mem_nhdsGT (half_pos hT₀)
  have hev₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (1 - ε) <
        (volume : Measure (AddCircle T)) (F ∩ closedBall x₀ δ) /
          (volume : Measure (AddCircle T)) (closedBall x₀ δ) :=
    htend.eventually (Ioi_mem_nhds h1_lt)
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_dens⟩ := (hev₁.and hev₂).exists
  refine ⟨-x₀, δ, hδ_pos, hδ_lt.le, ?_⟩
  have hAB_eq :
      ((fun x ↦ (-x₀) +ᵥ x) '' F) ∩ closedBall 0 δ = (-x₀) +ᵥ (F ∩ closedBall x₀ δ) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_vadd_set, vadd_eq_add,
      mem_closedBall, dist_zero_right]
    refine ⟨fun ⟨⟨y, hy, hyz⟩, hz⟩ ↦ ⟨y, ⟨hy, ?_⟩, hyz⟩,
      fun ⟨y, ⟨hy, hyd⟩, hyz⟩ ↦ ⟨⟨y, hy, hyz⟩, ?_⟩⟩
    · rw [dist_eq_norm, sub_eq_add_neg, add_comm, hyz]
      exact hz
    · rw [← hyz]
      rw [dist_eq_norm, sub_eq_add_neg, add_comm] at hyd
      exact hyd
  have hvol_x₀ :
      (volume : Measure (AddCircle T)) (closedBall x₀ δ) = ENNReal.ofReal (2 * δ) := by
    rw [AddCircle.volume_closedBall, min_eq_right (by linarith)]
  have hvol_ne_zero : (volume : Measure (AddCircle T)) (closedBall x₀ δ) ≠ 0 := by
    rw [hvol_x₀]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hmul_lt :
      ENNReal.ofReal (1 - ε) * (volume : Measure (AddCircle T)) (closedBall x₀ δ) <
        (volume : Measure (AddCircle T)) (F ∩ closedBall x₀ δ) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hvol_ne_zero) (Or.inl (measure_ne_top _ _))).mp hδ_dens
  have hvol_shift :
      (volume : Measure (AddCircle T)) (F ∩ closedBall x₀ δ) =
        (volume : Measure (AddCircle T)) (((fun x ↦ (-x₀) +ᵥ x) '' F) ∩ closedBall 0 δ) := by
    rw [hAB_eq, measure_vadd]
  rw [hvol_x₀, hvol_shift, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - ε),
    show (1 - ε) * (2 * δ) = T * ((1 - ε) * (2 * δ / T)) by field_simp] at hmul_lt
  exact ofReal_le_haarAddCircle_of_mul_lt_volume T hmul_lt

private lemma measure_inter_pos_of_subset_of_lt_add {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {A B E : Set α} (hA_sub : A ⊆ B) (hE_sub : E ⊆ B)
    (hE_meas : MeasurableSet E) (hlt : μ B < μ A + μ E) :
    0 < μ (A ∩ E) := by
  by_contra! hzero
  have heq0 : μ (A ∩ E) = 0 := nonpos_iff_eq_zero.mp hzero
  have hunion := measure_union_add_inter A hE_meas (μ := μ)
  rw [heq0, add_zero] at hunion
  have hle : μ A + μ E ≤ μ B := by
    rw [← hunion]
    exact measure_mono (Set.union_subset hA_sub hE_sub)
  exact lt_irrefl _ (hlt.trans_le hle)

/-- **Circle Strong Raimi Theorem** (Kang–Koh–Tran): for every `T > 0` and `r ≥ 1`, the
dyadic-annulus partition `circleRaimiSet T r` is a strong Raimi partition of `AddCircle T` with
respect to normalized Haar measure `AddCircle.haarAddCircle` and the translation action
`(θ, x) ↦ θ +ᵥ x`. -/
theorem isStrongRaimiPartition_circleRaimiSet {r : ℕ} (hr : 1 ≤ r) :
    IsStrongRaimiPartition (@AddCircle.haarAddCircle T _)
      (fun (θ : AddCircle T) x ↦ θ +ᵥ x) (circleRaimiSet T r) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpart := isMeasurableFinPartition_circleRaimiSet T hr
  rw [isStrongRaimiPartition_iff]
  refine ⟨hpart, fun F _ hF_pos ↦ ?_⟩
  -- Step 1: Center a small ball `closedBall 0 δ` at a Lebesgue density point of `F`.
  have hε_pos : 0 < 1 / (16 * (r : ℝ)) := by positivity
  have hε_le : 1 / (16 * (r : ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨θ₀, δ, hδ_pos, hδ_le, hhaar_AB⟩ :=
    exists_vadd_inter_closedBall_ge T hF_pos hε_pos hε_le
  refine ⟨θ₀, fun i ↦ ?_⟩
  -- Step 2: Combine the density lower bound on `θ₀ +ᵥ F` and the dyadic piece bound in the ball.
  have hhaar_EiB := haarAddCircle_circleRaimiSet_inter_closedBall_gt T i hδ_pos hδ_le
  have hsum_gt :
      AddCircle.haarAddCircle (closedBall (0 : AddCircle T) δ) <
        AddCircle.haarAddCircle (((fun x ↦ θ₀ +ᵥ x) '' F) ∩ closedBall 0 δ) +
          AddCircle.haarAddCircle (circleRaimiSet T r i ∩ closedBall 0 δ) := by
    have h1_sub_nn : 0 ≤ (1 - 1 / (16 * (r : ℝ))) * (2 * δ / T) := by
      have hle16 : 1 / (16 * (r : ℝ)) ≤ 1 / 16 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      exact mul_nonneg (by linarith) (div_nonneg (by positivity) hT.out.le)
    have hident :
        (1 - 1 / (16 * (r : ℝ))) * (2 * δ / T) + δ / (8 * T * (r : ℝ)) = 2 * δ / T := by
      field_simp
      ring
    calc
      AddCircle.haarAddCircle (closedBall (0 : AddCircle T) δ)
          = ENNReal.ofReal (2 * δ / T) := haarAddCircle_closedBall_zero T hδ_le
      _ = ENNReal.ofReal ((1 - 1 / (16 * (r : ℝ))) * (2 * δ / T) + δ / (8 * T * (r : ℝ))) := by
          rw [hident]
      _ = ENNReal.ofReal ((1 - 1 / (16 * (r : ℝ))) * (2 * δ / T)) +
            ENNReal.ofReal (δ / (8 * T * (r : ℝ))) :=
          ENNReal.ofReal_add h1_sub_nn
            (div_nonneg hδ_pos.le (mul_nonneg (mul_nonneg (by norm_num) hT.out.le)
              (Nat.cast_nonneg r)))
      _ < AddCircle.haarAddCircle (((fun x ↦ θ₀ +ᵥ x) '' F) ∩ closedBall 0 δ) +
            AddCircle.haarAddCircle (circleRaimiSet T r i ∩ closedBall 0 δ) :=
          ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top hhaar_AB hhaar_EiB
  -- Step 3: Conclude positive overlap inside `closedBall 0 δ` by finite additivity.
  have hEiB_meas : MeasurableSet (circleRaimiSet T r i ∩ closedBall 0 δ) :=
    (hpart.measurableSet i).inter measurableSet_closedBall
  have hinter_pos := measure_inter_pos_of_subset_of_lt_add (@AddCircle.haarAddCircle T _)
    inter_subset_right inter_subset_right hEiB_meas hsum_gt
  refine hinter_pos.trans_le (measure_mono ?_)
  rintro z ⟨⟨hzA, _⟩, ⟨hzE, _⟩⟩
  exact ⟨hzA, hzE⟩

/-- **Circle Raimi Theorem** (Kang–Koh–Tran): for every `T > 0` and `r ≥ 1`, the dyadic-annulus
partition `circleRaimiSet T r` is a Raimi partition of `AddCircle T` with respect to
`AddCircle.haarAddCircle` and rotation `(θ, x) ↦ θ +ᵥ x`. -/
theorem isRaimiPartition_circleRaimiSet {r : ℕ} (hr : 1 ≤ r) :
    IsRaimiPartition (@AddCircle.haarAddCircle T _)
      (fun (θ : AddCircle T) x ↦ θ +ᵥ x) (circleRaimiSet T r) :=
  (isStrongRaimiPartition_circleRaimiSet T hr).isRaimiPartition (by simp)

/-- Concrete positive witness: for every `T > 0`, `AddCircle T` admits a Raimi `2`-partition with
respect to normalized Haar measure and rotation. -/
theorem exists_raimiPartition_addCircle_two :
    ∃ E : Fin 2 → Set (AddCircle T),
      IsRaimiPartition (@AddCircle.haarAddCircle T _)
        (fun (θ : AddCircle T) x ↦ θ +ᵥ x) E :=
  ⟨circleRaimiSet T 2, isRaimiPartition_circleRaimiSet T (by decide)⟩

/-- Concrete negative witness: although `![Set.univ, ∅]` is a measurable finite `2`-partition of
`AddCircle T`, it is not a Raimi partition under rotation because its second piece has Haar measure
zero. -/
theorem not_isRaimiPartition_trivial_addCircle :
    ¬ IsRaimiPartition (@AddCircle.haarAddCircle T _)
        (fun (θ : AddCircle T) x ↦ θ +ᵥ x) ![Set.univ, ∅] :=
  not_isRaimiPartition_of_measure_zero (i₀ := 1) (by simp)

end CircleRaimiTheorem

end PaperLib.MeasureTheory
