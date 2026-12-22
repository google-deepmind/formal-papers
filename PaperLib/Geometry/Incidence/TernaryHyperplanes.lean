module

public import PaperLib.Combinatorics.Polytope.CubeCover.AffineHyperplane
public import PaperLib.Geometry.Incidence.AffineLinePencil
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Parallel Hyperplane Partitions and Line–Hyperplane Trichotomy Over $\mathbb{F}_3$

Parallel hyperplane coset partitions, line--hyperplane incidence trichotomy, hyperplane extensions,
coordinate equivalences, and non-vacuity / sharpness witnesses over $\mathbb{F}_3$:

1. **Parallel hyperplane partitions and line--hyperplane trichotomy over $\mathbb{F}_3$**:
   three-coset partition `AffineSubspace.exists_parallel_hyperplane_pair` and
   `AffineSubspace.parallel_hyperplane_trichotomy`, line--hyperplane containment/transversality
   trichotomy `AffineSubspace.line_hyperplane_trichotomy`, complement pencil characterizations
   `AffineSubspace.injOn_affineSpan_pair_of_notMem_hyperplane`,
   `AffineSubspace.image_affineSpan_pair_of_notMem_hyperplane`, and
   `AffineSubspace.image_affineSpan_pair_of_mem_parallel_hyperplane`, and complement line
   existence `AffineSubspace.exists_line_disjoint_hyperplane` for `2 ≤ Module.finrank (ZMod 3) V`.
2. **Hyperplane extensions and coordinate equivalences over division rings**:
   `AffineSubspace.exists_hyperplane_ge_of_finrank_lt`, `AffineSubspace.exists_affineEquiv_fin`,
   and `AffineSubspace.hyperplane_exists_affineEquiv_fin`.
3. **Non-vacuity and sharpness witnesses**:
   `AffineSubspace.finTwoZModThree_hyperplane_partition`,
   `AffineSubspace.finOneZModThree_no_line_disjoint_hyperplane`, and
   `AffineSubspace.finTwoZModTwo_unique_parallel_hyperplane`.

## Main declarations

* `AffineSubspace.exists_parallel_hyperplane_pair`,
  `AffineSubspace.parallel_hyperplane_trichotomy`, `AffineSubspace.line_hyperplane_trichotomy`,
  `AffineSubspace.injOn_affineSpan_pair_of_notMem_hyperplane`,
  `AffineSubspace.image_affineSpan_pair_of_notMem_hyperplane`,
  `AffineSubspace.image_affineSpan_pair_of_mem_parallel_hyperplane`,
  `AffineSubspace.exists_line_disjoint_hyperplane`.
* `AffineSubspace.exists_hyperplane_ge_of_finrank_lt`,
  `AffineSubspace.exists_affineEquiv_fin`, `AffineSubspace.hyperplane_exists_affineEquiv_fin`.
* `AffineSubspace.finTwoZModThree_hyperplane_partition`,
  `AffineSubspace.finOneZModThree_no_line_disjoint_hyperplane`,
  `AffineSubspace.finTwoZModTwo_unique_parallel_hyperplane`.

## References

* Oliver Dawson, Oleg Shuvaev, José Felipe Voloch, *Greedy capsets*, arXiv:2502.06005 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Affine

namespace AffineSubspace

open PaperLib.AffineSubspace (IsHyperplane isHyperplane_iff_finrank_direction_add_one_eq)

/-! ### 1. Parallel Hyperplane Partitions and Line–Hyperplane Trichotomy Over `ZMod 3` -/

section ZModThreeHyperplanes

private lemma zmod_three_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  revert c; decide

private lemma third_point_ne_left {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [AddTorsor V P] {p q : P} (hpq : p ≠ q) :
    (-1 : ZMod 3) • (q -ᵥ p) +ᵥ p ≠ p := by
  intro heq
  have hv : (-1 : ZMod 3) • (q -ᵥ p) = 0 := by
    rw [← vadd_vsub ((-1 : ZMod 3) • (q -ᵥ p)) p, heq, vsub_self]
  exact hpq (vsub_eq_zero_iff_eq.mp ((smul_eq_zero.mp hv).resolve_left (by decide))).symm

private lemma third_point_ne_right {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [AddTorsor V P] {p q : P} (hpq : p ≠ q) :
    (-1 : ZMod 3) • (q -ᵥ p) +ᵥ p ≠ q := by
  intro heq
  have hsub : (-1 : ZMod 3) • (q -ᵥ p) = q -ᵥ p := by
    rw [← vadd_vsub ((-1 : ZMod 3) • (q -ᵥ p)) p, heq]
  have hv : (1 : ZMod 3) • (q -ᵥ p) = 0 := by
    have h1 : ((-1 : ZMod 3) - 1) = (1 : ZMod 3) := by decide
    rw [← h1, sub_smul, one_smul, hsub, sub_self]
  exact hpq (vsub_eq_zero_iff_eq.mp (by simpa using hv)).symm

variable {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]

private lemma hyperplane_parallel_decomp {H₀ : AffineSubspace (ZMod 3) P} (hH₀ : IsHyperplane H₀) :
    ∃ (p₀ : P) (v₀ : V), p₀ ∈ H₀ ∧ v₀ ∉ H₀.direction ∧
      ∀ v : V, ∃ w ∈ H₀.direction, ∃! c : ZMod 3, v = w + c • v₀ := by
  obtain ⟨p₀, hp₀⟩ := hH₀.nonempty
  obtain ⟨v₀, _, hv₀⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hH₀.isCoatom_direction.1)
  have hsup : H₀.direction ⊔ Submodule.span (ZMod 3) ({v₀} : Set V) = ⊤ :=
    hH₀.isCoatom_direction.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
      hv₀ (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₀)))
  refine ⟨p₀, v₀, hp₀, hv₀, fun v ↦ ?_⟩
  have hvmem : v ∈ H₀.direction ⊔ Submodule.span (ZMod 3) ({v₀} : Set V) :=
    hsup ▸ Submodule.mem_top
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hvmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  refine ⟨w, hw, c, rfl, fun c' hc' ↦ ?_⟩
  have hsub : (c' - c) • v₀ ∈ H₀.direction := by
    have heq : (c' - c) • v₀ = w - (w + c • v₀ - c' • v₀) := by
      rw [sub_smul]; abel
    have hdiff : w - (w + c • v₀ - c' • v₀) = 0 := by
      rw [hc']; abel
    rw [heq, hdiff]
    exact H₀.direction.zero_mem
  by_contra hne
  have hv₀' : v₀ ∈ H₀.direction := by
    have hinv := H₀.direction.smul_mem (c' - c)⁻¹ hsub
    rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at hinv
  exact hv₀ hv₀'

/-- Every affine hyperplane `H₀` in an affine space over `ZMod 3` admits a unique pair of distinct
parallel hyperplanes `H₁, H₂` forming a pairwise disjoint partition `H₀ ∪ H₁ ∪ H₂ = Set.univ`. -/
theorem exists_parallel_hyperplane_pair {H₀ : AffineSubspace (ZMod 3) P} (hH₀ : IsHyperplane H₀) :
    ∃ H₁ H₂ : AffineSubspace (ZMod 3) P,
      IsHyperplane H₁ ∧ IsHyperplane H₂ ∧
      H₀ ∥ H₁ ∧ H₀ ∥ H₂ ∧
      H₀ ≠ H₁ ∧ H₀ ≠ H₂ ∧ H₁ ≠ H₂ ∧
      Disjoint (H₀ : Set P) H₁ ∧ Disjoint (H₀ : Set P) H₂ ∧ Disjoint (H₁ : Set P) H₂ ∧
      (H₀ : Set P) ∪ H₁ ∪ H₂ = Set.univ ∧
      ∀ H : AffineSubspace (ZMod 3) P, IsHyperplane H → H₀ ∥ H →
        H = H₀ ∨ H = H₁ ∨ H = H₂ := by
  obtain ⟨p₀, v₀, hp₀, hv₀, hdecomp⟩ := hyperplane_parallel_decomp hH₀
  let H₁ : AffineSubspace (ZMod 3) P := H₀.map (AffineEquiv.constVAdd (ZMod 3) P v₀).toAffineMap
  let H₂ : AffineSubspace (ZMod 3) P :=
    H₀.map (AffineEquiv.constVAdd (ZMod 3) P ((2 : ZMod 3) • v₀)).toAffineMap
  have h01 : H₀ ∥ H₁ := ⟨v₀, rfl⟩
  have h02 : H₀ ∥ H₂ := ⟨(2 : ZMod 3) • v₀, rfl⟩
  have hH₁ : IsHyperplane H₁ :=
    ⟨⟨v₀ +ᵥ p₀, mem_map.mpr ⟨p₀, hp₀, rfl⟩⟩, h01.direction_eq ▸ hH₀.isCoatom_direction⟩
  have hH₂ : IsHyperplane H₂ :=
    ⟨⟨(2 : ZMod 3) • v₀ +ᵥ p₀, mem_map.mpr ⟨p₀, hp₀, rfl⟩⟩,
      h02.direction_eq ▸ hH₀.isCoatom_direction⟩
  have hmem1 : ∀ x : P, x ∈ H₁ ↔ (x -ᵥ p₀) - v₀ ∈ H₀.direction := fun x ↦ by
    simp only [H₁, mem_map, AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨(-v₀) +ᵥ x, ?_, by simp⟩⟩
    · have hsub : (x -ᵥ p₀) - v₀ = y -ᵥ p₀ := by rw [← hyx, vadd_vsub_assoc, add_sub_cancel_left]
      exact hsub ▸ vsub_mem_direction hy hp₀
    · rw [← vsub_right_mem_direction_iff_mem hp₀]
      simpa [vadd_vsub_assoc, sub_eq_add_neg, add_comm] using hx
  have hmem2 : ∀ x : P, x ∈ H₂ ↔ (x -ᵥ p₀) - (2 : ZMod 3) • v₀ ∈ H₀.direction := fun x ↦ by
    simp only [H₂, mem_map, AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨(-(2 : ZMod 3) • v₀) +ᵥ x, ?_, by simp⟩⟩
    · have hsub : (x -ᵥ p₀) - (2 : ZMod 3) • v₀ = y -ᵥ p₀ := by
        rw [← hyx, vadd_vsub_assoc, add_sub_cancel_left]
      exact hsub ▸ vsub_mem_direction hy hp₀
    · rw [← vsub_right_mem_direction_iff_mem hp₀]
      simpa [vadd_vsub_assoc, sub_eq_add_neg, add_comm] using hx
  have hdisj01 : Disjoint (H₀ : Set P) H₁ := Set.disjoint_left.mpr fun x hx0 hx1 ↦ by
    rw [SetLike.mem_coe, ← vsub_right_mem_direction_iff_mem hp₀] at hx0
    rw [SetLike.mem_coe, hmem1] at hx1
    exact hv₀ (by simpa using H₀.direction.sub_mem hx0 hx1)
  have hdisj02 : Disjoint (H₀ : Set P) H₂ := Set.disjoint_left.mpr fun x hx0 hx2 ↦ by
    rw [SetLike.mem_coe, ← vsub_right_mem_direction_iff_mem hp₀] at hx0
    rw [SetLike.mem_coe, hmem2] at hx2
    have h2 : (2 : ZMod 3) • v₀ ∈ H₀.direction := by
      simpa using H₀.direction.sub_mem hx0 hx2
    have h2' : (2 : ZMod 3) • (2 : ZMod 3) • v₀ ∈ H₀.direction := H₀.direction.smul_mem 2 h2
    have h4 : (2 : ZMod 3) • (2 : ZMod 3) • v₀ = v₀ := by
      rw [← mul_smul]
      have h22 : (2 : ZMod 3) * 2 = 1 := by decide
      rw [h22, one_smul]
    exact hv₀ (h4 ▸ h2')
  have hdisj12 : Disjoint (H₁ : Set P) H₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rw [SetLike.mem_coe, hmem1] at hx1
    rw [SetLike.mem_coe, hmem2] at hx2
    have hsub : ((x -ᵥ p₀) - v₀) - ((x -ᵥ p₀) - (2 : ZMod 3) • v₀) = v₀ := by
      calc ((x -ᵥ p₀) - v₀) - ((x -ᵥ p₀) - (2 : ZMod 3) • v₀)
          = (2 : ZMod 3) • v₀ - (1 : ZMod 3) • v₀ := by rw [one_smul]; abel
        _ = ((2 : ZMod 3) - 1) • v₀ := by rw [← sub_smul]
        _ = v₀ := by norm_num
    exact hv₀ (hsub ▸ H₀.direction.sub_mem hx1 hx2)
  have hne01 : H₀ ≠ H₁ := fun h ↦ by
    obtain ⟨x, hx⟩ := hH₀.nonempty
    exact Set.disjoint_left.mp hdisj01 hx (h ▸ hx)
  have hne02 : H₀ ≠ H₂ := fun h ↦ by
    obtain ⟨x, hx⟩ := hH₀.nonempty
    exact Set.disjoint_left.mp hdisj02 hx (h ▸ hx)
  have hne12 : H₁ ≠ H₂ := fun h ↦ by
    obtain ⟨x, hx⟩ := hH₁.nonempty
    exact Set.disjoint_left.mp hdisj12 hx (h ▸ hx)
  have huniv : (H₀ : Set P) ∪ H₁ ∪ H₂ = Set.univ := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
    obtain ⟨w, hw, c, hc, _⟩ := hdecomp (x -ᵥ p₀)
    rcases zmod_three_cases c with rfl | rfl | rfl
    · refine Or.inl (Or.inl ?_)
      rw [← vsub_right_mem_direction_iff_mem hp₀, hc]
      simpa using hw
    · refine Or.inl (Or.inr ?_)
      rw [hmem1, hc]
      simpa using hw
    · refine Or.inr ?_
      rw [hmem2, hc]
      simpa using hw
  refine ⟨H₁, H₂, hH₁, hH₂, h01, h02, hne01, hne02, hne12, hdisj01, hdisj02, hdisj12, huniv,
    fun H hH hpar ↦ ?_⟩
  obtain ⟨q, hqH⟩ := hH.nonempty
  have hquniv : q ∈ (H₀ : Set P) ∪ H₁ ∪ H₂ := huniv.symm ▸ Set.mem_univ q
  rcases hquniv with (hq0 | hq1) | hq2
  · exact Or.inl (ext_of_direction_eq hpar.direction_eq.symm ⟨q, hqH, hq0⟩)
  · exact Or.inr (Or.inl (ext_of_direction_eq (hpar.symm.trans h01).direction_eq ⟨q, hqH, hq1⟩))
  · exact Or.inr (Or.inr (ext_of_direction_eq (hpar.symm.trans h02).direction_eq ⟨q, hqH, hq2⟩))

/-- Any two distinct hyperplanes `H₁, H₂` parallel to `H₀` (and distinct from `H₀`) are pairwise
disjoint with `H₀` and partition the entire affine space `P = H₀ ∪ H₁ ∪ H₂`. -/
theorem parallel_hyperplane_trichotomy {H₀ H₁ H₂ : AffineSubspace (ZMod 3) P}
    (hH₀ : IsHyperplane H₀) (hH₁ : IsHyperplane H₁) (hH₂ : IsHyperplane H₂)
    (h01 : H₀ ∥ H₁) (h02 : H₀ ∥ H₂) (hne01 : H₀ ≠ H₁) (hne02 : H₀ ≠ H₂) (hne12 : H₁ ≠ H₂) :
    Disjoint (H₀ : Set P) H₁ ∧ Disjoint (H₀ : Set P) H₂ ∧ Disjoint (H₁ : Set P) H₂ ∧
      (H₀ : Set P) ∪ H₁ ∪ H₂ = Set.univ := by
  obtain ⟨K₁, K₂, _, _, _, _, _, _, _, hd01, hd02, hd12, huniv, huniq⟩ :=
    exists_parallel_hyperplane_pair hH₀
  rcases huniq H₁ hH₁ h01 with rfl | rfl | rfl
  · exact absurd rfl hne01
  · rcases huniq H₂ hH₂ h02 with rfl | rfl | rfl
    · exact absurd rfl hne02
    · exact absurd rfl hne12
    · exact ⟨hd01, hd02, hd12, huniv⟩
  · rcases huniq H₂ hH₂ h02 with rfl | rfl | rfl
    · exact absurd rfl hne02
    · refine ⟨hd02, hd01, hd12.symm, ?_⟩
      rw [← huniv]
      ext x
      simp only [Set.mem_union]
      tauto
    · exact absurd rfl hne12

/-- **Line–Hyperplane Trichotomy over `ZMod 3`**: for a parallel hyperplane triple `H₀, H₁, H₂`,
every affine line `L` either is contained in one of `H₀, H₁, H₂` or meets each `Hᵢ` in a unique
point. -/
theorem line_hyperplane_trichotomy {H₀ H₁ H₂ : AffineSubspace (ZMod 3) P}
    (hH₀ : IsHyperplane H₀) (hH₁ : IsHyperplane H₁) (hH₂ : IsHyperplane H₂)
    (h01 : H₀ ∥ H₁) (h02 : H₀ ∥ H₂) (hne01 : H₀ ≠ H₁) (hne02 : H₀ ≠ H₂) (hne12 : H₁ ≠ H₂)
    {L : AffineSubspace (ZMod 3) P} (hL : L.IsLine) :
    (L ≤ H₀ ∨ L ≤ H₁ ∨ L ≤ H₂) ∨
      ((∃! x, x ∈ L ∧ x ∈ H₀) ∧ (∃! x, x ∈ L ∧ x ∈ H₁) ∧ (∃! x, x ∈ L ∧ x ∈ H₂)) := by
  obtain ⟨hd01, hd02, hd12, huniv⟩ :=
    parallel_hyperplane_trichotomy hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
  obtain ⟨p, hpL⟩ := hL.nonempty
  obtain ⟨q, hqL, hqp⟩ := hL.exists_ne_mem p
  have hspan : line[ZMod 3, p, q] = L := hL.eq_affineSpan_pair hpL hqL hqp.symm
  have hmeet : ∀ {A : AffineSubspace (ZMod 3) P},
      ¬ L ≤ A → (∃ x, x ∈ L ∧ x ∈ A) → ∃! x, x ∈ L ∧ x ∈ A := by
    intro A hnot ⟨x, hxL, hxA⟩
    refine ⟨x, ⟨hxL, hxA⟩, fun y ⟨hyL, hyA⟩ ↦ ?_⟩
    by_contra hyx
    have hspan' : line[ZMod 3, x, y] = L := hL.eq_affineSpan_pair hxL hyL (Ne.symm hyx)
    exact hnot (hspan' ▸ affineSpan_le.mpr (Set.pair_subset hxA hyA))
  have htrich_base : ∀ {A B C : AffineSubspace (ZMod 3) P},
      Disjoint (A : Set P) B → Disjoint (A : Set P) C → Disjoint (B : Set P) C →
      (A : Set P) ∪ B ∪ C = Set.univ → p ∈ A →
      (L ≤ A ∨ L ≤ B ∨ L ≤ C) ∨
        ((∃! x, x ∈ L ∧ x ∈ A) ∧ (∃! x, x ∈ L ∧ x ∈ B) ∧ (∃! x, x ∈ L ∧ x ∈ C)) := by
    intro A B C hdAB hdAC hdBC huniv' hpA
    by_cases hLA : L ≤ A
    · exact Or.inl (Or.inl hLA)
    · refine Or.inr ?_
      have hqnotA : q ∉ A := fun hqA ↦ hLA (hspan ▸ affineSpan_le.mpr (Set.pair_subset hpA hqA))
      have hqu : q ∈ (A : Set P) ∪ B ∪ C := huniv'.symm ▸ Set.mem_univ q
      have hqBC : q ∈ B ∨ q ∈ C := by
        rcases hqu with (hqA | hqB) | hqC
        · exact absurd hqA hqnotA
        · exact Or.inl hqB
        · exact Or.inr hqC
      let r : P := (-1 : ZMod 3) • (q -ᵥ p) +ᵥ p
      have hrL : r ∈ L := by
        rw [← hspan, mem_affineSpan_pair_zmod_three_iff]
        exact Or.inr (Or.inr rfl)
      have hrp : r ≠ p := third_point_ne_left hqp.symm
      have hrnotA : r ∉ A := fun hrA ↦
        hLA ((hL.eq_affineSpan_pair hpL hrL hrp.symm) ▸ affineSpan_le.mpr (Set.pair_subset hpA hrA))
      have hnotB : ¬ L ≤ B := fun hLB ↦ Set.disjoint_left.mp hdAB hpA (hLB hpL)
      have hnotC : ¬ L ≤ C := fun hLC ↦ Set.disjoint_left.mp hdAC hpA (hLC hpL)
      have hrq : r ≠ q := third_point_ne_right hqp.symm
      rcases hqBC with hqB | hqC
      · have hrnotB : r ∉ B := fun hrB ↦
          hnotB ((hL.eq_affineSpan_pair hqL hrL hrq.symm) ▸
            affineSpan_le.mpr (Set.pair_subset hqB hrB))
        have hru : r ∈ (A : Set P) ∪ B ∪ C := huniv'.symm ▸ Set.mem_univ r
        have hrC : r ∈ C := by
          rcases hru with (hrA | hrB) | hrC
          · exact absurd hrA hrnotA
          · exact absurd hrB hrnotB
          · exact hrC
        exact ⟨hmeet hLA ⟨p, hpL, hpA⟩, hmeet hnotB ⟨q, hqL, hqB⟩, hmeet hnotC ⟨r, hrL, hrC⟩⟩
      · have hrnotC : r ∉ C := fun hrC ↦
          hnotC ((hL.eq_affineSpan_pair hqL hrL hrq.symm) ▸
            affineSpan_le.mpr (Set.pair_subset hqC hrC))
        have hru : r ∈ (A : Set P) ∪ B ∪ C := huniv'.symm ▸ Set.mem_univ r
        have hrB : r ∈ B := by
          rcases hru with (hrA | hrB) | hrC
          · exact absurd hrA hrnotA
          · exact hrB
          · exact absurd hrC hrnotC
        exact ⟨hmeet hLA ⟨p, hpL, hpA⟩, hmeet hnotB ⟨r, hrL, hrB⟩, hmeet hnotC ⟨q, hqL, hqC⟩⟩
  have hpu : p ∈ (H₀ : Set P) ∪ H₁ ∪ H₂ := huniv.symm ▸ Set.mem_univ p
  rcases hpu with (hp0 | hp1) | hp2
  · exact htrich_base hd01 hd02 hd12 huniv hp0
  · have huniv1 : (H₁ : Set P) ∪ H₀ ∪ H₂ = Set.univ := by
      rw [← huniv]; ext x; simp only [Set.mem_union]; tauto
    rcases htrich_base hd01.symm hd12 hd02 huniv1 hp1 with
      (h1 | h0 | h2) | ⟨u1, u0, u2⟩
    · exact Or.inl (Or.inr (Or.inl h1))
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr (Or.inr h2))
    · exact Or.inr ⟨u0, u1, u2⟩
  · have huniv2 : (H₂ : Set P) ∪ H₀ ∪ H₁ = Set.univ := by
      rw [← huniv]; ext x; simp only [Set.mem_union]; tauto
    rcases htrich_base hd02.symm hd12.symm hd01 huniv2 hp2 with
      (h2 | h0 | h1) | ⟨u2, u0, u1⟩
    · exact Or.inl (Or.inr (Or.inr h2))
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr (Or.inl h1))
    · exact Or.inr ⟨u0, u1, u2⟩

/-- For any hyperplane `H₀` over `ZMod 3` and any point `p ∉ H₀`, the map `q ↦ line[ZMod 3, p, q]`
is injective on `H₀` and meets `H₀` only at `q`. -/
theorem injOn_affineSpan_pair_of_notMem_hyperplane {H₀ : AffineSubspace (ZMod 3) P}
    (hH₀ : IsHyperplane H₀) {p : P} (hp : p ∉ H₀) :
    Set.InjOn (fun q : P ↦ line[ZMod 3, p, q]) (H₀ : Set P) ∧
      ∀ q ∈ H₀, (line[ZMod 3, p, q] : Set P) ∩ H₀ = {q} := by
  obtain ⟨H₁, H₂, hH₁, hH₂, h01, h02, hne01, hne02, hne12, hd01, hd02, _, _, _⟩ :=
    exists_parallel_hyperplane_pair hH₀
  have hinter : ∀ q ∈ H₀, (line[ZMod 3, p, q] : Set P) ∩ H₀ = {q} := by
    intro q hq
    have hqp : p ≠ q := fun heq ↦ hp (heq ▸ hq)
    have hL : (line[ZMod 3, p, q]).IsLine := isLine_affineSpan_pair hqp
    have hnot0 : ¬ line[ZMod 3, p, q] ≤ H₀ := fun hle ↦
      hp (hle (left_mem_affineSpan_pair (ZMod 3) p q))
    have hnot1 : ¬ line[ZMod 3, p, q] ≤ H₁ := fun hle ↦
      Set.disjoint_left.mp hd01 hq (hle (right_mem_affineSpan_pair (ZMod 3) p q))
    have hnot2 : ¬ line[ZMod 3, p, q] ≤ H₂ := fun hle ↦
      Set.disjoint_left.mp hd02 hq (hle (right_mem_affineSpan_pair (ZMod 3) p q))
    rcases line_hyperplane_trichotomy hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12 hL with
      (h0 | h1 | h2) | ⟨⟨x, ⟨_, _⟩, huniq⟩, _, _⟩
    · exact absurd h0 hnot0
    · exact absurd h1 hnot1
    · exact absurd h2 hnot2
    · have hxq : x = q := (huniq q ⟨right_mem_affineSpan_pair (ZMod 3) p q, hq⟩).symm
      ext y
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
      exact ⟨fun hy ↦ (huniq y hy).trans hxq,
        fun hy ↦ by subst hy; exact ⟨right_mem_affineSpan_pair (ZMod 3) p y, hq⟩⟩
  refine ⟨fun q₁ hq₁ q₂ hq₂ heq ↦ ?_, hinter⟩
  dsimp only at heq
  have h1 := hinter q₁ hq₁
  have h2 := hinter q₂ hq₂
  rw [heq] at h1
  exact Set.singleton_eq_singleton_iff.mp (h1.symm.trans h2)

/-- For any hyperplane `H₀` over `ZMod 3` in a finite affine space `P` and any point `p ∉ H₀`,
the image of `(H₀ : Set P)` under `q ↦ line[ZMod 3, p, q]` is precisely the set of lines
`L ∈ linesThrough (ZMod 3) p` not contained in `(H₀ : Set P)ᶜ`. -/
theorem image_affineSpan_pair_of_notMem_hyperplane [Finite P]
    {H₀ : AffineSubspace (ZMod 3) P} (hH₀ : IsHyperplane H₀) {p : P} (hp : p ∉ H₀) :
    (fun q : P ↦ line[ZMod 3, p, q]) '' (H₀ : Set P) =
      {L : AffineSubspace (ZMod 3) P |
        L ∈ linesThrough (ZMod 3) p ∧ ¬ (L : Set P) ⊆ (H₀ : Set P)ᶜ} := by
  ext L
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq, mem_linesThrough_iff]
  constructor
  · rintro ⟨q, hqH₀, rfl⟩
    have hqp : p ≠ q := fun h ↦ hp (h ▸ hqH₀)
    have hinter := (injOn_affineSpan_pair_of_notMem_hyperplane hH₀ hp).2 q hqH₀
    have hqmem : q ∈ (line[ZMod 3, p, q] : Set P) ∩ H₀ := by
      rw [hinter]
      exact Set.mem_singleton q
    refine ⟨⟨isLine_affineSpan_pair hqp, left_mem_affineSpan_pair (ZMod 3) p q⟩, fun hsub ↦ ?_⟩
    exact hsub hqmem.1 hqmem.2
  · rintro ⟨⟨hL, hpL⟩, hnot⟩
    rw [Set.not_subset] at hnot
    obtain ⟨q, hqL, hqnot⟩ := hnot
    have hqH₀ : q ∈ H₀ := by simpa using hqnot
    have hqp : p ≠ q := fun h ↦ hp (h ▸ hqH₀)
    exact ⟨q, hqH₀, hL.eq_affineSpan_pair hpL hqL hqp⟩

private lemma image_affineSpan_pair_of_mem_parallel_hyperplane_aux [Finite P]
    {H₀ H₁ H₂ : AffineSubspace (ZMod 3) P} (hH₀ : IsHyperplane H₀) (hH₁ : IsHyperplane H₁)
    (hH₂ : IsHyperplane H₂) (h01 : H₀ ∥ H₁) (h02 : H₀ ∥ H₂) (hne01 : H₀ ≠ H₁) (hne02 : H₀ ≠ H₂)
    (hne12 : H₁ ≠ H₂) (hd01 : Disjoint (H₀ : Set P) H₁) (hd12 : Disjoint (H₁ : Set P) H₂)
    {p : P} (hp : p ∈ H₁) :
    (fun q : P ↦ line[ZMod 3, p, q]) '' (H₀ : Set P) =
      {L : AffineSubspace (ZMod 3) P | L ∈ linesThrough (ZMod 3) p ∧ ¬ L ≤ H₁} := by
  have hp0 : p ∉ H₀ := Set.disjoint_right.mp hd01 hp
  rw [image_affineSpan_pair_of_notMem_hyperplane hH₀ hp0]
  ext L
  simp only [Set.mem_ofPred_eq, mem_linesThrough_iff, and_congr_right_iff]
  rintro ⟨hL, hpL⟩
  refine ⟨fun hnot hle ↦ hnot fun x hxL ↦ Set.disjoint_right.mp hd01 (hle hxL),
    fun hnot hsub ↦ hnot ?_⟩
  rcases line_hyperplane_trichotomy hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12 hL with
    (hle0 | hle1 | hle2) | ⟨⟨q, ⟨hqL, hq0⟩, _⟩, _, _⟩
  · exact absurd (hle0 hpL) hp0
  · exact hle1
  · exact absurd hp (Set.disjoint_right.mp hd12 (hle2 hpL))
  · exact absurd hq0 (hsub hqL)

/-- For parallel hyperplanes `H₀, H₁` over `ZMod 3` in a finite affine space `P` with `H₀ ≠ H₁`
and `p ∈ H₁`, the image of `(H₀ : Set P)` under `q ↦ line[ZMod 3, p, q]` is precisely the set
of lines `L ∈ linesThrough (ZMod 3) p` not contained in `H₁`. -/
theorem image_affineSpan_pair_of_mem_parallel_hyperplane [Finite P]
    {H₀ H₁ : AffineSubspace (ZMod 3) P} (hH₀ : IsHyperplane H₀) (hH₁ : IsHyperplane H₁)
    (h01 : H₀ ∥ H₁) (hne01 : H₀ ≠ H₁) {p : P} (hp : p ∈ H₁) :
    (fun q : P ↦ line[ZMod 3, p, q]) '' (H₀ : Set P) =
      {L : AffineSubspace (ZMod 3) P | L ∈ linesThrough (ZMod 3) p ∧ ¬ L ≤ H₁} := by
  obtain ⟨K₁, K₂, hK₁, hK₂, h0K₁, h0K₂, hne0K₁, hne0K₂, hneK₁K₂, hd0K₁, hd0K₂, hdK₁K₂, _, huniq⟩ :=
    exists_parallel_hyperplane_pair hH₀
  rcases huniq H₁ hH₁ h01 with rfl | rfl | rfl
  · exact absurd rfl hne01
  · exact image_affineSpan_pair_of_mem_parallel_hyperplane_aux
      hH₀ hH₁ hK₂ h01 h0K₂ hne01 hne0K₂ hneK₁K₂ hd0K₁ hdK₁K₂ hp
  · exact image_affineSpan_pair_of_mem_parallel_hyperplane_aux
      hH₀ hH₁ hK₁ h01 h0K₁ hne01 hne0K₁ hneK₁K₂.symm hd0K₂ hdK₁K₂.symm hp

/-- Whenever `2 ≤ Module.finrank (ZMod 3) V`, the complement of any affine hyperplane `H₀` contains
at least one affine line. -/
theorem exists_line_disjoint_hyperplane [FiniteDimensional (ZMod 3) V]
    {H₀ : AffineSubspace (ZMod 3) P} (hH₀ : IsHyperplane H₀)
    (hdim : 2 ≤ Module.finrank (ZMod 3) V) :
    ∃ L : AffineSubspace (ZMod 3) P, L.IsLine ∧ Disjoint (L : Set P) H₀ := by
  obtain ⟨H₁, _, hH₁, _, _, _, _, _, _, hd01, _, _, _⟩ :=
    exists_parallel_hyperplane_pair hH₀
  obtain ⟨⟨p₁, hp₁⟩, hfin1⟩ := (isHyperplane_iff_finrank_direction_add_one_eq H₁).mp hH₁
  have hpos : 0 < Module.finrank (ZMod 3) H₁.direction := by omega
  have hnebot : H₁.direction ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨v, hvH₁, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnebot
  have hqp : v +ᵥ p₁ ≠ p₁ := fun heq ↦ hv0 (by rw [← vadd_vsub v p₁, heq, vsub_self])
  refine ⟨line[ZMod 3, p₁, v +ᵥ p₁], isLine_affineSpan_pair hqp.symm, ?_⟩
  have hle : line[ZMod 3, p₁, v +ᵥ p₁] ≤ H₁ :=
    affineSpan_le.mpr (Set.pair_subset hp₁ (vadd_mem_of_mem_direction hvH₁ hp₁))
  exact Disjoint.mono_left hle hd01.symm

end ZModThreeHyperplanes

/-! ### 2. Hyperplane Extensions and Coordinate Equivalences Over Division Rings -/

section DivisionRingHyperplanes

variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- Any nonempty affine subspace `S` of strictly smaller dimension than the finite-dimensional
ambient space `P` is contained in an affine hyperplane. -/
theorem exists_hyperplane_ge_of_finrank_lt [FiniteDimensional K V] {S : AffineSubspace K P}
    (hS : (S : Set P).Nonempty) (hlt : Module.finrank K S.direction < Module.finrank K V) :
    ∃ H : AffineSubspace K P, IsHyperplane H ∧ S ≤ H := by
  obtain ⟨p, hp⟩ := hS
  have hq_pos : 0 < Module.finrank K (V ⧸ S.direction) := by
    have hadd := Submodule.finrank_quotient_add_finrank S.direction
    omega
  let b := Module.Free.chooseBasis K (V ⧸ S.direction)
  have hnonempty : Nonempty (Module.Free.ChooseBasisIndex K (V ⧸ S.direction)) := by
    by_contra hempty
    have : IsEmpty (Module.Free.ChooseBasisIndex K (V ⧸ S.direction)) :=
      not_nonempty_iff.mp hempty
    have h0 : Module.finrank K (V ⧸ S.direction) = 0 := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_eq_zero]
    omega
  obtain ⟨i₀⟩ := hnonempty
  let φ : V →ₗ[K] K := (b.coord i₀).comp S.direction.mkQ
  have hker_dim : Module.finrank K (LinearMap.ker φ) + 1 = Module.finrank K V := by
    have hsurj : Function.Surjective φ := fun c ↦ by
      obtain ⟨v, hv⟩ := Submodule.mkQ_surjective S.direction (b i₀)
      refine ⟨c • v, ?_⟩
      simp [φ, hv]
    have hquot : (V ⧸ LinearMap.ker φ) ≃ₗ[K] K := φ.quotKerEquivOfSurjective hsurj
    have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
    rw [LinearEquiv.finrank_eq hquot, Module.finrank_self] at hadd
    omega
  have hdir_le : S.direction ≤ LinearMap.ker φ := fun v hv ↦ by
    simp [φ, (Submodule.Quotient.mk_eq_zero S.direction).mpr hv]
  refine ⟨mk' p (LinearMap.ker φ), (isHyperplane_iff_finrank_direction_add_one_eq _).mpr
    ⟨⟨p, self_mem_mk' p _⟩, by rw [direction_mk']; exact hker_dim⟩, fun x hx ↦ ?_⟩
  rw [mem_mk']
  exact hdir_le (vsub_mem_direction hx hp)

/-- Every nonempty `n`-dimensional affine space over a division ring `K` is affinely equivalent to
`Fin n → K`. -/
theorem exists_affineEquiv_fin [FiniteDimensional K V] {n : ℕ}
    (hn : Module.finrank K V = n) : Nonempty (P ≃ᵃ[K] (Fin n → K)) := by
  let p₀ : P := Classical.arbitrary P
  let b := Module.finBasisOfFinrankEq K V hn
  refine ⟨⟨⟨fun p ↦ b.equivFun (p -ᵥ p₀), fun f ↦ b.equivFun.symm f +ᵥ p₀,
    fun p ↦ by dsimp only; rw [b.equivFun.symm_apply_apply, vsub_vadd],
    fun f ↦ by dsimp only; rw [vadd_vsub, b.equivFun.apply_symm_apply]⟩,
    b.equivFun, fun p v ↦ by simp [vadd_vsub_assoc]⟩⟩

/-- Every affine hyperplane `H` in an `(n + 1)`-dimensional affine space over a division ring `K` is
affinely equivalent to `Fin n → K`. -/
theorem hyperplane_exists_affineEquiv_fin [FiniteDimensional K V] {n : ℕ}
    (hn : Module.finrank K V = n + 1) {H : AffineSubspace K P} (hH : IsHyperplane H) :
    let _ : Nonempty H := hH.nonempty.to_subtype
    Nonempty (H ≃ᵃ[K] (Fin n → K)) := by
  obtain ⟨⟨p₀, hp₀⟩, hfinH⟩ := (isHyperplane_iff_finrank_direction_add_one_eq H).mp hH
  have : Nonempty H := ⟨⟨p₀, hp₀⟩⟩
  have hdimH : Module.finrank K H.direction = n := by omega
  exact exists_affineEquiv_fin (K := K) (V := H.direction) (P := H) hdimH

end DivisionRingHyperplanes

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def coordHyperplane (K : Type*) [DivisionRing K] (n : ℕ) (i₀ : Fin n) (c : K) :
    AffineSubspace K (Fin n → K) where
  carrier := {x : Fin n → K | x i₀ = c}
  smul_vsub_vadd_mem' t p₁ p₂ p₃ h₁ h₂ h₃ := by
    have hp₁ : p₁ i₀ = c := h₁
    have hp₂ : p₂ i₀ = c := h₂
    have hp₃ : p₃ i₀ = c := h₃
    simp [hp₁, hp₂, hp₃]

private lemma isHyperplane_coordHyperplane {K : Type*} [DivisionRing K] {n : ℕ} (i₀ : Fin n)
    (c : K) : IsHyperplane (coordHyperplane K n i₀ c) := by
  have hp : Pi.single i₀ c ∈ coordHyperplane K n i₀ c := by
    change (Pi.single i₀ c : Fin n → K) i₀ = c
    simp
  refine (isHyperplane_iff_finrank_direction_add_one_eq _).mpr ⟨⟨_, hp⟩, ?_⟩
  let φ : (Fin n → K) →ₗ[K] K := LinearMap.proj i₀
  have hker : (coordHyperplane K n i₀ c).direction = LinearMap.ker φ := by
    ext v
    rw [← vadd_mem_iff_mem_direction v hp]
    change (v + (Pi.single i₀ c : Fin n → K)) i₀ = c ↔ v i₀ = 0
    simp
  have hquot : ((Fin n → K) ⧸ LinearMap.ker φ) ≃ₗ[K] K :=
    φ.quotKerEquivOfSurjective fun a ↦ ⟨Pi.single i₀ a, by simp [φ]⟩
  have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
  rw [LinearEquiv.finrank_eq hquot, Module.finrank_self, ← hker] at hadd
  omega

/-- Non-vacuity witness in `Fin 2 → ZMod 3`: there exist three parallel hyperplanes
`H₀, H₁, H₂` partitioning `Fin 2 → ZMod 3`, `(linesThrough (ZMod 3) 0).card = 4`, and
`Fin 2 → ZMod 3 \ H₀` contains a line. -/
theorem finTwoZModThree_hyperplane_partition :
    ∃ H₀ H₁ H₂ : AffineSubspace (ZMod 3) (Fin 2 → ZMod 3),
      IsHyperplane H₀ ∧ IsHyperplane H₁ ∧ IsHyperplane H₂ ∧
      H₀ ∥ H₁ ∧ H₀ ∥ H₂ ∧ H₀ ≠ H₁ ∧ H₀ ≠ H₂ ∧ H₁ ≠ H₂ ∧
      Disjoint (H₀ : Set (Fin 2 → ZMod 3)) H₁ ∧
      Disjoint (H₀ : Set (Fin 2 → ZMod 3)) H₂ ∧
      Disjoint (H₁ : Set (Fin 2 → ZMod 3)) H₂ ∧
      (H₀ : Set (Fin 2 → ZMod 3)) ∪ H₁ ∪ H₂ = Set.univ ∧
      (linesThrough (ZMod 3) (0 : Fin 2 → ZMod 3)).card = 4 ∧
      ∃ L : AffineSubspace (ZMod 3) (Fin 2 → ZMod 3),
        L.IsLine ∧ Disjoint (L : Set (Fin 2 → ZMod 3)) H₀ := by
  let H₀ := coordHyperplane (ZMod 3) 2 1 0
  let H₁ := coordHyperplane (ZMod 3) 2 1 1
  let H₂ := coordHyperplane (ZMod 3) 2 1 2
  have hH₀ : IsHyperplane H₀ := isHyperplane_coordHyperplane 1 0
  have hH₁ : IsHyperplane H₁ := isHyperplane_coordHyperplane 1 1
  have hH₂ : IsHyperplane H₂ := isHyperplane_coordHyperplane 1 2
  have h01 : H₀ ∥ H₁ := by
    refine ⟨Pi.single 1 1, ext fun x ↦ ?_⟩
    simp only [H₀, H₁, mem_map, AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply,
      vadd_eq_add]
    change x 1 = 1 ↔ ∃ y : Fin 2 → ZMod 3, y 1 = 0 ∧ Pi.single 1 1 + y = x
    exact ⟨fun hx1 ↦ ⟨x - Pi.single 1 1, by simp [hx1], by simp⟩,
      fun ⟨y, hy0, hyx⟩ ↦ by rw [← hyx]; simp [hy0]⟩
  have h02 : H₀ ∥ H₂ := by
    refine ⟨Pi.single 1 2, ext fun x ↦ ?_⟩
    simp only [H₀, H₂, mem_map, AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply,
      vadd_eq_add]
    change x 1 = 2 ↔ ∃ y : Fin 2 → ZMod 3, y 1 = 0 ∧ Pi.single 1 2 + y = x
    exact ⟨fun hx2 ↦ ⟨x - Pi.single 1 2, by simp [hx2], by simp⟩,
      fun ⟨y, hy0, hyx⟩ ↦ by rw [← hyx]; simp [hy0]⟩
  have hne01 : H₀ ≠ H₁ := fun h ↦ by
    have h0 : (0 : Fin 2 → ZMod 3) ∈ H₀ := rfl
    rw [h] at h0
    revert h0
    change ¬ ((0 : Fin 2 → ZMod 3) 1 = 1)
    decide
  have hne02 : H₀ ≠ H₂ := fun h ↦ by
    have h0 : (0 : Fin 2 → ZMod 3) ∈ H₀ := rfl
    rw [h] at h0
    revert h0
    change ¬ ((0 : Fin 2 → ZMod 3) 1 = 2)
    decide
  have hne12 : H₁ ≠ H₂ := fun h ↦ by
    have h1 : (Pi.single 1 1 : Fin 2 → ZMod 3) ∈ H₁ := by
      change (Pi.single 1 1 : Fin 2 → ZMod 3) 1 = 1
      simp
    rw [h] at h1
    revert h1
    change ¬ ((Pi.single 1 1 : Fin 2 → ZMod 3) 1 = 2)
    decide
  obtain ⟨hd01, hd02, hd12, huniv⟩ :=
    parallel_hyperplane_trichotomy hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
  have hcnt : (linesThrough (ZMod 3) (0 : Fin 2 → ZMod 3)).card = 4 := by
    rw [card_linesThrough_fin_zmod_three 2 0]
    decide
  obtain ⟨L, hL, hdL⟩ := exists_line_disjoint_hyperplane hH₀ (by simp)
  exact ⟨H₀, H₁, H₂, hH₀, hH₁, hH₂, h01, h02, hne01, hne02, hne12, hd01, hd02, hd12, huniv,
    hcnt, L, hL, hdL⟩

/-- Sharpness witness for `2 ≤ Module.finrank (ZMod 3) V`: in `Fin 1 → ZMod 3`, the hyperplane
`H₀ = {0}` has no affine line contained in its complement. -/
theorem finOneZModThree_no_line_disjoint_hyperplane :
    ∃ H₀ : AffineSubspace (ZMod 3) (Fin 1 → ZMod 3),
      IsHyperplane H₀ ∧
        ¬ ∃ L : AffineSubspace (ZMod 3) (Fin 1 → ZMod 3),
          L.IsLine ∧ Disjoint (L : Set (Fin 1 → ZMod 3)) H₀ := by
  let H₀ := coordHyperplane (ZMod 3) 1 0 0
  refine ⟨H₀, isHyperplane_coordHyperplane 0 0, ?_⟩
  rintro ⟨L, hL, hd⟩
  have hfinL : Finite L := hL.finite
  let instL : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card L = 3 := by
    rw [← Nat.card_eq_fintype_card, hL.natCard_eq, Nat.card_zmod]
  have hbij : Function.Bijective (Subtype.val : L → Fin 1 → ZMod 3) :=
    (Fintype.bijective_iff_injective_and_card (Subtype.val : L → Fin 1 → ZMod 3)).mpr
      ⟨Subtype.val_injective, by simp [hcard]⟩
  obtain ⟨⟨x, hxL⟩, hx0⟩ := hbij.2 0
  have hxH₀ : (0 : Fin 1 → ZMod 3) ∈ H₀ := rfl
  exact Set.disjoint_left.mp hd (hx0 ▸ hxL) hxH₀

/-- Sharpness witness for `ZMod 3` in the three-coset partition: in `Fin 2 → ZMod 2`, every
hyperplane parallel to `H₀ = {x | x 0 = 0}` equals `H₀` or `H₁ = {x | x 0 = 1}`. -/
theorem finTwoZModTwo_unique_parallel_hyperplane :
    ∃ H₀ H₁ : AffineSubspace (ZMod 2) (Fin 2 → ZMod 2),
      IsHyperplane H₀ ∧ IsHyperplane H₁ ∧ H₀ ∥ H₁ ∧ H₀ ≠ H₁ ∧
        ∀ H : AffineSubspace (ZMod 2) (Fin 2 → ZMod 2), IsHyperplane H → H₀ ∥ H →
          H = H₀ ∨ H = H₁ := by
  let H₀ := coordHyperplane (ZMod 2) 2 0 0
  let H₁ := coordHyperplane (ZMod 2) 2 0 1
  have hH₀ : IsHyperplane H₀ := isHyperplane_coordHyperplane 0 0
  have hH₁ : IsHyperplane H₁ := isHyperplane_coordHyperplane 0 1
  have h01 : H₀ ∥ H₁ := by
    refine ⟨Pi.single 0 1, ext fun x ↦ ?_⟩
    simp only [H₀, H₁, mem_map, AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply,
      vadd_eq_add]
    change x 0 = 1 ↔ ∃ y : Fin 2 → ZMod 2, y 0 = 0 ∧ Pi.single 0 1 + y = x
    exact ⟨fun hx1 ↦ ⟨x - Pi.single 0 1, by simp [hx1], by simp⟩,
      fun ⟨y, hy0, hyx⟩ ↦ by rw [← hyx]; simp [hy0]⟩
  have hne01 : H₀ ≠ H₁ := fun h ↦ by
    have h0 : (0 : Fin 2 → ZMod 2) ∈ H₀ := rfl
    rw [h] at h0
    revert h0
    change ¬ ((0 : Fin 2 → ZMod 2) 0 = 1)
    decide
  refine ⟨H₀, H₁, hH₀, hH₁, h01, hne01, fun H hH hpar ↦ ?_⟩
  obtain ⟨q, hqH⟩ := hH.nonempty
  have hq_cases : q 0 = 0 ∨ q 0 = 1 := by generalize q 0 = a; revert a; decide
  rcases hq_cases with hq0 | hq0
  · exact Or.inl (ext_of_direction_eq hpar.direction_eq.symm ⟨q, hqH, hq0⟩)
  · exact Or.inr (ext_of_direction_eq (hpar.symm.trans h01).direction_eq ⟨q, hqH, hq0⟩)

end Witnesses

end AffineSubspace
