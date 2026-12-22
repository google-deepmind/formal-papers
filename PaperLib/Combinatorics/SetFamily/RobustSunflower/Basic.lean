/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import PaperLib.Combinatorics.SetFamily.Sunflower

/-!
# Family Core, Robust Sunflowers, and Robust-to-Standard Extraction

This module defines the family core `PaperLib.Finset.familyCore` and the $(\gamma, \varepsilon)$-
robust sunflower predicate `PaperLib.Finset.IsRobustSunflower`, develops their structural API, and
proves robust-to-standard sunflower extraction (Bell–Chueluecha–Warnke, 2021) together with boundary
sharpness, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Family core**: `PaperLib.Finset.familyCore` with empty/singleton simplification, membership
   characterization (`PaperLib.Finset.mem_familyCore_iff`), subset and proper-subset lemmas
   (`PaperLib.Finset.familyCore_subset`, `PaperLib.Finset.familyCore_ssubset_of_notMem`),
   non-membership for `k`-uniform families of size at least `2`
   (`PaperLib.Finset.familyCore_notMem_of_sized`), and equivariance under point insertion
   (`PaperLib.Finset.familyCore_image_insert`) and embeddings
   (`PaperLib.Finset.familyCore_image_map`).
2. **Robust sunflowers**: `PaperLib.Finset.IsRobustSunflower` with `isRobustSunflower_iff`, petal
   (`sdiff`) reformulation (`PaperLib.Finset.isRobustSunflower_iff_sdiff`), cardinality and
   nonemptiness accessors, monotonicity in `γ ∈ [0, 1]` and `ε`
   (`PaperLib.Finset.IsRobustSunflower.mono`), the degenerate core-in-family criterion
   (`PaperLib.Finset.isRobustSunflower_of_familyCore_mem`), and invariance under point insertion
   (`PaperLib.Finset.isRobustSunflower_image_insert_iff`), disjoint set union
   (`PaperLib.Finset.isRobustSunflower_image_union_iff`), and embeddings
   (`PaperLib.Finset.isRobustSunflower_image_map_iff`).
3. **Robust-to-standard extraction and boundary counterexample**:
   `PaperLib.Finset.exists_isSunflower_of_isRobustSunflower` extracts a standard `w`-petal sunflower
   from any `(1 / (2 * w), 1 / 2)`-robust sunflower `ℛ` satisfying `familyCore ℛ ∉ ℛ`;
   `PaperLib.Finset.exists_isSunflower_of_isRobustSunflower_of_sized` discharges `familyCore ℛ ∉ ℛ`
   automatically for `k`-uniform families; and
   `PaperLib.Finset.exists_counterexample_robust_to_standard` shows that `familyCore ℛ ∉ ℛ` is
   essential via `{{0}, {0, 1}}` on `Fin 2`.

## Main definitions

- `PaperLib.Finset.familyCore`: the common intersection `⋂ S ∈ ℛ, S` of a nonempty finite family
  `ℛ` (totalized to `∅` when `ℛ = ∅`).
- `PaperLib.Finset.IsRobustSunflower`: the `(γ, ε)`-robust sunflower predicate `2 ≤ #ℛ` and
  `1 - ε ≤ BooleanFunction.pBiasedMeasure γ {A | ∃ S ∈ ℛ, S ⊆ A ∪ familyCore ℛ}`.

## Main results

- `PaperLib.Finset.familyCore_empty`, `PaperLib.Finset.familyCore_singleton`,
  `PaperLib.Finset.mem_familyCore_iff`, `PaperLib.Finset.familyCore_subset`,
  `PaperLib.Finset.familyCore_ssubset_of_notMem`, `PaperLib.Finset.familyCore_notMem_of_sized`,
  `PaperLib.Finset.familyCore_image_insert`, `PaperLib.Finset.familyCore_image_map`: core API
  for `familyCore`.
- `PaperLib.Finset.isRobustSunflower_iff`, `PaperLib.Finset.isRobustSunflower_iff_sdiff`,
  `PaperLib.Finset.IsRobustSunflower.card_ge_two`, `PaperLib.Finset.IsRobustSunflower.nonempty`,
  `PaperLib.Finset.IsRobustSunflower.mono`, `PaperLib.Finset.isRobustSunflower_of_familyCore_mem`,
  `PaperLib.Finset.isRobustSunflower_image_insert_iff`,
  `PaperLib.Finset.isRobustSunflower_image_union_iff`,
  `PaperLib.Finset.isRobustSunflower_image_map_iff`: petal characterization, monotonicity,
  degenerate core-in-family criterion, and transformation invariances.
- `PaperLib.Finset.exists_isSunflower_of_isRobustSunflower`,
  `PaperLib.Finset.exists_isSunflower_of_isRobustSunflower_of_sized`,
  `PaperLib.Finset.exists_counterexample_robust_to_standard`: Bell–Chueluecha–Warnke
  robust-to-standard extraction, `k`-uniform specialization, and sharpness counterexample.

## References

- T. Bell, S. Chueluecha, and L. Warnke, *Note on sunflowers*, Discrete Mathematics **344**
  (2021), no. 7, 112367, doi:10.1016/j.disc.2021.112367.
- R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower lemma*, Annals of
  Mathematics **194** (2021), no. 3, 795–815, doi:10.4007/annals.2021.194.3.5.
- S. Jukna, *Extremal Combinatorics*, Springer, 2011, doi:10.1007/978-3-642-17364-6.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2008, doi:10.1002/9780470277331.
* Anup Rao, *The Story of Sunflowers*, arXiv:2509.14790 (2025) (source licensed under CC BY 4.0).

## Tags

combinatorics, set families, robust sunflower, sunflower lemma, p-biased measure
-/

open Finset

public section

namespace PaperLib.Finset

section FamilyCore
variable {X : Type*} [DecidableEq X]

/-- The common intersection (core) `⋂ S ∈ ℛ, S` of a nonempty finite family `ℛ`, and `∅` when
`ℛ = ∅`. -/
@[expose]
def familyCore (ℛ : Finset (Finset X)) : Finset X :=
  if h : ℛ.Nonempty then ℛ.inf' h id else ∅

/-- The core of the empty family is `∅`. -/
@[simp, grind =]
theorem familyCore_empty : familyCore (∅ : Finset (Finset X)) = ∅ := by simp [familyCore]

/-- The core of a singleton family `{S}` is `S`. -/
@[simp, grind =]
theorem familyCore_singleton (S : Finset X) : familyCore ({S} : Finset (Finset X)) = S := by
  simp [familyCore]

/-- Membership characterization for `PaperLib.Finset.familyCore`. -/
theorem mem_familyCore_iff {ℛ : Finset (Finset X)} {x : X} :
    x ∈ familyCore ℛ ↔ ℛ.Nonempty ∧ ∀ S ∈ ℛ, x ∈ S := by
  rw [familyCore]
  split_ifs with h <;> simp [h]

/-- Every member `S ∈ ℛ` contains `familyCore ℛ`. -/
theorem familyCore_subset {ℛ : Finset (Finset X)} {S : Finset X} (hS : S ∈ ℛ) :
    familyCore ℛ ⊆ S :=
  fun _ hx ↦ (mem_familyCore_iff.mp hx).2 S hS

/-- If `familyCore ℛ ∉ ℛ`, then `familyCore ℛ` is strictly contained in every member `S ∈ ℛ`. -/
theorem familyCore_ssubset_of_notMem {ℛ : Finset (Finset X)} (hnot : familyCore ℛ ∉ ℛ)
    {S : Finset X} (hS : S ∈ ℛ) : familyCore ℛ ⊂ S :=
  (familyCore_subset hS).ssubset_of_ne fun hEq ↦ hnot (hEq ▸ hS)

/-- Every `k`-uniform family `ℛ` of cardinality at least `2` satisfies `familyCore ℛ ∉ ℛ`. -/
theorem familyCore_notMem_of_sized {ℛ : Finset (Finset X)} {k : ℕ}
    (hℛ : (ℛ : Set (Finset X)).Sized k) (hcard : 2 ≤ #ℛ) : familyCore ℛ ∉ ℛ := by
  intro hmem
  obtain ⟨S, hS, hne⟩ := exists_mem_ne (show 1 < #ℛ from hcard) (familyCore ℛ)
  have hk1 : #(familyCore ℛ) = k := hℛ hmem
  have hk2 : #S = k := hℛ hS
  exact hne.symm (eq_of_subset_of_card_le (familyCore_subset hS) (by omega))

/-- Inserting `a` into every member of a nonempty family `ℛ` inserts `a` into `familyCore ℛ`. -/
theorem familyCore_image_insert {ℛ : Finset (Finset X)} (hℛ : ℛ.Nonempty) (a : X) :
    familyCore (ℛ.image (insert a)) = insert a (familyCore ℛ) := by
  ext x
  simp only [mem_familyCore_iff, image_nonempty, hℛ, true_and, mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, mem_insert]
  by_cases hxa : x = a <;> simp [hxa]

/-- Pushing a family forward along an embedding `f : X ↪ Y` commutes with
`PaperLib.Finset.familyCore`. -/
theorem familyCore_image_map {Y : Type*} [DecidableEq Y] (f : X ↪ Y) (ℛ : Finset (Finset X)) :
    familyCore (ℛ.image (Finset.map f)) = (familyCore ℛ).map f := by
  by_cases hℛ : ℛ.Nonempty
  · ext y
    simp only [mem_familyCore_iff, image_nonempty, hℛ, true_and, mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, mem_map]
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hEq⟩ S hS ↦ ⟨x, hx S hS, hEq⟩⟩
    obtain ⟨S₀, hS₀⟩ := hℛ
    obtain ⟨x, _, hEq⟩ := hy S₀ hS₀
    exact ⟨x, fun S hS ↦ by
      obtain ⟨x', hx'S, hEq'⟩ := hy S hS
      exact f.injective (hEq'.trans hEq.symm) ▸ hx'S, hEq⟩
  · rw [not_nonempty_iff_eq_empty.mp hℛ, image_empty, familyCore_empty, familyCore_empty,
      map_empty]

end FamilyCore

section RobustSunflower

/-- A finite family `ℛ ⊆ 𝒫(X)` is a `(γ, ε)`-robust sunflower if `2 ≤ #ℛ` and a `γ`-biased
random subset `A ⊆ X` satisfies `∃ S ∈ ℛ, S ⊆ A ∪ familyCore ℛ` with probability `≥ 1 - ε`. -/
@[expose]
def IsRobustSunflower {X : Type*} [Fintype X] [DecidableEq X]
    (ℛ : Finset (Finset X)) (γ ε : ℝ) : Prop :=
  2 ≤ #ℛ ∧ 1 - ε ≤ BooleanFunction.pBiasedMeasure γ
    {A : Finset X | ∃ S ∈ ℛ, S ⊆ A ∪ familyCore ℛ}

/-- Logical characterization of `PaperLib.Finset.IsRobustSunflower`. -/
@[grind =]
theorem isRobustSunflower_iff {X : Type*} [Fintype X] [DecidableEq X]
    (ℛ : Finset (Finset X)) (γ ε : ℝ) :
    IsRobustSunflower ℛ γ ε ↔
      2 ≤ #ℛ ∧ 1 - ε ≤ BooleanFunction.pBiasedMeasure γ
        {A : Finset X | ∃ S ∈ ℛ, S ⊆ A ∪ familyCore ℛ} := Iff.rfl

private lemma coveringEvent_eq_sdiff {X : Type*} [DecidableEq X] (ℛ : Finset (Finset X)) :
    {A : Finset X | ∃ S ∈ ℛ, S ⊆ A ∪ familyCore ℛ} =
      {A : Finset X | ∃ S ∈ ℛ, S \ familyCore ℛ ⊆ A} := by
  ext A
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · exact (mem_union.mp (h (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
  · by_cases hc : x ∈ familyCore ℛ
    · exact mem_union_right A hc
    · exact mem_union_left (familyCore ℛ) (h (mem_sdiff.mpr ⟨hx, hc⟩))

/-- Petal reformulation of `PaperLib.Finset.IsRobustSunflower`. -/
theorem isRobustSunflower_iff_sdiff {X : Type*} [Fintype X] [DecidableEq X]
    (ℛ : Finset (Finset X)) (γ ε : ℝ) :
    IsRobustSunflower ℛ γ ε ↔
      2 ≤ #ℛ ∧ 1 - ε ≤ BooleanFunction.pBiasedMeasure γ
        {A : Finset X | ∃ S ∈ ℛ, S \ familyCore ℛ ⊆ A} := by
  rw [isRobustSunflower_iff, coveringEvent_eq_sdiff]

/-- Every `(γ, ε)`-robust sunflower has cardinality at least `2`. -/
theorem IsRobustSunflower.card_ge_two {X : Type*} [Fintype X] [DecidableEq X]
    {ℛ : Finset (Finset X)} {γ ε : ℝ} (h : IsRobustSunflower ℛ γ ε) : 2 ≤ #ℛ := h.1

/-- Every `(γ, ε)`-robust sunflower is nonempty. -/
theorem IsRobustSunflower.nonempty {X : Type*} [Fintype X] [DecidableEq X]
    {ℛ : Finset (Finset X)} {γ ε : ℝ} (h : IsRobustSunflower ℛ γ ε) : ℛ.Nonempty :=
  card_pos.mp (by have := h.card_ge_two; omega)

/-- Monotonicity of `PaperLib.Finset.IsRobustSunflower` in `γ ∈ [0, 1]` and `ε`. -/
theorem IsRobustSunflower.mono {X : Type*} [Fintype X] [DecidableEq X]
    {ℛ : Finset (Finset X)} {γ₁ γ₂ ε₁ ε₂ : ℝ} (h : IsRobustSunflower ℛ γ₁ ε₁)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (hγ₂ : γ₂ ≤ 1) (hε : ε₁ ≤ ε₂) :
    IsRobustSunflower ℛ γ₂ ε₂ := by
  rw [isRobustSunflower_iff] at h ⊢
  have hUp : IsUpperSet {A : Finset X | ∃ S ∈ ℛ, S ⊆ A ∪ familyCore ℛ} :=
    fun _ _ hAB ⟨S, hS, hSA⟩ ↦ ⟨S, hS, hSA.trans (union_subset_union hAB Subset.rfl)⟩
  have hMono := BooleanFunction.monotoneOn_pBiasedMeasure hUp
    ⟨hγ₁, hγ.trans hγ₂⟩ ⟨hγ₁.trans hγ, hγ₂⟩ hγ
  exact ⟨h.1, by linarith [h.2]⟩

/-- Degenerate core-in-family case: if `2 ≤ #ℛ`, `familyCore ℛ ∈ ℛ`, and `0 ≤ ε`, then `ℛ` is a
`(γ, ε)`-robust sunflower for every `γ : ℝ`. -/
theorem isRobustSunflower_of_familyCore_mem {X : Type*} [Fintype X] [DecidableEq X]
    {ℛ : Finset (Finset X)} (hcard : 2 ≤ #ℛ) (hmem : familyCore ℛ ∈ ℛ)
    (γ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) : IsRobustSunflower ℛ γ ε := by
  rw [isRobustSunflower_iff]
  have hUniv : {A : Finset X | ∃ S ∈ ℛ, S ⊆ A ∪ familyCore ℛ} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ ⟨familyCore ℛ, hmem, subset_union_right⟩
  rw [hUniv, BooleanFunction.pBiasedMeasure_univ]
  exact ⟨hcard, by linarith⟩

/-- Point-insertion invariance: inserting `a` avoiding every `S ∈ ℛ` preserves
`PaperLib.Finset.IsRobustSunflower`. -/
theorem isRobustSunflower_image_insert_iff {X : Type*} [Fintype X] [DecidableEq X]
    {ℛ : Finset (Finset X)} {a : X} (ha : ∀ S ∈ ℛ, a ∉ S) (γ ε : ℝ) :
    IsRobustSunflower (ℛ.image (insert a)) γ ε ↔ IsRobustSunflower ℛ γ ε := by
  have hCardImg : #(ℛ.image (insert a)) = #ℛ := PaperLib.Finset.card_image_insert_of_notMem ha
  rw [isRobustSunflower_iff_sdiff, isRobustSunflower_iff_sdiff, hCardImg]
  by_cases hcard : 2 ≤ #ℛ
  · have hCore :=
      familyCore_image_insert (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hcard)) a
    have hEv : {A : Finset X | ∃ T ∈ ℛ.image (insert a),
          T \ familyCore (ℛ.image (insert a)) ⊆ A} =
        {A : Finset X | ∃ S ∈ ℛ, S \ familyCore ℛ ⊆ A} := by
      ext A
      simp only [Set.mem_ofPred_eq, mem_image, exists_exists_and_eq_and]
      refine exists_congr fun S ↦ and_congr_right fun hS ↦ ?_
      rw [hCore]
      have hEq : insert a S \ insert a (familyCore ℛ) = S \ familyCore ℛ := by
        ext x; simp only [mem_sdiff, mem_insert]
        exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx.resolve_left (fun h ↦ hnot (Or.inl h)), fun hc ↦
            hnot (Or.inr hc)⟩,
          fun ⟨hxS, hxc⟩ ↦ ⟨Or.inr hxS, by rintro (rfl | h); exacts [ha S hS hxS, hxc h]⟩⟩
      rw [hEq]
    rw [hEv]
  · simp [hcard]

/-- Disjoint-union invariance: taking the union with `Z` disjoint from every `B ∈ ℛ` preserves
`PaperLib.Finset.IsRobustSunflower`. -/
theorem isRobustSunflower_image_union_iff {X : Type*} [Fintype X] [DecidableEq X]
    (Z : Finset X) {ℛ : Finset (Finset X)} (hDisj : ∀ B ∈ ℛ, Disjoint B Z) (γ ε : ℝ) :
    IsRobustSunflower (ℛ.image (· ∪ Z)) γ ε ↔ IsRobustSunflower ℛ γ ε := by
  induction Z using Finset.induction_on generalizing ℛ with
  | empty => simp only [union_empty, image_id']
  | @insert a Z₀ ha ih =>
    have hDisj0 : ∀ B ∈ ℛ, Disjoint B Z₀ :=
      fun B hB ↦ disjoint_of_subset_right (subset_insert a Z₀) (hDisj B hB)
    have haMem : ∀ T ∈ ℛ.image (· ∪ Z₀), a ∉ T := fun T hT ↦ by
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hT
      exact mt (mem_union.mp ·) (by
        rintro (hBa | hZ₀)
        · exact disjoint_left.mp (hDisj B hB) hBa (mem_insert_self a Z₀)
        · exact ha hZ₀)
    have hImgEq : ℛ.image (· ∪ insert a Z₀) = (ℛ.image (· ∪ Z₀)).image (insert a) := by
      rw [image_image]
      refine image_congr fun B _ ↦ ?_
      ext x; simp [mem_union, mem_insert, or_comm]
    rw [hImgEq, isRobustSunflower_image_insert_iff haMem γ ε, ih hDisj0]

private lemma pBiasedMeasure_preimage_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X ↪ Y) (γ : ℝ) (ℰ : Set (Finset X)) :
    BooleanFunction.pBiasedMeasure γ
        {B : Finset Y | B.preimage f f.injective.injOn ∈ ℰ} =
      BooleanFunction.pBiasedMeasure γ ℰ := by
  classical
  -- Step 1: Decompose `Y` as `range f ⊔ (range f)ᶜ` so `pBiasedWeight` factors multiplicatively.
  let Z := {y : Y // y ∉ Set.range f}
  let ιZ : Z ↪ Y := Function.Embedding.subtype _
  let φ : Finset X × Finset Z → Finset Y := fun q ↦ q.1.map f ∪ q.2.map ιZ
  have hdisj : ∀ (A : Finset X) (C : Finset Z), Disjoint (A.map f) (C.map ιZ) :=
    fun A C ↦ disjoint_left.mpr fun y hA hC ↦ by
      obtain ⟨x, _, rfl⟩ := mem_map.mp hA; obtain ⟨z, _, hz⟩ := mem_map.mp hC
      exact z.property ⟨x, hz.symm⟩
  have hcardY : Fintype.card Y = Fintype.card X + Fintype.card Z := by
    have h1 : Fintype.card {y : Y // y ∈ Set.range f} = Fintype.card X :=
      Fintype.card_congr (Equiv.ofInjective f f.injective).symm
    have h2 := Fintype.card_subtype_compl (fun y : Y ↦ y ∈ Set.range f)
    rw [h1] at h2
    change Fintype.card Z = Fintype.card Y - Fintype.card X at h2
    have := Fintype.card_le_of_injective f f.injective
    omega
  have hW : ∀ A C, BooleanFunction.pBiasedWeight γ (φ (A, C)) =
      BooleanFunction.pBiasedWeight γ A * BooleanFunction.pBiasedWeight γ C := by
    intro A C
    have hC : #(φ (A, C)) = #A + #C := by
      rw [show φ (A, C) = A.map f ∪ C.map ιZ from rfl,
        card_union_of_disjoint (hdisj A C), card_map, card_map]
    have hSub : Fintype.card Y - (#A + #C) = (Fintype.card X - #A) + (Fintype.card Z - #C) := by
      have := card_le_univ A; have := card_le_univ C; omega
    rw [BooleanFunction.pBiasedWeight_def, BooleanFunction.pBiasedWeight_def,
      BooleanFunction.pBiasedWeight_def, hC, hSub, pow_add, pow_add]; ring
  let e : Finset Y ≃ Finset X × Finset Z :=
    { toFun := fun B ↦ (B.preimage f f.injective.injOn, B.subtype (· ∉ Set.range f))
      invFun := φ
      left_inv := fun B ↦ by
        ext y; simp only [φ, mem_union, mem_map, mem_preimage]
        by_cases hy : y ∈ Set.range f
        · obtain ⟨x, rfl⟩ := hy
          refine ⟨?_, fun hx ↦ Or.inl ⟨x, hx, rfl⟩⟩
          rintro (⟨x', hx', hfx⟩ | ⟨z, _, hzx⟩)
          · exact f.injective hfx ▸ hx'
          · exact False.elim (z.property ⟨x, hzx.symm⟩)
        · refine ⟨?_, fun hB ↦ Or.inr ⟨⟨y, hy⟩, mem_subtype.mpr hB, rfl⟩⟩
          rintro (⟨x, _, hfx⟩ | ⟨z, hz, rfl⟩)
          · exact False.elim (hy ⟨x, hfx⟩)
          · exact mem_subtype.mp hz
      right_inv := fun ⟨A, C⟩ ↦ Prod.ext
        (by
          ext x; simp only [φ, mem_preimage, mem_union, mem_map]
          refine ⟨?_, fun hx ↦ Or.inl ⟨x, hx, rfl⟩⟩
          rintro (⟨x', hx', hfx⟩ | ⟨z, _, hzx⟩)
          · exact f.injective hfx ▸ hx'
          · exact False.elim (z.property ⟨x, hzx.symm⟩))
        (by
          ext z; dsimp only [φ]
          rw [mem_subtype, mem_union, mem_map, mem_map]
          refine ⟨?_, fun hz ↦ Or.inr ⟨z, hz, rfl⟩⟩
          rintro (⟨a, _, hfa⟩ | ⟨z', hz', hEq⟩)
          · exact False.elim (z.property ⟨a, hfa⟩)
          · exact Subtype.ext hEq ▸ hz') }
  -- Step 2: Reindex the measure sum via `e` and marginalize out `Finset Z`.
  rw [BooleanFunction.pBiasedMeasure_def, BooleanFunction.pBiasedMeasure_def]
  have hSum :
      (∑ B : Finset Y, if B.preimage f f.injective.injOn ∈ ℰ then
          BooleanFunction.pBiasedWeight γ B else 0) =
        ∑ q : Finset X × Finset Z, if q.1 ∈ ℰ then
          BooleanFunction.pBiasedWeight γ q.1 * BooleanFunction.pBiasedWeight γ q.2 else 0 :=
    Fintype.sum_equiv e _ _ fun B ↦ by
      have hB : φ (e B) = B := e.left_inv B
      change (if (e B).1 ∈ ℰ then BooleanFunction.pBiasedWeight γ B else 0) =
        if (e B).1 ∈ ℰ then BooleanFunction.pBiasedWeight γ (e B).1 *
          BooleanFunction.pBiasedWeight γ (e B).2 else 0
      rw [← hW (e B).1 (e B).2, hB]
  simp only [Set.mem_ofPred_eq]
  rw [hSum, Fintype.sum_prod_type]
  have hFactor :
      (∑ A : Finset X, ∑ C : Finset Z, if A ∈ ℰ then
          BooleanFunction.pBiasedWeight γ A * BooleanFunction.pBiasedWeight γ C else 0) =
        (∑ A : Finset X, if A ∈ ℰ then BooleanFunction.pBiasedWeight γ A else 0) *
          (∑ C : Finset Z, BooleanFunction.pBiasedWeight γ C) := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun A _ ↦ by by_cases hA : A ∈ ℰ <;> simp [hA, ← Finset.mul_sum]
  rw [hFactor, BooleanFunction.sum_pBiasedWeight_eq_one, mul_one]

/-- Embedding invariance: pushing a family forward along `f : X ↪ Y` preserves
`PaperLib.Finset.IsRobustSunflower`. -/
theorem isRobustSunflower_image_map_iff {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X ↪ Y) (ℛ : Finset (Finset X)) (γ ε : ℝ) :
    IsRobustSunflower (ℛ.image (Finset.map f)) γ ε ↔ IsRobustSunflower ℛ γ ε := by
  rw [isRobustSunflower_iff_sdiff, isRobustSunflower_iff_sdiff,
    card_image_of_injective _ (Finset.map_injective f)]
  have hEv :
      {B : Finset Y | ∃ T ∈ ℛ.image (Finset.map f),
          T \ familyCore (ℛ.image (Finset.map f)) ⊆ B} =
        {B : Finset Y | B.preimage f f.injective.injOn ∈
          {A : Finset X | ∃ S ∈ ℛ, S \ familyCore ℛ ⊆ A}} := by
    ext B
    simp only [Set.mem_ofPred_eq, mem_image, exists_exists_and_eq_and, familyCore_image_map]
    refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
    rw [← map_sdiff]
    exact ⟨fun h x hx ↦ mem_preimage.mpr (h (mem_map_of_mem f hx)),
      fun h y hy ↦ by obtain ⟨x, hx, rfl⟩ := mem_map.mp hy; exact mem_preimage.mp (h hx)⟩
  rw [hEv, pBiasedMeasure_preimage_eq f γ]

end RobustSunflower

section Extraction

private lemma card_colorClass_eq {X : Type*} [Fintype X] [DecidableEq X]
    {m : ℕ} (hm : 1 ≤ m) (i : Fin m) (A : Finset X) :
    (#(Finset.univ.filter fun c : X → Fin m ↦ Finset.univ.filter (fun x ↦ c x = i) = A) : ℝ) =
      (m : ℝ) ^ Fintype.card X * BooleanFunction.pBiasedWeight (1 / (m : ℝ)) A := by
  classical
  let 𝒞 : Finset (X → Fin m) :=
    Finset.univ.filter fun c ↦ Finset.univ.filter (fun x ↦ c x = i) = A
  let G := {x : X // x ∉ A} → {j : Fin m // j ≠ i}
  have hEquiv : ↥𝒞 ≃ G :=
    { toFun := fun ⟨c, hc⟩ ⟨x, hx⟩ ↦ ⟨c x, fun hEq ↦ hx (by
        have hfil : Finset.univ.filter (fun y ↦ c y = i) = A := (mem_filter.mp hc).2
        rw [← hfil, mem_filter]; exact ⟨mem_univ x, hEq⟩)⟩
      invFun := fun g ↦ ⟨fun x ↦ if hx : x ∈ A then i else (g ⟨x, hx⟩).val,
        mem_filter.mpr ⟨mem_univ _, by
          ext x; simp only [mem_filter, mem_univ, true_and]
          split_ifs with hx
          · simp [hx]
          · exact ⟨fun hEq ↦ False.elim ((g ⟨x, hx⟩).property hEq), fun hA ↦ False.elim (hx hA)⟩⟩⟩
      left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext (funext fun x ↦ by
        by_cases hx : x ∈ A
        · have hfil : Finset.univ.filter (fun y ↦ c y = i) = A := (mem_filter.mp hc).2
          rw [← hfil, mem_filter] at hx; simp [hx.2]
        · simp [hx])
      right_inv := fun g ↦ funext fun ⟨x, hx⟩ ↦ Subtype.ext (by simp [hx]) }
  have hCardC : #𝒞 = (m - 1) ^ (Fintype.card X - #A) := by
    rw [← Fintype.card_coe 𝒞, Fintype.card_congr hEquiv, Fintype.card_fun,
      Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin]
    have hSing : Fintype.card {j : Fin m // j = i} = 1 := Fintype.card_unique
    rw [hSing]; simp
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hPow : (m : ℝ) ^ Fintype.card X = (m : ℝ) ^ #A * (m : ℝ) ^ (Fintype.card X - #A) := by
    rw [← pow_add, Nat.add_sub_of_le (card_le_univ A)]
  rw [show #(Finset.univ.filter fun c : X → Fin m ↦
      Finset.univ.filter (fun x ↦ c x = i) = A) = #𝒞 from rfl,
    hCardC, Nat.cast_pow, Nat.cast_sub hm, Nat.cast_one, BooleanFunction.pBiasedWeight_def,
    show (1 : ℝ) - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) by field_simp,
    one_div, inv_pow, div_pow, hPow]
  field_simp

/-- **Robust-to-Standard Sunflower Extraction** (Bell–Chueluecha–Warnke, 2021): every
`(1 / (2 * w), 1 / 2)`-robust sunflower `ℛ` satisfying `familyCore ℛ ∉ ℛ` contains a standard
`w`-petal sunflower `𝒮 ⊆ ℛ`. -/
theorem exists_isSunflower_of_isRobustSunflower {X : Type*} [Fintype X] [DecidableEq X]
    {ℛ : Finset (Finset X)} {w : ℕ}
    (hRob : IsRobustSunflower ℛ (1 / (2 * (w : ℝ))) (1 / 2))
    (hCore : familyCore ℛ ∉ ℛ) :
    ∃ 𝒮 ⊆ ℛ, #𝒮 = w ∧ Sunflower.IsSunflower (𝒮 : Set (Finset X)) := by
  classical
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact ⟨∅, empty_subset ℛ, card_empty, by simp⟩
  · -- Step 1: Translate `(1 / (2 * w), 1 / 2)`-robustness to `μ_{1 / (2w)}(ℰ) ≥ 1 / 2`.
    let m : ℕ := 2 * w
    have hm : 1 ≤ m := by omega
    let C : Finset X := familyCore ℛ
    let ℰ : Set (Finset X) := {A : Finset X | ∃ S ∈ ℛ, S \ C ⊆ A}
    have hMeas : (1 / 2 : ℝ) ≤ BooleanFunction.pBiasedMeasure (1 / (m : ℝ)) ℰ := by
      have h := (isRobustSunflower_iff_sdiff ℛ (1 / (2 * (w : ℝ))) (1 / 2)).mp hRob
      have hCast : (2 * (w : ℝ)) = (m : ℝ) := by simp [m, Nat.cast_mul]
      rw [hCast] at h; linarith [h.2]
    -- Step 2: Count colorings whose `i`-th color class lies in `ℰ` and double-count over `(c, i)`.
    have hColorCard : ∀ i : Fin m, (1 / 2 : ℝ) * (m : ℝ) ^ Fintype.card X ≤
        (#(Finset.univ.filter fun c : X → Fin m ↦ Finset.univ.filter (fun x ↦ c x = i) ∈ ℰ) :
          ℝ) := by
      intro i
      have hPart :
          #(Finset.univ.filter fun c : X → Fin m ↦ Finset.univ.filter (fun x ↦ c x = i) ∈ ℰ) =
            ∑ A ∈ Finset.univ.filter (· ∈ ℰ),
              #(Finset.univ.filter fun c : X → Fin m ↦
                Finset.univ.filter (fun x ↦ c x = i) = A) := by
        rw [← card_biUnion]
        · congr 1; ext c; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
          exact ⟨fun hc ↦ ⟨_, hc, rfl⟩, fun ⟨_, ha, hEq⟩ ↦ hEq ▸ ha⟩
        · intro A₁ _ A₂ _ hne; dsimp only [Function.onFun]; rw [disjoint_left]
          intro c hc₁ hc₂; rw [mem_filter] at hc₁ hc₂; exact hne (hc₁.2.symm.trans hc₂.2)
      rw [hPart, Nat.cast_sum]
      simp_rw [card_colorClass_eq hm i]
      rw [← Finset.mul_sum, show (∑ A ∈ Finset.univ.filter (· ∈ ℰ),
          BooleanFunction.pBiasedWeight (1 / (m : ℝ)) A) =
          BooleanFunction.pBiasedMeasure (1 / (m : ℝ)) ℰ by
        rw [BooleanFunction.pBiasedMeasure_def, ← Finset.sum_filter]]
      calc (1 / 2 : ℝ) * (m : ℝ) ^ Fintype.card X
          = (m : ℝ) ^ Fintype.card X * (1 / 2 : ℝ) := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hMeas (by positivity)
    have hSum : (w : ℝ) * (m : ℝ) ^ Fintype.card X ≤ ∑ c : X → Fin m,
        (#(Finset.univ.filter fun i : Fin m ↦ Finset.univ.filter (fun x ↦ c x = i) ∈ ℰ) : ℝ) := by
      have hL : (w : ℝ) * (m : ℝ) ^ Fintype.card X ≤ ∑ i : Fin m,
          (#(Finset.univ.filter fun c : X → Fin m ↦
            Finset.univ.filter (fun x ↦ c x = i) ∈ ℰ) : ℝ) := by
        calc (w : ℝ) * (m : ℝ) ^ Fintype.card X
            = ∑ _i : Fin m, (1 / 2 : ℝ) * (m : ℝ) ^ Fintype.card X := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
              simp only [m, Nat.cast_mul, Nat.cast_ofNat]; ring
          _ ≤ _ := sum_le_sum fun i _ ↦ hColorCard i
      refine hL.trans_eq ?_
      simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      exact sum_comm
    -- Step 3: Pigeonhole yields a `2w`-coloring hitting `ℰ` on a `w`-element color subset `I`.
    have hEx : ∃ c : X → Fin m, w ≤
        #(Finset.univ.filter fun i : Fin m ↦ Finset.univ.filter (fun x ↦ c x = i) ∈ ℰ) := by
      by_contra! hLt
      have hStrict : ∑ c : X → Fin m, (#(Finset.univ.filter fun i : Fin m ↦
            Finset.univ.filter (fun x ↦ c x = i) ∈ ℰ) : ℝ) < ∑ _c : X → Fin m, (w : ℝ) :=
        sum_lt_sum (fun c _ ↦ Nat.cast_le.mpr (hLt c).le)
          ⟨fun _ ↦ ⟨0, hm⟩, mem_univ _, Nat.cast_lt.mpr (hLt _)⟩
      have hCardFun : (∑ _c : X → Fin m, (w : ℝ)) = (w : ℝ) * (m : ℝ) ^ Fintype.card X := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        ring
      linarith
    obtain ⟨c, hc⟩ := hEx
    obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq hc
    -- Step 4: Choose one set per color in `I`; nonempty petals force distinctness and
    -- disjointness.
    have hIprop : ∀ i ∈ I, ∃ S ∈ ℛ, S \ C ⊆ Finset.univ.filter (fun x ↦ c x = i) :=
      fun i hi ↦ (mem_filter.mp (hIsub hi)).2
    choose S_of hS_mem hS_sub using hIprop
    let f : Fin m → Finset X := fun i ↦ if hi : i ∈ I then S_of i hi else ∅
    have hf_mem : ∀ i ∈ I, f i ∈ ℛ := fun i hi ↦ by simp [f, hi, hS_mem i hi]
    have hf_sub : ∀ i ∈ I, f i \ C ⊆ Finset.univ.filter (fun x ↦ c x = i) :=
      fun i hi ↦ by simp [f, hi, hS_sub i hi]
    have hf_inj : Set.InjOn f I := fun i hi j hj hEq ↦ by
      have hNe : (f i \ C).Nonempty :=
        sdiff_nonempty.mpr (familyCore_ssubset_of_notMem hCore (hf_mem i hi)).not_subset
      obtain ⟨x, hx⟩ := hNe
      exact ((mem_filter.mp (hf_sub i hi hx)).2).symm.trans
        (mem_filter.mp (hf_sub j hj (hEq ▸ hx))).2
    refine ⟨I.image f, fun S hS ↦ by obtain ⟨i, hi, rfl⟩ := mem_image.mp hS; exact hf_mem i hi,
      by rw [card_image_of_injOn hf_inj, hIcard], Sunflower.isSunflower_iff.mpr ⟨C, ?_⟩⟩
    refine (Sunflower.isSunflowerWithCore_iff).mp
      ((Sunflower.isSunflowerWithCore_iff_pairwise_disjoint_sdiff (fun S hS ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hS; exact familyCore_subset (hf_mem i hi))).mpr ?_)
    intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨i₁, hi₁, rfl⟩ := mem_image.mp hS₁
    obtain ⟨i₂, hi₂, rfl⟩ := mem_image.mp hS₂
    rw [disjoint_left]
    intro x hx₁ hx₂
    exact hne (congrArg f (((mem_filter.mp (hf_sub i₁ hi₁ hx₁)).2).symm.trans
      (mem_filter.mp (hf_sub i₂ hi₂ hx₂)).2))

/-- **`k`-Uniform Robust-to-Standard Extraction**: every `k`-uniform `(1 / (2 * w), 1 / 2)`-robust
sunflower contains a standard `w`-petal sunflower unconditionally. -/
theorem exists_isSunflower_of_isRobustSunflower_of_sized {X : Type*} [Fintype X] [DecidableEq X]
    {ℛ : Finset (Finset X)} {k w : ℕ} (hSized : (ℛ : Set (Finset X)).Sized k)
    (hRob : IsRobustSunflower ℛ (1 / (2 * (w : ℝ))) (1 / 2)) :
    ∃ 𝒮 ⊆ ℛ, #𝒮 = w ∧ Sunflower.IsSunflower (𝒮 : Set (Finset X)) :=
  exists_isSunflower_of_isRobustSunflower hRob (familyCore_notMem_of_sized hSized hRob.card_ge_two)

/-- **Boundary Counterexample**: for every `3 ≤ w`, `{{0}, {0, 1}}` on `Fin 2` is a
`(1 / (2 * w), 1 / 2)`-robust sunflower yet contains no `w`-petal sunflower, demonstrating that
`familyCore ℛ ∉ ℛ` cannot be omitted in `exists_isSunflower_of_isRobustSunflower`. -/
theorem exists_counterexample_robust_to_standard {w : ℕ} (hw : 3 ≤ w) :
    ∃ ℛ : Finset (Finset (Fin 2)),
      IsRobustSunflower ℛ (1 / (2 * (w : ℝ))) (1 / 2) ∧
        ¬ ∃ 𝒮 ⊆ ℛ, #𝒮 = w ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin 2))) := by
  let ℛ : Finset (Finset (Fin 2)) := {{0}, {0, 1}}
  have hCore : familyCore ℛ = {0} := by
    ext x
    rw [mem_familyCore_iff, mem_singleton]
    refine ⟨fun ⟨_, h⟩ ↦ mem_singleton.mp (h {0} (by simp [ℛ])),
      fun hx ↦ ⟨⟨{0}, by simp [ℛ]⟩, ?_⟩⟩
    rintro S hS; simp only [ℛ, mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl <;> simp [hx]
  refine ⟨ℛ, isRobustSunflower_of_familyCore_mem (by decide) (by rw [hCore]; simp [ℛ]) _
    (by norm_num), ?_⟩
  rintro ⟨𝒮, h𝒮sub, h𝒮card, _⟩
  have hle : #𝒮 ≤ #ℛ := card_le_card h𝒮sub
  have hℛ : #ℛ = 2 := by decide
  omega

/- Concrete positive and negative robust-sunflower example on `Fin 3`. -/
example :
    let ℛ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
    familyCore ℛ = {0} ∧ familyCore ℛ ∉ ℛ ∧
      BooleanFunction.pBiasedMeasure (1 / 2 : ℝ)
        {A : Finset (Fin 3) | ∃ S ∈ ℛ, S ⊆ A ∪ familyCore ℛ} = 3 / 4 ∧
      IsRobustSunflower ℛ (1 / 2) (1 / 4) ∧ ¬ IsRobustSunflower ℛ (1 / 2) (1 / 8) := by
  let ℛ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
  have hCore : familyCore ℛ = {0} := by
    ext x; simp only [mem_familyCore_iff, mem_insert, mem_singleton, ℛ]; fin_cases x <;> decide
  have hNotMem : familyCore ℛ ∉ ℛ := by rw [hCore]; decide
  have hMeas : BooleanFunction.pBiasedMeasure (1 / 2 : ℝ)
      {A : Finset (Fin 3) | ∃ S ∈ ℛ, S ⊆ A ∪ familyCore ℛ} = 3 / 4 := by
    rw [BooleanFunction.pBiasedMeasure_half,
      show #(Finset.univ.filter (· ∈ {A : Finset (Fin 3) | ∃ S ∈ ℛ, S ⊆ A ∪ familyCore ℛ})) = 6
        by rw [hCore]; decide,
      Fintype.card_fin]; norm_num
  refine ⟨hCore, hNotMem, hMeas, ?_, ?_⟩
  · rw [isRobustSunflower_iff]; refine ⟨by decide, ?_⟩; rw [hMeas]; norm_num
  · rw [isRobustSunflower_iff]; intro ⟨_, h⟩; rw [hMeas] at h; norm_num at h

end Extraction

end PaperLib.Finset

end
