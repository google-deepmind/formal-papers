module

public import PaperLib.Topology.BorsukUlam.TopologicalJoin
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Point-Set Topology, Embeddings, and Functoriality for Topological Joins

This module develops the point-set topology, canonical closed/open embeddings, functoriality,
homotopy invariance, symmetry, and contractibility criteria for `TopJoin`.

## Main declarations

- `TopJoin.height`, `TopJoin.compactSpace`, `TopJoin.instT2Space`,
  `TopJoin.instPathConnectedSpace`, `TopJoin.isPathConnected_univ`,
  `TopJoin.isClosedEmbedding_inl`, `TopJoin.isClosedEmbedding_inr`,
  `TopJoin.segMid`, `TopJoin.isOpenEmbedding_segMid`, `TopJoin.range_segMid`.
- `TopJoin.homeomorphEmptyRight`, `TopJoin.homeomorphEmptyLeft`, `TopJoin.map`,
  `TopJoin.map_injective`, `TopJoin.isClosedEmbedding_map`, `TopJoin.congrHomeomorph`,
  `TopJoin.homotopyCongr`, `TopJoin.homotopyEquivCongr`, `TopJoin.commHomeomorph`,
  `TopJoin.uliftHomeomorph`, `TopJoin.contractibleSpace_punit_right`,
  `TopJoin.contractibleSpace_punit_left`, `TopJoin.contractibleSpace_of_contractibleSpace_right`,
  `TopJoin.contractibleSpace_of_contractibleSpace_left`.

## References

* Kengo Okura, *On the Homotopy Type of the Polyhedral Join over the Independence Complex of a
  Forest*, arXiv:2303.11984 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set Topology unitInterval
open scoped ContinuousMap

universe u v w

namespace TopJoin

/-! ### Height, compactness, Hausdorff separation, path-connectedness, and embeddings -/

section HeightAndPointSet

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Canonical height projection `TopJoin X Y → I` sending `inl x` to `0`, `inr y` to `1`, and
`seg t x y` to `t`. -/
def height : C(TopJoin X Y, I) :=
  desc (ContinuousMap.const X 0) (ContinuousMap.const Y 1) ContinuousMap.fst
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem height_def :
    (height : TopJoin X Y → I) =
      desc (ContinuousMap.const X 0) (ContinuousMap.const Y 1) ContinuousMap.fst
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) := by
  rfl

@[simp, grind =]
theorem height_inl (x : X) : height (inl x : TopJoin X Y) = 0 := by rfl

@[simp, grind =]
theorem height_inr (y : Y) : height (inr y : TopJoin X Y) = 1 := by rfl

@[simp, grind =]
theorem height_seg (t : I) (x : X) (y : Y) : height (seg t x y) = t := by rfl

@[simp, grind =]
theorem height_eq_zero_iff {z : TopJoin X Y} : height z = 0 ↔ ∃ x : X, z = inl x := by
  induction z using ind with
  | hinl x => simp
  | hinr y =>
    simp only [height_inr, one_ne_zero, false_iff]
    rintro ⟨x, h⟩
    exact inl_ne_inr x y h.symm
  | hseg t x y =>
    simp only [height_seg]
    refine ⟨fun ht ↦ ⟨x, ?_⟩, fun ⟨_, hx'⟩ ↦ ?_⟩
    · rw [ht, seg_zero]
    · exact congrArg height hx'

@[simp, grind =]
theorem height_eq_one_iff {z : TopJoin X Y} : height z = 1 ↔ ∃ y : Y, z = inr y := by
  induction z using ind with
  | hinl x =>
    simp only [height_inl, zero_ne_one, false_iff]
    rintro ⟨y, h⟩
    exact inl_ne_inr x y h
  | hinr y => simp
  | hseg t x y =>
    simp only [height_seg]
    refine ⟨fun ht ↦ ⟨y, ?_⟩, fun ⟨_, hy'⟩ ↦ ?_⟩
    · rw [ht, seg_one]
    · exact congrArg height hy'

/-- The topological join of two compact spaces is compact. -/
theorem compactSpace [CompactSpace X] [CompactSpace Y] : CompactSpace (TopJoin X Y) :=
  @Quotient.compactSpace (Raw X Y) _ (setoid X Y) inferInstance

private def satOpenLeft (U : Set X) : Set (Raw X Y) :=
  Sum.inl '' U ∪
    Sum.inr '' (Sum.inr '' {p : I × X × Y | (p.1 : ℝ) < 1 / 2 ∧ p.2.1 ∈ U})

private def satOpenRight (V : Set Y) : Set (Raw X Y) :=
  Sum.inr '' (Sum.inl '' V) ∪
    Sum.inr '' (Sum.inr '' {p : I × X × Y | 1 / 2 < (p.1 : ℝ) ∧ p.2.2 ∈ V})

private def satOpenMid (W : Set (I × X × Y)) : Set (Raw X Y) :=
  Sum.inr '' (Sum.inr '' (W ∩ {p : I × X × Y | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1}))

private lemma isOpen_satOpenLeft {U : Set X} (hU : IsOpen U) :
    IsOpen (satOpenLeft (Y := Y) U) := by
  rw [satOpenLeft, isOpen_sum_iff]
  refine ⟨by simpa [preimage_image_eq _ Sum.inl_injective] using hU, ?_⟩
  rw [isOpen_sum_iff]
  refine ⟨?_, ?_⟩
  · have hemp : (Sum.inl : Y → Y ⊕ (I × X × Y)) ⁻¹'
        ((Sum.inr : Y ⊕ (I × X × Y) → Raw X Y) ⁻¹'
          (Sum.inl '' U ∪ Sum.inr '' (Sum.inr '' {p : I × X × Y |
            (p.1 : ℝ) < 1 / 2 ∧ p.2.1 ∈ U}))) = ∅ := by
      ext y; simp
    rw [hemp]
    exact isOpen_empty
  · have hsub : (Sum.inr : I × X × Y → Y ⊕ (I × X × Y)) ⁻¹'
        ((Sum.inr : Y ⊕ (I × X × Y) → Raw X Y) ⁻¹'
          (Sum.inl '' U ∪ Sum.inr '' (Sum.inr '' {p : I × X × Y |
            (p.1 : ℝ) < 1 / 2 ∧ p.2.1 ∈ U}))) =
        {p : I × X × Y | (p.1 : ℝ) < 1 / 2} ∩
          ((Prod.fst ∘ Prod.snd) ⁻¹' U) := by
      ext p
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, ⟨q, hq, h1⟩, h2⟩)
        · cases h
        · cases h2; cases h1; exact hq
      · intro hp
        exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [hsub]
    exact (isOpen_lt (continuous_subtypeVal.comp continuous_fst) continuous_const).inter
      (hU.preimage (continuous_fst.comp continuous_snd))

private lemma isOpen_satOpenRight {V : Set Y} (hV : IsOpen V) :
    IsOpen (satOpenRight (X := X) V) := by
  rw [satOpenRight, isOpen_sum_iff]
  refine ⟨?_, ?_⟩
  · have hemp : (Sum.inl : X → Raw X Y) ⁻¹' (Sum.inr '' (Sum.inl '' V) ∪
        Sum.inr '' (Sum.inr '' {p : I × X × Y | 1 / 2 < (p.1 : ℝ) ∧ p.2.2 ∈ V})) = ∅ := by
      ext x; simp
    rw [hemp]
    exact isOpen_empty
  · rw [isOpen_sum_iff]
    refine ⟨?_, ?_⟩
    · have hsub : (Sum.inl : Y → Y ⊕ (I × X × Y)) ⁻¹'
          ((Sum.inr : Y ⊕ (I × X × Y) → Raw X Y) ⁻¹'
            (Sum.inr '' (Sum.inl '' V) ∪ Sum.inr '' (Sum.inr '' {p : I × X × Y |
              1 / 2 < (p.1 : ℝ) ∧ p.2.2 ∈ V}))) = V := by
        ext y; simp
      rw [hsub]
      exact hV
    · have hsub : (Sum.inr : I × X × Y → Y ⊕ (I × X × Y)) ⁻¹'
          ((Sum.inr : Y ⊕ (I × X × Y) → Raw X Y) ⁻¹'
            (Sum.inr '' (Sum.inl '' V) ∪ Sum.inr '' (Sum.inr '' {p : I × X × Y |
              1 / 2 < (p.1 : ℝ) ∧ p.2.2 ∈ V}))) =
          {p : I × X × Y | 1 / 2 < (p.1 : ℝ)} ∩ ((Prod.snd ∘ Prod.snd) ⁻¹' V) := by
        ext p
        constructor
        · rintro (⟨_, ⟨_, _, h1⟩, h2⟩ | ⟨_, ⟨q, hq, h1⟩, h2⟩)
          · cases h2; cases h1
          · cases h2; cases h1; exact hq
        · intro hp
          exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [hsub]
      exact (isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_fst)).inter
        (hV.preimage (continuous_snd.comp continuous_snd))

private lemma isOpen_satOpenMid {W : Set (I × X × Y)} (hW : IsOpen W) :
    IsOpen (satOpenMid (X := X) (Y := Y) W) := by
  rw [satOpenMid, isOpen_sum_iff]
  refine ⟨?_, ?_⟩
  · have hemp : (Sum.inl : X → Raw X Y) ⁻¹'
        (Sum.inr '' (Sum.inr '' (W ∩ {p : I × X × Y | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1}))) = ∅ := by
      ext x; simp
    rw [hemp]
    exact isOpen_empty
  · rw [isOpen_sum_iff]
    refine ⟨?_, ?_⟩
    · have hemp : (Sum.inl : Y → Y ⊕ (I × X × Y)) ⁻¹'
          ((Sum.inr : Y ⊕ (I × X × Y) → Raw X Y) ⁻¹'
            (Sum.inr '' (Sum.inr '' (W ∩
              {p : I × X × Y | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1})))) = ∅ := by
        ext y; simp
      rw [hemp]
      exact isOpen_empty
    · have hsub : (Sum.inr : I × X × Y → Y ⊕ (I × X × Y)) ⁻¹'
          ((Sum.inr : Y ⊕ (I × X × Y) → Raw X Y) ⁻¹'
            (Sum.inr '' (Sum.inr '' (W ∩
              {p : I × X × Y | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1})))) =
          W ∩ ({p : I × X × Y | (0 : ℝ) < (p.1 : ℝ)} ∩
            {p : I × X × Y | (p.1 : ℝ) < 1}) := by
        ext p
        constructor
        · rintro ⟨_, ⟨q, hq, h1⟩, h2⟩
          cases h2; cases h1; exact ⟨hq.1, hq.2.1, hq.2.2⟩
        · intro hp
          exact ⟨_, ⟨p, ⟨hp.1, hp.2.1, hp.2.2⟩, rfl⟩, rfl⟩
      rw [hsub]
      exact hW.inter
        ((isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_fst)).inter
          (isOpen_lt (continuous_subtypeVal.comp continuous_fst) continuous_const))

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma mem_satOpenLeft_iff {U : Set X} {a : Raw X Y} :
    a ∈ satOpenLeft U ↔ match a with
      | .inl x => x ∈ U
      | .inr (.inl _) => False
      | .inr (.inr (t, x, _)) => (t : ℝ) < 1 / 2 ∧ x ∈ U := by
  rcases a with x | y | ⟨t, x, y⟩
  · constructor
    · rintro (⟨x', hx', h⟩ | ⟨_, _, h⟩)
      · exact (Sum.inl.inj h) ▸ hx'
      · cases h
    · intro hx; exact Or.inl ⟨x, hx, rfl⟩
  · constructor
    · rintro (⟨_, _, h⟩ | ⟨_, ⟨_, _, h1⟩, h2⟩)
      · cases h
      · cases h2; cases h1
    · exact False.elim
  · constructor
    · rintro (⟨_, _, h⟩ | ⟨_, ⟨p, hp, h1⟩, h2⟩)
      · cases h
      · cases h2; cases h1; exact hp
    · intro hp; exact Or.inr ⟨_, ⟨(t, x, y), hp, rfl⟩, rfl⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma mem_satOpenRight_iff {V : Set Y} {a : Raw X Y} :
    a ∈ satOpenRight V ↔ match a with
      | .inl _ => False
      | .inr (.inl y) => y ∈ V
      | .inr (.inr (t, _, y)) => 1 / 2 < (t : ℝ) ∧ y ∈ V := by
  rcases a with x | y | ⟨t, x, y⟩
  · constructor
    · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
    · exact False.elim
  · constructor
    · rintro (⟨_, ⟨y', hy', h1⟩, h2⟩ | ⟨_, ⟨_, _, h1⟩, h2⟩)
      · cases h2; cases h1; exact hy'
      · cases h2; cases h1
    · intro hy; exact Or.inl ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  · constructor
    · rintro (⟨_, ⟨_, _, h1⟩, h2⟩ | ⟨_, ⟨p, hp, h1⟩, h2⟩)
      · cases h2; cases h1
      · cases h2; cases h1; exact hp
    · intro hp; exact Or.inr ⟨_, ⟨(t, x, y), hp, rfl⟩, rfl⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma mem_satOpenMid_iff {W : Set (I × X × Y)} {a : Raw X Y} :
    a ∈ satOpenMid W ↔ match a with
      | .inl _ => False
      | .inr (.inl _) => False
      | .inr (.inr p) => p ∈ W ∧ 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 := by
  rcases a with x | y | ⟨t, x, y⟩
  · constructor
    · rintro ⟨_, _, h⟩; cases h
    · exact False.elim
  · constructor
    · rintro ⟨_, ⟨_, _, h1⟩, h2⟩; cases h2; cases h1
    · exact False.elim
  · constructor
    · rintro ⟨_, ⟨p, hp, h1⟩, h2⟩; cases h2; cases h1; exact hp
    · intro hp; exact ⟨_, ⟨(t, x, y), hp, rfl⟩, rfl⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma sat_satOpenLeft (U : Set X) :
    ∀ a b : Raw X Y, setoid X Y a b → (a ∈ satOpenLeft U ↔ b ∈ satOpenLeft U) := by
  intro a b hab
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  rcases a with x₁ | y₁ | ⟨t₁, x₁, y₁⟩ <;> rcases b with x₂ | y₂ | ⟨t₂, x₂, y₂⟩
  · simp [mem_satOpenLeft_iff, show x₁ = x₂ from hab]
  · exact False.elim hab
  · rcases hab with ⟨rfl, rfl⟩
    simp only [mem_satOpenLeft_iff, h0]
    exact ⟨fun h ↦ ⟨by norm_num, h⟩, fun h ↦ h.2⟩
  · exact False.elim hab
  · simp [mem_satOpenLeft_iff]
  · rcases hab with ⟨rfl, rfl⟩
    simp only [mem_satOpenLeft_iff, h1, false_iff, not_and]
    intro h; norm_num at h
  · rcases hab with ⟨rfl, rfl⟩
    simp only [mem_satOpenLeft_iff, h0]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by norm_num, h⟩⟩
  · rcases hab with ⟨rfl, rfl⟩
    simp only [mem_satOpenLeft_iff, h1, iff_false, not_and]
    intro h; norm_num at h
  · rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [mem_satOpenLeft_iff, h0]
    · simp only [mem_satOpenLeft_iff, h1]
      constructor <;> (rintro ⟨h, _⟩; norm_num at h)
    · rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma sat_satOpenRight (V : Set Y) :
    ∀ a b : Raw X Y, setoid X Y a b → (a ∈ satOpenRight V ↔ b ∈ satOpenRight V) := by
  intro a b hab
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  rcases a with x₁ | y₁ | ⟨t₁, x₁, y₁⟩ <;> rcases b with x₂ | y₂ | ⟨t₂, x₂, y₂⟩
  · simp [mem_satOpenRight_iff]
  · exact False.elim hab
  · rcases hab with ⟨rfl, rfl⟩
    simp only [mem_satOpenRight_iff, h0, false_iff, not_and]
    intro h; norm_num at h
  · exact False.elim hab
  · simp [mem_satOpenRight_iff, show y₁ = y₂ from hab]
  · rcases hab with ⟨rfl, rfl⟩
    simp only [mem_satOpenRight_iff, h1]
    exact ⟨fun h ↦ ⟨by norm_num, h⟩, fun h ↦ h.2⟩
  · rcases hab with ⟨rfl, rfl⟩
    simp only [mem_satOpenRight_iff, h0, iff_false, not_and]
    intro h; norm_num at h
  · rcases hab with ⟨rfl, rfl⟩
    simp only [mem_satOpenRight_iff, h1]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by norm_num, h⟩⟩
  · rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [mem_satOpenRight_iff, h0]
      constructor <;> (rintro ⟨h, _⟩; norm_num at h)
    · simp only [mem_satOpenRight_iff, h1]
    · rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma sat_satOpenMid (W : Set (I × X × Y)) :
    ∀ a b : Raw X Y, setoid X Y a b → (a ∈ satOpenMid W ↔ b ∈ satOpenMid W) := by
  intro a b hab
  rcases a with x₁ | y₁ | ⟨t₁, x₁, y₁⟩ <;> rcases b with x₂ | y₂ | ⟨t₂, x₂, y₂⟩
  · simp [mem_satOpenMid_iff]
  · exact False.elim hab
  · rcases hab with ⟨rfl, rfl⟩
    simp [mem_satOpenMid_iff]
  · exact False.elim hab
  · simp [mem_satOpenMid_iff]
  · rcases hab with ⟨rfl, rfl⟩
    simp [mem_satOpenMid_iff]
  · rcases hab with ⟨rfl, rfl⟩
    simp [mem_satOpenMid_iff]
  · rcases hab with ⟨rfl, rfl⟩
    simp [mem_satOpenMid_iff]
  · rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp [mem_satOpenMid_iff]
    · simp [mem_satOpenMid_iff]
    · rfl

private lemma isOpen_quotient_image_of_saturated {S : Set (Raw X Y)} (hS : IsOpen S)
    (hsat : ∀ a b : Raw X Y, setoid X Y a b → (a ∈ S ↔ b ∈ S)) :
    IsOpen (Quotient.mk (setoid X Y) '' S) := by
  change IsOpen (Quotient.mk (setoid X Y) ⁻¹' (Quotient.mk (setoid X Y) '' S))
  convert hS using 1
  ext a
  exact ⟨fun ⟨b, hb, hab⟩ ↦ (hsat b a (Quotient.exact hab)).1 hb, fun ha ↦ ⟨a, ha, rfl⟩⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma disjoint_quotient_image_of_saturated {S₁ S₂ : Set (Raw X Y)}
    (hsat : ∀ a b : Raw X Y, setoid X Y a b → (a ∈ S₁ ↔ b ∈ S₁)) (hd : Disjoint S₁ S₂) :
    Disjoint (Quotient.mk (setoid X Y) '' S₁) (Quotient.mk (setoid X Y) '' S₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  exact Set.disjoint_left.1 hd ((hsat a b (Quotient.exact hab.symm)).1 ha) hb

/-- The topological join of two Hausdorff (`T2Space`) spaces is Hausdorff, without any compactness
assumption. -/
instance instT2Space [T2Space X] [T2Space Y] : T2Space (TopJoin X Y) := by
  rw [t2Space_iff]
  intro z₁ z₂ hz
  by_cases hht : height z₁ ≠ height z₂
  · obtain ⟨U, V, hU, hV, hmU, hmV, hd⟩ := t2_separation hht
    exact ⟨height ⁻¹' U, height ⁻¹' V, hU.preimage height.continuous,
      hV.preimage height.continuous, hmU, hmV, hd.preimage height⟩
  · push Not at hht
    by_cases h0 : height z₁ = 0
    · obtain ⟨x₁, rfl⟩ := height_eq_zero_iff.1 h0
      obtain ⟨x₂, rfl⟩ := height_eq_zero_iff.1 (hht.symm.trans h0)
      have hx : x₁ ≠ x₂ := fun h ↦ hz (congrArg inl h)
      obtain ⟨U, V, hU, hV, hx₁, hx₂, hd⟩ := t2_separation hx
      refine ⟨Quotient.mk (setoid X Y) '' satOpenLeft U,
        Quotient.mk (setoid X Y) '' satOpenLeft V,
        isOpen_quotient_image_of_saturated (isOpen_satOpenLeft hU) (sat_satOpenLeft U),
        isOpen_quotient_image_of_saturated (isOpen_satOpenLeft hV) (sat_satOpenLeft V),
        ⟨.inl x₁, mem_satOpenLeft_iff.2 hx₁, rfl⟩,
        ⟨.inl x₂, mem_satOpenLeft_iff.2 hx₂, rfl⟩,
        disjoint_quotient_image_of_saturated (sat_satOpenLeft U) ?_⟩
      rw [Set.disjoint_left]
      intro a ha hb
      rcases a with x | y | ⟨t, x, y⟩
      · simp only [mem_satOpenLeft_iff] at ha hb; exact Set.disjoint_left.1 hd ha hb
      · simp only [mem_satOpenLeft_iff] at ha
      · simp only [mem_satOpenLeft_iff] at ha hb; exact Set.disjoint_left.1 hd ha.2 hb.2
    · by_cases h1 : height z₁ = 1
      · obtain ⟨y₁, rfl⟩ := height_eq_one_iff.1 h1
        obtain ⟨y₂, rfl⟩ := height_eq_one_iff.1 (hht.symm.trans h1)
        have hy : y₁ ≠ y₂ := fun h ↦ hz (congrArg inr h)
        obtain ⟨U, V, hU, hV, hy₁, hy₂, hd⟩ := t2_separation hy
        refine ⟨Quotient.mk (setoid X Y) '' satOpenRight U,
          Quotient.mk (setoid X Y) '' satOpenRight V,
          isOpen_quotient_image_of_saturated (isOpen_satOpenRight hU) (sat_satOpenRight U),
          isOpen_quotient_image_of_saturated (isOpen_satOpenRight hV) (sat_satOpenRight V),
          ⟨.inr (.inl y₁), mem_satOpenRight_iff.2 hy₁, rfl⟩,
          ⟨.inr (.inl y₂), mem_satOpenRight_iff.2 hy₂, rfl⟩,
          disjoint_quotient_image_of_saturated (sat_satOpenRight U) ?_⟩
        rw [Set.disjoint_left]
        intro a ha hb
        rcases a with x | y | ⟨t, x, y⟩
        · simp only [mem_satOpenRight_iff] at ha
        · simp only [mem_satOpenRight_iff] at ha hb; exact Set.disjoint_left.1 hd ha hb
        · simp only [mem_satOpenRight_iff] at ha hb; exact Set.disjoint_left.1 hd ha.2 hb.2
      · have h_open : ∀ z : TopJoin X Y, height z ≠ 0 → height z ≠ 1 →
            ∃ (t : I) (x : X) (y : Y), 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ z = seg t x y := by
          intro z hz0 hz1
          induction z using ind with
          | hinl x => exact absurd (height_inl x) hz0
          | hinr y => exact absurd (height_inr y) hz1
          | hseg t x y =>
            have ht0 : t ≠ 0 := by simpa using hz0
            have ht1 : t ≠ 1 := by simpa using hz1
            exact ⟨t, x, y, lt_of_le_of_ne t.property.1 fun h ↦ ht0 (Subtype.ext h.symm),
              lt_of_le_of_ne t.property.2 fun h ↦ ht1 (Subtype.ext h), rfl⟩
        obtain ⟨t₁, x₁, y₁, ht₁0, ht₁1, rfl⟩ := h_open z₁ h0 h1
        obtain ⟨t₂, x₂, y₂, ht₂0, ht₂1, rfl⟩ := h_open z₂ (hht ▸ h0) (hht ▸ h1)
        have hp : (t₁, x₁, y₁) ≠ (t₂, x₂, y₂) := fun h ↦ by
          apply hz; cases h; rfl
        obtain ⟨U, V, hU, hV, hp₁, hp₂, hd⟩ := t2_separation hp
        refine ⟨Quotient.mk (setoid X Y) '' satOpenMid U,
          Quotient.mk (setoid X Y) '' satOpenMid V,
          isOpen_quotient_image_of_saturated (isOpen_satOpenMid hU) (sat_satOpenMid U),
          isOpen_quotient_image_of_saturated (isOpen_satOpenMid hV) (sat_satOpenMid V),
          ⟨.inr (.inr (t₁, x₁, y₁)), mem_satOpenMid_iff.2 ⟨hp₁, ht₁0, ht₁1⟩, rfl⟩,
          ⟨.inr (.inr (t₂, x₂, y₂)), mem_satOpenMid_iff.2 ⟨hp₂, ht₂0, ht₂1⟩, rfl⟩,
          disjoint_quotient_image_of_saturated (sat_satOpenMid U) ?_⟩
        rw [Set.disjoint_left]
        intro a ha hb
        rcases a with x | y | p
        · simp only [mem_satOpenMid_iff] at ha
        · simp only [mem_satOpenMid_iff] at ha
        · simp only [mem_satOpenMid_iff] at ha hb; exact Set.disjoint_left.1 hd ha.1 hb.1

private def segPath (x : X) (y : Y) : Path (inl x : TopJoin X Y) (inr y) where
  toFun t := seg t x y
  continuous_toFun := continuous_seg.comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : I ↦ (x, y)))
  source' := seg_zero x y
  target' := seg_one x y

/-- The topological join of two nonempty spaces is path-connected. -/
instance instPathConnectedSpace [Nonempty X] [Nonempty Y] :
    PathConnectedSpace (TopJoin X Y) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have joined_inl (z : TopJoin X Y) : Joined (inl x₀) z := by
    induction z using ind with
    | hinl x => exact Joined.trans ⟨segPath x₀ y₀⟩ ⟨(segPath x y₀).symm⟩
    | hinr y => exact ⟨segPath x₀ y⟩
    | hseg t x y =>
      have h1 : Joined (inl x₀) (inl x : TopJoin X Y) :=
        Joined.trans ⟨segPath x₀ y₀⟩ ⟨(segPath x y₀).symm⟩
      refine h1.trans ⟨{
        toFun := fun s ↦ seg ⟨(s : ℝ) * (t : ℝ), mul_nonneg s.property.1 t.property.1,
          (mul_le_of_le_one_left t.property.1 s.property.2).trans t.property.2⟩ x y
        continuous_toFun := continuous_seg.comp
          ((Continuous.subtype_mk (continuous_subtypeVal.mul continuous_const) _).prodMk
            (continuous_const : Continuous fun _ : I ↦ (x, y)))
        source' := by simp
        target' := by simp }⟩
  exact ⟨⟨inl x₀⟩, fun a b ↦ (joined_inl a).symm.trans (joined_inl b)⟩

/-- For nonempty spaces `X` and `Y`, `Set.univ : Set (TopJoin X Y)` is path-connected. -/
theorem isPathConnected_univ [Nonempty X] [Nonempty Y] :
    IsPathConnected (univ : Set (TopJoin X Y)) :=
  _root_.isPathConnected_univ

/-- The left endpoint inclusion `TopJoin.inl : X → TopJoin X Y` is a closed embedding for any
topological spaces `X` and `Y`. -/
theorem isClosedEmbedding_inl : IsClosedEmbedding (@inl X Y) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_inl inl_injective ?_
  intro C hC
  rw [← isOpen_compl_iff]
  change IsOpen (Quotient.mk (setoid X Y) ⁻¹' (inl '' C)ᶜ)
  rw [preimage_compl, isOpen_compl_iff]
  have hpre : Quotient.mk (setoid X Y) ⁻¹' (inl '' C) =
      Sum.inl '' C ∪ Sum.inr '' (Sum.inr '' ({(0 : I)} ×ˢ C ×ˢ (univ : Set Y))) := by
    ext a
    rcases a with x | y | ⟨t, x, y⟩
    · constructor
      · rintro ⟨x', hx', hx⟩
        exact Or.inl ⟨x, (inl_injective hx).symm ▸ hx', rfl⟩
      · rintro (⟨x', hx', h⟩ | ⟨_, _, h⟩)
        · exact ⟨x', hx', congrArg inl (Sum.inl.inj h)⟩
        · cases h
    · constructor
      · rintro ⟨x, _, h⟩
        exact False.elim (inl_ne_inr x y h)
      · rintro (⟨_, _, h⟩ | ⟨_, ⟨_, _, h1⟩, h2⟩)
        · cases h
        · cases h2; cases h1
    · constructor
      · rintro ⟨x', hx', h⟩
        have hseg : seg t x y = inl x' := h.symm
        have ht : t = 0 := by simpa using congrArg height hseg
        subst ht
        rw [seg_zero, inl_inj] at hseg
        exact Or.inr ⟨_, ⟨(0, x, y), ⟨rfl, hseg ▸ hx', mem_univ y⟩, rfl⟩, rfl⟩
      · rintro (⟨_, _, h⟩ | ⟨_, ⟨⟨_, x', y'⟩, ⟨ht, hx', _⟩, h1⟩, h2⟩)
        · cases h
        · cases h2; cases h1
          have ht0 : (t : I) = 0 := ht
          subst ht0
          exact ⟨x, hx', (seg_zero x y).symm⟩
  rw [hpre]
  refine IsClosed.union ?_ ?_
  · rw [isClosed_sum_iff]
    refine ⟨?_, ?_⟩
    · have hsub : (Sum.inl : X → Raw X Y) ⁻¹' (Sum.inl '' C) = C :=
        preimage_image_eq C Sum.inl_injective
      rw [hsub]; exact hC
    · have hemp : (Sum.inr : Y ⊕ (I × X × Y) → Raw X Y) ⁻¹' (Sum.inl '' C) = ∅ := by ext; simp
      rw [hemp]; exact isClosed_empty
  · rw [isClosed_sum_iff]
    refine ⟨?_, ?_⟩
    · have hemp : (Sum.inl : X → Raw X Y) ⁻¹'
          (Sum.inr '' (Sum.inr '' ({(0 : I)} ×ˢ C ×ˢ (univ : Set Y)))) = ∅ := by ext; simp
      rw [hemp]; exact isClosed_empty
    · rw [isClosed_sum_iff]
      refine ⟨?_, ?_⟩
      · have hemp : (Sum.inl : Y → Y ⊕ (I × X × Y)) ⁻¹'
            ((Sum.inr : Y ⊕ (I × X × Y) → Raw X Y) ⁻¹'
              (Sum.inr '' (Sum.inr '' ({(0 : I)} ×ˢ C ×ˢ (univ : Set Y))))) = ∅ := by
          ext; simp
        rw [hemp]; exact isClosed_empty
      · have hsub : (Sum.inr : I × X × Y → Y ⊕ (I × X × Y)) ⁻¹'
            ((Sum.inr : Y ⊕ (I × X × Y) → Raw X Y) ⁻¹'
              (Sum.inr '' (Sum.inr '' ({(0 : I)} ×ˢ C ×ˢ (univ : Set Y))))) =
            {(0 : I)} ×ˢ C ×ˢ (univ : Set Y) := by
          ext p
          constructor
          · rintro ⟨_, ⟨q, hq, h1⟩, h2⟩; cases h2; cases h1; exact hq
          · intro hp; exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        rw [hsub]
        exact isClosed_singleton.prod (hC.prod isClosed_univ)

/-- The right endpoint inclusion `TopJoin.inr : Y → TopJoin X Y` is a closed embedding for any
topological spaces `X` and `Y`. -/
theorem isClosedEmbedding_inr : IsClosedEmbedding (@inr X Y) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_inr inr_injective ?_
  intro D hD
  rw [← isOpen_compl_iff]
  change IsOpen (Quotient.mk (setoid X Y) ⁻¹' (inr '' D)ᶜ)
  rw [preimage_compl, isOpen_compl_iff]
  have hpre : Quotient.mk (setoid X Y) ⁻¹' (inr '' D) =
      Sum.inr '' (Sum.inl '' D) ∪
        Sum.inr '' (Sum.inr '' ({(1 : I)} ×ˢ (univ : Set X) ×ˢ D)) := by
    ext a
    rcases a with x | y | ⟨t, x, y⟩
    · constructor
      · rintro ⟨y, _, h⟩
        exact False.elim (inl_ne_inr x y h.symm)
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
    · constructor
      · rintro ⟨y', hy', hy⟩
        exact Or.inl ⟨_, ⟨y, (inr_injective hy).symm ▸ hy', rfl⟩, rfl⟩
      · rintro (⟨_, ⟨y', hy', h1⟩, h2⟩ | ⟨_, ⟨_, _, h1⟩, h2⟩)
        · cases h2; exact ⟨y', hy', congrArg inr (Sum.inl.inj h1)⟩
        · cases h2; cases h1
    · constructor
      · rintro ⟨y', hy', h⟩
        have hseg : seg t x y = inr y' := h.symm
        have ht : t = 1 := by simpa using congrArg height hseg
        subst ht
        rw [seg_one, inr_inj] at hseg
        exact Or.inr ⟨_, ⟨(1, x, y), ⟨rfl, mem_univ x, hseg ▸ hy'⟩, rfl⟩, rfl⟩
      · rintro (⟨_, ⟨_, _, h1⟩, h2⟩ | ⟨_, ⟨⟨_, x', y'⟩, ⟨ht, _, hy'⟩, h1⟩, h2⟩)
        · cases h2; cases h1
        · cases h2; cases h1
          have ht1 : (t : I) = 1 := ht
          subst ht1
          exact ⟨y, hy', (seg_one x y).symm⟩
  rw [hpre]
  refine IsClosed.union ?_ ?_
  · rw [isClosed_sum_iff]
    refine ⟨?_, ?_⟩
    · have hemp : (Sum.inl : X → Raw X Y) ⁻¹' (Sum.inr '' (Sum.inl '' D)) = ∅ := by ext; simp
      rw [hemp]; exact isClosed_empty
    · rw [isClosed_sum_iff]
      refine ⟨?_, ?_⟩
      · have hsub : (Sum.inl : Y → Y ⊕ (I × X × Y)) ⁻¹'
            ((Sum.inr : Y ⊕ (I × X × Y) → Raw X Y) ⁻¹' (Sum.inr '' (Sum.inl '' D))) = D := by
          ext y
          constructor
          · rintro ⟨_, ⟨y', hy', h1⟩, h2⟩; cases h2; cases h1; exact hy'
          · intro hy; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [hsub]; exact hD
      · have hemp : (Sum.inr : I × X × Y → Y ⊕ (I × X × Y)) ⁻¹'
            ((Sum.inr : Y ⊕ (I × X × Y) → Raw X Y) ⁻¹' (Sum.inr '' (Sum.inl '' D))) = ∅ := by
          ext; simp
        rw [hemp]; exact isClosed_empty
  · rw [isClosed_sum_iff]
    refine ⟨?_, ?_⟩
    · have hemp : (Sum.inl : X → Raw X Y) ⁻¹'
          (Sum.inr '' (Sum.inr '' ({(1 : I)} ×ˢ (univ : Set X) ×ˢ D))) = ∅ := by ext; simp
      rw [hemp]; exact isClosed_empty
    · rw [isClosed_sum_iff]
      refine ⟨?_, ?_⟩
      · have hemp : (Sum.inl : Y → Y ⊕ (I × X × Y)) ⁻¹'
            ((Sum.inr : Y ⊕ (I × X × Y) → Raw X Y) ⁻¹'
              (Sum.inr '' (Sum.inr '' ({(1 : I)} ×ˢ (univ : Set X) ×ˢ D)))) = ∅ := by
          ext; simp
        rw [hemp]; exact isClosed_empty
      · have hsub : (Sum.inr : I × X × Y → Y ⊕ (I × X × Y)) ⁻¹'
            ((Sum.inr : Y ⊕ (I × X × Y) → Raw X Y) ⁻¹'
              (Sum.inr '' (Sum.inr '' ({(1 : I)} ×ˢ (univ : Set X) ×ˢ D)))) =
            {(1 : I)} ×ˢ (univ : Set X) ×ˢ D := by
          ext p
          constructor
          · rintro ⟨_, ⟨q, hq, h1⟩, h2⟩; cases h2; cases h1; exact hq
          · intro hp; exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        rw [hsub]
        exact isClosed_singleton.prod (isClosed_univ.prod hD)

/-- Canonical interior segment map `(0, 1) × X × Y → TopJoin X Y` sending `(t, x, y)` to
`seg ⟨t, ...⟩ x y`. -/
def segMid : C(Ioo (0 : ℝ) 1 × X × Y, TopJoin X Y) where
  toFun p := seg ⟨p.1.val, p.1.property.1.le, p.1.property.2.le⟩ p.2.1 p.2.2
  continuous_toFun := continuous_seg.comp
    ((Continuous.subtype_mk (continuous_subtypeVal.comp continuous_fst) _).prodMk continuous_snd)

@[simp, grind =]
theorem segMid_apply (p : Ioo (0 : ℝ) 1 × X × Y) :
    segMid p = seg ⟨p.1.val, p.1.property.1.le, p.1.property.2.le⟩ p.2.1 p.2.2 := by rfl

/-- The interior join map `segMid : (0, 1) × X × Y → TopJoin X Y` is an open embedding. -/
theorem isOpenEmbedding_segMid : IsOpenEmbedding (segMid (X := X) (Y := Y)) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap segMid.continuous ?_ ?_
  · rintro ⟨⟨t₁, ht₁⟩, x₁, y₁⟩ ⟨⟨t₂, ht₂⟩, x₂, y₂⟩ h
    rcases Quotient.exact h with ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨ht, rfl, rfl⟩
    · exact False.elim (ht₁.1.ne' (congrArg (fun t : I ↦ (t : ℝ)) h0))
    · exact False.elim (ht₁.2.ne (congrArg (fun t : I ↦ (t : ℝ)) h1))
    · obtain rfl : t₁ = t₂ := congrArg (fun t : I ↦ (t : ℝ)) ht
      rfl
  · intro U hU
    let ιI : Ioo (0 : ℝ) 1 → I := fun t ↦ ⟨t.val, t.property.1.le, t.property.2.le⟩
    have hιI : IsOpenEmbedding ιI := by
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_subtypeVal.subtype_mk _)
        (fun a b h ↦ Subtype.ext (congrArg (fun t : I ↦ (t : ℝ)) h)) fun V hV ↦ ?_
      obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 hV
      have himg : ιI '' V = Subtype.val ⁻¹' (W ∩ Ioo (0 : ℝ) 1) := by
        ext t
        constructor
        · rintro ⟨s, hs, rfl⟩
          rw [← hWV] at hs
          exact ⟨hs, s.property⟩
        · rintro ⟨htW, htIoo⟩
          refine ⟨⟨t.val, htIoo⟩, ?_, Subtype.ext rfl⟩
          rw [← hWV]
          exact htW
      rw [himg]
      exact (hW.inter isOpen_Ioo).preimage continuous_subtypeVal
    let ι : Ioo (0 : ℝ) 1 × X × Y → I × X × Y := fun p ↦ (ιI p.1, p.2)
    have hι : IsOpenEmbedding ι := hιI.prodMap IsOpenEmbedding.id
    have hW : IsOpen (ι '' U) := hι.isOpenMap U hU
    have himg : segMid '' U = Quotient.mk (setoid X Y) '' satOpenMid (ι '' U) := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨.inr (.inr (ι p)), mem_satOpenMid_iff.2 ⟨⟨p, hp, rfl⟩, p.1.property.1,
            p.1.property.2⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        rcases a with x | y | ⟨t, x, y⟩
        · exact False.elim (mem_satOpenMid_iff.1 ha)
        · exact False.elim (mem_satOpenMid_iff.1 ha)
        · obtain ⟨⟨p, hp, hp_eq⟩, _⟩ := mem_satOpenMid_iff.1 ha
          exact ⟨p, hp, congrArg (fun q : I × X × Y ↦ seg q.1 q.2.1 q.2.2) hp_eq⟩
    rw [himg]
    exact isOpen_quotient_image_of_saturated (isOpen_satOpenMid hW) (sat_satOpenMid (ι '' U))

theorem range_segMid :
    range (segMid (X := X) (Y := Y)) =
      {z : TopJoin X Y | 0 < (height z : ℝ) ∧ (height z : ℝ) < 1} := by
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  ext z
  induction z using ind with
  | hinl x =>
    simp only [mem_range, mem_ofPred_eq, height_inl, h0]
    constructor
    · rintro ⟨⟨⟨u, hu⟩, x', y'⟩, hp⟩
      have heq : u = 0 := by
        simpa [h0] using congrArg (fun w : TopJoin X Y ↦ (height w : ℝ)) hp
      exact absurd heq hu.1.ne'
    · rintro ⟨hlt, _⟩
      exact absurd hlt (lt_irrefl 0)
  | hinr y =>
    simp only [mem_range, mem_ofPred_eq, height_inr, h1]
    constructor
    · rintro ⟨⟨⟨u, hu⟩, x', y'⟩, hp⟩
      have heq : u = 1 := by
        simpa [h1] using congrArg (fun w : TopJoin X Y ↦ (height w : ℝ)) hp
      exact absurd heq hu.2.ne
    · rintro ⟨_, hlt⟩
      exact absurd hlt (lt_irrefl 1)
  | hseg t x y =>
    constructor
    · rintro ⟨⟨⟨u, hu⟩, x', y'⟩, hp⟩
      have ht : (t : ℝ) = u := by
        simpa using (congrArg (fun w : TopJoin X Y ↦ (height w : ℝ)) hp).symm
      simp only [mem_ofPred_eq, height_seg, ht]
      exact hu
    · rintro ⟨hlt0, hlt1⟩
      exact ⟨(⟨t, hlt0, hlt1⟩, x, y), rfl⟩

end HeightAndPointSet

/-! ### Empty endpoints, functoriality, homotopy congruence, and contractibility -/

section FunctorialAndHomotopy

/-- Homeomorphism `TopJoin X Y ≃ₜ X` when `Y` is empty. -/
def homeomorphEmptyRight {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty Y] :
    TopJoin X Y ≃ₜ X where
  toFun := desc (ContinuousMap.id X) ⟨isEmptyElim, continuous_of_discreteTopology⟩
    ⟨fun p ↦ isEmptyElim p.2.2, continuous_of_discreteTopology⟩
    (fun _ y ↦ isEmptyElim y) (fun _ y ↦ isEmptyElim y)
  invFun := inl
  left_inv z := by
    induction z using ind with
    | hinl x => rfl
    | hinr y => exact isEmptyElim y
    | hseg t x y => exact isEmptyElim y
  right_inv _ := rfl
  continuous_toFun := (desc _ _ _ _ _).continuous
  continuous_invFun := continuous_inl

@[simp, grind =]
theorem homeomorphEmptyRight_inl {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [IsEmpty Y] (x : X) : homeomorphEmptyRight (inl x : TopJoin X Y) = x := by rfl

@[simp, grind =]
theorem homeomorphEmptyRight_symm_apply {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [IsEmpty Y] (x : X) : (homeomorphEmptyRight (X := X) (Y := Y)).symm x = inl x := by rfl

/-- Homeomorphism `TopJoin X Y ≃ₜ Y` when `X` is empty. -/
def homeomorphEmptyLeft {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty X] :
    TopJoin X Y ≃ₜ Y where
  toFun := desc ⟨isEmptyElim, continuous_of_discreteTopology⟩ (ContinuousMap.id Y)
    ⟨fun p ↦ isEmptyElim p.2.1, continuous_of_discreteTopology⟩
    (fun x _ ↦ isEmptyElim x) (fun x _ ↦ isEmptyElim x)
  invFun := inr
  left_inv z := by
    induction z using ind with
    | hinl x => exact isEmptyElim x
    | hinr y => rfl
    | hseg t x y => exact isEmptyElim x
  right_inv _ := rfl
  continuous_toFun := (desc _ _ _ _ _).continuous
  continuous_invFun := continuous_inr

@[simp, grind =]
theorem homeomorphEmptyLeft_inr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [IsEmpty X] (y : Y) : homeomorphEmptyLeft (inr y : TopJoin X Y) = y := by rfl

@[simp, grind =]
theorem homeomorphEmptyLeft_symm_apply {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [IsEmpty X] (y : Y) : (homeomorphEmptyLeft (X := X) (Y := Y)).symm y = inr y := by rfl

section MapAndCongr

variable {X Y : Type u} {X' Y' : Type v}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

/-- Functorial action of `TopJoin` on pairs of continuous maps `C(X, X')` and `C(Y, Y')`. -/
def map (f : C(X, X')) (g : C(Y, Y')) : C(TopJoin X Y, TopJoin X' Y') :=
  desc ⟨inl ∘ f, continuous_inl.comp f.continuous⟩ ⟨inr ∘ g, continuous_inr.comp g.continuous⟩
    ⟨fun p ↦ seg p.1 (f p.2.1) (g p.2.2),
      continuous_seg.comp (continuous_fst.prodMk
        ((f.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (g.continuous.comp (continuous_snd.comp continuous_snd))))⟩
    (fun x y ↦ seg_zero (f x) (g y)) (fun x y ↦ seg_one (f x) (g y))

@[simp, grind =]
theorem map_inl (f : C(X, X')) (g : C(Y, Y')) (x : X) :
    map f g (inl x) = inl (f x) := by rfl

@[simp, grind =]
theorem map_inr (f : C(X, X')) (g : C(Y, Y')) (y : Y) :
    map f g (inr y) = inr (g y) := by rfl

@[simp, grind =]
theorem map_seg (f : C(X, X')) (g : C(Y, Y')) (t : I) (x : X) (y : Y) :
    map f g (seg t x y) = seg t (f x) (g y) := by rfl

@[simp, grind =]
theorem map_id :
    map (ContinuousMap.id X) (ContinuousMap.id Y) = ContinuousMap.id (TopJoin X Y) := by
  ext z; induction z using ind <;> rfl

theorem map_comp {X'' Y'' : Type w} [TopologicalSpace X''] [TopologicalSpace Y'']
    (f₂ : C(X', X'')) (f₁ : C(X, X')) (g₂ : C(Y', Y'')) (g₁ : C(Y, Y')) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) := by
  ext z; induction z using ind <;> rfl

/-- If `f` and `g` are injective, then `TopJoin.map f g` is injective. -/
theorem map_injective {f : C(X, X')} {g : C(Y, Y')}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (map f g) := by
  intro z₁ z₂ h
  induction z₁ using ind with
  | hinl x₁ =>
    induction z₂ using ind with
    | hinl x₂ =>
      exact congrArg inl (hf (inl_injective (X := X') (Y := Y') (by simpa only [map_inl] using h)))
    | hinr y₂ => exact False.elim (inl_ne_inr _ _ (by simpa only [map_inl, map_inr] using h))
    | hseg t₂ x₂ y₂ =>
      have ht : t₂ = 0 := by simpa using (congrArg height h).symm
      subst ht; rw [seg_zero]
      exact congrArg inl (hf (inl_injective (X := X') (Y := Y') (by simpa using h)))
  | hinr y₁ =>
    induction z₂ using ind with
    | hinl x₂ =>
      exact False.elim (inl_ne_inr _ _ (by simpa only [map_inl, map_inr] using h.symm))
    | hinr y₂ =>
      exact congrArg inr (hg (inr_injective (X := X') (Y := Y') (by simpa only [map_inr] using h)))
    | hseg t₂ x₂ y₂ =>
      have ht : t₂ = 1 := by simpa using (congrArg height h).symm
      subst ht; rw [seg_one]
      exact congrArg inr (hg (inr_injective (X := X') (Y := Y') (by simpa using h)))
  | hseg t₁ x₁ y₁ =>
    by_cases ht₁0 : t₁ = 0
    · subst ht₁0; rw [seg_zero] at h ⊢
      induction z₂ using ind with
      | hinl x₂ =>
        exact congrArg inl
          (hf (inl_injective (X := X') (Y := Y') (by simpa only [map_inl] using h)))
      | hinr y₂ => exact False.elim (inl_ne_inr _ _ (by simpa only [map_inl, map_inr] using h))
      | hseg t₂ x₂ y₂ =>
        have ht : t₂ = 0 := by simpa using (congrArg height h).symm
        subst ht; rw [seg_zero]
        exact congrArg inl (hf (inl_injective (X := X') (Y := Y') (by simpa using h)))
    · by_cases ht₁1 : t₁ = 1
      · subst ht₁1; rw [seg_one] at h ⊢
        induction z₂ using ind with
        | hinl x₂ =>
          exact False.elim (inl_ne_inr _ _ (by simpa only [map_inl, map_inr] using h.symm))
        | hinr y₂ =>
          exact congrArg inr
            (hg (inr_injective (X := X') (Y := Y') (by simpa only [map_inr] using h)))
        | hseg t₂ x₂ y₂ =>
          have ht : t₂ = 1 := by simpa using (congrArg height h).symm
          subst ht; rw [seg_one]
          exact congrArg inr (hg (inr_injective (X := X') (Y := Y') (by simpa using h)))
      · induction z₂ using ind with
        | hinl x₂ => exact False.elim (ht₁0 (by simpa using congrArg height h))
        | hinr y₂ => exact False.elim (ht₁1 (by simpa using congrArg height h))
        | hseg t₂ x₂ y₂ =>
          simp only [map_seg] at h
          rcases Quotient.exact h with ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨ht, hx, hy⟩
          · exact False.elim (ht₁0 h0)
          · exact False.elim (ht₁1 h1)
          · cases ht; rw [hf hx, hg hy]

/-- For compact domains `X`, `Y` and Hausdorff codomains `X'`, `Y'`, `TopJoin.map f g` is a closed
embedding whenever `f` and `g` are injective. -/
theorem isClosedEmbedding_map [CompactSpace X] [CompactSpace Y] [T2Space X'] [T2Space Y']
    {f : C(X, X')} {g : C(Y, Y')} (hf : Function.Injective f) (hg : Function.Injective g) :
    IsClosedEmbedding (map f g) :=
  have : CompactSpace (TopJoin X Y) := compactSpace
  (map f g).continuous.isClosedEmbedding (map_injective hf hg)

/-- Congruence homeomorphism `TopJoin X Y ≃ₜ TopJoin X' Y'` induced by `e₁ : X ≃ₜ X'` and
`e₂ : Y ≃ₜ Y'`. -/
def congrHomeomorph (e₁ : X ≃ₜ X') (e₂ : Y ≃ₜ Y') : TopJoin X Y ≃ₜ TopJoin X' Y' where
  toFun := map e₁.toContinuousMap e₂.toContinuousMap
  invFun := map e₁.symm.toContinuousMap e₂.symm.toContinuousMap
  left_inv z := by
    change ((map e₁.symm.toContinuousMap e₂.symm.toContinuousMap).comp
      (map e₁.toContinuousMap e₂.toContinuousMap)) z = z
    rw [← map_comp]
    have h₁ : e₁.symm.toContinuousMap.comp e₁.toContinuousMap = ContinuousMap.id X := by ext; simp
    have h₂ : e₂.symm.toContinuousMap.comp e₂.toContinuousMap = ContinuousMap.id Y := by ext; simp
    rw [h₁, h₂, map_id, ContinuousMap.id_apply]
  right_inv z := by
    change ((map e₁.toContinuousMap e₂.toContinuousMap).comp
      (map e₁.symm.toContinuousMap e₂.symm.toContinuousMap)) z = z
    rw [← map_comp]
    have h₁ : e₁.toContinuousMap.comp e₁.symm.toContinuousMap = ContinuousMap.id X' := by ext; simp
    have h₂ : e₂.toContinuousMap.comp e₂.symm.toContinuousMap = ContinuousMap.id Y' := by ext; simp
    rw [h₁, h₂, map_id, ContinuousMap.id_apply]
  continuous_toFun := (map e₁.toContinuousMap e₂.toContinuousMap).continuous
  continuous_invFun := (map e₁.symm.toContinuousMap e₂.symm.toContinuousMap).continuous

@[simp, grind =]
theorem congrHomeomorph_inl (e₁ : X ≃ₜ X') (e₂ : Y ≃ₜ Y') (x : X) :
    congrHomeomorph e₁ e₂ (inl x) = inl (e₁ x) := by rfl

@[simp, grind =]
theorem congrHomeomorph_inr (e₁ : X ≃ₜ X') (e₂ : Y ≃ₜ Y') (y : Y) :
    congrHomeomorph e₁ e₂ (inr y) = inr (e₂ y) := by rfl

@[simp, grind =]
theorem congrHomeomorph_seg (e₁ : X ≃ₜ X') (e₂ : Y ≃ₜ Y') (t : I) (x : X) (y : Y) :
    congrHomeomorph e₁ e₂ (seg t x y) = seg t (e₁ x) (e₂ y) := by rfl

@[simp, grind =]
theorem congrHomeomorph_symm (e₁ : X ≃ₜ X') (e₂ : Y ≃ₜ Y') :
    (congrHomeomorph e₁ e₂).symm = congrHomeomorph e₁.symm e₂.symm := by rfl

/-- Functorial action of `TopJoin` on pairs of homotopies. -/
def homotopyCongr {f₀ f₁ : C(X, X')} {g₀ g₁ : C(Y, Y')}
    (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) : (map f₀ g₀).Homotopy (map f₁ g₁) := by
  let q : Raw X Y → TopJoin X Y := Quotient.mk (setoid X Y)
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  let rawCMap : C(I × Raw X Y, TopJoin X' Y') :=
    ⟨(Sum.elim (fun p : I × X ↦ inl (F p))
        (Sum.elim (fun p : I × Y ↦ inr (G p))
          (fun p : I × I × X × Y ↦ seg p.2.1 (F (p.1, p.2.2.1)) (G (p.1, p.2.2.2))))) ∘
        Sum.map id Homeomorph.prodSumDistrib ∘ Homeomorph.prodSumDistrib,
      Continuous.comp
        ((continuous_inl.comp F.continuous).sumElim
          ((continuous_inr.comp G.continuous).sumElim
            (continuous_seg.comp ((continuous_fst.comp continuous_snd).prodMk
              ((F.continuous.comp (continuous_fst.prodMk
                  (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
                (G.continuous.comp (continuous_fst.prodMk
                  (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))))
        ((continuous_id.sumMap Homeomorph.prodSumDistrib.continuous).comp
          Homeomorph.prodSumDistrib.continuous)⟩
  let rawHom : ContinuousMap.Homotopy
      ((map f₀ g₀).comp ⟨q, continuous_quotient_mk'⟩)
      ((map f₁ g₁).comp ⟨q, continuous_quotient_mk'⟩) :=
    { toContinuousMap := rawCMap
      map_zero_left := fun raw ↦ by
        rcases raw with x | y | ⟨t, x, y⟩
        · change inl (F (0, x)) = map f₀ g₀ (inl x); simp
        · change inr (G (0, y)) = map f₀ g₀ (inr y); simp
        · change seg t (F (0, x)) (G (0, y)) = map f₀ g₀ (seg t x y); simp
      map_one_left := fun raw ↦ by
        rcases raw with x | y | ⟨t, x, y⟩
        · change inl (F (1, x)) = map f₁ g₁ (inl x); simp
        · change inr (G (1, y)) = map f₁ g₁ (inr y); simp
        · change seg t (F (1, x)) (G (1, y)) = map f₁ g₁ (seg t x y); simp }
  refine hq.liftHomotopy rawHom (fun s a b hab ↦ ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rcases a with x₁ | y₁ | ⟨t₁, x₁, y₁⟩ <;> rcases b with x₂ | y₂ | ⟨t₂, x₂, y₂⟩
  · exact congrArg (fun x ↦ inl (F (s, x))) (Quotient.exact hab)
  · exact False.elim (Quotient.exact hab)
  · rcases Quotient.exact hab with ⟨rfl, rfl⟩; exact (seg_zero _ _).symm
  · exact False.elim (Quotient.exact hab)
  · exact congrArg (fun y ↦ inr (G (s, y))) (Quotient.exact hab)
  · rcases Quotient.exact hab with ⟨rfl, rfl⟩; exact (seg_one _ _).symm
  · rcases Quotient.exact hab with ⟨rfl, rfl⟩; exact seg_zero _ _
  · rcases Quotient.exact hab with ⟨rfl, rfl⟩; exact seg_one _ _
  · rcases Quotient.exact hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact (seg_zero _ _).trans (seg_zero _ _).symm
    · exact (seg_one _ _).trans (seg_one _ _).symm
    · rfl

@[simp, grind =]
theorem homotopyCongr_inl {f₀ f₁ : C(X, X')} {g₀ g₁ : C(Y, Y')}
    (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) (s : I) (x : X) :
    homotopyCongr F G (s, inl x) = inl (F (s, x)) :=
  isQuotientMap_quot_mk.liftHomotopy_apply _ _ _ _ s ((Sum.inl x : Raw X Y))

@[simp, grind =]
theorem homotopyCongr_inr {f₀ f₁ : C(X, X')} {g₀ g₁ : C(Y, Y')}
    (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) (s : I) (y : Y) :
    homotopyCongr F G (s, inr y) = inr (G (s, y)) :=
  isQuotientMap_quot_mk.liftHomotopy_apply _ _ _ _ s ((Sum.inr (Sum.inl y) : Raw X Y))

@[simp, grind =]
theorem homotopyCongr_seg {f₀ f₁ : C(X, X')} {g₀ g₁ : C(Y, Y')}
    (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁) (s t : I) (x : X) (y : Y) :
    homotopyCongr F G (s, seg t x y) = seg t (F (s, x)) (G (s, y)) :=
  isQuotientMap_quot_mk.liftHomotopy_apply _ _ _ _ s ((Sum.inr (Sum.inr (t, x, y)) : Raw X Y))

/-- Homotopy equivalence congruence `TopJoin X Y ≃ₕ TopJoin X' Y'` induced by `X ≃ₕ X'` and
`Y ≃ₕ Y'`. -/
def homotopyEquivCongr (e₁ : X ≃ₕ X') (e₂ : Y ≃ₕ Y') : TopJoin X Y ≃ₕ TopJoin X' Y' where
  toFun := map e₁.toFun e₂.toFun
  invFun := map e₁.invFun e₂.invFun
  left_inv := by
    rw [← map_comp, ← map_id]
    exact e₁.left_inv.elim fun F ↦ e₂.left_inv.elim fun G ↦ ⟨homotopyCongr F G⟩
  right_inv := by
    rw [← map_comp, ← map_id]
    exact e₁.right_inv.elim fun F ↦ e₂.right_inv.elim fun G ↦ ⟨homotopyCongr F G⟩

@[simp, grind =]
theorem homotopyEquivCongr_apply (e₁ : X ≃ₕ X') (e₂ : Y ≃ₕ Y') (z : TopJoin X Y) :
    homotopyEquivCongr e₁ e₂ z = map e₁.toFun e₂.toFun z := by rfl

@[simp, grind =]
theorem homotopyEquivCongr_symm (e₁ : X ≃ₕ X') (e₂ : Y ≃ₕ Y') :
    (homotopyEquivCongr e₁ e₂).symm = homotopyEquivCongr e₁.symm e₂.symm := by rfl

end MapAndCongr

/-- Symmetry homeomorphism `TopJoin X Y ≃ₜ TopJoin Y X` swapping endpoints and reversing the
join parameter via `unitInterval.symm`. -/
def commHomeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] :
    TopJoin X Y ≃ₜ TopJoin Y X where
  toFun := desc ⟨inr, continuous_inr⟩ ⟨inl, continuous_inl⟩
    ⟨fun p ↦ seg (σ p.1) p.2.2 p.2.1,
      continuous_seg.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd)))⟩
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  invFun := desc ⟨inr, continuous_inr⟩ ⟨inl, continuous_inl⟩
    ⟨fun p ↦ seg (σ p.1) p.2.2 p.2.1,
      continuous_seg.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd)))⟩
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  left_inv z := by induction z using ind <;> simp
  right_inv z := by induction z using ind <;> simp
  continuous_toFun := (desc _ _ _ _ _).continuous
  continuous_invFun := (desc _ _ _ _ _).continuous

@[simp, grind =]
theorem commHomeomorph_inl {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x : X) :
    commHomeomorph (inl x : TopJoin X Y) = inr x := by rfl

@[simp, grind =]
theorem commHomeomorph_inr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (y : Y) :
    commHomeomorph (inr y : TopJoin X Y) = inl y := by rfl

@[simp, grind =]
theorem commHomeomorph_seg {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (t : I) (x : X) (y : Y) :
    commHomeomorph (seg t x y : TopJoin X Y) = seg (σ t) y x := by rfl

@[simp, grind =]
theorem commHomeomorph_symm {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] :
    (commHomeomorph (X := X) (Y := Y)).symm = commHomeomorph := by rfl

/-- Universe-lifting homeomorphism `TopJoin (ULift.{v} X) (ULift.{v} Y) ≃ₜ ULift.{v} (TopJoin X Y)`.
-/
def uliftHomeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] :
    TopJoin (ULift.{v} X) (ULift.{v} Y) ≃ₜ ULift.{v} (TopJoin X Y) :=
  let toC : C(TopJoin (ULift.{v} X) (ULift.{v} Y), ULift.{v} (TopJoin X Y)) :=
    desc
      ⟨fun x ↦ ⟨inl x.down⟩, continuous_uliftUp.comp (continuous_inl.comp continuous_uliftDown)⟩
      ⟨fun y ↦ ⟨inr y.down⟩, continuous_uliftUp.comp (continuous_inr.comp continuous_uliftDown)⟩
      ⟨fun p ↦ ⟨seg p.1 p.2.1.down p.2.2.down⟩, continuous_uliftUp.comp (continuous_seg.comp
        (continuous_fst.prodMk ((continuous_uliftDown.comp
          (continuous_fst.comp continuous_snd)).prodMk
            (continuous_uliftDown.comp (continuous_snd.comp continuous_snd)))))⟩
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let invBase : C(TopJoin X Y, TopJoin (ULift.{v} X) (ULift.{v} Y)) :=
    desc
      ⟨fun x ↦ inl ⟨x⟩, continuous_inl.comp continuous_uliftUp⟩
      ⟨fun y ↦ inr ⟨y⟩, continuous_inr.comp continuous_uliftUp⟩
      ⟨fun p ↦ seg p.1 ⟨p.2.1⟩ ⟨p.2.2⟩, continuous_seg.comp (continuous_fst.prodMk
        ((continuous_uliftUp.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_uliftUp.comp (continuous_snd.comp continuous_snd))))⟩
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let invC : C(ULift.{v} (TopJoin X Y), TopJoin (ULift.{v} X) (ULift.{v} Y)) :=
    invBase.comp ⟨ULift.down, continuous_uliftDown⟩
  { toFun := toC
    invFun := invC
    left_inv := fun z ↦ by induction z using ind <;> simp [toC, invC, invBase]
    right_inv := fun z ↦ by
      rcases z with ⟨z⟩
      induction z using ind <;> simp [toC, invC, invBase]
    continuous_toFun := toC.continuous
    continuous_invFun := invC.continuous }

@[simp, grind =]
theorem uliftHomeomorph_inl {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x : ULift.{v} X) : uliftHomeomorph (inl x : TopJoin (ULift.{v} X) (ULift.{v} Y)) =
      ⟨inl x.down⟩ := by rfl

@[simp, grind =]
theorem uliftHomeomorph_inr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (y : ULift.{v} Y) : uliftHomeomorph (inr y : TopJoin (ULift.{v} X) (ULift.{v} Y)) =
      ⟨inr y.down⟩ := by rfl

@[simp, grind =]
theorem uliftHomeomorph_seg {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (t : I) (x : ULift.{v} X) (y : ULift.{v} Y) :
    uliftHomeomorph (seg t x y : TopJoin (ULift.{v} X) (ULift.{v} Y)) =
      ⟨seg t x.down y.down⟩ := by rfl

private lemma unitInterval_max_zero (a : I) : max (0 : I) a = a := by
  ext; exact max_eq_right a.property.1

private lemma unitInterval_max_one (a : I) : max (1 : I) a = 1 := by
  ext; exact max_eq_left a.property.2

private lemma unitInterval_max_right_zero (a : I) : max a (0 : I) = a := by
  ext; exact max_eq_left a.property.1

private lemma unitInterval_max_right_one (a : I) : max a (1 : I) = 1 := by
  ext; exact max_eq_right a.property.2

/-- The join `TopJoin X PUnit` (a cone over `X`) is contractible. -/
theorem contractibleSpace_punit_right (X : Type u) [TopologicalSpace X] :
    ContractibleSpace (TopJoin X PUnit.{u + 1}) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨inr PUnit.unit, ⟨?_⟩⟩
  let q : Raw X PUnit.{u + 1} → TopJoin X PUnit.{u + 1} := Quotient.mk (setoid X PUnit.{u + 1})
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  let rawFun : I × Raw X PUnit.{u + 1} → TopJoin X PUnit.{u + 1} := fun p ↦
    match p.2 with
    | .inl x => seg p.1 x PUnit.unit
    | .inr (.inl y) => inr y
    | .inr (.inr (t, x, y)) => seg (max p.1 t) x y
  have hcont : Continuous rawFun := by
    have hcomp : rawFun =
        (Sum.elim (fun p : I × X ↦ seg p.1 p.2 PUnit.unit)
          (Sum.elim (fun p : I × PUnit.{u + 1} ↦ inr p.2)
            (fun p : I × I × X × PUnit.{u + 1} ↦ seg (max p.1 p.2.1) p.2.2.1 p.2.2.2))) ∘
          Sum.map id Homeomorph.prodSumDistrib ∘ Homeomorph.prodSumDistrib := by
      ext ⟨s, r⟩
      rcases r with x | ⟨⟩ | ⟨t, x, ⟨⟩⟩ <;> rfl
    rw [hcomp]
    exact Continuous.comp
      ((continuous_seg.comp (continuous_fst.prodMk (continuous_snd.prodMk
          (continuous_const : Continuous fun _ : I × X ↦ PUnit.unit)))).sumElim
        ((continuous_inr.comp continuous_snd).sumElim
          (continuous_seg.comp ((continuous_fst.max (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd)))))
      ((continuous_id.sumMap Homeomorph.prodSumDistrib.continuous).comp
        Homeomorph.prodSumDistrib.continuous)
  let rawHom : ContinuousMap.Homotopy
      ((ContinuousMap.id (TopJoin X PUnit.{u + 1})).comp ⟨q, continuous_quotient_mk'⟩)
      ((ContinuousMap.const (TopJoin X PUnit.{u + 1}) (inr PUnit.unit)).comp
        ⟨q, continuous_quotient_mk'⟩) :=
    { toContinuousMap := ⟨rawFun, hcont⟩
      map_zero_left := fun raw ↦ by
        rcases raw with x | ⟨⟩ | ⟨t, x, ⟨⟩⟩
        · exact seg_zero x PUnit.unit
        · rfl
        · change seg (max 0 t) x PUnit.unit = seg t x PUnit.unit
          rw [unitInterval_max_zero]
      map_one_left := fun raw ↦ by
        rcases raw with x | ⟨⟩ | ⟨t, x, ⟨⟩⟩
        · exact seg_one x PUnit.unit
        · rfl
        · change seg (max 1 t) x PUnit.unit = inr PUnit.unit
          rw [unitInterval_max_one, seg_one] }
  refine hq.liftHomotopy rawHom (fun s a b hab ↦ ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rcases a with x₁ | ⟨⟩ | ⟨t₁, x₁, ⟨⟩⟩ <;> rcases b with x₂ | ⟨⟩ | ⟨t₂, x₂, ⟨⟩⟩
  · exact congrArg (fun x ↦ seg s x PUnit.unit) (Quotient.exact hab)
  · exact False.elim (Quotient.exact hab)
  · rcases Quotient.exact hab with ⟨rfl, rfl⟩
    change seg s _ PUnit.unit = seg (max s 0) _ PUnit.unit
    rw [unitInterval_max_right_zero]
  · exact False.elim (Quotient.exact hab)
  · rfl
  · rcases Quotient.exact hab with ⟨rfl, _⟩
    change inr PUnit.unit = seg (max s 1) _ PUnit.unit
    rw [unitInterval_max_right_one, seg_one]
  · rcases Quotient.exact hab with ⟨rfl, rfl⟩
    change seg (max s 0) _ PUnit.unit = seg s _ PUnit.unit
    rw [unitInterval_max_right_zero]
  · rcases Quotient.exact hab with ⟨rfl, _⟩
    change seg (max s 1) _ PUnit.unit = inr PUnit.unit
    rw [unitInterval_max_right_one, seg_one]
  · rcases Quotient.exact hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rfl
    · change seg (max s 1) _ PUnit.unit = seg (max s 1) _ PUnit.unit
      rw [unitInterval_max_right_one, seg_one, seg_one]
    · rfl

/-- The join `TopJoin PUnit Y` is contractible. -/
theorem contractibleSpace_punit_left (Y : Type u) [TopologicalSpace Y] :
    ContractibleSpace (TopJoin PUnit.{u + 1} Y) :=
  have : ContractibleSpace (TopJoin Y PUnit.{u + 1}) := contractibleSpace_punit_right Y
  (commHomeomorph (X := PUnit.{u + 1}) (Y := Y)).contractibleSpace

/-- If `Y` is contractible, then `TopJoin X Y` is contractible. -/
theorem contractibleSpace_of_contractibleSpace_right {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [ContractibleSpace Y] :
    ContractibleSpace (TopJoin X Y) := by
  have := contractibleSpace_punit_right X
  obtain ⟨e⟩ := ContractibleSpace.hequiv Y PUnit.{u + 1}
  exact (homotopyEquivCongr (ContinuousMap.HomotopyEquiv.refl X) e).contractibleSpace

/-- If `X` is contractible, then `TopJoin X Y` is contractible. -/
theorem contractibleSpace_of_contractibleSpace_left {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [ContractibleSpace X] :
    ContractibleSpace (TopJoin X Y) := by
  have := contractibleSpace_punit_left Y
  obtain ⟨e⟩ := ContractibleSpace.hequiv X PUnit.{u + 1}
  exact (homotopyEquivCongr e (ContinuousMap.HomotopyEquiv.refl Y)).contractibleSpace

end FunctorialAndHomotopy

end TopJoin
