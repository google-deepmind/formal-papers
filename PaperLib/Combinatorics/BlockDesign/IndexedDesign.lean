module

public import PaperLib.Combinatorics.BlockDesign.OrbitMatrix
public import PaperLib.Combinatorics.BlockDesign.TDesign

/-!
# Indexed Block Designs, Simplicity, Isomorphism Invariance, and Orbit Unions

General (possibly repeated-block) indexed combinatorial `t`-`(v, k, l)`-designs
`BlockIncidence.IsTDesign` and `(v, k, l)`-BIBDs `BlockIncidence.IsBIBD` on families
`blocks : B → Finset P`, simplicity (`BlockIncidence.IsSimple`, injectivity of `blocks`),
invariance under incidence isomorphisms `BlockIncidence.Iso` (showing a simple design cannot be
isomorphic to a non-simple one), subdesign double counting and strength reduction, bridges to
`Configuration.IsBlockDesign` (yielding `(k - 1) ∣ (v - 1) * l` and
`k * (k - 1) ∣ v * (v - 1) * l`) and `Finset.IsTDesign`, sigma and disjoint-union designs on
group orbits (`BlockIncidence.orbitBlocks`), and concrete `[Nontrivial]` simple vs. non-simple
witnesses on `Fin 4`.

## Main declarations

- `BlockIncidence.IsTDesign`, `BlockIncidence.isTDesign_def`, `BlockIncidence.isTDesign_iff`,
  `BlockIncidence.IsBIBD`, `BlockIncidence.isBIBD_def`, `BlockIncidence.isBIBD_iff`,
  `BlockIncidence.IsSimple`, `BlockIncidence.isSimple_def`, `BlockIncidence.isSimple_iff`,
  `BlockIncidence.isSimple_iff_forall_card_filter_le_one`: indexed `t`-designs, BIBDs, and
  simplicity.
- `BlockIncidence.IsTDesign.card_filter_subset_mul_choose_eq`,
  `BlockIncidence.IsTDesign.card_mul_choose_eq`, `BlockIncidence.IsTDesign.of_le`,
  `BlockIncidence.IsTDesign.isOneDesign`, `BlockIncidence.IsBIBD.configurationIsBlockDesign`,
  `BlockIncidence.isBIBD_iff_configurationIsBlockDesign`,
  `BlockIncidence.IsBIBD.card_pointPencil_eq`, `BlockIncidence.IsBIBD.sub_one_dvd_mul`,
  `BlockIncidence.IsBIBD.mul_sub_one_dvd`, `BlockIncidence.IsBIBD.card_blocks_eq`:
  subdesign reduction, configuration bridges, replication number, and divisibility conditions.
- `BlockIncidence.Iso.isTDesign_iff`, `BlockIncidence.Iso.isBIBD_iff`,
  `BlockIncidence.Iso.isSimple_iff`, `BlockIncidence.Iso.isEmpty_of_isSimple_of_not_isSimple`,
  `Finset.isTDesign_iff_blockIncidence`, `Finset.isBIBD_iff_blockIncidence`,
  `BlockIncidence.IsTDesign.isTDesign_image_of_isSimple`: isomorphism invariance and simple-family
  bridges with `Finset.IsTDesign` and `Finset.IsBIBD`.
- `BlockIncidence.isTDesign_sigma`, `Finset.isTDesign_biUnion`,
  `BlockIncidence.disjoint_orbitBlocks_iff`: union-of-families and disjoint group-orbit designs.
- `BlockIncidence.finFourTriplesBlocks`, `BlockIncidence.finFourDuplicatedTriplesBlocks`,
  `BlockIncidence.isEmpty_iso_finFourTriples_duplicated`: `[Nontrivial]` simple `(4, 3, 2)` and
  non-simple `(4, 3, 4)` witnesses on `Fin 4`.

## References

* Anamari Nakic, *The first example of a simple $2-(81,6,2)$ design*, arXiv:2307.08784 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace BlockIncidence

section TDesignAndSimplicityDefs

variable {P B : Type*}

/-- An indexed family `blocks : B → Finset P` on finite `P, B` is a `t`-`(v, k, l)`-*design*
(`BlockIncidence.IsTDesign`) if `Fintype.card P = v`, `0 < l`, every block `blocks b` has
cardinality `k`, and every `t`-element subset `T ⊆ P` is contained in `l` indexed blocks. -/
def IsTDesign [Fintype P] [Fintype B] (blocks : B → Finset P) (t v k l : ℕ) : Prop :=
  Fintype.card P = v ∧ 0 < l ∧ (∀ b : B, (blocks b).card = k) ∧
    ∀ T : Finset P, T.card = t →
      (by classical exact ((Finset.univ : Finset B).filter (fun b ↦ T ⊆ blocks b)).card) = l

/-- Definitional unfolding of `BlockIncidence.IsTDesign` without requiring `[DecidableEq P]`. -/
lemma isTDesign_def [Fintype P] [Fintype B] (blocks : B → Finset P) (t v k l : ℕ) :
    IsTDesign blocks t v k l ↔
      Fintype.card P = v ∧ 0 < l ∧ (∀ b : B, (blocks b).card = k) ∧
        ∀ T : Finset P, T.card = t →
          (by classical exact ((Finset.univ : Finset B).filter (fun b ↦ T ⊆ blocks b)).card) =
            l :=
  Iff.rfl

/-- Characterization of `BlockIncidence.IsTDesign` using an explicit `[DecidableEq P]`
instance. -/
@[simp, grind =]
lemma isTDesign_iff [Fintype P] [Fintype B] [DecidableEq P] {blocks : B → Finset P}
    {t v k l : ℕ} :
    IsTDesign blocks t v k l ↔
      Fintype.card P = v ∧ 0 < l ∧ (∀ b : B, (blocks b).card = k) ∧
        ∀ T : Finset P, T.card = t →
          ((Finset.univ : Finset B).filter (fun b ↦ T ⊆ blocks b)).card = l := by
  rw [isTDesign_def]; congr!

/-- The point carrier `P` of an indexed `t`-`(v, k, l)`-design has cardinality `v`. -/
lemma IsTDesign.card_points [Fintype P] [Fintype B] {blocks : B → Finset P} {t v k l : ℕ}
    (hB : IsTDesign blocks t v k l) : Fintype.card P = v := hB.1

/-- The index `l` of an indexed `t`-`(v, k, l)`-design is strictly positive. -/
lemma IsTDesign.pos [Fintype P] [Fintype B] {blocks : B → Finset P} {t v k l : ℕ}
    (hB : IsTDesign blocks t v k l) : 0 < l := hB.2.1

/-- Every block `blocks b` of an indexed `t`-`(v, k, l)`-design has cardinality `k`. -/
lemma IsTDesign.card_blocks [Fintype P] [Fintype B] {blocks : B → Finset P} {t v k l : ℕ}
    (hB : IsTDesign blocks t v k l) (b : B) : (blocks b).card = k := hB.2.2.1 b

/-- Every `t`-element subset `T ⊆ P` is contained in `l` blocks of an indexed
`t`-`(v, k, l)`-design. -/
lemma IsTDesign.card_filter_subset_eq [Fintype P] [Fintype B] [DecidableEq P]
    {blocks : B → Finset P} {t v k l : ℕ} (hB : IsTDesign blocks t v k l)
    {T : Finset P} (hT : T.card = t) :
    ((Finset.univ : Finset B).filter (fun b ↦ T ⊆ blocks b)).card = l :=
  (isTDesign_iff.mp hB).2.2.2 T hT

/-- Any indexed `t`-`(v, k, l)`-design with `t ≤ v` has a nonempty block index type and satisfies
`t ≤ k ∧ k ≤ v`. -/
lemma IsTDesign.nonempty_and_le [Fintype P] [Fintype B] {blocks : B → Finset P} {t v k l : ℕ}
    (hB : IsTDesign blocks t v k l) (htv : t ≤ v) : Nonempty B ∧ t ≤ k ∧ k ≤ v := by
  classical
  have hcard : (Finset.univ : Finset P).card = v := by simp [hB.card_points]
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset P)) (hcard ▸ htv)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (hB.card_filter_subset_eq hT ▸ hB.pos)
  rw [Finset.mem_filter] at hb
  exact ⟨⟨b⟩, hT ▸ hB.card_blocks b ▸ Finset.card_le_card hb.2,
    hB.card_blocks b ▸ hcard ▸ Finset.card_le_card (Finset.subset_univ (blocks b))⟩

/-- Any indexed `t`-`(v, k, l)`-design with `t ≤ v` has a nonempty block index type. -/
lemma IsTDesign.nonempty [Fintype P] [Fintype B] {blocks : B → Finset P} {t v k l : ℕ}
    (hB : IsTDesign blocks t v k l) (htv : t ≤ v) : Nonempty B :=
  (hB.nonempty_and_le htv).1

/-- In any indexed `t`-`(v, k, l)`-design with `t ≤ v`, the parameters satisfy `t ≤ k ∧ k ≤ v`. -/
lemma IsTDesign.le_of_isTDesign [Fintype P] [Fintype B] {blocks : B → Finset P} {t v k l : ℕ}
    (hB : IsTDesign blocks t v k l) (htv : t ≤ v) : t ≤ k ∧ k ≤ v :=
  (hB.nonempty_and_le htv).2

/-- An indexed *balanced incomplete block design* (`BlockIncidence.IsBIBD`) with parameters
`(v, k, l)` is an indexed `2`-`(v, k, l)`-design on `blocks : B → Finset P`. -/
def IsBIBD [Fintype P] [Fintype B] (blocks : B → Finset P) (v k l : ℕ) : Prop :=
  IsTDesign blocks 2 v k l

/-- Definitional unfolding of `BlockIncidence.IsBIBD` as an indexed `2`-design. -/
lemma isBIBD_def [Fintype P] [Fintype B] (blocks : B → Finset P) (v k l : ℕ) :
    IsBIBD blocks v k l ↔ IsTDesign blocks 2 v k l := Iff.rfl

/-- Explicit characterization of an indexed `(v, k, l)`-BIBD using `[DecidableEq P]`. -/
@[simp, grind =]
lemma isBIBD_iff [Fintype P] [Fintype B] [DecidableEq P] {blocks : B → Finset P} {v k l : ℕ} :
    IsBIBD blocks v k l ↔
      Fintype.card P = v ∧ 0 < l ∧ (∀ b : B, (blocks b).card = k) ∧
        ∀ T : Finset P, T.card = 2 →
          ((Finset.univ : Finset B).filter (fun b ↦ T ⊆ blocks b)).card = l := by
  rw [isBIBD_def, isTDesign_iff]

/-- The point carrier `P` of an indexed `(v, k, l)`-BIBD has cardinality `v`. -/
lemma IsBIBD.card_points [Fintype P] [Fintype B] {blocks : B → Finset P} {v k l : ℕ}
    (hB : IsBIBD blocks v k l) : Fintype.card P = v := hB.1

/-- The index `l` of an indexed `(v, k, l)`-BIBD is strictly positive. -/
lemma IsBIBD.pos [Fintype P] [Fintype B] {blocks : B → Finset P} {v k l : ℕ}
    (hB : IsBIBD blocks v k l) : 0 < l := hB.2.1

/-- Every block `blocks b` of an indexed `(v, k, l)`-BIBD has cardinality `k`. -/
lemma IsBIBD.card_blocks [Fintype P] [Fintype B] {blocks : B → Finset P} {v k l : ℕ}
    (hB : IsBIBD blocks v k l) (b : B) : (blocks b).card = k := hB.2.2.1 b

/-- Every `2`-element subset `T ⊆ P` is contained in `l` blocks of an indexed `(v, k, l)`-BIBD. -/
lemma IsBIBD.card_filter_subset_eq [Fintype P] [Fintype B] [DecidableEq P]
    {blocks : B → Finset P} {v k l : ℕ} (hB : IsBIBD blocks v k l) {T : Finset P}
    (hT : T.card = 2) : ((Finset.univ : Finset B).filter (fun b ↦ T ⊆ blocks b)).card = l :=
  IsTDesign.card_filter_subset_eq hB hT

/-- Every pair of distinct points `x ≠ y` in `P` lies in `l` blocks of an indexed
`(v, k, l)`-BIBD. -/
lemma IsBIBD.card_filter_pair_eq [Fintype P] [Fintype B] [DecidableEq P]
    {blocks : B → Finset P} {v k l : ℕ} (hB : IsBIBD blocks v k l) {x y : P} (hxy : x ≠ y) :
    ((Finset.univ : Finset B).filter (fun b ↦ x ∈ blocks b ∧ y ∈ blocks b)).card = l := by
  have hsub :
      (Finset.univ : Finset B).filter (fun b ↦ x ∈ blocks b ∧ y ∈ blocks b) =
        (Finset.univ : Finset B).filter (fun b ↦ {x, y} ⊆ blocks b) := by
    ext b; simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [hsub]; exact hB.card_filter_subset_eq (Finset.card_pair hxy)

/-- An indexed block family `blocks : B → Finset P` is *simple* (`BlockIncidence.IsSimple`) if it
has no repeated blocks, i.e., `blocks` is injective. -/
def IsSimple (blocks : B → Finset P) : Prop := Function.Injective blocks

/-- Definitional unfolding of `BlockIncidence.IsSimple`. -/
lemma isSimple_def (blocks : B → Finset P) :
    IsSimple blocks ↔ Function.Injective blocks := Iff.rfl

/-- Characterization of `BlockIncidence.IsSimple` as injectivity of `blocks`. -/
@[simp, grind =]
lemma isSimple_iff (blocks : B → Finset P) : IsSimple blocks ↔ Function.Injective blocks :=
  Iff.rfl

/-- Two distinct indices with equal blocks certify non-simplicity. -/
lemma not_isSimple_of_eq {blocks : B → Finset P} {b₁ b₂ : B} (hne : b₁ ≠ b₂)
    (heq : blocks b₁ = blocks b₂) : ¬ IsSimple blocks :=
  fun h ↦ hne (h heq)

/-- A finite indexed family `blocks : B → Finset P` is simple iff every `S : Finset P` occurs at
most once as `blocks b`. -/
theorem isSimple_iff_forall_card_filter_le_one [Fintype B] [DecidableEq P]
    (blocks : B → Finset P) :
    IsSimple blocks ↔ ∀ S : Finset P,
      ((Finset.univ : Finset B).filter (fun b ↦ blocks b = S)).card ≤ 1 := by
  rw [isSimple_iff, Function.Injective]
  refine ⟨fun hinj S ↦ Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ ?_, fun hle b₁ b₂ heq ↦ ?_⟩
  · rw [Finset.mem_filter] at hb₁ hb₂
    exact hinj (hb₁.2.trans hb₂.2.symm)
  · exact Finset.card_le_one.mp (hle (blocks b₁)) b₁
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) b₂
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)

end TDesignAndSimplicityDefs

section SubdesignAndDivisibility

variable {P B : Type*} [Fintype P] [Fintype B]

/-- Subdesign double-counting identity for indexed `t`-designs: for any subset `S ⊆ P` of
cardinality `s ≤ t`,
`#{b : B | S ⊆ blocks b} * (k - s).choose (t - s) = l * (v - s).choose (t - s)`. -/
theorem IsTDesign.card_filter_subset_mul_choose_eq [DecidableEq P]
    {blocks : B → Finset P} {t v k l s : ℕ} (hB : IsTDesign blocks t v k l)
    {S : Finset P} (hS : S.card = s) (hst : s ≤ t) :
    ((Finset.univ : Finset B).filter (fun b ↦ S ⊆ blocks b)).card * (k - s).choose (t - s) =
      l * (v - s).choose (t - s) := by
  let Ts := ((Finset.univ : Finset P).powersetCard t).filter (S ⊆ ·)
  have hsum1 :
      ∑ T ∈ Ts, ((Finset.univ : Finset B).filter (fun b ↦ T ⊆ blocks b)).card =
        (v - s).choose (t - s) * l := by
    calc
      ∑ T ∈ Ts, ((Finset.univ : Finset B).filter (fun b ↦ T ⊆ blocks b)).card
        = ∑ _T ∈ Ts, l := Finset.sum_congr rfl fun T hT ↦
            hB.card_filter_subset_eq (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
      _ = Ts.card * l := by simp
      _ = (v - s).choose (t - s) * l := by
            rw [Finset.card_filter_powersetCard_subset S Finset.univ t (Finset.subset_univ S)
              (hS ▸ hst), Finset.card_univ, hB.card_points, hS]
  have hsum2 :
      ∑ T ∈ Ts, ((Finset.univ : Finset B).filter (fun b ↦ T ⊆ blocks b)).card =
        ∑ _b ∈ (Finset.univ : Finset B).filter (fun b ↦ S ⊆ blocks b),
          (k - s).choose (t - s) := by
    calc
      ∑ T ∈ Ts, ((Finset.univ : Finset B).filter (fun b ↦ T ⊆ blocks b)).card
        = ∑ T ∈ Ts, ∑ b : B, if T ⊆ blocks b then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ b : B, ∑ T ∈ Ts, if T ⊆ blocks b then 1 else 0 := Finset.sum_comm
      _ = ∑ b : B, (Ts.filter (· ⊆ blocks b)).card :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ b ∈ (Finset.univ : Finset B).filter (fun b ↦ S ⊆ blocks b),
            (Ts.filter (· ⊆ blocks b)).card := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot ↦ ?_
            rw [Finset.mem_filter, not_and] at hnot
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            exact fun T hT hTb ↦ hnot hb ((Finset.mem_filter.mp hT).2.trans hTb)
      _ = ∑ _b ∈ (Finset.univ : Finset B).filter (fun b ↦ S ⊆ blocks b),
            (k - s).choose (t - s) := by
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            rw [Finset.mem_filter] at hb
            have heq : Ts.filter (· ⊆ blocks b) = ((blocks b).powersetCard t).filter (S ⊆ ·) := by
              ext T
              simp only [Ts, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                true_and]
              tauto
            rw [heq, Finset.card_filter_powersetCard_subset S (blocks b) t hb.2 (hS ▸ hst),
              hB.card_blocks b, hS]
  rw [Finset.sum_const, smul_eq_mul] at hsum2
  rw [← hsum2, hsum1, Nat.mul_comm]

/-- In any indexed `t`-`(v, k, l)`-design, `Fintype.card B * k.choose t = l * v.choose t`. -/
theorem IsTDesign.card_mul_choose_eq {blocks : B → Finset P} {t v k l : ℕ}
    (hB : IsTDesign blocks t v k l) : Fintype.card B * k.choose t = l * v.choose t := by
  classical
  simpa using hB.card_filter_subset_mul_choose_eq (S := ∅) Finset.card_empty (Nat.zero_le t)

/-- Total block count formula `Fintype.card B = l * v.choose t / k.choose t` when `t ≤ k`. -/
theorem IsTDesign.card_blocks_eq {blocks : B → Finset P} {t v k l : ℕ}
    (hB : IsTDesign blocks t v k l) (htk : t ≤ k) :
    Fintype.card B = l * v.choose t / k.choose t := by
  rw [← hB.card_mul_choose_eq, Nat.mul_div_cancel _ (Nat.choose_pos htk)]

/-- Subdesign strength reduction for indexed designs: an indexed `t`-`(v, k, l)`-design with
`s ≤ t ≤ k ≤ v` is an indexed `s`-`(v, k, l')`-design with
`l' = l * (v - s).choose (t - s) / (k - s).choose (t - s)`. -/
theorem IsTDesign.of_le {blocks : B → Finset P} {t v k l s : ℕ} (hB : IsTDesign blocks t v k l)
    (hst : s ≤ t) (htk : t ≤ k) (hkv : k ≤ v) :
    IsTDesign blocks s v k (l * (v - s).choose (t - s) / (k - s).choose (t - s)) := by
  classical
  rw [isTDesign_iff]
  have hpos : 0 < (k - s).choose (t - s) := Nat.choose_pos (Nat.sub_le_sub_right htk s)
  have hle : (k - s).choose (t - s) ≤ (v - s).choose (t - s) :=
    Nat.choose_le_choose (t - s) (Nat.sub_le_sub_right hkv s)
  have hdiv : 0 < l * (v - s).choose (t - s) / (k - s).choose (t - s) :=
    Nat.div_pos ((one_mul _).symm.trans_le (Nat.mul_le_mul hB.pos hle)) hpos
  refine ⟨hB.card_points, hdiv, hB.card_blocks, fun S hS ↦ ?_⟩
  rw [← hB.card_filter_subset_mul_choose_eq hS hst, Nat.mul_div_cancel _ hpos]

/-- Point-pencil degree identity in an indexed `t`-`(v, k, l)`-design (`1 ≤ t`):
`(pointPencil blocks x).card * (k - 1).choose (t - 1) = l * (v - 1).choose (t - 1)`. -/
theorem IsTDesign.card_pointPencil_mul_choose_eq {blocks : B → Finset P} {t v k l : ℕ}
    (hB : IsTDesign blocks t v k l) (ht : 1 ≤ t) (x : P) :
    (pointPencil blocks x).card * (k - 1).choose (t - 1) = l * (v - 1).choose (t - 1) := by
  classical
  have hpen : pointPencil blocks x = (Finset.univ : Finset B).filter (fun b ↦ {x} ⊆ blocks b) := by
    ext b; simp [Finset.singleton_subset_iff]
  rw [hpen]
  exact hB.card_filter_subset_mul_choose_eq (Finset.card_singleton x) ht

/-- Every indexed `t`-`(v, k, l)`-design with `1 ≤ t ≤ k` is a `1`-`(v, k, r)` design
(`BlockIncidence.IsOneDesign`) with `r = l * (v - 1).choose (t - 1) / (k - 1).choose (t - 1)`. -/
theorem IsTDesign.isOneDesign {blocks : B → Finset P} {t v k l : ℕ} (hB : IsTDesign blocks t v k l)
    (ht : 1 ≤ t) (htk : t ≤ k) :
    IsOneDesign blocks v k (l * (v - 1).choose (t - 1) / (k - 1).choose (t - 1)) where
  card_points := hB.card_points
  card_blocks := hB.card_blocks
  card_pointPencil x := by
    have hpos : 0 < (k - 1).choose (t - 1) := Nat.choose_pos (Nat.sub_le_sub_right htk 1)
    rw [← hB.card_pointPencil_mul_choose_eq ht x, Nat.mul_div_cancel _ hpos]

/-- Every indexed `(v, k, l)`-BIBD defines a `Configuration.IsBlockDesign P (Line blocks) k l`. -/
theorem IsBIBD.configurationIsBlockDesign {blocks : B → Finset P} {v k l : ℕ}
    (hB : IsBIBD blocks v k l) : Configuration.IsBlockDesign P (Line blocks) k l := by
  classical
  rw [Configuration.isBlockDesign_iff]
  refine ⟨⟨fun _ ↦ inferInstance, fun s ↦ (Line.pointCount_eq s).trans (hB.card_blocks s.index)⟩,
    fun _ ↦ inferInstance, fun {p₁ p₂} hne ↦ ?_⟩
  rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have heq :
      (Finset.univ : Finset (Line blocks)).filter (fun s ↦ p₁ ∈ s ∧ p₂ ∈ s) =
        ((Finset.univ : Finset B).filter (fun b ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b)).map
          (Line.equiv blocks).symm.toEmbedding := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Line.equiv_symm_apply, Line.mem_iff]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨s.index, ⟨h₁, h₂⟩, rfl⟩, fun ⟨b, ⟨h₁, h₂⟩, hb⟩ ↦ hb ▸ ⟨h₁, h₂⟩⟩
  rw [heq, Finset.card_map]
  exact hB.card_filter_pair_eq hne

/-- Bidirectional bridge between `BlockIncidence.IsBIBD` and `Configuration.IsBlockDesign` on
`Line blocks`. -/
theorem isBIBD_iff_configurationIsBlockDesign {blocks : B → Finset P} {v k l : ℕ} :
    IsBIBD blocks v k l ↔
      Fintype.card P = v ∧ 0 < l ∧ Configuration.IsBlockDesign P (Line blocks) k l := by
  classical
  refine ⟨fun hB ↦ ⟨hB.card_points, hB.pos, hB.configurationIsBlockDesign⟩, ?_⟩
  rintro ⟨hv, hl, hcfg⟩
  rcases Configuration.isBlockDesign_iff.mp hcfg with ⟨⟨_, hk⟩, _, hpair⟩
  rw [isBIBD_iff]
  refine ⟨hv, hl, fun b ↦ ?_, fun T hT ↦ ?_⟩
  · simpa [Line.pointCount_eq] using hk ⟨b⟩
  · obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hT
    have hsub :
        (Finset.univ : Finset B).filter (fun b ↦ {p₁, p₂} ⊆ blocks b) =
          ((Finset.univ : Finset (Line blocks)).filter (fun s ↦ p₁ ∈ s ∧ p₂ ∈ s)).map
            (Line.equiv blocks).toEmbedding := by
      ext b
      simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [hsub, Finset.card_map, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      ← Configuration.pairLineCount_def]
    exact hpair hne

/-- Pointed-flag double counting for indexed BIBDs:
`(pointPencil blocks x).card * (k - 1) = (v - 1) * l`. -/
theorem IsBIBD.card_pointPencil_mul_sub_one_eq {blocks : B → Finset P} {v k l : ℕ}
    (hB : IsBIBD blocks v k l) (x : P) :
    (pointPencil blocks x).card * (k - 1) = (v - 1) * l := by
  have := hB.configurationIsBlockDesign
  have h := Configuration.IsBlockDesign.lineCount_mul_pred_eq_fintypeCard
    (P := P) (L := Line blocks) (k := k) (m := l) x
  simpa [Line.lineCount_eq, hB.card_points] using h

/-- Point degree formula in an indexed `(v, k, l)`-BIBD (`2 ≤ k`):
every point lies in `(v - 1) * l / (k - 1)` blocks. -/
theorem IsBIBD.card_pointPencil_eq {blocks : B → Finset P} {v k l : ℕ}
    (hB : IsBIBD blocks v k l) (hk : 2 ≤ k) (x : P) :
    (pointPencil blocks x).card = (v - 1) * l / (k - 1) := by
  rw [← hB.card_pointPencil_mul_sub_one_eq x, Nat.mul_div_cancel _ (by omega)]

/-- First divisibility condition for indexed `(v, k, l)`-BIBDs:
if `1 ≤ v`, then `(k - 1) ∣ (v - 1) * l`. -/
theorem IsBIBD.sub_one_dvd_mul {blocks : B → Finset P} {v k l : ℕ}
    (hB : IsBIBD blocks v k l) (hv : 1 ≤ v) :
    (k - 1) ∣ (v - 1) * l := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (hB.card_points.symm ▸ hv : 0 < Fintype.card P)
  exact ⟨(pointPencil blocks x).card, (hB.card_pointPencil_mul_sub_one_eq x).symm.trans
    (mul_comm _ _)⟩

/-- Every indexed `(v, k, l)`-BIBD with `2 ≤ k` is a `1`-`(v, k, (v - 1) * l / (k - 1))` design. -/
theorem IsBIBD.isOneDesign {blocks : B → Finset P} {v k l : ℕ}
    (hB : IsBIBD blocks v k l) (hk : 2 ≤ k) :
    IsOneDesign blocks v k ((v - 1) * l / (k - 1)) where
  card_points := hB.card_points
  card_blocks := hB.card_blocks
  card_pointPencil := hB.card_pointPencil_eq hk

/-- Total-flag counting identity for indexed `(v, k, l)`-BIBDs (`2 ≤ k`):
`Fintype.card B * (k * (k - 1)) = v * (v - 1) * l`. -/
theorem IsBIBD.card_blocks_mul_mul_sub_one_eq {blocks : B → Finset P} {v k l : ℕ}
    (hB : IsBIBD blocks v k l) (hk : 2 ≤ k) :
    Fintype.card B * (k * (k - 1)) = v * (v - 1) * l := by
  have := hB.isOneDesign hk
  have h1 := IsOneDesign.card_blocks_mul_eq (blocks := blocks) (v := v) (k := k)
    (r := (v - 1) * l / (k - 1))
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · have : IsEmpty P := Fintype.card_eq_zero_iff.mp hB.card_points
    by_cases hBne : Nonempty B
    · obtain ⟨b⟩ := hBne
      have hcard0 := hB.card_blocks b
      rw [Finset.eq_empty_of_isEmpty (blocks b), Finset.card_empty] at hcard0
      omega
    · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hBne)]; simp
  · obtain ⟨r, hr⟩ := hB.sub_one_dvd_mul hv
    have hr' : (v - 1) * l / (k - 1) = r := by
      rw [hr, Nat.mul_div_cancel_left _ (by omega)]
    calc
      Fintype.card B * (k * (k - 1))
        = (Fintype.card B * k) * (k - 1) := by ring
      _ = v * ((v - 1) * l / (k - 1)) * (k - 1) := by rw [h1]
      _ = v * ((k - 1) * r) := by rw [hr']; ring
      _ = v * (v - 1) * l := by rw [← hr]; ring

/-- Second divisibility condition for indexed `(v, k, l)`-BIBDs (`2 ≤ k`):
`k * (k - 1) ∣ v * (v - 1) * l`. -/
theorem IsBIBD.mul_sub_one_dvd {blocks : B → Finset P} {v k l : ℕ}
    (hB : IsBIBD blocks v k l) (hk : 2 ≤ k) :
    k * (k - 1) ∣ v * (v - 1) * l :=
  ⟨Fintype.card B, (hB.card_blocks_mul_mul_sub_one_eq hk).symm.trans (mul_comm _ _)⟩

/-- Explicit total block count formula for an indexed `(v, k, l)`-BIBD (`2 ≤ k`):
`Fintype.card B = l * v * (v - 1) / (k * (k - 1))`. -/
theorem IsBIBD.card_blocks_eq {blocks : B → Finset P} {v k l : ℕ}
    (hB : IsBIBD blocks v k l) (hk : 2 ≤ k) :
    Fintype.card B = l * v * (v - 1) / (k * (k - 1)) := by
  have hpos : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  have hmul : Fintype.card B * (k * (k - 1)) = l * v * (v - 1) := by
    rw [hB.card_blocks_mul_mul_sub_one_eq hk]; ring
  rw [← hmul, Nat.mul_div_cancel _ hpos]

end SubdesignAndDivisibility

section IsoInvariance

variable {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}

/-- An incidence isomorphism `e : Iso blocks₁ blocks₂` sends `blocks₁ b` to
`blocks₂ (Iso.blockEquiv e b)`. -/
lemma Iso.blocks_map_eq (e : Iso blocks₁ blocks₂) (b : B₁) :
    (blocks₁ b).map e.pointEquiv.toEmbedding = blocks₂ (Iso.blockEquiv e b) := by
  ext y
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (Iso.mem_blocks_iff e x b).mpr hx
  · intro hy
    exact ⟨e.pointEquiv.symm y, (Iso.mem_blocks_symm_iff e y b).mpr hy,
      e.pointEquiv.apply_symm_apply y⟩

/-- Counting blocks containing `T` is invariant under `e : Iso blocks₁ blocks₂`. -/
lemma Iso.card_filter_subset_eq [Fintype B₁] [Fintype B₂] [DecidableEq P₁] [DecidableEq P₂]
    (e : Iso blocks₁ blocks₂) (T : Finset P₁) :
    ((Finset.univ : Finset B₂).filter
      (fun b₂ ↦ T.map e.pointEquiv.toEmbedding ⊆ blocks₂ b₂)).card =
      ((Finset.univ : Finset B₁).filter (fun b₁ ↦ T ⊆ blocks₁ b₁)).card := by
  symm
  refine Finset.card_bij (fun b₁ _ ↦ Iso.blockEquiv e b₁) ?_
    (fun _ _ _ _ h ↦ (Iso.blockEquiv e).injective h) ?_
  · intro b₁ hb₁
    rw [Finset.mem_filter] at hb₁ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← Iso.blocks_map_eq e b₁]
    exact (Finset.map_subset_map (f := e.pointEquiv.toEmbedding)).mpr hb₁.2
  · intro b₂ hb₂
    rw [Finset.mem_filter] at hb₂
    refine ⟨(Iso.blockEquiv e).symm b₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩,
      (Iso.blockEquiv e).apply_symm_apply b₂⟩
    have hmem : e.pointEquiv x ∈ blocks₂ b₂ :=
      hb₂.2 (Finset.mem_map_of_mem _ hx)
    rw [← (Iso.blockEquiv e).apply_symm_apply b₂] at hmem
    exact (Iso.mem_blocks_iff e x ((Iso.blockEquiv e).symm b₂)).mp hmem

/-- Being an indexed `t`-`(v, k, l)`-design is invariant under `BlockIncidence.Iso`. -/
theorem Iso.isTDesign_iff [Fintype P₁] [Fintype B₁] [Fintype P₂] [Fintype B₂]
    (e : Iso blocks₁ blocks₂) {t v k l : ℕ} :
    IsTDesign blocks₁ t v k l ↔ IsTDesign blocks₂ t v k l := by
  classical
  have hcard : Fintype.card P₁ = Fintype.card P₂ := Fintype.card_congr e.pointEquiv
  simp only [BlockIncidence.isTDesign_iff, hcard]
  constructor
  · rintro ⟨hv, hl, hk, hT⟩
    refine ⟨hv, hl, fun b₂ ↦ ?_, fun T₂ hT₂ ↦ ?_⟩
    · have hb := Iso.blocks_map_eq e ((Iso.blockEquiv e).symm b₂)
      rw [(Iso.blockEquiv e).apply_symm_apply] at hb
      rw [← hb, Finset.card_map]
      exact hk _
    · have hT₁ : (T₂.map e.pointEquiv.symm.toEmbedding).card = t := by simpa using hT₂
      have hmap : (T₂.map e.pointEquiv.symm.toEmbedding).map e.pointEquiv.toEmbedding = T₂ := by
        ext x; simp
      have hcount := Iso.card_filter_subset_eq e (T₂.map e.pointEquiv.symm.toEmbedding)
      rw [hmap] at hcount
      rw [hcount, hT _ hT₁]
  · rintro ⟨hv, hl, hk, hT⟩
    refine ⟨hv, hl, fun b₁ ↦ ?_, fun T₁ hT₁ ↦ ?_⟩
    · have hb := Iso.blocks_map_eq e b₁
      rw [← Finset.card_map e.pointEquiv.toEmbedding, hb]
      exact hk _
    · have hT₂ : (T₁.map e.pointEquiv.toEmbedding).card = t := by simpa using hT₁
      rw [← Iso.card_filter_subset_eq e T₁]
      exact hT _ hT₂

/-- Being an indexed `(v, k, l)`-BIBD is invariant under `BlockIncidence.Iso`. -/
theorem Iso.isBIBD_iff [Fintype P₁] [Fintype B₁] [Fintype P₂] [Fintype B₂]
    (e : Iso blocks₁ blocks₂) {v k l : ℕ} :
    IsBIBD blocks₁ v k l ↔ IsBIBD blocks₂ v k l :=
  e.isTDesign_iff

/-- Multiplicity of a block `S` in `blocks₁` equals multiplicity of `S.map e.pointEquiv` in
`blocks₂`. -/
lemma Iso.card_filter_blocks_eq [Fintype B₁] [Fintype B₂] [DecidableEq P₁] [DecidableEq P₂]
    (e : Iso blocks₁ blocks₂) (S : Finset P₁) :
    ((Finset.univ : Finset B₂).filter
      (fun b₂ ↦ blocks₂ b₂ = S.map e.pointEquiv.toEmbedding)).card =
      ((Finset.univ : Finset B₁).filter (fun b₁ ↦ blocks₁ b₁ = S)).card := by
  symm
  refine Finset.card_bij (fun b₁ _ ↦ Iso.blockEquiv e b₁) ?_
    (fun _ _ _ _ h ↦ (Iso.blockEquiv e).injective h) ?_
  · intro b₁ hb₁
    rw [Finset.mem_filter] at hb₁ ⊢
    exact ⟨Finset.mem_univ _, (Iso.blocks_map_eq e b₁).symm.trans (hb₁.2 ▸ rfl)⟩
  · intro b₂ hb₂
    rw [Finset.mem_filter] at hb₂
    refine ⟨(Iso.blockEquiv e).symm b₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (Iso.blockEquiv e).apply_symm_apply b₂⟩
    have hb := Iso.blocks_map_eq e ((Iso.blockEquiv e).symm b₂)
    rw [(Iso.blockEquiv e).apply_symm_apply, hb₂.2] at hb
    exact Finset.map_injective e.pointEquiv.toEmbedding hb

private lemma isSimple_of_iso {X₁ Y₁ X₂ Y₂ : Type*} {f₁ : Y₁ → Finset X₁}
    {f₂ : Y₂ → Finset X₂} (e : Iso f₁ f₂) (hs : IsSimple f₁) : IsSimple f₂ := by
  intro b₁ b₂ heq
  have h₁ : f₁ ((Iso.blockEquiv e).symm b₁) = f₁ ((Iso.blockEquiv e).symm b₂) := by
    apply Finset.map_injective e.pointEquiv.toEmbedding
    have ha := Iso.blocks_map_eq e ((Iso.blockEquiv e).symm b₁)
    have hb := Iso.blocks_map_eq e ((Iso.blockEquiv e).symm b₂)
    rw [(Iso.blockEquiv e).apply_symm_apply] at ha hb
    exact ha.trans (heq.trans hb.symm)
  exact (Iso.blockEquiv e).symm.injective (hs h₁)

/-- Simplicity is invariant under `BlockIncidence.Iso`. -/
theorem Iso.isSimple_iff (e : Iso blocks₁ blocks₂) :
    IsSimple blocks₁ ↔ IsSimple blocks₂ :=
  ⟨isSimple_of_iso e, isSimple_of_iso e.symm⟩

/-- A simple block family and a non-simple block family are never isomorphic. -/
theorem Iso.isEmpty_of_isSimple_of_not_isSimple (h₁ : IsSimple blocks₁) (h₂ : ¬ IsSimple blocks₂) :
    IsEmpty (Iso blocks₁ blocks₂) :=
  ⟨fun e ↦ h₂ (e.isSimple_iff.mp h₁)⟩

/-- Reindexing the block index set along an equivalence `e : B' ≃ B` preserves `IsTDesign`. -/
theorem equiv_isTDesign_comp_iff [Fintype P₁] [Fintype B₁] [Fintype B₂]
    (blocks : B₁ → Finset P₁) (e : B₂ ≃ B₁) {t v k l : ℕ} :
    IsTDesign (blocks ∘ e) t v k l ↔ IsTDesign blocks t v k l :=
  (Iso.mkOfEquivs (Equiv.refl P₁) e (fun _ _ ↦ Iff.rfl)).isTDesign_iff

/-- Reindexing the block index set along an equivalence `e : B' ≃ B` preserves `IsBIBD`. -/
theorem equiv_isBIBD_comp_iff [Fintype P₁] [Fintype B₁] [Fintype B₂]
    (blocks : B₁ → Finset P₁) (e : B₂ ≃ B₁) {v k l : ℕ} :
    IsBIBD (blocks ∘ e) v k l ↔ IsBIBD blocks v k l :=
  equiv_isTDesign_comp_iff blocks e

/-- Reindexing the block index set along an equivalence `e : B' ≃ B` preserves `IsSimple`. -/
theorem equiv_isSimple_comp_iff (blocks : B₁ → Finset P₁) (e : B₂ ≃ B₁) :
    IsSimple (blocks ∘ e) ↔ IsSimple blocks := by
  simp [isSimple_iff, e.injective_comp]

end IsoInvariance

end BlockIncidence

namespace Finset

section BridgeWithIndexedDesign

variable {P : Type*}

/-- Canonical indexing `Subtype.val : ↥B → Finset P` of a `Finset (Finset P)` is always simple. -/
theorem isSimple_coeVal (B : Finset (Finset P)) :
    BlockIncidence.IsSimple (fun b : B ↦ b.val) :=
  Subtype.coe_injective

/-- Bidirectional bridge between `Finset.IsTDesign` and `BlockIncidence.IsTDesign` on
`Subtype.val : ↥B → Finset P`. -/
theorem isTDesign_iff_blockIncidence [Fintype P] {t v k l : ℕ} {B : Finset (Finset P)} :
    B.IsTDesign t v k l ↔ BlockIncidence.IsTDesign (fun b : B ↦ b.val) t v k l := by
  classical
  rw [isTDesign_iff, BlockIncidence.isTDesign_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr ⟨fun hk b ↦ hk b.val b.property, fun hk β hβ ↦ hk ⟨β, hβ⟩⟩
      (forall₂_congr fun T _ ↦ ?_)
  have hcard :
      ((Finset.univ : Finset B).filter (fun b ↦ T ⊆ b.val)).card = (B.filter (T ⊆ ·)).card := by
    refine Finset.card_bij (fun b _ ↦ b.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro b hb; exact Finset.mem_filter.mpr ⟨b.property, (Finset.mem_filter.mp hb).2⟩
    · intro β hβ
      rw [Finset.mem_filter] at hβ
      exact ⟨⟨β, hβ.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ.2⟩, rfl⟩
  rw [hcard]

/-- Bidirectional bridge between `Finset.IsBIBD` and `BlockIncidence.IsBIBD` on
`Subtype.val : ↥B → Finset P`. -/
theorem isBIBD_iff_blockIncidence [Fintype P] {v k l : ℕ} {B : Finset (Finset P)} :
    B.IsBIBD v k l ↔ BlockIncidence.IsBIBD (fun b : B ↦ b.val) v k l :=
  isTDesign_iff_blockIncidence

/-- An equivalence of points carrying one `Finset (Finset _)` onto another induces a
`BlockIncidence.Iso` between their subtype indexings. -/
theorem iso_of_map_eq {P₁ P₂ : Type*} {B₁ : Finset (Finset P₁)} {B₂ : Finset (Finset P₂)}
    (e : P₁ ≃ P₂) (himg : B₁.map (Finset.mapEmbedding e.toEmbedding).toEmbedding = B₂) :
    Nonempty (BlockIncidence.Iso (fun b : B₁ ↦ b.val) (fun b : B₂ ↦ b.val)) := by
  let bEquiv : B₁ ≃ B₂ :=
    { toFun := fun b ↦ ⟨b.val.map e.toEmbedding, himg ▸ Finset.mem_map_of_mem _ b.property⟩
      invFun := fun b ↦
        ⟨b.val.map e.symm.toEmbedding, by
          have hb : b.val ∈ B₁.map (Finset.mapEmbedding e.toEmbedding).toEmbedding :=
              himg ▸ b.property
          rcases Finset.mem_map.mp hb with ⟨γ, hγ, hγb⟩
          have heq : b.val.map e.symm.toEmbedding = γ := by
            rw [← hγb]; ext x; simp
          exact heq ▸ hγ⟩
      left_inv := fun b ↦ Subtype.ext (by ext x; simp)
      right_inv := fun b ↦ Subtype.ext (by ext x; simp) }
  refine ⟨BlockIncidence.Iso.mkOfEquivs e bEquiv fun x b ↦ ?_⟩
  simp [bEquiv]

end BridgeWithIndexedDesign

end Finset

namespace BlockIncidence

section SimpleImageAndUnions

variable {P B : Type*}

/-- The image `Finset.univ.image blocks` of a simple indexed `t`-design is a `Finset.IsTDesign`. -/
theorem IsTDesign.isTDesign_image_of_isSimple [Fintype P] [Fintype B] [DecidableEq P]
    {blocks : B → Finset P} {t v k l : ℕ} (hB : IsTDesign blocks t v k l)
    (hs : IsSimple blocks) : (Finset.univ.image blocks).IsTDesign t v k l := by
  rw [Finset.isTDesign_iff]
  refine ⟨hB.card_points, hB.pos, ?_, fun T hT ↦ ?_⟩
  · intro β hβ
    rcases Finset.mem_image.mp hβ with ⟨b, -, rfl⟩
    exact hB.card_blocks b
  · rw [Finset.filter_image, Finset.card_image_of_injective _ hs]
    exact hB.card_filter_subset_eq hT

/-- The image `Finset.univ.image blocks` of a simple indexed BIBD is a `Finset.IsBIBD`. -/
theorem IsBIBD.isBIBD_image_of_isSimple [Fintype P] [Fintype B] [DecidableEq P]
    {blocks : B → Finset P} {v k l : ℕ} (hB : IsBIBD blocks v k l) (hs : IsSimple blocks) :
    (Finset.univ.image blocks).IsBIBD v k l :=
  IsTDesign.isTDesign_image_of_isSimple hB hs

/-- A sigma union of `k`-uniform block families on `P` forms a `t`-`(v, k, l)`-design whenever the
number of blocks containing each `t`-subset sums to `l` across the components. -/
theorem isTDesign_sigma [Fintype P] {ι : Type*} [Fintype ι] {B_i : ι → Type*}
    [∀ i, Fintype (B_i i)] {f : ∀ i, B_i i → Finset P} {t v k l : ℕ}
    (hV : Fintype.card P = v) (hl : 0 < l) (hk : ∀ i b, (f i b).card = k)
    (hsum : ∀ T : Finset P, T.card = t →
      (∑ i : ι, (by classical exact ((Finset.univ : Finset (B_i i)).filter
        (fun b ↦ T ⊆ f i b)).card)) = l) :
    IsTDesign (fun p : Σ i : ι, B_i i ↦ f p.1 p.2) t v k l := by
  classical
  rw [isTDesign_iff]
  refine ⟨hV, hl, fun p ↦ hk p.1 p.2, fun T hT ↦ ?_⟩
  have heq :
      (Finset.univ : Finset (Σ i : ι, B_i i)).filter (fun p ↦ T ⊆ f p.1 p.2) =
        Finset.univ.sigma
          (fun i : ι ↦ (Finset.univ : Finset (B_i i)).filter (fun b ↦ T ⊆ f i b)) := by
    ext ⟨i, b⟩; simp
  rw [heq, Finset.card_sigma]
  simpa using hsum T hT

/-- Two block orbits `orbitBlocks G Δ₁` and `orbitBlocks G Δ₂` are disjoint iff no group element
maps `Δ₁` to `Δ₂`. -/
theorem disjoint_orbitBlocks_iff (G : Type*) [Group G] [Fintype G] {X : Type*} [DecidableEq X]
    [MulAction G X] (Δ₁ Δ₂ : Finset X) :
    Disjoint (orbitBlocks G Δ₁) (orbitBlocks G Δ₂) ↔ ∀ g : G, g • Δ₁ ≠ Δ₂ := by
  rw [Finset.disjoint_left]
  refine ⟨fun h g hgm ↦ h ((mem_orbitBlocks_iff G).mpr ⟨g, rfl⟩)
      ((mem_orbitBlocks_iff G).mpr ⟨1, by rw [one_smul, hgm]⟩),
    fun h B hB₁ hB₂ ↦ ?_⟩
  rcases (mem_orbitBlocks_iff G).mp hB₁ with ⟨g₁, rfl⟩
  rcases (mem_orbitBlocks_iff G).mp hB₂ with ⟨g₂, hg₂⟩
  exact h (g₂⁻¹ * g₁) (by rw [mul_smul, ← hg₂, inv_smul_smul])

end SimpleImageAndUnions

end BlockIncidence

namespace Finset

private lemma card_filter_biUnion {α ι : Type*} [DecidableEq α]
    (F : ι → Finset α) (s : Finset ι) (hdisj : (s : Set ι).PairwiseDisjoint F)
    (p : α → Prop) [DecidablePred p] :
    ((s.biUnion F).filter p).card = ∑ i ∈ s, ((F i).filter p).card := by
  rw [Finset.filter_biUnion]
  refine Finset.card_biUnion fun i hi j hj hij ↦ ?_
  exact (hdisj hi hj hij).mono (Finset.filter_subset p (F i)) (Finset.filter_subset p (F j))

/-- A pairwise disjoint union `Finset.univ.biUnion F` of `k`-uniform block families on `P` is a
`t`-`(v, k, l)`-design whenever every `t`-subset has total incidence sum `l` across `i : ι`. -/
theorem isTDesign_biUnion {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι]
    {F : ι → Finset (Finset P)} {t v k l : ℕ}
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint F)
    (hV : Fintype.card P = v) (hl : 0 < l) (hk : ∀ i : ι, ∀ β ∈ F i, β.card = k)
    (hT : ∀ T : Finset P, T.card = t → ∑ i : ι, ((F i).filter (T ⊆ ·)).card = l) :
    (Finset.univ.biUnion F).IsTDesign t v k l := by
  classical
  rw [isTDesign_iff]
  refine ⟨hV, hl, ?_, fun T hTcard ↦ ?_⟩
  · intro β hβ
    rcases Finset.mem_biUnion.mp hβ with ⟨i, -, hβi⟩
    exact hk i β hβi
  · rw [card_filter_biUnion F Finset.univ (fun _ _ _ _ hij ↦ hdisj (Set.mem_univ _)
      (Set.mem_univ _) hij)]
    exact hT T hTcard

end Finset

namespace BlockIncidence

section Witnesses

/-- Simple `(4, 3, 2)`-BIBD on `Fin 4` indexed by the `4` triples in `powersetCard 3`. -/
def finFourTriplesBlocks :
    ↥((Finset.univ : Finset (Fin 4)).powersetCard 3) → Finset (Fin 4) :=
  Subtype.val

/-- Non-simple `(4, 3, 4)`-BIBD on `Fin 4` obtained by duplicating each triple of
`finFourTriplesBlocks`. -/
def finFourDuplicatedTriplesBlocks :
    Fin 2 × ↥((Finset.univ : Finset (Fin 4)).powersetCard 3) → Finset (Fin 4) :=
  fun p ↦ p.2.val

/-- `BlockIncidence.finFourTriplesBlocks` is a simple `(4, 3, 2)`-BIBD on `Fin 4`. -/
theorem isBIBD_and_isSimple_finFourTriplesBlocks :
    IsBIBD finFourTriplesBlocks 4 3 2 ∧ IsSimple finFourTriplesBlocks :=
  ⟨Finset.isBIBD_iff_blockIncidence.mp Finset.isBIBD_powersetCard_three_fin_four,
    Finset.isSimple_coeVal _⟩

/-- `BlockIncidence.finFourDuplicatedTriplesBlocks` is a non-simple `(4, 3, 4)`-BIBD on `Fin 4`. -/
theorem isBIBD_and_not_isSimple_finFourDuplicatedTriplesBlocks :
    IsBIBD finFourDuplicatedTriplesBlocks 4 3 4 ∧ ¬ IsSimple finFourDuplicatedTriplesBlocks := by
  have hbibd : IsBIBD finFourDuplicatedTriplesBlocks 4 3 4 := by
    let e : (Σ _ : Fin 2, ↥((Finset.univ : Finset (Fin 4)).powersetCard 3)) ≃
        Fin 2 × ↥((Finset.univ : Finset (Fin 4)).powersetCard 3) :=
      Equiv.sigmaEquivProd _ _
    rw [← equiv_isBIBD_comp_iff finFourDuplicatedTriplesBlocks e]
    refine isTDesign_sigma
      (B_i := fun _ : Fin 2 ↦ ↥((Finset.univ : Finset (Fin 4)).powersetCard 3))
      (f := fun _ b ↦ b.val) (l := 4) (Fintype.card_fin 4) (by decide)
      (fun _ b ↦ (Finset.mem_powersetCard.mp b.property).2) fun T hT ↦ ?_
    have hcount := isBIBD_and_isSimple_finFourTriplesBlocks.1.card_filter_subset_eq hT
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    convert (congrArg (2 * ·) hcount).trans (by decide : 2 * 2 = 4); rfl
  refine ⟨hbibd, ?_⟩
  let b : ↥((Finset.univ : Finset (Fin 4)).powersetCard 3) := ⟨{0, 1, 2}, by decide⟩
  exact not_isSimple_of_eq (b₁ := (0, b)) (b₂ := (1, b)) (by simp) rfl

/-- The simple `(4, 3, 2)`-BIBD and duplicated non-simple `(4, 3, 4)`-BIBD on `Fin 4` are not
isomorphic. -/
theorem isEmpty_iso_finFourTriples_duplicated :
    IsEmpty (Iso finFourTriplesBlocks finFourDuplicatedTriplesBlocks) :=
  Iso.isEmpty_of_isSimple_of_not_isSimple
    isBIBD_and_isSimple_finFourTriplesBlocks.2
    isBIBD_and_not_isSimple_finFourDuplicatedTriplesBlocks.2

/-- Negative `[Nontrivial]` non-tautology witness: the empty indexed family on `Fin 4` is never
a `(4, k, l)`-BIBD. -/
theorem not_isBIBD_empty_fin_four {k l : ℕ} :
    ¬ IsBIBD (fun b : Fin 0 ↦ (Fin.elim0 b : Finset (Fin 4))) 4 k l := by
  intro h
  obtain ⟨b⟩ := h.nonempty (by decide)
  exact Fin.elim0 b

/-- Positive `[Nontrivial]` witness separating simple and non-simple indexed BIBDs on `Fin 4`. -/
theorem exists_nontrivial_simple_and_nonSimple_isBIBD :
    ∃ (P : Type) (_ : Nontrivial P) (_ : Fintype P) (B₁ B₂ : Type)
      (_ : Fintype B₁) (_ : Fintype B₂) (blocks₁ : B₁ → Finset P) (blocks₂ : B₂ → Finset P),
      IsBIBD blocks₁ 4 3 2 ∧ IsSimple blocks₁ ∧ IsBIBD blocks₂ 4 3 4 ∧ ¬ IsSimple blocks₂ :=
  ⟨Fin 4, inferInstance, inferInstance, _, _, inferInstance, inferInstance,
    finFourTriplesBlocks, finFourDuplicatedTriplesBlocks,
    isBIBD_and_isSimple_finFourTriplesBlocks.1,
    isBIBD_and_isSimple_finFourTriplesBlocks.2,
    isBIBD_and_not_isSimple_finFourDuplicatedTriplesBlocks.1,
    isBIBD_and_not_isSimple_finFourDuplicatedTriplesBlocks.2⟩

end Witnesses

end BlockIncidence
