module

public import PaperLib.Combinatorics.DifferenceSet.Defs

/-!
# Difference Families, Relative Difference Families, and Cyclic Verification

This module establishes the foundational theory, `@[to_additive]` multiplicative–additive
bridges, counting identities, invariance and isomorphism transport lemmas, cyclic `ZMod`
short-orbit subgroups, computable `List ℕ` `mergeSort` verification certificates, and concrete
`[Nontrivial]` witnesses for:

1. **Difference families** (`Finset.IsMulDifferenceFamily`, `Finset.IsDifferenceFamily`).
2. **Subgroup-relative difference families** (`Finset.IsMulRelativeDifferenceFamily`,
   `Finset.IsRelativeDifferenceFamily`).
3. **Cyclic short-orbit subgroups in `ZMod v`** (`ZMod.zmodOrderSubgroup`, `ZMod.zmodOrderFinset`),
   including characteristicness under every additive automorphism of `ZMod v`.
4. **Computable `List ℕ` verification certificates for `ZMod v`** (`ZMod.listBlockToZMod`,
   `ZMod.listBlockDiffs`, `ZMod.listFamilyDiffs`, `ZMod.isDifferenceFamily_of_mergeSort_eq`,
   `ZMod.isRelativeDifferenceFamily_of_mergeSort_eq`).
5. **Concrete positive and negative witnesses** in `ZMod 13` and `ZMod 15`.

## Main declarations

- `Finset.IsMulDifferenceFamily`, `Finset.IsDifferenceFamily`,
  `Finset.IsMulDifferenceFamily.counting_eq`, `Finset.IsDifferenceFamily.counting_eq`,
  `Finset.IsMulDifferenceFamily.pos`, `Finset.IsMulDifferenceFamily.lt_card_mul`,
  `Finset.isMulDifferenceFamily_unique_iff`, `Finset.isDifferenceFamily_unique_iff`,
  `Finset.IsMulDifferenceFamily.image_mul_right`, `Finset.IsDifferenceFamily.image_add_right`,
  `MulEquiv.isMulDifferenceFamily_map_iff`, `AddEquiv.isDifferenceFamily_map_iff`,
  `Finset.isMulDifferenceFamily_map_ofAdd_iff`, `Finset.isDifferenceFamily_map_ofMul_iff`.
- `Finset.IsMulRelativeDifferenceFamily`, `Finset.IsRelativeDifferenceFamily`,
  `Finset.IsMulRelativeDifferenceFamily.counting_eq`,
  `Finset.IsRelativeDifferenceFamily.counting_eq`,
  `Finset.isMulRelativeDifferenceFamily_bot_iff`, `Finset.isRelativeDifferenceFamily_bot_iff`,
  `Finset.isMulRelativeDifferenceFamily_unique_iff`,
  `Finset.isRelativeDifferenceFamily_unique_iff`,
  `Finset.IsMulRelativeDifferenceFamily.image_mul_right`,
  `Finset.IsRelativeDifferenceFamily.image_add_right`,
  `MulEquiv.isMulRelativeDifferenceFamily_map_iff`,
  `AddEquiv.isRelativeDifferenceFamily_map_iff`,
  `Finset.isMulRelativeDifferenceFamily_map_ofAdd_iff`,
  `Finset.isRelativeDifferenceFamily_map_ofMul_iff`.
- `ZMod.zmodOrderSubgroup`, `ZMod.mem_zmodOrderSubgroup_iff`,
  `ZMod.mem_zmodOrderSubgroup_iff_nsmul_eq_zero`, `ZMod.mem_zmodOrderSubgroup_iff_exists`,
  `ZMod.card_zmodOrderSubgroup`, `AddEquiv.map_zmodOrderSubgroup`, `ZMod.zmodOrderFinset`,
  `ZMod.mem_zmodOrderFinset_iff`, `ZMod.card_zmodOrderFinset`.
- `ZMod.listBlockToZMod`, `ZMod.listBlockDiffs`, `ZMod.listFamilyDiffs`,
  `ZMod.isDifferenceFamily_of_mergeSort_eq`,
  `ZMod.isRelativeDifferenceFamily_of_mergeSort_eq_of_dvd`,
  `ZMod.isRelativeDifferenceFamily_of_mergeSort_eq`.
- `Finset.isDifferenceFamily_zmod_thirteen`, `Finset.isMulDifferenceFamily_zmod_thirteen`,
  `Finset.not_isDifferenceFamily_zmod_thirteen`, `Finset.isRelativeDifferenceFamily_zmod_fifteen`,
  `Finset.isMulRelativeDifferenceFamily_zmod_fifteen`,
  `Finset.not_isRelativeDifferenceFamily_zmod_fifteen`.

## References

* Ivan Hetman, *Steiner systems S(2,6,121/126), S(2,7,169) based on difference families*,
  arXiv:2401.08274 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

section DifferenceFamily

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- A family `F : ι → Finset G` in a finite multiplicative group `G` is a `(v, k, l)`-*difference
family* if `Fintype.card G = v`, every block `F i` has cardinality `k`, and every non-identity
element `g ∈ G` has total difference multiplicity `∑ i : ι, mulDiffCount (F i) (F i) g = l`. -/
@[to_additive IsDifferenceFamily
/-- A family `F : ι → Finset G` in a finite additive group `G` is a `(v, k, l)`-*difference
family* if `Fintype.card G = v`, every block `F i` has cardinality `k`, and every nonzero element
`g ∈ G` has total difference multiplicity `∑ i : ι, addDiffCount (F i) (F i) g = l`. -/]
def IsMulDifferenceFamily (v k l : ℕ) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ (∀ i : ι, #(F i) = k) ∧
    ∀ g : G, g ≠ 1 → (∑ i : ι, mulDiffCount (F i) (F i) g) = l

@[to_additive isDifferenceFamily_def]
lemma isMulDifferenceFamily_def (v k l : ℕ) (F : ι → Finset G) :
    IsMulDifferenceFamily v k l F = (Fintype.card G = v ∧ (∀ i : ι, #(F i) = k) ∧
      ∀ g : G, g ≠ 1 → (∑ i : ι, mulDiffCount (F i) (F i) g) = l) := rfl

@[to_additive (attr := simp, grind =) isDifferenceFamily_iff]
lemma isMulDifferenceFamily_iff {v k l : ℕ} {F : ι → Finset G} :
    IsMulDifferenceFamily v k l F ↔ Fintype.card G = v ∧ (∀ i : ι, #(F i) = k) ∧
      ∀ g : G, g ≠ 1 → (∑ i : ι, mulDiffCount (F i) (F i) g) = l := Iff.rfl

@[to_additive]
lemma IsMulDifferenceFamily.card_group {v k l : ℕ} {F : ι → Finset G}
    (hF : IsMulDifferenceFamily v k l F) : Fintype.card G = v := hF.1

@[to_additive]
lemma IsMulDifferenceFamily.card_block {v k l : ℕ} {F : ι → Finset G}
    (hF : IsMulDifferenceFamily v k l F) (i : ι) : #(F i) = k := hF.2.1 i

@[to_additive]
lemma IsMulDifferenceFamily.sum_diffCount_eq {v k l : ℕ} {F : ι → Finset G}
    (hF : IsMulDifferenceFamily v k l F) {g : G} (hg : g ≠ 1) :
    ∑ i : ι, mulDiffCount (F i) (F i) g = l := hF.2.2 g hg

/-- Counting identity for a multiplicative `(v, k, l)`-difference family:
`Fintype.card ι * (k * (k - 1)) = l * (v - 1)`. -/
@[to_additive
/-- Counting identity for an additive `(v, k, l)`-difference family:
`Fintype.card ι * (k * (k - 1)) = l * (v - 1)`. -/]
theorem IsMulDifferenceFamily.counting_eq {v k l : ℕ} {F : ι → Finset G}
    (hF : IsMulDifferenceFamily v k l F) :
    Fintype.card ι * (k * (k - 1)) = l * (v - 1) := by
  have hlhs : ∑ g ∈ (univ : Finset G).erase 1, ∑ i : ι, mulDiffCount (F i) (F i) g =
      Fintype.card ι * (k * (k - 1)) := by
    rw [sum_comm]
    calc
      ∑ i : ι, ∑ g ∈ (univ : Finset G).erase 1, mulDiffCount (F i) (F i) g
        = ∑ i : ι, #(F i) * (#(F i) - 1) :=
          sum_congr rfl fun i _ ↦ sum_mulDiffCount_erase_one (F i)
      _ = ∑ _i : ι, k * (k - 1) := sum_congr rfl fun i _ ↦ by rw [hF.card_block i]
      _ = Fintype.card ι * (k * (k - 1)) := by rw [sum_const, card_univ, smul_eq_mul]
  have hrhs : ∑ g ∈ (univ : Finset G).erase 1, ∑ i : ι, mulDiffCount (F i) (F i) g =
      (v - 1) * l := by
    rw [sum_congr rfl fun _ hg ↦ hF.sum_diffCount_eq (mem_erase.mp hg).1, sum_const,
      card_erase_of_mem (mem_univ (1 : G)), card_univ, hF.card_group, smul_eq_mul]
  rw [← hlhs, hrhs, Nat.mul_comm]

/-- A nonempty multiplicative `(v, k, l)`-difference family with `2 ≤ k` satisfies `0 < l`. -/
@[to_additive
/-- A nonempty additive `(v, k, l)`-difference family with `2 ≤ k` satisfies `0 < l`. -/]
theorem IsMulDifferenceFamily.pos {v k l : ℕ} {F : ι → Finset G}
    (hF : IsMulDifferenceFamily v k l F) (hι : Nonempty ι) (hk : 2 ≤ k) : 0 < l := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hpos : 0 < Fintype.card ι * (k * (k - 1)) :=
    Nat.mul_pos hcard (Nat.mul_pos (by omega) (by omega))
  rw [hF.counting_eq] at hpos
  exact Nat.pos_of_mul_pos_right hpos

/-- A nonempty multiplicative `(v, k, l)`-difference family with `2 ≤ k < v` satisfies
`l < Fintype.card ι * k`. -/
@[to_additive
/-- A nonempty additive `(v, k, l)`-difference family with `2 ≤ k < v` satisfies
`l < Fintype.card ι * k`. -/]
theorem IsMulDifferenceFamily.lt_card_mul {v k l : ℕ} {F : ι → Finset G}
    (hF : IsMulDifferenceFamily v k l F) (hι : Nonempty ι) (hk : 2 ≤ k) (hkv : k < v) :
    l < Fintype.card ι * k := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hklt : k - 1 < v - 1 := by omega
  have hlt : l * (v - 1) < (Fintype.card ι * k) * (v - 1) := by
    calc
      l * (v - 1) = Fintype.card ι * (k * (k - 1)) := hF.counting_eq.symm
      _ < Fintype.card ι * (k * (v - 1)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hklt (by omega)) hcard
      _ = (Fintype.card ι * k) * (v - 1) := (Nat.mul_assoc _ _ _).symm
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Over a `Unique` index type, a multiplicative `(v, k, l)`-difference family is equivalent to a
single multiplicative `(v, k, l)`-difference set `F default`. -/
theorem isMulDifferenceFamily_unique_iff [Unique ι] {v k l : ℕ} {F : ι → Finset G} :
    IsMulDifferenceFamily v k l F ↔ (F default).IsMulDifferenceSet v k l := by
  simp only [isMulDifferenceFamily_iff, isMulDifferenceSet_iff, Unique.forall_iff,
    Fintype.sum_unique]

/-- Per-block right translation preserves multiplicative `(v, k, l)`-difference families. -/
@[to_additive
/-- Per-block right translation preserves additive `(v, k, l)`-difference families. -/]
theorem IsMulDifferenceFamily.image_mul_right {v k l : ℕ} {F : ι → Finset G}
    (hF : IsMulDifferenceFamily v k l F) (c : ι → G) :
    IsMulDifferenceFamily v k l (fun i ↦ (F i).image (· * c i)) := by
  refine ⟨hF.card_group, fun i ↦ ?_, fun g hg ↦ ?_⟩
  · rw [card_image_of_injective (F i) (mul_left_injective (c i)), hF.card_block i]
  · simp only [mulDiffCount_image_mul_right]
    exact hF.sum_diffCount_eq hg

/-- Reindexing along an equivalence `σ : ι' ≃ ι` preserves and reflects
`Finset.IsMulDifferenceFamily`. -/
@[to_additive
/-- Reindexing along an equivalence `σ : ι' ≃ ι` preserves and reflects
`Finset.IsDifferenceFamily`. -/]
theorem _root_.Equiv.isMulDifferenceFamily_comp_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι)
    {v k l : ℕ} {F : ι → Finset G} :
    IsMulDifferenceFamily v k l (fun i ↦ F (σ i)) ↔ IsMulDifferenceFamily v k l F := by
  simp only [isMulDifferenceFamily_iff, σ.forall_congr_left, Equiv.apply_symm_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun g _ ↦ ?_
  rw [Equiv.sum_comp σ (fun i ↦ mulDiffCount (F i) (F i) g)]

/-- Transporting across `e : G ≃* H` preserves and reflects `Finset.IsMulDifferenceFamily`. -/
@[to_additive AddEquiv.isDifferenceFamily_map_iff
/-- Transporting across `e : G ≃+ H` preserves and reflects `Finset.IsDifferenceFamily`. -/]
theorem _root_.MulEquiv.isMulDifferenceFamily_map_iff {H : Type*} [Group H] [Fintype H]
    [DecidableEq H] (e : G ≃* H) {v k l : ℕ} {F : ι → Finset G} :
    IsMulDifferenceFamily v k l (fun i ↦ (F i).map e.toEmbedding) ↔
      IsMulDifferenceFamily v k l F := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  simp only [isMulDifferenceFamily_iff, hcard, card_map]
  constructor
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g hg ↦ ?_⟩
    have h1 := hdiff (e g) (by simpa using hg)
    simpa only [mulDiffCount_map_mulEquiv] using h1
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g' hg' ↦ ?_⟩
    have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
    have h1 := hdiff (e.symm g') (by simpa using hg')
    simpa only [← mulDiffCount_map_mulEquiv e, ← heq] using h1

/-- Passing from `H` to `Multiplicative H` preserves and reflects difference families. -/
theorem isMulDifferenceFamily_map_ofAdd_iff {H : Type*} [AddGroup H] [Fintype H] [DecidableEq H]
    {v k l : ℕ} {F : ι → Finset H} :
    IsMulDifferenceFamily v k l (fun i ↦ (F i).map Multiplicative.ofAdd.toEmbedding) ↔
      IsDifferenceFamily v k l F := by
  have hcard : Fintype.card (Multiplicative H) = Fintype.card H :=
    (Fintype.card_congr Multiplicative.ofAdd).symm
  simp only [isMulDifferenceFamily_iff, isDifferenceFamily_iff, hcard, card_map]
  constructor
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g hg ↦ ?_⟩
    have h1 := hdiff (Multiplicative.ofAdd g) (by simpa using hg)
    simpa only [mulDiffCount_map_ofAdd] using h1
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g hg ↦ ?_⟩
    have hsum : (∑ i : ι, mulDiffCount ((F i).map Multiplicative.ofAdd.toEmbedding)
          ((F i).map Multiplicative.ofAdd.toEmbedding) g) =
        ∑ i : ι, addDiffCount (F i) (F i) (Multiplicative.toAdd g) :=
      Finset.sum_congr rfl fun i _ ↦ mulDiffCount_map_ofAdd (F i) (F i) (Multiplicative.toAdd g)
    rw [hsum]
    exact hdiff (Multiplicative.toAdd g) (by simpa using hg)

/-- Passing from `G` to `Additive G` preserves and reflects difference families. -/
theorem isDifferenceFamily_map_ofMul_iff {v k l : ℕ} {F : ι → Finset G} :
    IsDifferenceFamily v k l (fun i ↦ (F i).map Additive.ofMul.toEmbedding) ↔
      IsMulDifferenceFamily v k l F := by
  have hcard : Fintype.card (Additive G) = Fintype.card G :=
    Fintype.card_congr Additive.ofMul.symm
  simp only [isDifferenceFamily_iff, isMulDifferenceFamily_iff, hcard, card_map]
  constructor
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g hg ↦ ?_⟩
    have h1 := hdiff (Additive.ofMul g) (by simpa using hg)
    simpa only [addDiffCount_map_ofMul] using h1
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g hg ↦ ?_⟩
    have hsum : (∑ i : ι, addDiffCount ((F i).map Additive.ofMul.toEmbedding)
          ((F i).map Additive.ofMul.toEmbedding) g) =
        ∑ i : ι, mulDiffCount (F i) (F i) (Additive.toMul g) :=
      Finset.sum_congr rfl fun i _ ↦ addDiffCount_map_ofMul (F i) (F i) (Additive.toMul g)
    rw [hsum]
    exact hdiff (Additive.toMul g) (by simpa using hg)

end DifferenceFamily

section AddDifferenceFamily

variable {H : Type*} [AddGroup H] [Fintype H] [DecidableEq H] {ι : Type*} [Fintype ι]

/-- Over a `Unique` index type, an additive `(v, k, l)`-difference family is equivalent to a
single `(v, k, l)`-difference set `F default`. -/
theorem isDifferenceFamily_unique_iff [Unique ι] {v k l : ℕ} {F : ι → Finset H} :
    IsDifferenceFamily v k l F ↔ (F default).IsDifferenceSet v k l := by
  simp only [isDifferenceFamily_iff, isDifferenceSet_iff_addDiffCount, Unique.forall_iff,
    Fintype.sum_unique]

attribute [to_additive existing isDifferenceFamily_unique_iff] isMulDifferenceFamily_unique_iff

end AddDifferenceFamily

section RelativeDifferenceFamily

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- A family `F : ι → Finset G` in a finite multiplicative group `G` is a `(v, u, k, l)`-*relative
difference family* relative to `U : Subgroup G` if `Fintype.card G = v`, `Nat.card U = u`, every
block `F i` has cardinality `k`, every non-identity `g ∈ U` has total difference multiplicity `0`,
and every `g ∉ U` has total difference multiplicity `l`. -/
@[to_additive IsRelativeDifferenceFamily
/-- A family `F : ι → Finset G` in a finite additive group `G` is a `(v, u, k, l)`-*relative
difference family* relative to `U : AddSubgroup G` if `Fintype.card G = v`, `Nat.card U = u`,
every block `F i` has cardinality `k`, every nonzero `g ∈ U` has total difference multiplicity `0`,
and every `g ∉ U` has total difference multiplicity `l`. -/]
def IsMulRelativeDifferenceFamily (v u k l : ℕ) (U : Subgroup G) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ Nat.card U = u ∧ (∀ i : ι, #(F i) = k) ∧
    ∀ g : G, g ≠ 1 →
      (g ∈ U → (∑ i : ι, mulDiffCount (F i) (F i) g) = 0) ∧
      (g ∉ U → (∑ i : ι, mulDiffCount (F i) (F i) g) = l)

@[to_additive isRelativeDifferenceFamily_def]
lemma isMulRelativeDifferenceFamily_def (v u k l : ℕ) (U : Subgroup G) (F : ι → Finset G) :
    IsMulRelativeDifferenceFamily v u k l U F = (Fintype.card G = v ∧ Nat.card U = u ∧
      (∀ i : ι, #(F i) = k) ∧ ∀ g : G, g ≠ 1 →
        (g ∈ U → (∑ i : ι, mulDiffCount (F i) (F i) g) = 0) ∧
        (g ∉ U → (∑ i : ι, mulDiffCount (F i) (F i) g) = l)) := rfl

@[to_additive (attr := simp, grind =) isRelativeDifferenceFamily_iff]
lemma isMulRelativeDifferenceFamily_iff {v u k l : ℕ} {U : Subgroup G} {F : ι → Finset G} :
    IsMulRelativeDifferenceFamily v u k l U F ↔ Fintype.card G = v ∧ Nat.card U = u ∧
      (∀ i : ι, #(F i) = k) ∧ ∀ g : G, g ≠ 1 →
        (g ∈ U → (∑ i : ι, mulDiffCount (F i) (F i) g) = 0) ∧
        (g ∉ U → (∑ i : ι, mulDiffCount (F i) (F i) g) = l) := Iff.rfl

@[to_additive]
lemma IsMulRelativeDifferenceFamily.card_group {v u k l : ℕ} {U : Subgroup G} {F : ι → Finset G}
    (hF : IsMulRelativeDifferenceFamily v u k l U F) : Fintype.card G = v := hF.1

@[to_additive]
lemma IsMulRelativeDifferenceFamily.card_subgroup {v u k l : ℕ} {U : Subgroup G} {F : ι → Finset G}
    (hF : IsMulRelativeDifferenceFamily v u k l U F) : Nat.card U = u := hF.2.1

@[to_additive]
lemma IsMulRelativeDifferenceFamily.card_block {v u k l : ℕ} {U : Subgroup G} {F : ι → Finset G}
    (hF : IsMulRelativeDifferenceFamily v u k l U F) (i : ι) : #(F i) = k := hF.2.2.1 i

@[to_additive]
lemma IsMulRelativeDifferenceFamily.sum_diffCount_eq_zero {v u k l : ℕ} {U : Subgroup G}
    {F : ι → Finset G} (hF : IsMulRelativeDifferenceFamily v u k l U F) {g : G} (hg1 : g ≠ 1)
    (hgU : g ∈ U) : ∑ i : ι, mulDiffCount (F i) (F i) g = 0 :=
  (hF.2.2.2 g hg1).1 hgU

@[to_additive]
lemma IsMulRelativeDifferenceFamily.sum_diffCount_eq_of_notMem {v u k l : ℕ} {U : Subgroup G}
    {F : ι → Finset G} (hF : IsMulRelativeDifferenceFamily v u k l U F) {g : G} (hgU : g ∉ U) :
    ∑ i : ι, mulDiffCount (F i) (F i) g = l :=
  (hF.2.2.2 g (fun h ↦ hgU (h ▸ U.one_mem))).2 hgU

@[to_additive]
lemma IsMulRelativeDifferenceFamily.pos_subgroup {v u k l : ℕ} {U : Subgroup G} {F : ι → Finset G}
    (hF : IsMulRelativeDifferenceFamily v u k l U F) : 0 < u :=
  hF.card_subgroup ▸ Nat.card_pos

@[to_additive]
lemma IsMulRelativeDifferenceFamily.card_subgroup_le {v u k l : ℕ} {U : Subgroup G}
    {F : ι → Finset G} (hF : IsMulRelativeDifferenceFamily v u k l U F) : u ≤ v := by
  classical
  have hle : #(univ.filter (· ∈ U)) ≤ #(univ : Finset G) := card_le_card (filter_subset _ _)
  have hU : #(univ.filter (· ∈ U)) = u := by
    rw [← hF.card_subgroup, Nat.card_eq_fintype_card]
    simpa using (Fintype.card_subtype (fun x : G ↦ x ∈ U)).symm
  rwa [hU, card_univ, hF.card_group] at hle

/-- Two elements `a, b ∈ F i` in a block of a multiplicative relative difference family with
`a * b⁻¹ ∈ U` must be equal. -/
@[to_additive IsRelativeDifferenceFamily.eq_of_sub_mem
/-- Two elements `a, b ∈ F i` in a block of an additive relative difference family with
`a - b ∈ U` must be equal. -/]
theorem IsMulRelativeDifferenceFamily.eq_of_mul_inv_mem {v u k l : ℕ} {U : Subgroup G}
    {F : ι → Finset G} (hF : IsMulRelativeDifferenceFamily v u k l U F) {i : ι} {a b : G}
    (ha : a ∈ F i) (hb : b ∈ F i) (hab : a * b⁻¹ ∈ U) : a = b := by
  by_contra hne
  have hg1 : a * b⁻¹ ≠ 1 := fun h ↦ hne (mul_inv_eq_one.mp h)
  have hpos : 0 < mulDiffCount (F i) (F i) (a * b⁻¹) := mulDiffCount_pos_of_mem ha hb rfl
  have hle : mulDiffCount (F i) (F i) (a * b⁻¹) ≤
      ∑ j : ι, mulDiffCount (F j) (F j) (a * b⁻¹) :=
    single_le_sum (f := fun j ↦ mulDiffCount (F j) (F j) (a * b⁻¹))
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  rw [hF.sum_diffCount_eq_zero hg1 hab] at hle
  omega

/-- Counting identity for a multiplicative `(v, u, k, l)`-relative difference family:
`Fintype.card ι * (k * (k - 1)) = l * (v - u)`. -/
@[to_additive
/-- Counting identity for an additive `(v, u, k, l)`-relative difference family:
`Fintype.card ι * (k * (k - 1)) = l * (v - u)`. -/]
theorem IsMulRelativeDifferenceFamily.counting_eq {v u k l : ℕ} {U : Subgroup G}
    {F : ι → Finset G} (hF : IsMulRelativeDifferenceFamily v u k l U F) :
    Fintype.card ι * (k * (k - 1)) = l * (v - u) := by
  classical
  let Ufin : Finset G := univ.filter (· ∈ U)
  have hUcard : #Ufin = u := by
    rw [← hF.card_subgroup, Nat.card_eq_fintype_card]
    simpa [Ufin] using (Fintype.card_subtype (fun x : G ↦ x ∈ U)).symm
  have hsub : Ufin.erase 1 ⊆ (univ : Finset G).erase 1 := erase_subset_erase 1 (filter_subset _ _)
  have h1U : (1 : G) ∈ Ufin := mem_filter.mpr ⟨mem_univ 1, U.one_mem⟩
  have hsplit := sum_sdiff hsub (f := fun g ↦ ∑ i : ι, mulDiffCount (F i) (F i) g)
  have hUsum : ∑ g ∈ Ufin.erase 1, ∑ i : ι, mulDiffCount (F i) (F i) g = 0 :=
    sum_eq_zero fun g hg ↦ hF.sum_diffCount_eq_zero (mem_erase.mp hg).1
      (mem_filter.mp (mem_erase.mp hg).2).2
  have hCcard : #((univ : Finset G).erase 1 \ Ufin.erase 1) = v - u := by
    have hu : 1 ≤ u := hF.pos_subgroup
    have huv : u ≤ v := hF.card_subgroup_le
    rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ 1), card_erase_of_mem h1U,
      card_univ, hF.card_group, hUcard]
    omega
  have hCsum : ∑ g ∈ (univ : Finset G).erase 1 \ Ufin.erase 1,
      ∑ i : ι, mulDiffCount (F i) (F i) g = (v - u) * l := by
    rw [sum_congr rfl fun g hg ↦ ?_, sum_const, hCcard, smul_eq_mul]
    rw [mem_sdiff, mem_erase, mem_erase] at hg
    exact hF.sum_diffCount_eq_of_notMem fun h ↦ hg.2 ⟨hg.1.1, mem_filter.mpr ⟨mem_univ g, h⟩⟩
  have hlhs : ∑ g ∈ (univ : Finset G).erase 1, ∑ i : ι, mulDiffCount (F i) (F i) g =
      Fintype.card ι * (k * (k - 1)) := by
    rw [sum_comm]
    calc
      ∑ i : ι, ∑ g ∈ (univ : Finset G).erase 1, mulDiffCount (F i) (F i) g
        = ∑ i : ι, #(F i) * (#(F i) - 1) :=
          sum_congr rfl fun i _ ↦ sum_mulDiffCount_erase_one (F i)
      _ = ∑ _i : ι, k * (k - 1) := sum_congr rfl fun i _ ↦ by rw [hF.card_block i]
      _ = Fintype.card ι * (k * (k - 1)) := by rw [sum_const, card_univ, smul_eq_mul]
  rw [← hsplit, hUsum, add_zero, hCsum, Nat.mul_comm] at hlhs
  exact hlhs.symm

/-- A nonempty multiplicative `(v, u, k, l)`-relative difference family with `2 ≤ k` satisfies
`0 < l`. -/
@[to_additive
/-- A nonempty additive `(v, u, k, l)`-relative difference family with `2 ≤ k` satisfies
`0 < l`. -/]
theorem IsMulRelativeDifferenceFamily.pos {v u k l : ℕ} {U : Subgroup G} {F : ι → Finset G}
    (hF : IsMulRelativeDifferenceFamily v u k l U F) (hι : Nonempty ι) (hk : 2 ≤ k) : 0 < l := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hpos : 0 < Fintype.card ι * (k * (k - 1)) :=
    Nat.mul_pos hcard (Nat.mul_pos (by omega) (by omega))
  rw [hF.counting_eq] at hpos
  exact Nat.pos_of_mul_pos_right hpos

/-- A multiplicative `(v, 1, k, l)`-relative difference family relative to `⊥` is equivalent to a
multiplicative `(v, k, l)`-difference family. -/
@[to_additive isRelativeDifferenceFamily_bot_iff
/-- An additive `(v, 1, k, l)`-relative difference family relative to `⊥` is equivalent to an
additive `(v, k, l)`-difference family. -/]
theorem isMulRelativeDifferenceFamily_bot_iff {v k l : ℕ} {F : ι → Finset G} :
    IsMulRelativeDifferenceFamily v 1 k l (⊥ : Subgroup G) F ↔
      IsMulDifferenceFamily v k l F := by
  have hbot : Nat.card (⊥ : Subgroup G) = 1 := Nat.card_unique
  simp only [isMulRelativeDifferenceFamily_iff, isMulDifferenceFamily_iff, hbot, true_and]
  constructor
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g hg ↦ ?_⟩
    exact (hdiff g hg).2 (by simpa [Subgroup.mem_bot] using hg)
  · rintro ⟨hv, hk, hdiff⟩
    refine ⟨hv, hk, fun g hg ↦ ?_⟩
    refine ⟨fun hgbot ↦ False.elim (hg (Subgroup.mem_bot.mp hgbot)), fun _ ↦ hdiff g hg⟩

/-- Over a `Unique` index type with `v = m * u`, a multiplicative `(v, u, k, l)`-relative
difference family is equivalent to a multiplicative `(m, u, k, l)`-relative difference set
`F default`. -/
@[to_additive isRelativeDifferenceFamily_unique_iff
/-- Over a `Unique` index type with `v = m * u`, an additive `(v, u, k, l)`-relative difference
family is equivalent to an additive `(m, u, k, l)`-relative difference set `F default`. -/]
theorem isMulRelativeDifferenceFamily_unique_iff [Unique ι] {v m u k l : ℕ} (hv : v = m * u)
    {U : Subgroup G} {F : ι → Finset G} :
    IsMulRelativeDifferenceFamily v u k l U F ↔
      (F default).IsMulRelativeDifferenceSet m u k l U := by
  subst hv
  simp only [isMulRelativeDifferenceFamily_iff, isMulRelativeDifferenceSet_iff, Unique.forall_iff,
    Fintype.sum_unique]

/-- Per-block right translation preserves multiplicative `(v, u, k, l)`-relative difference
families. -/
@[to_additive
/-- Per-block right translation preserves additive `(v, u, k, l)`-relative difference
families. -/]
theorem IsMulRelativeDifferenceFamily.image_mul_right {v u k l : ℕ} {U : Subgroup G}
    {F : ι → Finset G} (hF : IsMulRelativeDifferenceFamily v u k l U F) (c : ι → G) :
    IsMulRelativeDifferenceFamily v u k l U (fun i ↦ (F i).image (· * c i)) := by
  refine ⟨hF.card_group, hF.card_subgroup, fun i ↦ ?_, fun g hg ↦ ⟨fun hgU ↦ ?_, fun hgU ↦ ?_⟩⟩
  · rw [card_image_of_injective (F i) (mul_left_injective (c i)), hF.card_block i]
  · simp only [mulDiffCount_image_mul_right]
    exact hF.sum_diffCount_eq_zero hg hgU
  · simp only [mulDiffCount_image_mul_right]
    exact hF.sum_diffCount_eq_of_notMem hgU

/-- Reindexing along an equivalence `σ : ι' ≃ ι` preserves and reflects
`Finset.IsMulRelativeDifferenceFamily`. -/
@[to_additive
/-- Reindexing along an equivalence `σ : ι' ≃ ι` preserves and reflects
`Finset.IsRelativeDifferenceFamily`. -/]
theorem _root_.Equiv.isMulRelativeDifferenceFamily_comp_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι)
    {v u k l : ℕ} {U : Subgroup G} {F : ι → Finset G} :
    IsMulRelativeDifferenceFamily v u k l U (fun i ↦ F (σ i)) ↔
      IsMulRelativeDifferenceFamily v u k l U F := by
  simp only [isMulRelativeDifferenceFamily_iff, σ.forall_congr_left, Equiv.apply_symm_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun g _ ↦ ?_
  rw [Equiv.sum_comp σ (fun i ↦ mulDiffCount (F i) (F i) g)]

/-- Transporting across `e : G ≃* H` preserves and reflects
`Finset.IsMulRelativeDifferenceFamily`. -/
@[to_additive AddEquiv.isRelativeDifferenceFamily_map_iff
/-- Transporting across `e : G ≃+ H` preserves and reflects
`Finset.IsRelativeDifferenceFamily`. -/]
theorem _root_.MulEquiv.isMulRelativeDifferenceFamily_map_iff {H : Type*} [Group H] [Fintype H]
    [DecidableEq H] (e : G ≃* H) {v u k l : ℕ} {U : Subgroup G} {F : ι → Finset G} :
    IsMulRelativeDifferenceFamily v u k l (U.map e.toMonoidHom)
        (fun i ↦ (F i).map e.toEmbedding) ↔
      IsMulRelativeDifferenceFamily v u k l U F := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  have hU : Nat.card (U.map e.toMonoidHom) = Nat.card U :=
    Nat.card_congr (e.subgroupMap U).symm.toEquiv
  simp only [isMulRelativeDifferenceFamily_iff, hcard, hU, card_map]
  constructor
  · rintro ⟨hv, hu, hk, hdiff⟩
    refine ⟨hv, hu, hk, fun g hg ↦ ⟨fun hgU ↦ ?_, fun hgU ↦ ?_⟩⟩
    · have h1 := (hdiff (e g) (by simpa using hg)).1 (Subgroup.mem_map_of_mem e.toMonoidHom hgU)
      simpa only [mulDiffCount_map_mulEquiv] using h1
    · have h1 := (hdiff (e g) (by simpa using hg)).2 (by simpa using hgU)
      simpa only [mulDiffCount_map_mulEquiv] using h1
  · rintro ⟨hv, hu, hk, hdiff⟩
    refine ⟨hv, hu, hk, fun g' hg' ↦ ⟨fun hgU' ↦ ?_, fun hgU' ↦ ?_⟩⟩
    · have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
      have hmem : e.symm g' ∈ U := by
        rcases Subgroup.mem_map.mp hgU' with ⟨x, hx, hxe⟩
        have hxeq : x = e.symm g' := e.injective (by simpa using hxe)
        exact hxeq ▸ hx
      have h1 := (hdiff (e.symm g') (by simpa using hg')).1 hmem
      simpa only [← mulDiffCount_map_mulEquiv e, ← heq] using h1
    · have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
      have hnmem : e.symm g' ∉ U := fun hx ↦
        hgU' (e.apply_symm_apply g' ▸ Subgroup.mem_map_of_mem e.toMonoidHom hx)
      have h1 := (hdiff (e.symm g') (by simpa using hg')).2 hnmem
      simpa only [← mulDiffCount_map_mulEquiv e, ← heq] using h1

/-- Passing from `H` to `Multiplicative H` preserves and reflects relative difference families. -/
theorem isMulRelativeDifferenceFamily_map_ofAdd_iff {H : Type*} [AddGroup H] [Fintype H]
    [DecidableEq H] {v u k l : ℕ} {U : AddSubgroup H} {F : ι → Finset H} :
    IsMulRelativeDifferenceFamily v u k l U.toSubgroup
        (fun i ↦ (F i).map Multiplicative.ofAdd.toEmbedding) ↔
      IsRelativeDifferenceFamily v u k l U F := by
  have hcard : Fintype.card (Multiplicative H) = Fintype.card H :=
    (Fintype.card_congr Multiplicative.ofAdd).symm
  have hU : Nat.card U.toSubgroup = Nat.card U := rfl
  simp only [isMulRelativeDifferenceFamily_iff, isRelativeDifferenceFamily_iff, hcard, hU,
    card_map]
  constructor
  · rintro ⟨hv, hu, hk, hdiff⟩
    refine ⟨hv, hu, hk, fun g hg ↦ ⟨fun hgU ↦ ?_, fun hgU ↦ ?_⟩⟩
    · have h1 := (hdiff (Multiplicative.ofAdd g) (by simpa using hg)).1 hgU
      simpa only [mulDiffCount_map_ofAdd] using h1
    · have h1 := (hdiff (Multiplicative.ofAdd g) (by simpa using hg)).2 hgU
      simpa only [mulDiffCount_map_ofAdd] using h1
  · rintro ⟨hv, hu, hk, hdiff⟩
    refine ⟨hv, hu, hk, fun g hg ↦ ⟨fun hgU ↦ ?_, fun hgU ↦ ?_⟩⟩
    · have hsum : (∑ i : ι, mulDiffCount ((F i).map Multiplicative.ofAdd.toEmbedding)
            ((F i).map Multiplicative.ofAdd.toEmbedding) g) =
          ∑ i : ι, addDiffCount (F i) (F i) (Multiplicative.toAdd g) :=
        Finset.sum_congr rfl fun i _ ↦
          mulDiffCount_map_ofAdd (F i) (F i) (Multiplicative.toAdd g)
      rw [hsum]
      exact (hdiff (Multiplicative.toAdd g) (by simpa using hg)).1 hgU
    · have hsum : (∑ i : ι, mulDiffCount ((F i).map Multiplicative.ofAdd.toEmbedding)
            ((F i).map Multiplicative.ofAdd.toEmbedding) g) =
          ∑ i : ι, addDiffCount (F i) (F i) (Multiplicative.toAdd g) :=
        Finset.sum_congr rfl fun i _ ↦
          mulDiffCount_map_ofAdd (F i) (F i) (Multiplicative.toAdd g)
      rw [hsum]
      exact (hdiff (Multiplicative.toAdd g) (by simpa using hg)).2 hgU

/-- Passing from `G` to `Additive G` preserves and reflects relative difference families. -/
theorem isRelativeDifferenceFamily_map_ofMul_iff {v u k l : ℕ} {U : Subgroup G}
    {F : ι → Finset G} :
    IsRelativeDifferenceFamily v u k l U.toAddSubgroup
        (fun i ↦ (F i).map Additive.ofMul.toEmbedding) ↔
      IsMulRelativeDifferenceFamily v u k l U F := by
  have hcard : Fintype.card (Additive G) = Fintype.card G :=
    Fintype.card_congr Additive.ofMul.symm
  have hU : Nat.card U.toAddSubgroup = Nat.card U := rfl
  simp only [isRelativeDifferenceFamily_iff, isMulRelativeDifferenceFamily_iff, hcard, hU,
    card_map]
  constructor
  · rintro ⟨hv, hu, hk, hdiff⟩
    refine ⟨hv, hu, hk, fun g hg ↦ ⟨fun hgU ↦ ?_, fun hgU ↦ ?_⟩⟩
    · have h1 := (hdiff (Additive.ofMul g) (by simpa using hg)).1 hgU
      simpa only [addDiffCount_map_ofMul] using h1
    · have h1 := (hdiff (Additive.ofMul g) (by simpa using hg)).2 hgU
      simpa only [addDiffCount_map_ofMul] using h1
  · rintro ⟨hv, hu, hk, hdiff⟩
    refine ⟨hv, hu, hk, fun g hg ↦ ⟨fun hgU ↦ ?_, fun hgU ↦ ?_⟩⟩
    · have hsum : (∑ i : ι, addDiffCount ((F i).map Additive.ofMul.toEmbedding)
            ((F i).map Additive.ofMul.toEmbedding) g) =
          ∑ i : ι, mulDiffCount (F i) (F i) (Additive.toMul g) :=
        Finset.sum_congr rfl fun i _ ↦ addDiffCount_map_ofMul (F i) (F i) (Additive.toMul g)
      rw [hsum]
      exact (hdiff (Additive.toMul g) (by simpa using hg)).1 hgU
    · have hsum : (∑ i : ι, addDiffCount ((F i).map Additive.ofMul.toEmbedding)
            ((F i).map Additive.ofMul.toEmbedding) g) =
          ∑ i : ι, mulDiffCount (F i) (F i) (Additive.toMul g) :=
        Finset.sum_congr rfl fun i _ ↦ addDiffCount_map_ofMul (F i) (F i) (Additive.toMul g)
      rw [hsum]
      exact (hdiff (Additive.toMul g) (by simpa using hg)).2 hgU

end RelativeDifferenceFamily

end Finset

namespace ZMod

section CyclicSubgroup

/-- The canonical subgroup of order `k` in `ZMod v` (when `0 < v`, `0 < k`, and `k ∣ v`),
generated by `(v / k : ZMod v)`. -/
def zmodOrderSubgroup (v k : ℕ) : AddSubgroup (ZMod v) :=
  AddSubgroup.zmultiples (((v / k : ℕ) : ZMod v))

lemma zmodOrderSubgroup_def (v k : ℕ) :
    zmodOrderSubgroup v k = AddSubgroup.zmultiples (((v / k : ℕ) : ZMod v)) := rfl

/-- An element `x : ZMod v` lies in `ZMod.zmodOrderSubgroup v k` iff `k • x = 0`
(when `0 < v`, `0 < k`, and `k ∣ v`). -/
theorem mem_zmodOrderSubgroup_iff_nsmul_eq_zero {v k : ℕ} (hv : 0 < v) (hk0 : 0 < k) (hk : k ∣ v)
    {x : ZMod v} : x ∈ zmodOrderSubgroup v k ↔ k • x = 0 := by
  have : NeZero v := ⟨hv.ne'⟩
  have hkm : k * (v / k) = v := Nat.mul_div_cancel' hk
  constructor
  · rintro ⟨c, rfl⟩
    have hgen : (k : ℤ) • ((v / k : ℕ) : ZMod v) = 0 := by
      rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, hkm, natCast_self]
    rw [← natCast_zsmul, smul_comm, hgen, smul_zero]
  · intro hkx
    have hdvd_mul : v ∣ k * x.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ← nsmul_eq_mul, ZMod.natCast_zmod_val]
      exact hkx
    have hdvd_mul' : k * (v / k) ∣ k * x.val := hkm.symm ▸ hdvd_mul
    have hdvd : v / k ∣ x.val := (Nat.mul_dvd_mul_iff_left hk0).mp hdvd_mul'
    rcases hdvd with ⟨j, hj⟩
    refine ⟨(j : ℤ), ?_⟩
    change (j : ℤ) • ((v / k : ℕ) : ZMod v) = x
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hj, ZMod.natCast_zmod_val]

/-- An element `x : ZMod v` lies in `ZMod.zmodOrderSubgroup v k` iff `v / k ∣ x.val`
(when `0 < v`, `0 < k`, and `k ∣ v`). -/
theorem mem_zmodOrderSubgroup_iff {v k : ℕ} (hv : 0 < v) (hk0 : 0 < k) (hk : k ∣ v) {x : ZMod v} :
    x ∈ zmodOrderSubgroup v k ↔ v / k ∣ x.val := by
  have : NeZero v := ⟨hv.ne'⟩
  have hkm : k * (v / k) = v := Nat.mul_div_cancel' hk
  rw [mem_zmodOrderSubgroup_iff_nsmul_eq_zero hv hk0 hk]
  constructor
  · intro hkx
    have hdvd_mul : v ∣ k * x.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ← nsmul_eq_mul, ZMod.natCast_zmod_val]
      exact hkx
    have hdvd_mul' : k * (v / k) ∣ k * x.val := hkm.symm ▸ hdvd_mul
    exact (Nat.mul_dvd_mul_iff_left hk0).mp hdvd_mul'
  · rintro ⟨j, hj⟩
    calc
      k • x = k • (x.val : ZMod v) := by rw [ZMod.natCast_zmod_val]
      _ = ((k * (v / k * j) : ℕ) : ZMod v) := by rw [nsmul_eq_mul, ← Nat.cast_mul, hj]
      _ = (((k * (v / k)) * j : ℕ) : ZMod v) := by rw [Nat.mul_assoc]
      _ = ((v * j : ℕ) : ZMod v) := by rw [hkm]
      _ = 0 := by simp

/-- An element `x : ZMod v` lies in `ZMod.zmodOrderSubgroup v k` iff it has the form
`((j * (v / k) : ℕ) : ZMod v)` for some `j < k` (when `0 < v`, `0 < k`, and `k ∣ v`). -/
theorem mem_zmodOrderSubgroup_iff_exists {v k : ℕ} (hv : 0 < v) (hk0 : 0 < k) (hk : k ∣ v)
    {x : ZMod v} :
    x ∈ zmodOrderSubgroup v k ↔ ∃ j < k, x = ((j * (v / k) : ℕ) : ZMod v) := by
  have : NeZero v := ⟨hv.ne'⟩
  have hkm : (v / k) * k = v := Nat.div_mul_cancel hk
  have hmpos : 0 < v / k := Nat.div_pos (Nat.le_of_dvd hv hk) hk0
  rw [mem_zmodOrderSubgroup_iff hv hk0 hk]
  constructor
  · rintro ⟨j, hj⟩
    have hlt : j * (v / k) < k * (v / k) := by
      rw [Nat.mul_comm j, ← hj, Nat.mul_comm k, hkm]
      exact ZMod.val_lt x
    refine ⟨j, Nat.lt_of_mul_lt_mul_right hlt, ?_⟩
    rw [mul_comm, ← hj, ZMod.natCast_zmod_val]
  · rintro ⟨j, hjlt, rfl⟩
    have hlt : j * (v / k) < v := calc
      j * (v / k) < k * (v / k) := Nat.mul_lt_mul_of_pos_right hjlt hmpos
      _ = v := Nat.mul_div_cancel' hk
    rw [ZMod.val_natCast_of_lt hlt]
    exact dvd_mul_left (v / k) j

/-- When `0 < v`, `0 < k`, and `k ∣ v`, the subgroup `ZMod.zmodOrderSubgroup v k` has
cardinality `k`. -/
theorem card_zmodOrderSubgroup {v k : ℕ} (hv : 0 < v) (hk0 : 0 < k) (hk : k ∣ v) :
    Nat.card (zmodOrderSubgroup v k) = k := by
  have : NeZero v := ⟨hv.ne'⟩
  have hkm : k * (v / k) = v := Nat.mul_div_cancel' hk
  have hmpos : 0 < v / k := Nat.div_pos (Nat.le_of_dvd hv hk) hk0
  rw [zmodOrderSubgroup, Nat.card_zmultiples, addOrderOf_eq_iff hk0]
  refine ⟨?_, fun n hn hnpos ↦ ?_⟩
  · rw [nsmul_eq_mul, ← Nat.cast_mul, hkm, natCast_self]
  · intro hzero
    rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hzero
    have hzero' : k * (v / k) ∣ n * (v / k) := hkm.symm ▸ hzero
    have hdvd : k ∣ n := (Nat.mul_dvd_mul_iff_right hmpos).mp hzero'
    exact absurd (Nat.le_of_dvd hnpos hdvd) (not_le_of_gt hn)

/-- Every additive automorphism of `ZMod v` leaves `ZMod.zmodOrderSubgroup v k` invariant. -/
theorem _root_.AddEquiv.map_zmodOrderSubgroup {v k : ℕ} (φ : ZMod v ≃+ ZMod v) :
    (zmodOrderSubgroup v k).map φ.toAddMonoidHom = zmodOrderSubgroup v k := by
  by_cases hv : v = 0
  · subst hv
    simp [zmodOrderSubgroup]
  · have : NeZero v := ⟨hv⟩
    have hsub : ∀ (ψ : ZMod v ≃+ ZMod v),
        (zmodOrderSubgroup v k).map ψ.toAddMonoidHom ≤ zmodOrderSubgroup v k := by
      intro ψ
      rw [AddSubgroup.map_le_iff_le_comap]
      intro x hx
      rcases hx with ⟨c, rfl⟩
      change ψ (c • ((v / k : ℕ) : ZMod v)) ∈ AddSubgroup.zmultiples (((v / k : ℕ) : ZMod v))
      have hgen : ψ (((v / k : ℕ) : ZMod v)) ∈
          AddSubgroup.zmultiples (((v / k : ℕ) : ZMod v)) := by
        refine ⟨((ψ 1).val : ℤ), ?_⟩
        have h1 : (((v / k : ℕ) : ZMod v)) = (v / k : ℕ) • (1 : ZMod v) := by
          rw [nsmul_eq_mul, mul_one]
        change ((ψ 1).val : ℤ) • (((v / k : ℕ) : ZMod v)) = ψ (((v / k : ℕ) : ZMod v))
        calc
          ((ψ 1).val : ℤ) • (((v / k : ℕ) : ZMod v))
            = (ψ 1).val • (((v / k : ℕ) : ZMod v)) := natCast_zsmul _ _
          _ = ((ψ 1).val : ZMod v) * (((v / k : ℕ) : ZMod v)) := nsmul_eq_mul _ _
          _ = (ψ 1) * (((v / k : ℕ) : ZMod v)) := by rw [ZMod.natCast_zmod_val]
          _ = (((v / k : ℕ) : ZMod v)) * ψ 1 := mul_comm _ _
          _ = (v / k : ℕ) • ψ 1 := (nsmul_eq_mul _ _).symm
          _ = ψ ((v / k : ℕ) • (1 : ZMod v)) := (map_nsmul ψ (v / k) 1).symm
          _ = ψ (((v / k : ℕ) : ZMod v)) := by rw [← h1]
      rw [map_zsmul]
      exact AddSubgroup.zsmul_mem _ hgen c
    refine le_antisymm (hsub φ) ?_
    intro x hx
    have hmem : φ.symm x ∈ zmodOrderSubgroup v k :=
      hsub φ.symm (AddSubgroup.mem_map_of_mem φ.symm.toAddMonoidHom hx)
    exact ⟨φ.symm x, hmem, φ.apply_symm_apply x⟩

/-- The finite set of elements of `ZMod.zmodOrderSubgroup v k`:
`{0, v/k, 2*(v/k), ..., (k - 1)*(v/k)}` in `ZMod v`. -/
def zmodOrderFinset (v k : ℕ) : Finset (ZMod v) :=
  (Finset.range k).image fun j ↦ ((j * (v / k) : ℕ) : ZMod v)

lemma zmodOrderFinset_def (v k : ℕ) :
    zmodOrderFinset v k = (Finset.range k).image fun j ↦ ((j * (v / k) : ℕ) : ZMod v) := rfl

/-- Membership in `ZMod.zmodOrderFinset v k` coincides with membership in
`ZMod.zmodOrderSubgroup v k` when `0 < v`, `0 < k`, and `k ∣ v`. -/
theorem mem_zmodOrderFinset_iff {v k : ℕ} (hv : 0 < v) (hk0 : 0 < k) (hk : k ∣ v) {x : ZMod v} :
    x ∈ zmodOrderFinset v k ↔ x ∈ zmodOrderSubgroup v k := by
  rw [zmodOrderFinset, Finset.mem_image, mem_zmodOrderSubgroup_iff_exists hv hk0 hk]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_range.mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_range.mpr hj, rfl⟩

/-- When `0 < v`, `0 < k`, and `k ∣ v`, `ZMod.zmodOrderFinset v k` has cardinality `k`. -/
theorem card_zmodOrderFinset {v k : ℕ} (hv : 0 < v) (hk0 : 0 < k) (hk : k ∣ v) :
    (zmodOrderFinset v k).card = k := by
  have : NeZero v := ⟨hv.ne'⟩
  have hkm : k * (v / k) = v := Nat.mul_div_cancel' hk
  have hmpos : 0 < v / k := Nat.div_pos (Nat.le_of_dvd hv hk) hk0
  rw [zmodOrderFinset, Finset.card_image_of_injOn]
  · exact Finset.card_range k
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hlt₁ : j₁ * (v / k) < v := calc
      j₁ * (v / k) < k * (v / k) := Nat.mul_lt_mul_of_pos_right hj₁ hmpos
      _ = v := hkm
    have hlt₂ : j₂ * (v / k) < v := calc
      j₂ * (v / k) < k * (v / k) := Nat.mul_lt_mul_of_pos_right hj₂ hmpos
      _ = v := hkm
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact Nat.eq_of_mul_eq_mul_right hmpos hval

end CyclicSubgroup

section ListCertificates

/-- Converts a list of natural numbers into a finite subset of `ZMod v`. -/
def listBlockToZMod (v : ℕ) (xs : List ℕ) : Finset (ZMod v) :=
  (xs.map (Nat.cast : ℕ → ZMod v)).toFinset

lemma listBlockToZMod_def (v : ℕ) (xs : List ℕ) :
    listBlockToZMod v xs = (xs.map (Nat.cast : ℕ → ZMod v)).toFinset := rfl

@[simp]
lemma mem_listBlockToZMod_iff {v : ℕ} {xs : List ℕ} {x : ZMod v} :
    x ∈ listBlockToZMod v xs ↔ ∃ n ∈ xs, (n : ZMod v) = x := by
  simp [listBlockToZMod]

/-- If `xs : List ℕ` is duplicate-free and all entries satisfy `< v`, then
`#(listBlockToZMod v xs) = xs.length`. -/
theorem card_listBlockToZMod_eq_length {v : ℕ} {xs : List ℕ} (hnd : xs.Nodup)
    (hlt : ∀ x ∈ xs, x < v) : (listBlockToZMod v xs).card = xs.length := by
  cases xs with
  | nil => simp [listBlockToZMod]
  | cons a tl =>
    have hv : 0 < v := lt_of_le_of_lt (Nat.zero_le a) (hlt a (List.mem_cons_self))
    have : NeZero v := ⟨hv.ne'⟩
    have hmap_nd : ((a :: tl).map (Nat.cast : ℕ → ZMod v)).Nodup := by
      refine hnd.map_on fun x hx y hy heq ↦ ?_
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (hlt x hx), ZMod.val_natCast_of_lt (hlt y hy)] at hval
    rw [listBlockToZMod, List.toFinset_card_of_nodup hmap_nd, List.length_map]

/-- Computes the ordered list of nonzero residues `(x - y) mod v` for distinct `x, y ∈ xs`. -/
def listBlockDiffs (v : ℕ) (xs : List ℕ) : List ℕ :=
  xs.flatMap fun x ↦ xs.filterMap fun y ↦ if x = y then none else some ((x + v - y) % v)

lemma listBlockDiffs_def (v : ℕ) (xs : List ℕ) :
    listBlockDiffs v xs =
      xs.flatMap fun x ↦ xs.filterMap fun y ↦ if x = y then none else some ((x + v - y) % v) :=
  rfl

/-- Concatenates `listBlockDiffs v B` across all blocks `B ∈ blocks`. -/
def listFamilyDiffs (v : ℕ) (blocks : List (List ℕ)) : List ℕ :=
  blocks.flatMap (listBlockDiffs v)

lemma listFamilyDiffs_def (v : ℕ) (blocks : List (List ℕ)) :
    listFamilyDiffs v blocks = blocks.flatMap (listBlockDiffs v) := rfl

private lemma zmod_sub_eq_iff_mod {v x y d : ℕ} (hv : 0 < v) (hy : y < v) (hd : d < v) :
    ((x : ZMod v) - (y : ZMod v) = (d : ZMod v)) ↔ (x + v - y) % v = d := by
  have : NeZero v := ⟨hv.ne'⟩
  have hsub_cast : (((x + v - y) % v : ℕ) : ZMod v) = (x : ZMod v) - (y : ZMod v) := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  constructor
  · intro heq
    have hcast : (((x + v - y) % v : ℕ) : ZMod v) = (d : ZMod v) := hsub_cast.trans heq
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hv), ZMod.val_natCast_of_lt hd] at hval
  · intro heq
    rw [← hsub_cast, heq]

private lemma count_filterMap_blockDiff (v x d : ℕ) (hv : 0 < v) (hd0 : 0 < d) (hdv : d < v) :
    ∀ ys : List ℕ, ys.Nodup → (∀ y ∈ ys, y < v) →
      List.count d (ys.filterMap fun y ↦ if x = y then none else some ((x + v - y) % v)) =
        (ys.toFinset.filter fun y : ℕ ↦ (x : ZMod v) - (y : ZMod v) = (d : ZMod v)).card
  | [], _, _ => by simp
  | y :: ys, hnd, hlt => by
    have : NeZero v := ⟨hv.ne'⟩
    have hy_notMem : y ∉ ys := (List.nodup_cons.mp hnd).1
    have hys_nd : ys.Nodup := (List.nodup_cons.mp hnd).2
    have hy_lt : y < v := hlt y List.mem_cons_self
    have hys_lt : ∀ z ∈ ys, z < v := fun z hz ↦ hlt z (List.mem_cons_of_mem y hz)
    have ih := count_filterMap_blockDiff v x d hv hd0 hdv ys hys_nd hys_lt
    have hy_fin : y ∉ ys.toFinset := by simpa using hy_notMem
    rw [List.toFinset_cons, Finset.filter_insert]
    by_cases hxy : x = y
    · subst hxy
      have hfalse : ¬ ((x : ZMod v) - (x : ZMod v) = (d : ZMod v)) := by
        rw [sub_self]
        intro hzero
        have hval := congrArg ZMod.val hzero
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt hdv] at hval
        omega
      simp only [List.filterMap_cons, ↓reduceIte, hfalse]
      exact ih
    · have hiff := zmod_sub_eq_iff_mod (x := x) hv hy_lt hdv
      simp only [List.filterMap_cons, hxy, ↓reduceIte, List.count_cons, ih]
      by_cases hp : (x : ZMod v) - (y : ZMod v) = (d : ZMod v)
      · have hmod : (x + v - y) % v = d := hiff.mp hp
        have hnot :
            y ∉ ys.toFinset.filter fun y : ℕ ↦ (x : ZMod v) - (y : ZMod v) = (d : ZMod v) :=
          fun h ↦ hy_fin (Finset.mem_filter.mp h).1
        simp only [hp, ↓reduceIte, hmod, beq_self_eq_true, Finset.card_insert_of_notMem hnot]
      · have hmod : (x + v - y) % v ≠ d := fun h ↦ hp (hiff.mpr h)
        simp only [hp, ↓reduceIte, beq_false_of_ne hmod, Bool.false_eq_true]
        omega

private lemma count_flatMap_blockDiff (v d : ℕ) (hv : 0 < v) (ys : List ℕ) (hy_nd : ys.Nodup)
    (hy_lt : ∀ y ∈ ys, y < v) (hd0 : 0 < d) (hdv : d < v) :
    ∀ xs : List ℕ, xs.Nodup →
      List.count d (xs.flatMap fun x ↦
          ys.filterMap fun y ↦ if x = y then none else some ((x + v - y) % v)) =
        ((xs.toFinset ×ˢ ys.toFinset).filter fun p : ℕ × ℕ ↦
          (p.1 : ZMod v) - (p.2 : ZMod v) = (d : ZMod v)).card
  | [], _ => by simp
  | x :: xs, hnd => by
    have hx_notMem : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
    have ih := count_flatMap_blockDiff v d hv ys hy_nd hy_lt hd0 hdv xs hxs_nd
    have hc := count_filterMap_blockDiff v x d hv hd0 hdv ys hy_nd hy_lt
    rw [List.flatMap_cons, List.count_append, ih, hc]
    have hx_fin : x ∉ xs.toFinset := by simpa using hx_notMem
    have hsplit : ((x :: xs).toFinset ×ˢ ys.toFinset) =
        (({x} : Finset ℕ) ×ˢ ys.toFinset) ∪ (xs.toFinset ×ˢ ys.toFinset) := by
      rw [List.toFinset_cons, Finset.insert_eq, Finset.union_product]
    have hdisj : Disjoint
        ((({x} : Finset ℕ) ×ˢ ys.toFinset).filter fun p : ℕ × ℕ ↦
          (p.1 : ZMod v) - (p.2 : ZMod v) = (d : ZMod v))
        ((xs.toFinset ×ˢ ys.toFinset).filter fun p : ℕ × ℕ ↦
          (p.1 : ZMod v) - (p.2 : ZMod v) = (d : ZMod v)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ hab₁ hab₂
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hab₁
      rw [Finset.mem_filter, Finset.mem_product] at hab₂
      exact hx_fin (hab₁.1.1 ▸ hab₂.1.1)
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
    congr 1
    rw [Finset.singleton_product]
    refine Finset.card_bij (fun y _ ↦ (x, y)) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_filter, Finset.mem_map]
      exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩
    · intro y₁ _ y₂ _ heq
      injection heq
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_filter, Finset.mem_map] at hab
      rcases hab.1 with ⟨y, hy, hyx⟩
      injection hyx with ha hb
      refine ⟨y, Finset.mem_filter.mpr ⟨hy, by simpa [ha, hb] using hab.2⟩, ?_⟩
      exact Prod.ext ha hb

private lemma count_listBlockDiffs_eq_addDiffCount {v d : ℕ} [NeZero v] {xs : List ℕ}
    (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < v) (hd0 : 0 < d) (hdv : d < v) :
    List.count d (listBlockDiffs v xs) =
      Finset.addDiffCount (listBlockToZMod v xs) (listBlockToZMod v xs) (d : ZMod v) := by
  have hv : 0 < v := NeZero.pos v
  rw [listBlockDiffs_def, count_flatMap_blockDiff v d hv xs hnd hlt hd0 hdv xs hnd,
    Finset.addDiffCount_eq_card_filter_sub]
  refine Finset.card_bij (fun p _ ↦ ((p.1 : ZMod v), (p.2 : ZMod v))) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_toFinset] at hp
    rw [Finset.mem_filter, Finset.mem_product, mem_listBlockToZMod_iff, mem_listBlockToZMod_iff]
    exact ⟨⟨⟨a, hp.1.1, rfl⟩, ⟨b, hp.1.2, rfl⟩⟩, hp.2⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    rw [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_toFinset] at hp₁ hp₂
    injection heq with ha hb
    have hva := congrArg ZMod.val ha
    have hvb := congrArg ZMod.val hb
    rw [ZMod.val_natCast_of_lt (hlt a₁ hp₁.1.1), ZMod.val_natCast_of_lt (hlt a₂ hp₂.1.1)] at hva
    rw [ZMod.val_natCast_of_lt (hlt b₁ hp₁.1.2), ZMod.val_natCast_of_lt (hlt b₂ hp₂.1.2)] at hvb
    exact Prod.ext hva hvb
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_filter, Finset.mem_product, mem_listBlockToZMod_iff,
      mem_listBlockToZMod_iff] at hab
    rcases hab.1.1 with ⟨x, hx, rfl⟩
    rcases hab.1.2 with ⟨y, hy, rfl⟩
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨List.mem_toFinset.mpr hx, List.mem_toFinset.mpr hy⟩, hab.2⟩, rfl⟩

private lemma count_listFamilyDiffs_eq_sum (v d : ℕ) :
    ∀ blocks : List (List ℕ),
      List.count d (listFamilyDiffs v blocks) =
        (blocks.map fun B ↦ List.count d (listBlockDiffs v B)).sum
  | [] => by simp [listFamilyDiffs]
  | B :: bs => by
    rw [listFamilyDiffs, List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons,
      ← listFamilyDiffs_def, count_listFamilyDiffs_eq_sum v d bs]

private lemma sum_fin_list_getElem (f : List ℕ → ℕ) :
    ∀ blocks : List (List ℕ),
      (∑ i : Fin blocks.length, f blocks[i.val]) = (blocks.map f).sum
  | [] => by simp
  | B :: bs => by
    change (∑ i : Fin (bs.length + 1), f (B :: bs)[i.val]) = (List.map f (B :: bs)).sum
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_fin_list_getElem f bs]
    rfl

private lemma sum_addDiffCount_listFamily {v : ℕ} [NeZero v] {blocks : List (List ℕ)}
    (hblocks : ∀ B ∈ blocks, B.Nodup ∧ ∀ x ∈ B, x < v) {g : ZMod v} (hg : g ≠ 0) :
    (∑ i : Fin blocks.length,
        Finset.addDiffCount (listBlockToZMod v blocks[i.val]) (listBlockToZMod v blocks[i.val]) g) =
      List.count g.val (listFamilyDiffs v blocks) := by
  have hg0 : 0 < g.val := Nat.pos_of_ne_zero fun h ↦ hg ((ZMod.val_eq_zero g).mp h)
  have hgv : g.val < v := ZMod.val_lt g
  rw [sum_fin_list_getElem (fun B ↦
      Finset.addDiffCount (listBlockToZMod v B) (listBlockToZMod v B) g),
    count_listFamilyDiffs_eq_sum]
  congr 1
  refine List.map_congr_left fun B hB ↦ ?_
  have hBnd := (hblocks B hB).1
  have hBlt := (hblocks B hB).2
  have hcount := count_listBlockDiffs_eq_addDiffCount hBnd hBlt hg0 hgv
  rw [ZMod.natCast_zmod_val] at hcount
  exact hcount.symm

/-- Computable `mergeSort` verification certificate for `(v, k, 1)`-difference families in
`ZMod v`. -/
theorem isDifferenceFamily_of_mergeSort_eq {v k t : ℕ} [NeZero v] {blocks : List (List ℕ)}
    (hlen : blocks.length = t)
    (hblocks : ∀ B ∈ blocks, B.length = k ∧ B.Nodup ∧ ∀ x ∈ B, x < v)
    (hsort : (listFamilyDiffs v blocks).mergeSort (· ≤ ·) = List.range' 1 (v - 1)) :
    Finset.IsDifferenceFamily v k 1 (fun i : Fin t ↦ listBlockToZMod v blocks[i.val]) := by
  rw [Finset.isDifferenceFamily_iff, ZMod.card v]
  refine ⟨rfl, fun i ↦ ?_, fun g hg ↦ ?_⟩
  · have hmem : blocks[i.val] ∈ blocks := List.getElem_mem _
    have hB := hblocks _ hmem
    rw [card_listBlockToZMod_eq_length hB.2.1 hB.2.2, hB.1]
  · subst hlen
    rw [sum_addDiffCount_listFamily (fun B hB ↦ (hblocks B hB).2) hg]
    have hperm : (List.range' 1 (v - 1)).Perm (listFamilyDiffs v blocks) := by
      rw [← hsort]
      exact List.mergeSort_perm (listFamilyDiffs v blocks) (· ≤ ·)
    rw [← hperm.count_eq]
    have hg0 : 0 < g.val := Nat.pos_of_ne_zero fun h ↦ hg ((ZMod.val_eq_zero g).mp h)
    have hgv : g.val < v := ZMod.val_lt g
    have hmem : g.val ∈ List.range' 1 (v - 1) := List.mem_range'_1.mpr ⟨hg0, by omega⟩
    exact List.count_eq_one_of_mem List.nodup_range' hmem

/-- General `mergeSort` verification certificate for `(v, u, k, 1)`-relative difference families
in `ZMod v` relative to `ZMod.zmodOrderSubgroup v u`. -/
theorem isRelativeDifferenceFamily_of_mergeSort_eq_of_dvd {v u k t : ℕ} [NeZero v]
    {blocks : List (List ℕ)} (hu0 : 0 < u) (hu : u ∣ v) (hlen : blocks.length = t)
    (hblocks : ∀ B ∈ blocks, B.length = k ∧ B.Nodup ∧ ∀ x ∈ B, x < v)
    (hsort : ((listFamilyDiffs v blocks) ++
      (List.range' 1 (u - 1)).map (· * (v / u))).mergeSort (· ≤ ·) = List.range' 1 (v - 1)) :
    Finset.IsRelativeDifferenceFamily v u k 1 (zmodOrderSubgroup v u)
      (fun i : Fin t ↦ listBlockToZMod v blocks[i.val]) := by
  have hv : 0 < v := NeZero.pos v
  have hmpos : 0 < v / u := Nat.div_pos (Nat.le_of_dvd hv hu) hu0
  have hum : u * (v / u) = v := Nat.mul_div_cancel' hu
  rw [Finset.isRelativeDifferenceFamily_iff, ZMod.card v, card_zmodOrderSubgroup hv hu0 hu]
  refine ⟨rfl, rfl, fun i ↦ ?_, fun g hg ↦ ?_⟩
  · have hmem : blocks[i.val] ∈ blocks := List.getElem_mem _
    have hB := hblocks _ hmem
    rw [card_listBlockToZMod_eq_length hB.2.1 hB.2.2, hB.1]
  · subst hlen
    rw [sum_addDiffCount_listFamily (fun B hB ↦ (hblocks B hB).2) hg]
    set S : List ℕ := (List.range' 1 (u - 1)).map (· * (v / u))
    have hperm : (List.range' 1 (v - 1)).Perm (listFamilyDiffs v blocks ++ S) := by
      rw [← hsort]
      exact List.mergeSort_perm (listFamilyDiffs v blocks ++ S) (· ≤ ·)
    have hg0 : 0 < g.val := Nat.pos_of_ne_zero fun h ↦ hg ((ZMod.val_eq_zero g).mp h)
    have hgv : g.val < v := ZMod.val_lt g
    have hmem_range : g.val ∈ List.range' 1 (v - 1) := List.mem_range'_1.mpr ⟨hg0, by omega⟩
    have hsum_count : List.count g.val (listFamilyDiffs v blocks) + List.count g.val S = 1 := by
      rw [← List.count_append, ← hperm.count_eq]
      exact List.count_eq_one_of_mem List.nodup_range' hmem_range
    have hS_nd : S.Nodup :=
      List.Nodup.map (fun a b h ↦ Nat.eq_of_mul_eq_mul_right hmpos h) List.nodup_range'
    have hS_mem : g.val ∈ S ↔ g ∈ zmodOrderSubgroup v u := by
      rw [mem_zmodOrderSubgroup_iff hv hu0 hu]
      simp only [S, List.mem_map, List.mem_range'_1]
      constructor
      · rintro ⟨j, _, hj⟩
        rw [← hj]
        exact dvd_mul_left (v / u) j
      · rintro ⟨j, hj⟩
        have hj0 : 1 ≤ j := by
          by_contra hle
          have hjzero : j = 0 := by omega
          rw [hjzero, mul_zero] at hj
          omega
        have hjlt : j < u := by
          have hmul : j * (v / u) < u * (v / u) := by
            rw [Nat.mul_comm j, ← hj, hum]
            exact hgv
          exact Nat.lt_of_mul_lt_mul_right hmul
        exact ⟨j, ⟨hj0, by omega⟩, by rw [Nat.mul_comm, hj]⟩
    refine ⟨fun hgU ↦ ?_, fun hgU ↦ ?_⟩
    · have hcS : List.count g.val S = 1 :=
        List.count_eq_one_of_mem hS_nd (hS_mem.mpr hgU)
      omega
    · have hcS : List.count g.val S = 0 :=
        List.count_eq_zero.mpr (mt hS_mem.mp hgU)
      omega

/-- Computable `mergeSort` verification certificate for `(v, k, k, 1)`-relative difference
families in `ZMod v` relative to `ZMod.zmodOrderSubgroup v k`. -/
theorem isRelativeDifferenceFamily_of_mergeSort_eq {v k t : ℕ} [NeZero v] {blocks : List (List ℕ)}
    (hk0 : 0 < k) (hk : k ∣ v) (hlen : blocks.length = t)
    (hblocks : ∀ B ∈ blocks, B.length = k ∧ B.Nodup ∧ ∀ x ∈ B, x < v)
    (hsort : ((listFamilyDiffs v blocks) ++
      (List.range' 1 (k - 1)).map (· * (v / k))).mergeSort (· ≤ ·) = List.range' 1 (v - 1)) :
    Finset.IsRelativeDifferenceFamily v k k 1 (zmodOrderSubgroup v k)
      (fun i : Fin t ↦ listBlockToZMod v blocks[i.val]) :=
  isRelativeDifferenceFamily_of_mergeSort_eq_of_dvd hk0 hk hlen hblocks hsort

private lemma mergeSort_le_eq_of_perm {xs ys : List ℕ} (hperm : xs.Perm ys)
    (hsorted : ys.Pairwise (· ≤ ·)) : xs.mergeSort (· ≤ ·) = ys := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hab hba) ?_ hsorted
    ((List.mergeSort_perm xs _).trans hperm)
  refine (List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ ?_) (fun a b ↦ ?_) xs).imp (fun h ↦ by simpa using h)
  · simp only [decide_eq_true_eq] at hab hbc ⊢
    exact le_trans hab hbc
  · simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total a b

private lemma pairwise_range'_le (s n : ℕ) : (List.range' s n).Pairwise (· ≤ ·) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.pairwise_cons]
    exact ⟨fun b hb ↦ by have := (List.mem_range'_1.mp hb).1; omega, ih (s + 1)⟩

end ListCertificates

end ZMod

namespace Finset

section Witnesses

/-- Positive witness: `({0, 1, 4}, {0, 2, 7})` is a `(13, 3, 1)`-difference family in
`ZMod 13`. -/
theorem isDifferenceFamily_zmod_thirteen :
    IsDifferenceFamily 13 3 1 ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}] := by
  have hcert : IsDifferenceFamily 13 3 1
      (fun i : Fin 2 ↦ ZMod.listBlockToZMod 13 [[0, 1, 4], [0, 2, 7]][i.val]) :=
    ZMod.isDifferenceFamily_of_mergeSort_eq (v := 13) (k := 3) (t := 2)
      (blocks := [[0, 1, 4], [0, 2, 7]]) rfl (by decide)
      (ZMod.mergeSort_le_eq_of_perm (by decide) (ZMod.pairwise_range'_le 1 12))
  have heq : (fun i : Fin 2 ↦ ZMod.listBlockToZMod 13 [[0, 1, 4], [0, 2, 7]][i.val]) =
      ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}] := by
    ext i x
    fin_cases i <;> simp [ZMod.mem_listBlockToZMod_iff, eq_comm]
  rwa [heq] at hcert

/-- Multiplicative positive witness on `Multiplicative (ZMod 13)`. -/
theorem isMulDifferenceFamily_zmod_thirteen :
    IsMulDifferenceFamily 13 3 1
      (fun i : Fin 2 ↦ (![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}] i).map
        Multiplicative.ofAdd.toEmbedding) :=
  isMulDifferenceFamily_map_ofAdd_iff.mpr isDifferenceFamily_zmod_thirteen

/-- Negative witness: `({0, 1, 2}, {0, 3, 6})` is not a `(13, 3, 1)`-difference family in
`ZMod 13`. -/
theorem not_isDifferenceFamily_zmod_thirteen :
    ¬ IsDifferenceFamily 13 3 1 ![({0, 1, 2} : Finset (ZMod 13)), {0, 3, 6}] := by
  intro hF
  have h1 := hF.sum_diffCount_eq (by decide : (1 : ZMod 13) ≠ 0)
  have hval : (∑ i : Fin 2,
      addDiffCount (![({0, 1, 2} : Finset (ZMod 13)), {0, 3, 6}] i)
        (![({0, 1, 2} : Finset (ZMod 13)), {0, 3, 6}] i) 1) = 2 := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    decide
  rw [hval] at h1
  omega

/-- Positive witness: `({0, 7, 9}, {0, 11, 12})` is a `(15, 3, 3, 1)`-relative difference family
in `ZMod 15` relative to `ZMod.zmodOrderSubgroup 15 3`. -/
theorem isRelativeDifferenceFamily_zmod_fifteen :
    IsRelativeDifferenceFamily 15 3 3 1 (ZMod.zmodOrderSubgroup 15 3)
      ![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}] := by
  have hcert : IsRelativeDifferenceFamily 15 3 3 1 (ZMod.zmodOrderSubgroup 15 3)
      (fun i : Fin 2 ↦ ZMod.listBlockToZMod 15 [[0, 7, 9], [0, 11, 12]][i.val]) :=
    ZMod.isRelativeDifferenceFamily_of_mergeSort_eq (v := 15) (k := 3) (t := 2)
      (blocks := [[0, 7, 9], [0, 11, 12]]) (by decide) (by decide) rfl (by decide)
      (ZMod.mergeSort_le_eq_of_perm (by decide) (ZMod.pairwise_range'_le 1 14))
  have heq : (fun i : Fin 2 ↦ ZMod.listBlockToZMod 15 [[0, 7, 9], [0, 11, 12]][i.val]) =
      ![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}] := by
    ext i x
    fin_cases i <;> simp [ZMod.mem_listBlockToZMod_iff, eq_comm]
  rwa [heq] at hcert

/-- Multiplicative relative positive witness on `Multiplicative (ZMod 15)`. -/
theorem isMulRelativeDifferenceFamily_zmod_fifteen :
    IsMulRelativeDifferenceFamily 15 3 3 1 (ZMod.zmodOrderSubgroup 15 3).toSubgroup
      (fun i : Fin 2 ↦ (![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}] i).map
        Multiplicative.ofAdd.toEmbedding) :=
  isMulRelativeDifferenceFamily_map_ofAdd_iff.mpr isRelativeDifferenceFamily_zmod_fifteen

/-- Negative witness: `({0, 7, 6}, {0, 11, 12})` is not a `(15, 3, 3, 1)`-relative difference
family in `ZMod 15` relative to `ZMod.zmodOrderSubgroup 15 3`. -/
theorem not_isRelativeDifferenceFamily_zmod_fifteen :
    ¬ IsRelativeDifferenceFamily 15 3 3 1 (ZMod.zmodOrderSubgroup 15 3)
      ![({0, 7, 6} : Finset (ZMod 15)), {0, 11, 12}] := by
  intro hF
  have hnot : (1 : ZMod 15) ∉ ZMod.zmodOrderSubgroup 15 3 := by
    rw [ZMod.mem_zmodOrderSubgroup_iff (by decide) (by decide) (by decide)]
    decide
  have h1 := hF.sum_diffCount_eq_of_notMem hnot
  have hval : (∑ i : Fin 2,
      addDiffCount (![({0, 7, 6} : Finset (ZMod 15)), {0, 11, 12}] i)
        (![({0, 7, 6} : Finset (ZMod 15)), {0, 11, 12}] i) 1) = 2 := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    decide
  rw [hval] at h1
  omega

end Witnesses

end Finset
