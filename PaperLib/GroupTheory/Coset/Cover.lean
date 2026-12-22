module

public import Mathlib.GroupTheory.CosetCover
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.QuotientGroup.Index

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Irredundant Coset Coverings, Index Multiplicities, and Herzog–Schönheim–Mirsky Theorems

Irredundant and disjoint finite left-coset coverings of groups (`Subgroup`) and additive groups
(`AddSubgroup`) without unnecessary finiteness, commutativity, or decidability hypotheses:
1. **Irredundant and disjoint coverings**: `Subgroup.IsIrredundantLeftCosetCover`,
   `Subgroup.IsDisjointLeftCosetCover`, `Finset.erase` bridge, reindexing, and left translation.
2. **Neumann finiteness and intersection separation**: irredundant subcoverings, finite index of
   subgroups and intersections, coset separation, and `s.card ≤ (⨅ i ∈ s, H i).index`.
3. **Harmonic subdensity and quotient descent**: `∑ i ∈ s, ((H i).index : ℚ)⁻¹ ≤ 1`, equality and
   unfiltered exactness criteria, and normal-quotient descent across `G ⧸ N`.
4. **Prime-part and `p`-power Herzog–Schönheim**: repetition of maximum `ordProj[p]`, divisibility
   by `p` of maximum-index multiplicity for `p`-power indices, and finite `p`-group corollaries.
5. **Co-cyclic and cyclic Mirsky–Newman–Herzog–Schönheim**: `(H i₀).index ∣ (H j).index`,
   maximum-index repetition, non-injectivity of indices, and `ℤ = 2ℤ ⊔ (1 + 4ℤ) ⊔ (3 + 4ℤ)` witness.
6. **Concrete `[Nontrivial]` witnesses**: `ZMod 2 × ZMod 2` irredundant non-disjoint covering and
   `DihedralGroup 4` non-normal disjoint covering.

## Main declarations

- `Subgroup.IsIrredundantLeftCosetCover`, `Subgroup.IsDisjointLeftCosetCover` (and `AddSubgroup`
  counterparts), `Subgroup.exists_subset_isIrredundantLeftCosetCover`,
  `Subgroup.IsDisjointLeftCosetCover.isIrredundantLeftCosetCover`.
- `Subgroup.IsIrredundantLeftCosetCover.finiteIndex`, `finiteIndex_biInf`,
  `finiteIndex_biInf_normalCore`, `exists_coset_subset_and_disjoint`, `card_le_index_biInf`,
  `two_le_index`, `ne_top`.
- `Subgroup.sum_inv_index_le_one_of_pairwiseDisjoint`,
  `Subgroup.sum_inv_index_eq_one_iff_iUnion_eq_univ_of_pairwiseDisjoint`,
  `Subgroup.isDisjointLeftCosetCover_iff_finiteIndex_and_sum_inv_index_eq_one`,
  `Subgroup.isIrredundantLeftCosetCover_map_mk'_iff`,
  `Subgroup.isDisjointLeftCosetCover_map_mk'_iff`, `Subgroup.index_map_mk'_eq_index_of_le`.
- `Subgroup.IsDisjointLeftCosetCover.exists_ne_ordProj_index_eq_of_max`,
  `le_and_dvd_card_filter_index_eq_max_of_prime_pow`, `not_injOn_index_of_prime_pow`,
  `le_and_dvd_card_filter_index_eq_max_of_isPGroup`, `not_injOn_index_of_isPGroup`.
- `Subgroup.IsDisjointLeftCosetCover.exists_ne_and_dvd_index`, `exists_ne_and_index_eq_of_max`,
  `not_injOn_index`, `exists_ne_and_dvd_index_of_isCyclic`,
  `exists_ne_and_index_eq_of_max_of_isCyclic`, `not_injOn_index_of_isCyclic`.
- `AddSubgroup.kleinFourCoverSubgroup`, `AddSubgroup.isIrredundantLeftCosetCover_kleinFour`,
  `AddSubgroup.not_forall_exists_ne_index_dvd_self_int`, `Subgroup.dihedralFourCoverSubgroup`,
  `Subgroup.isDisjointLeftCosetCover_dihedralFour`.
-/

public section
open scoped Pointwise BigOperators
namespace Subgroup

/-! ### 1. Irredundant and disjoint finite left-coset coverings -/
section Defs
variable {G ι κ : Type*} [Group G]
/-- A finite left-coset family `(g i • H i)_{i ∈ s}` is an *irredundant left-coset covering* of `G`
if its union equals `G` and omitting any `j ∈ s` fails to cover `G`. -/
@[to_additive /-- A finite left-coset family `(g i +ᵥ H i)_{i ∈ s}` is an *irredundant left-coset
covering* of `G` if its union equals `G` and omitting any `j ∈ s` fails to cover `G`. -/]
def IsIrredundantLeftCosetCover (s : Finset ι) (H : ι → Subgroup G) (g : ι → G) : Prop :=
  (⋃ i ∈ s, g i • (H i : Set G) = Set.univ) ∧
    ∀ j ∈ s, (⋃ (i ∈ s) (_ : i ≠ j), g i • (H i : Set G)) ≠ Set.univ

@[to_additive] theorem isIrredundantLeftCosetCover_def (s : Finset ι) (H : ι → Subgroup G)
    (g : ι → G) : IsIrredundantLeftCosetCover s H g = ((⋃ i ∈ s, g i • (H i : Set G) = Set.univ) ∧
      ∀ j ∈ s, (⋃ (i ∈ s) (_ : i ≠ j), g i • (H i : Set G)) ≠ Set.univ) := (rfl)

@[to_additive (attr := simp, grind =)] theorem isIrredundantLeftCosetCover_iff {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} : IsIrredundantLeftCosetCover s H g ↔
      (⋃ i ∈ s, g i • (H i : Set G) = Set.univ) ∧
        ∀ j ∈ s, (⋃ (i ∈ s) (_ : i ≠ j), g i • (H i : Set G)) ≠ Set.univ := Iff.rfl

/-- Characterization of `Subgroup.IsIrredundantLeftCosetCover` via `Finset.erase`. -/
@[to_additive] theorem isIrredundantLeftCosetCover_iff_erase [DecidableEq ι] {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} : IsIrredundantLeftCosetCover s H g ↔
      (⋃ i ∈ s, g i • (H i : Set G) = Set.univ) ∧
        ∀ j ∈ s, (⋃ i ∈ s.erase j, g i • (H i : Set G)) ≠ Set.univ := by
  refine and_congr_right' (forall₂_congr fun j _ ↦ not_congr ?_)
  have h : (⋃ i ∈ s.erase j, g i • (H i : Set G)) = ⋃ (i ∈ s) (_ : i ≠ j), g i • (H i : Set G) := by
    ext x; simp only [Set.mem_iUnion, Finset.mem_erase]; tauto
  rw [h]

/-- Reindexing along `e : κ ↪ ι` preserves irredundant left-coset coverings. -/
@[to_additive] theorem isIrredundantLeftCosetCover_map (e : κ ↪ ι) {s : Finset κ}
    {H : ι → Subgroup G} {g : ι → G} : IsIrredundantLeftCosetCover (s.map e) H g ↔
      IsIrredundantLeftCosetCover s (H ∘ e) (g ∘ e) := by
  simp only [isIrredundantLeftCosetCover_iff, Finset.mem_map, Function.comp_apply]
  have hu : (⋃ i, ⋃ (_ : ∃ a ∈ s, e a = i), g i • (H i : Set G)) =
      ⋃ a ∈ s, g (e a) • (H (e a) : Set G) := by
    ext x; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hx⟩ ↦ ⟨a, ha, hx⟩, fun ⟨a, ha, hx⟩ ↦ ⟨e a, ⟨a, ha, rfl⟩, hx⟩⟩
  have hne : ∀ k : κ, (⋃ i, ⋃ (_ : ∃ a ∈ s, e a = i), ⋃ (_ : i ≠ e k), g i • (H i : Set G)) =
      ⋃ a ∈ s, ⋃ (_ : a ≠ k), g (e a) • (H (e a) : Set G) := fun k ↦ by
    ext x; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hne, hx⟩ ↦ ⟨a, ha, fun h' ↦ hne (congrArg e h'), hx⟩,
      fun ⟨a, ha, hne, hx⟩ ↦ ⟨e a, ⟨a, ha, rfl⟩, e.injective.ne hne, hx⟩⟩
  refine and_congr (by rw [hu]) ⟨fun h j hj ↦ by rw [← hne j]; exact h (e j) ⟨j, hj, rfl⟩,
    fun h j ⟨k, hk, hkj⟩ ↦ by subst hkj; rw [hne k]; exact h k hk⟩

/-- Reindexing along an equivalence `e : κ ≃ ι` preserves irredundant left-coset coverings. -/
@[to_additive] theorem isIrredundantLeftCosetCover_equiv (e : κ ≃ ι) {s : Finset κ}
    {H : ι → Subgroup G} {g : ι → G} : IsIrredundantLeftCosetCover (s.map e.toEmbedding) H g ↔
      IsIrredundantLeftCosetCover s (H ∘ e) (g ∘ e) := isIrredundantLeftCosetCover_map e.toEmbedding

/-- Left translation of coset representatives by `x : G` preserves irredundant coverings. -/
@[to_additive] theorem isIrredundantLeftCosetCover_mul_left (x : G) {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} :
    IsIrredundantLeftCosetCover s H (fun i ↦ x * g i) ↔ IsIrredundantLeftCosetCover s H g := by
  have hcov : ∀ p : ι → Prop, (⋃ (i) (_ : p i), (x * g i) • (H i : Set G) = Set.univ ↔
      ⋃ (i) (_ : p i), g i • (H i : Set G) = Set.univ) := fun p ↦ by
    simp only [Set.eq_univ_iff_forall, Set.mem_iUnion, mem_leftCoset_iff, mul_inv_rev, mul_assoc]
    exact ⟨fun h y ↦ h (x * y) |> fun ⟨i, hp, hi⟩ ↦ ⟨i, hp, by rwa [inv_mul_cancel_left] at hi⟩,
      fun h y ↦ h (x⁻¹ * y)⟩
  refine and_congr (hcov (· ∈ s)) (forall₂_congr fun j _ ↦ not_congr ?_)
  have hpair : ∀ f : ι → Set G, (⋃ (i ∈ s) (_ : i ≠ j), f i) = ⋃ (i) (_ : i ∈ s ∧ i ≠ j), f i :=
    fun f ↦ by ext y; simp only [Set.mem_iUnion]; tauto
  rw [hpair (fun i ↦ (x * g i) • (H i : Set G)), hpair (fun i ↦ g i • (H i : Set G))]
  exact hcov fun i ↦ i ∈ s ∧ i ≠ j

/-- A finite left-coset family `(g i • H i)_{i ∈ s}` is a *disjoint left-coset covering* of `G` if
its union equals `G` and the cosets are pairwise disjoint on `s`. -/
@[to_additive /-- A finite left-coset family `(g i +ᵥ H i)_{i ∈ s}` is a *disjoint left-coset
covering* of `G` if its union equals `G` and the cosets are pairwise disjoint on `s`. -/]
def IsDisjointLeftCosetCover (s : Finset ι) (H : ι → Subgroup G) (g : ι → G) : Prop :=
  (⋃ i ∈ s, g i • (H i : Set G) = Set.univ) ∧
    (s : Set ι).PairwiseDisjoint (fun i ↦ g i • (H i : Set G))

@[to_additive] theorem isDisjointLeftCosetCover_def (s : Finset ι) (H : ι → Subgroup G)
    (g : ι → G) : IsDisjointLeftCosetCover s H g = ((⋃ i ∈ s, g i • (H i : Set G) = Set.univ) ∧
      (s : Set ι).PairwiseDisjoint (fun i ↦ g i • (H i : Set G))) := (rfl)

@[to_additive (attr := simp, grind =)] theorem isDisjointLeftCosetCover_iff {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} : IsDisjointLeftCosetCover s H g ↔
      (⋃ i ∈ s, g i • (H i : Set G) = Set.univ) ∧
        (s : Set ι).PairwiseDisjoint (fun i ↦ g i • (H i : Set G)) := Iff.rfl

/-- Reindexing along `e : κ ↪ ι` preserves disjoint left-coset coverings. -/
@[to_additive] theorem isDisjointLeftCosetCover_map (e : κ ↪ ι) {s : Finset κ}
    {H : ι → Subgroup G} {g : ι → G} :
    IsDisjointLeftCosetCover (s.map e) H g ↔ IsDisjointLeftCosetCover s (H ∘ e) (g ∘ e) := by
  refine and_congr ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun x ↦ ?_,
      fun h ↦ Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    ⟨fun h a ha b hb hab ↦ h (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
      (Finset.mem_map.mpr ⟨b, hb, rfl⟩) (e.injective.ne hab), fun h i hi j hj hij ↦ ?_⟩
  · obtain ⟨_, hi, hx⟩ := Set.mem_iUnion₂.mp (h ▸ Set.mem_univ x)
    rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩; exact Set.mem_iUnion₂.mpr ⟨a, ha, hx⟩
  · obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp (h ▸ Set.mem_univ x)
    exact Set.mem_iUnion₂.mpr ⟨e a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, hx⟩
  · rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hj with ⟨b, hb, rfl⟩; exact h ha hb (ne_of_apply_ne e hij)

/-- Reindexing along an equivalence `e : κ ≃ ι` preserves disjoint left-coset coverings. -/
@[to_additive] theorem isDisjointLeftCosetCover_equiv (e : κ ≃ ι) {s : Finset κ}
    {H : ι → Subgroup G} {g : ι → G} : IsDisjointLeftCosetCover (s.map e.toEmbedding) H g ↔
      IsDisjointLeftCosetCover s (H ∘ e) (g ∘ e) := isDisjointLeftCosetCover_map e.toEmbedding

/-- Left translation of coset representatives by `x : G` preserves disjoint coverings. -/
@[to_additive] theorem isDisjointLeftCosetCover_mul_left (x : G) {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} :
    IsDisjointLeftCosetCover s H (fun i ↦ x * g i) ↔ IsDisjointLeftCosetCover s H g := by
  have hmem : ∀ (i : ι) (y : G), x * y ∈ (x * g i) • (H i : Set G) ↔ y ∈ g i • (H i : Set G) :=
    fun i y ↦ by rw [mem_leftCoset_iff, mem_leftCoset_iff, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left]
  refine and_congr ?_ ⟨fun h i hi j hj hij ↦ Set.disjoint_left.mpr fun y hyi hyj ↦
      Set.disjoint_left.mp (h hi hj hij) ((hmem i y).mpr hyi) ((hmem j y).mpr hyj),
    fun h i hi j hj hij ↦ Set.disjoint_left.mpr fun y hyi hyj ↦
      Set.disjoint_left.mp (h hi hj hij) ((hmem i (x⁻¹ * y)).mp (by rwa [mul_inv_cancel_left]))
        ((hmem j (x⁻¹ * y)).mp (by rwa [mul_inv_cancel_left]))⟩
  simp only [Set.eq_univ_iff_forall, Set.mem_iUnion]
  refine ⟨fun h y ↦ h (x * y) |> fun ⟨i, hs, hi⟩ ↦ ⟨i, hs, (hmem i y).mp hi⟩,
    fun h y ↦ h (x⁻¹ * y) |> fun ⟨i, hs, hi⟩ ↦ ⟨i, hs, ?_⟩⟩
  have hxy := (hmem i (x⁻¹ * y)).mpr hi; rwa [mul_inv_cancel_left] at hxy

/-- Every irredundant left-coset covering is indexed by a nonempty `Finset`. -/
@[to_additive] theorem IsIrredundantLeftCosetCover.nonempty {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (h : IsIrredundantLeftCosetCover s H g) : s.Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
  exact Set.empty_ne_univ (by simpa using h.1)

/-- Every disjoint left-coset covering is indexed by a nonempty `Finset`. -/
@[to_additive] theorem IsDisjointLeftCosetCover.nonempty {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (h : IsDisjointLeftCosetCover s H g) : s.Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
  exact Set.empty_ne_univ (by simpa using h.1)

/-- A singleton family `{i₀}` forms a disjoint left-coset covering of `G` iff `H i₀ = ⊤`. -/
@[to_additive] theorem isDisjointLeftCosetCover_singleton_iff {i₀ : ι}
    {H : ι → Subgroup G} {g : ι → G} : IsDisjointLeftCosetCover {i₀} H g ↔ H i₀ = ⊤ := by
  rw [isDisjointLeftCosetCover_iff, Finset.coe_singleton]
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Set.pairwiseDisjoint_singleton,
    and_true, eq_top_iff', Set.eq_univ_iff_forall, mem_leftCoset_iff, SetLike.mem_coe]
  exact ⟨fun h x ↦ by simpa using h (g i₀ * x), fun h x ↦ h ((g i₀)⁻¹ * x)⟩
end Defs

/-! ### 2. Subcover reduction, Neumann finiteness, and intersection-coset separation -/
section NeumannIrredundant
variable {G ι : Type*} [Group G]
/-- Every finite left-coset covering of `G` admits an irredundant subcovering `t ⊆ s`. -/
@[to_additive] theorem exists_subset_isIrredundantLeftCosetCover {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (hcovers : ⋃ i ∈ s, g i • (H i : Set G) = Set.univ) :
    ∃ t ⊆ s, IsIrredundantLeftCosetCover t H g := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, s.card = n := ⟨s.card, rfl⟩
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hirr : IsIrredundantLeftCosetCover s H g
    · exact ⟨s, Finset.Subset.refl s, hirr⟩
    · rw [isIrredundantLeftCosetCover_iff_erase] at hirr; push Not at hirr
      obtain ⟨j, hj, hcov⟩ := hirr hcovers
      obtain ⟨t, ht, ht_irr⟩ := ih (s.erase j).card (hn ▸ Finset.card_erase_lt_of_mem hj) hcov rfl
      exact ⟨t, ht.trans (Finset.erase_subset j s), ht_irr⟩

/-- Every disjoint left-coset covering of `G` is irredundant. -/
@[to_additive] theorem IsDisjointLeftCosetCover.isIrredundantLeftCosetCover {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (h : IsDisjointLeftCosetCover s H g) :
    IsIrredundantLeftCosetCover s H g := by
  refine ⟨h.1, fun j hj hcov ↦ ?_⟩
  obtain ⟨i, hi, hmem⟩ := Set.mem_iUnion₂.mp (hcov ▸ Set.mem_univ (g j))
  obtain ⟨hij, hgi⟩ := Set.mem_iUnion.mp hmem
  exact Set.disjoint_left.mp (h.2 hi hj hij) hgi ⟨1, (H j).one_mem, mul_one (g j)⟩

/-- **B. H. Neumann's Irredundancy Finiteness Theorem**: in an irredundant finite left-coset
covering of `G`, every `H j` (`j ∈ s`) has finite index in `G`. -/
@[to_additive] theorem IsIrredundantLeftCosetCover.finiteIndex {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (h : IsIrredundantLeftCosetCover s H g) {j : ι} (hj : j ∈ s) :
    (H j).FiniteIndex := by
  classical
  by_contra hj_inf
  refine h.2 j hj (Set.eq_univ_of_subset (fun x hx ↦ ?_) (leftCoset_cover_filter_finiteIndex h.1))
  obtain ⟨i, hi_filt, hxi⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨hi_s, hi_fin⟩ := Finset.mem_filter.mp hi_filt
  exact Set.mem_iUnion₂.mpr ⟨i, hi_s, Set.mem_iUnion.mpr ⟨fun heq ↦ hj_inf (heq ▸ hi_fin), hxi⟩⟩

/-- Every subgroup `H j` (`j ∈ s`) in a disjoint finite left-coset covering of `G` has finite
index. -/
@[to_additive] theorem IsDisjointLeftCosetCover.finiteIndex {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (h : IsDisjointLeftCosetCover s H g) {j : ι} (hj : j ∈ s) : (H j).FiniteIndex :=
  h.isIrredundantLeftCosetCover.finiteIndex hj

/-- The intersection `⨅ i ∈ s, H i` of an irredundant covering has finite index in `G`. -/
@[to_additive] theorem IsIrredundantLeftCosetCover.finiteIndex_biInf {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (h : IsIrredundantLeftCosetCover s H g) :
    (⨅ i ∈ s, H i).FiniteIndex := finiteIndex_iInf' _ fun _ hi ↦ h.finiteIndex hi

/-- The intersection `⨅ i ∈ s, (H i).normalCore` in an irredundant covering has finite index. -/
theorem IsIrredundantLeftCosetCover.finiteIndex_biInf_normalCore {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (h : IsIrredundantLeftCosetCover s H g) :
    (⨅ i ∈ s, (H i).normalCore).FiniteIndex :=
  finiteIndex_iInf' _ fun i hi ↦ have : (H i).FiniteIndex := h.finiteIndex hi; inferInstance

/-- **Intersection-coset separation**: for `D = ⨅ i ∈ s, H i`, every `j ∈ s` in an irredundant
covering admits `x • D ⊆ g j • H j` disjoint from `g i • H i` for all `i ∈ s`, `i ≠ j`. -/
@[to_additive] theorem IsIrredundantLeftCosetCover.exists_coset_subset_and_disjoint {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (h : IsIrredundantLeftCosetCover s H g) {j : ι} (hj : j ∈ s) :
    ∃ x : G, x • ((⨅ i ∈ s, H i : Subgroup G) : Set G) ⊆ g j • (H j : Set G) ∧ ∀ i ∈ s, i ≠ j →
      Disjoint (x • ((⨅ k ∈ s, H k : Subgroup G) : Set G)) (g i • (H i : Set G)) := by
  obtain ⟨x, hx_not⟩ := Set.nonempty_compl.mpr (h.2 j hj)
  obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp (h.1 ▸ Set.mem_univ x)
  have hkj : k = j := by
    by_contra hkj; exact hx_not (Set.mem_iUnion₂.mpr ⟨k, hk, Set.mem_iUnion.mpr ⟨hkj, hxk⟩⟩)
  rw [hkj] at hxk
  refine ⟨x, fun y hy ↦ ?_, fun i hi hij ↦ Set.disjoint_left.mpr fun y hyD hyH ↦ ?_⟩
  · rw [mem_leftCoset_iff, SetLike.mem_coe] at hy hxk ⊢
    have hmul := (H j).mul_mem hxk ((iInf₂_le j hj : (⨅ i ∈ s, H i) ≤ H j) hy)
    rwa [mul_assoc, mul_inv_cancel_left] at hmul
  · rw [mem_leftCoset_iff, SetLike.mem_coe] at hyD hyH
    have hx_mem : x ∈ g i • (H i : Set G) := by
      rw [mem_leftCoset_iff, SetLike.mem_coe]
      have hmul := (H i).mul_mem hyH ((H i).inv_mem ((iInf₂_le i hi : (⨅ k ∈ s, H k) ≤ H i) hyD))
      rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at hmul
    exact hx_not (Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iUnion.mpr ⟨hij, hx_mem⟩⟩)

/-- The number of cosets in an irredundant covering is at most `(⨅ i ∈ s, H i).index`. -/
@[to_additive] theorem IsIrredundantLeftCosetCover.card_le_index_biInf {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (h : IsIrredundantLeftCosetCover s H g) :
    s.card ≤ (⨅ i ∈ s, H i).index := by
  classical
  set D : Subgroup G := ⨅ i ∈ s, H i
  have : D.FiniteIndex := h.finiteIndex_biInf
  let _ : Fintype (G ⧸ D) := fintypeQuotientOfFiniteIndex
  choose x hx using fun j : s ↦ h.exists_coset_subset_and_disjoint j.property
  have hinj : Function.Injective (fun j : s ↦ (x j : G ⧸ D)) := fun j₁ j₂ heq ↦ by
    by_contra hj_ne
    have hj_val_ne : (j₁ : ι) ≠ (j₂ : ι) := fun hv ↦ hj_ne (Subtype.ext hv)
    have hx_mem : x j₁ ∈ x j₂ • (D : Set G) := by
      rw [mem_leftCoset_iff, SetLike.mem_coe, ← QuotientGroup.eq]; exact heq.symm
    exact Set.disjoint_left.mp ((hx j₁).2 j₂ j₂.property hj_val_ne.symm)
      ⟨1, D.one_mem, mul_one _⟩ ((hx j₂).1 hx_mem)
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (G ⧸ D) := Fintype.card_le_of_injective _ hinj
    _ = D.index := by rw [index_eq_card, Nat.card_eq_fintype_card]

/-- In an irredundant left-coset covering of size `2 ≤ s.card`, every subgroup `H j` is proper. -/
@[to_additive] theorem IsIrredundantLeftCosetCover.ne_top {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (h : IsIrredundantLeftCosetCover s H g) (hs : 2 ≤ s.card) {j : ι} (hj : j ∈ s) :
    H j ≠ ⊤ := by
  classical
  intro htop; obtain ⟨k, hk, hkj⟩ := Finset.exists_mem_ne hs j
  refine h.2 k hk (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
  refine Set.mem_iUnion₂.mpr ⟨j, hj, Set.mem_iUnion.mpr ⟨hkj.symm, ?_⟩⟩
  rw [htop]; exact ⟨(g j)⁻¹ * x, trivial, mul_inv_cancel_left (g j) x⟩

/-- In an irredundant left-coset covering of size `2 ≤ s.card`, every subgroup has index `≥ 2`. -/
@[to_additive] theorem IsIrredundantLeftCosetCover.two_le_index {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (h : IsIrredundantLeftCosetCover s H g) (hs : 2 ≤ s.card) {j : ι} (hj : j ∈ s) :
    2 ≤ (H j).index := by
  have h0 := (h.finiteIndex hj).index_ne_zero
  have h1 := mt index_eq_one.mp (h.ne_top hs hj); omega

/-- In a disjoint left-coset covering of size `2 ≤ s.card`, every subgroup has index `≥ 2`. -/
@[to_additive] theorem IsDisjointLeftCosetCover.two_le_index {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (h : IsDisjointLeftCosetCover s H g) (hs : 2 ≤ s.card) {j : ι} (hj : j ∈ s) :
    2 ≤ (H j).index := h.isIrredundantLeftCosetCover.two_le_index hs hj
end NeumannIrredundant

/-! ### 3. Harmonic subdensity, unfiltered exactness, and normal-quotient descent -/
section HarmonicDensityAndDescent
variable {G ι : Type*} [Group G]
@[to_additive] private lemma sum_inv_index_mul_index_biInf_eq_card {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (hfin : ∀ i ∈ s, (H i).FiniteIndex)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ g i • (H i : Set G))) :
    ∃ n : ℕ, n ≤ (⨅ i ∈ s, H i).index ∧
      (∑ i ∈ s, ((H i).index : ℚ)⁻¹) * ((⨅ i ∈ s, H i).index : ℚ) = (n : ℚ) ∧
      (n = (⨅ i ∈ s, H i).index ↔ ⋃ i ∈ s, g i • (H i : Set G) = Set.univ) := by
  classical
  set D : Subgroup G := ⨅ i ∈ s, H i
  have : D.FiniteIndex := finiteIndex_iInf' _ hfin
  let _ : Fintype (G ⧸ D) := fintypeQuotientOfFiniteIndex
  have hmk : ∀ {K : Subgroup G} (hDK : D ≤ K) (a x : G),
      quotientMapOfLE hDK (x : G ⧸ D) = (a : G ⧸ K) ↔ x ∈ a • (K : Set G) := fun hDK a x ↦ by
    rw [quotientMapOfLE_apply_mk, eq_comm, QuotientGroup.eq, mem_leftCoset_iff, SetLike.mem_coe]
  let A : ι → Finset (G ⧸ D) := fun i ↦ if hi : i ∈ s then
    Finset.univ.filter fun q : G ⧸ D ↦
      quotientMapOfLE (iInf₂_le i hi : D ≤ H i) q = (g i : G ⧸ H i) else ∅
  have hA_disj : (s : Set ι).PairwiseDisjoint A := fun i hi j hj hij ↦
    Finset.disjoint_left.mpr fun q hqi hqj ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      simp only [A, Finset.mem_coe.mp hi, Finset.mem_coe.mp hj, ↓reduceDIte, Finset.mem_filter,
        hmk] at hqi hqj
      exact Set.disjoint_left.mp (hdisj hi hj hij) hqi.2 hqj.2
  have hD_card : D.index = Fintype.card (G ⧸ D) := by rw [index_eq_card, Nat.card_eq_fintype_card]
  refine ⟨(s.biUnion A).card, hD_card ▸ Finset.card_le_univ _, ?_, ?_⟩
  · rw [Finset.card_biUnion hA_disj, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_fin : (H i).FiniteIndex := hfin i hi
    have hfib : (A i).card = D.relIndex (H i) := by
      simp only [A, hi, ↓reduceDIte]
      rw [← card_fiber_quotientMapOfLE (iInf₂_le i hi : D ≤ H i) (g i : G ⧸ H i),
        Nat.card_eq_fintype_card, Fintype.card_of_subtype]; intro q; simp
    rw [hfib, ← relIndex_mul_index (iInf₂_le i hi : D ≤ H i), Nat.cast_mul,
      mul_comm (D.relIndex (H i) : ℚ),
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hi_fin.index_ne_zero)]
  · rw [hD_card, Finset.card_eq_iff_eq_univ, Finset.ext_iff, Set.eq_univ_iff_forall]
    refine ⟨fun h x ↦ ?_, fun h q ↦ ⟨fun _ ↦ Finset.mem_univ q, fun _ ↦ ?_⟩⟩
    · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp ((h (x : G ⧸ D)).mpr (Finset.mem_univ _))
      simp only [A, hi, ↓reduceDIte, Finset.mem_filter, hmk] at hxi
      exact Set.mem_iUnion₂.mpr ⟨i, hi, hxi.2⟩
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (h x); refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
      simp only [A, hi, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, hmk]; exact hxi

/-- **Harmonic subdensity bound**: pairwise disjoint left cosets of finite-index subgroups satisfy
`∑ i ∈ s, ((H i).index : ℚ)⁻¹ ≤ 1`. -/
@[to_additive sum_inv_index_le_one_of_pairwiseDisjoint]
theorem sum_inv_index_le_one_of_pairwiseDisjoint {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (hfin : ∀ i ∈ s, (H i).FiniteIndex)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ g i • (H i : Set G))) :
    ∑ i ∈ s, ((H i).index : ℚ)⁻¹ ≤ 1 := by
  have hD : (⨅ i ∈ s, H i).FiniteIndex := finiteIndex_iInf' _ hfin
  obtain ⟨n, hn_le, hsum, _⟩ := sum_inv_index_mul_index_biInf_eq_card hfin hdisj
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD.index_ne_zero))
  rw [hsum, one_mul, Nat.cast_le]; exact hn_le

/-- For pairwise disjoint left cosets of finite-index subgroups, `∑ i ∈ s, ((H i).index : ℚ)⁻¹ = 1`
iff the cosets cover `G`. -/
@[to_additive sum_inv_index_eq_one_iff_iUnion_eq_univ_of_pairwiseDisjoint]
theorem sum_inv_index_eq_one_iff_iUnion_eq_univ_of_pairwiseDisjoint {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (hfin : ∀ i ∈ s, (H i).FiniteIndex)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ g i • (H i : Set G))) :
    ∑ i ∈ s, ((H i).index : ℚ)⁻¹ = 1 ↔ ⋃ i ∈ s, g i • (H i : Set G) = Set.univ := by
  have hD : (⨅ i ∈ s, H i).FiniteIndex := finiteIndex_iInf' _ hfin
  obtain ⟨n, _, hsum, hiff⟩ := sum_inv_index_mul_index_biInf_eq_card hfin hdisj
  have hD_ne : ((⨅ i ∈ s, H i).index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.index_ne_zero
  rw [← mul_left_inj' hD_ne, hsum, one_mul, Nat.cast_inj, hiff]

/-- In every disjoint finite left-coset covering of `G`, the reciprocals of the subgroup indices
sum to `1`. -/
@[to_additive sum_inv_index_eq_one]
theorem IsDisjointLeftCosetCover.sum_inv_index_eq_one {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (h : IsDisjointLeftCosetCover s H g) :
    ∑ i ∈ s, ((H i).index : ℚ)⁻¹ = 1 :=
  (sum_inv_index_eq_one_iff_iUnion_eq_univ_of_pairwiseDisjoint
    (fun _ hi ↦ h.finiteIndex hi) h.2).mpr h.1

/-- **Unfiltered exactness criterion**: a finite left-coset covering `hcovers` of `G` is disjoint
on all of `s` iff every `H i` (`i ∈ s`) has finite index and `∑ i ∈ s, ((H i).index : ℚ)⁻¹ = 1`. -/
@[to_additive isDisjointLeftCosetCover_iff_finiteIndex_and_sum_inv_index_eq_one]
theorem isDisjointLeftCosetCover_iff_finiteIndex_and_sum_inv_index_eq_one
    {s : Finset ι} {H : ι → Subgroup G} {g : ι → G}
    (hcovers : ⋃ i ∈ s, g i • (H i : Set G) = Set.univ) : IsDisjointLeftCosetCover s H g ↔
      (∀ i ∈ s, (H i).FiniteIndex) ∧ ∑ i ∈ s, ((H i).index : ℚ)⁻¹ = 1 := by
  classical
  refine ⟨fun h ↦ ⟨fun _ hi ↦ h.finiteIndex hi, h.sum_inv_index_eq_one⟩,
    fun ⟨hfin, hsum⟩ ↦ ⟨hcovers, ?_⟩⟩
  have hdisj := pairwiseDisjoint_leftCoset_cover_of_sum_inv_index_eq_one hcovers hsum
  rwa [Finset.filter_eq_self.mpr hfin] at hdisj

@[to_additive] private lemma preimage_mk'_smul_map {N H : Subgroup G} [N.Normal] (hNH : N ≤ H)
    (a : G) : QuotientGroup.mk' N ⁻¹'
      (QuotientGroup.mk' N a • ((H.map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N))) =
      a • (H : Set G) := by
  ext x
  simp only [Set.mem_preimage, mem_leftCoset_iff, SetLike.mem_coe, ← map_inv, ← map_mul, mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hax ↦ ⟨a⁻¹ * x, hax, rfl⟩⟩
  have hker : y⁻¹ * (a⁻¹ * x) ∈ (QuotientGroup.mk' N).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hyx, inv_mul_cancel]
  rw [QuotientGroup.ker_mk'] at hker
  have hmul := H.mul_mem hy (hNH hker); rwa [mul_inv_cancel_left] at hmul

/-- **Normal-quotient descent for irredundant coverings**: when `N` is normal and `N ≤ H i` on `s`,
irredundancy is preserved and reflected along `QuotientGroup.mk' N : G →* G ⧸ N`. -/
@[to_additive] theorem isIrredundantLeftCosetCover_map_mk'_iff {N : Subgroup G} [N.Normal]
    {s : Finset ι} {H : ι → Subgroup G} {g : ι → G} (hNH : ∀ i ∈ s, N ≤ H i) :
    IsIrredundantLeftCosetCover s (fun i ↦ (H i).map (QuotientGroup.mk' N))
      (fun i ↦ QuotientGroup.mk' N (g i)) ↔ IsIrredundantLeftCosetCover s H g := by
  have hsurj := QuotientGroup.mk'_surjective N
  have hcov : ∀ p : ι → Prop, (∀ i, p i → N ≤ H i) →
      (⋃ (i) (_ : p i), QuotientGroup.mk' N (g i) •
        (((H i).map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N)) = Set.univ ↔
       ⋃ (i) (_ : p i), g i • (H i : Set G) = Set.univ) := fun p hp ↦ by
    rw [← hsurj.preimage_injective.eq_iff, Set.preimage_univ, Set.preimage_iUnion₂,
      Set.iUnion₂_congr fun i hi ↦ preimage_mk'_smul_map (hp i hi) (g i)]
  refine and_congr (hcov (· ∈ s) hNH) (forall₂_congr fun j _ ↦ not_congr ?_); dsimp only
  have hleft : (⋃ (i ∈ s) (_ : i ≠ j), QuotientGroup.mk' N (g i) •
      (((H i).map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N))) =
    ⋃ (i) (_ : i ∈ s ∧ i ≠ j), QuotientGroup.mk' N (g i) •
      (((H i).map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N)) := by
    ext q; simp only [Set.mem_iUnion]; tauto
  have hright : (⋃ (i ∈ s) (_ : i ≠ j), g i • (H i : Set G)) =
      ⋃ (i) (_ : i ∈ s ∧ i ≠ j), g i • (H i : Set G) := by ext x; simp only [Set.mem_iUnion]; tauto
  rw [hleft, hright]; exact hcov (fun i ↦ i ∈ s ∧ i ≠ j) fun i hi ↦ hNH i hi.1

/-- **Normal-quotient descent for disjoint coverings**: when `N` is normal and `N ≤ H i` on `s`,
disjoint coverings are preserved and reflected along `QuotientGroup.mk' N : G →* G ⧸ N`. -/
@[to_additive] theorem isDisjointLeftCosetCover_map_mk'_iff {N : Subgroup G} [N.Normal]
    {s : Finset ι} {H : ι → Subgroup G} {g : ι → G} (hNH : ∀ i ∈ s, N ≤ H i) :
    IsDisjointLeftCosetCover s (fun i ↦ (H i).map (QuotientGroup.mk' N))
      (fun i ↦ QuotientGroup.mk' N (g i)) ↔ IsDisjointLeftCosetCover s H g := by
  have hsurj := QuotientGroup.mk'_surjective N
  refine and_congr ?_ ⟨fun hdisj i hi j hj hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_,
      fun hdisj i hi j hj hij ↦ Set.disjoint_left.mpr fun q hqi hqj ↦ ?_⟩
  · rw [← hsurj.preimage_injective.eq_iff, Set.preimage_univ, Set.preimage_iUnion₂,
      Set.iUnion₂_congr fun i hi ↦ preimage_mk'_smul_map (hNH i hi) (g i)]
  · have hqi : QuotientGroup.mk' N x ∈ QuotientGroup.mk' N (g i) •
        (((H i).map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N)) :=
      Set.mem_preimage.mp ((preimage_mk'_smul_map (hNH i hi) (g i)).symm ▸ hxi)
    have hqj : QuotientGroup.mk' N x ∈ QuotientGroup.mk' N (g j) •
        (((H j).map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N)) :=
      Set.mem_preimage.mp ((preimage_mk'_smul_map (hNH j hj) (g j)).symm ▸ hxj)
    exact Set.disjoint_left.mp (hdisj hi hj hij) hqi hqj
  · obtain ⟨x, rfl⟩ := hsurj q
    have hxi : x ∈ g i • (H i : Set G) := preimage_mk'_smul_map (hNH i hi) (g i) ▸ hqi
    have hxj : x ∈ g j • (H j : Set G) := preimage_mk'_smul_map (hNH j hj) (g j) ▸ hqj
    exact Set.disjoint_left.mp (hdisj hi hj hij) hxi hxj

/-- When `N` is normal and `N ≤ H`, `(H.map (QuotientGroup.mk' N)).index = H.index`. -/
@[to_additive] theorem index_map_mk'_eq_index_of_le {N H : Subgroup G} [N.Normal] (hNH : N ≤ H) :
    (H.map (QuotientGroup.mk' N)).index = H.index := by
  rw [index_map_mk'_eq_index_sup, sup_eq_left.mpr hNH]
end HarmonicDensityAndDescent

/-! ### 4. Universal maximal prime-part multiplicity and `p`-power Herzog–Schönheim -/
section PrimePartAndPGroup
variable {G ι : Type*} [Group G]
private lemma sum_div_eq_of_sum_inv_eq_one {s : Finset ι} {d : ι → ℕ} {L : ℕ}
    (hd_pos : ∀ i ∈ s, 0 < d i) (hd_dvd : ∀ i ∈ s, d i ∣ L) (hsum : ∑ i ∈ s, (d i : ℚ)⁻¹ = 1) :
    (∑ i ∈ s, L / d i) = L := by
  refine Nat.cast_injective (R := ℚ) ?_; rw [Nat.cast_sum]
  calc ∑ i ∈ s, ((L / d i : ℕ) : ℚ) = ∑ i ∈ s, (L : ℚ) * (d i : ℚ)⁻¹ :=
        Finset.sum_congr rfl fun i hi ↦
          (eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.mpr (hd_pos i hi).ne')).mpr
            (by exact_mod_cast Nat.div_mul_cancel (hd_dvd i hi))
    _ = (L : ℚ) * ∑ i ∈ s, (d i : ℚ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ = (L : ℚ) := by rw [hsum, mul_one]

/-- **Universal maximal prime-part multiplicity**: in any disjoint left-coset covering of `G`, if a
prime `p` divides `(H i₀).index` and `i₀ ∈ s` maximizes `ordProj[p] (H i).index` on `s`, then
`ordProj[p] (H j).index = ordProj[p] (H i₀).index` for some `j ∈ s`, `j ≠ i₀`. -/
@[to_additive] theorem IsDisjointLeftCosetCover.exists_ne_ordProj_index_eq_of_max {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (h : IsDisjointLeftCosetCover s H g) {p : ℕ} (hp : p.Prime)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hp_dvd : p ∣ (H i₀).index)
    (hmax : ∀ i ∈ s, ordProj[p] (H i).index ≤ ordProj[p] (H i₀).index) :
    ∃ j ∈ s, j ≠ i₀ ∧ ordProj[p] (H j).index = ordProj[p] (H i₀).index := by
  classical
  have hd_pos : ∀ i ∈ s, 0 < (H i).index := fun _ hi ↦
    Nat.pos_of_ne_zero (h.finiteIndex hi).index_ne_zero
  by_contra hno; push Not at hno
  set L : ℕ := ∏ i ∈ s, (H i).index
  have hL_pos : 0 < L := Finset.prod_pos hd_pos
  have hd_dvd_L : ∀ i ∈ s, (H i).index ∣ L := fun i hi ↦
    Finset.dvd_prod_of_mem (fun i ↦ (H i).index) hi
  have hsum_nat := sum_div_eq_of_sum_inv_eq_one hd_pos hd_dvd_L h.sum_inv_index_eq_one
  have hv_le : ∀ i ∈ s, (H i).index.factorization p ≤ (H i₀).index.factorization p := fun i hi ↦
    (Nat.pow_le_pow_iff_right hp.one_lt).mp (hmax i hi)
  have hv_pos : 1 ≤ (H i₀).index.factorization p :=
    (hp.dvd_iff_one_le_factorization (hd_pos i₀ hi₀).ne').mp hp_dvd
  have hv_le_L : (H i₀).index.factorization p ≤ L.factorization p :=
    (Nat.factorization_le_iff_dvd (hd_pos i₀ hi₀).ne' hL_pos.ne').mpr (hd_dvd_L i₀ hi₀) p
  set e : ℕ := L.factorization p - (H i₀).index.factorization p
  have hpe_L : p ^ (e + 1) ∣ L := (hp.pow_dvd_iff_le_factorization hL_pos.ne').mpr (by omega)
  have hpe_not_i₀ : ¬ p ^ (e + 1) ∣ L / (H i₀).index := by
    have hne := (Nat.div_pos (Nat.le_of_dvd hL_pos (hd_dvd_L i₀ hi₀)) (hd_pos i₀ hi₀)).ne'
    rw [hp.pow_dvd_iff_le_factorization hne, Nat.factorization_div (hd_dvd_L i₀ hi₀),
      Finsupp.tsub_apply]; omega
  have hpe_erase : p ^ (e + 1) ∣ ∑ j ∈ s.erase i₀, L / (H j).index := Finset.dvd_sum fun j hj ↦ by
    rcases Finset.mem_erase.mp hj with ⟨hji₀, hj_s⟩
    have hlt_v : (H j).index.factorization p < (H i₀).index.factorization p :=
      lt_of_le_of_ne (hv_le j hj_s) fun heq ↦ hno j hj_s hji₀ (congrArg (p ^ ·) heq)
    have hne := (Nat.div_pos (Nat.le_of_dvd hL_pos (hd_dvd_L j hj_s)) (hd_pos j hj_s)).ne'
    rw [hp.pow_dvd_iff_le_factorization hne, Nat.factorization_div (hd_dvd_L j hj_s),
      Finsupp.tsub_apply]; omega
  rw [← hsum_nat, ← Finset.add_sum_erase s (fun i ↦ L / (H i).index) hi₀] at hpe_L
  exact hpe_not_i₀ ((Nat.dvd_add_left hpe_erase).mp hpe_L)

/-- **`p`-power Herzog–Schönheim multiplicity theorem**: in a disjoint covering of size `2 ≤ s.card`
with `(H i).index = p ^ k_i`, the maximum index `M` satisfies `p ≤ M` and
`p ∣ (s.filter fun i ↦ (H i).index = M).card`. -/
@[to_additive le_and_dvd_card_filter_index_eq_max_of_prime_pow]
theorem IsDisjointLeftCosetCover.le_and_dvd_card_filter_index_eq_max_of_prime_pow
    {s : Finset ι} {H : ι → Subgroup G} {g : ι → G} (h : IsDisjointLeftCosetCover s H g)
    (hs : 2 ≤ s.card) {p M : ℕ} (hp : p.Prime) (hppow : ∀ i ∈ s, ∃ k : ℕ, (H i).index = p ^ k)
    (hM_mem : ∃ i₀ ∈ s, (H i₀).index = M) (hM_max : ∀ i ∈ s, (H i).index ≤ M) :
    p ≤ M ∧ p ∣ (s.filter fun i ↦ (H i).index = M).card := by
  rcases hM_mem with ⟨i₀, hi₀, rfl⟩; obtain ⟨k, hk⟩ := hppow i₀ hi₀
  have hd_i₀_2 : 2 ≤ (H i₀).index := h.two_le_index hs hi₀
  have hk_pos : 0 < k := by by_contra hk0; rw [show k = 0 by omega, pow_zero] at hk; omega
  have hd_dvd : ∀ i ∈ s, (H i).index ∣ (H i₀).index := fun i hi ↦ by
    obtain ⟨ki, hki⟩ := hppow i hi
    rw [hki, hk]; exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp
      (hki ▸ hk ▸ hM_max i hi))
  have hsum_nat := sum_div_eq_of_sum_inv_eq_one
    (fun i hi ↦ by have := h.two_le_index hs hi; omega) hd_dvd h.sum_inv_index_eq_one
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ (H i).index = (H i₀).index)] at hsum_nat
  have h_eq : (∑ i ∈ s.filter (fun i ↦ (H i).index = (H i₀).index), (H i₀).index / (H i).index) =
      (s.filter fun i ↦ (H i).index = (H i₀).index).card := by
    calc (∑ i ∈ s.filter (fun i ↦ (H i).index = (H i₀).index), (H i₀).index / (H i).index)
      _ = ∑ _i ∈ s.filter (fun i ↦ (H i).index = (H i₀).index), 1 :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [(Finset.mem_filter.mp hi).2, Nat.div_self (by omega)]
      _ = (s.filter fun i ↦ (H i).index = (H i₀).index).card := by simp
  have hp_lt : p ∣ ∑ i ∈ s.filter (fun i ↦ ¬ (H i).index = (H i₀).index),
      (H i₀).index / (H i).index := Finset.dvd_sum fun i hi ↦ by
    rcases Finset.mem_filter.mp hi with ⟨hi_s, hi_ne⟩; obtain ⟨ki, hki⟩ := hppow i hi_s
    have hki_lt : ki < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp
      (hki ▸ hk ▸ lt_of_le_of_ne (hM_max i hi_s) hi_ne)
    rw [hk, hki, Nat.pow_div hki_lt.le hp.pos]; exact dvd_pow_self p (by omega)
  rw [h_eq] at hsum_nat
  exact ⟨hk ▸ Nat.le_self_pow hk_pos.ne' p,
    (Nat.dvd_add_left hp_lt).mp (hsum_nat.symm ▸ hk ▸ dvd_pow_self p hk_pos.ne')⟩

/-- Under `le_and_dvd_card_filter_index_eq_max_of_prime_pow`, at least `p` indices attain `M`. -/
@[to_additive prime_le_card_filter_index_eq_max_of_prime_pow]
theorem IsDisjointLeftCosetCover.prime_le_card_filter_index_eq_max_of_prime_pow
    {s : Finset ι} {H : ι → Subgroup G} {g : ι → G} (h : IsDisjointLeftCosetCover s H g)
    (hs : 2 ≤ s.card) {p M : ℕ} (hp : p.Prime) (hppow : ∀ i ∈ s, ∃ k : ℕ, (H i).index = p ^ k)
    (hM_mem : ∃ i₀ ∈ s, (H i₀).index = M) (hM_max : ∀ i ∈ s, (H i).index ≤ M) :
    p ≤ (s.filter fun i ↦ (H i).index = M).card := by
  have hdvd := (h.le_and_dvd_card_filter_index_eq_max_of_prime_pow hs hp hppow hM_mem hM_max).2
  rcases hM_mem with ⟨i₀, hi₀, hi₀M⟩
  exact Nat.le_of_dvd (Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hi₀M⟩⟩) hdvd

/-- Under `le_and_dvd_card_filter_index_eq_max_of_prime_pow`, at least `2` indices attain `M`. -/
@[to_additive two_le_card_filter_index_eq_max_of_prime_pow]
theorem IsDisjointLeftCosetCover.two_le_card_filter_index_eq_max_of_prime_pow
    {s : Finset ι} {H : ι → Subgroup G} {g : ι → G} (h : IsDisjointLeftCosetCover s H g)
    (hs : 2 ≤ s.card) {p M : ℕ} (hp : p.Prime) (hppow : ∀ i ∈ s, ∃ k : ℕ, (H i).index = p ^ k)
    (hM_mem : ∃ i₀ ∈ s, (H i₀).index = M) (hM_max : ∀ i ∈ s, (H i).index ≤ M) :
    2 ≤ (s.filter fun i ↦ (H i).index = M).card :=
  hp.two_le.trans (h.prime_le_card_filter_index_eq_max_of_prime_pow hs hp hppow hM_mem hM_max)

/-- In a disjoint covering of size `2 ≤ s.card` with `p`-power indices, `(H ·).index` is not
injective on `s`. -/
@[to_additive not_injOn_index_of_prime_pow]
theorem IsDisjointLeftCosetCover.not_injOn_index_of_prime_pow {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (h : IsDisjointLeftCosetCover s H g) (hs : 2 ≤ s.card)
    {p : ℕ} (hp : p.Prime) (hppow : ∀ i ∈ s, ∃ k : ℕ, (H i).index = p ^ k) :
    ¬ Set.InjOn (fun i ↦ (H i).index) s := by
  intro hinj
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i ↦ (H i).index) h.nonempty
  have h2 := h.two_le_card_filter_index_eq_max_of_prime_pow hs hp hppow ⟨i₀, hi₀, rfl⟩ hmax
  have h1lt : 1 < (s.filter fun i ↦ (H i).index = (H i₀).index).card := by omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hj_ne⟩ := Finset.one_lt_card.mp h1lt
  rcases Finset.mem_filter.mp hj₁ with ⟨hj₁_s, hj₁_eq⟩
  rcases Finset.mem_filter.mp hj₂ with ⟨hj₂_s, hj₂_eq⟩
  exact hj_ne (hinj hj₁_s hj₂_s (hj₁_eq.trans hj₂_eq.symm))

/-- Every subgroup of a finite `p`-group has `p`-power index. -/
theorem index_eq_pow_of_isPGroup {p : ℕ} [Fact p.Prime] [Finite G] (hG : IsPGroup p G)
    (K : Subgroup G) : ∃ k : ℕ, K.index = p ^ k := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp (hn ▸ K.index_dvd_card); exact ⟨k, hk⟩

/-- **Herzog–Schönheim multiplicity theorem for finite `p`-groups**: in any disjoint covering of
size `2 ≤ s.card` of a finite `p`-group, the maximum index `M` satisfies `p ≤ M` and
`p ∣ (s.filter fun i ↦ (H i).index = M).card`. -/
theorem IsDisjointLeftCosetCover.le_and_dvd_card_filter_index_eq_max_of_isPGroup {p : ℕ}
    [Fact p.Prime] [Finite G] (hG : IsPGroup p G) {s : Finset ι} {H : ι → Subgroup G} {g : ι → G}
    (h : IsDisjointLeftCosetCover s H g) (hs : 2 ≤ s.card) {M : ℕ}
    (hM_mem : ∃ i₀ ∈ s, (H i₀).index = M) (hM_max : ∀ i ∈ s, (H i).index ≤ M) :
    p ≤ M ∧ p ∣ (s.filter fun i ↦ (H i).index = M).card :=
  h.le_and_dvd_card_filter_index_eq_max_of_prime_pow hs Fact.out
    (fun i _ ↦ index_eq_pow_of_isPGroup hG (H i)) hM_mem hM_max

/-- In any disjoint covering of size `2 ≤ s.card` of a finite `p`-group, subgroup indices are not
pairwise distinct on `s`. -/
theorem IsDisjointLeftCosetCover.not_injOn_index_of_isPGroup {p : ℕ} [Fact p.Prime] [Finite G]
    (hG : IsPGroup p G) {s : Finset ι} {H : ι → Subgroup G} {g : ι → G}
    (h : IsDisjointLeftCosetCover s H g) (hs : 2 ≤ s.card) :
    ¬ Set.InjOn (fun i ↦ (H i).index) s :=
  h.not_injOn_index_of_prime_pow hs Fact.out fun i _ ↦ index_eq_pow_of_isPGroup hG (H i)
end PrimePartAndPGroup

/-! ### 5. Co-cyclic and cyclic Mirsky–Newman–Herzog–Schönheim theorems -/
section MirskyNewmanCyclic
variable {G ι : Type*} [Group G]
private lemma geom_sum_pow_div_eq_zero {M m : ℕ} {ζ : ℂ} (hdvd : m ∣ M) (hζM : ζ ^ M = 1)
    (hζm : ζ ^ m ≠ 1) : (∑ q ∈ Finset.range (M / m), (ζ ^ m) ^ q) = 0 := by
  have hmul : (∑ q ∈ Finset.range (M / m), (ζ ^ m) ^ q) * (ζ ^ m - 1) = 0 := by
    rw [geom_sum_mul, ← pow_mul, Nat.mul_div_cancel' hdvd, hζM, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζm)

private lemma exists_ne_and_dvd_of_mod_partition {s : Finset ι} {r m : ι → ℕ}
    (hm_pos : ∀ i ∈ s, 0 < m i) (hr_lt : ∀ i ∈ s, r i < m i)
    (hcov : ∀ n : ℕ, ∃ i ∈ s, n % m i = r i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n : ℕ, ¬ (n % m i = r i ∧ n % m j = r j))
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hd : 2 ≤ m i₀) : ∃ j ∈ s, j ≠ i₀ ∧ m i₀ ∣ m j := by
  classical
  by_contra hno; push Not at hno
  set M : ℕ := ∏ i ∈ s, m i
  have hM_pos : 0 < M := Finset.prod_pos hm_pos
  have hm_dvd_M : ∀ i ∈ s, m i ∣ M := fun i hi ↦ Finset.dvd_prod_of_mem m hi
  let B : ι → Finset (Fin M) := fun i ↦ Finset.univ.filter fun x : Fin M ↦ x.val % m i = r i
  have hB_disj : (s : Set ι).PairwiseDisjoint B := fun i hi j hj hij ↦
    Finset.disjoint_left.mpr fun x hxi hxj ↦
      hdisj i hi j hj hij x.val ⟨(Finset.mem_filter.mp hxi).2, (Finset.mem_filter.mp hxj).2⟩
  have hB_univ : s.biUnion B = Finset.univ := by
    ext x; refine ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ ?_⟩; obtain ⟨i, hi, hxi⟩ := hcov x.val
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxi⟩⟩
  have hB_sum : ∀ i ∈ s, ∀ ζ : ℂ,
      (∑ x ∈ B i, ζ ^ x.val) = ζ ^ r i * ∑ q ∈ Finset.range (M / m i), (ζ ^ m i) ^ q := by
    intro i hi ζ
    have hbij : ∀ q ∈ Finset.range (M / m i),
        q * m i + r i < M ∧ (q * m i + r i) % m i = r i := fun q hq ↦ by
      refine ⟨calc q * m i + r i < q * m i + m i := Nat.add_lt_add_left (hr_lt i hi) _
        _ = (q + 1) * m i := (Nat.succ_mul q (m i)).symm
        _ ≤ M / m i * m i := Nat.mul_le_mul_right (m i) (Finset.mem_range.mp hq)
        _ = M := Nat.div_mul_cancel (hm_dvd_M i hi), ?_⟩
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hr_lt i hi)]
    rw [Finset.mul_sum]; symm
    refine Finset.sum_bij (fun q hq ↦ ⟨q * m i + r i, (hbij q hq).1⟩)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbij q hq).2⟩)
      (fun q₁ _ q₂ _ h12 ↦ Nat.eq_of_mul_eq_mul_right (hm_pos i hi)
        (Nat.add_right_cancel (congrArg Fin.val h12)))
      (fun x hx ↦ ⟨x.val / m i,
        Finset.mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd (hm_dvd_M i hi) x.isLt),
        Fin.ext (by have hdiv := Nat.div_add_mod x.val (m i)
                    rw [(Finset.mem_filter.mp hx).2, mul_comm] at hdiv; exact hdiv)⟩)
      (fun q _ ↦ by rw [pow_add, mul_comm (ζ ^ r i), pow_mul'])
  set d : ℕ := m i₀
  have hd_dvd_M : d ∣ M := hm_dvd_M i₀ hi₀
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d (by omega)
  have htotal : (∑ x : Fin M, ζ ^ x.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ ζ ^ n) M]
    simpa only [Nat.div_one, pow_one] using geom_sum_pow_div_eq_zero (one_dvd M)
      ((hζ.pow_eq_one_iff_dvd M).mpr hd_dvd_M) (by rw [pow_one]; exact hζ.ne_one (by omega))
  rw [← hB_univ, Finset.sum_biUnion hB_disj] at htotal
  have hterm : ∀ j ∈ s, (∑ x ∈ B j, ζ ^ x.val) =
      if d ∣ m j then ζ ^ r j * ((M / m j : ℕ) : ℂ) else 0 := fun j hj ↦ by
    rw [hB_sum j hj ζ]; split_ifs with hdj
    · simp only [(hζ.pow_eq_one_iff_dvd (m j)).mpr hdj, one_pow, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    · rw [geom_sum_pow_div_eq_zero (hm_dvd_M j hj) ((hζ.pow_eq_one_iff_dvd M).mpr hd_dvd_M)
        (fun h1 ↦ hdj ((hζ.pow_eq_one_iff_dvd (m j)).mp h1)), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single i₀
      (fun j hj hji₀ ↦ ite_eq_right_iff.mpr fun hdj ↦ False.elim (hno j hj hji₀ hdj))
      (fun hni₀ ↦ False.elim (hni₀ hi₀))] at htotal
  simp only [d, dvd_refl, ↓reduceIte] at htotal
  exact mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hM_pos hd_dvd_M) (hm_pos i₀ hi₀)).ne') htotal

@[to_additive] private def zpowPreimageAddSubgroup (z : G) (K : Subgroup G) : AddSubgroup ℤ where
  carrier := {n : ℤ | z ^ n ∈ K}
  zero_mem' := by simp [K.one_mem]
  add_mem' {a b} ha hb := by change z ^ (a + b) ∈ K; rw [zpow_add]; exact K.mul_mem ha hb
  neg_mem' {a} ha := by change z ^ (-a) ∈ K; rw [zpow_neg]; exact K.inv_mem ha

@[to_additive] private theorem exists_mod_characterization {z : G} {K : Subgroup G} [K.FiniteIndex]
    (hmul : (zpowers z : Set G) * (K : Set G) = Set.univ) (a : G) :
    0 < K.index ∧ ∃ r < K.index, ∀ n : ℕ, (z ^ (n : ℤ) ∈ a • (K : Set G) ↔ n % K.index = r) := by
  set L := zpowPreimageAddSubgroup z K
  let f : ℤ ⧸ L → G ⧸ K := Quotient.map' (fun n : ℤ ↦ z ^ n) fun x y hxy ↦ by
    rw [QuotientAddGroup.leftRel_apply] at hxy
    rw [QuotientGroup.leftRel_apply, ← zpow_neg, ← zpow_add]; exact hxy
  have hf_bij : Function.Bijective f := ⟨fun q₁ q₂ ↦
    Quotient.inductionOn₂ q₁ q₂ fun x y hxy ↦ Quotient.sound' <| by
      rw [QuotientAddGroup.leftRel_apply]; change z ^ (-x + y) ∈ K
      rw [zpow_add, zpow_neg, ← QuotientGroup.eq]; exact hxy,
    fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rcases Set.mem_mul.mp (hmul ▸ Set.mem_univ x) with ⟨_, ⟨n, rfl⟩, k, hk, rfl⟩
      refine ⟨(n : ℤ ⧸ L), ?_⟩; change ((z ^ n : G) : G ⧸ K) = ((z ^ n * k : G) : G ⧸ K)
      rw [QuotientGroup.eq, inv_mul_cancel_left]; exact hk⟩
  have hL_idx : L.index = K.index := Nat.card_congr (Equiv.ofBijective f hf_bij)
  have hK_pos : 0 < K.index := Nat.pos_of_ne_zero K.index_ne_zero
  have hL_eq : L = AddSubgroup.zmultiples (K.index : ℤ) := by
    obtain ⟨c, hc⟩ := L.isAddCyclic_iff_exists_zmultiples_eq.mp (AddSubgroup.isAddCyclic L)
    rw [← hL_idx, ← hc, Int.index_zmultiples, Int.zmultiples_natAbs]
  rcases Set.mem_mul.mp (hmul ▸ Set.mem_univ a) with ⟨_, ⟨k, rfl⟩, h₀, hh₀, rfl⟩
  have hm_pos_int : (0 : ℤ) < (K.index : ℤ) := Nat.cast_pos.mpr hK_pos
  set r : ℕ := (k % (K.index : ℤ)).toNat
  have hr_cast : (r : ℤ) = k % (K.index : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k hm_pos_int.ne')
  refine ⟨hK_pos, r,
    (Int.toNat_lt (Int.emod_nonneg k hm_pos_int.ne')).mpr (Int.emod_lt_of_pos k hm_pos_int),
    fun n ↦ ?_⟩
  have hcoset : z ^ (n : ℤ) ∈ (z ^ k * h₀) • (K : Set G) ↔ (n : ℤ) - k ∈ L := by
    rw [mem_leftCoset_iff, SetLike.mem_coe, mul_inv_rev, mul_assoc]
    change h₀⁻¹ * ((z ^ k)⁻¹ * z ^ (n : ℤ)) ∈ K ↔ z ^ ((n : ℤ) - k) ∈ K
    rw [K.mul_mem_cancel_left (K.inv_mem hh₀), sub_eq_add_neg, add_comm, zpow_add, zpow_neg]
  rw [hcoset, hL_eq, Int.mem_zmultiples_iff, ← Int.modEq_iff_dvd, eq_comm (a := n % K.index),
    Int.ModEq, ← Int.natCast_emod, ← hr_cast, Nat.cast_inj]

/-- **Co-cyclic Mirsky–Newman–Davenport–Rado divisibility theorem**: if `(g i • H i)_{i ∈ s}` is a
disjoint left-coset covering of `G` and `∃ z : G, (zpowers z : Set G) * (⨅ i ∈ s, H i) = Set.univ`,
then for every `i₀ ∈ s` with `2 ≤ (H i₀).index`, `(H i₀).index ∣ (H j).index` for some `j ∈ s`,
`j ≠ i₀`. -/
@[to_additive] theorem IsDisjointLeftCosetCover.exists_ne_and_dvd_index {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (h : IsDisjointLeftCosetCover s H g)
    (hcyc : ∃ z : G, (zpowers z : Set G) * ((⨅ i ∈ s, H i : Subgroup G) : Set G) = Set.univ)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hd : 2 ≤ (H i₀).index) :
    ∃ j ∈ s, j ≠ i₀ ∧ (H i₀).index ∣ (H j).index := by
  classical
  rcases hcyc with ⟨z, hz⟩
  have hmul_i : ∀ i ∈ s, (zpowers z : Set G) * (H i : Set G) = Set.univ := fun i hi ↦ by
    refine Set.eq_univ_of_subset ?_ hz; rintro _ ⟨a, ha, d, hd_mem, rfl⟩
    exact Set.mem_mul.mpr ⟨a, ha, d, (iInf₂_le i hi : (⨅ k ∈ s, H k) ≤ H i) hd_mem, rfl⟩
  have hex : ∀ i : ι, ∃ r : ℕ, i ∈ s → 0 < (H i).index ∧ r < (H i).index ∧
      ∀ n : ℕ, (z ^ (n : ℤ) ∈ g i • (H i : Set G) ↔ n % (H i).index = r) := fun i ↦ by
    by_cases hi : i ∈ s
    · have : (H i).FiniteIndex := h.finiteIndex hi
      obtain ⟨hpos, r, hr_lt, hiff⟩ := exists_mod_characterization (hmul_i i hi) (g i)
      exact ⟨r, fun _ ↦ ⟨hpos, hr_lt, hiff⟩⟩
    · exact ⟨0, fun h' ↦ False.elim (hi h')⟩
  choose r hr using hex
  refine exists_ne_and_dvd_of_mod_partition (m := fun i ↦ (H i).index) (r := r)
    (fun i hi ↦ (hr i hi).1) (fun i hi ↦ (hr i hi).2.1) (fun n ↦ ?_)
    (fun i hi j hj hij n ⟨hni, hnj⟩ ↦ ?_) hi₀ hd
  · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (h.1 ▸ Set.mem_univ (z ^ (n : ℤ)))
    exact ⟨i, hi, ((hr i hi).2.2 n).mp hzi⟩
  · exact Set.disjoint_left.mp (h.2 hi hj hij)
      (((hr i hi).2.2 n).mpr hni) (((hr j hj).2.2 n).mpr hnj)

/-- **Co-cyclic maximum-index multiplicity**: under the co-cyclic hypothesis and `2 ≤ s.card`, any
`i₀ ∈ s` maximizing `(H i).index` shares its index with some `j ∈ s`, `j ≠ i₀`. -/
@[to_additive] theorem IsDisjointLeftCosetCover.exists_ne_and_index_eq_of_max {s : Finset ι}
    {H : ι → Subgroup G} {g : ι → G} (h : IsDisjointLeftCosetCover s H g)
    (hcyc : ∃ z : G, (zpowers z : Set G) * ((⨅ i ∈ s, H i : Subgroup G) : Set G) = Set.univ)
    (hs : 2 ≤ s.card) {i₀ : ι} (hi₀ : i₀ ∈ s) (hmax : ∀ i ∈ s, (H i).index ≤ (H i₀).index) :
    ∃ j ∈ s, j ≠ i₀ ∧ (H j).index = (H i₀).index := by
  obtain ⟨j, hj, hne, hdvd⟩ := h.exists_ne_and_dvd_index hcyc hi₀ (h.two_le_index hs hi₀)
  have hj_pos : 0 < (H j).index := Nat.pos_of_ne_zero (h.finiteIndex hj).index_ne_zero
  exact ⟨j, hj, hne, le_antisymm (hmax j hj) (Nat.le_of_dvd hj_pos hdvd)⟩

/-- **Co-cyclic Mirsky–Newman–Herzog–Schönheim theorem**: under the co-cyclic hypothesis and
`2 ≤ s.card`, the subgroup indices `(H i).index` are not pairwise distinct on `s`. -/
@[to_additive] theorem IsDisjointLeftCosetCover.not_injOn_index {s : Finset ι} {H : ι → Subgroup G}
    {g : ι → G} (h : IsDisjointLeftCosetCover s H g)
    (hcyc : ∃ z : G, (zpowers z : Set G) * ((⨅ i ∈ s, H i : Subgroup G) : Set G) = Set.univ)
    (hs : 2 ≤ s.card) : ¬ Set.InjOn (fun i ↦ (H i).index) s := by
  intro hinj
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i ↦ (H i).index) h.nonempty
  obtain ⟨j, hj, hne, heq⟩ := h.exists_ne_and_index_eq_of_max hcyc hs hi₀ hmax
  exact hne (hinj hj hi₀ heq)

@[to_additive] private lemma exists_zpowers_mul_eq_univ_of_isCyclic [IsCyclic G] (D : Subgroup G) :
    ∃ z : G, (zpowers z : Set G) * (D : Set G) = Set.univ := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := G)
  exact ⟨z, Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_mul.mpr ⟨x, hz x, 1, D.one_mem, mul_one x⟩⟩

/-- **Cyclic Mirsky–Newman–Davenport–Rado divisibility theorem**: in any cyclic group `G`, for any
disjoint covering and `i₀ ∈ s` with `2 ≤ (H i₀).index`, `(H i₀).index ∣ (H j).index` for some
`j ∈ s`, `j ≠ i₀`. -/
@[to_additive] theorem IsDisjointLeftCosetCover.exists_ne_and_dvd_index_of_isCyclic [IsCyclic G]
    {s : Finset ι} {H : ι → Subgroup G} {g : ι → G} (h : IsDisjointLeftCosetCover s H g) {i₀ : ι}
    (hi₀ : i₀ ∈ s) (hd : 2 ≤ (H i₀).index) : ∃ j ∈ s, j ≠ i₀ ∧ (H i₀).index ∣ (H j).index :=
  h.exists_ne_and_dvd_index (exists_zpowers_mul_eq_univ_of_isCyclic _) hi₀ hd

/-- **Cyclic maximum-index multiplicity**: in any cyclic group `G`, for any disjoint covering of
size `2 ≤ s.card`, any `i₀ ∈ s` maximizing `(H i).index` shares its index with some `j ∈ s`,
`j ≠ i₀`. -/
@[to_additive] theorem IsDisjointLeftCosetCover.exists_ne_and_index_eq_of_max_of_isCyclic
    [IsCyclic G] {s : Finset ι} {H : ι → Subgroup G} {g : ι → G}
    (h : IsDisjointLeftCosetCover s H g) (hs : 2 ≤ s.card) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hmax : ∀ i ∈ s, (H i).index ≤ (H i₀).index) :
    ∃ j ∈ s, j ≠ i₀ ∧ (H j).index = (H i₀).index :=
  h.exists_ne_and_index_eq_of_max (exists_zpowers_mul_eq_univ_of_isCyclic _) hs hi₀ hmax

/-- **Cyclic Mirsky–Newman–Herzog–Schönheim theorem**: in any cyclic group `G` (finite or infinite),
no disjoint left-coset covering of size `2 ≤ s.card` has pairwise distinct subgroup indices. -/
@[to_additive] theorem IsDisjointLeftCosetCover.not_injOn_index_of_isCyclic [IsCyclic G]
    {s : Finset ι} {H : ι → Subgroup G} {g : ι → G} (h : IsDisjointLeftCosetCover s H g)
    (hs : 2 ≤ s.card) : ¬ Set.InjOn (fun i ↦ (H i).index) s :=
  h.not_injOn_index (exists_zpowers_mul_eq_univ_of_isCyclic _) hs
end MirskyNewmanCyclic
end Subgroup

/-! ### 6. Concrete `[Nontrivial]` witnesses on `ZMod 2 × ZMod 2`, `ℤ`, and `DihedralGroup 4` -/
namespace AddSubgroup
section KleinFourAndIntWitnesses
/-- The three index-`2` additive subgroups `⟨(1, 0)⟩`, `⟨(0, 1)⟩`, and `⟨(1, 1)⟩` of
`ZMod 2 × ZMod 2`. -/
def kleinFourCoverSubgroup : Fin 3 → AddSubgroup (ZMod 2 × ZMod 2)
  | 0 => { carrier := {x | x.2 = 0}, zero_mem' := rfl,
           add_mem' := fun {a b} (ha : a.2 = 0) (hb : b.2 = 0) ↦ by simp [ha, hb],
           neg_mem' := fun {a} (ha : a.2 = 0) ↦ by simp [ha] }
  | 1 => { carrier := {x | x.1 = 0}, zero_mem' := rfl,
           add_mem' := fun {a b} (ha : a.1 = 0) (hb : b.1 = 0) ↦ by simp [ha, hb],
           neg_mem' := fun {a} (ha : a.1 = 0) ↦ by simp [ha] }
  | 2 => { carrier := {x | x.1 = x.2}, zero_mem' := rfl,
           add_mem' := fun {a b} (ha : a.1 = a.2) (hb : b.1 = b.2) ↦ by simp [ha, hb],
           neg_mem' := fun {a} (ha : a.1 = a.2) ↦ by simp [ha] }

/-- Each subgroup in `AddSubgroup.kleinFourCoverSubgroup` has index `2` in `ZMod 2 × ZMod 2`. -/
theorem index_kleinFourCoverSubgroup (i : Fin 3) : (kleinFourCoverSubgroup i).index = 2 := by
  have h4 : Nat.card (ZMod 2 × ZMod 2) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  let v : Fin 3 → ZMod 2 × ZMod 2 | 0 => (1, 0) | 1 => (0, 1) | 2 => (1, 1)
  have hne : ((0, 0) : ZMod 2 × ZMod 2) ≠ v i := by revert i; decide
  have hset : (kleinFourCoverSubgroup i : Set (ZMod 2 × ZMod 2)) = {(0, 0), v i} := by
    ext x; match i with
    | 0 => change x.2 = 0 ↔ x = (0, 0) ∨ x = (1, 0); revert x; decide
    | 1 => change x.1 = 0 ↔ x = (0, 0) ∨ x = (0, 1); revert x; decide
    | 2 => change x.1 = x.2 ↔ x = (0, 0) ∨ x = (1, 1); revert x; decide
  have h2 : Nat.card (kleinFourCoverSubgroup i) = 2 := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hset, Set.ncard_pair hne]
  have hmul := (kleinFourCoverSubgroup i).index_mul_card; rw [h2, h4] at hmul; omega

/-- The three index-`2` subgroups of `ZMod 2 × ZMod 2` form an irredundant coset covering. -/
theorem isIrredundantLeftCosetCover_kleinFour :
    IsIrredundantLeftCosetCover Finset.univ kleinFourCoverSubgroup (fun _ ↦ 0) := by
  rw [isIrredundantLeftCosetCover_iff]
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun j _ hcov ↦ ?_⟩
  · simp only [Set.mem_iUnion, Finset.mem_univ, zero_vadd, SetLike.mem_coe, exists_const]
    rcases (by revert x; decide : x.2 = 0 ∨ x.1 = 0 ∨ x.1 = x.2) with h0 | h1 | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  · let pt : Fin 3 → ZMod 2 × ZMod 2 | 0 => (1, 0) | 1 => (0, 1) | 2 => (1, 1)
    rcases Set.mem_iUnion₂.mp (hcov ▸ Set.mem_univ (pt j)) with ⟨i, _, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨hne, hxi⟩; rw [zero_vadd, SetLike.mem_coe] at hxi
    match j, i with
    | 0, 0 | 1, 1 | 2, 2 => exact hne rfl
    | 0, 1 | 0, 2 | 1, 0 | 2, 0 | 2, 1 => exact one_ne_zero (hxi : (1 : ZMod 2) = 0)
    | 1, 2 => exact zero_ne_one (hxi : (0 : ZMod 2) = 1)

/-- The Klein four-group `3`-subgroup covering is not pairwise disjoint (all three share `0`). -/
theorem not_isDisjointLeftCosetCover_kleinFour :
    ¬ IsDisjointLeftCosetCover Finset.univ kleinFourCoverSubgroup (fun _ ↦ 0) := by
  intro hdisj
  have h01 := hdisj.2 (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ (1 : Fin 3)) (by decide)
  have h0 : ((0, 0) : ZMod 2 × ZMod 2) ∈ (0 : ZMod 2 × ZMod 2) +ᵥ
      (kleinFourCoverSubgroup 0 : Set (ZMod 2 × ZMod 2)) := by
    rw [zero_vadd]; exact (kleinFourCoverSubgroup 0).zero_mem
  have h1 : ((0, 0) : ZMod 2 × ZMod 2) ∈ (0 : ZMod 2 × ZMod 2) +ᵥ
      (kleinFourCoverSubgroup 1 : Set (ZMod 2 × ZMod 2)) := by
    rw [zero_vadd]; exact (kleinFourCoverSubgroup 1).zero_mem
  exact Set.disjoint_left.mp h01 h0 h1

/-- The reciprocal-index sum of `AddSubgroup.kleinFourCoverSubgroup` equals `3 / 2`. -/
theorem sum_inv_index_kleinFourCoverSubgroup :
    (∑ i : Fin 3, ((kleinFourCoverSubgroup i).index : ℚ)⁻¹) = 3 / 2 := by
  simp only [index_kleinFourCoverSubgroup]; norm_num [Fin.sum_univ_three]

/-- **Divisibility asymmetry witness on `ℤ`**: on `ℤ = 2ℤ ⊔ (1 + 4ℤ) ⊔ (3 + 4ℤ)` with indices
`(2, 4, 4)`, `(H 0).index = 2 ∣ 4 = (H 1).index`, whereas no `j ≠ 0` has `(H j).index ∣ 2`. -/
theorem not_forall_exists_ne_index_dvd_self_int :
    ∃ (H : Fin 3 → AddSubgroup ℤ) (g : Fin 3 → ℤ),
      IsDisjointLeftCosetCover Finset.univ H g ∧ 2 ≤ (H 0).index ∧
      ¬ ∃ j : Fin 3, j ≠ 0 ∧ (H j).index ∣ (H 0).index := by
  let H : Fin 3 → AddSubgroup ℤ | 0 => zmultiples 2 | 1 | 2 => zmultiples 4
  let g : Fin 3 → ℤ | 0 => 0 | 1 => 1 | 2 => 3
  have hmem : ∀ (i : Fin 3) (x : ℤ), x ∈ g i +ᵥ (H i : Set ℤ) ↔
      match i with | 0 => x % 2 = 0 | 1 => x % 4 = 1 | 2 => x % 4 = 3 := by
    intro i x; rw [mem_leftAddCoset_iff, SetLike.mem_coe]
    match i with
    | 0 => simp only [g, H, neg_zero, zero_add, Int.mem_zmultiples_iff]; omega
    | 1 | 2 => simp only [g, H, Int.mem_zmultiples_iff]; omega
  refine ⟨H, g, ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_,
    fun i _ j _ hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_⟩,
    by simp only [H, Int.index_zmultiples]; decide, ?_⟩
  · simp only [Set.mem_iUnion, Finset.mem_univ, hmem, exists_const]
    rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h0 | h1 | h2 | h3
    · exact ⟨0, by omega⟩
    · exact ⟨1, h1⟩
    · exact ⟨0, by omega⟩
    · exact ⟨2, h3⟩
  · rw [hmem] at hxi hxj; match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact hij rfl
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => omega
  · rintro ⟨j, hj0, hdvd⟩; match j with
    | 0 => exact hj0 rfl
    | 1 | 2 => simp only [H, Int.index_zmultiples] at hdvd; exact absurd hdvd (by decide)
end KleinFourAndIntWitnesses
end AddSubgroup
namespace Subgroup
section DihedralFourWitness
private def isEvenDihedralFour : DihedralGroup 4 → Bool
  | .r i | .sr i => decide (i = 0 ∨ i = 2)

private def dihedralFourEvenSubgroup : Subgroup (DihedralGroup 4) where
  carrier := {g | isEvenDihedralFour g = true}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change isEvenDihedralFour (a * b) = true
    cases a with
    | r i => cases b with | r j => revert i j ha hb; decide | sr j => revert i j ha hb; decide
    | sr i => cases b with | r j => revert i j ha hb; decide | sr j => revert i j ha hb; decide
  inv_mem' {a} ha := by
    change isEvenDihedralFour a⁻¹ = true
    cases a with | r i => revert i ha; decide | sr i => revert i ha; decide

/-- Subgroup family on `DihedralGroup 4` (`D_4`, order `8`) with `H 0 = {1, r^2, s, r^2 s}` of
index `2` and non-normal subgroups `H 1 = H 2 = ⟨s⟩` of index `4`. -/
def dihedralFourCoverSubgroup : Fin 3 → Subgroup (DihedralGroup 4)
  | 0 => dihedralFourEvenSubgroup | 1 | 2 => zpowers (DihedralGroup.sr 0)

/-- Coset representatives `(1, r, r^3)` for `dihedralFourCoverSubgroup` on `DihedralGroup 4`. -/
def dihedralFourCoverRep : Fin 3 → DihedralGroup 4
  | 0 => 1 | 1 => DihedralGroup.r 1 | 2 => DihedralGroup.r 3

/-- The index-`4` reflection subgroup `dihedralFourCoverSubgroup 1 = ⟨sr 0⟩` is not normal in
`DihedralGroup 4`. -/
theorem not_normal_dihedralFourCoverSubgroup_one : ¬ (dihedralFourCoverSubgroup 1).Normal := by
  intro hN
  have hconj := TauCeti.mem_zpowers_dihedralSr_iff.mp
    (hN.conj_mem _ (mem_zpowers (DihedralGroup.sr 0)) (DihedralGroup.r 1))
  revert hconj; decide

/-- Subgroup indices `(2, 4, 4)` of `Subgroup.dihedralFourCoverSubgroup` in `DihedralGroup 4`. -/
theorem index_dihedralFourCoverSubgroup (i : Fin 3) :
    (dihedralFourCoverSubgroup i).index = if i = 0 then 2 else 4 := by
  have hcard8 : Nat.card (DihedralGroup 4) = 8 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hmul := (dihedralFourCoverSubgroup i).index_mul_card
  match i with
  | 0 =>
    let s : Finset (DihedralGroup 4) :=
      {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 2}
    have hset : (dihedralFourCoverSubgroup 0 : Set (DihedralGroup 4)) = s := by
      ext g; simp only [SetLike.mem_coe, s, Finset.mem_insert, Finset.mem_singleton]
      change isEvenDihedralFour g = true ↔ _
      cases g with | r k => revert k; decide | sr k => revert k; decide
    have hsub : Nat.card (dihedralFourCoverSubgroup 0) = 4 := by
      rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hset, Set.ncard_coe_finset]; decide
    rw [hsub, hcard8] at hmul; simp; omega
  | 1 | 2 =>
    have hset : (zpowers (DihedralGroup.sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) =
        {1, DihedralGroup.sr 0} := by ext g; exact TauCeti.mem_zpowers_dihedralSr_iff
    have hsub : Nat.card (zpowers (DihedralGroup.sr 0 : DihedralGroup 4)) = 2 := by
      rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hset, Set.ncard_pair (by decide)]
    simp only [dihedralFourCoverSubgroup] at hmul ⊢; rw [hsub, hcard8] at hmul; simp; omega

private def inCosetDihedralFour : Fin 3 → DihedralGroup 4 → Bool
  | 0, .r i | 0, .sr i => decide (i = 0 ∨ i = 2)
  | 1, .r i | 2, .sr i => decide (i = 1)
  | 1, .sr i | 2, .r i => decide (i = 3)

private theorem mem_dihedralFour_coset_iff (i : Fin 3) (x : DihedralGroup 4) :
    x ∈ dihedralFourCoverRep i • (dihedralFourCoverSubgroup i : Set (DihedralGroup 4)) ↔
      inCosetDihedralFour i x = true := by
  rw [mem_leftCoset_iff, SetLike.mem_coe]
  match i with
  | 0 => simp only [dihedralFourCoverRep, inv_one, one_mul]; cases x <;> rfl
  | 1 =>
    change (DihedralGroup.r 1)⁻¹ * x ∈ zpowers (DihedralGroup.sr 0) ↔ inCosetDihedralFour 1 x = true
    rw [TauCeti.mem_zpowers_dihedralSr_iff]
    cases x with | r j => revert j; decide | sr j => revert j; decide
  | 2 =>
    change (DihedralGroup.r 3)⁻¹ * x ∈ zpowers (DihedralGroup.sr 0) ↔ inCosetDihedralFour 2 x = true
    rw [TauCeti.mem_zpowers_dihedralSr_iff]
    cases x with | r j => revert j; decide | sr j => revert j; decide

/-- Non-normal `2`-group witness: `DihedralGroup 4 = H_0 ⊔ r H_1 ⊔ r^3 H_2` is a disjoint
left-coset covering of the non-abelian `2`-group of order `8`. -/
theorem isDisjointLeftCosetCover_dihedralFour :
    IsDisjointLeftCosetCover Finset.univ dihedralFourCoverSubgroup dihedralFourCoverRep := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_,
    fun i _ j _ hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_⟩
  · simp only [Set.mem_iUnion, Finset.mem_univ, mem_dihedralFour_coset_iff, exists_const]
    cases x with | r k => revert k; decide | sr k => revert k; decide
  · rw [mem_dihedralFour_coset_iff] at hxi hxj
    cases x with
    | r k => revert i j k hij hxi hxj; decide
    | sr k => revert i j k hij hxi hxj; decide

/-- In `Subgroup.dihedralFourCoverSubgroup`, the maximum subgroup index `4` occurs with
multiplicity `2` (divisible by `p = 2`). -/
theorem card_filter_index_eq_four_dihedralFour :
    (Finset.univ.filter fun i : Fin 3 ↦ (dihedralFourCoverSubgroup i).index = 4).card = 2 := by
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ (dihedralFourCoverSubgroup i).index = 4) =
      ({1, 2} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp [index_dihedralFourCoverSubgroup]
  rw [hfilt]; decide
end DihedralFourWitness
end Subgroup
