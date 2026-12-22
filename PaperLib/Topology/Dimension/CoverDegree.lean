module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Topology.Dimension.NobelingPontryagin
import PaperLib.Topology.Dimension.TotallyNormal

/-!
# Cover Degree, Nerve Polyhedra, and Subadditivity

Finite-cover refinement combinatorics, cover order and degree, closed-cover and compatible-map
characterizations via simplicial nerve polyhedra, and subadditivity under cover joins:

1. **Refinement, joins, ply, order, and degree**: `TopologicalSpace.Refines`, `coverImage`,
   `coverPreimage`, `coverJoin`, `finsetCoverJoin`, `coverPly`, `coverOrd`, `coverDeg`.
2. **Closed-cover characterization**: `TopologicalSpace.coverDeg_eq_sInf_isClosed` on normal spaces.
3. **Nerve polyhedra and compatible maps**: `TopologicalSpace.IsCoverCompatible`,
   `EuclideanSpace.simplexSkeleton`, `coverDeg_le_iff_exists_compactMetric_isCoverCompatible`.
4. **Subadditivity and witnesses**: `coverDeg_coverJoin_le`, `coverDeg_finsetCoverJoin_le_sum`,
   `coverDeg_bool_pair_eq_zero`, and `coverDeg_unitInterval_pair_eq_one`.

## Main declarations

- `TopologicalSpace.Refines`, `coverImage`, `coverPreimage`, `coverJoin`, `finsetCoverJoin`,
  `coverPly`, `coverOrd`, `coverDeg`, `hasCoveringDimLE_iff_forall_coverDeg_le`,
  `coverDeg_eq_sup_of_pairwiseDisjoint_isOpen`, `coverDeg_eq_sInf_isClosed`.
- `TopologicalSpace.IsCoverCompatible`, `EuclideanSpace.simplexSkeleton`,
  `hasCoveringDimLE_simplexSkeleton_prod`, `coverDeg_le_iff_exists_compactMetric_isCoverCompatible`,
  `exists_compactMetric_coveringDim_eq_coverDeg`.
- `TopologicalSpace.coverDeg_coverJoin_le`, `coverDeg_finsetCoverJoin_le_sum`,
  `coverDeg_bool_pair_eq_zero`, `coverDeg_unitInterval_pair_eq_one`.

## References

* Sebastián Donoso, Lei Jin, Alejandro Maass, Yixiao Qiao, *Directional mean dimension and
  continuum-wise expansive $\mathbb{Z}^k$-actions*, arXiv:2108.06308 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Function Set Filter Topology TopologicalSpace

/-! ### Section 1: Refinement, Cover Joins, Ply, Order, and Degree -/

namespace TopologicalSpace
section RefinementAndOperations
variable {X Y : Type*}

/-- A finite family $\mathcal{V}$ refines $\mathcal{U}$ if every $V \in \mathcal{V}$ is contained
in some $U \in \mathcal{U}$. -/
def Refines (𝒱 𝒰 : Finset (Set X)) : Prop := ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U

theorem refines_def (𝒱 𝒰 : Finset (Set X)) : Refines 𝒱 𝒰 = (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) := rfl

@[simp, grind =] theorem refines_iff {𝒱 𝒰 : Finset (Set X)} :
    Refines 𝒱 𝒰 ↔ ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U := Iff.rfl

/-- Reflexivity of `TopologicalSpace.Refines`. -/
theorem Refines.refl (𝒰 : Finset (Set X)) : Refines 𝒰 𝒰 := fun U hU ↦ ⟨U, hU, Subset.rfl⟩

/-- Transitivity of `TopologicalSpace.Refines`. -/
theorem Refines.trans {𝒲 𝒱 𝒰 : Finset (Set X)} (h₁ : Refines 𝒲 𝒱) (h₂ : Refines 𝒱 𝒰) :
    Refines 𝒲 𝒰 := fun W hW ↦
  let ⟨V, hV, hWV⟩ := h₁ W hW; let ⟨U, hU, hVU⟩ := h₂ V hV; ⟨U, hU, hWV.trans hVU⟩

/-- Any subfamily of $\mathcal{U}$ refines $\mathcal{U}$. -/
theorem Refines.of_subset {𝒱 𝒰 : Finset (Set X)} (h : 𝒱 ⊆ 𝒰) : Refines 𝒱 𝒰 :=
  fun V hV ↦ ⟨V, h hV, Subset.rfl⟩

/-- The empty collection refines every finite collection. -/
theorem refines_empty_left (𝒰 : Finset (Set X)) : Refines ∅ 𝒰 :=
  fun _ h ↦ False.elim (Finset.notMem_empty _ h)

/-- Image of a finite family of subsets of $X$ under $f : X \to Y$. -/
noncomputable def coverImage (f : X → Y) (𝒰 : Finset (Set X)) : Finset (Set Y) :=
  let := Classical.decEq (Set Y); 𝒰.image fun U ↦ f '' U

theorem coverImage_def (f : X → Y) (𝒰 : Finset (Set X)) :
    coverImage f 𝒰 = let := Classical.decEq (Set Y); 𝒰.image fun U ↦ f '' U := rfl

@[simp, grind =] theorem mem_coverImage_iff {f : X → Y} {𝒰 : Finset (Set X)} {V : Set Y} :
    V ∈ coverImage f 𝒰 ↔ ∃ U ∈ 𝒰, f '' U = V := by classical simp [coverImage_def]

/-- Preimage of a finite family of subsets of $Y$ under $f : X \to Y$. -/
noncomputable def coverPreimage (f : X → Y) (𝒱 : Finset (Set Y)) : Finset (Set X) :=
  let := Classical.decEq (Set X); 𝒱.image fun V ↦ f ⁻¹' V

theorem coverPreimage_def (f : X → Y) (𝒱 : Finset (Set Y)) :
    coverPreimage f 𝒱 = let := Classical.decEq (Set X); 𝒱.image fun V ↦ f ⁻¹' V := rfl

@[simp, grind =] theorem mem_coverPreimage_iff {f : X → Y} {𝒱 : Finset (Set Y)} {U : Set X} :
    U ∈ coverPreimage f 𝒱 ↔ ∃ V ∈ 𝒱, f ⁻¹' V = U := by classical simp [coverPreimage_def]

/-- Preimage preserves refinement. -/
theorem coverPreimage_refines {f : X → Y} {𝒲 𝒱 : Finset (Set Y)} (h : Refines 𝒲 𝒱) :
    Refines (coverPreimage f 𝒲) (coverPreimage f 𝒱) := fun U hU ↦ by
  obtain ⟨W, hW, rfl⟩ := mem_coverPreimage_iff.mp hU; obtain ⟨V, hV, hWV⟩ := h W hW
  exact ⟨f ⁻¹' V, mem_coverPreimage_iff.mpr ⟨V, hV, rfl⟩, preimage_mono hWV⟩

/-- Preimage of an open family under a continuous map is open. -/
theorem isOpen_mem_coverPreimage [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) {𝒱 : Finset (Set Y)} (h𝒱 : ∀ V ∈ 𝒱, IsOpen V) :
    ∀ U ∈ coverPreimage f 𝒱, IsOpen U := fun U hU ↦ by
  obtain ⟨V, hV, rfl⟩ := mem_coverPreimage_iff.mp hU; exact (h𝒱 V hV).preimage hf

/-- Preimage of a cover of $Y$ covers $X$. -/
theorem biUnion_coverPreimage_eq_univ {f : X → Y} {𝒱 : Finset (Set Y)}
    (h𝒱 : (⋃ V ∈ 𝒱, V) = univ) : (⋃ U ∈ coverPreimage f 𝒱, U) = univ :=
  eq_univ_of_forall fun x ↦ by
    obtain ⟨V, hV, hfx⟩ := mem_iUnion₂.mp (h𝒱 ▸ mem_univ (f x))
    exact mem_iUnion₂.mpr ⟨f ⁻¹' V, mem_coverPreimage_iff.mpr ⟨V, hV, rfl⟩, hfx⟩

/-- Binary join $\mathcal{U} \vee \mathcal{V} = \{U \cap V \mid U \in \mathcal{U},\, V \in
\mathcal{V}\}$. -/
noncomputable def coverJoin (𝒰 𝒱 : Finset (Set X)) : Finset (Set X) :=
  let := Classical.decEq (Set X); (𝒰 ×ˢ 𝒱).image fun p ↦ p.1 ∩ p.2

theorem coverJoin_def (𝒰 𝒱 : Finset (Set X)) :
    coverJoin 𝒰 𝒱 = let := Classical.decEq (Set X); (𝒰 ×ˢ 𝒱).image fun p ↦ p.1 ∩ p.2 := rfl

@[simp, grind =] theorem mem_coverJoin_iff {𝒰 𝒱 : Finset (Set X)} {W : Set X} :
    W ∈ coverJoin 𝒰 𝒱 ↔ ∃ U ∈ 𝒰, ∃ V ∈ 𝒱, U ∩ V = W := by
  classical
  simp only [coverJoin_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨U, V, ⟨hU, hV⟩, h⟩ ↦ ⟨U, hU, V, hV, h⟩,
    fun ⟨U, hU, V, hV, h⟩ ↦ ⟨U, V, ⟨hU, hV⟩, h⟩⟩

/-- Every member of `coverJoin 𝒰 𝒱` built from open families is open. -/
theorem isOpen_mem_coverJoin [TopologicalSpace X] {𝒰 𝒱 : Finset (Set X)}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (h𝒱 : ∀ V ∈ 𝒱, IsOpen V) : ∀ W ∈ coverJoin 𝒰 𝒱, IsOpen W :=
  fun W hW ↦ by
    obtain ⟨U, hU, V, hV, rfl⟩ := mem_coverJoin_iff.mp hW; exact (h𝒰 U hU).inter (h𝒱 V hV)

/-- Every member of `coverJoin 𝒰 𝒱` built from closed families is closed. -/
theorem isClosed_mem_coverJoin [TopologicalSpace X] {𝒰 𝒱 : Finset (Set X)}
    (h𝒰 : ∀ U ∈ 𝒰, IsClosed U) (h𝒱 : ∀ V ∈ 𝒱, IsClosed V) : ∀ W ∈ coverJoin 𝒰 𝒱, IsClosed W :=
  fun W hW ↦ by
    obtain ⟨U, hU, V, hV, rfl⟩ := mem_coverJoin_iff.mp hW; exact (h𝒰 U hU).inter (h𝒱 V hV)

/-- The binary join of two covers of $X$ covers $X$. -/
theorem biUnion_coverJoin_eq_univ {𝒰 𝒱 : Finset (Set X)} (h𝒰 : (⋃ U ∈ 𝒰, U) = univ)
    (h𝒱 : (⋃ V ∈ 𝒱, V) = univ) : (⋃ W ∈ coverJoin 𝒰 𝒱, W) = univ :=
  eq_univ_of_forall fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp (h𝒰 ▸ mem_univ x)
    obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp (h𝒱 ▸ mem_univ x)
    exact mem_iUnion₂.mpr ⟨U ∩ V, mem_coverJoin_iff.mpr ⟨U, hU, V, hV, rfl⟩, hxU, hxV⟩

/-- `coverJoin 𝒰 𝒱` refines $\mathcal{U}$. -/
theorem coverJoin_refines_left (𝒰 𝒱 : Finset (Set X)) : Refines (coverJoin 𝒰 𝒱) 𝒰 := fun W hW ↦ by
  obtain ⟨U, hU, _, _, rfl⟩ := mem_coverJoin_iff.mp hW; exact ⟨U, hU, inter_subset_left⟩

/-- `coverJoin 𝒰 𝒱` refines $\mathcal{V}$. -/
theorem coverJoin_refines_right (𝒰 𝒱 : Finset (Set X)) : Refines (coverJoin 𝒰 𝒱) 𝒱 := fun W hW ↦ by
  obtain ⟨_, _, V, hV, rfl⟩ := mem_coverJoin_iff.mp hW; exact ⟨V, hV, inter_subset_right⟩

/-- Commutativity of `TopologicalSpace.coverJoin`. -/
theorem coverJoin_comm (𝒰 𝒱 : Finset (Set X)) : coverJoin 𝒰 𝒱 = coverJoin 𝒱 𝒰 := by
  ext W; simp only [mem_coverJoin_iff]
  exact ⟨fun ⟨U, hU, V, hV, h⟩ ↦ ⟨V, hV, U, hU, inter_comm V U ▸ h⟩,
    fun ⟨V, hV, U, hU, h⟩ ↦ ⟨U, hU, V, hV, inter_comm U V ▸ h⟩⟩

/-- Refinement monotonicity of `TopologicalSpace.coverJoin`. -/
theorem coverJoin_refines_of_refines {𝒰₁ 𝒰₂ 𝒱₁ 𝒱₂ : Finset (Set X)} (h𝒰 : Refines 𝒰₁ 𝒰₂)
    (h𝒱 : Refines 𝒱₁ 𝒱₂) : Refines (coverJoin 𝒰₁ 𝒱₁) (coverJoin 𝒰₂ 𝒱₂) := fun W hW ↦ by
  obtain ⟨U₁, hU₁, V₁, hV₁, rfl⟩ := mem_coverJoin_iff.mp hW
  obtain ⟨U₂, hU₂, hU⟩ := h𝒰 U₁ hU₁; obtain ⟨V₂, hV₂, hV⟩ := h𝒱 V₁ hV₁
  exact ⟨U₂ ∩ V₂, mem_coverJoin_iff.mpr ⟨U₂, hU₂, V₂, hV₂, rfl⟩, inter_subset_inter hU hV⟩

/-- Finite indexed cover join $\bigvee_{i \in s} \mathcal{U}_i$. -/
noncomputable def finsetCoverJoin {ι : Type*} (s : Finset ι) (𝒰 : ι → Finset (Set X)) :
    Finset (Set X) :=
  let := Classical.decEq (Set X); let := Classical.decEq ι
  (Fintype.piFinset fun i : s ↦ 𝒰 i.val).image fun f ↦ ⋂ i : s, f i

theorem finsetCoverJoin_def {ι : Type*} (s : Finset ι) (𝒰 : ι → Finset (Set X)) :
    finsetCoverJoin s 𝒰 = let := Classical.decEq (Set X); let := Classical.decEq ι
      (Fintype.piFinset fun i : s ↦ 𝒰 i.val).image fun f ↦ ⋂ i : s, f i := rfl

@[simp, grind =] theorem mem_finsetCoverJoin_iff {ι : Type*} {s : Finset ι}
    {𝒰 : ι → Finset (Set X)} {W : Set X} :
    W ∈ finsetCoverJoin s 𝒰 ↔ ∃ f : s → Set X, (∀ i : s, f i ∈ 𝒰 i.val) ∧ (⋂ i : s, f i) = W := by
  classical simp only [finsetCoverJoin_def, Finset.mem_image, Fintype.mem_piFinset]

@[simp] theorem finsetCoverJoin_empty {ι : Type*} (𝒰 : ι → Finset (Set X)) :
    finsetCoverJoin (∅ : Finset ι) 𝒰 = {univ} := by
  ext W; simp only [mem_finsetCoverJoin_iff, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm.trans (by simp), fun h ↦
    ⟨fun i ↦ False.elim (Finset.notMem_empty i.val i.property),
      fun i ↦ False.elim (Finset.notMem_empty i.val i.property), by simp [h]⟩⟩

/-- Inserting a fresh index into `finsetCoverJoin` equals a binary `coverJoin`. -/
theorem finsetCoverJoin_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (𝒰 : ι → Finset (Set X)) :
    finsetCoverJoin (insert a s) 𝒰 = coverJoin (𝒰 a) (finsetCoverJoin s 𝒰) := by
  ext W; simp only [mem_finsetCoverJoin_iff, mem_coverJoin_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f ⟨a, Finset.mem_insert_self a s⟩, hf _,
      ⋂ i : s, f ⟨i.val, Finset.mem_insert_of_mem i.property⟩,
      ⟨fun i ↦ f ⟨i.val, Finset.mem_insert_of_mem i.property⟩, fun i ↦ hf _, rfl⟩, ?_⟩
    ext x; simp only [mem_inter_iff, mem_iInter, Subtype.forall, Finset.mem_insert]
    exact ⟨fun ⟨hxa, hxs⟩ i hi ↦ hi.elim (fun h ↦ h ▸ hxa) (fun hs ↦ hxs i hs),
      fun h ↦ ⟨h a (Or.inl rfl), fun i hi ↦ h i (Or.inr hi)⟩⟩
  · rintro ⟨U, hU, _, ⟨f, hf, rfl⟩, rfl⟩
    let g : ↥(insert a s) → Set X := fun i ↦
      if h : i.val = a then U else f ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left h⟩
    refine ⟨g, fun i ↦ by
        dsimp only [g]; split_ifs with h
        · rw [h]; exact hU
        · exact hf _, ?_⟩
    ext x; simp only [mem_inter_iff, mem_iInter, Subtype.forall, Finset.mem_insert]
    exact ⟨fun hx ↦ ⟨by simpa [g] using hx a (Or.inl rfl), fun i hi ↦ by
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi); simpa [g, hne] using hx i (Or.inr hi)⟩,
      fun ⟨hxU, hxs⟩ i hi ↦ hi.elim (fun h ↦ by subst h; simpa [g] using hxU) fun hs ↦ by
        have hne : i ≠ a := fun h ↦ ha (h ▸ hs); simpa [g, hne] using hxs i hs⟩

/-- Every member of `finsetCoverJoin s 𝒰` built from open families is open. -/
theorem isOpen_mem_finsetCoverJoin [TopologicalSpace X] {ι : Type*} {s : Finset ι}
    {𝒰 : ι → Finset (Set X)} (h𝒰 : ∀ i ∈ s, ∀ U ∈ 𝒰 i, IsOpen U) :
    ∀ W ∈ finsetCoverJoin s 𝒰, IsOpen W := fun W hW ↦ by
  obtain ⟨f, hf, rfl⟩ := mem_finsetCoverJoin_iff.mp hW
  exact isOpen_iInter_of_finite fun i ↦ h𝒰 i.val i.property _ (hf i)

/-- Every member of `finsetCoverJoin s 𝒰` built from closed families is closed. -/
theorem isClosed_mem_finsetCoverJoin [TopologicalSpace X] {ι : Type*} {s : Finset ι}
    {𝒰 : ι → Finset (Set X)} (h𝒰 : ∀ i ∈ s, ∀ F ∈ 𝒰 i, IsClosed F) :
    ∀ W ∈ finsetCoverJoin s 𝒰, IsClosed W := fun W hW ↦ by
  obtain ⟨f, hf, rfl⟩ := mem_finsetCoverJoin_iff.mp hW
  exact isClosed_iInter fun i ↦ h𝒰 i.val i.property _ (hf i)

/-- If each $\mathcal{U}_i$ ($i \in s$) covers $X$, then `finsetCoverJoin s 𝒰` covers $X$. -/
theorem biUnion_finsetCoverJoin_eq_univ {ι : Type*} {s : Finset ι} {𝒰 : ι → Finset (Set X)}
    (h𝒰 : ∀ i ∈ s, (⋃ U ∈ 𝒰 i, U) = univ) : (⋃ W ∈ finsetCoverJoin s 𝒰, W) = univ :=
  eq_univ_of_forall fun x ↦ by
    have hex : ∀ i : s, ∃ U ∈ 𝒰 i.val, x ∈ U := fun i ↦ by
      obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp ((h𝒰 i.val i.property) ▸ mem_univ x); exact ⟨U, hU, hxU⟩
    choose f hfU hfx using hex
    exact mem_iUnion₂.mpr ⟨⋂ i : s, f i, mem_finsetCoverJoin_iff.mpr ⟨f, hfU, rfl⟩,
      mem_iInter.mpr hfx⟩

/-- For every $i \in s$, `finsetCoverJoin s 𝒰` refines $\mathcal{U}_i$. -/
theorem finsetCoverJoin_refines {ι : Type*} {s : Finset ι} {𝒰 : ι → Finset (Set X)}
    {i : ι} (hi : i ∈ s) : Refines (finsetCoverJoin s 𝒰) (𝒰 i) := fun W hW ↦ by
  obtain ⟨f, hf, rfl⟩ := mem_finsetCoverJoin_iff.mp hW
  exact ⟨f ⟨i, hi⟩, hf ⟨i, hi⟩, iInter_subset f ⟨i, hi⟩⟩

/-- Enlarging the index set refines the indexed cover join. -/
theorem finsetCoverJoin_subset_refines {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    (𝒰 : ι → Finset (Set X)) : Refines (finsetCoverJoin t 𝒰) (finsetCoverJoin s 𝒰) :=
  fun W hW ↦ by
    obtain ⟨f, hf, rfl⟩ := mem_finsetCoverJoin_iff.mp hW
    exact ⟨⋂ i : s, f ⟨i.val, hst i.property⟩,
      mem_finsetCoverJoin_iff.mpr ⟨fun i ↦ f ⟨i.val, hst i.property⟩, fun i ↦ hf _, rfl⟩,
      subset_iInter fun i ↦ iInter_subset f ⟨i.val, hst i.property⟩⟩
end RefinementAndOperations

section CoverPlyOrderAndDegree
variable {X Y : Type*}

private lemma finset_ncard_equivFin (𝒱 : Finset (Set X)) (x : X) :
    {j : Fin 𝒱.card | x ∈ (𝒱.equivFin.symm j).val}.ncard = {V : Set X | V ∈ 𝒱 ∧ x ∈ V}.ncard := by
  let W : Fin 𝒱.card → Set X := fun j ↦ (𝒱.equivFin.symm j).val
  have hW_inj : Injective W := fun j₁ j₂ h ↦ 𝒱.equivFin.symm.injective (Subtype.ext h)
  rw [← Set.ncard_image_of_injective _ hW_inj]; congr 1; ext V
  exact ⟨by rintro ⟨j, hj, rfl⟩; exact ⟨(𝒱.equivFin.symm j).property, hj⟩,
    fun ⟨hV, hxV⟩ ↦ ⟨𝒱.equivFin ⟨V, hV⟩, by simpa [W] using hxV, by simp [W]⟩⟩

/-- The *ply* $\sup_{x \in X} |\{U \in \mathcal{U} \mid x \in U\}|$ of a finite collection. -/
noncomputable def coverPly (𝒰 : Finset (Set X)) : ℕ :=
  let := Classical.propDecidable
  sSup (Set.range fun x : X ↦ (𝒰.filter fun U ↦ x ∈ U).card)

theorem coverPly_def (𝒰 : Finset (Set X)) :
    coverPly 𝒰 = let := Classical.propDecidable
      sSup (Set.range fun x : X ↦ (𝒰.filter fun U ↦ x ∈ U).card) := rfl

private lemma filter_card_eq_ncard (𝒰 : Finset (Set X)) (x : X)
    [DecidablePred fun U : Set X ↦ x ∈ U] :
    (𝒰.filter fun U ↦ x ∈ U).card = {U : Set X | U ∈ 𝒰 ∧ x ∈ U}.ncard := by
  have hfin : {U : Set X | U ∈ 𝒰 ∧ x ∈ U}.Finite := 𝒰.finite_toSet.subset fun _ h ↦ h.1
  rw [Set.ncard_eq_toFinset_card _ hfin]; congr 1; ext U; simp

private lemma bddAbove_coverPly_range (𝒰 : Finset (Set X)) :
    let := Classical.propDecidable
    BddAbove (Set.range fun x : X ↦ (𝒰.filter fun U ↦ x ∈ U).card) := by
  classical exact ⟨𝒰.card, by rintro _ ⟨x, rfl⟩; exact Finset.card_filter_le 𝒰 _⟩

@[simp, grind =] theorem coverPly_empty_space [IsEmpty X] (𝒰 : Finset (Set X)) :
    coverPly 𝒰 = 0 := by classical dsimp [coverPly]; rw [Set.range_eq_empty, sSup_empty]; rfl

/-- `coverPly 𝒰 ≤ m` iff every point belongs to at most $m$ members of $\mathcal{U}$. -/
theorem coverPly_le_iff {𝒰 : Finset (Set X)} {m : ℕ} :
    coverPly 𝒰 ≤ m ↔ ∀ x : X, {U : Set X | U ∈ 𝒰 ∧ x ∈ U}.ncard ≤ m := by
  classical
  refine ⟨fun h x ↦ (filter_card_eq_ncard 𝒰 x).symm.trans_le
    ((le_csSup (bddAbove_coverPly_range 𝒰) ⟨x, rfl⟩).trans h), fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · exact csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦
      hx ▸ (filter_card_eq_ncard 𝒰 x).trans_le (h x)

@[simp, grind =] theorem coverPly_empty : coverPly (∅ : Finset (Set X)) = 0 :=
  Nat.eq_zero_of_le_zero (coverPly_le_iff.mpr fun _ ↦ by simp)

/-- Subset monotonicity of `TopologicalSpace.coverPly`. -/
theorem coverPly_mono {𝒰 𝒱 : Finset (Set X)} (h : 𝒰 ⊆ 𝒱) : coverPly 𝒰 ≤ coverPly 𝒱 :=
  coverPly_le_iff.mpr fun x ↦
    (Set.ncard_le_ncard (s := {U : Set X | U ∈ 𝒰 ∧ x ∈ U}) (t := {U : Set X | U ∈ 𝒱 ∧ x ∈ U})
      (fun _ hU ↦ ⟨h hU.1, hU.2⟩) (𝒱.finite_toSet.subset fun _ hU ↦ hU.1)).trans
      (coverPly_le_iff.mp le_rfl x)

/-- Every cover of a nonempty space has ply at least $1$. -/
theorem one_le_coverPly [Nonempty X] {𝒰 : Finset (Set X)} (h𝒰 : (⋃ U ∈ 𝒰, U) = univ) :
    1 ≤ coverPly 𝒰 := by
  obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp (h𝒰 ▸ mem_univ x)
  have hfin : {V : Set X | V ∈ 𝒰 ∧ x ∈ V}.Finite := 𝒰.finite_toSet.subset fun _ h ↦ h.1
  exact ((Set.ncard_pos hfin).mpr ⟨U, hU, hxU⟩).trans_le (coverPly_le_iff.mp le_rfl x)

/-- Pulling back a finite collection does not increase its ply. -/
theorem coverPly_coverPreimage_le (f : X → Y) (𝒱 : Finset (Set Y)) :
    coverPly (coverPreimage f 𝒱) ≤ coverPly 𝒱 := by
  refine coverPly_le_iff.mpr fun x ↦ ?_
  have hsub : {U : Set X | U ∈ coverPreimage f 𝒱 ∧ x ∈ U} ⊆
      (fun V ↦ f ⁻¹' V) '' {V : Set Y | V ∈ 𝒱 ∧ f x ∈ V} := by
    rintro U ⟨hU, hxU⟩
    obtain ⟨V, hV, rfl⟩ := mem_coverPreimage_iff.mp hU; exact ⟨V, ⟨hV, hxU⟩, rfl⟩
  have hfin : {V : Set Y | V ∈ 𝒱 ∧ f x ∈ V}.Finite := 𝒱.finite_toSet.subset fun _ h ↦ h.1
  exact (Set.ncard_le_ncard hsub (hfin.image _)).trans
    ((Set.ncard_image_le hfin).trans (coverPly_le_iff.mp le_rfl (f x)))

/-- The *order* $\mathrm{ord}(\mathcal{U}) = \mathrm{ply}(\mathcal{U}) - 1$. -/
noncomputable def coverOrd (𝒰 : Finset (Set X)) : ℕ := coverPly 𝒰 - 1

theorem coverOrd_def (𝒰 : Finset (Set X)) : coverOrd 𝒰 = coverPly 𝒰 - 1 := rfl

@[simp, grind =] theorem coverOrd_empty_space [IsEmpty X] (𝒰 : Finset (Set X)) :
    coverOrd 𝒰 = 0 := by simp [coverOrd_def]

@[simp, grind =] theorem coverOrd_empty : coverOrd (∅ : Finset (Set X)) = 0 := by
  simp [coverOrd_def]

/-- `coverOrd 𝒰 ≤ n` iff every point belongs to at most $n + 1$ members of $\mathcal{U}$. -/
theorem coverOrd_le_iff {𝒰 : Finset (Set X)} {n : ℕ} :
    coverOrd 𝒰 ≤ n ↔ ∀ x : X, {U : Set X | U ∈ 𝒰 ∧ x ∈ U}.ncard ≤ n + 1 := by
  rw [coverOrd_def, Nat.sub_le_iff_le_add, coverPly_le_iff]

/-- Subset monotonicity of `TopologicalSpace.coverOrd`. -/
theorem coverOrd_mono {𝒰 𝒱 : Finset (Set X)} (h : 𝒰 ⊆ 𝒱) : coverOrd 𝒰 ≤ coverOrd 𝒱 :=
  Nat.sub_le_sub_right (coverPly_mono h) 1

/-- For a cover of a nonempty space, `coverOrd 𝒰 + 1 = coverPly 𝒰`. -/
theorem coverOrd_add_one_eq_coverPly [Nonempty X] {𝒰 : Finset (Set X)}
    (h𝒰 : (⋃ U ∈ 𝒰, U) = univ) : coverOrd 𝒰 + 1 = coverPly 𝒰 :=
  Nat.sub_add_cancel (one_le_coverPly h𝒰)

@[simp] theorem coverOrd_singleton_univ : coverOrd ({univ} : Finset (Set X)) = 0 :=
  Nat.eq_zero_of_le_zero <| coverOrd_le_iff.mpr fun x ↦
    (Set.ncard_le_ncard (s := {U : Set X | U ∈ ({univ} : Finset (Set X)) ∧ x ∈ U})
      (fun _ hU ↦ Finset.mem_singleton.mp hU.1) (finite_singleton _)).trans (by simp)

/-- Pulling back a finite collection does not increase its order. -/
theorem coverOrd_coverPreimage_le (f : X → Y) (𝒱 : Finset (Set Y)) :
    coverOrd (coverPreimage f 𝒱) ≤ coverOrd 𝒱 :=
  Nat.sub_le_sub_right (coverPly_coverPreimage_le f 𝒱) 1

section CoverDeg
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The *degree* $\mathcal{D}(\mathcal{U}) = \inf_{\mathcal{V} \prec \mathcal{U}}
\mathrm{ord}(\mathcal{V})$ over finite open covers $\mathcal{V}$ refining $\mathcal{U}$. -/
noncomputable def coverDeg (𝒰 : Finset (Set X)) : ℕ :=
  sInf {n : ℕ | ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧ (⋃ V ∈ 𝒱, V) = univ ∧
    Refines 𝒱 𝒰 ∧ coverOrd 𝒱 ≤ n}

theorem coverDeg_def (𝒰 : Finset (Set X)) :
    coverDeg 𝒰 = sInf {n : ℕ | ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧
      (⋃ V ∈ 𝒱, V) = univ ∧ Refines 𝒱 𝒰 ∧ coverOrd 𝒱 ≤ n} := rfl

private lemma coverDeg_set_nonempty {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰c : (⋃ U ∈ 𝒰, U) = univ) :
    {n : ℕ | ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧ (⋃ V ∈ 𝒱, V) = univ ∧
      Refines 𝒱 𝒰 ∧ coverOrd 𝒱 ≤ n}.Nonempty :=
  ⟨coverOrd 𝒰, 𝒰, h𝒰o, h𝒰c, Refines.refl 𝒰, le_rfl⟩

@[simp, grind =] theorem coverDeg_of_isEmpty [IsEmpty X] (𝒰 : Finset (Set X)) : coverDeg 𝒰 = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    eq_univ_of_forall ‹IsEmpty X›.elim, refines_empty_left 𝒰, by simp⟩

/-- For a finite open cover $\mathcal{U}$, `coverDeg 𝒰 ≤ n` iff $\mathcal{U}$ admits a finite open
refinement of order at most $n$. -/
theorem coverDeg_le_iff {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰c : (⋃ U ∈ 𝒰, U) = univ) {n : ℕ} :
    coverDeg 𝒰 ≤ n ↔ ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧
      (⋃ V ∈ 𝒱, V) = univ ∧ Refines 𝒱 𝒰 ∧ coverOrd 𝒱 ≤ n :=
  ⟨fun h ↦ let ⟨𝒱, h1, h2, h3, h4⟩ := Nat.sInf_mem (coverDeg_set_nonempty h𝒰o h𝒰c)
    ⟨𝒱, h1, h2, h3, h4.trans h⟩, fun h ↦ Nat.sInf_le h⟩

/-- Every finite open cover admits a finite open refinement achieving `coverDeg 𝒰`. -/
theorem exists_refinement_coverOrd_eq_coverDeg {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰c : (⋃ U ∈ 𝒰, U) = univ) :
    ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧ (⋃ V ∈ 𝒱, V) = univ ∧
      Refines 𝒱 𝒰 ∧ coverOrd 𝒱 = coverDeg 𝒰 :=
  let ⟨𝒱, h1, h2, h3, h4⟩ := Nat.sInf_mem (coverDeg_set_nonempty h𝒰o h𝒰c)
  ⟨𝒱, h1, h2, h3, le_antisymm h4 (Nat.sInf_le ⟨𝒱, h1, h2, h3, le_rfl⟩)⟩

/-- The degree of a finite open cover is at most its order. -/
theorem coverDeg_le_coverOrd {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰c : (⋃ U ∈ 𝒰, U) = univ) : coverDeg 𝒰 ≤ coverOrd 𝒰 :=
  Nat.sInf_le ⟨𝒰, h𝒰o, h𝒰c, Refines.refl 𝒰, le_rfl⟩

/-- Refinement monotonicity of `TopologicalSpace.coverDeg`. -/
theorem coverDeg_mono_refinement {𝒱 𝒰 : Finset (Set X)} (h𝒱o : ∀ V ∈ 𝒱, IsOpen V)
    (h𝒱c : (⋃ V ∈ 𝒱, V) = univ) (href : Refines 𝒱 𝒰) : coverDeg 𝒰 ≤ coverDeg 𝒱 :=
  let ⟨𝒲, h1, h2, h3, h4⟩ := Nat.sInf_mem (coverDeg_set_nonempty h𝒱o h𝒱c)
  Nat.sInf_le ⟨𝒲, h1, h2, h3.trans href, h4⟩

@[simp] theorem coverDeg_singleton_univ : coverDeg ({univ} : Finset (Set X)) = 0 :=
  Nat.eq_zero_of_le_zero <| (coverDeg_le_coverOrd (by simp) (by simp)).trans_eq
    coverOrd_singleton_univ

/-- Pulling back a finite open cover along a continuous map does not increase `coverDeg`. -/
theorem coverDeg_coverPreimage_le {f : X → Y} (hf : Continuous f) {𝒱 : Finset (Set Y)}
    (h𝒱o : ∀ V ∈ 𝒱, IsOpen V) (h𝒱c : (⋃ V ∈ 𝒱, V) = univ) :
    coverDeg (coverPreimage f 𝒱) ≤ coverDeg 𝒱 := by
  obtain ⟨𝒲, h𝒲o, h𝒲c, h𝒲ref, h𝒲ord⟩ := exists_refinement_coverOrd_eq_coverDeg h𝒱o h𝒱c
  exact Nat.sInf_le ⟨coverPreimage f 𝒲, isOpen_mem_coverPreimage hf h𝒲o,
    biUnion_coverPreimage_eq_univ h𝒲c, coverPreimage_refines h𝒲ref,
    (coverOrd_coverPreimage_le f 𝒲).trans_eq h𝒲ord⟩

/-- Homeomorphism invariance of `coverDeg` under `coverPreimage`. -/
protected theorem _root_.Homeomorph.coverDeg_coverPreimage (e : X ≃ₜ Y) (𝒱 : Finset (Set Y)) :
    coverDeg (coverPreimage e 𝒱) = coverDeg 𝒱 := by
  have heq : {n : ℕ | ∃ 𝒲 : Finset (Set X), (∀ W ∈ 𝒲, IsOpen W) ∧ (⋃ W ∈ 𝒲, W) = univ ∧
      Refines 𝒲 (coverPreimage e 𝒱) ∧ coverOrd 𝒲 ≤ n} =
      {n : ℕ | ∃ 𝒲 : Finset (Set Y), (∀ W ∈ 𝒲, IsOpen W) ∧ (⋃ W ∈ 𝒲, W) = univ ∧
      Refines 𝒲 𝒱 ∧ coverOrd 𝒲 ≤ n} := by
    ext n; refine ⟨fun ⟨𝒲, h𝒲o, h𝒲c, h𝒲ref, h𝒲ord⟩ ↦ ⟨coverPreimage e.symm 𝒲,
      isOpen_mem_coverPreimage e.symm.continuous h𝒲o, biUnion_coverPreimage_eq_univ h𝒲c,
      fun W hW ↦ ?_, (coverOrd_coverPreimage_le e.symm 𝒲).trans h𝒲ord⟩,
      fun ⟨𝒲, h𝒲o, h𝒲c, h𝒲ref, h𝒲ord⟩ ↦ ⟨coverPreimage e 𝒲,
        isOpen_mem_coverPreimage e.continuous h𝒲o, biUnion_coverPreimage_eq_univ h𝒲c,
        coverPreimage_refines h𝒲ref, (coverOrd_coverPreimage_le e 𝒲).trans h𝒲ord⟩⟩
    obtain ⟨U, hU, rfl⟩ := mem_coverPreimage_iff.mp hW; obtain ⟨U', hU', hUU'⟩ := h𝒲ref U hU
    obtain ⟨V, hV, rfl⟩ := mem_coverPreimage_iff.mp hU'
    exact ⟨V, hV, fun y hy ↦ by simpa using hUU' hy⟩
  rw [coverDeg_def, coverDeg_def, heq]

/-- Homeomorphism invariance of `coverDeg` under `coverImage`. -/
protected theorem _root_.Homeomorph.coverDeg_coverImage (e : X ≃ₜ Y) (𝒰 : Finset (Set X)) :
    coverDeg (coverImage e 𝒰) = coverDeg 𝒰 := by
  have himg : coverImage e 𝒰 = coverPreimage e.symm 𝒰 := by
    ext V; simp only [mem_coverImage_iff, mem_coverPreimage_iff]
    exact ⟨fun ⟨U, hU, h⟩ ↦ ⟨U, hU, by rwa [← e.image_eq_preimage_symm]⟩,
      fun ⟨U, hU, h⟩ ↦ ⟨U, hU, by rwa [e.image_eq_preimage_symm]⟩⟩
  rw [himg, e.symm.coverDeg_coverPreimage]

/-- If `HasCoveringDimLE X d`, then every finite open cover of $X$ has degree at most $d$. -/
theorem coverDeg_le_of_hasCoveringDimLE {d : ℕ} (hdim : HasCoveringDimLE X d)
    {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = univ) :
    coverDeg 𝒰 ≤ d := by
  classical
  let e := 𝒰.equivFin
  let U' : Fin 𝒰.card → Set X := fun i ↦ (e.symm i).val
  have hU'c : (⋃ i, U' i) = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp (h𝒰c ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨e ⟨U, hU⟩, by simpa [U'] using hxU⟩
  obtain ⟨V, hVo, hVs, hVc, hVk⟩ := hdim 𝒰.card U' (fun i ↦ h𝒰o _ (e.symm i).property) hU'c
  let 𝒱 : Finset (Set X) := Finset.univ.image V
  refine (coverDeg_le_iff h𝒰o h𝒰c).mpr ⟨𝒱,
    fun W hW ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW; exact hVo i,
    eq_univ_of_forall fun x ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hVc ▸ mem_univ x)
      exact mem_iUnion₂.mpr ⟨V i, Finset.mem_image_of_mem V (Finset.mem_univ i), hxi⟩,
    fun W hW ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW; exact ⟨U' i, (e.symm i).property, hVs i⟩,
    coverOrd_le_iff.mpr fun x ↦ ?_⟩
  have hsub : {W : Set X | W ∈ 𝒱 ∧ x ∈ W} ⊆ V '' {i : Fin 𝒰.card | x ∈ V i} := by
    rintro W ⟨hW, hxW⟩; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW; exact ⟨i, hxW, rfl⟩
  exact (Set.ncard_le_ncard hsub ((toFinite _).image V)).trans
    ((Set.ncard_image_le (toFinite _)).trans (hVk x))

/-- `HasCoveringDimLE X d` holds iff every finite open cover of $X$ has `coverDeg ≤ d`. -/
theorem hasCoveringDimLE_iff_forall_coverDeg_le {d : ℕ} :
    HasCoveringDimLE X d ↔
      ∀ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) → (⋃ U ∈ 𝒰, U) = univ → coverDeg 𝒰 ≤ d := by
  refine ⟨fun h _ h𝒰o h𝒰c ↦ coverDeg_le_of_hasCoveringDimLE h h𝒰o h𝒰c, fun h k U hUo hUc ↦ ?_⟩
  classical
  let 𝒰 : Finset (Set X) := Finset.univ.image U
  have h𝒰o : ∀ W ∈ 𝒰, IsOpen W := fun W hW ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW; exact hUo i
  have h𝒰c : (⋃ W ∈ 𝒰, W) = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUc ▸ mem_univ x)
    exact mem_iUnion₂.mpr ⟨U i, Finset.mem_image_of_mem U (Finset.mem_univ i), hxi⟩
  obtain ⟨𝒱, h𝒱o, h𝒱c, h𝒱ref, h𝒱ord⟩ := (coverDeg_le_iff h𝒰o h𝒰c).mp (h 𝒰 h𝒰o h𝒰c)
  let e := 𝒱.equivFin
  exact exists_open_shrinking_of_refinement (W := fun j : Fin 𝒱.card ↦ (e.symm j).val)
    (fun j ↦ h𝒱o _ (e.symm j).property) (fun j ↦ by
      obtain ⟨A, hA, hWA⟩ := h𝒱ref (e.symm j).val (e.symm j).property
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exact ⟨i, hWA⟩)
    (eq_univ_of_forall fun x ↦ by
      obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp (h𝒱c ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨e ⟨V, hV⟩, by simpa using hxV⟩)
    (fun x ↦ (finset_ncard_equivFin 𝒱 x).trans_le (coverOrd_le_iff.mp h𝒱ord x))

/-- **Disjoint open decomposition of `coverDeg`**: if pairwise disjoint open sets $(D_i)_{i \in s}$
cover $X$, then `coverDeg 𝒰` equals the supremum of the degrees on the subspaces $D_i$. -/
theorem coverDeg_eq_sup_of_pairwiseDisjoint_isOpen {ι : Type*} (s : Finset ι) {D : ι → Set X}
    (hDo : ∀ i ∈ s, IsOpen (D i)) (hDdisj : (s : Set ι).PairwiseDisjoint D)
    (hDcov : (⋃ i ∈ s, D i) = univ) {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰c : (⋃ U ∈ 𝒰, U) = univ) :
    coverDeg 𝒰 = s.sup fun i ↦ coverDeg (coverPreimage (Subtype.val : D i → X) 𝒰) := by
  classical
  let fsup : ι → ℕ := fun i ↦ coverDeg (coverPreimage (Subtype.val : D i → X) 𝒰)
  refine le_antisymm ?_ (Finset.sup_le fun i _ ↦
    coverDeg_coverPreimage_le continuous_subtypeVal h𝒰o h𝒰c)
  have hex : ∀ i : s, ∃ 𝒱 : Finset (Set (D i.val)), (∀ V ∈ 𝒱, IsOpen V) ∧ (⋃ V ∈ 𝒱, V) = univ ∧
      Refines 𝒱 (coverPreimage (Subtype.val : D i.val → X) 𝒰) ∧ coverOrd 𝒱 ≤ s.sup fsup :=
          fun i ↦ by
    obtain ⟨𝒱, h1, h2, h3, h4⟩ := exists_refinement_coverOrd_eq_coverDeg
      (isOpen_mem_coverPreimage continuous_subtypeVal h𝒰o) (biUnion_coverPreimage_eq_univ h𝒰c)
    exact ⟨𝒱, h1, h2, h3, h4.trans_le (Finset.le_sup (f := fsup) i.property)⟩
  choose 𝒱 h𝒱o h𝒱c h𝒱ref h𝒱ord using hex
  let 𝒲 : Finset (Set X) := s.attach.biUnion fun i ↦ coverImage (Subtype.val : D i.val → X) (𝒱 i)
  refine (coverDeg_le_iff h𝒰o h𝒰c).mpr ⟨𝒲, fun W hW ↦ by
      obtain ⟨i, _, hWi⟩ := Finset.mem_biUnion.mp hW
      obtain ⟨V, hV, rfl⟩ := mem_coverImage_iff.mp hWi
      exact (hDo i.val i.property).isOpenMap_subtypeVal V (h𝒱o i V hV),
    eq_univ_of_forall fun x ↦ by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hDcov ▸ mem_univ x)
      obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp (h𝒱c ⟨i, hi⟩ ▸ mem_univ (⟨x, hxi⟩ : D i))
      exact mem_iUnion₂.mpr ⟨(Subtype.val : D i → X) '' V, Finset.mem_biUnion.mpr
        ⟨⟨i, hi⟩, Finset.mem_attach _ _, mem_coverImage_iff.mpr ⟨V, hV, rfl⟩⟩, ⟨x, hxi⟩, hxV, rfl⟩,
    fun W hW ↦ by
      obtain ⟨i, _, hWi⟩ := Finset.mem_biUnion.mp hW
      obtain ⟨V, hV, rfl⟩ := mem_coverImage_iff.mp hWi
      obtain ⟨U', hU', hVU'⟩ := h𝒱ref i V hV; obtain ⟨U, hU, rfl⟩ := mem_coverPreimage_iff.mp hU'
      exact ⟨U, hU, image_subset_iff.mpr hVU'⟩,
    coverOrd_le_iff.mpr fun x ↦ ?_⟩
  obtain ⟨i₀, hi₀, hxi₀⟩ := mem_iUnion₂.mp (hDcov ▸ mem_univ x); let j₀ : s := ⟨i₀, hi₀⟩
  have hsub : {W : Set X | W ∈ 𝒲 ∧ x ∈ W} ⊆
      (fun V : Set (D i₀) ↦ (Subtype.val : D i₀ → X) '' V) ''
        {V : Set (D i₀) | V ∈ 𝒱 j₀ ∧ (⟨x, hxi₀⟩ : D i₀) ∈ V} := by
    rintro W ⟨hW, hxW⟩; obtain ⟨j, _, hWj⟩ := Finset.mem_biUnion.mp hW
    obtain ⟨V, hV, rfl⟩ := mem_coverImage_iff.mp hWj; obtain ⟨⟨y, hyD⟩, hyV, rfl⟩ := hxW
    have hj : j = j₀ := Subtype.ext <| by
      by_contra hne; exact Set.disjoint_left.mp (hDdisj j.property hi₀ hne) hyD hxi₀
    subst hj; exact ⟨V, ⟨hV, hyV⟩, rfl⟩
  have hfin : {V : Set (D i₀) | V ∈ 𝒱 j₀ ∧ (⟨x, hxi₀⟩ : D i₀) ∈ V}.Finite :=
    (𝒱 j₀).finite_toSet.subset fun _ h ↦ h.1
  exact (Set.ncard_le_ncard hsub (hfin.image _)).trans
    ((Set.ncard_image_le hfin).trans (coverOrd_le_iff.mp (h𝒱ord j₀) ⟨x, hxi₀⟩))

/-- Ambient-cover corollary of `coverDeg_eq_sup_of_pairwiseDisjoint_isOpen`. -/
theorem coverDeg_le_sup_of_pairwiseDisjoint_isOpen {ι : Type*} (s : Finset ι) {D : ι → Set X}
    (hDo : ∀ i ∈ s, IsOpen (D i)) (hDdisj : (s : Set ι).PairwiseDisjoint D)
    (hDcov : (⋃ i ∈ s, D i) = univ) {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰c : (⋃ U ∈ 𝒰, U) = univ) {𝒱 : ι → Finset (Set X)}
    (h𝒱o : ∀ i ∈ s, ∀ V ∈ 𝒱 i, IsOpen V) (h𝒱c : ∀ i ∈ s, (⋃ V ∈ 𝒱 i, V) = univ)
    (href : ∀ i ∈ s, ∀ V ∈ 𝒱 i, ∃ U ∈ 𝒰, V ∩ D i ⊆ U) :
    coverDeg 𝒰 ≤ s.sup fun i ↦ coverDeg (𝒱 i) := by
  rw [coverDeg_eq_sup_of_pairwiseDisjoint_isOpen s hDo hDdisj hDcov h𝒰o h𝒰c]
  refine Finset.sup_le fun i hi ↦ ?_
  have hsub : Refines (coverPreimage (Subtype.val : D i → X) (𝒱 i))
      (coverPreimage (Subtype.val : D i → X) 𝒰) := fun W hW ↦ by
    obtain ⟨V, hV, rfl⟩ := mem_coverPreimage_iff.mp hW; obtain ⟨U, hU, hVU⟩ := href i hi V hV
    exact ⟨Subtype.val ⁻¹' U, mem_coverPreimage_iff.mpr ⟨U, hU, rfl⟩, fun x hx ↦ hVU ⟨hx,
        x.property⟩⟩
  exact ((coverDeg_mono_refinement (isOpen_mem_coverPreimage continuous_subtypeVal (h𝒱o i hi))
    (biUnion_coverPreimage_eq_univ (h𝒱c i hi)) hsub).trans
    (coverDeg_coverPreimage_le continuous_subtypeVal (h𝒱o i hi) (h𝒱c i hi))).trans
    (Finset.le_sup (f := fun j ↦ coverDeg (𝒱 j)) hi)
end CoverDeg
end CoverPlyOrderAndDegree
end TopologicalSpace

/-! ### Section 2: Closed-Cover Order Characterization -/

namespace TopologicalSpace
section ClosedCoverCharacterization
variable {X : Type*} [TopologicalSpace X] [NormalSpace X]

/-- On a normal space $X$, a finite open cover $\alpha$ has `coverDeg α ≤ n` iff $\alpha$ admits
a finite closed refinement of order at most $n$. -/
theorem coverDeg_le_iff_exists_isClosed_refinement {α : Finset (Set X)}
    (hαo : ∀ U ∈ α, IsOpen U) (hαc : (⋃ U ∈ α, U) = univ) {n : ℕ} :
    coverDeg α ≤ n ↔
      ∃ β : Finset (Set X), (∀ F ∈ β, IsClosed F) ∧ (⋃ F ∈ β, F) = univ ∧
        Refines β α ∧ coverOrd β ≤ n := by
  classical
  rw [coverDeg_le_iff hαo hαc]; refine ⟨?_, ?_⟩
  · rintro ⟨𝒱, h𝒱o, h𝒱c, h𝒱ref, h𝒱ord⟩
    let e := 𝒱.equivFin; let W : Fin 𝒱.card → Set X := fun i ↦ (e.symm i).val
    have hWc : (⋃ i, W i) = univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp (h𝒱c ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨e ⟨V, hV⟩, by simpa [W] using hxV⟩
    obtain ⟨V, _, -, hVc, -, hVcl⟩ := exists_pointFinite_open_closure_subset
      (fun i ↦ h𝒱o _ (e.symm i).property) (pointFinite_of_finite W) hWc
    let β : Finset (Set X) := Finset.univ.image fun i ↦ closure (V i)
    refine ⟨β, fun F hF ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF; exact isClosed_closure,
      eq_univ_of_forall fun x ↦ by
        obtain ⟨i, hxi⟩ := mem_iUnion.mp (hVc ▸ mem_univ x)
        exact mem_iUnion₂.mpr ⟨closure (V i), Finset.mem_image_of_mem _ (Finset.mem_univ i),
          subset_closure hxi⟩,
      fun F hF ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
        obtain ⟨U, hU, hWU⟩ := h𝒱ref (W i) (e.symm i).property; exact ⟨U, hU, (hVcl i).trans hWU⟩,
      coverOrd_le_iff.mpr fun x ↦ ?_⟩
    have hsub : {F : Set X | F ∈ β ∧ x ∈ F} ⊆
        (fun i ↦ closure (V i)) '' {i : Fin 𝒱.card | x ∈ W i} := by
      rintro F ⟨hF, hxF⟩; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF; exact ⟨i, hVcl i hxF, rfl⟩
    exact (Set.ncard_le_ncard hsub ((toFinite _).image _)).trans ((Set.ncard_image_le
      (toFinite _)).trans ((finset_ncard_equivFin 𝒱 x).trans_le (coverOrd_le_iff.mp h𝒱ord x)))
  · rintro ⟨β, hβc, hβcov, hβref, hβord⟩
    let e := β.equivFin; let C : Fin β.card → Set X := fun i ↦ (e.symm i).val
    choose U hUα hCU using fun i : Fin β.card ↦ hβref (C i) (e.symm i).property
    obtain ⟨V, hVo, hCV, hVcl, -, hVcard⟩ := exists_open_swelling_of_isClosed
      (fun i ↦ hβc _ (e.symm i).property) (fun i ↦ hαo _ (hUα i)) hCU
      (fun x ↦ (finset_ncard_equivFin β x).trans_le (coverOrd_le_iff.mp hβord x))
    let 𝒱 : Finset (Set X) := Finset.univ.image V
    refine ⟨𝒱, fun W hW ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW; exact hVo i,
      eq_univ_of_forall fun x ↦ by
        obtain ⟨F, hF, hxF⟩ := mem_iUnion₂.mp (hβcov ▸ mem_univ x)
        exact mem_iUnion₂.mpr ⟨V (e ⟨F, hF⟩), Finset.mem_image_of_mem V (Finset.mem_univ _),
          hCV _ (by simpa [C] using hxF)⟩,
      fun W hW ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
        exact ⟨U i, hUα i, subset_closure.trans (hVcl i)⟩,
      coverOrd_le_iff.mpr fun x ↦ ?_⟩
    have hsub : {W : Set X | W ∈ 𝒱 ∧ x ∈ W} ⊆ V '' {i : Fin β.card | x ∈ V i} := by
      rintro W ⟨hW, hxW⟩; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW; exact ⟨i, hxW, rfl⟩
    exact (Set.ncard_le_ncard hsub ((toFinite _).image V)).trans
      ((Set.ncard_image_le (toFinite _)).trans (hVcard x))

/-- **Closed-cover characterization of cover degree** on normal spaces. -/
theorem coverDeg_eq_sInf_isClosed {α : Finset (Set X)} (hαo : ∀ U ∈ α, IsOpen U)
    (hαc : (⋃ U ∈ α, U) = univ) :
    coverDeg α = sInf {n : ℕ | ∃ β : Finset (Set X), (∀ F ∈ β, IsClosed F) ∧
      (⋃ F ∈ β, F) = univ ∧ Refines β α ∧ coverOrd β ≤ n} := by
  let S : Set ℕ := {n : ℕ | ∃ β : Finset (Set X), (∀ F ∈ β, IsClosed F) ∧
    (⋃ F ∈ β, F) = univ ∧ Refines β α ∧ coverOrd β ≤ n}
  have hmem : coverDeg α ∈ S := (coverDeg_le_iff_exists_isClosed_refinement hαo hαc).mp le_rfl
  exact le_antisymm ((coverDeg_le_iff_exists_isClosed_refinement hαo hαc).mpr
    (Nat.sInf_mem ⟨coverDeg α, hmem⟩)) (Nat.sInf_le hmem)

/-- Every finite open cover of a normal space admits a finite closed refinement achieving
`coverDeg α`. -/
theorem exists_isClosed_refinement_coverOrd_eq_coverDeg {α : Finset (Set X)}
    (hαo : ∀ U ∈ α, IsOpen U) (hαc : (⋃ U ∈ α, U) = univ) :
    ∃ β : Finset (Set X), (∀ F ∈ β, IsClosed F) ∧ (⋃ F ∈ β, F) = univ ∧
      Refines β α ∧ coverOrd β = coverDeg α :=
  let ⟨β, h1, h2, h3, h4⟩ := (coverDeg_le_iff_exists_isClosed_refinement hαo hαc).mp le_rfl
  ⟨β, h1, h2, h3, le_antisymm h4
    ((coverDeg_le_iff_exists_isClosed_refinement hαo hαc).mpr ⟨β, h1, h2, h3, le_rfl⟩)⟩
end ClosedCoverCharacterization
end TopologicalSpace

/-! ### Section 3: Compatible Maps and Simplicial Nerve Polyhedra -/

namespace TopologicalSpace
section CoverCompatible

/-- A map $f : X \to P$ is *$\alpha$-compatible* if $P$ admits a finite open cover whose preimage
under $f$ refines $\alpha$. -/
def IsCoverCompatible {X P : Type*} [TopologicalSpace P] (α : Finset (Set X))
    (f : X → P) : Prop :=
  ∃ β : Finset (Set P), (∀ V ∈ β, IsOpen V) ∧ (⋃ V ∈ β, V) = univ ∧
    ∀ V ∈ β, ∃ U ∈ α, f ⁻¹' V ⊆ U

theorem isCoverCompatible_def {X P : Type*} [TopologicalSpace P] (α : Finset (Set X)) (f : X → P) :
    IsCoverCompatible α f = (∃ β : Finset (Set P), (∀ V ∈ β, IsOpen V) ∧ (⋃ V ∈ β, V) = univ ∧
      ∀ V ∈ β, ∃ U ∈ α, f ⁻¹' V ⊆ U) := rfl

theorem isCoverCompatible_iff {X P : Type*} [TopologicalSpace P] {α : Finset (Set X)}
    {f : X → P} :
    IsCoverCompatible α f ↔ ∃ β : Finset (Set P), (∀ V ∈ β, IsOpen V) ∧ (⋃ V ∈ β, V) = univ ∧
      ∀ V ∈ β, ∃ U ∈ α, f ⁻¹' V ⊆ U := Iff.rfl

/-- Reformulation of `IsCoverCompatible` via `Refines` and `coverPreimage`. -/
theorem isCoverCompatible_iff_refines_coverPreimage {X P : Type*} [TopologicalSpace P]
    {α : Finset (Set X)} {f : X → P} :
    IsCoverCompatible α f ↔ ∃ β : Finset (Set P), (∀ V ∈ β, IsOpen V) ∧ (⋃ V ∈ β, V) = univ ∧
      Refines (coverPreimage f β) α :=
  exists_congr fun β ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h U hU ↦ by obtain ⟨V, hV, rfl⟩ := mem_coverPreimage_iff.mp hU; exact h V hV,
      fun h V hV ↦ h (f ⁻¹' V) (mem_coverPreimage_iff.mpr ⟨V, hV, rfl⟩)⟩

/-- Compatibility passes to coarser covers. -/
theorem IsCoverCompatible.of_refines {X P : Type*} [TopologicalSpace P]
    {α₁ α₂ : Finset (Set X)} {f : X → P} (hf : IsCoverCompatible α₁ f) (href : Refines α₁ α₂) :
    IsCoverCompatible α₂ f :=
  let ⟨β, hβo, hβc, hβref⟩ := hf
  ⟨β, hβo, hβc, fun V hV ↦ let ⟨U₁, hU₁, h1⟩ := hβref V hV; let ⟨U₂, hU₂, h2⟩ := href U₁ hU₁
    ⟨U₂, hU₂, h1.trans h2⟩⟩

/-- Pairing an $\alpha$-compatible map and a $\gamma$-compatible map is
$(\alpha \vee \gamma)$-compatible. -/
theorem IsCoverCompatible.prod {X P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {α γ : Finset (Set X)} {f : X → P} {g : X → Q}
    (hf : IsCoverCompatible α f) (hg : IsCoverCompatible γ g) :
    IsCoverCompatible (coverJoin α γ) (fun x ↦ (f x, g x)) := by
  classical
  obtain ⟨β₁, hβ₁o, hβ₁c, hβ₁ref⟩ := hf; obtain ⟨β₂, hβ₂o, hβ₂c, hβ₂ref⟩ := hg
  refine ⟨(β₁ ×ˢ β₂).image fun p ↦ p.1 ×ˢ p.2, fun W hW ↦ by
      obtain ⟨⟨V₁, V₂⟩, hV, rfl⟩ := Finset.mem_image.mp hW
      exact (hβ₁o V₁ (Finset.mem_product.mp hV).1).prod (hβ₂o V₂ (Finset.mem_product.mp hV).2),
    eq_univ_of_forall fun ⟨p, q⟩ ↦ by
      obtain ⟨V₁, hV₁, hp⟩ := mem_iUnion₂.mp (hβ₁c ▸ mem_univ p)
      obtain ⟨V₂, hV₂, hq⟩ := mem_iUnion₂.mp (hβ₂c ▸ mem_univ q)
      exact mem_iUnion₂.mpr ⟨V₁ ×ˢ V₂, Finset.mem_image.mpr
        ⟨(V₁, V₂), Finset.mem_product.mpr ⟨hV₁, hV₂⟩, rfl⟩, hp, hq⟩, fun W hW ↦ by
      obtain ⟨⟨V₁, V₂⟩, hV, rfl⟩ := Finset.mem_image.mp hW
      obtain ⟨U₁, hU₁, h1⟩ := hβ₁ref V₁ (Finset.mem_product.mp hV).1
      obtain ⟨U₂, hU₂, h2⟩ := hβ₂ref V₂ (Finset.mem_product.mp hV).2
      exact ⟨U₁ ∩ U₂, mem_coverJoin_iff.mpr ⟨U₁, hU₁, U₂, hU₂, rfl⟩,
        fun _ ⟨hx1, hx2⟩ ↦ ⟨h1 hx1, h2 hx2⟩⟩⟩

/-- On a compact space $X$ and Hausdorff space $P$, a continuous map $f : X \to P$ is compatible
with a finite open family $\alpha$ iff every point fiber $f^{-1}(\{p\})$ lies in some member of
$\alpha$. -/
theorem isCoverCompatible_iff_forall_preimage_subset {X P : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace P] [T2Space P] {α : Finset (Set X)}
    (hαo : ∀ U ∈ α, IsOpen U) {f : X → P} (hf : Continuous f) :
    IsCoverCompatible α f ↔ ∀ p : P, ∃ U ∈ α, f ⁻¹' {p} ⊆ U := by
  classical
  refine ⟨fun ⟨β, _, hβc, hβref⟩ p ↦ ?_, fun hfib ↦ ⟨α.image fun U ↦ (f '' Uᶜ)ᶜ, ?_, ?_, ?_⟩⟩
  · obtain ⟨V, hV, hpV⟩ := mem_iUnion₂.mp (hβc ▸ mem_univ p); obtain ⟨U, hU, hVU⟩ := hβref V hV
    exact ⟨U, hU, fun x hx ↦ hVU (show f x ∈ V from hx.symm ▸ hpV)⟩
  · intro V hV; obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hV
    exact ((hαo U hU).isClosed_compl.isCompact.image hf).isClosed.isOpen_compl
  · refine eq_univ_of_forall fun p ↦ let ⟨U, hU, hfp⟩ := hfib p
    mem_iUnion₂.mpr ⟨(f '' Uᶜ)ᶜ, Finset.mem_image_of_mem _ hU, fun ⟨_, hxUc, hfx⟩ ↦ hxUc (hfp hfx)⟩
  · intro V hV; obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hV
    exact ⟨U, hU, fun x hx ↦ by by_contra hxU; exact hx ⟨x, hxU, rfl⟩⟩
end CoverCompatible
end TopologicalSpace
namespace EuclideanSpace
section SimplexSkeleton

/-- The $l$-skeleton of the standard $(r - 1)$-simplex in `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def simplexSkeleton (r l : ℕ) : Set (EuclideanSpace ℝ (Fin r)) :=
  ⋃ (s : Finset (Fin r)) (_ : s.card ≤ l + 1),
    convexHull ℝ ((fun i : Fin r ↦ EuclideanSpace.single i (1 : ℝ)) '' (s : Set (Fin r)))

theorem simplexSkeleton_def (r l : ℕ) :
    simplexSkeleton r l = ⋃ (s : Finset (Fin r)) (_ : s.card ≤ l + 1),
      convexHull ℝ ((fun i : Fin r ↦ EuclideanSpace.single i (1 : ℝ)) '' (s : Set (Fin r))) := rfl

private noncomputable abbrev stdFace (r : ℕ) (s : Finset (Fin r)) :
    Set (EuclideanSpace ℝ (Fin r)) :=
  convexHull ℝ ((fun i : Fin r ↦ EuclideanSpace.single i (1 : ℝ)) '' (s : Set (Fin r)))

private lemma isCompact_stdFace (r : ℕ) (s : Finset (Fin r)) : IsCompact (stdFace r s) :=
  (s.finite_toSet.image _).isCompact_convexHull ℝ

private lemma stdFace_coords {r : ℕ} {s : Finset (Fin r)} {y : EuclideanSpace ℝ (Fin r)}
    (hy : y ∈ stdFace r s) :
    (∀ i : Fin r, 0 ≤ y i) ∧ (∑ i : Fin r, y i = 1) ∧ ∀ i : Fin r, i ∉ s → y i = 0 := by
  let C : Set (EuclideanSpace ℝ (Fin r)) :=
    {z | (∀ i : Fin r, 0 ≤ z i) ∧ (∑ i : Fin r, z i = 1) ∧ ∀ i : Fin r, i ∉ s → z i = 0}
  have hC_conv : Convex ℝ C := fun x hx z hz a b ha hb hab ↦
    ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hz.1 i)), by
      calc ∑ i : Fin r, (a • x + b • z) i
          = a * ∑ i : Fin r, x i + b * ∑ i : Fin r, z i := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum]
        _ = 1 := by rw [hx.2.1, hz.2.1]; linarith,
      fun i hi ↦ by simp [PiLp.add_apply, PiLp.smul_apply, hx.2.2 i hi, hz.2.2 i hi]⟩
  have hsub : ((fun i : Fin r ↦ EuclideanSpace.single i (1 : ℝ)) '' (s : Set (Fin r))) ⊆ C := by
    rintro _ ⟨i₀, hi₀, rfl⟩; refine ⟨fun i ↦ ?_, ?_, fun i hi ↦ ?_⟩
    · change 0 ≤ (Pi.single i₀ (1 : ℝ) : Fin r → ℝ) i; by_cases h : i = i₀ <;> simp [h]
    · change ∑ i : Fin r, (Pi.single i₀ (1 : ℝ) : Fin r → ℝ) i = 1; simp [Pi.single_apply]
    · change (Pi.single i₀ (1 : ℝ) : Fin r → ℝ) i = 0
      have hne : i ≠ i₀ := fun h ↦ hi (h ▸ hi₀); simp [hne]
  exact convexHull_min hsub hC_conv hy

/-- Every `EuclideanSpace.simplexSkeleton r l` is compact. -/
theorem isCompact_simplexSkeleton (r l : ℕ) : IsCompact (simplexSkeleton r l) :=
  isCompact_iUnion fun s ↦ isCompact_iUnion fun _ ↦ isCompact_stdFace r s

private lemma exists_isClosedEmbedding_unitCube_of_stdFace {r l : ℕ} {s : Finset (Fin r)}
    (hs : s.card ≤ l + 1) :
    ∃ (m : ℕ) (_ : m ≤ l) (π : stdFace r s → Icc (0 : Fin m → ℝ) 1), IsClosedEmbedding π := by
  have : CompactSpace (stdFace r s) := isCompact_iff_compactSpace.mp (isCompact_stdFace r s)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have hemp : IsEmpty (stdFace r ∅) := ⟨fun y ↦ by simpa [stdFace] using y.property⟩
    exact ⟨0, Nat.zero_le l, hemp.elim,
      continuous_of_discreteTopology.isClosedEmbedding fun x ↦ hemp.elim x⟩
  · let m : ℕ := s.card - 1; have hcard : s.card = m + 1 := (Nat.sub_add_cancel hne.card_pos).symm
    let e : Fin (m + 1) ≃ s := (s.equivFin.trans (finCongr hcard)).symm
    let π : stdFace r s → Icc (0 : Fin m → ℝ) 1 := fun y ↦
      ⟨fun j ↦ y.val (e j.succ).val, fun j ↦ (stdFace_coords y.property).1 _, fun j ↦
        (Finset.single_le_sum (fun i _ ↦ (stdFace_coords y.property).1 i)
          (Finset.mem_univ (e j.succ).val)).trans_eq (stdFace_coords y.property).2.1⟩
    have hπ_cont : Continuous π := (continuous_pi fun j ↦
      (PiLp.continuous_apply 2 _ (e j.succ).val).comp continuous_subtypeVal).subtype_mk _
    have hπ_inj : Injective π := fun y₁ y₂ heq ↦ Subtype.ext <| PiLp.ext fun i ↦ by
      have hcoord : ∀ j : Fin m, y₁.val (e j.succ).val = y₂.val (e j.succ).val := fun j ↦
        congr_fun (congr_arg Subtype.val heq) j
      by_cases hi : i ∈ s
      · rw [← show (e (e.symm ⟨i, hi⟩)).val = i by simp]
        cases k : e.symm ⟨i, hi⟩ using Fin.cases with
        | succ j => exact hcoord j
        | zero =>
          have hsum (y : stdFace r s) : ∑ t : Fin (m + 1), y.val (e t).val = 1 :=
            calc ∑ t : Fin (m + 1), y.val (e t).val
                = ∑ a : s, y.val a.val := Fintype.sum_equiv e _ (fun a ↦ y.val a.val) fun _ ↦ rfl
              _ = ∑ a ∈ s, y.val a := Finset.sum_coe_sort s fun a ↦ y.val a
              _ = ∑ a : Fin r, y.val a := Finset.sum_subset (Finset.subset_univ s)
                  fun a _ ha ↦ (stdFace_coords y.property).2.2 a ha
              _ = 1 := (stdFace_coords y.property).2.1
          have h1 := hsum y₁; have h2 := hsum y₂; rw [Fin.sum_univ_succ] at h1 h2
          have htail : ∑ j : Fin m, y₁.val (e j.succ).val = ∑ j : Fin m, y₂.val (e j.succ).val :=
            Finset.sum_congr rfl fun j _ ↦ hcoord j
          linarith
      · rw [(stdFace_coords y₁.property).2.2 i hi, (stdFace_coords y₂.property).2.2 i hi]
    exact ⟨m, by omega, π, hπ_cont.isClosedEmbedding hπ_inj⟩

private noncomputable def unitCubeProdHomeomorph (m₁ m₂ : ℕ) :
    (Icc (0 : Fin m₁ → ℝ) 1 × Icc (0 : Fin m₂ → ℝ) 1) ≃ₜ Icc (0 : Fin (m₁ + m₂) → ℝ) 1 where
  toFun p := ⟨Fin.append p.1.val p.2.val,
    fun i ↦ Fin.addCases (fun j ↦ by simpa using p.1.property.1 j)
        (fun j ↦ by simpa using p.2.property.1 j) i,
    fun i ↦ Fin.addCases (fun j ↦ by simpa using p.1.property.2 j)
        (fun j ↦ by simpa using p.2.property.2 j) i⟩
  invFun z := (⟨fun j ↦ z.val (Fin.castAdd m₂ j), fun j ↦ z.property.1 _, fun j ↦ z.property.2 _⟩,
    ⟨fun j ↦ z.val (Fin.natAdd m₁ j), fun j ↦ z.property.1 _, fun j ↦ z.property.2 _⟩)
  left_inv p := Prod.ext (Subtype.ext (funext fun j ↦ Fin.append_left p.1.val p.2.val j))
    (Subtype.ext (funext fun j ↦ Fin.append_right p.1.val p.2.val j))
  right_inv z := Subtype.ext <| funext fun i ↦ Fin.addCases
    (fun j ↦ Fin.append_left _ _ j) (fun j ↦ Fin.append_right _ _ j) i
  continuous_toFun := (continuous_pi fun i ↦ Fin.addCases
    (fun j ↦ ((continuous_apply j).comp (continuous_subtypeVal.comp continuous_fst)).congr
      fun p ↦ (Fin.append_left p.1.val p.2.val j).symm)
    (fun j ↦ ((continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd)).congr
      fun p ↦ (Fin.append_right p.1.val p.2.val j).symm) i).subtype_mk _
  continuous_invFun :=
    have hc : Continuous (Subtype.val : Icc (0 : Fin (m₁ + m₂) → ℝ) 1 → _) := continuous_subtypeVal
    Continuous.prodMk
      ((continuous_pi fun j ↦ (continuous_apply (Fin.castAdd m₂ j)).comp hc).subtype_mk _)
      ((continuous_pi fun j ↦ (continuous_apply (Fin.natAdd m₁ j)).comp hc).subtype_mk _)

/-- `EuclideanSpace.simplexSkeleton r l` has Lebesgue covering dimension at most $l$. -/
theorem hasCoveringDimLE_simplexSkeleton (r l : ℕ) : HasCoveringDimLE (simplexSkeleton r l) l := by
  let ι := {s : Finset (Fin r) // s.card ≤ l + 1}
  let F : ι → Set (simplexSkeleton r l) := fun s ↦ Subtype.val ⁻¹' stdFace r s.val
  refine hasCoveringDimLE_of_finite_closed_cover (F := F)
    (fun s ↦ (isCompact_stdFace r s.val).isClosed.preimage continuous_subtypeVal)
    (eq_univ_of_forall fun y ↦ by
      obtain ⟨s, hs, hys⟩ :=
          mem_iUnion₂.mp y.property; exact mem_iUnion.mpr ⟨⟨s, hs⟩, hys⟩) fun s ↦ ?_
  have hsub : stdFace r s.val ⊆ simplexSkeleton r l :=
      fun z hz ↦ mem_iUnion₂.mpr ⟨s.val, s.property, hz⟩
  obtain ⟨m, hml, π, hπ⟩ := exists_isClosedEmbedding_unitCube_of_stdFace s.property
  exact ((Set.subtypePreimageHomeomorph hsub).hasCoveringDimLE l).mpr
    ((hπ.hasCoveringDimLE (hasCoveringDimLE_unitCube_pi m)).mono hml)

/-- The product of an $l_1$-skeleton and an $l_2$-skeleton has covering dimension at most
$l_1 + l_2$. -/
theorem hasCoveringDimLE_simplexSkeleton_prod (r₁ l₁ r₂ l₂ : ℕ) :
    HasCoveringDimLE (simplexSkeleton r₁ l₁ × simplexSkeleton r₂ l₂) (l₁ + l₂) := by
  let ι := {s : Finset (Fin r₁) // s.card ≤ l₁ + 1} × {t : Finset (Fin r₂) // t.card ≤ l₂ + 1}
  let F : ι → Set (simplexSkeleton r₁ l₁ × simplexSkeleton r₂ l₂) := fun st ↦
    (Subtype.val ⁻¹' stdFace r₁ st.1.val) ×ˢ (Subtype.val ⁻¹' stdFace r₂ st.2.val)
  refine hasCoveringDimLE_of_finite_closed_cover (F := F)
    (fun st ↦ ((isCompact_stdFace r₁ st.1.val).isClosed.preimage continuous_subtypeVal).prod
      ((isCompact_stdFace r₂ st.2.val).isClosed.preimage continuous_subtypeVal))
    (eq_univ_of_forall fun p ↦ by
      obtain ⟨s, hs, hp1⟩ := mem_iUnion₂.mp p.1.property; obtain ⟨t, ht, hp2⟩ :=
          mem_iUnion₂.mp p.2.property
      exact mem_iUnion.mpr ⟨(⟨s, hs⟩, ⟨t, ht⟩), hp1, hp2⟩) fun st ↦ ?_
  have hsub₁ : stdFace r₁ st.1.val ⊆ simplexSkeleton r₁ l₁ :=
    fun z hz ↦ mem_iUnion₂.mpr ⟨st.1.val, st.1.property, hz⟩
  have hsub₂ : stdFace r₂ st.2.val ⊆ simplexSkeleton r₂ l₂ :=
    fun z hz ↦ mem_iUnion₂.mpr ⟨st.2.val, st.2.property, hz⟩
  let e_prod : F st ≃ₜ (stdFace r₁ st.1.val × stdFace r₂ st.2.val) :=
      (Homeomorph.Set.prod _ _).trans
    ((Set.subtypePreimageHomeomorph hsub₁).prodCongr (Set.subtypePreimageHomeomorph hsub₂))
  obtain ⟨m₁, hm₁, π₁, hπ₁⟩ := exists_isClosedEmbedding_unitCube_of_stdFace st.1.property
  obtain ⟨m₂, hm₂, π₂, hπ₂⟩ := exists_isClosedEmbedding_unitCube_of_stdFace st.2.property
  have hemb : IsClosedEmbedding ((unitCubeProdHomeomorph m₁ m₂) ∘ Prod.map π₁ π₂) :=
    (unitCubeProdHomeomorph m₁ m₂).isClosedEmbedding.comp (hπ₁.prodMap hπ₂)
  exact (e_prod.hasCoveringDimLE (l₁ + l₂)).mpr
    ((hemb.hasCoveringDimLE (hasCoveringDimLE_unitCube_pi (m₁ + m₂))).mono (Nat.add_le_add hm₁ hm₂))

private lemma exists_pos_coord_of_mem_simplexSkeleton {r l : ℕ} {y : EuclideanSpace ℝ (Fin r)}
    (hy : y ∈ simplexSkeleton r l) : ∃ i : Fin r, 0 < y i := by
  obtain ⟨s, _, hys⟩ := mem_iUnion₂.mp hy; have ⟨hnn, hsum, _⟩ := stdFace_coords hys
  by_contra hnot; push Not at hnot
  have h0 : ∑ i : Fin r, y i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnot i) (hnn i)
  linarith
end SimplexSkeleton
end EuclideanSpace

namespace TopologicalSpace
section CompatibleNerveCharacterization
private lemma exists_nerveMap_simplexSkeleton {X : Type*} [PseudoMetricSpace X]
    {α : Finset (Set X)} (hαo : ∀ U ∈ α, IsOpen U) (hαc : (⋃ U ∈ α, U) = univ)
    {l : ℕ} (hdeg : coverDeg α ≤ l) :
    ∃ (r : ℕ) (f : X → EuclideanSpace.simplexSkeleton r l),
      Continuous f ∧ ∀ i : Fin r, ∃ U ∈ α, {x : X | 0 < (f x).val i} ⊆ U := by
  classical
  obtain ⟨𝒱, h𝒱o, h𝒱c, h𝒱ref, h𝒱ord⟩ := (coverDeg_le_iff hαo hαc).mp hdeg
  let r : ℕ := 𝒱.card; let e := 𝒱.equivFin; let V : Fin r → Set X := fun i ↦ (e.symm i).val
  have hVo : ∀ i, IsOpen (V i) := fun i ↦ h𝒱o _ (e.symm i).property
  have hVc : (⋃ i, V i) = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp (h𝒱c ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨e ⟨W, hW⟩, by simpa [V] using hxW⟩
  let p : Fin r → EuclideanSpace ℝ (Fin r) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hmem : ∀ x : X, Metric.openCoverNerveMap V p x ∈ EuclideanSpace.simplexSkeleton r l := by
    intro x; let sx : Finset (Fin r) := Finset.univ.filter fun i ↦ x ∈ V i
    have hsx_coe : (sx : Set (Fin r)) = {i : Fin r | x ∈ V i} := by ext i; simp [sx]
    have hsx_card : sx.card ≤ l + 1 := by
      rw [← Set.ncard_coe_finset, hsx_coe, finset_ncard_equivFin 𝒱 x]
      exact coverOrd_le_iff.mp h𝒱ord x
    exact mem_iUnion₂.mpr ⟨sx, hsx_card,
      hsx_coe ▸ Metric.openCoverNerveMap_mem_convexHull hVo hVc p x⟩
  let f : X → EuclideanSpace.simplexSkeleton r l := fun x ↦ ⟨Metric.openCoverNerveMap V p x, hmem x⟩
  have hf_coord : ∀ x i, (f x).val i = Metric.openCoverPartition V i x := fun x i ↦ by
    have hsum : (f x).val i =
        ∑ j : Fin r, Metric.openCoverPartition V j x * (Pi.single j (1 : ℝ) : Fin r → ℝ) i := by
      simp [f, p, Metric.openCoverNerveMap_apply]
    rw [hsum]; simp [Pi.single_apply]
  refine ⟨r, f, (Metric.continuous_openCoverNerveMap hVo hVc p).subtype_mk hmem, fun i ↦ ?_⟩
  obtain ⟨U, hU, hVU⟩ := h𝒱ref (V i) (e.symm i).property
  exact ⟨U, hU, fun x hx ↦ hVU ((Metric.openCoverPartition_pos_iff hVo hVc).mp (hf_coord x i ▸ hx))⟩

private lemma isCoverCompatible_of_nerveMap {X : Type*} {r l : ℕ} {α : Finset (Set X)}
    {f : X → EuclideanSpace.simplexSkeleton r l}
    (hsub : ∀ i : Fin r, ∃ U ∈ α, {x : X | 0 < (f x).val i} ⊆ U) : IsCoverCompatible α f := by
  classical
  refine ⟨Finset.univ.image fun i : Fin r ↦ {y : EuclideanSpace.simplexSkeleton r l | 0 < y.val i},
    fun W hW ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
      exact isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal),
    eq_univ_of_forall fun y ↦ by
      obtain ⟨i, hi⟩ := EuclideanSpace.exists_pos_coord_of_mem_simplexSkeleton y.property
      exact mem_iUnion₂.mpr ⟨{z | 0 < z.val i}, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩,
    fun W hW ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW; exact hsub i⟩

private lemma coverDeg_le_of_isCoverCompatible {X P : Type*} [TopologicalSpace X]
    [TopologicalSpace P] {α : Finset (Set X)} {l : ℕ} (hP : HasCoveringDimLE P l)
    {f : X → P} (hf : Continuous f) (hcomp : IsCoverCompatible α f) : coverDeg α ≤ l := by
  obtain ⟨β, hβo, hβc, hβref⟩ := isCoverCompatible_iff_refines_coverPreimage.mp hcomp
  exact (coverDeg_mono_refinement (isOpen_mem_coverPreimage hf hβo)
    (biUnion_coverPreimage_eq_univ hβc) hβref).trans
    ((coverDeg_coverPreimage_le hf hβo hβc).trans (coverDeg_le_of_hasCoveringDimLE hP hβo hβc))

/-- **Compatible-map characterization of `coverDeg`** (`HasCoveringDimLE` form). -/
theorem coverDeg_le_iff_exists_compactMetric_isCoverCompatible {X : Type*} [PseudoMetricSpace X]
    {α : Finset (Set X)} (hαo : ∀ U ∈ α, IsOpen U) (hαc : (⋃ U ∈ α, U) = univ) {l : ℕ} :
    coverDeg α ≤ l ↔
      ∃ (P : Type) (_ : MetricSpace P) (_ : CompactSpace P),
        HasCoveringDimLE P l ∧ ∃ f : X → P, Continuous f ∧ IsCoverCompatible α f := by
  refine ⟨fun hdeg ↦ ?_, fun ⟨P, _, _, hP, f, hf_cont, hf_comp⟩ ↦
    coverDeg_le_of_isCoverCompatible hP hf_cont hf_comp⟩
  obtain ⟨r, f, hf_cont, hf_sub⟩ := exists_nerveMap_simplexSkeleton hαo hαc hdeg
  have : CompactSpace (EuclideanSpace.simplexSkeleton r l) :=
    isCompact_iff_compactSpace.mp (EuclideanSpace.isCompact_simplexSkeleton r l)
  exact ⟨EuclideanSpace.simplexSkeleton r l, inferInstance, inferInstance,
    EuclideanSpace.hasCoveringDimLE_simplexSkeleton r l, f, hf_cont,
    isCoverCompatible_of_nerveMap hf_sub⟩

/-- **Exact-dimension compatible-map characterization of `coverDeg`** on nonempty pseudometric
spaces. -/
theorem coverDeg_le_iff_exists_compactMetric_coveringDim_eq {X : Type*} [PseudoMetricSpace X]
    [Nonempty X] {α : Finset (Set X)} (hαo : ∀ U ∈ α, IsOpen U) (hαc : (⋃ U ∈ α, U) = univ)
    {l : ℕ} :
    coverDeg α ≤ l ↔
      ∃ (P : Type) (_ : MetricSpace P) (_ : CompactSpace P),
        coveringDim P = l ∧ ∃ f : X → P, Continuous f ∧ IsCoverCompatible α f := by
  classical
  refine ⟨fun hdeg ↦ ?_, fun ⟨P, _, _, hdimP, f, hf_cont, hf_comp⟩ ↦
    coverDeg_le_of_isCoverCompatible (coveringDim_le_iff.mp hdimP.le) hf_cont hf_comp⟩
  obtain ⟨r, f₀, hf₀_cont, hf₀_sub⟩ := exists_nerveMap_simplexSkeleton hαo hαc hdeg
  let E := EuclideanSpace ℝ (Fin (r + (l + 1)))
  let ι₁ : EuclideanSpace ℝ (Fin r) → E :=
    fun y ↦ WithLp.toLp 2 (Fin.append (WithLp.ofLp y) fun _ : Fin (l + 1) ↦ (0 : ℝ))
  let ι₂ : (Fin l → ℝ) → E :=
    fun z ↦ WithLp.toLp 2 (Fin.append (fun _ : Fin r ↦ (0 : ℝ)) (Fin.cons (1 : ℝ) z))
  have hι₁_cont : Continuous ι₁ := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    Fin.addCases (fun j ↦ (PiLp.continuous_apply 2 _ j).congr fun y ↦ (Fin.append_left _ _ j).symm)
      (fun j ↦ continuous_const.congr fun y ↦ (Fin.append_right _ _ j).symm) i
  have hι₂_cont : Continuous ι₂ := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    Fin.addCases (fun j ↦ continuous_const.congr fun z ↦ (Fin.append_left _ _ j).symm)
      (fun j ↦ Fin.cases
        ((continuous_const (y := (1 : ℝ))).congr fun z ↦ by simp [Fin.append_right])
        (fun k ↦ (continuous_apply k).congr fun z ↦ by simp [Fin.append_right]) j) i
  have hι₁_inj : Injective ι₁ := fun y₁ y₂ h ↦ PiLp.ext fun j ↦ by
    simpa [ι₁, Fin.append_left] using congr_fun (congr_arg WithLp.ofLp h) (Fin.castAdd (l + 1) j)
  have hι₂_inj : Injective ι₂ := fun z₁ z₂ h ↦ funext fun k ↦ by
    simpa [ι₂, Fin.append_right] using congr_fun (congr_arg WithLp.ofLp h) (Fin.natAdd r k.succ)
  let A : Set E := ι₁ '' EuclideanSpace.simplexSkeleton r l
  let B : Set E := ι₂ '' Icc (0 : Fin l → ℝ) 1; let P : Set E := A ∪ B
  have hA_comp : IsCompact A := (EuclideanSpace.isCompact_simplexSkeleton r l).image hι₁_cont
  have hB_comp : IsCompact B := isCompact_Icc.image hι₂_cont
  have : CompactSpace P := isCompact_iff_compactSpace.mp (hA_comp.union hB_comp)
  have : CompactSpace (EuclideanSpace.simplexSkeleton r l) :=
    isCompact_iff_compactSpace.mp (EuclideanSpace.isCompact_simplexSkeleton r l)
  have : CompactSpace (Icc (0 : Fin l → ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let eA : EuclideanSpace.simplexSkeleton r l ≃ₜ A :=
    ((hι₁_cont.comp continuous_subtypeVal).subtype_mk
      fun y ↦ ⟨y.val, y.property, rfl⟩).homeoOfEquivCompactToT2 (f := Equiv.ofBijective
        (fun y : EuclideanSpace.simplexSkeleton r l ↦ ⟨ι₁ y.val, y.val, y.property, rfl⟩)
        ⟨fun _ _ h ↦ Subtype.ext (hι₁_inj (congr_arg Subtype.val h)),
          fun ⟨_, y, hy, rfl⟩ ↦ ⟨⟨y, hy⟩, rfl⟩⟩)
  let eB : Icc (0 : Fin l → ℝ) 1 ≃ₜ B :=
    ((hι₂_cont.comp continuous_subtypeVal).subtype_mk
      fun z ↦ ⟨z.val, z.property, rfl⟩).homeoOfEquivCompactToT2 (f := Equiv.ofBijective
        (fun z : Icc (0 : Fin l → ℝ) 1 ↦ ⟨ι₂ z.val, z.val, z.property, rfl⟩)
        ⟨fun _ _ h ↦ Subtype.ext (hι₂_inj (congr_arg Subtype.val h)),
          fun ⟨_, z, hz, rfl⟩ ↦ ⟨⟨z, hz⟩, rfl⟩⟩)
  have hdimP : coveringDim P = l := by
    let F : Bool → Set P := fun b ↦ if b then Subtype.val ⁻¹' A else Subtype.val ⁻¹' B
    have hFc : ∀ b, IsClosed (F b) := fun b ↦ by
      cases b <;> [exact hB_comp.isClosed.preimage continuous_subtypeVal;
        exact hA_comp.isClosed.preimage continuous_subtypeVal]
    have hFcov : (⋃ b, F b) = univ := eq_univ_of_forall fun p ↦
      p.property.elim (fun h ↦ mem_iUnion.mpr ⟨true, h⟩) (fun h ↦ mem_iUnion.mpr ⟨false, h⟩)
    rw [coveringDim_eq_iSup_of_finite_isClosed_cover hFc hFcov, iSup_bool_eq]
    have htrue : coveringDim (F true) = coveringDim A :=
      (Set.subtypePreimageHomeomorph (subset_union_left : A ⊆ P)).coveringDim_congr
    have hfalse : coveringDim (F false) = coveringDim B :=
      (Set.subtypePreimageHomeomorph (subset_union_right : B ⊆ P)).coveringDim_congr
    rw [htrue, hfalse, ← eA.coveringDim_congr, ← eB.coveringDim_congr, coveringDim_unitCube_pi l]
    exact sup_eq_right.mpr (coveringDim_le_iff.mpr
      (EuclideanSpace.hasCoveringDimLE_simplexSkeleton r l))
  let f : X → P := fun x ↦ ⟨ι₁ (f₀ x).val, Or.inl ⟨(f₀ x).val, (f₀ x).property, rfl⟩⟩
  let U_B : Set P := {p : P | (1 / 2 : ℝ) < p.val (Fin.natAdd r 0)}
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨U₀, hU₀α, -⟩ := mem_iUnion₂.mp (hαc ▸ mem_univ x₀)
  refine ⟨P, inferInstance, inferInstance, hdimP, f,
    (hι₁_cont.comp (continuous_subtypeVal.comp hf₀_cont)).subtype_mk _,
    insert U_B (Finset.univ.image fun i : Fin r ↦ {p : P | 0 < p.val (Fin.castAdd (l + 1) i)}),
    fun W hW ↦ ?_, eq_univ_of_forall fun p ↦ ?_, fun W hW ↦ ?_⟩
  · rcases Finset.mem_insert.mp hW with rfl | hW'
    · exact isOpen_lt continuous_const
        ((PiLp.continuous_apply 2 _ (Fin.natAdd r 0)).comp continuous_subtypeVal)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW'
      exact isOpen_lt continuous_const
        ((PiLp.continuous_apply 2 _ (Fin.castAdd (l + 1) i)).comp continuous_subtypeVal)
  · rcases p.property with ⟨y, hy, hp⟩ | ⟨z, _, hp⟩
    · obtain ⟨i, hi⟩ := EuclideanSpace.exists_pos_coord_of_mem_simplexSkeleton hy
      refine mem_iUnion₂.mpr ⟨{q : P | 0 < q.val (Fin.castAdd (l + 1) i)},
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
      change 0 < p.val (Fin.castAdd (l + 1) i); rw [← hp]; simpa [ι₁, Fin.append_left] using hi
    · refine mem_iUnion₂.mpr ⟨U_B, Finset.mem_insert_self _ _, ?_⟩
      change (1 / 2 : ℝ) < p.val (Fin.natAdd r 0); rw [← hp]; simp [ι₂, Fin.append_right]; norm_num
  · rcases Finset.mem_insert.mp hW with rfl | hW'
    · refine ⟨U₀, hU₀α, fun x hx ↦ ?_⟩
      change (1 / 2 : ℝ) < (ι₁ (f₀ x).val) (Fin.natAdd r 0) at hx
      simp [ι₁, Fin.append_right] at hx; linarith
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW'; obtain ⟨U, hU, hUi⟩ := hf₀_sub i
      exact ⟨U, hU, fun x hx ↦ hUi (by
        change 0 < (ι₁ (f₀ x).val) (Fin.castAdd (l + 1) i) at hx
        simpa [ι₁, Fin.append_left] using hx)⟩

/-- Every finite open cover $\alpha$ of a nonempty pseudometric space admits an $\alpha$-compatible
continuous map into a compact metric space $P$ with $\dim(P) = \mathcal{D}(\alpha)$. -/
theorem exists_compactMetric_coveringDim_eq_coverDeg {X : Type*} [PseudoMetricSpace X]
    [Nonempty X] {α : Finset (Set X)} (hαo : ∀ U ∈ α, IsOpen U) (hαc : (⋃ U ∈ α, U) = univ) :
    ∃ (P : Type) (_ : MetricSpace P) (_ : CompactSpace P),
      coveringDim P = coverDeg α ∧ ∃ f : X → P, Continuous f ∧ IsCoverCompatible α f :=
  (coverDeg_le_iff_exists_compactMetric_coveringDim_eq hαo hαc).mp le_rfl
end CompatibleNerveCharacterization

/-! ### Section 4: Subadditivity of Cover Degree -/

section Subadditivity
variable {X : Type*} [PseudoMetricSpace X]

/-- **Subadditivity of cover degree**: $\mathcal{D}(\mathcal{U} \vee \mathcal{V}) \le
\mathcal{D}(\mathcal{U}) + \mathcal{D}(\mathcal{V})$. -/
theorem coverDeg_coverJoin_le {𝒰 𝒱 : Finset (Set X)}
    (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = univ)
    (h𝒱o : ∀ V ∈ 𝒱, IsOpen V) (h𝒱c : (⋃ V ∈ 𝒱, V) = univ) :
    coverDeg (coverJoin 𝒰 𝒱) ≤ coverDeg 𝒰 + coverDeg 𝒱 := by
  obtain ⟨r₁, f₁, hf₁_cont, hf₁_sub⟩ := exists_nerveMap_simplexSkeleton h𝒰o h𝒰c le_rfl
  obtain ⟨r₂, f₂, hf₂_cont, hf₂_sub⟩ := exists_nerveMap_simplexSkeleton h𝒱o h𝒱c le_rfl
  exact coverDeg_le_of_isCoverCompatible
    (EuclideanSpace.hasCoveringDimLE_simplexSkeleton_prod r₁ (coverDeg 𝒰) r₂ (coverDeg 𝒱))
    (hf₁_cont.prodMk hf₂_cont)
    ((isCoverCompatible_of_nerveMap hf₁_sub).prod (isCoverCompatible_of_nerveMap hf₂_sub))

/-- **Finite indexed subadditivity of cover degree**:
$\mathcal{D}(\bigvee_{i \in s} \mathcal{U}_i) \le \sum_{i \in s} \mathcal{D}(\mathcal{U}_i)$. -/
theorem coverDeg_finsetCoverJoin_le_sum {ι : Type*} (s : Finset ι) {𝒰 : ι → Finset (Set X)}
    (h𝒰o : ∀ i ∈ s, ∀ U ∈ 𝒰 i, IsOpen U) (h𝒰c : ∀ i ∈ s, (⋃ U ∈ 𝒰 i, U) = univ) :
    coverDeg (finsetCoverJoin s 𝒰) ≤ ∑ i ∈ s, coverDeg (𝒰 i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [finsetCoverJoin_insert ha, Finset.sum_insert ha]
    have ht_o : ∀ i ∈ t, ∀ U ∈ 𝒰 i, IsOpen U := fun i hi ↦ h𝒰o i (Finset.mem_insert_of_mem hi)
    have ht_c : ∀ i ∈ t, (⋃ U ∈ 𝒰 i, U) = univ := fun i hi ↦ h𝒰c i (Finset.mem_insert_of_mem hi)
    exact (coverDeg_coverJoin_le (h𝒰o a (Finset.mem_insert_self a t))
      (h𝒰c a (Finset.mem_insert_self a t)) (isOpen_mem_finsetCoverJoin ht_o)
      (biUnion_finsetCoverJoin_eq_univ ht_c)).trans (Nat.add_le_add_left (ih ht_o ht_c) _)
end Subadditivity
end TopologicalSpace

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses
/-- Exact cover-degree witness on `Bool`: the discrete two-set cover has `coverDeg = 0`. -/
theorem TopologicalSpace.coverDeg_bool_pair_eq_zero :
    TopologicalSpace.coverDeg ({({true} : Set Bool), {false}} : Finset (Set Bool)) = 0 :=
  Nat.eq_zero_of_le_zero <| TopologicalSpace.coverDeg_le_of_hasCoveringDimLE
    hasCoveringDimLE_bool_zero (fun _ _ ↦ isOpen_discrete _)
    (eq_univ_of_forall fun b ↦ by cases b <;> simp)

private lemma hasCoveringDimLE_unitInterval_one : HasCoveringDimLE unitInterval 1 := by
  let e : unitInterval ≃ₜ Icc (0 : Fin 1 → ℝ) 1 :=
    { toFun := fun x ↦ ⟨fun _ ↦ x.val, fun _ ↦ x.property.1, fun _ ↦ x.property.2⟩
      invFun := fun y ↦ ⟨y.val 0, y.property.1 0, y.property.2 0⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      continuous_toFun := (continuous_pi fun _ ↦ continuous_subtypeVal).subtype_mk _
      continuous_invFun := ((continuous_apply 0).comp continuous_subtypeVal).subtype_mk _ }
  exact (e.hasCoveringDimLE 1).mpr (hasCoveringDimLE_unitCube_pi 1)

/-- Nontrivial cover-degree witness on `unitInterval`: $\{[0, 3/4), (1/4, 1]\}$ has degree $1$. -/
theorem TopologicalSpace.coverDeg_unitInterval_pair_eq_one :
    TopologicalSpace.coverDeg
      ({(Subtype.val : unitInterval → ℝ) ⁻¹' Iio (3 / 4),
        (Subtype.val : unitInterval → ℝ) ⁻¹' Ioi (1 / 4)} : Finset (Set unitInterval)) = 1 := by
  classical
  let U₁ : Set unitInterval := Subtype.val ⁻¹' Iio (3 / 4)
  let U₂ : Set unitInterval := Subtype.val ⁻¹' Ioi (1 / 4)
  let 𝒰 : Finset (Set unitInterval) := {U₁, U₂}
  have h𝒰o : ∀ U ∈ 𝒰, IsOpen U := fun U hU ↦ (Finset.mem_insert.mp hU).elim
    (fun h ↦ h ▸ isOpen_Iio.preimage continuous_subtypeVal)
    (fun h ↦ Finset.mem_singleton.mp h ▸ isOpen_Ioi.preimage continuous_subtypeVal)
  have h𝒰c : (⋃ U ∈ 𝒰, U) = univ := eq_univ_of_forall fun x ↦ by
    rcases lt_or_ge (x : ℝ) (3 / 4) with hlt | hge
    · exact mem_iUnion₂.mpr ⟨U₁, Finset.mem_insert_self _ _, hlt⟩
    · exact mem_iUnion₂.mpr ⟨U₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        show (1 / 4 : ℝ) < x.val by linarith⟩
  change coverDeg 𝒰 = 1
  refine le_antisymm (coverDeg_le_of_hasCoveringDimLE hasCoveringDimLE_unitInterval_one h𝒰o h𝒰c) ?_
  by_contra hlt; have h0 : coverDeg 𝒰 ≤ 0 := by omega
  obtain ⟨𝒱, h𝒱o, h𝒱c, h𝒱ref, h𝒱ord⟩ := (coverDeg_le_iff h𝒰o h𝒰c).mp h0
  obtain ⟨V₀, hV₀, h0V₀⟩ := mem_iUnion₂.mp (h𝒱c ▸ mem_univ (0 : unitInterval))
  have hV₀_closed : IsClosed V₀ := isOpen_compl_iff.mp <| by
    have heq : V₀ᶜ = ⋃ V ∈ 𝒱.erase V₀, V := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx hxV₀ ↦ ?_⟩
      · obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp (h𝒱c ▸ mem_univ x)
        exact mem_iUnion₂.mpr ⟨V, Finset.mem_erase.mpr ⟨fun h ↦ hx (h ▸ hxV), hV⟩, hxV⟩
      · obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp hx
        have hcard := coverOrd_le_iff.mp h𝒱ord x
        have hsub : ({V, V₀} : Set (Set unitInterval)) ⊆ {W | W ∈ 𝒱 ∧ x ∈ W} := by
          rintro W (rfl | rfl) <;> [exact ⟨(Finset.mem_erase.mp hV).2, hxV⟩; exact ⟨hV₀, hxV₀⟩]
        have h2 : 2 ≤ {W | W ∈ 𝒱 ∧ x ∈ W}.ncard := by
          rw [← Set.ncard_pair (Finset.mem_erase.mp hV).1]
          exact Set.ncard_le_ncard hsub (𝒱.finite_toSet.subset fun _ h ↦ h.1)
        omega
    rw [heq]; exact isOpen_biUnion fun V hV ↦ h𝒱o V (Finset.mem_erase.mp hV).2
  have hV₀_univ : V₀ = univ := IsClopen.eq_univ ⟨hV₀_closed, h𝒱o V₀ hV₀⟩ ⟨0, h0V₀⟩
  obtain ⟨U, hU, hV₀U⟩ := h𝒱ref V₀ hV₀
  rcases Finset.mem_insert.mp hU with rfl | h2
  · have h1 : ((1 : unitInterval) : ℝ) < 3 / 4 := hV₀U (hV₀_univ ▸ mem_univ (1 : unitInterval))
    norm_num at h1
  · rw [Finset.mem_singleton.mp h2] at hV₀U
    have h0' : (1 / 4 : ℝ) < ((0 : unitInterval) : ℝ) := hV₀U h0V₀; norm_num at h0'
end Witnesses
