module

public import PaperLib.Dynamics.Amenable.MeanDimension
public import PaperLib.Topology.Dimension.EuclideanDimension

import PaperLib.Topology.Dimension.TotallyNormal
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Topology.UrysohnsLemma

/-!
# Open-Cover Order Algebra, Cover Compatibility, and Nerve Realizations

Algebraic operations on finite open covers, reduced cover order $D(\mathcal{U}) =
\dim(\mathcal{U}) - 1$, cover compatibility $f \succ \mathcal{U}$, nerve realizations into
compact metric simplex skeletons, subadditivity $D(\mathcal{U} \vee \mathcal{V}) \le
D(\mathcal{U}) + D(\mathcal{V})$ on normal spaces, binary open-cover refinements, and
continuous/Lipschitz coordinate weights on pseudometric spaces.

## Main declarations

- `Topology.finsetCoverInter`, `Topology.finsetCoverPreimage`, `Topology.finsetCoverInterFin`:
  binary joins, map preimages, and finite indexed joins of finite covers.
- `Topology.coverMinOrder`, `Topology.coverMinOrder_add_one_eq_coverDim`,
  `Topology.coverMinOrder_le_iff`, `Topology.coverMinOrder_mono_refinement`,
  `Topology.coverMinOrder_le_of_hasCoveringDimLE`, `Topology.coveringDim_eq_iSup_coverMinOrder`,
  `Topology.coverMinOrder_finsetCoverPreimage_le`: reduced cover order $D(\mathcal{U})$.
- `Topology.IsCoverCompatible`, `Topology.isCoverCompatible_iff_subspace`,
  `Topology.IsCoverCompatible.mono_refinement`, `Topology.IsCoverCompatible.finsetCoverInter`,
  `Topology.IsCoverCompatible.of_fiber_preimage`,
  `Topology.not_isCoverCompatible_cofinite_of_not_t2Space`: cover compatibility $f \succ
  \mathcal{U}$, compact-Hausdorff fiber criterion, and cofinite $T_1$ sharpness.
- `Topology.coverMinOrder_le_of_isCoverCompatible`,
  `Topology.coverMinOrder_le_iff_exists_isCoverCompatible`,
  `Topology.not_coverMinOrder_le_of_isCoverCompatible_nonHausdorff`: nerve realization theorem
  and non-Hausdorff target sharpness.
- `Topology.coverMinOrder_finsetCoverInter_le`, `Topology.coverMinOrder_finsetCoverInterFin_le`,
  `Topology.not_coverMinOrder_finsetCoverInter_le_zeroPointNat`: join subadditivity on normal
  spaces and `ZeroPointNat` sharpness.
- `Topology.exists_binary_open_cover_refinement`, `Topology.binaryCoverWeight`,
  `Topology.binaryCoverWeight_preimage_Iio_one`, `Topology.binaryCoverWeight_preimage_Ioi_zero`,
  `Topology.continuous_binaryCoverWeight`, `Topology.exists_lipschitzWith_binaryCoverWeight`:
  binary open-cover refinement and continuous/Lipschitz binary weights.

## References

* Yunping Wang, *Weighted Mean Topological Dimension*, arXiv:2109.11786 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped NNReal

namespace Topology

section CoverOperations
section BinaryAndPreimage
variable {X Y Z : Type*}

/-- The pairwise intersection join $\mathcal{U} \vee \mathcal{V} =
\{U \cap V \mid U \in \mathcal{U},\, V \in \mathcal{V}\}$ of two finite collections. -/
noncomputable def finsetCoverInter (𝒰 𝒱 : Finset (Set X)) : Finset (Set X) :=
  let := Classical.decEq (Set X); (𝒰 ×ˢ 𝒱).image fun p ↦ p.1 ∩ p.2

/-- Definitional formula for `Topology.finsetCoverInter`. -/
theorem finsetCoverInter_def (𝒰 𝒱 : Finset (Set X)) :
    finsetCoverInter 𝒰 𝒱 = let := Classical.decEq (Set X); (𝒰 ×ˢ 𝒱).image fun p ↦ p.1 ∩ p.2 :=
  rfl

/-- Membership characterization for `Topology.finsetCoverInter`. -/
@[simp, grind =] theorem mem_finsetCoverInter_iff {𝒰 𝒱 : Finset (Set X)} {W : Set X} :
    W ∈ finsetCoverInter 𝒰 𝒱 ↔ ∃ U ∈ 𝒰, ∃ V ∈ 𝒱, U ∩ V = W := by
  classical simp only [finsetCoverInter_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Members of `Topology.finsetCoverInter 𝒰 𝒱` built from open sets are open. -/
theorem isOpen_mem_finsetCoverInter [TopologicalSpace X] {𝒰 𝒱 : Finset (Set X)}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (h𝒱 : ∀ V ∈ 𝒱, IsOpen V)
    {W : Set X} (hW : W ∈ finsetCoverInter 𝒰 𝒱) : IsOpen W := by
  obtain ⟨U, hU, V, hV, rfl⟩ := mem_finsetCoverInter_iff.mp hW; exact (h𝒰 U hU).inter (h𝒱 V hV)

/-- If $\mathcal{U}$ and $\mathcal{V}$ cover $X$, then `finsetCoverInter 𝒰 𝒱` covers $X$. -/
theorem iUnion_finsetCoverInter_eq_univ {𝒰 𝒱 : Finset (Set X)}
    (h𝒰 : (⋃ U ∈ 𝒰, U) = Set.univ) (h𝒱 : (⋃ V ∈ 𝒱, V) = Set.univ) :
    (⋃ W ∈ finsetCoverInter 𝒰 𝒱, W) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (h𝒰 ▸ Set.mem_univ x)
  obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (h𝒱 ▸ Set.mem_univ x)
  exact Set.mem_iUnion₂.mpr ⟨U ∩ V, mem_finsetCoverInter_iff.mpr ⟨U, hU, V, hV, rfl⟩, hxU, hxV⟩

/-- `Topology.finsetCoverInter 𝒰 𝒱` refines its left factor $\mathcal{U}$. -/
theorem finsetCoverInter_refines_left {𝒰 𝒱 : Finset (Set X)} :
    ∀ W ∈ finsetCoverInter 𝒰 𝒱, ∃ U ∈ 𝒰, W ⊆ U := fun _ hW ↦
  let ⟨U, hU, _, _, h⟩ := mem_finsetCoverInter_iff.mp hW; ⟨U, hU, h ▸ Set.inter_subset_left⟩

/-- `Topology.finsetCoverInter 𝒰 𝒱` refines its right factor $\mathcal{V}$. -/
theorem finsetCoverInter_refines_right {𝒰 𝒱 : Finset (Set X)} :
    ∀ W ∈ finsetCoverInter 𝒰 𝒱, ∃ V ∈ 𝒱, W ⊆ V := fun _ hW ↦
  let ⟨_, _, V, hV, h⟩ := mem_finsetCoverInter_iff.mp hW; ⟨V, hV, h ▸ Set.inter_subset_right⟩

/-- Commutativity of `Topology.finsetCoverInter`. -/
theorem finsetCoverInter_comm (𝒰 𝒱 : Finset (Set X)) :
    finsetCoverInter 𝒰 𝒱 = finsetCoverInter 𝒱 𝒰 := by
  ext W; simp only [mem_finsetCoverInter_iff]
  exact ⟨fun ⟨U, hU, V, hV, h⟩ ↦ ⟨V, hV, U, hU, Set.inter_comm U V ▸ h⟩,
    fun ⟨V, hV, U, hU, h⟩ ↦ ⟨U, hU, V, hV, Set.inter_comm V U ▸ h⟩⟩

/-- Associativity of `Topology.finsetCoverInter`. -/
theorem finsetCoverInter_assoc (𝒰 𝒱 𝒲 : Finset (Set X)) :
    finsetCoverInter (finsetCoverInter 𝒰 𝒱) 𝒲 =
      finsetCoverInter 𝒰 (finsetCoverInter 𝒱 𝒲) := by
  ext A; simp only [mem_finsetCoverInter_iff]; constructor
  · rintro ⟨_, ⟨U, hU, V, hV, rfl⟩, W, hW, rfl⟩
    exact ⟨U, hU, V ∩ W, ⟨V, hV, W, hW, rfl⟩, (Set.inter_assoc U V W).symm⟩
  · rintro ⟨U, hU, _, ⟨V, hV, W, hW, rfl⟩, rfl⟩
    exact ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, W, hW, Set.inter_assoc U V W⟩

/-- The preimage $f^{-1}\mathcal{U} = \{f^{-1}(U) \mid U \in \mathcal{U}\}$ under $f : Y \to X$. -/
noncomputable def finsetCoverPreimage (f : Y → X) (𝒰 : Finset (Set X)) : Finset (Set Y) :=
  let := Classical.decEq (Set Y); 𝒰.image (f ⁻¹' ·)

/-- Definitional formula for `Topology.finsetCoverPreimage`. -/
theorem finsetCoverPreimage_def (f : Y → X) (𝒰 : Finset (Set X)) :
    finsetCoverPreimage f 𝒰 = let := Classical.decEq (Set Y); 𝒰.image (f ⁻¹' ·) := rfl

/-- Membership characterization for `Topology.finsetCoverPreimage`. -/
@[simp, grind =] theorem mem_finsetCoverPreimage_iff {f : Y → X} {𝒰 : Finset (Set X)} {V : Set Y} :
    V ∈ finsetCoverPreimage f 𝒰 ↔ ∃ U ∈ 𝒰, f ⁻¹' U = V := by
  classical simp only [finsetCoverPreimage_def, Finset.mem_image]

/-- For continuous $f$, members of `finsetCoverPreimage f 𝒰` built from open sets are open. -/
theorem isOpen_mem_finsetCoverPreimage [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X}
    (hf : Continuous f) {𝒰 : Finset (Set X)} (h𝒰 : ∀ U ∈ 𝒰, IsOpen U)
    {V : Set Y} (hV : V ∈ finsetCoverPreimage f 𝒰) : IsOpen V := by
  obtain ⟨U, hU, rfl⟩ := mem_finsetCoverPreimage_iff.mp hV; exact (h𝒰 U hU).preimage hf

/-- If $\mathcal{U}$ covers $X$, then `Topology.finsetCoverPreimage f 𝒰` covers $Y$. -/
theorem iUnion_finsetCoverPreimage_eq_univ {f : Y → X} {𝒰 : Finset (Set X)}
    (h𝒰 : (⋃ U ∈ 𝒰, U) = Set.univ) : (⋃ V ∈ finsetCoverPreimage f 𝒰, V) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  obtain ⟨U, hU, hyU⟩ := Set.mem_iUnion₂.mp (h𝒰 ▸ Set.mem_univ (f y))
  exact Set.mem_iUnion₂.mpr ⟨f ⁻¹' U, mem_finsetCoverPreimage_iff.mpr ⟨U, hU, rfl⟩, hyU⟩

/-- Preimage under `id` leaves a finite collection unchanged. -/
@[simp] theorem finsetCoverPreimage_id (𝒰 : Finset (Set X)) :
    finsetCoverPreimage (id : X → X) 𝒰 = 𝒰 := by ext U; simp

/-- Preimage commutes contravariantly with function composition. -/
theorem finsetCoverPreimage_comp (g : Z → Y) (f : Y → X) (𝒰 : Finset (Set X)) :
    finsetCoverPreimage (f ∘ g) 𝒰 = finsetCoverPreimage g (finsetCoverPreimage f 𝒰) := by
  ext W; simp only [mem_finsetCoverPreimage_iff]
  exact ⟨fun ⟨U, hU, h⟩ ↦ ⟨f ⁻¹' U, ⟨U, hU, rfl⟩, h⟩, fun ⟨_, ⟨U, hU, rfl⟩, h⟩ ↦ ⟨U, hU, h⟩⟩

/-- Preimage distributes over `Topology.finsetCoverInter`. -/
theorem finsetCoverPreimage_finsetCoverInter (f : Y → X) (𝒰 𝒱 : Finset (Set X)) :
    finsetCoverPreimage f (finsetCoverInter 𝒰 𝒱) =
      finsetCoverInter (finsetCoverPreimage f 𝒰) (finsetCoverPreimage f 𝒱) := by
  ext W; simp only [mem_finsetCoverPreimage_iff, mem_finsetCoverInter_iff]; constructor
  · rintro ⟨_, ⟨U, hU, V, hV, rfl⟩, rfl⟩
    exact ⟨f ⁻¹' U, ⟨U, hU, rfl⟩, f ⁻¹' V, ⟨V, hV, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨U, hU, rfl⟩, _, ⟨V, hV, rfl⟩, rfl⟩; exact ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, rfl⟩
end BinaryAndPreimage

section IndexedJoin
variable {X Y : Type*}
/-- The finite indexed join $\bigvee_{i=0}^{n-1} \mathcal{U}_i =
\{\bigcap_{i} f(i) \mid \forall i,\, f(i) \in \mathcal{U}_i\}$ of $n$ finite collections. -/
noncomputable def finsetCoverInterFin {n : ℕ} (𝒰 : Fin n → Finset (Set X)) : Finset (Set X) :=
  let := Classical.decEq (Set X); (Fintype.piFinset 𝒰).image fun f ↦ ⋂ i, f i

/-- Definitional formula for `Topology.finsetCoverInterFin`. -/
theorem finsetCoverInterFin_def {n : ℕ} (𝒰 : Fin n → Finset (Set X)) :
    finsetCoverInterFin 𝒰 =
      let := Classical.decEq (Set X); (Fintype.piFinset 𝒰).image fun f ↦ ⋂ i, f i := rfl

/-- Membership characterization for `Topology.finsetCoverInterFin`. -/
@[simp, grind =]
theorem mem_finsetCoverInterFin_iff {n : ℕ} {𝒰 : Fin n → Finset (Set X)} {W : Set X} :
    W ∈ finsetCoverInterFin 𝒰 ↔ ∃ f : Fin n → Set X, (∀ i, f i ∈ 𝒰 i) ∧ (⋂ i, f i) = W := by
  classical simp only [finsetCoverInterFin_def, Finset.mem_image, Fintype.mem_piFinset]

/-- Members of `Topology.finsetCoverInterFin 𝒰` built from open sets are open. -/
theorem isOpen_mem_finsetCoverInterFin [TopologicalSpace X] {n : ℕ}
    {𝒰 : Fin n → Finset (Set X)} (h𝒰 : ∀ i, ∀ U ∈ 𝒰 i, IsOpen U)
    {W : Set X} (hW : W ∈ finsetCoverInterFin 𝒰) : IsOpen W := by
  obtain ⟨f, hf, rfl⟩ := mem_finsetCoverInterFin_iff.mp hW
  exact isOpen_iInter_of_finite fun i ↦ h𝒰 i (f i) (hf i)

/-- If each $\mathcal{U}_i$ covers $X$, then `Topology.finsetCoverInterFin 𝒰` covers $X$. -/
theorem iUnion_finsetCoverInterFin_eq_univ {n : ℕ} {𝒰 : Fin n → Finset (Set X)}
    (h𝒰 : ∀ i, (⋃ U ∈ 𝒰 i, U) = Set.univ) : (⋃ W ∈ finsetCoverInterFin 𝒰, W) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  choose f hfU hfx using fun i : Fin n ↦ show ∃ U, U ∈ 𝒰 i ∧ x ∈ U by
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (h𝒰 i ▸ Set.mem_univ x); exact ⟨U, hU, hxU⟩
  exact Set.mem_iUnion₂.mpr ⟨⋂ i, f i, mem_finsetCoverInterFin_iff.mpr ⟨f, hfU, rfl⟩,
    Set.mem_iInter.mpr hfx⟩

/-- `Topology.finsetCoverInterFin 𝒰` refines each factor $\mathcal{U}_i$. -/
theorem finsetCoverInterFin_refines {n : ℕ} {𝒰 : Fin n → Finset (Set X)} (i : Fin n) :
    ∀ W ∈ finsetCoverInterFin 𝒰, ∃ U ∈ 𝒰 i, W ⊆ U := fun _ hW ↦
  let ⟨f, hf, h⟩ := mem_finsetCoverInterFin_iff.mp hW; ⟨f i, hf i, h ▸ Set.iInter_subset f i⟩

/-- Preimage distributes over `Topology.finsetCoverInterFin`. -/
theorem finsetCoverPreimage_finsetCoverInterFin (f : Y → X) {n : ℕ}
    (𝒰 : Fin n → Finset (Set X)) :
    finsetCoverPreimage f (finsetCoverInterFin 𝒰) =
      finsetCoverInterFin fun i ↦ finsetCoverPreimage f (𝒰 i) := by
  ext W; simp only [mem_finsetCoverPreimage_iff, mem_finsetCoverInterFin_iff]; constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨fun i ↦ f ⁻¹' g i, fun i ↦ ⟨g i, hg i, rfl⟩, Set.preimage_iInter.symm⟩
  · rintro ⟨h, hh, rfl⟩; choose g hg hgh using hh
    exact ⟨⋂ i, g i, ⟨g, hg, rfl⟩, by rw [Set.preimage_iInter]; exact Set.iInter_congr hgh⟩
end IndexedJoin
end CoverOperations

section ReducedCoverOrder
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The reduced cover order $D(\mathcal{U}) = \dim(\mathcal{U}) - 1$ of a finite collection. -/
noncomputable def coverMinOrder (𝒰 : Finset (Set X)) : ℕ := Dynamics.coverDim 𝒰 - 1

/-- Definitional formula for `Topology.coverMinOrder`. -/
theorem coverMinOrder_def (𝒰 : Finset (Set X)) :
    coverMinOrder 𝒰 = Dynamics.coverDim 𝒰 - 1 := rfl

/-- On nonempty $X$, every finite open cover $\mathcal{U}$ has
`coverMinOrder 𝒰 + 1 = Dynamics.coverDim 𝒰`. -/
theorem coverMinOrder_add_one_eq_coverDim [Nonempty X] {𝒰 : Finset (Set X)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) :
    coverMinOrder 𝒰 + 1 = Dynamics.coverDim 𝒰 := by
  obtain ⟨𝒱, _, h𝒱c, _, h𝒱ord⟩ := Dynamics.exists_refinement_coverOrder_eq_coverDim h𝒰_open h𝒰_cov
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (h𝒱c ▸ Set.mem_univ x)
  have hfin : {W : Set X | W ∈ 𝒱 ∧ x ∈ W}.Finite := by
    refine 𝒱.finite_toSet.subset ?_; rintro W ⟨hW, _⟩; exact hW
  have h1 : 1 ≤ {W : Set X | W ∈ 𝒱 ∧ x ∈ W}.ncard := (Set.ncard_pos hfin).mpr ⟨V, hV, hxV⟩
  have h2 : {W : Set X | W ∈ 𝒱 ∧ x ∈ W}.ncard ≤ Dynamics.coverOrder 𝒱 :=
    Dynamics.coverOrder_le_iff.mp le_rfl x
  rw [coverMinOrder_def]; omega

/-- For a finite open cover $\mathcal{U}$ of $X$, `coverMinOrder 𝒰 ≤ n` iff $\mathcal{U}$ admits
a finite open refinement of order at most $n + 1$. -/
theorem coverMinOrder_le_iff {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) {n : ℕ} :
    coverMinOrder 𝒰 ≤ n ↔
      ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧ (⋃ V ∈ 𝒱, V) = Set.univ ∧
        (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧ Dynamics.coverOrder 𝒱 ≤ n + 1 := by
  rw [coverMinOrder_def, Nat.sub_le_iff_le_add, Dynamics.coverDim_le_iff h𝒰_open h𝒰_cov]

/-- If a finite open cover $\mathcal{U}$ refines $\mathcal{V}$, then
`coverMinOrder 𝒱 ≤ coverMinOrder 𝒰`. -/
theorem coverMinOrder_mono_refinement {𝒰 𝒱 : Finset (Set X)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ)
    (href : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, U ⊆ V) : coverMinOrder 𝒱 ≤ coverMinOrder 𝒰 :=
  Nat.sub_le_sub_right (Dynamics.coverDim_mono_refinement h𝒰_open h𝒰_cov href) 1

/-- If `HasCoveringDimLE X d`, then every finite open cover $\mathcal{U}$ of $X$ satisfies
`coverMinOrder 𝒰 ≤ d`. -/
theorem coverMinOrder_le_of_hasCoveringDimLE {d : ℕ} (hdim : HasCoveringDimLE X d)
    {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) :
    coverMinOrder 𝒰 ≤ d :=
  Nat.sub_le_iff_le_add.mpr (Dynamics.coverDim_le_of_hasCoveringDimLE hdim h𝒰_open h𝒰_cov)

private lemma exists_open_shrinking_of_coverMinOrder_le {k n : ℕ} {U : Fin k → Set X}
    (hUo : ∀ i, IsOpen (U i)) (hUc : (⋃ i, U i) = Set.univ)
    (hle : ∀ (_ : ∀ A ∈ Finset.univ.image U, IsOpen A)
      (_ : (⋃ A ∈ Finset.univ.image U, A) = Set.univ),
      let := Classical.decEq (Set X); coverMinOrder (Finset.univ.image U) ≤ n) :
    ∃ V : Fin k → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ (⋃ i, V i) = Set.univ ∧
      ∀ x : X, {i : Fin k | x ∈ V i}.ncard ≤ n + 1 := by
  classical
  let 𝒰 : Finset (Set X) := Finset.univ.image U
  have h𝒰o : ∀ A ∈ 𝒰, IsOpen A := fun A hA ↦ by
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩; exact hUo i
  have h𝒰c : (⋃ A ∈ 𝒰, A) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hUc ▸ Set.mem_univ x)
    exact Set.mem_iUnion₂.mpr ⟨U i, Finset.mem_image_of_mem U (Finset.mem_univ i), hxi⟩
  obtain ⟨𝒱, h𝒱o, h𝒱c, h𝒱r, h𝒱ord⟩ := (coverMinOrder_le_iff h𝒰o h𝒰c).mp (hle h𝒰o h𝒰c)
  refine exists_open_shrinking_of_refinement (W := fun V : 𝒱 ↦ V.val) (fun V ↦ h𝒱o V.val V.property)
    (fun V ↦ by obtain ⟨A, hA, hVA⟩ := h𝒱r V.val V.property
                rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩; exact ⟨i, hVA⟩)
    (Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (h𝒱c ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hxV⟩)
    fun x ↦ by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      have himg : (Subtype.val : 𝒱 → Set X) '' {V : 𝒱 | x ∈ V.val} =
          {V : Set X | V ∈ 𝒱 ∧ x ∈ V} := by
        ext W; exact ⟨by rintro ⟨⟨W, hW⟩, hx, rfl⟩; exact ⟨hW, hx⟩,
          fun ⟨hW, hx⟩ ↦ ⟨⟨W, hW⟩, hx, rfl⟩⟩
      rw [himg]; exact Dynamics.coverOrder_le_iff.mp h𝒱ord x

/-- On a nonempty space $X$, the Lebesgue covering dimension equals the supremum of
`coverMinOrder 𝒰` over all finite open covers $\mathcal{U}$ of $X$. -/
theorem coveringDim_eq_iSup_coverMinOrder [Nonempty X] :
    coveringDim X =
      ⨆ (𝒰 : Finset (Set X)) (_ : ∀ U ∈ 𝒰, IsOpen U) (_ : (⋃ U ∈ 𝒰, U) = Set.univ),
        (coverMinOrder 𝒰 : WithBot ℕ∞) := by
  refine le_antisymm ?_ (iSup₂_le fun 𝒰 h𝒰o ↦ iSup_le fun h𝒰c ↦ ?_)
  · refine coveringDim_le_of_isEmpty_of_forall_nat (fun hb ↦ ?_) fun n hn _ U hUo hUc ↦ ?_
    · have hUo : ∀ U ∈ ({Set.univ} : Finset (Set X)), IsOpen U :=
        fun U hU ↦ (Finset.mem_singleton.mp hU) ▸ isOpen_univ
      have h0 : (0 : WithBot ℕ∞) ≤
          ⨆ (𝒰 : Finset (Set X)) (_ : ∀ U ∈ 𝒰, IsOpen U) (_ : (⋃ U ∈ 𝒰, U) = Set.univ),
            (coverMinOrder 𝒰 : WithBot ℕ∞) :=
        le_iSup_of_le ({Set.univ} : Finset (Set X))
          (le_iSup_of_le hUo (le_iSup_of_le (by simp) (by simp)))
      rw [hb] at h0; exact False.elim (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)) h0)
    · refine exists_open_shrinking_of_coverMinOrder_le hUo hUc fun h𝒰o h𝒰c ↦ ?_
      have hle_coe : (coverMinOrder (Finset.univ.image U) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
        hn ▸ le_iSup_of_le _ (le_iSup_of_le h𝒰o (le_iSup_of_le h𝒰c le_rfl))
      exact_mod_cast hle_coe
  · rcases hd : coveringDim X with _ | _ | d
    · exact False.elim ((coveringDim_eq_bot_iff.mp hd).false (Classical.arbitrary X))
    · exact le_top
    · exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr
        (coverMinOrder_le_of_hasCoveringDimLE (coveringDim_le_iff.mp hd.le) h𝒰o h𝒰c))

/-- Pullback monotonicity: for continuous $f : X \to Y$ and a finite open cover $\beta$ of $Y$,
`coverMinOrder (finsetCoverPreimage f β) ≤ coverMinOrder β`. -/
theorem coverMinOrder_finsetCoverPreimage_le {f : X → Y} (hf : Continuous f)
    {β : Finset (Set Y)} (hβ_open : ∀ V ∈ β, IsOpen V) (hβ_cov : (⋃ V ∈ β, V) = Set.univ) :
    coverMinOrder (finsetCoverPreimage f β) ≤ coverMinOrder β := by
  obtain ⟨γ, hγo, hγc, hγr, hγord⟩ :=
    Dynamics.exists_refinement_coverOrder_eq_coverDim hβ_open hβ_cov
  have hpo : ∀ W ∈ finsetCoverPreimage f γ, IsOpen W :=
    fun _ hW ↦ isOpen_mem_finsetCoverPreimage hf hγo hW
  have hpc : (⋃ W ∈ finsetCoverPreimage f γ, W) = Set.univ := iUnion_finsetCoverPreimage_eq_univ hγc
  have hpr : ∀ W ∈ finsetCoverPreimage f γ, ∃ U ∈ finsetCoverPreimage f β, W ⊆ U := by
    intro W hW; obtain ⟨V, hV, rfl⟩ := mem_finsetCoverPreimage_iff.mp hW
    obtain ⟨B, hB, hVB⟩ := hγr V hV
    exact ⟨f ⁻¹' B, mem_finsetCoverPreimage_iff.mpr ⟨B, hB, rfl⟩, Set.preimage_mono hVB⟩
  have hdim_le : Dynamics.coverDim (finsetCoverPreimage f β) ≤ Dynamics.coverOrder γ := by
    refine (Dynamics.coverDim_mono_refinement hpo hpc hpr).trans
      ((Dynamics.coverDim_le_coverOrder hpo hpc).trans
        (Dynamics.coverOrder_le_of_forall (finsetCoverPreimage f γ) fun x ↦ ?_))
    have hsub : {W : Set X | W ∈ finsetCoverPreimage f γ ∧ x ∈ W} ⊆
        (fun V : Set Y ↦ f ⁻¹' V) '' {V : Set Y | V ∈ γ ∧ f x ∈ V} := by
      rintro W ⟨hW, hxW⟩; obtain ⟨V, hV, rfl⟩ := mem_finsetCoverPreimage_iff.mp hW
      exact ⟨V, ⟨hV, hxW⟩, rfl⟩
    have hfin : {V : Set Y | V ∈ γ ∧ f x ∈ V}.Finite := by
      refine γ.finite_toSet.subset ?_; rintro V ⟨hV, _⟩; exact hV
    exact (Set.ncard_le_ncard hsub (hfin.image _)).trans
      ((Set.ncard_image_le hfin).trans (Dynamics.coverOrder_le_iff.mp le_rfl (f x)))
  rw [coverMinOrder_def, coverMinOrder_def, ← hγord]; exact Nat.sub_le_sub_right hdim_le 1
end ReducedCoverOrder

section CoverCompatibility
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map $f : X \to Y$ is *compatible* with a finite collection $\mathcal{U}$ of subsets of $X$
($f \succ \mathcal{U}$) if $f$ is continuous and $\mathrm{range}(f)$ is covered by finitely many
open sets in $Y$ whose $f$-preimages refine $\mathcal{U}$. -/
def IsCoverCompatible (f : X → Y) (𝒰 : Finset (Set X)) : Prop :=
  Continuous f ∧ ∃ 𝒱 : Finset (Set Y), (∀ V ∈ 𝒱, IsOpen V) ∧
    Set.range f ⊆ (⋃ V ∈ 𝒱, V) ∧ ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, f ⁻¹' V ⊆ U

/-- Definitional formula for `Topology.IsCoverCompatible`. -/
theorem isCoverCompatible_def (f : X → Y) (𝒰 : Finset (Set X)) :
    IsCoverCompatible f 𝒰 =
      (Continuous f ∧ ∃ 𝒱 : Finset (Set Y), (∀ V ∈ 𝒱, IsOpen V) ∧
        Set.range f ⊆ (⋃ V ∈ 𝒱, V) ∧ ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, f ⁻¹' V ⊆ U) := rfl

/-- Equivalence characterization for `Topology.IsCoverCompatible`. -/
@[grind =] theorem isCoverCompatible_iff {f : X → Y} {𝒰 : Finset (Set X)} :
    IsCoverCompatible f 𝒰 ↔
      Continuous f ∧ ∃ 𝒱 : Finset (Set Y), (∀ V ∈ 𝒱, IsOpen V) ∧
        Set.range f ⊆ (⋃ V ∈ 𝒱, V) ∧ ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, f ⁻¹' V ⊆ U := Iff.rfl

/-- Subspace characterization: `IsCoverCompatible f 𝒰` holds iff $f$ is continuous and
$\mathrm{range}(f)$ admits a finite open cover in the subspace topology whose preimages refine
$\mathcal{U}$. -/
theorem isCoverCompatible_iff_subspace {f : X → Y} {𝒰 : Finset (Set X)} :
    IsCoverCompatible f 𝒰 ↔
      Continuous f ∧ ∃ 𝒱 : Finset (Set (Set.range f)),
        (∀ V ∈ 𝒱, IsOpen V) ∧ (⋃ V ∈ 𝒱, V) = Set.univ ∧
        ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, Set.rangeFactorization f ⁻¹' V ⊆ U := by
  classical rw [isCoverCompatible_iff]; constructor
  · rintro ⟨hf, 𝒱, h𝒱o, h𝒱c, h𝒱r⟩; refine ⟨hf, 𝒱.image (Subtype.val ⁻¹' ·), ?_, ?_, ?_⟩
    · intro W hW; rcases Finset.mem_image.mp hW with ⟨V, hV, rfl⟩
      exact (h𝒱o V hV).preimage continuous_subtypeVal
    · refine Set.eq_univ_of_forall fun z ↦ ?_
      obtain ⟨V, hV, hzV⟩ := Set.mem_iUnion₂.mp (h𝒱c z.property)
      exact Set.mem_iUnion₂.mpr ⟨Subtype.val ⁻¹' V, Finset.mem_image_of_mem _ hV, hzV⟩
    · intro W hW; rcases Finset.mem_image.mp hW with ⟨V, hV, rfl⟩; exact h𝒱r V hV
  · rintro ⟨hf, 𝒱, h𝒱o, h𝒱c, h𝒱r⟩
    choose W hWo hWeq using fun V : 𝒱 ↦ isOpen_induced_iff.mp (h𝒱o V.val V.property)
    refine ⟨hf, Finset.univ.image W, ?_, ?_, ?_⟩
    · intro A hA; rcases Finset.mem_image.mp hA with ⟨V, _, rfl⟩; exact hWo V
    · rintro y hy
      obtain ⟨V, hV, hyV⟩ := Set.mem_iUnion₂.mp (h𝒱c ▸ Set.mem_univ (⟨y, hy⟩ : Set.range f))
      refine Set.mem_iUnion₂.mpr ⟨W ⟨V, hV⟩, Finset.mem_image_of_mem W (Finset.mem_univ _), ?_⟩
      change (⟨y, hy⟩ : Set.range f) ∈ Subtype.val ⁻¹' W ⟨V, hV⟩; rw [hWeq ⟨V, hV⟩]; exact hyV
    · intro A hA; rcases Finset.mem_image.mp hA with ⟨V, _, rfl⟩
      obtain ⟨U, hU, hVU⟩ := h𝒱r V.val V.property
      exact ⟨U, hU, by rwa [show f ⁻¹' W V = Set.rangeFactorization f ⁻¹' V.val by
        rw [← hWeq V]; rfl]⟩

/-- Refinement monotonicity for `Topology.IsCoverCompatible`. -/
theorem IsCoverCompatible.mono_refinement {f : X → Y} {𝒰 𝒲 : Finset (Set X)}
    (hf : IsCoverCompatible f 𝒰) (href : ∀ U ∈ 𝒰, ∃ W ∈ 𝒲, U ⊆ W) :
    IsCoverCompatible f 𝒲 := by
  obtain ⟨hf_cont, 𝒱, h𝒱o, h𝒱c, h𝒱r⟩ := isCoverCompatible_iff.mp hf
  refine isCoverCompatible_iff.mpr ⟨hf_cont, 𝒱, h𝒱o, h𝒱c, fun V hV ↦ ?_⟩
  obtain ⟨U, hU, hfVU⟩ := h𝒱r V hV; obtain ⟨W, hW, hUW⟩ := href U hU
  exact ⟨W, hW, hfVU.trans hUW⟩

/-- Product compatibility: if $f_1 \succ \mathcal{U}_1$ and $f_2 \succ \mathcal{U}_2$, then
$(f_1, f_2) \succ \mathcal{U}_1 \vee \mathcal{U}_2$. -/
theorem IsCoverCompatible.finsetCoverInter {f₁ : X → Y} {f₂ : X → Z}
    {𝒰₁ 𝒰₂ : Finset (Set X)} (h₁ : IsCoverCompatible f₁ 𝒰₁) (h₂ : IsCoverCompatible f₂ 𝒰₂) :
    IsCoverCompatible (fun x ↦ (f₁ x, f₂ x)) (Topology.finsetCoverInter 𝒰₁ 𝒰₂) := by
  classical
  obtain ⟨hf₁, 𝒱₁, h𝒱₁o, h𝒱₁c, h𝒱₁r⟩ := isCoverCompatible_iff.mp h₁
  obtain ⟨hf₂, 𝒱₂, h𝒱₂o, h𝒱₂c, h𝒱₂r⟩ := isCoverCompatible_iff.mp h₂
  let mkProd : Set Y × Set Z → Set (Y × Z) := fun p ↦ p.1 ×ˢ p.2
  refine isCoverCompatible_iff.mpr ⟨hf₁.prodMk hf₂, (𝒱₁ ×ˢ 𝒱₂).image mkProd, ?_, ?_, ?_⟩
  · intro W hW; rcases Finset.mem_image.mp hW with ⟨⟨V₁, V₂⟩, hp, rfl⟩
    rw [Finset.mem_product] at hp; exact (h𝒱₁o V₁ hp.1).prod (h𝒱₂o V₂ hp.2)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨V₁, hV₁, hx₁⟩ := Set.mem_iUnion₂.mp (h𝒱₁c (Set.mem_range_self x))
    obtain ⟨V₂, hV₂, hx₂⟩ := Set.mem_iUnion₂.mp (h𝒱₂c (Set.mem_range_self x))
    exact Set.mem_iUnion₂.mpr ⟨mkProd (V₁, V₂),
      Finset.mem_image_of_mem mkProd (Finset.mem_product.mpr ⟨hV₁, hV₂⟩), hx₁, hx₂⟩
  · intro W hW; rcases Finset.mem_image.mp hW with ⟨⟨V₁, V₂⟩, hp, rfl⟩
    rw [Finset.mem_product] at hp
    obtain ⟨U₁, hU₁, hsub₁⟩ := h𝒱₁r V₁ hp.1; obtain ⟨U₂, hU₂, hsub₂⟩ := h𝒱₂r V₂ hp.2
    exact ⟨U₁ ∩ U₂, mem_finsetCoverInter_iff.mpr ⟨U₁, hU₁, U₂, hU₂, rfl⟩,
      fun _ ⟨hx₁, hx₂⟩ ↦ ⟨hsub₁ hx₁, hsub₂ hx₂⟩⟩

/-- **Fiber-preimage compatibility criterion**: if $X$ is compact, $Y$ is Hausdorff ($T_2$),
$f : X \to Y$ is continuous, $\mathcal{U}$ is a finite family of open subsets of $X$, and every
nonempty fiber $f^{-1}(\{y\})$ ($y \in \mathrm{range}(f)$) is contained in some $U \in \mathcal{U}$,
then `IsCoverCompatible f 𝒰`. -/
theorem IsCoverCompatible.of_fiber_preimage [CompactSpace X] [T2Space Y] {f : X → Y}
    (hf : Continuous f) {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (hfiber : ∀ y ∈ Set.range f, ∃ U ∈ 𝒰, f ⁻¹' {y} ⊆ U) : IsCoverCompatible f 𝒰 := by
  classical
  choose U hU_mem hU_sub using fun y : Set.range f ↦ hfiber y.val y.property
  let V : Set.range f → Set Y := fun y ↦ (f '' (U y)ᶜ)ᶜ
  have hV_open : ∀ y, IsOpen (V y) := fun y ↦
    ((h𝒰_open (U y) (hU_mem y)).isClosed_compl.isCompact.image hf).isClosed.isOpen_compl
  have hcov : Set.range f ⊆ ⋃ y : Set.range f, V y := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, fun ⟨_, hx, hfx⟩ ↦ hx (hU_sub ⟨z, hz⟩ hfx)⟩
  obtain ⟨t, ht_cov⟩ := (isCompact_range hf).elim_finite_subcover V hV_open hcov
  refine isCoverCompatible_iff.mpr ⟨hf, t.image V, ?_, ?_, ?_⟩
  · intro A hA; rcases Finset.mem_image.mp hA with ⟨y, _, rfl⟩; exact hV_open y
  · intro z hz; obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp (ht_cov hz)
    exact Set.mem_iUnion₂.mpr ⟨V y, Finset.mem_image_of_mem V hy, hzy⟩
  · intro A hA; rcases Finset.mem_image.mp hA with ⟨y, _, rfl⟩
    exact ⟨U y, hU_mem y, fun x hx ↦ by_contra fun hnx ↦ hx (Set.mem_image_of_mem f hnx)⟩

/-- Convenience form of `Topology.IsCoverCompatible.of_fiber_preimage` with fiber inclusion
assumed for all $y \in Y$. -/
theorem IsCoverCompatible.of_forall_fiber_preimage [CompactSpace X] [T2Space Y] {f : X → Y}
    (hf : Continuous f) {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (hfiber : ∀ y : Y, ∃ U ∈ 𝒰, f ⁻¹' {y} ⊆ U) : IsCoverCompatible f 𝒰 :=
  IsCoverCompatible.of_fiber_preimage hf h𝒰_open fun y _ ↦ hfiber y

/-- Sharpness witness for `[T2Space Y]` in `Topology.IsCoverCompatible.of_fiber_preimage`:
on $X = \mathbb{N} \to \mathrm{Bool}$ (compact Hausdorff) with cofinite topology on the target
(`T1Space`, non-`T2Space`), `id : X → Y` is continuous with every fiber inside a clopen cover
$\mathcal{U}$, yet `¬ IsCoverCompatible id 𝒰`. -/
theorem not_isCoverCompatible_cofinite_of_not_t2Space :
    ∃ (X : Type) (t₁ : TopologicalSpace X),
      @CompactSpace X t₁ ∧ @T2Space X t₁ ∧
      @T1Space X TopologicalSpace.cofinite ∧ ¬ @T2Space X TopologicalSpace.cofinite ∧
      @Continuous X X t₁ TopologicalSpace.cofinite id ∧
      ∃ 𝒰 : Finset (Set X),
        (∀ U ∈ 𝒰, @IsClopen X t₁ U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ ∧
        (∀ y : X, ∃ U ∈ 𝒰, id ⁻¹' {y} ⊆ U) ∧
        ¬ @IsCoverCompatible X X t₁ TopologicalSpace.cofinite id 𝒰 := by
  let X := ℕ → Bool; let t₁ : TopologicalSpace X := inferInstance
  let t₂ : TopologicalSpace X := TopologicalSpace.cofinite
  have hT1 : @T1Space X t₂ := by
    let _ : TopologicalSpace X := t₂; exact ⟨fun x ↦ isOpen_compl_iff.mp fun _ ↦ by simp⟩
  have hinf : ∀ b : Bool, {x : X | x 0 = b}.Infinite := fun b ↦
    Set.infinite_of_injective_forall_mem
      (f := fun k n : ℕ ↦ if n = 0 then b else decide (n = k + 1))
      (fun k₁ k₂ heq ↦ by
        have h := congrFun heq (k₁ + 1)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          decide_true, true_eq_decide_iff] at h
        omega) (fun _ ↦ rfl)
  have hnotT2 : ¬ @T2Space X t₂ := fun hT2 ↦ by
    have hne : (fun _ : ℕ ↦ true : X) ≠ fun _ ↦ false := fun h ↦ by
      have h0 := congrFun h 0; simp at h0
    obtain ⟨U, V, hUo, hVo, hxU, hxV, hUV⟩ := @t2_separation X t₂ hT2 _ _ hne
    have huniv : (Set.univ : Set X).Finite := by
      rw [← Set.compl_empty, ← hUV.inter_eq, Set.compl_inter]
      exact (hUo ⟨_, hxU⟩).union (hVo ⟨_, hxV⟩)
    exact (hinf true).mono (Set.subset_univ _) huniv
  have hcont : @Continuous X X t₁ t₂ id := by
    let _ : TopologicalSpace X := t₁; rw [@continuous_def X X t₁ t₂]
    intro s hs; by_cases hne : s.Nonempty
    · have : sᶜ.Finite := hs hne; simpa using this.isClosed.isOpen_compl
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isOpen_empty
  let U₀ : Set X := {x : X | x 0 = true}; let U₁ : Set X := {x : X | x 0 = false}
  let 𝒰 : Finset (Set X) := {U₀, U₁}
  have hclopen : ∀ U ∈ 𝒰, @IsClopen X t₁ U := fun U hU ↦ by
    let _ : TopologicalSpace X := t₁
    rcases Finset.mem_insert.mp hU with rfl | hU'
    · exact (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply 0)
    · rw [Finset.mem_singleton.mp hU']
      exact (isClopen_discrete ({false} : Set Bool)).preimage (continuous_apply 0)
  have hcov : (⋃ U ∈ 𝒰, U) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    cases hx : x 0
    · exact Set.mem_iUnion₂.mpr ⟨U₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hx⟩
    · exact Set.mem_iUnion₂.mpr ⟨U₀, Finset.mem_insert_self _ _, hx⟩
  refine ⟨X, t₁, inferInstance, inferInstance, hT1, hnotT2, hcont, 𝒰, hclopen, hcov,
    fun y ↦ let ⟨U, hU, hyU⟩ := Set.mem_iUnion₂.mp (hcov ▸ Set.mem_univ y);
      ⟨U, hU, Set.singleton_subset_iff.mpr hyU⟩, ?_⟩
  rintro ⟨_, 𝒱, h𝒱o, h𝒱c, h𝒱r⟩
  obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (h𝒱c ⟨fun _ ↦ true, rfl⟩)
  obtain ⟨U, hU, hVU⟩ := h𝒱r V hV
  have hUf : Uᶜ.Finite := (h𝒱o V hV ⟨_, hxV⟩).subset (Set.compl_subset_compl.mpr hVU)
  rcases Finset.mem_insert.mp hU with rfl | hU'
  · refine (hinf false).mono (fun x hx ↦ show x ∉ U₀ from fun hx0 ↦ ?_) hUf
    have h1 : x 0 = false := hx; have h2 : x 0 = true := hx0; simp [h1] at h2
  · rw [Finset.mem_singleton.mp hU'] at hUf
    refine (hinf true).mono (fun x hx ↦ show x ∉ U₁ from fun hx1 ↦ ?_) hUf
    have h1 : x 0 = true := hx; have h2 : x 0 = false := hx1; simp [h1] at h2
end CoverCompatibility

section NerveRealization

private lemma coverMinOrder_le_of_isCoverCompatible_range {X K : Type*} [TopologicalSpace X]
    [TopologicalSpace K] {k : ℕ} {f : X → K} (hRange : HasCoveringDimLE (Set.range f) k)
    {𝒰 : Finset (Set X)} (hf : IsCoverCompatible f 𝒰) : coverMinOrder 𝒰 ≤ k := by
  classical
  obtain ⟨hf_cont, 𝒱, h𝒱o, h𝒱c, h𝒱r⟩ := isCoverCompatible_iff_subspace.mp hf
  let r := 𝒱.card; let e := 𝒱.equivFin; let V : Fin r → Set (Set.range f) := fun i ↦ (e.symm i).val
  have hVc : (⋃ i, V i) = Set.univ := Set.eq_univ_of_forall fun z ↦ by
    obtain ⟨A, hA, hzA⟩ := Set.mem_iUnion₂.mp (h𝒱c ▸ Set.mem_univ z)
    exact Set.mem_iUnion.mpr ⟨e ⟨A, hA⟩, by simpa [V] using hzA⟩
  obtain ⟨W, hWo, hWsub, hWc, hWcard⟩ := hRange r V (fun i ↦ h𝒱o _ (e.symm i).property) hVc
  let g : X → Set.range f := Set.rangeFactorization f
  let 𝒲 : Finset (Set X) := Finset.univ.image fun i ↦ g ⁻¹' W i
  have h𝒲o : ∀ A ∈ 𝒲, IsOpen A := fun A hA ↦ by
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩; exact (hWo i).preimage (hf_cont.subtype_mk _)
  have h𝒲c : (⋃ A ∈ 𝒲, A) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hWc ▸ Set.mem_univ (g x))
    exact Set.mem_iUnion₂.mpr ⟨g ⁻¹' W i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hxi⟩
  have h𝒲r : ∀ A ∈ 𝒲, ∃ U ∈ 𝒰, A ⊆ U := fun A hA ↦ by
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    obtain ⟨U, hU, hVU⟩ := h𝒱r (V i) (e.symm i).property
    exact ⟨U, hU, (Set.preimage_mono (hWsub i)).trans hVU⟩
  have h𝒲ord : Dynamics.coverOrder 𝒲 ≤ k + 1 := Dynamics.coverOrder_le_of_forall 𝒲 fun x ↦ by
    have hsub : {A : Set X | A ∈ 𝒲 ∧ x ∈ A} ⊆
        (fun i : Fin r ↦ g ⁻¹' W i) '' {i : Fin r | g x ∈ W i} := by
      rintro A ⟨hA, hxA⟩; rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩; exact ⟨i, hxA, rfl⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_image_le (Set.toFinite _)).trans (hWcard (g x)))
  rw [coverMinOrder_def]
  exact Nat.sub_le_iff_le_add.mpr ((Dynamics.coverDim_mono_refinement h𝒲o h𝒲c h𝒲r).trans
    ((Dynamics.coverDim_le_coverOrder h𝒲o h𝒲c).trans h𝒲ord))

/-- If $X$ is compact, $K$ is Hausdorff ($T_2$) with `HasCoveringDimLE K k`, and $f : X \to K$ is
compatible with $\mathcal{U}$, then `coverMinOrder 𝒰 ≤ k`. -/
theorem coverMinOrder_le_of_isCoverCompatible {X K : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [CompactSpace X] [T2Space K] {k : ℕ} (hK : HasCoveringDimLE K k)
    {f : X → K} {𝒰 : Finset (Set X)} (hf : IsCoverCompatible f 𝒰) : coverMinOrder 𝒰 ≤ k :=
  coverMinOrder_le_of_isCoverCompatible_range
    ((isCompact_range hf.1).isClosed.hasCoveringDimLE hK) hf

private lemma coverMinOrder_le_of_isCoverCompatible_totallyNormal {X K : Type*}
    [TopologicalSpace X] [TopologicalSpace K] [TotallyNormalSpace K] {k : ℕ}
    (hK : HasCoveringDimLE K k) {f : X → K} {𝒰 : Finset (Set X)} (hf : IsCoverCompatible f 𝒰) :
    coverMinOrder 𝒰 ≤ k :=
  coverMinOrder_le_of_isCoverCompatible_range (hasCoveringDimLE_subtype (Set.range f) hK) hf

private def simplexFace (r : ℕ) (s : Finset (Fin r)) : Set (Fin r → ℝ) :=
  {w : Fin r → ℝ | (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ ∀ j ∉ s, w j = 0}

private lemma isClosed_simplexFace (r : ℕ) (s : Finset (Fin r)) : IsClosed (simplexFace r s) := by
  have heq : simplexFace r s = (⋂ j : Fin r, {w : Fin r → ℝ | 0 ≤ w j}) ∩
      {w : Fin r → ℝ | ∑ j, w j = 1} ∩
      ⋂ (j : Fin r) (_ : j ∉ s), {w : Fin r → ℝ | w j = 0} := by
    ext w; simp only [simplexFace, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact ((isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const)).inter
    (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply j) continuous_const)

private lemma isCompact_simplexFace (r : ℕ) (s : Finset (Fin r)) : IsCompact (simplexFace r s) :=
  isCompact_Icc.of_isClosed_subset (isClosed_simplexFace r s) fun _ ⟨hw0, hw1, _⟩ ↦
    ⟨hw0, fun j ↦ (Finset.single_le_sum (fun i _ ↦ hw0 i) (Finset.mem_univ j)).trans_eq hw1⟩

private lemma isEmpty_simplexFace_empty (r : ℕ) : IsEmpty (simplexFace r ∅) :=
  ⟨fun ⟨w, _, hw1, hw0⟩ ↦ by
    have hsum : ∑ j : Fin r, w j = 0 := Finset.sum_eq_zero fun j _ ↦ hw0 j (Finset.notMem_empty j)
    linarith⟩

private lemma simplexFace_eq_of_erase {r : ℕ} {s : Finset (Fin r)} {j₀ : Fin r} (hj₀ : j₀ ∈ s)
    (w₁ w₂ : simplexFace r s) (heq : ∀ i ∈ s.erase j₀, w₁.val i = w₂.val i) : w₁ = w₂ := by
  refine Subtype.ext <| funext fun i ↦ ?_
  by_cases hi : i ∈ s
  · by_cases hij : i = j₀
    · subst hij
      have hsum (w : simplexFace r s) : w.val i + ∑ l ∈ s.erase i, w.val l = 1 := by
        rw [Finset.add_sum_erase s w.val hj₀,
          Finset.sum_subset (Finset.subset_univ s) fun l _ hl ↦ w.property.2.2 l hl, w.property.2.1]
      have htail : ∑ l ∈ s.erase i, w₁.val l = ∑ l ∈ s.erase i, w₂.val l :=
        Finset.sum_congr rfl fun l hl ↦ heq l hl
      linarith [hsum w₁, hsum w₂]
    · exact heq i (Finset.mem_erase.mpr ⟨hij, hi⟩)
  · exact (w₁.property.2.2 i hi).trans (w₂.property.2.2 i hi).symm

private def piEquivHomeomorph {α β : Type*} (e : α ≃ β) : (α → ℝ) ≃ₜ (β → ℝ) where
  toFun f b := f (e.symm b); invFun g a := g (e a)
  left_inv _ := funext fun _ ↦ by simp
  right_inv _ := funext fun _ ↦ by simp
  continuous_toFun := continuous_pi fun b ↦ continuous_apply (e.symm b)
  continuous_invFun := continuous_pi fun a ↦ continuous_apply (e a)

private lemma hasCoveringDimLE_simplexFace {r k : ℕ} {s : Finset (Fin r)} (hs : s.card ≤ k + 1) :
    HasCoveringDimLE (simplexFace r s) k := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · have := isEmpty_simplexFace_empty r; exact hasCoveringDimLT_of_isEmpty _ _
  · let s' := s.erase j₀
    have hs'_card : s'.card ≤ k := by dsimp [s']; have := Finset.card_erase_add_one hj₀; omega
    let π : simplexFace r s → (s' → ℝ) := fun w j ↦ w.val j.val
    have hπ_cont : Continuous π :=
      continuous_pi fun j ↦ (continuous_apply j.val).comp continuous_subtypeVal
    have hπ_inj : Function.Injective π := fun w₁ w₂ heq ↦
      simplexFace_eq_of_erase hj₀ w₁ w₂ fun i hi ↦ congrFun heq ⟨i, hi⟩
    have : CompactSpace (simplexFace r s) :=
      isCompact_iff_compactSpace.mp (isCompact_simplexFace r s)
    let homeo : (s' → ℝ) ≃ₜ (Fin s'.card → ℝ) :=
      piEquivHomeomorph (Fintype.equivFinOfCardEq (Fintype.card_coe s'))
    exact (hπ_cont.isClosedEmbedding hπ_inj).hasCoveringDimLE
      (((homeo.hasCoveringDimLE s'.card).mpr (hasCoveringDimLE_pi_real s'.card)).mono hs'_card)

private def simplexSkeleton (r k : ℕ) : Set (Fin r → ℝ) :=
  ⋃ s : {s : Finset (Fin r) // s.card ≤ k + 1}, simplexFace r s.val

private lemma isCompact_simplexSkeleton (r k : ℕ) : IsCompact (simplexSkeleton r k) :=
  isCompact_iUnion fun s ↦ isCompact_simplexFace r s.val

private lemma hasCoveringDimLE_simplexSkeleton (r k : ℕ) :
    HasCoveringDimLE (simplexSkeleton r k) k := by
  let C : {s : Finset (Fin r) // s.card ≤ k + 1} → Set (Fin r → ℝ) := fun s ↦ simplexFace r s.val
  let U : Set (Fin r → ℝ) := ⋃ s, C s
  have hU_eq : simplexSkeleton r k = U := rfl
  let F : {s : Finset (Fin r) // s.card ≤ k + 1} → Set U :=
    fun s ↦ (Subtype.val : U → Fin r → ℝ) ⁻¹' C s
  have hF_cov : (⋃ s, F s) = Set.univ := Set.eq_univ_of_forall fun ⟨_, hw⟩ ↦
    let ⟨s, hws⟩ := Set.mem_iUnion.mp hw; Set.mem_iUnion.mpr ⟨s, hws⟩
  have hdimU : HasCoveringDimLE U k := hasCoveringDimLE_of_finite_closed_cover
    (fun s ↦ (isClosed_simplexFace r s.val).preimage continuous_subtypeVal) hF_cov fun s ↦
      ((Set.subtypePreimageHomeomorph (Set.subset_iUnion C s)).hasCoveringDimLE k).mpr
        (hasCoveringDimLE_simplexFace s.property)
  exact hU_eq ▸ hdimU

private lemma exists_simplexSkeleton_isCoverCompatible {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) {k : ℕ} (hle : coverMinOrder 𝒰 ≤ k) :
    ∃ (r : ℕ) (f : X → simplexSkeleton r k), IsCoverCompatible f 𝒰 := by
  classical
  obtain ⟨𝒱, h𝒱o, h𝒱c, h𝒱r, h𝒱ord⟩ := (coverMinOrder_le_iff h𝒰_open h𝒰_cov).mp hle
  let r := 𝒱.card; let e := 𝒱.equivFin; let V : Fin r → Set X := fun j ↦ (e.symm j).val
  have hVo : ∀ j, IsOpen (V j) := fun j ↦ h𝒱o _ (e.symm j).property
  have hVc : (⋃ j, V j) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (h𝒱c ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨e ⟨A, hA⟩, by simpa [V] using hxA⟩
  obtain ⟨W, _, -, hWc, -, hWcl⟩ :=
    exists_pointFinite_open_closure_subset hVo (pointFinite_of_finite V) hVc
  choose ψ hψ0 hψ1 hψm using fun j : Fin r ↦ exists_continuous_zero_one_of_isClosed
    (hVo j).isClosed_compl isClosed_closure (Set.disjoint_compl_left_iff_subset.mpr (hWcl j))
  let S : X → ℝ := fun x ↦ ∑ j : Fin r, ψ j x
  have hS_pos : ∀ x, 0 < S x := fun x ↦ by
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hWc ▸ Set.mem_univ x)
    exact Finset.sum_pos' (fun l _ ↦ (hψm l x).1)
      ⟨j, Finset.mem_univ j, by rw [hψ1 j (subset_closure hxj)]; exact zero_lt_one⟩
  let α : X → (Fin r → ℝ) := fun x j ↦ ψ j x / S x
  have hα_cont : Continuous α := continuous_pi fun j ↦
    (ψ j).continuous.div (continuous_finsetSum _ fun l _ ↦ (ψ l).continuous) fun x ↦ (hS_pos x).ne'
  have hα_mem : ∀ x, α x ∈ simplexSkeleton r k := fun x ↦ by
    let sx : Finset (Fin r) := Finset.univ.filter fun j ↦ 0 < α x j
    have hsx_sub : (sx : Set (Fin r)) ⊆ {j : Fin r | x ∈ V j} := fun j hj ↦ by
      have hpos : 0 < α x j := (Finset.mem_filter.mp hj).2
      by_contra hxV; simp [α, hψ0 j hxV] at hpos
    have hV_card : {j : Fin r | x ∈ V j}.ncard ≤ k + 1 := by
      have hinj : Function.Injective V := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
      rw [← Set.ncard_image_of_injective _ hinj]
      have himg : V '' {j : Fin r | x ∈ V j} ⊆ {A : Set X | A ∈ 𝒱 ∧ x ∈ A} := by
        rintro A ⟨j, hj, rfl⟩; exact ⟨(e.symm j).property, hj⟩
      have hfin : {A : Set X | A ∈ 𝒱 ∧ x ∈ A}.Finite := by
        refine 𝒱.finite_toSet.subset ?_; rintro A ⟨hA, _⟩; exact hA
      exact (Set.ncard_le_ncard himg hfin).trans (Dynamics.coverOrder_le_iff.mp h𝒱ord x)
    have hsx_card : sx.card ≤ k + 1 := by
      simpa [Set.ncard_coe_finset] using (Set.ncard_le_ncard hsx_sub (Set.toFinite _)).trans hV_card
    refine Set.mem_iUnion.mpr ⟨⟨sx, hsx_card⟩,
      fun j ↦ div_nonneg (hψm j x).1 (hS_pos x).le, ?_, fun j hj ↦ ?_⟩
    · simp_rw [α, ← Finset.sum_div]; exact div_self (hS_pos x).ne'
    · have hle : α x j ≤ 0 := not_lt.mp fun hpos ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
      exact le_antisymm hle (div_nonneg (hψm j x).1 (hS_pos x).le)
  let f : X → simplexSkeleton r k := fun x ↦ ⟨α x, hα_mem x⟩
  refine ⟨r, f, isCoverCompatible_iff.mpr ⟨hα_cont.subtype_mk hα_mem,
    Finset.univ.image fun j : Fin r ↦ {w : simplexSkeleton r k | 0 < w.val j}, ?_, ?_, ?_⟩⟩
  · intro O hO; rcases Finset.mem_image.mp hO with ⟨j, _, rfl⟩
    exact isOpen_lt continuous_const ((continuous_apply j).comp continuous_subtypeVal)
  · rintro _ ⟨x, rfl⟩; obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hWc ▸ Set.mem_univ x)
    exact Set.mem_iUnion₂.mpr ⟨{w : simplexSkeleton r k | 0 < w.val j},
      Finset.mem_image_of_mem _ (Finset.mem_univ j),
      div_pos (by rw [hψ1 j (subset_closure hxj)]; exact zero_lt_one) (hS_pos x)⟩
  · intro O hO; rcases Finset.mem_image.mp hO with ⟨j, _, rfl⟩
    obtain ⟨U, hU, hVU⟩ := h𝒱r (V j) (e.symm j).property
    refine ⟨U, hU, fun x hx ↦ hVU ?_⟩
    by_contra hxV; have hpos : 0 < α x j := hx; simp [α, hψ0 j hxV] at hpos

/-- **Nerve realization characterization**: on a normal space $X$, for every finite open cover
$\mathcal{U}$ of $X$ and $k \in \mathbb{N}$, `coverMinOrder 𝒰 ≤ k` if and only if there exists a
compact metric space $K$ with $\dim K = k$ and a map $f : X \to K$ compatible with $\mathcal{U}$. -/
theorem coverMinOrder_le_iff_exists_isCoverCompatible {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) {k : ℕ} :
    coverMinOrder 𝒰 ≤ k ↔
      ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K) (f : X → K),
        coveringDim K = k ∧ IsCoverCompatible f 𝒰 := by
  constructor
  · intro hle
    obtain ⟨r, f₀, hf₀⟩ := exists_simplexSkeleton_isCoverCompatible h𝒰_open h𝒰_cov hle
    let A := simplexSkeleton r k; let B := Set.Icc (0 : Fin k → ℝ) 1; let K := A ⊕ B
    let _ : MetricSpace K := Metric.metricSpaceSum
    have : CompactSpace A := isCompact_iff_compactSpace.mp (isCompact_simplexSkeleton r k)
    have : CompactSpace B := isCompact_iff_compactSpace.mp isCompact_Icc
    have : CompactSpace K := inferInstance
    have hK_le : HasCoveringDimLE K k := by
      let F : Bool → Set K := fun b ↦ if b then Set.range Sum.inl else Set.range Sum.inr
      have hFc : ∀ b : Bool, IsClosed (F b) := fun b ↦ by
        cases b
        · exact IsClosedEmbedding.inr.isClosed_range
        · exact IsClosedEmbedding.inl.isClosed_range
      have hFcov : (⋃ b : Bool, F b) = Set.univ := Set.eq_univ_of_forall fun p ↦ by
        rcases p with a | b
        · exact Set.mem_iUnion.mpr ⟨true, ⟨a, rfl⟩⟩
        · exact Set.mem_iUnion.mpr ⟨false, ⟨b, rfl⟩⟩
      refine hasCoveringDimLE_of_finite_closed_cover hFc hFcov fun b ↦ ?_
      cases b
      · exact (IsClosedEmbedding.inr.toHomeomorph.hasCoveringDimLE k).mp
          (hasCoveringDimLE_unitCube_pi k)
      · exact (IsClosedEmbedding.inl.toHomeomorph.hasCoveringDimLE k).mp
          (hasCoveringDimLE_simplexSkeleton r k)
    have hK_nlt : ¬ HasCoveringDimLT K k := fun hlt ↦
      not_hasCoveringDimLT_unitCube_pi k (IsClosedEmbedding.inr.hasCoveringDimLT hlt)
    classical obtain ⟨hf₀_cont, 𝒱₀, h𝒱₀o, h𝒱₀c, h𝒱₀r⟩ := isCoverCompatible_iff.mp hf₀
    refine ⟨K, inferInstance, inferInstance, Sum.inl ∘ f₀, coveringDim_eq k hK_le hK_nlt,
      isCoverCompatible_iff.mpr ⟨continuous_inl.comp hf₀_cont, 𝒱₀.image (Sum.inl '' ·), ?_, ?_,
        ?_⟩⟩
    · intro V hV; rcases Finset.mem_image.mp hV with ⟨V₀, hV₀, rfl⟩
      exact IsOpenEmbedding.inl.isOpenMap V₀ (h𝒱₀o V₀ hV₀)
    · rintro _ ⟨x, rfl⟩; obtain ⟨V₀, hV₀, hxV₀⟩ := Set.mem_iUnion₂.mp (h𝒱₀c (Set.mem_range_self x))
      exact Set.mem_iUnion₂.mpr ⟨Sum.inl '' V₀, Finset.mem_image_of_mem _ hV₀, f₀ x, hxV₀, rfl⟩
    · intro V hV; rcases Finset.mem_image.mp hV with ⟨V₀, hV₀, rfl⟩
      obtain ⟨U, hU, hsub⟩ := h𝒱₀r V₀ hV₀
      exact ⟨U, hU, by
        simpa [Set.preimage_comp, Set.preimage_image_eq _ Sum.inl_injective] using hsub⟩
  · rintro ⟨K, _, _, f, hK_dim, hf⟩
    exact coverMinOrder_le_of_isCoverCompatible_totallyNormal (coveringDim_le_iff.mp hK_dim.le) hf

/-- Sharpness witness for `[T2Space K]` in `Topology.coverMinOrder_le_of_isCoverCompatible`:
on $X = [0, 1]^2$, equipping `Option X` with the topology where `none` has `Set.univ` as its sole
open neighborhood gives compact non-Hausdorff $K$ with $\dim K = 0$ and `Option.some : X → K`
compatible with a finite open cover of $X$ of `coverMinOrder = 2`. -/
theorem not_coverMinOrder_le_of_isCoverCompatible_nonHausdorff :
    ∃ (tK : TopologicalSpace (Option (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1))),
      @CompactSpace _ tK ∧ @coveringDim _ tK = 0 ∧ ¬ @T2Space _ tK ∧
      ∃ 𝒰 : Finset (Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)),
        (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ ∧
        coverMinOrder 𝒰 = 2 ∧
        @IsCoverCompatible (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)
          (Option (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) _ tK Option.some 𝒰 := by
  let X := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1
  let tK : TopologicalSpace (Option X) :=
    { IsOpen := fun s ↦ IsOpen (Option.some ⁻¹' s) ∧ (none ∈ s → s = Set.univ)
      isOpen_univ := ⟨isOpen_univ, fun _ ↦ rfl⟩
      isOpen_inter := fun s t hs ht ↦
        ⟨hs.1.inter ht.1, fun ⟨hs0, ht0⟩ ↦ by rw [hs.2 hs0, ht.2 ht0, Set.univ_inter]⟩
      isOpen_sUnion := fun S hS ↦
        ⟨by rw [Set.preimage_sUnion]; exact isOpen_biUnion fun s hs ↦ (hS s hs).1,
          fun ⟨s, hs, hs0⟩ ↦ Set.eq_univ_of_univ_subset
            ((hS s hs).2 hs0 ▸ Set.subset_sUnion_of_mem hs)⟩ }
  have hcomp : @CompactSpace (Option X) tK := by
    let _ : TopologicalSpace (Option X) := tK
    refine ⟨isCompact_iff_finite_subcover.mpr fun U hUo hUcov ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hUcov (Set.mem_univ none))
    exact ⟨{i₀}, fun z _ ↦ Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀,
      ((hUo i₀).2 hi₀).symm ▸ Set.mem_univ z⟩⟩
  have hdimK : @coveringDim (Option X) tK = 0 := by
    let _ : TopologicalSpace (Option X) := tK
    refine coveringDim_eq_zero_of_hasCoveringDimLE_zero fun k U hUo hUcov ↦ ?_
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hUcov ▸ Set.mem_univ none)
    have hUi₀ : U i₀ = Set.univ := (hUo i₀).2 hi₀; classical
    refine ⟨fun i ↦ if i = i₀ then Set.univ else ∅,
      fun i ↦ by dsimp only; split_ifs <;> [exact isOpen_univ; exact isOpen_empty],
      fun i ↦ by dsimp only; split_ifs with h <;>
        [exact h ▸ hUi₀ ▸ Set.Subset.rfl; exact Set.empty_subset _],
      Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr ⟨i₀, by simp⟩, fun z ↦ ?_⟩
    rw [show {i : Fin k | z ∈ if i = i₀ then (Set.univ : Set (Option X)) else ∅} = {i₀} by
      ext i; by_cases h : i = i₀ <;> simp [h]]; simp
  have hnotT2 : ¬ @T2Space (Option X) tK := fun hT2 ↦ by
    let x₀ : X := (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)
    obtain ⟨U, V, hUo, _, h0U, hxV, hUV⟩ :=
      @t2_separation (Option X) tK hT2 none (some x₀) (by simp)
    exact Set.disjoint_left.mp hUV ((hUo.2 h0U).symm ▸ Set.mem_univ (some x₀)) hxV
  let e : X ≃ₜ Set.Icc (0 : Fin 2 → ℝ) 1 :=
    { toFun := fun p ↦ ⟨![p.1.val, p.2.val],
        fun i ↦ by fin_cases i <;> [exact p.1.property.1; exact p.2.property.1],
        fun i ↦ by fin_cases i <;> [exact p.1.property.2; exact p.2.property.2]⟩
      invFun := fun q ↦ (⟨q.val 0, q.property.1 0, q.property.2 0⟩, ⟨q.val 1, q.property.1 1,
          q.property.2 1⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun q ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> rfl
      continuous_toFun := (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_subtypeVal.comp continuous_fst
        · exact continuous_subtypeVal.comp continuous_snd).subtype_mk _
      continuous_invFun := Continuous.prodMk
        ((continuous_apply 0).comp continuous_subtypeVal |>.subtype_mk _)
        ((continuous_apply 1).comp continuous_subtypeVal |>.subtype_mk _) }
  have hX_nlt : ¬ HasCoveringDimLT X 2 := fun hlt ↦
    not_hasCoveringDimLT_unitCube_pi 2 ((e.hasCoveringDimLT 2).mp hlt)
  rw [hasCoveringDimLT_iff] at hX_nlt; push Not at hX_nlt
  obtain ⟨m, U, hUo, hUcov, hno⟩ := hX_nlt; classical
  let 𝒰 : Finset (Set X) := Finset.univ.image U
  have h𝒰_open : ∀ A ∈ 𝒰, IsOpen A := fun A hA ↦ by
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩; exact hUo i
  have h𝒰_cov : (⋃ A ∈ 𝒰, A) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hUcov ▸ Set.mem_univ x)
    exact Set.mem_iUnion₂.mpr ⟨U i, Finset.mem_image_of_mem U (Finset.mem_univ i), hxi⟩
  have h𝒰_ge : 2 ≤ coverMinOrder 𝒰 := by
    by_contra! hlt
    obtain ⟨V, hVo, hVsub, hVcov, hVcard⟩ := exists_open_shrinking_of_coverMinOrder_le hUo hUcov
      fun _ _ ↦ show coverMinOrder (Finset.univ.image U) ≤ 1 from Nat.lt_succ_iff.mp hlt
    obtain ⟨x, hx⟩ := hno V hVo hVsub hVcov; exact absurd (hVcard x) (not_le_of_gt hx)
  have hX_le2 : HasCoveringDimLE X 2 := (e.hasCoveringDimLE 2).mpr (hasCoveringDimLE_unitCube_pi 2)
  have h𝒰_eq : coverMinOrder 𝒰 = 2 :=
    le_antisymm (coverMinOrder_le_of_hasCoveringDimLE hX_le2 h𝒰_open h𝒰_cov) h𝒰_ge
  have hcompat : @IsCoverCompatible X (Option X) _ tK Option.some 𝒰 := by
    let _ : TopologicalSpace (Option X) := tK
    refine isCoverCompatible_iff.mpr ⟨continuous_def.mpr fun s hs ↦ hs.1,
      𝒰.image (Option.some '' ·), ?_, ?_, ?_⟩
    · intro A hA; rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
      refine ⟨?_, fun hnone ↦ by rcases hnone with ⟨_, _, h⟩; exact absurd h (by simp)⟩
      rw [Set.preimage_image_eq B (@Option.some_injective X)]; exact h𝒰_open B hB
    · rintro _ ⟨x, rfl⟩; obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp (h𝒰_cov ▸ Set.mem_univ x)
      exact Set.mem_iUnion₂.mpr ⟨Option.some '' B, Finset.mem_image_of_mem _ hB, x, hxB, rfl⟩
    · intro A hA; rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
      exact ⟨B, hB, by rw [Set.preimage_image_eq B (@Option.some_injective X)]⟩
  exact ⟨tK, hcomp, hdimK, hnotT2, 𝒰, h𝒰_open, h𝒰_cov, h𝒰_eq, hcompat⟩
end NerveRealization

section JoinSubadditivity

private lemma hasCoveringDimLE_simplexSkeleton_prod (r₁ k₁ r₂ k₂ : ℕ) :
    HasCoveringDimLE (simplexSkeleton r₁ k₁ × simplexSkeleton r₂ k₂) (k₁ + k₂) := by
  classical
  let idx₁ := {s : Finset (Fin r₁) // s.card ≤ k₁ + 1}
  let idx₂ := {s : Finset (Fin r₂) // s.card ≤ k₂ + 1}
  let F : idx₁ × idx₂ → Set (simplexSkeleton r₁ k₁ × simplexSkeleton r₂ k₂) := fun p ↦
    {q | q.1.val ∈ simplexFace r₁ p.1.val ∧ q.2.val ∈ simplexFace r₂ p.2.val}
  have hF_closed : ∀ p, IsClosed (F p) := fun p ↦
    ((isClosed_simplexFace r₁ p.1.val).preimage (continuous_subtypeVal.comp continuous_fst)).inter
      ((isClosed_simplexFace r₂ p.2.val).preimage (continuous_subtypeVal.comp continuous_snd))
  have hF_cov : (⋃ p, F p) = Set.univ := Set.eq_univ_of_forall fun ⟨⟨_, hw₁⟩, ⟨_, hw₂⟩⟩ ↦
    let ⟨s₁, hs₁⟩ := Set.mem_iUnion.mp hw₁; let ⟨s₂, hs₂⟩ := Set.mem_iUnion.mp hw₂
    Set.mem_iUnion.mpr ⟨(s₁, s₂), hs₁, hs₂⟩
  refine hasCoveringDimLE_of_finite_closed_cover hF_closed hF_cov fun ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ ↦ ?_
  let eF : F (⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩) ≃ₜ (simplexFace r₁ s₁ × simplexFace r₂ s₂) :=
    { toFun := fun q ↦ (⟨q.val.1.val, q.property.1⟩, ⟨q.val.2.val, q.property.2⟩)
      invFun := fun q ↦ ⟨(⟨q.1.val, Set.mem_iUnion.mpr ⟨⟨s₁, hs₁⟩, q.1.property⟩⟩,
        ⟨q.2.val, Set.mem_iUnion.mpr ⟨⟨s₂, hs₂⟩, q.2.property⟩⟩), q.1.property, q.2.property⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      continuous_toFun := Continuous.prodMk
        ((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).subtype_mk _)
        ((continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)).subtype_mk _)
      continuous_invFun := (Continuous.prodMk
        ((continuous_subtypeVal.comp continuous_fst).subtype_mk _)
        ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)).subtype_mk _ }
  rw [eF.hasCoveringDimLE]
  rcases s₁.eq_empty_or_nonempty with rfl | ⟨j₁, hj₁⟩
  · have : IsEmpty (simplexFace r₁ ∅ × simplexFace r₂ s₂) :=
      ⟨fun ⟨w₁, _⟩ ↦ (isEmpty_simplexFace_empty r₁).false w₁⟩
    exact hasCoveringDimLT_of_isEmpty _ _
  rcases s₂.eq_empty_or_nonempty with rfl | ⟨j₂, hj₂⟩
  · have : IsEmpty (simplexFace r₁ s₁ × simplexFace r₂ ∅) :=
      ⟨fun ⟨_, w₂⟩ ↦ (isEmpty_simplexFace_empty r₂).false w₂⟩
    exact hasCoveringDimLT_of_isEmpty _ _
  let s₁' := s₁.erase j₁; let s₂' := s₂.erase j₂
  have hcard : s₁'.card + s₂'.card ≤ k₁ + k₂ := by
    dsimp [s₁', s₂']
    have h1 := Finset.card_erase_add_one hj₁; have h2 := Finset.card_erase_add_one hj₂; omega
  let π : simplexFace r₁ s₁ × simplexFace r₂ s₂ → (s₁' ⊕ s₂' → ℝ) := fun q ↦
    Sum.elim (fun i ↦ q.1.val i.val) (fun j ↦ q.2.val j.val)
  have hπ_cont : Continuous π := continuous_pi fun i ↦ by
    rcases i with i | j
    · exact (continuous_apply i.val).comp (continuous_subtypeVal.comp continuous_fst)
    · exact (continuous_apply j.val).comp (continuous_subtypeVal.comp continuous_snd)
  have hπ_inj : Function.Injective π := fun q₁ q₂ heq ↦ Prod.ext
    (simplexFace_eq_of_erase hj₁ q₁.1 q₂.1 fun i hi ↦ congrFun heq (Sum.inl ⟨i, hi⟩))
    (simplexFace_eq_of_erase hj₂ q₁.2 q₂.2 fun j hj ↦ congrFun heq (Sum.inr ⟨j, hj⟩))
  have : CompactSpace (simplexFace r₁ s₁) :=
    isCompact_iff_compactSpace.mp (isCompact_simplexFace r₁ s₁)
  have : CompactSpace (simplexFace r₂ s₂) :=
    isCompact_iff_compactSpace.mp (isCompact_simplexFace r₂ s₂)
  let homeo : (s₁' ⊕ s₂' → ℝ) ≃ₜ (Fin (s₁'.card + s₂'.card) → ℝ) :=
    piEquivHomeomorph (Fintype.equivFinOfCardEq (by simp [Fintype.card_sum]))
  exact (hπ_cont.isClosedEmbedding hπ_inj).hasCoveringDimLE
    (((homeo.hasCoveringDimLE _).mpr (hasCoveringDimLE_pi_real _)).mono hcard)

/-- **Subadditivity under binary cover join**: on a normal space $X$, for any finite open covers
$\mathcal{U}, \mathcal{V}$ of $X$,
`coverMinOrder (finsetCoverInter 𝒰 𝒱) ≤ coverMinOrder 𝒰 + coverMinOrder 𝒱`. -/
theorem coverMinOrder_finsetCoverInter_le {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {𝒰 𝒱 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ)
    (h𝒱_open : ∀ V ∈ 𝒱, IsOpen V) (h𝒱_cov : (⋃ V ∈ 𝒱, V) = Set.univ) :
    coverMinOrder (finsetCoverInter 𝒰 𝒱) ≤ coverMinOrder 𝒰 + coverMinOrder 𝒱 := by
  obtain ⟨r₁, f₁, hf₁⟩ := exists_simplexSkeleton_isCoverCompatible h𝒰_open h𝒰_cov le_rfl
  obtain ⟨r₂, f₂, hf₂⟩ := exists_simplexSkeleton_isCoverCompatible h𝒱_open h𝒱_cov le_rfl
  exact coverMinOrder_le_of_isCoverCompatible_totallyNormal
    (hasCoveringDimLE_simplexSkeleton_prod r₁ (coverMinOrder 𝒰) r₂ (coverMinOrder 𝒱))
    (hf₁.finsetCoverInter hf₂)

/-- **Subadditivity under finite indexed cover join**: on a normal space $X$, for any
$n$-tuple of finite open covers $(\mathcal{U}_i)_{i \in \mathrm{Fin}\,n}$ of $X$,
`coverMinOrder (finsetCoverInterFin 𝒰) ≤ ∑ i, coverMinOrder (𝒰 i)`. -/
theorem coverMinOrder_finsetCoverInterFin_le {X : Type*} [TopologicalSpace X] [NormalSpace X] :
    ∀ {n : ℕ} {𝒰 : Fin n → Finset (Set X)},
      (∀ i, ∀ U ∈ 𝒰 i, IsOpen U) → (∀ i, (⋃ U ∈ 𝒰 i, U) = Set.univ) →
      coverMinOrder (finsetCoverInterFin 𝒰) ≤ ∑ i, coverMinOrder (𝒰 i)
  | 0, 𝒰, _, _ => by
    have hsub : finsetCoverInterFin 𝒰 = {Set.univ} := by
      ext W; simp only [mem_finsetCoverInterFin_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, hW⟩ ↦ hW ▸ Set.iInter_of_empty _,
        fun hW ↦ ⟨Fin.elim0, fun i ↦ i.elim0, hW ▸ Set.iInter_of_empty _⟩⟩
    have hord : Dynamics.coverOrder ({Set.univ} : Finset (Set X)) ≤ 1 :=
      Dynamics.coverOrder_le_of_forall _ fun x ↦ by
        rw [show {U : Set X | U ∈ ({Set.univ} : Finset (Set X)) ∧ x ∈ U} = {Set.univ} by
          ext U; simp only [Set.mem_ofPred_eq, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Set.mem_univ x⟩⟩]; simp
    have hdim : Dynamics.coverDim ({Set.univ} : Finset (Set X)) ≤ 1 :=
      (Dynamics.coverDim_le_coverOrder (fun U hU ↦ (Finset.mem_singleton.mp hU) ▸ isOpen_univ)
        (by simp)).trans hord
    rw [hsub, coverMinOrder_def, Fin.sum_univ_zero]; omega
  | n + 1, 𝒰, h𝒰_open, h𝒰_cov => by
    let 𝒰₀ : Fin n → Finset (Set X) := fun i ↦ 𝒰 i.castSucc
    have h𝒰₀o : ∀ i, ∀ U ∈ 𝒰₀ i, IsOpen U := fun i ↦ h𝒰_open i.castSucc
    have h𝒰₀c : ∀ i, (⋃ U ∈ 𝒰₀ i, U) = Set.univ := fun i ↦ h𝒰_cov i.castSucc
    have hjoin_eq : finsetCoverInterFin 𝒰 =
        finsetCoverInter (finsetCoverInterFin 𝒰₀) (𝒰 (Fin.last n)) := by
      ext W; simp only [mem_finsetCoverInterFin_iff, mem_finsetCoverInter_iff]; constructor
      · rintro ⟨f, hf, rfl⟩
        refine ⟨⋂ i : Fin n, f i.castSucc, ⟨fun i ↦ f i.castSucc, fun i ↦ hf i.castSucc, rfl⟩,
          f (Fin.last n), hf (Fin.last n), ?_⟩
        ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_succ']
      · rintro ⟨_, ⟨g, hg, rfl⟩, A, hA, rfl⟩
        refine ⟨Fin.snoc g A, Fin.lastCases (by simpa using hA) (fun i ↦ by simpa [𝒰₀] using hg i),
          ?_⟩
        ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_succ',
          Fin.snoc_last, Fin.snoc_castSucc]
    rw [hjoin_eq]
    have hle := coverMinOrder_finsetCoverInter_le
      (fun _ hW ↦ isOpen_mem_finsetCoverInterFin h𝒰₀o hW) (iUnion_finsetCoverInterFin_eq_univ h𝒰₀c)
      (h𝒰_open (Fin.last n)) (h𝒰_cov (Fin.last n))
    rw [Fin.sum_univ_castSucc]
    exact hle.trans (Nat.add_le_add_right (coverMinOrder_finsetCoverInterFin_le h𝒰₀o h𝒰₀c) _)

private lemma coverMinOrder_pair_le_one {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAo : IsOpen A) (hBo : IsOpen B) (hcov : A ∪ B = Set.univ) :
    coverMinOrder ({A, B} : Finset (Set X)) ≤ 1 := by
  classical
  have ho : ∀ U ∈ ({A, B} : Finset (Set X)), IsOpen U := fun U hU ↦
    (Finset.mem_insert.mp hU).elim (fun h ↦ h ▸ hAo) fun h ↦ (Finset.mem_singleton.mp h) ▸ hBo
  have hc : (⋃ U ∈ ({A, B} : Finset (Set X)), U) = Set.univ := by
    simpa [Set.iUnion_or, Set.iUnion_union_distrib] using hcov
  refine (coverMinOrder_le_iff ho hc).mpr ⟨{A, B}, ho, hc, fun U hU ↦ ⟨U, hU, Set.Subset.rfl⟩,
    Dynamics.coverOrder_le_of_forall _ fun x ↦ ?_⟩
  have hsub : {U : Set X | U ∈ ({A, B} : Finset (Set X)) ∧ x ∈ U} ⊆
      ({A, B} : Finset (Set X)) := by rintro U ⟨hU, _⟩; exact hU
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]; exact (Finset.card_insert_le A {B}).trans (by simp)

/-- Sharpness witness for `[NormalSpace X]` in `Topology.coverMinOrder_finsetCoverInter_le`:
on the non-normal space `ZeroPointNat`, there exist two-element open covers $\mathcal{U},
\mathcal{V}$ with `coverMinOrder 𝒰 + coverMinOrder 𝒱 < coverMinOrder (finsetCoverInter 𝒰 𝒱)`. -/
theorem not_coverMinOrder_finsetCoverInter_le_zeroPointNat :
    ∃ 𝒰 𝒱 : Finset (Set ZeroPointNat),
      (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ ∧
      (∀ V ∈ 𝒱, IsOpen V) ∧ (⋃ V ∈ 𝒱, V) = Set.univ ∧
      coverMinOrder 𝒰 + coverMinOrder 𝒱 < coverMinOrder (finsetCoverInter 𝒰 𝒱) := by
  classical
  let toN : ZeroPointNat → ℕ := id; let ofN : ℕ → ZeroPointNat := id
  let U₀ : Set ZeroPointNat := {x | toN x = 0 ∨ toN x % 2 = 0}
  let U₁ : Set ZeroPointNat := {x | toN x = 0 ∨ toN x % 2 = 1}
  let V₀ : Set ZeroPointNat := {x | toN x = 0 ∨ (toN x / 2) % 2 = 0}
  let V₁ : Set ZeroPointNat := {x | toN x = 0 ∨ (toN x / 2) % 2 = 1}
  let 𝒰 : Finset (Set ZeroPointNat) := {U₀, U₁}; let 𝒱 : Finset (Set ZeroPointNat) := {V₀, V₁}
  have hUo : IsOpen U₀ ∧ IsOpen U₁ :=
    ⟨ZeroPointNat.isOpen_iff.mpr fun _ ↦ Or.inl rfl, ZeroPointNat.isOpen_iff.mpr fun _ ↦ Or.inl rfl⟩
  have hVo : IsOpen V₀ ∧ IsOpen V₁ :=
    ⟨ZeroPointNat.isOpen_iff.mpr fun _ ↦ Or.inl rfl, ZeroPointNat.isOpen_iff.mpr fun _ ↦ Or.inl rfl⟩
  have hUcov : U₀ ∪ U₁ = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    rcases show toN x % 2 = 0 ∨ toN x % 2 = 1 by omega with h | h <;>
      [exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)]
  have hVcov : V₀ ∪ V₁ = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    rcases show (toN x / 2) % 2 = 0 ∨ (toN x / 2) % 2 = 1 by omega with h | h <;>
      [exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)]
  have h𝒰o : ∀ U ∈ 𝒰, IsOpen U := fun U hU ↦
    (Finset.mem_insert.mp hU).elim (fun h ↦ h ▸ hUo.1) fun h ↦ (Finset.mem_singleton.mp h) ▸ hUo.2
  have h𝒱o : ∀ V ∈ 𝒱, IsOpen V := fun V hV ↦
    (Finset.mem_insert.mp hV).elim (fun h ↦ h ▸ hVo.1) fun h ↦ (Finset.mem_singleton.mp h) ▸ hVo.2
  have h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ := by
    simpa [𝒰, Set.iUnion_or, Set.iUnion_union_distrib] using hUcov
  have h𝒱c : (⋃ V ∈ 𝒱, V) = Set.univ := by
    simpa [𝒱, Set.iUnion_or, Set.iUnion_union_distrib] using hVcov
  have h1 : coverMinOrder 𝒰 ≤ 1 := coverMinOrder_pair_le_one hUo.1 hUo.2 hUcov
  have h2 : coverMinOrder 𝒱 ≤ 1 := coverMinOrder_pair_le_one hVo.1 hVo.2 hVcov
  have hge3 : 3 ≤ coverMinOrder (finsetCoverInter 𝒰 𝒱) := by
    by_contra! hlt
    obtain ⟨𝒲, h𝒲o, h𝒲c, h𝒲r, h𝒲ord⟩ := (coverMinOrder_le_iff
      (fun _ h ↦ isOpen_mem_finsetCoverInter h𝒰o h𝒱o h)
      (iUnion_finsetCoverInter_eq_univ h𝒰c h𝒱c)).mp
      (show coverMinOrder (finsetCoverInter 𝒰 𝒱) ≤ 2 by omega)
    let p : Fin 4 → ℕ := ![1, 2, 3, 4]
    choose W hWm hpW using fun m : Fin 4 ↦ show ∃ W, W ∈ 𝒲 ∧ ofN (p m) ∈ W by
      obtain ⟨W, hW, hp⟩ := Set.mem_iUnion₂.mp (h𝒲c ▸ Set.mem_univ (ofN (p m)))
      exact ⟨W, hW, hp⟩
    have hWinj : Function.Injective W := fun a b hab ↦ by
      by_contra hne
      obtain ⟨A, hA, hWA⟩ := h𝒲r (W a) (hWm a)
      obtain ⟨U, hU, V, hV, rfl⟩ := mem_finsetCoverInter_iff.mp hA
      have hpa : ofN (p a) ∈ U ∩ V := hWA (hpW a)
      have hpb : ofN (p b) ∈ U ∩ V := hWA (hab ▸ hpW b)
      have hpa0 : p a ≠ 0 := by fin_cases a <;> decide
      have hpb0 : p b ≠ 0 := by fin_cases b <;> decide
      have hmod2 : p a % 2 = p b % 2 := by
        rcases show U = U₀ ∨ U = U₁ by simpa [𝒰] using hU with rfl | rfl
        · have ha : p a = 0 ∨ p a % 2 = 0 := hpa.1
          have hb : p b = 0 ∨ p b % 2 = 0 := hpb.1
          omega
        · have ha : p a = 0 ∨ p a % 2 = 1 := hpa.1
          have hb : p b = 0 ∨ p b % 2 = 1 := hpb.1
          omega
      have hdiv2 : (p a / 2) % 2 = (p b / 2) % 2 := by
        rcases show V = V₀ ∨ V = V₁ by simpa [𝒱] using hV with rfl | rfl
        · have ha : p a = 0 ∨ (p a / 2) % 2 = 0 := hpa.2
          have hb : p b = 0 ∨ (p b / 2) % 2 = 0 := hpb.2
          omega
        · have ha : p a = 0 ∨ (p a / 2) % 2 = 1 := hpa.2
          have hb : p b = 0 ∨ (p b / 2) % 2 = 1 := hpb.2
          omega
      fin_cases a <;> fin_cases b <;> simp [p] at hmod2 hdiv2 hne
    have hsub : Set.range W ⊆ {A : Set ZeroPointNat | A ∈ 𝒲 ∧ (0 : ZeroPointNat) ∈ A} := by
      rintro A ⟨m, rfl⟩
      exact ⟨hWm m, ZeroPointNat.isOpen_iff.mp (h𝒲o (W m) (hWm m)) ⟨ofN (p m), hpW m⟩⟩
    have hfin : {A : Set ZeroPointNat | A ∈ 𝒲 ∧ (0 : ZeroPointNat) ∈ A}.Finite := by
      refine 𝒲.finite_toSet.subset ?_; rintro A ⟨hA, _⟩; exact hA
    have h4 : 4 ≤ {A : Set ZeroPointNat | A ∈ 𝒲 ∧ (0 : ZeroPointNat) ∈ A}.ncard := by
      have hcard : (Set.range W).ncard = 4 := by
        rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ hWinj, Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      exact hcard ▸ Set.ncard_le_ncard hsub hfin
    have h3 : {A : Set ZeroPointNat | A ∈ 𝒲 ∧ (0 : ZeroPointNat) ∈ A}.ncard ≤ 3 :=
      Dynamics.coverOrder_le_iff.mp h𝒲ord 0
    omega
  exact ⟨𝒰, 𝒱, h𝒰o, h𝒰c, h𝒱o, h𝒱c, by omega⟩
end JoinSubadditivity

section BinaryRefinementAndWeights

/-- **Binary open-cover refinement**: on a normal space $X$, every nonempty finite open cover
$\mathcal{U}$ of $X$ is refined by the finite join of $r$ binary open covers $\{U_j, V_j\}$ with
$U_j \cup V_j = X$ (and every boolean slice lies in some $A \in \mathcal{U}$). -/
theorem exists_binary_open_cover_refinement {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {𝒰 : Finset (Set X)} (h𝒰_open : ∀ A ∈ 𝒰, IsOpen A)
    (h𝒰_cov : (⋃ A ∈ 𝒰, A) = Set.univ) (h𝒰_ne : 𝒰.Nonempty) :
    ∃ (r : ℕ) (U V : Fin r → Set X),
      (∀ j, IsOpen (U j) ∧ IsOpen (V j) ∧ U j ∪ V j = Set.univ) ∧
      (∀ W ∈ finsetCoverInterFin fun j ↦ {U j, V j}, ∃ A ∈ 𝒰, W ⊆ A) ∧
      (∀ σ : Fin r → Bool, ∃ A ∈ 𝒰, (⋂ j, if σ j then U j else V j) ⊆ A) := by
  classical
  let r := 𝒰.card; let e := 𝒰.equivFin; let U : Fin r → Set X := fun j ↦ (e.symm j).val
  have hUo : ∀ j, IsOpen (U j) := fun j ↦ h𝒰_open _ (e.symm j).property
  have hUc : (⋃ j, U j) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (h𝒰_cov ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨e ⟨A, hA⟩, by simpa [U] using hxA⟩
  obtain ⟨W, _, -, hWc, -, hWcl⟩ :=
    exists_pointFinite_open_closure_subset hUo (pointFinite_of_finite U) hUc
  let V : Fin r → Set X := fun j ↦ (closure (W j))ᶜ
  obtain ⟨A₀, hA₀⟩ := h𝒰_ne
  refine ⟨r, U, V, fun j ↦ ⟨hUo j, isClosed_closure.isOpen_compl, Set.eq_univ_of_forall fun x ↦
      by_cases (fun hx : x ∈ closure (W j) ↦ Or.inl (hWcl j hx)) Or.inr⟩, fun B hB ↦ ?_,
    fun σ ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := mem_finsetCoverInterFin_iff.mp hB
    by_cases hex : ∃ j, f j = U j
    · obtain ⟨j, hj⟩ := hex; exact ⟨U j, (e.symm j).property, hj ▸ Set.iInter_subset f j⟩
    · push Not at hex
      have hallV : ∀ j, f j = V j := fun j ↦
        (Finset.mem_insert.mp (hf j)).elim (fun h ↦ absurd h (hex j)) Finset.mem_singleton.mp
      refine ⟨A₀, hA₀, fun x hx ↦ False.elim ?_⟩
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hWc ▸ Set.mem_univ x)
      exact (hallV j ▸ Set.mem_iInter.mp hx j) (subset_closure hxj)
  · by_cases hex : ∃ j, σ j = true
    · obtain ⟨j, hj⟩ :=
        hex; exact ⟨U j, (e.symm j).property, (Set.iInter_subset _ j).trans (by simp [hj])⟩
    · push Not at hex
      refine ⟨A₀, hA₀, fun x hx ↦ False.elim ?_⟩
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hWc ▸ Set.mem_univ x)
      have hfalse : σ j = false := Bool.eq_false_iff.mpr (hex j)
      exact (by simpa [hfalse] using Set.mem_iInter.mp hx j : x ∈ V j) (subset_closure hxj)

/-- Nonempty-space form of `Topology.exists_binary_open_cover_refinement`, removing the explicit
`𝒰.Nonempty` hypothesis when `[Nonempty X]`. -/
theorem exists_binary_open_cover_refinement_of_nonempty {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [Nonempty X] {𝒰 : Finset (Set X)} (h𝒰_open : ∀ A ∈ 𝒰, IsOpen A)
    (h𝒰_cov : (⋃ A ∈ 𝒰, A) = Set.univ) :
    ∃ (r : ℕ) (U V : Fin r → Set X),
      (∀ j, IsOpen (U j) ∧ IsOpen (V j) ∧ U j ∪ V j = Set.univ) ∧
      (∀ W ∈ finsetCoverInterFin fun j ↦ {U j, V j}, ∃ A ∈ 𝒰, W ⊆ A) ∧
      (∀ σ : Fin r → Bool, ∃ A ∈ 𝒰, (⋂ j, if σ j then U j else V j) ⊆ A) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨A, hA, _⟩ := Set.mem_iUnion₂.mp (h𝒰_cov ▸ Set.mem_univ x)
  exact exists_binary_open_cover_refinement h𝒰_open h𝒰_cov ⟨A, hA⟩

section BinaryCoverWeight
variable {X : Type*} [PseudoMetricSpace X]

/-- Normalized distance weight associated to a pair $(U, V)$ of subsets of a pseudometric space
$X$: $\varphi_{U, V}(x) = \delta_V(x) / (\delta_V(x) + \delta_U(x))$. -/
noncomputable def binaryCoverWeight (U V : Set X) (x : X) : ℝ :=
  Metric.openIndicatorDist V x / (Metric.openIndicatorDist V x + Metric.openIndicatorDist U x)

/-- Definitional formula for `Topology.binaryCoverWeight` as a function. -/
theorem binaryCoverWeight_def (U V : Set X) :
    binaryCoverWeight U V = fun x ↦
      Metric.openIndicatorDist V x /
        (Metric.openIndicatorDist V x + Metric.openIndicatorDist U x) := rfl

/-- Pointwise evaluation of `Topology.binaryCoverWeight`. -/
@[simp, grind =] theorem binaryCoverWeight_apply (U V : Set X) (x : X) :
    binaryCoverWeight U V x =
      Metric.openIndicatorDist V x /
        (Metric.openIndicatorDist V x + Metric.openIndicatorDist U x) := rfl

/-- For arbitrary subsets $U, V \subseteq X$, `binaryCoverWeight U V x ∈ [0, 1]`. -/
theorem binaryCoverWeight_mem_Icc (U V : Set X) (x : X) :
    binaryCoverWeight U V x ∈ Set.Icc (0 : ℝ) 1 := by
  have hV := Metric.openIndicatorDist_nonneg V x; have hU := Metric.openIndicatorDist_nonneg U x
  refine ⟨div_nonneg hV (add_nonneg hV hU), ?_⟩
  rcases eq_or_lt_of_le (add_nonneg hV hU) with h0 | hpos
  · rw [binaryCoverWeight_apply, ← h0, div_zero]; exact zero_le_one
  · rw [binaryCoverWeight_apply, div_le_one hpos]; exact le_add_of_nonneg_right hU

private lemma sum_openIndicatorDist_pair_pos {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (x : X) :
    0 < Metric.openIndicatorDist V x + Metric.openIndicatorDist U x := by
  have hV0 := Metric.openIndicatorDist_nonneg V x; have hU0 := Metric.openIndicatorDist_nonneg U x
  rcases (Set.mem_union x U V).mp (hUV ▸ Set.mem_univ x) with hxU | hxV
  · exact add_pos_of_nonneg_of_pos hV0 (hU.openIndicatorDist_pos_iff.mpr hxU)
  · exact add_pos_of_pos_of_nonneg (hV.openIndicatorDist_pos_iff.mpr hxV) hU0

/-- For open $U, V \subseteq X$ with $U \cup V = X$, `(binaryCoverWeight U V) ⁻¹' Iio 1 = U`. -/
theorem binaryCoverWeight_preimage_Iio_one {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) : binaryCoverWeight U V ⁻¹' Set.Iio 1 = U := by
  ext x; have hpos := sum_openIndicatorDist_pair_pos hU hV hUV x
  rw [Set.mem_preimage, Set.mem_Iio, binaryCoverWeight_apply, div_lt_one hpos,
    lt_add_iff_pos_right, hU.openIndicatorDist_pos_iff]

/-- For open $U, V \subseteq X$ with $U \cup V = X$, `(binaryCoverWeight U V) ⁻¹' Ioi 0 = V`. -/
theorem binaryCoverWeight_preimage_Ioi_zero {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) : binaryCoverWeight U V ⁻¹' Set.Ioi 0 = V := by
  ext x; have hpos := sum_openIndicatorDist_pair_pos hU hV hUV x
  rw [Set.mem_preimage, Set.mem_Ioi, binaryCoverWeight_apply, div_pos_iff_of_pos_right hpos,
    hV.openIndicatorDist_pos_iff]

/-- For open $U, V \subseteq X$ with $U \cup V = X$, `binaryCoverWeight U V` is continuous. -/
@[continuity, fun_prop]
theorem continuous_binaryCoverWeight {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) : Continuous (binaryCoverWeight U V) :=
  (Metric.continuous_openIndicatorDist V).div
    ((Metric.continuous_openIndicatorDist V).add (Metric.continuous_openIndicatorDist U))
    fun x ↦ (sum_openIndicatorDist_pair_pos hU hV hUV x).ne'

private lemma abs_sub_openIndicatorDist_le (s : Set X) (x y : X) :
    |Metric.openIndicatorDist s x - Metric.openIndicatorDist s y| ≤ dist x y := by
  by_cases hs : s = Set.univ
  · subst hs; simp [dist_nonneg]
  · rw [Metric.openIndicatorDist_of_ne_univ hs, Metric.openIndicatorDist_of_ne_univ hs, abs_le]
    exact ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := sᶜ),
      dist_comm x y], by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := sᶜ)]⟩

/-- On a compact pseudometric space $X$, for open $U, V \subseteq X$ with $U \cup V = X$,
`binaryCoverWeight U V` is Lipschitz. -/
theorem exists_lipschitzWith_binaryCoverWeight [CompactSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ C : ℝ≥0, LipschitzWith C (binaryCoverWeight U V) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, LipschitzWith.of_dist_le_mul fun x ↦ hX.elim x⟩
  · let D : X → ℝ := fun x ↦ Metric.openIndicatorDist V x + Metric.openIndicatorDist U x
    obtain ⟨x₀, -, hx₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      ((Metric.continuous_openIndicatorDist V).add
        (Metric.continuous_openIndicatorDist U)).continuousOn
    obtain ⟨x₁, -, hx₁_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (Metric.continuous_openIndicatorDist U).continuousOn
    obtain ⟨x₂, -, hx₂_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (Metric.continuous_openIndicatorDist V).continuousOn
    let m := D x₀
    let M := max (Metric.openIndicatorDist U x₁) (Metric.openIndicatorDist V x₂)
    have hm_pos : 0 < m := sum_openIndicatorDist_pair_pos hU hV hUV x₀
    have hM0 : 0 ≤ M := (Metric.openIndicatorDist_nonneg U x₁).trans (le_max_left _ _)
    let C : ℝ≥0 := ⟨(2 * M) / m ^ 2, by positivity⟩
    refine ⟨C, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have hDx := hx₀_min (Set.mem_univ x); have hDy := hx₀_min (Set.mem_univ y)
    have hDx_pos : 0 < D x := hm_pos.trans_le hDx; have hDy_pos : 0 < D y := hm_pos.trans_le hDy
    let a₁ := Metric.openIndicatorDist V x; let b₁ := Metric.openIndicatorDist U x
    let a₂ := Metric.openIndicatorDist V y; let b₂ := Metric.openIndicatorDist U y
    have hdiff : binaryCoverWeight U V x - binaryCoverWeight U V y =
        ((a₁ - a₂) * b₂ + a₂ * (b₂ - b₁)) / (D x * D y) := by
      simp only [binaryCoverWeight_apply]
      change a₁ / D x - a₂ / D y = ((a₁ - a₂) * b₂ + a₂ * (b₂ - b₁)) / (D x * D y)
      rw [div_sub_div _ _ hDx_pos.ne' hDy_pos.ne']; congr 1; dsimp [D]; ring
    have hnum : |(a₁ - a₂) * b₂ + a₂ * (b₂ - b₁)| ≤ (2 * M) * dist x y := by
      have ha₁₂ := abs_sub_openIndicatorDist_le V x y
      have hb₂₁ : |b₂ - b₁| ≤ dist x y := by
        rw [dist_comm]; exact abs_sub_openIndicatorDist_le U y x
      have hb₂0 := Metric.openIndicatorDist_nonneg U y
      have ha₂0 := Metric.openIndicatorDist_nonneg V y
      calc |(a₁ - a₂) * b₂ + a₂ * (b₂ - b₁)|
          ≤ |(a₁ - a₂) * b₂| + |a₂ * (b₂ - b₁)| := abs_add_le _ _
        _ = |a₁ - a₂| * b₂ + a₂ * |b₂ - b₁| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hb₂0, abs_of_nonneg ha₂0]
        _ ≤ dist x y * M + M * dist x y := add_le_add
            (mul_le_mul ha₁₂ ((hx₁_max (Set.mem_univ y)).trans (le_max_left _ _)) hb₂0 dist_nonneg)
            (mul_le_mul ((hx₂_max (Set.mem_univ y)).trans (le_max_right _ _)) hb₂₁
              (abs_nonneg _) hM0)
        _ = (2 * M) * dist x y := by ring
    have hden : m ^ 2 ≤ D x * D y := by
      have : m * m ≤ D x * D y := mul_le_mul hDx hDy hm_pos.le hDx_pos.le; linarith [sq m]
    have hC : ((C : ℝ≥0) : ℝ) = (2 * M) / m ^ 2 := rfl
    rw [Real.dist_eq, hdiff, abs_div, abs_of_pos (mul_pos hDx_pos hDy_pos), hC]
    calc |((a₁ - a₂) * b₂ + a₂ * (b₂ - b₁))| / (D x * D y)
        ≤ ((2 * M) * dist x y) / (D x * D y) :=
          div_le_div_of_nonneg_right hnum (mul_pos hDx_pos hDy_pos).le
      _ ≤ ((2 * M) * dist x y) / m ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm_pos) hden
      _ = ((2 * M) / m ^ 2) * dist x y := by ring

end BinaryCoverWeight
end BinaryRefinementAndWeights
end Topology
