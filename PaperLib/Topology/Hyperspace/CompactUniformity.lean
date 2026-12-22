module

public import PaperLib.Dynamics.Minimal.OpenFactor
public import PaperLib.Topology.Dimension.InductiveDimension
public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.Topology.UniformSpace.Closeds
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Zero-Dimensionality, Hausdorff Uniformity, and Fiber Embeddings on Compact Hyperspaces

This module establishes the zero-dimensionality and total disconnectedness of Vietoris
hyperspaces over zero-dimensional spaces, equicontinuity and entourage-ball transfer for the
canonical Hausdorff uniformity on `TopologicalSpace.NonemptyCompacts X`, and the closed embedding
property of open-map fiber maps:

1. **Zero-dimensionality of Vietoris hyperspaces**: if `X` is zero-dimensional, then
   `TopologicalSpace.NonemptyCompacts X` is zero-dimensional
   (`TopologicalSpace.NonemptyCompacts.zeroDimensionalSpace`); if `X` is also Hausdorff, then
   `TopologicalSpace.NonemptyCompacts X` is totally disconnected.
2. **Hausdorff uniformity and equicontinuity transfer**: leveraging Mathlib's canonical uniformity
   on `TopologicalSpace.NonemptyCompacts X`, we establish direct membership criteria, pointwise
   closeness lifting for `NonemptyCompacts.map`, and preservation of uniform equicontinuity.
3. **Closed fiber embeddings**: for any open continuous surjection `π : X → Y` from a compact
   Hausdorff space to a Hausdorff space, `Topology.nonemptyCompactFiberMap π` is a closed
   topological embedding into `NonemptyCompacts X`.

## Main declarations

- `TopologicalSpace.NonemptyCompacts.isClopen_vietorisBasic`,
  `TopologicalSpace.NonemptyCompacts.zeroDimensionalSpace`,
  `TopologicalSpace.NonemptyCompacts.instZeroDimensionalSpace`,
  `TopologicalSpace.NonemptyCompacts.totallyDisconnectedSpace`: zero-dimensionality and total
  disconnectedness of `NonemptyCompacts X`.
- `TopologicalSpace.NonemptyCompacts.mem_preimage_hausdorffEntourage_iff`,
  `TopologicalSpace.NonemptyCompacts.mem_uniformity_iff_hausdorff`,
  `TopologicalSpace.NonemptyCompacts.map_mem_preimage_hausdorffEntourage`,
  `TopologicalSpace.NonemptyCompacts.uniformEquicontinuous_map`: Hausdorff entourage membership
  criteria, closeness transfer, and uniform equicontinuity of induced hyperspace maps.
- `TopologicalSpace.NonemptyCompacts.isClosedEmbedding_nonemptyCompactFiberMap`: closed embedding
  of `Y` into `NonemptyCompacts X` via fibers of an open continuous surjection.

## References

* María Isabel Cortez, Till Hauser, *Induced dynamics and quasifactors for minimal
  equicontinuous actions on Stone spaces*, arXiv:2602.11034 (2026) (source licensed under CC BY
  4.0).
-/

open Filter Set TopologicalSpace Topology UniformSpace
open scoped Uniformity SetRel

namespace TopologicalSpace.NonemptyCompacts

/-! ### Part 1: Zero-Dimensionality of Zero-Dimensional Hyperspaces -/

section ZeroDimensional

variable {X : Type*} [TopologicalSpace X]

/-- If `C : Fin m → Set X` is a finite family of clopen subsets of `X`, then
`vietorisBasic C` is clopen in `NonemptyCompacts X`. -/
public theorem isClopen_vietorisBasic {m : ℕ} {C : Fin m → Set X}
    (hC : ∀ j, IsClopen (C j)) : IsClopen (vietorisBasic C) := by
  refine ⟨?_, isOpen_vietorisBasic fun j ↦ (hC j).isOpen⟩
  have heq : vietorisBasic C =
      vietorisUpper (⋃ j, C j) ∩ ⋂ j, vietorisLower (C j) := by
    ext K
    simp only [mem_vietorisBasic_iff, mem_inter_iff, mem_vietorisUpper_iff, mem_iInter,
      mem_vietorisLower_iff]
  rw [heq]
  exact (isClosed_vietorisUpper (isClosed_iUnion_of_finite fun j ↦ (hC j).isClosed)).inter
    (isClosed_iInter fun j ↦ isClosed_vietorisLower (hC j).isClosed)

/-- **Zero-dimensionality of the compact Vietoris hyperspace**: if `X` is zero-dimensional, then
`NonemptyCompacts X` is zero-dimensional. -/
public theorem zeroDimensionalSpace [ZeroDimensionalSpace X] :
    ZeroDimensionalSpace (NonemptyCompacts X) := by
  classical
  rw [zeroDimensionalSpace_iff_forall_isOpen]
  intro K W hWo hKW
  obtain ⟨B, ⟨k, hk, U, hUo, rfl⟩, hKB, hBW⟩ :=
    isTopologicalBasis_vietorisBasicBasis.exists_subset_of_mem_open hKW hWo
  rw [mem_vietorisBasic_iff] at hKB
  have hcover : ∀ x ∈ (K : Set X), ∃ C : Set X,
      IsClopen C ∧ x ∈ C ∧ ∃ i : Fin k, C ⊆ U i := by
    intro x hxK
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hKB.1 hxK)
    obtain ⟨C, hCcl, hxC, hCU⟩ := zeroDimensionalSpace_iff_forall_isOpen.mp inferInstance
      x (U i) (hUo i) hxi
    exact ⟨C, hCcl, hxC, i, hCU⟩
  choose Cx hCx_cl hxCx hiCx hCxU using hcover
  have hKcov : (K : Set X) ⊆ ⋃ x : (K : Set X), Cx x.val x.property := fun x hxK ↦
    mem_iUnion.mpr ⟨⟨x, hxK⟩, hxCx x hxK⟩
  obtain ⟨t, ht⟩ := K.isCompact.elim_finite_subcover (fun x : (K : Set X) ↦ Cx x.val x.property)
    (fun x ↦ (hCx_cl x.val x.property).isOpen) hKcov
  have hhit : ∀ i : Fin k, ∃ D : Set X,
      IsClopen D ∧ ((K : Set X) ∩ D).Nonempty ∧ D ⊆ U i := by
    intro i
    obtain ⟨x, hxK, hxi⟩ := hKB.2 i
    obtain ⟨D, hDcl, hxD, hDU⟩ := zeroDimensionalSpace_iff_forall_isOpen.mp inferInstance
      x (U i) (hUo i) hxi
    exact ⟨D, hDcl, ⟨x, hxK, hxD⟩, hDU⟩
  choose Di hDi_cl hDi_hit hDiU using hhit
  obtain ⟨tfin, f_t, -, hf_t_eq⟩ := t.finite_toSet.fin_param
  let m : ℕ := tfin + k
  let C : Fin m → Set X := Fin.append (fun j ↦ Cx (f_t j).val (f_t j).property) Di
  have hC_cl : ∀ j, IsClopen (C j) := Fin.addCases
    (fun j ↦ by simp only [C, Fin.append_left]; exact hCx_cl _ _)
    (fun i ↦ by simp only [C, Fin.append_right]; exact hDi_cl i)
  refine ⟨vietorisBasic C, isClopen_vietorisBasic hC_cl, ?_, ?_⟩
  · rw [mem_vietorisBasic_iff]
    refine ⟨fun x hxK ↦ ?_, Fin.addCases ?_ ?_⟩
    · obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hxK)
      have hy_range : y ∈ range f_t := by rw [hf_t_eq]; exact hyt
      obtain ⟨j, rfl⟩ := hy_range
      exact mem_iUnion.mpr ⟨Fin.castAdd k j, by simpa [C, Fin.append_left] using hxy⟩
    · intro j
      simp only [C, Fin.append_left]
      exact ⟨(f_t j).val, (f_t j).property, hxCx _ _⟩
    · intro i
      simp only [C, Fin.append_right]
      exact hDi_hit i
  · intro L hL
    rw [mem_vietorisBasic_iff] at hL
    refine hBW (mem_vietorisBasic_iff.mpr ⟨?_, fun i ↦ ?_⟩)
    · refine hL.1.trans (iUnion_subset (Fin.addCases ?_ ?_))
      · intro j
        simp only [C, Fin.append_left]
        exact (hCxU _ _).trans (subset_iUnion U _)
      · intro i
        simp only [C, Fin.append_right]
        exact (hDiU i).trans (subset_iUnion U i)
    · have hLi := hL.2 (Fin.natAdd tfin i)
      simp only [C, Fin.append_right] at hLi
      exact hLi.mono (inter_subset_inter_right _ (hDiU i))

/-- Scoped `ZeroDimensionalSpace` instance for `NonemptyCompacts X` when `X` is
zero-dimensional. -/
public scoped instance instZeroDimensionalSpace [ZeroDimensionalSpace X] :
    ZeroDimensionalSpace (NonemptyCompacts X) :=
  zeroDimensionalSpace

/-- If `X` is compact Hausdorff and zero-dimensional, then `NonemptyCompacts X` is totally
disconnected. -/
public theorem totallyDisconnectedSpace [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X] :
    TotallyDisconnectedSpace (NonemptyCompacts X) :=
  zeroDimensionalSpace_iff_totallyDisconnectedSpace.mp zeroDimensionalSpace

end ZeroDimensional

/-! ### Part 2: Hausdorff Entourages and Uniform Equicontinuity on `NonemptyCompacts X` -/

section HausdorffUniformity

variable {X ι : Type*}

/-- Pointwise membership criterion for the pullback of Mathlib's `hausdorffEntourage` to
`NonemptyCompacts X`. -/
public lemma mem_preimage_hausdorffEntourage_iff [TopologicalSpace X] {U : SetRel X X}
    {K L : NonemptyCompacts X} :
    (K, L) ∈ Prod.map ((↑) : NonemptyCompacts X → Set X) (↑) ⁻¹' _root_.hausdorffEntourage U ↔
      (∀ a ∈ K, ∃ b ∈ L, (a, b) ∈ U) ∧ (∀ b ∈ L, ∃ a ∈ K, (a, b) ∈ U) :=
  Iff.rfl

/-- Entourage characterization in `UniformSpace (NonemptyCompacts X)` via pointwise Hausdorff
closeness with respect to entourages of `X`. -/
public theorem mem_uniformity_iff_hausdorff [UniformSpace X]
    {E : Set (NonemptyCompacts X × NonemptyCompacts X)} :
    E ∈ 𝓤 (NonemptyCompacts X) ↔
      ∃ U ∈ 𝓤 X, ∀ K L : NonemptyCompacts X,
        (∀ a ∈ K, ∃ b ∈ L, (a, b) ∈ U) → (∀ b ∈ L, ∃ a ∈ K, (a, b) ∈ U) → (K, L) ∈ E := by
  rw [(𝓤 X).basis_sets.uniformity_nonemptyCompacts.mem_iff]
  constructor
  · rintro ⟨U, hU, hUE⟩
    exact ⟨U, hU, fun K L h1 h2 ↦ hUE ⟨h1, h2⟩⟩
  · rintro ⟨U, hU, hUE⟩
    exact ⟨U, hU, fun ⟨K, L⟩ ⟨h1, h2⟩ ↦ hUE K L h1 h2⟩

/-- Pointwise closeness of a continuous self-map `f : X → X` to the identity lifts to Hausdorff
closeness of `K` and `NonemptyCompacts.map f hf K`. -/
public theorem map_mem_preimage_hausdorffEntourage [TopologicalSpace X] {U : SetRel X X}
    {f : X → X} (hf : Continuous f) (hfx : ∀ x : X, (x, f x) ∈ U) (K : NonemptyCompacts X) :
    (K, NonemptyCompacts.map f hf K) ∈
      Prod.map ((↑) : NonemptyCompacts X → Set X) (↑) ⁻¹' _root_.hausdorffEntourage U := by
  refine mem_preimage_hausdorffEntourage_iff.mpr ⟨fun a ha ↦ ⟨f a, ?_, hfx a⟩, ?_⟩
  · exact mem_image_of_mem f ha
  · rintro b ⟨a, ha, rfl⟩
    exact ⟨a, ha, hfx a⟩

/-- Uniform equicontinuity of a family of continuous maps `F : ι → X → X` transfers to uniform
equicontinuity of the induced family `NonemptyCompacts.map (F i)` on `NonemptyCompacts X`. -/
public theorem uniformEquicontinuous_map [UniformSpace X] {F : ι → X → X}
    (hf : ∀ i : ι, Continuous (F i)) (heq : UniformEquicontinuous F) :
    UniformEquicontinuous (fun i : ι ↦ NonemptyCompacts.map (F i) (hf i)) := by
  intro U hU
  obtain ⟨W, hW, hWU⟩ := mem_uniformity_iff_hausdorff.mp hU
  refine Filter.mem_of_superset
    ((𝓤 X).basis_sets.uniformity_nonemptyCompacts.mem_of_mem (heq W hW)) ?_
  rintro ⟨K, L⟩ ⟨h1, h2⟩ i
  refine hWU _ _ ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := h1 ha
    exact ⟨F i b, mem_image_of_mem _ hb, hab i⟩
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hab⟩ := h2 hb
    exact ⟨F i a, mem_image_of_mem _ ha, hab i⟩

end HausdorffUniformity

/-! ### Part 3: Closed Embedding of Open-Map Fibers -/

section FiberEmbedding

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]

/-- If `π : X → Y` is a continuous open surjection from a compact Hausdorff space `X` to a
Hausdorff space `Y`, then `y ↦ π⁻¹({y})` is a closed topological embedding
`Y → NonemptyCompacts X`. -/
public theorem isClosedEmbedding_nonemptyCompactFiberMap [T2Space X]
    (π : X → Y) (hcont : Continuous π) (hsurj : Function.Surjective π) (hopen : IsOpenMap π) :
    Topology.IsClosedEmbedding (Topology.nonemptyCompactFiberMap π hcont hsurj) := by
  have hcont_fib : Continuous (Topology.nonemptyCompactFiberMap π hcont hsurj) :=
    (Topology.continuous_nonemptyCompactFiberMap_iff_isOpenMap π hcont hsurj).mpr hopen
  have hinj : Function.Injective (Topology.nonemptyCompactFiberMap π hcont hsurj) := by
    intro y₁ y₂ heq
    obtain ⟨x, hx⟩ := hsurj y₁
    have hmem : x ∈ Topology.nonemptyCompactFiberMap π hcont hsurj y₂ := by
      rw [← heq]
      exact hx
    exact hx.symm.trans hmem
  have : CompactSpace Y := hsurj.compactSpace hcont
  exact hcont_fib.isClosedEmbedding hinj

end FiberEmbedding

end TopologicalSpace.NonemptyCompacts
