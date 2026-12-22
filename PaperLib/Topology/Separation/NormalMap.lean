module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.GDelta

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# $F_\sigma$-Sets and Pasynkov--Musaev Fiberwise Normal Mappings

This module develops the calculus of $F_\sigma$-sets (`PaperLib.TopologicalSpace.IsFσ`), ambient
subspace closure/interior operators and base-restriction helpers
(`PaperLib.TopologicalSpace.subspaceClosure`, `PaperLib.TopologicalSpace.subspaceInterior`,
`PaperLib.TopologicalSpace.baseRestrict`), and the Pasynkov--Musaev and Liseev hierarchy of
fiberwise normal mappings (`PaperLib.TopologicalSpace.IsMapSeparatedNhds`,
`PaperLib.TopologicalSpace.IsPrenormalMap`, `PaperLib.TopologicalSpace.IsNormalMap`,
`PaperLib.TopologicalSpace.IsHereditarilyNormalMap`, `PaperLib.TopologicalSpace.IsFsigmaSubmap`):

1. **$F_\sigma$-sets (`PaperLib.TopologicalSpace.IsFσ`)**: complement duality with `IsGδ`,
   countable closed union characterizations, permanence under countable unions, finite
   intersections, and continuous preimages, inheritance of `NormalSpace` by $F_\sigma$-subspaces,
   and the open-$F_\sigma$ characterization of `PerfectlyNormalSpace`.
2. **Subspace operators & base restrictions**: ambient subspace closure and interior formulas,
   closedness/openness criteria on subtypes, and continuity of `baseRestrict f O : f ⁻¹' O → O`.
3. **Fiberwise normal mappings**: neighborhood separation along maps, the small Urysohn shrinking
   characterization of prenormal and normal maps, Liseev's prenormal-restriction characterization
   of hereditarily normal maps, bridges to `id`, `NormalSpace`, `CompletelyNormalSpace`, and maps
   over `Unique` bases, and nontrivial separation witnesses (`ℝ × ℝ → ℝ`, a 3-point non-normal
   space whose identity map is hereditarily normal, and a 4-point normal space showing both that
   `IsHereditarilyNormalMap id` requires hereditary normality and that a continuous map out of a
   `NormalSpace` need not be a normal map).

## Main declarations

- `PaperLib.TopologicalSpace.IsFσ`, `PaperLib.TopologicalSpace.isFσ_def`,
  `PaperLib.TopologicalSpace.isFσ_compl_iff`, `PaperLib.TopologicalSpace.isGδ_compl_iff`,
  `PaperLib.TopologicalSpace.isFσ_iff_eq_iUnion_nat`, `PaperLib.TopologicalSpace.IsFσ.of_isClosed`,
  `PaperLib.TopologicalSpace.IsFσ.normalSpace`,
  `PaperLib.TopologicalSpace.perfectlyNormalSpace_iff_normalSpace_and_forall_isOpen_isFσ`:
  $F_\sigma$-sets, `IsGδ` complement duality, normality of $F_\sigma$-subspaces, and the open-set
  characterization of perfectly normal spaces.
- `PaperLib.TopologicalSpace.subspaceClosure`, `PaperLib.TopologicalSpace.subspaceInterior`,
  `PaperLib.TopologicalSpace.baseRestrict`, `PaperLib.TopologicalSpace.continuous_baseRestrict`:
  subspace closure and interior viewed in the ambient space, and base restriction `f ⁻¹' O → O`.
- `PaperLib.TopologicalSpace.IsMapSeparatedNhds`, `PaperLib.TopologicalSpace.IsPrenormalMap`,
  `PaperLib.TopologicalSpace.IsNormalMap`, `PaperLib.TopologicalSpace.IsHereditarilyNormalMap`,
  `PaperLib.TopologicalSpace.IsFsigmaSubmap`:
  Pasynkov--Musaev fiberwise normal mappings and Liseev $F_\sigma$-submappings.
- `PaperLib.TopologicalSpace.isPrenormalMap_iff_exists_closure_subset`,
  `PaperLib.TopologicalSpace.IsNormalMap.exists_isOpen_subspaceClosure_subset`,
  `PaperLib.TopologicalSpace.isHereditarilyNormalMap_iff_forall_isPrenormalMap`:
  small Urysohn shrinking lemma and hereditary normality characterization.
- `PaperLib.TopologicalSpace.isPrenormalMap_id`, `PaperLib.TopologicalSpace.isNormalMap_id`,
  `PaperLib.TopologicalSpace.isHereditarilyNormalMap_id_of_completelyNormalSpace`,
  `PaperLib.TopologicalSpace.IsPrenormalMap.of_isClosedEmbedding`,
  `PaperLib.TopologicalSpace.IsNormalMap.of_isClosedEmbedding`,
  `PaperLib.TopologicalSpace.IsPrenormalMap.of_normalSpace`,
  `PaperLib.TopologicalSpace.IsNormalMap.of_normalSpace_of_perfectlyNormalSpace`,
  `PaperLib.TopologicalSpace.IsNormalMap.of_completelyNormalSpace`,
  `PaperLib.TopologicalSpace.IsHereditarilyNormalMap.of_completelyNormalSpace`,
  `PaperLib.TopologicalSpace.isPrenormalMap_const_iff_normalSpace`,
  `PaperLib.TopologicalSpace.isNormalMap_const_iff_normalSpace`,
  `PaperLib.TopologicalSpace.isHereditarilyNormalMap_const_iff_completelyNormalSpace`,
  `PaperLib.TopologicalSpace.isFsigmaSubmap_const_iff_isFσ`:
  identity, normal-domain, completely-normal-domain, and constant-mapping bridges.
- `PaperLib.TopologicalSpace.isHereditarilyNormalMap_prod_snd_real`,
  `PaperLib.TopologicalSpace.ThreePointVeeSpace`, `PaperLib.TopologicalSpace.FourPointTopExtSpace`,
  `PaperLib.TopologicalSpace.fourPointCollapse`:
  nontrivial positive and negative separation witnesses.
-/

public section

namespace PaperLib.TopologicalSpace

open Set Topology

/-! ### 1. $F_\sigma$-sets (`IsFσ`) -/

section IsFσ

variable {X Y ι : Type*} {ι' : Sort*} [TopologicalSpace X]

/-- An $F_\sigma$-set in a topological space is a subset representable as the union of a countable
family of closed subsets. -/
def IsFσ (s : Set X) : Prop :=
  ∃ T : Set (Set X), (∀ t ∈ T, IsClosed t) ∧ T.Countable ∧ s = ⋃₀ T

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsFσ`. -/
theorem isFσ_def {s : Set X} :
    IsFσ s ↔ ∃ T : Set (Set X), (∀ t ∈ T, IsClosed t) ∧ T.Countable ∧ s = ⋃₀ T :=
  Iff.rfl

/-- The complement of a subset is an $F_\sigma$-set if and only if the subset is a $G_\delta$-set.
-/
@[simp, grind =]
theorem isFσ_compl_iff {s : Set X} : IsFσ sᶜ ↔ IsGδ s := by
  constructor
  · rintro ⟨T, hTc, hTcount, hs⟩
    refine ⟨compl '' T, ?_, hTcount.image compl, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hTc t ht).isOpen_compl
    · rw [← compl_sUnion, ← hs, compl_compl]
  · rintro ⟨T, hTo, hTcount, rfl⟩
    refine ⟨compl '' T, ?_, hTcount.image compl, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hTo t ht).isClosed_compl
    · rw [compl_sInter]

/-- The complement of a subset is a $G_\delta$-set if and only if the subset is an
$F_\sigma$-set. -/
@[simp, grind =]
theorem isGδ_compl_iff {s : Set X} : IsGδ sᶜ ↔ IsFσ s := by
  rw [← isFσ_compl_iff, compl_compl]

/-- A subset is an $F_\sigma$-set if and only if its complement is a $G_\delta$-set. -/
theorem isFσ_iff_isGδ_compl {s : Set X} : IsFσ s ↔ IsGδ sᶜ :=
  isGδ_compl_iff.symm

/-- A subset of a topological space is an $F_\sigma$-set if and only if it can be written as a
countable union of closed sets indexed by `ℕ`. -/
theorem isFσ_iff_eq_iUnion_nat {s : Set X} :
    IsFσ s ↔ ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n := by
  rw [isFσ_iff_isGδ_compl, isGδ_iff_eq_iInter_nat]
  constructor
  · rintro ⟨U, hUo, hs⟩
    refine ⟨fun n ↦ (U n)ᶜ, fun n ↦ (hUo n).isClosed_compl, ?_⟩
    rw [← compl_inj_iff, hs, compl_iUnion]
    simp
  · rintro ⟨F, hFc, rfl⟩
    exact ⟨fun n ↦ (F n)ᶜ, fun n ↦ (hFc n).isOpen_compl, compl_iUnion _⟩

/-- Every closed subset of a topological space is an $F_\sigma$-set. -/
theorem IsFσ.of_isClosed {s : Set X} (hs : IsClosed s) : IsFσ s :=
  isGδ_compl_iff.mp hs.isOpen_compl.isGδ

/-- The empty set is an $F_\sigma$-set. -/
@[simp]
protected theorem IsFσ.empty : IsFσ (∅ : Set X) :=
  IsFσ.of_isClosed isClosed_empty

/-- The whole space `Set.univ` is an $F_\sigma$-set. -/
@[simp]
protected theorem IsFσ.univ : IsFσ (Set.univ : Set X) :=
  IsFσ.of_isClosed isClosed_univ

/-- The union of a countable indexed family of closed sets is an $F_\sigma$-set. -/
theorem IsFσ.iUnion_of_isClosed [Countable ι'] {F : ι' → Set X} (hF : ∀ i, IsClosed (F i)) :
    IsFσ (⋃ i, F i) := by
  rw [isFσ_iff_isGδ_compl, compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun i ↦ (hF i).isOpen_compl

/-- The bounded union of a countable family of closed sets is an $F_\sigma$-set. -/
theorem IsFσ.biUnion_of_isClosed {I : Set ι} (hI : I.Countable) {F : ι → Set X}
    (hF : ∀ i ∈ I, IsClosed (F i)) : IsFσ (⋃ i ∈ I, F i) := by
  rw [isFσ_iff_isGδ_compl, compl_iUnion₂]
  exact IsGδ.biInter_of_isOpen hI fun i hi ↦ (hF i hi).isOpen_compl

/-- The union of a countable indexed family of $F_\sigma$-sets is an $F_\sigma$-set. -/
protected theorem IsFσ.iUnion [Countable ι'] {s : ι' → Set X} (hs : ∀ i, IsFσ (s i)) :
    IsFσ (⋃ i, s i) := by
  rw [isFσ_iff_isGδ_compl, compl_iUnion]
  exact IsGδ.iInter fun i ↦ isFσ_iff_isGδ_compl.mp (hs i)

/-- The bounded union over a countable index set of $F_\sigma$-sets is an $F_\sigma$-set. -/
theorem IsFσ.biUnion {I : Set ι} (hI : I.Countable) {f : ι → Set X}
    (hf : ∀ i ∈ I, IsFσ (f i)) : IsFσ (⋃ i ∈ I, f i) := by
  rw [isFσ_iff_isGδ_compl, compl_iUnion₂]
  exact IsGδ.biInter hI fun i hi ↦ isFσ_iff_isGδ_compl.mp (hf i hi)

/-- A countable union `⋃₀ S` of $F_\sigma$-sets is an $F_\sigma$-set. -/
theorem IsFσ.sUnion {S : Set (Set X)} (hS : S.Countable) (h : ∀ s ∈ S, IsFσ s) : IsFσ (⋃₀ S) := by
  rw [sUnion_eq_biUnion]
  exact IsFσ.biUnion hS h

/-- The binary union of two $F_\sigma$-sets is an $F_\sigma$-set. -/
theorem IsFσ.union {s t : Set X} (hs : IsFσ s) (ht : IsFσ t) : IsFσ (s ∪ t) := by
  rw [isFσ_iff_isGδ_compl, compl_union]
  exact (isFσ_iff_isGδ_compl.mp hs).inter (isFσ_iff_isGδ_compl.mp ht)

/-- The binary intersection of two $F_\sigma$-sets is an $F_\sigma$-set. -/
theorem IsFσ.inter {s t : Set X} (hs : IsFσ s) (ht : IsFσ t) : IsFσ (s ∩ t) := by
  rw [isFσ_iff_isGδ_compl, compl_inter]
  exact (isFσ_iff_isGδ_compl.mp hs).union (isFσ_iff_isGδ_compl.mp ht)

/-- The preimage of an $F_\sigma$-set under a continuous map is an $F_\sigma$-set. -/
theorem IsFσ.preimage [TopologicalSpace Y] {f : X → Y} {s : Set Y} (hf : Continuous f)
    (hs : IsFσ s) : IsFσ (f ⁻¹' s) := by
  rw [isFσ_iff_isGδ_compl, ← preimage_compl]
  exact (isFσ_iff_isGδ_compl.mp hs).preimage hf

/-- Every $F_\sigma$-subspace of a normal topological space is a normal space in the subspace
topology. -/
theorem IsFσ.normalSpace [NormalSpace X] {s : Set X} (hs : IsFσ s) : NormalSpace s := by
  obtain ⟨F, hFc, hs_eq⟩ := isFσ_iff_eq_iUnion_nat.mp hs
  have hcover : ∀ {A B : Set s}, IsClosed A → IsClosed B → Disjoint A B →
      HasSeparatingCover A B := by
    intro A B hA hB hAB
    obtain ⟨CA, hCA, rfl⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hA
    obtain ⟨CB, hCB, rfl⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hB
    have hdisj : ∀ n, Disjoint (CA ∩ F n) CB := by
      intro n
      rw [Set.disjoint_left]
      rintro x ⟨hxA, hxFn⟩ hxB
      have hxs : x ∈ s := hs_eq ▸ mem_iUnion.mpr ⟨n, hxFn⟩
      exact hAB.notMem_of_mem_left (s := ((↑) : s → X) ⁻¹' CA) (a := ⟨x, hxs⟩) hxA hxB
    choose U hUo hFU hclU using fun n ↦
      normal_exists_closure_subset (hCA.inter (hFc n)) hCB.isOpen_compl
        (hdisj n).subset_compl_right
    refine ⟨fun n ↦ ((↑) : s → X) ⁻¹' U n, ?_,
      fun n ↦ ⟨(hUo n).preimage continuous_subtypeVal, ?_⟩⟩
    · intro z hzA
      have hzs : (z : X) ∈ ⋃ n, F n := hs_eq ▸ z.property
      obtain ⟨n, hzn⟩ := mem_iUnion.mp hzs
      exact mem_iUnion.mpr ⟨n, hFU n ⟨hzA, hzn⟩⟩
    · rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.disjoint_left]
      intro z hz hzB
      have hz' : (z : X) ∈ closure (U n) :=
        closure_mono (Subtype.image_preimage_coe s (U n) ▸ inter_subset_right) hz
      exact hclU n hz' hzB
  exact ⟨fun A B hA hB hAB ↦
    hasSeparatingCovers_iff_separatedNhds.mp ⟨hcover hA hB hAB, hcover hB hA hAB.symm⟩⟩

/-- A topological space is perfectly normal if and only if it is normal and every open subset is an
$F_\sigma$-set. -/
theorem perfectlyNormalSpace_iff_normalSpace_and_forall_isOpen_isFσ :
    PerfectlyNormalSpace X ↔ NormalSpace X ∧ ∀ U : Set X, IsOpen U → IsFσ U := by
  constructor
  · intro hX
    exact ⟨hX.toNormalSpace, fun U hU ↦ isFσ_iff_isGδ_compl.mpr hU.isClosed_compl.isGδ⟩
  · rintro ⟨hNorm, hOpen⟩
    exact
      { toNormalSpace := hNorm
        closed_gdelta := fun F hF ↦ isFσ_compl_iff.mp (hOpen Fᶜ hF.isOpen_compl) }

end IsFσ

/-! ### 2. Subspace closure/interior & base restriction helpers -/

section SubspaceAndBaseRestrict

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The closure of `A ∩ S` inside the subspace `S ⊆ X`, viewed as a subset of the ambient space
`X`. -/
def subspaceClosure (S A : Set X) : Set X :=
  ((↑) : S → X) '' closure (((↑) : S → X) ⁻¹' A)

/-- Unfolding equation for `PaperLib.TopologicalSpace.subspaceClosure`. -/
theorem subspaceClosure_def (S A : Set X) :
    subspaceClosure S A = ((↑) : S → X) '' closure (((↑) : S → X) ⁻¹' A) := by
  rfl

/-- The interior of `A ∩ S` inside the subspace `S ⊆ X`, viewed as a subset of the ambient space
`X`. -/
def subspaceInterior (S A : Set X) : Set X :=
  ((↑) : S → X) '' interior (((↑) : S → X) ⁻¹' A)

/-- Unfolding equation for `PaperLib.TopologicalSpace.subspaceInterior`. -/
theorem subspaceInterior_def (S A : Set X) :
    subspaceInterior S A = ((↑) : S → X) '' interior (((↑) : S → X) ⁻¹' A) := by
  rfl

/-- Ambient formula expressing `subspaceClosure S A` as `closure (A ∩ S) ∩ S`. -/
theorem subspaceClosure_eq {S A : Set X} : subspaceClosure S A = closure (A ∩ S) ∩ S := by
  rw [subspaceClosure, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Subtype.image_preimage_coe, Subtype.image_preimage_coe, inter_comm S A, inter_comm S]

/-- When `A ⊆ S`, the subspace closure `subspaceClosure S A` equals `closure A ∩ S`. -/
@[simp, grind =]
theorem subspaceClosure_eq_closure_inter {S A : Set X} (hAS : A ⊆ S) :
    subspaceClosure S A = closure A ∩ S := by
  rw [subspaceClosure_eq, inter_eq_self_of_subset_left hAS]

/-- The subspace closure `subspaceClosure S A` is contained in `S`. -/
theorem subspaceClosure_subset {S A : Set X} : subspaceClosure S A ⊆ S :=
  Subtype.coe_image_subset S _

/-- Every point of `A ∩ S` belongs to `subspaceClosure S A`. -/
theorem self_subset_subspaceClosure {S A : Set X} : A ∩ S ⊆ subspaceClosure S A := by
  rw [subspaceClosure_eq]
  exact subset_inter subset_closure inter_subset_right

/-- Monotonicity of `subspaceClosure S` in the subset argument. -/
theorem subspaceClosure_mono {S A B : Set X} (hAB : A ⊆ B) :
    subspaceClosure S A ⊆ subspaceClosure S B :=
  image_mono (closure_mono (preimage_mono hAB))

/-- Pulling `subspaceClosure S A` back to the subtype `S` recovers `closure (Subtype.val ⁻¹' A)`.
-/
@[simp]
theorem preimage_subtype_subspaceClosure (S A : Set X) :
    ((↑) : S → X) ⁻¹' subspaceClosure S A = closure (((↑) : S → X) ⁻¹' A) :=
  preimage_image_eq _ Subtype.coe_injective

/-- When `S` is open in `X`, the subspace interior `subspaceInterior S A` coincides with the
ambient interior `interior (A ∩ S)`. -/
theorem subspaceInterior_eq_interior_inter {S : Set X} (hS : IsOpen S)
    {A : Set X} : subspaceInterior S A = interior (A ∩ S) := by
  apply Subset.antisymm
  · refine interior_maximal ?_ (hS.isOpenMap_subtypeVal _ isOpen_interior)
    calc
      ((↑) : S → X) '' interior (((↑) : S → X) ⁻¹' A)
        ⊆ ((↑) : S → X) '' (((↑) : S → X) ⁻¹' A) := image_mono interior_subset
      _ = A ∩ S := by rw [Subtype.image_preimage_coe, inter_comm]
  · intro x hx
    have hxS : x ∈ S := (interior_subset hx).2
    refine ⟨⟨x, hxS⟩, ?_, rfl⟩
    refine mem_interior.mpr ⟨((↑) : S → X) ⁻¹' interior (A ∩ S), ?_,
      isOpen_interior.preimage continuous_subtypeVal, hx⟩
    intro z hz
    exact (interior_subset hz).1

/-- The subspace interior `subspaceInterior S A` is contained in `A ∩ S`. -/
theorem subspaceInterior_subset {S A : Set X} : subspaceInterior S A ⊆ A ∩ S := by
  calc
    subspaceInterior S A ⊆ ((↑) : S → X) '' (((↑) : S → X) ⁻¹' A) := image_mono interior_subset
    _ = A ∩ S := by rw [Subtype.image_preimage_coe, inter_comm]

/-- Monotonicity of `subspaceInterior S` in the subset argument. -/
theorem subspaceInterior_mono {S A B : Set X} (hAB : A ⊆ B) :
    subspaceInterior S A ⊆ subspaceInterior S B :=
  image_mono (interior_mono (preimage_mono hAB))

/-- Pulling `subspaceInterior S A` back to the subtype `S` recovers
`interior (Subtype.val ⁻¹' A)`. -/
@[simp]
theorem preimage_subtype_subspaceInterior (S A : Set X) :
    ((↑) : S → X) ⁻¹' subspaceInterior S A = interior (((↑) : S → X) ⁻¹' A) :=
  preimage_image_eq _ Subtype.coe_injective

/-- For `A ⊆ S`, the trace of `A` on `S` is closed in `S` if and only if
`subspaceClosure S A = A`. -/
theorem isClosed_preimage_subtype_iff_subspaceClosure_eq {S A : Set X} (hAS : A ⊆ S) :
    IsClosed (((↑) : S → X) ⁻¹' A) ↔ subspaceClosure S A = A := by
  rw [← closure_eq_iff_isClosed]
  constructor
  · intro hcl
    rw [subspaceClosure, hcl, Subtype.image_preimage_coe, inter_eq_self_of_subset_right hAS]
  · intro hEq
    simpa [preimage_subtype_subspaceClosure] using congrArg (((↑) : S → X) ⁻¹' ·) hEq

/-- For `A ⊆ S`, the trace of `A` on `S` is open in `S` if and only if
`subspaceInterior S A = A`. -/
theorem isOpen_preimage_subtype_iff_subspaceInterior_eq {S A : Set X} (hAS : A ⊆ S) :
    IsOpen (((↑) : S → X) ⁻¹' A) ↔ subspaceInterior S A = A := by
  rw [← interior_eq_iff_isOpen]
  constructor
  · intro hint
    rw [subspaceInterior, hint, Subtype.image_preimage_coe, inter_eq_self_of_subset_right hAS]
  · intro hEq
    simpa [preimage_subtype_subspaceInterior] using congrArg (((↑) : S → X) ⁻¹' ·) hEq

/-- The restriction `f_O : f ⁻¹' O → O` of a map `f : X → Y` over a subset `O ⊆ Y` of the base. -/
def baseRestrict {X Y : Type*} (f : X → Y) (O : Set Y) : f ⁻¹' O → O :=
  fun x ↦ ⟨f x.val, x.property⟩

/-- Unfolding equation for `PaperLib.TopologicalSpace.baseRestrict`. -/
theorem baseRestrict_def {X Y : Type*} (f : X → Y) (O : Set Y) :
    baseRestrict f O = fun x ↦ ⟨f x.val, x.property⟩ := by
  rfl

/-- Coercing `baseRestrict f O x` to `Y` evaluates `f` at `(x : X)`. -/
@[simp, grind =]
theorem baseRestrict_coe_apply {X Y : Type*} (f : X → Y) (O : Set Y) (x : f ⁻¹' O) :
    (baseRestrict f O x : Y) = f x.val := by
  rfl

/-- Restricting a continuous map `f : X → Y` over a subset `O ⊆ Y` yields a continuous map
`baseRestrict f O : f ⁻¹' O → O`. -/
theorem continuous_baseRestrict {f : X → Y} {O : Set Y} (hf : Continuous f) :
    Continuous (baseRestrict f O) :=
  (hf.comp continuous_subtypeVal).subtype_mk fun x ↦ x.property

end SubspaceAndBaseRestrict

/-! ### 3. Pasynkov--Musaev fiberwise normal mappings & $F_\sigma$-submappings -/

section FiberwiseNormalMaps

variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']

/-- Subsets `A` and `B` of `X` are *$f$-separated by neighborhoods* along `f : X → Y` (Pasynkov) if
every point `y : Y` has an open neighborhood `Oy` in `Y` whose preimage `f ⁻¹' Oy` separates `A`
and `B` by neighborhoods in the subspace topology. -/
def IsMapSeparatedNhds (f : X → Y) (A B : Set X) : Prop :=
  ∀ y : Y, ∃ Oy : Set Y, IsOpen Oy ∧ y ∈ Oy ∧
    SeparatedNhds (((↑) : f ⁻¹' Oy → X) ⁻¹' A) (((↑) : f ⁻¹' Oy → X) ⁻¹' B)

/-- A map `f : X → Y` is *prenormal* (Pasynkov) if any two disjoint closed subsets of `X` are
$f$-separated by neighborhoods. -/
def IsPrenormalMap (f : X → Y) : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B → IsMapSeparatedNhds f A B

/-- A map `f : X → Y` is *normal* (Pasynkov--Musaev) if for every open subset `O ⊆ Y`, the base
restriction `baseRestrict f O : f ⁻¹' O → O` is prenormal. -/
def IsNormalMap (f : X → Y) : Prop :=
  ∀ O : Set Y, IsOpen O → IsPrenormalMap (baseRestrict f O)

/-- A map `f : X → Y` is *hereditarily normal* if its domain restriction `X₀.domRestrict f : X₀ → Y`
to every subset `X₀ ⊆ X` is a normal map. -/
def IsHereditarilyNormalMap (f : X → Y) : Prop :=
  ∀ X₀ : Set X, IsNormalMap (X₀.domRestrict f)

/-- A subset `X₀ ⊆ X` defines an *$F_\sigma$-submapping* of `f : X → Y` (Liseev) if every point
`y : Y` has an open neighborhood `Oy` in `Y` such that the trace of `X₀` on `f ⁻¹' Oy` is an
$F_\sigma$-set in `f ⁻¹' Oy`. -/
def IsFsigmaSubmap (f : X → Y) (X₀ : Set X) : Prop :=
  ∀ y : Y, ∃ Oy : Set Y, IsOpen Oy ∧ y ∈ Oy ∧ IsFσ (((↑) : f ⁻¹' Oy → X) ⁻¹' X₀)

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsMapSeparatedNhds`. -/
theorem isMapSeparatedNhds_def {f : X → Y} {A B : Set X} :
    IsMapSeparatedNhds f A B ↔
      ∀ y : Y, ∃ Oy : Set Y, IsOpen Oy ∧ y ∈ Oy ∧
        SeparatedNhds (((↑) : f ⁻¹' Oy → X) ⁻¹' A) (((↑) : f ⁻¹' Oy → X) ⁻¹' B) :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsPrenormalMap`. -/
theorem isPrenormalMap_def {f : X → Y} :
    IsPrenormalMap f ↔
      ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B → IsMapSeparatedNhds f A B :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsNormalMap`. -/
theorem isNormalMap_def {f : X → Y} :
    IsNormalMap f ↔ ∀ O : Set Y, IsOpen O → IsPrenormalMap (baseRestrict f O) :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsHereditarilyNormalMap`. -/
theorem isHereditarilyNormalMap_def {f : X → Y} :
    IsHereditarilyNormalMap f ↔ ∀ X₀ : Set X, IsNormalMap (X₀.domRestrict f) :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.TopologicalSpace.IsFsigmaSubmap`. -/
theorem isFsigmaSubmap_def {f : X → Y} {X₀ : Set X} :
    IsFsigmaSubmap f X₀ ↔
      ∀ y : Y, ∃ Oy : Set Y, IsOpen Oy ∧ y ∈ Oy ∧ IsFσ (((↑) : f ⁻¹' Oy → X) ⁻¹' X₀) :=
  Iff.rfl

/-- Symmetry of $f$-separation by neighborhoods. -/
@[symm]
theorem IsMapSeparatedNhds.symm {f : X → Y} {A B : Set X}
    (h : IsMapSeparatedNhds f A B) : IsMapSeparatedNhds f B A :=
  fun y ↦ let ⟨Oy, hOy, hy, hsep⟩ := h y; ⟨Oy, hOy, hy, hsep.symm⟩

/-- Monotonicity of $f$-separation by neighborhoods with respect to subset inclusion. -/
theorem IsMapSeparatedNhds.mono {f : X → Y} {A₁ A₂ B₁ B₂ : Set X}
    (h : IsMapSeparatedNhds f A₂ B₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    IsMapSeparatedNhds f A₁ B₁ :=
  fun y ↦ let ⟨Oy, hOy, hy, hsep⟩ := h y
    ⟨Oy, hOy, hy, hsep.mono (preimage_mono hA) (preimage_mono hB)⟩

/-- Ambient open-set characterization of `IsMapSeparatedNhds f A B` for a continuous map `f`: at
each `y : Y`, the separating neighborhoods in `f ⁻¹' Oy` can be chosen as disjoint open subsets of
the ambient space `X` contained in `f ⁻¹' Oy`. -/
theorem isMapSeparatedNhds_iff_exists_isOpen {f : X → Y} {A B : Set X} (hf : Continuous f) :
    IsMapSeparatedNhds f A B ↔
      ∀ y : Y, ∃ Oy U V, IsOpen Oy ∧ y ∈ Oy ∧ IsOpen U ∧ IsOpen V ∧
        U ⊆ f ⁻¹' Oy ∧ V ⊆ f ⁻¹' Oy ∧ A ∩ f ⁻¹' Oy ⊆ U ∧ B ∩ f ⁻¹' Oy ⊆ V ∧ Disjoint U V := by
  constructor
  · intro h y
    obtain ⟨Oy, hOy, hy, U₀, V₀, hU₀, hV₀, hAU₀, hBV₀, hUV₀⟩ := h y
    have hOy' : IsOpen (f ⁻¹' Oy) := hOy.preimage hf
    refine ⟨Oy, ((↑) : f ⁻¹' Oy → X) '' U₀, ((↑) : f ⁻¹' Oy → X) '' V₀, hOy, hy,
      hOy'.isOpenMap_subtypeVal _ hU₀, hOy'.isOpenMap_subtypeVal _ hV₀,
      Subtype.coe_image_subset _ _, Subtype.coe_image_subset _ _, ?_, ?_,
      disjoint_image_of_injective Subtype.coe_injective hUV₀⟩
    · intro x hx
      exact ⟨⟨x, hx.2⟩, hAU₀ hx.1, rfl⟩
    · intro x hx
      exact ⟨⟨x, hx.2⟩, hBV₀ hx.1, rfl⟩
  · intro h y
    obtain ⟨Oy, U, V, hOy, hy, hU, hV, _, _, hAU, hBV, hUV⟩ := h y
    refine ⟨Oy, hOy, hy, ((↑) : f ⁻¹' Oy → X) ⁻¹' U, ((↑) : f ⁻¹' Oy → X) ⁻¹' V,
      hU.preimage continuous_subtypeVal, hV.preimage continuous_subtypeVal, ?_, ?_,
      hUV.preimage _⟩
    · intro z hz
      exact hAU ⟨hz, z.property⟩
    · intro z hz
      exact hBV ⟨hz, z.property⟩

private def preimageBaseRestrictHomeomorph (f : X → Y) {O Oy : Set Y} (hOyO : Oy ⊆ O) :
    baseRestrict f O ⁻¹' (((↑) : O → Y) ⁻¹' Oy) ≃ₜ f ⁻¹' Oy where
  toFun z := ⟨z.val.val, z.property⟩
  invFun w := ⟨⟨w.val, hOyO w.property⟩, w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk fun z ↦ z.property
  continuous_invFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk continuous_subtypeVal fun w : f ⁻¹' Oy ↦ hOyO w.property)
      fun w : f ⁻¹' Oy ↦ w.property

private def preimageBaseRestrictImageHomeomorph (f : X → Y) (O : Set Y) (Oy₀ : Set O) :
    baseRestrict f O ⁻¹' Oy₀ ≃ₜ f ⁻¹' (((↑) : O → Y) '' Oy₀) where
  toFun z := ⟨z.val.val, ⟨baseRestrict f O z.val, z.property, rfl⟩⟩
  invFun w :=
    ⟨⟨w.val, Subtype.coe_image_subset O Oy₀ w.property⟩, by
      obtain ⟨u, hu, hwu⟩ := w.property
      have hEq : (⟨f w.val, Subtype.coe_image_subset O Oy₀ w.property⟩ : O) = u :=
        Subtype.ext hwu.symm
      exact hEq ▸ hu⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal)
      fun z ↦ ⟨baseRestrict f O z.val, z.property, rfl⟩
  continuous_invFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk continuous_subtypeVal
        fun w : f ⁻¹' (((↑) : O → Y) '' Oy₀) ↦ Subtype.coe_image_subset O Oy₀ w.property)
      fun w : f ⁻¹' (((↑) : O → Y) '' Oy₀) ↦ by
        obtain ⟨u, hu, hwu⟩ := w.property
        have hEq : (⟨f w.val, Subtype.coe_image_subset O Oy₀ w.property⟩ : O) = u :=
          Subtype.ext hwu.symm
        exact hEq ▸ hu

private theorem isPrenormalMap_congr_homeomorph {f : X → Y} {f' : X' → Y'}
    (eX : X' ≃ₜ X) (eY : Y ≃ₜ Y') (hcomm : ∀ x', f' x' = eY (f (eX x')))
    (hf : IsPrenormalMap f) : IsPrenormalMap f' := by
  intro A' B' hA' hB' hAB' y'
  have hA : IsClosed (eX '' A') := eX.isClosedMap _ hA'
  have hB : IsClosed (eX '' B') := eX.isClosedMap _ hB'
  have hAB : Disjoint (eX '' A') (eX '' B') := disjoint_image_of_injective eX.injective hAB'
  obtain ⟨Oy, hOy, hy, hsep⟩ := hf (eX '' A') (eX '' B') hA hB hAB (eY.symm y')
  refine ⟨eY '' Oy, eY.isOpenMap _ hOy, ⟨eY.symm y', hy, eY.apply_symm_apply y'⟩, ?_⟩
  have hmem : ∀ z : f' ⁻¹' (eY '' Oy), eX z.val ∈ f ⁻¹' Oy := by
    intro z
    have hz : f' z.val ∈ eY '' Oy := z.property
    rw [hcomm z.val] at hz
    exact eY.injective.mem_set_image.mp hz
  let g : f' ⁻¹' (eY '' Oy) → f ⁻¹' Oy := fun z ↦ ⟨eX z.val, hmem z⟩
  have hg : Continuous g := (eX.continuous.comp continuous_subtypeVal).subtype_mk hmem
  refine (hsep.preimage hg).mono ?_ ?_
  · intro z hz
    exact ⟨z.val, hz, rfl⟩
  · intro z hz
    exact ⟨z.val, hz, rfl⟩

private theorem isNormalMap_congr_homeomorph {f : X → Y} {f' : X' → Y'}
    (eX : X' ≃ₜ X) (eY : Y ≃ₜ Y') (hcomm : ∀ x', f' x' = eY (f (eX x')))
    (hf : IsNormalMap f) : IsNormalMap f' := by
  intro O' hO'
  have hO : IsOpen (eY ⁻¹' O') := hO'.preimage eY.continuous
  have hgX_to : ∀ z : f' ⁻¹' O', eX z.val ∈ f ⁻¹' (eY ⁻¹' O') := by
    intro z
    change eY (f (eX z.val)) ∈ O'
    rw [← hcomm z.val]
    exact z.property
  have hgX_inv : ∀ w : f ⁻¹' (eY ⁻¹' O'), eX.symm w.val ∈ f' ⁻¹' O' := by
    intro w
    change f' (eX.symm w.val) ∈ O'
    rw [hcomm (eX.symm w.val), eX.apply_symm_apply]
    exact w.property
  let gX : f' ⁻¹' O' ≃ₜ f ⁻¹' (eY ⁻¹' O') :=
    { toFun := fun z ↦ ⟨eX z.val, hgX_to z⟩
      invFun := fun w ↦ ⟨eX.symm w.val, hgX_inv w⟩
      left_inv := fun z ↦ Subtype.ext (eX.symm_apply_apply z.val)
      right_inv := fun w ↦ Subtype.ext (eX.apply_symm_apply w.val)
      continuous_toFun := (eX.continuous.comp continuous_subtypeVal).subtype_mk hgX_to
      continuous_invFun := (eX.symm.continuous.comp continuous_subtypeVal).subtype_mk hgX_inv }
  have hgY_inv : ∀ y' : O', eY.symm y'.val ∈ eY ⁻¹' O' := by
    intro y'
    change eY (eY.symm y'.val) ∈ O'
    rw [eY.apply_symm_apply]
    exact y'.property
  let gY : eY ⁻¹' O' ≃ₜ O' :=
    { toFun := fun y ↦ ⟨eY y.val, y.property⟩
      invFun := fun y' ↦ ⟨eY.symm y'.val, hgY_inv y'⟩
      left_inv := fun y ↦ Subtype.ext (eY.symm_apply_apply y.val)
      right_inv := fun y' ↦ Subtype.ext (eY.apply_symm_apply y'.val)
      continuous_toFun := (eY.continuous.comp continuous_subtypeVal).subtype_mk fun y ↦ y.property
      continuous_invFun := (eY.symm.continuous.comp continuous_subtypeVal).subtype_mk hgY_inv }
  refine isPrenormalMap_congr_homeomorph gX gY (fun z ↦ ?_) (hf (eY ⁻¹' O') hO)
  ext
  exact hcomm z.val

/-- Every normal map is prenormal (obtained by specializing `IsNormalMap` to `O = Set.univ`). -/
theorem IsNormalMap.isPrenormalMap {f : X → Y} (hf : IsNormalMap f) : IsPrenormalMap f :=
  isPrenormalMap_congr_homeomorph (Homeomorph.Set.univ X).symm (Homeomorph.Set.univ Y)
    (fun _ ↦ rfl) (hf Set.univ isOpen_univ)

/-- Subspace characterization of `IsNormalMap f` in terms of subsets `A, B` of `X` whose traces on
`f ⁻¹' O` are closed and disjoint. -/
theorem isNormalMap_iff_forall_isOpen {f : X → Y} :
    IsNormalMap f ↔
      ∀ (O : Set Y), IsOpen O → ∀ (A B : Set X),
        IsClosed (((↑) : f ⁻¹' O → X) ⁻¹' A) →
        IsClosed (((↑) : f ⁻¹' O → X) ⁻¹' B) →
        Disjoint (((↑) : f ⁻¹' O → X) ⁻¹' A) (((↑) : f ⁻¹' O → X) ⁻¹' B) →
        ∀ y ∈ O, ∃ Oy ⊆ O, IsOpen Oy ∧ y ∈ Oy ∧
          SeparatedNhds (((↑) : f ⁻¹' Oy → X) ⁻¹' A) (((↑) : f ⁻¹' Oy → X) ⁻¹' B) := by
  constructor
  · intro hf O hO A B hA hB hAB y hyO
    obtain ⟨Oy₀, hOy₀, hy₀, hsep⟩ :=
      hf O hO (((↑) : f ⁻¹' O → X) ⁻¹' A) (((↑) : f ⁻¹' O → X) ⁻¹' B) hA hB hAB ⟨y, hyO⟩
    let e := preimageBaseRestrictImageHomeomorph f O Oy₀
    refine ⟨((↑) : O → Y) '' Oy₀, Subtype.coe_image_subset O Oy₀,
      hO.isOpenMap_subtypeVal _ hOy₀, ⟨⟨y, hyO⟩, hy₀, rfl⟩, ?_⟩
    exact (hsep.preimage e.symm.continuous).mono (fun _ hz ↦ hz) (fun _ hz ↦ hz)
  · intro h O hO A₀ B₀ hA₀ hB₀ hAB₀ y₀
    let A : Set X := ((↑) : f ⁻¹' O → X) '' A₀
    let B : Set X := ((↑) : f ⁻¹' O → X) '' B₀
    have hA_pre : ((↑) : f ⁻¹' O → X) ⁻¹' A = A₀ := preimage_image_eq _ Subtype.coe_injective
    have hB_pre : ((↑) : f ⁻¹' O → X) ⁻¹' B = B₀ := preimage_image_eq _ Subtype.coe_injective
    obtain ⟨Oy, hOyO, hOy, hyOy, hsep⟩ :=
      h O hO A B (hA_pre.symm ▸ hA₀) (hB_pre.symm ▸ hB₀)
        (by rwa [hA_pre, hB_pre]) y₀.val y₀.property
    refine ⟨((↑) : O → Y) ⁻¹' Oy, hOy.preimage continuous_subtypeVal, hyOy, ?_⟩
    let e := preimageBaseRestrictHomeomorph f hOyO
    refine (hsep.preimage e.continuous).mono ?_ ?_
    · intro z hz
      exact ⟨z.val, hz, rfl⟩
    · intro z hz
      exact ⟨z.val, hz, rfl⟩

/-- Ambient open-set characterization of `IsNormalMap f` for a continuous map `f : X → Y`: at each
`y ∈ O`, the separating neighborhoods in `f ⁻¹' Oy` can be chosen as disjoint open subsets of the
ambient space `X` contained in `f ⁻¹' Oy`. -/
theorem isNormalMap_iff_forall_exists_isOpen {f : X → Y} (hf : Continuous f) :
    IsNormalMap f ↔
      ∀ (O : Set Y), IsOpen O → ∀ (A B : Set X),
        IsClosed (((↑) : f ⁻¹' O → X) ⁻¹' A) →
        IsClosed (((↑) : f ⁻¹' O → X) ⁻¹' B) →
        Disjoint (((↑) : f ⁻¹' O → X) ⁻¹' A) (((↑) : f ⁻¹' O → X) ⁻¹' B) →
        ∀ y ∈ O, ∃ Oy ⊆ O, ∃ U V, IsOpen Oy ∧ y ∈ Oy ∧ IsOpen U ∧ IsOpen V ∧
          U ⊆ f ⁻¹' Oy ∧ V ⊆ f ⁻¹' Oy ∧
          A ∩ f ⁻¹' Oy ⊆ U ∧ B ∩ f ⁻¹' Oy ⊆ V ∧ Disjoint U V := by
  rw [isNormalMap_iff_forall_isOpen]
  constructor
  · intro h O hO A B hA hB hAB y hyO
    obtain ⟨Oy, hOyO, hOy, hyOy, U₀, V₀, hU₀, hV₀, hAU₀, hBV₀, hUV₀⟩ :=
      h O hO A B hA hB hAB y hyO
    have hOy' : IsOpen (f ⁻¹' Oy) := hOy.preimage hf
    refine ⟨Oy, hOyO, ((↑) : f ⁻¹' Oy → X) '' U₀, ((↑) : f ⁻¹' Oy → X) '' V₀, hOy, hyOy,
      hOy'.isOpenMap_subtypeVal _ hU₀, hOy'.isOpenMap_subtypeVal _ hV₀,
      Subtype.coe_image_subset _ _, Subtype.coe_image_subset _ _, ?_, ?_,
      disjoint_image_of_injective Subtype.coe_injective hUV₀⟩
    · intro x hx
      exact ⟨⟨x, hx.2⟩, hAU₀ hx.1, rfl⟩
    · intro x hx
      exact ⟨⟨x, hx.2⟩, hBV₀ hx.1, rfl⟩
  · intro h O hO A B hA hB hAB y hyO
    obtain ⟨Oy, hOyO, U, V, hOy, hyOy, hU, hV, _, _, hAU, hBV, hUV⟩ :=
      h O hO A B hA hB hAB y hyO
    refine ⟨Oy, hOyO, hOy, hyOy, ((↑) : f ⁻¹' Oy → X) ⁻¹' U, ((↑) : f ⁻¹' Oy → X) ⁻¹' V,
      hU.preimage continuous_subtypeVal, hV.preimage continuous_subtypeVal, ?_, ?_,
      hUV.preimage _⟩
    · intro z hz
      exact hAU ⟨hz, z.property⟩
    · intro z hz
      exact hBV ⟨hz, z.property⟩

/-- Small Urysohn shrinking characterization of prenormal mappings (Liseev): a map `f : X → Y` is
prenormal if and only if for every closed set `F ⊆ X`, every open neighborhood `U` of `F` in `X`,
and every `y : Y`, there exist an open neighborhood `Oy` of `y` and an open set `V` in `f ⁻¹' Oy`
separating the trace of `F` from the complement of `U` via `closure V`. -/
theorem isPrenormalMap_iff_exists_closure_subset {f : X → Y} :
    IsPrenormalMap f ↔
      ∀ (F U : Set X), IsClosed F → IsOpen U → F ⊆ U →
        ∀ y : Y, ∃ (Oy : Set Y) (V : Set (f ⁻¹' Oy)),
          IsOpen Oy ∧ y ∈ Oy ∧ IsOpen V ∧
            ((↑) : f ⁻¹' Oy → X) ⁻¹' F ⊆ V ∧
            closure V ⊆ ((↑) : f ⁻¹' Oy → X) ⁻¹' U := by
  constructor
  · intro hf F U hF hU hFU y
    obtain ⟨Oy, hOy, hy, V, W, hV, hW, hFV, hUW, hVW⟩ :=
      hf F Uᶜ hF hU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hFU) y
    refine ⟨Oy, V, hOy, hy, hV, hFV, ?_⟩
    have hclV : closure V ⊆ Wᶜ := closure_minimal hVW.subset_compl_right hW.isClosed_compl
    exact hclV.trans (compl_subset_comm.mp hUW)
  · intro h A B hA hB hAB y
    obtain ⟨Oy, V, hOy, hy, hV, hAV, hclV⟩ :=
      h A Bᶜ hA hB.isOpen_compl hAB.subset_compl_right y
    refine ⟨Oy, hOy, hy, V, (closure V)ᶜ, hV, isClosed_closure.isOpen_compl, hAV, ?_,
      disjoint_compl_right.mono_left subset_closure⟩
    exact subset_compl_comm.mp hclV

/-- Ambient small Urysohn shrinking lemma for normal continuous mappings: given an open base set
`O ⊆ Y`, a point `y ∈ O`, and subsets `F ⊆ W` of `X` whose traces on `f ⁻¹' O` are closed and
open respectively, there exist an open neighborhood `Oy ⊆ O` of `y` and an ambient open set
`V ⊆ f ⁻¹' Oy` such that `F ∩ f ⁻¹' Oy ⊆ V` and `subspaceClosure (f ⁻¹' Oy) V ⊆ W ∩ f ⁻¹' Oy`. -/
theorem IsNormalMap.exists_isOpen_subspaceClosure_subset
    {f : X → Y} (hf : IsNormalMap f) (hfc : Continuous f)
    {O : Set Y} (hO : IsOpen O) {y : Y} (hyO : y ∈ O)
    {F W : Set X} (hFW : F ⊆ W)
    (hF : IsClosed (((↑) : f ⁻¹' O → X) ⁻¹' F))
    (hW : IsOpen (((↑) : f ⁻¹' O → X) ⁻¹' W)) :
    ∃ Oy ⊆ O, ∃ V ⊆ f ⁻¹' Oy, IsOpen Oy ∧ y ∈ Oy ∧ IsOpen V ∧
      F ∩ f ⁻¹' Oy ⊆ V ∧ subspaceClosure (f ⁻¹' Oy) V ⊆ W ∩ f ⁻¹' Oy := by
  obtain ⟨Oy₀, V₀, hOy₀, hy₀, hV₀, hFV₀, hclV₀⟩ :=
    (isPrenormalMap_iff_exists_closure_subset.mp (hf O hO))
      (((↑) : f ⁻¹' O → X) ⁻¹' F) (((↑) : f ⁻¹' O → X) ⁻¹' W)
      hF hW (preimage_mono hFW) ⟨y, hyO⟩
  let Oy : Set Y := ((↑) : O → Y) '' Oy₀
  have hOyO : Oy ⊆ O := Subtype.coe_image_subset O Oy₀
  have hOy_open : IsOpen Oy := hO.isOpenMap_subtypeVal _ hOy₀
  let e := preimageBaseRestrictImageHomeomorph f O Oy₀
  let V₁ : Set (f ⁻¹' Oy) := e.symm ⁻¹' V₀
  have hV₁_open : IsOpen V₁ := hV₀.preimage e.symm.continuous
  let V : Set X := ((↑) : f ⁻¹' Oy → X) '' V₁
  have hOy_f : IsOpen (f ⁻¹' Oy) := hOy_open.preimage hfc
  refine ⟨Oy, hOyO, V, Subtype.coe_image_subset _ _, hOy_open, ⟨⟨y, hyO⟩, hy₀, rfl⟩,
    hOy_f.isOpenMap_subtypeVal _ hV₁_open, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hx.2⟩, hFV₀ hx.1, rfl⟩
  · rw [subspaceClosure, preimage_image_eq _ Subtype.coe_injective]
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, w.property⟩
    have hw' : e.symm w ∈ closure V₀ := e.symm.continuous.closure_preimage_subset V₀ hw
    exact hclV₀ hw'

/-- Hereditary normality characterization (Liseev): a map `f : X → Y` is hereditarily normal if and
only if its restriction `X₀.domRestrict f : X₀ → Y` to every subset `X₀ ⊆ X` is prenormal. -/
theorem isHereditarilyNormalMap_iff_forall_isPrenormalMap {f : X → Y} :
    IsHereditarilyNormalMap f ↔ ∀ X₀ : Set X, IsPrenormalMap (X₀.domRestrict f) := by
  refine ⟨fun hf X₀ ↦ (hf X₀).isPrenormalMap, fun h X₀ O hO A₀ B₀ hA₀ hB₀ hAB₀ y₀ ↦ ?_⟩
  let X₁ : Set X := X₀ ∩ f ⁻¹' O
  let e : (X₀.domRestrict f) ⁻¹' O ≃ₜ X₁ :=
    { toFun := fun z ↦ ⟨z.val.val, z.val.property, z.property⟩
      invFun := fun w ↦ ⟨⟨w.val, w.property.1⟩, w.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal)
          fun z : (X₀.domRestrict f) ⁻¹' O ↦ ⟨z.val.property, z.property⟩
      continuous_invFun :=
        Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtypeVal fun w : X₁ ↦ w.property.1)
          fun w : X₁ ↦ w.property.2 }
  obtain ⟨Oy', hOy', hyOy', hsep⟩ :=
    h X₁ (e.symm ⁻¹' A₀) (e.symm ⁻¹' B₀)
      (hA₀.preimage e.symm.continuous) (hB₀.preimage e.symm.continuous)
      (hAB₀.preimage e.symm) y₀.val
  let Oy : Set Y := Oy' ∩ O
  refine ⟨((↑) : O → Y) ⁻¹' Oy, (hOy'.inter hO).preimage continuous_subtypeVal,
    ⟨hyOy', y₀.property⟩, ?_⟩
  let g : baseRestrict (X₀.domRestrict f) O ⁻¹' (((↑) : O → Y) ⁻¹' Oy) →
      (X₁.domRestrict f) ⁻¹' Oy' :=
    fun z ↦ ⟨e z.val, z.property.1⟩
  have hg : Continuous g :=
    Continuous.subtype_mk (e.continuous.comp continuous_subtypeVal) fun z ↦ z.property.1
  refine (hsep.preimage hg).mono ?_ ?_
  · intro z hz
    exact hz
  · intro z hz
    exact hz

/-- Every hereditarily normal map is a normal map. -/
theorem IsHereditarilyNormalMap.isNormalMap {f : X → Y} (hf : IsHereditarilyNormalMap f) :
    IsNormalMap f :=
  isNormalMap_congr_homeomorph (Homeomorph.Set.univ X).symm (Homeomorph.refl Y)
    (fun _ ↦ rfl) (hf Set.univ)

/-- Hereditary normality is inherited by restricting `f : X → Y` to any subset `X₀ ⊆ X`. -/
theorem IsHereditarilyNormalMap.domRestrict {f : X → Y} (hf : IsHereditarilyNormalMap f)
    (X₀ : Set X) : IsHereditarilyNormalMap (X₀.domRestrict f) := by
  rw [isHereditarilyNormalMap_iff_forall_isPrenormalMap] at hf ⊢
  intro S
  let X₁ : Set X := ((↑) : X₀ → X) '' S
  have hmemX₀ : ∀ w : X₁, w.val ∈ X₀ := fun w ↦ Subtype.coe_image_subset X₀ S w.property
  have hmemS : ∀ w : X₁, (⟨w.val, hmemX₀ w⟩ : X₀) ∈ S := by
    intro w
    obtain ⟨u, hu, hwu⟩ := w.property
    have hEq : (⟨w.val, hmemX₀ w⟩ : X₀) = u := Subtype.ext hwu.symm
    exact hEq ▸ hu
  let e : S ≃ₜ X₁ :=
    { toFun := fun z ↦ ⟨z.val.val, ⟨z.val, z.property, rfl⟩⟩
      invFun := fun w ↦ ⟨⟨w.val, hmemX₀ w⟩, hmemS w⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal)
          fun z : S ↦ ⟨z.val, z.property, rfl⟩
      continuous_invFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtypeVal hmemX₀) hmemS }
  exact isPrenormalMap_congr_homeomorph e (Homeomorph.refl Y) (fun _ ↦ rfl) (hf X₁)

/-! ### 4. Identity, normal-domain, and constant-mapping bridges -/

/-- Every closed topological embedding `f : X → Y` is prenormal. -/
theorem IsPrenormalMap.of_isClosedEmbedding {f : X → Y}
    (hf : Topology.IsClosedEmbedding f) : IsPrenormalMap f := by
  intro A B hA hB hAB y
  by_cases hyA : y ∈ f '' A
  · obtain ⟨x, hxA, rfl⟩ := hyA
    have hyB : f x ∉ f '' B := by
      rintro ⟨x', hxB, hEq⟩
      exact hAB.notMem_of_mem_left hxA (hf.injective hEq ▸ hxB)
    refine ⟨(f '' B)ᶜ, (hf.isClosedMap B hB).isOpen_compl, hyB, ?_⟩
    have hEmpty : ((↑) : f ⁻¹' (f '' B)ᶜ → X) ⁻¹' B = ∅ := by
      ext z
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hzB
      exact z.property ⟨z.val, hzB, rfl⟩
    rw [hEmpty]
    exact SeparatedNhds.empty_right _
  · refine ⟨(f '' A)ᶜ, (hf.isClosedMap A hA).isOpen_compl, hyA, ?_⟩
    have hEmpty : ((↑) : f ⁻¹' (f '' A)ᶜ → X) ⁻¹' A = ∅ := by
      ext z
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hzA
      exact z.property ⟨z.val, hzA, rfl⟩
    rw [hEmpty]
    exact SeparatedNhds.empty_left _

/-- Every closed topological embedding `f : X → Y` is a normal map. -/
theorem IsNormalMap.of_isClosedEmbedding {f : X → Y}
    (hf : Topology.IsClosedEmbedding f) : IsNormalMap f := by
  intro O _
  have hClosed : Topology.IsClosedEmbedding (baseRestrict f O) := by
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_baseRestrict hf.continuous)
      (fun x₁ x₂ hEq ↦ Subtype.ext (hf.injective (congrArg Subtype.val hEq))) fun F hF ↦ ?_
    obtain ⟨C, hC, rfl⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hF
    rw [Topology.IsInducing.subtypeVal.isClosed_iff]
    refine ⟨f '' C, hf.isClosedMap C hC, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hxC, hxy⟩
      have hxO : x ∈ f ⁻¹' O := by
        change f x ∈ O
        rw [hxy]
        exact y.property
      exact ⟨⟨x, hxO⟩, hxC, Subtype.ext hxy⟩
    · rintro ⟨x, hxC, rfl⟩
      exact ⟨x.val, hxC, rfl⟩
  exact IsPrenormalMap.of_isClosedEmbedding hClosed

/-- Every map `f : X → Y` out of a normal topological space `X` is prenormal. -/
theorem IsPrenormalMap.of_normalSpace [NormalSpace X] {f : X → Y} : IsPrenormalMap f := by
  intro A B hA hB hAB y
  exact ⟨Set.univ, isOpen_univ, mem_univ y,
    (normal_separation hA hB hAB).preimage continuous_subtypeVal⟩

/-- Every continuous map `f : X → Y` from a normal space `X` into a perfectly normal space `Y` is a
normal map (since every open subset of `Y` is an $F_\sigma$-set, hence its preimage in `X` is an
$F_\sigma$-subspace and therefore normal). -/
theorem IsNormalMap.of_normalSpace_of_perfectlyNormalSpace [NormalSpace X] [PerfectlyNormalSpace Y]
    {f : X → Y} (hf : Continuous f) : IsNormalMap f := by
  intro O hO
  have hFσ : IsFσ (f ⁻¹' O) :=
    ((perfectlyNormalSpace_iff_normalSpace_and_forall_isOpen_isFσ.mp inferInstance).2 O hO).preimage
      hf
  have : NormalSpace (f ⁻¹' O) := hFσ.normalSpace
  exact IsPrenormalMap.of_normalSpace

/-- Every map `f : X → Y` out of a completely normal topological space `X` is hereditarily
normal. -/
theorem IsHereditarilyNormalMap.of_completelyNormalSpace [CompletelyNormalSpace X] {f : X → Y} :
    IsHereditarilyNormalMap f :=
  isHereditarilyNormalMap_iff_forall_isPrenormalMap.mpr fun _ ↦ IsPrenormalMap.of_normalSpace

/-- Every map `f : X → Y` out of a completely normal topological space `X` is a normal map. -/
theorem IsNormalMap.of_completelyNormalSpace [CompletelyNormalSpace X] {f : X → Y} :
    IsNormalMap f :=
  IsHereditarilyNormalMap.of_completelyNormalSpace.isNormalMap

/-- Over a one-point base `[Unique Y]`, a map `f : X → Y` is prenormal if and only if its domain
`X` is a normal space. -/
theorem isPrenormalMap_const_iff_normalSpace [Unique Y] {f : X → Y} :
    IsPrenormalMap f ↔ NormalSpace X := by
  constructor
  · intro hf
    refine ⟨fun A B hA hB hAB ↦ ?_⟩
    obtain ⟨Oy, _, hyOy, hsep⟩ := hf A B hA hB hAB default
    have hOy : Oy = Set.univ := eq_univ_of_forall fun y ↦ Subsingleton.elim default y ▸ hyOy
    subst hOy
    let g : X → f ⁻¹' (Set.univ : Set Y) := fun x ↦ ⟨x, trivial⟩
    have hg : Continuous g := continuous_id.subtype_mk fun _ ↦ trivial
    exact hsep.preimage hg
  · intro _
    exact IsPrenormalMap.of_normalSpace

/-- Over a one-point base `[Unique Y]`, a map `f : X → Y` is a normal map if and only if its domain
`X` is a normal space. -/
theorem isNormalMap_const_iff_normalSpace [Unique Y] {f : X → Y} :
    IsNormalMap f ↔ NormalSpace X := by
  refine ⟨fun hf ↦ isPrenormalMap_const_iff_normalSpace.mp hf.isPrenormalMap, fun _ O _ ↦ ?_⟩
  rcases eq_empty_or_nonempty O with rfl | ⟨y₀, hy₀⟩
  · intro _ _ _ _ _ y
    exact False.elim (notMem_empty y.val y.property)
  · have hO : O = Set.univ := eq_univ_of_forall fun y ↦ Subsingleton.elim y₀ y ▸ hy₀
    subst hO
    have : NormalSpace (f ⁻¹' (Set.univ : Set Y)) := (Homeomorph.Set.univ X).symm.normalSpace
    exact IsPrenormalMap.of_normalSpace

/-- Over a one-point base `[Unique Y]`, a map `f : X → Y` is hereditarily normal if and only if its
domain `X` is a completely normal space. -/
theorem isHereditarilyNormalMap_const_iff_completelyNormalSpace [Unique Y] {f : X → Y} :
    IsHereditarilyNormalMap f ↔ CompletelyNormalSpace X := by
  rw [IsHereditarilyNormalMap, completelyNormalSpace_iff_forall_normalSpace]
  exact forall_congr' fun _ ↦ isNormalMap_const_iff_normalSpace

/-- Over a one-point base `[Unique Y]`, a subset `X₀ ⊆ X` is an $F_\sigma$-submapping of `f : X → Y`
if and only if `X₀` is an $F_\sigma$-set in `X`. -/
theorem isFsigmaSubmap_const_iff_isFσ [Unique Y] {f : X → Y} {X₀ : Set X} :
    IsFsigmaSubmap f X₀ ↔ IsFσ X₀ := by
  constructor
  · intro hf
    obtain ⟨Oy, _, hyOy, hFσ⟩ := hf default
    have hOy : Oy = Set.univ := eq_univ_of_forall fun y ↦ Subsingleton.elim default y ▸ hyOy
    subst hOy
    let g : X → f ⁻¹' (Set.univ : Set Y) := fun x ↦ ⟨x, trivial⟩
    have hg : Continuous g := continuous_id.subtype_mk fun _ ↦ trivial
    change IsFσ (g ⁻¹' (((↑) : f ⁻¹' (Set.univ : Set Y) → X) ⁻¹' X₀))
    exact IsFσ.preimage hg hFσ
  · intro hX₀ y
    exact ⟨Set.univ, isOpen_univ, mem_univ y, IsFσ.preimage continuous_subtypeVal hX₀⟩

end FiberwiseNormalMaps

section IdentityMaps

/-- On every topological space `X`, the identity map `id : X → X` is prenormal. -/
theorem isPrenormalMap_id (X : Type*) [TopologicalSpace X] : IsPrenormalMap (id : X → X) :=
  IsPrenormalMap.of_isClosedEmbedding Topology.IsClosedEmbedding.id

/-- On every topological space `X`, the identity map `id : X → X` is a normal map. -/
theorem isNormalMap_id (X : Type*) [TopologicalSpace X] : IsNormalMap (id : X → X) :=
  IsNormalMap.of_isClosedEmbedding Topology.IsClosedEmbedding.id

/-- On every completely normal topological space `X`, the identity map `id : X → X` is hereditarily
normal. -/
theorem isHereditarilyNormalMap_id_of_completelyNormalSpace (X : Type*) [TopologicalSpace X]
    [CompletelyNormalSpace X] : IsHereditarilyNormalMap (id : X → X) :=
  IsHereditarilyNormalMap.of_completelyNormalSpace

end IdentityMaps

/-! ### 5. Concrete `[Nontrivial]` separation witnesses -/

section SeparationWitnesses

/-- The second coordinate projection `Prod.snd : ℝ × ℝ → ℝ` is a hereditarily normal mapping. -/
theorem isHereditarilyNormalMap_prod_snd_real :
    IsHereditarilyNormalMap (Prod.snd : ℝ × ℝ → ℝ) :=
  IsHereditarilyNormalMap.of_completelyNormalSpace

/-- The 3-point "open vee" topological space on `Fin 3`, whose open sets are precisely `∅`, `{1}`,
`{0, 1}`, `{1, 2}`, and `Set.univ` (equivalently, every nonempty open set contains `1`). In this
space `{0}` and `{2}` are disjoint closed singletons that admit no disjoint open neighborhoods. -/
@[expose] def ThreePointVeeSpace : Type := Fin 3

/-- Point `0` of `ThreePointVeeSpace`. -/
@[expose] def ThreePointVeeSpace.p0 : ThreePointVeeSpace := (0 : Fin 3)

/-- Point `1` (the focal open point) of `ThreePointVeeSpace`. -/
@[expose] def ThreePointVeeSpace.p1 : ThreePointVeeSpace := (1 : Fin 3)

/-- Point `2` of `ThreePointVeeSpace`. -/
@[expose] def ThreePointVeeSpace.p2 : ThreePointVeeSpace := (2 : Fin 3)

/-- `ThreePointVeeSpace` has decidable equality. -/
instance : DecidableEq ThreePointVeeSpace :=
  inferInstanceAs (DecidableEq (Fin 3))

/-- `ThreePointVeeSpace` is finite with 3 elements. -/
instance : Fintype ThreePointVeeSpace :=
  inferInstanceAs (Fintype (Fin 3))

/-- `ThreePointVeeSpace` has at least two distinct points. -/
instance : Nontrivial ThreePointVeeSpace :=
  inferInstanceAs (Nontrivial (Fin 3))

/-- Topology on `ThreePointVeeSpace` whose open sets are `∅`, `{1}`, `{0, 1}`, `{1, 2}`, and
`Set.univ`. -/
instance instTopologicalSpaceThreePointVeeSpace : TopologicalSpace ThreePointVeeSpace where
  IsOpen U := ∀ x ∈ U, ThreePointVeeSpace.p1 ∈ U
  isOpen_univ := fun _ _ ↦ mem_univ _
  isOpen_inter := fun _ _ hs ht x hx ↦ ⟨hs x hx.1, ht x hx.2⟩
  isOpen_sUnion := fun _ hS x ⟨t, htS, hxt⟩ ↦ ⟨t, htS, hS t htS x hxt⟩

/-- Explicit characterization of open subsets of `ThreePointVeeSpace`. -/
theorem isOpen_threePointVeeSpace_iff {U : Set ThreePointVeeSpace} :
    IsOpen U ↔ ∀ x ∈ U, ThreePointVeeSpace.p1 ∈ U := by
  rfl

/-- Explicit enumeration of the five open sets of `ThreePointVeeSpace`. -/
theorem isOpen_threePointVeeSpace_iff_eq {U : Set ThreePointVeeSpace} :
    IsOpen U ↔
      U = ∅ ∨
        U = {ThreePointVeeSpace.p1} ∨
        U = {ThreePointVeeSpace.p0, ThreePointVeeSpace.p1} ∨
        U = {ThreePointVeeSpace.p1, ThreePointVeeSpace.p2} ∨
        U = Set.univ := by
  rw [isOpen_threePointVeeSpace_iff]
  constructor
  · intro hU
    rcases eq_empty_or_nonempty U with rfl | ⟨x₀, hx₀⟩
    · exact Or.inl rfl
    · have hp1 : ThreePointVeeSpace.p1 ∈ U := hU x₀ hx₀
      by_cases hp0 : ThreePointVeeSpace.p0 ∈ U <;> by_cases hp2 : ThreePointVeeSpace.p2 ∈ U
      · refine Or.inr (Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun x ↦ ?_))))
        rcases x with ⟨_ | _ | _ | n, hn⟩
        · exact hp0
        · exact hp1
        · exact hp2
        · omega
      · refine Or.inr (Or.inr (Or.inl (Subset.antisymm (fun x hx ↦ ?_) ?_)))
        · rcases x with ⟨_ | _ | _ | n, hn⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim (hp2 hx)
          · omega
        · rintro x (rfl | rfl) <;> assumption
      · refine Or.inr (Or.inr (Or.inr (Or.inl (Subset.antisymm (fun x hx ↦ ?_) ?_))))
        · rcases x with ⟨_ | _ | _ | n, hn⟩
          · exact False.elim (hp0 hx)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · omega
        · rintro x (rfl | rfl) <;> assumption
      · refine Or.inr (Or.inl (Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr hp1)))
        rcases x with ⟨_ | _ | _ | n, hn⟩
        · exact False.elim (hp0 hx)
        · rfl
        · exact False.elim (hp2 hx)
        · omega
  · rintro (rfl | rfl | rfl | rfl | rfl) x hx
    · exact False.elim hx
    · exact mem_singleton ThreePointVeeSpace.p1
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact mem_univ _

/-- `ThreePointVeeSpace` is not a normal topological space: `{p0}` and `{p2}` are disjoint closed
singletons, yet every open neighborhood of either point contains `p1`. -/
theorem not_normalSpace_threePointVeeSpace : ¬ NormalSpace ThreePointVeeSpace := by
  intro hNorm
  have hp0_closed : IsClosed ({ThreePointVeeSpace.p0} : Set ThreePointVeeSpace) := by
    rw [← isOpen_compl_iff, isOpen_threePointVeeSpace_iff]
    intro _ _
    decide
  have hp2_closed : IsClosed ({ThreePointVeeSpace.p2} : Set ThreePointVeeSpace) := by
    rw [← isOpen_compl_iff, isOpen_threePointVeeSpace_iff]
    intro _ _
    decide
  have hdisj :
      Disjoint ({ThreePointVeeSpace.p0} : Set ThreePointVeeSpace) {ThreePointVeeSpace.p2} := by
    rw [disjoint_singleton]
    decide
  obtain ⟨U, V, hU, hV, h0U, h2V, hUV⟩ := normal_separation hp0_closed hp2_closed hdisj
  have h1U : ThreePointVeeSpace.p1 ∈ U :=
    isOpen_threePointVeeSpace_iff.mp hU _ (h0U (mem_singleton _))
  have h1V : ThreePointVeeSpace.p1 ∈ V :=
    isOpen_threePointVeeSpace_iff.mp hV _ (h2V (mem_singleton _))
  exact hUV.notMem_of_mem_left h1U h1V

/-- Despite `ThreePointVeeSpace` failing to be normal, its identity map is hereditarily normal. -/
theorem isHereditarilyNormalMap_id_threePointVeeSpace :
    IsHereditarilyNormalMap (id : ThreePointVeeSpace → ThreePointVeeSpace) := by
  rw [isHereditarilyNormalMap_iff_forall_isPrenormalMap]
  intro X₀ A B hA hB hAB y
  by_cases h1 : ThreePointVeeSpace.p1 ∈ X₀
  · by_cases h1A : (⟨ThreePointVeeSpace.p1, h1⟩ : X₀) ∈ A
    · obtain ⟨W, hW, hAW⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hA
      have hB_empty : B = ∅ := by
        ext z
        simp only [mem_empty_iff_false, iff_false]
        intro hzB
        have hz_notA : z ∉ A := hAB.notMem_of_mem_right hzB
        rw [← hAW] at hz_notA h1A
        have h1_notW : ThreePointVeeSpace.p1 ∈ Wᶜ :=
          isOpen_threePointVeeSpace_iff.mp hW.isOpen_compl z.val hz_notA
        exact h1_notW h1A
      rw [hB_empty]
      refine ⟨Set.univ, isOpen_univ, mem_univ y, ?_⟩
      rw [preimage_empty]
      exact SeparatedNhds.empty_right _
    · by_cases h1B : (⟨ThreePointVeeSpace.p1, h1⟩ : X₀) ∈ B
      · obtain ⟨W, hW, hBW⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hB
        have hA_empty : A = ∅ := by
          ext z
          simp only [mem_empty_iff_false, iff_false]
          intro hzA
          have hz_notB : z ∉ B := hAB.notMem_of_mem_left hzA
          rw [← hBW] at hz_notB h1B
          have h1_notW : ThreePointVeeSpace.p1 ∈ Wᶜ :=
            isOpen_threePointVeeSpace_iff.mp hW.isOpen_compl z.val hz_notB
          exact h1_notW h1B
        rw [hA_empty]
        refine ⟨Set.univ, isOpen_univ, mem_univ y, ?_⟩
        rw [preimage_empty]
        exact SeparatedNhds.empty_left _
      · let Oy : Set ThreePointVeeSpace := {y, ThreePointVeeSpace.p1}
        have hOy : IsOpen Oy := isOpen_threePointVeeSpace_iff.mpr fun _ _ ↦ Or.inr rfl
        by_cases hyA : y ∈ ((↑) : X₀ → ThreePointVeeSpace) '' A
        · obtain ⟨z₀, hz₀A, rfl⟩ := hyA
          have hyB : z₀.val ∉ ((↑) : X₀ → ThreePointVeeSpace) '' B := by
            rintro ⟨z₁, hz₁B, hEq⟩
            exact hAB.notMem_of_mem_left hz₀A (Subtype.ext hEq ▸ hz₁B)
          refine ⟨Oy, hOy, Or.inl rfl, ?_⟩
          have hEmpty : ((↑) : (X₀.domRestrict id) ⁻¹' Oy → X₀) ⁻¹' B = ∅ := by
            ext w
            simp only [mem_preimage, mem_empty_iff_false, iff_false]
            intro hwB
            have hwOy : w.val.val = z₀.val ∨ w.val.val = ThreePointVeeSpace.p1 := w.property
            rcases hwOy with hw_eq | hw_eq
            · exact hyB ⟨w.val, hwB, hw_eq⟩
            · have hw1 : w.val = ⟨ThreePointVeeSpace.p1, h1⟩ := Subtype.ext hw_eq
              exact h1B (hw1 ▸ hwB)
          rw [hEmpty]
          exact SeparatedNhds.empty_right _
        · refine ⟨Oy, hOy, Or.inl rfl, ?_⟩
          have hEmpty : ((↑) : (X₀.domRestrict id) ⁻¹' Oy → X₀) ⁻¹' A = ∅ := by
            ext w
            simp only [mem_preimage, mem_empty_iff_false, iff_false]
            intro hwA
            have hwOy : w.val.val = y ∨ w.val.val = ThreePointVeeSpace.p1 := w.property
            rcases hwOy with hw_eq | hw_eq
            · exact hyA ⟨w.val, hwA, hw_eq⟩
            · have hw1 : w.val = ⟨ThreePointVeeSpace.p1, h1⟩ := Subtype.ext hw_eq
              exact h1A (hw1 ▸ hwA)
          rw [hEmpty]
          exact SeparatedNhds.empty_left _
  · let Oy : Set ThreePointVeeSpace := {y, ThreePointVeeSpace.p1}
    have hOy : IsOpen Oy := isOpen_threePointVeeSpace_iff.mpr fun _ _ ↦ Or.inr rfl
    refine ⟨Oy, hOy, Or.inl rfl, ?_⟩
    by_cases hA_ne : (((↑) : (X₀.domRestrict id) ⁻¹' Oy → X₀) ⁻¹' A).Nonempty
    · obtain ⟨w₀, hw₀A⟩ := hA_ne
      have hw₀_eq : w₀.val.val = y := by
        have hw₀Oy : w₀.val.val = y ∨ w₀.val.val = ThreePointVeeSpace.p1 := w₀.property
        rcases hw₀Oy with hEq | hEq
        · exact hEq
        · exact False.elim (h1 (hEq ▸ w₀.val.property))
      have hEmpty : ((↑) : (X₀.domRestrict id) ⁻¹' Oy → X₀) ⁻¹' B = ∅ := by
        ext w
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro hwB
        have hw_eq : w.val.val = y := by
          have hwOy : w.val.val = y ∨ w.val.val = ThreePointVeeSpace.p1 := w.property
          rcases hwOy with hEq | hEq
          · exact hEq
          · exact False.elim (h1 (hEq ▸ w.val.property))
        have hw_eq_w₀ : w.val = w₀.val := Subtype.ext (hw_eq.trans hw₀_eq.symm)
        exact hAB.notMem_of_mem_left hw₀A (hw_eq_w₀ ▸ hwB)
      rw [hEmpty]
      exact SeparatedNhds.empty_right _
    · rw [not_nonempty_iff_eq_empty.mp hA_ne]
      exact SeparatedNhds.empty_left _

/-- The constant map `ThreePointVeeSpace → Unit` is not prenormal (hence not normal). -/
theorem not_isPrenormalMap_const_threePointVeeSpace :
    ¬ IsPrenormalMap (fun _ : ThreePointVeeSpace ↦ ()) :=
  isPrenormalMap_const_iff_normalSpace.not.mpr not_normalSpace_threePointVeeSpace

/-- The 4-point topological space obtained by adjoining an indiscrete top point `top` (`none`) to
`ThreePointVeeSpace`: a subset is open iff it is `Set.univ` or misses `top` and pulls back to an
open set on `ThreePointVeeSpace`. -/
@[ext]
structure FourPointTopExtSpace : Type where
  /-- Underlying `Option ThreePointVeeSpace` value (`none` is the indiscrete top point). -/
  val : Option ThreePointVeeSpace

/-- The adjoined indiscrete top point of `FourPointTopExtSpace`. -/
def FourPointTopExtSpace.top : FourPointTopExtSpace := ⟨none⟩

/-- Inclusion of `ThreePointVeeSpace` as an open subspace of `FourPointTopExtSpace`. -/
def FourPointTopExtSpace.inl (x : ThreePointVeeSpace) : FourPointTopExtSpace := ⟨some x⟩

private theorem FourPointTopExtSpace.inl_injective :
    Function.Injective FourPointTopExtSpace.inl :=
  fun _ _ h ↦ Option.some.inj (congrArg FourPointTopExtSpace.val h)

private theorem FourPointTopExtSpace.inl_ne_top (x : ThreePointVeeSpace) :
    FourPointTopExtSpace.inl x ≠ FourPointTopExtSpace.top := by
  rintro ⟨⟩

/-- `FourPointTopExtSpace` is nontrivial. -/
instance : Nontrivial FourPointTopExtSpace :=
  ⟨FourPointTopExtSpace.inl ThreePointVeeSpace.p0, FourPointTopExtSpace.top,
    FourPointTopExtSpace.inl_ne_top _⟩

/-- Topology on `FourPointTopExtSpace` in which `Set.univ` is the unique open neighborhood of
`FourPointTopExtSpace.top`, while `range FourPointTopExtSpace.inl` is an open subspace homeomorphic
to `ThreePointVeeSpace`. -/
instance instTopologicalSpaceFourPointTopExtSpace : TopologicalSpace FourPointTopExtSpace where
  IsOpen U :=
    U = Set.univ ∨ (FourPointTopExtSpace.top ∉ U ∧ IsOpen (FourPointTopExtSpace.inl ⁻¹' U))
  isOpen_univ := Or.inl rfl
  isOpen_inter := fun s t hs ht ↦ by
    rcases hs with rfl | ⟨hns, hos⟩
    · rw [univ_inter]
      exact ht
    · rcases ht with rfl | ⟨_, hot⟩
      · rw [inter_univ]
        exact Or.inr ⟨hns, hos⟩
      · exact Or.inr ⟨fun h ↦ hns h.1, hos.inter hot⟩
  isOpen_sUnion := fun S hS ↦ by
    by_cases hUniv : Set.univ ∈ S
    · exact Or.inl (eq_univ_of_subset (subset_sUnion_of_mem hUniv) rfl)
    · refine Or.inr ⟨?_, ?_⟩
      · rintro ⟨t, htS, hnt⟩
        rcases hS t htS with rfl | ⟨hnt', _⟩
        · exact hUniv htS
        · exact hnt' hnt
      · rw [preimage_sUnion]
        refine isOpen_biUnion fun t htS ↦ ?_
        rcases hS t htS with rfl | ⟨_, hot⟩
        · exact False.elim (hUniv htS)
        · exact hot

/-- Explicit characterization of open subsets of `FourPointTopExtSpace`. -/
theorem isOpen_fourPointTopExtSpace_iff {U : Set FourPointTopExtSpace} :
    IsOpen U ↔
      U = Set.univ ∨ (FourPointTopExtSpace.top ∉ U ∧ IsOpen (FourPointTopExtSpace.inl ⁻¹' U)) := by
  rfl

/-- `FourPointTopExtSpace` is a normal space (every nonempty closed subset contains `top`). -/
instance instNormalSpaceFourPointTopExtSpace : NormalSpace FourPointTopExtSpace where
  normal A B hA hB hAB := by
    by_cases hA_ne : A.Nonempty
    · have htopA : FourPointTopExtSpace.top ∈ A := by
        rcases isOpen_fourPointTopExtSpace_iff.mp hA.isOpen_compl with hEq | ⟨htop, _⟩
        · obtain ⟨x, hxA⟩ := hA_ne
          have hx_compl : x ∈ Aᶜ := hEq ▸ mem_univ x
          exact False.elim (hx_compl hxA)
        · exact not_not.mp htop
      have hB_empty : B = ∅ := by
        by_contra hB_ne
        obtain ⟨y, hyB⟩ := ne_empty_iff_nonempty.mp hB_ne
        have htopB : FourPointTopExtSpace.top ∈ B := by
          rcases isOpen_fourPointTopExtSpace_iff.mp hB.isOpen_compl with hEq | ⟨htop, _⟩
          · have hy_compl : y ∈ Bᶜ := hEq ▸ mem_univ y
            exact False.elim (hy_compl hyB)
          · exact not_not.mp htop
        exact hAB.notMem_of_mem_left htopA htopB
      rw [hB_empty]
      exact SeparatedNhds.empty_right _
    · rw [not_nonempty_iff_eq_empty.mp hA_ne]
      exact SeparatedNhds.empty_left _

private def fourPointRetract : FourPointTopExtSpace → ThreePointVeeSpace
  | ⟨none⟩ => ThreePointVeeSpace.p0
  | ⟨some x⟩ => x

private def homeomorphRangeInl : ThreePointVeeSpace ≃ₜ range FourPointTopExtSpace.inl where
  toFun x := ⟨FourPointTopExtSpace.inl x, x, rfl⟩
  invFun z := fourPointRetract z.val
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨_, ⟨x, rfl⟩⟩
    rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_def.mpr fun U hU ↦ ?_) fun x ↦ ⟨x, rfl⟩
    rcases isOpen_fourPointTopExtSpace_iff.mp hU with rfl | ⟨_, hoU⟩
    · exact isOpen_univ
    · exact hoU
  continuous_invFun := by
    rw [continuous_def]
    intro V hV
    have hOpenImg : IsOpen (FourPointTopExtSpace.inl '' V) := by
      rw [isOpen_fourPointTopExtSpace_iff]
      refine Or.inr ⟨?_, ?_⟩
      · rintro ⟨x, _, hx⟩
        exact FourPointTopExtSpace.inl_ne_top x hx
      · rwa [preimage_image_eq V FourPointTopExtSpace.inl_injective]
    have hEq : (fun z : range FourPointTopExtSpace.inl ↦ fourPointRetract z.val) ⁻¹' V =
        ((↑) : range FourPointTopExtSpace.inl → FourPointTopExtSpace) ⁻¹'
          (FourPointTopExtSpace.inl '' V) := by
      ext ⟨_, ⟨x, rfl⟩⟩
      exact FourPointTopExtSpace.inl_injective.mem_set_image.symm
    rw [hEq]
    exact hOpenImg.preimage continuous_subtypeVal

private theorem not_normalSpace_range_inl_fourPointTopExtSpace :
    ¬ NormalSpace (range FourPointTopExtSpace.inl) := fun _ ↦
  not_normalSpace_threePointVeeSpace homeomorphRangeInl.symm.normalSpace

/-- On `FourPointTopExtSpace`, the identity map is normal (`isNormalMap_id`) yet fails to be
hereditarily normal, showing that `isHereditarilyNormalMap_id_of_completelyNormalSpace` cannot drop
`[CompletelyNormalSpace X]`. -/
theorem not_isHereditarilyNormalMap_id_fourPointTopExtSpace :
    ¬ IsHereditarilyNormalMap (id : FourPointTopExtSpace → FourPointTopExtSpace) := by
  rw [isHereditarilyNormalMap_iff_forall_isPrenormalMap]
  intro h
  let X₀ : Set FourPointTopExtSpace := range FourPointTopExtSpace.inl
  refine not_normalSpace_range_inl_fourPointTopExtSpace ⟨fun A B hA hB hAB ↦ ?_⟩
  obtain ⟨Oy, hOy, htopOy, hsep⟩ := h X₀ A B hA hB hAB FourPointTopExtSpace.top
  have hOy_univ : Oy = Set.univ := by
    rcases isOpen_fourPointTopExtSpace_iff.mp hOy with rfl | ⟨hnot, _⟩
    · rfl
    · exact False.elim (hnot htopOy)
  subst hOy_univ
  exact hsep.preimage (continuous_id.subtype_mk fun _ ↦ trivial)

/-- Continuous collapse `FourPointTopExtSpace → ThreePointVeeSpace` sending the top point `top` to
`p0` and every `inl x` to `p1`. -/
def fourPointCollapse : FourPointTopExtSpace → ThreePointVeeSpace
  | ⟨none⟩ => ThreePointVeeSpace.p0
  | ⟨some _⟩ => ThreePointVeeSpace.p1

/-- `fourPointCollapse` is continuous. -/
theorem continuous_fourPointCollapse : Continuous fourPointCollapse := by
  rw [continuous_def]
  intro U hU
  by_cases hp0 : ThreePointVeeSpace.p0 ∈ U
  · have hp1 : ThreePointVeeSpace.p1 ∈ U := isOpen_threePointVeeSpace_iff.mp hU _ hp0
    have hUniv : fourPointCollapse ⁻¹' U = Set.univ := by
      ext ⟨x⟩
      cases x <;> simp [fourPointCollapse, hp0, hp1]
    rw [hUniv]
    exact isOpen_univ
  · by_cases hp1 : ThreePointVeeSpace.p1 ∈ U
    · have hRange : fourPointCollapse ⁻¹' U = range FourPointTopExtSpace.inl := by
        ext ⟨x⟩
        cases x
        · simp [fourPointCollapse, hp0, FourPointTopExtSpace.inl]
        · simp only [mem_preimage, fourPointCollapse, hp1, mem_range, true_iff]
          exact ⟨_, rfl⟩
      rw [hRange, isOpen_fourPointTopExtSpace_iff]
      refine Or.inr ⟨?_, by rw [preimage_range]; exact isOpen_univ⟩
      rintro ⟨x, hx⟩
      exact FourPointTopExtSpace.inl_ne_top x hx
    · have hEmpty : U = ∅ := by
        ext y
        simp only [mem_empty_iff_false, iff_false]
        intro hyU
        exact hp1 (isOpen_threePointVeeSpace_iff.mp hU y hyU)
      rw [hEmpty, preimage_empty]
      exact isOpen_empty

/-- Even though `FourPointTopExtSpace` is a `NormalSpace` and `fourPointCollapse` is continuous,
`fourPointCollapse` is not a normal map (its restriction over the open singleton `{p1}` is constant
on a space homeomorphic to `ThreePointVeeSpace`). -/
theorem not_isNormalMap_fourPointCollapse : ¬ IsNormalMap fourPointCollapse := by
  intro hf
  let O : Set ThreePointVeeSpace := {ThreePointVeeSpace.p1}
  have hO : IsOpen O := isOpen_threePointVeeSpace_iff.mpr fun _ _ ↦ mem_singleton _
  have : Unique O :=
    { default := ⟨ThreePointVeeSpace.p1, mem_singleton _⟩
      uniq := fun y ↦ Subtype.ext y.property }
  have hNorm : NormalSpace (fourPointCollapse ⁻¹' O) :=
    isPrenormalMap_const_iff_normalSpace.mp (hf O hO)
  have hPre : fourPointCollapse ⁻¹' O = range FourPointTopExtSpace.inl := by
    ext ⟨x⟩
    cases x
    · simp only [mem_preimage, O, mem_singleton_iff, fourPointCollapse, mem_range]
      constructor
      · intro hEq
        exact False.elim ((by decide : ThreePointVeeSpace.p0 ≠ ThreePointVeeSpace.p1) hEq)
      · rintro ⟨y, hy⟩
        exact False.elim (FourPointTopExtSpace.inl_ne_top y hy)
    · simp only [mem_preimage, O, mem_singleton_iff, fourPointCollapse, mem_range, true_iff]
      exact ⟨_, rfl⟩
  rw [hPre] at hNorm
  exact not_normalSpace_range_inl_fourPointTopExtSpace hNorm

end SeparationWitnesses

end PaperLib.TopologicalSpace
