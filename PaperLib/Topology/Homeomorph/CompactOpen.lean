module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Topology.Homeomorph.Congr

import Mathlib.Topology.WithTopology

/-!
# Bilateral and Forward Compact-Open Topologies on Homeomorphism Spaces

Equipping `X ≃ₜ Y` with the subspace topology induced from `C(X, Y)` makes forward evaluation and
composition continuous on locally compact pairs, yet inversion `h ↦ h.symm` can fail to be
continuous even on locally compact metric spaces unless `X` is compact or locally connected.
Pulling back `C(X, Y) × C(Y, X)` along `h ↦ (h, h.symm)` yields Arens's bilateral compact-open
topology, for which inversion is unconditionally an involutive homeomorphism and `X ≃ₜ X` is a
topological group whenever `(X, X)` is a locally compact pair. We develop both topologies, prove
Arens's coincidence theorems, and construct Dijkstra's locally compact metric counterexample.

## Main declarations

- `Homeomorph.forwardCompactOpen`,
  `Homeomorph.WithForwardCompactOpen`, `Homeomorph.bilateralEmbedding`,
  `Homeomorph.bilateralCompactOpen`, `Homeomorph.symmHomeomorph`, `Homeomorph.mutualInverseSet`,
  `Homeomorph.isClosedEmbedding_bilateralEmbedding`, `Homeomorph.continuous_trans`,
  `Homeomorph.instIsTopologicalGroup`, `Homeomorph.instContinuousEval`,
  `Homeomorph.homeoCongrContinuousMulEquiv`
- `MulAction.toHomeomorphMonoidHom`, `MulAction.continuous_toHomeomorphMonoidHom`,
  `MulAction.toHomeomorphContinuousMonoidHom`
- `Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2`,
  `Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_locallyConnected`
- `Homeomorph.dijkstraSet`, `Homeomorph.dijkstraHomeomorph`,
  `Homeomorph.tendsto_dijkstraHomeomorph_forwardCompactOpen`,
  `Homeomorph.not_tendsto_dijkstraHomeomorph_symm_forwardCompactOpen`,
  `Homeomorph.bilateralCompactOpen_lt_forwardCompactOpen_dijkstraSet`,
  `Homeomorph.not_isTopologicalGroup_dijkstraSet_forwardCompactOpen`
-/

public section

open Set Filter Topology TopologicalSpace

namespace Homeomorph
/-! ### 1. Forward and bilateral compact-open topologies -/
section Topologies
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Evaluating `h.toContinuousMap` agrees with evaluating `h`. -/
@[simp, grind =] theorem toContinuousMap_apply (h : X ≃ₜ Y) (x : X) :
    h.toContinuousMap x = h x := by rfl

/-- `Homeomorph.toContinuousMap` is injective because a homeomorphism is determined by its forward
map. -/
theorem toContinuousMap_injective : Function.Injective (toContinuousMap : (X ≃ₜ Y) → C(X, Y)) :=
  ContinuousMap.injective_ofClass

/-- Two homeomorphisms are equal iff their underlying continuous maps are equal. -/
@[simp] theorem toContinuousMap_inj {h₁ h₂ : X ≃ₜ Y} :
    h₁.toContinuousMap = h₂.toContinuousMap ↔ h₁ = h₂ := toContinuousMap_injective.eq_iff

/-- Forward compact-open topology on `X ≃ₜ Y`, induced from `C(X, Y)` along `toContinuousMap`. -/
@[instance_reducible]
def forwardCompactOpen : TopologicalSpace (X ≃ₜ Y) :=
  TopologicalSpace.induced toContinuousMap ContinuousMap.compactOpen

/-- Definitional unfolding of `Homeomorph.forwardCompactOpen`. -/
theorem forwardCompactOpen_def :
    (forwardCompactOpen : TopologicalSpace (X ≃ₜ Y)) =
      TopologicalSpace.induced toContinuousMap ContinuousMap.compactOpen := by rfl

/-- Characterization of open sets in `Homeomorph.forwardCompactOpen` via preimages from
`C(X, Y)`. -/
theorem isOpen_forwardCompactOpen_iff {s : Set (X ≃ₜ Y)} :
    IsOpen[forwardCompactOpen] s ↔ ∃ U : Set C(X, Y), IsOpen U ∧ toContinuousMap ⁻¹' U = s := by
  rfl

/-- Subbasic generation of `forwardCompactOpen` by `{h | MapsTo h K U}` (`K` compact, `U` open). -/
theorem forwardCompactOpen_eq_generateFrom :
    (forwardCompactOpen : TopologicalSpace (X ≃ₜ Y)) =
      TopologicalSpace.generateFrom
        (image2 (fun (K : Set X) (U : Set Y) ↦ {h : X ≃ₜ Y | MapsTo h K U})
          {K | IsCompact K} {U | IsOpen U}) := by
  rw [forwardCompactOpen_def, ContinuousMap.compactOpen_eq, induced_generateFrom_eq, image_image2]
  rfl

/-- Forward subbasic sets `{h : X ≃ₜ Y | MapsTo h K U}` are open in `forwardCompactOpen`. -/
theorem isOpen_forwardCompactOpen_setOf_mapsTo {K : Set X} {U : Set Y}
    (hK : IsCompact K) (hU : IsOpen U) :
    IsOpen[forwardCompactOpen] {h : X ≃ₜ Y | MapsTo h K U} :=
  ⟨{f : C(X, Y) | MapsTo f K U}, ContinuousMap.isOpen_setOfPred_mapsTo hK hU, rfl⟩

variable (X Y) in
/-- Type synonym equipping `X ≃ₜ Y` with `Homeomorph.forwardCompactOpen` via `WithTopology`. -/
abbrev WithForwardCompactOpen := WithTopology (X ≃ₜ Y) forwardCompactOpen

/-- Bilateral graph injection sending `h : X ≃ₜ Y` to `(h, h.symm)` in `C(X, Y) × C(Y, X)`. -/
def bilateralEmbedding (h : X ≃ₜ Y) : C(X, Y) × C(Y, X) :=
  (h.toContinuousMap, h.symm.toContinuousMap)

/-- Definitional unfolding of `Homeomorph.bilateralEmbedding`. -/
theorem bilateralEmbedding_def (h : X ≃ₜ Y) :
    bilateralEmbedding h = (h.toContinuousMap, h.symm.toContinuousMap) := by rfl

/-- First projection of `Homeomorph.bilateralEmbedding h` is `h.toContinuousMap`. -/
@[simp, grind =] theorem bilateralEmbedding_fst (h : X ≃ₜ Y) :
    (bilateralEmbedding h).1 = h.toContinuousMap := by rfl

/-- Second projection of `Homeomorph.bilateralEmbedding h` is `h.symm.toContinuousMap`. -/
@[simp, grind =] theorem bilateralEmbedding_snd (h : X ≃ₜ Y) :
    (bilateralEmbedding h).2 = h.symm.toContinuousMap := by rfl

/-- Applying `bilateralEmbedding` to `h.symm` swaps the pair `(bilateralEmbedding h)`. -/
@[simp] theorem bilateralEmbedding_symm (h : X ≃ₜ Y) :
    bilateralEmbedding h.symm = (bilateralEmbedding h).swap := by rfl

/-- `Homeomorph.bilateralEmbedding` is injective. -/
theorem bilateralEmbedding_injective :
    Function.Injective (bilateralEmbedding : (X ≃ₜ Y) → C(X, Y) × C(Y, X)) :=
  fun _ _ heq ↦ toContinuousMap_injective (congrArg Prod.fst heq)

/-- Two homeomorphisms are equal iff their bilateral embeddings are equal. -/
@[simp] theorem bilateralEmbedding_inj {h₁ h₂ : X ≃ₜ Y} :
    bilateralEmbedding h₁ = bilateralEmbedding h₂ ↔ h₁ = h₂ := bilateralEmbedding_injective.eq_iff

/-- Arens's bilateral compact-open topology on `X ≃ₜ Y`, induced along `bilateralEmbedding`. -/
@[instance_reducible]
def bilateralCompactOpen : TopologicalSpace (X ≃ₜ Y) :=
  TopologicalSpace.induced bilateralEmbedding instTopologicalSpaceProd

/-- Definitional unfolding of `Homeomorph.bilateralCompactOpen`. -/
theorem bilateralCompactOpen_def :
    (bilateralCompactOpen : TopologicalSpace (X ≃ₜ Y)) =
      TopologicalSpace.induced bilateralEmbedding instTopologicalSpaceProd := by rfl

/-- `X ≃ₜ Y` carries Arens's bilateral compact-open topology by default. -/
instance instTopologicalSpace : TopologicalSpace (X ≃ₜ Y) := bilateralCompactOpen

/-- Characterization of open sets in `bilateralCompactOpen` via preimages from
`C(X, Y) × C(Y, X)`. -/
theorem isOpen_bilateralCompactOpen_iff {s : Set (X ≃ₜ Y)} :
    IsOpen s ↔ ∃ W : Set (C(X, Y) × C(Y, X)), IsOpen W ∧ bilateralEmbedding ⁻¹' W = s := by rfl

/-- `bilateralCompactOpen` as the infimum of `forwardCompactOpen` and its `symm`-pullback. -/
theorem bilateralCompactOpen_eq_inf :
    (bilateralCompactOpen : TopologicalSpace (X ≃ₜ Y)) =
      forwardCompactOpen ⊓ TopologicalSpace.induced Homeomorph.symm forwardCompactOpen := by
  change TopologicalSpace.induced bilateralEmbedding
      (TopologicalSpace.induced Prod.fst ContinuousMap.compactOpen ⊓
        TopologicalSpace.induced Prod.snd ContinuousMap.compactOpen) =
    TopologicalSpace.induced toContinuousMap ContinuousMap.compactOpen ⊓
      TopologicalSpace.induced Homeomorph.symm
        (TopologicalSpace.induced toContinuousMap ContinuousMap.compactOpen)
  rw [induced_inf, induced_compose, induced_compose, induced_compose]; rfl

/-- Subbasic generation of `bilateralCompactOpen` by forward and inverse compact-open sets. -/
theorem bilateralCompactOpen_eq_generateFrom :
    (bilateralCompactOpen : TopologicalSpace (X ≃ₜ Y)) =
      TopologicalSpace.generateFrom
        (image2 (fun (K : Set X) (U : Set Y) ↦ {h : X ≃ₜ Y | MapsTo h K U})
            {K | IsCompact K} {U | IsOpen U} ∪
          image2 (fun (L : Set Y) (V : Set X) ↦ {h : X ≃ₜ Y | MapsTo h.symm L V})
            {L | IsCompact L} {V | IsOpen V}) := by
  have hsymm :
      TopologicalSpace.induced (Homeomorph.symm : (X ≃ₜ Y) → (Y ≃ₜ X)) forwardCompactOpen =
        TopologicalSpace.generateFrom
          (image2 (fun (L : Set Y) (V : Set X) ↦ {h : X ≃ₜ Y | MapsTo h.symm L V})
            {L | IsCompact L} {V | IsOpen V}) := by
    rw [forwardCompactOpen_eq_generateFrom, induced_generateFrom_eq, image_image2]; rfl
  rw [bilateralCompactOpen_eq_inf, generateFrom_union, hsymm, ← forwardCompactOpen_eq_generateFrom]

/-- In Lean's `TopologicalSpace` lattice (`t₁ ≤ t₂` means `t₁` is finer than `t₂`, i.e. every
`t₂`-open set is `t₁`-open), `bilateralCompactOpen` is finer than `forwardCompactOpen`. -/
theorem bilateralCompactOpen_le_forwardCompactOpen :
    (bilateralCompactOpen : TopologicalSpace (X ≃ₜ Y)) ≤ forwardCompactOpen := by
  rw [bilateralCompactOpen_eq_inf]; exact inf_le_left

/-- Every set open in `Homeomorph.forwardCompactOpen` is open in `bilateralCompactOpen`. -/
theorem isOpen_bilateralCompactOpen_of_forwardCompactOpen {U : Set (X ≃ₜ Y)}
    (hU : IsOpen[forwardCompactOpen] U) : IsOpen[bilateralCompactOpen] U :=
  bilateralCompactOpen_le_forwardCompactOpen U hU

/-- Forward subbasic sets `{h : X ≃ₜ Y | MapsTo h K U}` are open in `bilateralCompactOpen`. -/
theorem isOpen_setOf_mapsTo {K : Set X} {U : Set Y} (hK : IsCompact K) (hU : IsOpen U) :
    IsOpen {h : X ≃ₜ Y | MapsTo h K U} :=
  isOpen_bilateralCompactOpen_of_forwardCompactOpen (isOpen_forwardCompactOpen_setOf_mapsTo hK hU)

/-- Inverse subbasic sets `{h : X ≃ₜ Y | MapsTo h.symm L V}` are open in `bilateralCompactOpen`. -/
theorem isOpen_setOf_mapsTo_symm {L : Set Y} {V : Set X} (hL : IsCompact L) (hV : IsOpen V) :
    IsOpen {h : X ≃ₜ Y | MapsTo h.symm L V} := by
  change IsOpen[bilateralCompactOpen] _; rw [bilateralCompactOpen_eq_generateFrom]
  exact isOpen_generateFrom_of_mem (Or.inr (mem_image2_of_mem hL hV))

end Topologies
/-! ### 2. Embeddings, separation, and topological group structure -/
section EmbeddingsAndSymmetry
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- `Homeomorph.toContinuousMap` is topology-inducing for `Homeomorph.forwardCompactOpen`. -/
theorem isInducing_toContinuousMap_forwardCompactOpen :
    @IsInducing (X ≃ₜ Y) C(X, Y) forwardCompactOpen _ toContinuousMap := by
  let _ : TopologicalSpace (X ≃ₜ Y) := forwardCompactOpen; exact ⟨rfl⟩

/-- `toContinuousMap` is an embedding from `(X ≃ₜ Y, forwardCompactOpen)` to `C(X, Y)`. -/
theorem isEmbedding_toContinuousMap_forwardCompactOpen :
    @IsEmbedding (X ≃ₜ Y) C(X, Y) forwardCompactOpen _ toContinuousMap := by
  let _ : TopologicalSpace (X ≃ₜ Y) := forwardCompactOpen
  exact ⟨⟨rfl⟩, toContinuousMap_injective⟩

/-- `Homeomorph.bilateralEmbedding` is topology-inducing for `bilateralCompactOpen`. -/
theorem isInducing_bilateralEmbedding :
    IsInducing (bilateralEmbedding : (X ≃ₜ Y) → C(X, Y) × C(Y, X)) := ⟨rfl⟩

/-- `Homeomorph.bilateralEmbedding` is a topological embedding into `C(X, Y) × C(Y, X)`. -/
theorem isEmbedding_bilateralEmbedding :
    IsEmbedding (bilateralEmbedding : (X ≃ₜ Y) → C(X, Y) × C(Y, X)) :=
  ⟨⟨rfl⟩, bilateralEmbedding_injective⟩

/-- The identity map on `X ≃ₜ Y` is continuous from `bilateralCompactOpen` to
`forwardCompactOpen` (i.e. into `WithForwardCompactOpen X Y`). -/
theorem continuous_id_bilateral_to_forward :
    Continuous[bilateralCompactOpen, forwardCompactOpen] (id : (X ≃ₜ Y) → (X ≃ₜ Y)) :=
  continuous_id_of_le bilateralCompactOpen_le_forwardCompactOpen

/-- The coercion `(X ≃ₜ Y) → WithForwardCompactOpen X Y` is continuous. -/
@[fun_prop] theorem continuous_toWithForwardCompactOpen :
    Continuous (WithTopology.toTopology forwardCompactOpen :
      (X ≃ₜ Y) → WithForwardCompactOpen X Y) :=
  @Continuous.comp _ _ _ instTopologicalSpace forwardCompactOpen _ _ _
    (WithTopology.continuous_toTopology forwardCompactOpen) continuous_id_bilateral_to_forward

/-- `Homeomorph.toContinuousMap` is continuous on `X ≃ₜ Y`. -/
@[fun_prop] theorem continuous_toContinuousMap :
    Continuous (toContinuousMap : (X ≃ₜ Y) → C(X, Y)) :=
  continuous_fst.comp isInducing_bilateralEmbedding.continuous

/-- Inversion `Homeomorph.symm : (X ≃ₜ Y) → (Y ≃ₜ X)` is continuous for `bilateralCompactOpen`. -/
@[fun_prop] theorem continuous_symm_bilateral :
    Continuous (Homeomorph.symm : (X ≃ₜ Y) → (Y ≃ₜ X)) := by
  rw [isInducing_bilateralEmbedding.continuous_iff]
  exact continuous_swap.comp isInducing_bilateralEmbedding.continuous

/-- Inversion `h ↦ h.symm` as an involutive homeomorphism `(X ≃ₜ Y) ≃ₜ (Y ≃ₜ X)`. -/
def symmHomeomorph : (X ≃ₜ Y) ≃ₜ (Y ≃ₜ X) where
  toFun := Homeomorph.symm
  invFun := Homeomorph.symm
  left_inv := symm_symm
  right_inv := symm_symm
  continuous_toFun := continuous_symm_bilateral
  continuous_invFun := continuous_symm_bilateral

/-- Evaluating `Homeomorph.symmHomeomorph` on `h` yields `h.symm`. -/
@[simp, grind =] theorem symmHomeomorph_apply (h : X ≃ₜ Y) : symmHomeomorph h = h.symm := by rfl

/-- The inverse of `Homeomorph.symmHomeomorph` is `Homeomorph.symmHomeomorph`. -/
@[simp, grind =] theorem symmHomeomorph_symm :
    (symmHomeomorph : (X ≃ₜ Y) ≃ₜ (Y ≃ₜ X)).symm = symmHomeomorph := by rfl

/-- `Homeomorph.symmHomeomorph` is an involution under `Homeomorph.trans`. -/
@[simp] theorem symmHomeomorph_trans_symmHomeomorph :
    (symmHomeomorph : (X ≃ₜ Y) ≃ₜ (Y ≃ₜ X)).trans symmHomeomorph = Homeomorph.refl (X ≃ₜ Y) := by
  ext h; rfl

end EmbeddingsAndSymmetry

section SeparationAndMutualInverse
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- `(X ≃ₜ Y, forwardCompactOpen)` is `T₀` whenever `Y` is `T₀`. -/
theorem t0Space_forwardCompactOpen [T0Space Y] : @T0Space (X ≃ₜ Y) forwardCompactOpen := by
  let _ : TopologicalSpace (X ≃ₜ Y) := forwardCompactOpen
  exact isEmbedding_toContinuousMap_forwardCompactOpen.t0Space

/-- `(X ≃ₜ Y, forwardCompactOpen)` is `T₁` whenever `Y` is `T₁`. -/
theorem t1Space_forwardCompactOpen [T1Space Y] : @T1Space (X ≃ₜ Y) forwardCompactOpen := by
  let _ : TopologicalSpace (X ≃ₜ Y) := forwardCompactOpen
  exact isEmbedding_toContinuousMap_forwardCompactOpen.t1Space

/-- `(X ≃ₜ Y, forwardCompactOpen)` is Hausdorff (`T₂`) whenever `Y` is Hausdorff. -/
theorem t2Space_forwardCompactOpen [T2Space Y] : @T2Space (X ≃ₜ Y) forwardCompactOpen := by
  let _ : TopologicalSpace (X ≃ₜ Y) := forwardCompactOpen
  exact isEmbedding_toContinuousMap_forwardCompactOpen.t2Space

/-- `(X ≃ₜ Y, forwardCompactOpen)` is regular whenever `Y` is regular. -/
theorem regularSpace_forwardCompactOpen [RegularSpace Y] :
    @RegularSpace (X ≃ₜ Y) forwardCompactOpen := by
  let _ : TopologicalSpace (X ≃ₜ Y) := forwardCompactOpen
  exact isEmbedding_toContinuousMap_forwardCompactOpen.regularSpace

/-- `(X ≃ₜ Y, bilateralCompactOpen)` is `T₀` whenever both `X` and `Y` are `T₀`. -/
instance instT0Space [T0Space X] [T0Space Y] : T0Space (X ≃ₜ Y) :=
  isEmbedding_bilateralEmbedding.t0Space

/-- `(X ≃ₜ Y, bilateralCompactOpen)` is `T₁` whenever both `X` and `Y` are `T₁`. -/
instance instT1Space [T1Space X] [T1Space Y] : T1Space (X ≃ₜ Y) :=
  isEmbedding_bilateralEmbedding.t1Space

/-- `(X ≃ₜ Y, bilateralCompactOpen)` is Hausdorff (`T₂`) whenever `X` and `Y` are Hausdorff. -/
instance instT2Space [T2Space X] [T2Space Y] : T2Space (X ≃ₜ Y) :=
  isEmbedding_bilateralEmbedding.t2Space

/-- `(X ≃ₜ Y, bilateralCompactOpen)` is regular whenever both `X` and `Y` are regular. -/
instance instRegularSpace [RegularSpace X] [RegularSpace Y] : RegularSpace (X ≃ₜ Y) :=
  isEmbedding_bilateralEmbedding.regularSpace

variable (X Y) in
/-- The mutual-inverse locus `{(f, g) ∈ C(X, Y) × C(Y, X) | g ∘ f = id_X ∧ f ∘ g = id_Y}`. -/
def mutualInverseSet : Set (C(X, Y) × C(Y, X)) :=
  {p | p.2.comp p.1 = ContinuousMap.id X ∧ p.1.comp p.2 = ContinuousMap.id Y}

/-- Definitional unfolding of `Homeomorph.mutualInverseSet`. -/
theorem mutualInverseSet_def :
    mutualInverseSet X Y =
      {p : C(X, Y) × C(Y, X) |
        p.2.comp p.1 = ContinuousMap.id X ∧ p.1.comp p.2 = ContinuousMap.id Y} := by rfl

/-- Membership characterization for `Homeomorph.mutualInverseSet`. -/
@[simp, grind =] theorem mem_mutualInverseSet_iff {p : C(X, Y) × C(Y, X)} :
    p ∈ mutualInverseSet X Y ↔
      p.2.comp p.1 = ContinuousMap.id X ∧ p.1.comp p.2 = ContinuousMap.id Y := by rfl

/-- The image of `bilateralEmbedding` in `C(X, Y) × C(Y, X)` equals `mutualInverseSet X Y`. -/
theorem range_bilateralEmbedding_eq_mutualInverseSet :
    range (bilateralEmbedding : (X ≃ₜ Y) → C(X, Y) × C(Y, X)) = mutualInverseSet X Y := by
  ext ⟨f, g⟩
  simp only [mem_range, bilateralEmbedding_def, Prod.mk.injEq, mem_mutualInverseSet_iff]
  refine ⟨?_, fun ⟨hgf, hfg⟩ ↦
    ⟨⟨⟨f, g, DFunLike.congr_fun hgf, DFunLike.congr_fun hfg⟩, f.continuous, g.continuous⟩,
      ContinuousMap.ext fun _ ↦ rfl, ContinuousMap.ext fun _ ↦ rfl⟩⟩
  rintro ⟨h, rfl, rfl⟩
  exact ⟨ContinuousMap.ext h.symm_apply_apply, ContinuousMap.ext h.apply_symm_apply⟩

/-- When `(X, Y)` and `(Y, X)` are locally compact pairs and `X` and `Y` are Hausdorff,
`mutualInverseSet X Y` is closed in `C(X, Y) × C(Y, X)`. -/
theorem isClosed_mutualInverseSet [LocallyCompactPair X Y] [LocallyCompactPair Y X]
    [T2Space X] [T2Space Y] : IsClosed (mutualInverseSet X Y) := by
  have heq : mutualInverseSet X Y =
      (⋂ x : X, {p : C(X, Y) × C(Y, X) | p.2 (p.1 x) = x}) ∩
      (⋂ y : Y, {p : C(X, Y) × C(Y, X) | p.1 (p.2 y) = y}) := by
    ext ⟨f, g⟩; simp [mutualInverseSet_def, ContinuousMap.ext_iff]
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun x ↦ isClosed_eq
      (continuous_snd.eval ((continuous_eval_const x).comp continuous_fst)) continuous_const)
    (isClosed_iInter fun y ↦ isClosed_eq
      (continuous_fst.eval ((continuous_eval_const y).comp continuous_snd)) continuous_const)

/-- When `(X, Y)` and `(Y, X)` are locally compact pairs and `X` and `Y` are Hausdorff,
`Homeomorph.bilateralEmbedding` is a closed embedding. -/
theorem isClosedEmbedding_bilateralEmbedding [LocallyCompactPair X Y] [LocallyCompactPair Y X]
    [T2Space X] [T2Space Y] :
    IsClosedEmbedding (bilateralEmbedding : (X ≃ₜ Y) → C(X, Y) × C(Y, X)) :=
  ⟨isEmbedding_bilateralEmbedding,
    range_bilateralEmbedding_eq_mutualInverseSet (X := X) (Y := Y) ▸ isClosed_mutualInverseSet⟩

end SeparationAndMutualInverse

section GroupAndEvaluation
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
/-- Composition `(h₁, h₂) ↦ h₁.trans h₂` (`h₂ ∘ h₁`) is jointly continuous for
`bilateralCompactOpen` whenever `(Y, Z)` and `(Y, X)` are locally compact pairs. -/
theorem continuous_trans [LocallyCompactPair Y Z] [LocallyCompactPair Y X] :
    Continuous (fun p : (X ≃ₜ Y) × (Y ≃ₜ Z) ↦ p.1.trans p.2) := by
  rw [isInducing_bilateralEmbedding.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · change Continuous (fun p : (X ≃ₜ Y) × (Y ≃ₜ Z) ↦ p.2.toContinuousMap.comp p.1.toContinuousMap)
    exact (continuous_toContinuousMap.comp continuous_snd).compCM
      (continuous_toContinuousMap.comp continuous_fst)
  · change Continuous
      (fun p : (X ≃ₜ Y) × (Y ≃ₜ Z) ↦ p.1.symm.toContinuousMap.comp p.2.symm.toContinuousMap)
    exact ((continuous_toContinuousMap.comp continuous_symm_bilateral).comp continuous_fst).compCM
      ((continuous_toContinuousMap.comp continuous_symm_bilateral).comp continuous_snd)

/-- Group multiplication on `X ≃ₜ X` is continuous when `(X, X)` is a locally compact pair. -/
instance instContinuousMul [LocallyCompactPair X X] : ContinuousMul (X ≃ₜ X) where
  continuous_mul := by
    change Continuous (fun p : (X ≃ₜ X) × (X ≃ₜ X) ↦ p.2.trans p.1)
    exact continuous_trans.comp continuous_swap

/-- Group inversion on `X ≃ₜ X` is unconditionally continuous in `bilateralCompactOpen`. -/
instance instContinuousInv : ContinuousInv (X ≃ₜ X) where
  continuous_inv := continuous_symm_bilateral

/-- Whenever `(X, X)` is a locally compact pair, `X ≃ₜ X` is a topological group. -/
instance instIsTopologicalGroup [LocallyCompactPair X X] : IsTopologicalGroup (X ≃ₜ X) where

/-- Evaluation `(h, x) ↦ h x` on `(X ≃ₜ Y) × X` is continuous when `[LocallyCompactPair X Y]`. -/
instance instContinuousEval [LocallyCompactPair X Y] : ContinuousEval (X ≃ₜ Y) X Y :=
  .of_continuous_forget continuous_toContinuousMap

/-- Pointwise evaluation `h ↦ h x` at any fixed `x : X` is unconditionally continuous on
`X ≃ₜ Y`. -/
instance instContinuousEvalConst : ContinuousEvalConst (X ≃ₜ Y) X Y :=
  .of_continuous_forget continuous_toContinuousMap

/-- The tautological action of `X ≃ₜ X` on `X` is continuous when `[LocallyCompactPair X X]`. -/
instance instContinuousSMul [LocallyCompactPair X X] : ContinuousSMul (X ≃ₜ X) X where
  continuous_smul := continuous_eval

/-- Conjugation `homeoCongr e : (X ≃ₜ X) → (Y ≃ₜ Y)` is unconditionally continuous. -/
theorem continuous_homeoCongr (e : X ≃ₜ Y) :
    Continuous (homeoCongr e : (X ≃ₜ X) → (Y ≃ₜ Y)) := by
  rw [isInducing_bilateralEmbedding.continuous_iff]
  have heq : bilateralEmbedding ∘ (homeoCongr e : (X ≃ₜ X) → (Y ≃ₜ Y)) =
      Prod.map (e.arrowCongr e) (e.arrowCongr e) ∘ bilateralEmbedding := by
    ext φ y
    · exact homeoCongr_apply_apply e φ y
    · change ((homeoCongr e φ)⁻¹ : Y ≃ₜ Y) y = e (φ.symm (e.symm y))
      rw [← map_inv]; exact homeoCongr_apply_apply e φ⁻¹ y
  rw [heq]
  exact ((e.arrowCongr e).continuous.prodMap (e.arrowCongr e).continuous).comp
    isInducing_bilateralEmbedding.continuous

/-- Conjugation `φ ↦ e ∘ φ ∘ e⁻¹` as a topological group isomorphism `(X ≃ₜ X) ≃ₜ* (Y ≃ₜ Y)`
extending `TauCeti`'s `Homeomorph.homeoCongr`. -/
def homeoCongrContinuousMulEquiv (e : X ≃ₜ Y) : (X ≃ₜ X) ≃ₜ* (Y ≃ₜ Y) where
  __ := homeoCongr e
  continuous_toFun := continuous_homeoCongr e
  continuous_invFun := by
    change Continuous (⇑(homeoCongr e).symm)
    rw [homeoCongr_symm]; exact continuous_homeoCongr e.symm

/-- The underlying `MulEquiv` of `homeoCongrContinuousMulEquiv e` is `homeoCongr e`. -/
@[simp] theorem homeoCongrContinuousMulEquiv_toMulEquiv (e : X ≃ₜ Y) :
    (homeoCongrContinuousMulEquiv e : (X ≃ₜ X) ≃* (Y ≃ₜ Y)) = homeoCongr e := by rfl

/-- Evaluating `homeoCongrContinuousMulEquiv e` agrees with `homeoCongr e`. -/
@[simp, grind =] theorem homeoCongrContinuousMulEquiv_apply (e : X ≃ₜ Y) (φ : X ≃ₜ X) :
    homeoCongrContinuousMulEquiv e φ = homeoCongr e φ := by rfl

/-- `homeoCongrContinuousMulEquiv` commutes with taking inverses. -/
@[simp, grind =] theorem homeoCongrContinuousMulEquiv_symm (e : X ≃ₜ Y) :
    (homeoCongrContinuousMulEquiv e).symm = homeoCongrContinuousMulEquiv e.symm := by
  ext φ y; change ((homeoCongr e).symm φ) y = (homeoCongr e.symm φ) y; rw [homeoCongr_symm]

/-- `homeoCongrContinuousMulEquiv` preserves the identity homeomorphism. -/
@[simp] theorem homeoCongrContinuousMulEquiv_refl :
    homeoCongrContinuousMulEquiv (Homeomorph.refl X) = ContinuousMulEquiv.refl (X ≃ₜ X) := by
  ext φ x; simp

/-- `homeoCongrContinuousMulEquiv` is functorial with respect to composition. -/
@[simp] theorem homeoCongrContinuousMulEquiv_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    homeoCongrContinuousMulEquiv (e₁.trans e₂) =
      (homeoCongrContinuousMulEquiv e₁).trans (homeoCongrContinuousMulEquiv e₂) := by
  ext φ z; simp

end GroupAndEvaluation

end Homeomorph
/-! ### 3. Continuous group actions into `X ≃ₜ X` -/

namespace MulAction

section ActionHom
variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
variable (G X) in
/-- The group homomorphism `G →* (X ≃ₜ X)` sending `g : G` to `Homeomorph.smul g`. -/
def toHomeomorphMonoidHom : G →* (X ≃ₜ X) where
  toFun := Homeomorph.smul
  map_one' := by ext x; exact one_smul G x
  map_mul' g₁ g₂ := by ext x; exact mul_smul g₁ g₂ x

/-- Applying `MulAction.toHomeomorphMonoidHom G X` to `g` yields `Homeomorph.smul g`. -/
@[simp, grind =] theorem toHomeomorphMonoidHom_apply (g : G) :
    toHomeomorphMonoidHom G X g = Homeomorph.smul g := by rfl

/-- Pointwise action of `MulAction.toHomeomorphMonoidHom G X g` on `x` is `g • x`. -/
@[grind =] theorem toHomeomorphMonoidHom_apply_apply (g : G) (x : X) :
    toHomeomorphMonoidHom G X g x = g • x := by rfl

end ActionHom

section ContinuousActionHom
variable {M G X : Type*} [TopologicalSpace M] [TopologicalSpace G] [TopologicalSpace X]
private theorem continuous_smul_toContinuousMap [SMul M X] [ContinuousSMul M X] :
    Continuous (fun m : M ↦ (⟨fun x ↦ m • x, continuous_const_smul m⟩ : C(X, X))) :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_smul

/-- If a topological group `G` acts continuously on `X`, then `toHomeomorphMonoidHom G X` is
continuous into `bilateralCompactOpen` without any local compactness assumption on `X`. -/
@[fun_prop] theorem continuous_toHomeomorphMonoidHom [Group G] [IsTopologicalGroup G]
    [MulAction G X] [ContinuousSMul G X] :
    Continuous (toHomeomorphMonoidHom G X : G → (X ≃ₜ X)) := by
  rw [Homeomorph.isInducing_bilateralEmbedding.continuous_iff]
  refine Continuous.prodMk continuous_smul_toContinuousMap ?_
  have heq : (fun g : G ↦ (toHomeomorphMonoidHom G X g).symm.toContinuousMap) =
      (fun g : G ↦ (⟨fun x ↦ g • x, continuous_const_smul g⟩ : C(X, X))) ∘ Inv.inv := by
    ext g x; simp [Homeomorph.smul_symm]
  rw [heq]; exact continuous_smul_toContinuousMap.comp continuous_inv

/-- For any group `G` acting continuously on `X`, `toHomeomorphMonoidHom G X` is continuous into
`Homeomorph.forwardCompactOpen`. -/
theorem continuous_toHomeomorphMonoidHom_forwardCompactOpen [Group G] [MulAction G X]
    [ContinuousSMul G X] :
    Continuous[‹TopologicalSpace G›, Homeomorph.forwardCompactOpen]
      (toHomeomorphMonoidHom G X : G → (X ≃ₜ X)) := by
  let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
  rw [Homeomorph.isInducing_toContinuousMap_forwardCompactOpen.continuous_iff]
  exact continuous_smul_toContinuousMap

variable (G X) in
/-- Bundled continuous monoid homomorphism `G →ₜ* (X ≃ₜ X)` for a continuous `G`-action on `X`. -/
def toHomeomorphContinuousMonoidHom [Group G] [IsTopologicalGroup G] [MulAction G X]
    [ContinuousSMul G X] : G →ₜ* (X ≃ₜ X) where
  __ := toHomeomorphMonoidHom G X
  continuous_toFun := continuous_toHomeomorphMonoidHom

/-- Applying `MulAction.toHomeomorphContinuousMonoidHom G X` to `g` yields `Homeomorph.smul g`. -/
@[simp, grind =] theorem toHomeomorphContinuousMonoidHom_apply [Group G] [IsTopologicalGroup G]
    [MulAction G X] [ContinuousSMul G X] (g : G) :
    toHomeomorphContinuousMonoidHom G X g = Homeomorph.smul g := by rfl

end ContinuousActionHom

end MulAction
/-! ### 4. Arens's coincidence theorems -/

namespace Homeomorph

section CompactHausdorffCoincidence
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
private theorem continuous_symm_forwardCompactOpen_of_eq
    (h : (bilateralCompactOpen : TopologicalSpace (X ≃ₜ Y)) = forwardCompactOpen) :
    Continuous[forwardCompactOpen, forwardCompactOpen]
      (Homeomorph.symm : (X ≃ₜ Y) → (Y ≃ₜ X)) := by
  rw [← h]
  exact @Continuous.comp _ _ _ bilateralCompactOpen bilateralCompactOpen forwardCompactOpen
    _ _ continuous_id_bilateral_to_forward continuous_symm_bilateral

private theorem isTopologicalGroup_forwardCompactOpen_of_eq [LocallyCompactPair X X]
    (h : (bilateralCompactOpen : TopologicalSpace (X ≃ₜ X)) = forwardCompactOpen) :
    @IsTopologicalGroup (X ≃ₜ X) forwardCompactOpen _ :=
  h ▸ instIsTopologicalGroup

/-- **Arens's Coincidence Theorem (compact-Hausdorff case)**: when `X` is compact and `Y` is
Hausdorff, `bilateralCompactOpen = forwardCompactOpen` on `X ≃ₜ Y`. -/
theorem bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2 [CompactSpace X] [T2Space Y] :
    (bilateralCompactOpen : TopologicalSpace (X ≃ₜ Y)) = forwardCompactOpen := by
  refine le_antisymm bilateralCompactOpen_le_forwardCompactOpen ?_
  rw [bilateralCompactOpen_eq_generateFrom]
  refine le_generateFrom ?_
  rintro s (⟨K, hK, U, hU, rfl⟩ | ⟨L, hL, V, hV, rfl⟩)
  · exact isOpen_forwardCompactOpen_setOf_mapsTo hK hU
  · dsimp only
    have heq : {h : X ≃ₜ Y | MapsTo h.symm L V} = {h : X ≃ₜ Y | MapsTo h Vᶜ Lᶜ} := by
      ext h; simp only [mem_ofPred_eq, MapsTo, mem_compl_iff]
      exact ⟨fun hLV x hxV hxL ↦ hxV (by simpa using hLV hxL),
        fun hVL y hyL ↦ by by_contra hyV; exact hVL hyV (by simpa using hyL)⟩
    rw [heq]
    exact isOpen_forwardCompactOpen_setOf_mapsTo
      hV.isClosed_compl.isCompact hL.isClosed.isOpen_compl

/-- When `X` is compact and `Y` is Hausdorff, `Homeomorph.symm` is continuous for
`forwardCompactOpen`. -/
theorem continuous_symm_forwardCompactOpen_of_compact_t2 [CompactSpace X] [T2Space Y] :
    Continuous[forwardCompactOpen, forwardCompactOpen]
      (Homeomorph.symm : (X ≃ₜ Y) → (Y ≃ₜ X)) :=
  continuous_symm_forwardCompactOpen_of_eq
    bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2

/-- For every compact Hausdorff space `X`, `(X ≃ₜ X, forwardCompactOpen)` is a topological group. -/
theorem isTopologicalGroup_forwardCompactOpen_of_compact_t2 [CompactSpace X] [T2Space X] :
    @IsTopologicalGroup (X ≃ₜ X) forwardCompactOpen _ :=
  isTopologicalGroup_forwardCompactOpen_of_eq
    bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2

end CompactHausdorffCoincidence

section LocallyConnectedCoincidence
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- **Arens's Theorem (1946)**: if `X` is locally compact, locally connected, and regular, and `Y`
is any topological space, then `bilateralCompactOpen = forwardCompactOpen` on `X ≃ₜ Y`. -/
theorem bilateralCompactOpen_eq_forwardCompactOpen_of_locallyConnected
    [LocallyCompactSpace X] [LocallyConnectedSpace X] [RegularSpace X] :
    (bilateralCompactOpen : TopologicalSpace (X ≃ₜ Y)) = forwardCompactOpen := by
  refine le_antisymm bilateralCompactOpen_le_forwardCompactOpen ?_
  rw [bilateralCompactOpen_eq_generateFrom]
  refine le_generateFrom ?_
  rintro s (⟨K, hK, U, hU, rfl⟩ | ⟨L, hL, V, hV, rfl⟩)
  · exact isOpen_forwardCompactOpen_setOf_mapsTo hK hU
  · rw [@isOpen_iff_forall_mem_open (X ≃ₜ Y) forwardCompactOpen]
    intro h₀ hh₀
    have : LocallyCompactSpace Y := h₀.locallyCompactSpace_iff.mp ‹_›
    have hLCY : LocallyConnectedSpace Y := h₀.symm.locallyConnectedSpace
    have : RegularSpace Y := h₀.symm.isInducing.regularSpace
    have hL_sub : L ⊆ h₀ '' V := fun y hy ↦ ⟨h₀.symm y, hh₀ hy, h₀.apply_symm_apply y⟩
    obtain ⟨KY, hKY_comp, hKY_closed, hL_intKY, hKY_sub⟩ :=
      exists_compact_closed_between hL (h₀.isOpen_image.mpr hV) hL_sub
    obtain ⟨MY, _, hMY_closed, hL_intMY, hMY_intKY⟩ :=
      exists_compact_closed_between hL isOpen_interior hL_intKY
    have hconn_basis : ∀ y ∈ L, ∃ U : Set Y, IsOpen U ∧ IsConnected U ∧ y ∈ U ∧ U ⊆ interior MY :=
      fun y hy ↦ by
        obtain ⟨U, hU_sub, hU_open, hyU, hU_conn⟩ :=
          locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp hLCY y (interior MY)
            (isOpen_interior.mem_nhds (hL_intMY hy))
        exact ⟨U, hU_open, hU_conn, hyU, hU_sub⟩
    choose! U hU_open hU_conn hyU hU_sub using hconn_basis
    obtain ⟨F, hFL, hL_cov⟩ :=
      hL.elim_nhds_subcover U fun y hy ↦ (hU_open y hy).mem_nhds (hyU y hy)
    let K : Set X := h₀.symm '' KY
    have hK_comp : IsCompact K := hKY_comp.image h₀.symm.continuous
    have hK_closed : IsClosed K := h₀.symm.isClosed_image.mpr hKY_closed
    have hK_sub_V : K ⊆ V := by
      rintro x ⟨y, hy, rfl⟩; obtain ⟨x', hx'V, rfl⟩ := hKY_sub hy; simpa using hx'V
    have hfrK_comp : IsCompact (frontier K) :=
      hK_comp.of_isClosed_subset isClosed_frontier
        (by rw [frontier, hK_closed.closure_eq]; exact sdiff_subset)
    let Cbar : Set Y := ⋃ y ∈ F, closure (U y)
    have hCbar_closed : IsClosed Cbar := F.finite_toSet.isClosed_biUnion fun y _ ↦ isClosed_closure
    have hfrK_mapsTo : MapsTo h₀.toContinuousMap (frontier K) Cbarᶜ := by
      intro x hx hyC
      have hx_fr : h₀ x ∈ frontier KY := by
        have himg : h₀ '' frontier K = frontier (h₀ '' K) := h₀.image_frontier K
        have hKKY : h₀ '' K = KY := by ext z; simp [K, h₀.apply_symm_apply]
        rw [← hKKY, ← himg]; exact mem_image_of_mem h₀ hx
      obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp hyC
      have hcl_sub : closure (U y) ⊆ interior KY :=
        (closure_minimal ((hU_sub y (hFL y hyF)).trans interior_subset) hMY_closed).trans hMY_intKY
      exact hx_fr.2 (hcl_sub hxy)
    let W_cm : Set C(X, Y) :=
      {f : C(X, Y) | MapsTo f (frontier K) Cbarᶜ} ∩
        ⋂ y ∈ F, {f : C(X, Y) | MapsTo f {h₀.symm y} (U y)}
    have hW_cm_open : IsOpen W_cm :=
      (ContinuousMap.isOpen_setOfPred_mapsTo hfrK_comp hCbar_closed.isOpen_compl).inter
        (F.finite_toSet.isOpen_biInter fun y hyF ↦
          ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton (hU_open y (hFL y hyF)))
    refine ⟨toContinuousMap ⁻¹' W_cm, ?_, ⟨W_cm, hW_cm_open, rfl⟩, ?_⟩
    · intro h ⟨hh_fr, hh_pts⟩ z hzL
      obtain ⟨y, hyF, hzU⟩ := mem_iUnion₂.mp (hL_cov hzL)
      have hCj_conn : IsConnected (h.symm '' U y) :=
        (hU_conn y (hFL y hyF)).image _ h.symm.continuous.continuousOn
      let xj : X := h₀.symm y
      have hxj_intK : xj ∈ interior K := by
        have hy_intKY : y ∈ interior KY :=
          hMY_intKY (interior_subset (hU_sub y (hFL y hyF) (hyU y (hFL y hyF))))
        rw [← h₀.symm.image_interior KY]; exact mem_image_of_mem h₀.symm hy_intKY
      have hxj_Cj : xj ∈ h.symm '' U y :=
        ⟨h xj, (mem_iInter₂.mp hh_pts y hyF) (mem_singleton xj), h.symm_apply_apply xj⟩
      have hCj_disj_fr : Disjoint (h.symm '' U y) (frontier K) := by
        rw [disjoint_left]
        rintro w ⟨u, huU, rfl⟩ hw_fr
        have hhu : h (h.symm u) ∈ Cbarᶜ := hh_fr hw_fr
        rw [h.apply_symm_apply] at hhu
        exact hhu (mem_iUnion₂.mpr ⟨y, hyF, subset_closure huU⟩)
      have hCj_sub_union : h.symm '' U y ⊆ interior K ∪ Kᶜ := by
        intro w hw
        by_cases hwK : w ∈ K
        · exact Or.inl (by
            by_contra hw_nint
            exact hCj_disj_fr.le_bot ⟨hw, subset_closure hwK, hw_nint⟩)
        · exact Or.inr hwK
      have hCj_sub_intK : h.symm '' U y ⊆ interior K := by
        rcases hCj_conn.isPreconnected.subset_or_subset isOpen_interior hK_closed.isOpen_compl
          (disjoint_compl_right.mono_left interior_subset) hCj_sub_union with hsub | hsub
        · exact hsub
        · exact absurd (interior_subset hxj_intK) (hsub hxj_Cj)
      exact hK_sub_V (interior_subset (hCj_sub_intK (mem_image_of_mem h.symm hzU)))
    · refine ⟨hfrK_mapsTo, mem_iInter₂.mpr fun y hyF z hz ↦ ?_⟩
      rw [mem_singleton_iff.mp hz]; simpa using hyU y (hFL y hyF)

/-- When `X` is locally compact, locally connected, and regular, `Homeomorph.symm` is continuous
for `forwardCompactOpen`. -/
theorem continuous_symm_forwardCompactOpen_of_locallyConnected
    [LocallyCompactSpace X] [LocallyConnectedSpace X] [RegularSpace X] :
    Continuous[forwardCompactOpen, forwardCompactOpen]
      (Homeomorph.symm : (X ≃ₜ Y) → (Y ≃ₜ X)) :=
  continuous_symm_forwardCompactOpen_of_eq
    bilateralCompactOpen_eq_forwardCompactOpen_of_locallyConnected

/-- For every locally compact, locally connected, regular space `X`, `(X ≃ₜ X, forwardCompactOpen)`
is a topological group. -/
theorem isTopologicalGroup_forwardCompactOpen_of_locallyConnected
    [LocallyCompactSpace X] [LocallyConnectedSpace X] [RegularSpace X] :
    @IsTopologicalGroup (X ≃ₜ X) forwardCompactOpen _ :=
  isTopologicalGroup_forwardCompactOpen_of_eq
    bilateralCompactOpen_eq_forwardCompactOpen_of_locallyConnected

end LocallyConnectedCoincidence
/-! ### 5. Dijkstra's sharpness counterexample without local connectedness -/
section DijkstraCounterexample
/-- Dijkstra's subset `S = {0} ∪ {1 / (k + 1) | k : ℕ} ∪ {n + 2 | n : ℕ} ⊆ ℝ`. -/
def dijkstraSet : Set ℝ :=
  {0} ∪ {x | ∃ k : ℕ, x = 1 / ((k : ℝ) + 1)} ∪ {x | ∃ n : ℕ, x = (n : ℝ) + 2}

/-- Definitional unfolding of `Homeomorph.dijkstraSet`. -/
theorem dijkstraSet_def :
    dijkstraSet =
      {0} ∪ {x | ∃ k : ℕ, x = 1 / ((k : ℝ) + 1)} ∪ {x | ∃ n : ℕ, x = (n : ℝ) + 2} := by rfl

/-- Membership characterization for `Homeomorph.dijkstraSet`. -/
@[simp, grind =] theorem mem_dijkstraSet_iff {x : ℝ} :
    x ∈ dijkstraSet ↔
      (x = 0 ∨ ∃ k : ℕ, x = 1 / ((k : ℝ) + 1)) ∨ ∃ n : ℕ, x = (n : ℝ) + 2 := by rfl

private theorem inv_succ_pos (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity

private theorem inv_succ_le_one (k : ℕ) : 1 / ((k : ℝ) + 1) ≤ (1 : ℝ) := by
  rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem exists_nat_gt_inv {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ k ≥ M, 1 / ((k : ℝ) + 1) < ε :=
  let ⟨M, hM⟩ := exists_nat_one_div_lt hε
  ⟨M, fun _ hk ↦ (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hM⟩

private theorem finite_dijkstraSet_inter_Icc {δ B : ℝ} (hδ : 0 < δ) :
    (dijkstraSet ∩ Icc δ B).Finite := by
  obtain ⟨M, hM⟩ := exists_nat_gt_inv hδ
  refine ((Finset.range M).image (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) ∪
    (Finset.range (⌊|B|⌋₊ + 1)).image (fun n : ℕ ↦ (n : ℝ) + 2)).finite_toSet.subset ?_
  rintro x ⟨hxS, hδx, hxB⟩
  simp only [Finset.coe_union, Finset.coe_image, Finset.coe_range, mem_union, mem_image, mem_Iio]
  rcases mem_dijkstraSet_iff.mp hxS with (rfl | ⟨k, rfl⟩) | ⟨n, rfl⟩
  · linarith
  · refine Or.inl ⟨k, ?_, rfl⟩; by_contra hk; linarith [hM k (Nat.le_of_not_lt hk)]
  · refine Or.inr ⟨n, ?_, rfl⟩
    have : (n : ℝ) < ((⌊|B|⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [le_abs_self B, Nat.lt_floor_add_one |B|]
    exact_mod_cast this

/-- `Homeomorph.dijkstraSet` is closed in `ℝ`. -/
theorem isClosed_dijkstraSet : IsClosed dijkstraSet := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  by_cases hx0 : x ≤ 0
  · refine ⟨Iio 0, fun y hy hyS ↦ ?_, isOpen_Iio,
      lt_of_le_of_ne hx0 fun h0 ↦ hx (mem_dijkstraSet_iff.mpr (Or.inl (Or.inl h0)))⟩
    rcases mem_dijkstraSet_iff.mp hyS with (rfl | ⟨k, rfl⟩) | ⟨n, rfl⟩
    · exact lt_irrefl 0 hy
    · linarith [inv_succ_pos k, mem_Iio.mp hy]
    · linarith [Nat.cast_nonneg (α := ℝ) n, mem_Iio.mp hy]
  · push Not at hx0
    let F : Set ℝ := dijkstraSet ∩ Icc (x / 2) (x + 1)
    exact ⟨Ioo (x / 2) (x + 1) ∩ Fᶜ, fun y ⟨hyIoo, hyF⟩ hyS ↦
      hyF ⟨hyS, hyIoo.1.le, hyIoo.2.le⟩,
      isOpen_Ioo.inter (finite_dijkstraSet_inter_Icc (half_pos hx0)).isClosed.isOpen_compl,
      ⟨by linarith, by linarith⟩, fun ⟨hxS, _⟩ ↦ hx hxS⟩

/-- As a closed subspace of `ℝ`, `dijkstraSet` is locally compact (and second-countable metric). -/
instance instLocallyCompactSpaceDijkstraSet : LocallyCompactSpace dijkstraSet :=
  isClosed_dijkstraSet.locallyCompactSpace

/-- `Homeomorph.dijkstraSet` contains distinct points (`0` and `2`), hence is nontrivial. -/
instance instNontrivialDijkstraSet : Nontrivial dijkstraSet :=
  ⟨⟨0, mem_dijkstraSet_iff.mpr (Or.inl (Or.inl rfl))⟩,
    ⟨2, mem_dijkstraSet_iff.mpr (Or.inr ⟨0, by norm_num⟩)⟩,
    fun h ↦ by have := congrArg Subtype.val h; norm_num at this⟩

private noncomputable def dijkstraDecode : Option (ℕ ⊕ ℕ) → dijkstraSet
  | none => ⟨0, mem_dijkstraSet_iff.mpr (Or.inl (Or.inl rfl))⟩
  | some (.inl k) => ⟨1 / ((k : ℝ) + 1), mem_dijkstraSet_iff.mpr (Or.inl (Or.inr ⟨k, rfl⟩))⟩
  | some (.inr r) => ⟨(r : ℝ) + 2, mem_dijkstraSet_iff.mpr (Or.inr ⟨r, rfl⟩)⟩

private theorem dijkstraDecode_bijective : Function.Bijective dijkstraDecode := by
  refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · have hv : (dijkstraDecode c₁ : ℝ) = dijkstraDecode c₂ := congrArg Subtype.val h
    rcases c₁ with _ | (k₁ | r₁) <;> rcases c₂ with _ | (k₂ | r₂) <;>
      simp only [dijkstraDecode] at hv
    · rfl
    · exfalso; linarith [inv_succ_pos k₂]
    · exfalso; linarith [Nat.cast_nonneg (α := ℝ) r₂]
    · exfalso; linarith [inv_succ_pos k₁]
    · have := congrArg (·⁻¹) hv; simp only [one_div, inv_inv] at this
      exact congrArg (some ∘ Sum.inl) (by exact_mod_cast add_right_cancel this)
    · exfalso; linarith [inv_succ_le_one k₁, Nat.cast_nonneg (α := ℝ) r₂]
    · exfalso; linarith [Nat.cast_nonneg (α := ℝ) r₁]
    · exfalso; linarith [inv_succ_le_one k₂, Nat.cast_nonneg (α := ℝ) r₁]
    · exact congrArg (some ∘ Sum.inr) (by exact_mod_cast add_right_cancel hv)
  · rcases mem_dijkstraSet_iff.mp hv with (rfl | ⟨k, rfl⟩) | ⟨r, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some (.inl k), rfl⟩
    · exact ⟨some (.inr r), rfl⟩

private def dijkstraPermCode (n : ℕ) : Equiv.Perm (Option (ℕ ⊕ ℕ)) where
  toFun
    | none => none
    | some (.inl k) => if k < n then some (.inl k) else some (.inl (k + 1))
    | some (.inr r) =>
        if r < n then some (.inr r) else if r = n then some (.inl n) else some (.inr (r - 1))
  invFun
    | none => none
    | some (.inl k) =>
        if k < n then some (.inl k) else if k = n then some (.inr n) else some (.inl (k - 1))
    | some (.inr r) => if r < n then some (.inr r) else some (.inr (r + 1))
  left_inv
    | none => rfl
    | some (.inl k) => by
        by_cases hk : k < n
        · simp [hk]
        · simp [hk, show ¬ (k + 1 < n) by omega, show k + 1 ≠ n by omega]
    | some (.inr r) => by
        by_cases hr : r < n; · simp [hr]
        by_cases hreq : r = n; · subst hreq; simp
        simp [hr, hreq, show ¬ (r - 1 < n) by omega]; omega
  right_inv
    | none => rfl
    | some (.inl k) => by
        by_cases hk : k < n; · simp [hk]
        by_cases hkeq : k = n; · subst hkeq; simp
        simp [hk, hkeq, show ¬ (k - 1 < n) by omega]; omega
    | some (.inr r) => by
        by_cases hr : r < n
        · simp [hr]
        · simp [hr, show ¬ (r + 1 < n) by omega, show r + 1 ≠ n by omega]

private theorem dijkstraPermCode_apply (n : ℕ) (x : Option (ℕ ⊕ ℕ)) :
    dijkstraPermCode n x = match x with
      | none => none
      | some (.inl k) => if k < n then some (.inl k) else some (.inl (k + 1))
      | some (.inr r) =>
          if r < n then some (.inr r) else if r = n then some (.inl n) else some (.inr (r - 1)) :=
  rfl

private theorem dijkstraPermCode_symm_apply (n : ℕ) (x : Option (ℕ ⊕ ℕ)) :
    (dijkstraPermCode n).symm x = match x with
      | none => none
      | some (.inl k) =>
          if k < n then some (.inl k) else if k = n then some (.inr n) else some (.inl (k - 1))
      | some (.inr r) => if r < n then some (.inr r) else some (.inr (r + 1)) :=
  rfl

private theorem isOpen_singleton_of_ne_zero (x : dijkstraSet) (hx : (x : ℝ) ≠ 0) :
    IsOpen ({x} : Set dijkstraSet) := by
  have hxpos : 0 < (x : ℝ) := by
    rcases mem_dijkstraSet_iff.mp x.property with (h0 | ⟨k, hk⟩) | ⟨n, hn⟩
    · exact absurd h0 hx
    · rw [hk]; exact inv_succ_pos k
    · rw [hn]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let F : Set ℝ := (dijkstraSet ∩ Icc ((x : ℝ) / 2) ((x : ℝ) + 1)) \ {(x : ℝ)}
  have hF : IsClosed F := ((finite_dijkstraSet_inter_Icc (half_pos hxpos)).sdiff).isClosed
  refine ⟨Ioo ((x : ℝ) / 2) ((x : ℝ) + 1) ∩ Fᶜ, isOpen_Ioo.inter hF.isOpen_compl, ?_⟩
  ext y
  simp only [mem_preimage, mem_singleton_iff, F, mem_inter_iff, mem_Ioo, mem_compl_iff,
    Set.mem_sdiff, mem_Icc]
  exact ⟨fun ⟨⟨h1, h2⟩, hnotF⟩ ↦ Subtype.ext
      (by by_contra hne; exact hnotF ⟨⟨y.property, h1.le, h2.le⟩, hne⟩),
    fun heq ↦ by rw [heq]; exact ⟨⟨by linarith, by linarith⟩, fun ⟨_, hne⟩ ↦ hne rfl⟩⟩

private noncomputable def dijkstraPerm (n : ℕ) : Equiv.Perm dijkstraSet :=
  (Equiv.ofBijective dijkstraDecode dijkstraDecode_bijective).symm.trans
    ((dijkstraPermCode n).trans (Equiv.ofBijective dijkstraDecode dijkstraDecode_bijective))

private theorem dijkstraPerm_decode (n : ℕ) (c : Option (ℕ ⊕ ℕ)) :
    dijkstraPerm n (dijkstraDecode c) = dijkstraDecode (dijkstraPermCode n c) := by
  dsimp [dijkstraPerm]; rw [Equiv.ofBijective_symm_apply_apply]

private theorem dijkstraPerm_symm_decode (n : ℕ) (c : Option (ℕ ⊕ ℕ)) :
    (dijkstraPerm n).symm (dijkstraDecode c) = dijkstraDecode ((dijkstraPermCode n).symm c) := by
  dsimp [dijkstraPerm]; rw [Equiv.ofBijective_symm_apply_apply]

private theorem continuous_of_fixes_zero_and_bound (f : dijkstraSet → dijkstraSet)
    (hf0 : f (dijkstraDecode none) = dijkstraDecode none)
    (hbound : ∃ δ > 0, ∃ C > 0, ∀ x : dijkstraSet, |(x : ℝ)| < δ → |(f x : ℝ)| ≤ C * |(x : ℝ)|) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx0 : (x : ℝ) = 0
  · rw [show x = dijkstraDecode none from Subtype.ext hx0, Metric.continuousAt_iff]
    intro ε hε; obtain ⟨δ, hδ, C, hC, hb⟩ := hbound
    refine ⟨min δ (ε / C), lt_min hδ (div_pos hε hC), fun y hy ↦ ?_⟩
    rw [hf0]
    have hy_abs : |(y : ℝ)| < min δ (ε / C) := by
      simpa [Subtype.dist_eq, Real.dist_eq, dijkstraDecode] using hy
    have hy_le := hb y (lt_of_lt_of_le hy_abs (min_le_left _ _))
    have hy_lt : C * |(y : ℝ)| < ε := by
      have := lt_of_lt_of_le hy_abs (min_le_right _ _); rwa [lt_div_iff₀ hC, mul_comm] at this
    have hdist : dist (f y) (dijkstraDecode none) = |(f y : ℝ)| := by
      simp [Subtype.dist_eq, Real.dist_eq, dijkstraDecode]
    linarith
  · rw [ContinuousAt, Filter.tendsto_def]
    intro V hV
    have hxV : f x ∈ V := mem_of_mem_nhds hV
    exact Filter.mem_of_superset ((isOpen_singleton_of_ne_zero x hx0).mem_nhds rfl)
      fun y hy ↦ by rw [mem_singleton_iff.mp hy]; exact hxV

private theorem continuous_dijkstraPerm (n : ℕ) : Continuous (dijkstraPerm n) := by
  refine continuous_of_fixes_zero_and_bound (dijkstraPerm n) (dijkstraPerm_decode n none)
    ⟨1 / ((n : ℝ) + 1), by positivity, 1, zero_lt_one, fun x hx ↦ ?_⟩
  obtain ⟨c, rfl⟩ := dijkstraDecode_bijective.surjective x
  rw [dijkstraPerm_decode, one_mul]
  rcases c with _ | (k | r)
  · simp [dijkstraPermCode_apply, dijkstraDecode]
  · simp only [dijkstraPermCode_apply]; split_ifs
    · exact le_rfl
    · simp only [dijkstraDecode, abs_of_pos (inv_succ_pos _)]
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  · exfalso; simp only [dijkstraDecode] at hx
    rw [abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])] at hx
    linarith [inv_succ_le_one n, Nat.cast_nonneg (α := ℝ) r]

private theorem continuous_dijkstraPerm_symm (n : ℕ) : Continuous (dijkstraPerm n).symm := by
  refine continuous_of_fixes_zero_and_bound (dijkstraPerm n).symm
    (dijkstraPerm_symm_decode n none)
    ⟨1 / ((n : ℝ) + 1), by positivity, 2, zero_lt_two, fun x hx ↦ ?_⟩
  obtain ⟨c, rfl⟩ := dijkstraDecode_bijective.surjective x
  rw [dijkstraPerm_symm_decode]
  rcases c with _ | (k | r)
  · simp [dijkstraPermCode_symm_apply, dijkstraDecode]
  · simp only [dijkstraDecode, abs_of_pos (inv_succ_pos k)] at hx
    have hnk : n < k := by
      by_contra hle; push Not at hle
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
      linarith
    simp only [dijkstraPermCode_symm_apply, show ¬ (k < n) by omega, ↓reduceIte,
      show k ≠ n by omega, dijkstraDecode, abs_of_pos (inv_succ_pos _)]
    have hkpos : 1 ≤ k := by omega
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
    have hk_pos_real : (0 : ℝ) < k := by linarith
    have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hkpos
    rw [hk1, div_le_iff₀ hk_pos_real]
    calc (1 : ℝ) ≤ 2 * (k / ((k : ℝ) + 1)) := by
          rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
      _ = 2 * (1 / ((k : ℝ) + 1)) * k := by ring
  · exfalso; simp only [dijkstraDecode] at hx
    rw [abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])] at hx
    linarith [inv_succ_le_one n, Nat.cast_nonneg (α := ℝ) r]

/-- Dijkstra's sequence of self-homeomorphisms `τ_n : dijkstraSet ≃ₜ dijkstraSet` (`n : ℕ`),
fixing `0`, `{1 / (k + 1) | k < n}`, and `{r + 2 | r < n}`, sending `n + 2 ↦ 1 / (n + 1)`,
shifting `1 / (k + 1) ↦ 1 / (k + 2)` (`k ≥ n`), and shifting `r + 3 ↦ r + 2` (`r ≥ n`). -/
noncomputable def dijkstraHomeomorph (n : ℕ) : dijkstraSet ≃ₜ dijkstraSet where
  toEquiv := dijkstraPerm n
  continuous_toFun := continuous_dijkstraPerm n
  continuous_invFun := continuous_dijkstraPerm_symm n

/-- `Homeomorph.dijkstraHomeomorph n` fixes `0`. -/
@[simp] theorem dijkstraHomeomorph_zero (n : ℕ) :
    dijkstraHomeomorph n ⟨0, mem_dijkstraSet_iff.mpr (Or.inl (Or.inl rfl))⟩ =
      ⟨0, mem_dijkstraSet_iff.mpr (Or.inl (Or.inl rfl))⟩ := dijkstraPerm_decode n none

/-- `Homeomorph.dijkstraHomeomorph n` sends `n + 2` to `1 / (n + 1)`. -/
@[simp] theorem dijkstraHomeomorph_nat_add_two_self (n : ℕ) :
    dijkstraHomeomorph n ⟨(n : ℝ) + 2, mem_dijkstraSet_iff.mpr (Or.inr ⟨n, rfl⟩)⟩ =
      ⟨1 / ((n : ℝ) + 1), mem_dijkstraSet_iff.mpr (Or.inl (Or.inr ⟨n, rfl⟩))⟩ := by
  change dijkstraPerm n (dijkstraDecode (some (.inr n))) = dijkstraDecode (some (.inl n))
  rw [dijkstraPerm_decode]; simp [dijkstraPermCode_apply]

/-- The inverse `(Homeomorph.dijkstraHomeomorph n).symm` sends `(n + 1)⁻¹` back to `n + 2`. -/
@[simp] theorem dijkstraHomeomorph_symm_inv_succ_self (n : ℕ) :
    (dijkstraHomeomorph n).symm
        ⟨((n : ℝ) + 1)⁻¹, mem_dijkstraSet_iff.mpr (Or.inl (Or.inr ⟨n, (one_div _).symm⟩))⟩ =
      ⟨(n : ℝ) + 2, mem_dijkstraSet_iff.mpr (Or.inr ⟨n, rfl⟩)⟩ := by
  have heq : (⟨((n : ℝ) + 1)⁻¹, mem_dijkstraSet_iff.mpr (Or.inl (Or.inr ⟨n, (one_div _).symm⟩))⟩ :
      dijkstraSet) = dijkstraDecode (some (.inl n)) := Subtype.ext (one_div _).symm
  rw [heq]; change (dijkstraPerm n).symm (dijkstraDecode (some (.inl n))) = _
  rw [dijkstraPerm_symm_decode]; simp [dijkstraPermCode_symm_apply, dijkstraDecode]

/-- `Homeomorph.dijkstraHomeomorph n` is nontrivial (`τ_n ≠ 1`) for every `n : ℕ`. -/
theorem dijkstraHomeomorph_ne_refl (n : ℕ) :
    dijkstraHomeomorph n ≠ Homeomorph.refl dijkstraSet := by
  intro heq
  have hval := congrArg (fun h : dijkstraSet ≃ₜ dijkstraSet ↦
    (h ⟨(n : ℝ) + 2, mem_dijkstraSet_iff.mpr (Or.inr ⟨n, rfl⟩)⟩ : ℝ)) heq
  simp only [dijkstraHomeomorph_nat_add_two_self, refl_apply, id_eq] at hval
  linarith [inv_succ_le_one n, Nat.cast_nonneg (α := ℝ) n]

/-- `dijkstraSet ≃ₜ dijkstraSet` is nontrivial. -/
instance instNontrivialHomeomorphDijkstraSet : Nontrivial (dijkstraSet ≃ₜ dijkstraSet) :=
  ⟨dijkstraHomeomorph 0, Homeomorph.refl dijkstraSet, dijkstraHomeomorph_ne_refl 0⟩

/-- Forward compact-open convergence: `dijkstraHomeomorph n → Homeomorph.refl dijkstraSet`. -/
theorem tendsto_dijkstraHomeomorph_forwardCompactOpen :
    @Tendsto ℕ (dijkstraSet ≃ₜ dijkstraSet)
      (fun n ↦ dijkstraHomeomorph n) atTop (@nhds _ forwardCompactOpen (.refl dijkstraSet)) := by
  rw [@nhds_induced _ _ ContinuousMap.compactOpen toContinuousMap, tendsto_comap_iff]
  change Tendsto (fun n : ℕ ↦ (dijkstraHomeomorph n).toContinuousMap) atTop
    (𝓝 (ContinuousMap.id dijkstraSet))
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU hKU
  obtain ⟨R, hR⟩ := (hK.image continuous_subtypeVal).isBounded.subset_ball 0
  obtain ⟨N₀, hRN₀⟩ := exists_nat_gt R
  have hN₀ : ∀ r ≥ N₀, dijkstraDecode (some (.inr r)) ∉ K := by
    intro r hr hmem
    have hball := hR (mem_image_of_mem Subtype.val hmem)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    have hle : (N₀ : ℝ) ≤ r := by exact_mod_cast hr
    have := (le_abs_self ((r : ℝ) + 2)).trans_lt hball
    linarith
  have hmap : ∀ {W : Set dijkstraSet}, dijkstraDecode none ∈ W → IsOpen W →
      ∃ M : ℕ, ∀ k ≥ M, dijkstraDecode (some (.inl k)) ∈ W := fun h0W hWopen ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWopen _ h0W
    obtain ⟨M, hM⟩ := exists_nat_gt_inv hε
    exact ⟨M, fun k hk ↦ hball (by
      change |1 / ((k : ℝ) + 1) - 0| < ε
      rw [sub_zero, abs_of_pos (inv_succ_pos k)]; exact hM k hk)⟩
  by_cases h0K : dijkstraDecode none ∈ K
  · obtain ⟨M₀, hM₀⟩ := hmap (hKU h0K) hU
    filter_upwards [eventually_ge_atTop (max N₀ M₀)] with n hn x hxK
    obtain ⟨c, rfl⟩ := dijkstraDecode_bijective.surjective x
    change dijkstraPerm n (dijkstraDecode c) ∈ U; rw [dijkstraPerm_decode]
    rcases c with _ | (k | r)
    · exact hKU h0K
    · simp only [dijkstraPermCode_apply]; split_ifs
      · exact hKU hxK
      · exact hM₀ (k + 1) (by omega)
    · have hrlt : r < N₀ := by by_contra hrge; exact hN₀ r (Nat.le_of_not_lt hrge) hxK
      simp only [dijkstraPermCode_apply,
        lt_of_lt_of_le hrlt (le_trans (le_max_left _ _) hn), ↓reduceIte]
      exact hKU hxK
  · obtain ⟨M₁, hM₁⟩ := hmap h0K hK.isClosed.isOpen_compl
    filter_upwards [eventually_ge_atTop (max N₀ M₁)] with n hn x hxK
    obtain ⟨c, rfl⟩ := dijkstraDecode_bijective.surjective x
    change dijkstraPerm n (dijkstraDecode c) ∈ U; rw [dijkstraPerm_decode]
    rcases c with _ | (k | r)
    · exact absurd hxK h0K
    · have hklt : k < M₁ := by by_contra hkge; exact hM₁ k (Nat.le_of_not_lt hkge) hxK
      simp only [dijkstraPermCode_apply,
        lt_of_lt_of_le hklt (le_trans (le_max_right _ _) hn), ↓reduceIte]
      exact hKU hxK
    · have hrlt : r < N₀ := by by_contra hrge; exact hN₀ r (Nat.le_of_not_lt hrge) hxK
      simp only [dijkstraPermCode_apply,
        lt_of_lt_of_le hrlt (le_trans (le_max_left _ _) hn), ↓reduceIte]
      exact hKU hxK

/-- Failure of inverse convergence: `(dijkstraHomeomorph n).symm` does not converge to
`Homeomorph.refl dijkstraSet` in `forwardCompactOpen`. -/
theorem not_tendsto_dijkstraHomeomorph_symm_forwardCompactOpen :
    ¬ @Tendsto ℕ (dijkstraSet ≃ₜ dijkstraSet)
      (fun n ↦ (dijkstraHomeomorph n).symm) atTop
      (@nhds _ forwardCompactOpen (.refl dijkstraSet)) := by
  rw [@nhds_induced _ _ ContinuousMap.compactOpen toContinuousMap, tendsto_comap_iff]
  intro hlim
  change Tendsto (fun n : ℕ ↦ (dijkstraHomeomorph n).symm.toContinuousMap) atTop
    (𝓝 (ContinuousMap.id dijkstraSet)) at hlim
  rw [ContinuousMap.tendsto_nhds_compactOpen] at hlim
  let L : Set dijkstraSet := (Subtype.val : dijkstraSet → ℝ) ⁻¹' Icc 0 1
  have hL_comp : IsCompact L :=
    isClosed_dijkstraSet.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  let V : Set dijkstraSet := (Subtype.val : dijkstraSet → ℝ) ⁻¹' Ioo (-1) (3 / 2)
  have hLV : MapsTo (ContinuousMap.id dijkstraSet) L V := fun x hx ↦ by
    simp only [L, V, ContinuousMap.id_apply, mem_preimage, mem_Icc, mem_Ioo] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hlim L hL_comp V (isOpen_Ioo.preimage continuous_subtypeVal) hLV)
  have hmemL : dijkstraDecode (some (.inl N)) ∈ L := by
    simp only [L, mem_preimage, mem_Icc, dijkstraDecode]
    exact ⟨(inv_succ_pos N).le, inv_succ_le_one N⟩
  have hmemV : (dijkstraHomeomorph N).symm (dijkstraDecode (some (.inl N))) ∈ V :=
    hN N le_rfl hmemL
  change (dijkstraPerm N).symm (dijkstraDecode (some (.inl N))) ∈ V at hmemV
  rw [dijkstraPerm_symm_decode] at hmemV
  simp only [dijkstraPermCode_symm_apply, lt_irrefl, ↓reduceIte, dijkstraDecode, V, mem_preimage,
    mem_Ioo] at hmemV
  linarith [Nat.cast_nonneg (α := ℝ) N, hmemV.2]

/-- Inversion `h ↦ h⁻¹` is discontinuous on `(dijkstraSet ≃ₜ dijkstraSet, forwardCompactOpen)`. -/
theorem not_continuous_inv_dijkstraSet_forwardCompactOpen :
    ¬ Continuous[forwardCompactOpen, forwardCompactOpen]
      (Inv.inv : (dijkstraSet ≃ₜ dijkstraSet) → (dijkstraSet ≃ₜ dijkstraSet)) := by
  let _ : TopologicalSpace (dijkstraSet ≃ₜ dijkstraSet) := forwardCompactOpen
  intro hcont
  exact not_tendsto_dijkstraHomeomorph_symm_forwardCompactOpen
    ((hcont.tendsto (Homeomorph.refl dijkstraSet)).comp
      tendsto_dijkstraHomeomorph_forwardCompactOpen)

/-- On `dijkstraSet ≃ₜ dijkstraSet`, `bilateralCompactOpen < forwardCompactOpen`. -/
theorem bilateralCompactOpen_lt_forwardCompactOpen_dijkstraSet :
    (bilateralCompactOpen : TopologicalSpace (dijkstraSet ≃ₜ dijkstraSet)) <
      forwardCompactOpen := by
  refine lt_of_le_of_ne bilateralCompactOpen_le_forwardCompactOpen fun heq ↦ ?_
  apply not_continuous_inv_dijkstraSet_forwardCompactOpen
  rw [← heq]; exact continuous_symm_bilateral

/-- `(dijkstraSet ≃ₜ dijkstraSet, forwardCompactOpen)` is not a topological group. -/
theorem not_isTopologicalGroup_dijkstraSet_forwardCompactOpen :
    ¬ @IsTopologicalGroup (dijkstraSet ≃ₜ dijkstraSet) forwardCompactOpen _ :=
  fun hgrp ↦ not_continuous_inv_dijkstraSet_forwardCompactOpen hgrp.continuous_inv

end DijkstraCounterexample

end Homeomorph
