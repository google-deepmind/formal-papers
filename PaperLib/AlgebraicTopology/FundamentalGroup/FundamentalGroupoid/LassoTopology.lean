module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Instances.Rat
public import TauCeti.Topology.CategoryTheory.Functor.Continuous
public import TauCeti.Topology.CategoryTheory.Groupoid.Basic

import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.Real.Lemmas
import PaperLib.AlgebraicTopology.FundamentalGroup.FundamentalGroupoid.ConnectedComponents
import TauCeti.Topology.Algebra.Module.LocallyContractible
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Spanier Subgroups and the Lasso Topology on Fundamental Groupoids

This module develops open-cover Spanier subgroups $\pi_1(\mathcal{U}, x) \trianglelefteq
\pi_1(Y, x)$ and the Lasso topology $\Pi_1^{\mathrm{l}}(Y)$ on the total arrow space of the
fundamental groupoid of a topological space $Y$, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), establishing topological groupoid structure on locally
path-connected spaces (sharp on `ℚ`), functoriality, and homotopy pushforwards.

## Main definitions

* `PaperLib.ContinuousMap.Prod.mk`, `PaperLib.FundamentalGroupoid.IsOpenCover`,
  `PaperLib.FundamentalGroupoid.homotopySliceCover`: slice embeddings and open covers.
* `PaperLib.FundamentalGroup.spanierGenerators`, `PaperLib.FundamentalGroup.spanierSubgroup`,
  `PaperLib.FundamentalGroup.spanierSubgroupMulEquivOfPath`: Spanier subgroups and conjugation.
* `PaperLib.FundamentalGroupoid.Lasso`, `PaperLib.FundamentalGroupoid.Lasso.basicSet`,
  `PaperLib.FundamentalGroupoid.Lasso.basis`, `PaperLib.FundamentalGroupoid.Lasso.invMap`,
  `PaperLib.FundamentalGroupoid.Lasso.map`, `PaperLib.FundamentalGroupoid.Lasso.mapTotal`,
  `PaperLib.FundamentalGroupoid.Lasso.sliceMap`, `PaperLib.FundamentalGroupoid.Lasso.homotopyMap`.

## Main results

* `PaperLib.FundamentalGroup.normal_spanierSubgroup`,
  `PaperLib.FundamentalGroup.spanierSubgroup_mono`,
  `PaperLib.FundamentalGroup.map_mem_spanierSubgroup`,
  `PaperLib.FundamentalGroup.map_homotopy_mem_spanierSubgroup`,
  `PaperLib.FundamentalGroup.spanierSubgroup_eq_bot_of_isSimplyConnected`.
* `PaperLib.FundamentalGroupoid.Lasso.isTopologicalBasis_basis`,
  `PaperLib.FundamentalGroupoid.Lasso.mem_nhds_iff`,
  `PaperLib.FundamentalGroupoid.Lasso.instIsTopologicalGroupoid`,
  `PaperLib.FundamentalGroupoid.Lasso.not_continuous_unit_rat`,
  `PaperLib.FundamentalGroupoid.Lasso.isTopologicallyContinuous_map`,
  `PaperLib.FundamentalGroupoid.Lasso.isEmbedding_mapTotal_of_leftInverse`,
  `PaperLib.FundamentalGroupoid.Lasso.exists_strong_deformation_retraction_of_homotopy`.

## References

* E. H. Spanier, *Algebraic Topology*, §2.5.
* N. Brodskiy, J. Dydak, B. Labuz, and A. Mitra, *Fundamenta Mathematicae* 218 (2012), 13–46.
* A. Pakdaman and F. Shahini, *Topology and its Applications* 302 (2021), 107833.
* Anjeza Krakulli, Elton Pasku, *A groupoid approach to the study of fuzzy topological spaces*,
  arXiv:2508.16549 (2025) (source licensed under CC0 1.0).

## Tags

fundamental groupoid, Spanier subgroup, lasso topology, topological groupoid, open cover
-/

public section

noncomputable section

namespace PaperLib

open _root_.CategoryTheory Set _root_.Topology

universe u v w

/-! ### Set-family open covers -/

namespace ContinuousMap

/-- Bundled left-slice embedding `y ↦ (a, y)` into a product space `α × β`. -/
@[expose] def Prod.mk {α : Type*} {β : Type*} [TopologicalSpace α] [TopologicalSpace β] (a : α) :
    C(β, α × β) :=
  _root_.ContinuousMap.coev β α a

/-- Evaluation of `PaperLib.ContinuousMap.Prod.mk a` at `b : β`. -/
@[simp, grind =]
theorem Prod.mk_apply {α : Type*} {β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (a : α) (b : β) : ContinuousMap.Prod.mk a b = (a, b) := rfl

end ContinuousMap

namespace FundamentalGroupoid

section OpenCover

variable {Y : Type u} [TopologicalSpace Y] {Z : Type v} [TopologicalSpace Z]

/-- A collection `𝒰` of subsets of `Y` is an open cover if every member of `𝒰` is open in `Y` and
their union is all of `Y`. -/
@[expose] def IsOpenCover (𝒰 : Set (Set Y)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ

/-- Defining formula for `PaperLib.FundamentalGroupoid.IsOpenCover`. -/
theorem isOpenCover_def (𝒰 : Set (Set Y)) :
    IsOpenCover 𝒰 = ((∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ) := rfl

/-- Characterization of `PaperLib.FundamentalGroupoid.IsOpenCover`. -/
@[grind =] theorem isOpenCover_iff {𝒰 : Set (Set Y)} :
    IsOpenCover 𝒰 ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ := Iff.rfl

/-- Every member of an open cover is open. -/
theorem IsOpenCover.isOpen {𝒰 : Set (Set Y)} (h𝒰 : IsOpenCover 𝒰) {U : Set Y} (hU : U ∈ 𝒰) :
    IsOpen U := h𝒰.1 U hU

/-- The union of all members of an open cover is `Set.univ`. -/
theorem IsOpenCover.sUnion_eq_univ {𝒰 : Set (Set Y)} (h𝒰 : IsOpenCover 𝒰) : ⋃₀ 𝒰 = Set.univ :=
  h𝒰.2

/-- Every point of `Y` belongs to some member of an open cover `𝒰`. -/
theorem IsOpenCover.exists_mem {𝒰 : Set (Set Y)} (h𝒰 : IsOpenCover 𝒰) (y : Y) : ∃ U ∈ 𝒰, y ∈ U :=
  Set.mem_sUnion.mp (h𝒰.2.symm ▸ Set.mem_univ y)

variable (Y) in
/-- The singleton family `{Set.univ}` is an open cover of `Y`. -/
theorem isOpenCover_singleton_univ : IsOpenCover ({Set.univ} : Set (Set Y)) :=
  ⟨by rintro U (rfl : U = Set.univ); exact isOpen_univ, Set.sUnion_singleton Set.univ⟩

/-- For any open subset `U ⊆ Y`, `{U, Set.univ}` is an open cover of `Y`. -/
theorem isOpenCover_pair_univ {U : Set Y} (hU : IsOpen U) :
    IsOpenCover ({U, Set.univ} : Set (Set Y)) :=
  ⟨by rintro W (rfl | rfl); exacts [hU, isOpen_univ],
   Set.eq_univ_iff_forall.mpr fun _ ↦ ⟨Set.univ, Or.inr rfl, trivial⟩⟩

/-- The pairwise intersection refinement `{U ∩ U' | (U ∈ 𝒰) (U' ∈ 𝒰')}` of two open covers of `Y`
is an open cover of `Y`. -/
theorem IsOpenCover.inter {𝒰 𝒰' : Set (Set Y)} (h𝒰 : IsOpenCover 𝒰) (h𝒰' : IsOpenCover 𝒰') :
    IsOpenCover {U ∩ U' | (U ∈ 𝒰) (U' ∈ 𝒰')} := by
  refine ⟨fun _ ⟨U, hU, U', hU', h⟩ ↦ h ▸ (h𝒰.isOpen hU).inter (h𝒰'.isOpen hU'),
    Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨U, hU, hyU⟩ := h𝒰.exists_mem y; obtain ⟨U', hU', hyU'⟩ := h𝒰'.exists_mem y
  exact ⟨U ∩ U', ⟨U, hU, U', hU', rfl⟩, hyU, hyU'⟩

/-- Pulling back an open cover `𝒰` of `Z` along `f : C(Y, Z)` gives an open cover of `Y`. -/
theorem IsOpenCover.preimage {𝒰 : Set (Set Z)} (h𝒰 : IsOpenCover 𝒰) (f : C(Y, Z)) :
    IsOpenCover {f ⁻¹' U | U ∈ 𝒰} :=
  ⟨fun _ ⟨_, hU, h⟩ ↦ h ▸ (h𝒰.isOpen hU).preimage f.continuous,
   Set.eq_univ_iff_forall.mpr fun y ↦
     let ⟨U, hU, hfy⟩ := h𝒰.exists_mem (f y); ⟨f ⁻¹' U, ⟨U, hU, rfl⟩, hfy⟩⟩

/-- For `H : C(unitInterval × Y, Z)` and `𝒰_Z : Set (Set Z)`, the family of open subsets `U' ⊆ Y`
admitting `s₀ : unitInterval` and `U ∈ 𝒰_Z` with `{s₀} ×ˢ U' ⊆ H ⁻¹' U`. -/
@[expose] def homotopySliceCover (H : C(unitInterval × Y, Z)) (𝒰_Z : Set (Set Z)) : Set (Set Y) :=
  {U' : Set Y | IsOpen U' ∧ ∃ U ∈ 𝒰_Z, ∃ s₀ : unitInterval, (Set.singleton s₀ ×ˢ U') ⊆ H ⁻¹' U}

/-- Defining formula for `PaperLib.FundamentalGroupoid.homotopySliceCover`. -/
theorem homotopySliceCover_def (H : C(unitInterval × Y, Z)) (𝒰_Z : Set (Set Z)) :
    homotopySliceCover H 𝒰_Z =
      {U' : Set Y | IsOpen U' ∧
        ∃ U ∈ 𝒰_Z, ∃ s₀ : unitInterval, (Set.singleton s₀ ×ˢ U') ⊆ H ⁻¹' U} := rfl

/-- Membership characterization for `PaperLib.FundamentalGroupoid.homotopySliceCover`. -/
@[grind =] theorem mem_homotopySliceCover_iff {H : C(unitInterval × Y, Z)}
    {𝒰_Z : Set (Set Z)} {U' : Set Y} :
    U' ∈ homotopySliceCover H 𝒰_Z ↔
      IsOpen U' ∧ ∃ U ∈ 𝒰_Z, ∃ s₀ : unitInterval, (Set.singleton s₀ ×ˢ U') ⊆ H ⁻¹' U := Iff.rfl

/-- For continuous `H : C(unitInterval × Y, Z)` and an open cover `𝒰_Z` of `Z`,
`homotopySliceCover H 𝒰_Z` is an open cover of `Y`. -/
theorem IsOpenCover.homotopySliceCover {𝒰_Z : Set (Set Z)} (h𝒰 : IsOpenCover 𝒰_Z)
    (H : C(unitInterval × Y, Z)) : IsOpenCover (FundamentalGroupoid.homotopySliceCover H 𝒰_Z) := by
  refine ⟨fun _ hU' ↦ hU'.1, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨U, hU, hHy⟩ := h𝒰.exists_mem (H (0, y))
  exact ⟨(H.comp (ContinuousMap.Prod.mk 0)) ⁻¹' U,
    ⟨(h𝒰.isOpen hU).preimage (H.comp (ContinuousMap.Prod.mk 0)).continuous, U, hU, 0,
      by rintro ⟨_, _⟩ ⟨rfl, hy'⟩; exact hy'⟩, hHy⟩

end OpenCover

end FundamentalGroupoid

/-! ### Spanier subgroups of fundamental groups -/

namespace FundamentalGroup

section SpanierSubgroup

variable {Y : Type u} [TopologicalSpace Y] {Z : Type v} [TopologicalSpace Z]

/-- The generating set of `𝒰`-lasso loop classes `[u ⬝ v ⬝ u.symm]` in `FundamentalGroup Y x`,
where `u` is a path from `x` to `z` and `v` is a loop at `z` with `Set.range v ⊆ U` (`U ∈ 𝒰`). -/
@[expose] def spanierGenerators (𝒰 : Set (Set Y)) (x : Y) : Set (_root_.FundamentalGroup Y x) :=
  {g | ∃ (z : Y) (u : _root_.Path x z) (v : _root_.Path z z) (U : Set Y),
    U ∈ 𝒰 ∧ Set.range v ⊆ U ∧ g = _root_.FundamentalGroup.fromPath ⟦(u.trans v).trans u.symm⟧}

/-- Defining formula for `PaperLib.FundamentalGroup.spanierGenerators`. -/
theorem spanierGenerators_def (𝒰 : Set (Set Y)) (x : Y) :
    spanierGenerators 𝒰 x =
      {g | ∃ (z : Y) (u : _root_.Path x z) (v : _root_.Path z z) (U : Set Y),
        U ∈ 𝒰 ∧ Set.range v ⊆ U ∧
          g = _root_.FundamentalGroup.fromPath ⟦(u.trans v).trans u.symm⟧} := rfl

/-- Membership characterization for `PaperLib.FundamentalGroup.spanierGenerators`. -/
@[grind =]
theorem mem_spanierGenerators_iff {𝒰 : Set (Set Y)} {x : Y} {g : _root_.FundamentalGroup Y x} :
    g ∈ spanierGenerators 𝒰 x ↔
      ∃ (z : Y) (u : _root_.Path x z) (v : _root_.Path z z) (U : Set Y),
        U ∈ 𝒰 ∧ Set.range v ⊆ U ∧
          g = _root_.FundamentalGroup.fromPath ⟦(u.trans v).trans u.symm⟧ :=
  Iff.rfl

/-- The Spanier subgroup `π₁(𝒰, x) ≤ π₁(Y, x)` generated by all `𝒰`-lasso loop classes at `x`. -/
@[expose] def spanierSubgroup (𝒰 : Set (Set Y)) (x : Y) : Subgroup (_root_.FundamentalGroup Y x) :=
  Subgroup.closure (spanierGenerators 𝒰 x)

/-- Defining formula for `PaperLib.FundamentalGroup.spanierSubgroup`. -/
theorem spanierSubgroup_def (𝒰 : Set (Set Y)) (x : Y) :
    spanierSubgroup 𝒰 x = Subgroup.closure (spanierGenerators 𝒰 x) := rfl

/-- Every `𝒰`-lasso loop class `[u ⬝ v ⬝ u.symm]` with `Set.range v ⊆ U` (`U ∈ 𝒰`) belongs to
`spanierSubgroup 𝒰 x`. -/
theorem fromPath_lasso_mem_spanierSubgroup {𝒰 : Set (Set Y)} {x z : Y} (u : _root_.Path x z)
    (v : _root_.Path z z) {U : Set Y} (hU : U ∈ 𝒰) (hv : Set.range v ⊆ U) :
    _root_.FundamentalGroup.fromPath ⟦(u.trans v).trans u.symm⟧ ∈ spanierSubgroup 𝒰 x :=
  Subgroup.subset_closure ⟨z, u, v, U, hU, hv, rfl⟩

/-- Every loop `v` based at `x` with `Set.range v ⊆ U` (`U ∈ 𝒰`) belongs to
`spanierSubgroup 𝒰 x`. -/
theorem fromPath_loop_mem_spanierSubgroup {𝒰 : Set (Set Y)} {x : Y} (v : _root_.Path x x)
    {U : Set Y} (hU : U ∈ 𝒰) (hv : Set.range v ⊆ U) :
    _root_.FundamentalGroup.fromPath ⟦v⟧ ∈ spanierSubgroup 𝒰 x := by
  have hmem := fromPath_lasso_mem_spanierSubgroup (_root_.Path.refl x) v hU hv
  have heq : (⟦((_root_.Path.refl x).trans v).trans (_root_.Path.refl x).symm⟧ :
      _root_.Path.Homotopic.Quotient x x) = ⟦v⟧ := by
    change _root_.Path.Homotopic.Quotient.mk (((_root_.Path.refl x).trans v).trans
        (_root_.Path.refl x).symm) =
      _root_.Path.Homotopic.Quotient.mk v
    simp
  rwa [heq] at hmem

/-- For paths `γ₁ γ₂ : Path x' x` in `V ∈ 𝒰`, `[γ₁.symm ⬝ γ₂] ∈ spanierSubgroup 𝒰 x`. -/
theorem fromPath_trans_symm_mem_spanierSubgroup {𝒰 : Set (Set Y)} {x' x : Y}
    (γ₁ γ₂ : _root_.Path x' x) {V : Set Y} (hV : V ∈ 𝒰) (hγ₁ : Set.range γ₁ ⊆ V)
    (hγ₂ : Set.range γ₂ ⊆ V) :
    _root_.FundamentalGroup.fromPath ⟦γ₁.symm.trans γ₂⟧ ∈ spanierSubgroup 𝒰 x :=
  fromPath_loop_mem_spanierSubgroup (γ₁.symm.trans γ₂) hV <| by
    rw [_root_.Path.trans_range, _root_.Path.symm_range]; exact Set.union_subset hγ₁ hγ₂

private theorem quotient_symm_trans {a b c : Y} (p : _root_.Path.Homotopic.Quotient a b)
    (q : _root_.Path.Homotopic.Quotient b c) : (p.trans q).symm = q.symm.trans p.symm := by
  induction p using _root_.Path.Homotopic.Quotient.ind with | mk p =>
  induction q using _root_.Path.Homotopic.Quotient.ind with | mk q =>
  simp [← _root_.Path.Homotopic.Quotient.mk_trans, ← _root_.Path.Homotopic.Quotient.mk_symm,
    _root_.Path.trans_symm]

private theorem quotient_symm_symm {a b : Y} (p : _root_.Path.Homotopic.Quotient a b) :
    p.symm.symm = p := by
  induction p using _root_.Path.Homotopic.Quotient.ind with | mk p =>
  simp [← _root_.Path.Homotopic.Quotient.mk_symm]

private theorem quotient_symm_trans_cancel_left {a b c : Y}
    (p : _root_.Path.Homotopic.Quotient a b) (q : _root_.Path.Homotopic.Quotient b c) :
    p.symm.trans (p.trans q) = q := by
  rw [← _root_.Path.Homotopic.Quotient.trans_assoc, _root_.Path.Homotopic.Quotient.symm_trans,
    _root_.Path.Homotopic.Quotient.refl_trans]

private theorem quotient_trans_symm_cancel_left {a b c : Y}
    (p : _root_.Path.Homotopic.Quotient a b) (q : _root_.Path.Homotopic.Quotient a c) :
    p.trans (p.symm.trans q) = q := by
  rw [← _root_.Path.Homotopic.Quotient.trans_assoc, _root_.Path.Homotopic.Quotient.trans_symm,
    _root_.Path.Homotopic.Quotient.refl_trans]

/-- `Path.Homotopic.Quotient.map` distributes over `Path.Homotopic.Quotient.trans`. -/
theorem quotient_map_trans (f : C(Y, Z)) {a b c : Y} (p : _root_.Path.Homotopic.Quotient a b)
    (q : _root_.Path.Homotopic.Quotient b c) : (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using _root_.Path.Homotopic.Quotient.ind with | mk p =>
  induction q using _root_.Path.Homotopic.Quotient.ind with | mk q =>
  rw [← _root_.Path.Homotopic.Quotient.mk_trans, ← _root_.Path.Homotopic.Quotient.mk_map,
    ← _root_.Path.Homotopic.Quotient.mk_map, ← _root_.Path.Homotopic.Quotient.mk_map,
    ← _root_.Path.Homotopic.Quotient.mk_trans, _root_.Path.map_trans]

/-- **Path-conjugation transport of Spanier subgroups.** Conjugating any `μ ∈ spanierSubgroup 𝒰 x`
along a path `γ : Path x' x` lands in `spanierSubgroup 𝒰 x'`. -/
theorem fromPath_conj_mem_spanierSubgroup {𝒰 : Set (Set Y)} {x x' : Y} (γ : _root_.Path x' x)
    {μ : _root_.FundamentalGroup Y x} (hμ : μ ∈ spanierSubgroup 𝒰 x) :
    _root_.FundamentalGroup.fromPath ((_root_.Path.Homotopic.Quotient.mk γ).trans
        (μ.toPath.trans (_root_.Path.Homotopic.Quotient.mk γ.symm))) ∈
      spanierSubgroup 𝒰 x' := by
  induction hμ using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨z, u, v, U, hU, hv, rfl⟩
    have heq : (_root_.Path.Homotopic.Quotient.mk γ).trans
        ((_root_.Path.Homotopic.Quotient.mk ((u.trans v).trans u.symm)).trans
          (_root_.Path.Homotopic.Quotient.mk γ.symm)) =
        _root_.Path.Homotopic.Quotient.mk (((γ.trans u).trans v).trans (γ.trans u).symm) := by
      simp [_root_.Path.trans_symm, _root_.Path.Homotopic.Quotient.trans_assoc]
    change _root_.FundamentalGroup.fromPath
      ((_root_.Path.Homotopic.Quotient.mk γ).trans
        ((_root_.Path.Homotopic.Quotient.mk ((u.trans v).trans u.symm)).trans
          (_root_.Path.Homotopic.Quotient.mk γ.symm))) ∈ spanierSubgroup 𝒰 x'
    rw [heq]; exact fromPath_lasso_mem_spanierSubgroup (γ.trans u) v hU hv
  | one =>
    have heq : (_root_.Path.Homotopic.Quotient.mk γ).trans
        (((1 : _root_.FundamentalGroup Y x).toPath).trans
          (_root_.Path.Homotopic.Quotient.mk γ.symm)) =
        _root_.Path.Homotopic.Quotient.refl x' := by
      change (_root_.Path.Homotopic.Quotient.mk γ).trans
        ((_root_.Path.Homotopic.Quotient.refl x).trans
          (_root_.Path.Homotopic.Quotient.mk γ).symm) = _
      simp
    rw [heq]; exact (spanierSubgroup 𝒰 x').one_mem
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    have heq : (_root_.Path.Homotopic.Quotient.mk γ).trans
        (((g₁ * g₂).toPath).trans (_root_.Path.Homotopic.Quotient.mk γ.symm)) =
        ((_root_.Path.Homotopic.Quotient.mk γ).trans
          (g₂.toPath.trans (_root_.Path.Homotopic.Quotient.mk γ.symm))).trans
        ((_root_.Path.Homotopic.Quotient.mk γ).trans
          (g₁.toPath.trans (_root_.Path.Homotopic.Quotient.mk γ.symm))) := by
      change (_root_.Path.Homotopic.Quotient.mk γ).trans
        ((g₂.toPath.trans g₁.toPath).trans (_root_.Path.Homotopic.Quotient.mk γ.symm)) = _
      simp [_root_.Path.Homotopic.Quotient.trans_assoc, quotient_symm_trans_cancel_left]
    rw [heq]; exact (spanierSubgroup 𝒰 x').mul_mem ih₁ ih₂
  | inv g _ ih =>
    have heq : (_root_.Path.Homotopic.Quotient.mk γ).trans
        (((g⁻¹).toPath).trans (_root_.Path.Homotopic.Quotient.mk γ.symm)) =
        ((_root_.Path.Homotopic.Quotient.mk γ).trans
          (g.toPath.trans (_root_.Path.Homotopic.Quotient.mk γ.symm))).symm := by
      change (_root_.Path.Homotopic.Quotient.mk γ).trans
        (g.toPath.symm.trans (_root_.Path.Homotopic.Quotient.mk γ.symm)) = _
      simp [quotient_symm_trans, quotient_symm_symm, _root_.Path.Homotopic.Quotient.trans_assoc]
    rw [heq]; exact (spanierSubgroup 𝒰 x').inv_mem ih

/-- Path-conjugation transport of `spanierSubgroup` along `p : Path.Homotopic.Quotient x' x`. -/
theorem fromPath_conj_quotient_mem_spanierSubgroup {𝒰 : Set (Set Y)} {x x' : Y}
    (p : _root_.Path.Homotopic.Quotient x' x) {μ : _root_.FundamentalGroup Y x}
    (hμ : μ ∈ spanierSubgroup 𝒰 x) :
    _root_.FundamentalGroup.fromPath (p.trans (μ.toPath.trans p.symm)) ∈
      spanierSubgroup 𝒰 x' := by
  induction p using _root_.Path.Homotopic.Quotient.ind with | mk γ =>
  exact fromPath_conj_mem_spanierSubgroup γ hμ

/-- The Spanier subgroup `spanierSubgroup 𝒰 x` is normal in `FundamentalGroup Y x`. -/
instance normal_spanierSubgroup (𝒰 : Set (Set Y)) (x : Y) : (spanierSubgroup 𝒰 x).Normal where
  conj_mem _ hμ g := by
    simpa [_root_.FundamentalGroup.mul_def, _root_.FundamentalGroup.inv_def, quotient_symm_symm,
      _root_.Path.Homotopic.Quotient.trans_assoc] using
      fromPath_conj_quotient_mem_spanierSubgroup g.toPath.symm hμ

/-- Conjugation along `γ : Path x' x` restricts to an isomorphism of Spanier subgroups. -/
@[expose] def spanierSubgroupMulEquivOfPath (𝒰 : Set (Set Y)) {x' x : Y} (γ : _root_.Path x' x) :
    spanierSubgroup 𝒰 x' ≃* spanierSubgroup 𝒰 x where
  toFun μ' := ⟨_root_.FundamentalGroup.fundamentalGroupMulEquivOfPath γ μ'.val, by
    have heq : _root_.FundamentalGroup.fundamentalGroupMulEquivOfPath γ μ'.val =
        _root_.FundamentalGroup.fromPath ((_root_.Path.Homotopic.Quotient.mk γ.symm).trans
          (μ'.val.toPath.trans (_root_.Path.Homotopic.Quotient.mk γ.symm.symm))) := by
      ext
      simp only [_root_.FundamentalGroup.fundamentalGroupMulEquivOfPath,
        _root_.CategoryTheory.Iso.conj_apply_asHom]
      erw [_root_.CategoryTheory.Groupoid.isoEquivHom_symm_apply_inv,
        _root_.CategoryTheory.Groupoid.isoEquivHom_symm_apply_hom]
      change (_root_.Path.Homotopic.Quotient.mk γ.symm).trans
        (μ'.val.toPath.trans (_root_.Path.Homotopic.Quotient.mk γ)) = _
      rw [_root_.Path.symm_symm]
    rw [heq]; exact fromPath_conj_mem_spanierSubgroup γ.symm μ'.property⟩
  invFun μ := ⟨(_root_.FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm μ.val, by
    have heq : (_root_.FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm μ.val =
        _root_.FundamentalGroup.fromPath ((_root_.Path.Homotopic.Quotient.mk γ).trans
          (μ.val.toPath.trans (_root_.Path.Homotopic.Quotient.mk γ.symm))) := by
      ext
      simp only [_root_.FundamentalGroup.fundamentalGroupMulEquivOfPath,
        _root_.CategoryTheory.Iso.conj_symm_apply_asHom]
      erw [_root_.CategoryTheory.Groupoid.isoEquivHom_symm_apply_inv,
        _root_.CategoryTheory.Groupoid.isoEquivHom_symm_apply_hom]; rfl
    rw [heq]; exact fromPath_conj_mem_spanierSubgroup γ μ.property⟩
  left_inv μ' :=
    Subtype.ext ((_root_.FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm_apply_apply μ'.val)
  right_inv μ :=
    Subtype.ext ((_root_.FundamentalGroup.fundamentalGroupMulEquivOfPath γ).apply_symm_apply μ.val)
  map_mul' μ₁ μ₂ :=
    Subtype.ext (map_mul (_root_.FundamentalGroup.fundamentalGroupMulEquivOfPath γ) μ₁.val μ₂.val)

/-- Underlying action of `spanierSubgroupMulEquivOfPath`. -/
@[simp] theorem coe_spanierSubgroupMulEquivOfPath_apply (𝒰 : Set (Set Y)) {x' x : Y}
    (γ : _root_.Path x' x) (μ' : spanierSubgroup 𝒰 x') :
    (spanierSubgroupMulEquivOfPath 𝒰 γ μ' : _root_.FundamentalGroup Y x) =
      _root_.FundamentalGroup.fundamentalGroupMulEquivOfPath γ μ'.val := rfl

/-- Underlying action of `(spanierSubgroupMulEquivOfPath 𝒰 γ).symm`. -/
@[simp] theorem coe_spanierSubgroupMulEquivOfPath_symm_apply (𝒰 : Set (Set Y)) {x' x : Y}
    (γ : _root_.Path x' x) (μ : spanierSubgroup 𝒰 x) :
    ((spanierSubgroupMulEquivOfPath 𝒰 γ).symm μ : _root_.FundamentalGroup Y x') =
      (_root_.FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm μ.val := rfl

/-- **Cover-refinement monotonicity of Spanier subgroups.** -/
theorem spanierSubgroup_mono {𝒰 𝒰' : Set (Set Y)} (href : ∀ U' ∈ 𝒰', ∃ U ∈ 𝒰, U' ⊆ U)
    (x : Y) : spanierSubgroup 𝒰' x ≤ spanierSubgroup 𝒰 x :=
  Subgroup.closure_mono fun _ ⟨z, u, v, U', hU', hv, hg⟩ ↦
    let ⟨U, hU, hsub⟩ := href U' hU'
    ⟨z, u, v, U, hU, hv.trans hsub, hg⟩

/-- **Functorial pushforward of Spanier subgroups** along `f : C(Y, Z)`. -/
theorem map_mem_spanierSubgroup (f : C(Y, Z)) {𝒰_Z : Set (Set Z)} {x : Y}
    {μ : _root_.FundamentalGroup Y x} (hμ : μ ∈ spanierSubgroup {f ⁻¹' U | U ∈ 𝒰_Z} x) :
    _root_.FundamentalGroup.map f x μ ∈ spanierSubgroup 𝒰_Z (f x) := by
  suffices hle : spanierSubgroup {f ⁻¹' U | U ∈ 𝒰_Z} x ≤
      (spanierSubgroup 𝒰_Z (f x)).comap (_root_.FundamentalGroup.map f x) from hle hμ
  rw [spanierSubgroup_def, Subgroup.closure_le]
  rintro g ⟨z, u, v, _, ⟨U, hU, rfl⟩, hv, rfl⟩
  change _root_.FundamentalGroup.map f x _ ∈ spanierSubgroup 𝒰_Z (f x)
  have heq : _root_.FundamentalGroup.map f x
      (_root_.FundamentalGroup.fromPath ⟦(u.trans v).trans u.symm⟧) =
      _root_.FundamentalGroup.fromPath
        ⟦((u.map f.continuous).trans (v.map f.continuous)).trans (u.map f.continuous).symm⟧ := by
    ext
    change (_root_.Path.Homotopic.Quotient.mk ((u.trans v).trans u.symm)).map f =
      _root_.Path.Homotopic.Quotient.mk
        (((u.map f.continuous).trans (v.map f.continuous)).trans (u.map f.continuous).symm)
    rw [← _root_.Path.Homotopic.Quotient.mk_map]
    simp [_root_.Path.map_trans, _root_.Path.map_symm]
  rw [heq]
  exact fromPath_lasso_mem_spanierSubgroup (u.map f.continuous) (v.map f.continuous) hU
    fun _ ⟨t, ht⟩ ↦ ht ▸ hv ⟨t, rfl⟩

private theorem quotient_map_trans_evalAt {f₀ f₁ : C(Y, Z)} (K : f₀.Homotopy f₁) {x y : Y}
    (q : _root_.Path.Homotopic.Quotient x y) :
    (q.map f₀).trans (_root_.Path.Homotopic.Quotient.mk (K.evalAt y)) =
      (_root_.Path.Homotopic.Quotient.mk (K.evalAt x)).trans (q.map f₁) := by
  induction q using _root_.Path.Homotopic.Quotient.ind with | mk γ =>
  change (_root_.Path.Homotopic.Quotient.mk (γ.map f₀.continuous)).trans
      (_root_.Path.Homotopic.Quotient.mk (K.evalAt y)) =
    (_root_.Path.Homotopic.Quotient.mk (K.evalAt x)).trans
      (_root_.Path.Homotopic.Quotient.mk (γ.map f₁.continuous))
  rw [← _root_.Path.Homotopic.Quotient.mk_trans, ← _root_.Path.Homotopic.Quotient.mk_trans,
    _root_.Path.Homotopic.Quotient.eq]
  exact _root_.Path.Homotopic.map_trans_evalAt K γ

private theorem quotient_map_eq_evalAt_conj {f₀ f₁ : C(Y, Z)} (K : f₀.Homotopy f₁) {x y : Y}
    (q : _root_.Path.Homotopic.Quotient x y) :
    q.map f₀ = (_root_.Path.Homotopic.Quotient.mk (K.evalAt x)).trans
      ((q.map f₁).trans (_root_.Path.Homotopic.Quotient.mk (K.evalAt y).symm)) := by
  calc q.map f₀
    _ = ((q.map f₀).trans (_root_.Path.Homotopic.Quotient.mk (K.evalAt y))).trans
          (_root_.Path.Homotopic.Quotient.mk (K.evalAt y)).symm := by
          rw [_root_.Path.Homotopic.Quotient.trans_assoc,
            _root_.Path.Homotopic.Quotient.trans_symm, _root_.Path.Homotopic.Quotient.trans_refl]
    _ = (_root_.Path.Homotopic.Quotient.mk (K.evalAt x)).trans
          ((q.map f₁).trans (_root_.Path.Homotopic.Quotient.mk (K.evalAt y).symm)) := by
          rw [quotient_map_trans_evalAt K q, _root_.Path.Homotopic.Quotient.mk_symm,
            _root_.Path.Homotopic.Quotient.trans_assoc]

private theorem quotient_map_eq_evalAt_conj_right {f₀ f₁ : C(Y, Z)} (K : f₀.Homotopy f₁) {x y : Y}
    (q : _root_.Path.Homotopic.Quotient x y) :
    q.map f₁ = (_root_.Path.Homotopic.Quotient.mk (K.evalAt x).symm).trans
      ((q.map f₀).trans (_root_.Path.Homotopic.Quotient.mk (K.evalAt y))) := by
  calc q.map f₁
    _ = ((_root_.Path.Homotopic.Quotient.mk (K.evalAt x)).symm.trans
          (_root_.Path.Homotopic.Quotient.mk (K.evalAt x))).trans (q.map f₁) := by simp
    _ = (_root_.Path.Homotopic.Quotient.mk (K.evalAt x).symm).trans
          ((_root_.Path.Homotopic.Quotient.mk (K.evalAt x)).trans (q.map f₁)) := by
          rw [_root_.Path.Homotopic.Quotient.mk_symm, _root_.Path.Homotopic.Quotient.trans_assoc]
    _ = (_root_.Path.Homotopic.Quotient.mk (K.evalAt x).symm).trans
          ((q.map f₀).trans (_root_.Path.Homotopic.Quotient.mk (K.evalAt y))) := by
          rw [quotient_map_trans_evalAt K q]

/-- **Homotopy slice transport of Spanier subgroups.** For continuous `H : C(unitInterval × Y, Z)`
and `s : unitInterval`, `(H_s)_*` maps the Spanier subgroup for `homotopySliceCover H 𝒰_Z` into
`spanierSubgroup 𝒰_Z (H (s, x))`. -/
theorem map_homotopy_mem_spanierSubgroup (H : C(unitInterval × Y, Z)) {𝒰_Z : Set (Set Z)}
    (s : unitInterval) {x : Y} {μ : _root_.FundamentalGroup Y x}
    (hμ : μ ∈ spanierSubgroup
      {U' : Set Y | IsOpen U' ∧
        ∃ U ∈ 𝒰_Z, ∃ s₀ : unitInterval, (Set.singleton s₀ ×ˢ U') ⊆ H ⁻¹' U} x) :
    (_root_.FundamentalGroup.map (H.comp (ContinuousMap.Prod.mk s)) x) μ ∈
      spanierSubgroup 𝒰_Z (H (s, x)) := by
  suffices hle : spanierSubgroup (FundamentalGroupoid.homotopySliceCover H 𝒰_Z) x ≤
      (spanierSubgroup 𝒰_Z (H (s, x))).comap
        (_root_.FundamentalGroup.map (H.comp (ContinuousMap.Prod.mk s)) x) from hle hμ
  rw [spanierSubgroup_def, Subgroup.closure_le]
  rintro g ⟨z, u, v, U', ⟨-, U, hU, s₀, hs₀U⟩, hv, rfl⟩
  let f₀ : C(Y, Z) := H.comp (ContinuousMap.Prod.mk s₀)
  let fs : C(Y, Z) := H.comp (ContinuousMap.Prod.mk s)
  let σ : _root_.Path s₀ s :=
    { toFun := fun τ ↦ ⟨(1 - (τ : ℝ)) * s₀ + (τ : ℝ) * s,
        (convex_Icc (0 : ℝ) 1) s₀.property s.property (sub_nonneg.mpr τ.property.2) τ.property.1
            (sub_add_cancel 1 _)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let K : f₀.Homotopy fs :=
    { toFun := fun q ↦ H (σ q.1, q.2)
      continuous_toFun :=
        H.continuous.comp ((σ.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun y ↦ by simp [f₀, σ]
      map_one_left := fun y ↦ by simp [fs, σ] }
  let p : _root_.Path (f₀ z) (fs z) := K.evalAt z
  have hv_eq : _root_.Path.Homotopic.Quotient.mk (v.map fs.continuous) =
      (_root_.Path.Homotopic.Quotient.mk p.symm).trans
        ((_root_.Path.Homotopic.Quotient.mk (v.map f₀.continuous)).trans
          (_root_.Path.Homotopic.Quotient.mk p)) := by
    have h := quotient_map_eq_evalAt_conj_right K (_root_.Path.Homotopic.Quotient.mk v)
    rwa [← _root_.Path.Homotopic.Quotient.mk_map, ← _root_.Path.Homotopic.Quotient.mk_map] at h
  let w : _root_.Path (fs x) (f₀ z) := (u.map fs.continuous).trans p.symm
  let v₀ : _root_.Path (f₀ z) (f₀ z) := v.map f₀.continuous
  have himg : _root_.FundamentalGroup.map fs x
      (_root_.FundamentalGroup.fromPath ⟦(u.trans v).trans u.symm⟧) =
      _root_.FundamentalGroup.fromPath ⟦(w.trans v₀).trans w.symm⟧ := by
    ext
    change (_root_.Path.Homotopic.Quotient.mk ((u.trans v).trans u.symm)).map fs =
      _root_.Path.Homotopic.Quotient.mk ((w.trans v₀).trans w.symm)
    rw [← _root_.Path.Homotopic.Quotient.mk_map]
    simp only [w, v₀, _root_.Path.map_trans, _root_.Path.map_symm, _root_.Path.trans_symm,
      _root_.Path.symm_symm, _root_.Path.Homotopic.Quotient.mk_trans, hv_eq,
      _root_.Path.Homotopic.Quotient.trans_assoc]
  change _root_.FundamentalGroup.map fs x _ ∈ spanierSubgroup 𝒰_Z (fs x)
  rw [himg]
  exact fromPath_lasso_mem_spanierSubgroup w v₀ hU fun _ ⟨t, ht⟩ ↦ ht ▸ hs₀U ⟨rfl, hv ⟨t, rfl⟩⟩

/-- If every member `U ∈ 𝒰` is simply connected, `spanierSubgroup 𝒰 x = ⊥`. -/
theorem spanierSubgroup_eq_bot_of_isSimplyConnected {𝒰 : Set (Set Y)}
    (h𝒰 : ∀ U ∈ 𝒰, IsSimplyConnected U) (x : Y) : spanierSubgroup 𝒰 x = ⊥ := by
  rw [spanierSubgroup_def, Subgroup.closure_eq_bot_iff]
  rintro g ⟨z, u, v, U, hU, hv, rfl⟩
  obtain ⟨-, hloop⟩ := isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp (h𝒰 U hU)
  obtain ⟨F, -⟩ := hloop z v fun t ↦ hv ⟨t, rfl⟩
  have hv_refl : _root_.Path.Homotopic.Quotient.mk v = _root_.Path.Homotopic.Quotient.refl z :=
    Quotient.sound ⟨F⟩
  change _root_.FundamentalGroup.fromPath ⟦(u.trans v).trans u.symm⟧ = 1
  ext
  change _root_.Path.Homotopic.Quotient.mk ((u.trans v).trans u.symm) =
    _root_.Path.Homotopic.Quotient.refl x
  rw [_root_.Path.Homotopic.Quotient.mk_trans, _root_.Path.Homotopic.Quotient.mk_trans, hv_refl,
    _root_.Path.Homotopic.Quotient.mk_symm, _root_.Path.Homotopic.Quotient.trans_refl,
    _root_.Path.Homotopic.Quotient.trans_symm]

/-- Concrete witness on `ℝ`: `spanierSubgroup {Set.univ} (0 : ℝ) = ⊥`. -/
@[simp]
theorem spanierSubgroup_singleton_univ_real_eq_bot :
    spanierSubgroup ({Set.univ} : Set (Set ℝ)) (0 : ℝ) = ⊥ :=
  spanierSubgroup_eq_bot_of_isSimplyConnected
    (by rintro U (rfl : U = Set.univ)
        exact (_root_.Homeomorph.Set.univ ℝ).toHomotopyEquiv.simplyConnectedSpace) 0

end SpanierSubgroup

end FundamentalGroup

/-! ### The Lasso groupoid and the Lasso topology on total arrows -/

namespace FundamentalGroupoid

/-- Wrapper around `Y` carrying the fundamental groupoid structure equipped with the object topology
of `Y` and the Lasso topology on `Quiver.Total (Lasso Y)`. -/
@[ext]
structure Lasso (Y : Type u) where
  /-- Construct an object of `Lasso Y` from a point of `Y`. -/
  mk ::
  /-- Underlying point in `Y`. -/
  as : Y

namespace Lasso

section Groupoid

variable {Y : Type u}

instance [Inhabited Y] : Inhabited (Lasso Y) := ⟨⟨default⟩⟩

instance [Subsingleton Y] : Subsingleton (Lasso Y) :=
  ⟨fun a b ↦ Lasso.ext (Subsingleton.elim a.as b.as)⟩

section WithTopology

variable [TopologicalSpace Y]

/-- Groupoid structure on `Lasso Y` whose morphisms are path-homotopy classes in `Y`. -/
instance instGroupoid : Groupoid (Lasso Y) where
  Hom a b := _root_.Path.Homotopic.Quotient a.as b.as
  id a := ⟦_root_.Path.refl a.as⟧
  comp := _root_.Path.Homotopic.Quotient.trans
  id_comp := by rintro _ _ ⟨f⟩; exact Quotient.sound ⟨_root_.Path.Homotopy.reflTrans f⟩
  comp_id := by rintro _ _ ⟨f⟩; exact Quotient.sound ⟨_root_.Path.Homotopy.transRefl f⟩
  assoc := by
    rintro _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact Quotient.sound ⟨_root_.Path.Homotopy.transAssoc f g h⟩
  inv := _root_.Path.Homotopic.Quotient.symm
  inv_comp := by rintro _ _ ⟨f⟩; exact Quotient.sound ⟨(_root_.Path.Homotopy.reflSymmTrans f).symm⟩
  comp_inv := by rintro _ _ ⟨f⟩; exact Quotient.sound ⟨(_root_.Path.Homotopy.reflTransSymm f).symm⟩

/-- Identity morphism in `Lasso Y` as the constant path class. -/
theorem id_eq (a : Lasso Y) : (𝟙 a : a ⟶ a) = _root_.Path.Homotopic.Quotient.refl a.as := rfl

/-- Composition in `Lasso Y` is `Path.Homotopic.Quotient.trans`. -/
theorem comp_eq {a b c : Lasso Y} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g) = f.trans g := rfl

/-- Categorical inverse in `Lasso Y` agrees with `Path.Homotopic.Quotient.symm`. -/
theorem inv_eq_symm {a b : Lasso Y} (f : a ⟶ b) : _root_.CategoryTheory.inv f = f.symm :=
  (_root_.CategoryTheory.Groupoid.inv_eq_inv f).symm

variable (Y) in
/-- Canonical comparison functor `Lasso Y ⥤ FundamentalGroupoid Y`. -/
@[expose, simps] def toFundamentalGroupoid : Lasso Y ⥤ _root_.FundamentalGroupoid Y where
  obj a := ⟨a.as⟩
  map f := f

variable (Y) in
/-- Canonical inverse functor `FundamentalGroupoid Y ⥤ Lasso Y`. -/
@[expose, simps] def ofFundamentalGroupoid : _root_.FundamentalGroupoid Y ⥤ Lasso Y where
  obj a := ⟨a.as⟩
  map f := f

variable (Y) in
/-- Categorical equivalence `Lasso Y ≌ FundamentalGroupoid Y`. -/
@[expose] def equivFundamentalGroupoid : Lasso Y ≌ _root_.FundamentalGroupoid Y where
  functor := toFundamentalGroupoid Y
  inverse := ofFundamentalGroupoid Y
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := Category.comp_id _

variable (Y) in
/-- Canonical isomorphism `Grpd.of (Lasso Y) ≅ Grpd.of (FundamentalGroupoid Y)` in `Grpd`. -/
@[expose] def grpdIso :
    _root_.CategoryTheory.Grpd.of (Lasso Y) ≅
      _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid Y) where
  hom := toFundamentalGroupoid Y
  inv := ofFundamentalGroupoid Y

/-- Construct a total arrow in `Quiver.Total (Lasso Y)` from a path `γ : Path x y`. -/
@[expose] def mkTotal {x y : Y} (γ : _root_.Path x y) : Quiver.Total (Lasso Y) :=
  ⟨⟨x⟩, ⟨y⟩, _root_.Path.Homotopic.Quotient.mk γ⟩

/-- Defining formula for `Lasso.mkTotal`. -/
theorem mkTotal_def {x y : Y} (γ : _root_.Path x y) :
    mkTotal γ = ⟨⟨x⟩, ⟨y⟩, _root_.Path.Homotopic.Quotient.mk γ⟩ := rfl

/-- Source of `Lasso.mkTotal γ`. -/
@[simp, grind =] theorem mkTotal_left {x y : Y} (γ : _root_.Path x y) :
    (mkTotal γ).left = ⟨x⟩ := rfl

/-- Target of `Lasso.mkTotal γ`. -/
@[simp, grind =] theorem mkTotal_right {x y : Y} (γ : _root_.Path x y) :
    (mkTotal γ).right = ⟨y⟩ := rfl

/-- Underlying morphism of `Lasso.mkTotal γ`. -/
@[simp, grind =]
theorem mkTotal_hom {x y : Y} (γ : _root_.Path x y) :
    (mkTotal γ).hom = _root_.Path.Homotopic.Quotient.mk γ := rfl

/-- Construct a total arrow in `Quiver.Total (Lasso Y)` from `q : Path.Homotopic.Quotient x y`. -/
@[expose] def ofQuotient {x y : Y} (q : _root_.Path.Homotopic.Quotient x y) :
    Quiver.Total (Lasso Y) :=
  ⟨⟨x⟩, ⟨y⟩, q⟩

/-- Defining formula for `Lasso.ofQuotient`. -/
theorem ofQuotient_def {x y : Y} (q : _root_.Path.Homotopic.Quotient x y) :
    ofQuotient q = ⟨⟨x⟩, ⟨y⟩, q⟩ := rfl

/-- Source of `Lasso.ofQuotient q`. -/
@[simp, grind =]
theorem ofQuotient_left {x y : Y} (q : _root_.Path.Homotopic.Quotient x y) :
    (ofQuotient q).left = ⟨x⟩ := rfl

/-- Target of `Lasso.ofQuotient q`. -/
@[simp, grind =]
theorem ofQuotient_right {x y : Y} (q : _root_.Path.Homotopic.Quotient x y) :
    (ofQuotient q).right = ⟨y⟩ := rfl

/-- Underlying morphism of `Lasso.ofQuotient q`. -/
@[simp, grind =]
theorem ofQuotient_hom {x y : Y} (q : _root_.Path.Homotopic.Quotient x y) :
    (ofQuotient q).hom = q := rfl

/-- `Lasso.ofQuotient` applied to `Path.Homotopic.Quotient.mk γ` is `Lasso.mkTotal γ`. -/
@[simp, grind =]
theorem ofQuotient_mk {x y : Y} (γ : _root_.Path x y) :
    ofQuotient (_root_.Path.Homotopic.Quotient.mk γ) = mkTotal γ := rfl

/-- Object topology on `Lasso Y`, induced from `Y` along `Lasso.as`. -/
instance instTopologicalSpaceObj : TopologicalSpace (Lasso Y) :=
  TopologicalSpace.induced Lasso.as inferInstance

variable (Y) in
/-- Canonical homeomorphism `Lasso Y ≃ₜ Y` between the object space of `Lasso Y` and `Y`. -/
@[expose] def objectHomeomorph : Lasso Y ≃ₜ Y where
  toFun := Lasso.as
  invFun := Lasso.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Evaluation of `Lasso.objectHomeomorph` on `a : Lasso Y`. -/
@[simp, grind =] theorem objectHomeomorph_apply (a : Lasso Y) : objectHomeomorph Y a = a.as := rfl

/-- Evaluation of `(Lasso.objectHomeomorph Y).symm` on `y : Y`. -/
@[simp, grind =]
theorem objectHomeomorph_symm_apply (y : Y) : (objectHomeomorph Y).symm y = ⟨y⟩ := rfl

/-! ### Lasso basic sets and topological basis -/

/-- The Lasso basic set `N(a, 𝒰, V, W)` centered at `a : Quiver.Total (Lasso Y)`, consisting of
arrows `b` factoring as `⟦γ⟧ ≫ μ ≫ a.hom ≫ μ' ≫ ⟦δ⟧` for paths `γ` in `V`, `δ` in `W`, and Spanier
elements `μ ∈ π₁(𝒰, a.left.as)`, `μ' ∈ π₁(𝒰, a.right.as)`. -/
@[expose] def basicSet (a : Quiver.Total (Lasso Y)) (𝒰 : Set (Set Y)) (V W : Set Y) :
    Set (Quiver.Total (Lasso Y)) :=
  {b | ∃ (γ : _root_.Path b.left.as a.left.as) (μ : _root_.FundamentalGroup Y a.left.as)
    (μ' : _root_.FundamentalGroup Y a.right.as) (δ : _root_.Path a.right.as b.right.as),
    Set.range γ ⊆ V ∧ μ ∈ FundamentalGroup.spanierSubgroup 𝒰 a.left.as ∧
    μ' ∈ FundamentalGroup.spanierSubgroup 𝒰 a.right.as ∧ Set.range δ ⊆ W ∧
    b.hom = (_root_.Path.Homotopic.Quotient.mk γ).trans
      (μ.toPath.trans (a.hom.trans (μ'.toPath.trans (_root_.Path.Homotopic.Quotient.mk δ))))}

/-- Defining formula for `Lasso.basicSet`. -/
theorem basicSet_def (a : Quiver.Total (Lasso Y)) (𝒰 : Set (Set Y)) (V W : Set Y) :
    basicSet a 𝒰 V W =
      {b | ∃ (γ : _root_.Path b.left.as a.left.as) (μ : _root_.FundamentalGroup Y a.left.as)
        (μ' : _root_.FundamentalGroup Y a.right.as) (δ : _root_.Path a.right.as b.right.as),
        Set.range γ ⊆ V ∧ μ ∈ FundamentalGroup.spanierSubgroup 𝒰 a.left.as ∧
        μ' ∈ FundamentalGroup.spanierSubgroup 𝒰 a.right.as ∧ Set.range δ ⊆ W ∧
        b.hom = (_root_.Path.Homotopic.Quotient.mk γ).trans
          (μ.toPath.trans (a.hom.trans
            (μ'.toPath.trans (_root_.Path.Homotopic.Quotient.mk δ))))} := rfl

/-- Membership characterization for `Lasso.basicSet`. -/
@[grind =]
theorem mem_basicSet_iff {a b : Quiver.Total (Lasso Y)} {𝒰 : Set (Set Y)} {V W : Set Y} :
    b ∈ basicSet a 𝒰 V W ↔
      ∃ (γ : _root_.Path b.left.as a.left.as) (μ : _root_.FundamentalGroup Y a.left.as)
        (μ' : _root_.FundamentalGroup Y a.right.as) (δ : _root_.Path a.right.as b.right.as),
        Set.range γ ⊆ V ∧ μ ∈ FundamentalGroup.spanierSubgroup 𝒰 a.left.as ∧
        μ' ∈ FundamentalGroup.spanierSubgroup 𝒰 a.right.as ∧ Set.range δ ⊆ W ∧
        b.hom = (_root_.Path.Homotopic.Quotient.mk γ).trans
          (μ.toPath.trans (a.hom.trans
            (μ'.toPath.trans (_root_.Path.Homotopic.Quotient.mk δ)))) :=
  Iff.rfl

/-- Convenience introduction lemma: if `β` is path-homotopic to `γ.trans (α.trans δ)` with
`Set.range γ ⊆ V` and `Set.range δ ⊆ W`, then `mkTotal β ∈ basicSet (mkTotal α) 𝒰 V W`. -/
theorem mkTotal_mem_basicSet_of_homotopic {x y x' y' : Y} {α : _root_.Path x y}
    {β : _root_.Path x' y'} {γ : _root_.Path x' x} {δ : _root_.Path y y'} {𝒰 : Set (Set Y)}
    {V W : Set Y} (hγ : Set.range γ ⊆ V) (hδ : Set.range δ ⊆ W)
    (hβ : β.Homotopic (γ.trans (α.trans δ))) :
    mkTotal β ∈ basicSet (mkTotal α) 𝒰 V W := by
  refine ⟨γ, 1, 1, δ, hγ, (FundamentalGroup.spanierSubgroup 𝒰 x).one_mem,
    (FundamentalGroup.spanierSubgroup 𝒰 y).one_mem, hδ, ?_⟩
  have hq : _root_.Path.Homotopic.Quotient.mk β =
      (_root_.Path.Homotopic.Quotient.mk γ).trans
        ((_root_.Path.Homotopic.Quotient.mk α).trans (_root_.Path.Homotopic.Quotient.mk δ)) := by
    rwa [← _root_.Path.Homotopic.Quotient.mk_trans, ← _root_.Path.Homotopic.Quotient.mk_trans,
      _root_.Path.Homotopic.Quotient.eq]
  change _root_.Path.Homotopic.Quotient.mk β =
    (_root_.Path.Homotopic.Quotient.mk γ).trans ((_root_.Path.Homotopic.Quotient.refl x).trans
      ((_root_.Path.Homotopic.Quotient.mk α).trans
        ((_root_.Path.Homotopic.Quotient.refl y).trans (_root_.Path.Homotopic.Quotient.mk δ))))
  simpa using hq

/-- Every arrow `b ∈ basicSet a 𝒰 V W` has source point `b.left.as ∈ V`. -/
theorem left_mem_of_mem_basicSet {a b : Quiver.Total (Lasso Y)} {𝒰 : Set (Set Y)} {V W : Set Y}
    (hb : b ∈ basicSet a 𝒰 V W) : b.left.as ∈ V :=
  let ⟨γ, _, _, _, hγ, _, _, _, _⟩ := hb
  hγ ⟨0, γ.source⟩

/-- Every arrow `b ∈ basicSet a 𝒰 V W` has target point `b.right.as ∈ W`. -/
theorem right_mem_of_mem_basicSet {a b : Quiver.Total (Lasso Y)} {𝒰 : Set (Set Y)} {V W : Set Y}
    (hb : b ∈ basicSet a 𝒰 V W) : b.right.as ∈ W :=
  let ⟨_, _, _, δ, _, _, _, hδ, _⟩ := hb
  hδ ⟨1, δ.target⟩

/-- Reflexivity of `Lasso.basicSet`: `a ∈ basicSet a 𝒰 V W` when `a.left.as ∈ V` and
`a.right.as ∈ W`. -/
theorem self_mem_basicSet (a : Quiver.Total (Lasso Y)) (𝒰 : Set (Set Y)) {V W : Set Y}
    (hV : a.left.as ∈ V) (hW : a.right.as ∈ W) : a ∈ basicSet a 𝒰 V W := by
  refine ⟨_root_.Path.refl a.left.as, 1, 1, _root_.Path.refl a.right.as,
    by rintro _ ⟨_, rfl⟩; exact hV, (FundamentalGroup.spanierSubgroup 𝒰 a.left.as).one_mem,
    (FundamentalGroup.spanierSubgroup 𝒰 a.right.as).one_mem, by rintro _ ⟨_, rfl⟩; exact hW, ?_⟩
  change a.hom =
    (_root_.Path.Homotopic.Quotient.mk (_root_.Path.refl a.left.as)).trans
      ((_root_.Path.Homotopic.Quotient.refl a.left.as).trans
        (a.hom.trans ((_root_.Path.Homotopic.Quotient.refl a.right.as).trans
          (_root_.Path.Homotopic.Quotient.mk (_root_.Path.refl a.right.as)))))
  simp

/-- Symmetry of `Lasso.basicSet`: `b ∈ basicSet a 𝒰 V W ↔ a ∈ basicSet b 𝒰 V W`. -/
theorem mem_basicSet_comm {a b : Quiver.Total (Lasso Y)} {𝒰 : Set (Set Y)} {V W : Set Y} :
    b ∈ basicSet a 𝒰 V W ↔ a ∈ basicSet b 𝒰 V W := by
  suffices ∀ {p q : Quiver.Total (Lasso Y)}, p ∈ basicSet q 𝒰 V W → q ∈ basicSet p 𝒰 V W from
    ⟨this, this⟩
  rintro p q ⟨γ, μ, μ', δ, hγ, hμ, hμ', hδ, hp⟩
  let ν : _root_.FundamentalGroup Y p.left.as :=
    _root_.FundamentalGroup.fromPath ((_root_.Path.Homotopic.Quotient.mk γ).trans
      (((μ⁻¹).toPath).trans (_root_.Path.Homotopic.Quotient.mk γ.symm)))
  let ν' : _root_.FundamentalGroup Y p.right.as :=
    _root_.FundamentalGroup.fromPath ((_root_.Path.Homotopic.Quotient.mk δ.symm).trans
      ((((μ')⁻¹).toPath).trans (_root_.Path.Homotopic.Quotient.mk δ.symm.symm)))
  refine ⟨γ.symm, ν, ν', δ.symm, (_root_.Path.symm_range γ).symm ▸ hγ,
    FundamentalGroup.fromPath_conj_mem_spanierSubgroup γ
      ((FundamentalGroup.spanierSubgroup 𝒰 q.left.as).inv_mem hμ),
    FundamentalGroup.fromPath_conj_mem_spanierSubgroup δ.symm
      ((FundamentalGroup.spanierSubgroup 𝒰 q.right.as).inv_mem hμ'),
    (_root_.Path.symm_range δ).symm ▸ hδ, ?_⟩
  change q.hom = (_root_.Path.Homotopic.Quotient.mk γ.symm).trans
    (((_root_.Path.Homotopic.Quotient.mk γ).trans
      (μ.toPath.symm.trans (_root_.Path.Homotopic.Quotient.mk γ.symm))).trans
      (p.hom.trans
        (((_root_.Path.Homotopic.Quotient.mk δ.symm).trans
          (μ'.toPath.symm.trans (_root_.Path.Homotopic.Quotient.mk δ.symm.symm))).trans
          (_root_.Path.Homotopic.Quotient.mk δ.symm))))
  rw [hp, _root_.Path.symm_symm]
  simp [_root_.Path.Homotopic.Quotient.trans_assoc,
    FundamentalGroup.quotient_symm_trans_cancel_left,
    FundamentalGroup.quotient_trans_symm_cancel_left]

/-- Transitivity of `Lasso.basicSet`. -/
theorem mem_basicSet_trans {a b c : Quiver.Total (Lasso Y)} {𝒰 : Set (Set Y)} {V W : Set Y}
    (hb : b ∈ basicSet a 𝒰 V W) (hc : c ∈ basicSet b 𝒰 V W) :
    c ∈ basicSet a 𝒰 V W := by
  obtain ⟨γ₁, μ₁, μ'₁, δ₁, hγ₁, hμ₁, hμ'₁, hδ₁, hb_eq⟩ := hb
  obtain ⟨γ₂, μ₂, μ'₂, δ₂, hγ₂, hμ₂, hμ'₂, hδ₂, hc_eq⟩ := hc
  let ν₂ : _root_.FundamentalGroup Y a.left.as :=
    _root_.FundamentalGroup.fromPath ((_root_.Path.Homotopic.Quotient.mk γ₁.symm).trans
      (μ₂.toPath.trans (_root_.Path.Homotopic.Quotient.mk γ₁.symm.symm)))
  let ν'₂ : _root_.FundamentalGroup Y a.right.as :=
    _root_.FundamentalGroup.fromPath ((_root_.Path.Homotopic.Quotient.mk δ₁).trans
      (μ'₂.toPath.trans (_root_.Path.Homotopic.Quotient.mk δ₁.symm)))
  have hν₂ := FundamentalGroup.fromPath_conj_mem_spanierSubgroup γ₁.symm hμ₂
  have hν'₂ := FundamentalGroup.fromPath_conj_mem_spanierSubgroup δ₁ hμ'₂
  refine ⟨γ₂.trans γ₁, μ₁ * ν₂, ν'₂ * μ'₁, δ₁.trans δ₂,
    by rw [_root_.Path.trans_range]; exact Set.union_subset hγ₂ hγ₁,
    (FundamentalGroup.spanierSubgroup 𝒰 a.left.as).mul_mem hμ₁ hν₂,
    (FundamentalGroup.spanierSubgroup 𝒰 a.right.as).mul_mem hν'₂ hμ'₁,
    by rw [_root_.Path.trans_range]; exact Set.union_subset hδ₁ hδ₂, ?_⟩
  change c.hom =
    (_root_.Path.Homotopic.Quotient.mk (γ₂.trans γ₁)).trans
      ((((_root_.Path.Homotopic.Quotient.mk γ₁.symm).trans
        (μ₂.toPath.trans (_root_.Path.Homotopic.Quotient.mk γ₁.symm.symm))).trans μ₁.toPath).trans
        (a.hom.trans
          ((μ'₁.toPath.trans
            ((_root_.Path.Homotopic.Quotient.mk δ₁).trans
              (μ'₂.toPath.trans (_root_.Path.Homotopic.Quotient.mk δ₁.symm)))).trans
            (_root_.Path.Homotopic.Quotient.mk (δ₁.trans δ₂)))))
  rw [hc_eq, hb_eq, _root_.Path.symm_symm]
  simp [_root_.Path.Homotopic.Quotient.mk_trans, _root_.Path.Homotopic.Quotient.trans_assoc,
    FundamentalGroup.quotient_symm_trans_cancel_left,
    FundamentalGroup.quotient_trans_symm_cancel_left]

/-- Re-centering invariance of `Lasso.basicSet`: `b ∈ basicSet a 𝒰 V W` implies
`basicSet b 𝒰 V W = basicSet a 𝒰 V W`. -/
theorem basicSet_eq_of_mem {a b : Quiver.Total (Lasso Y)} {𝒰 : Set (Set Y)} {V W : Set Y}
    (hb : b ∈ basicSet a 𝒰 V W) : basicSet b 𝒰 V W = basicSet a 𝒰 V W :=
  Set.ext fun _ ↦ ⟨mem_basicSet_trans hb, mem_basicSet_trans (mem_basicSet_comm.mp hb)⟩

/-- Monotonicity of `Lasso.basicSet` in the cover refinement and endpoint sets. -/
theorem basicSet_mono {a : Quiver.Total (Lasso Y)} {𝒰 𝒰' : Set (Set Y)} {V V' W W' : Set Y}
    (href : ∀ U' ∈ 𝒰', ∃ U ∈ 𝒰, U' ⊆ U) (hV : V' ⊆ V) (hW : W' ⊆ W) :
    basicSet a 𝒰' V' W' ⊆ basicSet a 𝒰 V W :=
  fun _ ⟨γ, μ, μ', δ, hγ, hμ, hμ', hδ, hb⟩ ↦
    ⟨γ, μ, μ', δ, hγ.trans hV, FundamentalGroup.spanierSubgroup_mono href _ hμ,
      FundamentalGroup.spanierSubgroup_mono href _ hμ', hδ.trans hW, hb⟩

variable (Y) in
/-- The Lasso topological basis on `Quiver.Total (Lasso Y)`, consisting of sets `basicSet a 𝒰 V W`
where `IsOpenCover 𝒰`, `V, W ∈ 𝒰`, `a.left.as ∈ V`, and `a.right.as ∈ W`. -/
@[expose] def basis : Set (Set (Quiver.Total (Lasso Y))) :=
  {S | ∃ (a : Quiver.Total (Lasso Y)) (𝒰 : Set (Set Y)) (V W : Set Y),
    IsOpenCover 𝒰 ∧ V ∈ 𝒰 ∧ W ∈ 𝒰 ∧ a.left.as ∈ V ∧ a.right.as ∈ W ∧ S = basicSet a 𝒰 V W}

variable (Y) in
/-- Defining formula for `Lasso.basis`. -/
theorem basis_def :
    basis Y =
      {S | ∃ (a : Quiver.Total (Lasso Y)) (𝒰 : Set (Set Y)) (V W : Set Y),
        IsOpenCover 𝒰 ∧ V ∈ 𝒰 ∧ W ∈ 𝒰 ∧ a.left.as ∈ V ∧ a.right.as ∈ W ∧
          S = basicSet a 𝒰 V W} := rfl

/-- Membership characterization for `Lasso.basis`. -/
@[grind =]
theorem mem_basis_iff {S : Set (Quiver.Total (Lasso Y))} :
    S ∈ basis Y ↔
      ∃ (a : Quiver.Total (Lasso Y)) (𝒰 : Set (Set Y)) (V W : Set Y),
        IsOpenCover 𝒰 ∧ V ∈ 𝒰 ∧ W ∈ 𝒰 ∧ a.left.as ∈ V ∧ a.right.as ∈ W ∧
          S = basicSet a 𝒰 V W := Iff.rfl

/-- Constructor lemma showing `basicSet a 𝒰 V W ∈ basis Y`. -/
theorem basicSet_mem_basis {a : Quiver.Total (Lasso Y)} {𝒰 : Set (Set Y)} {V W : Set Y}
    (h𝒰 : IsOpenCover 𝒰) (hV : V ∈ 𝒰) (hW : W ∈ 𝒰) (haV : a.left.as ∈ V)
    (haW : a.right.as ∈ W) : basicSet a 𝒰 V W ∈ basis Y :=
  ⟨a, 𝒰, V, W, h𝒰, hV, hW, haV, haW, rfl⟩

/-- The Lasso topology on `Quiver.Total (Lasso Y)`, generated by `Lasso.basis Y`. -/
instance instTopologicalSpaceTotal : TopologicalSpace (Quiver.Total (Lasso Y)) :=
  TopologicalSpace.generateFrom (basis Y)

/-- `Lasso.basis Y` is a topological basis for the Lasso topology on `Quiver.Total (Lasso Y)`. -/
theorem isTopologicalBasis_basis : TopologicalSpace.IsTopologicalBasis (basis Y) where
  exists_subset_inter := by
    rintro _ ⟨a₁, 𝒰₁, V₁, W₁, h𝒰₁, hV₁, hW₁, -, -, rfl⟩
      _ ⟨a₂, 𝒰₂, V₂, W₂, h𝒰₂, hV₂, hW₂, -, -, rfl⟩ c ⟨hc₁, hc₂⟩
    have hcV : c.left.as ∈ V₁ ∩ V₂ := ⟨left_mem_of_mem_basicSet hc₁, left_mem_of_mem_basicSet hc₂⟩
    have hcW : c.right.as ∈ W₁ ∩ W₂ :=
      ⟨right_mem_of_mem_basicSet hc₁, right_mem_of_mem_basicSet hc₂⟩
    let 𝒰 := {U₁ ∩ U₂ | (U₁ ∈ 𝒰₁) (U₂ ∈ 𝒰₂)}
    refine ⟨basicSet c 𝒰 (V₁ ∩ V₂) (W₁ ∩ W₂),
      basicSet_mem_basis (h𝒰₁.inter h𝒰₂) ⟨V₁, hV₁, V₂, hV₂, rfl⟩ ⟨W₁, hW₁, W₂, hW₂, rfl⟩
        hcV hcW, self_mem_basicSet c 𝒰 hcV hcW, fun d hd ↦ ?_⟩
    rw [← basicSet_eq_of_mem hc₁, ← basicSet_eq_of_mem hc₂]
    refine ⟨basicSet_mono ?_ Set.inter_subset_left Set.inter_subset_left hd,
      basicSet_mono ?_ Set.inter_subset_right Set.inter_subset_right hd⟩
    · rintro _ ⟨U₁, hU₁, U₂, -, rfl⟩; exact ⟨U₁, hU₁, Set.inter_subset_left⟩
    · rintro _ ⟨U₁, -, U₂, hU₂, rfl⟩; exact ⟨U₂, hU₂, Set.inter_subset_right⟩
  sUnion_eq := Set.eq_univ_iff_forall.mpr fun a ↦
    ⟨basicSet a {Set.univ} Set.univ Set.univ,
      basicSet_mem_basis (isOpenCover_singleton_univ Y) rfl rfl trivial trivial,
      self_mem_basicSet a {Set.univ} trivial trivial⟩
  eq_generateFrom := rfl

/-- Every basic set `basicSet a 𝒰 V W` in `basis Y` is open in `Quiver.Total (Lasso Y)`. -/
theorem isOpen_basicSet {a : Quiver.Total (Lasso Y)} {𝒰 : Set (Set Y)} {V W : Set Y}
    (h𝒰 : IsOpenCover 𝒰) (hV : V ∈ 𝒰) (hW : W ∈ 𝒰) (haV : a.left.as ∈ V)
    (haW : a.right.as ∈ W) : IsOpen (basicSet a 𝒰 V W) :=
  isTopologicalBasis_basis.isOpen (basicSet_mem_basis h𝒰 hV hW haV haW)

/-- Every basic set `basicSet a 𝒰 V W` in `basis Y` centered at `a` belongs to `𝓝 a`. -/
theorem basicSet_mem_nhds {a : Quiver.Total (Lasso Y)} {𝒰 : Set (Set Y)} {V W : Set Y}
    (h𝒰 : IsOpenCover 𝒰) (hV : V ∈ 𝒰) (hW : W ∈ 𝒰) (haV : a.left.as ∈ V)
    (haW : a.right.as ∈ W) : basicSet a 𝒰 V W ∈ 𝓝 a :=
  (isOpen_basicSet h𝒰 hV hW haV haW).mem_nhds (self_mem_basicSet a 𝒰 haV haW)

/-- Neighborhood criterion for the Lasso topology centered at `a`. -/
theorem mem_nhds_iff {a : Quiver.Total (Lasso Y)} {S : Set (Quiver.Total (Lasso Y))} :
    S ∈ 𝓝 a ↔
      ∃ (𝒰 : Set (Set Y)) (V W : Set Y),
        IsOpenCover 𝒰 ∧ V ∈ 𝒰 ∧ W ∈ 𝒰 ∧ a.left.as ∈ V ∧ a.right.as ∈ W ∧
          basicSet a 𝒰 V W ⊆ S := by
  rw [isTopologicalBasis_basis.mem_nhds_iff]
  exact ⟨fun ⟨_, ⟨_, 𝒰, V, W, h𝒰, hV, hW, _, _, h⟩, hab, hsub⟩ ↦
      ⟨𝒰, V, W, h𝒰, hV, hW, left_mem_of_mem_basicSet (h ▸ hab),
        right_mem_of_mem_basicSet (h ▸ hab),
        (basicSet_eq_of_mem (h ▸ hab)).trans_subset (h ▸ hsub)⟩,
    fun ⟨𝒰, V, W, h𝒰, hV, hW, haV, haW, hsub⟩ ↦
      ⟨basicSet a 𝒰 V W, basicSet_mem_basis h𝒰 hV hW haV haW,
        self_mem_basicSet a 𝒰 haV haW, hsub⟩⟩

/-! ### Topological groupoid structure and sharpness on `ℚ` -/

/-- Source projection `Quiver.Total.left : Quiver.Total (Lasso Y) → Lasso Y` is continuous. -/
theorem continuous_left : Continuous (Quiver.Total.left : Quiver.Total (Lasso Y) → Lasso Y) := by
  rw [continuous_induced_rng]
  refine continuous_def.mpr fun U hU ↦ isTopologicalBasis_basis.isOpen_iff.mpr ?_
  rintro a (ha : a.left.as ∈ U)
  exact ⟨basicSet a {U, Set.univ} U Set.univ,
    basicSet_mem_basis (isOpenCover_pair_univ hU) (Or.inl rfl) (Or.inr rfl) ha trivial,
    self_mem_basicSet a {U, Set.univ} ha trivial, fun _ hb ↦ left_mem_of_mem_basicSet hb⟩

/-- Underlying arrow-inversion involution on `Quiver.Total (Lasso Y)` is continuous. -/
theorem continuous_inv :
    Continuous (fun a : Quiver.Total (Lasso Y) ↦
      (⟨a.right, a.left, _root_.CategoryTheory.inv a.hom⟩ : Quiver.Total (Lasso Y))) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨a, 𝒰, V, W, h𝒰, hV, hW, haV, haW, rfl⟩
  let a' : Quiver.Total (Lasso Y) := ⟨a.right, a.left, _root_.CategoryTheory.inv a.hom⟩
  suffices (fun b : Quiver.Total (Lasso Y) ↦
      (⟨b.right, b.left, _root_.CategoryTheory.inv b.hom⟩ : Quiver.Total (Lasso Y))) ⁻¹'
      basicSet a 𝒰 V W = basicSet a' 𝒰 W V from
    this ▸ isOpen_basicSet h𝒰 hW hV haW haV
  ext b; constructor
  · rintro ⟨γ, μ, μ', δ, hγ, hμ, hμ', hδ, hb⟩
    refine ⟨δ.symm, (μ')⁻¹, μ⁻¹, γ.symm, (_root_.Path.symm_range δ).symm ▸ hδ,
      (FundamentalGroup.spanierSubgroup 𝒰 a.right.as).inv_mem hμ',
      (FundamentalGroup.spanierSubgroup 𝒰 a.left.as).inv_mem hμ,
      (_root_.Path.symm_range γ).symm ▸ hγ, ?_⟩
    have hb_symm := congrArg _root_.Path.Homotopic.Quotient.symm hb
    change (_root_.CategoryTheory.inv b.hom).symm = _ at hb_symm
    rw [inv_eq_symm b.hom, FundamentalGroup.quotient_symm_symm] at hb_symm
    change b.hom = (_root_.Path.Homotopic.Quotient.mk δ.symm).trans
      ((μ'.toPath.symm).trans ((_root_.CategoryTheory.inv a.hom).trans
        ((μ.toPath.symm).trans (_root_.Path.Homotopic.Quotient.mk γ.symm))))
    rw [inv_eq_symm a.hom]
    simpa [FundamentalGroup.quotient_symm_trans, _root_.Path.Homotopic.Quotient.trans_assoc] using
      hb_symm
  · rintro ⟨γ, μ, μ', δ, hγ, hμ, hμ', hδ, hb⟩
    refine ⟨δ.symm, (μ')⁻¹, μ⁻¹, γ.symm, (_root_.Path.symm_range δ).symm ▸ hδ,
      (FundamentalGroup.spanierSubgroup 𝒰 a.left.as).inv_mem hμ',
      (FundamentalGroup.spanierSubgroup 𝒰 a.right.as).inv_mem hμ,
      (_root_.Path.symm_range γ).symm ▸ hγ, ?_⟩
    change _root_.CategoryTheory.inv b.hom =
      (_root_.Path.Homotopic.Quotient.mk δ.symm).trans
        ((μ'.toPath.symm).trans (a.hom.trans
          ((μ.toPath.symm).trans (_root_.Path.Homotopic.Quotient.mk γ.symm))))
    rw [inv_eq_symm b.hom, hb, show a'.hom = a.hom.symm from inv_eq_symm a.hom]
    simp [FundamentalGroup.quotient_symm_trans, FundamentalGroup.quotient_symm_symm,
      _root_.Path.Homotopic.Quotient.trans_assoc]

/-- Continuous arrow-inversion map on `Quiver.Total (Lasso Y)`. -/
@[expose] def invMap : C(Quiver.Total (Lasso Y), Quiver.Total (Lasso Y)) :=
  ⟨fun a ↦ ⟨a.right, a.left, _root_.CategoryTheory.inv a.hom⟩, continuous_inv⟩

/-- Defining formula for `Lasso.invMap`. -/
theorem invMap_def :
    invMap (Y := Y) =
      ⟨fun a ↦ ⟨a.right, a.left, _root_.CategoryTheory.inv a.hom⟩, continuous_inv⟩ := rfl

/-- Evaluation of `Lasso.invMap` on `a : Quiver.Total (Lasso Y)`. -/
@[grind =]
theorem invMap_apply (a : Quiver.Total (Lasso Y)) :
    invMap a = ⟨a.right, a.left, _root_.CategoryTheory.inv a.hom⟩ := rfl

/-- `Lasso.invMap` reverses `Lasso.mkTotal γ` to `Lasso.mkTotal γ.symm`. -/
@[simp, grind =]
theorem invMap_mkTotal {x y : Y} (γ : _root_.Path x y) : invMap (mkTotal γ) = mkTotal γ.symm := by
  simp [invMap_apply, mkTotal_def, inv_eq_symm]

/-- `Lasso.invMap` reverses `Lasso.ofQuotient q` to `Lasso.ofQuotient q.symm`. -/
@[simp, grind =]
theorem invMap_ofQuotient {x y : Y} (q : _root_.Path.Homotopic.Quotient x y) :
    invMap (ofQuotient q) = ofQuotient q.symm := by simp [invMap_apply, ofQuotient_def, inv_eq_symm]

/-- `Lasso.invMap` is an involution. -/
@[simp, grind =]
theorem invMap_invMap (a : Quiver.Total (Lasso Y)) : invMap (invMap a) = a := by
  rcases a with ⟨_, _, _⟩; simp [invMap_apply]

variable (Y) in
/-- Involutive homeomorphism of `Quiver.Total (Lasso Y)` given by arrow inversion. -/
@[expose] def invHomeomorph : Quiver.Total (Lasso Y) ≃ₜ Quiver.Total (Lasso Y) :=
  ⟨⟨invMap, invMap, invMap_invMap, invMap_invMap⟩, invMap.continuous, invMap.continuous⟩

/-- Evaluation of `Lasso.invHomeomorph` on `a`. -/
@[simp, grind =]
theorem invHomeomorph_apply (a : Quiver.Total (Lasso Y)) : invHomeomorph Y a = invMap a := rfl

/-- Evaluation of `(Lasso.invHomeomorph Y).symm` on `a`. -/
@[simp, grind =]
theorem invHomeomorph_symm_apply (a : Quiver.Total (Lasso Y)) :
    (invHomeomorph Y).symm a = invMap a := rfl

/-- Target projection `Quiver.Total.right : Quiver.Total (Lasso Y) → Lasso Y` is continuous. -/
theorem continuous_right : Continuous (Quiver.Total.right : Quiver.Total (Lasso Y) → Lasso Y) :=
  continuous_left.comp invMap.continuous

/-- Arrow composition on the subspace of composable pairs in `Quiver.Total (Lasso Y)` is
continuous for any topological space `Y`. -/
theorem continuous_comp :
    Continuous fun p : {p : Quiver.Total (Lasso Y) × Quiver.Total (Lasso Y) //
      p.1.right = p.2.left} ↦ p.val.1.comp p.val.2 p.property := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨a₁, a₂⟩, ha⟩
  rw [ContinuousAt, (nhds_basis_opens _).tendsto_iff isTopologicalBasis_basis.nhds_hasBasis]
  rintro _ ⟨⟨c, 𝒰, V, W, h𝒰, hV, hW, -, -, rfl⟩, hac⟩
  have hac' : a₁.comp a₂ ha ∈ basicSet c 𝒰 V W := hac
  have hcomp_eq : basicSet (a₁.comp a₂ ha) 𝒰 V W = basicSet c 𝒰 V W := basicSet_eq_of_mem hac'
  have ha₁V : a₁.left.as ∈ V := by
    simpa only [Quiver.Total.comp_left] using left_mem_of_mem_basicSet hac'
  have ha₂W : a₂.right.as ∈ W := by
    simpa only [Quiver.Total.comp_right] using right_mem_of_mem_basicSet hac'
  obtain ⟨U₀, hU₀, hyU₀⟩ := h𝒰.exists_mem a₁.right.as
  have ha₂U₀ : a₂.left.as ∈ U₀ := congrArg Lasso.as ha ▸ hyU₀
  refine ⟨Subtype.val ⁻¹' (basicSet a₁ 𝒰 V U₀ ×ˢ basicSet a₂ 𝒰 U₀ W),
    ⟨⟨self_mem_basicSet a₁ 𝒰 ha₁V hyU₀, self_mem_basicSet a₂ 𝒰 ha₂U₀ ha₂W⟩,
      ((isOpen_basicSet h𝒰 hV hU₀ ha₁V hyU₀).prod
        (isOpen_basicSet h𝒰 hU₀ hW ha₂U₀ ha₂W)).preimage continuous_subtypeVal⟩, ?_⟩
  rintro ⟨⟨⟨⟨x'⟩, ⟨y'⟩, g₁⟩, ⟨⟨y'₂⟩, ⟨z'⟩, g₂⟩⟩, hb⟩ ⟨hb₁, hb₂⟩
  rw [← hcomp_eq]
  rcases a₁ with ⟨⟨x⟩, ⟨y⟩, f₁⟩; rcases a₂ with ⟨⟨y₂⟩, ⟨z⟩, f₂⟩
  cases ha; cases hb
  simp only [Quiver.Total.mk_comp_mk, comp_eq] at hb₁ hb₂ ⊢
  obtain ⟨γ₁, μ₁, μ'₁, δ₁, hγ₁, hμ₁, hμ'₁, hδ₁, hg₁⟩ := hb₁
  obtain ⟨γ₂, μ₂, μ'₂, δ₂, hγ₂, hμ₂, hμ'₂, hδ₂, hg₂⟩ := hb₂
  have hloop : _root_.FundamentalGroup.fromPath ⟦δ₁.trans γ₂⟧ ∈
      FundamentalGroup.spanierSubgroup 𝒰 y := by
    simpa [_root_.Path.symm_symm] using
      FundamentalGroup.fromPath_trans_symm_mem_spanierSubgroup δ₁.symm γ₂ hU₀
        ((_root_.Path.symm_range δ₁).symm ▸ hδ₁) hγ₂
  let μ₀ : _root_.FundamentalGroup Y y :=
    (μ₂ * _root_.FundamentalGroup.fromPath ⟦δ₁.trans γ₂⟧) * μ'₁
  have hμ₀ : μ₀ ∈ FundamentalGroup.spanierSubgroup 𝒰 y :=
    (FundamentalGroup.spanierSubgroup 𝒰 y).mul_mem
      ((FundamentalGroup.spanierSubgroup 𝒰 y).mul_mem hμ₂ hloop) hμ'₁
  let ν₀ : _root_.FundamentalGroup Y x :=
    _root_.FundamentalGroup.fromPath (f₁.trans (μ₀.toPath.trans f₁.symm))
  have hν₀ := FundamentalGroup.fromPath_conj_quotient_mem_spanierSubgroup f₁ hμ₀
  refine ⟨γ₁, ν₀ * μ₁, μ'₂, δ₂, hγ₁,
    (FundamentalGroup.spanierSubgroup 𝒰 x).mul_mem hν₀ hμ₁, hμ'₂, hδ₂, ?_⟩
  change g₁ = _ at hg₁; change g₂ = _ at hg₂
  change g₁.trans g₂ =
    (_root_.Path.Homotopic.Quotient.mk γ₁).trans
      ((μ₁.toPath.trans (f₁.trans ((μ'₁.toPath.trans
        ((_root_.Path.Homotopic.Quotient.mk (δ₁.trans γ₂)).trans μ₂.toPath)).trans f₁.symm))).trans
        ((f₁.trans f₂).trans (μ'₂.toPath.trans (_root_.Path.Homotopic.Quotient.mk δ₂))))
  rw [hg₁, hg₂]
  simp [_root_.Path.Homotopic.Quotient.mk_trans, _root_.Path.Homotopic.Quotient.trans_assoc,
    FundamentalGroup.quotient_symm_trans_cancel_left]

/-- When `Y` is locally path-connected, the unit map `x ↦ ⟨x, x, 𝟙 x⟩` is continuous. -/
theorem continuous_unit [LocallyPathConnectedSpace Y] :
    Continuous (fun x : Lasso Y ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total (Lasso Y))) := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [ContinuousAt, (nhds_basis_opens _).tendsto_iff isTopologicalBasis_basis.nhds_hasBasis]
  rintro _ ⟨⟨c, 𝒰, V, W, h𝒰, hV, hW, -, -, rfl⟩, hx₀c⟩
  have heq := basicSet_eq_of_mem hx₀c
  have hx₀VW : x₀.as ∈ V ∩ W := ⟨left_mem_of_mem_basicSet hx₀c, right_mem_of_mem_basicSet hx₀c⟩
  obtain ⟨P, ⟨hP_open, hx₀P, hP_pc⟩, hP_sub⟩ :=
    (isOpen_isPathConnected_basis x₀.as).mem_iff.mp
      (((h𝒰.isOpen hV).inter (h𝒰.isOpen hW)).mem_nhds hx₀VW)
  refine ⟨Lasso.as ⁻¹' P, ⟨hx₀P, hP_open.preimage (objectHomeomorph Y).continuous⟩,
    fun x hxP ↦ ?_⟩
  rw [← heq]
  let γ : _root_.Path x.as x₀.as := (hP_pc.joinedIn x.as hxP x₀.as hx₀P).somePath
  have hγP : Set.range γ ⊆ P :=
    Set.range_subset_iff.mpr (hP_pc.joinedIn x.as hxP x₀.as hx₀P).somePath_mem
  have hrefl : (_root_.Path.refl x.as).Homotopic
      (γ.trans ((_root_.Path.refl x₀.as).trans γ.symm)) := by
    rw [← _root_.Path.Homotopic.Quotient.eq, _root_.Path.Homotopic.Quotient.mk_refl,
      _root_.Path.Homotopic.Quotient.mk_trans, _root_.Path.Homotopic.Quotient.mk_trans,
      _root_.Path.Homotopic.Quotient.mk_refl, _root_.Path.Homotopic.Quotient.mk_symm,
      _root_.Path.Homotopic.Quotient.refl_trans, _root_.Path.Homotopic.Quotient.trans_symm]
  exact mkTotal_mem_basicSet_of_homotopic (𝒰 := 𝒰)
    (hγP.trans (hP_sub.trans Set.inter_subset_left))
    (((_root_.Path.symm_range γ).symm ▸ hγP).trans (hP_sub.trans Set.inter_subset_right)) hrefl

/-- When `Y` is locally path-connected, `Lasso Y` is a `TauCeti.IsTopologicalGroupoid`. -/
instance instIsTopologicalGroupoid [LocallyPathConnectedSpace Y] :
    TauCeti.IsTopologicalGroupoid (Lasso Y) where
  continuous_source := continuous_left
  continuous_target := continuous_right
  continuous_unit := continuous_unit
  continuous_inverse := invMap.continuous
  continuous_comp := continuous_comp

end WithTopology

/-- **Sharpness of local path-connectedness.** On `ℚ` with the Euclidean subspace topology, the
identity-arrow unit map `x ↦ ⟨x, x, 𝟙 x⟩` into `Quiver.Total (Lasso ℚ)` is not continuous. -/
theorem not_continuous_unit_rat :
    ¬ Continuous (fun x : Lasso ℚ ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total (Lasso ℚ))) := by
  intro hcont
  let u₀ : Quiver.Total (Lasso ℚ) := mkTotal (_root_.Path.refl (0 : ℚ))
  let B : Set (Quiver.Total (Lasso ℚ)) := basicSet u₀ {Set.univ} Set.univ Set.univ
  have hB_open : IsOpen B := isOpen_basicSet (isOpenCover_singleton_univ ℚ) rfl rfl trivial trivial
  have hpre : (fun x : Lasso ℚ ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total (Lasso ℚ))) ⁻¹' B = {⟨0⟩} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨γ, _, _, _, _, _, _, _, _⟩ ↦
        Lasso.ext (PaperLib.Joined.eq_of_totallyPathDisconnectedSpace ⟨γ⟩),
      fun h ↦ h ▸ self_mem_basicSet u₀ {Set.univ} trivial trivial⟩
  have h0_lasso : IsOpen ({⟨(0 : ℚ)⟩} : Set (Lasso ℚ)) := hpre ▸ hB_open.preimage hcont
  have h0_rat : IsOpen ({(0 : ℚ)} : Set ℚ) := by
    convert h0_lasso.preimage (objectHomeomorph ℚ).symm.continuous using 1
    ext; simp [Lasso.ext_iff]
  have hdisc : DiscreteTopology ℚ := by
    rw [discreteTopology_iff_forall_isOpen]; intro S; rw [isOpen_iff_forall_mem_open]; intro q hq
    refine ⟨{q}, Set.singleton_subset_iff.mpr hq, ?_, rfl⟩
    convert h0_rat.preimage (continuous_id.sub (continuous_const (y := q))) using 1
    ext r; simp [sub_eq_zero]
  exact not_subsingleton ℚ DenselyOrdered.subsingleton_of_discreteTopology

end Groupoid

/-! ### Functoriality, slice-path continuity, and homotopy pushforward -/

section Functoriality

variable {Y : Type u} [TopologicalSpace Y] {Z : Type v} [TopologicalSpace Z]
  {W : Type w} [TopologicalSpace W]

/-- Covariant functor `Lasso Y ⥤ Lasso Z` induced by `f : C(Y, Z)`. -/
@[expose] def map (f : C(Y, Z)) : Lasso Y ⥤ Lasso Z where
  obj a := ⟨f a.as⟩
  map p := _root_.Path.Homotopic.Quotient.map p f
  map_id _ := rfl
  map_comp p q := FundamentalGroup.quotient_map_trans f p q

/-- Object action of `Lasso.map f`. -/
@[simp, grind =] theorem map_obj (f : C(Y, Z)) (a : Lasso Y) : (map f).obj a = ⟨f a.as⟩ := rfl

/-- Morphism action of `Lasso.map f`. -/
@[simp, grind =] theorem map_map (f : C(Y, Z)) {a b : Lasso Y} (p : a ⟶ b) :
    (map f).map p = p.map f := rfl

variable (Y) in
/-- `Lasso.map` sends `ContinuousMap.id Y` to `𝟭 (Lasso Y)`. -/
@[simp]
theorem map_id : map (_root_.ContinuousMap.id Y) = 𝟭 (Lasso Y) := by
  refine _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun ⟨_⟩ ⟨_⟩ p ↦ ?_
  erw [Category.id_comp, Category.comp_id]
  induction p using _root_.Path.Homotopic.Quotient.ind with | mk p =>
  simp [← _root_.Path.Homotopic.Quotient.mk_map]

/-- `Lasso.map` preserves composition of continuous maps strictly. -/
@[simp]
theorem map_comp (f : C(Y, Z)) (g : C(Z, W)) : map (g.comp f) = map f ⋙ map g := by
  refine _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun ⟨_⟩ ⟨_⟩ p ↦ ?_
  erw [Category.id_comp, Category.comp_id]
  induction p using _root_.Path.Homotopic.Quotient.ind with | mk p =>
  simp [← _root_.Path.Homotopic.Quotient.mk_map]

/-- For every `f : C(Y, Z)`, `Lasso.map f` is continuous on objects and on total arrows. -/
theorem isTopologicallyContinuous_map (f : C(Y, Z)) :
    (map f).IsTopologicallyContinuous where
  continuous_obj := continuous_induced_rng.mpr (f.continuous.comp (objectHomeomorph Y).continuous)
  continuous_mapTotal := by
    rw [continuous_iff_continuousAt]; intro a
    rw [ContinuousAt, (nhds_basis_opens _).tendsto_iff isTopologicalBasis_basis.nhds_hasBasis]
    rintro _ ⟨⟨c, 𝒰_Z, V_Z, W_Z, h𝒰_Z, hV_Z, hW_Z, -, -, rfl⟩, hfa⟩
    have hfa' : (map f).toPrefunctor.mapTotal a ∈ basicSet c 𝒰_Z V_Z W_Z := hfa
    have haV : a.left.as ∈ f ⁻¹' V_Z := by
      change f a.left.as ∈ V_Z; exact left_mem_of_mem_basicSet hfa'
    have haW : a.right.as ∈ f ⁻¹' W_Z := by
      change f a.right.as ∈ W_Z; exact right_mem_of_mem_basicSet hfa'
    let 𝒰_Y : Set (Set Y) := {f ⁻¹' U | U ∈ 𝒰_Z}
    refine ⟨basicSet a 𝒰_Y (f ⁻¹' V_Z) (f ⁻¹' W_Z),
      ⟨self_mem_basicSet a 𝒰_Y haV haW,
        isOpen_basicSet (h𝒰_Z.preimage f) ⟨V_Z, hV_Z, rfl⟩ ⟨W_Z, hW_Z, rfl⟩ haV haW⟩, ?_⟩
    rintro b ⟨γ, μ, μ', δ, hγ, hμ, hμ', hδ, hb⟩
    rw [← basicSet_eq_of_mem hfa']
    refine ⟨γ.map f.continuous, _root_.FundamentalGroup.map f a.left.as μ,
      _root_.FundamentalGroup.map f a.right.as μ', δ.map f.continuous,
      fun _ ⟨t, ht⟩ ↦ ht ▸ hγ ⟨t, rfl⟩, FundamentalGroup.map_mem_spanierSubgroup f hμ,
      FundamentalGroup.map_mem_spanierSubgroup f hμ', fun _ ⟨t, ht⟩ ↦ ht ▸ hδ ⟨t, rfl⟩, ?_⟩
    change b.hom.map f = (_root_.Path.Homotopic.Quotient.mk (γ.map f.continuous)).trans
      ((μ.toPath.map f).trans ((a.hom.map f).trans
        ((μ'.toPath.map f).trans (_root_.Path.Homotopic.Quotient.mk (δ.map f.continuous)))))
    rw [hb]; simp [FundamentalGroup.quotient_map_trans, _root_.Path.Homotopic.Quotient.mk_map]

/-- Continuous map on Lasso total-arrow spaces induced by `f : C(Y, Z)`. -/
@[expose] def mapTotal (f : C(Y, Z)) : C(Quiver.Total (Lasso Y), Quiver.Total (Lasso Z)) :=
  ⟨(map f).toPrefunctor.mapTotal, (isTopologicallyContinuous_map f).continuous_mapTotal⟩

/-- Defining formula for `Lasso.mapTotal`. -/
theorem mapTotal_def (f : C(Y, Z)) :
    mapTotal f =
      ⟨(map f).toPrefunctor.mapTotal, (isTopologicallyContinuous_map f).continuous_mapTotal⟩ := rfl

/-- Evaluation of `Lasso.mapTotal f` on `a : Quiver.Total (Lasso Y)`. -/
@[grind =] theorem mapTotal_apply (f : C(Y, Z)) (a : Quiver.Total (Lasso Y)) :
    mapTotal f a = ⟨⟨f a.left.as⟩, ⟨f a.right.as⟩, a.hom.map f⟩ := rfl

/-- Action of `Lasso.mapTotal f` on `Lasso.mkTotal γ`. -/
@[simp, grind =] theorem mapTotal_mkTotal (f : C(Y, Z)) {x y : Y} (γ : _root_.Path x y) :
    mapTotal f (mkTotal γ) = mkTotal (γ.map f.continuous) := by
  simp [mapTotal_apply, mkTotal_def, _root_.Path.Homotopic.Quotient.mk_map]

/-- Action of `Lasso.mapTotal f` on `Lasso.ofQuotient q`. -/
@[simp, grind =] theorem mapTotal_ofQuotient (f : C(Y, Z)) {x y : Y}
    (q : _root_.Path.Homotopic.Quotient x y) : mapTotal f (ofQuotient q) = ofQuotient (q.map f) :=
  rfl

variable (Y) in
/-- `Lasso.mapTotal` sends `ContinuousMap.id Y` to `ContinuousMap.id`. -/
@[simp] theorem mapTotal_id :
    mapTotal (_root_.ContinuousMap.id Y) = _root_.ContinuousMap.id (Quiver.Total (Lasso Y)) := by
  refine _root_.ContinuousMap.ext fun ⟨⟨_⟩, ⟨_⟩, p⟩ ↦ ?_
  induction p using _root_.Path.Homotopic.Quotient.ind with | mk p =>
  simp [mapTotal_apply, ← _root_.Path.Homotopic.Quotient.mk_map]

/-- `Lasso.mapTotal` preserves composition of continuous maps. -/
@[simp] theorem mapTotal_comp (f : C(Y, Z)) (g : C(Z, W)) :
    mapTotal (g.comp f) = (mapTotal g).comp (mapTotal f) :=
  _root_.ContinuousMap.ext fun ⟨⟨_⟩, ⟨_⟩, _⟩ ↦ by
    simp [mapTotal_apply, _root_.Path.Homotopic.Quotient.map_comp]

/-- If `f : C(Y, Z)` admits a continuous left inverse `g : C(Z, Y)`, `Lasso.mapTotal f` is an
embedding. -/
theorem isEmbedding_mapTotal_of_leftInverse {f : C(Y, Z)} {g : C(Z, Y)}
    (hgf : g.comp f = _root_.ContinuousMap.id Y) : _root_.Topology.IsEmbedding (mapTotal f) := by
  have hleft : Function.LeftInverse (mapTotal g) (mapTotal f) := fun a ↦ by
    have h := congrArg (fun k : C(_, _) ↦ k a) (mapTotal_comp f g)
    rw [hgf, mapTotal_id] at h; exact h.symm
  exact hleft.isEmbedding (mapTotal g).continuous (mapTotal f).continuous

/-- **Parametrized slice-path continuity.** For locally path-connected `P` and continuous
`Φ : C(P × unitInterval, Y)`, `p ↦ mkTotal (u ↦ Φ (p, u))` is continuous. -/
@[expose] def sliceMap {P : Type w} [TopologicalSpace P] [LocallyPathConnectedSpace P]
    (Φ : C(P × unitInterval, Y)) : C(P, Quiver.Total (Lasso Y)) where
  toFun p := mkTotal
    { toFun := fun u ↦ Φ (p, u)
      continuous_toFun := Φ.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := rfl }
  continuous_toFun := by
    let slicePath (p : P) : _root_.Path (Φ (p, 0)) (Φ (p, 1)) :=
      { toFun := fun u ↦ Φ (p, u)
        continuous_toFun := Φ.continuous.comp (continuous_const.prodMk continuous_id)
        source' := rfl
        target' := rfl }
    rw [continuous_iff_continuousAt]; intro p₀
    rw [ContinuousAt, (nhds_basis_opens _).tendsto_iff isTopologicalBasis_basis.nhds_hasBasis]
    rintro _ ⟨⟨c, 𝒰, V, W, h𝒰, hV, hW, -, -, rfl⟩, hp₀⟩
    have heq : basicSet (mkTotal (slicePath p₀)) 𝒰 V W = basicSet c 𝒰 V W := basicSet_eq_of_mem hp₀
    let E : Set P := (fun p ↦ Φ (p, 0)) ⁻¹' V ∩ (fun p ↦ Φ (p, 1)) ⁻¹' W
    have hE_open : IsOpen E :=
      ((h𝒰.isOpen hV).preimage (Φ.continuous.comp (continuous_id.prodMk continuous_const))).inter
        ((h𝒰.isOpen hW).preimage (Φ.continuous.comp (continuous_id.prodMk continuous_const)))
    obtain ⟨O, ⟨hO_open, hp₀O, hO_pc⟩, hO_sub⟩ :=
      (isOpen_isPathConnected_basis p₀).mem_iff.mp
        (hE_open.mem_nhds ⟨left_mem_of_mem_basicSet hp₀, right_mem_of_mem_basicSet hp₀⟩)
    refine ⟨O, ⟨hp₀O, hO_open⟩, fun p hpO ↦ ?_⟩
    rw [← heq]
    let η : _root_.Path p p₀ := (hO_pc.joinedIn p hpO p₀ hp₀O).somePath
    have hηO : Set.range η ⊆ O :=
      Set.range_subset_iff.mpr (hO_pc.joinedIn p hpO p₀ hp₀O).somePath_mem
    let fp : C(unitInterval, Y) := Φ.comp (ContinuousMap.Prod.mk p)
    let fp₀ : C(unitInterval, Y) := Φ.comp (ContinuousMap.Prod.mk p₀)
    let K : fp.Homotopy fp₀ :=
      { toFun := fun q ↦ Φ (η q.1, q.2)
        continuous_toFun :=
          Φ.continuous.comp ((η.continuous.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := fun _ ↦ by simp [fp, η]
        map_one_left := fun _ ↦ by simp [fp₀, η] }
    let e0 : _root_.Path (Φ (p, 0)) (Φ (p₀, 0)) := K.evalAt 0
    let e1 : _root_.Path (Φ (p, 1)) (Φ (p₀, 1)) := K.evalAt 1
    have hhom : (slicePath p).Homotopic (e0.trans ((slicePath p₀).trans e1.symm)) := by
      have hq := FundamentalGroup.quotient_map_eq_evalAt_conj K
        (_root_.Path.Homotopic.Quotient.mk _root_.Path.id)
      rw [← _root_.Path.Homotopic.Quotient.mk_map, ← _root_.Path.Homotopic.Quotient.mk_map] at hq
      rw [← _root_.Path.Homotopic.Quotient.eq, _root_.Path.Homotopic.Quotient.mk_trans,
        _root_.Path.Homotopic.Quotient.mk_trans, _root_.Path.Homotopic.Quotient.mk_symm]
      exact hq
    exact mkTotal_mem_basicSet_of_homotopic
      (fun _ ⟨τ, h⟩ ↦ h ▸ (hO_sub (hηO ⟨τ, rfl⟩)).1)
      (fun _ ⟨τ, h⟩ ↦ h ▸ (hO_sub (hηO ⟨unitInterval.symm τ, rfl⟩)).2) hhom

/-- Evaluation of `Lasso.sliceMap Φ` at `p : P`. -/
@[grind =] theorem sliceMap_apply {P : Type w} [TopologicalSpace P]
    [LocallyPathConnectedSpace P] (Φ : C(P × unitInterval, Y)) (p : P) :
    sliceMap Φ p = mkTotal
      { toFun := fun u ↦ Φ (p, u)
        continuous_toFun := Φ.continuous.comp (continuous_const.prodMk continuous_id)
        source' := rfl
        target' := rfl } := rfl

/-- Source of `Lasso.sliceMap Φ p`. -/
@[simp, grind =] theorem sliceMap_left {P : Type w} [TopologicalSpace P]
    [LocallyPathConnectedSpace P] (Φ : C(P × unitInterval, Y)) (p : P) :
    (sliceMap Φ p).left = ⟨Φ (p, 0)⟩ := rfl

/-- Target of `Lasso.sliceMap Φ p`. -/
@[simp, grind =] theorem sliceMap_right {P : Type w} [TopologicalSpace P]
    [LocallyPathConnectedSpace P] (Φ : C(P × unitInterval, Y)) (p : P) :
    (sliceMap Φ p).right = ⟨Φ (p, 1)⟩ := rfl

private theorem locallyPathConnectedSpace_unitInterval : LocallyPathConnectedSpace unitInterval :=
  (_root_.Topology.IsQuotientMap.of_inverse continuous_subtypeVal
    (continuous_projIcc (a := (0 : ℝ)) (b := 1)) fun t ↦
      projIcc_of_mem zero_le_one t.property).locallyPathConnectedSpace

/-- **Homotopy pushforward on Lasso arrow spaces.** Any continuous `H : C(unitInterval × Y, Z)`
induces a continuous map `(t, a) ↦ mapTotal (H.comp (ContinuousMap.Prod.mk t)) a`. -/
@[expose] def homotopyMap (H : C(unitInterval × Y, Z)) :
    C(unitInterval × Quiver.Total (Lasso Y), Quiver.Total (Lasso Z)) where
  toFun p := mapTotal (H.comp (ContinuousMap.Prod.mk p.1)) p.2
  continuous_toFun := by
    have _ : LocallyPathConnectedSpace unitInterval := locallyPathConnectedSpace_unitInterval
    rw [continuous_iff_continuousAt]; rintro ⟨t₀, ⟨⟨x₀⟩, ⟨y₀⟩, α₀⟩⟩
    rw [ContinuousAt, (nhds_basis_opens _).tendsto_iff isTopologicalBasis_basis.nhds_hasBasis]
    rintro _ ⟨⟨c, 𝒰_Z, V_Z, W_Z, h𝒰_Z, hV_Z, hW_Z, -, -, rfl⟩, hc⟩
    let a₀ : Quiver.Total (Lasso Y) := ⟨⟨x₀⟩, ⟨y₀⟩, α₀⟩
    have hc' : mapTotal (H.comp (ContinuousMap.Prod.mk t₀)) a₀ ∈ basicSet c 𝒰_Z V_Z W_Z := hc
    have heq := basicSet_eq_of_mem hc'
    obtain ⟨J₁, V_Y, hJ₁_open, hVY_open, ht₀J₁, hx₀VY, hJ₁VY⟩ :=
      isOpen_prod_iff.mp ((h𝒰_Z.isOpen hV_Z).preimage H.continuous) t₀ x₀
        (left_mem_of_mem_basicSet hc')
    obtain ⟨J₂, W_Y, hJ₂_open, hWY_open, ht₀J₂, hy₀WY, hJ₂WY⟩ :=
      isOpen_prod_iff.mp ((h𝒰_Z.isOpen hW_Z).preimage H.continuous) t₀ y₀
        (right_mem_of_mem_basicSet hc')
    obtain ⟨J, ⟨hJ_open, ht₀J, hJ_pc⟩, hJ_sub⟩ :=
      (isOpen_isPathConnected_basis t₀).mem_iff.mp
        ((hJ₁_open.inter hJ₂_open).mem_nhds ⟨ht₀J₁, ht₀J₂⟩)
    let 𝒰'_Y : Set (Set Y) := FundamentalGroupoid.homotopySliceCover H 𝒰_Z
    have hVY_mem : V_Y ∈ 𝒰'_Y :=
      ⟨hVY_open, V_Z, hV_Z, t₀, fun _ hq ↦ hJ₁VY ⟨hq.1 ▸ ht₀J₁, hq.2⟩⟩
    have hWY_mem : W_Y ∈ 𝒰'_Y :=
      ⟨hWY_open, W_Z, hW_Z, t₀, fun _ hq ↦ hJ₂WY ⟨hq.1 ▸ ht₀J₂, hq.2⟩⟩
    refine ⟨J ×ˢ basicSet a₀ 𝒰'_Y V_Y W_Y,
      ⟨⟨ht₀J, self_mem_basicSet a₀ 𝒰'_Y hx₀VY hy₀WY⟩,
        hJ_open.prod (isOpen_basicSet (h𝒰_Z.homotopySliceCover H) hVY_mem hWY_mem hx₀VY hy₀WY)⟩,
      ?_⟩
    rintro ⟨t, ⟨⟨x'⟩, ⟨y'⟩, β⟩⟩ ⟨htJ, hb_mem⟩
    rw [← heq]
    obtain ⟨γ : _root_.Path x' x₀, μ : _root_.FundamentalGroup Y x₀,
      μ' : _root_.FundamentalGroup Y y₀, δ : _root_.Path y₀ y', hγ, hμ, hμ', hδ, hb_eq⟩ := hb_mem
    let ft : C(Y, Z) := H.comp (ContinuousMap.Prod.mk t)
    let ft₀ : C(Y, Z) := H.comp (ContinuousMap.Prod.mk t₀)
    let σ : _root_.Path t t₀ := (hJ_pc.joinedIn t htJ t₀ ht₀J).somePath
    have hσJ : Set.range σ ⊆ J :=
      Set.range_subset_iff.mpr (hJ_pc.joinedIn t htJ t₀ ht₀J).somePath_mem
    let K : ft.Homotopy ft₀ :=
      { toFun := fun q ↦ H (σ q.1, q.2)
        continuous_toFun :=
          H.continuous.comp ((σ.continuous.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := fun _ ↦ by simp [ft, σ]
        map_one_left := fun _ ↦ by simp [ft₀, σ] }
    let px : _root_.Path (ft x₀) (ft₀ x₀) := K.evalAt x₀
    let py : _root_.Path (ft y₀) (ft₀ y₀) := K.evalAt y₀
    have hν : _root_.FundamentalGroup.map ft x₀ μ ∈
        FundamentalGroup.spanierSubgroup 𝒰_Z (ft x₀) :=
      FundamentalGroup.map_homotopy_mem_spanierSubgroup H t hμ
    have hν' : _root_.FundamentalGroup.map ft y₀ μ' ∈
        FundamentalGroup.spanierSubgroup 𝒰_Z (ft y₀) :=
      FundamentalGroup.map_homotopy_mem_spanierSubgroup H t hμ'
    have hμ_Z := FundamentalGroup.fromPath_conj_mem_spanierSubgroup px.symm hν
    have hμ'_Z := FundamentalGroup.fromPath_conj_mem_spanierSubgroup py.symm hν'
    have ha₀_eq : α₀.map ft =
        (_root_.Path.Homotopic.Quotient.mk px).trans
          ((α₀.map ft₀).trans (_root_.Path.Homotopic.Quotient.mk py.symm)) :=
      FundamentalGroup.quotient_map_eq_evalAt_conj K α₀
    change mapTotal ft ⟨⟨x'⟩, ⟨y'⟩, β⟩ ∈ basicSet (mapTotal ft₀ a₀) 𝒰_Z V_Z W_Z
    rw [mapTotal_apply, mapTotal_apply]
    refine ⟨(γ.map ft.continuous).trans px, _, _, py.symm.trans (δ.map ft.continuous),
      ?_, hμ_Z, hμ'_Z, ?_, ?_⟩
    · rw [_root_.Path.trans_range]
      exact Set.union_subset (fun _ ⟨u, hu⟩ ↦ hu ▸ hJ₁VY ⟨(hJ_sub htJ).1, hγ ⟨u, rfl⟩⟩)
        (fun _ ⟨τ, hτ⟩ ↦ hτ ▸ hJ₁VY ⟨(hJ_sub (hσJ ⟨τ, rfl⟩)).1, hx₀VY⟩)
    · rw [_root_.Path.trans_range, _root_.Path.symm_range]
      exact Set.union_subset (fun _ ⟨τ, hτ⟩ ↦ hτ ▸ hJ₂WY ⟨(hJ_sub (hσJ ⟨τ, rfl⟩)).2, hy₀WY⟩)
        (fun _ ⟨u, hu⟩ ↦ hu ▸ hJ₂WY ⟨(hJ_sub htJ).2, hδ ⟨u, rfl⟩⟩)
    · change β.map ft =
        (_root_.Path.Homotopic.Quotient.mk ((γ.map ft.continuous).trans px)).trans
          (((_root_.Path.Homotopic.Quotient.mk px.symm).trans
            ((μ.toPath.map ft).trans (_root_.Path.Homotopic.Quotient.mk px.symm.symm))).trans
            ((α₀.map ft₀).trans
              (((_root_.Path.Homotopic.Quotient.mk py.symm).trans
                ((μ'.toPath.map ft).trans (_root_.Path.Homotopic.Quotient.mk py.symm.symm))).trans
                (_root_.Path.Homotopic.Quotient.mk (py.symm.trans (δ.map ft.continuous))))))
      have hb_eq' : β = (_root_.Path.Homotopic.Quotient.mk γ).trans
          (μ.toPath.trans (α₀.trans (μ'.toPath.trans (_root_.Path.Homotopic.Quotient.mk δ)))) :=
        hb_eq
      rw [hb_eq', _root_.Path.symm_symm px, _root_.Path.symm_symm py]
      simp [FundamentalGroup.quotient_map_trans, ← _root_.Path.Homotopic.Quotient.mk_map, ha₀_eq,
        _root_.Path.Homotopic.Quotient.mk_trans, _root_.Path.Homotopic.Quotient.trans_assoc,
        FundamentalGroup.quotient_trans_symm_cancel_left]

/-- Evaluation of `Lasso.homotopyMap H` on `(t, a)`. -/
@[grind =] theorem homotopyMap_apply (H : C(unitInterval × Y, Z)) (t : unitInterval)
    (a : Quiver.Total (Lasso Y)) :
    homotopyMap H (t, a) = mapTotal (H.comp (ContinuousMap.Prod.mk t)) a := rfl

/-- Evaluation of `Lasso.homotopyMap H` on `(t, Lasso.mkTotal γ)`. -/
@[simp, grind =] theorem homotopyMap_mkTotal (H : C(unitInterval × Y, Z)) (t : unitInterval)
    {x y : Y} (γ : _root_.Path x y) :
    homotopyMap H (t, mkTotal γ) =
      mkTotal (γ.map (H.comp (ContinuousMap.Prod.mk t)).continuous) := by
  rw [homotopyMap_apply, mapTotal_mkTotal]

/-- When `H (0, y) = y` for all `y : Y`, `Lasso.homotopyMap H (0, a) = a`. -/
theorem homotopyMap_zero (H : C(unitInterval × Y, Y)) (hzero : ∀ y, H (0, y) = y)
    (a : Quiver.Total (Lasso Y)) : homotopyMap H (0, a) = a := by
  have h0 : H.comp (ContinuousMap.Prod.mk 0) = _root_.ContinuousMap.id Y :=
    _root_.ContinuousMap.ext hzero
  simp [homotopyMap_apply, h0]

/-- **Lifting strong deformation retractions to Lasso arrow spaces.** Given `A : Set Y` and a
continuous homotopy `H : C(unitInterval × Y, Y)` starting at the identity, ending in `A`, and
fixing `A` pointwise at all times, `Quiver.Total (Lasso Y)` admits a strong deformation retraction
onto `Set.range (Lasso.mapTotal (ContinuousMap.subtypeVal A))`. -/
theorem exists_strong_deformation_retraction_of_homotopy {A : Set Y}
    (H : C(unitInterval × Y, Y)) (hzero : ∀ y, H (0, y) = y) (hone : ∀ y, H (1, y) ∈ A)
    (hfix : ∀ (t : unitInterval), ∀ y ∈ A, H (t, y) = y) :
    ∃ r : C(Quiver.Total (Lasso Y), ↥(Set.range (mapTotal (_root_.ContinuousMap.subtypeVal A)))),
      (∀ a : ↥(Set.range (mapTotal (_root_.ContinuousMap.subtypeVal A))), r a = a) ∧
      Nonempty ((_root_.ContinuousMap.id (Quiver.Total (Lasso Y))).HomotopyRel
        ((_root_.ContinuousMap.subtypeVal _).comp r)
        (Set.range (mapTotal (_root_.ContinuousMap.subtypeVal A)))) := by
  let rY : C(Y, A) :=
    ⟨fun y ↦ ⟨H (1, y), hone y⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk hone⟩
  have hrY : (_root_.ContinuousMap.subtypeVal A).comp rY = H.comp (ContinuousMap.Prod.mk 1) := by
    ext y; rfl
  refine TauCeti.exists_strong_deformation_retraction_of_homotopy (homotopyMap H).continuous
    (homotopyMap_zero H hzero) (fun a ↦ ?_) (fun t a ha ↦ ?_)
  · refine ⟨mapTotal rY a, ?_⟩
    have h := congrArg (fun k : C(_, _) ↦ k a)
      (mapTotal_comp rY (_root_.ContinuousMap.subtypeVal A))
    rw [hrY] at h; exact h.symm
  · obtain ⟨aA, rfl⟩ := ha
    have hht : (H.comp (ContinuousMap.Prod.mk t)).comp (_root_.ContinuousMap.subtypeVal A) =
        _root_.ContinuousMap.subtypeVal A :=
            _root_.ContinuousMap.ext fun y ↦ hfix t y.val y.property
    have h := congrArg (fun k : C(_, _) ↦ k aA)
      (mapTotal_comp (_root_.ContinuousMap.subtypeVal A) (H.comp (ContinuousMap.Prod.mk t)))
    simpa [homotopyMap_apply, hht] using h.symm

end Functoriality

end Lasso

end FundamentalGroupoid

end PaperLib
