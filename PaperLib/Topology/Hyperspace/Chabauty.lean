module

public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Sets.Closeds

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The Chabauty–Fell Topology on Closed Subsets and Closed Subgroups

This module develops the **Chabauty–Fell topology** on the hyperspace
`TopologicalSpace.ChabautyCloseds Y` ($2^Y$) of closed subsets of a topological space `Y`, the
semi-continuity and Kuratowski generic-continuity theory for closed-set-valued maps
`φ : X → ChabautyCloseds Y`, the **Chabauty space** `TopologicalGroup.ChabautySubgroups G`
($\mathrm{Sub}(G)$) of closed subgroups of a topological group `G` with its continuous conjugation
action, and the equivariant upper semi-continuous **stabilizer map**
`TopologicalGroup.stabilizerMap G : X → ChabautySubgroups G` of a continuous group action.

## Main declarations

- `TopologicalSpace.ChabautyCloseds`, `TopologicalSpace.ChabautyCloseds.orderIsoCloseds`,
  `TopologicalSpace.ChabautyCloseds.chabautyMiss`, `TopologicalSpace.ChabautyCloseds.chabautyHit`,
  `TopologicalSpace.ChabautyCloseds.chabautyBasic`,
  `TopologicalSpace.ChabautyCloseds.instTopologicalSpace`,
  `TopologicalSpace.ChabautyCloseds.isTopologicalBasis_chabautyBasic`,
  `TopologicalSpace.ChabautyCloseds.mem_nhds_iff`,
  `TopologicalSpace.ChabautyCloseds.tendsto_nhds_iff`,
  `TopologicalSpace.ChabautyCloseds.singleton`,
  `TopologicalSpace.ChabautyCloseds.continuous_singleton`: complete lattice of closed subsets,
  miss ($O_K$) and hit ($O^U$) subbasic sets, finite basic neighborhoods, and filter convergence.
- `TopologicalSpace.ChabautyCloseds.instCompactSpace`,
  `TopologicalSpace.ChabautyCloseds.instT2Space`, `TopologicalSpace.ChabautyCloseds.isClosed_le`,
  `TopologicalSpace.ChabautyCloseds.instSecondCountableTopology`,
  `TopologicalSpace.ChabautyCloseds.instMetrizableSpace`: universal compactness, Hausdorff
  separation, closed inclusion relation, second countability, and Urysohn metrizability.
- `TopologicalSpace.ChabautyCloseds.IsUpperSemicontinuous`,
  `TopologicalSpace.ChabautyCloseds.IsLowerSemicontinuous`,
  `TopologicalSpace.ChabautyCloseds.continuous_iff_isUpperSemicontinuous_and_isLowerSemicontinuous`,
  `TopologicalSpace.ChabautyCloseds.isLowerSemicontinuous_iff_of_isTopologicalBasis`,
  `TopologicalSpace.ChabautyCloseds.isLowerSemicontinuous_iff_forall_isOpen_isCompact_closure`,
  `TopologicalSpace.ChabautyCloseds.isOpen_compl_frontier_hitClosure`,
  `TopologicalSpace.ChabautyCloseds.IsUpperSemicontinuous` (`.le_of_tendsto`,
  `.isClosed_hitClosure`, `.dense_compl_frontier_hitClosure`,
  `.continuousAt_of_mem_iInter_compl_frontier`, `.mem_residual_continuousAt`,
  `.dense_setOf_continuousAt`, `.isGδ_and_dense_and_mem_residual_continuousAt`),
  `TopologicalSpace.ChabautyCloseds.isGδ_setOf_continuousAt`:
  semi-continuity criteria, upper semi-continuous limit bound, and Kuratowski's theorem.
- `TopologicalGroup.ChabautySubgroups`,
  `TopologicalGroup.ChabautySubgroups.orderIsoClosedSubgroup`,
  `TopologicalGroup.ChabautySubgroups.toChabautyCloseds`,
  `TopologicalGroup.ChabautySubgroups.isInducing_toChabautyCloseds`,
  `TopologicalGroup.ChabautySubgroups.isEmbedding_toChabautyCloseds`,
  `TopologicalGroup.ChabautySubgroups.isClosed_range_toChabautyCloseds`,
  `TopologicalGroup.ChabautySubgroups.isClosedEmbedding_toChabautyCloseds`,
  `TopologicalGroup.ChabautySubgroups.instCompactSpace`,
  `TopologicalGroup.ChabautySubgroups.instT2Space`,
  `TopologicalGroup.ChabautySubgroups.instSecondCountableTopology`,
  `TopologicalGroup.ChabautySubgroups.instMetrizableSpace`,
  `TopologicalGroup.ChabautySubgroups.isClosed_le_chabautySubgroups`,
  `TopologicalGroup.ChabautySubgroups.instMulAction`,
  `TopologicalGroup.ChabautySubgroups.instContinuousSMul`,
  `TopologicalGroup.stabilizerMap`, `TopologicalGroup.stabilizerMap_smul`,
  `TopologicalGroup.isUpperSemicontinuous_stabilizerMap`,
  `TopologicalGroup.continuous_stabilizerMap_iff_isLowerSemicontinuous`,
  `TopologicalGroup.continuous_stabilizerMap_iff_forall_isOpen_isCompact_closure`,
  `TopologicalGroup.mem_residual_continuousAt_stabilizerMap`,
  `TopologicalGroup.isGδ_setOf_continuousAt_stabilizerMap`,
  `TopologicalGroup.dense_setOf_continuousAt_stabilizerMap`,
  `TopologicalGroup.isGδ_and_dense_and_mem_residual_continuousAt_stabilizerMap`: Chabauty space of
  closed subgroups, continuous conjugation, stabilizer map, and Kuratowski corollaries.
- `TopologicalSpace.ChabautyCloseds.zeroSpike`, `TopologicalSpace.ChabautyCloseds.nonZeroSupport`,
  `TopologicalSpace.ChabautyCloseds.nontrivial_real`,
  `TopologicalGroup.ChabautySubgroups.nontrivial_multiplicative_real`: witnesses on `ℝ`.

## References

* Daniel W. van Wyk, Dana P. Williams, *Properties Preserved by Groupoid Equivalence*,
  arXiv:2203.15620 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology

private lemma exists_isOpen_prod_of_mem_open {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {S : Set (A × B)} (hS : IsOpen S) {a : A} {b : B} (hab : (a, b) ∈ S) :
    ∃ (U : Set A) (V : Set B), IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ b ∈ V ∧
      ∀ x ∈ U, ∀ y ∈ V, (x, y) ∈ S := by
  have hnhds : S ∈ 𝓝 (a, b) := hS.mem_nhds hab
  rw [nhds_prod_eq, mem_prod_iff] at hnhds
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV⟩ := hnhds
  obtain ⟨U, hUU₁, hUopen, haU⟩ := _root_.mem_nhds_iff.mp hU₁
  obtain ⟨V, hVV₁, hVopen, hbV⟩ := _root_.mem_nhds_iff.mp hV₁
  exact ⟨U, V, hUopen, haU, hVopen, hbV, fun x hx y hy ↦ hUV (mk_mem_prod (hUU₁ hx) (hVV₁ hy))⟩

namespace TopologicalSpace

/-! ### Chabauty–Fell hyperspace of closed subsets -/

/-- The **Chabauty–Fell hyperspace** $2^Y$ of all closed subsets of a topological space `Y`,
equipped with the Chabauty–Fell topology generated by missing compact sets and hitting open sets
(distinct from `Closeds Y`, which carries the Hausdorff metric topology). -/
@[ext]
structure ChabautyCloseds (Y : Type*) [TopologicalSpace Y] where
  /-- The underlying closed subset of `Y`. -/
  toCloseds : Closeds Y

namespace ChabautyCloseds

section CarrierOrder
variable {Y : Type*} [TopologicalSpace Y]

/-- `SetLike` instance identifying each element of `ChabautyCloseds Y` with its closed carrier. -/
instance instSetLike : SetLike (ChabautyCloseds Y) Y where
  coe F := F.toCloseds
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr; exact SetLike.coe_injective h

@[simp, grind =] theorem coe_toCloseds (F : ChabautyCloseds Y) : (F.toCloseds : Set Y) = F := rfl

@[simp, grind =] theorem coe_mk (C : Closeds Y) : ((⟨C⟩ : ChabautyCloseds Y) : Set Y) = C := rfl

@[simp, grind =] theorem mem_mk {C : Closeds Y} {y : Y} :
    y ∈ (⟨C⟩ : ChabautyCloseds Y) ↔ y ∈ C := Iff.rfl

/-- Recovering `toCloseds` from `ChabautyCloseds.mk`. -/
theorem toCloseds_mk (C : Closeds Y) : (⟨C⟩ : ChabautyCloseds Y).toCloseds = C := rfl

/-- Every element of `ChabautyCloseds Y` is a closed subset of `Y`. -/
theorem isClosed (F : ChabautyCloseds Y) : IsClosed (F : Set Y) := F.toCloseds.isClosed

/-- Complete lattice structure on `ChabautyCloseds Y` ordered by subset inclusion. -/
instance instCompleteLattice : CompleteLattice (ChabautyCloseds Y) where
  __ := PartialOrder.ofSetLike (ChabautyCloseds Y)
  sup F₁ F₂ := ⟨F₁.toCloseds ⊔ F₂.toCloseds⟩
  le_sup_left F₁ F₂ := le_sup_left (a := F₁.toCloseds) (b := F₂.toCloseds)
  le_sup_right F₁ F₂ := le_sup_right (a := F₁.toCloseds) (b := F₂.toCloseds)
  sup_le _ _ _ h₁ h₂ := @sup_le (Closeds Y) _ _ _ _ h₁ h₂
  inf F₁ F₂ := ⟨F₁.toCloseds ⊓ F₂.toCloseds⟩
  inf_le_left F₁ F₂ := inf_le_left (a := F₁.toCloseds) (b := F₂.toCloseds)
  inf_le_right F₁ F₂ := inf_le_right (a := F₁.toCloseds) (b := F₂.toCloseds)
  le_inf _ _ _ h₁ h₂ := @le_inf (Closeds Y) _ _ _ _ h₁ h₂
  sSup S := ⟨sSup (ChabautyCloseds.toCloseds '' S)⟩
  isLUB_sSup S := ⟨fun F hF ↦ le_sSup (s := ChabautyCloseds.toCloseds '' S) ⟨F, hF, rfl⟩,
    fun _ hF ↦ sSup_le (s := ChabautyCloseds.toCloseds '' S)
      (by rintro _ ⟨G, hG, rfl⟩; exact hF hG)⟩
  sInf S := ⟨sInf (ChabautyCloseds.toCloseds '' S)⟩
  isGLB_sInf S := ⟨fun F hF ↦ sInf_le (s := ChabautyCloseds.toCloseds '' S) ⟨F, hF, rfl⟩,
    fun _ hF ↦ le_sInf (s := ChabautyCloseds.toCloseds '' S)
      (by rintro _ ⟨G, hG, rfl⟩; exact hF hG)⟩
  top := ⟨⊤⟩
  le_top F := le_top (a := F.toCloseds)
  bot := ⟨⊥⟩
  bot_le F := bot_le (a := F.toCloseds)

/-- Default element of `ChabautyCloseds Y`, given by the empty closed subset `⊥`. -/
instance instInhabited : Inhabited (ChabautyCloseds Y) := ⟨⊥⟩

/-- Characterization of the order on `ChabautyCloseds Y` by subset inclusion. -/
theorem le_iff {F₁ F₂ : ChabautyCloseds Y} : F₁ ≤ F₂ ↔ (F₁ : Set Y) ⊆ F₂ := Iff.rfl

@[simp, grind =] theorem toCloseds_le_toCloseds {F₁ F₂ : ChabautyCloseds Y} :
    F₁.toCloseds ≤ F₂.toCloseds ↔ F₁ ≤ F₂ := Iff.rfl

@[simp, grind =] theorem coe_bot : ((⊥ : ChabautyCloseds Y) : Set Y) = ∅ := rfl

@[simp, grind .] theorem notMem_bot (y : Y) : y ∉ (⊥ : ChabautyCloseds Y) := id

@[simp, grind =] theorem coe_top : ((⊤ : ChabautyCloseds Y) : Set Y) = Set.univ := rfl

@[simp, grind .] theorem mem_top (y : Y) : y ∈ (⊤ : ChabautyCloseds Y) := trivial

@[simp, grind =] theorem coe_sup (F₁ F₂ : ChabautyCloseds Y) :
    ((F₁ ⊔ F₂ : ChabautyCloseds Y) : Set Y) = (F₁ : Set Y) ∪ F₂ := rfl

@[simp, grind =] theorem coe_inf (F₁ F₂ : ChabautyCloseds Y) :
    ((F₁ ⊓ F₂ : ChabautyCloseds Y) : Set Y) = (F₁ : Set Y) ∩ F₂ := rfl

@[simp, grind =] theorem coe_sInf (S : Set (ChabautyCloseds Y)) :
    ((sInf S : ChabautyCloseds Y) : Set Y) = ⋂ F ∈ S, (F : Set Y) :=
  (Closeds.coe_sInf (S := ChabautyCloseds.toCloseds '' S)).trans biInter_image

@[simp, grind =] theorem coe_sSup (S : Set (ChabautyCloseds Y)) :
    ((sSup S : ChabautyCloseds Y) : Set Y) = closure (⋃ F ∈ S, (F : Set Y)) := by
  refine (Closeds.coe_sSup (S := ChabautyCloseds.toCloseds '' S)).trans (congr_arg closure ?_)
  simp only [sUnion_image, biUnion_image, coe_toCloseds]

/-- Canonical order isomorphism between `ChabautyCloseds Y` and `TopologicalSpace.Closeds Y`. -/
def orderIsoCloseds : ChabautyCloseds Y ≃o Closeds Y where
  toFun F := F.toCloseds
  invFun C := ⟨C⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem orderIsoCloseds_apply (F : ChabautyCloseds Y) :
    orderIsoCloseds F = F.toCloseds := rfl

@[simp, grind =] theorem orderIsoCloseds_symm_apply (C : Closeds Y) :
    orderIsoCloseds.symm C = ⟨C⟩ := rfl

/-- Whenever `Y` is nonempty, `ChabautyCloseds Y` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial [Nonempty Y] : Nontrivial (ChabautyCloseds Y) :=
  ⟨⟨⊥, ⊤, fun h ↦ notMem_bot (Classical.arbitrary Y) (h ▸ mem_top _)⟩⟩

/-- Closed singleton `{y}` as an element of `ChabautyCloseds Y` when `Y` is a $T_1$ space. -/
def singleton [T1Space Y] (y : Y) : ChabautyCloseds Y := ⟨{y}⟩

/-- Definitional unfolding of `ChabautyCloseds.singleton`. -/
theorem singleton_def [T1Space Y] (y : Y) : singleton y = ⟨({y} : Closeds Y)⟩ := rfl

@[simp, grind =] theorem coe_singleton [T1Space Y] (y : Y) :
    ((singleton y : ChabautyCloseds Y) : Set Y) = {y} := rfl

@[simp, grind =] theorem mem_singleton [T1Space Y] {x y : Y} : x ∈ singleton y ↔ x = y := Iff.rfl

/-- `ChabautyCloseds.singleton` is injective on every $T_1$ space. -/
theorem singleton_injective [T1Space Y] : Injective (singleton : Y → ChabautyCloseds Y) :=
  fun _ _ h ↦ Set.singleton_injective (congr_arg (SetLike.coe : ChabautyCloseds Y → Set Y) h)

end CarrierOrder

section SubbasisTopology
variable {Y : Type*} [TopologicalSpace Y]

/-- The Chabauty–Fell miss set $O_K = \{F \in 2^Y \mid F \cap K = \emptyset\}$. -/
def chabautyMiss (K : Set Y) : Set (ChabautyCloseds Y) := {F | Disjoint (F : Set Y) K}

/-- Definitional unfolding of `ChabautyCloseds.chabautyMiss`. -/
theorem chabautyMiss_def (K : Set Y) :
    chabautyMiss K = {F : ChabautyCloseds Y | Disjoint (F : Set Y) K} := rfl

@[simp, grind =] theorem mem_chabautyMiss {K : Set Y} {F : ChabautyCloseds Y} :
    F ∈ chabautyMiss K ↔ Disjoint (F : Set Y) K := Iff.rfl

/-- The Chabauty–Fell hit set $O^U = \{F \in 2^Y \mid (F \cap U).\mathrm{Nonempty}\}$. -/
def chabautyHit (U : Set Y) : Set (ChabautyCloseds Y) := {F | ((F : Set Y) ∩ U).Nonempty}

/-- Definitional unfolding of `ChabautyCloseds.chabautyHit`. -/
theorem chabautyHit_def (U : Set Y) :
    chabautyHit U = {F : ChabautyCloseds Y | ((F : Set Y) ∩ U).Nonempty} := rfl

@[simp, grind =] theorem mem_chabautyHit {U : Set Y} {F : ChabautyCloseds Y} :
    F ∈ chabautyHit U ↔ ((F : Set Y) ∩ U).Nonempty := Iff.rfl

/-- Complement duality: `(chabautyMiss S)ᶜ = chabautyHit S`. -/
@[simp, grind =] theorem compl_chabautyMiss (S : Set Y) : (chabautyMiss S)ᶜ = chabautyHit S := by
  ext F; simp [Set.not_disjoint_iff_nonempty_inter]

/-- Complement duality: `(chabautyHit S)ᶜ = chabautyMiss S`. -/
@[simp, grind =] theorem compl_chabautyHit (S : Set Y) : (chabautyHit S)ᶜ = chabautyMiss S := by
  rw [← compl_chabautyMiss, compl_compl]

@[simp, grind =] theorem chabautyMiss_empty : chabautyMiss (∅ : Set Y) = Set.univ := by ext F; simp

@[simp, grind =] theorem chabautyHit_empty : chabautyHit (∅ : Set Y) = ∅ := by ext F; simp

/-- Antitonicity of `chabautyMiss` with respect to set inclusion. -/
theorem chabautyMiss_anti {K₁ K₂ : Set Y} (h : K₁ ⊆ K₂) : chabautyMiss K₂ ⊆ chabautyMiss K₁ :=
  fun _ hF ↦ hF.mono_right h

/-- Monotonicity of `chabautyHit` with respect to set inclusion. -/
theorem chabautyHit_mono {U₁ U₂ : Set Y} (h : U₁ ⊆ U₂) : chabautyHit U₁ ⊆ chabautyHit U₂ :=
  fun _ ⟨y, hyF, hyU⟩ ↦ ⟨y, hyF, h hyU⟩

@[simp, grind =] theorem chabautyMiss_union (K₁ K₂ : Set Y) :
    chabautyMiss (K₁ ∪ K₂) = chabautyMiss K₁ ∩ chabautyMiss K₂ := by ext F; simp

/-- `chabautyMiss` converts indexed unions into indexed intersections. -/
theorem chabautyMiss_iUnion {ι : Sort*} (K : ι → Set Y) :
    chabautyMiss (⋃ i, K i) = ⋂ i, chabautyMiss (K i) := by ext F; simp

/-- `chabautyMiss` converts bounded unions into bounded intersections. -/
theorem chabautyMiss_biUnion {ι : Type*} (s : Set ι) (K : ι → Set Y) :
    chabautyMiss (⋃ i ∈ s, K i) = ⋂ i ∈ s, chabautyMiss (K i) := by
  simp only [chabautyMiss_iUnion]

@[simp, grind =] theorem chabautyHit_union (U₁ U₂ : Set Y) :
    chabautyHit (U₁ ∪ U₂) = chabautyHit U₁ ∪ chabautyHit U₂ := by
  ext F; simp [inter_union_distrib_left, union_nonempty]

@[simp, grind =] theorem chabautyHit_iUnion {ι : Sort*} (U : ι → Set Y) :
    chabautyHit (⋃ i, U i) = ⋃ i, chabautyHit (U i) := by
  ext F; simp only [mem_chabautyHit, mem_iUnion]
  exact ⟨fun ⟨y, hyF, hyU⟩ ↦ let ⟨i, hyi⟩ := mem_iUnion.mp hyU; ⟨i, y, hyF, hyi⟩,
    fun ⟨i, y, hyF, hyi⟩ ↦ ⟨y, hyF, mem_iUnion.mpr ⟨i, hyi⟩⟩⟩

/-- `chabautyHit` distributes over bounded indexed unions. -/
theorem chabautyHit_biUnion {ι : Type*} (s : Set ι) (U : ι → Set Y) :
    chabautyHit (⋃ i ∈ s, U i) = ⋃ i ∈ s, chabautyHit (U i) := by
  simp only [chabautyHit_iUnion]

variable (Y) in
/-- Subbasis generating the Chabauty–Fell topology on `ChabautyCloseds Y`. -/
def chabautySubbasis : Set (Set (ChabautyCloseds Y)) :=
  {S | ∃ K : Set Y, IsCompact K ∧ S = chabautyMiss K} ∪
    {S | ∃ U : Set Y, IsOpen U ∧ S = chabautyHit U}

variable (Y) in
/-- Definitional unfolding of `ChabautyCloseds.chabautySubbasis`. -/
theorem chabautySubbasis_def :
    chabautySubbasis Y =
      {S | ∃ K : Set Y, IsCompact K ∧ S = chabautyMiss K} ∪
        {S | ∃ U : Set Y, IsOpen U ∧ S = chabautyHit U} := rfl

/-- The **Chabauty–Fell topology** on `ChabautyCloseds Y`, generated by missing compact subsets and
hitting open subsets of `Y`. -/
instance instTopologicalSpace : TopologicalSpace (ChabautyCloseds Y) :=
  generateFrom (chabautySubbasis Y)

/-- Explicit generator formula for `ChabautyCloseds.instTopologicalSpace`. -/
theorem topologicalSpace_eq_generateFrom :
    (inferInstance : TopologicalSpace (ChabautyCloseds Y)) =
      generateFrom (chabautySubbasis Y) := rfl

/-- `chabautyMiss K` is open in `ChabautyCloseds Y` whenever `K ⊆ Y` is compact. -/
theorem isOpen_chabautyMiss {K : Set Y} (hK : IsCompact K) : IsOpen (chabautyMiss K) :=
  isOpen_generateFrom_of_mem (Or.inl ⟨K, hK, rfl⟩)

/-- `chabautyHit U` is open in `ChabautyCloseds Y` whenever `U ⊆ Y` is open. -/
theorem isOpen_chabautyHit {U : Set Y} (hU : IsOpen U) : IsOpen (chabautyHit U) :=
  isOpen_generateFrom_of_mem (Or.inr ⟨U, hU, rfl⟩)

/-- `chabautyHit K` is closed in `ChabautyCloseds Y` whenever `K ⊆ Y` is compact. -/
theorem isClosed_chabautyHit {K : Set Y} (hK : IsCompact K) : IsClosed (chabautyHit K) :=
  compl_chabautyMiss K ▸ (isOpen_chabautyMiss hK).isClosed_compl

/-- `chabautyMiss U` is closed in `ChabautyCloseds Y` whenever `U ⊆ Y` is open. -/
theorem isClosed_chabautyMiss {U : Set Y} (hU : IsOpen U) : IsClosed (chabautyMiss U) :=
  compl_chabautyHit U ▸ (isOpen_chabautyHit hU).isClosed_compl

/-- Basic Chabauty–Fell set `chabautyMiss K ∩ ⋂ i, chabautyHit (O i)` indexed by one miss set `K`
and `n` hit sets `O : Fin n → Set Y`. -/
def chabautyBasic (K : Set Y) {n : ℕ} (O : Fin n → Set Y) : Set (ChabautyCloseds Y) :=
  chabautyMiss K ∩ ⋂ i, chabautyHit (O i)

/-- Definitional unfolding of `ChabautyCloseds.chabautyBasic`. -/
theorem chabautyBasic_def (K : Set Y) {n : ℕ} (O : Fin n → Set Y) :
    chabautyBasic K O = chabautyMiss K ∩ ⋂ i, chabautyHit (O i) := rfl

@[simp, grind =] theorem mem_chabautyBasic {K : Set Y} {n : ℕ} {O : Fin n → Set Y}
    {F : ChabautyCloseds Y} :
    F ∈ chabautyBasic K O ↔ Disjoint (F : Set Y) K ∧ ∀ i, ((F : Set Y) ∩ O i).Nonempty := by
  simp [chabautyBasic]

/-- Every `chabautyBasic K O` with compact `K` and open `O i` is open in `ChabautyCloseds Y`. -/
theorem isOpen_chabautyBasic {K : Set Y} (hK : IsCompact K) {n : ℕ} {O : Fin n → Set Y}
    (hO : ∀ i, IsOpen (O i)) : IsOpen (chabautyBasic K O) :=
  (isOpen_chabautyMiss hK).inter (isOpen_iInter_of_finite fun i ↦ isOpen_chabautyHit (hO i))

private lemma sInter_finite_subbasis_eq_chabautyBasic {f : Set (Set (ChabautyCloseds Y))}
    (hf : f.Finite) (hsub : f ⊆ chabautySubbasis Y) :
    ∃ (K : Set Y) (n : ℕ) (O : Fin n → Set Y),
      IsCompact K ∧ (∀ i, IsOpen (O i)) ∧ ⋂₀ f = chabautyBasic K O := by
  induction f, hf using Set.Finite.induction_on with
  | empty =>
    refine ⟨∅, 0, Fin.elim0, isCompact_empty, fun i ↦ i.elim0, ?_⟩
    ext F; simp [chabautyBasic]
  | @insert S f _ _ ih =>
    obtain ⟨K, n, O, hK, hO, hEq⟩ := ih (subset_trans (subset_insert S f) hsub)
    rcases hsub (mem_insert S f) with ⟨K₀, hK₀, rfl⟩ | ⟨U₀, hU₀, rfl⟩
    · refine ⟨K₀ ∪ K, n, O, hK₀.union hK, hO, ?_⟩
      rw [sInter_insert, hEq, chabautyBasic_def, chabautyBasic_def, chabautyMiss_union, inter_assoc]
    · refine ⟨K, n + 1, Fin.cons U₀ O, hK, Fin.cons hU₀ hO, ?_⟩
      rw [sInter_insert, hEq]; ext F; simp [chabautyBasic, Fin.forall_fin_succ, and_left_comm]

/-- Basic sets `chabautyBasic K O` with `K` compact and `O i` open form a topological basis for
`ChabautyCloseds Y`. -/
theorem isTopologicalBasis_chabautyBasic :
    IsTopologicalBasis
      {B : Set (ChabautyCloseds Y) | ∃ (K : Set Y) (n : ℕ) (O : Fin n → Set Y),
        IsCompact K ∧ (∀ i, IsOpen (O i)) ∧ B = chabautyBasic K O} := by
  have hsub := isTopologicalBasis_of_subbasis (topologicalSpace_eq_generateFrom (Y := Y))
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun F W hFW hW ↦ ?_
  · rintro _ ⟨K, n, O, hK, hO, rfl⟩; exact isOpen_chabautyBasic hK hO
  · obtain ⟨B, ⟨f, ⟨hff, hsubf⟩, rfl⟩, hFB, hBW⟩ := hsub.exists_subset_of_mem_open hFW hW
    obtain ⟨K, n, O, hK, hO, hEq⟩ := sInter_finite_subbasis_eq_chabautyBasic hff hsubf
    exact ⟨chabautyBasic K O, ⟨K, n, O, hK, hO, rfl⟩, hEq ▸ hFB, hEq ▸ hBW⟩

/-- **Neighborhood basis characterization in `ChabautyCloseds Y`**: `W ∈ 𝓝 F` iff `W` contains a
basic open set `chabautyMiss K ∩ ⋂ i, chabautyHit (O i)` around `F` with `K` compact and each
`O i` open. -/
theorem mem_nhds_iff {F : ChabautyCloseds Y} {W : Set (ChabautyCloseds Y)} :
    W ∈ 𝓝 F ↔ ∃ (K : Set Y) (n : ℕ) (O : Fin n → Set Y),
      IsCompact K ∧ (∀ i, IsOpen (O i)) ∧
      F ∈ chabautyMiss K ∩ (⋂ i, chabautyHit (O i)) ∧
      chabautyMiss K ∩ (⋂ i, chabautyHit (O i)) ⊆ W := by
  rw [isTopologicalBasis_chabautyBasic.mem_nhds_iff]
  exact ⟨fun ⟨_, ⟨K, n, O, hK, hO, rfl⟩, hFB, hBW⟩ ↦ ⟨K, n, O, hK, hO, hFB, hBW⟩,
    fun ⟨K, n, O, hK, hO, hFB, hBW⟩ ↦ ⟨chabautyBasic K O, ⟨K, n, O, hK, hO, rfl⟩, hFB, hBW⟩⟩

/-- **Filter convergence characterization in `ChabautyCloseds Y`** in terms of compact miss sets
and open hit sets. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → ChabautyCloseds Y}
    {F : ChabautyCloseds Y} :
    Tendsto f l (𝓝 F) ↔
      (∀ K : Set Y, IsCompact K → Disjoint (F : Set Y) K →
        ∀ᶠ i in l, Disjoint (f i : Set Y) K) ∧
      (∀ U : Set Y, IsOpen U → ((F : Set Y) ∩ U).Nonempty →
        ∀ᶠ i in l, ((f i : Set Y) ∩ U).Nonempty) := by
  rw [tendsto_nhds_generateFrom_iff (g := chabautySubbasis Y)]
  refine ⟨fun h ↦ ⟨fun K hK hFK ↦ h _ (Or.inl ⟨K, hK, rfl⟩) hFK,
      fun U hU hFU ↦ h _ (Or.inr ⟨U, hU, rfl⟩) hFU⟩, ?_⟩
  rintro ⟨h1, h2⟩ S (⟨K, hK, rfl⟩ | ⟨U, hU, rfl⟩) hFS
  · exact h1 K hK hFS
  · exact h2 U hU hFS

/-- Over a Hausdorff space `Y`, the singleton map `y ↦ ⟨{y}⟩` into `ChabautyCloseds Y` is
continuous. -/
theorem continuous_singleton [T2Space Y] : Continuous (singleton : Y → ChabautyCloseds Y) := by
  rw [continuous_generateFrom_iff]
  rintro S (⟨K, hK, rfl⟩ | ⟨U, hU, rfl⟩)
  · rw [show (singleton : Y → ChabautyCloseds Y) ⁻¹' chabautyMiss K = Kᶜ by ext y; simp]
    exact hK.isClosed.isOpen_compl
  · rw [show (singleton : Y → ChabautyCloseds Y) ⁻¹' chabautyHit U = U by ext y; simp]
    exact hU

end SubbasisTopology

/-! ### Universal compactness, separation, closed inclusion, and metrizability -/

section Compactness
variable {Y : Type*} [TopologicalSpace Y]

/-- **Universal compactness of the Chabauty–Fell hyperspace**: for *every* topological space `Y`
(without any separation or local compactness assumptions), `ChabautyCloseds Y` is compact, proved
via the Kuratowski ultrafilter limit `F = {y | ∀ U ∈ 𝓝 y, {A | (A ∩ U).Nonempty} ∈ 𝒰}`. -/
instance instCompactSpace : CompactSpace (ChabautyCloseds Y) := by
  rw [← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds]
  intro 𝒰 _
  let S : Set Y := {y : Y | ∀ V ∈ 𝓝 y, chabautyHit V ∈ (𝒰 : Filter (ChabautyCloseds Y))}
  have hS_closed : IsClosed S := by
    rw [isClosed_iff_nhds]
    intro y hy V hV
    obtain ⟨O, hOV, hOopen, hyO⟩ := _root_.mem_nhds_iff.mp hV
    obtain ⟨z, hzO, hzS⟩ := hy O (hOopen.mem_nhds hyO)
    exact Filter.mem_of_superset (hzS O (hOopen.mem_nhds hzO)) (chabautyHit_mono hOV)
  let F : ChabautyCloseds Y := ⟨⟨S, hS_closed⟩⟩
  refine ⟨F, mem_univ F, ?_⟩
  rw [← tendsto_id', tendsto_nhds_iff]
  constructor
  · intro K hK hFK
    have hnot : ∀ y : K, ∃ W : Set Y, IsOpen W ∧ (y : Y) ∈ W ∧
        chabautyMiss W ∈ (𝒰 : Filter (ChabautyCloseds Y)) := by
      intro ⟨y, hyK⟩
      have hyS : y ∉ S := fun hyS ↦ Disjoint.le_bot hFK ⟨hyS, hyK⟩
      simp only [S, mem_ofPred_eq, not_forall] at hyS
      obtain ⟨V, hVnhds, hVnot⟩ := hyS
      obtain ⟨W, hWV, hWopen, hyW⟩ := _root_.mem_nhds_iff.mp hVnhds
      have hWnot : chabautyHit W ∉ (𝒰 : Filter (ChabautyCloseds Y)) :=
        fun hW ↦ hVnot (Filter.mem_of_superset hW (chabautyHit_mono hWV))
      exact ⟨W, hWopen, hyW, compl_chabautyHit W ▸ Ultrafilter.compl_mem_iff_notMem.mpr hWnot⟩
    choose W hWopen hyW hWmem using hnot
    obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover W hWopen
      (fun z hzK ↦ mem_iUnion.mpr ⟨⟨z, hzK⟩, hyW ⟨z, hzK⟩⟩)
    have hinter : (⋂ y ∈ (t : Set K), chabautyMiss (W y)) ∈ (𝒰 : Filter (ChabautyCloseds Y)) :=
      (biInter_mem t.finite_toSet).mpr fun y _ ↦ hWmem y
    rw [← chabautyMiss_biUnion] at hinter
    exact Filter.mem_of_superset hinter (chabautyMiss_anti ht_sub)
  · intro U hU ⟨y, hyS, hyU⟩
    exact hyS U (hU.mem_nhds hyU)

end Compactness

section SeparationMetrizable
variable {Y : Type*} [TopologicalSpace Y]

/-- When `Y` is locally compact (every neighborhood contains a compact neighborhood; in particular
whenever `[LocallyCompactSpace Y] [T2Space Y]`), the inclusion relation
`{(A, B) : ChabautyCloseds Y × ChabautyCloseds Y | A ≤ B}` is closed. -/
theorem isClosed_le [LocallyCompactSpace Y] :
    IsClosed {p : ChabautyCloseds Y × ChabautyCloseds Y | p.1 ≤ p.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨A, B⟩ hAB
  simp only [mem_compl_iff, mem_ofPred_eq, le_iff, not_subset] at hAB
  obtain ⟨y, hyA, hyB⟩ := hAB
  obtain ⟨K, hK, hyInt, hKB⟩ := exists_compact_subset B.isClosed.isOpen_compl hyB
  refine ⟨chabautyHit (interior K) ×ˢ chabautyMiss K, ?_,
    (isOpen_chabautyHit isOpen_interior).prod (isOpen_chabautyMiss hK),
    ⟨⟨y, hyA, hyInt⟩, disjoint_compl_right.mono_right hKB⟩⟩
  rintro ⟨A', B'⟩ ⟨⟨z, hzA', hzInt⟩, hB'K⟩ hle
  exact Disjoint.notMem_of_mem_left hB'K (hle hzA') (interior_subset hzInt)

/-- When `Y` is locally compact (in particular whenever `[LocallyCompactSpace Y] [T2Space Y]`),
`ChabautyCloseds Y` is a Hausdorff (`T2Space`) topological space. -/
instance instT2Space [LocallyCompactSpace Y] : T2Space (ChabautyCloseds Y) := by
  rw [t2Space_iff_disjoint_nhds]
  intro F₁ F₂ hne
  have hsep : ∀ {A B : ChabautyCloseds Y}, ¬ A ≤ B → Disjoint (𝓝 A) (𝓝 B) := by
    intro A B hAB
    rw [le_iff, not_subset] at hAB
    obtain ⟨y, hyA, hyB⟩ := hAB
    obtain ⟨K, hK, hyInt, hKB⟩ := exists_compact_subset B.isClosed.isOpen_compl hyB
    refine Filter.disjoint_iff.mpr
      ⟨chabautyHit (interior K), (isOpen_chabautyHit isOpen_interior).mem_nhds ⟨y, hyA, hyInt⟩,
        chabautyMiss K, (isOpen_chabautyMiss hK).mem_nhds (disjoint_compl_right.mono_right hKB),
        Set.disjoint_left.mpr fun C ⟨z, hzC, hzInt⟩ hCK ↦
          Disjoint.notMem_of_mem_left hCK hzC (interior_subset hzInt)⟩
  by_cases h12 : F₁ ≤ F₂
  · exact (hsep fun h21 ↦ hne (le_antisymm h12 h21)).symm
  · exact hsep h12

private lemma exists_countable_basis_isCompact_closure [LocallyCompactSpace Y] [R1Space Y]
    [SecondCountableTopology Y] :
    ∃ B₀ : Set (Set Y), B₀.Countable ∧ (∀ V ∈ B₀, IsCompact (closure V)) ∧
      IsTopologicalBasis B₀ := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := exists_countable_basis Y
  refine ⟨{V ∈ B | IsCompact (closure V)}, hB_count.mono (sep_subset _ _), fun _ hV ↦ hV.2,
    isTopologicalBasis_of_isOpen_of_nhds (fun _ hV ↦ hB_basis.isOpen hV.1) fun y W hyW hW ↦ ?_⟩
  obtain ⟨O, hOopen, hyO, hclO, hKO⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hW (singleton_subset_iff.mpr hyW)
  obtain ⟨V, hVB, hyV, hVO⟩ := hB_basis.mem_nhds_iff.mp (hOopen.mem_nhds (hyO rfl))
  have hclV : closure V ⊆ closure O := closure_mono hVO
  exact ⟨V, ⟨hVB, hKO.of_isClosed_subset isClosed_closure hclV⟩,
    hyV, subset_closure.trans (hclV.trans hclO)⟩

/-- When `Y` is locally compact, `R1Space` (e.g. `T2Space`), and second countable, the
Chabauty–Fell hyperspace `ChabautyCloseds Y` is second countable. -/
instance instSecondCountableTopology [LocallyCompactSpace Y] [R1Space Y]
    [SecondCountableTopology Y] : SecondCountableTopology (ChabautyCloseds Y) := by
  obtain ⟨B₀, hB₀_count, hB₀_comp, hB₀_basis⟩ := exists_countable_basis_isCompact_closure (Y := Y)
  let finSub : Set (Set (Set Y)) := {F | F.Finite ∧ F ⊆ B₀}
  have hfinSub_count : finSub.Countable := Set.countable_ofPred_finite_subset hB₀_count
  let 𝒦 : Set (Set Y) := (fun F : Set (Set Y) ↦ ⋃ V ∈ F, closure V) '' finSub
  have h𝒦_compact : ∀ K ∈ 𝒦, IsCompact K := by
    rintro K ⟨F, ⟨hFfin, hFB₀⟩, rfl⟩
    exact hFfin.isCompact_biUnion fun V hV ↦ hB₀_comp V (hFB₀ hV)
  let S₀ : Set (Set (ChabautyCloseds Y)) := (chabautyMiss '' 𝒦) ∪ (chabautyHit '' B₀)
  have hS₀_count : S₀.Countable := ((hfinSub_count.image _).image _).union (hB₀_count.image _)
  refine ⟨⟨S₀, hS₀_count, le_antisymm ?_ ?_⟩⟩
  · rw [le_generateFrom_iff_subset_isOpen]
    rintro A (⟨K, hK, rfl⟩ | ⟨V, hV, rfl⟩)
    · exact isOpen_chabautyMiss (h𝒦_compact K hK)
    · exact isOpen_chabautyHit (hB₀_basis.isOpen hV)
  · change generateFrom S₀ ≤ generateFrom (chabautySubbasis Y)
    rw [le_generateFrom_iff_subset_isOpen]
    rintro A (⟨K, hK, rfl⟩ | ⟨U, hU, rfl⟩)
    · change IsOpen[generateFrom S₀] (chabautyMiss K)
      rw [@isOpen_iff_forall_mem_open _ (generateFrom S₀)]
      intro F hFK
      have hsub : K ⊆ (F : Set Y)ᶜ := disjoint_left.mp hFK.symm
      have hcover : ∀ y : K, ∃ V ∈ B₀, (y : Y) ∈ V ∧ closure V ⊆ (F : Set Y)ᶜ := by
        intro ⟨y, hyK⟩
        obtain ⟨O, hOopen, hyO, hclO, -⟩ := exists_open_between_and_isCompact_closure
          isCompact_singleton F.isClosed.isOpen_compl (singleton_subset_iff.mpr (hsub hyK))
        obtain ⟨V, hVB₀, hyV, hVO⟩ := hB₀_basis.mem_nhds_iff.mp (hOopen.mem_nhds (hyO rfl))
        exact ⟨V, hVB₀, hyV, (closure_mono hVO).trans hclO⟩
      choose V hVB₀ hyV hclV using hcover
      obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover V (fun y ↦ hB₀_basis.isOpen (hVB₀ y))
        (fun z hzK ↦ mem_iUnion.mpr ⟨⟨z, hzK⟩, hyV ⟨z, hzK⟩⟩)
      let F₀ : Set (Set Y) := V '' (t : Set K)
      have hF₀_mem : F₀ ∈ finSub := ⟨t.finite_toSet.image V, by rintro _ ⟨y, -, rfl⟩; exact hVB₀ y⟩
      let K' : Set Y := ⋃ U' ∈ F₀, closure U'
      have hKK' : K ⊆ K' := fun z hzK ↦ by
        obtain ⟨y, hyt, hzV⟩ := mem_iUnion₂.mp (ht_sub hzK)
        exact mem_biUnion ⟨y, hyt, rfl⟩ (subset_closure hzV)
      have hFK' : F ∈ chabautyMiss K' := by
        rw [mem_chabautyMiss, disjoint_right]
        intro z hzK' hzF
        obtain ⟨_, ⟨y, -, rfl⟩, hzcl⟩ := mem_iUnion₂.mp hzK'
        exact hclV y hzcl hzF
      exact ⟨chabautyMiss K', chabautyMiss_anti hKK',
        isOpen_generateFrom_of_mem (Or.inl ⟨K', ⟨F₀, hF₀_mem, rfl⟩, rfl⟩), hFK'⟩
    · change IsOpen[generateFrom S₀] (chabautyHit U)
      have hU_eq : U = ⋃ V ∈ {V ∈ B₀ | V ⊆ U}, V := Subset.antisymm
        (fun y hyU ↦ let ⟨V, hVB, hyV, hVU⟩ := hB₀_basis.exists_subset_of_mem_open hyU hU
          mem_iUnion₂.mpr ⟨V, ⟨hVB, hVU⟩, hyV⟩)
        (iUnion₂_subset fun _ hV ↦ hV.2)
      rw [hU_eq, chabautyHit_biUnion]
      exact @isOpen_iUnion _ _ (generateFrom S₀) _ fun V ↦
        @isOpen_iUnion _ _ (generateFrom S₀) _ fun hV ↦
          isOpen_generateFrom_of_mem (Or.inr ⟨V, hV.1, rfl⟩)

/-- **Urysohn metrizability of `ChabautyCloseds Y`**: when `Y` is locally compact, `R1Space`
(e.g. `T2Space`), and second countable, `ChabautyCloseds Y` is metrizable (`MetrizableSpace`). -/
instance instMetrizableSpace [LocallyCompactSpace Y] [R1Space Y] [SecondCountableTopology Y] :
    MetrizableSpace (ChabautyCloseds Y) := inferInstance

end SeparationMetrizable

/-! ### Upper & lower semi-continuity and Kuratowski's continuity theorem -/

section Semicontinuity
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed-set-valued map `φ : X → ChabautyCloseds Y` is **upper semi-continuous** if
`φ ⁻¹' chabautyMiss K` is open for every compact subset `K ⊆ Y`. -/
def IsUpperSemicontinuous (φ : X → ChabautyCloseds Y) : Prop :=
  ∀ K : Set Y, IsCompact K → IsOpen (φ ⁻¹' chabautyMiss K)

/-- Definitional unfolding of `ChabautyCloseds.IsUpperSemicontinuous`. -/
theorem isUpperSemicontinuous_def (φ : X → ChabautyCloseds Y) :
    IsUpperSemicontinuous φ = ∀ K : Set Y, IsCompact K → IsOpen (φ ⁻¹' chabautyMiss K) := rfl

@[simp, grind =] theorem isUpperSemicontinuous_iff {φ : X → ChabautyCloseds Y} :
    IsUpperSemicontinuous φ ↔ ∀ K : Set Y, IsCompact K → IsOpen (φ ⁻¹' chabautyMiss K) := Iff.rfl

/-- A closed-set-valued map `φ : X → ChabautyCloseds Y` is **lower semi-continuous** if
`φ ⁻¹' chabautyHit U` is open for every open subset `U ⊆ Y`. -/
def IsLowerSemicontinuous (φ : X → ChabautyCloseds Y) : Prop :=
  ∀ U : Set Y, IsOpen U → IsOpen (φ ⁻¹' chabautyHit U)

/-- Definitional unfolding of `ChabautyCloseds.IsLowerSemicontinuous`. -/
theorem isLowerSemicontinuous_def (φ : X → ChabautyCloseds Y) :
    IsLowerSemicontinuous φ = ∀ U : Set Y, IsOpen U → IsOpen (φ ⁻¹' chabautyHit U) := rfl

@[simp, grind =] theorem isLowerSemicontinuous_iff {φ : X → ChabautyCloseds Y} :
    IsLowerSemicontinuous φ ↔ ∀ U : Set Y, IsOpen U → IsOpen (φ ⁻¹' chabautyHit U) := Iff.rfl

/-- `φ : X → ChabautyCloseds Y` is continuous iff it is both upper and lower semi-continuous. -/
theorem continuous_iff_isUpperSemicontinuous_and_isLowerSemicontinuous
    {φ : X → ChabautyCloseds Y} :
    Continuous φ ↔ IsUpperSemicontinuous φ ∧ IsLowerSemicontinuous φ := by
  rw [continuous_generateFrom_iff]
  refine ⟨fun h ↦ ⟨fun K hK ↦ h _ (Or.inl ⟨K, hK, rfl⟩), fun U hU ↦ h _ (Or.inr ⟨U, hU, rfl⟩)⟩, ?_⟩
  rintro ⟨hUsc, hLsc⟩ S (⟨K, hK, rfl⟩ | ⟨U, hU, rfl⟩)
  · exact hUsc K hK
  · exact hLsc U hU

/-- Every continuous map into `ChabautyCloseds Y` is upper semi-continuous. -/
theorem _root_.Continuous.isUpperSemicontinuous {φ : X → ChabautyCloseds Y} (hφ : Continuous φ) :
    IsUpperSemicontinuous φ :=
  (continuous_iff_isUpperSemicontinuous_and_isLowerSemicontinuous.mp hφ).1

/-- Every continuous map into `ChabautyCloseds Y` is lower semi-continuous. -/
theorem _root_.Continuous.isLowerSemicontinuous {φ : X → ChabautyCloseds Y} (hφ : Continuous φ) :
    IsLowerSemicontinuous φ :=
  (continuous_iff_isUpperSemicontinuous_and_isLowerSemicontinuous.mp hφ).2

/-- `φ` is upper semi-continuous iff `φ ⁻¹' chabautyHit K` is closed for every compact `K ⊆ Y`. -/
theorem isUpperSemicontinuous_iff_isClosed_preimage_chabautyHit {φ : X → ChabautyCloseds Y} :
    IsUpperSemicontinuous φ ↔ ∀ K : Set Y, IsCompact K → IsClosed (φ ⁻¹' chabautyHit K) := by
  refine forall₂_congr fun K _ ↦ ?_
  rw [← isOpen_compl_iff, ← preimage_compl, compl_chabautyHit]

/-- Given a topological basis `ℬ` of `Y`, `φ` is lower semi-continuous iff `φ ⁻¹' chabautyHit B`
is open for every `B ∈ ℬ`. -/
theorem isLowerSemicontinuous_iff_of_isTopologicalBasis {ℬ : Set (Set Y)}
    (hℬ : IsTopologicalBasis ℬ) {φ : X → ChabautyCloseds Y} :
    IsLowerSemicontinuous φ ↔ ∀ B ∈ ℬ, IsOpen (φ ⁻¹' chabautyHit B) := by
  refine ⟨fun h B hB ↦ h B (hℬ.isOpen hB), fun h U hU ↦ ?_⟩
  have hU_eq : U = ⋃ B ∈ {B ∈ ℬ | B ⊆ U}, B := Subset.antisymm
    (fun y hyU ↦ let ⟨B, hB, hyB, hBU⟩ := hℬ.exists_subset_of_mem_open hyU hU
      mem_iUnion₂.mpr ⟨B, ⟨hB, hBU⟩, hyB⟩)
    (iUnion₂_subset fun _ hB ↦ hB.2)
  rw [hU_eq, chabautyHit_biUnion, preimage_iUnion₂]
  exact isOpen_biUnion fun B hB ↦ h B hB.1

private lemma isTopologicalBasis_isOpen_isCompact_closure [LocallyCompactSpace Y] [R1Space Y] :
    IsTopologicalBasis {O : Set Y | IsOpen O ∧ IsCompact (closure O)} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hO ↦ hO.1) fun y U hyU hU ↦ ?_
  obtain ⟨O, hOopen, hyO, hclO, hKO⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hU (singleton_subset_iff.mpr hyU)
  exact ⟨O, ⟨hOopen, hKO⟩, hyO rfl, subset_closure.trans hclO⟩

/-- Over a locally compact `R1Space` (e.g. `T2Space`), `φ` is lower semi-continuous iff
`{x | ((φ x : Set Y) ∩ O).Nonempty}` is open for every relatively compact open set `O ⊆ Y`. -/
theorem isLowerSemicontinuous_iff_forall_isOpen_isCompact_closure [LocallyCompactSpace Y]
    [R1Space Y] {φ : X → ChabautyCloseds Y} :
    IsLowerSemicontinuous φ ↔
      ∀ O : Set Y, IsOpen O → IsCompact (closure O) → IsOpen (φ ⁻¹' chabautyHit O) := by
  rw [isLowerSemicontinuous_iff_of_isTopologicalBasis isTopologicalBasis_isOpen_isCompact_closure]
  exact ⟨fun h O hO hK ↦ h O ⟨hO, hK⟩, fun h O ⟨hO, hK⟩ ↦ h O hO hK⟩

/-- **Upper semi-continuous limit inequality**: if `Y` is locally compact (every neighborhood
contains a compact neighborhood), `φ : X → ChabautyCloseds Y` is upper semi-continuous, `u → x₀`
along a nontrivial filter `l`, and `φ ∘ u → F` in `ChabautyCloseds Y`, then `F ≤ φ x₀`. -/
theorem IsUpperSemicontinuous.le_of_tendsto [LocallyCompactSpace Y] {φ : X → ChabautyCloseds Y}
    (hφ : IsUpperSemicontinuous φ) {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → X} {x₀ : X}
    {F : ChabautyCloseds Y} (hu : Tendsto u l (𝓝 x₀)) (hF : Tendsto (φ ∘ u) l (𝓝 F)) :
    F ≤ φ x₀ := by
  intro y hyF
  by_contra hy_not
  obtain ⟨K, hK, hyInt, hKcompl⟩ := exists_compact_subset (φ x₀).isClosed.isOpen_compl hy_not
  have hx₀ : x₀ ∈ φ ⁻¹' chabautyMiss K := disjoint_compl_right.mono_right hKcompl
  have hev_miss : ∀ᶠ i in l, Disjoint (φ (u i) : Set Y) K :=
    hu.eventually ((hφ K hK).mem_nhds hx₀)
  have hev_hit : ∀ᶠ i in l, ((φ (u i) : Set Y) ∩ interior K).Nonempty :=
    (tendsto_nhds_iff.mp hF).2 (interior K) isOpen_interior ⟨y, hyF, hyInt⟩
  obtain ⟨i, hmiss, z, hzφ, hzInt⟩ := (hev_miss.and hev_hit).exists
  exact Disjoint.notMem_of_mem_left hmiss hzφ (interior_subset hzInt)

end Semicontinuity

section Kuratowski
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `φ : X → ChabautyCloseds Y` is upper semi-continuous and `closure U` is compact, then the
incidence locus `{x : X | ((φ x : Set Y) ∩ closure U).Nonempty}` is closed in `X`. -/
theorem IsUpperSemicontinuous.isClosed_hitClosure {φ : X → ChabautyCloseds Y}
    (hφ : IsUpperSemicontinuous φ) {U : Set Y} (hU : IsCompact (closure U)) :
    IsClosed {x : X | ((φ x : Set Y) ∩ closure U).Nonempty} :=
  isUpperSemicontinuous_iff_isClosed_preimage_chabautyHit.mp hφ (closure U) hU

/-- The complement `(frontier {x | ((φ x : Set Y) ∩ closure U).Nonempty})ᶜ` is open in `X`. -/
theorem isOpen_compl_frontier_hitClosure (φ : X → ChabautyCloseds Y) (U : Set Y) :
    IsOpen (frontier {x : X | ((φ x : Set Y) ∩ closure U).Nonempty})ᶜ :=
  isClosed_frontier.isOpen_compl

/-- If `φ : X → ChabautyCloseds Y` is upper semi-continuous and `closure U` is compact, then
`(frontier {x | ((φ x : Set Y) ∩ closure U).Nonempty})ᶜ` is dense in `X`. -/
theorem IsUpperSemicontinuous.dense_compl_frontier_hitClosure {φ : X → ChabautyCloseds Y}
    (hφ : IsUpperSemicontinuous φ) {U : Set Y} (hU : IsCompact (closure U)) :
    Dense (frontier {x : X | ((φ x : Set Y) ∩ closure U).Nonempty})ᶜ := fun _ ↦ by
  simp [closure_compl, interior_frontier (hφ.isClosed_hitClosure hU)]

/-- **Kuratowski's continuity-point theorem (basis form)**: let `Y` be locally compact and
`R1Space` (e.g. `T2Space`), let `φ : X → ChabautyCloseds Y` be upper semi-continuous, and let
`U : ι → Set Y` be a family of subsets whose range is a topological basis of `Y`. Setting
`X_i = {x : X | ((φ x : Set Y) ∩ closure (U i)).Nonempty}`, `φ` is continuous at every point of
`⋂ i, (frontier X_i)ᶜ`. -/
theorem IsUpperSemicontinuous.continuousAt_of_mem_iInter_compl_frontier [LocallyCompactSpace Y]
    [R1Space Y] {φ : X → ChabautyCloseds Y} (hφ : IsUpperSemicontinuous φ) {ι : Type*}
    {U : ι → Set Y} (hBasis : IsTopologicalBasis (Set.range U)) {x : X}
    (hx : x ∈ ⋂ i : ι, (frontier {x' : X | ((φ x' : Set Y) ∩ closure (U i)).Nonempty})ᶜ) :
    ContinuousAt φ x := by
  rw [ContinuousAt, tendsto_nhds_iff]
  refine ⟨fun K hK hφxK ↦ (hφ K hK).mem_nhds hφxK, fun W hW ⟨y, hyφ, hyW⟩ ↦ ?_⟩
  obtain ⟨V, hVopen, hyV, hclV, -⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hW (singleton_subset_iff.mpr hyW)
  obtain ⟨_, ⟨i, rfl⟩, hyUi, hUiV⟩ := hBasis.exists_subset_of_mem_open (hyV rfl) hVopen
  have hclUiW : closure (U i) ⊆ W := (closure_mono hUiV).trans hclV
  let Xi : Set X := {x' : X | ((φ x' : Set Y) ∩ closure (U i)).Nonempty}
  have hxInt : x ∈ interior Xi := by
    by_contra hxNotInt
    exact mem_iInter.mp hx i ⟨subset_closure ⟨y, hyφ, subset_closure hyUi⟩, hxNotInt⟩
  filter_upwards [isOpen_interior.mem_nhds hxInt] with x' hx'
  obtain ⟨z, hzφ, hzcl⟩ := interior_subset hx'
  exact ⟨z, hzφ, hclUiW hzcl⟩

/-- **Kuratowski's continuity-point theorem (comeager / residual form)**: when `Y` is locally
compact, `R1Space` (e.g. `T2Space`), and second countable, the continuity locus
`{x : X | ContinuousAt φ x}` of any upper semi-continuous map `φ : X → ChabautyCloseds Y` belongs
to `residual X` (is comeager in `X`). -/
theorem IsUpperSemicontinuous.mem_residual_continuousAt [LocallyCompactSpace Y] [R1Space Y]
    [SecondCountableTopology Y] {φ : X → ChabautyCloseds Y} (hφ : IsUpperSemicontinuous φ) :
    {x : X | ContinuousAt φ x} ∈ residual X := by
  obtain ⟨B₀, hB₀_count, hB₀_comp, hB₀_basis⟩ := exists_countable_basis_isCompact_closure (Y := Y)
  have : Countable B₀ := hB₀_count.to_subtype
  let U : B₀ → Set Y := Subtype.val
  have hU_basis : IsTopologicalBasis (Set.range U) := by
    simpa [U, Subtype.range_coe] using hB₀_basis
  have hInter_res :
      (⋂ i : B₀, (frontier {x' : X | ((φ x' : Set Y) ∩ closure (U i)).Nonempty})ᶜ) ∈
        residual X := by
    rw [countable_iInter_mem]
    exact fun i ↦ residual_of_dense_open (isOpen_compl_frontier_hitClosure φ (U i))
      (hφ.dense_compl_frontier_hitClosure (hB₀_comp i.val i.property))
  exact Filter.mem_of_superset hInter_res
    fun x hx ↦ hφ.continuousAt_of_mem_iInter_compl_frontier hU_basis hx

/-- When `Y` is locally compact, `R1Space` (e.g. `T2Space`), and second countable, the continuity
locus `{x : X | ContinuousAt φ x}` of *any* map `φ : X → ChabautyCloseds Y` is a `Gδ` subset of
`X` (via Urysohn metrizability of `ChabautyCloseds Y`). -/
theorem isGδ_setOf_continuousAt [LocallyCompactSpace Y] [R1Space Y] [SecondCountableTopology Y]
    (φ : X → ChabautyCloseds Y) : IsGδ {x : X | ContinuousAt φ x} :=
  IsGδ.setOfPred_continuousAt φ

/-- **Kuratowski's continuity-point theorem (density form)**: on any Baire space `X`, if `Y` is
locally compact, `R1Space` (e.g. `T2Space`), and second countable, then `{x : X | ContinuousAt φ x}`
is dense in `X` for every upper semi-continuous map `φ : X → ChabautyCloseds Y`. -/
theorem IsUpperSemicontinuous.dense_setOf_continuousAt [BaireSpace X] [LocallyCompactSpace Y]
    [R1Space Y] [SecondCountableTopology Y] {φ : X → ChabautyCloseds Y}
    (hφ : IsUpperSemicontinuous φ) : Dense {x : X | ContinuousAt φ x} :=
  dense_of_mem_residual hφ.mem_residual_continuousAt

/-- **Kuratowski's continuity-point theorem on compact `R1Space` (e.g. compact Hausdorff) domains**:
when `X` is compact and `R1Space` (e.g. `T2Space`) and `Y` is locally compact, `R1Space`, and
second countable, the continuity locus of every upper semi-continuous `φ : X → ChabautyCloseds Y`
is a dense comeager `Gδ` subset of `X`. -/
theorem IsUpperSemicontinuous.isGδ_and_dense_and_mem_residual_continuousAt [CompactSpace X]
    [R1Space X] [LocallyCompactSpace Y] [R1Space Y] [SecondCountableTopology Y]
    {φ : X → ChabautyCloseds Y} (hφ : IsUpperSemicontinuous φ) :
    IsGδ {x : X | ContinuousAt φ x} ∧
      Dense {x : X | ContinuousAt φ x} ∧
      {x : X | ContinuousAt φ x} ∈ residual X :=
  ⟨isGδ_setOf_continuousAt φ, hφ.dense_setOf_continuousAt, hφ.mem_residual_continuousAt⟩

end Kuratowski

end ChabautyCloseds

end TopologicalSpace

/-! ### Chabauty space of closed subgroups and the stabilizer map -/

namespace TopologicalGroup

open TopologicalSpace

/-- The **Chabauty space** $\mathrm{Sub}(G)$ of closed subgroups of a group `G` equipped with a
topology, carrying the subspace topology induced from `TopologicalSpace.ChabautyCloseds G`. -/
@[ext]
structure ChabautySubgroups (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The underlying closed subgroup of `G`. -/
  toClosedSubgroup : ClosedSubgroup G

namespace ChabautySubgroups

section CarrierTopology
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- `SetLike` instance identifying each `H : ChabautySubgroups G` with its closed carrier in `G`. -/
instance instSetLike : SetLike (ChabautySubgroups G) G where
  coe H := (H.toClosedSubgroup : Set G)
  coe_injective H₁ H₂ h := by cases H₁; cases H₂; congr; exact SetLike.coe_injective h

/-- `SubgroupClass` instance equipping `ChabautySubgroups G` with subgroup closure laws. -/
instance instSubgroupClass : SubgroupClass (ChabautySubgroups G) G where
  mul_mem := Subsemigroup.mul_mem' _
  one_mem H := H.toClosedSubgroup.one_mem'
  inv_mem := Subgroup.inv_mem' _

@[simp, grind =] theorem coe_toClosedSubgroup (H : ChabautySubgroups G) :
    (H.toClosedSubgroup : Set G) = H := rfl

@[simp, grind =] theorem coe_mk (C : ClosedSubgroup G) :
    ((⟨C⟩ : ChabautySubgroups G) : Set G) = C := rfl

@[simp, grind =] theorem mem_mk {C : ClosedSubgroup G} {g : G} :
    g ∈ (⟨C⟩ : ChabautySubgroups G) ↔ g ∈ C := Iff.rfl

/-- Recovering `toClosedSubgroup` from `ChabautySubgroups.mk`. -/
theorem toClosedSubgroup_mk (C : ClosedSubgroup G) :
    (⟨C⟩ : ChabautySubgroups G).toClosedSubgroup = C := rfl

/-- Every element of `ChabautySubgroups G` is a closed subset of `G`. -/
theorem isClosed (H : ChabautySubgroups G) : IsClosed (H : Set G) := H.toClosedSubgroup.isClosed'

/-- Infimum semilattice structure on `ChabautySubgroups G` ordered by subgroup inclusion. -/
instance instSemilatticeInf : SemilatticeInf (ChabautySubgroups G) where
  __ := PartialOrder.ofSetLike (ChabautySubgroups G)
  inf H₁ H₂ := ⟨H₁.toClosedSubgroup ⊓ H₂.toClosedSubgroup⟩
  inf_le_left H₁ H₂ := inf_le_left (a := H₁.toClosedSubgroup) (b := H₂.toClosedSubgroup)
  inf_le_right H₁ H₂ := inf_le_right (a := H₁.toClosedSubgroup) (b := H₂.toClosedSubgroup)
  le_inf _ _ _ h₁ h₂ := @le_inf (ClosedSubgroup G) _ _ _ _ h₁ h₂

/-- Top element `⊤` of `ChabautySubgroups G`, given by the ambient group `G`. -/
instance instOrderTop : OrderTop (ChabautySubgroups G) where
  top := ⟨⟨⊤, isClosed_univ⟩⟩
  le_top _ _ _ := trivial

/-- Default element of `ChabautySubgroups G`, given by `⊤`. -/
instance instInhabited : Inhabited (ChabautySubgroups G) := ⟨⊤⟩

/-- Bottom element `⊥` of `ChabautySubgroups G` when `G` is a $T_1$ space, given by `{1}`. -/
instance instOrderBot [T1Space G] : OrderBot (ChabautySubgroups G) where
  bot := ⟨⟨⊥, by
    change IsClosed ((⊥ : Subgroup G) : Set G); rw [Subgroup.coe_bot]; exact isClosed_singleton⟩⟩
  bot_le H g hg := by
    change g ∈ (⊥ : Subgroup G) at hg
    exact (Subgroup.mem_bot.mp hg) ▸ one_mem H

/-- Characterization of the order on `ChabautySubgroups G` by subset inclusion. -/
theorem le_iff {H₁ H₂ : ChabautySubgroups G} : H₁ ≤ H₂ ↔ (H₁ : Set G) ⊆ H₂ := Iff.rfl

@[simp, grind =] theorem coe_top : ((⊤ : ChabautySubgroups G) : Set G) = Set.univ := rfl

@[simp, grind .] theorem mem_top (g : G) : g ∈ (⊤ : ChabautySubgroups G) := trivial

@[simp, grind =] theorem coe_bot [T1Space G] : ((⊥ : ChabautySubgroups G) : Set G) = {1} :=
  Subgroup.coe_bot

@[simp, grind =] theorem mem_bot [T1Space G] {g : G} : g ∈ (⊥ : ChabautySubgroups G) ↔ g = 1 :=
  Subgroup.mem_bot

@[simp, grind =] theorem coe_inf (H₁ H₂ : ChabautySubgroups G) :
    ((H₁ ⊓ H₂ : ChabautySubgroups G) : Set G) = (H₁ : Set G) ∩ H₂ := rfl

/-- Canonical order isomorphism between `ChabautySubgroups G` and `ClosedSubgroup G`. -/
def orderIsoClosedSubgroup : ChabautySubgroups G ≃o ClosedSubgroup G where
  toFun H := H.toClosedSubgroup
  invFun C := ⟨C⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem orderIsoClosedSubgroup_apply (H : ChabautySubgroups G) :
    orderIsoClosedSubgroup H = H.toClosedSubgroup := rfl

@[simp, grind =] theorem orderIsoClosedSubgroup_symm_apply (C : ClosedSubgroup G) :
    orderIsoClosedSubgroup.symm C = ⟨C⟩ := rfl

/-- Whenever `G` is a nontrivial $T_1$ group, `ChabautySubgroups G` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial [T1Space G] [Nontrivial G] : Nontrivial (ChabautySubgroups G) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact ⟨⟨⊥, ⊤, fun h ↦ hg (mem_bot.mp (h.symm ▸ mem_top g))⟩⟩

/-- Canonical forgetful inclusion `ChabautySubgroups G → ChabautyCloseds G`. -/
def toChabautyCloseds (H : ChabautySubgroups G) : ChabautyCloseds G :=
  ⟨⟨(H : Set G), H.isClosed⟩⟩

/-- Definitional unfolding of `ChabautySubgroups.toChabautyCloseds`. -/
theorem toChabautyCloseds_def (H : ChabautySubgroups G) :
    H.toChabautyCloseds = ⟨⟨(H : Set G), H.isClosed⟩⟩ := rfl

@[simp, grind =] theorem coe_toChabautyCloseds (H : ChabautySubgroups G) :
    (H.toChabautyCloseds : Set G) = H := rfl

@[simp, grind =] theorem mem_toChabautyCloseds {H : ChabautySubgroups G} {g : G} :
    g ∈ H.toChabautyCloseds ↔ g ∈ H := Iff.rfl

@[simp, grind =] theorem toChabautyCloseds_le_iff {H₁ H₂ : ChabautySubgroups G} :
    H₁.toChabautyCloseds ≤ H₂.toChabautyCloseds ↔ H₁ ≤ H₂ := Iff.rfl

/-- `ChabautySubgroups.toChabautyCloseds` is injective. -/
theorem toChabautyCloseds_injective :
    Injective (toChabautyCloseds : ChabautySubgroups G → ChabautyCloseds G) :=
  fun _ _ h ↦ SetLike.coe_injective (congr_arg (SetLike.coe : ChabautyCloseds G → Set G) h)

/-- Chabauty topology on `ChabautySubgroups G`, induced from `ChabautyCloseds G` via
`toChabautyCloseds`. -/
instance instTopologicalSpace : TopologicalSpace (ChabautySubgroups G) :=
  TopologicalSpace.induced toChabautyCloseds inferInstance

/-- `toChabautyCloseds` is topology-inducing by definition. -/
theorem isInducing_toChabautyCloseds :
    IsInducing (toChabautyCloseds : ChabautySubgroups G → ChabautyCloseds G) := ⟨rfl⟩

/-- `toChabautyCloseds` is a topological embedding into `ChabautyCloseds G`. -/
theorem isEmbedding_toChabautyCloseds :
    IsEmbedding (toChabautyCloseds : ChabautySubgroups G → ChabautyCloseds G) :=
  ⟨isInducing_toChabautyCloseds, toChabautyCloseds_injective⟩

/-- `toChabautyCloseds` is continuous. -/
theorem continuous_toChabautyCloseds :
    Continuous (toChabautyCloseds : ChabautySubgroups G → ChabautyCloseds G) :=
  isInducing_toChabautyCloseds.continuous

/-- When `G` is locally compact (in particular whenever `[LocallyCompactSpace G] [T2Space G]`),
`ChabautySubgroups G` is Hausdorff (`T2Space`). -/
instance instT2Space [LocallyCompactSpace G] : T2Space (ChabautySubgroups G) :=
  isEmbedding_toChabautyCloseds.t2Space

/-- When `G` is locally compact, `R1Space` (e.g. `T2Space`), and second countable,
`ChabautySubgroups G` is second countable. -/
instance instSecondCountableTopology [LocallyCompactSpace G] [R1Space G]
    [SecondCountableTopology G] : SecondCountableTopology (ChabautySubgroups G) :=
  isInducing_toChabautyCloseds.secondCountableTopology

/-- When `G` is locally compact, `R1Space` (e.g. `T2Space`), and second countable,
`ChabautySubgroups G` is metrizable (`MetrizableSpace`). -/
instance instMetrizableSpace [LocallyCompactSpace G] [R1Space G] [SecondCountableTopology G] :
    MetrizableSpace (ChabautySubgroups G) :=
  isEmbedding_toChabautyCloseds.metrizableSpace

/-- When `G` is locally compact (in particular whenever `[LocallyCompactSpace G] [T2Space G]`), the
subgroup inclusion relation `{(A, B) : ChabautySubgroups G × ChabautySubgroups G | A ≤ B}` is
closed. -/
theorem isClosed_le_chabautySubgroups [LocallyCompactSpace G] :
    IsClosed {p : ChabautySubgroups G × ChabautySubgroups G | p.1 ≤ p.2} :=
  ChabautyCloseds.isClosed_le.preimage
    (continuous_toChabautyCloseds.prodMap continuous_toChabautyCloseds)

/-- **Closedness of closed subgroups in `ChabautyCloseds G`**: when `G` is a locally compact
topological group (in particular whenever `[IsTopologicalGroup G] [LocallyCompactSpace G]
[T2Space G]`), the image of `toChabautyCloseds` is closed in `ChabautyCloseds G`. -/
theorem isClosed_range_toChabautyCloseds [IsTopologicalGroup G] [LocallyCompactSpace G] :
    IsClosed (Set.range (toChabautyCloseds : ChabautySubgroups G → ChabautyCloseds G)) := by
  rw [← closure_subset_iff_isClosed]
  intro F hF
  have hone : (1 : G) ∈ F := by
    by_contra h1
    have hmem : F ∈ ChabautyCloseds.chabautyMiss {(1 : G)} := by simp [h1]
    obtain ⟨_, hHmiss, ⟨H, rfl⟩⟩ := mem_closure_iff.mp hF (ChabautyCloseds.chabautyMiss {1})
      (ChabautyCloseds.isOpen_chabautyMiss isCompact_singleton) hmem
    simp only [ChabautyCloseds.mem_chabautyMiss, coe_toChabautyCloseds,
      disjoint_singleton_right] at hHmiss
    exact hHmiss (one_mem H)
  have hdiv : ∀ {x y : G}, x ∈ F → y ∈ F → x * y⁻¹ ∈ F := by
    intro x y hx hy
    by_contra hxy
    obtain ⟨K, hK, hxyInt, hKF⟩ := exists_compact_subset F.isClosed.isOpen_compl hxy
    obtain ⟨U, V, hUopen, hxU, hVopen, hyV, hUVK⟩ := exists_isOpen_prod_of_mem_open
      (isOpen_interior.preimage (continuous_fst.mul continuous_snd.inv)) hxyInt
    let Ω : Set (ChabautyCloseds G) :=
      ChabautyCloseds.chabautyMiss K ∩
        (ChabautyCloseds.chabautyHit U ∩ ChabautyCloseds.chabautyHit V)
    have hΩopen : IsOpen Ω := (ChabautyCloseds.isOpen_chabautyMiss hK).inter
      ((ChabautyCloseds.isOpen_chabautyHit hUopen).inter
        (ChabautyCloseds.isOpen_chabautyHit hVopen))
    have hFΩ : F ∈ Ω := ⟨disjoint_compl_right.mono_right hKF, ⟨x, hx, hxU⟩, ⟨y, hy, hyV⟩⟩
    obtain ⟨_, ⟨hHmiss, ⟨u, huH, huU⟩, ⟨v, hvH, hvV⟩⟩, ⟨H, rfl⟩⟩ :=
      mem_closure_iff.mp hF Ω hΩopen hFΩ
    have huv : u * v⁻¹ ∈ H := mul_mem (show u ∈ H from huH) (inv_mem (show v ∈ H from hvH))
    exact Disjoint.notMem_of_mem_left hHmiss huv (interior_subset (hUVK u huU v hvV))
  have hinv : ∀ {y : G}, y ∈ F → y⁻¹ ∈ F := fun hy ↦ by simpa using hdiv hone hy
  have hmul : ∀ {x y : G}, x ∈ F → y ∈ F → x * y ∈ F := fun hx hy ↦ by
    simpa using hdiv hx (hinv hy)
  refine ⟨⟨⟨⟨⟨(F : Set G), @hmul⟩, hone⟩, @hinv⟩, F.isClosed⟩, ?_⟩
  ext g; rfl

/-- When `G` is a locally compact topological group, `toChabautyCloseds` is a closed embedding. -/
theorem isClosedEmbedding_toChabautyCloseds [IsTopologicalGroup G] [LocallyCompactSpace G] :
    IsClosedEmbedding (toChabautyCloseds : ChabautySubgroups G → ChabautyCloseds G) :=
  ⟨isEmbedding_toChabautyCloseds, isClosed_range_toChabautyCloseds⟩

/-- **Chabauty compactness**: when `G` is a locally compact topological group (in particular
whenever `[IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]`), `ChabautySubgroups G` is
compact. -/
instance instCompactSpace [IsTopologicalGroup G] [LocallyCompactSpace G] :
    CompactSpace (ChabautySubgroups G) :=
  isClosedEmbedding_toChabautyCloseds.compactSpace

end CarrierTopology

section ConjugationAction
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation action of a topological group `G` on `ChabautySubgroups G`, sending `(g, H)` to
`g H g⁻¹ = {x : G | g⁻¹ * x * g ∈ H}`. -/
instance instMulAction : MulAction G (ChabautySubgroups G) where
  smul g H :=
    ⟨{ carrier := {x : G | g⁻¹ * x * g ∈ H}
       mul_mem' := fun {a b} ha hb ↦ by
         change g⁻¹ * (a * b) * g ∈ H
         rw [show g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) by group]
         exact mul_mem ha hb
       one_mem' := by change g⁻¹ * 1 * g ∈ H; simp [one_mem]
       inv_mem' := fun {a} ha ↦ by
         change g⁻¹ * a⁻¹ * g ∈ H
         rw [show g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ by group]
         exact inv_mem ha
       isClosed' :=
         H.isClosed.preimage ((continuous_const.mul continuous_id).mul continuous_const) }⟩
  one_smul H := SetLike.ext fun x ↦ by
    change 1⁻¹ * x * 1 ∈ H ↔ x ∈ H; simp
  mul_smul g₁ g₂ H := SetLike.ext fun x ↦ by
    change (g₁ * g₂)⁻¹ * x * (g₁ * g₂) ∈ H ↔ g₂⁻¹ * (g₁⁻¹ * x * g₁) * g₂ ∈ H
    simp [mul_assoc]

@[simp, grind =] theorem mem_smul_iff {g : G} {H : ChabautySubgroups G} {x : G} :
    x ∈ g • H ↔ g⁻¹ * x * g ∈ H := Iff.rfl

/-- Underlying carrier set of `g • H`: `(g • H : Set G) = (fun x ↦ g * x * g⁻¹) '' H`. -/
theorem coe_smul (g : G) (H : ChabautySubgroups G) :
    ((g • H : ChabautySubgroups G) : Set G) = (fun x ↦ g * x * g⁻¹) '' (H : Set G) := by
  ext x
  simp only [SetLike.mem_coe, mem_smul_iff, mem_image]
  refine ⟨fun hx ↦ ⟨g⁻¹ * x * g, hx, by group⟩, ?_⟩
  rintro ⟨y, hyH, rfl⟩; simpa [mul_assoc] using hyH

/-- **Joint continuity of conjugation on `ChabautySubgroups G`**: when `G` is a locally compact
topological group, the conjugation action `G × ChabautySubgroups G → ChabautySubgroups G` is
continuous (`ContinuousSMul G (ChabautySubgroups G)`). -/
instance instContinuousSMul [LocallyCompactSpace G] : ContinuousSMul G (ChabautySubgroups G) where
  continuous_smul := by
    rw [isInducing_toChabautyCloseds.continuous_iff, continuous_iff_continuousAt]
    rintro ⟨g₀, H₀⟩
    rw [ContinuousAt, ChabautyCloseds.tendsto_nhds_iff]
    constructor
    · intro K hK hDisj
      have hsub : ∀ k ∈ K, g₀⁻¹ * k * g₀ ∈ (H₀ : Set G)ᶜ := fun k hk hkH₀ ↦
        Disjoint.notMem_of_mem_left hDisj hkH₀ hk
      have hconj_inv : Continuous (fun p : G × G ↦ p.1⁻¹ * p.2 * p.1) :=
        (continuous_fst.inv.mul continuous_snd).mul continuous_fst
      have hloc : ∀ k : K, ∃ (V W L : Set G), IsOpen V ∧ g₀ ∈ V ∧ IsOpen W ∧ (k : G) ∈ W ∧
          IsCompact L ∧ L ⊆ (H₀ : Set G)ᶜ ∧ ∀ g ∈ V, ∀ x ∈ W, g⁻¹ * x * g ∈ L := by
        intro ⟨k, hk⟩
        obtain ⟨L, hLcomp, hkInt, hLcompl⟩ :=
          exists_compact_subset H₀.isClosed.isOpen_compl (hsub k hk)
        obtain ⟨V, W, hVopen, hg₀V, hWopen, hkW, hVWL⟩ :=
          exists_isOpen_prod_of_mem_open (isOpen_interior.preimage hconj_inv) hkInt
        exact ⟨V, W, L, hVopen, hg₀V, hWopen, hkW, hLcomp, hLcompl,
          fun g hg x hx ↦ interior_subset (hVWL g hg x hx)⟩
      choose V W L hVopen hg₀V hWopen hkW hLcomp hLcompl hVWL using hloc
      obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover W hWopen
        (fun z hzK ↦ mem_iUnion.mpr ⟨⟨z, hzK⟩, hkW ⟨z, hzK⟩⟩)
      let V₀ : Set G := ⋂ k ∈ (t : Set K), V k
      have hV₀_open : IsOpen V₀ := t.finite_toSet.isOpen_biInter fun k _ ↦ hVopen k
      have hg₀V₀ : g₀ ∈ V₀ := mem_iInter₂.mpr fun k _ ↦ hg₀V k
      let L₀ : Set G := ⋃ k ∈ (t : Set K), L k
      have hL₀_comp : IsCompact L₀ := t.finite_toSet.isCompact_biUnion fun k _ ↦ hLcomp k
      have hH₀L₀ : H₀.toChabautyCloseds ∈ ChabautyCloseds.chabautyMiss L₀ := by
        rw [ChabautyCloseds.mem_chabautyMiss, coe_toChabautyCloseds, disjoint_right]
        intro z hzL₀ hzH₀
        obtain ⟨k, -, hzL⟩ := mem_iUnion₂.mp hzL₀
        exact hLcompl k hzL hzH₀
      have hΩ_nhds : V₀ ×ˢ (toChabautyCloseds ⁻¹' ChabautyCloseds.chabautyMiss L₀) ∈
          𝓝 (g₀, H₀) :=
        ((hV₀_open.prod ((ChabautyCloseds.isOpen_chabautyMiss hL₀_comp).preimage
          continuous_toChabautyCloseds)).mem_nhds ⟨hg₀V₀, hH₀L₀⟩)
      filter_upwards [hΩ_nhds] with ⟨g, H⟩ ⟨hgV₀, hHL₀⟩
      change Disjoint ((g • H).toChabautyCloseds : Set G) K
      rw [coe_toChabautyCloseds, disjoint_right]
      intro x hxK hxsmul
      obtain ⟨k, hkt, hxW⟩ := mem_iUnion₂.mp (ht_sub hxK)
      have hxLk : g⁻¹ * x * g ∈ L₀ :=
        mem_iUnion₂.mpr ⟨k, hkt, hVWL k g (mem_iInter₂.mp hgV₀ k hkt) x hxW⟩
      exact Disjoint.notMem_of_mem_left hHL₀ hxsmul hxLk
    · intro U hU ⟨x₀, hx₀H, hx₀U⟩
      simp only [comp_apply, coe_toChabautyCloseds, SetLike.mem_coe, mem_smul_iff] at hx₀H
      let y₀ : G := g₀⁻¹ * x₀ * g₀
      have hy₀U : g₀ * y₀ * g₀⁻¹ ∈ U := by simpa [y₀, mul_assoc] using hx₀U
      obtain ⟨V, W, hVopen, hg₀V, hWopen, hy₀W, hVWU⟩ := exists_isOpen_prod_of_mem_open
        (hU.preimage ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)) hy₀U
      have hΩ_nhds : V ×ˢ (toChabautyCloseds ⁻¹' ChabautyCloseds.chabautyHit W) ∈ 𝓝 (g₀, H₀) :=
        (hVopen.prod ((ChabautyCloseds.isOpen_chabautyHit hWopen).preimage
          continuous_toChabautyCloseds)).mem_nhds ⟨hg₀V, y₀, hx₀H, hy₀W⟩
      filter_upwards [hΩ_nhds] with ⟨g, H⟩ ⟨hgV, y, hyH, hyW⟩
      refine ⟨g * y * g⁻¹, ?_, hVWU g hgV y hyW⟩
      simp only [comp_apply, coe_toChabautyCloseds, SetLike.mem_coe, mem_smul_iff]
      simpa [mul_assoc] using hyH

end ConjugationAction

end ChabautySubgroups

/-! ### The stabilizer map of a continuous group action -/

section StabilizerMap

/-- The **stabilizer map** `X → ChabautySubgroups G` associated to a continuous action of `G` on a
$T_1$ topological space `X`, sending `x` to the closed stabilizer subgroup
`MulAction.stabilizer G x`. -/
def stabilizerMap (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [T1Space X] [MulAction G X] [ContinuousSMul G X] (x : X) : ChabautySubgroups G :=
  ⟨{ toSubgroup := MulAction.stabilizer G x
     isClosed' := isClosed_singleton.preimage (continuous_id.smul continuous_const) }⟩

section Basic
variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [T1Space X]
  [MulAction G X] [ContinuousSMul G X]

/-- Definitional unfolding of `TopologicalGroup.stabilizerMap`. -/
theorem stabilizerMap_def (x : X) :
    (stabilizerMap G x).toClosedSubgroup.toSubgroup = MulAction.stabilizer G x := rfl

@[simp, grind =] theorem coe_stabilizerMap (x : X) :
    ((stabilizerMap G x : ChabautySubgroups G) : Set G) = (MulAction.stabilizer G x : Set G) := rfl

@[simp, grind =] theorem mem_stabilizerMap {x : X} {g : G} :
    g ∈ stabilizerMap G x ↔ g • x = x := Iff.rfl

/-- **$G$-equivariance of `stabilizerMap`** with respect to the conjugation action on
`ChabautySubgroups G`. -/
@[simp, grind =] theorem stabilizerMap_smul [IsTopologicalGroup G] (g : G) (x : X) :
    stabilizerMap G (g • x) = g • stabilizerMap G x :=
  SetLike.ext fun h ↦ by
    simp only [mem_stabilizerMap, ChabautySubgroups.mem_smul_iff, mul_smul]
    exact inv_smul_eq_iff.symm

end Basic

section Continuity
variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X]

/-- **Upper semi-continuity of the stabilizer map**: for any continuous action of `G` on a
Hausdorff space `X`, `toChabautyCloseds ∘ stabilizerMap G : X → ChabautyCloseds G` is upper
semi-continuous. -/
theorem isUpperSemicontinuous_stabilizerMap :
    ChabautyCloseds.IsUpperSemicontinuous
      (ChabautySubgroups.toChabautyCloseds ∘ (stabilizerMap G : X → ChabautySubgroups G)) := by
  intro K hK
  rw [isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  simp only [mem_preimage, comp_apply, ChabautyCloseds.mem_chabautyMiss,
    ChabautySubgroups.coe_toChabautyCloseds, coe_stabilizerMap, disjoint_right] at hx₀
  have hOpen : IsOpen {p : G × X | p.1 • p.2 ≠ p.2} :=
    (isClosed_eq (continuous_fst.smul continuous_snd) continuous_snd).isOpen_compl
  have hloc : ∀ k : K, ∃ (U : Set G) (V : Set X), IsOpen U ∧ (k : G) ∈ U ∧ IsOpen V ∧ x₀ ∈ V ∧
      ∀ g ∈ U, ∀ x ∈ V, g • x ≠ x := fun ⟨k, hk⟩ ↦
    exists_isOpen_prod_of_mem_open hOpen (hx₀ hk)
  choose U V hUopen hkU hVopen hx₀V hUV using hloc
  obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover U hUopen
    (fun z hzK ↦ mem_iUnion.mpr ⟨⟨z, hzK⟩, hkU ⟨z, hzK⟩⟩)
  refine ⟨⋂ k ∈ (t : Set K), V k, fun x hxV₀ ↦ ?_,
    t.finite_toSet.isOpen_biInter fun k _ ↦ hVopen k, mem_iInter₂.mpr fun k _ ↦ hx₀V k⟩
  simp only [mem_preimage, comp_apply, ChabautyCloseds.mem_chabautyMiss,
    ChabautySubgroups.coe_toChabautyCloseds, coe_stabilizerMap, disjoint_right]
  intro g hgK hgx
  obtain ⟨k, hkt, hgU⟩ := mem_iUnion₂.mp (ht_sub hgK)
  exact hUV k g hgU x (mem_iInter₂.mp hxV₀ k hkt) hgx

/-- **Continuity criterion for `stabilizerMap` via lower semi-continuity**: for any continuous
action of `G` on a Hausdorff space `X`, `stabilizerMap G : X → ChabautySubgroups G` is continuous
iff `toChabautyCloseds ∘ stabilizerMap G` is lower semi-continuous. -/
theorem continuous_stabilizerMap_iff_isLowerSemicontinuous :
    Continuous (stabilizerMap G : X → ChabautySubgroups G) ↔
      ChabautyCloseds.IsLowerSemicontinuous
        (ChabautySubgroups.toChabautyCloseds ∘ (stabilizerMap G : X → ChabautySubgroups G)) := by
  rw [ChabautySubgroups.isInducing_toChabautyCloseds.continuous_iff,
    ChabautyCloseds.continuous_iff_isUpperSemicontinuous_and_isLowerSemicontinuous]
  exact ⟨And.right, fun h ↦ ⟨isUpperSemicontinuous_stabilizerMap, h⟩⟩

/-- **Continuity criterion for `stabilizerMap` via relatively compact open sets**: when `G` is
locally compact and `R1Space` (e.g. `T2Space`) and `X` is Hausdorff, `stabilizerMap G` is
continuous iff `{x : X | ((MulAction.stabilizer G x : Set G) ∩ O).Nonempty}` is open for every
open subset `O ⊆ G` with compact closure. -/
theorem continuous_stabilizerMap_iff_forall_isOpen_isCompact_closure [LocallyCompactSpace G]
    [R1Space G] :
    Continuous (stabilizerMap G : X → ChabautySubgroups G) ↔
      ∀ O : Set G, IsOpen O → IsCompact (closure O) →
        IsOpen {x : X | ((MulAction.stabilizer G x : Set G) ∩ O).Nonempty} := by
  rw [continuous_stabilizerMap_iff_isLowerSemicontinuous,
    ChabautyCloseds.isLowerSemicontinuous_iff_forall_isOpen_isCompact_closure]
  rfl

/-- **Kuratowski corollary for `stabilizerMap` (comeager / residual form)**: when `G` is locally
compact, `R1Space` (e.g. `T2Space`), and second countable and `X` is Hausdorff, the continuity
locus `{x : X | ContinuousAt (stabilizerMap G) x}` belongs to `residual X`. -/
theorem mem_residual_continuousAt_stabilizerMap [LocallyCompactSpace G] [R1Space G]
    [SecondCountableTopology G] :
    {x : X | ContinuousAt (stabilizerMap G : X → ChabautySubgroups G) x} ∈ residual X := by
  have hEq : {x : X | ContinuousAt (stabilizerMap G : X → ChabautySubgroups G) x} =
      {x : X | ContinuousAt
        (ChabautySubgroups.toChabautyCloseds ∘ (stabilizerMap G : X → ChabautySubgroups G)) x} := by
    ext x; exact ChabautySubgroups.isInducing_toChabautyCloseds.continuousAt_iff
  exact hEq ▸ isUpperSemicontinuous_stabilizerMap.mem_residual_continuousAt

/-- **Kuratowski corollary for `stabilizerMap` (`Gδ` form)**: when `G` is locally compact,
`R1Space` (e.g. `T2Space`), and second countable, `{x : X | ContinuousAt (stabilizerMap G) x}` is
a `Gδ` subset of `X`. -/
theorem isGδ_setOf_continuousAt_stabilizerMap [LocallyCompactSpace G] [R1Space G]
    [SecondCountableTopology G] :
    IsGδ {x : X | ContinuousAt (stabilizerMap G : X → ChabautySubgroups G) x} :=
  IsGδ.setOfPred_continuousAt (stabilizerMap G)

/-- **Kuratowski corollary for `stabilizerMap` (density on Baire spaces)**: when `G` is locally
compact, `R1Space` (e.g. `T2Space`), and second countable and `X` is a Hausdorff Baire space, the
continuity locus `{x : X | ContinuousAt (stabilizerMap G) x}` is dense in `X`. -/
theorem dense_setOf_continuousAt_stabilizerMap [BaireSpace X] [LocallyCompactSpace G] [R1Space G]
    [SecondCountableTopology G] :
    Dense {x : X | ContinuousAt (stabilizerMap G : X → ChabautySubgroups G) x} :=
  dense_of_mem_residual mem_residual_continuousAt_stabilizerMap

/-- **Kuratowski corollary for `stabilizerMap` on compact Hausdorff flows**: when `X` is compact
and Hausdorff and `G` is locally compact, `R1Space` (e.g. `T2Space`), and second countable, the
continuity locus of `stabilizerMap G` is a dense comeager `Gδ` subset of `X`. -/
theorem isGδ_and_dense_and_mem_residual_continuousAt_stabilizerMap [CompactSpace X]
    [LocallyCompactSpace G] [R1Space G] [SecondCountableTopology G] :
    IsGδ {x : X | ContinuousAt (stabilizerMap G : X → ChabautySubgroups G) x} ∧
      Dense {x : X | ContinuousAt (stabilizerMap G : X → ChabautySubgroups G) x} ∧
      {x : X | ContinuousAt (stabilizerMap G : X → ChabautySubgroups G) x} ∈ residual X :=
  ⟨isGδ_setOf_continuousAt_stabilizerMap, dense_setOf_continuousAt_stabilizerMap,
    mem_residual_continuousAt_stabilizerMap⟩

end Continuity

end StabilizerMap

end TopologicalGroup

/-! ### Domain-authentic `[Nontrivial]` and semi-continuity witnesses over `ℝ` -/

section RealWitnesses

namespace TopologicalSpace.ChabautyCloseds

/-- Non-vacuity witness: `ChabautyCloseds ℝ` is a nontrivial compact metrizable space. -/
theorem nontrivial_real : Nontrivial (ChabautyCloseds ℝ) := inferInstance

/-- Positive witness for continuity (hence both upper and lower semi-continuity) into
`ChabautyCloseds ℝ`, given by the injective singleton map `x ↦ ⟨{x}⟩`. -/
theorem continuous_singleton_real :
    Continuous (singleton : ℝ → ChabautyCloseds ℝ) ∧
      Injective (singleton : ℝ → ChabautyCloseds ℝ) :=
  ⟨continuous_singleton, singleton_injective⟩

/-- Spike map `ℝ → ChabautyCloseds ℝ` equal to `⊤` (`Set.univ`) at `0` and `⊥` (`∅`) elsewhere. -/
noncomputable def zeroSpike (x : ℝ) : ChabautyCloseds ℝ := by
  classical exact if x = 0 then ⊤ else ⊥

/-- Definitional formula for `ChabautyCloseds.zeroSpike`. -/
theorem zeroSpike_def (x : ℝ) : zeroSpike x = (by classical exact if x = 0 then ⊤ else ⊥) := rfl

@[simp, grind =] theorem zeroSpike_zero : zeroSpike 0 = ⊤ := by simp [zeroSpike]

@[simp, grind =] theorem zeroSpike_of_ne_zero {x : ℝ} (hx : x ≠ 0) : zeroSpike x = ⊥ := by
  simp [zeroSpike, hx]

/-- `zeroSpike : ℝ → ChabautyCloseds ℝ` is upper semi-continuous. -/
theorem isUpperSemicontinuous_zeroSpike : IsUpperSemicontinuous zeroSpike := by
  intro K _
  rcases K.eq_empty_or_nonempty with rfl | ⟨y, hyK⟩
  · simp only [chabautyMiss_empty, preimage_univ, isOpen_univ]
  · have hpre : zeroSpike ⁻¹' chabautyMiss K = ({0} : Set ℝ)ᶜ := by
      ext x; by_cases hx : x = 0
      · subst hx
        simp only [mem_preimage, zeroSpike_zero, mem_chabautyMiss, mem_compl_iff,
          mem_singleton_iff, not_true_eq_false, iff_false]
        exact fun h ↦ Disjoint.le_bot h ⟨mem_top y, hyK⟩
      · simp [hx]
    exact hpre ▸ isClosed_singleton.isOpen_compl

private lemma not_isOpen_singleton_zero_real : ¬ IsOpen ({0} : Set ℝ) := by
  intro hOpen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOpen 0 rfl
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  exact (half_pos hε).ne' (mem_singleton_iff.mp (hball hmem))

/-- `zeroSpike : ℝ → ChabautyCloseds ℝ` is *not* lower semi-continuous. -/
theorem not_isLowerSemicontinuous_zeroSpike : ¬ IsLowerSemicontinuous zeroSpike := by
  intro hLsc
  have hpre : zeroSpike ⁻¹' chabautyHit Set.univ = ({0} : Set ℝ) := by
    ext x; by_cases hx : x = 0 <;> simp [hx, Set.univ_nonempty]
  exact not_isOpen_singleton_zero_real (hpre ▸ hLsc Set.univ isOpen_univ)

/-- `zeroSpike : ℝ → ChabautyCloseds ℝ` is discontinuous at `0` (hence not globally continuous). -/
theorem not_continuousAt_zeroSpike_zero : ¬ ContinuousAt zeroSpike 0 := by
  intro hCont
  have h0 : zeroSpike 0 ∈ chabautyHit Set.univ := by
    rw [zeroSpike_zero]; exact ⟨0, mem_top 0, mem_univ 0⟩
  have hnhds : zeroSpike ⁻¹' chabautyHit Set.univ ∈ 𝓝 (0 : ℝ) :=
    hCont.preimage_mem_nhds ((isOpen_chabautyHit isOpen_univ).mem_nhds h0)
  have hpre : zeroSpike ⁻¹' chabautyHit Set.univ = ({0} : Set ℝ) := by
    ext x; by_cases hx : x = 0 <;> simp [hx, Set.univ_nonempty]
  rw [hpre] at hnhds
  obtain ⟨U, hUsub, hUopen, h0U⟩ := _root_.mem_nhds_iff.mp hnhds
  exact not_isOpen_singleton_zero_real
    (Subset.antisymm hUsub (singleton_subset_iff.mpr h0U) ▸ hUopen)

/-- Dual support map `ℝ → ChabautyCloseds ℝ` equal to `⊥` (`∅`) at `0` and `⊤` (`Set.univ`)
elsewhere. -/
noncomputable def nonZeroSupport (x : ℝ) : ChabautyCloseds ℝ := by
  classical exact if x = 0 then ⊥ else ⊤

/-- Definitional formula for `ChabautyCloseds.nonZeroSupport`. -/
theorem nonZeroSupport_def (x : ℝ) :
    nonZeroSupport x = (by classical exact if x = 0 then ⊥ else ⊤) := rfl

@[simp, grind =] theorem nonZeroSupport_zero : nonZeroSupport 0 = ⊥ := by simp [nonZeroSupport]

@[simp, grind =] theorem nonZeroSupport_of_ne_zero {x : ℝ} (hx : x ≠ 0) : nonZeroSupport x = ⊤ := by
  simp [nonZeroSupport, hx]

/-- `nonZeroSupport : ℝ → ChabautyCloseds ℝ` is lower semi-continuous. -/
theorem isLowerSemicontinuous_nonZeroSupport : IsLowerSemicontinuous nonZeroSupport := by
  intro U _
  rcases U.eq_empty_or_nonempty with rfl | ⟨y, hyU⟩
  · simp only [chabautyHit_empty, preimage_empty, isOpen_empty]
  · have hpre : nonZeroSupport ⁻¹' chabautyHit U = ({0} : Set ℝ)ᶜ := by
      ext x; by_cases hx : x = 0
      · subst hx; simp
      · simp only [mem_preimage, nonZeroSupport_of_ne_zero hx, mem_chabautyHit, coe_top, univ_inter,
          mem_compl_iff, mem_singleton_iff, hx, not_false_eq_true, iff_true]
        exact ⟨y, hyU⟩
    exact hpre ▸ isClosed_singleton.isOpen_compl

/-- `nonZeroSupport : ℝ → ChabautyCloseds ℝ` is *not* upper semi-continuous. -/
theorem not_isUpperSemicontinuous_nonZeroSupport : ¬ IsUpperSemicontinuous nonZeroSupport := by
  intro hUsc
  have hpre : nonZeroSupport ⁻¹' chabautyMiss {0} = ({0} : Set ℝ) := by
    ext x; by_cases hx : x = 0 <;> simp [hx]
  exact not_isOpen_singleton_zero_real (hpre ▸ hUsc {0} isCompact_singleton)

/-- `nonZeroSupport : ℝ → ChabautyCloseds ℝ` is discontinuous at `0`. -/
theorem not_continuousAt_nonZeroSupport_zero : ¬ ContinuousAt nonZeroSupport 0 := by
  intro hCont
  have h0 : nonZeroSupport 0 ∈ chabautyMiss {0} := by simp
  have hnhds : nonZeroSupport ⁻¹' chabautyMiss {0} ∈ 𝓝 (0 : ℝ) :=
    hCont.preimage_mem_nhds ((isOpen_chabautyMiss isCompact_singleton).mem_nhds h0)
  have hpre : nonZeroSupport ⁻¹' chabautyMiss {0} = ({0} : Set ℝ) := by
    ext x; by_cases hx : x = 0 <;> simp [hx]
  rw [hpre] at hnhds
  obtain ⟨U, hUsub, hUopen, h0U⟩ := _root_.mem_nhds_iff.mp hnhds
  exact not_isOpen_singleton_zero_real
    (Subset.antisymm hUsub (singleton_subset_iff.mpr h0U) ▸ hUopen)

end TopologicalSpace.ChabautyCloseds

namespace TopologicalGroup.ChabautySubgroups

/-- Non-vacuity witness: `ChabautySubgroups (Multiplicative ℝ)` is a nontrivial compact metrizable
space (`⊥ ≠ ⊤`). -/
theorem nontrivial_multiplicative_real :
    Nontrivial (ChabautySubgroups (Multiplicative ℝ)) ∧
      CompactSpace (ChabautySubgroups (Multiplicative ℝ)) ∧
      TopologicalSpace.MetrizableSpace (ChabautySubgroups (Multiplicative ℝ)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end TopologicalGroup.ChabautySubgroups

end RealWitnesses
