module

public import PaperLib.Order.FormalTopology.BasicCover
public import PaperLib.Order.FormalTopology.Neighborhood
public import Mathlib.Topology.Category.Locale

/-!
# Convergent Covers, Frames, and Locales

Convergent basic covers (predicative presentations of frames / locales), concrete neighborhood
presentations, the frame distributive law on `CoverQuotient`, the category `CCov`, the duality
`CCov ≌ Frmᵒᵖ`, the equivalence `CCov ≌ Locale`, and the category `FuncCCov` of functional maps.

## Main declarations
- **Part 1**: `IsJoinSuplatticeOp.isBasicCover_joinElemCovers`, `IsJoinSuplatticeOp.toBasicCover`.
- **Part 2**: `coverDown`, `IsConvergentCover`, `ConvergentCover`, `ConvergentCover.of`,
  `ConvergentCover.discrete`, `nbhdCover`, `isBasicCover_nbhdCover`,
  `IsNeighborhoodPresentation.isConvergentCover_nbhdCover`,
  `IsNeighborhoodPresentation.toConvergentCover`,
  `IsNeighborhoodPresentation.coverQuotientOrderIsoOpens`, `iciIntCCov`.
- **Part 3**: `CoverQuotient.mk_coverDown_le_left`, `CoverQuotient.mk_coverDown_le_right`,
  `CoverQuotient.le_mk_coverDown`, `CoverQuotient.mk_coverDown_eq_inf`, `instFrameCoverQuotient`,
  `BasicCover.isConvergentCover_iff_isFrame`, `BasicCover.isConvergentCover_iff_exists_frame`,
  `isConvergentCover_baseCover`, `ConvergentCover.ofBase`, `frameBaseQuotientOrderIso`,
  `frameCoverQuotientOrderIso`.
- **Part 4**: `IsConvergentRel`, `isConvergentRel_iff_toSupHom_map_top_inf`, `CCov`, `CCov.Hom`,
  `CCov.mkHom`, `CCov.forgetToBCov`, `CCov.toFrameHom`, `CCov.ofFrameHom`,
  `CCov.homEquivFrameHom`, `CCov.exists_hom_of_bcovHom_iff`, `CCov.toFrmOp`, `Frm.opToCCov`,
  `CCov.equivFrmOp`, `CCov.equivLocale`.
- **Part 5**: `IsConvergentCoverMap`, `ConvergentCoverMap`, `FuncCCov`, `FuncCCov.toCCov`.
- **Part 6**: Nontrivial positive and negative witnesses on `ℤ`, `Fin 2`, and `Fin 3`.
-/

@[expose] public section

universe u
open CategoryTheory Opposite Order
namespace FormalTopology

/-! ### Part 1: Bridge from join-axiomatized suplattices -/

/-- The cover relation `JoinElemCovers join` of a join-axiomatized suplattice is a basic cover. -/
theorem IsJoinSuplatticeOp.isBasicCover_joinElemCovers {L : Type*} {join : Set L → L}
    (h : IsJoinSuplatticeOp join) : IsBasicCover (JoinElemCovers join) :=
  ⟨fun _ _ ha ↦ h.joinElemCovers_mem ha, fun _ _ _ ha hUV ↦ h.joinElemCovers_trans ha hUV⟩

/-- Bundle the basic cover `(L, JoinElemCovers join)` of a join-axiomatized suplattice. -/
def IsJoinSuplatticeOp.toBasicCover {L : Type u} {join : Set L → L}
    (h : IsJoinSuplatticeOp join) : BasicCover.{u} :=
  BasicCover.of (JoinElemCovers join) h.isBasicCover_joinElemCovers

@[simp, grind =] theorem IsJoinSuplatticeOp.cov_toBasicCover {L : Type u} {join : Set L → L}
    (h : IsJoinSuplatticeOp join) (a : L) (U : Set L) :
    h.toBasicCover.cov a U ↔ JoinElemCovers join a U := Iff.rfl

/-! ### Part 2: Convergent covers and concrete presentations -/

section ConvergentCovers
variable {S : Type*}
/-- Downward common-refinement set `U ↓ V = {b | ∃ u ∈ U, ∃ v ∈ V, b ◁ {u} ∧ b ◁ {v}}`. -/
def coverDown (cov : S → Set S → Prop) (U V : Set S) : Set S :=
  {b | ∃ u ∈ U, ∃ v ∈ V, cov b {u} ∧ cov b {v}}

theorem coverDown_def (cov : S → Set S → Prop) (U V : Set S) :
    coverDown cov U V = {b | ∃ u ∈ U, ∃ v ∈ V, cov b {u} ∧ cov b {v}} := rfl

@[simp, grind =] theorem mem_coverDown_iff {cov : S → Set S → Prop} {U V : Set S} {b : S} :
    b ∈ coverDown cov U V ↔ ∃ u ∈ U, ∃ v ∈ V, cov b {u} ∧ cov b {v} := Iff.rfl

/-- Symmetry of downward intersection: `U ↓ V = V ↓ U`. -/
theorem coverDown_comm (cov : S → Set S → Prop) (U V : Set S) :
    coverDown cov U V = coverDown cov V U :=
  Set.ext fun _ ↦ ⟨fun ⟨u, hu, v, hv, hbu, hbv⟩ ↦ ⟨v, hv, u, hu, hbv, hbu⟩,
    fun ⟨v, hv, u, hu, hbv, hbu⟩ ↦ ⟨u, hu, v, hv, hbu, hbv⟩⟩

/-- Monotonicity of `coverDown` in both subset arguments. -/
theorem coverDown_mono {cov : S → Set S → Prop} {U₁ U₂ V₁ V₂ : Set S}
    (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) : coverDown cov U₁ V₁ ⊆ coverDown cov U₂ V₂ :=
  fun _ ⟨u, hu, v, hv, hbu, hbv⟩ ↦ ⟨u, hU hu, v, hV hv, hbu, hbv⟩

@[simp] theorem coverDown_empty_left (cov : S → Set S → Prop) (V : Set S) :
    coverDown cov ∅ V = ∅ := by ext b; simp

@[simp] theorem coverDown_empty_right (cov : S → Set S → Prop) (U : Set S) :
    coverDown cov U ∅ = ∅ := by ext b; simp

@[simp] theorem coverDown_union_left (cov : S → Set S → Prop) (U₁ U₂ V : Set S) :
    coverDown cov (U₁ ∪ U₂) V = coverDown cov U₁ V ∪ coverDown cov U₂ V :=
  Set.ext fun _ ↦ ⟨fun ⟨u, hu, v, hv, hbu, hbv⟩ ↦ hu.elim (fun h ↦ Or.inl ⟨u, h, v, hv, hbu, hbv⟩)
      (fun h ↦ Or.inr ⟨u, h, v, hv, hbu, hbv⟩),
    fun h ↦ h.elim (fun ⟨u, hu, v, hv, hbu, hbv⟩ ↦ ⟨u, Or.inl hu, v, hv, hbu, hbv⟩)
      (fun ⟨u, hu, v, hv, hbu, hbv⟩ ↦ ⟨u, Or.inr hu, v, hv, hbu, hbv⟩)⟩

@[simp] theorem coverDown_union_right (cov : S → Set S → Prop) (U V₁ V₂ : Set S) :
    coverDown cov U (V₁ ∪ V₂) = coverDown cov U V₁ ∪ coverDown cov U V₂ := by
  rw [coverDown_comm, coverDown_union_left, coverDown_comm cov V₁ U, coverDown_comm cov V₂ U]

/-- Left distributivity of `coverDown` over arbitrary set unions. -/
theorem coverDown_sUnion_left (cov : S → Set S → Prop) (ℱ : Set (Set S)) (V : Set S) :
    coverDown cov (⋃₀ ℱ) V = ⋃ U ∈ ℱ, coverDown cov U V := by
  ext b; simp only [mem_coverDown_iff, Set.mem_sUnion, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨u, ⟨U, hU, huU⟩, v, hv, hbu, hbv⟩ ↦ ⟨U, hU, u, huU, v, hv, hbu, hbv⟩,
    fun ⟨U, hU, u, huU, v, hv, hbu, hbv⟩ ↦ ⟨u, ⟨U, hU, huU⟩, v, hv, hbu, hbv⟩⟩

/-- Right distributivity of `coverDown` over arbitrary set unions. -/
theorem coverDown_sUnion_right (cov : S → Set S → Prop) (U : Set S) (ℱ : Set (Set S)) :
    coverDown cov U (⋃₀ ℱ) = ⋃ V ∈ ℱ, coverDown cov U V := by
  rw [coverDown_comm, coverDown_sUnion_left]; simp_rw [coverDown_comm cov _ U]

/-- For `memCover`, downward intersection coincides with set intersection `∩`. -/
@[simp] theorem coverDown_memCover (U V : Set S) : coverDown memCover U V = U ∩ V :=
  Set.ext fun b ↦ ⟨fun ⟨_, hu, _, hv, hbu, hbv⟩ ↦
    ⟨Set.mem_singleton_iff.mp hbu ▸ hu, Set.mem_singleton_iff.mp hbv ▸ hv⟩,
    fun ⟨hbU, hbV⟩ ↦ ⟨b, hbU, b, hbV, rfl, rfl⟩⟩

/-- For any basic cover `cov`, `U ↓ V ◁ U`. -/
theorem coverDown_subset_of_basic {cov : S → Set S → Prop} (hcov : IsBasicCover cov)
    (U V : Set S) : SubsetCovers cov (coverDown cov U V) U :=
  fun _ ⟨_, hu, _, _, hbu, _⟩ ↦ hcov.mono (Set.singleton_subset_iff.mpr hu) hbu

/-- For any basic cover `cov`, `U ↓ V ◁ V`. -/
theorem coverDown_subset_of_basic_right {cov : S → Set S → Prop} (hcov : IsBasicCover cov)
    (U V : Set S) : SubsetCovers cov (coverDown cov U V) V := by
  rw [coverDown_comm]; exact coverDown_subset_of_basic hcov V U

/-- A cover `cov` is convergent if it is basic and `cov a U → cov a V → cov a (coverDown cov U V)`.
-/
def IsConvergentCover (cov : S → Set S → Prop) : Prop :=
  IsBasicCover cov ∧ ∀ (a : S) (U V : Set S), cov a U → cov a V → cov a (coverDown cov U V)

theorem isConvergentCover_def (cov : S → Set S → Prop) : IsConvergentCover cov ↔
    IsBasicCover cov ∧ ∀ (a : S) (U V : Set S), cov a U → cov a V → cov a (coverDown cov U V) :=
  Iff.rfl

theorem IsConvergentCover.toIsBasicCover {cov : S → Set S → Prop} (h : IsConvergentCover cov) :
    IsBasicCover cov := h.1

theorem IsConvergentCover.convergent {cov : S → Set S → Prop} (h : IsConvergentCover cov)
    {a : S} {U V : Set S} (hU : cov a U) (hV : cov a V) : cov a (coverDown cov U V) :=
  h.2 a U V hU hV

/-- The discrete membership cover `memCover` is convergent on any type `S`. -/
theorem isConvergentCover_memCover (S : Type*) : IsConvergentCover (memCover (S := S)) :=
  ⟨isBasicCover_memCover S, fun _ _ _ hU hV ↦ by
    rw [memCover_iff, coverDown_memCover]; exact ⟨hU, hV⟩⟩

/-- A bundled convergent basic cover `(S, ◁)`: a `BasicCover` satisfying binary convergence. -/
structure ConvergentCover : Type (u + 1) extends BasicCover.{u} where
  /-- Binary convergence axiom: if `a ◁ U` and `a ◁ V`, then `a ◁ U ↓ V`. -/
  convergent : ∀ (a : carrier) (U V : Set carrier), cov a U → cov a V → cov a (coverDown cov U V)

/-- Coerce a `ConvergentCover` to its underlying carrier type. -/
instance : CoeSort ConvergentCover.{u} (Type u) := ⟨fun 𝒮 ↦ 𝒮.carrier⟩

namespace ConvergentCover
/-- Construct a `ConvergentCover` from a type, a cover relation, and `IsConvergentCover`. -/
def of {S : Type u} (cov : S → Set S → Prop) (h : IsConvergentCover cov) : ConvergentCover.{u} :=
  ⟨BasicCover.of cov h.toIsBasicCover, h.2⟩

/-- Extract `IsConvergentCover 𝒮.cov` from a bundled `ConvergentCover`. -/
theorem isConvergentCover (𝒮 : ConvergentCover.{u}) : IsConvergentCover 𝒮.cov :=
  ⟨𝒮.isBasicCover, 𝒮.convergent⟩

/-- The discrete convergent cover `(S, ∈)` on any type `S`. -/
def discrete (S : Type u) : ConvergentCover.{u} :=
  ⟨⟨S, memCover, isBasicCover_memCover S⟩, (isConvergentCover_memCover S).2⟩

theorem toBasicCover_discrete (S : Type u) :
    (discrete S).toBasicCover = BasicCover.discrete S := rfl

@[simp, grind =] theorem cov_discrete {S : Type u} (a : S) (U : Set S) :
    (discrete S).cov a U ↔ a ∈ U := Iff.rfl
end ConvergentCover

section ConcreteNbhd
variable {X : Type*}
/-- Cover relation `a ◁_N U` induced by `N : S → Set X`: `N a ⊆ ⋃ u ∈ U, N u`. -/
def nbhdCover (N : S → Set X) (a : S) (U : Set S) : Prop := N a ⊆ ⋃ u ∈ U, N u

theorem nbhdCover_def (N : S → Set X) (a : S) (U : Set S) :
    nbhdCover N a U ↔ N a ⊆ ⋃ u ∈ U, N u := Iff.rfl

@[simp, grind =] theorem nbhdCover_iff {N : S → Set X} {a : S} {U : Set S} :
    nbhdCover N a U ↔ N a ⊆ ⋃ u ∈ U, N u := Iff.rfl

theorem nbhdCover_singleton_iff {N : S → Set X} {a b : S} :
    nbhdCover N a {b} ↔ N a ⊆ N b := by simp only [nbhdCover_iff, Set.biUnion_singleton]

/-- On singletons, `coverDown (nbhdCover N) {a} {b}` agrees with `nbhdDown N a b`. -/
theorem coverDown_nbhdCover_singleton (N : S → Set X) (a b : S) :
    coverDown (nbhdCover N) {a} {b} = nbhdDown N a b := by
  ext c; simp only [mem_coverDown_iff, Set.mem_singleton_iff, exists_eq_left,
    nbhdCover_singleton_iff, mem_nbhdDown_iff]

/-- Every neighborhood map `N : S → Set X` induces a basic cover `nbhdCover N`. -/
theorem isBasicCover_nbhdCover (N : S → Set X) : IsBasicCover (nbhdCover N) :=
  ⟨fun _ _ ha _ hxa ↦ Set.mem_biUnion ha hxa, fun _ _ _ hU hUV _ hxa ↦ by
    obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp (hU hxa); exact hUV u hu hxu⟩

/-- Every concrete neighborhood presentation `(X, S, N)` induces a convergent cover. -/
theorem IsNeighborhoodPresentation.isConvergentCover_nbhdCover {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) : IsConvergentCover (nbhdCover N) := by
  refine ⟨isBasicCover_nbhdCover N, fun a U V hU hV x hxa ↦ ?_⟩
  obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp (hU hxa)
  obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp (hV hxa)
  obtain ⟨c, hxc, hcuv⟩ := hN.exists_subset_inter ⟨hxu, hxv⟩
  exact Set.mem_biUnion ⟨u, hu, v, hv,
    nbhdCover_singleton_iff.mpr (hcuv.trans Set.inter_subset_left),
    nbhdCover_singleton_iff.mpr (hcuv.trans Set.inter_subset_right)⟩ hxc

/-- Bundle the convergent cover `(S, ◁_N)` induced by a neighborhood presentation `N`. -/
def IsNeighborhoodPresentation.toConvergentCover {S : Type u} {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) : ConvergentCover.{u} :=
  ⟨⟨S, nbhdCover N, isBasicCover_nbhdCover N⟩, hN.isConvergentCover_nbhdCover.2⟩

@[simp, grind =] theorem IsNeighborhoodPresentation.cov_toConvergentCover {S : Type u}
    {N : S → Set X} (hN : IsNeighborhoodPresentation N) (a : S) (U : Set S) :
    hN.toConvergentCover.cov a U ↔ N a ⊆ ⋃ u ∈ U, N u := Iff.rfl

/-- For any neighborhood presentation `(X, S, N)`, the cover quotient of `hN.toConvergentCover`
is order-isomorphic (hence frame-isomorphic) to the open-set frame of `neighborhoodTopology N`. -/
def IsNeighborhoodPresentation.coverQuotientOrderIsoOpens {S : Type u} {N : S → Set X}
    (hN : IsNeighborhoodPresentation N) :
    CoverQuotient hN.toConvergentCover.toBasicCover ≃o
      @TopologicalSpace.Opens X (neighborhoodTopology N) :=
  let _ : TopologicalSpace X := neighborhoodTopology N
  { toFun := Quotient.lift (s := hN.toConvergentCover.toBasicCover.subsetSetoid)
      (fun U : Set S ↦ (⟨extSetOfRel (relOfNbhd N) U, hN.isOpen_extSetOfRel U⟩ :
        TopologicalSpace.Opens X))
      (fun (U V : Set S) (hUV : SubsetEquiv (nbhdCover N) U V) ↦ TopologicalSpace.Opens.ext <| by
        change extSetOfRel (relOfNbhd N) U = extSetOfRel (relOfNbhd N) V
        rw [extSetOfRel_relOfNbhd, extSetOfRel_relOfNbhd]
        exact Set.Subset.antisymm (Set.iUnion₂_subset hUV.1) (Set.iUnion₂_subset hUV.2))
    invFun := fun W ↦ CoverQuotient.mk (𝒮 := hN.toConvergentCover.toBasicCover)
      ({a : S | N a ⊆ (W : Set X)} : Set S)
    left_inv := fun q ↦ by
      obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep q; let U' : Set S := U
      refine CoverQuotient.mk_eq_mk_iff.mpr ⟨fun (a : S) ha ↦ ?_, fun (u : S) hu ↦ ?_⟩
      · have ha' : N a ⊆ extSetOfRel (relOfNbhd N) U' := ha; rwa [extSetOfRel_relOfNbhd] at ha'
      · exact (isBasicCover_nbhdCover N).mem (a := u) fun x hxu ↦
          (mem_extSetOfRel_iff (relOfNbhd N) U' x).mpr ⟨u, hu, hxu⟩
    right_inv := fun W ↦ TopologicalSpace.Opens.ext <| by
      change extSetOfRel (relOfNbhd N) {a : S | N a ⊆ (W : Set X)} = (W : Set X)
      rw [extSetOfRel_relOfNbhd]; refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ h ↦ h) ?_
      intro x hxW; obtain ⟨U, hWU⟩ := hN.isOpen_iff_exists_extSetOfRel.mp W.isOpen
      obtain ⟨u, huU, hxu⟩ := (mem_extSetOfRel_iff (relOfNbhd N) U x).mp (hWU ▸ hxW)
      exact Set.mem_biUnion (fun y hyu ↦ by
        rw [hWU]; exact (mem_extSetOfRel_iff (relOfNbhd N) U y).mpr ⟨u, huU, hyu⟩) hxu
    map_rel_iff' := fun {q₁ q₂} ↦ by
      obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep q₁; obtain ⟨V, rfl⟩ := CoverQuotient.exists_rep q₂
      let U' : Set S := U; let V' : Set S := V
      change extSetOfRel (relOfNbhd N) U' ⊆ extSetOfRel (relOfNbhd N) V' ↔
        SubsetCovers (nbhdCover N) U' V'
      rw [extSetOfRel_relOfNbhd, extSetOfRel_relOfNbhd, Set.iUnion₂_subset_iff]; rfl }

@[simp] theorem IsNeighborhoodPresentation.coverQuotientOrderIsoOpens_apply_mk {S : Type u}
    {N : S → Set X} (hN : IsNeighborhoodPresentation N) (U : Set S) :
    (hN.coverQuotientOrderIsoOpens (CoverQuotient.mk (𝒮 := hN.toConvergentCover.toBasicCover) U) :
      Set X) = extSetOfRel (relOfNbhd N) U := rfl

@[simp] theorem IsNeighborhoodPresentation.coverQuotientOrderIsoOpens_symm_apply {S : Type u}
    {N : S → Set X} (hN : IsNeighborhoodPresentation N)
    (W : @TopologicalSpace.Opens X (neighborhoodTopology N)) :
    hN.coverQuotientOrderIsoOpens.symm W = CoverQuotient.mk
      (𝒮 := hN.toConvergentCover.toBasicCover) ({a : S | N a ⊆ (W : Set X)} : Set S) := rfl

/-- Reusable positive convergent-cover witness on `ℤ` induced by the upper rays `Set.Ici a`. -/
def iciIntCCov : ConvergentCover.{0} := isNeighborhoodPresentation_ici_int.toConvergentCover

@[simp] theorem iciIntCCov_cov_iff (a : ℤ) (U : Set ℤ) :
    iciIntCCov.cov a U ↔ ∃ u ∈ U, u ≤ a := by
  change Set.Ici a ⊆ ⋃ u ∈ U, Set.Ici u ↔ ∃ u ∈ U, u ≤ a
  refine ⟨fun h ↦ ?_, fun ⟨u, hu, hua⟩ _ hax ↦ Set.mem_biUnion hu (le_trans hua hax)⟩
  obtain ⟨u, hu, hau⟩ := Set.mem_iUnion₂.mp (h (Set.mem_Ici.mpr le_rfl)); exact ⟨u, hu, hau⟩

theorem iciIntCCov_coverDown_iff (U V : Set ℤ) (b : ℤ) :
    b ∈ coverDown (S := ℤ) iciIntCCov.cov U V ↔ ∃ u ∈ U, ∃ v ∈ V, u ≤ b ∧ v ≤ b :=
  ⟨fun ⟨u, hu, v, hv, hbu, hbv⟩ ↦
    let ⟨_, hu', hub⟩ := (iciIntCCov_cov_iff b {u}).mp hbu
    let ⟨_, hv', hvb⟩ := (iciIntCCov_cov_iff b {v}).mp hbv
    ⟨u, hu, v, hv, Set.mem_singleton_iff.mp hu' ▸ hub, Set.mem_singleton_iff.mp hv' ▸ hvb⟩,
   fun ⟨u, hu, v, hv, hub, hvb⟩ ↦ ⟨u, hu, v, hv,
    (iciIntCCov_cov_iff b {u}).mpr ⟨u, rfl, hub⟩, (iciIntCCov_cov_iff b {v}).mpr ⟨v, rfl, hvb⟩⟩⟩
end ConcreteNbhd
end ConvergentCovers

/-! ### Part 3: Frame structure on `CoverQuotient` and base characterization -/

section FrameStructure
namespace CoverQuotient
/-- For any basic cover `𝒮`, `[U ↓ V] ≤ [U]` in `CoverQuotient 𝒮`. -/
theorem mk_coverDown_le_left {𝒮 : BasicCover.{u}} (U V : Set 𝒮) :
    mk (𝒮 := 𝒮) (coverDown 𝒮.cov U V) ≤ mk U := coverDown_subset_of_basic 𝒮.isBasicCover U V

/-- For any basic cover `𝒮`, `[U ↓ V] ≤ [V]` in `CoverQuotient 𝒮`. -/
theorem mk_coverDown_le_right {𝒮 : BasicCover.{u}} (U V : Set 𝒮) :
    mk (𝒮 := 𝒮) (coverDown 𝒮.cov U V) ≤ mk V := coverDown_subset_of_basic_right 𝒮.isBasicCover U V

/-- In a convergent cover `𝒮`, any lower bound of `[U]` and `[V]` lies below `[U ↓ V]`. -/
theorem le_mk_coverDown {𝒮 : ConvergentCover.{u}} {x : CoverQuotient 𝒮.toBasicCover}
    {U V : Set 𝒮} (hxU : x ≤ mk U) (hxV : x ≤ mk V) :
    x ≤ mk (𝒮 := 𝒮.toBasicCover) (coverDown 𝒮.cov U V) := by
  obtain ⟨W, rfl⟩ := exists_rep x; exact fun w hw ↦ 𝒮.convergent w U V (hxU w hw) (hxV w hw)

/-- In a convergent cover `𝒮`, binary meets in `CoverQuotient` equal `[U ↓ V]`. -/
theorem mk_coverDown_eq_inf {𝒮 : ConvergentCover.{u}} (U V : Set 𝒮) :
    mk (𝒮 := 𝒮.toBasicCover) (coverDown 𝒮.cov U V) = mk U ⊓ mk V :=
  le_antisymm (le_inf (mk_coverDown_le_left U V) (mk_coverDown_le_right U V))
    (le_mk_coverDown inf_le_left inf_le_right)

@[simp] theorem inf_mk {𝒮 : ConvergentCover.{u}} (U V : Set 𝒮) :
    mk (𝒮 := 𝒮.toBasicCover) U ⊓ mk V = mk (coverDown 𝒮.cov U V) := (mk_coverDown_eq_inf U V).symm
end CoverQuotient

/-- Frame instance on `CoverQuotient 𝒮.toBasicCover` for any convergent cover `𝒮`, extending
the existing `CoverQuotient.instCompleteLattice` without any typeclass diamond. -/
instance instFrameCoverQuotient (𝒮 : ConvergentCover.{u}) :
    Order.Frame (CoverQuotient 𝒮.toBasicCover) := Order.Frame.ofMinimalAxioms
  { inf_sSup_le_iSup_inf := fun x s ↦ by
      obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep x
      change CoverQuotient.mk U ⊓ CoverQuotient.mk (⋃₀ {V : Set 𝒮 | CoverQuotient.mk V ∈ s}) ≤ _
      rw [CoverQuotient.inf_mk, CoverQuotient.mk_le_iff]
      rintro b ⟨u, hu, v, ⟨V, hVs, hvV⟩, hbu, hbv⟩
      have hb : CoverQuotient.mkSingleton (𝒮 := 𝒮.toBasicCover) b ≤
          CoverQuotient.mk U ⊓ CoverQuotient.mk V := by
        rw [CoverQuotient.inf_mk]; exact CoverQuotient.mkSingleton_le_mk_iff.mpr
          (𝒮.toBasicCover.mem ⟨u, hu, v, hvV, hbu, hbv⟩)
      exact le_trans hb (le_iSup₂ (f := fun y (_ : y ∈ s) ↦ CoverQuotient.mk U ⊓ y)
        (CoverQuotient.mk V) hVs) }

/-- A basic cover `𝒮` is convergent iff its quotient lattice satisfies frame distributivity. -/
theorem BasicCover.isConvergentCover_iff_isFrame (𝒮 : BasicCover.{u}) : IsConvergentCover 𝒮.cov ↔
    ∀ (x : CoverQuotient 𝒮) (s : Set (CoverQuotient 𝒮)), x ⊓ sSup s ≤ ⨆ y ∈ s, x ⊓ y := by
  refine ⟨fun h x s ↦ ?_, fun hdist ↦ ⟨𝒮.isBasicCover, fun a U V haU haV ↦ ?_⟩⟩
  · let 𝒞 : ConvergentCover.{u} := ⟨𝒮, h.2⟩
    let _ : Order.Frame (CoverQuotient 𝒞.toBasicCover) := instFrameCoverQuotient 𝒞
    exact _root_.inf_sSup_eq.le
  · let _ : Order.Frame (CoverQuotient 𝒮) := Order.Frame.ofMinimalAxioms ⟨hdist⟩
    rw [← CoverQuotient.mkSingleton_le_mk_iff]
    refine le_trans (le_inf (CoverQuotient.mkSingleton_le_mk_iff.mpr haU)
      (CoverQuotient.mkSingleton_le_mk_iff.mpr haV)) ?_
    rw [CoverQuotient.mk_eq_iSup_mkSingleton U, CoverQuotient.mk_eq_iSup_mkSingleton V]
    simp_rw [iSup_inf_eq, inf_iSup_eq]; refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ ?_
    rw [← CoverQuotient.isSuplatticeBase_canonicalBase 𝒮
      (CoverQuotient.mkSingleton u ⊓ CoverQuotient.mkSingleton v)]
    refine sSup_le ?_; rintro _ ⟨⟨b, rfl⟩, hb⟩
    exact CoverQuotient.mkSingleton_le_mk_iff.mpr
      (𝒮.mem ⟨u, hu, v, hv, CoverQuotient.mkSingleton_le_mk_iff.mp (hb.trans inf_le_left),
        CoverQuotient.mkSingleton_le_mk_iff.mp (hb.trans inf_le_right)⟩)

private lemma frame_inf_sSup_le {α : Type*} (C : CompleteLattice α) (F : Order.Frame α)
    (hF : F.toCompleteLattice = C) (x : α) (s : Set α) :
    let _ := C; x ⊓ sSup s ≤ ⨆ y ∈ s, x ⊓ y := by subst hF; exact (@inf_sSup_eq α F s x).le

/-- A basic cover `𝒮` is convergent iff `CoverQuotient 𝒮` admits an `Order.Frame` structure
extending its canonical `CompleteLattice` (`CoverQuotient.instCompleteLattice`). -/
theorem BasicCover.isConvergentCover_iff_exists_frame (𝒮 : BasicCover.{u}) :
    IsConvergentCover 𝒮.cov ↔ ∃ F : Order.Frame (CoverQuotient 𝒮),
      F.toCompleteLattice = CoverQuotient.instCompleteLattice := by
  rw [BasicCover.isConvergentCover_iff_isFrame]
  exact ⟨fun h ↦ ⟨Order.Frame.ofMinimalAxioms ⟨h⟩, rfl⟩,
    fun ⟨F, hF⟩ x s ↦ frame_inf_sSup_le CoverQuotient.instCompleteLattice F hF x s⟩

/-- Any suplattice base `B` of a frame `L` induces a convergent cover `baseCover B`, with no extra
assumptions on `B`. -/
theorem isConvergentCover_baseCover {L : Type*} [Order.Frame L] {B : Set L}
    (hB : IsSuplatticeBase B) : IsConvergentCover (baseCover B) := by
  refine ⟨isBasicCover_baseCover B, fun a U V hU hV ↦ ?_⟩
  rw [baseCover_iff] at hU hV ⊢; refine le_trans (le_inf hU hV) ?_
  rw [sSup_inf_eq]; refine iSup₂_le fun _ hx ↦ ?_; rcases hx with ⟨u, hu, rfl⟩
  rw [inf_sSup_eq]; refine iSup₂_le fun _ hy ↦ ?_; rcases hy with ⟨v, hv, rfl⟩
  rw [← hB ((u : L) ⊓ (v : L))]
  refine sSup_le fun b ⟨hbB, hb⟩ ↦ le_sSup ⟨⟨b, hbB⟩, ⟨u, hu, v, hv, ?_, ?_⟩, rfl⟩
  · simpa only [baseCover_iff, Set.image_singleton, sSup_singleton] using hb.trans inf_le_left
  · simpa only [baseCover_iff, Set.image_singleton, sSup_singleton] using hb.trans inf_le_right

section FrameBase
variable {L : Type u} [Order.Frame L] {B : Set L}
/-- Bundle the convergent cover `(B, baseCover B)` on a suplattice base `B` of a frame `L`. -/
def ConvergentCover.ofBase (hB : IsSuplatticeBase B) : ConvergentCover.{u} :=
  ⟨BasicCover.ofBase B, (isConvergentCover_baseCover hB).2⟩

theorem ConvergentCover.toBasicCover_ofBase (hB : IsSuplatticeBase B) :
    (ofBase hB).toBasicCover = BasicCover.ofBase B := rfl

@[simp, grind =] theorem ConvergentCover.cov_ofBase (hB : IsSuplatticeBase B) (a : B) (U : Set B) :
    (ofBase hB).cov a U ↔ (a : L) ≤ sSup (Subtype.val '' U) := Iff.rfl

/-- Order isomorphism `CoverQuotient (ofBase hB) ≃o L` for any suplattice base `B` of a frame. -/
def frameBaseQuotientOrderIso (hB : IsSuplatticeBase B) :
    CoverQuotient (ConvergentCover.ofBase hB).toBasicCover ≃o L := baseCoverQuotientOrderIso hB

@[simp] theorem frameBaseQuotientOrderIso_apply_mk (hB : IsSuplatticeBase B) (U : Set B) :
    frameBaseQuotientOrderIso hB (CoverQuotient.mk U) = sSup (Subtype.val '' U) := rfl

@[simp] theorem frameBaseQuotientOrderIso_symm_apply (hB : IsSuplatticeBase B) (p : L) :
    (frameBaseQuotientOrderIso hB).symm p = CoverQuotient.mk {a : B | (a : L) ≤ p} := rfl

/-- Order isomorphism `CoverQuotient (ofBase isSuplatticeBase_univ) ≃o L` for any frame `L`. -/
def frameCoverQuotientOrderIso :
    CoverQuotient (ConvergentCover.ofBase (isSuplatticeBase_univ (L := L))).toBasicCover ≃o L :=
  frameBaseQuotientOrderIso isSuplatticeBase_univ
end FrameBase
end FrameStructure

/-! ### Part 4: `IsConvergentRel`, `CCov`, frame duality, and locale equivalence -/

section ConvergentRelAndCategories
/-- A binary relation `s : 𝒮₁ → 𝒮₂ → Prop` between convergent covers is convergent if it respects
covers, covers `Set.univ`, and preserves `coverDown` up to covering. -/
def IsConvergentRel (𝒮₁ 𝒮₂ : ConvergentCover.{u}) (s : 𝒮₁ → 𝒮₂ → Prop) : Prop :=
  RespectsCovers 𝒮₁.toBasicCover 𝒮₂.toBasicCover s ∧
    SubsetCovers 𝒮₁.cov Set.univ (relPreimage s Set.univ) ∧
    ∀ U V : Set 𝒮₂, SubsetCovers 𝒮₁.cov (coverDown 𝒮₁.cov (relPreimage s U) (relPreimage s V))
      (relPreimage s (coverDown 𝒮₂.cov U V))

theorem isConvergentRel_def (𝒮₁ 𝒮₂ : ConvergentCover.{u}) (s : 𝒮₁ → 𝒮₂ → Prop) :
    IsConvergentRel 𝒮₁ 𝒮₂ s ↔ RespectsCovers 𝒮₁.toBasicCover 𝒮₂.toBasicCover s ∧
      SubsetCovers 𝒮₁.cov Set.univ (relPreimage s Set.univ) ∧
      ∀ U V : Set 𝒮₂, SubsetCovers 𝒮₁.cov (coverDown 𝒮₁.cov (relPreimage s U) (relPreimage s V))
        (relPreimage s (coverDown 𝒮₂.cov U V)) := Iff.rfl

section ConvergentRelAPI
variable {𝒮₁ 𝒮₂ 𝒮₃ : ConvergentCover.{u}} {s s' : 𝒮₁ → 𝒮₂ → Prop} {t : 𝒮₂ → 𝒮₃ → Prop}
theorem IsConvergentRel.respectsCovers (hs : IsConvergentRel 𝒮₁ 𝒮₂ s) :
    RespectsCovers 𝒮₁.toBasicCover 𝒮₂.toBasicCover s := hs.1

theorem IsConvergentRel.top_covered (hs : IsConvergentRel 𝒮₁ 𝒮₂ s) :
    SubsetCovers 𝒮₁.cov Set.univ (relPreimage s Set.univ) := hs.2.1

theorem IsConvergentRel.coverDown_covered (hs : IsConvergentRel 𝒮₁ 𝒮₂ s) (U V : Set 𝒮₂) :
    SubsetCovers 𝒮₁.cov (coverDown 𝒮₁.cov (relPreimage s U) (relPreimage s V))
      (relPreimage s (coverDown 𝒮₂.cov U V)) := hs.2.2 U V

/-- A cover-respecting relation `s` is convergent iff `BCov.toSupHom [s]` preserves `⊤` and `⊓`. -/
theorem isConvergentRel_iff_toSupHom_map_top_inf
    (hs : RespectsCovers 𝒮₁.toBasicCover 𝒮₂.toBasicCover s) : IsConvergentRel 𝒮₁ 𝒮₂ s ↔
      BCov.toSupHom (BCov.mkHom s hs) ⊤ = ⊤ ∧
        ∀ x y : CoverQuotient 𝒮₂.toBasicCover, BCov.toSupHom (BCov.mkHom s hs) (x ⊓ y) =
          BCov.toSupHom (BCov.mkHom s hs) x ⊓ BCov.toSupHom (BCov.mkHom s hs) y := by
  refine ⟨fun h ↦ ⟨le_antisymm le_top ?_, fun x y ↦ ?_⟩, fun ⟨htop, hinf⟩ ↦ ⟨hs, ?_, fun U V ↦ ?_⟩⟩
  · simp_rw [CoverQuotient.top_eq_mk_univ, BCov.toSupHom_mkHom_apply_mk,
      CoverQuotient.mk_le_mk_iff]; exact h.top_covered
  · obtain ⟨U, rfl⟩ := CoverQuotient.exists_rep x; obtain ⟨V, rfl⟩ := CoverQuotient.exists_rep y
    rw [CoverQuotient.inf_mk, BCov.toSupHom_mkHom_apply_mk, BCov.toSupHom_mkHom_apply_mk,
      BCov.toSupHom_mkHom_apply_mk, CoverQuotient.inf_mk]
    exact le_antisymm (CoverQuotient.le_mk_coverDown
      (CoverQuotient.mk_le_mk_iff.mpr (hs _ _ (coverDown_subset_of_basic 𝒮₂.isBasicCover U V)))
      (CoverQuotient.mk_le_mk_iff.mpr
        (hs _ _ (coverDown_subset_of_basic_right 𝒮₂.isBasicCover U V))))
      (CoverQuotient.mk_le_mk_iff.mpr (h.coverDown_covered U V))
  · exact CoverQuotient.mk_le_mk_iff.mp <| by
      rw [← CoverQuotient.top_eq_mk_univ, ← BCov.toSupHom_mkHom_apply_mk s hs,
        ← CoverQuotient.top_eq_mk_univ, htop]
  · have hEq := hinf (CoverQuotient.mk U) (CoverQuotient.mk V)
    rw [CoverQuotient.inf_mk, BCov.toSupHom_mkHom_apply_mk, BCov.toSupHom_mkHom_apply_mk,
      BCov.toSupHom_mkHom_apply_mk, CoverQuotient.inf_mk] at hEq
    exact CoverQuotient.mk_le_mk_iff.mp hEq.symm.le

/-- The identity relation `relId 𝒮` on a convergent cover `𝒮` is convergent. -/
theorem isConvergentRel_relId (𝒮 : ConvergentCover.{u}) : IsConvergentRel 𝒮 𝒮 (relId 𝒮) := by
  rw [isConvergentRel_iff_toSupHom_map_top_inf (respectsCovers_relId 𝒮.toBasicCover)]
  have hid : BCov.mkHom (relId 𝒮) (respectsCovers_relId 𝒮.toBasicCover) = 𝟙 𝒮.toBasicCover := rfl
  rw [hid, BCov.toSupHom_id]; exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- Relational composition preserves `IsConvergentRel`. -/
theorem isConvergentRel_relComp (hs : IsConvergentRel 𝒮₁ 𝒮₂ s) (ht : IsConvergentRel 𝒮₂ 𝒮₃ t) :
    IsConvergentRel 𝒮₁ 𝒮₃ (relComp t s) := by
  have hcomp := respectsCovers_relComp hs.respectsCovers ht.respectsCovers
  rw [isConvergentRel_iff_toSupHom_map_top_inf hcomp]
  have hs' := (isConvergentRel_iff_toSupHom_map_top_inf hs.respectsCovers).mp hs
  have ht' := (isConvergentRel_iff_toSupHom_map_top_inf ht.respectsCovers).mp ht
  have heq : BCov.mkHom (relComp t s) hcomp =
      BCov.mkHom s hs.respectsCovers ≫ BCov.mkHom t ht.respectsCovers := rfl
  rw [heq, BCov.toSupHom_comp]
  exact ⟨by rw [sSupHom.comp_apply, ht'.1, hs'.1],
    fun x y ↦ by rw [sSupHom.comp_apply, ht'.2 x y, hs'.2]; rfl⟩

private theorem respectsCovers_of_coverRelEquiv {ℬ₁ ℬ₂ : BasicCover.{u}} {r r' : ℬ₁ → ℬ₂ → Prop}
    (hr : RespectsCovers ℬ₁ ℬ₂ r) (heq : CoverRelEquiv ℬ₁ ℬ₂ r r') : RespectsCovers ℬ₁ ℬ₂ r' :=
  fun U V hUV ↦ SubsetCovers.trans ℬ₁.isBasicCover (heq U).2
    (SubsetCovers.trans ℬ₁.isBasicCover (hr U V hUV) (heq V).1)

/-- Convergence of a relation is invariant under `CoverRelEquiv`. -/
theorem IsConvergentRel.of_coverRelEquiv (hs : IsConvergentRel 𝒮₁ 𝒮₂ s)
    (heq : CoverRelEquiv 𝒮₁.toBasicCover 𝒮₂.toBasicCover s s') : IsConvergentRel 𝒮₁ 𝒮₂ s' := by
  have hs' := respectsCovers_of_coverRelEquiv hs.respectsCovers heq
  rw [isConvergentRel_iff_toSupHom_map_top_inf hs',
    (BCov.hom_eq_iff hs' hs.respectsCovers).mpr (coverRelEquiv_symm heq)]
  exact (isConvergentRel_iff_toSupHom_map_top_inf hs.respectsCovers).mp hs
end ConvergentRelAPI

/-- The category `CCov` of convergent covers and equivalence classes of convergent relations. -/
abbrev CCov : Type (u + 1) := ConvergentCover.{u}

namespace CCov
/-- Setoid on convergent relations from `𝒮₁` to `𝒮₂` modulo `CoverRelEquiv`. -/
def relSetoid (𝒮₁ 𝒮₂ : ConvergentCover.{u}) :
    Setoid {s : 𝒮₁ → 𝒮₂ → Prop // IsConvergentRel 𝒮₁ 𝒮₂ s} where
  r x y := CoverRelEquiv 𝒮₁.toBasicCover 𝒮₂.toBasicCover x.val y.val
  iseqv := ⟨fun x ↦ coverRelEquiv_refl _ _ x.val, coverRelEquiv_symm, coverRelEquiv_trans⟩

/-- Morphisms in `CCov`: equivalence classes of convergent relations modulo `CoverRelEquiv`. -/
def Hom (𝒮₁ 𝒮₂ : ConvergentCover.{u}) : Type u := Quotient (relSetoid 𝒮₁ 𝒮₂)

/-- Category structure on `CCov`. -/
instance instCategory : Category.{u} CCov.{u} where
  Hom 𝒮₁ 𝒮₂ := Hom 𝒮₁ 𝒮₂
  id 𝒮 := Quotient.mk (relSetoid 𝒮 𝒮) ⟨relId 𝒮, isConvergentRel_relId 𝒮⟩
  comp {𝒮₁ 𝒮₂ 𝒮₃} f g := Quotient.lift₂
    (fun (x : {s : 𝒮₁ → 𝒮₂ → Prop // IsConvergentRel 𝒮₁ 𝒮₂ s})
         (y : {t : 𝒮₂ → 𝒮₃ → Prop // IsConvergentRel 𝒮₂ 𝒮₃ t}) ↦
      (Quotient.mk (relSetoid 𝒮₁ 𝒮₃)
        ⟨relComp y.val x.val, isConvergentRel_relComp x.property y.property⟩ : Hom 𝒮₁ 𝒮₃))
    (fun x₁ _ _ _ (hx : CoverRelEquiv _ _ _ _) (hy : CoverRelEquiv _ _ _ _) ↦
      Quotient.sound (s := relSetoid 𝒮₁ 𝒮₃)
        (coverRelEquiv_comp_congr x₁.property.respectsCovers hx hy))
    f g
  id_comp {𝒮₁ 𝒮₂} f := Quotient.inductionOn f fun ⟨s, _⟩ ↦ Quotient.sound (s := relSetoid _ _) <|
    show CoverRelEquiv 𝒮₁.toBasicCover 𝒮₂.toBasicCover (relComp s (relId 𝒮₁)) s by
      rw [relComp_id_right]; exact coverRelEquiv_refl _ _ s
  comp_id {𝒮₁ 𝒮₂} f := Quotient.inductionOn f fun ⟨s, _⟩ ↦ Quotient.sound (s := relSetoid _ _) <|
    show CoverRelEquiv 𝒮₁.toBasicCover 𝒮₂.toBasicCover (relComp (relId 𝒮₂) s) s by
      rw [relComp_id_left]; exact coverRelEquiv_refl _ _ s
  assoc {𝒮₁ 𝒮₂ 𝒮₃ 𝒮₄} f g h := Quotient.inductionOn₃ f g h fun ⟨s, _⟩ ⟨t, _⟩ ⟨u, _⟩ ↦
    Quotient.sound (s := relSetoid _ _) <|
      show CoverRelEquiv 𝒮₁.toBasicCover 𝒮₄.toBasicCover (relComp u (relComp t s))
        (relComp (relComp u t) s) by rw [relComp_assoc]; exact coverRelEquiv_refl _ _ _

variable {𝒮₁ 𝒮₂ 𝒮₃ : ConvergentCover.{u}}
/-- Construct a morphism in `CCov` from a convergent relation. -/
def mkHom (s : 𝒮₁ → 𝒮₂ → Prop) (hs : IsConvergentRel 𝒮₁ 𝒮₂ s) : 𝒮₁ ⟶ 𝒮₂ :=
  Quotient.mk (relSetoid 𝒮₁ 𝒮₂) ⟨s, hs⟩

/-- Induction principle on morphisms in `CCov`. -/
@[elab_as_elim] theorem homInductionOn {motive : (𝒮₁ ⟶ 𝒮₂) → Prop} (f : 𝒮₁ ⟶ 𝒮₂)
    (h : ∀ (s : 𝒮₁ → 𝒮₂ → Prop) (hs : IsConvergentRel 𝒮₁ 𝒮₂ s), motive (mkHom s hs)) :
    motive f := Quotient.inductionOn (s := relSetoid 𝒮₁ 𝒮₂) f fun ⟨s, hs⟩ ↦ h s hs

theorem hom_eq_iff {s s' : 𝒮₁ → 𝒮₂ → Prop} (hs : IsConvergentRel 𝒮₁ 𝒮₂ s)
    (hs' : IsConvergentRel 𝒮₁ 𝒮₂ s') :
    mkHom s hs = mkHom s' hs' ↔ CoverRelEquiv 𝒮₁.toBasicCover 𝒮₂.toBasicCover s s' :=
  Quotient.eq (r := relSetoid 𝒮₁ 𝒮₂)

theorem id_eq_mkHom (𝒮 : ConvergentCover.{u}) :
    (𝟙 𝒮 : 𝒮 ⟶ 𝒮) = mkHom (relId 𝒮) (isConvergentRel_relId 𝒮) := rfl

@[simp] theorem comp_mkHom {s : 𝒮₁ → 𝒮₂ → Prop} (hs : IsConvergentRel 𝒮₁ 𝒮₂ s)
    {t : 𝒮₂ → 𝒮₃ → Prop} (ht : IsConvergentRel 𝒮₂ 𝒮₃ t) :
    mkHom s hs ≫ mkHom t ht = mkHom (relComp t s) (isConvergentRel_relComp hs ht) := rfl

/-- Faithful forgetful functor `CCov ⥤ BCov` forgetting convergence of covers and relations. -/
def forgetToBCov : CCov.{u} ⥤ BCov.{u} where
  obj 𝒮 := 𝒮.toBasicCover
  map {𝒮₁ 𝒮₂} f := Quotient.lift (fun x : {s : 𝒮₁ → 𝒮₂ → Prop // IsConvergentRel 𝒮₁ 𝒮₂ s} ↦
      BCov.mkHom x.val x.property.respectsCovers) (fun x y (hxy : CoverRelEquiv _ _ _ _) ↦
      (BCov.hom_eq_iff x.property.respectsCovers y.property.respectsCovers).mpr hxy) f
  map_id _ := rfl
  map_comp {𝒮₁ 𝒮₂ 𝒮₃} f g := by
    induction f using homInductionOn with | _ s hs =>
    induction g using homInductionOn with | _ t ht => rfl

@[simp] theorem forgetToBCov_obj (𝒮 : ConvergentCover.{u}) :
    forgetToBCov.obj 𝒮 = 𝒮.toBasicCover := rfl

@[simp] theorem forgetToBCov_map_mkHom (s : 𝒮₁ → 𝒮₂ → Prop) (hs : IsConvergentRel 𝒮₁ 𝒮₂ s) :
    forgetToBCov.map (mkHom s hs) = BCov.mkHom s hs.respectsCovers := rfl

/-- The forgetful functor `CCov.forgetToBCov : CCov ⥤ BCov` is faithful. -/
instance instFaithfulForgetToBCov : forgetToBCov.{u}.Faithful where
  map_injective {𝒮₁ 𝒮₂ f g} h := by
    induction f using homInductionOn with | _ s hs =>
    induction g using homInductionOn with | _ t ht =>
    exact (hom_eq_iff hs ht).mpr ((BCov.hom_eq_iff hs.respectsCovers ht.respectsCovers).mp h)

/-- Convert a `CCov` morphism `f : 𝒮₁ ⟶ 𝒮₂` into a `FrameHom` between quotient frames. -/
def toFrameHom (f : 𝒮₁ ⟶ 𝒮₂) :
    FrameHom (CoverQuotient 𝒮₂.toBasicCover) (CoverQuotient 𝒮₁.toBasicCover) :=
  let g : 𝒮₁.toBasicCover ⟶ 𝒮₂.toBasicCover := forgetToBCov.map f
  { toFun := BCov.toSupHom g, map_sSup' := (BCov.toSupHom g).map_sSup'
    map_top' := by induction f using homInductionOn with
      | _ _ hs => exact ((isConvergentRel_iff_toSupHom_map_top_inf hs.respectsCovers).mp hs).1
    map_inf' := fun x y ↦ by induction f using homInductionOn with
      | _ _ hs => exact ((isConvergentRel_iff_toSupHom_map_top_inf hs.respectsCovers).mp hs).2 x y }

theorem toFrameHom_apply (f : 𝒮₁ ⟶ 𝒮₂) (x : CoverQuotient 𝒮₂.toBasicCover) :
    toFrameHom f x = BCov.toSupHom (forgetToBCov.map f) x := rfl

@[simp] theorem toFrameHom_mkHom_apply_mk (s : 𝒮₁ → 𝒮₂ → Prop) (hs : IsConvergentRel 𝒮₁ 𝒮₂ s)
    (U : Set 𝒮₂) :
    toFrameHom (mkHom s hs) (CoverQuotient.mk U) = CoverQuotient.mk (relPreimage s U) := rfl

@[simp] theorem toFrameHom_id (𝒮 : ConvergentCover.{u}) :
    toFrameHom (𝟙 𝒮 : 𝒮 ⟶ 𝒮) = FrameHom.id (CoverQuotient 𝒮.toBasicCover) :=
  FrameHom.ext fun x ↦ DFunLike.congr_fun (BCov.toSupHom_id 𝒮.toBasicCover) x

@[simp] theorem toFrameHom_comp (f : 𝒮₁ ⟶ 𝒮₂) (g : 𝒮₂ ⟶ 𝒮₃) :
    toFrameHom (f ≫ g) = (toFrameHom f).comp (toFrameHom g) := by
  ext x; change BCov.toSupHom (forgetToBCov.map (f ≫ g)) x = _
  rw [Functor.map_comp, BCov.toSupHom_comp]; rfl

/-- The canonical relation `BCov.supHomRel` of a `FrameHom` on cover quotients is convergent. -/
theorem isConvergentRel_supHomRel
    (φ : FrameHom (CoverQuotient 𝒮₂.toBasicCover) (CoverQuotient 𝒮₁.toBasicCover)) :
    IsConvergentRel 𝒮₁ 𝒮₂ (BCov.supHomRel ⟨φ, map_sSup φ⟩) := by
  let ψ : sSupHom (CoverQuotient 𝒮₂.toBasicCover) (CoverQuotient 𝒮₁.toBasicCover) :=
    ⟨φ, map_sSup φ⟩
  have hs := BCov.respectsCovers_supHomRel ψ
  rw [isConvergentRel_iff_toSupHom_map_top_inf hs,
    show BCov.toSupHom (BCov.mkHom (BCov.supHomRel ψ) hs) = ψ from BCov.toSupHom_ofSupHom ψ]
  exact ⟨map_top φ, fun x y ↦ map_inf φ x y⟩

/-- Convert a `FrameHom (CoverQuotient 𝒮₂) (CoverQuotient 𝒮₁)` into a `CCov` morphism. -/
def ofFrameHom (φ : FrameHom (CoverQuotient 𝒮₂.toBasicCover) (CoverQuotient 𝒮₁.toBasicCover)) :
    𝒮₁ ⟶ 𝒮₂ := mkHom (BCov.supHomRel ⟨φ, map_sSup φ⟩) (isConvergentRel_supHomRel φ)

@[simp] theorem toFrameHom_ofFrameHom
    (φ : FrameHom (CoverQuotient 𝒮₂.toBasicCover) (CoverQuotient 𝒮₁.toBasicCover)) :
    toFrameHom (ofFrameHom φ) = φ := FrameHom.ext fun x ↦ DFunLike.congr_fun
  (BCov.toSupHom_ofSupHom (⟨φ, map_sSup φ⟩ : sSupHom (CoverQuotient 𝒮₂.toBasicCover) _)) x

@[simp] theorem ofFrameHom_toFrameHom (f : 𝒮₁ ⟶ 𝒮₂) : ofFrameHom (toFrameHom f) = f :=
  forgetToBCov.map_injective (BCov.toSupHom_injective (sSupHom.ext fun x ↦ DFunLike.congr_fun
    (BCov.toSupHom_ofSupHom (⟨toFrameHom f, map_sSup (toFrameHom f)⟩ :
      sSupHom (CoverQuotient 𝒮₂.toBasicCover) _)) x))

theorem toFrameHom_injective : Function.Injective (toFrameHom (𝒮₁ := 𝒮₁) (𝒮₂ := 𝒮₂)) :=
  fun f g h ↦ by rw [← ofFrameHom_toFrameHom f, ← ofFrameHom_toFrameHom g, h]

@[simp] theorem ofFrameHom_id (𝒮 : ConvergentCover.{u}) :
    ofFrameHom (FrameHom.id (CoverQuotient 𝒮.toBasicCover)) = 𝟙 𝒮 :=
  toFrameHom_injective (by rw [toFrameHom_ofFrameHom, toFrameHom_id])

@[simp] theorem ofFrameHom_comp
    (φ : FrameHom (CoverQuotient 𝒮₂.toBasicCover) (CoverQuotient 𝒮₁.toBasicCover))
    (ψ : FrameHom (CoverQuotient 𝒮₃.toBasicCover) (CoverQuotient 𝒮₂.toBasicCover)) :
    ofFrameHom (φ.comp ψ) = ofFrameHom φ ≫ ofFrameHom ψ := toFrameHom_injective (by
  rw [toFrameHom_ofFrameHom, toFrameHom_comp, toFrameHom_ofFrameHom, toFrameHom_ofFrameHom])

/-- Natural bijection between `CCov` morphisms and `FrameHom`s on quotient frames. -/
def homEquivFrameHom (𝒮₁ 𝒮₂ : ConvergentCover.{u}) :
    (𝒮₁ ⟶ 𝒮₂) ≃ FrameHom (CoverQuotient 𝒮₂.toBasicCover) (CoverQuotient 𝒮₁.toBasicCover) :=
  ⟨toFrameHom, ofFrameHom, ofFrameHom_toFrameHom, toFrameHom_ofFrameHom⟩

@[simp] theorem homEquivFrameHom_apply (f : 𝒮₁ ⟶ 𝒮₂) :
    homEquivFrameHom 𝒮₁ 𝒮₂ f = toFrameHom f := rfl

@[simp] theorem homEquivFrameHom_symm_apply
    (φ : FrameHom (CoverQuotient 𝒮₂.toBasicCover) (CoverQuotient 𝒮₁.toBasicCover)) :
    (homEquivFrameHom 𝒮₁ 𝒮₂).symm φ = ofFrameHom φ := rfl

/-- A `BCov` morphism between convergent covers lifts to `CCov` iff its `sSupHom` preserves `⊤` and
binary meets `⊓`. -/
theorem exists_hom_of_bcovHom_iff (g : 𝒮₁.toBasicCover ⟶ 𝒮₂.toBasicCover) :
    (∃ f : 𝒮₁ ⟶ 𝒮₂, forgetToBCov.map f = g) ↔ BCov.toSupHom g ⊤ = ⊤ ∧
      ∀ x y : CoverQuotient 𝒮₂.toBasicCover,
        BCov.toSupHom g (x ⊓ y) = BCov.toSupHom g x ⊓ BCov.toSupHom g y := by
  refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ ⟨map_top (toFrameHom f), fun x y ↦ map_inf (toFrameHom f) x y⟩,
    fun ⟨htop, hinf⟩ ↦ ?_⟩
  let φ : FrameHom (CoverQuotient 𝒮₂.toBasicCover) (CoverQuotient 𝒮₁.toBasicCover) :=
    ⟨⟨⟨BCov.toSupHom g, hinf⟩, htop⟩, map_sSup (BCov.toSupHom g)⟩
  exact ⟨ofFrameHom φ, BCov.toSupHom_injective (sSupHom.ext fun x ↦
    DFunLike.congr_fun (toFrameHom_ofFrameHom φ) x)⟩

/-- Lift an order isomorphism `CoverQuotient 𝒮₂ ≃o CoverQuotient 𝒮₁` to `𝒮₁ ≅ 𝒮₂` in `CCov`. -/
def isoOfCoverQuotientOrderIso
    (e : CoverQuotient 𝒮₂.toBasicCover ≃o CoverQuotient 𝒮₁.toBasicCover) : 𝒮₁ ≅ 𝒮₂ where
  hom := ofFrameHom ⟨⟨⟨e, map_inf e⟩, map_top e⟩, map_sSup e⟩
  inv := ofFrameHom ⟨⟨⟨e.symm, map_inf e.symm⟩, map_top e.symm⟩, map_sSup e.symm⟩
  hom_inv_id := toFrameHom_injective <| by
    rw [toFrameHom_comp, toFrameHom_ofFrameHom, toFrameHom_ofFrameHom, toFrameHom_id]
    ext x; exact e.apply_symm_apply x
  inv_hom_id := toFrameHom_injective <| by
    rw [toFrameHom_comp, toFrameHom_ofFrameHom, toFrameHom_ofFrameHom, toFrameHom_id]
    ext x; exact e.symm_apply_apply x

@[simp] theorem toFrameHom_isoOfCoverQuotientOrderIso_hom
    (e : CoverQuotient 𝒮₂.toBasicCover ≃o CoverQuotient 𝒮₁.toBasicCover)
    (x : CoverQuotient 𝒮₂.toBasicCover) : toFrameHom (isoOfCoverQuotientOrderIso e).hom x = e x :=
  DFunLike.congr_fun (toFrameHom_ofFrameHom ⟨⟨⟨e, map_inf e⟩, map_top e⟩, map_sSup e⟩) x

@[simp] theorem toFrameHom_isoOfCoverQuotientOrderIso_inv
    (e : CoverQuotient 𝒮₂.toBasicCover ≃o CoverQuotient 𝒮₁.toBasicCover)
    (x : CoverQuotient 𝒮₁.toBasicCover) :
    toFrameHom (isoOfCoverQuotientOrderIso e).inv x = e.symm x := DFunLike.congr_fun
  (toFrameHom_ofFrameHom ⟨⟨⟨e.symm, map_inf e.symm⟩, map_top e.symm⟩, map_sSup e.symm⟩) x

/-- Every convergent cover `𝒮` is isomorphic in `CCov` to `ofBase` on its canonical base. -/
def canonicalBaseIso (𝒮 : ConvergentCover.{u}) :
    𝒮 ≅ ConvergentCover.ofBase (CoverQuotient.isSuplatticeBase_canonicalBase 𝒮.toBasicCover) :=
  isoOfCoverQuotientOrderIso
    (frameBaseQuotientOrderIso (CoverQuotient.isSuplatticeBase_canonicalBase 𝒮.toBasicCover))

/-- Any suplattice base `B` of a frame `L` presents the same object in `CCov` as `Set.univ`. -/
def baseIsoOfIsSuplatticeBase {L : Type u} [Order.Frame L] {B : Set L} (hB : IsSuplatticeBase B) :
    ConvergentCover.ofBase hB ≅ ConvergentCover.ofBase (isSuplatticeBase_univ (L := L)) :=
  isoOfCoverQuotientOrderIso (frameCoverQuotientOrderIso.trans (frameBaseQuotientOrderIso hB).symm)

/-- Contravariant functor `CCov ⥤ Frmᵒᵖ` sending `𝒮` to `op (Frm.of (CoverQuotient 𝒮))`. -/
def toFrmOp : CCov.{u} ⥤ (_root_.Frm.{u})ᵒᵖ where
  obj 𝒮 := op (_root_.Frm.of (CoverQuotient 𝒮.toBasicCover))
  map f := (_root_.Frm.ofHom (toFrameHom f)).op
  map_id 𝒮 := Quiver.Hom.unop_inj (_root_.Frm.hom_ext (toFrameHom_id 𝒮))
  map_comp f g := Quiver.Hom.unop_inj (_root_.Frm.hom_ext (toFrameHom_comp f g))
end CCov

/-- Quasi-inverse functor `Frmᵒᵖ ⥤ CCov` sending `op L` to `ConvergentCover.ofBase Set.univ`. -/
def Frm.opToCCov : (_root_.Frm.{u})ᵒᵖ ⥤ CCov.{u} where
  obj L := ConvergentCover.ofBase (isSuplatticeBase_univ (L := L.unop))
  map {L₁ L₂} f :=
    let e₁ := frameCoverQuotientOrderIso (L := L₁.unop)
    let e₂ := frameCoverQuotientOrderIso (L := L₂.unop)
    CCov.ofFrameHom <| (⟨⟨⟨e₁.symm, map_inf e₁.symm⟩, map_top e₁.symm⟩, map_sSup e₁.symm⟩ :
      FrameHom L₁.unop _).comp (f.unop.hom.comp ⟨⟨⟨e₂, map_inf e₂⟩, map_top e₂⟩, map_sSup e₂⟩)
  map_id L := CCov.toFrameHom_injective <| by
    rw [CCov.toFrameHom_ofFrameHom, CCov.toFrameHom_id]
    exact FrameHom.ext fun x ↦ (frameCoverQuotientOrderIso (L := L.unop)).symm_apply_apply x
  map_comp {L₁ L₂ _} f _ := CCov.toFrameHom_injective <| by
    rw [CCov.toFrameHom_ofFrameHom, CCov.toFrameHom_comp,
      CCov.toFrameHom_ofFrameHom, CCov.toFrameHom_ofFrameHom]
    exact FrameHom.ext fun x ↦ congrArg ((frameCoverQuotientOrderIso (L := L₁.unop)).symm ∘
      f.unop.hom) ((frameCoverQuotientOrderIso (L := L₂.unop)).apply_symm_apply _).symm

@[simp] theorem toFrameHom_opToCCov_map {L₁ L₂ : (_root_.Frm.{u})ᵒᵖ} (f : L₁ ⟶ L₂)
    (x : CoverQuotient (Frm.opToCCov.obj L₂).toBasicCover) :
    CCov.toFrameHom (Frm.opToCCov.map f) x = (frameCoverQuotientOrderIso (L := L₁.unop)).symm
      (f.unop.hom (frameCoverQuotientOrderIso x)) :=
  DFunLike.congr_fun (CCov.toFrameHom_ofFrameHom _) x

/-- Duality (categorical equivalence) `CCov ≌ Frmᵒᵖ`. -/
def CCov.equivFrmOp : CCov.{u} ≌ (_root_.Frm.{u})ᵒᵖ where
  functor := CCov.toFrmOp; inverse := Frm.opToCCov
  unitIso := NatIso.ofComponents
    (fun 𝒮 ↦ CCov.isoOfCoverQuotientOrderIso
      (frameCoverQuotientOrderIso (L := CoverQuotient 𝒮.toBasicCover)))
    (fun {𝒮₁ 𝒮₂} f ↦ CCov.toFrameHom_injective <| by
      rw [CCov.toFrameHom_comp, CCov.toFrameHom_comp]; ext x
      let e₁ := frameCoverQuotientOrderIso (L := CoverQuotient 𝒮₁.toBasicCover)
      let e₂ := frameCoverQuotientOrderIso (L := CoverQuotient 𝒮₂.toBasicCover)
      have hL := CCov.toFrameHom_isoOfCoverQuotientOrderIso_hom e₂ x
      have hR := CCov.toFrameHom_isoOfCoverQuotientOrderIso_hom e₁
        (CCov.toFrameHom (Frm.opToCCov.map (CCov.toFrmOp.map f)) x)
      exact (congrArg (CCov.toFrameHom f) hL).trans <| (e₁.apply_symm_apply _).symm.trans <|
        (congrArg e₁ (toFrameHom_opToCCov_map (CCov.toFrmOp.map f) x).symm).trans hR.symm)
  counitIso := NatIso.ofComponents
    (fun L ↦ (_root_.Frm.Iso.mk (frameCoverQuotientOrderIso (L := L.unop))).symm.op)
    (fun {L₁ L₂} f ↦ Quiver.Hom.unop_inj <| _root_.Frm.ext fun x ↦ by
      let e₁ := frameCoverQuotientOrderIso (L := L₁.unop)
      let e₂ := frameCoverQuotientOrderIso (L := L₂.unop)
      change CCov.toFrameHom (Frm.opToCCov.map f) (e₂.symm x) = e₁.symm (f.unop.hom x)
      exact (toFrameHom_opToCCov_map f _).trans
        (congrArg (e₁.symm ∘ f.unop.hom) (e₂.apply_symm_apply x)))
  functor_unitIso_comp 𝒮 := Quiver.Hom.unop_inj <| _root_.Frm.ext fun x ↦ by
    let e := frameCoverQuotientOrderIso (L := CoverQuotient 𝒮.toBasicCover)
    change CCov.toFrameHom (CCov.isoOfCoverQuotientOrderIso e).hom (e.symm x) = x
    exact (CCov.toFrameHom_isoOfCoverQuotientOrderIso_hom e (e.symm x)).trans (e.apply_symm_apply x)

/-- Categorical equivalence `CCov ≌ Locale` between convergent covers and Mathlib's `Locale`. -/
def CCov.equivLocale : CCov.{u} ≌ Locale.{u} := CCov.equivFrmOp
end ConvergentRelAndCategories

/-! ### Part 5: Functional convergent cover maps (`FuncCCov`) -/

section FunctionalMaps
/-- A function `f : 𝒮₁ → 𝒮₂` is a functional convergent cover map if `funRel f` is convergent. -/
def IsConvergentCoverMap (𝒮₁ 𝒮₂ : ConvergentCover.{u}) (f : 𝒮₁ → 𝒮₂) : Prop :=
  IsConvergentRel 𝒮₁ 𝒮₂ (funRel f)

theorem isConvergentCoverMap_def (𝒮₁ 𝒮₂ : ConvergentCover.{u}) (f : 𝒮₁ → 𝒮₂) :
    IsConvergentCoverMap 𝒮₁ 𝒮₂ f ↔ IsConvergentRel 𝒮₁ 𝒮₂ (funRel f) := Iff.rfl

/-- Unfolded characterization of `IsConvergentCoverMap` (`f ⁻¹' Set.univ = Set.univ` is automatic).
-/
theorem isConvergentCoverMap_iff (𝒮₁ 𝒮₂ : ConvergentCover.{u}) (f : 𝒮₁ → 𝒮₂) :
    IsConvergentCoverMap 𝒮₁ 𝒮₂ f ↔
      (∀ U V : Set 𝒮₂, SubsetCovers 𝒮₂.cov U V → SubsetCovers 𝒮₁.cov (f ⁻¹' U) (f ⁻¹' V)) ∧
        ∀ U V : Set 𝒮₂, SubsetCovers 𝒮₁.cov (coverDown 𝒮₁.cov (f ⁻¹' U) (f ⁻¹' V))
          (f ⁻¹' coverDown 𝒮₂.cov U V) := by
  simp only [isConvergentCoverMap_def, isConvergentRel_def, respectsCovers_def,
    relPreimage_funRel, Set.preimage_univ]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
    ⟨h1, SubsetCovers.refl 𝒮₁.isBasicCover Set.univ, h2⟩⟩

/-- The identity map on any convergent cover is a functional convergent cover map. -/
theorem isConvergentCoverMap_id (𝒮 : ConvergentCover.{u}) : IsConvergentCoverMap 𝒮 𝒮 id :=
  isConvergentRel_relId 𝒮

/-- Composition of functional convergent cover maps is a functional convergent cover map. -/
theorem isConvergentCoverMap_comp {𝒮₁ 𝒮₂ 𝒮₃ : ConvergentCover.{u}} {g : 𝒮₂ → 𝒮₃} {f : 𝒮₁ → 𝒮₂}
    (hg : IsConvergentCoverMap 𝒮₂ 𝒮₃ g) (hf : IsConvergentCoverMap 𝒮₁ 𝒮₂ f) :
    IsConvergentCoverMap 𝒮₁ 𝒮₃ (g ∘ f) := by
  rw [isConvergentCoverMap_def, funRel_comp]; exact isConvergentRel_relComp hf hg

/-- A bundled functional convergent cover map `𝒮₁ → 𝒮₂`. -/
structure ConvergentCoverMap (𝒮₁ 𝒮₂ : ConvergentCover.{u}) : Type u where
  /-- The underlying function between observable carriers. -/
  toFun : 𝒮₁ → 𝒮₂
  /-- Proof that the graph of `toFun` is a convergent relation. -/
  isConvergent : IsConvergentCoverMap 𝒮₁ 𝒮₂ toFun

namespace ConvergentCoverMap
variable {𝒮₁ 𝒮₂ 𝒮₃ : ConvergentCover.{u}}
/-- `FunLike` instance coercing a `ConvergentCoverMap` to its underlying function. -/
instance instFunLike : FunLike (ConvergentCoverMap 𝒮₁ 𝒮₂) 𝒮₁ 𝒮₂ where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : ConvergentCoverMap 𝒮₁ 𝒮₂} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Identity functional convergent cover map. -/
def id (𝒮 : ConvergentCover.{u}) : ConvergentCoverMap 𝒮 𝒮 := ⟨_root_.id, isConvergentCoverMap_id 𝒮⟩

/-- Composition of functional convergent cover maps. -/
def comp (g : ConvergentCoverMap 𝒮₂ 𝒮₃) (f : ConvergentCoverMap 𝒮₁ 𝒮₂) :
    ConvergentCoverMap 𝒮₁ 𝒮₃ :=
  ⟨g.toFun ∘ f.toFun, isConvergentCoverMap_comp g.isConvergent f.isConvergent⟩

theorem coe_id (𝒮 : ConvergentCover.{u}) : ⇑(id 𝒮) = _root_.id := rfl

@[simp] theorem id_apply (𝒮 : ConvergentCover.{u}) (a : 𝒮) : id 𝒮 a = a := rfl

theorem coe_comp (g : ConvergentCoverMap 𝒮₂ 𝒮₃) (f : ConvergentCoverMap 𝒮₁ 𝒮₂) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp] theorem comp_apply (g : ConvergentCoverMap 𝒮₂ 𝒮₃) (f : ConvergentCoverMap 𝒮₁ 𝒮₂)
    (a : 𝒮₁) : (g.comp f) a = g (f a) := rfl

/-- Embed a functional convergent cover map into `CCov` via its graph relation. -/
def toCCovHom (f : ConvergentCoverMap 𝒮₁ 𝒮₂) : (𝒮₁ : CCov.{u}) ⟶ 𝒮₂ :=
  CCov.mkHom (funRel f) f.isConvergent

@[simp] theorem toCCovHom_id (𝒮 : ConvergentCover.{u}) :
    (id 𝒮).toCCovHom = 𝟙 (𝒮 : CCov.{u}) := rfl

@[simp] theorem toCCovHom_comp (g : ConvergentCoverMap 𝒮₂ 𝒮₃) (f : ConvergentCoverMap 𝒮₁ 𝒮₂) :
    (g.comp f).toCCovHom = f.toCCovHom ≫ g.toCCovHom := by
  refine (CCov.hom_eq_iff _ _).mpr fun W ↦ ?_
  change SubsetEquiv 𝒮₁.cov (relPreimage (funRel (g ∘ f)) W)
    (relPreimage (relComp (funRel g) (funRel f)) W)
  rw [funRel_comp]; exact SubsetEquiv.refl 𝒮₁.isBasicCover _
end ConvergentCoverMap

/-- The category `FuncCCov` of convergent covers and functional convergent cover maps. -/
structure FuncCCov : Type (u + 1) where
  /-- Construct an object of `FuncCCov` from a `ConvergentCover`. -/
  of ::
  /-- The underlying convergent cover. -/
  toConvergentCover : ConvergentCover.{u}

namespace FuncCCov
/-- Coerce an object of `FuncCCov` to the underlying carrier type of its convergent cover. -/
instance : CoeSort FuncCCov.{u} (Type u) := ⟨fun X ↦ X.toConvergentCover⟩

/-- Category structure on `FuncCCov` with functional convergent cover maps as morphisms. -/
instance instCategory : Category.{u} FuncCCov.{u} where
  Hom X Y := ConvergentCoverMap X.toConvergentCover Y.toConvergentCover
  id X := ConvergentCoverMap.id X.toConvergentCover
  comp f g := g.comp f
  id_comp _ := by ext _; rfl
  comp_id _ := by ext _; rfl
  assoc _ _ _ := by ext _; rfl

/-- Canonical functor `FuncCCov ⥤ CCov` sending a functional map to the class of its graph. -/
def toCCov : FuncCCov.{u} ⥤ CCov.{u} where
  obj X := X.toConvergentCover; map f := f.toCCovHom
  map_id X := ConvergentCoverMap.toCCovHom_id X.toConvergentCover
  map_comp f g := ConvergentCoverMap.toCCovHom_comp g f

@[simp] theorem toCCov_obj (X : FuncCCov.{u}) : toCCov.obj X = X.toConvergentCover := rfl

@[simp] theorem toCCov_map {X Y : FuncCCov.{u}} (f : X ⟶ Y) : toCCov.map f = f.toCCovHom := rfl
end FuncCCov
end FunctionalMaps

/-! ### Part 6: Nontrivial positive and negative witnesses -/

section Witnesses
/-- Positive witness: `memCover` on the nontrivial type `Fin 2` is a convergent cover. -/
theorem isConvergentCover_memCover_finTwo : IsConvergentCover (memCover (S := Fin 2)) :=
  isConvergentCover_memCover (Fin 2)

/-- Positive witness on `ℤ`: `iciIntCCov` is convergent and distinguishes nontrivial subsets. -/
theorem iciIntCCov_nontrivial_witness : IsConvergentCover iciIntCCov.cov ∧
    iciIntCCov.cov (1 : ℤ) {(0 : ℤ)} ∧ ¬ iciIntCCov.cov (0 : ℤ) {(1 : ℤ)} ∧
    ¬ iciIntCCov.cov (0 : ℤ) (∅ : Set ℤ) := by
  refine ⟨iciIntCCov.isConvergentCover, (iciIntCCov_cov_iff 1 {0}).mpr ⟨0, rfl, by omega⟩,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, hu, hle⟩ := (iciIntCCov_cov_iff 0 {1}).mp h
    rw [Set.mem_singleton_iff.mp hu] at hle; omega
  · exact (iciIntCCov_cov_iff 0 ∅).mp h |>.elim fun _ ⟨hu, _⟩ ↦ hu

/-- Negative witness on `Fin 3` (the base of `M_3`): `a ∈ U ∨ ∃ x ∈ U, ∃ y ∈ U, x ≠ y` is a basic
cover that fails convergence on `{0}` and `{1, 2}`. -/
theorem exists_basicCover_not_convergent_finThree :
    ∃ cov : Fin 3 → Set (Fin 3) → Prop, IsBasicCover cov ∧ ¬ IsConvergentCover cov := by
  let cov : Fin 3 → Set (Fin 3) → Prop := fun a U ↦ a ∈ U ∨ ∃ x ∈ U, ∃ y ∈ U, x ≠ y
  have hbasic : IsBasicCover cov := ⟨fun _ _ ha ↦ Or.inl ha, fun a U V hU hUV ↦ hU.elim (hUV a)
    fun ⟨x, hxU, y, hyU, hxy⟩ ↦ (hUV x hxU).elim (fun hxV ↦ (hUV y hyU).elim
      (fun hyV ↦ Or.inr ⟨x, hxV, y, hyV, hxy⟩) Or.inr) Or.inr⟩
  have hsing : ∀ b w : Fin 3, cov b {w} → b = w := fun b w h ↦ h.elim Set.mem_singleton_iff.mp
    fun ⟨_, hx, _, hy, hxy⟩ ↦
      absurd ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm) hxy
  refine ⟨cov, hbasic, fun hconv ↦ ?_⟩
  have hcov0 := hconv.convergent (Or.inl rfl : cov (0 : Fin 3) {0})
    (Or.inr ⟨1, Or.inl rfl, 2, Or.inr rfl, by decide⟩ : cov (0 : Fin 3) {1, 2})
  have hdown : coverDown cov ({(0 : Fin 3)} : Set (Fin 3)) {1, 2} = ∅ := by
    ext b; simp only [mem_coverDown_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro u hu v hv hbu hbv
    have hb0 : b = 0 := (hsing b u hbu).trans (Set.mem_singleton_iff.mp hu)
    exact hv.elim (fun hv1 ↦ absurd (hb0.symm.trans ((hsing b v hbv).trans hv1)) (by decide))
      (fun hv2 ↦ absurd (hb0.symm.trans ((hsing b v hbv).trans (Set.mem_singleton_iff.mp hv2)))
        (by decide))
  rw [hdown] at hcov0; exact hcov0.elim id fun ⟨_, hx, _⟩ ↦ hx

/-- Negative `IsConvergentRel` witness on `Fin 2`: the empty relation respects covers on
`ConvergentCover.discrete (Fin 2)` yet fails top preservation (`S₁ ◁₁ s⁻ S₂`). -/
theorem exists_respectsCovers_not_isConvergentRel_finTwo :
    ∃ (𝒮₁ 𝒮₂ : ConvergentCover.{0}) (s : 𝒮₁ → 𝒮₂ → Prop),
      RespectsCovers 𝒮₁.toBasicCover 𝒮₂.toBasicCover s ∧ ¬ IsConvergentRel 𝒮₁ 𝒮₂ s :=
  ⟨ConvergentCover.discrete (Fin 2), ConvergentCover.discrete (Fin 2), fun _ _ ↦ False,
    fun _ _ _ _ ⟨_, _, h⟩ ↦ False.elim h,
    fun hconv ↦ let ⟨_, _, h⟩ := hconv.top_covered (0 : Fin 2) (Set.mem_univ _); h⟩

/-- Negative `IsConvergentRel` witness showing independence of binary-meet preservation from top
preservation: on `ConvergentCover.discrete (Fin 2)`, the universal relation respects covers and
covers `Set.univ`, yet fails `coverDown_covered` on `{0}` and `{1}`. -/
theorem exists_respectsCovers_top_not_isConvergentRel_finTwo :
    ∃ (𝒮₁ 𝒮₂ : ConvergentCover.{0}) (s : 𝒮₁ → 𝒮₂ → Prop),
      RespectsCovers 𝒮₁.toBasicCover 𝒮₂.toBasicCover s ∧
      SubsetCovers 𝒮₁.cov Set.univ (relPreimage s Set.univ) ∧ ¬ IsConvergentRel 𝒮₁ 𝒮₂ s := by
  let 𝒮 := ConvergentCover.discrete (Fin 2); let s : Fin 2 → Fin 2 → Prop := fun _ _ ↦ True
  refine ⟨𝒮, 𝒮, s, fun _ _ hUV _ ⟨u, huU, _⟩ ↦ ⟨u, hUV u huU, trivial⟩,
    fun _ _ ↦ ⟨(0 : Fin 2), Set.mem_univ _, trivial⟩, fun hconv ↦ ?_⟩
  have hmem : (0 : Fin 2) ∈
      coverDown (S := Fin 2) memCover (relPreimage s {(0 : Fin 2)}) (relPreimage s {(1 : Fin 2)}) :=
    ⟨(0 : Fin 2), ⟨0, rfl, trivial⟩, (0 : Fin 2), ⟨1, rfl, trivial⟩, rfl, rfl⟩
  rcases hconv.coverDown_covered {(0 : Fin 2)} {(1 : Fin 2)} (0 : Fin 2) hmem with
    ⟨_, ⟨_, hu, _, hv, hwu, hwv⟩, _⟩
  exact Fin.zero_ne_one ((Set.mem_singleton_iff.mp hu).symm.trans
    ((Set.mem_singleton_iff.mp hwu).symm.trans
      ((Set.mem_singleton_iff.mp hwv).trans (Set.mem_singleton_iff.mp hv))))
end Witnesses

end FormalTopology
