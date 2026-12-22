module

public import PaperLib.GroupTheory.ArithmeticLattice.Lattice

import TauCeti.MeasureTheory.Group.FundamentalDomain

/-!
# Discrete, Cocompact, and Finite-Covolume Lattices in Topological Groups

Let $G$ be a topological group and $\Gamma \le G$ a subgroup. Building directly on the typeclasses
`Subgroup.IsCocompact`, `PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice`, and
`PaperLib.GroupTheory.ArithmeticLattice.IsLattice` from
`PaperLib.GroupTheory.ArithmeticLattice`, this module provides the propositional lattice
predicates and covolume-scaling API used across `ProfiniteRigidityLattices`:

1. **Cocompact (uniform) lattices** (`Subgroup.IsCocompactLattice`,
   `AddSubgroup.IsCocompactAddLattice`): discrete subgroups $\Gamma \le G$ whose coset space
   $G / \Gamma$ is compact, bridged to `PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice` and
   `Subgroup.IsCocompact` via
   `Subgroup.isCocompactLattice_iff_isUniformLattice` and
   `Subgroup.isCocompactLattice_iff_isCocompact`.
2. **Finite-covolume measure lattices** (`Subgroup.IsMeasureLattice`,
   `AddSubgroup.IsMeasureAddLattice`): discrete countable subgroups $\Gamma \le G$ admitting a
   measurable fundamental domain for $\mu$ with $0 < \mathrm{covolume}(\Gamma, G, \mu) < \infty$,
   bridged to `PaperLib.GroupTheory.ArithmeticLattice.IsLattice` via
   `Subgroup.isMeasureLattice_iff_isLattice` and
   `Subgroup.IsMeasureLattice.isLattice`. Requiring `MeasureTheory.HasFundamentalDomain Γ G μ`,
   `MeasureTheory.covolume Γ G μ ≠ 0`, and `MeasureTheory.covolume Γ G μ ≠ ⊤` guards against
   Mathlib's fallback `covolume = 0` when no measurable fundamental domain exists or $\mu = 0$, as
   well as infinite covolume $\top$.

Combining Weil's compact-transversal characterization with coset transversals and fundamental
domain tiling yields finite-index, commensurability, and conjugation invariance for cocompact
lattices, finite-index inheritance and exact index-covolume multiplicativity
$\mathrm{covolume}(\Delta) = [\Gamma : \Delta] \, \mathrm{covolume}(\Gamma)$ for measure lattices,
commensurability index-covolume proportionality in `ℝ≥0∞` and `ℝ`, and positive and negative
witnesses on `ℝ` and `Multiplicative ℝ`.

## Main declarations

- `Subgroup.IsCocompactLattice`, `AddSubgroup.IsCocompactAddLattice`,
  `Subgroup.isCocompactLattice_iff_isUniformLattice`,
  `AddSubgroup.isCocompactAddLattice_iff_isUniformLattice`,
  `Subgroup.isCocompactLattice_iff_isCocompact`,
  `AddSubgroup.isCocompactAddLattice_iff_isCocompact`: cocompact lattice predicates and bridges to
  `PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice` and `Subgroup.IsCocompact`.
- `Subgroup.IsMeasureLattice`, `AddSubgroup.IsMeasureAddLattice`,
  `Subgroup.isMeasureLattice_iff_isLattice`, `AddSubgroup.isMeasureAddLattice_iff_isLattice`,
  `Subgroup.IsMeasureLattice.isLattice`, `AddSubgroup.IsMeasureAddLattice.isLattice`:
  finite-covolume measure lattice predicates and bridges to
  `PaperLib.GroupTheory.ArithmeticLattice.IsLattice`.
- `Subgroup.compactSpace_quotient_iff_exists_isCompact_mul_eq_univ`,
  `Subgroup.compactSpace_quotient_iff_exists_isCompact_image_mk_eq_univ`,
  `Subgroup.isCocompactLattice_iff_of_isFiniteRelIndex`,
  `Subgroup.Commensurable.isCocompactLattice_iff`,
  `Subgroup.isCocompactLattice_conjAct_smul_iff`, `QuotientGroup.conjHomeomorph`: compact
  fundamental set characterizations and permanence of cocompact lattices.
- `Subgroup.IsMeasureLattice.of_isFiniteRelIndex`,
  `Subgroup.IsMeasureLattice.covolume_of_isFiniteRelIndex`,
  `Subgroup.IsMeasureLattice.covolume_toReal_of_isFiniteRelIndex`,
  `Subgroup.Commensurable.isMeasureLattice_inf_left`,
  `Subgroup.Commensurable.isMeasureLattice_inf_right`,
  `Subgroup.Commensurable.index_mul_covolume`, `Subgroup.Commensurable.index_mul_covolume_toReal`,
  `Subgroup.isMeasureLattice_conjAct_smul_iff`: finite-index inheritance, covolume scaling,
  commensurability proportionality, and conjugation invariance for measure lattices.
- `AddSubgroup.isCocompactAddLattice_zmultiples_one_real`,
  `AddSubgroup.isMeasureAddLattice_zmultiples_one_real`,
  `AddSubgroup.addCovolume_zmultiples_one_real`,
  `AddSubgroup.isCocompactAddLattice_zmultiples_natCast_real`,
  `AddSubgroup.isMeasureAddLattice_zmultiples_natCast_real`,
  `AddSubgroup.addCovolume_zmultiples_natCast_real`,
  `AddSubgroup.not_isCocompactAddLattice_bot_real`, `AddSubgroup.not_isMeasureAddLattice_bot_real`,
  `AddSubgroup.not_isCocompactAddLattice_top_real`, `AddSubgroup.not_isMeasureAddLattice_top_real`:
  positive and negative lattice witnesses on `ℝ`.
-/

public section

open scoped Pointwise Topology ENNReal

@[to_additive]
private lemma hasFundamentalDomain_of_covolume_ne_zero {G α : Type*} [One G] [SMul G α]
    [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    (h : MeasureTheory.covolume G α μ ≠ 0) : MeasureTheory.HasFundamentalDomain G α μ := by
  by_contra hfd
  exact h (by simp [MeasureTheory.covolume, hfd])

/-! ### Conjugation homeomorphism on coset quotients -/

namespace QuotientGroup

section ConjHomeomorph
variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Inner conjugation by `g : G` descends to a homeomorphism from the left coset space `G ⧸ Γ`
onto `G ⧸ (g • Γ)` for the `ConjAct G` action on subgroups. -/
def conjHomeomorph (Γ : Subgroup G) (g : G) :
    (G ⧸ Γ) ≃ₜ (G ⧸ (ConjAct.toConjAct g • Γ : Subgroup G)) where
  toFun := Quotient.lift (fun x ↦ QuotientGroup.mk (g * x * g⁻¹)) fun x y hxy ↦ by
    refine QuotientGroup.eq.mpr ?_
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.toConjAct_smul, inv_inv]
    have hcalc : g⁻¹ * ((g * x * g⁻¹)⁻¹ * (g * y * g⁻¹)) * g = x⁻¹ * y := by group
    exact hcalc ▸ QuotientGroup.leftRel_apply.mp hxy
  invFun := Quotient.lift (fun x ↦ QuotientGroup.mk (g⁻¹ * x * g)) fun x y hxy ↦ by
    refine QuotientGroup.eq.mpr ?_
    have hmem : x⁻¹ * y ∈ (ConjAct.toConjAct g • Γ : Subgroup G) :=
      QuotientGroup.leftRel_apply.mp hxy
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.toConjAct_smul, inv_inv] at hmem
    have hcalc : (g⁻¹ * x * g)⁻¹ * (g⁻¹ * y * g) = g⁻¹ * (x⁻¹ * y) * g := by group
    rwa [hcalc]
  left_inv q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg QuotientGroup.mk (by group : g⁻¹ * (g * x * g⁻¹) * g = x)
  right_inv q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg QuotientGroup.mk (by group : g * (g⁻¹ * x * g) * g⁻¹ = x)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr <|
    QuotientGroup.continuous_mk.comp ((continuous_mul_const g⁻¹).comp (continuous_const_mul g))
  continuous_invFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr <|
    QuotientGroup.continuous_mk.comp ((continuous_mul_const g).comp (continuous_const_mul g⁻¹))

/-- `QuotientGroup.conjHomeomorph Γ g` maps the coset of `x` modulo `Γ` to the coset of
`g * x * g⁻¹` modulo `g • Γ`. -/
@[simp]
lemma conjHomeomorph_mk (Γ : Subgroup G) (g x : G) :
    conjHomeomorph Γ g (QuotientGroup.mk x) = QuotientGroup.mk (g * x * g⁻¹) := by rfl

/-- The inverse of `QuotientGroup.conjHomeomorph Γ g` maps the coset of `x` modulo `g • Γ` to the
coset of `g⁻¹ * x * g` modulo `Γ`. -/
@[simp]
lemma conjHomeomorph_symm_mk (Γ : Subgroup G) (g x : G) :
    (conjHomeomorph Γ g).symm (QuotientGroup.mk x) = QuotientGroup.mk (g⁻¹ * x * g) := by rfl
end ConjHomeomorph

end QuotientGroup

/-! ### Cocompact and finite-covolume measure lattices -/

namespace Subgroup

section Defs
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A subgroup `Γ` of a topological group `G` is a **cocompact (uniform) lattice** if `Γ` carries
the discrete subspace topology and the left coset space `G ⧸ Γ` is compact. -/
@[to_additive AddSubgroup.IsCocompactAddLattice
/-- An additive subgroup `Γ` of a topological additive group `G` is a **cocompact (uniform)
additive lattice** if `Γ` carries the discrete subspace topology and the quotient `G ⧸ Γ` is
compact. -/]
def IsCocompactLattice (Γ : Subgroup G) : Prop :=
  DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ)

/-- Definitional equality unfolding `Subgroup.IsCocompactLattice`. -/
@[to_additive AddSubgroup.isCocompactAddLattice_def
/-- Definitional equality unfolding `AddSubgroup.IsCocompactAddLattice`. -/]
lemma isCocompactLattice_def (Γ : Subgroup G) :
    Γ.IsCocompactLattice = (DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ)) := by rfl

/-- Logical characterization of `Subgroup.IsCocompactLattice`. -/
@[to_additive (attr := grind =) AddSubgroup.isCocompactAddLattice_iff
/-- Logical characterization of `AddSubgroup.IsCocompactAddLattice`. -/]
lemma isCocompactLattice_iff (Γ : Subgroup G) :
    Γ.IsCocompactLattice ↔ DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ) := by rfl

/-- Equivalence bridging `Subgroup.IsCocompactLattice` with
`PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice`. -/
@[to_additive AddSubgroup.isCocompactAddLattice_iff_isUniformLattice
/-- Equivalence bridging `AddSubgroup.IsCocompactAddLattice` with
`AddSubgroup.IsUniformLattice`. -/]
theorem isCocompactLattice_iff_isUniformLattice (Γ : Subgroup G) :
    Γ.IsCocompactLattice ↔ (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ) := by
  rw [isCocompactLattice_iff, isUniformLattice_iff]

/-- Equivalence characterizing `Subgroup.IsCocompactLattice` via `Subgroup.IsCocompact`. -/
@[to_additive AddSubgroup.isCocompactAddLattice_iff_isCocompact
/-- Equivalence characterizing `AddSubgroup.IsCocompactAddLattice` via
`AddSubgroup.IsCocompact`. -/]
theorem isCocompactLattice_iff_isCocompact (Γ : Subgroup G) :
    Γ.IsCocompactLattice ↔ DiscreteTopology Γ ∧ Γ.IsCocompact := by
  rw [isCocompactLattice_iff, isCocompact_iff]

/-- A cocompact lattice carries the discrete subspace topology. -/
@[to_additive /-- A cocompact additive lattice carries the discrete subspace topology. -/]
lemma IsCocompactLattice.discreteTopology {Γ : Subgroup G} (h : Γ.IsCocompactLattice) :
    DiscreteTopology Γ := h.1

/-- The coset space `G ⧸ Γ` of a cocompact lattice `Γ` is compact. -/
@[to_additive /-- The quotient `G ⧸ Γ` of a cocompact additive lattice `Γ` is compact. -/]
lemma IsCocompactLattice.compactSpace_quotient {Γ : Subgroup G} (h : Γ.IsCocompactLattice) :
    CompactSpace (G ⧸ Γ) := h.2

/-- In a `T₁` (in particular Hausdorff) topological group, every cocompact lattice is closed. -/
@[to_additive /-- In a `T₁` topological additive group, every cocompact additive lattice is
closed. -/]
lemma IsCocompactLattice.isClosed [IsTopologicalGroup G] [T1Space G] {Γ : Subgroup G}
    (h : Γ.IsCocompactLattice) : IsClosed (Γ : Set G) :=
  have := h.discreteTopology; Subgroup.isClosed_of_discreteTopology

/-- In a `T₁` topological group, every cocompact lattice acts properly discontinuously on `G` by
left multiplication. -/
@[to_additive /-- In a `T₁` topological additive group, every cocompact additive lattice acts
properly discontinuously on `G` by translation. -/]
lemma IsCocompactLattice.properlyDiscontinuousSMul [IsTopologicalGroup G] [T1Space G]
    {Γ : Subgroup G} (h : Γ.IsCocompactLattice) : ProperlyDiscontinuousSMul Γ G :=
  have := h.discreteTopology
  Γ.properlyDiscontinuousSMul_of_tendsto_cofinite <|
    (Subgroup.isClosed_of_discreteTopology (U := Γ)).tendsto_coe_cofinite_of_isDiscrete <|
      isDiscrete_iff_discreteTopology.2 ‹_›
end Defs

section MeasureDefs
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A subgroup `Γ` of a topological measurable group `G` is a **finite-covolume measure lattice**
with respect to `μ` if `Γ` is discrete and countable, admits a measurable fundamental domain on
`G`, and satisfies `0 < covolume Γ G μ < ⊤`. Requiring `HasFundamentalDomain Γ G μ`, `covolume ≠ 0`,
and `covolume ≠ ⊤` guards against Mathlib's fallback `covolume = 0` and infinite covolume `⊤`. -/
@[to_additive AddSubgroup.IsMeasureAddLattice
/-- An additive subgroup `Γ` of a topological measurable additive group `G` is a
**finite-covolume additive measure lattice** with respect to `μ` if `Γ` is discrete and countable,
admits a measurable additive fundamental domain on `G`, and satisfies
`0 < addCovolume Γ G μ < ⊤`. -/]
def IsMeasureLattice (Γ : Subgroup G)
    (μ : MeasureTheory.Measure G := by volume_tac) : Prop :=
  DiscreteTopology Γ ∧ Countable Γ ∧ MeasureTheory.HasFundamentalDomain Γ G μ ∧
    MeasureTheory.covolume Γ G μ ≠ 0 ∧ MeasureTheory.covolume Γ G μ ≠ ⊤

/-- Definitional equality unfolding `Subgroup.IsMeasureLattice`. -/
@[to_additive AddSubgroup.isMeasureAddLattice_def
/-- Definitional equality unfolding `AddSubgroup.IsMeasureAddLattice`. -/]
lemma isMeasureLattice_def (Γ : Subgroup G) (μ : MeasureTheory.Measure G) :
    Γ.IsMeasureLattice μ =
      (DiscreteTopology Γ ∧ Countable Γ ∧ MeasureTheory.HasFundamentalDomain Γ G μ ∧
        MeasureTheory.covolume Γ G μ ≠ 0 ∧ MeasureTheory.covolume Γ G μ ≠ ⊤) := by rfl

/-- Logical characterization of `Subgroup.IsMeasureLattice`. -/
@[to_additive (attr := grind =) AddSubgroup.isMeasureAddLattice_iff
/-- Logical characterization of `AddSubgroup.IsMeasureAddLattice`. -/]
lemma isMeasureLattice_iff (Γ : Subgroup G) (μ : MeasureTheory.Measure G) :
    Γ.IsMeasureLattice μ ↔
      DiscreteTopology Γ ∧ Countable Γ ∧ MeasureTheory.HasFundamentalDomain Γ G μ ∧
        MeasureTheory.covolume Γ G μ ≠ 0 ∧ MeasureTheory.covolume Γ G μ ≠ ⊤ := by rfl

/-- Equivalence bridging `Subgroup.IsMeasureLattice` with
`PaperLib.GroupTheory.ArithmeticLattice.IsLattice`. -/
@[to_additive AddSubgroup.isMeasureAddLattice_iff_isLattice
/-- Equivalence bridging `AddSubgroup.IsMeasureAddLattice` with `AddSubgroup.IsLattice`. -/]
theorem isMeasureLattice_iff_isLattice (Γ : Subgroup G) (μ : MeasureTheory.Measure G) :
    Γ.IsMeasureLattice μ ↔
      Countable
        Γ ∧ MeasureTheory.covolume Γ G μ ≠ 0 ∧ (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ
          μ) := by
  rw [isMeasureLattice_iff, isLattice_iff, lt_top_iff_ne_top]
  tauto

/-- Every finite-covolume measure lattice is a lattice
(`PaperLib.GroupTheory.ArithmeticLattice.IsLattice`). -/
@[to_additive /-- Every finite-covolume additive measure lattice is an additive lattice
(`AddSubgroup.IsLattice`). -/]
theorem IsMeasureLattice.isLattice {Γ : Subgroup G} {μ : MeasureTheory.Measure G}
    (h : Γ.IsMeasureLattice μ) : (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ) :=
  ((isMeasureLattice_iff_isLattice Γ μ).mp h).2.2

/-- A measure lattice carries the discrete subspace topology. -/
@[to_additive /-- An additive measure lattice carries the discrete subspace topology. -/]
lemma IsMeasureLattice.discreteTopology {Γ : Subgroup G} {μ : MeasureTheory.Measure G}
    (h : Γ.IsMeasureLattice μ) : DiscreteTopology Γ := h.1

/-- A measure lattice is countable. -/
@[to_additive /-- An additive measure lattice is countable. -/]
lemma IsMeasureLattice.countable {Γ : Subgroup G} {μ : MeasureTheory.Measure G}
    (h : Γ.IsMeasureLattice μ) : Countable Γ := h.2.1

/-- A measure lattice admits a measurable fundamental domain in `G`. -/
@[to_additive /-- An additive measure lattice admits a measurable additive fundamental domain in
`G`. -/]
lemma IsMeasureLattice.hasFundamentalDomain {Γ : Subgroup G} {μ : MeasureTheory.Measure G}
    (h : Γ.IsMeasureLattice μ) : MeasureTheory.HasFundamentalDomain Γ G μ := h.2.2.1

/-- A measure lattice has nonzero covolume. -/
@[to_additive /-- An additive measure lattice has nonzero additive covolume. -/]
lemma IsMeasureLattice.covolume_ne_zero {Γ : Subgroup G} {μ : MeasureTheory.Measure G}
    (h : Γ.IsMeasureLattice μ) : MeasureTheory.covolume Γ G μ ≠ 0 := h.2.2.2.1

/-- A measure lattice has strictly positive `ℝ≥0∞`-valued covolume. -/
@[to_additive /-- An additive measure lattice has strictly positive `ℝ≥0∞`-valued additive
covolume. -/]
lemma IsMeasureLattice.covolume_pos {Γ : Subgroup G} {μ : MeasureTheory.Measure G}
    (h : Γ.IsMeasureLattice μ) : 0 < MeasureTheory.covolume Γ G μ :=
  pos_iff_ne_zero.mpr h.covolume_ne_zero

/-- A measure lattice has finite (`≠ ⊤`) covolume. -/
@[to_additive /-- An additive measure lattice has finite (`≠ ⊤`) additive covolume. -/]
lemma IsMeasureLattice.covolume_ne_top {Γ : Subgroup G} {μ : MeasureTheory.Measure G}
    (h : Γ.IsMeasureLattice μ) : MeasureTheory.covolume Γ G μ ≠ ⊤ := h.2.2.2.2

/-- A measure lattice has covolume strictly less than `⊤`. -/
@[to_additive /-- An additive measure lattice has additive covolume strictly less than `⊤`. -/]
lemma IsMeasureLattice.covolume_lt_top {Γ : Subgroup G} {μ : MeasureTheory.Measure G}
    (h : Γ.IsMeasureLattice μ) : MeasureTheory.covolume Γ G μ < ⊤ :=
  lt_top_iff_ne_top.mpr h.covolume_ne_top

/-- A measure lattice has strictly positive `ℝ`-valued covolume `(covolume Γ G μ).toReal`. -/
@[to_additive /-- An additive measure lattice has strictly positive `ℝ`-valued additive covolume
`(addCovolume Γ G μ).toReal`. -/]
lemma IsMeasureLattice.covolume_toReal_pos {Γ : Subgroup G} {μ : MeasureTheory.Measure G}
    (h : Γ.IsMeasureLattice μ) : 0 < (MeasureTheory.covolume Γ G μ).toReal :=
  ENNReal.toReal_pos h.covolume_ne_zero h.covolume_ne_top

/-- Any ambient measure admitting a measure lattice is nonzero. -/
@[to_additive /-- Any ambient measure admitting an additive measure lattice is nonzero. -/]
lemma IsMeasureLattice.measure_ne_zero {Γ : Subgroup G} {μ : MeasureTheory.Measure G}
    (h : Γ.IsMeasureLattice μ) : μ ≠ 0 := by
  rintro rfl
  exact h.covolume_ne_zero (by simp [MeasureTheory.covolume])

/-- In a `T₁` (in particular Hausdorff) topological group, every measure lattice is closed. -/
@[to_additive /-- In a `T₁` topological additive group, every additive measure lattice is
closed. -/]
lemma IsMeasureLattice.isClosed [IsTopologicalGroup G] [T1Space G] {Γ : Subgroup G}
    {μ : MeasureTheory.Measure G} (h : Γ.IsMeasureLattice μ) : IsClosed (Γ : Set G) :=
  have := h.isLattice; PaperLib.GroupTheory.ArithmeticLattice.IsLattice.isClosed Γ μ

/-- In a `T₁` topological group, every measure lattice acts properly discontinuously on `G` by
left multiplication. -/
@[to_additive /-- In a `T₁` topological additive group, every additive measure lattice acts
properly discontinuously on `G` by translation. -/]
lemma IsMeasureLattice.properlyDiscontinuousSMul [IsTopologicalGroup G] [T1Space G]
    {Γ : Subgroup G} {μ : MeasureTheory.Measure G} (h : Γ.IsMeasureLattice μ) :
    ProperlyDiscontinuousSMul Γ G :=
  have := h.isLattice
  PaperLib.GroupTheory.ArithmeticLattice.IsLattice.properlyDiscontinuousSMul Γ μ
end MeasureDefs

/-! ### Compact fundamental sets and cocompactness invariance -/

section CompactFundamentalSet

/-- In a locally compact topological group `G`, `G ⧸ Γ` is compact iff there exists a compact
subset `K ⊆ G` whose image under `QuotientGroup.mk` is `Set.univ`. -/
@[to_additive /-- In a locally compact topological additive group `G`, `G ⧸ Γ` is compact iff there
exists a compact subset `K ⊆ G` whose image under `QuotientAddGroup.mk` is `Set.univ`. -/]
theorem compactSpace_quotient_iff_exists_isCompact_image_mk_eq_univ
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (Γ : Subgroup G) :
    CompactSpace (G ⧸ Γ) ↔
      ∃ K : Set G, IsCompact K ∧ (QuotientGroup.mk : G → G ⧸ Γ) '' K = Set.univ := by
  simp_rw [← isCocompact_iff, isCocompact_iff_exists_isCompact_mul_eq_univ,
    QuotientGroup.image_mk_eq_univ_iff]

/-- **Compact fundamental set characterization of cocompactness.** In a locally compact topological
group `G`, `G ⧸ Γ` is compact iff `K * Γ = Set.univ` for some compact `K ⊆ G`. -/
@[to_additive /-- **Compact fundamental set characterization of additive cocompactness.** In a
locally compact topological additive group `G`, `G ⧸ Γ` is compact iff `K + Γ = Set.univ` for some
compact `K ⊆ G`. -/]
theorem compactSpace_quotient_iff_exists_isCompact_mul_eq_univ
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (Γ : Subgroup G) :
    CompactSpace (G ⧸ Γ) ↔ ∃ K : Set G, IsCompact K ∧ K * (Γ : Set G) = Set.univ := by
  rw [← isCocompact_iff, isCocompact_iff_exists_isCompact_mul_eq_univ]

/-- In a locally compact topological group `G`, `Γ` is a cocompact lattice iff `Γ` is discrete and
`K * Γ = Set.univ` for some compact `K ⊆ G`. -/
@[to_additive AddSubgroup.isCocompactAddLattice_iff_exists_isCompact_add_eq_univ
/-- In a locally compact topological additive group `G`, `Γ` is a cocompact additive lattice iff
`Γ` is discrete and `K + Γ = Set.univ` for some compact `K ⊆ G`. -/]
theorem isCocompactLattice_iff_exists_isCompact_mul_eq_univ
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (Γ : Subgroup G) :
    Γ.IsCocompactLattice ↔
      DiscreteTopology Γ ∧ ∃ K : Set G, IsCompact K ∧ K * (Γ : Set G) = Set.univ := by
  rw [isCocompactLattice_iff_isUniformLattice, isUniformLattice_iff_exists_isCompact_mul_eq_univ]

/-- In a locally compact topological group `G`, if `Δ` has finite relative index in `Γ` and `G ⧸ Γ`
is compact, then `G ⧸ Δ` is compact. -/
@[to_additive /-- In a locally compact topological additive group `G`, if `Δ` has finite relative
index in `Γ` and `G ⧸ Γ` is compact, then `G ⧸ Δ` is compact. -/]
theorem compactSpace_quotient_of_isFiniteRelIndex {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {Δ Γ : Subgroup G} [Δ.IsFiniteRelIndex Γ]
    (hΓ : CompactSpace (G ⧸ Γ)) : CompactSpace (G ⧸ Δ) :=
  have : Γ.IsCocompact := (isCocompact_iff Γ).mpr hΓ
  (isCocompact_iff Δ).mp (IsCocompact.of_isFiniteRelIndex (L := Δ) (H := Γ))

/-- In a locally compact topological group `G`, if `Δ ≤ Γ` has finite relative index in `Γ`, then
`G ⧸ Δ` is compact iff `G ⧸ Γ` is compact. -/
@[to_additive /-- In a locally compact topological additive group `G`, if `Δ ≤ Γ` has finite
relative index in `Γ`, then `G ⧸ Δ` is compact iff `G ⧸ Γ` is compact. -/]
theorem compactSpace_quotient_iff_of_isFiniteRelIndex {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {Δ Γ : Subgroup G} (h : Δ ≤ Γ)
    [Δ.IsFiniteRelIndex Γ] : CompactSpace (G ⧸ Δ) ↔ CompactSpace (G ⧸ Γ) := by
  rw [← isCocompact_iff, ← isCocompact_iff, isCocompact_iff_of_isFiniteRelIndex h]

/-- **Finite-index invariance of cocompact lattices.** In a locally compact Hausdorff topological
group `G`, if `Δ ≤ Γ` has finite relative index in `Γ`, then `Δ` is a cocompact lattice iff `Γ` is
a cocompact lattice. -/
@[to_additive AddSubgroup.isCocompactAddLattice_iff_of_isFiniteRelIndex
/-- **Finite-index invariance of cocompact additive lattices.** In a locally compact Hausdorff
topological additive group `G`, if `Δ ≤ Γ` has finite relative index in `Γ`, then `Δ` is a
cocompact additive lattice iff `Γ` is a cocompact additive lattice. -/]
theorem isCocompactLattice_iff_of_isFiniteRelIndex {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {Δ Γ : Subgroup G} (h : Δ ≤ Γ)
    [Δ.IsFiniteRelIndex Γ] : Δ.IsCocompactLattice ↔ Γ.IsCocompactLattice := by
  rw [isCocompactLattice_iff_isUniformLattice, isCocompactLattice_iff_isUniformLattice,
    isUniformLattice_iff_of_isFiniteRelIndex h]

/-- Commensurable subgroups of a locally compact topological group have compact coset spaces
simultaneously. -/
@[to_additive /-- Commensurable additive subgroups of a locally compact topological additive group
have compact quotients simultaneously. -/]
theorem Commensurable.compactSpace_quotient_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {Γ₁ Γ₂ : Subgroup G}
    (h : Γ₁.Commensurable Γ₂) : CompactSpace (G ⧸ Γ₁) ↔ CompactSpace (G ⧸ Γ₂) := by
  rw [← Subgroup.isCocompact_iff, ← Subgroup.isCocompact_iff, h.isCocompact_iff]

/-- **Commensurability invariance of cocompact lattices.** In a locally compact Hausdorff
topological group `G`, commensurable subgroups `Γ₁` and `Γ₂` are cocompact lattices
simultaneously. -/
@[to_additive AddSubgroup.Commensurable.isCocompactAddLattice_iff
/-- **Commensurability invariance of cocompact additive lattices.** In a locally compact Hausdorff
topological additive group `G`, commensurable additive subgroups `Γ₁` and `Γ₂` are cocompact
additive lattices simultaneously. -/]
theorem Commensurable.isCocompactLattice_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {Γ₁ Γ₂ : Subgroup G}
    (h : Γ₁.Commensurable Γ₂) : Γ₁.IsCocompactLattice ↔ Γ₂.IsCocompactLattice := by
  rw [isCocompactLattice_iff_isUniformLattice, isCocompactLattice_iff_isUniformLattice,
    h.isUniformLattice_iff]

/-- The intersection of two commensurable cocompact lattices in a locally compact Hausdorff
topological group is again a cocompact lattice. -/
@[to_additive AddSubgroup.Commensurable.isCocompactAddLattice_inf
/-- The intersection of two commensurable cocompact additive lattices in a locally compact
Hausdorff topological additive group is again a cocompact additive lattice. -/]
theorem Commensurable.isCocompactLattice_inf {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {Γ₁ Γ₂ : Subgroup G}
    (h : Γ₁.Commensurable Γ₂) (h₁ : Γ₁.IsCocompactLattice) :
    (Γ₁ ⊓ Γ₂).IsCocompactLattice :=
  have : (PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ₁) :=
    (isCocompactLattice_iff_isUniformLattice Γ₁).mp h₁
  (isCocompactLattice_iff_isUniformLattice (Γ₁ ⊓ Γ₂)).mpr h.isUniformLattice_inf

end CompactFundamentalSet

section ConjCocompact
variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **Conjugation invariance of cocompact lattices.** A conjugate `g Γ g⁻¹` is a cocompact lattice
if and only if `Γ` is a cocompact lattice. -/
theorem isCocompactLattice_conjAct_smul_iff (Γ : Subgroup G) (g : G) :
    (ConjAct.toConjAct g • Γ).IsCocompactLattice ↔ Γ.IsCocompactLattice := by
  rw [isCocompactLattice_iff_isUniformLattice, isCocompactLattice_iff_isUniformLattice,
    isUniformLattice_conjAct_smul_iff]

/-- Inner conjugation preserves cocompact lattices. -/
theorem IsCocompactLattice.conjAct_smul {Γ : Subgroup G} (hΓ : Γ.IsCocompactLattice) (g : G) :
    (ConjAct.toConjAct g • Γ).IsCocompactLattice :=
  (isCocompactLattice_conjAct_smul_iff Γ g).mpr hΓ
end ConjCocompact

/-! ### Finite-index scaling, commensurability, and conjugation for measure lattices -/

@[to_additive]
private lemma discreteTopology_of_le {G : Type*} [Group G] [TopologicalSpace G]
    {Δ Γ : Subgroup G} (h : Δ ≤ Γ) [DiscreteTopology Γ] : DiscreteTopology Δ := by
  refine discreteTopology_iff_forall_isOpen.mpr fun U ↦ ?_
  rw [← (inclusion_injective h).preimage_image U]
  exact (isOpen_discrete _).preimage (continuous_subtypeVal.subtype_mk _)

section MeasureLatticeScaling
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [MeasurableConstSMul G G] {μ : MeasureTheory.Measure G}
  [MeasureTheory.SMulInvariantMeasure G G μ]

/-- **Finite-index covolume multiplicativity for measure lattices.** If `Δ ≤ Γ` has finite relative
index in a measure lattice `Γ`, then `covolume Δ G μ = [Γ : Δ] * covolume Γ G μ`. -/
@[to_additive AddSubgroup.IsMeasureAddLattice.addCovolume_of_isFiniteRelIndex
/-- **Additive finite-index covolume multiplicativity for measure lattices.** If `Δ ≤ Γ` has finite
relative index in an additive measure lattice `Γ`, then
`addCovolume Δ G μ = [Γ : Δ] * addCovolume Γ G μ`. -/]
theorem IsMeasureLattice.covolume_of_isFiniteRelIndex {Δ Γ : Subgroup G} (h : Δ ≤ Γ)
    [Δ.IsFiniteRelIndex Γ] (hΓ : Γ.IsMeasureLattice μ) :
    MeasureTheory.covolume Δ G μ =
      (Δ.subgroupOf Γ).index * MeasureTheory.covolume Γ G μ := by
  have := hΓ.countable
  have := hΓ.hasFundamentalDomain
  have : MeasurableConstSMul Γ G := ⟨fun γ ↦ measurable_const_smul (γ : G)⟩
  have : MeasureTheory.SMulInvariantMeasure Γ G μ :=
    ⟨fun γ ↦ MeasureTheory.SMulInvariantMeasure.measure_preimage_smul (γ : G)⟩
  exact covolume_eq_relIndex_mul_covolume h μ

/-- Real-valued finite-index covolume multiplicativity for measure lattices:
`(covolume Δ G μ).toReal = [Γ : Δ] * (covolume Γ G μ).toReal`. -/
@[to_additive AddSubgroup.IsMeasureAddLattice.addCovolume_toReal_of_isFiniteRelIndex
/-- Real-valued additive finite-index covolume multiplicativity:
`(addCovolume Δ G μ).toReal = [Γ : Δ] * (addCovolume Γ G μ).toReal`. -/]
theorem IsMeasureLattice.covolume_toReal_of_isFiniteRelIndex {Δ Γ : Subgroup G} (h : Δ ≤ Γ)
    [Δ.IsFiniteRelIndex Γ] (hΓ : Γ.IsMeasureLattice μ) :
    (MeasureTheory.covolume Δ G μ).toReal =
      (Δ.subgroupOf Γ).index * (MeasureTheory.covolume Γ G μ).toReal := by
  rw [hΓ.covolume_of_isFiniteRelIndex h, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- **Finite-index subgroup inheritance for measure lattices.** Any finite-index subgroup `Δ ≤ Γ`
of a measure lattice `Γ` is again a measure lattice. -/
@[to_additive /-- **Finite-index subgroup inheritance for additive measure lattices.** Any
finite-index additive subgroup `Δ ≤ Γ` of an additive measure lattice `Γ` is again an additive
measure lattice. -/]
theorem IsMeasureLattice.of_isFiniteRelIndex {Δ Γ : Subgroup G} (h : Δ ≤ Γ)
    [Δ.IsFiniteRelIndex Γ] (hΓ : Γ.IsMeasureLattice μ) : Δ.IsMeasureLattice μ := by
  have := hΓ.discreteTopology
  have := hΓ.countable
  have hcov := hΓ.covolume_of_isFiniteRelIndex h
  have hcov_ne_zero : MeasureTheory.covolume Δ G μ ≠ 0 :=
    hcov ▸ mul_ne_zero (Nat.cast_ne_zero.mpr IsFiniteRelIndex.relIndex_ne_zero) hΓ.covolume_ne_zero
  exact ⟨discreteTopology_of_le h, (inclusion_injective h).countable,
    hasFundamentalDomain_of_covolume_ne_zero hcov_ne_zero, hcov_ne_zero,
    hcov ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hΓ.covolume_ne_top⟩

/-- If `Γ₁` and `Γ₂` are commensurable and `Γ₁` is a measure lattice, then `Γ₁ ⊓ Γ₂` is a measure
lattice. -/
@[to_additive AddSubgroup.Commensurable.isMeasureAddLattice_inf_left
/-- If `Γ₁` and `Γ₂` are commensurable additive subgroups and `Γ₁` is an additive measure lattice,
then `Γ₁ ⊓ Γ₂` is an additive measure lattice. -/]
theorem Commensurable.isMeasureLattice_inf_left {Γ₁ Γ₂ : Subgroup G}
    (h : Γ₁.Commensurable Γ₂) (h₁ : Γ₁.IsMeasureLattice μ) :
    (Γ₁ ⊓ Γ₂).IsMeasureLattice μ :=
  have : (Γ₁ ⊓ Γ₂).IsFiniteRelIndex Γ₁ := ⟨inf_relIndex_left Γ₁ Γ₂ ▸ h.2.relIndex_ne_zero⟩
  h₁.of_isFiniteRelIndex (inf_le_left : Γ₁ ⊓ Γ₂ ≤ Γ₁)

/-- If `Γ₁` and `Γ₂` are commensurable and `Γ₂` is a measure lattice, then `Γ₁ ⊓ Γ₂` is a measure
lattice. -/
@[to_additive AddSubgroup.Commensurable.isMeasureAddLattice_inf_right
/-- If `Γ₁` and `Γ₂` are commensurable additive subgroups and `Γ₂` is an additive measure lattice,
then `Γ₁ ⊓ Γ₂` is an additive measure lattice. -/]
theorem Commensurable.isMeasureLattice_inf_right {Γ₁ Γ₂ : Subgroup G}
    (h : Γ₁.Commensurable Γ₂) (h₂ : Γ₂.IsMeasureLattice μ) :
    (Γ₁ ⊓ Γ₂).IsMeasureLattice μ :=
  have : (Γ₁ ⊓ Γ₂).IsFiniteRelIndex Γ₂ := ⟨inf_relIndex_right Γ₁ Γ₂ ▸ h.1.relIndex_ne_zero⟩
  h₂.of_isFiniteRelIndex (inf_le_right : Γ₁ ⊓ Γ₂ ≤ Γ₂)

/-- **Commensurability index-covolume proportionality (`ℝ≥0∞` form).** For commensurable measure
lattices `Γ₁` and `Γ₂`, `[Γ₁ : Γ₁ ⊓ Γ₂] * covolume Γ₁ G μ = [Γ₂ : Γ₁ ⊓ Γ₂] * covolume Γ₂ G μ`. -/
@[to_additive AddSubgroup.Commensurable.index_mul_addCovolume
/-- **Additive commensurability index-covolume proportionality (`ℝ≥0∞` form).** For commensurable
additive measure lattices `Γ₁` and `Γ₂`,
`[Γ₁ : Γ₁ ⊓ Γ₂] * addCovolume Γ₁ G μ = [Γ₂ : Γ₁ ⊓ Γ₂] * addCovolume Γ₂ G μ`. -/]
theorem Commensurable.index_mul_covolume {Γ₁ Γ₂ : Subgroup G} (h : Γ₁.Commensurable Γ₂)
    (h₁ : Γ₁.IsMeasureLattice μ) (h₂ : Γ₂.IsMeasureLattice μ) :
    ((Γ₁ ⊓ Γ₂).subgroupOf Γ₁).index * MeasureTheory.covolume Γ₁ G μ =
      ((Γ₁ ⊓ Γ₂).subgroupOf Γ₂).index * MeasureTheory.covolume Γ₂ G μ := by
  have := h₁.countable; have := h₂.countable
  have := h₁.hasFundamentalDomain; have := h₂.hasFundamentalDomain
  exact h.inf_relIndex_mul_covolume μ

/-- **Commensurability index-covolume proportionality (`ℝ` form).** For commensurable measure
lattices `Γ₁` and `Γ₂`,
`[Γ₁ : Γ₁ ⊓ Γ₂] * (covolume Γ₁ G μ).toReal = [Γ₂ : Γ₁ ⊓ Γ₂] * (covolume Γ₂ G μ).toReal`. -/
@[to_additive AddSubgroup.Commensurable.index_mul_addCovolume_toReal
/-- **Additive commensurability index-covolume proportionality (`ℝ` form).** For commensurable
additive measure lattices `Γ₁` and `Γ₂`,
`[Γ₁ : Γ₁ ⊓ Γ₂] * (addCovolume Γ₁ G μ).toReal = [Γ₂ : Γ₁ ⊓ Γ₂] * (addCovolume Γ₂ G μ).toReal`. -/]
theorem Commensurable.index_mul_covolume_toReal {Γ₁ Γ₂ : Subgroup G} (h : Γ₁.Commensurable Γ₂)
    (h₁ : Γ₁.IsMeasureLattice μ) (h₂ : Γ₂.IsMeasureLattice μ) :
    ((Γ₁ ⊓ Γ₂).subgroupOf Γ₁).index * (MeasureTheory.covolume Γ₁ G μ).toReal =
      ((Γ₁ ⊓ Γ₂).subgroupOf Γ₂).index * (MeasureTheory.covolume Γ₂ G μ).toReal := by
  simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    congrArg ENNReal.toReal (h.index_mul_covolume h₁ h₂)
end MeasureLatticeScaling

section ConjMeasureLattice
variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [MeasurableSpace G] [MeasurableConstSMul G G] {μ : MeasureTheory.Measure G}
  [MeasureTheory.SMulInvariantMeasure G G μ]

/-- Inner conjugation preserves finite-covolume measure lattices. -/
theorem IsMeasureLattice.conjAct_smul {Γ : Subgroup G} (hΓ : Γ.IsMeasureLattice μ) (g : G) :
    (ConjAct.toConjAct g • Γ).IsMeasureLattice μ := by
  have := hΓ.countable
  have := hΓ.hasFundamentalDomain
  obtain ⟨s, hs⟩ := hΓ.hasFundamentalDomain.ExistsIsFundamentalDomain
  have hs' := hs.smul_of_eq_conjAct_pointwise_smul
    (MeasureTheory.measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving rfl
  have hcov : MeasureTheory.covolume (ConjAct.toConjAct g • Γ : Subgroup G) G μ =
      MeasureTheory.covolume Γ G μ :=
    MeasureTheory.covolume_conjAct_smul Γ g
  exact ⟨(discreteTopology_conjAct_smul g Γ).mpr hΓ.discreteTopology,
    (equivSMul (ConjAct.toConjAct g) Γ).symm.injective.countable, hs'.hasFundamentalDomain μ,
    hcov ▸ hΓ.covolume_ne_zero, hcov ▸ hΓ.covolume_ne_top⟩

/-- **Conjugation invariance of measure lattices.** A conjugate `g Γ g⁻¹` is a measure lattice with
respect to a left-invariant measure `μ` if and only if `Γ` is a measure lattice. -/
theorem isMeasureLattice_conjAct_smul_iff (Γ : Subgroup G) (g : G) :
    (ConjAct.toConjAct g • Γ).IsMeasureLattice μ ↔ Γ.IsMeasureLattice μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conjAct_smul g⟩
  have h' := h.conjAct_smul g⁻¹
  rwa [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at h'
end ConjMeasureLattice

/-! ### Boundary subgroups (`⊥` and `⊤`) -/

section BotTop

/-- In a non-compact topological group `G`, the trivial subgroup `⊥` is not a cocompact lattice. -/
@[to_additive AddSubgroup.not_isCocompactAddLattice_bot_of_not_compactSpace
/-- In a non-compact topological additive group `G`, the trivial additive subgroup `⊥` is not a
cocompact additive lattice. -/]
theorem not_isCocompactLattice_bot_of_not_compactSpace {G : Type*} [Group G]
    [TopologicalSpace G] (hG : ¬ CompactSpace G) : ¬ (⊥ : Subgroup G).IsCocompactLattice := by
  rw [isCocompactLattice_iff_isCocompact]
  exact fun h ↦ not_isCocompact_bot_of_not_compactSpace hG h.2

/-- The entire ambient group `Set.univ` is a measurable fundamental domain for `⊥` under `μ`. -/
@[to_additive AddSubgroup.isAddFundamentalDomain_bot_univ
/-- The entire ambient additive group `Set.univ` is a measurable additive fundamental domain for
`⊥` under `μ`. -/]
theorem isFundamentalDomain_bot_univ {G : Type*} [Group G] [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) :
    MeasureTheory.IsFundamentalDomain (⊥ : Subgroup G) (Set.univ : Set G) μ :=
  ⟨MeasurableSet.univ.nullMeasurableSet,
    Filter.Eventually.of_forall fun _ ↦ ⟨1, Set.mem_univ _⟩,
    fun g₁ g₂ hne ↦ (hne (Subsingleton.elim g₁ g₂)).elim⟩

/-- When `μ Set.univ = ⊤`, the trivial subgroup `⊥` is not a measure lattice. -/
@[to_additive AddSubgroup.not_isMeasureAddLattice_bot_of_measure_univ_eq_top
/-- When `μ Set.univ = ⊤`, the trivial additive subgroup `⊥` is not an additive measure
lattice. -/]
theorem not_isMeasureLattice_bot_of_measure_univ_eq_top {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] {μ : MeasureTheory.Measure G}
    (hμ : μ Set.univ = ⊤) : ¬ (⊥ : Subgroup G).IsMeasureLattice μ :=
  fun h ↦ not_isLattice_bot_of_measure_univ_eq_top hμ h.isLattice

/-- The improper subgroup `⊤` of `G` is a cocompact lattice iff `G` carries the discrete
topology. -/
@[to_additive AddSubgroup.isCocompactAddLattice_top_iff
/-- The improper additive subgroup `⊤` of `G` is a cocompact additive lattice iff `G` carries the
discrete topology. -/]
theorem isCocompactLattice_top_iff {G : Type*} [Group G] [TopologicalSpace G] :
    (⊤ : Subgroup G).IsCocompactLattice ↔ DiscreteTopology G := by
  rw [isCocompactLattice_iff_isUniformLattice, isUniformLattice_top_iff]

end BotTop

end Subgroup

/-! ### Positive and negative real integer lattice witnesses -/

namespace AddSubgroup

section RealWitnesses

/-- For `T > 0`, the scaled integer lattice `ℤ ∙ T ⊆ ℝ` is a cocompact additive lattice in `ℝ`. -/
theorem isCocompactAddLattice_zmultiples_real {T : ℝ} (hT : 0 < T) :
    (AddSubgroup.zmultiples T).IsCocompactAddLattice :=
  (isCocompactAddLattice_iff_isUniformLattice _).mpr (isUniformLattice_zmultiples_real hT.ne')

/-- For `T > 0`, the Lebesgue additive covolume of `ℤ ∙ T ⊆ ℝ` equals `ENNReal.ofReal T`. -/
theorem addCovolume_zmultiples_real {T : ℝ} (hT : 0 < T) :
    MeasureTheory.addCovolume (AddSubgroup.zmultiples T) ℝ MeasureTheory.volume =
      ENNReal.ofReal T := by
  rw [addCovolume_zmultiples_abs_real hT.ne', abs_of_pos hT]

/-- For `T > 0`, `ℤ ∙ T ⊆ ℝ` is a finite-covolume additive measure lattice for Lebesgue `volume`. -/
theorem isMeasureAddLattice_zmultiples_real {T : ℝ} (hT : 0 < T) :
    (AddSubgroup.zmultiples T).IsMeasureAddLattice MeasureTheory.volume := by
  have : (AddSubgroup.zmultiples T).IsUniformLattice := isUniformLattice_zmultiples_real hT.ne'
  rw [isMeasureAddLattice_iff_isLattice]
  exact ⟨(AddSubgroup.zmultiples T).countable_of_discreteTopology,
    addCovolume_zmultiples_real hT ▸ (ENNReal.ofReal_pos.mpr hT).ne',
    IsUniformLattice.isLattice _ MeasureTheory.volume⟩

/-- **Positive cocompact lattice witness (`ℤ ⊆ ℝ`).** `AddSubgroup.zmultiples (1 : ℝ)` is a
cocompact additive lattice in `ℝ`. -/
theorem isCocompactAddLattice_zmultiples_one_real :
    (AddSubgroup.zmultiples (1 : ℝ)).IsCocompactAddLattice :=
  (isCocompactAddLattice_iff_isUniformLattice _).mpr inferInstance

/-- The integer lattice `AddSubgroup.zmultiples (1 : ℝ)` has Lebesgue additive covolume `1`. -/
@[simp]
theorem addCovolume_zmultiples_one_real :
    MeasureTheory.addCovolume (AddSubgroup.zmultiples (1 : ℝ)) ℝ MeasureTheory.volume = 1 :=
  isLattice_and_addCovolume_zmultiples_one_real.2

/-- **Positive measure lattice witness (`ℤ ⊆ ℝ`).** `AddSubgroup.zmultiples (1 : ℝ)` is a
finite-covolume additive measure lattice in `ℝ` with respect to Lebesgue `volume`. -/
theorem isMeasureAddLattice_zmultiples_one_real :
    (AddSubgroup.zmultiples (1 : ℝ)).IsMeasureAddLattice MeasureTheory.volume :=
  isMeasureAddLattice_zmultiples_real zero_lt_one

/-- For `n ≠ 0`, `AddSubgroup.zmultiples (n : ℝ)` is a cocompact additive lattice in `ℝ`. -/
theorem isCocompactAddLattice_zmultiples_natCast_real {n : ℕ} (hn : n ≠ 0) :
    (AddSubgroup.zmultiples (n : ℝ)).IsCocompactAddLattice :=
  isCocompactAddLattice_zmultiples_real (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))

/-- For `n ≠ 0`, the Lebesgue additive covolume of `AddSubgroup.zmultiples (n : ℝ)` equals `n`. -/
theorem addCovolume_zmultiples_natCast_real {n : ℕ} (hn : n ≠ 0) :
    MeasureTheory.addCovolume (AddSubgroup.zmultiples (n : ℝ)) ℝ MeasureTheory.volume = n :=
  (isLattice_and_addCovolume_zmultiples_natCast_real hn).2

/-- For `n ≠ 0`, `AddSubgroup.zmultiples (n : ℝ)` is a finite-covolume additive measure lattice in
`ℝ` of covolume `n`. -/
theorem isMeasureAddLattice_zmultiples_natCast_real {n : ℕ} (hn : n ≠ 0) :
    (AddSubgroup.zmultiples (n : ℝ)).IsMeasureAddLattice MeasureTheory.volume :=
  isMeasureAddLattice_zmultiples_real (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))

/-- **Negative cocompact witness (`⊥ ≤ ℝ`).** `{0} ⊆ ℝ` is not a cocompact additive lattice. -/
theorem not_isCocompactAddLattice_bot_real : ¬ (⊥ : AddSubgroup ℝ).IsCocompactAddLattice :=
  fun h ↦ not_isUniformLattice_bot_real ((isCocompactAddLattice_iff_isUniformLattice _).mp h)

/-- **Negative measure lattice witness (`⊥ ≤ ℝ`).** `{0} ⊆ ℝ` is not a measure lattice. -/
theorem not_isMeasureAddLattice_bot_real :
    ¬ (⊥ : AddSubgroup ℝ).IsMeasureAddLattice MeasureTheory.volume :=
  not_isMeasureAddLattice_bot_of_measure_univ_eq_top Real.volume_univ

/-- **Negative cocompact witness (`⊤ ≤ ℝ`).** `ℝ ⊆ ℝ` is not a cocompact additive lattice. -/
theorem not_isCocompactAddLattice_top_real : ¬ (⊤ : AddSubgroup ℝ).IsCocompactAddLattice := by
  rw [isCocompactAddLattice_top_iff]
  intro hdisc
  exact not_isOpen_singleton (0 : ℝ) (isOpen_discrete _)

/-- **Negative measure lattice witness (`⊤ ≤ ℝ`).** `ℝ ⊆ ℝ` is not an additive measure lattice. -/
theorem not_isMeasureAddLattice_top_real :
    ¬ (⊤ : AddSubgroup ℝ).IsMeasureAddLattice MeasureTheory.volume := by
  intro h
  have := h.discreteTopology
  have : DiscreteTopology ℝ := (Homeomorph.Set.univ ℝ).discreteTopology_iff.mp ‹_›
  exact not_isOpen_singleton (0 : ℝ) (isOpen_discrete _)

/-- Non-vacuity witness: `ℝ` admits a cocompact additive lattice. -/
theorem exists_isCocompactAddLattice_real :
    ∃ Γ : AddSubgroup ℝ, Γ.IsCocompactAddLattice :=
  ⟨AddSubgroup.zmultiples (1 : ℝ), isCocompactAddLattice_zmultiples_one_real⟩

/-- Non-tautology witness: `ℝ` admits an additive subgroup that is not a cocompact lattice. -/
theorem exists_not_isCocompactAddLattice_real :
    ∃ Γ : AddSubgroup ℝ, ¬ Γ.IsCocompactAddLattice :=
  ⟨⊥, not_isCocompactAddLattice_bot_real⟩

/-- Non-vacuity witness: `ℝ` admits a finite-covolume additive measure lattice for `volume`. -/
theorem exists_isMeasureAddLattice_real :
    ∃ Γ : AddSubgroup ℝ, Γ.IsMeasureAddLattice MeasureTheory.volume :=
  ⟨AddSubgroup.zmultiples (1 : ℝ), isMeasureAddLattice_zmultiples_one_real⟩

/-- Non-tautology witness: `ℝ` admits an additive subgroup that is not a measure lattice. -/
theorem exists_not_isMeasureAddLattice_real :
    ∃ Γ : AddSubgroup ℝ, ¬ Γ.IsMeasureAddLattice MeasureTheory.volume :=
  ⟨⊥, not_isMeasureAddLattice_bot_real⟩

end RealWitnesses

end AddSubgroup

namespace Subgroup

section MultiplicativeRealWitnesses

/-- Non-vacuity witness for `Subgroup.IsCocompactLattice` on `Multiplicative ℝ`. -/
theorem exists_isCocompactLattice_multiplicative_real :
    ∃ Γ : Subgroup (Multiplicative ℝ), Γ.IsCocompactLattice :=
  let ⟨Γ, hΓ⟩ := exists_isUniformLattice_multiplicative_real
  ⟨Γ, (isCocompactLattice_iff_isUniformLattice Γ).mpr hΓ⟩

/-- Non-tautology witness for `Subgroup.IsCocompactLattice` on `Multiplicative ℝ`. -/
theorem exists_not_isCocompactLattice_multiplicative_real :
    ∃ Γ : Subgroup (Multiplicative ℝ), ¬ Γ.IsCocompactLattice :=
  let ⟨Γ, _, hnc⟩ := exists_discrete_not_isCocompact_multiplicative_real
  ⟨Γ, fun h ↦ hnc ((isCocompactLattice_iff_isCocompact Γ).mp h).2⟩

/-- Non-vacuity witness for `Subgroup.IsMeasureLattice` on `Multiplicative ℝ`. -/
theorem exists_isMeasureLattice_multiplicative_real :
    ∃ (μ : MeasureTheory.Measure (Multiplicative ℝ)) (Γ : Subgroup (Multiplicative ℝ)),
      Γ.IsMeasureLattice μ := by
  let μ : MeasureTheory.Measure (Multiplicative ℝ) :=
    (MeasureTheory.volume : MeasureTheory.Measure ℝ)
  obtain ⟨-, Γ, hΓ⟩ := exists_isLattice_multiplicative_real
  have : DiscreteTopology Γ := hΓ.discreteTopology
  have : Countable Γ := (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology Γ)
  exact ⟨μ, Γ, (Γ.isMeasureLattice_iff_isLattice μ).mpr
    ⟨inferInstance,
      (PaperLib.GroupTheory.ArithmeticLattice.IsLattice.covolume_pos Γ μ (NeZero.ne μ)).ne', hΓ⟩⟩

/-- Non-tautology witness for `Subgroup.IsMeasureLattice` on `Multiplicative ℝ`. -/
theorem exists_not_isMeasureLattice_multiplicative_real :
    ∃ (μ : MeasureTheory.Measure (Multiplicative ℝ)) (Γ : Subgroup (Multiplicative ℝ)),
      ¬ Γ.IsMeasureLattice μ := by
  obtain ⟨-, Γ, -, -, hnlat⟩ := exists_not_isLattice_multiplicative_real
  exact ⟨(MeasureTheory.volume : MeasureTheory.Measure ℝ), Γ, fun h ↦ hnlat h.isLattice⟩

end MultiplicativeRealWitnesses

end Subgroup

end
