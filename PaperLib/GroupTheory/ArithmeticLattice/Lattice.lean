module

public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import PaperLib.GroupTheory.Index.Commensurable
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.Topology.Algebra.Group.Subgroup
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.MeasureTheory.Group.FundamentalDomain

/-!
# Lattices in Locally Compact Groups, Weil's Theorem, and Ambient Unimodularity

A subgroup $\Gamma \le G$ of a topological measurable group $(G, \mu)$ is a *lattice*
(`PaperLib.GroupTheory.ArithmeticLattice.IsLattice`, additive counterpart `AddSubgroup.IsLattice`)
if $\Gamma$ carries the
discrete subspace topology, admits a measurable fundamental domain for left translation
(`HasFundamentalDomain`), and has finite covolume (`covolume Γ G μ < ⊤`), guarding against
Mathlib's fallback `covolume = 0` when no measurable fundamental domain exists.

This module develops: (1) `PaperLib.GroupTheory.ArithmeticLattice.IsLattice`,
`AddSubgroup.IsLattice`, covolume positivity, and
boundary subgroups; (2) strict freeness, compact transporter finiteness, explicit Borel
partitioning fundamental domains on second-countable Borel groups, and Haar independence; (3) the
set-cover covolume bound and Weil's theorem (`IsUniformLattice.isLattice`); (4) the
Borel–Raghunathan ambient unimodularity theorem (`modularCharacter = 1`, `IsMulRightInvariant`);
and (5) the covolume–index cocycle, commensurability invariance, rational index ratio,
commensurator unimodularity, witnesses on `(ℝ, volume)` and `Multiplicative ℝ`, and the bridge from
Mathlib's `IsZLattice` (`AddSubgroup.isLattice_of_isZLattice`,
`AddSubgroup.toReal_addCovolume_eq_zLattice_covolume`).

## Main declarations

* `PaperLib.GroupTheory.ArithmeticLattice.IsLattice`, `AddSubgroup.IsLattice`,
  `Subgroup.isLattice_def`, `Subgroup.isLattice_iff`,
  `PaperLib.GroupTheory.ArithmeticLattice.IsLattice.covolume_ne_top`,
  `PaperLib.GroupTheory.ArithmeticLattice.IsLattice.covolume_pos`,
  `MeasureTheory.covolume_of_subsingleton`, `Subgroup.isLattice_bot_iff`.
* `Subgroup.smul_eq_self_iff`, `Subgroup.transporter_eq_preimage_mul_inv`,
  `Subgroup.discreteTopology_coe_inter_mul_inv`, `Subgroup.isCompact_coe_inter_mul_inv`,
  `Subgroup.isCompact_transporter`, `Subgroup.finite_transporter`,
  `Subgroup.finite_coe_inter_mul_inv`,
  `PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology`,
  `Subgroup.exists_borel_fundamentalDomain_of_discreteTopology`,
  `Subgroup.instHasFundamentalDomainOfDiscreteTopology`,
  `Subgroup.isLattice_iff_of_isHaarMeasure_of_regular`, `Subgroup.isLattice_iff_of_isHaarMeasure`.
* `Subgroup.measure_fundamentalDomain_le_of_coe_mul_eq_univ`,
  `Subgroup.covolume_le_of_coe_mul_eq_univ`, `Subgroup.IsUniformLattice.isLattice`,
  `Subgroup.IsUniformLattice.instIsLattice`.
* `MeasureTheory.Measure.modularCharacter_apply`,
  `MeasureTheory.Measure.map_right_mul_eq_modularCharacterFun_smul_of_regular`,
  `MeasureTheory.Measure.measure_mul_singleton_inv_eq_modularCharacterFun_smul`,
  `MeasureTheory.IsFundamentalDomain.mul_singleton_of_regular`,
  `MeasureTheory.IsFundamentalDomain.mul_singleton_of_innerRegular`,
  `MeasureTheory.IsFundamentalDomain.conj_smul_mul_singleton_inv_of_regular`,
  `Subgroup.covolume_mulAut_conj_smul`, `Subgroup.isLattice_mulAut_conj_smul_iff`,
  `Subgroup.covolume_mulAut_conj_smul_eq_modularCharacter_smul_of_regular`,
  `Subgroup.modularCharacter_eq_one_of_covolume_lt_top_of_regular`,
  `Subgroup.isMulRightInvariant_of_covolume_lt_top_of_regular`,
  `PaperLib.GroupTheory.ArithmeticLattice.IsLattice.modularCharacter_eq_one`,
  `PaperLib.GroupTheory.ArithmeticLattice.IsLattice.isMulRightInvariant`.
* `Subgroup.covolume_eq_relIndex_mul_covolume`, `Subgroup.Commensurable.inf_relIndex_mul_covolume`,
  `Subgroup.Commensurable.isLattice_iff_of_hasFundamentalDomain`,
  `Subgroup.Commensurable.isLattice_iff`, `Subgroup.isLattice_iff_of_isFiniteRelIndex`,
  `Subgroup.Commensurable.covolume_toReal_div_eq_commensurableIndex`,
  `PaperLib.GroupTheory.ArithmeticLattice.IsLattice.commensuratorIndexHom_eq_one`,
  `PaperLib.GroupTheory.ArithmeticLattice.IsLattice.commensurableIndex_mulAut_conj_smul_eq_one`,
  `IsLattice.commensuratorIndexHom_eq_one_of_secondCountable`,
  `AddSubgroup.addCovolume_zmultiples_abs_real`, `AddSubgroup.instIsLatticeZMultiplesOneReal`,
  `AddSubgroup.isLattice_and_addCovolume_zmultiples_one_real`,
  `AddSubgroup.isLattice_and_addCovolume_zmultiples_natCast_real`,
  `AddSubgroup.discrete_hasAddFundamentalDomain_addCovolume_bot_real`,
  `AddSubgroup.exists_isLattice_real`, `AddSubgroup.exists_not_isLattice_real`,
  `Subgroup.exists_isLattice_multiplicative_real`,
  `Subgroup.exists_not_isLattice_multiplicative_real`,
  `AddSubgroup.isLattice_of_isZLattice`, `AddSubgroup.toReal_addCovolume_eq_zLattice_covolume`.
-/

public section

open MeasureTheory MeasureTheory.Measure Topology
open scoped Pointwise ENNReal NNReal

private theorem mul_lt_top_iff_of_ne_zero_of_ne_top {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hcₜ : c ≠ ⊤)
    (x : ℝ≥0∞) : c * x < ⊤ ↔ x < ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.mul_lt_top hcₜ.lt_top h⟩
  contrapose! h
  rw [top_le_iff] at h ⊢
  exact ENNReal.mul_eq_top.mpr (.inl ⟨hc₀, h⟩)

/-! ### Lattices in topological measurable groups and boundary subgroups -/

/-- An additive subgroup `Γ` of a topological measurable additive group `G` is a *lattice* with
respect to `μ` if `Γ` is discrete, admits a measurable additive fundamental domain on `(G, μ)`, and
has finite additive covolume (`addCovolume Γ G μ < ⊤`). -/
class AddSubgroup.IsLattice {G : Type*} [AddGroup G] [TopologicalSpace G] [MeasurableSpace G]
    (Γ : AddSubgroup G) (μ : Measure G := by volume_tac) : Prop where
  /-- The additive subgroup `Γ` carries the discrete subspace topology. -/
  discreteTopology : DiscreteTopology Γ
  /-- The additive subgroup `Γ` admits a measurable additive fundamental domain in `(G, μ)`. -/
  hasAddFundamentalDomain : HasAddFundamentalDomain Γ G μ
  /-- The additive covolume of `Γ` in `(G, μ)` is strictly less than `⊤`. -/
  addCovolume_lt_top : addCovolume Γ G μ < ⊤

/-- A subgroup `Γ` of a topological measurable group `G` is a *lattice* with respect to `μ` if `Γ`
is discrete, admits a measurable fundamental domain on `(G, μ)`, and has finite covolume
(`covolume Γ G μ < ⊤`). -/
@[to_additive _root_.AddSubgroup.IsLattice]
class _root_.PaperLib.GroupTheory.ArithmeticLattice.IsLattice {G : Type*} [Group G]
  [TopologicalSpace G] [MeasurableSpace G]
    (Γ : Subgroup G) (μ : Measure G := by volume_tac) : Prop where
  /-- The subgroup `Γ` carries the discrete subspace topology. -/
  discreteTopology : DiscreteTopology Γ
  /-- The subgroup `Γ` admits a measurable fundamental domain in `(G, μ)`. -/
  hasFundamentalDomain : HasFundamentalDomain Γ G μ
  /-- The covolume of `Γ` in `(G, μ)` is strictly less than `⊤`. -/
  covolume_lt_top : covolume Γ G μ < ⊤

attribute [instance] PaperLib.GroupTheory.ArithmeticLattice.IsLattice.hasFundamentalDomain
  AddSubgroup.IsLattice.hasAddFundamentalDomain

namespace MeasureTheory

variable {G α : Type*} [Group G] [MulAction G α] [MeasurableSpace α]

@[to_additive isAddFundamentalDomain_univ_of_subsingleton]
private theorem isFundamentalDomain_univ_of_subsingleton [Subsingleton G] (μ : Measure α) :
    IsFundamentalDomain G (Set.univ : Set α) μ :=
  ⟨MeasurableSet.univ.nullMeasurableSet, Filter.Eventually.of_forall fun _ ↦ ⟨1, Set.mem_univ _⟩,
    fun g₁ g₂ hne ↦ (hne (Subsingleton.elim g₁ g₂)).elim⟩

/-- Any action of a subsingleton group admits a measurable fundamental domain. -/
@[to_additive /-- Any action of a subsingleton additive group admits a measurable additive
fundamental domain. -/]
instance instHasFundamentalDomainOfSubsingleton [Subsingleton G] (μ : Measure α) :
    HasFundamentalDomain G α μ :=
  ⟨Set.univ, isFundamentalDomain_univ_of_subsingleton μ⟩

/-- The covolume of a subsingleton group acting on `(α, μ)` equals the total mass `μ Set.univ`. -/
@[to_additive (attr := simp) addCovolume_of_subsingleton /-- The additive covolume of a
subsingleton additive group acting on `(α, μ)` equals the total mass `μ Set.univ`. -/]
theorem covolume_of_subsingleton [Subsingleton G] (μ : Measure α) :
    covolume G α μ = μ Set.univ := by
  have hfd : HasFundamentalDomain G α μ := instHasFundamentalDomainOfSubsingleton μ
  simp only [covolume, hfd, ↓reduceDIte]
  have hae : ∀ᵐ x ∂μ, x ∈ hfd.ExistsIsFundamentalDomain.choose := by
    filter_upwards [hfd.ExistsIsFundamentalDomain.choose_spec.ae_covers] with x ⟨g, hg⟩
    rwa [Subsingleton.elim g 1, one_smul] at hg
  exact measure_congr (Filter.eventuallyEqSet_univ.mpr hae)

@[to_additive]
private theorem isFundamentalDomain_smul_measure_iff {s : Set α} {μ : Measure α} {c : ℝ≥0}
    (hc : c ≠ 0) : IsFundamentalDomain G s (c • μ) ↔ IsFundamentalDomain G s μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono Measure.smul_absolutelyContinuous⟩
  have hμ : μ = c⁻¹ • (c • μ) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact hμ ▸ h.mono Measure.smul_absolutelyContinuous

@[to_additive]
private theorem hasFundamentalDomain_smul_measure_iff {μ : Measure α} {c : ℝ≥0} (hc : c ≠ 0) :
    HasFundamentalDomain G α (c • μ) ↔ HasFundamentalDomain G α μ :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s, (isFundamentalDomain_smul_measure_iff hc).mp hs⟩,
    fun ⟨s, hs⟩ ↦ ⟨s, (isFundamentalDomain_smul_measure_iff hc).mpr hs⟩⟩

end MeasureTheory

namespace Subgroup

@[to_additive]
private theorem covolume_pos_of_ne_zero {G : Type*} [Group G] [MeasurableSpace G]
    (Γ : Subgroup G) (μ : Measure G) [Countable Γ] [MeasurableConstSMul Γ G]
    [SMulInvariantMeasure Γ G μ] [HasFundamentalDomain Γ G μ] (hμ : μ ≠ 0) :
    0 < covolume Γ G μ := by
  obtain ⟨F, hF⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := Γ) (ν := μ)
  exact (hF.covolume_eq_volume μ).symm ▸ pos_iff_ne_zero.mpr (hF.measure_ne_zero hμ)

section Basic
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Propositional equality unfolding `PaperLib.GroupTheory.ArithmeticLattice.IsLattice`. -/
@[to_additive /-- Propositional equality unfolding `AddSubgroup.IsLattice`. -/]
theorem isLattice_def (Γ : Subgroup G) (μ : Measure G) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ) = (DiscreteTopology Γ
      ∧ HasFundamentalDomain Γ G μ ∧ covolume Γ G μ < ⊤) :=
  propext ⟨fun h ↦ ⟨h.discreteTopology, h.hasFundamentalDomain, h.covolume_lt_top⟩,
    fun ⟨hd, hf, hc⟩ ↦ ⟨hd, hf, hc⟩⟩

/-- Logical characterization of `PaperLib.GroupTheory.ArithmeticLattice.IsLattice`. -/
@[to_additive (attr := simp, grind =) /-- Logical characterization of `AddSubgroup.IsLattice`. -/]
theorem isLattice_iff (Γ : Subgroup G) (μ : Measure G) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ) ↔ DiscreteTopology Γ
      ∧ HasFundamentalDomain Γ G μ ∧ covolume Γ G μ < ⊤ :=
  ⟨fun h ↦ ⟨h.discreteTopology, h.hasFundamentalDomain, h.covolume_lt_top⟩,
    fun ⟨hd, hf, hc⟩ ↦ ⟨hd, hf, hc⟩⟩

/-- Every lattice has finite (`≠ ⊤`) covolume. -/
@[to_additive AddSubgroup.IsLattice.addCovolume_ne_top /-- Every additive lattice has finite
(`≠ ⊤`) additive covolume. -/]
theorem _root_.PaperLib.GroupTheory.ArithmeticLattice.IsLattice.covolume_ne_top (Γ : Subgroup G)
  (μ : Measure G) [h : (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ)] :
    covolume Γ G μ ≠ ⊤ :=
  h.covolume_lt_top.ne

/-- A countable lattice in `(G, μ)` has strictly positive covolume when `μ ≠ 0` is `Γ`-invariant. -/
@[to_additive AddSubgroup.IsLattice.addCovolume_pos /-- A countable additive lattice in `(G, μ)`
has strictly positive additive covolume when `μ ≠ 0` is `Γ`-invariant. -/]
theorem _root_.PaperLib.GroupTheory.ArithmeticLattice.IsLattice.covolume_pos (Γ : Subgroup G)
  (μ : Measure G) [Countable Γ]
    [MeasurableConstSMul
      Γ G] [SMulInvariantMeasure Γ G μ] [(PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ)]
      (hμ : μ ≠ 0) :
    0 < covolume Γ G μ :=
  covolume_pos_of_ne_zero Γ μ hμ

/-- In a `T₁` topological group, every lattice is closed in `G`. -/
@[to_additive /-- In a `T₁` additive topological group, every additive lattice is closed in `G`. -/]
theorem _root_.PaperLib.GroupTheory.ArithmeticLattice.IsLattice.isClosed [IsTopologicalGroup G]
  [T1Space G] (Γ : Subgroup G) (μ : Measure G)
    [h : (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ)] : IsClosed (Γ : Set G) :=
  have := h.discreteTopology
  Subgroup.isClosed_of_discreteTopology

/-- In a `T₁` topological group, every lattice acts properly discontinuously on `G`. -/
@[to_additive /-- In a `T₁` additive topological group, every additive lattice acts properly
discontinuously on `G`. -/]
theorem _root_.PaperLib.GroupTheory.ArithmeticLattice.IsLattice.properlyDiscontinuousSMul
  [IsTopologicalGroup G] [T1Space G] (Γ : Subgroup G)
    (μ : Measure G) [h : (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ)] :
      ProperlyDiscontinuousSMul Γ G :=
  have := h.discreteTopology
  Γ.properlyDiscontinuousSMul_of_tendsto_cofinite <|
    (Subgroup.isClosed_of_discreteTopology (U := Γ)).tendsto_coe_cofinite_of_isDiscrete <|
      isDiscrete_iff_discreteTopology.2 ‹_›

/-- The trivial subgroup `⊥ : Subgroup G` is a lattice in `(G, μ)` iff `μ Set.univ < ⊤`. -/
@[to_additive (attr := grind =) /-- The trivial additive subgroup `⊥ : AddSubgroup G` is an
additive lattice in `(G, μ)` iff `μ Set.univ < ⊤`. -/]
theorem isLattice_bot_iff (μ : Measure G) : (PaperLib.GroupTheory.ArithmeticLattice.IsLattice
  (⊥ : Subgroup G) μ) ↔ μ Set.univ < ⊤ := by
  rw [isLattice_iff, covolume_of_subsingleton,
    and_iff_right (inferInstance : DiscreteTopology (⊥ : Subgroup G)),
    and_iff_right (inferInstance : HasFundamentalDomain (⊥ : Subgroup G) G μ)]

/-- When `μ Set.univ = ⊤`, the trivial subgroup `⊥` has infinite covolume and is not a lattice. -/
@[to_additive /-- When `μ Set.univ = ⊤`, the trivial additive subgroup `⊥` has infinite additive
covolume and is not an additive lattice. -/]
theorem not_isLattice_bot_of_measure_univ_eq_top {μ : Measure G} (hμ : μ Set.univ = ⊤) :
    ¬ (PaperLib.GroupTheory.ArithmeticLattice.IsLattice (⊥ : Subgroup G) μ) := by
  rw [isLattice_bot_iff, hμ]
  exact lt_irrefl ⊤
end Basic

/-! ### Proper discontinuity, Borel fundamental domains, and Haar measure independence -/
section AlgebraicTransporter
variable {G : Type*} [Group G]

/-- Left translation of any subgroup `Γ ≤ G` on `G` is strictly free: `γ • x = x ↔ γ = 1`. -/
@[to_additive (attr := simp) /-- Left translation of any additive subgroup `Γ ≤ G` on `G` is
strictly free: `γ +ᵥ x = x ↔ γ = 0`. -/]
theorem smul_eq_self_iff {Γ : Subgroup G} {γ : Γ} {x : G} : γ • x = x ↔ γ = 1 := by
  change (γ : G) * x = x ↔ γ = 1
  rw [mul_eq_right, Subtype.ext_iff, coe_one]

/-- **Exact transporter identity.** For any `Γ ≤ G` and `K, L ⊆ G`,
`{γ : Γ | (γ • K ∩ L).Nonempty} = Subtype.val ⁻¹' (L * K⁻¹)`. -/
@[to_additive /-- **Exact transporter identity.** For any additive subgroup `Γ ≤ G` and `K, L ⊆ G`,
`{γ : Γ | (γ +ᵥ K ∩ L).Nonempty} = Subtype.val ⁻¹' (L + (-K))`. -/]
theorem transporter_eq_preimage_mul_inv (Γ : Subgroup G) (K L : Set G) :
    {γ : Γ | (γ • K ∩ L).Nonempty} = Subtype.val ⁻¹' (L * K⁻¹) := by
  ext γ
  simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, Set.mem_preimage, Set.mem_mul,
    Set.mem_inv]
  refine ⟨fun ⟨_, ⟨k, hk, rfl⟩, hyL⟩ ↦ ⟨(γ : G) * k, hyL, k⁻¹, by simpa using hk, by group⟩, ?_⟩
  rintro ⟨l, hl, k', hk', hlk⟩
  exact ⟨l, ⟨k'⁻¹, hk', show (γ : G) * k'⁻¹ = l by rw [← hlk]; group⟩, hl⟩
end AlgebraicTransporter
section TopologicalTransporter
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- If `Γ` carries the discrete subspace topology, so does `(Γ : Set G) ∩ (L * K⁻¹)`. -/
@[to_additive /-- If an additive subgroup `Γ` carries the discrete subspace topology, so does
`(Γ : Set G) ∩ (L + (-K))`. -/]
theorem discreteTopology_coe_inter_mul_inv (Γ : Subgroup G) [DiscreteTopology Γ] (K L : Set G) :
    DiscreteTopology ↥((Γ : Set G) ∩ (L * K⁻¹)) := by
  let f : ↥((Γ : Set G) ∩ (L * K⁻¹)) → Γ := fun x ↦ ⟨x.val, x.property.1⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (congrArg (Subtype.val : Γ → G) hxy)
  refine discreteTopology_iff_forall_isOpen.mpr fun S ↦ ?_
  rw [← hf_inj.preimage_image S]
  exact (isOpen_discrete _).preimage (continuous_subtypeVal.subtype_mk _)
variable [IsTopologicalGroup G] [T1Space G]

/-- For discrete `Γ ≤ G` and compact `K, L ⊆ G` in a `T₁` topological group,
`(Γ : Set G) ∩ (L * K⁻¹)` is compact. -/
@[to_additive /-- For discrete `Γ ≤ G` and compact `K, L ⊆ G` in a `T₁` additive topological group,
`(Γ : Set G) ∩ (L + (-K))` is compact. -/]
theorem isCompact_coe_inter_mul_inv (Γ : Subgroup G) [DiscreteTopology Γ] {K L : Set G}
    (hK : IsCompact K) (hL : IsCompact L) : IsCompact ((Γ : Set G) ∩ (L * K⁻¹)) :=
  (hL.mul hK.inv).inter_left Subgroup.isClosed_of_discreteTopology

/-- For discrete `Γ ≤ G` and compact `K, L ⊆ G` in a `T₁` topological group,
`{γ : Γ | (γ • K ∩ L).Nonempty}` is compact in `Γ`. -/
@[to_additive /-- For discrete `Γ ≤ G` and compact `K, L ⊆ G` in a `T₁` additive topological group,
`{γ : Γ | (γ +ᵥ K ∩ L).Nonempty}` is compact in `Γ`. -/]
theorem isCompact_transporter (Γ : Subgroup G) [DiscreteTopology Γ] {K L : Set G}
    (hK : IsCompact K) (hL : IsCompact L) : IsCompact {γ : Γ | (γ • K ∩ L).Nonempty} := by
  rw [transporter_eq_preimage_mul_inv]
  exact (Subgroup.isClosed_of_discreteTopology (U := Γ)).isClosedEmbedding_subtypeVal
    |>.isCompact_preimage (hL.mul hK.inv)

/-- For discrete `Γ ≤ G` and compact `K, L ⊆ G` in a `T₁` topological group,
`{γ : Γ | (γ • K ∩ L).Nonempty}` is finite. -/
@[to_additive /-- For discrete `Γ ≤ G` and compact `K, L ⊆ G` in a `T₁` additive topological group,
`{γ : Γ | (γ +ᵥ K ∩ L).Nonempty}` is finite. -/]
theorem finite_transporter (Γ : Subgroup G) [DiscreteTopology Γ] {K L : Set G}
    (hK : IsCompact K) (hL : IsCompact L) : {γ : Γ | (γ • K ∩ L).Nonempty}.Finite :=
  (Γ.isCompact_transporter hK hL).finite_of_discrete

/-- For discrete `Γ ≤ G` and compact `K, L ⊆ G` in a `T₁` topological group,
`(Γ : Set G) ∩ (L * K⁻¹)` is finite. -/
@[to_additive /-- For discrete `Γ ≤ G` and compact `K, L ⊆ G` in a `T₁` additive topological group,
`(Γ : Set G) ∩ (L + (-K))` is finite. -/]
theorem finite_coe_inter_mul_inv (Γ : Subgroup G) [DiscreteTopology Γ] {K L : Set G}
    (hK : IsCompact K) (hL : IsCompact L) : ((Γ : Set G) ∩ (L * K⁻¹)).Finite := by
  have himg : Subtype.val '' {γ : Γ | (γ • K ∩ L).Nonempty} = (Γ : Set G) ∩ (L * K⁻¹) := by
    rw [transporter_eq_preimage_mul_inv, Set.image_preimage_eq_inter_range, Subtype.range_coe,
      Set.inter_comm]
  exact himg ▸ (Γ.finite_transporter hK hL).image Subtype.val
end TopologicalTransporter
section BorelFundamentalDomain
/-- Every discrete subgroup of a second-countable topological group is countable. -/
@[to_additive _root_.AddSubgroup.countable_of_discreteTopology
/-- Every discrete additive subgroup of a second-countable additive topological group
is countable. -/]
theorem _root_.PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology {G : Type*}
  [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (Γ : Subgroup G) [DiscreteTopology Γ] : Countable Γ :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **Borel transversal fundamental domain theorem.** In a second-countable Borel topological group
`G`, every discrete subgroup `Γ ≤ G` admits a Borel set `F ⊆ G` whose left translates `{γ • F}`
are pairwise disjoint and partition `G`, forming a measurable fundamental domain for *every*
measure `μ` on `G`. -/
@[to_additive /-- **Borel transversal additive fundamental domain theorem.** In a second-countable
Borel additive topological group `G`, every discrete additive subgroup `Γ ≤ G` admits a Borel set
`F ⊆ G` whose left translates `{γ +ᵥ F}` are pairwise disjoint and partition `G`, forming a
measurable additive fundamental domain for *every* measure `μ` on `G`. -/]
theorem exists_borel_fundamentalDomain_of_discreteTopology (Γ : Subgroup G) [DiscreteTopology Γ] :
    ∃ F : Set G, MeasurableSet F ∧ (∀ x : G, ∃! γ : Γ, γ • x ∈ F) ∧
      Pairwise (fun γ₁ γ₂ : Γ ↦ Disjoint (γ₁ • F) (γ₂ • F)) ∧
      (⋃ γ : Γ, γ • F) = Set.univ ∧
      ∀ μ : Measure G, IsFundamentalDomain Γ F μ := by
  have : Countable Γ := (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology Γ)
  obtain ⟨W, hW_open, hW_pre⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : Γ)} : Set Γ))
  have h1W : (1 : G) ∈ W := show (1 : Γ) ∈ Subtype.val ⁻¹' W from hW_pre ▸ Set.mem_singleton 1
  have hmul_open : IsOpen ((fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' W) :=
    hW_open.preimage (continuous_fst.mul continuous_snd.inv)
  obtain ⟨U₁, U₂, hU₁, hU₂, h1U₁, h1U₂, hUU⟩ :=
    isOpen_prod_iff.mp hmul_open 1 1 (by simpa using h1W)
  let U : Set G := U₁ ∩ U₂
  have hUW : ∀ {u₁ u₂ : G}, u₁ ∈ U → u₂ ∈ U → u₁ * u₂⁻¹ ∈ W :=
    fun {u₁ u₂} hu₁ hu₂ ↦ hUU (⟨hu₁.1, hu₂.2⟩ : (u₁, u₂) ∈ U₁ ×ˢ U₂)
  let V : G → Set G := fun z ↦ (· * z) '' U
  have hV_open : ∀ z, IsOpen (V z) := fun z ↦ (Homeomorph.mulRight z).isOpenMap U (hU₁.inter hU₂)
  have hV_cover : (Set.univ : Set G) ⊆ ⋃ z : G, V z := fun z _ ↦
    Set.mem_iUnion.mpr ⟨z, 1, ⟨h1U₁, h1U₂⟩, one_mul z⟩
  obtain ⟨c, hc_count, hc_cov⟩ := isLindelof_univ.elim_countable_subcover V hV_open hV_cover
  obtain ⟨z₀, hz₀, -⟩ := Set.mem_iUnion₂.mp (hc_cov (Set.mem_univ (1 : G)))
  obtain ⟨zSeq, rfl⟩ := hc_count.exists_eq_range ⟨z₀, hz₀⟩
  let WSeq : ℕ → Set G := fun n ↦ V (zSeq n)
  let S : ℕ → Set G := fun n ↦ ⋃ γ : Γ, γ⁻¹ • WSeq n
  have hS_open : ∀ n, IsOpen (S n) := fun n ↦
    isOpen_iUnion fun γ ↦ (Homeomorph.smul γ⁻¹).isOpenMap _ (hV_open (zSeq n))
  have hS_inv : ∀ n (γ : Γ) (x : G), γ • x ∈ S n ↔ x ∈ S n := fun n γ x ↦ by
    simp only [S, Set.mem_iUnion, Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
    exact ⟨fun ⟨δ, hδ⟩ ↦ ⟨δ * γ, by simpa [mul_smul] using hδ⟩,
      fun ⟨δ, hδ⟩ ↦ ⟨δ * γ⁻¹, by simpa [mul_smul] using hδ⟩⟩
  have hdisj_inv : ∀ n (γ : Γ) (x : G),
      γ • x ∈ disjointed S n ↔ x ∈ disjointed S n := fun n γ x ↦ by
    simp only [disjointed_eq_inter_compl, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      hS_inv]
  let F : Set G := ⋃ n : ℕ, WSeq n ∩ disjointed S n
  have hF_meas : MeasurableSet F := MeasurableSet.iUnion fun n ↦
    (hV_open (zSeq n)).measurableSet.inter
      (MeasurableSet.disjointed (fun k ↦ (hS_open k).measurableSet) n)
  have hF_uniq : ∀ x : G, ∃! γ : Γ, γ • x ∈ F := fun x ↦ by
    have hx_cov : x ∈ ⋃ n : ℕ, S n := by
      obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := Set.mem_iUnion₂.mp (hc_cov (Set.mem_univ x))
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨1, by simpa [WSeq] using hxn⟩⟩
    rw [← iUnion_disjointed] at hx_cov
    obtain ⟨n₀, hxn₀⟩ := Set.mem_iUnion.mp hx_cov
    obtain ⟨γ₀, hγ₀⟩ := Set.mem_iUnion.mp (disjointed_subset S n₀ hxn₀)
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at hγ₀
    refine ⟨γ₀, Set.mem_iUnion.mpr ⟨n₀, hγ₀, (hdisj_inv n₀ γ₀ x).mpr hxn₀⟩, fun γ₁ hγ₁ ↦ ?_⟩
    obtain ⟨n₁, hγ₁W, hγ₁D⟩ := Set.mem_iUnion.mp hγ₁
    have hn_eq : n₁ = n₀ :=
      (disjoint_disjointed S).eq (Set.not_disjoint_iff.mpr ⟨x, (hdisj_inv n₁ γ₁ x).mp hγ₁D, hxn₀⟩)
    subst hn_eq
    rcases hγ₁W with ⟨u₁, hu₁, hu₁_eq⟩
    rcases hγ₀ with ⟨u₀, hu₀, hu₀_eq⟩
    change u₁ * zSeq n₁ = (γ₁ : G) * x at hu₁_eq
    change u₀ * zSeq n₁ = (γ₀ : G) * x at hu₀_eq
    have hprod : ((γ₁ * γ₀⁻¹ : Γ) : G) = u₁ * u₀⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv,
        show (γ₁ : G) * (γ₀ : G)⁻¹ = ((γ₁ : G) * x) * ((γ₀ : G) * x)⁻¹ by group, ← hu₁_eq, ← hu₀_eq]
      group
    have hmemW : (γ₁ * γ₀⁻¹ : Γ) ∈ Subtype.val ⁻¹' W :=
      show ((γ₁ * γ₀⁻¹ : Γ) : G) ∈ W from hprod ▸ hUW hu₁ hu₀
    rwa [hW_pre, Set.mem_singleton_iff, mul_inv_eq_one] at hmemW
  refine ⟨F, hF_meas, hF_uniq, fun γ₁ γ₂ hne ↦ Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_,
    Set.eq_univ_iff_forall.mpr fun y ↦ ?_,
    fun μ ↦ IsFundamentalDomain.mk' hF_meas.nullMeasurableSet hF_uniq⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem] at hy₁ hy₂
    exact hne (inv_injective ((hF_uniq y).unique hy₁ hy₂))
  · obtain ⟨γ, hγ, -⟩ := hF_uniq y
    exact Set.mem_iUnion.mpr ⟨γ⁻¹, γ • y, hγ, inv_smul_smul γ y⟩

/-- Every discrete subgroup of a second-countable Borel topological group admits a measurable
fundamental domain with respect to every measure `μ`. -/
@[to_additive /-- Every discrete additive subgroup of a second-countable Borel additive topological
group admits a measurable additive fundamental domain with respect to every measure `μ`. -/]
instance instHasFundamentalDomainOfDiscreteTopology (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ : Measure G) : HasFundamentalDomain Γ G μ :=
  let ⟨F, _, _, _, _, hF⟩ := Γ.exists_borel_fundamentalDomain_of_discreteTopology
  ⟨F, hF μ⟩
end BorelFundamentalDomain
section HaarIndependence
@[to_additive]
private theorem isLattice_smul_measure_iff {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (Γ : Subgroup G) [Countable Γ] [MeasurableConstSMul Γ G] (μ : Measure G)
    [SMulInvariantMeasure Γ G μ] {c : ℝ≥0} (hc : c ≠ 0) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ (c • μ)) ↔
      (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ) := by
  rw [isLattice_iff, isLattice_iff, MeasureTheory.hasFundamentalDomain_smul_measure_iff hc,
    ENNReal.smul_def (c := c) (x := μ), covolume_smul_measure (c : ℝ≥0∞),
    mul_lt_top_iff_of_ne_zero_of_ne_top (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Haar independence of lattices (regular left Haar measures).** For countable `Γ ≤ G` and any
two regular left Haar measures `μ, ν` on `G`, `Γ.IsLattice μ ↔ Γ.IsLattice ν`. -/
@[to_additive /-- **Haar independence of additive lattices (regular left additive Haar measures).**
For countable `Γ ≤ G` and any two regular left additive Haar measures `μ, ν` on `G`,
`Γ.IsLattice μ ↔ Γ.IsLattice ν`. -/]
theorem isLattice_iff_of_isHaarMeasure_of_regular (Γ : Subgroup G) [Countable Γ]
    (μ ν : Measure G) [IsHaarMeasure μ] [Regular μ] [IsHaarMeasure ν] [Regular ν] :
    (PaperLib.GroupTheory.ArithmeticLattice.IsLattice
      Γ μ) ↔ (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ ν) := by
  have hν : ν = haarScalarFactor ν μ • μ := isMulLeftInvariant_eq_smul_of_regular ν μ
  have hc : haarScalarFactor ν μ ≠ 0 := (haarScalarFactor_pos_of_isHaarMeasure ν μ).ne'
  conv_rhs => rw [hν]
  exact (Γ.isLattice_smul_measure_iff μ hc).symm

/-- **Haar independence of lattices (second-countable locally compact groups).** Any two left Haar
measures `μ` and `ν` on `G` define the exact same lattices. -/
@[to_additive /-- **Haar independence of additive lattices (second-countable locally compact
additive groups).** Any two left additive Haar measures `μ` and `ν` on `G` define the exact same
additive lattices. -/]
theorem isLattice_iff_of_isHaarMeasure [SecondCountableTopology G] (Γ : Subgroup G)
    (μ ν : Measure G) [IsHaarMeasure μ] [IsHaarMeasure ν] :
    (PaperLib.GroupTheory.ArithmeticLattice.IsLattice
      Γ μ) ↔ (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ ν) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.discreteTopology
    have : Countable Γ := (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology Γ)
    exact (Γ.isLattice_iff_of_isHaarMeasure_of_regular μ ν).mp h
  · have := h.discreteTopology
    have : Countable Γ := (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology Γ)
    exact (Γ.isLattice_iff_of_isHaarMeasure_of_regular ν μ).mp h
end HaarIndependence

/-! ### Compact-cover covolume bound and Weil's theorem -/

section SetCoverBound

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- **Set-cover fundamental domain measure bound.** If `Γ ≤ G` is countable, acts measurably and
`μ`-invariantly by left translations, `F` is a measurable fundamental domain, and
`(Γ : Set G) * K = Set.univ`, then `μ F ≤ μ K`. -/
@[to_additive /-- **Set-cover additive fundamental domain measure bound.** If `Γ ≤ G` is countable,
acts measurably and `μ`-invariantly by left translations, `F` is a measurable additive fundamental
domain, and `(Γ : Set G) + K = Set.univ`, then `μ F ≤ μ K`. -/]
theorem measure_fundamentalDomain_le_of_coe_mul_eq_univ {Γ : Subgroup G} [Countable Γ]
    [MeasurableConstSMul Γ G] {μ : Measure G} [SMulInvariantMeasure Γ G μ] {F K : Set G}
    (hF : IsFundamentalDomain Γ F μ) (hK : (Γ : Set G) * K = Set.univ) : μ F ≤ μ K := by
  have hiUnion : (⋃ γ : Γ, γ • K) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨g, hg, k, hk, rfl⟩ := Set.mem_mul.mp (hK ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, k, hk, rfl⟩
  calc
    μ F = μ (⋃ γ : Γ, γ • K ∩ F) := by rw [← Set.iUnion_inter, hiUnion, Set.univ_inter]
    _ ≤ ∑' γ : Γ, μ (γ • K ∩ F) := measure_iUnion_le _
    _ = μ K := (hF.measure_eq_tsum K).symm

/-- **Set-cover covolume bound.** For countable `Γ ≤ G` acting measurably and `μ`-invariantly with
`[HasFundamentalDomain Γ G μ]`, `(Γ : Set G) * K = Set.univ` implies `covolume Γ G μ ≤ μ K`. -/
@[to_additive AddSubgroup.addCovolume_le_of_coe_add_eq_univ /-- **Set-cover additive covolume
bound.** For countable `Γ ≤ G` acting measurably and `μ`-invariantly with
`[HasAddFundamentalDomain Γ G μ]`, `(Γ : Set G) + K = Set.univ` implies
`addCovolume Γ G μ ≤ μ K`. -/]
theorem covolume_le_of_coe_mul_eq_univ (Γ : Subgroup G) [Countable Γ] [MeasurableConstSMul Γ G]
    (μ : Measure G) [SMulInvariantMeasure Γ G μ] [HasFundamentalDomain Γ G μ] {K : Set G}
    (hK : (Γ : Set G) * K = Set.univ) : covolume Γ G μ ≤ μ K := by
  obtain ⟨F, hF⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := Γ) (ν := μ)
  exact (hF.covolume_eq_volume μ).symm ▸ measure_fundamentalDomain_le_of_coe_mul_eq_univ hF hK

end SetCoverBound

section Weil

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **Weil's theorem.** In a second-countable locally compact Borel topological group `G` equipped
with a locally finite left-invariant measure `μ`, every uniform lattice `Γ ≤ G` is a lattice. -/
@[to_additive /-- **Weil's theorem.** In a second-countable locally compact Borel additive
topological group `G` equipped with a locally finite left-invariant measure `μ`, every additive
uniform lattice `Γ ≤ G` is an additive lattice. -/]
theorem
  IsUniformLattice.isLattice
  (Γ : Subgroup G) [(PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice Γ)]
    (μ : Measure G := by volume_tac) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] :
    (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ) := by
  have : Countable Γ := (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology Γ)
  obtain ⟨K, hK_comp, hK_univ⟩ := IsCocompact.exists_isCompact_coe_mul_eq_univ Γ
  exact ⟨inferInstance, inferInstance,
    (Γ.covolume_le_of_coe_mul_eq_univ μ hK_univ).trans_lt hK_comp.measure_lt_top⟩

namespace IsUniformLattice

/-- In a second-countable locally compact Borel topological group `G`, every uniform lattice is a
lattice with respect to any locally finite left-invariant measure `μ`. -/
@[to_additive /-- In a second-countable locally compact Borel additive topological group `G`, every
additive uniform lattice is an additive lattice with respect to any locally finite left-invariant
measure `μ`. -/]
instance
  (priority
  := 100) instIsLattice (Γ : Subgroup G) [(PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice
  Γ)]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] :
      (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ) :=
  isLattice Γ μ

end IsUniformLattice

end Weil

end Subgroup

/-! ### Borel–Raghunathan ambient unimodularity theorem -/

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Evaluating the bundled homomorphism `modularCharacter` agrees with `modularCharacterFun`. -/
@[simp]
theorem modularCharacter_apply (g : G) : modularCharacter g = modularCharacterFun g := by
  rfl
variable [MeasurableSpace G] [BorelSpace G]

/-- For a regular left Haar measure `μ`, pushing forward along `(· * g)` scales `μ` by
`modularCharacterFun g`. -/
@[to_additive /-- For a regular left additive Haar measure `μ`, pushing forward along `(· + g)`
scales `μ` by `addModularCharacterFun g`. -/]
theorem map_right_mul_eq_modularCharacterFun_smul_of_regular (μ : Measure G)
    [IsHaarMeasure μ] [Regular μ] (g : G) :
    Measure.map (· * g) μ = modularCharacterFun g • μ := by
  have : Regular (Measure.map (· * g) μ) := Regular.map (Homeomorph.mulRight g)
  rw [modularCharacterFun_eq_haarScalarFactor μ g]
  exact isMulLeftInvariant_eq_smul_of_regular _ μ

/-- For a regular left Haar measure `μ`, `μ (A * {g⁻¹}) = modularCharacterFun g • μ A`. -/
@[to_additive /-- For a regular left additive Haar measure `μ`,
`μ (A + {-g}) = addModularCharacterFun g +ᵥ μ A`. -/]
theorem measure_mul_singleton_inv_eq_modularCharacterFun_smul (μ : Measure G)
    [IsHaarMeasure μ] [Regular μ] (A : Set G) (g : G) :
    μ (A * {g⁻¹}) = modularCharacterFun g • μ A := by
  have hpre : (MeasurableEquiv.mulRight g) ⁻¹' A = A * {g⁻¹} :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨x * g, hx, g⁻¹, rfl, mul_inv_cancel_right x g⟩,
      fun ⟨a, ha, b, hb, hab⟩ ↦ by subst hb hab; simpa [mul_assoc] using ha⟩
  rw [← hpre, ← (MeasurableEquiv.mulRight g).map_apply A]
  change Measure.map (· * g) μ A = _
  rw [map_right_mul_eq_modularCharacterFun_smul_of_regular μ g, smul_apply]

end MeasureTheory.Measure

namespace MeasureTheory.IsFundamentalDomain

@[to_additive]
private theorem mul_singleton_of_quasiMeasurePreserving {G : Type*} [Group G] [MeasurableSpace G]
    {Γ : Subgroup G} {F : Set G} {μ : Measure G} (hF : IsFundamentalDomain Γ F μ) {g : G}
    (hqmp : QuasiMeasurePreserving (· * g⁻¹) μ μ) : IsFundamentalDomain Γ (F * {g}) μ := by
  have himg : (Equiv.mulRight g) '' F = F * {g} := by ext x; simp [Equiv.mulRight]
  exact himg ▸ hF.image_of_equiv (Equiv.mulRight g) hqmp (Equiv.refl Γ)
    fun γ x ↦ mul_assoc (γ : G) x g

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Right-translating a measurable fundamental domain `F` of `Γ ≤ G` by `g : G` yields a measurable
fundamental domain `F * {g}` of `Γ` for any regular left Haar measure `μ`. -/
@[to_additive /-- Right-translating a measurable additive fundamental domain `F` of `Γ ≤ G` by
`g : G` yields a measurable additive fundamental domain `F + {g}` of `Γ` for any regular left
additive Haar measure `μ`. -/]
theorem mul_singleton_of_regular {Γ : Subgroup G} {F : Set G} {μ : Measure G}
    [IsHaarMeasure μ] [Regular μ] (hF : IsFundamentalDomain Γ F μ) (g : G) :
    IsFundamentalDomain Γ (F * {g}) μ :=
  hF.mul_singleton_of_quasiMeasurePreserving ⟨(measurable_mul_const g⁻¹).aemeasurable, by
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul_of_regular μ g⁻¹]
    exact Measure.smul_absolutelyContinuous⟩

/-- Right-translating a measurable fundamental domain `F` of `Γ ≤ G` by `g : G` yields a measurable
fundamental domain `F * {g}` of `Γ` for any inner-regular left Haar measure `μ`. -/
@[to_additive /-- Right-translating a measurable additive fundamental domain `F` of `Γ ≤ G` by
`g : G` yields a measurable additive fundamental domain `F + {g}` of `Γ` for any inner-regular left
additive Haar measure `μ`. -/]
theorem mul_singleton_of_innerRegular {Γ : Subgroup G} {F : Set G} {μ : Measure G}
    [IsHaarMeasure μ] [InnerRegular μ] (hF : IsFundamentalDomain Γ F μ) (g : G) :
    IsFundamentalDomain Γ (F * {g}) μ :=
  hF.mul_singleton_of_quasiMeasurePreserving ⟨(measurable_mul_const g⁻¹).aemeasurable, by
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul μ g⁻¹]
    exact Measure.smul_absolutelyContinuous⟩

/-- Conjugating a measurable fundamental domain `F` of `Γ ≤ G` by `g : G` yields a measurable
fundamental domain `g • (F * {g⁻¹})` for `MulAut.conj g • Γ` under a regular left Haar measure. -/
theorem conj_smul_mul_singleton_inv_of_regular {Γ : Subgroup G} {F : Set G} {μ : Measure G}
    [IsHaarMeasure μ] [Regular μ] (hF : IsFundamentalDomain Γ F μ) (g : G) :
    IsFundamentalDomain (MulAut.conj g • Γ : Subgroup G) (g • (F * {g⁻¹})) μ :=
  (hF.mul_singleton_of_regular g⁻¹).smul_of_eq_conjAct_pointwise_smul
    (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving rfl

end MeasureTheory.IsFundamentalDomain

namespace Subgroup

section GeneralConj

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Under any left-invariant Borel measure `μ`, inner conjugation preserves `covolume Γ G μ` for
every countable subgroup `Γ ≤ G` with `[HasFundamentalDomain Γ G μ]`. -/
@[simp]
theorem covolume_mulAut_conj_smul (Γ : Subgroup G) [Countable Γ] (μ : Measure G)
    [μ.IsMulLeftInvariant] [HasFundamentalDomain Γ G μ] (g : G) :
    covolume (MulAut.conj g • Γ : Subgroup G) G μ = covolume Γ G μ :=
  covolume_conjAct_smul Γ g

/-- Inner conjugation by `g : G` preserves `PaperLib.GroupTheory.ArithmeticLattice.IsLattice` for
countable subgroups under any
left-invariant Borel measure `μ`. -/
theorem isLattice_mulAut_conj_smul_iff (Γ : Subgroup G) [Countable Γ] (μ : Measure G)
    [μ.IsMulLeftInvariant] (g : G) :
    (PaperLib.GroupTheory.ArithmeticLattice.IsLattice (MulAut.conj g • Γ : Subgroup G) μ) ↔
      (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ) := by
  have : Countable (MulAut.conj g • Γ : Subgroup G) :=
    (Subgroup.equivSMul (MulAut.conj g) Γ).symm.injective.countable
  have hfd_iff : HasFundamentalDomain (MulAut.conj g • Γ : Subgroup G) G μ ↔
      HasFundamentalDomain Γ G μ := by
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨g⁻¹ • s, ?_⟩, fun ⟨s, hs⟩ ↦
      ⟨g • s, hs.smul_of_eq_conjAct_pointwise_smul
        (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving rfl⟩⟩
    have hs' := hs.smul_of_eq_conjAct_pointwise_smul (g := g⁻¹)
      (measurePreserving_smul g⁻¹⁻¹ μ).quasiMeasurePreserving rfl
    rwa [show ConjAct.toConjAct g⁻¹ • (MulAut.conj g • Γ : Subgroup G) = Γ by
      change MulAut.conj g⁻¹ • (MulAut.conj g • Γ) = Γ
      rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]] at hs'
  rw [isLattice_iff, isLattice_iff, discreteTopology_mulAut_conj_smul, hfd_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [covolume_mulAut_conj_smul]

end GeneralConj

section LocallyCompactUnimodularity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Modular-character covolume scaling.** For any countable subgroup `Γ ≤ G` admitting a
measurable fundamental domain in `(G, μ)` for a regular left Haar measure `μ` and any `g : G`,
`covolume (MulAut.conj g • Γ) G μ = modularCharacter g • covolume Γ G μ`. -/
theorem covolume_mulAut_conj_smul_eq_modularCharacter_smul_of_regular (Γ : Subgroup G)
    [Countable Γ] (μ : Measure G) [IsHaarMeasure μ] [Regular μ] [HasFundamentalDomain Γ G μ]
    (g : G) :
    covolume (MulAut.conj g • Γ : Subgroup G) G μ = modularCharacter g • covolume Γ G μ := by
  have : Countable (MulAut.conj g • Γ : Subgroup G) :=
    (Subgroup.equivSMul (MulAut.conj g) Γ).symm.injective.countable
  obtain ⟨F, hF⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := Γ) (ν := μ)
  rw [(hF.conj_smul_mul_singleton_inv_of_regular g).covolume_eq_volume μ, measure_smul,
    Measure.measure_mul_singleton_inv_eq_modularCharacterFun_smul μ F g, hF.covolume_eq_volume μ,
    Measure.modularCharacter_apply]

/-- **Borel–Raghunathan ambient unimodularity theorem (regular Haar measure).** If a locally
compact Borel group `G` with regular left Haar measure `μ` admits a countable subgroup `Γ` with a
measurable fundamental domain of finite covolume, then `modularCharacter (G := G) = 1`. -/
theorem modularCharacter_eq_one_of_covolume_lt_top_of_regular (Γ : Subgroup G) [Countable Γ]
    (μ : Measure G) [IsHaarMeasure μ] [Regular μ] [HasFundamentalDomain Γ G μ]
    (hcov : covolume Γ G μ < ⊤) :
    modularCharacter (G := G) = 1 := by
  refine MonoidHom.ext fun g ↦ ?_
  have hpos : 0 < covolume Γ G μ := covolume_pos (NeZero.ne μ)
  have h2 := covolume_mulAut_conj_smul_eq_modularCharacter_smul_of_regular Γ μ g
  rw [covolume_mulAut_conj_smul Γ μ g, ENNReal.smul_def, smul_eq_mul] at h2
  have h3 : (modularCharacter g : ℝ≥0∞) * covolume Γ G μ = 1 * covolume Γ G μ := by
    rw [one_mul, ← h2]
  exact ENNReal.coe_eq_one.mp ((ENNReal.mul_left_inj hpos.ne' hcov.ne).mp h3)

/-- Right-invariance of a regular left Haar measure `μ` when `G` admits a countable subgroup `Γ`
with a measurable fundamental domain of finite covolume. -/
theorem isMulRightInvariant_of_covolume_lt_top_of_regular (Γ : Subgroup G) [Countable Γ]
    (μ : Measure G) [IsHaarMeasure μ] [Regular μ] [HasFundamentalDomain Γ G μ]
    (hcov : covolume Γ G μ < ⊤) : μ.IsMulRightInvariant := by
  have hmod := modularCharacter_eq_one_of_covolume_lt_top_of_regular Γ μ hcov
  refine ⟨fun g ↦ ?_⟩
  have hg : modularCharacterFun g = 1 := by
    rw [← Measure.modularCharacter_apply, hmod, MonoidHom.one_apply]
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul_of_regular μ g, hg, one_smul]

/-- **Borel–Raghunathan ambient unimodularity theorem (second-countable groups).** Any
second-countable locally compact Borel group `G` admitting a lattice has `modularCharacter = 1`. -/
theorem _root_.PaperLib.GroupTheory.ArithmeticLattice.IsLattice.modularCharacter_eq_one
  [SecondCountableTopology G] (Γ : Subgroup G)
    (μ : Measure G) [IsHaarMeasure μ] [h : (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ)] :
    modularCharacter (G := G) = 1 := by
  have := h.discreteTopology
  have : Countable Γ := (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology Γ)
  exact modularCharacter_eq_one_of_covolume_lt_top_of_regular Γ μ h.covolume_lt_top

/-- In a second-countable locally compact Borel group `G`, any left Haar measure `μ` admitting a
lattice `Γ` is also right-invariant. -/
theorem _root_.PaperLib.GroupTheory.ArithmeticLattice.IsLattice.isMulRightInvariant
  [SecondCountableTopology G] (Γ : Subgroup G)
    (μ : Measure G) [IsHaarMeasure μ] [h : (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ)] :
      μ.IsMulRightInvariant := by
  have := h.discreteTopology
  have : Countable Γ := (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology Γ)
  exact isMulRightInvariant_of_covolume_lt_top_of_regular Γ μ h.covolume_lt_top

end LocallyCompactUnimodularity

/-! ### Commensurability invariance, covolume–index cocycle, and commensurator unimodularity -/

@[to_additive]
private theorem isFundamentalDomain_of_subgroupOf {G α : Type*} [Group G] [MeasurableSpace α]
    [MulAction G α] {μ : Measure α} {H K : Subgroup G} {s : Set α}
    (hs : IsFundamentalDomain (H.subgroupOf K) s μ) :
    IsFundamentalDomain (H ⊓ K : Subgroup G) s μ := by
  have hbij : Function.Bijective
      (fun k : H.subgroupOf K ↦ (⟨(k : K), ⟨mem_subgroupOf.mp k.property, (k : K).property⟩⟩ :
        (H ⊓ K : Subgroup G))) :=
    ⟨fun a b hab ↦
        Subtype.ext (Subtype.ext (congrArg (fun x : (H ⊓ K : Subgroup G) ↦ (x : G)) hab)),
      fun ⟨g, hgH, hgK⟩ ↦ ⟨⟨⟨g, hgK⟩, mem_subgroupOf.mpr hgH⟩, rfl⟩⟩
  simpa using hs.preimage_of_equiv (f := id) (MeasureTheory.QuasiMeasurePreserving.id μ) hbij
    fun _ _ ↦ rfl

section Tower

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- **Finite-index covolume tower formula.** For `Λ ≤ Γ` of finite relative index in countable `Γ`
acting measurably and `μ`-invariantly with `[HasFundamentalDomain Γ G μ]`,
`covolume Λ G μ = Λ.relIndex Γ * covolume Γ G μ`. -/
@[to_additive AddSubgroup.addCovolume_eq_relIndex_mul_addCovolume /-- **Finite-index additive
covolume tower formula.** For `Λ ≤ Γ` of finite relative index in countable `Γ` acting measurably
and `μ`-invariantly with `[HasAddFundamentalDomain Γ G μ]`,
`addCovolume Λ G μ = Λ.relIndex Γ * addCovolume Γ G μ`. -/]
theorem covolume_eq_relIndex_mul_covolume {Λ Γ : Subgroup G} (h : Λ ≤ Γ) [Λ.IsFiniteRelIndex Γ]
    [Countable Γ] [MeasurableConstSMul Γ G] (μ : Measure G) [SMulInvariantMeasure Γ G μ]
    [HasFundamentalDomain Γ G μ] : covolume Λ G μ = Λ.relIndex Γ * covolume Γ G μ := by
  have : Countable Λ := (inclusion_injective h).countable
  have : MeasurableConstSMul Λ G := ⟨fun d ↦ measurable_const_smul (⟨d, h d.property⟩ : Γ)⟩
  have : SMulInvariantMeasure Λ G μ :=
    ⟨fun d ↦ SMulInvariantMeasure.measure_preimage_smul (⟨d, h d.property⟩ : Γ)⟩
  have : (Λ.subgroupOf Γ).FiniteIndex := IsFiniteRelIndex.to_finiteIndex_subgroupOf
  have : Finite (Γ ⧸ Λ.subgroupOf Γ) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨F, hF⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := Γ) (ν := μ)
  have ht := isFundamentalDomain_of_subgroupOf (hF.subgroup_iUnion_out_inv_smul (Λ.subgroupOf Γ))
  rw [inf_of_le_left h] at ht
  rw [ht.covolume_eq_volume μ, hF.covolume_eq_volume μ, measure_iUnion₀ ?_
    fun q ↦ hF.nullMeasurableSet_smul _]
  · simp_rw [measure_smul]
    rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard, ENat.toENNReal_coe, ← Subgroup.index,
      ← Subgroup.relIndex]
  · exact fun q q' hqq' ↦ hF.aedisjoint fun heq ↦ hqq' (by rw [← q.out_eq', ← q'.out_eq',
      inv_inj.mp heq])
variable [MeasurableConstSMul G G]

/-- **Cross-multiplied covolume–index identity.** For commensurable countable `Γ₁, Γ₂ ≤ G`
admitting measurable fundamental domains under a `G`-invariant measure `μ`,
`(Γ₁ ⊓ Γ₂).relIndex Γ₁ * covolume Γ₁ G μ = (Γ₁ ⊓ Γ₂).relIndex Γ₂ * covolume Γ₂ G μ`. -/
@[to_additive AddSubgroup.Commensurable.inf_relIndex_mul_addCovolume /-- **Cross-multiplied
additive covolume–index identity.** For commensurable countable `Γ₁, Γ₂ ≤ G` admitting measurable
additive fundamental domains under a `G`-invariant measure `μ`,
`(Γ₁ ⊓ Γ₂).relIndex Γ₁ * addCovolume Γ₁ G μ = (Γ₁ ⊓ Γ₂).relIndex Γ₂ * addCovolume Γ₂ G μ`. -/]
theorem Commensurable.inf_relIndex_mul_covolume {Γ₁ Γ₂ : Subgroup G} (h : Γ₁.Commensurable Γ₂)
    [Countable Γ₁] [Countable Γ₂] (μ : Measure G) [SMulInvariantMeasure G G μ]
    [HasFundamentalDomain Γ₁ G μ] [HasFundamentalDomain Γ₂ G μ] :
    (Γ₁ ⊓ Γ₂).relIndex Γ₁ * covolume Γ₁ G μ = (Γ₁ ⊓ Γ₂).relIndex Γ₂ * covolume Γ₂ G μ := by
  have : (Γ₁ ⊓ Γ₂).IsFiniteRelIndex Γ₁ := ⟨inf_relIndex_left Γ₁ Γ₂ ▸ h.2.relIndex_ne_zero⟩
  have : (Γ₁ ⊓ Γ₂).IsFiniteRelIndex Γ₂ := ⟨inf_relIndex_right Γ₁ Γ₂ ▸ h.1.relIndex_ne_zero⟩
  rw [← covolume_eq_relIndex_mul_covolume (inf_le_left : Γ₁ ⊓ Γ₂ ≤ Γ₁) μ,
    ← covolume_eq_relIndex_mul_covolume (inf_le_right : Γ₁ ⊓ Γ₂ ≤ Γ₂) μ]

end Tower

section TopologicalCommensurable

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]

/-- **Commensurability invariance of lattices (general Hausdorff topological groups).** In a
Hausdorff topological group `G` with measurable `G`-invariant `μ`, commensurable countable subgroups
admitting measurable fundamental domains are simultaneously lattices. -/
@[to_additive /-- **Commensurability invariance of additive lattices (general Hausdorff additive
topological groups).** In a Hausdorff additive topological group `G` with measurable `G`-invariant
`μ`, commensurable countable additive subgroups admitting measurable additive fundamental domains
are simultaneously additive lattices. -/]
theorem Commensurable.isLattice_iff_of_hasFundamentalDomain [T2Space G] [MeasurableConstSMul G G]
    {Γ₁ Γ₂ : Subgroup G} (h : Γ₁.Commensurable Γ₂) [Countable Γ₁] [Countable Γ₂] (μ : Measure G)
    [SMulInvariantMeasure G G μ] [HasFundamentalDomain Γ₁ G μ] [HasFundamentalDomain Γ₂ G μ] :
    (PaperLib.GroupTheory.ArithmeticLattice.IsLattice
      Γ₁ μ) ↔ (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ₂ μ) := by
  have hrel : Γ₂.relIndex Γ₁ * covolume Γ₁ G μ = Γ₁.relIndex Γ₂ * covolume Γ₂ G μ := by
    simpa only [inf_relIndex_left, inf_relIndex_right] using h.inf_relIndex_mul_covolume μ
  have hcov_iff : covolume Γ₁ G μ < ⊤ ↔ covolume Γ₂ G μ < ⊤ := by
    rw [← mul_lt_top_iff_of_ne_zero_of_ne_top (Nat.cast_ne_zero.mpr h.2.relIndex_ne_zero)
      (ENNReal.natCast_ne_top _), hrel,
      mul_lt_top_iff_of_ne_zero_of_ne_top (Nat.cast_ne_zero.mpr h.1.relIndex_ne_zero)
      (ENNReal.natCast_ne_top _)]
  rw [isLattice_iff, isLattice_iff, h.discreteTopology_iff, hcov_iff,
    and_iff_right ‹HasFundamentalDomain Γ₁ G μ›, and_iff_right ‹HasFundamentalDomain Γ₂ G μ›]
variable [BorelSpace G]

/-- **Commensurability invariance of lattices (second-countable Hausdorff Borel groups).** Under any
left-invariant measure `μ`, commensurable subgroups `Γ₁, Γ₂ ≤ G` satisfy
`Γ₁.IsLattice μ ↔ Γ₂.IsLattice μ`. -/
@[to_additive /-- **Commensurability invariance of additive lattices (second-countable Hausdorff
Borel additive groups).** Under any left-invariant measure `μ`, commensurable additive subgroups
`Γ₁, Γ₂ ≤ G` satisfy `Γ₁.IsLattice μ ↔ Γ₂.IsLattice μ`. -/]
theorem Commensurable.isLattice_iff [T2Space G] [SecondCountableTopology G] {Γ₁ Γ₂ : Subgroup G}
    (h : Γ₁.Commensurable Γ₂) (μ : Measure G) [μ.IsMulLeftInvariant] :
    (PaperLib.GroupTheory.ArithmeticLattice.IsLattice
      Γ₁ μ) ↔ (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ₂ μ) := by
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · have : DiscreteTopology Γ₁ := h₁.discreteTopology
    have : DiscreteTopology Γ₂ := h.discreteTopology_iff.mp this
    have : Countable Γ₁ := (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology Γ₁)
    have : Countable Γ₂ := (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology Γ₂)
    exact (h.isLattice_iff_of_hasFundamentalDomain μ).mp h₁
  · have : DiscreteTopology Γ₂ := h₂.discreteTopology
    have : DiscreteTopology Γ₁ := h.discreteTopology_iff.mpr this
    have : Countable Γ₁ := (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology Γ₁)
    have : Countable Γ₂ := (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology Γ₂)
    exact (h.symm.isLattice_iff_of_hasFundamentalDomain μ).mp h₂

/-- **Finite-index invariance of lattices.** In a second-countable Hausdorff Borel topological group
`G` with left-invariant `μ`, if `Λ ≤ Γ` has finite relative index, then
`Λ.IsLattice μ ↔ Γ.IsLattice μ`. -/
@[to_additive /-- **Finite-index invariance of additive lattices.** In a second-countable Hausdorff
Borel additive topological group `G` with left-invariant `μ`, if `Λ ≤ Γ` has finite relative index,
then `Λ.IsLattice μ ↔ Γ.IsLattice μ`. -/]
theorem isLattice_iff_of_isFiniteRelIndex [T2Space G] [SecondCountableTopology G]
    {Λ Γ : Subgroup G} (h : Λ ≤ Γ) [Λ.IsFiniteRelIndex Γ] (μ : Measure G) [μ.IsMulLeftInvariant] :
    (PaperLib.GroupTheory.ArithmeticLattice.IsLattice
      Λ μ) ↔ (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ) :=
  Commensurable.isLattice_iff ⟨inferInstance, ⟨by rw [relIndex_eq_one.mpr h]; decide⟩⟩ μ

/-- **Exact covolume ratio and rational commensurability index.** For commensurable countable
subgroups `Γ₁, Γ₂ ≤ G` admitting measurable fundamental domains under a left Haar measure `μ` with
`covolume Γ₁ G μ < ⊤`, both covolumes lie in `(0, ∞)` and
`(covolume Γ₂ G μ).toReal / (covolume Γ₁ G μ).toReal = (Γ₁.commensurableIndex Γ₂ : ℝ)`. -/
@[to_additive AddSubgroup.Commensurable.addCovolume_toReal_div_eq_commensurableIndex
/-- **Exact additive covolume ratio and rational commensurability index.** For commensurable
countable additive subgroups `Γ₁, Γ₂ ≤ G` admitting measurable additive fundamental domains under a
left-invariant additive Haar measure `μ` with `addCovolume Γ₁ G μ < ⊤`, both covolumes lie in
`(0, ∞)` and `(addCovolume Γ₂ G μ).toReal / (addCovolume Γ₁ G μ).toReal =
(Γ₁.commensurableIndex Γ₂ : ℝ)`. -/]
theorem Commensurable.covolume_toReal_div_eq_commensurableIndex {Γ₁ Γ₂ : Subgroup G}
    (h : Γ₁.Commensurable Γ₂) [Countable Γ₁] [Countable Γ₂] (μ : Measure G) [IsHaarMeasure μ]
    [HasFundamentalDomain Γ₁ G μ] [HasFundamentalDomain Γ₂ G μ] (hcov₁ : covolume Γ₁ G μ < ⊤) :
    0 < covolume Γ₁ G μ ∧ covolume Γ₂ G μ < ⊤ ∧ 0 < covolume Γ₂ G μ ∧
      (covolume Γ₂ G μ).toReal / (covolume Γ₁ G μ).toReal = (Γ₁.commensurableIndex Γ₂ : ℝ) := by
  have hpos₁ : 0 < covolume Γ₁ G μ := covolume_pos_of_ne_zero Γ₁ μ (NeZero.ne μ)
  have hpos₂ : 0 < covolume Γ₂ G μ := covolume_pos_of_ne_zero Γ₂ μ (NeZero.ne μ)
  have hrel : Γ₂.relIndex Γ₁ * covolume Γ₁ G μ = Γ₁.relIndex Γ₂ * covolume Γ₂ G μ := by
    simpa only [inf_relIndex_left, inf_relIndex_right] using h.inf_relIndex_mul_covolume μ
  have hcov₂ : covolume Γ₂ G μ < ⊤ :=
    (mul_lt_top_iff_of_ne_zero_of_ne_top (Nat.cast_ne_zero.mpr h.1.relIndex_ne_zero)
      (ENNReal.natCast_ne_top _) _).mp <|
      hrel ▸ (mul_lt_top_iff_of_ne_zero_of_ne_top (Nat.cast_ne_zero.mpr h.2.relIndex_ne_zero)
        (ENNReal.natCast_ne_top _) _).mpr hcov₁
  refine ⟨hpos₁, hcov₂, hpos₂, ?_⟩
  have hreal : (Γ₂.relIndex Γ₁ : ℝ) * (covolume Γ₁ G μ).toReal =
      (Γ₁.relIndex Γ₂ : ℝ) * (covolume Γ₂ G μ).toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using congrArg ENNReal.toReal hrel
  rw [commensurableIndex_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    div_eq_div_iff (ENNReal.toReal_pos hpos₁.ne' hcov₁.ne).ne'
      (Nat.cast_ne_zero.mpr h.1.relIndex_ne_zero)]
  linarith

/-- **Commensurator unimodularity (left Haar measure).** For every countable lattice `Γ ≤ G` in a
Borel topological group `G` with left Haar measure `μ` and every
`g : Commensurable.commensurator Γ`, `Commensurable.commensuratorIndexHom Γ g = 1`. -/
theorem _root_.PaperLib.GroupTheory.ArithmeticLattice.IsLattice.commensuratorIndexHom_eq_one
  (Γ : Subgroup G) [Countable Γ] (μ : Measure G)
    [IsHaarMeasure μ] [hΓ : (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ)]
      (g : Commensurable.commensurator Γ) :
    Commensurable.commensuratorIndexHom Γ g = 1 := by
  rw [Commensurable.commensuratorIndexHom_eq_one_iff]
  set Γ' : Subgroup G := MulAut.conj (g : G) • Γ
  have : Countable Γ' := (Subgroup.equivSMul (MulAut.conj (g : G)) Γ).symm.injective.countable
  have hΓ' : (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ' μ) :=
    (isLattice_mulAut_conj_smul_iff Γ μ (g : G)).mpr hΓ
  have hrel : Γ.relIndex Γ' * covolume Γ' G μ = Γ'.relIndex Γ * covolume Γ G μ := by
    simpa only [inf_relIndex_left, inf_relIndex_right] using g.property.inf_relIndex_mul_covolume μ
  rw [covolume_mulAut_conj_smul Γ μ (g : G)] at hrel
  exact Nat.cast_injective (R := ℝ≥0∞)
    ((ENNReal.mul_left_inj (PaperLib.GroupTheory.ArithmeticLattice.IsLattice.covolume_pos Γ μ
      (NeZero.ne μ)).ne'
      (PaperLib.GroupTheory.ArithmeticLattice.IsLattice.covolume_ne_top Γ μ)).mp hrel)

/-- Rational commensurability index form of commensurator unimodularity:
`(MulAut.conj (g : G) • Γ).commensurableIndex Γ = 1`. -/
theorem
  _root_.PaperLib.GroupTheory.ArithmeticLattice.IsLattice.commensurableIndex_mulAut_conj_smul_eq_one
  (Γ : Subgroup G) [Countable Γ]
    (μ : Measure G) [IsHaarMeasure μ] [(PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ μ)]
      (g : Commensurable.commensurator Γ) :
    (MulAut.conj (g : G) • Γ).commensurableIndex Γ = 1 := by
  rw [← Commensurable.coe_commensuratorIndexHom Γ g,
    PaperLib.GroupTheory.ArithmeticLattice.IsLattice.commensuratorIndexHom_eq_one Γ μ g,
      Units.val_one]

/-- **Commensurator unimodularity in second-countable groups.** For any lattice `Γ ≤ G` in a
second-countable Borel topological group `G` with left Haar measure `μ` and any
`g : Commensurable.commensurator Γ`, `Commensurable.commensuratorIndexHom Γ g = 1`. -/
theorem
  PaperLib.GroupTheory.ArithmeticLattice.IsLattice.commensuratorIndexHom_eq_one_of_secondCountable
  [SecondCountableTopology G]
    (Γ :
      Subgroup
      G) (μ : Measure G) [IsHaarMeasure μ] [hΓ : (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ
        μ)]
    (g : Commensurable.commensurator Γ) : Commensurable.commensuratorIndexHom Γ g = 1 := by
  have := hΓ.discreteTopology
  have : Countable Γ := (PaperLib.GroupTheory.ArithmeticLattice.countable_of_discreteTopology Γ)
  exact PaperLib.GroupTheory.ArithmeticLattice.IsLattice.commensuratorIndexHom_eq_one Γ μ g

end TopologicalCommensurable

/-! ### Multiplicative witnesses on `Multiplicative ℝ` -/

/-- Non-vacuity witness: `Multiplicative ℝ` is nontrivial and admits a lattice for Lebesgue
measure. -/
theorem exists_isLattice_multiplicative_real :
    Nontrivial (Multiplicative ℝ) ∧
      ∃ Γ : Subgroup (Multiplicative ℝ), (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ
        (volume : Measure ℝ)) := by
  let μ : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  obtain ⟨Γ, hΓ⟩ := exists_isUniformLattice_multiplicative_real
  exact ⟨inferInstance, Γ, @Subgroup.IsUniformLattice.isLattice
    (Multiplicative ℝ) _ _ _ _ _ _ _ Γ hΓ
    μ inferInstance inferInstance⟩

/-- Separation witness on `Multiplicative ℝ`: `{1}` is discrete with a measurable fundamental domain
but is not a lattice for Lebesgue measure. -/
theorem exists_not_isLattice_multiplicative_real :
    Nontrivial (Multiplicative ℝ) ∧
      ∃ Γ : Subgroup (Multiplicative ℝ),
        DiscreteTopology Γ ∧
          HasFundamentalDomain Γ (Multiplicative ℝ) (volume : Measure ℝ) ∧
          ¬ (PaperLib.GroupTheory.ArithmeticLattice.IsLattice Γ (volume : Measure ℝ)) := by
  let μ : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  exact ⟨inferInstance, ⊥, inferInstance,
    MeasureTheory.instHasFundamentalDomainOfSubsingleton μ,
    not_isLattice_bot_of_measure_univ_eq_top (μ := μ)
      (show (volume : Measure ℝ) (Set.univ : Set ℝ) = ⊤ from Real.volume_univ)⟩

end Subgroup

/-! ### Concrete witnesses on `(ℝ, volume)` -/

namespace AddSubgroup

private theorem addCovolume_zmultiples_pos_real {T : ℝ} (hT : 0 < T) :
    addCovolume (AddSubgroup.zmultiples T) ℝ volume = ENNReal.ofReal T := by
  have : Countable (AddSubgroup.zmultiples T) :=
    (AddSubgroup.countable_of_discreteTopology (AddSubgroup.zmultiples T))
  rw [(isAddFundamentalDomain_Ioc hT 0 volume).covolume_eq_volume, Real.volume_Ioc, zero_add,
    sub_zero]

/-- For nonzero `T : ℝ`, `ℤ ∙ T` has Lebesgue additive covolume `ENNReal.ofReal |T|`. -/
theorem addCovolume_zmultiples_abs_real {T : ℝ} (hT : T ≠ 0) :
    addCovolume (AddSubgroup.zmultiples T) ℝ volume = ENNReal.ofReal |T| := by
  rcases lt_or_gt_of_ne hT with hneg | hpos
  · rw [← zmultiples_neg, abs_of_neg hneg, addCovolume_zmultiples_pos_real (neg_pos.mpr hneg)]
  · rw [abs_of_pos hpos, addCovolume_zmultiples_pos_real hpos]

private theorem isLattice_zmultiples_real_of_ne_zero {T : ℝ} (hT : T ≠ 0) :
    (AddSubgroup.zmultiples T).IsLattice volume :=
  have : (AddSubgroup.zmultiples T).IsUniformLattice := isUniformLattice_zmultiples_real hT
  inferInstance

/-- The standard integer subgroup `ℤ = AddSubgroup.zmultiples (1 : ℝ)` is an additive lattice in
`(ℝ, volume)`. -/
instance instIsLatticeZMultiplesOneReal : (AddSubgroup.zmultiples (1 : ℝ)).IsLattice volume :=
  isLattice_zmultiples_real_of_ne_zero one_ne_zero

/-- On `(ℝ, volume)`, `AddSubgroup.zmultiples (1 : ℝ)` is an additive lattice of covolume `1`. -/
theorem isLattice_and_addCovolume_zmultiples_one_real :
    (AddSubgroup.zmultiples (1 : ℝ)).IsLattice volume ∧
      addCovolume (AddSubgroup.zmultiples (1 : ℝ)) ℝ volume = 1 := by
  refine ⟨inferInstance, ?_⟩
  rw [addCovolume_zmultiples_abs_real one_ne_zero, abs_one, ENNReal.ofReal_one]

/-- For `n ≠ 0`, `AddSubgroup.zmultiples (n : ℝ)` is an additive lattice in `(ℝ, volume)` of
covolume `n`. -/
theorem isLattice_and_addCovolume_zmultiples_natCast_real {n : ℕ} (hn : n ≠ 0) :
    (AddSubgroup.zmultiples (n : ℝ)).IsLattice volume ∧
      addCovolume (AddSubgroup.zmultiples (n : ℝ)) ℝ volume = n := by
  refine ⟨isLattice_zmultiples_real_of_ne_zero (Nat.cast_ne_zero.mpr hn), ?_⟩
  rw [addCovolume_zmultiples_abs_real (Nat.cast_ne_zero.mpr hn), abs_of_nonneg (Nat.cast_nonneg n),
    ENNReal.ofReal_natCast]

/-- On `(ℝ, volume)`, `(⊥ : AddSubgroup ℝ)` is discrete with `HasAddFundamentalDomain` and
`addCovolume = ⊤`, hence `¬ (⊥ : AddSubgroup ℝ).IsLattice volume`. -/
theorem discrete_hasAddFundamentalDomain_addCovolume_bot_real :
    DiscreteTopology (⊥ : AddSubgroup ℝ) ∧
      HasAddFundamentalDomain (⊥ : AddSubgroup ℝ) ℝ volume ∧
      addCovolume (⊥ : AddSubgroup ℝ) ℝ volume = ⊤ ∧
      ¬ (⊥ : AddSubgroup ℝ).IsLattice volume :=
  ⟨inferInstance, inferInstance,
    (addCovolume_of_subsingleton (G := (⊥ : AddSubgroup ℝ)) volume).trans Real.volume_univ,
    not_isLattice_bot_of_measure_univ_eq_top Real.volume_univ⟩

/-- Non-vacuity witness: `ℝ` is nontrivial and admits an additive lattice (`ℤ`) of covolume `1`. -/
theorem exists_isLattice_real :
    Nontrivial ℝ ∧ ∃ Γ : AddSubgroup ℝ, Γ.IsLattice volume ∧ addCovolume Γ ℝ volume = 1 :=
  ⟨inferInstance, AddSubgroup.zmultiples (1 : ℝ), isLattice_and_addCovolume_zmultiples_one_real⟩

/-- Separation witness on `(ℝ, volume)`: `{0}` is discrete with a measurable additive fundamental
domain but is not an additive lattice. -/
theorem exists_not_isLattice_real :
    Nontrivial ℝ ∧
      ∃ Γ : AddSubgroup ℝ,
        DiscreteTopology Γ ∧ HasAddFundamentalDomain Γ ℝ volume ∧ ¬ Γ.IsLattice volume :=
  ⟨inferInstance, ⊥, inferInstance, inferInstance,
    not_isLattice_bot_of_measure_univ_eq_top Real.volume_univ⟩

/-- Every full-rank discrete `ℤ`-submodule `L` of a finite-dimensional real normed space `E` is an
additive lattice for any additive Haar measure `μ` on `E`. -/
theorem isLattice_of_isZLattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] :
    L.toAddSubgroup.IsLattice μ := by
  have := ZLattice.module_free ℝ L
  let b := Module.Free.chooseBasis ℤ L
  have hF : IsAddFundamentalDomain L.toAddSubgroup (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ))
      μ := ZLattice.isAddFundamentalDomain b μ
  have : Countable L.toAddSubgroup := (inferInstance : Countable L)
  refine ⟨(inferInstance : DiscreteTopology L), hF.hasAddFundamentalDomain μ, ?_⟩
  rw [hF.covolume_eq_volume μ]
  exact (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ)).measure_lt_top

/-- The real additive covolume of a `ℤ`-submodule `L` equals `ZLattice.covolume L μ`. -/
@[simp]
theorem toReal_addCovolume_eq_zLattice_covolume {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (L : Submodule ℤ E) (μ : Measure E) :
    (addCovolume L.toAddSubgroup E μ).toReal = ZLattice.covolume L μ :=
  rfl

end AddSubgroup

end
