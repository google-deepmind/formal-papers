module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.TodorcevicIrredundant
public import PaperLib.Topology.Cardinal.Tightness
public import Mathlib.SetTheory.Ordinal.Topology
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Instances.Shrink

import PaperLib.SetTheory.Cardinal.ClubFilter
import PaperLib.SetTheory.Cardinal.ContinuumInvariants
import PaperLib.SetTheory.Cardinal.ExhaustionColoring
import PaperLib.SetTheory.Cardinal.IdealSaturation
import PaperLib.SetTheory.Cardinal.IndependentFamily
import PaperLib.SetTheory.Cardinal.IndependentMatrix
import PaperLib.SetTheory.Cardinal.PartitionCalculus
import PaperLib.SetTheory.Cardinal.StationarySplitting
import PaperLib.SetTheory.Cardinal.UlamMatrix
import PaperLib.SetTheory.Cardinal.WeakPower
import TauCeti.SetTheory.Cardinal.AlephOne
import TauCeti.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# $\omega_1$-Free Spaces, Initial $\omega_1$-Compactness, and Sequential Cardinality Bounds

This module develops reusable cardinal-topological infrastructure on countable ordinals
`(Ordinal.omega 1 : Ordinal.{v}).ToType`, converging $\omega_1$-sequences, $\omega_1$-free spaces,
initial $\omega_1$-compactness, local character in compact Hausdorff spaces, and sequential closure
cardinality bounds under standard Lean axioms:

1. **Universe-polymorphic countable-ordinal API**: the canonical order isomorphism
   `Ordinal.omegaOneToTypeOrderIso.{v, w}` between `(Ordinal.omega 1 : Ordinal.{v}).ToType` and
   `(Ordinal.omega 1 : Ordinal.{w}).ToType`, countable initial segments and strict upper bounds for
   countable subsets, cofinal strictly monotone enumerations of uncountable subsets, and the order
   successor `Ordinal.omegaOneSucc`.
2. **Converging $\omega_1$-sequences and $\omega_1$-free spaces**: injectivity of free sequences on
   linear orders (`TopologicalSpace.IsFreeSequence.injective`), open-neighborhood and regular
   closure characterizations of $\omega_1$-convergence
   (`TopologicalSpace.tendsto_omegaOne_nhds_iff`,
   `TopologicalSpace.tendsto_omegaOne_nhds_iff_closure`), $\omega_1$-free spaces
   (`TopologicalSpace.IsOmegaOneFree`), embedding and homeomorphism invariance, cofinal injective
   extraction in $T_1$ spaces (`TopologicalSpace.exists_strictMono_injective_tendsto_omegaOne`,
   `TopologicalSpace.isOmegaOneFree_iff_eventually_eq`), first-countability obstructions
   (`TopologicalSpace.IsOmegaOneFree.of_firstCountableTopology`), and positive and negative
   witnesses on $\mathbb{R}$ and `OnePoint`.
3. **Initial $\omega_1$-compactness and local character**: initial $\omega_1$-compactness
   (`TopologicalSpace.IsInitiallyOmegaOneCompact`), countable compactness, decreasing
   $\omega_1$-intersections of nonempty closed sets, complete accumulation points of
   $\omega_1$-sequences, local character transfer from dense subspaces in regular spaces,
   equivalence of countable character and countable pseudocharacter in compact Hausdorff spaces,
   and the continuum cardinality bound `#X ≤ 𝔠` for separable sequential Hausdorff spaces
   (`TopologicalSpace.card_le_continuum_of_sequentialSpace`).

## Main declarations

- `Ordinal.omegaOneToTypeOrderIso`, `Ordinal.nonempty_omegaOneToType`,
  `Ordinal.mk_omegaOneToType`, `Ordinal.countable_Iio_omegaOneToType`,
  `Ordinal.countable_Iic_omegaOneToType`, `Ordinal.exists_gt_of_countable_omegaOneToType`,
  `Ordinal.countable_iff_bddAbove_omegaOneToType`, `Ordinal.not_countable_Ici_omegaOneToType`,
  `Ordinal.omegaOneSucc`, `Ordinal.exists_strictMono_omegaOneToType_of_not_countable`,
  `Ordinal.tendsto_atTop_of_strictMono_omegaOneToType`
- `TopologicalSpace.IsFreeSequence.injective`, `TopologicalSpace.IsFreeSequence.comp_strictMono`,
  `TopologicalSpace.tendsto_omegaOne_nhds_iff`,
  `TopologicalSpace.tendsto_omegaOne_nhds_iff_closure`,
  `TopologicalSpace.iInter_closure_Ici_eq_singleton_of_tendsto_omegaOne`
- `TopologicalSpace.IsOmegaOneFree`, `TopologicalSpace.isOmegaOneFree_iff_univ`,
  `Topology.IsEmbedding.isOmegaOneFree`, `Homeomorph.isOmegaOneFree_iff`,
  `TopologicalSpace.isOmegaOneFree_subtype`,
  `TopologicalSpace.exists_strictMono_injective_tendsto_omegaOne`,
  `TopologicalSpace.isOmegaOneFree_iff_eventually_eq`,
  `TopologicalSpace.IsOmegaOneFree.of_firstCountableTopology`,
  `TopologicalSpace.isOmegaOneFree_real`,
  `TopologicalSpace.not_isOmegaOneFree_onePoint_omegaOne`
- `TopologicalSpace.IsInitiallyOmegaOneCompact`,
  `TopologicalSpace.isInitiallyOmegaOneCompact_iff_omegaOne`,
  `TopologicalSpace.isInitiallyOmegaOneCompact_iff_isOpenCover`,
  `TopologicalSpace.IsInitiallyOmegaOneCompact.countablyCompactSpace`,
  `TopologicalSpace.IsInitiallyOmegaOneCompact.nonempty_iInter_of_antitone_isClosed`,
  `TopologicalSpace.IsInitiallyOmegaOneCompact.exists_uncountable_nhds_omegaOne`,
  `TopologicalSpace.isCountablyGenerated_nhds_of_dense_subtype`,
  `TopologicalSpace.isCountablyGenerated_nhds_iff_exists_isOpen_iInter_eq_singleton`,
  `TopologicalSpace.card_closure_le_continuum_of_sequentialSpace`,
  `TopologicalSpace.card_le_continuum_of_sequentialSpace`

## References

* Alan Dow, Klaas Pieter Hart, *$\mathsf{PFA}$ and $\omega_1$-free compact spaces*,
  arXiv:2104.13698 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Ordinal

section OmegaOneToType

open Cardinal Filter Set

universe v w u

/-- Canonical universe-polymorphic order isomorphism between the countable-ordinal types
`(Ordinal.omega 1 : Ordinal.{v}).ToType` and `(Ordinal.omega 1 : Ordinal.{w}).ToType`. -/
noncomputable def omegaOneToTypeOrderIso :
    (Ordinal.omega 1 : Ordinal.{v}).ToType ≃o (Ordinal.omega 1 : Ordinal.{w}).ToType :=
  let toMax₁ : (Ordinal.omega 1 : Ordinal.{v}).ToType ≃o
      (Ordinal.omega 1 : Ordinal.{max v w}).ToType := by
    have hlift : Ordinal.lift.{max v w, v} (Ordinal.omega 1 : Ordinal.{v}) =
        (Ordinal.omega 1 : Ordinal.{max v w}) := by simp
    choose inv hinv using fun y : Set.Iio (Ordinal.omega 1 : Ordinal.{max v w}) ↦
      Ordinal.mem_range_lift_of_le (show y.val ≤ Ordinal.lift.{max v w, v} (Ordinal.omega 1) from
        hlift.symm ▸ y.property.le)
    have hinv_lt : ∀ y : Set.Iio (Ordinal.omega 1 : Ordinal.{max v w}),
        inv y < (Ordinal.omega 1 : Ordinal.{v}) := fun y ↦ by
      rw [← Ordinal.lift_lt.{max v w, v}, hinv y, hlift]; exact y.property
    exact Ordinal.ToType.mk.symm.trans (OrderIso.trans
      { toFun := fun x ↦ ⟨Ordinal.lift.{max v w, v} x.val, hlift ▸ Ordinal.lift_lt.mpr x.property⟩
        invFun := fun y ↦ ⟨inv y, hinv_lt y⟩
        left_inv := fun x ↦ Subtype.ext (Ordinal.lift_inj.mp (hinv _))
        right_inv := fun y ↦ Subtype.ext (hinv y)
        map_rel_iff' := @fun x₁ x₂ ↦ Ordinal.lift_le }
      Ordinal.ToType.mk)
  let toMax₂ : (Ordinal.omega 1 : Ordinal.{w}).ToType ≃o
      (Ordinal.omega 1 : Ordinal.{max w v}).ToType := by
    have hlift : Ordinal.lift.{max w v, w} (Ordinal.omega 1 : Ordinal.{w}) =
        (Ordinal.omega 1 : Ordinal.{max w v}) := by simp
    choose inv hinv using fun y : Set.Iio (Ordinal.omega 1 : Ordinal.{max w v}) ↦
      Ordinal.mem_range_lift_of_le (show y.val ≤ Ordinal.lift.{max w v, w} (Ordinal.omega 1) from
        hlift.symm ▸ y.property.le)
    have hinv_lt : ∀ y : Set.Iio (Ordinal.omega 1 : Ordinal.{max w v}),
        inv y < (Ordinal.omega 1 : Ordinal.{w}) := fun y ↦ by
      rw [← Ordinal.lift_lt.{max w v, w}, hinv y, hlift]; exact y.property
    exact Ordinal.ToType.mk.symm.trans (OrderIso.trans
      { toFun := fun x ↦ ⟨Ordinal.lift.{max w v, w} x.val, hlift ▸ Ordinal.lift_lt.mpr x.property⟩
        invFun := fun y ↦ ⟨inv y, hinv_lt y⟩
        left_inv := fun x ↦ Subtype.ext (Ordinal.lift_inj.mp (hinv _))
        right_inv := fun y ↦ Subtype.ext (hinv y)
        map_rel_iff' := @fun x₁ x₂ ↦ Ordinal.lift_le }
      Ordinal.ToType.mk)
  toMax₁.trans toMax₂.symm

@[simp]
lemma omegaOneToTypeOrderIso_self :
    omegaOneToTypeOrderIso.{v, v} = OrderIso.refl _ :=
  Subsingleton.elim _ _

@[simp]
lemma omegaOneToTypeOrderIso_symm :
    (omegaOneToTypeOrderIso.{v, w}).symm = omegaOneToTypeOrderIso.{w, v} :=
  Subsingleton.elim _ _

@[simp]
lemma omegaOneToTypeOrderIso_trans :
    (omegaOneToTypeOrderIso.{v, w}).trans omegaOneToTypeOrderIso.{w, u} =
      omegaOneToTypeOrderIso.{v, u} :=
  Subsingleton.elim _ _

/-- `(Ordinal.omega 1 : Ordinal.{v}).ToType` is nonempty, witnessed by `0 < ω₁`. -/
theorem nonempty_omegaOneToType : Nonempty (Ordinal.omega 1 : Ordinal.{v}).ToType :=
  ⟨Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩⟩

scoped instance instNonemptyOmegaOneToType : Nonempty (Ordinal.omega 1 : Ordinal.{v}).ToType :=
  nonempty_omegaOneToType

/-- The cardinality of `(Ordinal.omega 1 : Ordinal.{v}).ToType` is `ℵ₁`. -/
theorem mk_omegaOneToType :
    #(Ordinal.omega 1 : Ordinal.{v}).ToType = Cardinal.aleph 1 := by
  simp

/-- `(Ordinal.omega 1 : Ordinal.{v}).ToType` is uncountable. -/
theorem uncountable_omegaOneToType : Uncountable (Ordinal.omega 1 : Ordinal.{v}).ToType := by
  rw [← Cardinal.aleph0_lt_mk_iff, mk_omegaOneToType]
  exact Cardinal.aleph0_lt_aleph_one

scoped instance instUncountableOmegaOneToType :
    Uncountable (Ordinal.omega 1 : Ordinal.{v}).ToType :=
  uncountable_omegaOneToType

/-- Every strict initial segment `Set.Iio α` in `(Ordinal.omega 1 : Ordinal.{v}).ToType` is
countable. -/
theorem countable_Iio_omegaOneToType (α : (Ordinal.omega 1 : Ordinal.{v}).ToType) :
    (Set.Iio α).Countable := by
  let αo := Ordinal.ToType.toOrd α
  have : Countable (Set.Iio αo.val) :=
      (Cardinal.countable_Iio_of_lt_omega_one αo.property).to_subtype
  have hinj : Function.Injective (fun p : Set.Iio α ↦
      (⟨(Ordinal.ToType.toOrd p.val).val, Ordinal.ToType.mk.symm.lt_iff_lt.mpr p.property⟩ :
        Set.Iio αo.val)) := fun p q hpq ↦
    Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext
      (congrArg (Subtype.val : Set.Iio αo.val → _) hpq)))
  exact Set.countable_coe_iff.mp hinj.countable

/-- The order successor map `α ↦ α + 1` on `(Ordinal.omega 1 : Ordinal.{v}).ToType`. -/
noncomputable def omegaOneSucc (α : (Ordinal.omega 1 : Ordinal.{v}).ToType) :
    (Ordinal.omega 1 : Ordinal.{v}).ToType :=
  Ordinal.ToType.mk
    ⟨Order.succ (Ordinal.ToType.toOrd α).val,
      (Cardinal.isSuccLimit_omega 1).succ_lt (Ordinal.ToType.toOrd α).property⟩

lemma omegaOneSucc_def (α : (Ordinal.omega 1 : Ordinal.{v}).ToType) :
    omegaOneSucc α = Ordinal.ToType.mk
      ⟨Order.succ (Ordinal.ToType.toOrd α).val,
        (Cardinal.isSuccLimit_omega 1).succ_lt (Ordinal.ToType.toOrd α).property⟩ := by
  rfl

/-- Every element of `(Ordinal.omega 1 : Ordinal.{v}).ToType` is strictly less than its
`Ordinal.omegaOneSucc`. -/
theorem lt_omegaOneSucc (α : (Ordinal.omega 1 : Ordinal.{v}).ToType) :
    α < omegaOneSucc α := by
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, omegaOneSucc, OrderIso.symm_apply_apply]
  exact Subtype.mk_lt_mk.mpr (Order.lt_succ (Ordinal.ToType.toOrd α).val)

@[simp, grind =]
theorem lt_omegaOneSucc_iff {α β : (Ordinal.omega 1 : Ordinal.{v}).ToType} :
    β < omegaOneSucc α ↔ β ≤ α := by
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, ← Ordinal.ToType.mk.symm.le_iff_le,
    omegaOneSucc, OrderIso.symm_apply_apply]
  exact Subtype.mk_lt_mk.trans (Order.lt_succ_iff.trans Subtype.mk_le_mk.symm)

@[simp, grind =]
theorem omegaOneSucc_le_iff {α β : (Ordinal.omega 1 : Ordinal.{v}).ToType} :
    omegaOneSucc α ≤ β ↔ α < β := by
  rw [← not_lt, lt_omegaOneSucc_iff, not_le]

/-- `Ordinal.omegaOneSucc` is strictly monotone on `(Ordinal.omega 1 : Ordinal.{v}).ToType`. -/
theorem strictMono_omegaOneSucc :
    StrictMono (omegaOneSucc : (Ordinal.omega 1 : Ordinal.{v}).ToType → _) :=
  fun _ _ h ↦ lt_omegaOneSucc_iff.mpr (omegaOneSucc_le_iff.mpr h)

/-- Every closed initial segment `Set.Iic α` in `(Ordinal.omega 1 : Ordinal.{v}).ToType` is
countable. -/
theorem countable_Iic_omegaOneToType (α : (Ordinal.omega 1 : Ordinal.{v}).ToType) :
    (Set.Iic α).Countable :=
  (countable_Iio_omegaOneToType (omegaOneSucc α)).mono fun _ h ↦ lt_omegaOneSucc_iff.mpr h

/-- Every countable subset of `(Ordinal.omega 1 : Ordinal.{v}).ToType` has a strict upper bound in
`(Ordinal.omega 1 : Ordinal.{v}).ToType`. -/
theorem exists_gt_of_countable_omegaOneToType
    {S : Set (Ordinal.omega 1 : Ordinal.{v}).ToType} (hS : S.Countable) :
    ∃ β : (Ordinal.omega 1 : Ordinal.{v}).ToType, ∀ α ∈ S, α < β := by
  obtain ⟨β, hβ_lt, hβ_gt⟩ :=
    hS.exists_lt_omega_one_forall_lt
      (r := fun α : (Ordinal.omega 1 : Ordinal.{v}).ToType ↦ (Ordinal.ToType.toOrd α).val)
      fun α _ ↦ (Ordinal.ToType.toOrd α).property
  refine ⟨Ordinal.ToType.mk ⟨β, hβ_lt⟩, fun α hα ↦ ?_⟩
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
  exact Subtype.mk_lt_mk.mpr (hβ_gt α hα)

/-- A subset of `(Ordinal.omega 1 : Ordinal.{v}).ToType` is countable if and only if it is bounded
above. -/
theorem countable_iff_bddAbove_omegaOneToType
    {S : Set (Ordinal.omega 1 : Ordinal.{v}).ToType} :
    S.Countable ↔ BddAbove S := by
  refine ⟨fun hS ↦ ?_, fun ⟨β, hβ⟩ ↦ (countable_Iic_omegaOneToType β).mono hβ⟩
  obtain ⟨β, hβ⟩ := exists_gt_of_countable_omegaOneToType hS
  exact ⟨β, fun α hα ↦ (hβ α hα).le⟩

/-- Every final ray `Set.Ici α` in `(Ordinal.omega 1 : Ordinal.{v}).ToType` is uncountable. -/
theorem not_countable_Ici_omegaOneToType (α : (Ordinal.omega 1 : Ordinal.{v}).ToType) :
    ¬ (Set.Ici α).Countable := by
  rw [countable_iff_bddAbove_omegaOneToType]
  rintro ⟨β, hβ⟩
  have hle : omegaOneSucc (max α β) ≤ β := hβ (le_trans (le_max_left α β) (lt_omegaOneSucc _).le)
  exact not_lt_of_ge hle ((le_max_right α β).trans_lt (lt_omegaOneSucc _))

/-- Every uncountable subset `S` of `(Ordinal.omega 1 : Ordinal.{v}).ToType` admits a strictly
monotone map `φ : (Ordinal.omega 1 : Ordinal.{v}).ToType → (Ordinal.omega 1 : Ordinal.{v}).ToType`
with `Set.range φ ⊆ S`. -/
theorem exists_strictMono_omegaOneToType_of_not_countable
    {S : Set (Ordinal.omega 1 : Ordinal.{v}).ToType} (hS : ¬ S.Countable) :
    ∃ φ : (Ordinal.omega 1 : Ordinal.{v}).ToType → (Ordinal.omega 1 : Ordinal.{v}).ToType,
      StrictMono φ ∧ Set.range φ ⊆ S := by
  let Ω := (Ordinal.omega 1 : Ordinal.{v}).ToType
  have hex : ∀ (α : Ω) (ih : ∀ β : Ω, β < α → Ω),
      ∃ γ : Ω, γ ∈ S ∧ ∀ (β : Ω) (hβ : β < α), ih β hβ < γ := fun α ih ↦ by
    have : Countable {β : Ω // β < α} := (countable_Iio_omegaOneToType α).to_subtype
    obtain ⟨δ, hδ⟩ := exists_gt_of_countable_omegaOneToType
      (Set.countable_range fun p : {β : Ω // β < α} ↦ ih p.val p.property)
    obtain ⟨γ, hγS, hδγ⟩ :=
      not_bddAbove_iff.mp (mt countable_iff_bddAbove_omegaOneToType.mpr hS) δ
    exact ⟨γ, hγS, fun β hβ ↦ (hδ _ ⟨⟨β, hβ⟩, rfl⟩).trans hδγ⟩
  let step : ∀ (α : Ω), (∀ β : Ω, β < α → Ω) → Ω := fun α ih ↦ (hex α ih).choose
  let φ : Ω → Ω := WellFounded.fix wellFounded_lt step
  have hφ : ∀ α : Ω, φ α ∈ S ∧ ∀ β : Ω, β < α → φ β < φ α := fun α ↦ by
    have hfix : φ α = step α (fun β _ ↦ φ β) := WellFounded.fix_eq wellFounded_lt step α
    have hspec := (hex α (fun β _ ↦ φ β)).choose_spec
    dsimp only [step] at hfix
    rw [← hfix] at hspec
    exact hspec
  exact ⟨φ, fun α β hαβ ↦ (hφ β).2 α hαβ, Set.range_subset_iff.mpr fun α ↦ (hφ α).1⟩

/-- Every strictly monotone map between `(Ordinal.omega 1).ToType` carriers tends to `Filter.atTop`
along `Filter.atTop`. -/
theorem tendsto_atTop_of_strictMono_omegaOneToType
    {φ : (Ordinal.omega 1 : Ordinal.{v}).ToType → (Ordinal.omega 1 : Ordinal.{w}).ToType}
    (hφ : StrictMono φ) : Filter.Tendsto φ Filter.atTop Filter.atTop := by
  let e := omegaOneToTypeOrderIso.{w, v}
  have hid_le : ∀ α : (Ordinal.omega 1 : Ordinal.{v}).ToType, α ≤ e (φ α) :=
    (e.strictMono.comp hφ).id_le
  rw [Filter.tendsto_atTop_atTop]
  exact fun b ↦ ⟨e b, fun a ha ↦ e.le_iff_le.mp (ha.trans (hid_le a))⟩

end OmegaOneToType

end Ordinal

namespace TopologicalSpace

section FreeSequenceAndConvergence

open Filter Ordinal Set Topology

universe v w u

/-- Every free sequence indexed by a linear order in any topological space is injective. -/
theorem IsFreeSequence.injective {X : Type*} [TopologicalSpace X] {ι : Type*} [LinearOrder ι]
    {w : ι → X} (hw : IsFreeSequence w) : Function.Injective w := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Set.disjoint_left.mp (hw j)
      (subset_closure ⟨i, hlt, rfl⟩) (hij ▸ subset_closure ⟨j, le_rfl, rfl⟩)
  · exact Set.disjoint_left.mp (hw i)
      (subset_closure ⟨j, hgt, rfl⟩) (hij.symm ▸ subset_closure ⟨i, le_rfl, rfl⟩)

/-- Precomposing a free sequence with a strictly monotone index map preserves
`TopologicalSpace.IsFreeSequence`. -/
theorem IsFreeSequence.comp_strictMono {X : Type*} [TopologicalSpace X] {ι κ : Type*}
    [PartialOrder ι] [PartialOrder κ] {w : κ → X} (hw : IsFreeSequence w) {φ : ι → κ}
    (hφ : StrictMono φ) : IsFreeSequence (w ∘ φ) := by
  rw [isFreeSequence_iff] at hw ⊢
  intro η
  have h1 : (w ∘ φ) '' Set.Iio η ⊆ w '' Set.Iio (φ η) := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact ⟨φ ξ, hφ hξ, rfl⟩
  have h2 : (w ∘ φ) '' Set.Ici η ⊆ w '' Set.Ici (φ η) := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact ⟨φ ξ, hφ.monotone (Set.mem_Ici.mp hξ), rfl⟩
  exact (hw (φ η)).mono (closure_mono h1) (closure_mono h2)

/-- Neighborhood characterization of $\omega_1$-sequence convergence along `Filter.atTop`. -/
theorem tendsto_omegaOne_nhds_iff_nhds {X : Type*} [TopologicalSpace X]
    {s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X} {x : X} :
    Filter.Tendsto s Filter.atTop (nhds x) ↔
      ∀ U ∈ nhds x, ∃ α : (Ordinal.omega 1 : Ordinal.{v}).ToType, ∀ β, α ≤ β → s β ∈ U := by
  rw [Filter.tendsto_def]
  exact forall_congr' fun U ↦ ⟨fun h hU ↦ Filter.mem_atTop_sets.mp (h hU),
    fun h hU ↦ Filter.mem_atTop_sets.mpr (h hU)⟩

/-- Open-neighborhood characterization of $\omega_1$-sequence convergence along `Filter.atTop`. -/
theorem tendsto_omegaOne_nhds_iff {X : Type*} [TopologicalSpace X]
    {s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X} {x : X} :
    Filter.Tendsto s Filter.atTop (nhds x) ↔
      ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ α : (Ordinal.omega 1 : Ordinal.{v}).ToType, ∀ β, α ≤ β → s β ∈ U := by
  rw [(nhds_basis_opens x).tendsto_right_iff]
  simp only [Filter.eventually_atTop, and_imp]
  exact ⟨fun h U hUo hxU ↦ h U hxU hUo, fun h U hxU hUo ↦ h U hUo hxU⟩

/-- Regularity criterion for $\omega_1$-sequence convergence via neighborhood closures: in a
regular space, $s \to x$ along `Filter.atTop` if and only if for every neighborhood $U$ of $x$
some tail of $s$ lies in $\overline{U}$. -/
theorem tendsto_omegaOne_nhds_iff_nhds_closure {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X} {x : X} :
    Filter.Tendsto s Filter.atTop (nhds x) ↔
      ∀ U ∈ nhds x, ∃ α : (Ordinal.omega 1 : Ordinal.{v}).ToType, ∀ β, α ≤ β → s β ∈ closure U := by
  rw [tendsto_omegaOne_nhds_iff_nhds]
  refine ⟨fun h U hU ↦ ?_, fun h W hW ↦ ?_⟩
  · obtain ⟨α, hα⟩ := h U hU
    exact ⟨α, fun β hβ ↦ subset_closure (hα β hβ)⟩
  · obtain ⟨F, ⟨hF_nhds, hF_cl⟩, hFW⟩ := (closed_nhds_basis x).mem_iff.mp hW
    obtain ⟨α, hα⟩ := h F hF_nhds
    exact ⟨α, fun β hβ ↦ hFW (hF_cl.closure_eq ▸ hα β hβ)⟩

/-- Regularity criterion for $\omega_1$-sequence convergence via open-neighborhood closures: in a
regular space, $s \to x$ along `Filter.atTop` if and only if for every open neighborhood $U$ of $x$
some tail of $s$ lies in $\overline{U}$. -/
theorem tendsto_omegaOne_nhds_iff_closure {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X} {x : X} :
    Filter.Tendsto s Filter.atTop (nhds x) ↔
      ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ α : (Ordinal.omega 1 : Ordinal.{v}).ToType, ∀ β, α ≤ β → s β ∈ closure U := by
  rw [tendsto_omegaOne_nhds_iff_nhds_closure]
  refine ⟨fun h U hUo hxU ↦ h U (hUo.mem_nhds hxU), fun h W hW ↦ ?_⟩
  obtain ⟨U, hUW, hUo, hxU⟩ := mem_nhds_iff.mp hW
  obtain ⟨α, hα⟩ := h U hUo hxU
  exact ⟨α, fun β hβ ↦ closure_mono hUW (hα β hβ)⟩

/-- In a Hausdorff space, the intersection of all tail closures $\overline{s([\alpha, \omega_1))}$
of an $\omega_1$-sequence converging to $x$ equals $\{x\}$. -/
theorem iInter_closure_Ici_eq_singleton_of_tendsto_omegaOne {X : Type*} [TopologicalSpace X]
    [T2Space X] {s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X} {x : X}
    (hs : Filter.Tendsto s Filter.atTop (nhds x)) :
    (⋂ α : (Ordinal.omega 1 : Ordinal.{v}).ToType, closure (s '' Set.Ici α)) = {x} := by
  ext y
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy α ↦ ?_⟩
  · by_contra hne
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation (Ne.symm hne)
    obtain ⟨α, hα⟩ := (tendsto_omegaOne_nhds_iff.mp hs) U hUo hxU
    obtain ⟨z, hzV, ⟨β, hβα, rfl⟩⟩ := mem_closure_iff.mp (hy α) V hVo hyV
    exact Set.disjoint_left.mp hdisj (hα β hβα) hzV
  · subst hy
    rw [mem_closure_iff]
    intro U hUo hxU
    obtain ⟨β, hβ⟩ := (tendsto_omegaOne_nhds_iff.mp hs) U hUo hxU
    exact ⟨s (max α β), hβ (max α β) (le_max_right α β), max α β, le_max_left α β, rfl⟩

end FreeSequenceAndConvergence

section OmegaOneFree

open Filter Ordinal Set Topology

universe v u

/-- A topological space $X$ is *$\omega_1$-free* if it contains no injective converging
$\omega_1$-sequence $s : [0, \omega_1) \to X$. -/
def IsOmegaOneFree (X : Type u) [TopologicalSpace X] : Prop :=
  ¬ ∃ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType → X) (x : X),
    Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds x)

lemma isOmegaOneFree_def (X : Type u) [TopologicalSpace X] :
    IsOmegaOneFree X = ¬ ∃ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType → X) (x : X),
      Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds x) := by
  rfl

@[simp, grind =]
lemma isOmegaOneFree_iff {X : Type u} [TopologicalSpace X] :
    IsOmegaOneFree X ↔ ¬ ∃ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType → X) (x : X),
      Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds x) := by
  rfl

/-- Universe-polymorphic characterization of `TopologicalSpace.IsOmegaOneFree` along
`(Ordinal.omega 1 : Ordinal.{v}).ToType` in any universe `v`. -/
theorem isOmegaOneFree_iff_univ {X : Type u} [TopologicalSpace X] :
    IsOmegaOneFree X ↔ ¬ ∃ (s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X) (x : X),
      Function.Injective s ∧ Filter.Tendsto s Filter.atTop (nhds x) := by
  rw [isOmegaOneFree_iff]
  let e := omegaOneToTypeOrderIso.{u, v}
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨s, x, hinj, hlim⟩
    exact ⟨s ∘ e.symm, x, hinj.comp e.symm.injective,
      hlim.comp (tendsto_atTop_of_strictMono_omegaOneToType e.symm.strictMono)⟩
  · rintro ⟨s, x, hinj, hlim⟩
    exact ⟨s ∘ e, x, hinj.comp e.injective,
      hlim.comp (tendsto_atTop_of_strictMono_omegaOneToType e.strictMono)⟩

/-- In an $\omega_1$-free space, no converging $\omega_1$-sequence (in any universe `v`) is
injective. -/
theorem IsOmegaOneFree.not_injective_of_tendsto {X : Type u} [TopologicalSpace X]
    (hX : IsOmegaOneFree X) {s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X} {x : X}
    (hs : Filter.Tendsto s Filter.atTop (nhds x)) : ¬ Function.Injective s :=
  fun hinj ↦ (isOmegaOneFree_iff_univ.{v, u}.mp hX) ⟨s, x, hinj, hs⟩

end OmegaOneFree

end TopologicalSpace

namespace Topology

/-- `TopologicalSpace.IsOmegaOneFree` pulls back along topological embeddings. -/
theorem IsEmbedding.isOmegaOneFree {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f)
    (hY : TopologicalSpace.IsOmegaOneFree Y) : TopologicalSpace.IsOmegaOneFree X := by
  rw [TopologicalSpace.isOmegaOneFree_iff]
  rintro ⟨s, x, hinj, hlim⟩
  exact hY.not_injective_of_tendsto (hf.continuous.tendsto x |>.comp hlim) (hf.injective.comp hinj)

end Topology

namespace Homeomorph

/-- Homeomorphic topological spaces simultaneously satisfy or fail
`TopologicalSpace.IsOmegaOneFree`. -/
theorem isOmegaOneFree_iff {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsOmegaOneFree X ↔ TopologicalSpace.IsOmegaOneFree Y :=
  ⟨e.symm.isEmbedding.isOmegaOneFree, e.isEmbedding.isOmegaOneFree⟩

end Homeomorph

namespace TopologicalSpace

section OmegaOneFreeContinued

open Filter Ordinal Set Topology

universe v u

/-- Every subspace of an $\omega_1$-free topological space is $\omega_1$-free. -/
theorem isOmegaOneFree_subtype {X : Type*} [TopologicalSpace X] (hX : IsOmegaOneFree X)
    (S : Set X) : IsOmegaOneFree S :=
  IsEmbedding.subtypeVal.isOmegaOneFree hX

/-- In a $T_1$ space, any $\omega_1$-sequence converging to $x$ that is not eventually equal to $x$
admits a strictly monotone index map $\varphi$ such that $s \circ \varphi$ is injective, avoids $x$,
and converges to $x$. -/
theorem exists_strictMono_injective_tendsto_omegaOne {X : Type*} [TopologicalSpace X] [T1Space X]
    {s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X} {x : X}
    (hs : Filter.Tendsto s Filter.atTop (nhds x))
    (hne : ¬ ∃ α : (Ordinal.omega 1 : Ordinal.{v}).ToType, ∀ β, α ≤ β → s β = x) :
    ∃ φ : (Ordinal.omega 1 : Ordinal.{v}).ToType → (Ordinal.omega 1 : Ordinal.{v}).ToType,
      StrictMono φ ∧ Function.Injective (s ∘ φ) ∧ (∀ α, s (φ α) ≠ x) ∧
        Filter.Tendsto (s ∘ φ) Filter.atTop (nhds x) := by
  let Ω := (Ordinal.omega 1 : Ordinal.{v}).ToType
  push Not at hne
  have hfib_cnt : ∀ y : X, y ≠ x → {β : Ω | s β = y}.Countable := fun y hy ↦ by
    obtain ⟨γ, hγ⟩ := (tendsto_omegaOne_nhds_iff.mp hs) ({y}ᶜ)
      isClosed_singleton.isOpen_compl hy.symm
    refine countable_iff_bddAbove_omegaOneToType.mpr ⟨γ, fun β hβ ↦ ?_⟩
    by_contra hlt
    exact hγ β (le_of_not_ge hlt) hβ
  let Valid := {α : Ω // s α ≠ x}
  have hex : ∀ (ξ : Ω) (ih : ∀ η : Ω, η < ξ → Valid),
      ∃ v : Valid, ∀ (η : Ω) (hη : η < ξ),
        (ih η hη).val < v.val ∧ s v.val ≠ s (ih η hη).val := fun ξ ih ↦ by
    have : Countable {η : Ω // η < ξ} := (countable_Iio_omegaOneToType ξ).to_subtype
    have hcnt : ((Set.range fun p : {η : Ω // η < ξ} ↦ (ih p.val p.property).val) ∪
        ⋃ p : {η : Ω // η < ξ}, {β : Ω | s β = s (ih p.val p.property).val}).Countable :=
      (Set.countable_range _).union (Set.countable_iUnion fun p ↦ hfib_cnt _
          (ih p.val p.property).property)
    obtain ⟨γ, hγ⟩ := exists_gt_of_countable_omegaOneToType hcnt
    obtain ⟨β, hγβ, hsβ⟩ := hne γ
    refine ⟨⟨β, hsβ⟩, fun η hη ↦ ⟨(hγ _ (Or.inl ⟨⟨η, hη⟩, rfl⟩)).trans_le hγβ, fun heq ↦
      not_lt_of_ge hγβ (hγ β (Or.inr (Set.mem_iUnion.mpr ⟨⟨η, hη⟩, heq⟩)))⟩⟩
  let step : ∀ (ξ : Ω), (∀ η : Ω, η < ξ → Valid) → Valid := fun ξ ih ↦ (hex ξ ih).choose
  let seq : Ω → Valid := WellFounded.fix wellFounded_lt step
  have hseq : ∀ ξ : Ω, ∀ η : Ω, η < ξ →
      (seq η).val < (seq ξ).val ∧ s (seq ξ).val ≠ s (seq η).val := fun ξ ↦ by
    have hfix : seq ξ = step ξ (fun η _ ↦ seq η) := WellFounded.fix_eq wellFounded_lt step ξ
    have hspec := (hex ξ (fun η _ ↦ seq η)).choose_spec
    dsimp only [step] at hfix
    rw [← hfix] at hspec
    exact hspec
  let φ : Ω → Ω := fun ξ ↦ (seq ξ).val
  have hφ_mono : StrictMono φ := fun η ξ h ↦ (hseq ξ η h).1
  have hinj : Function.Injective (s ∘ φ) := fun η ξ hEq ↦ by
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact (hseq ξ η hlt).2 hEq.symm
    · exact (hseq η ξ hgt).2 hEq
  exact ⟨φ, hφ_mono, hinj, fun ξ ↦ (seq ξ).property,
    hs.comp (tendsto_atTop_of_strictMono_omegaOneToType hφ_mono)⟩

/-- In a $T_1$ space, `TopologicalSpace.IsOmegaOneFree X` holds if and only if every converging
$\omega_1$-sequence $s \to x$ is eventually equal to $x$. -/
theorem isOmegaOneFree_iff_eventually_eq (X : Type u) [TopologicalSpace X] [T1Space X] :
    IsOmegaOneFree X ↔
      ∀ (s : (Ordinal.omega 1 : Ordinal.{u}).ToType → X) (x : X),
        Filter.Tendsto s Filter.atTop (nhds x) →
          ∃ α : (Ordinal.omega 1 : Ordinal.{u}).ToType, ∀ β, α ≤ β → s β = x := by
  rw [isOmegaOneFree_iff]
  refine ⟨fun hfree s x hs ↦ ?_, fun hev ⟨s, x, hinj, hs⟩ ↦ ?_⟩
  · by_contra hne
    obtain ⟨φ, -, hinj, -, hlim⟩ := exists_strictMono_injective_tendsto_omegaOne hs hne
    exact hfree ⟨s ∘ φ, x, hinj, hlim⟩
  · obtain ⟨α, hα⟩ := hev s x hs
    exact (lt_omegaOneSucc α).ne (hinj ((hα α le_rfl).trans
      (hα (omegaOneSucc α) (lt_omegaOneSucc α).le).symm))

/-- In a $T_1$ space, every $\omega_1$-sequence converging to a point $x$ with countably generated
neighborhood filter is eventually equal to $x$. -/
theorem eventually_eq_of_tendsto_omegaOne_of_isCountablyGenerated {X : Type*}
    [TopologicalSpace X] [T1Space X] {s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X} {x : X}
    (hcg : (nhds x).IsCountablyGenerated) (hs : Filter.Tendsto s Filter.atTop (nhds x)) :
    ∃ α : (Ordinal.omega 1 : Ordinal.{v}).ToType, ∀ β, α ≤ β → s β = x := by
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (nhds x)
  choose α hα using fun n : ℕ ↦ (tendsto_omegaOne_nhds_iff_nhds.mp hs) (B n) (hB.mem n)
  obtain ⟨γ, hγ⟩ := exists_gt_of_countable_omegaOneToType (Set.countable_range α)
  refine ⟨γ, fun β hγβ ↦ ?_⟩
  by_contra hne
  obtain ⟨n, -, hn⟩ := hB.toHasBasis.mem_iff.mp
    (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne))
  exact hn (hα n β ((hγ (α n) ⟨n, rfl⟩).le.trans hγβ)) rfl

/-- In a $T_1$ space, no injective $\omega_1$-sequence converges to a point with countably
generated neighborhood filter. -/
theorem not_injective_of_tendsto_omegaOne_of_isCountablyGenerated {X : Type*}
    [TopologicalSpace X] [T1Space X] {s : (Ordinal.omega 1 : Ordinal.{v}).ToType → X} {x : X}
    (hcg : (nhds x).IsCountablyGenerated) (hs : Filter.Tendsto s Filter.atTop (nhds x)) :
    ¬ Function.Injective s := fun hinj ↦ by
  obtain ⟨α, hα⟩ := eventually_eq_of_tendsto_omegaOne_of_isCountablyGenerated hcg hs
  exact (lt_omegaOneSucc α).ne (hinj ((hα α le_rfl).trans
    (hα (omegaOneSucc α) (lt_omegaOneSucc α).le).symm))

/-- Every first-countable $T_1$ topological space is $\omega_1$-free. -/
theorem IsOmegaOneFree.of_firstCountableTopology (X : Type u) [TopologicalSpace X]
    [FirstCountableTopology X] [T1Space X] : IsOmegaOneFree X := by
  rw [isOmegaOneFree_iff]
  rintro ⟨s, x, hinj, hs⟩
  exact not_injective_of_tendsto_omegaOne_of_isCountablyGenerated
    (FirstCountableTopology.nhds_generated_countable x) hs hinj

/-- Non-vacuity witness: $\mathbb{R}$ is $\omega_1$-free. -/
theorem isOmegaOneFree_real : IsOmegaOneFree ℝ :=
  IsOmegaOneFree.of_firstCountableTopology ℝ

private lemma isOpen_Iio_omegaOneToType (β : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    IsOpen (Set.Iio β) := by
  let hhomeo : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃ₜ
      (Ordinal.omega 1 : Ordinal.{u}).ToType := Shrink.homeomorph _
  have hpre : hhomeo ⁻¹' Set.Iio β = Set.Iio (Ordinal.ToType.toOrd β) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio]
    have hEq : hhomeo x = Ordinal.ToType.mk x := rfl
    rw [hEq, ← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
  rw [← hhomeo.isOpen_preimage, hpre]
  exact isOpen_Iio.preimage continuous_subtypeVal

private lemma bddAbove_of_isCompact_omegaOneToType
    {K : Set (Ordinal.omega 1 : Ordinal.{u}).ToType} (hK : IsCompact K) :
    BddAbove K := by
  by_contra hnbdd
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover _ isOpen_Iio_omegaOneToType
    fun α _ ↦ Set.mem_iUnion.mpr ⟨omegaOneSucc α, lt_omegaOneSucc α⟩
  obtain ⟨β₀, hβ₀⟩ := exists_gt_of_countable_omegaOneToType F.finite_toSet.countable
  obtain ⟨x, hxK, hβ₀x⟩ := not_bddAbove_iff.mp hnbdd β₀
  obtain ⟨β, hβF, hxβ⟩ := Set.mem_iUnion₂.mp (hF hxK)
  exact not_lt_of_ge hβ₀x.le (hxβ.trans (hβ₀ β hβF))

private lemma tendsto_coe_onePoint_omegaOne :
    Filter.Tendsto
      (fun α : (Ordinal.omega 1 : Ordinal.{u}).ToType ↦
        (α : OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType))
      Filter.atTop (nhds OnePoint.infty) := by
  rw [tendsto_omegaOne_nhds_iff]
  intro U hUo hinf
  obtain ⟨β, hβ⟩ := bddAbove_of_isCompact_omegaOneToType
    ((OnePoint.isOpen_iff_of_mem' hinf).mp hUo).1
  refine ⟨omegaOneSucc β, fun γ hγ ↦ ?_⟩
  by_contra hnot
  exact not_lt_of_ge (hβ hnot) (omegaOneSucc_le_iff.mp hγ)

/-- Non-tautology witness: the Alexandroff one-point compactification
`OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType` (equipped with the order topology on $\omega_1$)
is not $\omega_1$-free. -/
theorem not_isOmegaOneFree_onePoint_omegaOne :
    ¬ IsOmegaOneFree (OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType) := by
  rw [isOmegaOneFree_iff]
  push Not
  exact ⟨fun α ↦ (α : OnePoint (Ordinal.omega 1 : Ordinal.{u}).ToType),
    OnePoint.infty, OnePoint.coe_injective, tendsto_coe_onePoint_omegaOne⟩

end OmegaOneFreeContinued

section InitialOmegaOneCompact

open Cardinal Filter Ordinal Set Topology

universe u v

/-- A topological space $X$ is *initially $\omega_1$-compact* if every open cover $\mathcal{U}$
of $X$ with $\#\mathcal{U} \le \aleph_1$ admits a finite subcover. -/
def IsInitiallyOmegaOneCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ → #𝒰 ≤ Cardinal.aleph 1 →
    ∃ ℱ : Finset (Set X), (ℱ : Set (Set X)) ⊆ 𝒰 ∧ ⋃ U ∈ ℱ, U = Set.univ

lemma isInitiallyOmegaOneCompact_def (X : Type u) [TopologicalSpace X] :
    IsInitiallyOmegaOneCompact X =
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ → #𝒰 ≤ Cardinal.aleph 1 →
        ∃ ℱ : Finset (Set X), (ℱ : Set (Set X)) ⊆ 𝒰 ∧ ⋃ U ∈ ℱ, U = Set.univ := by
  rfl

@[simp, grind =]
lemma isInitiallyOmegaOneCompact_iff {X : Type u} [TopologicalSpace X] :
    IsInitiallyOmegaOneCompact X ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ → #𝒰 ≤ Cardinal.aleph 1 →
        ∃ ℱ : Finset (Set X), (ℱ : Set (Set X)) ⊆ 𝒰 ∧ ⋃ U ∈ ℱ, U = Set.univ := by
  rfl

/-- Characterization of `TopologicalSpace.IsInitiallyOmegaOneCompact` using `Set.IsOpenCover`. -/
theorem isInitiallyOmegaOneCompact_iff_isOpenCover {X : Type u} [TopologicalSpace X] :
    IsInitiallyOmegaOneCompact X ↔
      ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 → #𝒰 ≤ Cardinal.aleph 1 →
        ∃ ℱ : Finset (Set X), (ℱ : Set (Set X)) ⊆ 𝒰 ∧ ⋃ U ∈ ℱ, U = Set.univ := by
  rw [isInitiallyOmegaOneCompact_iff]
  exact ⟨fun h 𝒰 h𝒰 ↦ h 𝒰 h𝒰.1 h𝒰.2, fun h 𝒰 ho huniv ↦ h 𝒰 ⟨ho, huniv⟩⟩

/-- Indexed characterization of `TopologicalSpace.IsInitiallyOmegaOneCompact`: a space $X$ is
initially $\omega_1$-compact if and only if every open cover indexed by
`(Ordinal.omega 1 : Ordinal.{v}).ToType` has a finite subcover. -/
theorem isInitiallyOmegaOneCompact_iff_omegaOne {X : Type u} [TopologicalSpace X] :
    IsInitiallyOmegaOneCompact X ↔
      ∀ U : (Ordinal.omega 1 : Ordinal.{v}).ToType → Set X,
        (∀ α, IsOpen (U α)) → (⋃ α, U α) = Set.univ →
          ∃ F : Finset (Ordinal.omega 1 : Ordinal.{v}).ToType, (⋃ α ∈ F, U α) = Set.univ := by
  classical
  rw [isInitiallyOmegaOneCompact_iff]
  refine ⟨fun h U hUo hUcov ↦ ?_, fun h 𝒰 h𝒰o h𝒰cov h𝒰card ↦ ?_⟩
  · have hcard : #(Set.range U) ≤ Cardinal.aleph 1 := by
      have h1 : Cardinal.lift.{v} #(Set.range U) ≤
          Cardinal.lift.{u} #(Ordinal.omega 1 : Ordinal.{v}).ToType :=
        Cardinal.mk_range_le_lift (f := U)
      rw [mk_omegaOneToType, Cardinal.lift_aleph, Ordinal.lift_one] at h1
      have h2 : Cardinal.lift.{v} #(Set.range U) ≤
          Cardinal.lift.{v} (Cardinal.aleph 1 : Cardinal.{u}) := by
        simpa only [Cardinal.lift_aleph, Ordinal.lift_one] using h1
      exact Cardinal.lift_le.mp h2
    obtain ⟨ℱ, hℱsub, hℱcov⟩ := h (Set.range U) (by rintro _ ⟨α, rfl⟩; exact hUo α)
      (by rw [Set.sUnion_range]; exact hUcov) hcard
    choose idx hidx using fun V (hV : V ∈ ℱ) ↦ hℱsub hV
    refine ⟨ℱ.attach.image (fun p ↦ idx p.val p.property), ?_⟩
    ext x
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists]
    obtain ⟨V, hVℱ, hxV⟩ := Set.mem_iUnion₂.mp (hℱcov.symm ▸ Set.mem_univ x)
    exact ⟨idx V hVℱ, ⟨V, hVℱ, rfl⟩, (hidx V hVℱ).symm ▸ hxV⟩
  · rcases 𝒰.eq_empty_or_nonempty with rfl | ⟨U₀, hU₀⟩
    · exact ⟨∅, by simp, by simpa using h𝒰cov⟩
    · have hinj : Nonempty (𝒰 ↪ (Ordinal.omega 1 : Ordinal.{v}).ToType) := by
        rw [← Cardinal.lift_mk_le', mk_omegaOneToType]
        have h1 : Cardinal.lift.{v} #𝒰 ≤ Cardinal.lift.{v} (Cardinal.aleph 1 : Cardinal.{u}) :=
          Cardinal.lift_le.mpr h𝒰card
        simpa only [Cardinal.lift_aleph, Ordinal.lift_one] using h1
      obtain ⟨ι⟩ := hinj
      let g : (Ordinal.omega 1 : Ordinal.{v}).ToType → Set X := fun α ↦
        if hα : ∃ V : 𝒰, ι V = α then hα.choose.val else U₀
      have hg_mem : ∀ α, g α ∈ 𝒰 := fun α ↦ by
        dsimp only [g]; split_ifs with hα
        · exact hα.choose.property
        · exact hU₀
      have hg_cov : (⋃ α, g α) = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
        obtain ⟨V, hV𝒰, hxV⟩ := Set.mem_sUnion.mp (h𝒰cov.symm ▸ Set.mem_univ x)
        refine ⟨ι ⟨V, hV𝒰⟩, ?_⟩
        have hex : ∃ W : 𝒰, ι W = ι ⟨V, hV𝒰⟩ := ⟨⟨V, hV𝒰⟩, rfl⟩
        have hch : hex.choose = ⟨V, hV𝒰⟩ := ι.injective hex.choose_spec
        dsimp only [g]
        rw [dite_eq_left_of_eq_true (eq_true hex), hch]
        exact hxV
      obtain ⟨F, hF⟩ := h g (fun α ↦ h𝒰o _ (hg_mem α)) hg_cov
      refine ⟨F.image g, fun V hV ↦ ?_, ?_⟩
      · obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hV
        exact hg_mem α
      · ext x
        simp only [Set.mem_univ, iff_true, Set.mem_iUnion, Finset.mem_image]
        obtain ⟨α, hαF, hx⟩ := Set.mem_iUnion₂.mp (hF.symm ▸ Set.mem_univ x)
        exact ⟨g α, ⟨α, hαF, rfl⟩, hx⟩

/-- Every initially $\omega_1$-compact topological space is countably compact. -/
theorem IsInitiallyOmegaOneCompact.countablyCompactSpace {X : Type u} [TopologicalSpace X]
    (hX : IsInitiallyOmegaOneCompact X) : CountablyCompactSpace X := by
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_countable_open_cover]
  intro U hUo hUcov
  classical
  have hcard : #(Set.range U) ≤ Cardinal.aleph 1 :=
    (Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range U)).trans
      (Cardinal.aleph0_le_aleph 1)
  obtain ⟨ℱ, hℱsub, hℱcov⟩ := hX (Set.range U) (by rintro _ ⟨n, rfl⟩; exact hUo n)
    (by rw [Set.sUnion_range]; exact Set.univ_subset_iff.mp hUcov) hcard
  choose idx hidx using fun V (hV : V ∈ ℱ) ↦ hℱsub hV
  refine ⟨ℱ.attach.image (fun p ↦ idx p.val p.property), fun x _ ↦ ?_⟩
  obtain ⟨V, hVℱ, hxV⟩ := Set.mem_iUnion₂.mp (hℱcov.symm ▸ Set.mem_univ x)
  exact Set.mem_iUnion₂.mpr ⟨idx V hVℱ, Finset.mem_image.mpr ⟨⟨V, hVℱ⟩, Finset.mem_attach _ _, rfl⟩,
    (hidx V hVℱ).symm ▸ hxV⟩

/-- In an initially $\omega_1$-compact space, any antitone $\omega_1$-sequence of nonempty closed
subsets has nonempty intersection. -/
theorem IsInitiallyOmegaOneCompact.nonempty_iInter_of_antitone_isClosed {X : Type u}
    [TopologicalSpace X] (hX : IsInitiallyOmegaOneCompact X)
    {F : (Ordinal.omega 1 : Ordinal.{v}).ToType → Set X}
    (hFcl : ∀ α, IsClosed (F α)) (hFanti : Antitone F) (hFne : ∀ α, (F α).Nonempty) :
    (⋂ α, F α).Nonempty := by
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  have hcov : (⋃ α, (F α)ᶜ) = Set.univ := by
    rw [← Set.compl_iInter, hEmpty, Set.compl_empty]
  obtain ⟨G, hG⟩ := (isInitiallyOmegaOneCompact_iff_omegaOne.{u, v}.mp hX)
    (fun α ↦ (F α)ᶜ) (fun α ↦ (hFcl α).isOpen_compl) hcov
  obtain ⟨β, hβ⟩ := exists_gt_of_countable_omegaOneToType G.finite_toSet.countable
  obtain ⟨x, hxF⟩ := hFne β
  obtain ⟨α, hαG, hx⟩ := Set.mem_iUnion₂.mp (hG.symm ▸ Set.mem_univ x)
  exact hx (hFanti (hβ α hαG).le hxF)

/-- In an initially $\omega_1$-compact space, every $\omega_1$-sequence $y : \omega_1 \to X$ has a
complete accumulation point $z \in X$ in the sense that every open neighborhood of $z$ contains
$y_\alpha$ for uncountably many $\alpha$. -/
theorem IsInitiallyOmegaOneCompact.exists_uncountable_nhds_omegaOne {X : Type u}
    [TopologicalSpace X] (hX : IsInitiallyOmegaOneCompact X)
    (y : (Ordinal.omega 1 : Ordinal.{v}).ToType → X) :
    ∃ z : X, ∀ U : Set X, IsOpen U → z ∈ U →
      ¬ {α : (Ordinal.omega 1 : Ordinal.{v}).ToType | y α ∈ U}.Countable := by
  have hanti : Antitone (fun α : (Ordinal.omega 1 : Ordinal.{v}).ToType ↦
      closure (y '' Set.Ici α)) := fun α β hαβ ↦
    closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr hαβ))
  have hne : ∀ α : (Ordinal.omega 1 : Ordinal.{v}).ToType,
      (closure (y '' Set.Ici α)).Nonempty := fun α ↦
    ⟨y α, subset_closure ⟨α, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  obtain ⟨z, hz⟩ := hX.nonempty_iInter_of_antitone_isClosed (fun _ ↦ isClosed_closure) hanti hne
  refine ⟨z, fun U hUo hzU hcnt ↦ ?_⟩
  obtain ⟨α, hα⟩ := exists_gt_of_countable_omegaOneToType hcnt
  obtain ⟨w, hwU, ⟨β, hβα, rfl⟩⟩ := mem_closure_iff.mp (Set.mem_iInter.mp hz α) U hUo hzU
  exact not_lt_of_ge hβα (hα β hwU)

/-- In a regular space $X$, if $Y \subseteq X$ is dense and $y \in Y$ has a countably generated
subspace neighborhood filter in $Y$, then $y$ also has a countably generated neighborhood filter
in $X$. -/
theorem isCountablyGenerated_nhds_of_dense_subtype {X : Type*} [TopologicalSpace X]
    [RegularSpace X] {Y : Set X} (hY : Dense Y) {y : Y}
    (hcg : (nhds y).IsCountablyGenerated) :
    (nhds (y : X)).IsCountablyGenerated := by
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (nhds y)
  have hopen_ex : ∀ n : ℕ, ∃ U : Set X, IsOpen U ∧ (y : X) ∈ U ∧
      (Subtype.val : Y → X) ⁻¹' U ⊆ B n := fun n ↦ by
    have hmem : B n ∈ nhds y := hB.mem n
    rw [nhds_induced] at hmem
    obtain ⟨W, hW_nhds, hWB⟩ := Filter.mem_comap.mp hmem
    obtain ⟨U, hUW, hUo, hyU⟩ := mem_nhds_iff.mp hW_nhds
    exact ⟨U, hUo, hyU, (Set.preimage_mono hUW).trans hWB⟩
  choose U hUo hyU hUB using hopen_ex
  have hbasis : (nhds (y : X)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ closure (U n)) := by
    refine ⟨fun W ↦ ⟨fun hW ↦ ?_, fun ⟨n, _, hn⟩ ↦
      Filter.mem_of_superset ((hUo n).mem_nhds (hyU n)) (subset_closure.trans hn)⟩⟩
    obtain ⟨F, ⟨hF_nhds, hF_cl⟩, hFW⟩ := (closed_nhds_basis (y : X)).mem_iff.mp hW
    have hpre : (Subtype.val : Y → X) ⁻¹' F ∈ nhds y := by
      rw [nhds_induced]
      exact Filter.mem_comap.mpr ⟨F, hF_nhds, subset_rfl⟩
    obtain ⟨n, -, hn⟩ := hB.toHasBasis.mem_iff.mp hpre
    have hcl_sub : closure (U n) ⊆ closure (U n ∩ Y) := fun z hz ↦ by
      rw [mem_closure_iff] at hz ⊢
      intro V hVo hzV
      obtain ⟨w, hwV, hwU⟩ := hz V hVo hzV
      obtain ⟨q, ⟨hqV, hqU⟩, hqY⟩ := hY.inter_open_nonempty (V ∩ U n) (hVo.inter (hUo n))
        ⟨w, hwV, hwU⟩
      exact ⟨q, hqV, hqU, hqY⟩
    have hUsub : U n ∩ Y ⊆ F := fun z ⟨hzU, hzY⟩ ↦
      hn (hUB n (show (⟨z, hzY⟩ : Y) ∈ (Subtype.val : Y → X) ⁻¹' U n from hzU))
    exact ⟨n, trivial, (hcl_sub.trans (closure_minimal hUsub hF_cl)).trans hFW⟩
  exact hbasis.isCountablyGenerated

end InitialOmegaOneCompact

section ClosedSeparableAndSequentialCard

open Cardinal Filter Ordinal Set Topology

universe u

private lemma exists_closed_nhds_shrink {X : Type*} [TopologicalSpace X]
    [RegularSpace X] {x : X} {U : ℕ → Set X} (hUo : ∀ n, IsOpen (U n)) (hxU : ∀ n, x ∈ U n) :
    ∃ W : ℕ → Set X, (∀ n, IsOpen (W n)) ∧ (∀ n, x ∈ W n) ∧ (∀ n, closure (W n) ⊆ U n) := by
  have hstep : ∀ n : ℕ, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U n := fun n ↦ by
    obtain ⟨F, ⟨hF_nhds, hF_cl⟩, hFU⟩ :=
      (closed_nhds_basis x).mem_iff.mp ((hUo n).mem_nhds (hxU n))
    obtain ⟨V, hVF, hVo, hxV⟩ := mem_nhds_iff.mp hF_nhds
    exact ⟨V, hVo, hxV, (closure_minimal hVF hF_cl).trans hFU⟩
  choose W hWo hxW hWcl using hstep
  exact ⟨W, hWo, hxW, hWcl⟩

/-- In a compact Hausdorff space, a point $x$ has a countably generated neighborhood filter if and
only if $\{x\}$ is a countable intersection of open sets (countable character equals countable
pseudocharacter). -/
theorem isCountablyGenerated_nhds_iff_exists_isOpen_iInter_eq_singleton {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {x : X} :
    (nhds x).IsCountablyGenerated ↔
      ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (⋂ n, U n) = {x} := by
  refine ⟨fun hcg ↦ ?_, fun ⟨U, hUo, hUeq⟩ ↦ ?_⟩
  · obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (nhds x)
    have hex : ∀ n : ℕ, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ B n := fun n ↦ by
      obtain ⟨V, hVB, hVo, hxV⟩ := mem_nhds_iff.mp (hB.mem n)
      exact ⟨V, hVo, hxV, hVB⟩
    choose V hVo hxV hVB using hex
    refine ⟨V, hVo, ?_⟩
    ext y
    rw [Set.mem_iInter, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy n ↦ hy ▸ hxV n⟩
    by_contra hne
    obtain ⟨n, -, hn⟩ := hB.toHasBasis.mem_iff.mp
      (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne))
    exact hn (hVB n (hy n)) rfl
  · have hxU : ∀ n, x ∈ U n := fun n ↦ Set.mem_iInter.mp (hUeq.symm ▸ Set.mem_singleton x) n
    obtain ⟨V, hVo, hxV, hVcl⟩ := exists_closed_nhds_shrink hUo hxU
    let W : ℕ → Set X := fun n ↦ ⋂ k ∈ Finset.range (n + 1), V k
    have hWo : ∀ n, IsOpen (W n) := fun n ↦ isOpen_biInter_finset fun k _ ↦ hVo k
    have hxW : ∀ n, x ∈ W n := fun n ↦ Set.mem_iInter₂.mpr fun k _ ↦ hxV k
    have hWanti : Antitone W := fun m n hmn z hz ↦
      Set.mem_iInter₂.mpr fun k hk ↦ Set.mem_iInter₂.mp hz k
        (Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.add_le_add_right hmn 1)))
    have hWcl_inter : (⋂ n, closure (W n)) = {x} := by
      ext y
      rw [Set.mem_iInter, Set.mem_singleton_iff]
      refine ⟨fun hy ↦ ?_, fun hy n ↦ hy ▸ subset_closure (hxW n)⟩
      have hyU : y ∈ ⋂ n, U n := Set.mem_iInter.mpr fun n ↦ by
        have hsub : W n ⊆ V n := fun z hz ↦
          Set.mem_iInter₂.mp hz n (Finset.mem_range.mpr (Nat.lt_succ_self n))
        exact hVcl n (closure_mono hsub (hy n))
      exact Set.mem_singleton_iff.mp (hUeq ▸ hyU)
    have hbasis : (nhds x).HasBasis (fun _ : ℕ ↦ True) W := by
      refine ⟨fun N ↦ ⟨fun hN ↦ ?_, fun ⟨n, _, hn⟩ ↦
        Filter.mem_of_superset ((hWo n).mem_nhds (hxW n)) hn⟩⟩
      obtain ⟨G, hGN, hGo, hxG⟩ := mem_nhds_iff.mp hN
      by_contra hnot
      push Not at hnot
      have hne : ∀ n, (closure (W n) ∩ Gᶜ).Nonempty := fun n ↦ by
        obtain ⟨y, hyW, hyN⟩ := Set.not_subset.mp (hnot n trivial)
        exact ⟨y, subset_closure hyW, fun hyG ↦ hyN (hGN hyG)⟩
      have hdir : Directed (· ⊇ ·) (fun n : ℕ ↦ closure (W n) ∩ Gᶜ) := fun m n ↦
        ⟨max m n, Set.inter_subset_inter_left _ (closure_mono (hWanti (le_max_left m n))),
          Set.inter_subset_inter_left _ (closure_mono (hWanti (le_max_right m n)))⟩
      obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun n ↦ closure (W n) ∩ Gᶜ) hdir hne
        (fun n ↦ (isClosed_closure.inter hGo.isClosed_compl).isCompact)
        (fun n ↦ isClosed_closure.inter hGo.isClosed_compl)
      have hyx : y = x := Set.mem_singleton_iff.mp (hWcl_inter ▸ Set.mem_iInter.mpr fun n ↦
        (Set.mem_iInter.mp hy n).1)
      exact (Set.mem_iInter.mp hy 0).2 (hyx.symm ▸ hxG)
    exact hbasis.isCountablyGenerated

private lemma mk_seqClosure_le_continuum {X : Type u} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : #A ≤ Cardinal.continuum.{u}) :
    #(seqClosure A) ≤ Cardinal.continuum.{u} := by
  classical
  have hex : ∀ y : seqClosure A, ∃ f : ℕ → A,
      Filter.Tendsto (fun n ↦ (f n : X)) Filter.atTop (nhds y.val) := fun y ↦ by
    obtain ⟨u, huA, hlim⟩ := y.property
    exact ⟨fun n ↦ ⟨u n, huA n⟩, hlim⟩
  choose f hf using hex
  have hinj : Function.Injective f := fun y₁ y₂ hEq ↦ Subtype.ext
    (tendsto_nhds_unique (hEq ▸ hf y₁) (hf y₂))
  calc
    #(seqClosure A) ≤ #(ℕ → A) := Cardinal.mk_le_of_injective hinj
    _ = (#A) ^ Cardinal.aleph0.{u} := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_uzero, Cardinal.mk_nat,
        Cardinal.lift_aleph0]
    _ ≤ Cardinal.continuum.{u} ^ Cardinal.aleph0.{u} := Cardinal.power_le_power_right hA
    _ = Cardinal.continuum.{u} := Cardinal.continuum_power_aleph0

/-- Arhangel'skiĭ–Franklin sequential closure cardinality bound: in a sequential Hausdorff space
$X$, the closure of every countable subset $D \subseteq X$ has cardinality at most $\mathfrak{c}$.
-/
theorem card_closure_le_continuum_of_sequentialSpace {X : Type u} [TopologicalSpace X]
    [T2Space X] [SequentialSpace X] {D : Set X} (hD : D.Countable) :
    #(closure D) ≤ Cardinal.continuum.{u} := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let step : ∀ (α : Ω), (∀ β : Ω, β < α → Set X) → Set X := fun α ih ↦
    seqClosure (D ∪ ⋃ p : {β : Ω // β < α}, ih p.val p.property)
  let A : Ω → Set X := WellFounded.fix wellFounded_lt step
  have hA_eq : ∀ α : Ω, A α = seqClosure (D ∪ ⋃ p : {β : Ω // β < α}, A p.val) := fun α ↦
    WellFounded.fix_eq wellFounded_lt step α
  have hA_sub : ∀ α : Ω, A α ⊆ closure D := fun α ↦
    WellFounded.induction (C := fun γ : Ω ↦ A γ ⊆ closure D) wellFounded_lt α fun α ih ↦ by
      rw [hA_eq α]
      have hsub : D ∪ ⋃ p : {β : Ω // β < α}, A p.val ⊆ closure D :=
        Set.union_subset subset_closure (Set.iUnion_subset fun p ↦ ih p.val p.property)
      exact (seqClosure_subset_closure.trans (closure_mono hsub)).trans_eq closure_closure
  have hA_card : ∀ α : Ω, #(A α) ≤ Cardinal.continuum.{u} := fun α ↦
    WellFounded.induction (C := fun γ : Ω ↦ #(A γ) ≤ Cardinal.continuum.{u})
      wellFounded_lt α fun α ih ↦ by
      rw [hA_eq α]
      refine mk_seqClosure_le_continuum ?_
      have hDcard : #D ≤ Cardinal.continuum.{u} :=
        (Cardinal.le_aleph0_iff_set_countable.mpr hD).trans Cardinal.aleph0_le_continuum
      have hUcard : #(⋃ p : {β : Ω // β < α}, A p.val) ≤ Cardinal.continuum.{u} := by
        have hIio : #{β : Ω // β < α} ≤ Cardinal.aleph0.{u} :=
          Cardinal.le_aleph0_iff_set_countable.mpr (countable_Iio_omegaOneToType α)
        calc
          #(⋃ p : {β : Ω // β < α}, A p.val) ≤
              Cardinal.sum (fun p : {β : Ω // β < α} ↦ #(A p.val)) := Cardinal.mk_iUnion_le_sum_mk
          _ ≤ #{β : Ω // β < α} * Cardinal.continuum.{u} := by
            simpa only [Cardinal.sum_const, Cardinal.lift_id] using
              Cardinal.sum_le_sum (fun p : {β : Ω // β < α} ↦ #(A p.val))
                (fun _ ↦ Cardinal.continuum.{u}) fun p ↦ ih p.val p.property
          _ ≤ Cardinal.aleph0.{u} * Cardinal.continuum.{u} :=
            mul_le_mul_of_nonneg_right hIio (zero_le (a := Cardinal.continuum.{u}))
          _ = Cardinal.continuum.{u} := Cardinal.aleph0_mul_continuum
      calc
        #((D ∪ ⋃ p : {β : Ω // β < α}, A p.val : Set X)) ≤
            #D + #(⋃ p : {β : Ω // β < α}, A p.val) := Cardinal.mk_union_le _ _
        _ ≤ Cardinal.continuum.{u} + Cardinal.continuum.{u} := add_le_add hDcard hUcard
        _ = Cardinal.continuum.{u} := Cardinal.continuum_add_self
  let M : Set X := ⋃ α : Ω, A α
  have hM_seqClosed : IsSeqClosed M := by
    intro u x hu hux
    choose α hα using fun n : ℕ ↦ Set.mem_iUnion.mp (hu n)
    obtain ⟨γ, hγ⟩ := exists_gt_of_countable_omegaOneToType (Set.countable_range α)
    refine Set.mem_iUnion.mpr ⟨γ, ?_⟩
    rw [hA_eq γ]
    exact ⟨u, fun n ↦ Or.inr (Set.mem_iUnion.mpr ⟨⟨α n, hγ _ ⟨n, rfl⟩⟩, hα n⟩), hux⟩
  have hD_sub_M : D ⊆ M := by
    obtain ⟨α₀⟩ := nonempty_omegaOneToType.{u}
    exact (Set.subset_union_left.trans subset_seqClosure).trans
      ((hA_eq α₀).symm ▸ Set.subset_iUnion A α₀)
  have hcl_eq : closure D = M :=
    Set.Subset.antisymm (closure_minimal hD_sub_M hM_seqClosed.isClosed) (Set.iUnion_subset hA_sub)
  rw [hcl_eq]
  calc
    #(⋃ α : Ω, A α) ≤ Cardinal.sum (fun α : Ω ↦ #(A α)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ #Ω * Cardinal.continuum.{u} := by
      simpa only [Cardinal.sum_const, Cardinal.lift_id] using
        Cardinal.sum_le_sum (fun α : Ω ↦ #(A α)) (fun _ ↦ Cardinal.continuum.{u}) hA_card
    _ = Cardinal.aleph 1 * Cardinal.continuum.{u} := by rw [mk_omegaOneToType]
    _ ≤ Cardinal.continuum.{u} * Cardinal.continuum.{u} :=
      mul_le_mul_of_nonneg_right Cardinal.aleph_one_le_continuum
        (zero_le (a := Cardinal.continuum.{u}))
    _ = Cardinal.continuum.{u} := Cardinal.continuum_mul_self

/-- Every separable sequential Hausdorff space has cardinality at most $\mathfrak{c}$. -/
theorem card_le_continuum_of_sequentialSpace (X : Type u) [TopologicalSpace X] [T2Space X]
    [SequentialSpace X] [SeparableSpace X] :
    #X ≤ Cardinal.continuum.{u} := by
  obtain ⟨D, hDcnt, hDdense⟩ := TopologicalSpace.exists_countable_dense (α := X)
  have hle := card_closure_le_continuum_of_sequentialSpace hDcnt
  rwa [hDdense.closure_eq, Cardinal.mk_univ] at hle

end ClosedSeparableAndSequentialCard

end TopologicalSpace
