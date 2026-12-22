module

public import PaperLib.Dynamics.Minimal.Gottschalk
public import PaperLib.GroupTheory.Amenable.FixedPoint
public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.DirectedUnion
import TauCeti.GroupTheory.Amenable.Extension
import TauCeti.GroupTheory.Amenable.Finite
import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.GroupTheory.Amenable.Subgroup

/-!
# The Amenable Radical, Probability States on Compact Spaces, and Boundary Actions

This module establishes the foundations of the amenable radical and topological boundary actions
for discrete groups, proved under standard Lean axioms:

1. **The amenable radical** (`Group.amenableRadical`): the unique largest normal amenable subgroup
   of a group `G`, defined as the supremum of all normal subgroups admitting counting-measure
   Følner sets (`TauCeti.HasFoelnerSets`). By Day's lemma (`Group.hasFoelnerSets_sup_of_normal`),
   this family is upward directed, so `Group.amenableRadical G` is itself normal and amenable, and
   the quotient `G ⧸ Group.amenableRadical G` has trivial amenable radical. Concrete sharpness
   benchmarks establish `Group.amenableRadical (Multiplicative ℤ) = ⊤` and
   `Group.amenableRadical (FreeGroup (Fin 2)) ≠ ⊤` with nontrivial radical-free quotient.
2. **Continuous probability states** (`ContinuousMap.probStateSet`, `ContinuousMap.ProbState`,
   `ContinuousMap.diracState`, `ContinuousMap.ProbState.map`): the weak-$*$ compact convex space of
   normalized positive linear functionals on `C(X, ℝ)` for a compact space `X`, Dirac point
   evaluations, extreme-point and Hahn–Banach convex-hull density theorems, metrizability for
   second-countable compact Hausdorff `X`, and the dual continuous affine `G`-action.
3. **Topological boundary actions** (`MulAction.IsStronglyProximal`, `MulAction.IsBoundaryAction`):
   characterization of boundary actions as nonempty minimal strongly proximal actions, affine
   irreducibility on `probStateSet X`, and triviality of every normal amenable subgroup (in
   particular `Group.amenableRadical G`) on every compact Hausdorff `G`-boundary.

## Main declarations

- `Group.amenableRadical`, `Group.amenableRadical_def`, `Group.hasFoelnerSets_sup_of_normal`,
  `Group.instNormalAmenableRadical`, `Group.hasFoelnerSets_amenableRadical`,
  `Group.amenable_amenableRadical`, `Group.le_amenableRadical_of_normal_of_hasFoelnerSets`,
  `Group.le_amenableRadical_of_normal_of_amenable`,
  `Group.amenableRadical_eq_top_iff_hasFoelnerSets`,
  `Group.amenableRadical_eq_top_iff_amenable`, `Group.amenableRadical_quotient_eq_bot`,
  `Group.amenableRadical_multiplicative_int`, `Group.amenableRadical_freeGroup_ne_top`,
  `Group.nontrivial_quotient_amenableRadical_freeGroup`.
- `ContinuousMap.probStateSet`, `ContinuousMap.ProbState`, `ContinuousMap.isCompact_probStateSet`,
  `ContinuousMap.convex_probStateSet`, `ContinuousMap.diracState`,
  `ContinuousMap.diracState_mem_extremePoints`,
  `ContinuousMap.closure_convexHull_range_diracState`, `ContinuousMap.weakDualSMul`,
  `ContinuousMap.weakDualSMulCLM`, `ContinuousMap.ProbState.map`,
  `ContinuousMap.ProbState.eq_diracState_of_map_eq_diracState`,
  `ContinuousMap.CompactConvexProbStates`, `ContinuousMap.CompactConvexProbStates.top`.
- `MulAction.IsStronglyProximal`, `MulAction.IsBoundaryAction`,
  `MulAction.isBoundaryAction_iff_isMinimal_and_isStronglyProximal`,
  `MulAction.IsBoundaryAction.eq_probStateSet_of_isClosed_convex_invariant`,
  `MulAction.IsBoundaryAction.smul_eq_self_of_normal_of_hasFoelnerSets`,
  `MulAction.IsBoundaryAction.amenableRadical_le_ker`.

## References

* Tattwamasi Amrutam, Yair Hartman, Hanna Oppelmayer, *On the amenable subalgebras of group von
  Neumann algebras*, arXiv:2309.10494 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

/-! ### Section 1: The Amenable Radical (Day 1957) -/

namespace Group

section AmenableRadical

/-- The amenable radical of a group `G`: the supremum of all normal subgroups of `G` that have
counting-measure Følner sets (equivalently, are amenable as discrete groups). -/
def amenableRadical (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ TauCeti.HasFoelnerSets N}

/-- Definitional unfolding of `Group.amenableRadical`. -/
lemma amenableRadical_def (G : Type*) [Group G] :
    amenableRadical G = sSup {N : Subgroup G | N.Normal ∧ TauCeti.HasFoelnerSets N} := rfl

variable {G : Type*} [Group G]

/-- Day's lemma (Day 1957): if `N₁` and `N₂` are normal subgroups of `G` with Følner
sets, then `N₁ ⊔ N₂` has Følner sets. -/
theorem hasFoelnerSets_sup_of_normal {N₁ N₂ : Subgroup G} [N₁.Normal] [N₂.Normal]
    (h₁ : TauCeti.HasFoelnerSets N₁) (h₂ : TauCeti.HasFoelnerSets N₂) :
    TauCeti.HasFoelnerSets ↥(N₁ ⊔ N₂) := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : TauCeti.Amenable N₁ := TauCeti.amenable_iff_hasFoelnerSets.2 h₁
  have _ : TauCeti.Amenable N₂ := TauCeti.amenable_iff_hasFoelnerSets.2 h₂
  let M : Subgroup ↥(N₁ ⊔ N₂) := N₁.subgroupOf (N₁ ⊔ N₂)
  have hM_norm : M.Normal := Subgroup.Normal.comap inferInstance (N₁ ⊔ N₂).subtype
  have hM_amen : TauCeti.Amenable M := by
    let ψ : M →* N₁ :=
      { toFun x := ⟨x.val.val, x.property⟩
        map_one' := rfl
        map_mul' _ _ := rfl }
    have hψ : Function.Injective ψ := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : N₁ → G) hxy))
    exact TauCeti.Amenable.of_injective ψ hψ
  let φ : N₂ →* ↥(N₁ ⊔ N₂) ⧸ M :=
    (QuotientGroup.mk' M).comp (Subgroup.inclusion le_sup_right)
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective M q
    have hx' : x ∈ (N₁ : Set G) * (N₂ : Set G) := by
      rwa [← Subgroup.mul_normal N₁ N₂]
    rcases Set.mem_mul.mp hx' with ⟨a, ha, b, hb, rfl⟩
    refine ⟨⟨b, hb⟩, ?_⟩
    change QuotientGroup.mk (s := M) ⟨b, (le_sup_right : N₂ ≤ N₁ ⊔ N₂) hb⟩ =
      QuotientGroup.mk (s := M) ⟨a * b, hx⟩
    rw [QuotientGroup.eq]
    change b⁻¹ * (a * b) ∈ N₁
    have hconj : b⁻¹ * a * b ∈ N₁ := by
      simpa [mul_assoc] using ‹N₁.Normal›.conj_mem' a ha b
    simpa [mul_assoc] using hconj
  have _ : DiscreteTopology (↥(N₁ ⊔ N₂) ⧸ M) :=
    QuotientGroup.discreteTopology (isOpen_discrete (M : Set ↥(N₁ ⊔ N₂)))
  have hQ_amen : TauCeti.Amenable (↥(N₁ ⊔ N₂) ⧸ M) :=
    TauCeti.Amenable.of_denseRange ⟨φ, continuous_of_discreteTopology⟩ hφ_surj.denseRange
  have hsup_amen : TauCeti.Amenable ↥(N₁ ⊔ N₂) :=
    TauCeti.Amenable.of_subgroup_quotient M
  exact TauCeti.amenable_iff_hasFoelnerSets.1 hsup_amen

private lemma directedOn_normal_hasFoelnerSets :
    DirectedOn (· ≤ ·) {N : Subgroup G | N.Normal ∧ TauCeti.HasFoelnerSets N} := by
  rintro N₁ ⟨hN₁, ha₁⟩ N₂ ⟨hN₂, ha₂⟩
  exact ⟨N₁ ⊔ N₂, ⟨inferInstance, hasFoelnerSets_sup_of_normal ha₁ ha₂⟩,
    le_sup_left, le_sup_right⟩

private lemma bot_mem_normal_hasFoelnerSets :
    (⊥ : Subgroup G) ∈ {N : Subgroup G | N.Normal ∧ TauCeti.HasFoelnerSets N} := by
  refine ⟨inferInstance, ?_⟩
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  exact TauCeti.amenable_iff_hasFoelnerSets.1 inferInstance

/-- The amenable radical `Group.amenableRadical G` is a normal subgroup of `G`. -/
instance instNormalAmenableRadical : (amenableRadical G).Normal where
  conj_mem x hx g := by
    let S : Set (Subgroup G) := {N : Subgroup G | N.Normal ∧ TauCeti.HasFoelnerSets N}
    have _ : Nonempty S := ⟨⟨⊥, bot_mem_normal_hasFoelnerSets⟩⟩
    have hdir : Directed (· ≤ ·) (fun N : S ↦ N.val) :=
      directedOn_normal_hasFoelnerSets.directed_val
    rw [amenableRadical, sSup_eq_iSup', Subgroup.mem_iSup_of_directed hdir] at hx ⊢
    rcases hx with ⟨N, hxN⟩
    exact ⟨N, N.property.1.conj_mem x hxN g⟩

variable (G) in
/-- The amenable radical of any group has counting-measure Følner sets. -/
theorem hasFoelnerSets_amenableRadical :
    TauCeti.HasFoelnerSets (amenableRadical G) := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  let S : Set (Subgroup G) := {N : Subgroup G | N.Normal ∧ TauCeti.HasFoelnerSets N}
  have _ : Nonempty S := ⟨⟨⊥, bot_mem_normal_hasFoelnerSets⟩⟩
  have _ : ∀ N : S, TauCeti.Amenable N.val := fun N ↦
    TauCeti.amenable_iff_hasFoelnerSets.2 N.property.2
  have hdir : Directed (· ≤ ·) (fun N : S ↦ N.val) :=
    directedOn_normal_hasFoelnerSets.directed_val
  have hamen : TauCeti.Amenable ↥(⨆ N : S, N.val) := TauCeti.amenable_iSup_of_directed hdir
  have heq : amenableRadical G = ⨆ N : S, N.val := by
    rw [amenableRadical, sSup_eq_iSup']
  rw [heq]
  exact TauCeti.amenable_iff_hasFoelnerSets.1 hamen

/-- For a discrete group `G`, `Group.amenableRadical G` is amenable. -/
instance amenable_amenableRadical [TopologicalSpace G] [DiscreteTopology G] :
    TauCeti.Amenable (amenableRadical G) :=
  TauCeti.amenable_iff_hasFoelnerSets.2 (hasFoelnerSets_amenableRadical G)

/-- Every normal subgroup of `G` with Følner sets is contained in `Group.amenableRadical G`. -/
theorem le_amenableRadical_of_normal_of_hasFoelnerSets {N : Subgroup G} [N.Normal]
    (hN : TauCeti.HasFoelnerSets N) : N ≤ amenableRadical G :=
  le_sSup ⟨‹_›, hN⟩

/-- Every normal amenable subgroup of a discrete group `G` is contained in
`Group.amenableRadical G`. -/
theorem le_amenableRadical_of_normal_of_amenable [TopologicalSpace G] [DiscreteTopology G]
    {N : Subgroup G} [N.Normal] [TauCeti.Amenable N] : N ≤ amenableRadical G :=
  le_amenableRadical_of_normal_of_hasFoelnerSets (TauCeti.amenable_iff_hasFoelnerSets.1 ‹_›)

/-- A group has Følner sets if and only if its amenable radical equals `⊤`. -/
theorem amenableRadical_eq_top_iff_hasFoelnerSets :
    amenableRadical G = ⊤ ↔ TauCeti.HasFoelnerSets G := by
  refine ⟨fun h ↦ ?_, fun h ↦ eq_top_iff.2 (le_amenableRadical_of_normal_of_hasFoelnerSets
    ((Subgroup.topEquiv (G := G)).hasFoelnerSets_iff.2 h))⟩
  have hrad := hasFoelnerSets_amenableRadical G
  rw [h] at hrad
  exact (Subgroup.topEquiv (G := G)).hasFoelnerSets_iff.1 hrad

/-- A discrete group is amenable if and only if its amenable radical equals `⊤`. -/
theorem amenableRadical_eq_top_iff_amenable [TopologicalSpace G] [DiscreteTopology G] :
    amenableRadical G = ⊤ ↔ TauCeti.Amenable G :=
  amenableRadical_eq_top_iff_hasFoelnerSets.trans TauCeti.amenable_iff_hasFoelnerSets.symm

variable (G) in
/-- Quotienting `G` by its amenable radical yields a group with trivial amenable radical. -/
theorem amenableRadical_quotient_eq_bot :
    amenableRadical (G ⧸ amenableRadical G) = ⊥ := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  let R := amenableRadical G
  have _ : DiscreteTopology (G ⧸ R) :=
    QuotientGroup.discreteTopology (isOpen_discrete (R : Set G))
  let Q := amenableRadical (G ⧸ R)
  let π : G →* G ⧸ R := QuotientGroup.mk' R
  let H : Subgroup G := Q.comap π
  have hH_norm : H.Normal := Subgroup.Normal.comap inferInstance π
  have hR_le_H : R ≤ H := fun x hx ↦ by
    change π x ∈ Q
    have hx1 : π x = 1 := (QuotientGroup.eq_one_iff x).2 hx
    rw [hx1]
    exact Q.one_mem
  have hH_amen : TauCeti.Amenable H := by
    let ψ : R →* H := Subgroup.inclusion hR_le_H
    let φ : H →* Q :=
      { toFun x := ⟨π x.val, x.property⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' x y := Subtype.ext (map_mul π x.val y.val) }
    have hker : φ.ker ≤ ψ.range := by
      intro x hx
      have hx1 : π x.val = 1 := congrArg Subtype.val hx
      have hxR : x.val ∈ R := (QuotientGroup.eq_one_iff x.val).1 hx1
      exact ⟨⟨x.val, hxR⟩, rfl⟩
    exact TauCeti.Amenable.of_ker_le_range ψ φ hker
  have hH_le_R : H ≤ R := le_amenableRadical_of_normal_of_amenable
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective R q
  have hgH : g ∈ H := hq
  have hgR : g ∈ R := hH_le_R hgH
  exact Subgroup.mem_bot.2 ((QuotientGroup.eq_one_iff g).2 hgR)

end AmenableRadical

end Group

/-! ### Section 2: Continuous Probability States on Compact Spaces -/

namespace ContinuousMap

section ProbState

/-- The set of probability states on `C(X, ℝ)` inside `WeakDual ℝ C(X, ℝ)`: positive continuous
linear functionals taking value `1` at the constant function `1`. -/
def probStateSet (X : Type*) [TopologicalSpace X] :
    Set (WeakDual ℝ C(X, ℝ)) :=
  {Λ | (∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ Λ f) ∧ Λ 1 = 1}

/-- Definitional unfolding of `ContinuousMap.probStateSet`. -/
lemma probStateSet_def (X : Type*) [TopologicalSpace X] :
    probStateSet X = {Λ | (∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ Λ f) ∧ Λ 1 = 1} := rfl

/-- The convex space of probability states on `C(X, ℝ)` equipped with the weak-$*$ topology
(compact whenever `X` is compact). -/
abbrev ProbState (X : Type*) [TopologicalSpace X] : Type _ :=
  probStateSet X

variable {X : Type*} [TopologicalSpace X]

/-- Membership characterization of `ContinuousMap.probStateSet`. -/
@[simp, grind =]
lemma mem_probStateSet_iff {Λ : WeakDual ℝ C(X, ℝ)} :
    Λ ∈ probStateSet X ↔ (∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ Λ f) ∧ Λ 1 = 1 := Iff.rfl

/-- Monotonicity of a probability state on `C(X, ℝ)`. -/
lemma probStateSet_monotone {Λ : WeakDual ℝ C(X, ℝ)} (hΛ : Λ ∈ probStateSet X)
    {f g : C(X, ℝ)} (hfg : f ≤ g) : Λ f ≤ Λ g := by
  have hsub : 0 ≤ g - f := fun x ↦ sub_nonneg.2 (hfg x)
  have := hΛ.1 (g - f) hsub
  rw [map_sub] at this
  linarith

/-- Convert a probability state to a `PositiveLinearMap` on `C(X, ℝ)`. -/
noncomputable def ProbState.toPositiveLinearMap (ν : ProbState X) : C(X, ℝ) →ₚ[ℝ] ℝ where
  toFun f := ν.val f
  map_add' f g := map_add ν.val f g
  map_smul' c f := map_smul ν.val c f
  monotone' _ _ hfg := probStateSet_monotone ν.property hfg

/-- Evaluation of `ContinuousMap.ProbState.toPositiveLinearMap` on a continuous function. -/
@[simp]
lemma ProbState.toPositiveLinearMap_apply (ν : ProbState X) (f : C(X, ℝ)) :
    ν.toPositiveLinearMap f = ν.val f := rfl

/-- The probability state set is weak-$*$ closed in `WeakDual ℝ C(X, ℝ)`. -/
theorem isClosed_probStateSet : IsClosed (probStateSet X) := by
  have heq : probStateSet X =
      (⋂ (f : C(X, ℝ)) (_ : 0 ≤ f), {Λ : WeakDual ℝ C(X, ℝ) | 0 ≤ Λ f}) ∩
        {Λ : WeakDual ℝ C(X, ℝ) | Λ 1 = 1} := by
    ext Λ; simp [probStateSet]
  rw [heq]
  exact (isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (WeakDual.continuous_eval continuous_id f)).inter
      (isClosed_eq (WeakDual.continuous_eval continuous_id (1 : C(X, ℝ))) continuous_const)

/-- The probability state set is convex over `ℝ`. -/
theorem convex_probStateSet : Convex ℝ (probStateSet X) := by
  rintro Λ₁ ⟨h₁, h1₁⟩ Λ₂ ⟨h₂, h1₂⟩ a b ha hb hab
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · have h1f := h₁ f hf
    have h2f := h₂ f hf
    change 0 ≤ a * Λ₁ f + b * Λ₂ f
    positivity
  · change a * Λ₁ 1 + b * Λ₂ 1 = 1
    rw [h1₁, h1₂]
    linarith

variable [CompactSpace X]

/-- Convert a normalized `PositiveLinearMap` on `C(X, ℝ)` to a `ProbState X`. -/
noncomputable def ProbState.ofPositiveLinearMap (Λ : C(X, ℝ) →ₚ[ℝ] ℝ) (h1 : Λ 1 = 1) :
    ProbState X := by
  have hbound : ∀ f : C(X, ℝ), |Λ f| ≤ ‖f‖ := fun f ↦ by
    have hle : f ≤ ‖f‖ • (1 : C(X, ℝ)) := fun x ↦ by
      have hx := norm_coe_le_norm f x
      rw [Real.norm_eq_abs] at hx
      simpa using (le_abs_self (f x)).trans hx
    have hge : -(‖f‖ • (1 : C(X, ℝ))) ≤ f := fun x ↦ by
      have hx := norm_coe_le_norm f x
      rw [Real.norm_eq_abs] at hx
      simpa using neg_le_of_abs_le hx
    have hup : Λ f ≤ ‖f‖ := by simpa [map_smul, h1] using OrderHomClass.mono Λ hle
    have hlo : -‖f‖ ≤ Λ f := by simpa [map_neg, map_smul, h1] using OrderHomClass.mono Λ hge
    exact abs_le.2 ⟨hlo, hup⟩
  let clm : StrongDual ℝ C(X, ℝ) :=
    LinearMap.mkContinuous Λ.toLinearMap 1 fun f ↦ by
      simpa [Real.norm_eq_abs, one_mul] using hbound f
  exact ⟨StrongDual.toWeakDual clm, fun f hf ↦ map_nonneg Λ hf, h1⟩

/-- Evaluation of `ContinuousMap.ProbState.ofPositiveLinearMap` on a continuous function. -/
@[simp]
lemma ProbState.ofPositiveLinearMap_apply (Λ : C(X, ℝ) →ₚ[ℝ] ℝ) (h1 : Λ 1 = 1) (f : C(X, ℝ)) :
    (ProbState.ofPositiveLinearMap Λ h1).val f = Λ f := rfl

/-- Uniform norm bound `|Λ f| ≤ ‖f‖` for every probability state `Λ`. -/
lemma probStateSet_abs_apply_le_norm {Λ : WeakDual ℝ C(X, ℝ)} (hΛ : Λ ∈ probStateSet X)
    (f : C(X, ℝ)) : |Λ f| ≤ ‖f‖ := by
  have hle : f ≤ ‖f‖ • (1 : C(X, ℝ)) := fun x ↦ by
    have hx := norm_coe_le_norm f x
    rw [Real.norm_eq_abs] at hx
    simpa using (le_abs_self (f x)).trans hx
  have hge : -(‖f‖ • (1 : C(X, ℝ))) ≤ f := fun x ↦ by
    have hx := norm_coe_le_norm f x
    rw [Real.norm_eq_abs] at hx
    simpa using neg_le_of_abs_le hx
  have hup : Λ f ≤ ‖f‖ := by simpa [map_smul, hΛ.2] using probStateSet_monotone hΛ hle
  have hlo : -‖f‖ ≤ Λ f := by simpa [map_neg, map_smul, hΛ.2] using probStateSet_monotone hΛ hge
  exact abs_le.2 ⟨hlo, hup⟩

/-- Every probability state lies in the closed unit ball of `StrongDual ℝ C(X, ℝ)`. -/
theorem probStateSet_subset_closedBall :
    probStateSet X ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
  intro Λ hΛ
  have hnorm : ‖WeakDual.toStrongDual Λ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      simpa [Real.norm_eq_abs, one_mul] using probStateSet_abs_apply_le_norm hΛ f
  exact (mem_closedBall_zero_iff (E := StrongDual ℝ C(X, ℝ))).2 hnorm

/-- The probability state set is weak-$*$ compact (by Banach–Alaoglu). -/
theorem isCompact_probStateSet : IsCompact (probStateSet X) :=
  (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := C(X, ℝ)) 0 1).of_isClosed_subset
    isClosed_probStateSet probStateSet_subset_closedBall

instance instCompactSpaceProbState : CompactSpace (ProbState X) :=
  isCompact_iff_compactSpace.mp isCompact_probStateSet

/-- Point evaluation `f ↦ f x` as a probability state on `C(X, ℝ)`. -/
noncomputable def diracState (x : X) : ProbState X :=
  ProbState.ofPositiveLinearMap
    { toFun f := f x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      monotone' _ _ hfg := hfg x } rfl

/-- Evaluation of `ContinuousMap.diracState x` on a continuous function. -/
@[simp, grind =]
lemma diracState_apply (x : X) (f : C(X, ℝ)) : (diracState x).val f = f x := rfl

/-- When `X` is nonempty, `probStateSet X` is nonempty. -/
theorem nonempty_probStateSet [Nonempty X] : (probStateSet X).Nonempty :=
  ⟨(diracState (Classical.arbitrary X)).val, (diracState (Classical.arbitrary X)).property⟩

instance instNonemptyProbState [Nonempty X] : Nonempty (ProbState X) :=
  ⟨diracState (Classical.arbitrary X)⟩

/-- The Dirac embedding `x ↦ diracState x` is continuous into `ProbState X`. -/
theorem continuous_diracState : Continuous (diracState (X := X)) :=
  continuous_induced_rng.2 <| WeakDual.continuous_of_continuous_eval fun f ↦ f.continuous

/-- On a compact Hausdorff space `X`, the Dirac embedding is injective (by Urysohn's lemma). -/
theorem injective_diracState [T2Space X] : Function.Injective (diracState (X := X)) := by
  intro x y hxy
  by_contra hne
  obtain ⟨f, hfx, hfy, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
    (Set.disjoint_singleton.2 hne)
  have hval : f x = f y := congrArg (fun ν : ProbState X ↦ ν.val f) hxy
  have h0 : f x = 0 := hfx (Set.mem_singleton x)
  have h1 : f y = 1 := hfy (Set.mem_singleton y)
  linarith

/-- On a compact Hausdorff space `X`, the Dirac map `X → ProbState X` is a closed embedding. -/
theorem isClosedEmbedding_diracState [T2Space X] :
    Topology.IsClosedEmbedding (diracState (X := X)) :=
  continuous_diracState.isClosedEmbedding injective_diracState

/-- On a compact space `X`, the range of `diracState` in `WeakDual ℝ C(X, ℝ)` is closed. -/
theorem isClosed_range_diracState :
    IsClosed (Set.range fun x : X ↦ (diracState x).val) :=
  (isCompact_range (continuous_subtypeVal.comp continuous_diracState)).isClosed

/-- Every Dirac state `diracState x` on a compact space is an extreme point of
`probStateSet X`. -/
theorem diracState_mem_extremePoints (x : X) :
    (diracState x).val ∈ (probStateSet X).extremePoints ℝ := by
  refine ⟨(diracState x).property, ?_⟩
  rintro Λ₁ hΛ₁ Λ₂ hΛ₂ ⟨a, b, ha, hb, hab, hcomb⟩
  suffices h1 : Λ₁ = (diracState x).val by exact h1
  refine DFunLike.ext _ _ fun f ↦ ?_
  have hzero : ∀ g : C(X, ℝ), 0 ≤ g → g x = 0 → Λ₁ g = 0 := fun g hg hgx ↦ by
    have h1nn : 0 ≤ Λ₁ g := hΛ₁.1 g hg
    have h2nn : 0 ≤ Λ₂ g := hΛ₂.1 g hg
    have hsum : a * Λ₁ g + b * Λ₂ g = 0 := by
      have h := congrArg (fun Λ : WeakDual ℝ C(X, ℝ) ↦ Λ g) hcomb
      change a * Λ₁ g + b * Λ₂ g = g x at h
      linarith
    nlinarith
  let g : C(X, ℝ) := ⟨fun y ↦ |f y - f x|, (f.continuous.sub continuous_const).abs⟩
  have hΛg : Λ₁ g = 0 := hzero g (fun y ↦ abs_nonneg _) (by simp [g])
  let h : C(X, ℝ) := f - f x • (1 : C(X, ℝ))
  have hle : h ≤ g := fun y ↦ by
    change f y - f x * 1 ≤ |f y - f x|
    simpa using le_abs_self (f y - f x)
  have hge : -g ≤ h := fun y ↦ by
    change -|f y - f x| ≤ f y - f x * 1
    simpa using neg_abs_le (f y - f x)
  have hup : Λ₁ h ≤ 0 := hΛg ▸ probStateSet_monotone hΛ₁ hle
  have hlo : 0 ≤ Λ₁ h := by
    have := probStateSet_monotone hΛ₁ hge
    rwa [map_neg, hΛg, neg_zero] at this
  have hΛh : Λ₁ h = 0 := le_antisymm hup hlo
  have hval : Λ₁ h = Λ₁ f - f x := by simp [h, map_sub, map_smul, hΛ₁.2]
  rw [diracState_apply]
  linarith

/-- **Krein–Milman / Hahn–Banach density of convex combinations of Dirac states**: the weak-$*$
closed convex hull of the Dirac states equals `probStateSet X`. -/
theorem closure_convexHull_range_diracState :
    closure (convexHull ℝ (Set.range fun x : X ↦ (diracState x).val)) = probStateSet X := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal (convexHull_min ?_ convex_probStateSet) isClosed_probStateSet
    rintro _ ⟨x, rfl⟩
    exact (diracState x).property
  · intro Λ hΛ
    by_contra hnot
    obtain ⟨ℓ, u, hK, hΛu⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _).closure isClosed_closure hnot
    obtain ⟨f, hf⟩ := WeakDual.exists_forall_apply_eq_apply ℓ
    have hfx : ∀ x : X, f x < u := fun x ↦ by
      have hx : (diracState x).val ∈
          closure (convexHull ℝ (Set.range fun y : X ↦ (diracState y).val)) :=
        subset_closure (subset_convexHull ℝ _ ⟨x, rfl⟩)
      simpa [hf] using hK _ hx
    have hg : 0 ≤ u • (1 : C(X, ℝ)) - f := fun x ↦ by
      simpa [sub_nonneg] using (hfx x).le
    have hnonneg : 0 ≤ Λ (u • (1 : C(X, ℝ)) - f) := hΛ.1 _ hg
    rw [map_sub, map_smul, smul_eq_mul, hΛ.2, mul_one] at hnonneg
    rw [hf] at hΛu
    linarith

/-- If a compact Hausdorff space `X` is second countable, then `ProbState X` is metrizable. -/
theorem metrizableSpace_probState [T2Space X] [SecondCountableTopology X] :
    TopologicalSpace.MetrizableSpace (ProbState X) :=
  WeakDual.metrizable_of_isCompact ℝ C(X, ℝ) (probStateSet X) isCompact_probStateSet

/-- If a compact Hausdorff space `X` is second countable, then `ProbState X` is second
countable. -/
theorem secondCountableTopology_probState [T2Space X] [SecondCountableTopology X] :
    SecondCountableTopology (ProbState X) := by
  have _ : TopologicalSpace.MetrizableSpace (ProbState X) := metrizableSpace_probState
  infer_instance

section GroupAction

variable {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]

/-- Continuous linear precomposition operator `f ↦ f ∘ (g • ·)` on `C(X, ℝ)`. -/
noncomputable def compSMulCLM (g : G) : C(X, ℝ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    ({ toFun := fun f : C(X, ℝ) ↦ f.comp ⟨(g • ·), continuous_const_smul g⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) 1 fun f ↦ by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x ↦ norm_coe_le_norm f (g • x)

/-- Left scalar action of `G` on `WeakDual ℝ C(X, ℝ)` dual to the action on `X`:
`(g • Λ) f = Λ (x ↦ f (g • x))`. -/
noncomputable def weakDualSMul (g : G) (Λ : WeakDual ℝ C(X, ℝ)) : WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual ((WeakDual.toStrongDual Λ).comp (compSMulCLM g))

/-- Evaluation of `ContinuousMap.weakDualSMul g Λ` on a continuous function. -/
@[simp, grind =]
lemma weakDualSMul_apply (g : G) (Λ : WeakDual ℝ C(X, ℝ)) (f : C(X, ℝ)) :
    weakDualSMul g Λ f = Λ (f.comp ⟨(g • ·), continuous_const_smul g⟩) := rfl

/-- The identity element acts trivially under `ContinuousMap.weakDualSMul`. -/
lemma weakDualSMul_one (Λ : WeakDual ℝ C(X, ℝ)) : weakDualSMul (1 : G) Λ = Λ := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  have hcomp : f.comp ⟨((1 : G) • ·), continuous_const_smul (1 : G)⟩ = f := by ext x; simp
  rw [weakDualSMul_apply, hcomp]

/-- Multiplicativity of the left action `ContinuousMap.weakDualSMul`. -/
lemma weakDualSMul_mul (g h : G) (Λ : WeakDual ℝ C(X, ℝ)) :
    weakDualSMul (g * h) Λ = weakDualSMul g (weakDualSMul h Λ) := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  have hcomp : f.comp ⟨((g * h) • ·), continuous_const_smul (g * h)⟩ =
      (f.comp ⟨(g • ·), continuous_const_smul g⟩).comp ⟨(h • ·), continuous_const_smul h⟩ := by
    ext x; simp [mul_smul]
  rw [weakDualSMul_apply, weakDualSMul_apply, weakDualSMul_apply, hcomp]

/-- Additivity of `ContinuousMap.weakDualSMul g` on `WeakDual ℝ C(X, ℝ)`. -/
lemma weakDualSMul_add (g : G) (Λ₁ Λ₂ : WeakDual ℝ C(X, ℝ)) :
    weakDualSMul g (Λ₁ + Λ₂) = weakDualSMul g Λ₁ + weakDualSMul g Λ₂ :=
  DFunLike.ext _ _ fun f ↦ by rw [weakDualSMul_apply]; rfl

/-- Real homogeneity of `ContinuousMap.weakDualSMul g` on `WeakDual ℝ C(X, ℝ)`. -/
lemma weakDualSMul_smul_real (g : G) (c : ℝ) (Λ : WeakDual ℝ C(X, ℝ)) :
    weakDualSMul g (c • Λ) = c • weakDualSMul g Λ :=
  DFunLike.ext _ _ fun f ↦ by rw [weakDualSMul_apply]; rfl

/-- Weak-$*$ continuity of `ContinuousMap.weakDualSMul g` for fixed `g : G`. -/
lemma continuous_weakDualSMul (g : G) :
    Continuous (weakDualSMul g : WeakDual ℝ C(X, ℝ) → WeakDual ℝ C(X, ℝ)) :=
  WeakDual.continuous_of_continuous_eval fun f ↦
    WeakDual.continuous_eval continuous_id (f.comp ⟨(g • ·), continuous_const_smul g⟩)

/-- `ContinuousMap.weakDualSMul g` preserves `probStateSet X`. -/
lemma weakDualSMul_mem_probStateSet (g : G) {Λ : WeakDual ℝ C(X, ℝ)}
    (hΛ : Λ ∈ probStateSet X) : weakDualSMul g Λ ∈ probStateSet X :=
  ⟨fun f hf ↦ hΛ.1 (f.comp ⟨(g • ·), continuous_const_smul g⟩) (fun x ↦ hf (g • x)), by
    have h1 : (1 : C(X, ℝ)).comp ⟨(g • ·), continuous_const_smul g⟩ = 1 := by ext x; rfl
    rw [weakDualSMul_apply, h1, hΛ.2]⟩

/-- Continuous linear action of `G` on `WeakDual ℝ C(X, ℝ)` as a `ContinuousLinearMap`. -/
noncomputable def weakDualSMulCLM (g : G) : WeakDual ℝ C(X, ℝ) →L[ℝ] WeakDual ℝ C(X, ℝ) where
  toFun := weakDualSMul g
  map_add' := weakDualSMul_add g
  map_smul' := weakDualSMul_smul_real g
  cont := continuous_weakDualSMul g

/-- Evaluation of `ContinuousMap.weakDualSMulCLM` on a weak-$*$ functional. -/
@[simp, grind =]
lemma weakDualSMulCLM_apply (g : G) (Λ : WeakDual ℝ C(X, ℝ)) :
    weakDualSMulCLM g Λ = weakDualSMul g Λ := rfl

/-- Left multiplicative action of `G` on `ProbState X`. -/
noncomputable instance instMulActionProbState : MulAction G (ProbState X) where
  smul g ν := ⟨weakDualSMul g ν.val, weakDualSMul_mem_probStateSet g ν.property⟩
  one_smul ν := Subtype.ext (weakDualSMul_one ν.val)
  mul_smul g h ν := Subtype.ext (weakDualSMul_mul g h ν.val)

/-- The underlying weak-$*$ functional of `g • ν` is `weakDualSMul g ν.1`. -/
@[simp, grind =]
lemma probState_smul_val (g : G) (ν : ProbState X) :
    (g • ν).val = weakDualSMul g ν.val := rfl

/-- Evaluation of `g • ν` on a continuous function `f : C(X, ℝ)`. -/
@[simp, grind =]
lemma probState_smul_apply (g : G) (ν : ProbState X) (f : C(X, ℝ)) :
    (g • ν).val f = ν.val (f.comp ⟨(g • ·), continuous_const_smul g⟩) := rfl

instance instContinuousConstSMulProbState : ContinuousConstSMul G (ProbState X) where
  continuous_const_smul g :=
    continuous_induced_rng.2 ((continuous_weakDualSMul g).comp continuous_subtypeVal)

/-- The Dirac embedding `X → ProbState X` is `G`-equivariant. -/
@[simp, grind =]
theorem diracState_smul (g : G) (x : X) : g • diracState x = diracState (g • x) :=
  Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)

/-- A probability state `ν : ProbState X` is fixed by `G` if and only if `ν.toPositiveLinearMap`
is a `G`-invariant state in the sense of `ContinuousMap.IsInvariantState`. -/
theorem forall_smul_eq_self_iff_isInvariantState (ν : ProbState X) :
    (∀ g : G, g • ν = ν) ↔ ContinuousMap.IsInvariantState G ν.toPositiveLinearMap := by
  rw [ContinuousMap.isInvariantState_iff]
  refine ⟨fun h ↦ ⟨ν.property.2, fun g f ↦ congrArg (fun μ : ProbState X ↦ μ.val f) (h g)⟩,
    fun h g ↦ Subtype.ext (DFunLike.ext _ _ fun f ↦ h.2 g f)⟩

end GroupAction

end ProbState

section Map

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]

/-- Pushforward of probability states along a continuous map `φ : C(X, Y)`. -/
noncomputable def ProbState.map (φ : C(X, Y)) (ν : ProbState X) : ProbState Y :=
  ProbState.ofPositiveLinearMap
    { toFun f := ν.val (f.comp φ)
      map_add' f₁ f₂ := map_add ν.val (f₁.comp φ) (f₂.comp φ)
      map_smul' c f := map_smul ν.val c (f.comp φ)
      monotone' _ _ h := probStateSet_monotone ν.property fun x ↦ h (φ x) }
    (by
      change ν.val ((1 : C(Y, ℝ)).comp φ) = 1
      have h1 : (1 : C(Y, ℝ)).comp φ = 1 := by ext x; rfl
      rw [h1, ν.property.2])

/-- Evaluation of the pushforward `ProbState.map φ ν` on a continuous function `f : C(Y, ℝ)`. -/
@[simp, grind =]
lemma ProbState.map_apply (φ : C(X, Y)) (ν : ProbState X) (f : C(Y, ℝ)) :
    (ProbState.map φ ν).val f = ν.val (f.comp φ) := rfl

/-- Pushforward of probability states is continuous in the weak-$*$ topology. -/
theorem ProbState.continuous_map (φ : C(X, Y)) : Continuous (ProbState.map φ) :=
  continuous_induced_rng.2 <| WeakDual.continuous_of_continuous_eval fun f ↦
    WeakDual.continuous_eval continuous_subtypeVal (f.comp φ)

variable [CompactSpace X]

/-- Pushforward carries Dirac states to Dirac states. -/
@[simp, grind =]
theorem ProbState.map_diracState (φ : C(X, Y)) (x : X) :
    ProbState.map φ (diracState x) = diracState (φ x) :=
  Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)

/-- Pushforward along a `G`-equivariant continuous map is `G`-equivariant. -/
theorem ProbState.map_smul {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction G Y] [ContinuousConstSMul G Y] (φ : C(X, Y))
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) (g : G) (ν : ProbState X) :
    ProbState.map φ (g • ν) = g • ProbState.map φ ν := by
  refine Subtype.ext (DFunLike.ext _ _ fun f ↦ ?_)
  have hcomp : (f.comp φ).comp ⟨(g • ·), continuous_const_smul g⟩ =
      (f.comp ⟨(g • ·), continuous_const_smul g⟩).comp φ := by
    ext x; exact congrArg f (hφ g x)
  rw [ProbState.map_apply, probState_smul_apply, hcomp, probState_smul_apply, ProbState.map_apply]

/-- If `ι : C(X, Y)` is an injective continuous map from a compact space `X` to a compact Hausdorff
space `Y` and the pushforward of `μ : ProbState X` along `ι` equals `diracState (ι x₀)`, then
`μ = diracState x₀`. -/
theorem ProbState.eq_diracState_of_map_eq_diracState [T2Space Y]
    {ι : C(X, Y)} (hι : Function.Injective ι) {x₀ : X} {μ : ProbState X}
    (hmap : ProbState.map ι μ = diracState (ι x₀)) :
    μ = diracState x₀ := by
  refine Subtype.ext (DFunLike.ext _ _ fun f ↦ ?_)
  suffices hε : ∀ ε > 0, |μ.val f - f x₀| ≤ ε by
    have h0 : |μ.val f - f x₀| = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε' ↦ by simpa using hε ε hε') (abs_nonneg _)
    exact sub_eq_zero.1 (abs_eq_zero.1 h0)
  intro ε hε
  let A : Set X := {x : X | ε ≤ |f x - f x₀|}
  have hA_comp : IsCompact A :=
    (isClosed_le continuous_const (f.continuous.sub continuous_const).abs).isCompact
  have hιA_cl : IsClosed (ι '' A) := (hA_comp.image ι.continuous).isClosed
  have hdisj : Disjoint ({ι x₀} : Set Y) (ι '' A) := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨x, hxA, hxeq⟩
    rw [hι hxeq] at hxA
    simp only [A, Set.mem_ofPred_eq, sub_self, abs_zero] at hxA
    linarith
  obtain ⟨g, hg0, hg1, hgIcc⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := ι x₀)) hιA_cl hdisj
  have hμg : μ.val (g.comp ι) = 0 := by
    have h1 := congrArg (fun ρ : ProbState Y ↦ ρ.val g) hmap
    have h2 : g (ι x₀) = 0 := hg0 (Set.mem_singleton (ι x₀))
    simpa [ProbState.map_apply, h2] using h1
  let C₁ : ℝ := 2 * ‖f‖ + 1
  have hC₁ : 0 ≤ C₁ := by positivity
  have hbound : ∀ x : X, |f x - f x₀| ≤ C₁ * g (ι x) + ε := fun x ↦ by
    by_cases hxA : x ∈ A
    · have hgx : g (ι x) = 1 := hg1 ⟨x, hxA, rfl⟩
      have hfx : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using norm_coe_le_norm f x
      have hf0 : |f x₀| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using norm_coe_le_norm f x₀
      have habs : |f x - f x₀| ≤ |f x| + |f x₀| := abs_sub _ _
      rw [hgx, mul_one]; linarith
    · have hlt : |f x - f x₀| < ε := not_le.1 (show ¬ ε ≤ |f x - f x₀| from hxA)
      have hgx0 : 0 ≤ C₁ * g (ι x) := mul_nonneg hC₁ (hgIcc (ι x)).1
      linarith
  have hhi : f - f x₀ • (1 : C(X, ℝ)) ≤ C₁ • (g.comp ι) + ε • (1 : C(X, ℝ)) := fun x ↦ by
    change f x - f x₀ * 1 ≤ C₁ * g (ι x) + ε * 1
    linarith [le_abs_self (f x - f x₀), hbound x]
  have hlo : -(C₁ • (g.comp ι) + ε • (1 : C(X, ℝ))) ≤ f - f x₀ • (1 : C(X, ℝ)) := fun x ↦ by
    change -(C₁ * g (ι x) + ε * 1) ≤ f x - f x₀ * 1
    linarith [neg_abs_le (f x - f x₀), hbound x]
  have h1 := probStateSet_monotone μ.property hhi
  have h2 := probStateSet_monotone μ.property hlo
  simp only [map_sub, map_add, map_neg, _root_.map_smul, smul_eq_mul, μ.property.2, mul_one, hμg,
    mul_zero, zero_add] at h1 h2
  exact abs_le.2 ⟨h2, h1⟩

end Map

/-- The hyperspace of nonempty weak-$*$ closed convex subsets of `probStateSet X`, equipped with
the initial topology induced by all support functions `K ↦ (f ↦ sup_{Λ ∈ K} Λ f)`. When `X` is
compact, every member is weak-$*$ compact. -/
structure CompactConvexProbStates (X : Type*) [TopologicalSpace X] where
  /-- The underlying subset of `WeakDual ℝ C(X, ℝ)`. -/
  carrier : Set (WeakDual ℝ C(X, ℝ))
  /-- Containment in `probStateSet X`. -/
  subset_probStateSet : carrier ⊆ probStateSet X
  /-- Nonemptiness of the subset. -/
  nonempty : carrier.Nonempty
  /-- Weak-$*$ closedness of the subset. -/
  isClosed : IsClosed carrier
  /-- Convexity over `ℝ`. -/
  convex : Convex ℝ carrier

namespace CompactConvexProbStates

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- Support function `f ↦ sup_{Λ ∈ K} Λ f` of a closed convex set of probability states. -/
noncomputable def supportFun (K : CompactConvexProbStates X) (f : C(X, ℝ)) : ℝ :=
  sSup ((fun Λ : WeakDual ℝ C(X, ℝ) ↦ Λ f) '' K.carrier)

/-- Extensionality for `CompactConvexProbStates X`. -/
@[ext]
theorem ext {K₁ K₂ : CompactConvexProbStates X} (h : K₁.carrier = K₂.carrier) : K₁ = K₂ := by
  cases K₁; cases K₂; simp_all

/-- Support-function topology on `CompactConvexProbStates X`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (CompactConvexProbStates X) :=
  TopologicalSpace.induced supportFun inferInstance

/-- Support functions are continuous on `CompactConvexProbStates X`. -/
theorem continuous_supportFun (f : C(X, ℝ)) :
    Continuous (fun K : CompactConvexProbStates X ↦ K.supportFun f) :=
  (continuous_apply f).comp (continuous_induced_dom (f := supportFun))

variable [CompactSpace X]

/-- The full probability state space `probStateSet X` as the top element of
`CompactConvexProbStates X`. -/
def top [Nonempty X] : CompactConvexProbStates X where
  carrier := probStateSet X
  subset_probStateSet := Set.Subset.rfl
  nonempty := nonempty_probStateSet
  isClosed := isClosed_probStateSet
  convex := convex_probStateSet

end Basic

section Action

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]

/-- Left action of `G` on `CompactConvexProbStates X` by pushing forward subsets along
`weakDualSMul g`. -/
noncomputable instance instMulAction : MulAction G (CompactConvexProbStates X) where
  smul g K :=
    { carrier := weakDualSMul g '' K.carrier
      subset_probStateSet := by
        rintro _ ⟨Λ, hΛ, rfl⟩
        exact weakDualSMul_mem_probStateSet g (K.subset_probStateSet hΛ)
      nonempty := K.nonempty.image _
      isClosed := ((isCompact_probStateSet.of_isClosed_subset K.isClosed
        K.subset_probStateSet).image (continuous_weakDualSMul g)).isClosed
      convex := K.convex.linear_image (weakDualSMulCLM g).toLinearMap }
  one_smul K := ext <| by
    change weakDualSMul (1 : G) '' K.carrier = K.carrier
    ext Λ
    simp only [Set.mem_image, weakDualSMul_one, exists_eq_right]
  mul_smul g h K := ext <| by
    change weakDualSMul (g * h) '' K.carrier = weakDualSMul g '' (weakDualSMul h '' K.carrier)
    ext Λ
    simp only [Set.mem_image, weakDualSMul_mul]
    exact ⟨fun ⟨φ, hφ, hEq⟩ ↦ ⟨weakDualSMul h φ, ⟨φ, hφ, rfl⟩, hEq⟩,
      fun ⟨_, ⟨φ, hφ, rfl⟩, hEq⟩ ↦ ⟨φ, hφ, hEq⟩⟩

instance instContinuousConstSMul : ContinuousConstSMul G (CompactConvexProbStates X) where
  continuous_const_smul g := by
    refine continuous_induced_rng.2 (continuous_pi fun f ↦ ?_)
    have heq : (fun K : CompactConvexProbStates X ↦ (g • K).supportFun f) =
        fun K : CompactConvexProbStates X ↦
          K.supportFun (f.comp ⟨(g • ·), continuous_const_smul g⟩) := by
      ext K
      change sSup ((fun Λ : WeakDual ℝ C(X, ℝ) ↦ Λ f) '' (weakDualSMul g '' K.carrier)) =
        sSup ((fun Λ : WeakDual ℝ C(X, ℝ) ↦
          Λ (f.comp ⟨(g • ·), continuous_const_smul g⟩)) '' K.carrier)
      simp only [Set.image_image, weakDualSMul_apply]
    change Continuous (fun K : CompactConvexProbStates X ↦ (g • K).supportFun f)
    rw [heq]
    exact continuous_supportFun _

end Action

end CompactConvexProbStates

end ContinuousMap

/-! ### Section 3: Topological Boundary Actions and Affine Irreducibility -/

namespace MulAction

section BoundaryActions

/-- A compact `G`-space `X` is *strongly proximal* if the weak-$*$ orbit closure of every
probability state on `X` contains a Dirac state. -/
def IsStronglyProximal (G : Type*) (X : Type*) [Group G] [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] : Prop :=
  ∀ ν : ContinuousMap.ProbState X,
    ∃ x : X, ContinuousMap.diracState x ∈ closure (MulAction.orbit G ν)

/-- Definitional unfolding of `MulAction.IsStronglyProximal`. -/
lemma isStronglyProximal_def (G X : Type*) [Group G] [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsStronglyProximal G X =
      ∀ ν : ContinuousMap.ProbState X,
        ∃ x : X, ContinuousMap.diracState x ∈ closure (MulAction.orbit G ν) := rfl

/-- A compact `G`-space `X` is a *`G`-boundary* (or *Furstenberg boundary action*) if `X` is
nonempty and every Dirac state lies in the weak-$*$ orbit closure of every probability state on
`X`. -/
def IsBoundaryAction (G : Type*) (X : Type*) [Group G] [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] : Prop :=
  Nonempty X ∧
    ∀ (ν : ContinuousMap.ProbState X) (x : X),
      ContinuousMap.diracState x ∈ closure (MulAction.orbit G ν)

/-- Definitional unfolding of `MulAction.IsBoundaryAction`. -/
lemma isBoundaryAction_def (G X : Type*) [Group G] [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsBoundaryAction G X =
      (Nonempty X ∧ ∀ (ν : ContinuousMap.ProbState X) (x : X),
        ContinuousMap.diracState x ∈ closure (MulAction.orbit G ν)) := rfl

variable {G X : Type*} [Group G] [TopologicalSpace X] [CompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- Every compact Hausdorff `G`-boundary action is minimal (`MulAction.IsMinimal G X`). -/
theorem IsBoundaryAction.isMinimal [T2Space X] (h : IsBoundaryAction G X) :
    MulAction.IsMinimal G X := by
  refine ⟨fun x ↦ dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun y ↦ ?_)⟩
  have hmem : ContinuousMap.diracState y ∈
      closure (MulAction.orbit G (ContinuousMap.diracState x)) :=
    h.2 (ContinuousMap.diracState x) y
  have himg : ContinuousMap.diracState '' MulAction.orbit G x =
      MulAction.orbit G (ContinuousMap.diracState x) := by
    ext ν
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, ContinuousMap.diracState_smul g x⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g • x, ⟨g, rfl⟩, (ContinuousMap.diracState_smul g x).symm⟩
  rw [← himg] at hmem
  have hcl : ContinuousMap.diracState '' closure (MulAction.orbit G x) =
      closure (ContinuousMap.diracState '' MulAction.orbit G x) :=
    ((ContinuousMap.isClosedEmbedding_diracState (X := X)).closure_image_eq _).symm
  rw [← hcl] at hmem
  rcases hmem with ⟨z, hz, hzy⟩
  rwa [← ContinuousMap.injective_diracState hzy]

/-- Every `G`-boundary action is strongly proximal. -/
theorem IsBoundaryAction.isStronglyProximal (h : IsBoundaryAction G X) :
    IsStronglyProximal G X :=
  fun ν ↦ let ⟨x⟩ := h.1; ⟨x, h.2 ν x⟩

/-- Characterization of boundary actions on compact Hausdorff spaces: `X` is a `G`-boundary if and
only if `X` is nonempty, minimal, and strongly proximal. -/
theorem isBoundaryAction_iff_isMinimal_and_isStronglyProximal [T2Space X] :
    IsBoundaryAction G X ↔ Nonempty X ∧ MulAction.IsMinimal G X ∧ IsStronglyProximal G X := by
  refine ⟨fun h ↦ ⟨h.1, h.isMinimal, h.isStronglyProximal⟩, fun ⟨hne, hmin, hsp⟩ ↦ ⟨hne, ?_⟩⟩
  intro ν y
  obtain ⟨x, hx⟩ := hsp ν
  have hy : y ∈ closure (MulAction.orbit G x) := (hmin.dense_orbit x) y
  have hy_dirac : ContinuousMap.diracState y ∈
      closure (MulAction.orbit G (ContinuousMap.diracState x)) := by
    have hcont := ContinuousMap.continuous_diracState (X := X)
    have hmem : ContinuousMap.diracState y ∈
        closure (ContinuousMap.diracState '' MulAction.orbit G x) :=
      image_closure_subset_closure_image hcont ⟨y, hy, rfl⟩
    have himg : ContinuousMap.diracState '' MulAction.orbit G x =
        MulAction.orbit G (ContinuousMap.diracState x) := by
      ext μ
      constructor
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, ContinuousMap.diracState_smul g x⟩
      · rintro ⟨g, rfl⟩; exact ⟨g • x, ⟨g, rfl⟩, (ContinuousMap.diracState_smul g x).symm⟩
    rwa [himg] at hmem
  have hsub : MulAction.orbit G (ContinuousMap.diracState x) ⊆
      closure (MulAction.orbit G ν) := by
    rintro _ ⟨g, rfl⟩
    exact smul_closure_orbit_subset g ν ⟨ContinuousMap.diracState x, hx, rfl⟩
  exact closure_minimal hsub isClosed_closure hy_dirac

/-- **Affine irreducibility of boundary actions**: if `X` is a `G`-boundary, then the only
nonempty weak-$*$ closed convex `G`-invariant subset of `probStateSet X` is `probStateSet X`
itself. -/
theorem IsBoundaryAction.eq_probStateSet_of_isClosed_convex_invariant (h : IsBoundaryAction G X)
    {K : Set (WeakDual ℝ C(X, ℝ))} (hKsub : K ⊆ ContinuousMap.probStateSet X)
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    (hKinv : ∀ g : G, ContinuousMap.weakDualSMul g '' K ⊆ K) :
    K = ContinuousMap.probStateSet X := by
  refine Set.Subset.antisymm hKsub ?_
  rw [← ContinuousMap.closure_convexHull_range_diracState]
  refine closure_minimal (convexHull_min ?_ hKconv) hKcl
  rintro _ ⟨x, rfl⟩
  obtain ⟨Λ, hΛK⟩ := hKne
  let ν : ContinuousMap.ProbState X := ⟨Λ, hKsub hΛK⟩
  have hx : ContinuousMap.diracState x ∈ closure (MulAction.orbit G ν) := h.2 ν x
  have hKpre : IsClosed ((Subtype.val : ContinuousMap.ProbState X → WeakDual ℝ C(X, ℝ)) ⁻¹' K) :=
    hKcl.preimage continuous_subtypeVal
  have horb : MulAction.orbit G ν ⊆
      (Subtype.val : ContinuousMap.ProbState X → WeakDual ℝ C(X, ℝ)) ⁻¹' K := by
    rintro _ ⟨g, rfl⟩
    exact hKinv g ⟨Λ, hΛK, rfl⟩
  exact closure_minimal horb hKpre hx

/-- Every normal subgroup `N` of `G` with Følner sets acts trivially on every compact Hausdorff
`G`-boundary `X`. -/
theorem IsBoundaryAction.smul_eq_self_of_normal_of_hasFoelnerSets [T2Space X]
    (h : IsBoundaryAction G X) {N : Subgroup G} [N.Normal]
    (hN : TauCeti.HasFoelnerSets N) (n : G) (hn : n ∈ N) (x : X) : n • x = x := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : DiscreteTopology N := inferInstance
  have _ : TauCeti.Amenable N := TauCeti.amenable_iff_hasFoelnerSets.2 hN
  have _ : Nonempty X := h.1
  have _ : ContinuousSMul N X := by
    refine ⟨continuous_iff_continuousAt.2 fun ⟨m, y⟩ ↦ ?_⟩
    have hopen : IsOpen ({m} ×ˢ (Set.univ : Set X)) :=
      (isOpen_discrete {m}).prod isOpen_univ
    have hcon : ContinuousOn (fun p : N × X ↦ p.1 • p.2) ({m} ×ˢ Set.univ) := by
      have heq : Set.EqOn (fun p : N × X ↦ p.1 • p.2) (fun p : N × X ↦ m.val • p.2)
          ({m} ×ˢ Set.univ) := by
        rintro ⟨m', z⟩ ⟨hm', -⟩
        have hm'' : m' = m := Set.mem_singleton_iff.1 hm'
        subst hm''; rfl
      exact ((continuous_const_smul m.val).comp continuous_snd).continuousOn.congr heq
    exact hcon.continuousAt (hopen.mem_nhds ⟨Set.mem_singleton m, Set.mem_univ y⟩)
  obtain ⟨Λ, hΛ⟩ := TauCeti.Amenable.exists_isInvariantState (G := N) X
  rw [ContinuousMap.isInvariantState_iff] at hΛ
  let K : Set (WeakDual ℝ C(X, ℝ)) :=
    {φ ∈ ContinuousMap.probStateSet X |
      ∀ m : N, ContinuousMap.weakDualSMul (m : G) φ = φ}
  have hKsub : K ⊆ ContinuousMap.probStateSet X := fun _ hφ ↦ hφ.1
  have hKne : K.Nonempty := by
    refine ⟨(ContinuousMap.ProbState.ofPositiveLinearMap Λ hΛ.1).val,
      (ContinuousMap.ProbState.ofPositiveLinearMap Λ hΛ.1).property, fun m ↦ ?_⟩
    exact DFunLike.ext _ _ fun f ↦ hΛ.2 m f
  have hKcl : IsClosed K := by
    have heq : K = ContinuousMap.probStateSet X ∩
        ⋂ m : N, {φ : WeakDual ℝ C(X, ℝ) | ContinuousMap.weakDualSMul (m : G) φ = φ} := by
      ext φ; simp [K]
    rw [heq]
    exact ContinuousMap.isClosed_probStateSet.inter <| isClosed_iInter fun m ↦
      isClosed_eq (ContinuousMap.continuous_weakDualSMul (m : G)) continuous_id
  have hKconv : Convex ℝ K := by
    rintro φ₁ ⟨h₁, hi₁⟩ φ₂ ⟨h₂, hi₂⟩ a b ha hb hab
    refine ⟨ContinuousMap.convex_probStateSet h₁ h₂ ha hb hab, fun m ↦ ?_⟩
    rw [ContinuousMap.weakDualSMul_add, ContinuousMap.weakDualSMul_smul_real,
      ContinuousMap.weakDualSMul_smul_real, hi₁ m, hi₂ m]
  have hKinv : ∀ g : G, ContinuousMap.weakDualSMul g '' K ⊆ K := by
    rintro g _ ⟨φ, ⟨hφ, hφi⟩, rfl⟩
    refine ⟨ContinuousMap.weakDualSMul_mem_probStateSet g hφ, fun m ↦ ?_⟩
    have hconj : g⁻¹ * (m : G) * g ∈ N := by
      simpa [mul_assoc] using ‹N.Normal›.conj_mem' m.val m.property g
    have hmul : (m : G) * g = g * (g⁻¹ * (m : G) * g) := by group
    calc ContinuousMap.weakDualSMul (m : G) (ContinuousMap.weakDualSMul g φ)
        = ContinuousMap.weakDualSMul ((m : G) * g) φ :=
          (ContinuousMap.weakDualSMul_mul (m : G) g φ).symm
      _ = ContinuousMap.weakDualSMul (g * (g⁻¹ * (m : G) * g)) φ := by rw [hmul]
      _ = ContinuousMap.weakDualSMul g (ContinuousMap.weakDualSMul (g⁻¹ * (m : G) * g) φ) :=
          ContinuousMap.weakDualSMul_mul g (g⁻¹ * (m : G) * g) φ
      _ = ContinuousMap.weakDualSMul g φ := by rw [hφi ⟨g⁻¹ * (m : G) * g, hconj⟩]
  have hKeq : K = ContinuousMap.probStateSet X :=
    h.eq_probStateSet_of_isClosed_convex_invariant hKsub hKne hKcl hKconv hKinv
  have hxK : (ContinuousMap.diracState x).val ∈ K := by
    rw [hKeq]; exact (ContinuousMap.diracState x).property
  have hfix : ContinuousMap.weakDualSMul n (ContinuousMap.diracState x).val =
      (ContinuousMap.diracState x).val := hxK.2 ⟨n, hn⟩
  have hdir : ContinuousMap.diracState (n • x) = ContinuousMap.diracState x := by
    rw [← ContinuousMap.diracState_smul]
    exact Subtype.ext hfix
  exact ContinuousMap.injective_diracState hdir

/-- The amenable radical `Group.amenableRadical G` acts trivially on every compact Hausdorff
`G`-boundary `X`. -/
theorem IsBoundaryAction.amenableRadical_le_ker [T2Space X] (h : IsBoundaryAction G X)
    {g : G} (hg : g ∈ Group.amenableRadical G) (x : X) : g • x = x :=
  h.smul_eq_self_of_normal_of_hasFoelnerSets (Group.hasFoelnerSets_amenableRadical G) g hg x

end BoundaryActions

end MulAction

/-! ### Section 4: Concrete Amenable-Radical Benchmarks -/

namespace Group

/-- The infinite cyclic group `Multiplicative ℤ` is abelian, hence has amenable radical `⊤`. -/
theorem amenableRadical_multiplicative_int : amenableRadical (Multiplicative ℤ) = ⊤ := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  exact amenableRadical_eq_top_iff_amenable.2 inferInstance

/-- The non-abelian free group `FreeGroup (Fin 2)` is non-amenable, so its amenable radical is a
proper normal subgroup (`≠ ⊤`). -/
theorem amenableRadical_freeGroup_ne_top : amenableRadical (FreeGroup (Fin 2)) ≠ ⊤ := by
  let _ : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
  have _ : DiscreteTopology (FreeGroup (Fin 2)) := ⟨rfl⟩
  rw [Ne, amenableRadical_eq_top_iff_amenable]
  exact TauCeti.not_amenable_freeGroup

/-- Quotienting `FreeGroup (Fin 2)` by its amenable radical produces a nontrivial group with
trivial amenable radical. -/
theorem nontrivial_quotient_amenableRadical_freeGroup :
    Nontrivial (FreeGroup (Fin 2) ⧸ amenableRadical (FreeGroup (Fin 2))) ∧
      amenableRadical (FreeGroup (Fin 2) ⧸ amenableRadical (FreeGroup (Fin 2))) = ⊥ := by
  refine ⟨not_subsingleton_iff_nontrivial.1 fun hsub ↦ amenableRadical_freeGroup_ne_top ?_,
    amenableRadical_quotient_eq_bot (FreeGroup (Fin 2))⟩
  rw [eq_top_iff]
  intro g _
  exact (QuotientGroup.eq_one_iff g).1 (hsub.elim _ _)

end Group

