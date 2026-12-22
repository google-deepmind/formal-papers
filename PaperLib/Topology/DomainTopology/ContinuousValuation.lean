module

public import PaperLib.Topology.DomainTopology.Rudin
public import Mathlib.Basic.ENNReal.Action
public import Mathlib.Order.ScottContinuity
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Sets.Opens

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Order.CompletePartialOrder

/-!
# Continuous Valuations, Weak Topology, and Valuation Endofunctors

This module develops the theory of continuous valuations on an arbitrary topological space $X$
(`TopologicalSpace.ContinuousValuation X`), their pointwise cone structure and Dirac valuations,
the bounded, subprobability, probability, locally finite, and tight subclasses
(`TopologicalSpace.BoundedContinuousValuation`, `TopologicalSpace.SubprobabilityValuation`,
`TopologicalSpace.ProbabilityValuation`, `TopologicalSpace.ValuationVariant`,
`TopologicalSpace.ValuationSpace`), the weak topology and its identification of the specialization
order with the pointwise stochastic order
(`TopologicalSpace.ContinuousValuation.specializes_iff_le`,
`TopologicalSpace.ContinuousValuation.instT0Space`), pushforward along continuous maps, the
resulting endofunctors on `TopCat.{u}`, and non-degenerate witnesses.

## Main declarations

- `TopologicalSpace.ContinuousValuation`: strict, modular, Scott-continuous maps
  $\nu : \mathcal{O}(X) \to [0, \infty]$, with `DFunLike`, pointwise `PartialOrder`,
  `AddCommMonoid`, `Module NNReal`, and Dirac valuations `ContinuousValuation.dirac`.
- `TopologicalSpace.ContinuousValuation.IsBounded`,
  `TopologicalSpace.ContinuousValuation.IsSubprobability`,
  `TopologicalSpace.ContinuousValuation.IsProbability`,
  `TopologicalSpace.ContinuousValuation.IsLocallyFinite`,
  `TopologicalSpace.ContinuousValuation.IsTight`: core finiteness and tightness predicates,
  together with the subtypes `BoundedContinuousValuation`, `SubprobabilityValuation`,
  `ProbabilityValuation`, and the unified family `ValuationVariant` / `ValuationSpace`.
- `TopologicalSpace.ContinuousValuation.weakSubbasic`,
  `TopologicalSpace.ContinuousValuation.instTopologicalSpace`,
  `TopologicalSpace.ContinuousValuation.weakSubbasic_scottContinuous`,
  `TopologicalSpace.ContinuousValuation.specializes_iff_le`,
  `TopologicalSpace.ContinuousValuation.instT0Space`,
  `TopologicalSpace.ContinuousValuation.continuous_dirac`,
  `TopologicalSpace.ValuationSpace.unrestrictedHomeomorph`: the weak topology, Scott continuity of
  subbasic open sets, coincidence of specialization with the pointwise order, $T_0$ separation,
  continuity of Dirac embedding, and homeomorphism for the unrestricted variant.
- `TopologicalSpace.ContinuousValuation.map`, `TopologicalSpace.ContinuousValuation.continuous_map`,
  `TopCat.continuousValuationFunctor`, `TopCat.boundedValuationFunctor`,
  `TopCat.subprobValuationFunctor`, `TopCat.probValuationFunctor`,
  `TopCat.valuationVariantFunctor`: pushforward along continuous maps and endofunctors on
  `TopCat.{u}`.
- `TopologicalSpace.ContinuousValuation.nontrivial_bool`,
  `TopologicalSpace.BoundedContinuousValuation.nontrivial_bool`,
  `TopologicalSpace.SubprobabilityValuation.nontrivial_bool`,
  `TopologicalSpace.ProbabilityValuation.nontrivial_bool`,
  `TopologicalSpace.ContinuousValuation.dirac_isTight`: non-degenerate witnesses.
-/

public section

open CategoryTheory Set Topology

namespace TopologicalSpace

/-! ### 1. Continuous Valuations, Order, and Cone Operations -/

/-- A *continuous valuation* on a topological space $X$ is a strict, modular, Scott-continuous map
$\nu : \mathcal{O}(X) \to [0, \infty]$ from the lattice of open subsets of $X$ to `ENNReal`. -/
structure ContinuousValuation (X : Type*) [TopologicalSpace X] where
  /-- Underlying assignment on open subsets of `X`. -/
  toFun : Opens X → ENNReal
  /-- Strictness: the empty open set has valuation zero. -/
  map_bot' : toFun ⊥ = 0
  /-- Modularity: $\nu(U) + \nu(V) = \nu(U \cup V) + \nu(U \cap V)$. -/
  modular' : ∀ U V : Opens X, toFun U + toFun V = toFun (U ⊔ V) + toFun (U ⊓ V)
  /-- Scott continuity: $\nu$ preserves directed suprema of open subsets. -/
  scottContinuous' : UpperScottContinuous toFun

namespace ContinuousValuation

section Basic

variable {X : Type*} [TopologicalSpace X]

instance instFunLike : DFunLike (ContinuousValuation X) (Opens X) (fun _ ↦ ENNReal) where
  coe ν := ν.toFun
  coe_injective ν₁ ν₂ h := by
    cases ν₁
    cases ν₂
    congr

/-- Coercion of a `ContinuousValuation` constructor reduces to its underlying function. -/
@[simp, grind =]
theorem coe_mk (f : Opens X → ENNReal) (hbot : f ⊥ = 0)
    (hmod : ∀ U V : Opens X, f U + f V = f (U ⊔ V) + f (U ⊓ V))
    (hscott : UpperScottContinuous f) (U : Opens X) :
    (⟨f, hbot, hmod, hscott⟩ : ContinuousValuation X) U = f U :=
  rfl

/-- Two continuous valuations are equal if they agree on all open subsets. -/
@[ext]
theorem ext {ν₁ ν₂ : ContinuousValuation X} (h : ∀ U : Opens X, ν₁ U = ν₂ U) : ν₁ = ν₂ :=
  DFunLike.ext ν₁ ν₂ h

/-- Every continuous valuation sends the empty open set to `0`. -/
@[simp, grind =]
theorem map_bot (ν : ContinuousValuation X) : ν ⊥ = 0 :=
  ν.map_bot'

/-- Modularity of a continuous valuation. -/
theorem modular (ν : ContinuousValuation X) (U V : Opens X) :
    ν U + ν V = ν (U ⊔ V) + ν (U ⊓ V) :=
  ν.modular' U V

/-- Every continuous valuation is Scott-continuous on `Opens X`. -/
theorem scottContinuous (ν : ContinuousValuation X) : UpperScottContinuous ν :=
  ν.scottContinuous'

/-- Every continuous valuation is monotone on `Opens X`. -/
theorem monotone (ν : ContinuousValuation X) : Monotone ν :=
  ν.scottContinuous.monotone

/-- Monotonicity of a continuous valuation applied to an inclusion `U ≤ V`. -/
theorem mono (ν : ContinuousValuation X) {U V : Opens X} (h : U ≤ V) : ν U ≤ ν V :=
  ν.monotone h

/-- Every open set has valuation bounded by the total mass `ν ⊤`. -/
theorem le_top (ν : ContinuousValuation X) (U : Opens X) : ν U ≤ ν ⊤ :=
  ν.mono _root_.le_top

/-- A continuous valuation preserves the supremum of any nonempty directed family of open sets. -/
theorem map_sSup_of_directedOn (ν : ContinuousValuation X) {d : Set (Opens X)}
    (hne : d.Nonempty) (hdir : DirectedOn (· ≤ ·) d) :
    ν (sSup d) = sSup (ν '' d) :=
  (ν.scottContinuous hne hdir (isLUB_sSup d)).sSup_eq.symm

/-- A continuous valuation preserves the supremum of any nonempty directed indexed family of open
sets. -/
theorem map_iSup_of_directed (ν : ContinuousValuation X) {ι : Sort*} [Nonempty ι]
    {U : ι → Opens X} (hdir : Directed (· ≤ ·) U) :
    ν (⨆ i, U i) = ⨆ i, ν (U i) := by
  have hne : (Set.range U).Nonempty := Set.range_nonempty U
  have hdir' : DirectedOn (· ≤ ·) (Set.range U) := hdir.directedOn_range
  rw [← sSup_range, ν.map_sSup_of_directedOn hne hdir', ← Set.range_comp, sSup_range]
  rfl

end Basic

section OrderAndCone

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise (stochastic) partial order on `ContinuousValuation X`: `ν₁ ≤ ν₂` iff
`∀ U, ν₁ U ≤ ν₂ U`. -/
instance instPartialOrder : PartialOrder (ContinuousValuation X) where
  le ν₁ ν₂ := ∀ U : Opens X, ν₁ U ≤ ν₂ U
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ U := (h₁ U).trans (h₂ U)
  le_antisymm _ _ h₁ h₂ := ext fun U ↦ le_antisymm (h₁ U) (h₂ U)

/-- Definitional unfolding of the pointwise order on continuous valuations. -/
theorem le_def (ν₁ ν₂ : ContinuousValuation X) :
    (ν₁ ≤ ν₂) = (∀ U : Opens X, ν₁ U ≤ ν₂ U) :=
  rfl

/-- Pointwise characterization of `≤` on continuous valuations. -/
@[simp, grind =]
theorem le_iff {ν₁ ν₂ : ContinuousValuation X} : ν₁ ≤ ν₂ ↔ ∀ U : Opens X, ν₁ U ≤ ν₂ U :=
  Iff.rfl

/-- The zero continuous valuation assigning `0` to every open set. -/
instance instZero : Zero (ContinuousValuation X) where
  zero :=
    { toFun := fun _ ↦ 0
      map_bot' := rfl
      modular' := fun _ _ ↦ by simp
      scottContinuous' := UpperScottContinuous.const 0 }

/-- Evaluation of the zero continuous valuation. -/
@[simp, grind =]
theorem zero_apply (U : Opens X) : (0 : ContinuousValuation X) U = 0 :=
  rfl

instance instInhabited : Inhabited (ContinuousValuation X) :=
  ⟨0⟩

/-- The zero valuation is the least element under the pointwise order. -/
instance instOrderBot : OrderBot (ContinuousValuation X) where
  bot := 0
  bot_le _ _ := _root_.bot_le

/-- The bottom element of `ContinuousValuation X` equals `0`. -/
@[simp, grind =]
theorem bot_eq_zero : (⊥ : ContinuousValuation X) = 0 :=
  rfl

/-- Pointwise addition of continuous valuations. -/
instance instAdd : Add (ContinuousValuation X) where
  add ν₁ ν₂ :=
    { toFun := fun U ↦ ν₁ U + ν₂ U
      map_bot' := by simp
      modular' := fun U V ↦ by
        calc
          (ν₁ U + ν₂ U) + (ν₁ V + ν₂ V) = (ν₁ U + ν₁ V) + (ν₂ U + ν₂ V) := by ac_rfl
          _ = (ν₁ (U ⊔ V) + ν₁ (U ⊓ V)) + (ν₂ (U ⊔ V) + ν₂ (U ⊓ V)) := by
            rw [ν₁.modular U V, ν₂.modular U V]
          _ = (ν₁ (U ⊔ V) + ν₂ (U ⊔ V)) + (ν₁ (U ⊓ V) + ν₂ (U ⊓ V)) := by ac_rfl
      scottContinuous' := by
        intro d hne hdir W hW
        have hWeq : W = sSup d := hW.unique (isLUB_sSup d)
        refine ⟨?_, ?_⟩
        · rintro _ ⟨U, hUd, rfl⟩
          exact add_le_add (ν₁.mono (hW.1 hUd)) (ν₂.mono (hW.1 hUd))
        · intro b hb
          dsimp only
          have : Nonempty d := hne.to_subtype
          have h1 : ν₁ W = ⨆ U : d, ν₁ U := by
            rw [hWeq, ν₁.map_sSup_of_directedOn hne hdir, sSup_image, iSup_subtype']
          have h2 : ν₂ W = ⨆ U : d, ν₂ U := by
            rw [hWeq, ν₂.map_sSup_of_directedOn hne hdir, sSup_image, iSup_subtype']
          rw [h1, h2]
          refine ENNReal.iSup_add_iSup_le fun U₁ U₂ ↦ ?_
          obtain ⟨U₃, hU₃d, h₁₃, h₂₃⟩ := hdir U₁.val U₁.property U₂.val U₂.property
          exact (add_le_add (ν₁.mono h₁₃) (ν₂.mono h₂₃)).trans (hb ⟨U₃, hU₃d, rfl⟩) }

/-- Evaluation of a sum of continuous valuations. -/
@[simp, grind =]
theorem add_apply (ν₁ ν₂ : ContinuousValuation X) (U : Opens X) :
    (ν₁ + ν₂) U = ν₁ U + ν₂ U :=
  rfl

/-- Additive commutative monoid structure on `ContinuousValuation X`. -/
instance instAddCommMonoid : AddCommMonoid (ContinuousValuation X) where
  add_assoc ν₁ ν₂ ν₃ := ext fun U ↦ add_assoc (ν₁ U) (ν₂ U) (ν₃ U)
  zero_add ν := ext fun U ↦ zero_add (ν U)
  add_zero ν := ext fun U ↦ add_zero (ν U)
  add_comm ν₁ ν₂ := ext fun U ↦ add_comm (ν₁ U) (ν₂ U)
  nsmul := nsmulRec

/-- Pointwise scalar multiplication of continuous valuations by nonnegative real numbers. -/
noncomputable instance instSMul : SMul NNReal (ContinuousValuation X) where
  smul c ν :=
    { toFun := fun U ↦ c • ν U
      map_bot' := by simp
      modular' := fun U V ↦ by
        rw [← smul_add, ν.modular U V, smul_add]
      scottContinuous' := by
        intro d hne hdir W hW
        have hWeq : W = sSup d := hW.unique (isLUB_sSup d)
        refine ⟨?_, ?_⟩
        · rintro _ ⟨U, hUd, rfl⟩
          exact smul_le_smul_of_nonneg_left (ν.mono (hW.1 hUd)) (zero_le : (0 : NNReal) ≤ c)
        · intro b hb
          dsimp only
          rw [hWeq, ν.map_sSup_of_directedOn hne hdir, ENNReal.smul_def, smul_eq_mul,
            ENNReal.mul_sSup]
          refine iSup₂_le fun a ha ↦ ?_
          rcases ha with ⟨U, hUd, rfl⟩
          have hmem : c • ν U ∈ (fun V : Opens X ↦ c • ν V) '' d := ⟨U, hUd, rfl⟩
          simpa [ENNReal.smul_def, smul_eq_mul] using hb hmem }

/-- Evaluation of a scalar multiple of a continuous valuation. -/
@[simp, grind =]
theorem smul_apply (c : NNReal) (ν : ContinuousValuation X) (U : Opens X) :
    (c • ν) U = c • ν U :=
  rfl

/-- Semimodule (cone) structure over `NNReal` on `ContinuousValuation X`. -/
noncomputable instance instModule : Module NNReal (ContinuousValuation X) where
  one_smul ν := ext fun U ↦ one_smul NNReal (ν U)
  mul_smul a b ν := ext fun U ↦ mul_smul a b (ν U)
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c ν₁ ν₂ := ext fun U ↦ smul_add c (ν₁ U) (ν₂ U)
  add_smul a b ν := ext fun U ↦ add_smul a b (ν U)
  zero_smul ν := ext fun U ↦ zero_smul NNReal (ν U)

end OrderAndCone

section Dirac

variable {X : Type*} [TopologicalSpace X]

/-- The Dirac continuous valuation $\delta_x$ concentrated at a point $x \in X$. -/
@[expose] noncomputable def dirac (x : X) : ContinuousValuation X where
  toFun U :=
    let _ := Classical.propDecidable
    if x ∈ U then 1 else 0
  map_bot' := by simp
  modular' U V := by
    by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V <;>
      simp [Opens.mem_sup, Opens.mem_inf, hxU, hxV]
  scottContinuous' := by
    intro d _ _ W hW
    have hWeq : W = sSup d := hW.unique (isLUB_sSup d)
    refine ⟨?_, ?_⟩
    · rintro _ ⟨U, hUd, rfl⟩
      by_cases hxU : x ∈ U
      · have hxW : x ∈ W := hW.1 hUd hxU
        simp [hxU, hxW]
      · simp [hxU]
    · intro b hb
      by_cases hxW : x ∈ W
      · rw [hWeq, Opens.mem_sSup] at hxW
        obtain ⟨U, hUd, hxU⟩ := hxW
        have hUmem : (1 : ENNReal) ∈
            (fun V : Opens X ↦
              let _ := Classical.propDecidable
              if x ∈ V then (1 : ENNReal) else 0) '' d :=
          ⟨U, hUd, by simp [hxU]⟩
        simpa [hWeq, Opens.mem_sSup, show ∃ V ∈ d, x ∈ V from ⟨U, hUd, hxU⟩] using hb hUmem
      · simp [hxW]

/-- Definitional formula for `ContinuousValuation.dirac`. -/
theorem dirac_def (x : X) :
    ⇑(dirac x) = fun U : Opens X ↦
      let _ := Classical.propDecidable
      if x ∈ U then (1 : ENNReal) else 0 :=
  rfl

/-- Evaluation of the Dirac continuous valuation `dirac x` on an open set `U`. -/
@[simp, grind =]
theorem dirac_apply (x : X) (U : Opens X) :
    dirac x U =
      let _ := Classical.propDecidable
      if x ∈ U then 1 else 0 :=
  rfl

end Dirac

/-! ### 2. Bounded, Subprobability, Probability, Locally Finite, and Tight Valuations -/

section Subclasses

variable {X : Type*} [TopologicalSpace X]

/-- A continuous valuation $\nu$ is *bounded* if its total mass $\nu(X)$ is finite. -/
@[expose] def IsBounded (ν : ContinuousValuation X) : Prop :=
  ν ⊤ < ⊤

/-- Explicit formula for `ContinuousValuation.IsBounded`. -/
theorem isBounded_def (ν : ContinuousValuation X) : IsBounded ν = (ν ⊤ < ⊤) :=
  rfl

/-- Unfolding equivalence for `ContinuousValuation.IsBounded`. -/
@[simp, grind =]
theorem isBounded_iff {ν : ContinuousValuation X} : IsBounded ν ↔ ν ⊤ < ⊤ :=
  Iff.rfl

/-- Every open set has finite valuation under a bounded continuous valuation. -/
theorem IsBounded.apply_lt_top {ν : ContinuousValuation X} (hν : ν.IsBounded) (U : Opens X) :
    ν U < ⊤ :=
  lt_of_le_of_lt (ν.le_top U) hν

/-- The zero valuation is bounded. -/
theorem isBounded_zero : (0 : ContinuousValuation X).IsBounded := by
  simp

/-- Sums of bounded continuous valuations are bounded. -/
theorem IsBounded.add {ν₁ ν₂ : ContinuousValuation X} (h₁ : ν₁.IsBounded) (h₂ : ν₂.IsBounded) :
    (ν₁ + ν₂).IsBounded :=
  ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩

/-- Nonnegative real scalar multiples of bounded continuous valuations are bounded. -/
theorem IsBounded.smul {ν : ContinuousValuation X} (c : NNReal) (hν : ν.IsBounded) :
    (c • ν).IsBounded :=
  ENNReal.nnreal_smul_lt_top hν

/-- A continuous valuation $\nu$ is a *subprobability valuation* if $\nu(X) \le 1$. -/
@[expose] def IsSubprobability (ν : ContinuousValuation X) : Prop :=
  ν ⊤ ≤ 1

/-- Explicit formula for `ContinuousValuation.IsSubprobability`. -/
theorem isSubprobability_def (ν : ContinuousValuation X) : IsSubprobability ν = (ν ⊤ ≤ 1) :=
  rfl

/-- Unfolding equivalence for `ContinuousValuation.IsSubprobability`. -/
@[simp, grind =]
theorem isSubprobability_iff {ν : ContinuousValuation X} : IsSubprobability ν ↔ ν ⊤ ≤ 1 :=
  Iff.rfl

/-- Every subprobability valuation is bounded. -/
theorem IsSubprobability.isBounded {ν : ContinuousValuation X} (hν : ν.IsSubprobability) :
    ν.IsBounded :=
  lt_of_le_of_lt hν ENNReal.one_lt_top

/-- The zero valuation is a subprobability valuation. -/
theorem isSubprobability_zero : (0 : ContinuousValuation X).IsSubprobability := by
  simp

/-- A continuous valuation $\nu$ is a *probability valuation* if $\nu(X) = 1$. -/
@[expose] def IsProbability (ν : ContinuousValuation X) : Prop :=
  ν ⊤ = 1

/-- Explicit formula for `ContinuousValuation.IsProbability`. -/
theorem isProbability_def (ν : ContinuousValuation X) : IsProbability ν = (ν ⊤ = 1) :=
  rfl

/-- Unfolding equivalence for `ContinuousValuation.IsProbability`. -/
@[simp, grind =]
theorem isProbability_iff {ν : ContinuousValuation X} : IsProbability ν ↔ ν ⊤ = 1 :=
  Iff.rfl

/-- Every probability valuation is a subprobability valuation. -/
theorem IsProbability.isSubprobability {ν : ContinuousValuation X} (hν : ν.IsProbability) :
    ν.IsSubprobability :=
  le_of_eq hν

/-- Every probability valuation is bounded. -/
theorem IsProbability.isBounded {ν : ContinuousValuation X} (hν : ν.IsProbability) :
    ν.IsBounded :=
  hν.isSubprobability.isBounded

/-- Every Dirac valuation is a probability valuation. -/
theorem isProbability_dirac (x : X) : (dirac x).IsProbability := by
  simp

/-- Every Dirac valuation is a subprobability valuation. -/
theorem isSubprobability_dirac (x : X) : (dirac x).IsSubprobability :=
  (isProbability_dirac x).isSubprobability

/-- Every Dirac valuation is bounded. -/
theorem isBounded_dirac (x : X) : (dirac x).IsBounded :=
  (isProbability_dirac x).isBounded

/-- A continuous valuation $\nu$ is *locally finite* if every point admits an open neighborhood of
finite valuation. -/
@[expose] def IsLocallyFinite (ν : ContinuousValuation X) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ν U < ⊤

/-- Explicit formula for `ContinuousValuation.IsLocallyFinite`. -/
theorem isLocallyFinite_def (ν : ContinuousValuation X) :
    IsLocallyFinite ν = ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ν U < ⊤ :=
  rfl

/-- Unfolding equivalence for `ContinuousValuation.IsLocallyFinite`. -/
theorem isLocallyFinite_iff {ν : ContinuousValuation X} :
    IsLocallyFinite ν ↔ ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ν U < ⊤ :=
  Iff.rfl

/-- Every bounded continuous valuation is locally finite. -/
theorem IsBounded.isLocallyFinite {ν : ContinuousValuation X} (hν : ν.IsBounded) :
    ν.IsLocallyFinite :=
  fun x ↦ ⟨⊤, Opens.mem_top x, hν⟩

/-- The zero valuation is locally finite. -/
theorem isLocallyFinite_zero : (0 : ContinuousValuation X).IsLocallyFinite :=
  isBounded_zero.isLocallyFinite

/-- Every Dirac valuation is locally finite. -/
theorem isLocallyFinite_dirac (x : X) : (dirac x).IsLocallyFinite :=
  (isBounded_dirac x).isLocallyFinite

/-- A continuous valuation $\nu$ is *tight* (compact-saturated inner regular) if whenever
$r < \nu(U)$ with $r \in \mathbb{R}_{\ge 0}$ and $U \in \mathcal{O}(X)$, there exists a compact
saturated subset $Q \subseteq U$ such that $r \le \nu(V)$ for every open $V \supseteq Q$. -/
@[expose] def IsTight (ν : ContinuousValuation X) : Prop :=
  ∀ (r : NNReal) (U : Opens X), (r : ENNReal) < ν U →
    ∃ Q : Set X, IsCompactSaturated Q ∧ Q ⊆ (U : Set X) ∧
      ∀ V : Opens X, Q ⊆ (V : Set X) → (r : ENNReal) ≤ ν V

/-- Explicit formula for `ContinuousValuation.IsTight`. -/
theorem isTight_def (ν : ContinuousValuation X) :
    IsTight ν =
      ∀ (r : NNReal) (U : Opens X), (r : ENNReal) < ν U →
        ∃ Q : Set X, IsCompactSaturated Q ∧ Q ⊆ (U : Set X) ∧
          ∀ V : Opens X, Q ⊆ (V : Set X) → (r : ENNReal) ≤ ν V :=
  rfl

/-- Unfolding equivalence for `ContinuousValuation.IsTight`. -/
theorem isTight_iff {ν : ContinuousValuation X} :
    IsTight ν ↔
      ∀ (r : NNReal) (U : Opens X), (r : ENNReal) < ν U →
        ∃ Q : Set X, IsCompactSaturated Q ∧ Q ⊆ (U : Set X) ∧
          ∀ V : Opens X, Q ⊆ (V : Set X) → (r : ENNReal) ≤ ν V :=
  Iff.rfl

/-- The zero continuous valuation is vacuously tight. -/
theorem isTight_zero : (0 : ContinuousValuation X).IsTight := by
  intro r U hr
  simp at hr

/-- Every Dirac continuous valuation is tight, witnessed by the principal saturated set
$\uparrow x = \mathrm{nhdsKer}\{x\}$. -/
theorem dirac_isTight (x : X) : (dirac x).IsTight := by
  intro r U hr
  have hxU : x ∈ U := by
    by_contra h
    simp [h] at hr
  have hr1 : (r : ENNReal) < 1 := by simpa [hxU] using hr
  refine ⟨nhdsKer ({x} : Set X), isCompactSaturated_nhdsKer_singleton x, ?_, ?_⟩
  · intro y hy
    have hxy : y ⤳ x := mem_nhdsKer_singleton.mp hy
    exact hxy.mem_open U.isOpen hxU
  · intro V hQV
    have hxV : x ∈ V := hQV (subset_nhdsKer (mem_singleton x))
    simpa [hxV] using le_of_lt hr1

end Subclasses

end ContinuousValuation

/-- The subtype of bounded continuous valuations on `X`. -/
abbrev BoundedContinuousValuation (X : Type*) [TopologicalSpace X] :=
  { ν : ContinuousValuation X // ν.IsBounded }

/-- The subtype of subprobability continuous valuations on `X`. -/
abbrev SubprobabilityValuation (X : Type*) [TopologicalSpace X] :=
  { ν : ContinuousValuation X // ν.IsSubprobability }

/-- The subtype of probability continuous valuations on `X`. -/
abbrev ProbabilityValuation (X : Type*) [TopologicalSpace X] :=
  { ν : ContinuousValuation X // ν.IsProbability }

/-- Selector indexing the three canonical valuation families: unrestricted, subprobability, and
probability continuous valuations. -/
inductive ValuationVariant : Type
  | unrestricted
  | subprob
  | prob
  deriving DecidableEq

namespace ValuationVariant

/-- Predicate on `ContinuousValuation X` cut out by a `ValuationVariant`. -/
@[expose] def Satisfies (v : ValuationVariant) {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) : Prop :=
  match v with
  | .unrestricted => True
  | .subprob => ν.IsSubprobability
  | .prob => ν.IsProbability

/-- The unrestricted variant imposes no mass constraint. -/
@[simp, grind =]
theorem satisfies_unrestricted {X : Type*} [TopologicalSpace X] (ν : ContinuousValuation X) :
    ValuationVariant.unrestricted.Satisfies ν ↔ True :=
  Iff.rfl

/-- The subprobability variant selects subprobability valuations. -/
@[simp, grind =]
theorem satisfies_subprob {X : Type*} [TopologicalSpace X] (ν : ContinuousValuation X) :
    ValuationVariant.subprob.Satisfies ν ↔ ν.IsSubprobability :=
  Iff.rfl

/-- The probability variant selects probability valuations. -/
@[simp, grind =]
theorem satisfies_prob {X : Type*} [TopologicalSpace X] (ν : ContinuousValuation X) :
    ValuationVariant.prob.Satisfies ν ↔ ν.IsProbability :=
  Iff.rfl

end ValuationVariant

/-- The valuation space selected by `v : ValuationVariant` on a topological space `X`. -/
abbrev ValuationSpace (v : ValuationVariant) (X : Type*) [TopologicalSpace X] :=
  { ν : ContinuousValuation X // v.Satisfies ν }

/-! ### 3. Weak Topology, Specialization Order, and $T_0$ Separation -/

namespace ContinuousValuation

section WeakTopology

variable {X : Type*} [TopologicalSpace X]

/-- Subbasic open set $\mathcal{W}(U, r) = \{\nu \mid r < \nu(U)\}$ for the weak topology on
`ContinuousValuation X`. -/
@[expose] def weakSubbasic (U : Opens X) (r : NNReal) : Set (ContinuousValuation X) :=
  { ν | (r : ENNReal) < ν U }

/-- Explicit set-builder formula for `ContinuousValuation.weakSubbasic`. -/
theorem weakSubbasic_def (U : Opens X) (r : NNReal) :
    weakSubbasic U r = { ν | (r : ENNReal) < ν U } :=
  rfl

/-- Membership characterization for `ContinuousValuation.weakSubbasic`. -/
@[simp, grind =]
theorem mem_weakSubbasic_iff {U : Opens X} {r : NNReal} {ν : ContinuousValuation X} :
    ν ∈ weakSubbasic U r ↔ (r : ENNReal) < ν U :=
  Iff.rfl

/-- `weakSubbasic U r` is monotone in the open set `U`. -/
theorem weakSubbasic_mono {U V : Opens X} (h : U ≤ V) (r : NNReal) :
    weakSubbasic U r ⊆ weakSubbasic V r :=
  fun ν hν ↦ lt_of_lt_of_le hν (ν.mono h)

/-- The weak topology on `ContinuousValuation X`, generated by the subbasis
$\{\{\nu \mid r < \nu(U)\} \mid U \in \mathcal{O}(X),\, r \in \mathbb{R}_{\ge 0}\}$. -/
instance instTopologicalSpace : TopologicalSpace (ContinuousValuation X) :=
  TopologicalSpace.generateFrom
    { S | ∃ (U : Opens X) (r : NNReal), S = weakSubbasic U r }

/-- Every subbasic set `weakSubbasic U r` is open in the weak topology. -/
theorem isOpen_weakSubbasic (U : Opens X) (r : NNReal) : IsOpen (weakSubbasic U r) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, r, rfl⟩

/-- For each fixed threshold $r \in \mathbb{R}_{\ge 0}$, the map
$U \mapsto \{\nu \mid r < \nu(U)\}$ from `Opens X` to `Opens (ContinuousValuation X)` is
Scott-continuous. -/
theorem weakSubbasic_scottContinuous (r : NNReal) :
    UpperScottContinuous
      (fun U : Opens X ↦
        (⟨weakSubbasic U r, isOpen_weakSubbasic U r⟩ : Opens (ContinuousValuation X))) := by
  intro d hne hdir W hW
  have hWeq : W = sSup d := hW.unique (isLUB_sSup d)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨U, hUd, rfl⟩
    exact weakSubbasic_mono (hW.1 hUd) r
  · intro O hO ν hν
    have hrlt : (r : ENNReal) < sSup (ν '' d) := by
      rw [← ν.map_sSup_of_directedOn hne hdir, ← hWeq]
      exact hν
    obtain ⟨a, ⟨U, hUd, rfl⟩, hra⟩ := lt_sSup_iff.mp hrlt
    exact hO ⟨U, hUd, rfl⟩ hra

private lemma le_of_forall_nnreal_lt {a b : ENNReal}
    (h : ∀ r : NNReal, (r : ENNReal) < a → (r : ENNReal) < b) : a ≤ b := by
  by_contra hba
  have hlt : b < a := lt_of_not_ge hba
  have hbne : b ≠ ⊤ := ne_top_of_lt hlt
  have hcoe : (b.toNNReal : ENNReal) = b := ENNReal.coe_toNNReal hbne
  have hself : b < b := by
    have := h b.toNNReal (by rwa [hcoe])
    rwa [hcoe] at this
  exact lt_irrefl b hself

/-- **Specialization equals stochastic ordering**: in the weak topology on
`ContinuousValuation X`, `ν₁ ⤳ ν₂` (i.e. `ν₂ ∈ closure {ν₁}`, or every open neighborhood of `ν₂`
contains `ν₁`) if and only if `ν₂ ≤ ν₁` pointwise on all open subsets. -/
theorem specializes_iff_le {ν₁ ν₂ : ContinuousValuation X} : ν₁ ⤳ ν₂ ↔ ν₂ ≤ ν₁ := by
  constructor
  · intro hsp U
    refine le_of_forall_nnreal_lt fun r hr ↦ ?_
    exact hsp.mem_open (isOpen_weakSubbasic U r) hr
  · intro hle
    rw [specializes_iff_forall_open]
    intro S hS hν₂
    induction hS with
    | basic s hs =>
      rcases hs with ⟨U, r, rfl⟩
      exact lt_of_lt_of_le hν₂ (hle U)
    | univ => trivial
    | inter s t _ _ ihs iht => exact ⟨ihs hν₂.1, iht hν₂.2⟩
    | sUnion 𝒜 _ ih =>
      rcases hν₂ with ⟨s, hs, hν₂s⟩
      exact ⟨s, hs, ih s hs hν₂s⟩

/-- The weak topology on `ContinuousValuation X` is $T_0$ (and hence so are all subspaces such as
bounded, subprobability, and probability valuations). -/
instance instT0Space : T0Space (ContinuousValuation X) := by
  rw [t0Space_iff_inseparable]
  intro ν₁ ν₂ h
  exact le_antisymm (specializes_iff_le.mp h.specializes') (specializes_iff_le.mp h.specializes)

/-- The Dirac embedding $x \mapsto \delta_x$ is continuous into the weak topology. -/
theorem continuous_dirac : Continuous (dirac : X → ContinuousValuation X) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨U, r, rfl⟩
  by_cases hr : (r : ENNReal) < 1
  · have heq : dirac ⁻¹' weakSubbasic U r = (U : Set X) := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx, hr]
    rw [heq]
    exact U.isOpen
  · have heq : dirac ⁻¹' weakSubbasic U r = ∅ := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx, hr]
    rw [heq]
    exact isOpen_empty

end WeakTopology

end ContinuousValuation

namespace ValuationSpace

/-- The unrestricted valuation space `ValuationSpace .unrestricted X` is canonically homeomorphic
to `ContinuousValuation X`. -/
@[expose] def unrestrictedHomeomorph (X : Type*) [TopologicalSpace X] :
    ValuationSpace .unrestricted X ≃ₜ ContinuousValuation X where
  toFun ν := ν.val
  invFun ν := ⟨ν, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := continuous_id.subtype_mk _

/-- Forward evaluation of `ValuationSpace.unrestrictedHomeomorph`. -/
@[simp, grind =]
theorem unrestrictedHomeomorph_apply {X : Type*} [TopologicalSpace X]
    (ν : ValuationSpace .unrestricted X) :
    unrestrictedHomeomorph X ν = ν.val :=
  rfl

/-- Inverse evaluation of `ValuationSpace.unrestrictedHomeomorph`. -/
@[simp, grind =]
theorem unrestrictedHomeomorph_symm_apply {X : Type*} [TopologicalSpace X]
    (ν : ContinuousValuation X) :
    (unrestrictedHomeomorph X).symm ν = ⟨ν, trivial⟩ :=
  rfl

end ValuationSpace

/-! ### 4. Pushforward Along Continuous Maps -/

namespace ContinuousValuation

section Map

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pushforward of a continuous valuation along a continuous map $f : X \to Y$, defined by
$(f_* \nu)(V) = \nu(f^{-1}(V))$. -/
@[expose] def map (f : C(X, Y)) (ν : ContinuousValuation X) : ContinuousValuation Y where
  toFun V := ν (Opens.comap f V)
  map_bot' := by simp
  modular' U V := by
    simpa [map_sup, map_inf] using ν.modular (Opens.comap f U) (Opens.comap f V)
  scottContinuous' :=
    UpperScottContinuous.comp
      (fun d _ _ W hW ↦ by
        have hWeq : W = sSup d := hW.unique (isLUB_sSup d)
        have hcomap_sSup : Opens.comap f (sSup d) = sSup (Opens.comap f '' d) := by
          ext x
          simp
        rw [hWeq, hcomap_sSup]
        exact isLUB_sSup (Opens.comap f '' d))
      ν.scottContinuous

/-- Definitional formula for `ContinuousValuation.map`. -/
theorem map_def (f : C(X, Y)) (ν : ContinuousValuation X) :
    ⇑(map f ν) = fun V : Opens Y ↦ ν (Opens.comap f V) :=
  rfl

/-- Evaluation of a pushforward valuation on an open set `V`. -/
@[simp, grind =]
theorem map_apply (f : C(X, Y)) (ν : ContinuousValuation X) (V : Opens Y) :
    map f ν V = ν (Opens.comap f V) :=
  rfl

/-- Preimage of a weak subbasic open set under pushforward `ContinuousValuation.map f`. -/
@[simp, grind =]
theorem preimage_map_weakSubbasic (f : C(X, Y)) (V : Opens Y) (r : NNReal) :
    map f ⁻¹' weakSubbasic V r = weakSubbasic (Opens.comap f V) r :=
  rfl

/-- Pushforward `ContinuousValuation.map f` is continuous for the weak topology. -/
theorem continuous_map (f : C(X, Y)) : Continuous (map f) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨V, r, rfl⟩
  rw [preimage_map_weakSubbasic]
  exact isOpen_weakSubbasic (Opens.comap f V) r

/-- Pushforward along the identity map is the identity. -/
@[simp, grind =]
theorem map_id (ν : ContinuousValuation X) : map (ContinuousMap.id X) ν = ν := by
  ext U
  rfl

/-- Pushforward is functorial with respect to composition of continuous maps. -/
@[simp, grind =]
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) (ν : ContinuousValuation X) :
    map (g.comp f) ν = map g (map f ν) := by
  ext W
  rfl

/-- Pushforward sends a Dirac valuation $\delta_x$ to $\delta_{f(x)}$. -/
@[simp, grind =]
theorem map_dirac (f : C(X, Y)) (x : X) : map f (dirac x) = dirac (f x) := by
  ext V
  rfl

/-- Pushforward preserves the zero valuation. -/
@[simp, grind =]
theorem map_zero (f : C(X, Y)) : map f 0 = 0 := by
  ext V
  rfl

/-- Pushforward is additive. -/
@[simp, grind =]
theorem map_add (f : C(X, Y)) (ν₁ ν₂ : ContinuousValuation X) :
    map f (ν₁ + ν₂) = map f ν₁ + map f ν₂ := by
  ext V
  rfl

/-- Pushforward commutes with `NNReal` scalar multiplication. -/
@[simp, grind =]
theorem map_smul (f : C(X, Y)) (c : NNReal) (ν : ContinuousValuation X) :
    map f (c • ν) = c • map f ν := by
  ext V
  rfl

/-- Pushforward is monotone with respect to the pointwise stochastic order. -/
theorem map_mono (f : C(X, Y)) : Monotone (map f) :=
  fun _ _ h V ↦ h (Opens.comap f V)

/-- Pushforward preserves boundedness. -/
theorem map_isBounded (f : C(X, Y)) {ν : ContinuousValuation X} (h : ν.IsBounded) :
    (map f ν).IsBounded := by
  simpa [IsBounded] using h

/-- Pushforward preserves subprobability valuations. -/
theorem map_isSubprobability (f : C(X, Y)) {ν : ContinuousValuation X} (h : ν.IsSubprobability) :
    (map f ν).IsSubprobability := by
  simpa [IsSubprobability] using h

/-- Pushforward preserves probability valuations. -/
theorem map_isProbability (f : C(X, Y)) {ν : ContinuousValuation X} (h : ν.IsProbability) :
    (map f ν).IsProbability := by
  simpa [IsProbability] using h

/-- Pushforward preserves the predicate of every `ValuationVariant`. -/
theorem map_satisfies (f : C(X, Y)) {v : ValuationVariant} {ν : ContinuousValuation X}
    (h : v.Satisfies ν) : v.Satisfies (map f ν) := by
  cases v with
  | unrestricted => trivial
  | subprob => exact map_isSubprobability f h
  | prob => exact map_isProbability f h

/-- Pushforward along a continuous map preserves tightness. -/
theorem map_isTight (f : C(X, Y)) {ν : ContinuousValuation X} (h : ν.IsTight) :
    (map f ν).IsTight := by
  intro r V hr
  obtain ⟨Q, hQcomp, hQsub, hQval⟩ := h r (Opens.comap f V) hr
  refine ⟨nhdsKer (f '' Q), hQcomp.nhdsKer_image f.continuous, ?_, ?_⟩
  · intro y hy
    obtain ⟨_, ⟨x, hxQ, rfl⟩, hyfx⟩ := mem_nhdsKer_iff_specializes.mp hy
    exact hyfx.mem_open V.isOpen (hQsub hxQ)
  · intro W hQW
    refine hQval (Opens.comap f W) fun x hxQ ↦ ?_
    exact hQW (subset_nhdsKer ⟨x, hxQ, rfl⟩)

end Map

end ContinuousValuation

end TopologicalSpace

/-! ### 5. Endofunctors on `TopCat` -/

namespace TopCat

open TopologicalSpace

universe u

/-- The continuous valuation endofunctor $V : \mathbf{Top} \to \mathbf{Top}$ sending $X$ to
`ContinuousValuation X` with the weak topology and $f$ to pushforward `ContinuousValuation.map`. -/
@[expose] def continuousValuationFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (ContinuousValuation X)
  map f := TopCat.ofHom ⟨ContinuousValuation.map f.hom, ContinuousValuation.continuous_map f.hom⟩
  map_id _ := TopCat.ext fun ν ↦ ContinuousValuation.map_id ν
  map_comp f g := TopCat.ext fun ν ↦ ContinuousValuation.map_comp g.hom f.hom ν

/-- Object action of `TopCat.continuousValuationFunctor`. -/
@[grind =]
theorem continuousValuationFunctor_obj (X : TopCat.{u}) :
    continuousValuationFunctor.obj X = TopCat.of (ContinuousValuation X) :=
  rfl

/-- Morphism evaluation of `TopCat.continuousValuationFunctor`. -/
@[simp, grind =]
theorem continuousValuationFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (ν : ContinuousValuation X) :
    continuousValuationFunctor.map f ν = ContinuousValuation.map f.hom ν :=
  rfl

/-- The bounded continuous valuation endofunctor $V_b : \mathbf{Top} \to \mathbf{Top}$. -/
@[expose] def boundedValuationFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (BoundedContinuousValuation X)
  map f := TopCat.ofHom
    ⟨fun ν ↦ ⟨ContinuousValuation.map f.hom ν.val, ContinuousValuation.map_isBounded f.hom
        ν.property⟩,
      ((ContinuousValuation.continuous_map f.hom).comp continuous_subtypeVal).subtype_mk _⟩
  map_id _ := TopCat.ext fun ν ↦ Subtype.ext (ContinuousValuation.map_id ν.val)
  map_comp f g := TopCat.ext fun ν ↦ Subtype.ext (ContinuousValuation.map_comp g.hom f.hom ν.val)

/-- Object action of `TopCat.boundedValuationFunctor`. -/
@[grind =]
theorem boundedValuationFunctor_obj (X : TopCat.{u}) :
    boundedValuationFunctor.obj X = TopCat.of (BoundedContinuousValuation X) :=
  rfl

/-- Morphism evaluation of `TopCat.boundedValuationFunctor`. -/
@[simp, grind =]
theorem boundedValuationFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (ν : BoundedContinuousValuation X) :
    (boundedValuationFunctor.map f ν).val = ContinuousValuation.map f.hom ν.val :=
  rfl

/-- The subprobability valuation endofunctor $V_{\le 1} : \mathbf{Top} \to \mathbf{Top}$. -/
@[expose] def subprobValuationFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (SubprobabilityValuation X)
  map f := TopCat.ofHom
    ⟨fun ν ↦
      ⟨ContinuousValuation.map f.hom ν.val, ContinuousValuation.map_isSubprobability f.hom
          ν.property⟩,
      ((ContinuousValuation.continuous_map f.hom).comp continuous_subtypeVal).subtype_mk _⟩
  map_id _ := TopCat.ext fun ν ↦ Subtype.ext (ContinuousValuation.map_id ν.val)
  map_comp f g := TopCat.ext fun ν ↦ Subtype.ext (ContinuousValuation.map_comp g.hom f.hom ν.val)

/-- Object action of `TopCat.subprobValuationFunctor`. -/
@[grind =]
theorem subprobValuationFunctor_obj (X : TopCat.{u}) :
    subprobValuationFunctor.obj X = TopCat.of (SubprobabilityValuation X) :=
  rfl

/-- Morphism evaluation of `TopCat.subprobValuationFunctor`. -/
@[simp, grind =]
theorem subprobValuationFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (ν : SubprobabilityValuation X) :
    (subprobValuationFunctor.map f ν).val = ContinuousValuation.map f.hom ν.val :=
  rfl

/-- The probability valuation endofunctor $V_1 : \mathbf{Top} \to \mathbf{Top}$. -/
@[expose] def probValuationFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (ProbabilityValuation X)
  map f := TopCat.ofHom
    ⟨fun ν ↦ ⟨ContinuousValuation.map f.hom ν.val, ContinuousValuation.map_isProbability f.hom
        ν.property⟩,
      ((ContinuousValuation.continuous_map f.hom).comp continuous_subtypeVal).subtype_mk _⟩
  map_id _ := TopCat.ext fun ν ↦ Subtype.ext (ContinuousValuation.map_id ν.val)
  map_comp f g := TopCat.ext fun ν ↦ Subtype.ext (ContinuousValuation.map_comp g.hom f.hom ν.val)

/-- Object action of `TopCat.probValuationFunctor`. -/
@[grind =]
theorem probValuationFunctor_obj (X : TopCat.{u}) :
    probValuationFunctor.obj X = TopCat.of (ProbabilityValuation X) :=
  rfl

/-- Morphism evaluation of `TopCat.probValuationFunctor`. -/
@[simp, grind =]
theorem probValuationFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (ν : ProbabilityValuation X) :
    (probValuationFunctor.map f ν).val = ContinuousValuation.map f.hom ν.val :=
  rfl

/-- Unified endofunctor $V_v : \mathbf{Top} \to \mathbf{Top}$ indexed by
`v : ValuationVariant`. -/
@[expose] def valuationVariantFunctor (v : ValuationVariant) : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (ValuationSpace v X)
  map f := TopCat.ofHom
    ⟨fun ν ↦ ⟨ContinuousValuation.map f.hom ν.val, ContinuousValuation.map_satisfies f.hom
        ν.property⟩,
      ((ContinuousValuation.continuous_map f.hom).comp continuous_subtypeVal).subtype_mk _⟩
  map_id _ := TopCat.ext fun ν ↦ Subtype.ext (ContinuousValuation.map_id ν.val)
  map_comp f g := TopCat.ext fun ν ↦ Subtype.ext (ContinuousValuation.map_comp g.hom f.hom ν.val)

/-- Object action of `TopCat.valuationVariantFunctor`. -/
@[grind =]
theorem valuationVariantFunctor_obj (v : ValuationVariant) (X : TopCat.{u}) :
    (valuationVariantFunctor v).obj X = TopCat.of (ValuationSpace v X) :=
  rfl

/-- Morphism evaluation of `TopCat.valuationVariantFunctor`. -/
@[simp, grind =]
theorem valuationVariantFunctor_map_apply (v : ValuationVariant) {X Y : TopCat.{u}} (f : X ⟶ Y)
    (ν : ValuationSpace v X) :
    ((valuationVariantFunctor v).map f ν).val = ContinuousValuation.map f.hom ν.val :=
  rfl

end TopCat

/-! ### 6. Non-Degenerate Witnesses -/

namespace TopologicalSpace

private lemma dirac_true_ne_dirac_false :
    (ContinuousValuation.dirac true : ContinuousValuation Bool) ≠
      ContinuousValuation.dirac false := by
  intro h
  let U : Opens Bool := ⟨{true}, isOpen_discrete _⟩
  have hU := DFunLike.congr_fun h U
  simp [U] at hU

/-- Non-degenerate witness: `ContinuousValuation Bool` is nontrivial. -/
theorem ContinuousValuation.nontrivial_bool : Nontrivial (ContinuousValuation Bool) :=
  ⟨⟨ContinuousValuation.dirac true, ContinuousValuation.dirac false, dirac_true_ne_dirac_false⟩⟩

/-- Non-degenerate witness: `BoundedContinuousValuation Bool` is nontrivial. -/
theorem BoundedContinuousValuation.nontrivial_bool :
    Nontrivial (BoundedContinuousValuation Bool) :=
  ⟨⟨⟨ContinuousValuation.dirac true, ContinuousValuation.isBounded_dirac true⟩,
    ⟨ContinuousValuation.dirac false, ContinuousValuation.isBounded_dirac false⟩,
    fun h ↦ dirac_true_ne_dirac_false (congrArg Subtype.val h)⟩⟩

/-- Non-degenerate witness: `SubprobabilityValuation Bool` is nontrivial. -/
theorem SubprobabilityValuation.nontrivial_bool :
    Nontrivial (SubprobabilityValuation Bool) :=
  ⟨⟨⟨ContinuousValuation.dirac true, ContinuousValuation.isSubprobability_dirac true⟩,
    ⟨ContinuousValuation.dirac false, ContinuousValuation.isSubprobability_dirac false⟩,
    fun h ↦ dirac_true_ne_dirac_false (congrArg Subtype.val h)⟩⟩

/-- Non-degenerate witness: `ProbabilityValuation Bool` is nontrivial. -/
theorem ProbabilityValuation.nontrivial_bool : Nontrivial (ProbabilityValuation Bool) :=
  ⟨⟨⟨ContinuousValuation.dirac true, ContinuousValuation.isProbability_dirac true⟩,
    ⟨ContinuousValuation.dirac false, ContinuousValuation.isProbability_dirac false⟩,
    fun h ↦ dirac_true_ne_dirac_false (congrArg Subtype.val h)⟩⟩

/-- Negative witness: `2 • dirac true` on `Bool` is bounded but not a subprobability valuation. -/
theorem ContinuousValuation.not_isSubprobability_two_smul_dirac_bool :
    ¬ ((2 : NNReal) • ContinuousValuation.dirac true : ContinuousValuation Bool).IsSubprobability :=
  by
    intro h
    rw [ContinuousValuation.isSubprobability_iff, ContinuousValuation.smul_apply,
      ContinuousValuation.dirac_apply] at h
    simp [ENNReal.smul_def] at h

/-- Negative witness: the zero valuation on `Bool` is a subprobability valuation but not a
probability valuation. -/
theorem ContinuousValuation.not_isProbability_zero_bool :
    ¬ (0 : ContinuousValuation Bool).IsProbability := by
  simp

end TopologicalSpace
