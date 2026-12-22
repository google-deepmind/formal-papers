module

public import PaperLib.Algebra.Module.AscentDescent
public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import TauCeti.Analysis.Fourier.Hardy.Index
public import TauCeti.Analysis.Fredholm.SelfAdjoint

import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Tactic.Module
import Mathlib.Topology.DerivedSet
import TauCeti.Analysis.Fredholm.FiniteRank
import TauCeti.Analysis.Fredholm.NormalForm.Basic
import TauCeti.Analysis.Fredholm.NormalForm.Determinant
import TauCeti.Analysis.Fredholm.NormalForm.Equivariant
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.Fredholm.SmallPerturbation
import TauCeti.Analysis.Fredholm.Transpose
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.Normed.Operator.Compact.Decomposition
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Bounded Weyl and Browder Operators, Essential Spectra, and Schechter--Weyl Theory

Refining invertibility to Fredholmness of index zero (`IsWeyl`) and Fredholmness with finite ascent
and descent (`IsBrowder`) yields `essentialSpectrum 𝕜 T ⊆ weylSpectrum 𝕜 T ⊆ browderSpectrum 𝕜 T ⊆
spectrum 𝕜 T`, together with Calkin identification, compactness, complex nonemptiness, compact
perturbation invariance, invertible-plus-finite-rank/compact characterizations, Schechter's and
Browder's intersection formulas, Weyl's theorem for self-adjoint Hilbert operators, and Hardy-shift
separations.

## Main declarations

* `ContinuousLinearMap.IsWeyl`, `ContinuousLinearMap.IsBrowder`,
  `ContinuousLinearMap.essentialSpectrum`, `ContinuousLinearMap.weylSpectrum`,
  `ContinuousLinearMap.browderSpectrum`,
  `ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk`
* `ContinuousLinearMap.isCompact_essentialSpectrum`, `ContinuousLinearMap.isCompact_weylSpectrum`,
  `ContinuousLinearMap.essentialSpectrum_nonempty`,
  `ContinuousLinearMap.browderSpectrum_add_of_isCompactOperator_of_commute`
* `ContinuousLinearMap.isWeyl_tfae`, `ContinuousLinearMap.isBrowder_tfae`,
  `ContinuousLinearMap.weylSpectrum_eq_iInter_compact`,
  `ContinuousLinearMap.browderSpectrum_eq_iInter_commute_compact`
* `ContinuousLinearMap.essentialSpectrum_eq_weylSpectrum_of_isSelfAdjoint`,
  `ContinuousLinearMap.mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint`,
  `ContinuousLinearMap.essentialSpectrum_ssubset_weylSpectrum_toeplitz_one`,
  `ContinuousLinearMap.weylSpectrum_ssubset_browderSpectrum_toeplitz_prodMap_adjoint`
-/

public section

open Filter Set Submodule Module.End
open scoped Topology ENNReal InnerProductSpace

namespace ContinuousLinearMap

/-! ### Bounded Weyl and Browder operators and essential spectra -/

section Definitions

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
  [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G]

/-- `T : E →L[𝕜] F` is a **Weyl operator** if it is Fredholm of index `0`. -/
def IsWeyl (T : E →L[𝕜] F) : Prop := T.IsFredholm ∧ T.index = 0

/-- Definitional unfolding of `ContinuousLinearMap.IsWeyl`. -/
theorem isWeyl_def (T : E →L[𝕜] F) : T.IsWeyl = (T.IsFredholm ∧ T.index = 0) := (rfl)

/-- Characterization of `T.IsWeyl` as Fredholmness with Fredholm index `0`. -/
@[simp, grind =] theorem isWeyl_iff {T : E →L[𝕜] F} :
    T.IsWeyl ↔ T.IsFredholm ∧ T.index = 0 := Iff.rfl

/-- Every bounded Weyl operator is Fredholm. -/
theorem IsWeyl.isFredholm {T : E →L[𝕜] F} (hT : T.IsWeyl) : T.IsFredholm := hT.1

/-- Every bounded Weyl operator has Fredholm index `0`. -/
theorem IsWeyl.index_eq_zero {T : E →L[𝕜] F} (hT : T.IsWeyl) : T.index = 0 := hT.2

/-- Underlying algebraic `LinearMap.IsWeylLinearMap` of a bounded Weyl operator. -/
theorem IsWeyl.isWeylLinearMap {T : E →L[𝕜] F} (hT : T.IsWeyl) :
    T.toLinearMap.IsWeylLinearMap := by
  rw [LinearMap.isWeylLinearMap_iff, LinearMap.isFredholmLinearMap_iff,
    LinearMap.hasFiniteKernel_iff, LinearMap.hasFiniteCokernel_iff, ← index_def]
  exact ⟨⟨hT.1.finite_ker, hT.1.finite_coker⟩, hT.2⟩

/-- The identity continuous linear map is a Weyl operator. -/
protected theorem IsWeyl.id : (ContinuousLinearMap.id 𝕜 E).IsWeyl := ⟨.id, index_id⟩

/-- Every continuous linear equivalence is a Weyl operator. -/
theorem _root_.ContinuousLinearEquiv.isWeyl (e : E ≃L[𝕜] F) : (e : E →L[𝕜] F).IsWeyl :=
  ⟨e.isFredholm, e.index_eq_zero⟩

/-- Every invertible continuous linear map is a Weyl operator. -/
theorem IsInvertible.isWeyl {T : E →L[𝕜] F} (hT : T.IsInvertible) : T.IsWeyl :=
  let ⟨e, he⟩ := hT; he ▸ e.isWeyl

/-- Postcomposing a Weyl operator with a continuous linear equivalence preserves `IsWeyl`. -/
theorem IsWeyl.equiv_comp {T : E →L[𝕜] F} (hT : T.IsWeyl) (e : F ≃L[𝕜] G) :
    ((e : F →L[𝕜] G).comp T).IsWeyl := ⟨hT.1.equiv_comp e, (index_equiv_comp T e).trans hT.2⟩

/-- Precomposing a Weyl operator with a continuous linear equivalence preserves `IsWeyl`. -/
theorem IsWeyl.comp_equiv {T : E →L[𝕜] F} (hT : T.IsWeyl) (e : G ≃L[𝕜] E) :
    (T.comp (e : G →L[𝕜] E)).IsWeyl := ⟨hT.1.comp_equiv e, (index_comp_equiv T e).trans hT.2⟩

/-- Negating a Weyl operator preserves `IsWeyl`. -/
theorem IsWeyl.neg [IsTopologicalAddGroup F] {T : E →L[𝕜] F} (hT : T.IsWeyl) : (-T).IsWeyl :=
  ⟨hT.1.neg, (index_neg T).trans hT.2⟩

/-- Negation invariance of `ContinuousLinearMap.IsWeyl`. -/
theorem isWeyl_neg_iff [IsTopologicalAddGroup F] {T : E →L[𝕜] F} :
    (-T).IsWeyl ↔ T.IsWeyl := ⟨fun h ↦ neg_neg T ▸ h.neg, IsWeyl.neg⟩

/-- Nonzero scalar multiples of Weyl operators are Weyl operators. -/
theorem IsWeyl.smul [ContinuousConstSMul 𝕜 F] {T : E →L[𝕜] F} (hT : T.IsWeyl) {c : 𝕜}
    (hc : c ≠ 0) : (c • T).IsWeyl := ⟨hT.1.smul hc, (index_smul T hc).trans hT.2⟩

/-- `T : E →L[𝕜] E` is a **Browder operator** if it is Fredholm with finite ascent and descent. -/
def IsBrowder (T : E →L[𝕜] E) : Prop :=
  T.IsFredholm ∧ HasFiniteAscent (T : Module.End 𝕜 E) ∧ HasFiniteDescent (T : Module.End 𝕜 E)

/-- Definitional unfolding of `ContinuousLinearMap.IsBrowder`. -/
theorem isBrowder_def (T : E →L[𝕜] E) :
    T.IsBrowder = (T.IsFredholm ∧ HasFiniteAscent (T : Module.End 𝕜 E) ∧
      HasFiniteDescent (T : Module.End 𝕜 E)) := (rfl)

/-- Characterization of `T.IsBrowder` as Fredholmness with finite ascent and finite descent. -/
@[simp, grind =] theorem isBrowder_iff {T : E →L[𝕜] E} :
    T.IsBrowder ↔ T.IsFredholm ∧ HasFiniteAscent (T : Module.End 𝕜 E) ∧
      HasFiniteDescent (T : Module.End 𝕜 E) := Iff.rfl

/-- Every bounded Browder operator is Fredholm. -/
theorem IsBrowder.isFredholm {T : E →L[𝕜] E} (hT : T.IsBrowder) : T.IsFredholm := hT.1

/-- Every bounded Browder operator has finite ascent. -/
theorem IsBrowder.hasFiniteAscent {T : E →L[𝕜] E} (hT : T.IsBrowder) :
    HasFiniteAscent (T : Module.End 𝕜 E) := hT.2.1

/-- Every bounded Browder operator has finite descent. -/
theorem IsBrowder.hasFiniteDescent {T : E →L[𝕜] E} (hT : T.IsBrowder) :
    HasFiniteDescent (T : Module.End 𝕜 E) := hT.2.2

/-- Underlying algebraic `LinearMap.IsBrowderLinearMap` of a bounded Browder operator. -/
theorem IsBrowder.isBrowderLinearMap {T : E →L[𝕜] E} (hT : T.IsBrowder) :
    LinearMap.IsBrowderLinearMap (T : Module.End 𝕜 E) := by
  rw [LinearMap.isBrowderLinearMap_iff, LinearMap.isFredholmLinearMap_iff,
    LinearMap.hasFiniteKernel_iff, LinearMap.hasFiniteCokernel_iff]
  exact ⟨⟨hT.1.finite_ker, hT.1.finite_coker⟩, hT.2.1, hT.2.2⟩

/-- Every bounded Browder operator has Fredholm index `0`. -/
theorem IsBrowder.index_eq_zero {T : E →L[𝕜] E} (hT : T.IsBrowder) : T.index = 0 :=
  index_def T ▸ hT.isBrowderLinearMap.index_eq_zero

/-- Every bounded Browder operator is a Weyl operator. -/
theorem IsBrowder.isWeyl {T : E →L[𝕜] E} (hT : T.IsBrowder) : T.IsWeyl := ⟨hT.1, hT.index_eq_zero⟩

/-- For a bounded Browder operator, ascent and descent coincide. -/
theorem IsBrowder.ascent_eq_descent {T : E →L[𝕜] E} (hT : T.IsBrowder) :
    ascent (T : Module.End 𝕜 E) = descent (T : Module.End 𝕜 E) :=
  Module.End.ascent_eq_descent hT.2.1 hT.2.2

/-- The identity continuous linear endomorphism is a Browder operator. -/
protected theorem IsBrowder.id : (ContinuousLinearMap.id 𝕜 E).IsBrowder :=
  ⟨.id, (ascent_lt_top_iff (1 : Module.End 𝕜 E)).mp (by simp),
    (descent_lt_top_iff (1 : Module.End 𝕜 E)).mp (by simp)⟩

/-- Every invertible continuous linear endomorphism is a Browder operator. -/
theorem IsInvertible.isBrowder {T : E →L[𝕜] E} (hT : T.IsInvertible) : T.IsBrowder := by
  obtain ⟨e, rfl⟩ := hT
  have ha := (ascent_eq_zero_iff ((e : E →L[𝕜] E) : Module.End 𝕜 E)).mpr
    (LinearMap.ker_eq_bot.mpr e.injective)
  have hd := (descent_eq_zero_iff ((e : E →L[𝕜] E) : Module.End 𝕜 E)).mpr
    (LinearMap.range_eq_top.mpr e.surjective)
  exact ⟨e.isFredholm, (ascent_lt_top_iff _).mp (ha ▸ ENat.natCast_lt_top 0),
    (descent_lt_top_iff _).mp (hd ▸ ENat.natCast_lt_top 0)⟩

/-- Every unit in `E →L[𝕜] E` is a Browder operator. -/
theorem _root_.IsUnit.isBrowder {T : E →L[𝕜] E} (hT : IsUnit T) : T.IsBrowder :=
  let ⟨u, hu⟩ := hT; hu ▸ (IsInvertible.of_inverse u.val_inv u.inv_val).isBrowder

/-- Every unit in `E →L[𝕜] E` is a Weyl operator. -/
theorem _root_.IsUnit.isWeyl {T : E →L[𝕜] E} (hT : IsUnit T) : T.IsWeyl := hT.isBrowder.isWeyl

/-- Negating a Browder operator preserves `IsBrowder`. -/
theorem IsBrowder.neg [IsTopologicalAddGroup E] {T : E →L[𝕜] E} (hT : T.IsBrowder) :
    (-T).IsBrowder :=
  ⟨hT.1.neg,
    by rw [← ascent_lt_top_iff, toLinearMap_neg, ascent_neg, ascent_lt_top_iff]; exact hT.2.1,
    by rw [← descent_lt_top_iff, toLinearMap_neg, descent_neg, descent_lt_top_iff]; exact hT.2.2⟩

/-- Negation invariance of `ContinuousLinearMap.IsBrowder`. -/
theorem isBrowder_neg_iff [IsTopologicalAddGroup E] {T : E →L[𝕜] E} :
    (-T).IsBrowder ↔ T.IsBrowder := ⟨fun h ↦ neg_neg T ▸ h.neg, IsBrowder.neg⟩

/-- Nonzero scalar multiples of Browder operators are Browder operators. -/
theorem IsBrowder.smul [ContinuousConstSMul 𝕜 E] {T : E →L[𝕜] E} (hT : T.IsBrowder) {c : 𝕜}
    (hc : c ≠ 0) : (c • T).IsBrowder := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hT.2
  refine ⟨hT.1.smul hc, ⟨p, ?_⟩, ⟨q, ?_⟩⟩
  · rw [hasAscentAt_iff, toLinearMap_smul, smul_pow, smul_pow,
      LinearMap.ker_smul _ _ (pow_ne_zero p hc), LinearMap.ker_smul _ _ (pow_ne_zero (p + 1) hc)]
    exact hp
  · rw [hasDescentAt_iff, toLinearMap_smul, smul_pow, smul_pow,
      LinearMap.range_smul _ _ (pow_ne_zero q hc),
      LinearMap.range_smul _ _ (pow_ne_zero (q + 1) hc)]
    exact hq

end Definitions

section EssentialSpectraDefs

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

variable (𝕜) in
/-- The **Fredholm essential spectrum** `σ_ess(T)` of `T : E →L[𝕜] E` over `𝕜`. -/
def essentialSpectrum (T : E →L[𝕜] E) : Set 𝕜 := {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsFredholm}

/-- Definitional unfolding of `ContinuousLinearMap.essentialSpectrum`. -/
theorem essentialSpectrum_def (T : E →L[𝕜] E) :
    essentialSpectrum 𝕜 T = {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsFredholm} := (rfl)

/-- Membership in `essentialSpectrum 𝕜 T`: `μ ∈ σ_ess(T)` iff `T - μ • 1` is not Fredholm. -/
@[simp, grind =] theorem mem_essentialSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ essentialSpectrum 𝕜 T ↔ ¬ (T - μ • (1 : E →L[𝕜] E)).IsFredholm := Iff.rfl

variable (𝕜) in
/-- The **Weyl spectrum** `σ_W(T)` of `T : E →L[𝕜] E` over `𝕜`. -/
def weylSpectrum (T : E →L[𝕜] E) : Set 𝕜 := {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsWeyl}

/-- Definitional unfolding of `ContinuousLinearMap.weylSpectrum`. -/
theorem weylSpectrum_def (T : E →L[𝕜] E) :
    weylSpectrum 𝕜 T = {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsWeyl} := (rfl)

/-- Membership in `weylSpectrum 𝕜 T`: `μ ∈ σ_W(T)` iff `T - μ • 1` is not Weyl. -/
@[simp, grind =] theorem mem_weylSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ weylSpectrum 𝕜 T ↔ ¬ (T - μ • (1 : E →L[𝕜] E)).IsWeyl := Iff.rfl

variable (𝕜) in
/-- The **Browder spectrum** `σ_B(T)` of `T : E →L[𝕜] E` over `𝕜`. -/
def browderSpectrum (T : E →L[𝕜] E) : Set 𝕜 := {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsBrowder}

/-- Definitional unfolding of `ContinuousLinearMap.browderSpectrum`. -/
theorem browderSpectrum_def (T : E →L[𝕜] E) :
    browderSpectrum 𝕜 T = {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsBrowder} := (rfl)

/-- Membership in `browderSpectrum 𝕜 T`: `μ ∈ σ_B(T)` iff `T - μ • 1` is not Browder. -/
@[simp, grind =] theorem mem_browderSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ browderSpectrum 𝕜 T ↔ ¬ (T - μ • (1 : E →L[𝕜] E)).IsBrowder := Iff.rfl

/-- `0 ∈ essentialSpectrum 𝕜 T` iff `T` is not Fredholm. -/
theorem zero_mem_essentialSpectrum_iff {T : E →L[𝕜] E} :
    (0 : 𝕜) ∈ essentialSpectrum 𝕜 T ↔ ¬ T.IsFredholm := by simp

/-- `0 ∈ weylSpectrum 𝕜 T` iff `T` is not a Weyl operator. -/
theorem zero_mem_weylSpectrum_iff {T : E →L[𝕜] E} :
    (0 : 𝕜) ∈ weylSpectrum 𝕜 T ↔ ¬ T.IsWeyl := by simp

/-- `0 ∈ browderSpectrum 𝕜 T` iff `T` is not a Browder operator. -/
theorem zero_mem_browderSpectrum_iff {T : E →L[𝕜] E} :
    (0 : 𝕜) ∈ browderSpectrum 𝕜 T ↔ ¬ T.IsBrowder := by simp

/-- The Fredholm essential spectrum is contained in the Weyl spectrum. -/
theorem essentialSpectrum_subset_weylSpectrum (T : E →L[𝕜] E) :
    essentialSpectrum 𝕜 T ⊆ weylSpectrum 𝕜 T := fun _ hμ hW ↦ hμ hW.isFredholm

/-- The Weyl spectrum is contained in the Browder spectrum. -/
theorem weylSpectrum_subset_browderSpectrum (T : E →L[𝕜] E) :
    weylSpectrum 𝕜 T ⊆ browderSpectrum 𝕜 T := fun _ hμ hB ↦ hμ hB.isWeyl

/-- The Fredholm essential spectrum is contained in the Browder spectrum. -/
theorem essentialSpectrum_subset_browderSpectrum (T : E →L[𝕜] E) :
    essentialSpectrum 𝕜 T ⊆ browderSpectrum 𝕜 T :=
  (essentialSpectrum_subset_weylSpectrum T).trans (weylSpectrum_subset_browderSpectrum T)

/-- The Browder spectrum is contained in the algebra spectrum `spectrum 𝕜 T`. -/
theorem browderSpectrum_subset_spectrum (T : E →L[𝕜] E) :
    browderSpectrum 𝕜 T ⊆ spectrum 𝕜 T := fun μ hμ ↦ spectrum.mem_iff.mpr fun hu ↦ by
  rw [Algebra.algebraMap_eq_smul_one] at hu
  exact hμ (neg_sub (μ • (1 : E →L[𝕜] E)) T ▸ hu.neg.isBrowder)

/-- The Weyl spectrum is contained in the algebra spectrum `spectrum 𝕜 T`. -/
theorem weylSpectrum_subset_spectrum (T : E →L[𝕜] E) : weylSpectrum 𝕜 T ⊆ spectrum 𝕜 T :=
  (weylSpectrum_subset_browderSpectrum T).trans (browderSpectrum_subset_spectrum T)

/-- The Fredholm essential spectrum is contained in the algebra spectrum `spectrum 𝕜 T`. -/
theorem essentialSpectrum_subset_spectrum (T : E →L[𝕜] E) : essentialSpectrum 𝕜 T ⊆ spectrum 𝕜 T :=
  (essentialSpectrum_subset_weylSpectrum T).trans (weylSpectrum_subset_spectrum T)

end EssentialSpectraDefs

/-! ### Closure properties of Weyl and Browder operators -/

section Closure

section Composition

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [T2Space E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [T2Space F]
  [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G] [IsTopologicalAddGroup G]
  [ContinuousSMul 𝕜 G] [T2Space G]

/-- Bounded Weyl operators are closed under composition. -/
theorem IsWeyl.comp {S : F →L[𝕜] G} {T : E →L[𝕜] F} (hS : S.IsWeyl) (hT : T.IsWeyl) :
    (S.comp T).IsWeyl := by
  have hcomp : index (S.comp T) = index S + index T := by
    simpa only [index_def, toLinearMap_comp] using hS.1.index_comp hT.1
  exact ⟨hS.1.comp hT.1, by rw [hcomp, hS.2, hT.2, add_zero]⟩

/-- Finite-rank perturbations of Weyl operators remain Weyl operators. -/
theorem IsWeyl.add_hasFiniteRange {T R : E →L[𝕜] F} (hT : T.IsWeyl)
    (hR : LinearMap.HasFiniteRange R.toLinearMap) : (T + R).IsWeyl :=
  ⟨hT.1.add_hasFiniteRange hR, (index_add_of_hasFiniteRange hT.1 hR).trans hT.2⟩

/-- Commuting bounded Browder endomorphisms are closed under composition. -/
theorem IsBrowder.comp_of_commute {S T : E →L[𝕜] E} (hST : Commute S T)
    (hS : S.IsBrowder) (hT : T.IsBrowder) : (S.comp T).IsBrowder := by
  obtain ⟨⟨p, hp⟩, ⟨r, hr⟩⟩ := hS.2; obtain ⟨⟨q, hq⟩, ⟨s, hs⟩⟩ := hT.2
  have hcomm : Commute (S : Module.End 𝕜 E) (T : Module.End 𝕜 E) :=
    congrArg ContinuousLinearMap.toLinearMap hST.eq
  exact ⟨hS.1.comp hT.1, ⟨max p q, hasAscentAt_mul_of_commute hcomm hp hq⟩,
    ⟨max r s, hasDescentAt_mul_of_commute hcomm hr hs⟩⟩

end Composition

section ProdMap

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E₁] [TopologicalSpace E₁] [Module 𝕜 E₁] [IsTopologicalAddGroup E₁]
  [AddCommGroup E₂] [TopologicalSpace E₂] [Module 𝕜 E₂] [IsTopologicalAddGroup E₂]
  [AddCommGroup F₁] [TopologicalSpace F₁] [Module 𝕜 F₁]
  [AddCommGroup F₂] [TopologicalSpace F₂] [Module 𝕜 F₂]

/-- Direct products of bounded Weyl operators are Weyl operators. -/
theorem IsWeyl.prodMap {T : E₁ →L[𝕜] F₁} {S : E₂ →L[𝕜] F₂}
    (hT : T.IsWeyl) (hS : S.IsWeyl) : (T.prodMap S).IsWeyl := by
  have := hT.1.finite_ker; have := hS.1.finite_ker
  have := hT.1.finite_coker; have := hS.1.finite_coker
  exact ⟨hT.1.prodMap hS.1, by rw [index_prodMap T S, hT.2, hS.2, add_zero]⟩

/-- Direct products of bounded Browder operators are Browder operators. -/
theorem IsBrowder.prodMap {T : E₁ →L[𝕜] E₁} {S : E₂ →L[𝕜] E₂}
    (hT : T.IsBrowder) (hS : S.IsBrowder) : (T.prodMap S).IsBrowder :=
  ⟨hT.1.prodMap hS.1,
    by rw [← ascent_lt_top_iff, coe_prodMap, ascent_prodMap, max_lt_iff]
       exact ⟨(ascent_lt_top_iff _).mpr hT.2.1, (ascent_lt_top_iff _).mpr hS.2.1⟩,
    by rw [← descent_lt_top_iff, coe_prodMap, descent_prodMap, max_lt_iff]
       exact ⟨(descent_lt_top_iff _).mpr hT.2.2, (descent_lt_top_iff _).mpr hS.2.2⟩⟩

end ProdMap

/-- The Hilbert adjoint of a Weyl operator between Hilbert spaces is a Weyl operator. -/
theorem IsWeyl.adjoint {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT : T.IsWeyl) : (adjoint T).IsWeyl :=
  ⟨hT.1.adjoint, by rw [index_adjoint T hT.1, hT.2, neg_zero]⟩

/-- Hilbert-space adjoint invariance of `ContinuousLinearMap.IsWeyl`. -/
theorem isWeyl_adjoint_iff {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} : (adjoint T).IsWeyl ↔ T.IsWeyl :=
  ⟨fun h ↦ by simpa using h.adjoint, IsWeyl.adjoint⟩

/-- The Banach transpose `ContinuousLinearMap.precomp` of a Weyl operator is a Weyl operator. -/
theorem IsWeyl.precomp {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} (hT : T.IsWeyl) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsWeyl := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  exact ⟨hT.1.precomp, by rw [index_precomp hT.1, hT.2, neg_zero]⟩

end Closure

/-! ### Calkin spectrum identification, compactness, and compact perturbation invariance -/

section CalkinAndCompactness

section Closedness

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- On a Banach space over a complete scalar field, `essentialSpectrum 𝕜 T` is closed in `𝕜`. -/
theorem isClosed_essentialSpectrum (T : E →L[𝕜] E) : IsClosed (essentialSpectrum 𝕜 T) := by
  rw [essentialSpectrum_def]
  exact isOpen_setOfPred_isFredholm.isClosed_compl.preimage (by fun_prop)

/-- On a Banach space over a complete scalar field, `weylSpectrum 𝕜 T` is closed in `𝕜`. -/
theorem isClosed_weylSpectrum (T : E →L[𝕜] E) : IsClosed (weylSpectrum 𝕜 T) := by
  have heq : weylSpectrum 𝕜 T =
      (fun μ : 𝕜 ↦ T - μ • (1 : E →L[𝕜] E)) ⁻¹' {A : E →L[𝕜] E | A.IsFredholm ∧ A.index = 0}ᶜ := by
    ext μ; simp [mem_weylSpectrum_iff, isWeyl_iff]
  exact heq ▸ (TauCeti.isOpen_setOf_isFredholm_index_eq 0).isClosed_compl.preimage (by fun_prop)

end Closedness

section RCLikeBanach

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Compact perturbations of Weyl operators on Banach spaces remain Weyl operators. -/
theorem IsWeyl.add_of_isCompactOperator {T K : E →L[𝕜] E} (hT : T.IsWeyl)
    (hK : IsCompactOperator K) : (T + K).IsWeyl := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  exact ⟨hT.1.add_of_isCompactOperator hK, (index_add_of_isCompactOperator hT.1 hK).trans hT.2⟩

/-- **Calkin identification of the essential spectrum**: on a real or complex Banach space `E`,
`essentialSpectrum 𝕜 T = spectrum 𝕜 (calkinMk 𝕜 E T)`. -/
@[simp] theorem essentialSpectrum_eq_spectrum_calkinMk (T : E →L[𝕜] E) :
    essentialSpectrum 𝕜 T = spectrum 𝕜 (calkinMk 𝕜 E T) := by
  ext μ
  rw [mem_essentialSpectrum_iff, spectrum.mem_iff, not_iff_not, ← isUnit_calkinMk_iff_isFredholm]
  have heq : algebraMap 𝕜 (CalkinAlgebra 𝕜 E) μ - calkinMk 𝕜 E T = -calkinMk 𝕜 E (T - μ • 1) := by
    rw [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, map_one, neg_sub]
  rw [heq, IsUnit.neg_iff]

/-- Every element of `weylSpectrum 𝕜 T` is bounded in norm by `T.essentialNorm`. -/
theorem norm_le_essentialNorm_of_mem_weylSpectrum {T : E →L[𝕜] E} {μ : 𝕜}
    (hμ : μ ∈ weylSpectrum 𝕜 T) : ‖μ‖ ≤ T.essentialNorm := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  by_contra! hlt
  obtain ⟨K, hK, hTK⟩ := essentialNorm_lt_iff.mp hlt
  have hres : μ ∈ resolventSet 𝕜 (T - K) := mem_resolventSet_of_norm_lt hTK
  have hunit : IsUnit ((T - K) - μ • 1) := by
    rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one] at hres
    simpa only [neg_sub] using hres.neg
  have hrw : T - μ • (1 : E →L[𝕜] E) = ((T - K) - μ • 1) + K := by abel
  exact hμ (hrw ▸ hunit.isWeyl.add_of_isCompactOperator hK)

/-- Every element of `essentialSpectrum 𝕜 T` is bounded in norm by `T.essentialNorm`. -/
theorem norm_le_essentialNorm_of_mem_essentialSpectrum {T : E →L[𝕜] E} {μ : 𝕜}
    (hμ : μ ∈ essentialSpectrum 𝕜 T) : ‖μ‖ ≤ T.essentialNorm :=
  norm_le_essentialNorm_of_mem_weylSpectrum (essentialSpectrum_subset_weylSpectrum T hμ)

/-- On a real or complex Banach space, `weylSpectrum 𝕜 T` is compact. -/
theorem isCompact_weylSpectrum (T : E →L[𝕜] E) : IsCompact (weylSpectrum 𝕜 T) := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  have hb : Bornology.IsBounded (weylSpectrum 𝕜 T) :=
    (Metric.isBounded_closedBall (x := (0 : 𝕜)) (r := T.essentialNorm)).subset fun μ hμ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        norm_le_essentialNorm_of_mem_weylSpectrum hμ
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_weylSpectrum T) hb

/-- On a real or complex Banach space, `essentialSpectrum 𝕜 T` is compact. -/
theorem isCompact_essentialSpectrum (T : E →L[𝕜] E) : IsCompact (essentialSpectrum 𝕜 T) := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  exact (isCompact_weylSpectrum T).of_isClosed_subset (isClosed_essentialSpectrum T)
    (essentialSpectrum_subset_weylSpectrum T)

/-- Compact perturbation invariance of the Fredholm essential spectrum. -/
theorem essentialSpectrum_add_of_isCompactOperator (T : E →L[𝕜] E) {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) : essentialSpectrum 𝕜 (T + K) = essentialSpectrum 𝕜 T := by
  rw [essentialSpectrum_eq_spectrum_calkinMk, essentialSpectrum_eq_spectrum_calkinMk,
    map_add, calkinMk_eq_zero_iff.mpr hK, add_zero]

/-- Compact perturbation invariance of the Weyl spectrum. -/
@[simp] theorem weylSpectrum_add_of_isCompactOperator (T : E →L[𝕜] E) {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) : weylSpectrum 𝕜 (T + K) = weylSpectrum 𝕜 T := by
  have hsub {A B : E →L[𝕜] E} (hB : IsCompactOperator B) {μ : 𝕜}
      (h : ((A + B) - μ • 1).IsWeyl) : (A - μ • 1).IsWeyl := by
    have hrw : A - μ • (1 : E →L[𝕜] E) = ((A + B) - μ • 1) + -B := by abel
    exact hrw ▸ h.add_of_isCompactOperator (by simpa only [FunLike.coe_neg] using hB.neg)
  have hnegK : IsCompactOperator (-K : E →L[𝕜] E) := by
    simpa only [FunLike.coe_neg] using hK.neg
  ext μ; rw [mem_weylSpectrum_iff, mem_weylSpectrum_iff, not_iff_not]
  exact ⟨hsub hK, fun h ↦ hsub hnegK (by simpa using h)⟩

end RCLikeBanach

section ComplexNonempty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- On an infinite-dimensional complex Banach space `E`, `essentialSpectrum ℂ T` is nonempty. -/
theorem essentialSpectrum_nonempty (hE : ¬ FiniteDimensional ℂ E) (T : E →L[ℂ] E) :
    (essentialSpectrum ℂ T).Nonempty := by
  have : Nontrivial (CalkinAlgebra ℂ E) := nontrivial_calkinAlgebra_of_not_finiteDimensional hE
  rw [essentialSpectrum_eq_spectrum_calkinMk]; exact spectrum.nonempty (calkinMk ℂ E T)

/-- On an infinite-dimensional complex Banach space `E`, `weylSpectrum ℂ T` is nonempty. -/
theorem weylSpectrum_nonempty (hE : ¬ FiniteDimensional ℂ E) (T : E →L[ℂ] E) :
    (weylSpectrum ℂ T).Nonempty :=
  (essentialSpectrum_nonempty hE T).mono (essentialSpectrum_subset_weylSpectrum T)

/-- On an infinite-dimensional complex Banach space `E`, `browderSpectrum ℂ T` is nonempty. -/
theorem browderSpectrum_nonempty (hE : ¬ FiniteDimensional ℂ E) (T : E →L[ℂ] E) :
    (browderSpectrum ℂ T).Nonempty :=
  (weylSpectrum_nonempty hE T).mono (weylSpectrum_subset_browderSpectrum T)

end ComplexNonempty

end CalkinAndCompactness

/-! ### Perturbation characterizations, Schechter's theorem, and Browder's formula -/

section PerturbationAndSchechter

private lemma exists_isUnit_add_finiteRange_of_weyl {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {A : E →L[𝕜] E}
    (hF : A.IsFredholm) (hind : A.index = 0) :
    ∃ U R : E →L[𝕜] E, IsUnit U ∧ LinearMap.HasFiniteRange R.toLinearMap ∧ A = U + R := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨pkg⟩ := hF.nonempty_fredholmPackage
  have := pkg.decDom.finite_X₀; have := pkg.decCodom.finite_X₀; have := hF.finite_coker
  have hfr_eq : Module.finrank 𝕜 pkg.decDom.X₀ = Module.finrank 𝕜 pkg.decCodom.X₀ := by
    have hidx := A.index_eq_finrank_sub
    have hcod := (quotientEquivOfIsCompl _ _ pkg.decCodom.isTopCompl.isCompl).finrank_eq
    rw [pkg.ker_eq, pkg.range_eq] at *; omega
  let e₀ : pkg.decDom.X₀ ≃L[𝕜] pkg.decCodom.X₀ :=
    (LinearEquiv.ofFinrankEq _ _ hfr_eq).toContinuousLinearEquiv
  let eU : E ≃L[𝕜] E := pkg.normalFormEquivL.trans <|
    ((ContinuousLinearEquiv.refl 𝕜 pkg.decCodom.X₁).prodCongr e₀).trans
      (Submodule.prodEquivOfIsTopCompl _ _ pkg.decCodom.isTopCompl)
  let π₀ : E →L[𝕜] pkg.decDom.X₀ :=
    pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm
  let R₀ : E →L[𝕜] E :=
    pkg.decCodom.X₀.subtypeL ∘L (e₀ : pkg.decDom.X₀ →L[𝕜] pkg.decCodom.X₀) ∘L π₀
  have hR₀ : LinearMap.range R₀.toLinearMap ≤ pkg.decCodom.X₀ := by
    rintro _ ⟨x, rfl⟩; exact (e₀ (π₀ x)).property
  have : FiniteDimensional 𝕜 (LinearMap.range (-R₀).toLinearMap) := by
    rw [toLinearMap_neg, LinearMap.range_neg]; exact Submodule.finiteDimensional_of_le hR₀
  have heq : A = (eU : E →L[𝕜] E) + -R₀ := ContinuousLinearMap.ext fun x ↦ by
    have hUx : eU x = (pkg.decCodom.proj (A x) : E) + (e₀ (π₀ x) : E) := by
      change Submodule.prodEquivOfIsTopCompl _ _ pkg.decCodom.isTopCompl
        ((pkg.normalFormEquivL x).1, e₀ ((pkg.normalFormEquivL x).2)) = _
      rw [pkg.normalFormEquivL_fst, pkg.normalFormEquivL_snd, Submodule.coe_prodEquivOfIsTopCompl,
        Submodule.coe_prodEquivOfIsCompl']
    have hAx : (pkg.decCodom.proj (A x) : E) = A x := congrArg Subtype.val
      (Submodule.projectionOntoL_apply_left pkg.decCodom.isTopCompl ⟨A x, pkg.range_eq ▸ ⟨x, rfl⟩⟩)
    rw [add_apply, neg_apply]; change A x = eU x + -(e₀ (π₀ x) : E)
    rw [hUx, hAx, add_neg_cancel_right]
  exact ⟨(eU : E →L[𝕜] E), -R₀,
    ⟨⟨eU, eU.symm, ContinuousLinearMap.ext eU.right_inv, ContinuousLinearMap.ext eU.left_inv⟩, rfl⟩,
    Module.Finite.iff_fg.mp inferInstance, heq⟩

/-- Finite-rank perturbation characterization of bounded Weyl operators. -/
theorem isWeyl_iff_exists_isUnit_add_hasFiniteRange {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {A : E →L[𝕜] E} :
    A.IsWeyl ↔ ∃ U R : E →L[𝕜] E, IsUnit U ∧ LinearMap.HasFiniteRange R.toLinearMap ∧ A = U + R :=
  ⟨fun ⟨hF, hind⟩ ↦ exists_isUnit_add_finiteRange_of_weyl hF hind, fun ⟨U, R, hU, hR, hA⟩ ↦ by
    let _ := IsRCLikeNormedField.rclike 𝕜; exact hA ▸ hU.isWeyl.add_hasFiniteRange hR⟩

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma hasFiniteAscent_and_descent_of_isUnit_add_compact_commute
    {U K : E →L[𝕜] E} (hU : IsUnit U) (hK : IsCompactOperator K) (hcomm : Commute U K) :
    HasFiniteAscent (U + K : Module.End 𝕜 E) ∧ HasFiniteDescent (U + K : Module.End 𝕜 E) := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨u, rfl⟩ := hU
  let C : E →L[𝕜] E := -(u.inv * K)
  have hC : IsCompactOperator C := by
    have hmul : IsCompactOperator (u.inv * K : E →L[𝕜] E) := hK.clm_comp u.inv
    simpa only [C, FunLike.coe_neg] using hmul.neg
  obtain ⟨p, hp, _⟩ := hC.exists_stable_ker_range_pow_one_sub
  have hUK_eq : (u.val + K : E →L[𝕜] E) = u.val * (1 - C) := by simp [C, mul_add, ← mul_assoc]
  have hcomm_uC : Commute (u.val : E →L[𝕜] E) (1 - C) :=
    Commute.sub_right (Commute.one_right _) <| Commute.neg_right_iff.mpr <| by
      calc u.val * (u.inv * K) = K := by rw [← mul_assoc, u.val_inv, one_mul]
        _ = u.inv * (u.val * K) := by rw [← mul_assoc, u.inv_val, one_mul]
        _ = (u.inv * K) * u.val := by rw [hcomm.eq, mul_assoc]
  obtain ⟨⟨q, hq⟩, ⟨r, hr⟩⟩ := (IsInvertible.of_inverse u.val_inv u.inv_val).isBrowder.2
  have hf_eq : ((u.val + K : E →L[𝕜] E) : Module.End 𝕜 E) =
      (u.val : Module.End 𝕜 E) * ((1 - C : E →L[𝕜] E) : Module.End 𝕜 E) := by rw [hUK_eq]; rfl
  have hf_comm : Commute (u.val : Module.End 𝕜 E) ((1 - C : E →L[𝕜] E) : Module.End 𝕜 E) :=
    congrArg ContinuousLinearMap.toLinearMap hcomm_uC.eq
  change HasFiniteAscent (((u.val + K : E →L[𝕜] E) : Module.End 𝕜 E)) ∧
    HasFiniteDescent (((u.val + K : E →L[𝕜] E) : Module.End 𝕜 E))
  rw [hf_eq]
  exact ⟨⟨max q p, hasAscentAt_mul_of_commute hf_comm hq (hp (p + 1) (Nat.le_succ p)).1.symm⟩,
    ⟨max r p, hasDescentAt_mul_of_commute hf_comm hr (hp (p + 1) (Nat.le_succ p)).2.symm⟩⟩

private lemma isUnit_mul_one_sub_add_projectionL {A : E →L[𝕜] E} {p : ℕ}
    (hap : HasAscentAt (A : Module.End 𝕜 E) p) (hdp : HasDescentAt (A : Module.End 𝕜 E) p)
    (hc : (LinearMap.ker ((A : Module.End 𝕜 E) ^ p)).IsTopCompl
      (LinearMap.range ((A : Module.End 𝕜 E) ^ p))) :
    IsUnit (A * (1 - (LinearMap.ker ((A : Module.End 𝕜 E) ^ p)).projectionL
      (LinearMap.range ((A : Module.End 𝕜 E) ^ p)) hc) +
      (LinearMap.ker ((A : Module.End 𝕜 E) ^ p)).projectionL
      (LinearMap.range ((A : Module.End 𝕜 E) ^ p)) hc) := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  let N := LinearMap.range ((A : Module.End 𝕜 E) ^ p)
  let P : E →L[𝕜] E := (LinearMap.ker ((A : Module.End 𝕜 E) ^ p)).projectionL N hc
  have hP : P * P = P := Submodule.isIdempotentElem_projectionL hc
  have hPN : P.ker = N := Submodule.ker_projectionL hc
  have hcomm := (Commute.refl (A : Module.End 𝕜 E)).pow_right p
  have h1P (v : E) : (1 - P) v ∈ N := by
    rw [← hPN, LinearMap.mem_ker]; change (P * (1 - P)) v = 0
    rw [mul_sub, mul_one, hP, sub_self, zero_apply]
  refine isUnit_iff_bijective.mpr ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
  · set z := x - y
    have h0 : P z + A ((1 - P) z) = 0 := by
      have hu : (A * (1 - P) + P) z = 0 := by rw [map_sub, hxy, sub_self]
      rwa [add_apply, _root_.mul_apply_eq_comp, add_comm] at hu
    have hAn : A ((1 - P) z) ∈ N := by
      obtain ⟨w, hw⟩ := h1P z
      exact ⟨A w, by simpa [_root_.mul_apply_eq_comp, hw] using
        (LinearMap.congr_fun hcomm.eq w).symm⟩
    have hPz0 : P z = 0 := Submodule.disjoint_def.mp hc.isCompl.disjoint (P z)
      (Submodule.range_projectionL hc ▸ ⟨z, rfl⟩)
      (eq_neg_of_add_eq_zero_left h0 ▸ N.neg_mem hAn)
    rw [hPz0, zero_add] at h0
    have hn0 : (1 - P) z = 0 := Submodule.disjoint_def.mp (hap.disjoint_ker_pow_range_pow 1) _
      (by simpa [pow_one] using (h0 : (1 - P) z ∈ LinearMap.ker (A : Module.End 𝕜 E))) (h1P z)
    have hz : P z + (1 - P) z = z := by simp [sub_apply]
    rw [hPz0, hn0, add_zero] at hz; exact sub_eq_zero.mp hz.symm
  · obtain ⟨u₀, hu₀⟩ : (1 - P) w ∈ LinearMap.range ((A : Module.End 𝕜 E) ^ (p + 1)) := hdp ▸ h1P w
    let v : E := ((A : Module.End 𝕜 E) ^ p) u₀
    have hAv : A v = (1 - P) w := by rw [← hu₀, pow_succ', _root_.mul_apply_eq_comp]; rfl
    have hPv : P v = 0 := LinearMap.mem_ker.mp (hPN.symm ▸ (⟨u₀, rfl⟩ : v ∈ N))
    have hPPw : P (P w) = P w := DFunLike.congr_fun hP w
    refine ⟨P w + v, ?_⟩
    rw [map_add, add_apply, add_apply, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp,
      show (1 - P) (P w) = 0 by simp [sub_apply, hPPw], map_zero, zero_add, hPPw,
      show (1 - P) v = v by simp [sub_apply, hPv], hAv, hPv, add_zero]
    simp [sub_apply]

private lemma exists_isUnit_add_finiteRange_commute_of_browder {A : E →L[𝕜] E}
    (hF : A.IsFredholm) (ha : HasFiniteAscent (A : Module.End 𝕜 E))
    (hd : HasFiniteDescent (A : Module.End 𝕜 E)) :
    ∃ U R : E →L[𝕜] E, IsUnit U ∧ LinearMap.HasFiniteRange R.toLinearMap ∧
      Commute U R ∧ A = U + R ∧ (∀ B : E →L[𝕜] E, Commute A B → Commute U B) := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨p₁, hp₁⟩ := ha; obtain ⟨p₂, hp₂⟩ := hd; set p := max p₁ p₂
  have hap : HasAscentAt (A : Module.End 𝕜 E) p := hp₁.mono (le_max_left p₁ p₂)
  have hdp : HasDescentAt (A : Module.End 𝕜 E) p := hp₂.mono (le_max_right p₁ p₂)
  have hAp : (A ^ p).IsFredholm := hF.pow p
  let M := LinearMap.ker ((A : Module.End 𝕜 E) ^ p)
  let N := LinearMap.range ((A : Module.End 𝕜 E) ^ p)
  have hM_eq : M = (A ^ p).ker := congrArg LinearMap.ker (toLinearMap_pow A p).symm
  have hN_eq : N = (A ^ p).range := congrArg LinearMap.range (toLinearMap_pow A p).symm
  have hM_fin : FiniteDimensional 𝕜 M := hM_eq ▸ hAp.finite_ker
  have hc : M.IsTopCompl N := IsCompl.isTopCompl_of_isClosed
    (isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt hap hdp)
    (hM_eq ▸ (A ^ p).isClosed_ker) (hN_eq ▸ hAp.isClosed_range)
  let P : E →L[𝕜] E := M.projectionL N hc
  have hP_comm {B : E →L[𝕜] E} (hAB : Commute A B) : Commute P B := by
    have hAB_end : Commute (A : Module.End 𝕜 E) (B : Module.End 𝕜 E) :=
      congrArg ContinuousLinearMap.toLinearMap hAB.eq
    have hcomm_Bpow := hAB_end.symm.pow_right p
    rw [IsIdempotentElem.commute_iff (Submodule.isIdempotentElem_projectionL hc),
      Submodule.range_projectionL hc, Submodule.ker_projectionL hc]
    exact ⟨fun x hx ↦ by
        change B x ∈ M; rw [LinearMap.mem_ker] at hx ⊢
        simpa [_root_.mul_apply_eq_comp, hx] using LinearMap.congr_fun hcomm_Bpow.eq.symm x,
      fun _ ⟨y, hy⟩ ↦ hy ▸ ⟨B y, (LinearMap.congr_fun hcomm_Bpow.eq y).symm⟩⟩
  have hPA : Commute P A := hP_comm (Commute.refl A)
  let U : E →L[𝕜] E := A * (1 - P) + P; let R : E →L[𝕜] E := (A - 1) * P
  have hR_range : LinearMap.range R.toLinearMap ≤ M := by
    have hR_eq : R = P * (A - 1) := (hPA.sub_right (Commute.one_right P)).eq.symm
    rw [hR_eq, ← Submodule.range_projectionL hc]; rintro _ ⟨x, rfl⟩; exact ⟨(A - 1) x, rfl⟩
  have : FiniteDimensional 𝕜 (LinearMap.range R.toLinearMap) :=
    Submodule.finiteDimensional_of_le hR_range
  have hU_comm (B : E →L[𝕜] E) (hAB : Commute A B) : Commute U B :=
    ((hAB.mul_left ((Commute.one_left B).sub_left (hP_comm hAB))).add_left (hP_comm hAB))
  exact ⟨U, R, isUnit_mul_one_sub_add_projectionL hap hdp hc, Module.Finite.iff_fg.mp inferInstance,
    hU_comm R ((Commute.refl A).sub_right (Commute.one_right A) |>.mul_right hPA.symm),
    by dsimp [U, R]; rw [mul_sub, mul_one, sub_mul, one_mul]; abel, hU_comm⟩

/-- **Weyl operator perturbation characterizations (`List.TFAE`)**. -/
theorem isWeyl_tfae (A : E →L[𝕜] E) :
    [ A.IsWeyl,
      ∃ U R : E →L[𝕜] E, IsUnit U ∧ LinearMap.HasFiniteRange R.toLinearMap ∧ A = U + R,
      ∃ U K : E →L[𝕜] E, IsUnit U ∧ IsCompactOperator K ∧ A = U + K ].TFAE := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  tfae_have 1 → 2 := fun ⟨hF, hind⟩ ↦ exists_isUnit_add_finiteRange_of_weyl hF hind
  tfae_have 2 → 3 := fun ⟨U, R, hU, hR, hA⟩ ↦ ⟨U, R, hU, hR.isCompactOperator, hA⟩
  tfae_have 3 → 1 := fun ⟨U, K, hU, hK, hA⟩ ↦ hA ▸ hU.isWeyl.add_of_isCompactOperator hK
  tfae_finish

/-- Compact perturbation characterization of bounded Weyl operators. -/
theorem isWeyl_iff_exists_isUnit_add_isCompactOperator {A : E →L[𝕜] E} :
    A.IsWeyl ↔ ∃ U K : E →L[𝕜] E, IsUnit U ∧ IsCompactOperator K ∧ A = U + K :=
  ⟨fun ⟨hF, hind⟩ ↦ by
    let _ := IsRCLikeNormedField.rclike 𝕜
    obtain ⟨U, R, hU, hR, hA⟩ := exists_isUnit_add_finiteRange_of_weyl hF hind
    exact ⟨U, R, hU, hR.isCompactOperator, hA⟩,
    fun ⟨U, K, hU, hK, hA⟩ ↦ hA ▸ hU.isWeyl.add_of_isCompactOperator hK⟩

/-- **Browder operator perturbation characterizations (`List.TFAE`)**. -/
theorem isBrowder_tfae (A : E →L[𝕜] E) :
    [ A.IsBrowder,
      ∃ U R : E →L[𝕜] E,
        IsUnit U ∧ LinearMap.HasFiniteRange R.toLinearMap ∧ Commute U R ∧ A = U + R,
      ∃ U K : E →L[𝕜] E,
        IsUnit U ∧ IsCompactOperator K ∧ Commute U K ∧ A = U + K ].TFAE := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  tfae_have 1 → 2 := fun ⟨hF, ha, hd⟩ ↦
    let ⟨U, R, hU, hR, hUR, hA, _⟩ := exists_isUnit_add_finiteRange_commute_of_browder hF ha hd
    ⟨U, R, hU, hR, hUR, hA⟩
  tfae_have 2 → 3 := fun ⟨U, R, hU, hR, hcomm, hA⟩ ↦ ⟨U, R, hU, hR.isCompactOperator, hcomm, hA⟩
  tfae_have 3 → 1 := fun ⟨U, K, hU, hK, hcomm, hA⟩ ↦
    let ⟨ha, hd⟩ := hasFiniteAscent_and_descent_of_isUnit_add_compact_commute hU hK hcomm
    hA ▸ ⟨(hU.isWeyl.add_of_isCompactOperator hK).isFredholm, ha, hd⟩
  tfae_finish

/-- Commuting finite-rank perturbation characterization of bounded Browder operators. -/
theorem isBrowder_iff_exists_isUnit_add_hasFiniteRange_commute {A : E →L[𝕜] E} :
    A.IsBrowder ↔ ∃ U R : E →L[𝕜] E,
      IsUnit U ∧ LinearMap.HasFiniteRange R.toLinearMap ∧ Commute U R ∧ A = U + R :=
  ⟨fun ⟨hF, ha, hd⟩ ↦
    let ⟨U, R, hU, hR, hUR, hA, _⟩ := exists_isUnit_add_finiteRange_commute_of_browder hF ha hd
    ⟨U, R, hU, hR, hUR, hA⟩,
    fun ⟨U, R, hU, hR, hcomm, hA⟩ ↦ by
      let _ := IsRCLikeNormedField.rclike 𝕜
      obtain ⟨ha, hd⟩ :=
        hasFiniteAscent_and_descent_of_isUnit_add_compact_commute hU hR.isCompactOperator hcomm
      exact hA ▸ ⟨(hU.isWeyl.add_hasFiniteRange hR).isFredholm, ha, hd⟩⟩

/-- Commuting compact perturbation characterization of bounded Browder operators. -/
theorem isBrowder_iff_exists_isUnit_add_isCompactOperator_commute {A : E →L[𝕜] E} :
    A.IsBrowder ↔
      ∃ U K : E →L[𝕜] E, IsUnit U ∧ IsCompactOperator K ∧ Commute U K ∧ A = U + K :=
  ⟨fun h ↦ by
    let _ := IsRCLikeNormedField.rclike 𝕜
    obtain ⟨U, R, hU, hR, hUR, hA⟩ := isBrowder_iff_exists_isUnit_add_hasFiniteRange_commute.mp h
    exact ⟨U, R, hU, hR.isCompactOperator, hUR, hA⟩,
    fun ⟨U, K, hU, hK, hcomm, hA⟩ ↦
      let ⟨ha, hd⟩ := hasFiniteAscent_and_descent_of_isUnit_add_compact_commute hU hK hcomm
      hA ▸ ⟨(hU.isWeyl.add_of_isCompactOperator hK).isFredholm, ha, hd⟩⟩

/-- Commuting compact perturbations of Browder operators remain Browder operators. -/
theorem IsBrowder.add_of_isCompactOperator_of_commute {A K : E →L[𝕜] E}
    (hA : A.IsBrowder) (hK : IsCompactOperator K) (hcomm : Commute A K) : (A + K).IsBrowder := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨U, R, hU, hR, hUR, hA_eq, hU_comm⟩ :=
    exists_isUnit_add_finiteRange_commute_of_browder hA.1 hA.2.1 hA.2.2
  exact isBrowder_iff_exists_isUnit_add_isCompactOperator_commute.mpr
    ⟨U, R + K, hU, hR.isCompactOperator.add hK, hUR.add_right (hU_comm K hcomm),
      by rw [hA_eq, add_assoc]⟩

/-- **Commuting compact perturbation invariance of the Browder spectrum**: if `K` is compact and
`Commute T K`, then `browderSpectrum 𝕜 (T + K) = browderSpectrum 𝕜 T`. -/
theorem browderSpectrum_add_of_isCompactOperator_of_commute {T K : E →L[𝕜] E}
    (hK : IsCompactOperator K) (hcomm : Commute T K) :
    browderSpectrum 𝕜 (T + K) = browderSpectrum 𝕜 T := by
  have hsub {A B : E →L[𝕜] E} (hB : IsCompactOperator B) (hc : Commute A B) {μ : 𝕜}
      (h : ((A + B) - μ • 1).IsBrowder) : (A - μ • 1).IsBrowder := by
    have hcs : Commute (A - μ • 1) B := hc.sub_left ((Commute.one_left B).smul_left μ)
    have hrw1 : (A + B) - μ • (1 : E →L[𝕜] E) = (A - μ • 1) + B := by abel
    have hrw2 : A - μ • (1 : E →L[𝕜] E) = ((A + B) - μ • 1) + -B := by abel
    exact hrw2 ▸ h.add_of_isCompactOperator_of_commute
      (by simpa only [FunLike.coe_neg] using hB.neg)
      (hrw1 ▸ (hcs.add_left (Commute.refl B)).neg_right)
  ext μ; rw [mem_browderSpectrum_iff, mem_browderSpectrum_iff, not_iff_not]
  exact ⟨hsub hK hcomm, fun h ↦ hsub (by simpa only [FunLike.coe_neg] using hK.neg)
    ((Commute.add_left hcomm (Commute.refl K)).neg_right) (by simpa using h)⟩

/-- Pointwise membership characterization of `weylSpectrum 𝕜 T` across compact perturbations. -/
theorem mem_weylSpectrum_iff_forall_isCompactOperator {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ weylSpectrum 𝕜 T ↔ ∀ K : E →L[𝕜] E, IsCompactOperator K → μ ∈ spectrum 𝕜 (T + K) := by
  refine ⟨fun hμ K hK ↦ weylSpectrum_subset_spectrum (T + K)
    ((weylSpectrum_add_of_isCompactOperator T hK).symm ▸ hμ), fun hall hW ↦ ?_⟩
  obtain ⟨U, K, hU, hK, hTK⟩ := isWeyl_iff_exists_isUnit_add_isCompactOperator.mp hW
  have hmem := hall (-K) (by simpa only [FunLike.coe_neg] using hK.neg)
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hmem
  have heq : μ • (1 : E →L[𝕜] E) - (T + -K) = -U := by rw [eq_sub_of_add_eq hTK.symm]; abel
  exact hmem (heq ▸ hU.neg)

/-- **Schechter's theorem** (`iInter` form). -/
theorem weylSpectrum_eq_iInter_compact (T : E →L[𝕜] E) :
    weylSpectrum 𝕜 T = ⋂ (K : {K : E →L[𝕜] E // IsCompactOperator K}), spectrum 𝕜 (T + K.val) := by
  ext μ; simp only [mem_iInter, Subtype.forall, mem_weylSpectrum_iff_forall_isCompactOperator]

/-- **Schechter's theorem** (`sInter` form). -/
theorem weylSpectrum_eq_sInter_compact (T : E →L[𝕜] E) :
    weylSpectrum 𝕜 T =
      sInter ((fun K : E →L[𝕜] E ↦ spectrum 𝕜 (T + K)) '' {K | IsCompactOperator K}) := by
  ext μ; rw [mem_weylSpectrum_iff_forall_isCompactOperator, mem_sInter]
  exact ⟨fun h s ⟨K, hK, hs⟩ ↦ hs ▸ h K hK, fun h K hK ↦ h (spectrum 𝕜 (T + K)) ⟨K, hK, rfl⟩⟩

/-- Pointwise membership characterization of `browderSpectrum 𝕜 T` across commuting compact
perturbations. -/
theorem mem_browderSpectrum_iff_forall_commute_isCompactOperator {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ browderSpectrum 𝕜 T ↔
      ∀ K : E →L[𝕜] E, IsCompactOperator K → Commute T K → μ ∈ spectrum 𝕜 (T + K) := by
  refine ⟨fun hμ K hK hcomm ↦ browderSpectrum_subset_spectrum (T + K)
    ((browderSpectrum_add_of_isCompactOperator_of_commute hK hcomm).symm ▸ hμ), fun hall hB ↦ ?_⟩
  obtain ⟨U, K, hU, hK, hUK, hTK⟩ :=
    isBrowder_iff_exists_isUnit_add_isCompactOperator_commute.mp hB
  have hcomm_TK : Commute T (-K) := by
    have hcomm_sub : Commute (T - μ • 1) K := hTK ▸ hUK.add_left (Commute.refl K)
    have hT_eq : T = (T - μ • (1 : E →L[𝕜] E)) + μ • 1 := by abel
    exact hT_eq ▸ (hcomm_sub.add_left ((Commute.one_left K).smul_left μ)).neg_right
  have hmem := hall (-K) (by simpa only [FunLike.coe_neg] using hK.neg) hcomm_TK
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hmem
  have heq : μ • (1 : E →L[𝕜] E) - (T + -K) = -U := by rw [eq_sub_of_add_eq hTK.symm]; abel
  exact hmem (heq ▸ hU.neg)

/-- **Browder's commuting-compact theorem** (`iInter` form). -/
theorem browderSpectrum_eq_iInter_commute_compact (T : E →L[𝕜] E) :
    browderSpectrum 𝕜 T =
      ⋂ (K : {K : E →L[𝕜] E // IsCompactOperator K ∧ Commute T K}), spectrum 𝕜 (T + K.val) := by
  ext μ
  simp only [mem_iInter, Subtype.forall, and_imp,
    mem_browderSpectrum_iff_forall_commute_isCompactOperator]

/-- **Browder's commuting-compact theorem** (`sInter` form). -/
theorem browderSpectrum_eq_sInter_commute_compact (T : E →L[𝕜] E) :
    browderSpectrum 𝕜 T = sInter ((fun K : E →L[𝕜] E ↦ spectrum 𝕜 (T + K)) ''
      {K | IsCompactOperator K ∧ Commute T K}) := by
  ext μ; rw [mem_browderSpectrum_iff_forall_commute_isCompactOperator, mem_sInter]
  exact ⟨fun h s ⟨K, ⟨hK, hcomm⟩, hs⟩ ↦ hs ▸ h K hK hcomm,
    fun h K hK hcomm ↦ h (spectrum 𝕜 (T + K)) ⟨K, ⟨hK, hcomm⟩, rfl⟩⟩

end PerturbationAndSchechter

/-! ### Weyl's theorem for self-adjoint Hilbert-space operators -/

section WeylSelfAdjoint

attribute [local instance] realAlgebra realIsScalarTower

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

private lemma isUnit_sub_smul_of_im_ne_zero {T : E →L[𝕜] E} (hT : IsSelfAdjoint T)
    {μ : 𝕜} (him : RCLike.im μ ≠ 0) : IsUnit (T - μ • 1) := by
  set b := RCLike.im μ; have hb : 0 < |b| := abs_pos.mpr him
  have hbound (s : 𝕜) (hs : RCLike.im s = b ∨ RCLike.im s = -b) (x : E) :
      ‖x‖ ≤ |b|⁻¹ * ‖(T - s • 1) x‖ := by
    by_cases hx : x = 0; · simp [hx]
    have hsymm : ⟪T x, x⟫_𝕜 = ⟪x, T x⟫_𝕜 := (isSelfAdjoint_iff_isSymmetric.mp hT) x x
    have him_inner : RCLike.im ⟪x, T x⟫_𝕜 = 0 := by
      have hconj : (starRingEnd 𝕜) ⟪x, T x⟫_𝕜 = ⟪x, T x⟫_𝕜 := by rw [inner_conj_symm, hsymm]
      have h_im := congrArg RCLike.im hconj; rw [RCLike.conj_im] at h_im; linarith
    have hcalc : RCLike.im ⟪x, (T - s • 1) x⟫_𝕜 = -RCLike.im s * ‖x‖ ^ 2 := by
      rw [sub_apply, inner_sub_right, smul_apply, one_apply_eq_self, inner_smul_right,
        inner_self_eq_norm_sq_to_K, map_sub, him_inner, zero_sub]; simp [RCLike.mul_im]
    have habs : |b| * ‖x‖ ^ 2 = |RCLike.im ⟪x, (T - s • 1) x⟫_𝕜| := by
      rw [hcalc, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]; rcases hs with hs | hs <;> simp [hs]
    have h1 : |b| * ‖x‖ ^ 2 ≤ ‖(T - s • 1) x‖ * ‖x‖ :=
      habs.trans_le ((RCLike.abs_im_le_norm _).trans
        ((norm_inner_le_norm _ _).trans_eq (mul_comm _ _)))
    exact (le_inv_mul_iff₀ hb).mpr (by nlinarith [norm_pos_iff.mpr hx])
  have hadj_inj : Function.Injective (adjoint (T - μ • 1)) := by
    have hadj_eq : adjoint (T - μ • 1) = T - star μ • 1 := by
      change star (T - μ • 1) = T - star μ • 1; rw [star_sub, hT.star_eq, star_smul, star_one]
    rw [hadj_eq]; intro x y hxy
    have hnorm := hbound (star μ) (Or.inr (by simp [b])) (x - y)
    rw [map_sub, hxy, sub_self, norm_zero, mul_zero] at hnorm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  exact (isUnit_and_norm_ringInverse_le_of_forall_norm_le (inv_nonneg.mpr hb.le)
    (hbound μ (Or.inl rfl)) hadj_inj).1

private lemma hasAscentAt_one_of_isSelfAdjoint {A : E →L[𝕜] E} (hA : IsSelfAdjoint A) :
    HasAscentAt (A : Module.End 𝕜 E) 1 := by
  rw [hasAscentAt_iff]
  refine le_antisymm ((A : Module.End 𝕜 E).iterateKer.monotone (Nat.le_succ 1)) fun x hx ↦ ?_
  rw [pow_one]; rw [LinearMap.mem_ker] at hx ⊢; change (A ^ 2) x = 0 at hx
  refine (inner_self_eq_zero (𝕜 := 𝕜)).mp ?_
  calc ⟪A x, A x⟫_𝕜 = ⟪x, adjoint A (A x)⟫_𝕜 := (adjoint_inner_right A x (A x)).symm
    _ = ⟪x, (A ^ 2) x⟫_𝕜 := by rw [hA.adjoint_eq, sq, _root_.mul_apply_eq_comp]
    _ = 0 := by rw [hx, inner_zero_right]

/-- Every self-adjoint Fredholm operator on a Hilbert space is a Browder operator. -/
theorem IsFredholm.isBrowder_of_isSelfAdjoint {A : E →L[𝕜] E} (hF : A.IsFredholm)
    (hA : IsSelfAdjoint A) : A.IsBrowder := by
  have hasc : HasFiniteAscent (A : Module.End 𝕜 E) := ⟨1, hasAscentAt_one_of_isSelfAdjoint hA⟩
  have hAF : LinearMap.IsFredholmLinearMap (A : Module.End 𝕜 E) := ⟨hF.finite_ker, hF.finite_coker⟩
  have hdsc_le := hAF.descent_le_ascent_of_index_nonneg
    (by rw [← index_def, index_eq_zero_of_isSelfAdjoint hF hA])
  exact ⟨hF, hasc, (descent_lt_top_iff _).mp (hdsc_le.trans_lt ((ascent_lt_top_iff _).mpr hasc))⟩

/-- For `IsSelfAdjoint T` on a Hilbert space, `essentialSpectrum 𝕜 T = browderSpectrum 𝕜 T`. -/
theorem essentialSpectrum_eq_browderSpectrum_of_isSelfAdjoint {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) : essentialSpectrum 𝕜 T = browderSpectrum 𝕜 T := by
  refine Subset.antisymm (essentialSpectrum_subset_browderSpectrum T) fun μ hμ hF ↦ hμ ?_
  by_cases him : RCLike.im μ = 0
  · have hμ_self : star μ = μ := RCLike.ext (by simp) (by simp [him])
    exact hF.isBrowder_of_isSelfAdjoint
      (by rw [isSelfAdjoint_iff, star_sub, hT.star_eq, star_smul, star_one, hμ_self])
  · exact (isUnit_sub_smul_of_im_ne_zero hT him).isBrowder

/-- For `IsSelfAdjoint T` on a Hilbert space, `essentialSpectrum 𝕜 T = weylSpectrum 𝕜 T`. -/
theorem essentialSpectrum_eq_weylSpectrum_of_isSelfAdjoint {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) : essentialSpectrum 𝕜 T = weylSpectrum 𝕜 T :=
  Subset.antisymm (essentialSpectrum_subset_weylSpectrum T)
    ((weylSpectrum_subset_browderSpectrum T).trans_eq
      (essentialSpectrum_eq_browderSpectrum_of_isSelfAdjoint hT).symm)

/-- For `IsSelfAdjoint T` on a Hilbert space, `weylSpectrum 𝕜 T = browderSpectrum 𝕜 T`. -/
theorem weylSpectrum_eq_browderSpectrum_of_isSelfAdjoint {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) : weylSpectrum 𝕜 T = browderSpectrum 𝕜 T :=
  (essentialSpectrum_eq_weylSpectrum_of_isSelfAdjoint hT).symm.trans
    (essentialSpectrum_eq_browderSpectrum_of_isSelfAdjoint hT)

private lemma continuousOn_of_isolated_zero {f : ℝ → ℝ} {s : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ y ∈ Metric.ball (0 : ℝ) δ, ¬ (y ≠ 0 ∧ y ∈ s))
    (hcont_away : ∀ x ≠ 0, ContinuousWithinAt f s x) : ContinuousOn f s := fun x _ ↦ by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    refine fun ε hε ↦ ⟨δ, hδ, fun y hy_mem hy_dist ↦ ?_⟩
    have hy0 : y = 0 := by
      by_contra hne; exact hgap y (by simpa [Metric.mem_ball] using hy_dist) ⟨hne, hy_mem⟩
    simpa [hy0] using hε
  · exact hcont_away x hx0

private lemma isFredholm_of_isolated_spectrum_isSelfAdjoint {A : E →L[𝕜] E} (hA : IsSelfAdjoint A)
    (hiso : ¬ AccPt (0 : ℝ) (𝓟 (spectrum ℝ A))) (hfin : FiniteDimensional 𝕜 A.ker) :
    A.IsFredholm := by
  obtain ⟨δ, hδ, hgap⟩ := Metric.eventually_nhds_iff_ball.mp
    (by rwa [accPt_iff_frequently, not_frequently] at hiso)
  have hcont_P : ContinuousOn (({0} : Set ℝ).indicator (1 : ℝ → ℝ)) (spectrum ℝ A) :=
    continuousOn_of_isolated_zero hδ hgap fun x hx0 ↦ by
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      refine fun ε hε ↦ ⟨|x|, abs_pos.mpr hx0, fun y _ hy_dist ↦ ?_⟩
      have hy0 : y ≠ 0 := fun h0 ↦
        lt_irrefl _ (by rwa [h0, dist_zero_left, Real.norm_eq_abs] at hy_dist)
      simpa [hx0, hy0] using hε
  let g : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x⁻¹
  have hcont_g : ContinuousOn g (spectrum ℝ A) :=
    continuousOn_of_isolated_zero hδ hgap fun x hx0 ↦ by
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp (continuousAt_inv₀ hx0) ε hε
      refine ⟨min η |x|, lt_min hη (abs_pos.mpr hx0), fun y _ hy_dist ↦ ?_⟩
      have hy0 : y ≠ 0 := fun h0 ↦ lt_irrefl _ (by
        have hlt := hy_dist.trans_le (min_le_right _ _)
        rwa [h0, dist_zero_left, Real.norm_eq_abs] at hlt)
      simpa [g, hx0, hy0] using hη_ball (hy_dist.trans_le (min_le_left _ _))
  set P : E →L[𝕜] E := cfc (({0} : Set ℝ).indicator (1 : ℝ → ℝ)) A
  set B : E →L[𝕜] E := cfc g A
  have hAP : A * P = 0 := by
    dsimp [P]; nth_rw 1 [← cfc_id ℝ A]
    rw [← cfc_mul _ _ A continuousOn_id hcont_P, ← cfc_zero ℝ A]
    exact cfc_congr fun x _ ↦ by by_cases hx0 : x = 0 <;> simp [hx0]
  have hBA : B * A = 1 - P := by
    dsimp [B, P]; nth_rw 2 [← cfc_id ℝ A]
    rw [← cfc_mul _ _ A hcont_g continuousOn_id, ← cfc_const_one ℝ A,
      ← cfc_sub _ _ A continuousOn_const hcont_P]
    exact cfc_congr fun x _ ↦ by by_cases hx0 : x = 0 <;> simp [g, hx0]
  have hAB : A * B = 1 - P := by
    dsimp [B, P]; nth_rw 1 [← cfc_id ℝ A]
    rw [← cfc_mul _ _ A continuousOn_id hcont_g, ← cfc_const_one ℝ A,
      ← cfc_sub _ _ A continuousOn_const hcont_P]
    exact cfc_congr fun x _ ↦ by by_cases hx0 : x = 0 <;> simp [g, hx0]
  have hPrange : P.range ≤ A.ker := by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun hAP x
  have : FiniteDimensional 𝕜 P.range := Submodule.finiteDimensional_of_le hPrange
  have hPfin : LinearMap.HasFiniteRange (P : E →ₗ[𝕜] E) := Module.Finite.iff_fg.mp inferInstance
  have hnegP_cpt : IsCompactOperator (-P : E →L[𝕜] E) := by
    simpa only [FunLike.coe_neg] using hPfin.isCompactOperator.neg
  exact IsFredholm.of_isCompactOperator_comp_sub_one (S := B)
    (by have hrw : B.comp A - 1 = -P := by change B * A - 1 = -P; rw [hBA]; abel
        rwa [hrw])
    (by have hrw : A.comp B - 1 = -P := by change A * B - 1 = -P; rw [hAB]; abel
        rwa [hrw])

private lemma not_accPt_spectrum_zero_of_isFredholm_isSelfAdjoint {A : E →L[𝕜] E}
    (hA : IsSelfAdjoint A) (hF : A.IsFredholm) : ¬ AccPt (0 : 𝕜) (𝓟 (spectrum 𝕜 A)) := by
  have ha1 : HasAscentAt (A : Module.End 𝕜 E) 1 := hasAscentAt_one_of_isSelfAdjoint hA
  have hAF : LinearMap.IsFredholmLinearMap (A : Module.End 𝕜 E) := ⟨hF.finite_ker, hF.finite_coker⟩
  have hd1 : HasDescentAt (A : Module.End 𝕜 E) 1 := (descent_le_natCast_iff _ 1).mp <|
    (hAF.descent_le_ascent_of_index_nonneg
      (by rw [← index_def, index_eq_zero_of_isSelfAdjoint hF hA])).trans
      ((ascent_le_natCast_iff _ 1).mpr ha1)
  have hc : (LinearMap.ker ((A : Module.End 𝕜 E) ^ 1)).IsTopCompl
      (LinearMap.range ((A : Module.End 𝕜 E) ^ 1)) :=
    IsCompl.isTopCompl_of_isClosed
      (isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt ha1 hd1)
      (by simpa only [pow_one] using A.isClosed_ker)
      (by simpa only [pow_one] using hF.isClosed_range)
  let P : E →L[𝕜] E := (LinearMap.ker ((A : Module.End 𝕜 E) ^ 1)).projectionL _ hc
  have hP : P * P = P := Submodule.isIdempotentElem_projectionL hc
  have hAP : A * P = 0 := ContinuousLinearMap.ext fun x ↦ by
    have hx : P x ∈ LinearMap.ker ((A : Module.End 𝕜 E) ^ 1) :=
      Submodule.range_projectionL hc ▸ ⟨x, rfl⟩
    rw [pow_one, LinearMap.mem_ker] at hx; exact hx
  have hU : IsUnit (A + P) := by
    have h1 : A * (1 - P) + P = A + P := by rw [mul_sub, mul_one, hAP, sub_zero]
    exact h1 ▸ isUnit_mul_one_sub_add_projectionL ha1 hd1 hc
  have hopen : IsOpen {μ : 𝕜 | IsUnit ((A + P) - μ • (1 - P))} :=
    Units.isOpen.preimage (by fun_prop)
  intro hacc
  obtain ⟨μ, ⟨hne, hμ_spec⟩, hμ_unit⟩ := ((accPt_iff_frequently.mp hacc).and_eventually
    (hopen.mem_nhds (by simpa using hU : (0 : 𝕜) ∈ _))).exists
  have hQ_inv (a b : 𝕜) : ((1 - P) - a • P) * ((1 - P) - b • P) = (1 - P) + (a * b) • P := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hP]; module
  have hQ : IsUnit ((1 - P) - μ • P) := ⟨⟨(1 - P) - μ • P, (1 - P) - μ⁻¹ • P,
    by rw [hQ_inv, mul_inv_cancel₀ hne, one_smul, sub_add_cancel],
    by rw [hQ_inv, inv_mul_cancel₀ hne, one_smul, sub_add_cancel]⟩, rfl⟩
  have hfact : ((A + P) - μ • (1 - P)) * ((1 - P) - μ • P) = A - μ • 1 := by
    simp only [sub_mul, mul_sub, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, hP, hAP, smul_sub]; module
  have hneg : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) μ - A) := by
    rw [Algebra.algebraMap_eq_smul_one, ← neg_sub]; exact (hfact ▸ hμ_unit.mul hQ).neg
  exact (spectrum.mem_iff.mp hμ_spec) hneg

omit [CompleteSpace E] in
private lemma accPt_zero_spectrum_sub_smul_iff (T : E →L[𝕜] E) (μ : 𝕜) :
    AccPt (0 : 𝕜) (𝓟 (spectrum 𝕜 (T - μ • 1))) ↔ AccPt μ (𝓟 (spectrum 𝕜 T)) := by
  have himg (a : 𝕜) (A : E →L[𝕜] E) : (· + a) '' spectrum 𝕜 A = spectrum 𝕜 (A + a • 1) := by
    ext z; simp only [mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ by convert hw using 2; rw [add_smul]; abel,
      fun hz ↦ ⟨z - a, by convert hz using 2; rw [sub_smul]; abel, sub_add_cancel z a⟩⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Filter.map_principal, himg μ (T - μ • 1)] using
      h.map (by fun_prop) (add_left_injective μ)
  · simpa [Filter.map_principal, himg (-μ) T, sub_eq_add_neg, neg_smul] using
      h.map (by fun_prop) (add_left_injective (-μ))

private lemma isSelfAdjoint_sub_smul_of_mem_spectrum {T : E →L[𝕜] E} (hT : IsSelfAdjoint T)
    {μ : 𝕜} (hμ : μ ∈ spectrum 𝕜 T) : IsSelfAdjoint (T - μ • 1) := by
  have him : RCLike.im μ = 0 := by
    by_contra him; have hu := isUnit_sub_smul_of_im_ne_zero hT him
    exact (spectrum.mem_iff.mp hμ)
      (by rw [Algebra.algebraMap_eq_smul_one, ← neg_sub]; exact hu.neg)
  have hμ_self : star μ = μ := RCLike.ext (by simp) (by simp [him])
  rw [isSelfAdjoint_iff, star_sub, hT.star_eq, star_smul, star_one, hμ_self]

/-- **Weyl's theorem on the discrete spectrum of a self-adjoint operator**: for `IsSelfAdjoint T`
on a Hilbert space `E` over `ℝ` or `ℂ`, `spectrum 𝕜 T \ essentialSpectrum 𝕜 T` consists precisely
of the isolated points `μ` of `spectrum 𝕜 T` whose eigenspace `(T - μ • 1).ker` is
finite-dimensional. -/
theorem mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) {μ : 𝕜} :
    μ ∈ spectrum 𝕜 T \ essentialSpectrum 𝕜 T ↔
      μ ∈ spectrum 𝕜 T ∧ ¬ AccPt μ (𝓟 (spectrum 𝕜 T)) ∧
        FiniteDimensional 𝕜 (T - μ • 1).ker := by
  constructor
  · rintro ⟨hμ_spec, hμ_not_ess⟩
    rw [mem_essentialSpectrum_iff, not_not] at hμ_not_ess
    exact ⟨hμ_spec, (accPt_zero_spectrum_sub_smul_iff T μ).not.mp
      (not_accPt_spectrum_zero_of_isFredholm_isSelfAdjoint
        (isSelfAdjoint_sub_smul_of_mem_spectrum hT hμ_spec) hμ_not_ess),
      hμ_not_ess.finite_ker⟩
  · rintro ⟨hμ_spec, hiso, hfin⟩
    refine ⟨hμ_spec, ?_⟩; rw [mem_essentialSpectrum_iff, not_not]
    have hiso0 := (accPt_zero_spectrum_sub_smul_iff T μ).not.mpr hiso
    refine isFredholm_of_isolated_spectrum_isSelfAdjoint
      (isSelfAdjoint_sub_smul_of_mem_spectrum hT hμ_spec) (fun hacc ↦ hiso0 ?_) hfin
    have hsub : (algebraMap ℝ 𝕜) '' spectrum ℝ (T - μ • 1) ⊆ spectrum 𝕜 (T - μ • 1) := by
      rintro _ ⟨s, hs, rfl⟩; rw [spectrum.mem_iff] at hs ⊢
      rwa [← IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E) s]
    have hmap := hacc.map (f := (algebraMap ℝ 𝕜)) (by fun_prop) (RCLike.ofReal_injective (K := 𝕜))
    rw [map_zero, Filter.map_principal] at hmap
    exact hmap.mono (principal_mono.mpr hsub)

/-- Every point `μ ∈ spectrum 𝕜 T \ essentialSpectrum 𝕜 T` of a self-adjoint Hilbert operator `T`
is a genuine eigenvalue (`Nontrivial (T - μ • 1).ker`). -/
theorem nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) {μ : 𝕜} (hμ : μ ∈ spectrum 𝕜 T \ essentialSpectrum 𝕜 T) :
    Nontrivial (T - μ • 1).ker := by
  obtain ⟨hμ_spec, hμ_not_ess⟩ := hμ
  rw [mem_essentialSpectrum_iff, not_not] at hμ_not_ess
  rw [Submodule.nontrivial_iff_ne_bot]; intro hbot
  obtain ⟨e, he⟩ := hμ_not_ess.isInvertible_of_injective_of_index_eq_zero
    (LinearMap.ker_eq_bot.mp hbot)
    (index_eq_zero_of_isSelfAdjoint hμ_not_ess (isSelfAdjoint_sub_smul_of_mem_spectrum hT hμ_spec))
  have hunit : IsUnit (T - μ • 1) := isUnit_iff_bijective.mpr (he ▸ e.bijective)
  exact (spectrum.mem_iff.mp hμ_spec)
    (by rw [Algebra.algebraMap_eq_smul_one, ← neg_sub]; exact hunit.neg)

end WeylSelfAdjoint

/-! ### Strict shift separations on Hardy space -/

section HardyShiftSeparations

open TauCeti

private lemma notMem_spectrum_prodMap {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {A : E →L[𝕜] E} {B : F →L[𝕜] F} {μ : 𝕜}
    (hA : μ ∉ spectrum 𝕜 A) (hB : μ ∉ spectrum 𝕜 B) : μ ∉ spectrum 𝕜 (A.prodMap B) := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hA hB ⊢
  obtain ⟨u, hu⟩ := hA; obtain ⟨v, hv⟩ := hB
  have heq : μ • (1 : E × F →L[𝕜] E × F) - A.prodMap B = u.val.prodMap v.val :=
    ContinuousLinearMap.ext fun p ↦ Prod.ext (DFunLike.congr_fun hu.symm p.1)
      (DFunLike.congr_fun hv.symm p.2)
  exact heq ▸ ⟨⟨u.val.prodMap v.val, u.inv.prodMap v.inv,
    ContinuousLinearMap.ext fun p ↦ Prod.ext (DFunLike.congr_fun u.val_inv p.1)
      (DFunLike.congr_fun v.val_inv p.2),
    ContinuousLinearMap.ext fun p ↦ Prod.ext (DFunLike.congr_fun u.inv_val p.1)
      (DFunLike.congr_fun v.inv_val p.2)⟩, rfl⟩

private lemma notMem_spectrum_of_norm_lt {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {A : E →L[𝕜] E} {μ : 𝕜} (h : ‖A‖ < ‖μ‖) : μ ∉ spectrum 𝕜 A := fun hmem ↦
  h.not_ge (spectrum.norm_le_norm_of_mem hmem)

private lemma not_hasFiniteDescent_toeplitz_one :
    ¬ HasFiniteDescent ((toeplitz (AddCircle.fourierLp (T :=
        1) ∞ 1) : HardySpace →L[ℂ] HardySpace) :
      Module.End ℂ HardySpace) := by
  rw [hasFiniteDescent_iff]; rintro ⟨p, hp⟩
  let S : HardySpace →L[ℂ] HardySpace := toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
  obtain ⟨g, hg⟩ : ((S : Module.End ℂ HardySpace) ^ p) (hardyBasis 0) ∈
      LinearMap.range ((S : Module.End ℂ HardySpace) ^ (p + 1)) := hp ▸ ⟨hardyBasis 0, rfl⟩
  rw [pow_succ, _root_.mul_apply_eq_comp] at hg
  have hS_inj : Function.Injective S := by
    simpa using (isometry_toeplitz_fourierLp_natCast 1).injective
  have h0_range : hardyBasis 0 ∈ S.range := ⟨g, iterate_injective hS_inj p hg⟩
  rw [range_toeplitz_fourierLp_one, Submodule.mem_orthogonal_singleton_iff_inner_right] at h0_range
  exact hardyBasis.orthonormal.ne_zero 0 (inner_self_eq_zero.mp h0_range)

/-- On `HardySpace`, `0 ∉ essentialSpectrum ℂ (toeplitz (fourierLp (T := 1) ∞ 1))`. -/
theorem zero_notMem_essentialSpectrum_toeplitz_one :
    (0 : ℂ) ∉ essentialSpectrum ℂ (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)) := by
  rw [zero_mem_essentialSpectrum_iff, not_not]; exact isFredholm_toeplitz_fourierLp 1

/-- On `HardySpace`, `0 ∈ weylSpectrum ℂ (toeplitz (fourierLp (T := 1) ∞ 1))`. -/
theorem zero_mem_weylSpectrum_toeplitz_one :
    (0 : ℂ) ∈ weylSpectrum ℂ (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)) := by
  rw [zero_mem_weylSpectrum_iff, isWeyl_iff]
  rintro ⟨_, hind⟩; rw [index_toeplitz_fourierLp 1] at hind; norm_num at hind

/-- Strict separation `essentialSpectrum ℂ S ⊂ weylSpectrum ℂ S` for the unilateral shift `S` on
`HardySpace`. -/
theorem essentialSpectrum_ssubset_weylSpectrum_toeplitz_one :
    essentialSpectrum ℂ (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)) ⊂
      weylSpectrum ℂ (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)) :=
  (essentialSpectrum_subset_weylSpectrum _).ssubset_of_mem_notMem
    zero_mem_weylSpectrum_toeplitz_one zero_notMem_essentialSpectrum_toeplitz_one

/-- On `HardySpace × HardySpace`, `0 ∉ weylSpectrum ℂ (S.prodMap (S†))`. -/
theorem zero_notMem_weylSpectrum_toeplitz_prodMap_adjoint :
    (0 : ℂ) ∉ weylSpectrum ℂ
      ((toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
        (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))) := by
  let S := toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
  have hSF : S.IsFredholm := isFredholm_toeplitz_fourierLp 1
  have := hSF.finite_ker; have := hSF.adjoint.finite_ker
  have := hSF.finite_coker; have := hSF.adjoint.finite_coker
  rw [zero_mem_weylSpectrum_iff, not_not, isWeyl_iff]
  exact ⟨hSF.prodMap hSF.adjoint,
    by rw [index_prodMap S (adjoint S), index_adjoint S hSF, add_neg_cancel]⟩

/-- On `HardySpace × HardySpace`, `0 ∈ browderSpectrum ℂ (S.prodMap (S†))`. -/
theorem zero_mem_browderSpectrum_toeplitz_prodMap_adjoint :
    (0 : ℂ) ∈ browderSpectrum ℂ
      ((toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
        (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))) := by
  rw [zero_mem_browderSpectrum_iff, isBrowder_iff]; rintro ⟨_, _, hd⟩
  rw [← descent_lt_top_iff, coe_prodMap, descent_prodMap, max_lt_iff, descent_lt_top_iff] at hd
  exact not_hasFiniteDescent_toeplitz_one hd.1

/-- On `HardySpace × HardySpace`, `0 ∈ spectrum ℂ (S.prodMap (S†))`. -/
theorem zero_mem_spectrum_toeplitz_prodMap_adjoint :
    (0 : ℂ) ∈ spectrum ℂ
      ((toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
        (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))) :=
  browderSpectrum_subset_spectrum _ zero_mem_browderSpectrum_toeplitz_prodMap_adjoint

/-- Strict separation `weylSpectrum ℂ (S.prodMap (S†)) ⊂ browderSpectrum ℂ (S.prodMap (S†))`. -/
theorem weylSpectrum_ssubset_browderSpectrum_toeplitz_prodMap_adjoint :
    weylSpectrum ℂ
        ((toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
          (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))) ⊂
      browderSpectrum ℂ
        ((toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
          (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))) :=
  (weylSpectrum_subset_browderSpectrum _).ssubset_of_mem_notMem
    zero_mem_browderSpectrum_toeplitz_prodMap_adjoint
    zero_notMem_weylSpectrum_toeplitz_prodMap_adjoint

/-- On `HardySpace × HardySpace`, `2 ∉ spectrum ℂ (S.prodMap (S†))`. -/
theorem two_notMem_spectrum_toeplitz_prodMap_adjoint :
    (2 : ℂ) ∉ spectrum ℂ
      ((toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
        (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))) := by
  let S := toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
  have hS_norm : ‖S‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [Nat.cast_one, one_mul] using
      ((isometry_toeplitz_fourierLp_natCast 1).norm_map_of_map_zero (map_zero _) f).le
  have h2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
  exact notMem_spectrum_prodMap (notMem_spectrum_of_norm_lt (hS_norm.trans_lt h2))
    (notMem_spectrum_of_norm_lt
      (((LinearIsometryEquiv.norm_map adjoint S).trans_le hS_norm).trans_lt h2))

/-- Non-commuting compact perturbation witness showing `Commute T K` cannot be dropped in
`browderSpectrum_add_of_isCompactOperator_of_commute`. -/
theorem exists_isCompactOperator_browderSpectrum_add_ne :
    ∃ K : HardySpace × HardySpace →L[ℂ] HardySpace × HardySpace,
      IsCompactOperator K ∧
      browderSpectrum ℂ
          ((toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
            (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1))) + K) ≠
        browderSpectrum ℂ
          ((toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
            (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))) := by
  let T := (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
    (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))
  have hW : T.IsWeyl :=
    not_not.mp (zero_mem_weylSpectrum_iff.not.mp zero_notMem_weylSpectrum_toeplitz_prodMap_adjoint)
  obtain ⟨U, K, hU, hK, hTK⟩ := isWeyl_iff_exists_isUnit_add_isCompactOperator.mp hW
  refine ⟨-K, by simpa only [FunLike.coe_neg] using hK.neg, fun heq ↦ ?_⟩
  have h0_mem : (0 : ℂ) ∈ browderSpectrum ℂ (T + -K) :=
    heq ▸ zero_mem_browderSpectrum_toeplitz_prodMap_adjoint
  have hTU : T + -K = U := by rw [hTK]; abel
  exact zero_mem_browderSpectrum_iff.mp h0_mem (hTU ▸ hU.isBrowder)

end HardyShiftSeparations

end ContinuousLinearMap

end
