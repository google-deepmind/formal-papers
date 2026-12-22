/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.UniformAlgebra
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import PaperLib.Analysis.Fourier.IdempotentMeasure.ComplexRadon
import PaperLib.Topology.ContinuousMap.ExtremePoints
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.UrysohnsLemma

/-! # Shilov Boundary, Choquet Boundary, and Strong Boundary Points of Uniform Algebras
This module develops the boundary theory of uniform algebras $A \subseteq C(K, \mathbb{C})$ on
compact Hausdorff spaces $K$, strictly under standard Lean axioms.
## Main declarations
* `FunctionAlgebra.IsBoundary`, `FunctionAlgebra.shilovBoundary`: norm-maximizing boundaries and
  the minimal closed boundary (the Shilov boundary).
* `FunctionAlgebra.stateSpace`, `FunctionAlgebra.evalState`, `FunctionAlgebra.choquetBoundary`,
  `FunctionAlgebra.mem_choquetBoundary_iff_extremePoints_closedBall`,
  `FunctionAlgebra.choquetBoundary_topologicalClosure`: the weak-$*$ compact convex state space
  $K_A$, point-evaluation states, Choquet boundary, dual unit-ball extreme-point equivalence, and
  invariance under uniform closure.
* `FunctionAlgebra.existsUnique_evalState_of_mem_extremePoints_stateSpace`,
  `FunctionAlgebra.isBoundary_choquetBoundary`: identification of real extreme points of $K_A$
  with Choquet boundary points and proof that the Choquet boundary is a boundary.
* `FunctionAlgebra.StrongBoundaryPoint`, `FunctionAlgebra.strongBoundary`,
  `FunctionAlgebra.StrongBoundaryPoint.mem_choquetBoundary`,
  `FunctionAlgebra.strongBoundaryPoint_iff_forall_nhds`,
  `FunctionAlgebra.strongBoundary_subset_choquetBoundary`,
  `FunctionAlgebra.strongBoundary_eq_choquetBoundary`,
  `FunctionAlgebra.mem_choquetBoundary_iff_strongBoundaryPoint`,
  `FunctionAlgebra.shilovBoundary_eq_closure_choquetBoundary`,
  `FunctionAlgebra.isBoundary_shilovBoundary`,
  `FunctionAlgebra.shilovBoundary_infinite_of_infiniteDimensional`: equivalence between Choquet
  boundary points and strong boundary points, identification of the Shilov boundary as the closure
  of the Choquet boundary, and infinitude of the Shilov boundary for infinite-dimensional uniform
  algebras.
* `FunctionAlgebra.restrictSubalgebra`, `FunctionAlgebra.restrictBoundaryLinearIsometryEquiv`,
  `FunctionAlgebra.isUniformAlgebra_restrictSubalgebra`,
  `FunctionAlgebra.not_finiteDimensional_restrictSubalgebra`,
  `FunctionAlgebra.exists_peak_isolated_shilovBoundary`: isometric restriction to closed
  boundaries and peaking functions vanishing off isolated Shilov boundary points.

## References

* Han Ju Lee, Hyung-Joon Tag, *Diameter two properties in some vector-valued function spaces*,
  arXiv:2103.04012 (2021) (source licensed under CC BY 4.0). -/

public section
noncomputable section
open Filter Metric Set Topology
namespace FunctionAlgebra

/-! ### 1. Boundaries and the Shilov Boundary -/
section Boundaries

/-- A subset $S \subseteq K$ is a **boundary** for a subalgebra $A \subseteq C(K, \mathbb{C})$
if every $f \in A$ attains its supremum norm at some point of $S$. -/
def IsBoundary {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (S : Set K) : Prop :=
  ∀ f ∈ A, ∃ t ∈ S, ‖f t‖ = ‖f‖

/-- Definitional equality for `FunctionAlgebra.IsBoundary`. -/
theorem isBoundary_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (S : Set K) :
    IsBoundary A S = (∀ f ∈ A, ∃ t ∈ S, ‖f t‖ = ‖f‖) := by rfl

/-- Equivalence characterization of `FunctionAlgebra.IsBoundary`. -/
@[simp, grind =]
theorem isBoundary_iff {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (S : Set K) :
    IsBoundary A S ↔ ∀ f ∈ A, ∃ t ∈ S, ‖f t‖ = ‖f‖ := Iff.rfl

/-- Any superset of a boundary for $A$ is again a boundary for $A$. -/
theorem IsBoundary.mono {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {A : Subalgebra ℂ C(K, ℂ)} {S T : Set K} (hS : IsBoundary A S) (hST : S ⊆ T) :
    IsBoundary A T := fun f hf ↦ by
  obtain ⟨t, htS, hft⟩ := hS f hf; exact ⟨t, hST htS, hft⟩

/-- When $K$ is nonempty, the whole space $K$ is a boundary for any subalgebra
$A \subseteq C(K, \mathbb{C})$. -/
theorem isBoundary_univ {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (A : Subalgebra ℂ C(K, ℂ)) : IsBoundary A Set.univ := fun f _ ↦ by
  obtain ⟨t₀, _, ht₀⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.norm.continuousOn
  exact ⟨t₀, Set.mem_univ t₀, le_antisymm (f.norm_coe_le_norm t₀)
    ((ContinuousMap.norm_le f (norm_nonneg (f t₀))).mpr fun t ↦ ht₀ (Set.mem_univ t))⟩

/-- The **Shilov boundary** of a subalgebra $A \subseteq C(K, \mathbb{C})$ is the intersection of
all closed boundaries for $A$. -/
def shilovBoundary {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : Set K := ⋂₀ {S : Set K | IsClosed S ∧ IsBoundary A S}

/-- Definitional formula for `FunctionAlgebra.shilovBoundary`. -/
theorem shilovBoundary_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) :
    shilovBoundary A = ⋂₀ {S : Set K | IsClosed S ∧ IsBoundary A S} := by rfl

/-- Every closed boundary for $A$ contains `FunctionAlgebra.shilovBoundary A`. -/
theorem shilovBoundary_subset_of_isClosed_isBoundary {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {A : Subalgebra ℂ C(K, ℂ)} {S : Set K} (hS : IsClosed S)
    (hB : IsBoundary A S) : shilovBoundary A ⊆ S :=
  Set.sInter_subset_of_mem ⟨hS, hB⟩

/-- The Shilov boundary of $A$ is closed in $K$. -/
theorem isClosed_shilovBoundary {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : IsClosed (shilovBoundary A) :=
  isClosed_sInter fun _ h ↦ h.1

end Boundaries

/-! ### 2. State Space, Evaluation States, and Choquet Boundary -/

section StateSpaceAndChoquet

/-- The **state space** $K_A \subseteq A^*$ of a subalgebra $A \subseteq C(K, \mathbb{C})$ is
the set of weak-$*$ functionals $\mu$ satisfying $\|\mu\| \le 1$ and $\mu(1) = 1$. -/
def stateSpace {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : Set (WeakDual ℂ A) :=
  {μ : WeakDual ℂ A | ‖WeakDual.toStrongDual μ‖ ≤ 1 ∧ μ 1 = 1}

/-- Definitional equality for `FunctionAlgebra.stateSpace`. -/
theorem stateSpace_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) :
    stateSpace A = {μ : WeakDual ℂ A | ‖WeakDual.toStrongDual μ‖ ≤ 1 ∧ μ 1 = 1} := by rfl

/-- Membership characterization for `FunctionAlgebra.stateSpace`. -/
@[simp, grind =]
theorem mem_stateSpace_iff {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (μ : WeakDual ℂ A) :
    μ ∈ stateSpace A ↔ ‖WeakDual.toStrongDual μ‖ ≤ 1 ∧ μ 1 = 1 := Iff.rfl

private theorem stateSpace_unitBall_eq {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) :
    {μ : WeakDual ℂ A | ‖WeakDual.toStrongDual μ‖ ≤ 1} =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ A) 1 := by
  ext μ; exact (mem_closedBall_zero_iff (a := WeakDual.toStrongDual μ)).symm

/-- The state space $K_A$ is weak-$*$ closed in `WeakDual ℂ A`. -/
theorem isClosed_stateSpace {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : IsClosed (stateSpace A) :=
  (stateSpace_unitBall_eq A ▸ WeakDual.isClosed_closedBall (0 : StrongDual ℂ A) 1).inter
    (isClosed_singleton.preimage (WeakDual.continuous_eval continuous_id (1 : A)))

/-- The state space $K_A$ is weak-$*$ compact in `WeakDual ℂ A`. -/
theorem isCompact_stateSpace {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : IsCompact (stateSpace A) :=
  (stateSpace_unitBall_eq A ▸
    WeakDual.isCompact_closedBall (0 : StrongDual ℂ A) 1).of_isClosed_subset
    (isClosed_stateSpace A) fun _ hμ ↦ hμ.1

private theorem norm_convex_comb_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ₁ μ₂ : WeakDual ℂ E} (h₁ : ‖WeakDual.toStrongDual μ₁‖ ≤ 1)
    (h₂ : ‖WeakDual.toStrongDual μ₂‖ ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : ‖WeakDual.toStrongDual (a • μ₁ + b • μ₂)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hlin : WeakDual.toStrongDual (a • μ₁ + b • μ₂) x = (a : ℂ) * μ₁ x + (b : ℂ) * μ₂ x := by
    change a • μ₁ x + b • μ₂ x = _
    simp [Complex.real_smul]
  rw [hlin]
  calc ‖(a : ℂ) * μ₁ x + (b : ℂ) * μ₂ x‖
      ≤ ‖(a : ℂ) * μ₁ x‖ + ‖(b : ℂ) * μ₂ x‖ := norm_add_le _ _
  _ = a * ‖μ₁ x‖ + b * ‖μ₂ x‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  _ ≤ a * (1 * ‖x‖) + b * (1 * ‖x‖) := by
      gcongr
      · exact ((WeakDual.toStrongDual μ₁).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right h₁ (norm_nonneg x))
      · exact ((WeakDual.toStrongDual μ₂).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right h₂ (norm_nonneg x))
  _ = ‖x‖ := by linear_combination ‖x‖ * hab

/-- The state space $K_A$ is convex over $\mathbb{R}$. -/
theorem convex_stateSpace {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : Convex ℝ (stateSpace A) := by
  intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
  rw [mem_stateSpace_iff] at hμ₁ hμ₂ ⊢
  refine ⟨norm_convex_comb_le_one hμ₁.1 hμ₂.1 ha hb hab, ?_⟩
  calc (a • μ₁ + b • μ₂) 1 = (a : ℂ) * μ₁ 1 + (b : ℂ) * μ₂ 1 := by
        change a • μ₁ 1 + b • μ₂ 1 = _; simp [Complex.real_smul]
  _ = (a : ℂ) * 1 + (b : ℂ) * 1 := by rw [hμ₁.2, hμ₂.2]
  _ = 1 := by exact_mod_cast (by linarith : a * 1 + b * 1 = 1)

/-- The point-evaluation state $\delta_t : f \mapsto f(t)$ on $A \subseteq C(K, \mathbb{C})$ in
`WeakDual ℂ A`. -/
def evalState {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t : K) : WeakDual ℂ A :=
  StrongDual.toWeakDual
    (LinearMap.mkContinuous
      { toFun := fun f ↦ (f : C(K, ℂ)) t
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun f ↦ by simpa [one_mul] using (f : C(K, ℂ)).norm_coe_le_norm t)

/-- Unapplied formula for `FunctionAlgebra.evalState`. -/
theorem evalState_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t : K) :
    (evalState A t : A → ℂ) = fun f : A ↦ (f : C(K, ℂ)) t := by rfl

/-- Pointwise evaluation formula for `FunctionAlgebra.evalState`. -/
@[simp, grind =]
theorem evalState_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t : K) (f : A) : evalState A t f = (f : C(K, ℂ)) t := by rfl

/-- The point-evaluation map $t \mapsto \delta_t$ into `WeakDual ℂ A` is weak-$*$ continuous. -/
theorem continuous_evalState {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : Continuous (evalState A) :=
  WeakDual.continuous_of_continuous_eval fun f ↦ (f : C(K, ℂ)).continuous

/-- Every point-evaluation state belongs to the state space $K_A$. -/
theorem evalState_mem_stateSpace {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t : K) : evalState A t ∈ stateSpace A := by
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_, rfl⟩
  simpa [one_mul] using (f : C(K, ℂ)).norm_coe_le_norm t

/-- When $K$ is nonempty, the state space $K_A$ is nonempty. -/
theorem nonempty_stateSpace {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (A : Subalgebra ℂ C(K, ℂ)) : (stateSpace A).Nonempty :=
  ⟨evalState A (Classical.arbitrary K), evalState_mem_stateSpace A _⟩

/-- Whenever $A$ separates points (in particular, when $A$ is a uniform algebra), `evalState A` is
injective. -/
theorem evalState_injective {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) :
    Function.Injective (evalState A) := by
  intro t₁ t₂ ht
  by_contra hne
  obtain ⟨_, ⟨f, hfA, rfl⟩, hfne⟩ := hA.separatesPoints hne
  exact hfne (DFunLike.congr_fun ht ⟨f, hfA⟩)

/-- The **Choquet boundary** $\Gamma_0(A) \subseteq K$ of a subalgebra
$A \subseteq C(K, \mathbb{C})$ consists of points $t \in K$ whose point-evaluation state
$\delta_t$ is a real extreme point of the state space $K_A$. -/
def choquetBoundary {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : Set K :=
  {t : K | evalState A t ∈ (stateSpace A).extremePoints ℝ}

/-- Definitional formula for `FunctionAlgebra.choquetBoundary`. -/
theorem choquetBoundary_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) :
    choquetBoundary A = {t : K | evalState A t ∈ (stateSpace A).extremePoints ℝ} := by rfl

/-- Membership characterization for `FunctionAlgebra.choquetBoundary`. -/
@[simp, grind =]
theorem mem_choquetBoundary_iff {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t : K) :
    t ∈ choquetBoundary A ↔ evalState A t ∈ (stateSpace A).extremePoints ℝ := Iff.rfl

private theorem weakDual_extremePoints_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S : Set (WeakDual ℂ E)} (hSc : IsCompact S) (hSne : S.Nonempty) :
    (S.extremePoints ℝ).Nonempty := by
  have : IsScalarTower ℝ ℂ (WeakDual ℂ E) :=
    ⟨fun r c μ ↦ WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun x ↦
      smul_assoc r c (μ x))⟩
  have : LocallyConvexSpace ℝ (WeakDual ℂ E) := (WeakDual.withSeminorms ℂ E).toLocallyConvexSpace
  exact hSc.extremePoints_nonempty hSne

private theorem weakDual_closure_convexHull_extremePoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S : Set (WeakDual ℂ E)} (hSc : IsCompact S) (hSconv : Convex ℝ S) :
    closure (convexHull ℝ (S.extremePoints ℝ)) = S := by
  have : IsScalarTower ℝ ℂ (WeakDual ℂ E) :=
    ⟨fun r c μ ↦ WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun x ↦
      smul_assoc r c (μ x))⟩
  have : LocallyConvexSpace ℝ (WeakDual ℂ E) := (WeakDual.withSeminorms ℂ E).toLocallyConvexSpace
  exact closure_convexHull_extremePoints hSc hSconv

private def dualRestrictWeak {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : WeakDual ℂ C(K, ℂ) →L[ℂ] WeakDual ℂ A where
  toLinearMap :=
    { toFun := fun ν ↦
        StrongDual.toWeakDual ((WeakDual.toStrongDual ν).comp A.toSubmodule.subtypeL)
      map_add' := fun _ _ ↦ WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦
        WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun _ ↦ rfl) }
  cont := WeakDual.continuous_of_continuous_eval fun f ↦
    WeakDual.continuous_eval continuous_id (f : C(K, ℂ))

private theorem complex_eq_one_of_openSegment_one {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ ≤ 1)
    (hz₂ : ‖z₂‖ ≤ 1) (hseg : (1 : ℂ) ∈ openSegment ℝ z₁ z₂) : z₁ = 1 ∧ z₂ = 1 := by
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have hre : a * z₁.re + b * z₂.re = 1 := by
    simpa [Complex.real_smul] using congrArg Complex.re hcomb
  have hz₁re : z₁.re ≤ 1 := (Complex.re_le_norm z₁).trans hz₁
  have hz₂re : z₂.re ≤ 1 := (Complex.re_le_norm z₂).trans hz₂
  have hz₁re_eq : z₁.re = 1 := by nlinarith
  have hz₂re_eq : z₂.re = 1 := by nlinarith
  have hz_im_zero : ∀ w : ℂ, ‖w‖ ≤ 1 → w.re = 1 → w.im = 0 := fun w hw hre1 ↦ by
    have hsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have := Complex.normSq_eq_norm_sq w
      rw [Complex.normSq_apply, ← sq, ← sq] at this
      nlinarith [norm_nonneg w]
    rw [hre1] at hsq
    nlinarith [sq_nonneg w.im]
  exact ⟨Complex.ext hz₁re_eq (hz_im_zero z₁ hz₁ hz₁re_eq),
    Complex.ext hz₂re_eq (hz_im_zero z₂ hz₂ hz₂re_eq)⟩

private def weakDualBall {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    Set (WeakDual ℂ C(K, ℂ)) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ C(K, ℂ)) 1

private theorem isExtreme_stateFiber {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) {μ : WeakDual ℂ A}
    (hμ : μ ∈ (stateSpace A).extremePoints ℝ) :
    IsExtreme ℝ (weakDualBall (K := K))
      {ν ∈ weakDualBall (K := K) | dualRestrictWeak A ν = μ} := by
  refine ⟨fun _ h ↦ h.1, fun ν₁ hν₁ ν₂ hν₂ ν hν hseg ↦ ?_⟩
  have hμ_mem : μ ∈ stateSpace A := extremePoints_subset hμ
  have hnorm_res : ∀ σ ∈ weakDualBall (K := K),
      ‖WeakDual.toStrongDual (dualRestrictWeak A σ)‖ ≤ 1 := fun σ hσ ↦ by
    rw [weakDualBall, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hσ
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    exact ((WeakDual.toStrongDual σ).le_opNorm (f : C(K, ℂ))).trans
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right hσ (norm_nonneg (f : C(K, ℂ))))
  have h1_bound : ∀ σ ∈ weakDualBall (K := K), ‖dualRestrictWeak A σ (1 : A)‖ ≤ 1 := fun σ hσ ↦ by
    have h1A : ‖(1 : A)‖ ≤ 1 :=
      (ContinuousMap.norm_le (1 : C(K, ℂ)) zero_le_one).mpr fun _ ↦ by simp
    calc ‖dualRestrictWeak A σ (1 : A)‖
        ≤ ‖WeakDual.toStrongDual (dualRestrictWeak A σ)‖ * ‖(1 : A)‖ :=
          (WeakDual.toStrongDual (dualRestrictWeak A σ)).le_opNorm (1 : A)
    _ ≤ 1 * 1 := mul_le_mul (hnorm_res σ hσ) h1A (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have hcomb_R : a • dualRestrictWeak A ν₁ + b • dualRestrictWeak A ν₂ = μ := by
    rw [← hν.2, ← hcomb]
    exact WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hseg_R : μ ∈ openSegment ℝ (dualRestrictWeak A ν₁) (dualRestrictWeak A ν₂) :=
    ⟨a, b, ha, hb, hab, hcomb_R⟩
  have hseg_one : (1 : ℂ) ∈
      openSegment ℝ (dualRestrictWeak A ν₁ (1 : A)) (dualRestrictWeak A ν₂ (1 : A)) := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    have hval := DFunLike.congr_fun hcomb_R (1 : A)
    change a • dualRestrictWeak A ν₁ (1 : A) + b • dualRestrictWeak A ν₂ (1 : A) = μ 1 at hval
    simpa [hμ_mem.2, Complex.real_smul] using hval
  obtain ⟨h1_1, h1_2⟩ :=
    complex_eq_one_of_openSegment_one (h1_bound ν₁ hν₁) (h1_bound ν₂ hν₂) hseg_one
  obtain ⟨eq₁, _⟩ :=
    (mem_extremePoints.mp hμ).2 _ ⟨hnorm_res ν₁ hν₁, h1_1⟩ _ ⟨hnorm_res ν₂ hν₂, h1_2⟩ hseg_R
  exact ⟨hν₁, eq₁⟩

private theorem mem_extremePoints_weakDualBall_iff_eval {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Nonempty K] {ν : WeakDual ℂ C(K, ℂ)} :
    ν ∈ (weakDualBall (K := K)).extremePoints ℝ ↔
      ∃ (t : K) (ζ : ℂ), ‖ζ‖ = 1 ∧ WeakDual.toStrongDual ν = ζ • ContinuousMap.evalCLM ℂ t := by
  let e : WeakDual ℂ C(K, ℂ) ≃ₗ[ℝ] StrongDual ℂ C(K, ℂ) :=
    { toFun := WeakDual.toStrongDual
      invFun := StrongDual.toWeakDual
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have himg : e '' (weakDualBall (K := K)) = Metric.closedBall (0 : StrongDual ℂ C(K, ℂ)) 1 := by
    ext σ
    simp only [Set.mem_image, weakDualBall, Set.mem_preimage, Metric.mem_closedBall,
      dist_zero_right, e]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hσ ↦ ⟨StrongDual.toWeakDual σ, hσ, rfl⟩⟩
  have hmem : e ν ∈ (Metric.closedBall (0 : StrongDual ℂ C(K, ℂ)) 1).extremePoints ℝ ↔
      ν ∈ (weakDualBall (K := K)).extremePoints ℝ := by
    rw [← himg, ← image_extremePoints e (weakDualBall (K := K))]
    exact e.injective.mem_set_image
  rw [← hmem]
  exact ContinuousMap.mem_extremePoints_dual_closedBall_one_iff

/-- Every real extreme point of the state space $K_A$ of a uniform algebra is a unique
point-evaluation state $\delta_t$ (in particular, $t \in \Gamma_0(A)$). -/
theorem existsUnique_evalState_of_mem_extremePoints_stateSpace {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A)
    {μ : WeakDual ℂ A} (hμ : μ ∈ (stateSpace A).extremePoints ℝ) :
    ∃! t : K, μ = evalState A t := by
  have hμ_mem : μ ∈ stateSpace A := extremePoints_subset hμ
  have hne : Nonempty K := by
    by_contra hK
    rw [not_nonempty_iff] at hK
    have h10 : (1 : A) = 0 := Subtype.ext (ContinuousMap.ext fun x ↦ False.elim (IsEmpty.false x))
    have := hμ_mem.2
    rw [h10, map_zero] at this
    exact zero_ne_one this
  let F : Set (WeakDual ℂ C(K, ℂ)) := {ν ∈ weakDualBall (K := K) | dualRestrictWeak A ν = μ}
  have hF_ne : F.Nonempty := by
    obtain ⟨ν₀, hν₀_ext, hν₀_norm⟩ :=
      exists_extension_norm_eq A.toSubmodule (WeakDual.toStrongDual μ)
    refine ⟨StrongDual.toWeakDual ν₀, ?_, ?_⟩
    · simp only [weakDualBall, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_zero]
      exact hν₀_norm.trans_le hμ_mem.1
    · exact WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun f ↦ hν₀_ext f)
  have hF_comp : IsCompact F :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ C(K, ℂ)) 1).inter_right
      (isClosed_singleton.preimage (dualRestrictWeak A).continuous)
  obtain ⟨ν₁, hν₁_ext⟩ := weakDual_extremePoints_nonempty hF_comp hF_ne
  have hν₁_ball : ν₁ ∈ (weakDualBall (K := K)).extremePoints ℝ :=
    (isExtreme_stateFiber A hμ).extremePoints_subset_extremePoints hν₁_ext
  obtain ⟨t, ζ, _, hν₁_eq⟩ := mem_extremePoints_weakDualBall_iff_eval.mp hν₁_ball
  have hν₁_mem : ν₁ ∈ F := extremePoints_subset hν₁_ext
  have hζ : ζ = 1 := by
    calc ζ = (ζ • ContinuousMap.evalCLM ℂ t) (1 : C(K, ℂ)) := by simp
    _ = WeakDual.toStrongDual ν₁ ((1 : A) : C(K, ℂ)) := by simp [← hν₁_eq]
    _ = dualRestrictWeak A ν₁ (1 : A) := rfl
    _ = μ 1 := by rw [hν₁_mem.2]
    _ = 1 := hμ_mem.2
  have hμ_eq : μ = evalState A t := by
    rw [← hν₁_mem.2]
    refine WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun f ↦ ?_)
    calc dualRestrictWeak A ν₁ f = WeakDual.toStrongDual ν₁ (f : C(K, ℂ)) := rfl
    _ = (ζ • ContinuousMap.evalCLM ℂ t) (f : C(K, ℂ)) := by rw [hν₁_eq]
    _ = (f : C(K, ℂ)) t := by simp [hζ]
  exact ⟨t, hμ_eq, fun s hs ↦ evalState_injective hA (hs.symm.trans hμ_eq)⟩

/-- For a uniform algebra on a nonempty compact Hausdorff space, the Choquet boundary
$\Gamma_0(A)$ is a boundary for $A$. -/
theorem isBoundary_choquetBoundary {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [Nonempty K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) :
    IsBoundary A (choquetBoundary A) := by
  intro f hfA
  by_cases hf0 : f = 0
  · obtain ⟨μ, hμ⟩ :=
      weakDual_extremePoints_nonempty (isCompact_stateSpace A) (nonempty_stateSpace A)
    obtain ⟨t₀, ht₀_eq, _⟩ := existsUnique_evalState_of_mem_extremePoints_stateSpace hA hμ
    exact ⟨t₀, (mem_choquetBoundary_iff A t₀).mpr (ht₀_eq ▸ hμ), by simp [hf0]⟩
  · have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    obtain ⟨t₁, _, ht₁_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.norm.continuousOn
    have hft₁_norm : ‖f t₁‖ = ‖f‖ := le_antisymm (f.norm_coe_le_norm t₁)
      ((ContinuousMap.norm_le f (norm_nonneg (f t₁))).mpr fun t ↦ ht₁_max (Set.mem_univ t))
    have hft₁_ne : f t₁ ≠ 0 := norm_pos_iff.mp (hft₁_norm.symm ▸ hfpos)
    let ζ : ℂ := (‖f‖ : ℂ) * (f t₁)⁻¹
    have hζ : ‖ζ‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfpos.le, norm_inv, hft₁_norm,
        mul_inv_cancel₀ hfpos.ne']
    let g : A := ζ • ⟨f, hfA⟩
    have hg_norm : ‖g‖ = ‖f‖ := by change ‖ζ • f‖ = ‖f‖; rw [norm_smul, hζ, one_mul]
    have hgt₁ : (g : C(K, ℂ)) t₁ = ‖f‖ := by
      change ζ * f t₁ = (‖f‖ : ℂ)
      rw [mul_assoc, inv_mul_cancel₀ hft₁_ne, mul_one]
    let E : Set (WeakDual ℂ A) := {μ ∈ stateSpace A | (μ g).re = ‖f‖}
    have hE_ne : E.Nonempty := ⟨evalState A t₁, evalState_mem_stateSpace A t₁, by simp [hgt₁]⟩
    have hE_comp : IsCompact E := (isCompact_stateSpace A).inter_right <|
      isClosed_singleton.preimage <|
        Complex.continuous_re.comp (WeakDual.continuous_eval continuous_id g)
    have hE_ext : IsExtreme ℝ (stateSpace A) E := by
      refine ⟨fun _ h ↦ h.1, fun μ₁ hμ₁ μ₂ hμ₂ μ hμ hseg ↦ ?_⟩
      rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
      have hre_le : ∀ ν ∈ stateSpace A, (ν g).re ≤ ‖f‖ := fun ν hν ↦ by
        calc (ν g).re ≤ ‖ν g‖ := Complex.re_le_norm _
        _ ≤ ‖WeakDual.toStrongDual ν‖ * ‖g‖ := (WeakDual.toStrongDual ν).le_opNorm g
        _ ≤ 1 * ‖f‖ := mul_le_mul hν.1 hg_norm.le (norm_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _
      have hre1 := hre_le μ₁ hμ₁
      have hre2 := hre_le μ₂ hμ₂
      have hre_sum : a * (μ₁ g).re + b * (μ₂ g).re = ‖f‖ := by
        have hval := congrArg (fun ν : WeakDual ℂ A ↦ (ν g).re) hcomb
        change (a • μ₁ g + b • μ₂ g).re = (μ g).re at hval
        simpa [hμ.2, Complex.add_re, Complex.real_smul] using hval
      have hp1 : 0 ≤ a * (‖f‖ - (μ₁ g).re) := mul_nonneg ha.le (sub_nonneg.mpr hre1)
      have hp2 : 0 ≤ b * (‖f‖ - (μ₂ g).re) := mul_nonneg hb.le (sub_nonneg.mpr hre2)
      exact ⟨hμ₁, by nlinarith⟩
    obtain ⟨μ₀, hμ₀_ext⟩ := weakDual_extremePoints_nonempty hE_comp hE_ne
    have hμ₀_state : μ₀ ∈ (stateSpace A).extremePoints ℝ :=
      hE_ext.extremePoints_subset_extremePoints hμ₀_ext
    obtain ⟨t₀, ht₀_eq, _⟩ := existsUnique_evalState_of_mem_extremePoints_stateSpace hA hμ₀_state
    have hnorm_ge : ‖f‖ ≤ ‖f t₀‖ := by
      calc ‖f‖ = (μ₀ g).re := (extremePoints_subset hμ₀_ext).2.symm
      _ ≤ ‖μ₀ g‖ := Complex.re_le_norm _
      _ = ‖ζ * f t₀‖ := by rw [ht₀_eq]; rfl
      _ = ‖f t₀‖ := by rw [norm_mul, hζ, one_mul]
    exact ⟨t₀, (mem_choquetBoundary_iff A t₀).mpr (ht₀_eq ▸ hμ₀_state),
      le_antisymm (f.norm_coe_le_norm t₀) hnorm_ge⟩

section ExtremePointsClosedBall
open scoped ComplexOrder

/-- A point $t \in K$ lies in `FunctionAlgebra.choquetBoundary A` if and only if its
point-evaluation functional is a real extreme point of the closed unit ball in `A^*`
(expressed via `Set.extremePoints ℂ` under `ComplexOrder`). -/
theorem mem_choquetBoundary_iff_extremePoints_closedBall {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (A : Subalgebra ℂ C(K, ℂ)) (t : K) :
    t ∈ choquetBoundary A ↔
      WeakDual.toStrongDual (evalState A t) ∈
        Set.extremePoints ℂ (Metric.closedBall (0 : StrongDual ℂ A) 1) := by
  rw [mem_choquetBoundary_iff, mem_extremePoints, mem_extremePoints]
  have h1 : ‖(1 : A)‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by
    change ‖(1 : ℂ)‖ ≤ 1; simp
  constructor
  · rintro ⟨hmem, hext⟩
    refine ⟨(@mem_closedBall_zero_iff (StrongDual ℂ A) _ _ 1).mpr hmem.1,
      fun φ₁ hφ₁ φ₂ hφ₂ hseg ↦ ?_⟩
    have hφ₁n : ‖φ₁‖ ≤ 1 := (@mem_closedBall_zero_iff (StrongDual ℂ A) _ _ 1).mp hφ₁
    have hφ₂n : ‖φ₂‖ ≤ 1 := (@mem_closedBall_zero_iff (StrongDual ℂ A) _ _ 1).mp hφ₂
    have hφ₁_1 : ‖φ₁ 1‖ ≤ 1 := (φ₁.le_opNorm (1 : A)).trans
      ((mul_le_mul hφ₁n h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hφ₂_1 : ‖φ₂ 1‖ ≤ 1 := (φ₂.le_opNorm (1 : A)).trans
      ((mul_le_mul hφ₂n h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have ha' := Complex.lt_def.mp ha; have hb' := Complex.lt_def.mp hb
    have ha_eq : (a.re : ℂ) = a := Complex.ext rfl ha'.2
    have hb_eq : (b.re : ℂ) = b := Complex.ext rfl hb'.2
    have hev : WeakDual.toStrongDual (evalState A t) 1 = 1 := by simp [evalState_apply]
    have h1seg : (1 : ℂ) ∈ openSegment ℝ (φ₁ 1) (φ₂ 1) :=
      ⟨a.re, b.re, ha'.1, hb'.1, congrArg Complex.re hab, by
        have hval := congrArg (fun φ : StrongDual ℂ A ↦ φ 1) hcomb
        rw [← ha_eq, ← hb_eq] at hval; simpa [hev, Complex.real_smul] using hval⟩
    obtain ⟨h1a, h1b⟩ := complex_eq_one_of_openSegment_one hφ₁_1 hφ₂_1 h1seg
    have hcomb_wd : a.re • StrongDual.toWeakDual φ₁ + b.re • StrongDual.toWeakDual φ₂ =
        evalState A t := by
      apply WeakDual.toStrongDual.injective; ext f
      have hval := congrArg (fun φ : StrongDual ℂ A ↦ φ f) hcomb
      rw [← ha_eq, ← hb_eq] at hval
      change a.re • φ₁ f + b.re • φ₂ f = WeakDual.toStrongDual (evalState A t) f
      simpa [Complex.real_smul] using hval
    have hst := hext (StrongDual.toWeakDual φ₁) ⟨hφ₁n, h1a⟩
      (StrongDual.toWeakDual φ₂) ⟨hφ₂n, h1b⟩
      ⟨a.re, b.re, ha'.1, hb'.1, congrArg Complex.re hab, hcomb_wd⟩
    exact ⟨congrArg WeakDual.toStrongDual hst.1, congrArg WeakDual.toStrongDual hst.2⟩
  · rintro ⟨_, hext⟩
    refine ⟨evalState_mem_stateSpace A t, fun μ₁ hμ₁ μ₂ hμ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hcomb_sd : (a : ℂ) • WeakDual.toStrongDual μ₁ + (b : ℂ) • WeakDual.toStrongDual μ₂ =
        WeakDual.toStrongDual (evalState A t) := by
      ext f; have hval := congrArg (fun ν : WeakDual ℂ A ↦ ν f) hcomb
      change a • μ₁ f + b • μ₂ f = evalState A t f at hval
      simpa [Complex.real_smul] using hval
    have hst := hext (WeakDual.toStrongDual μ₁)
      ((@mem_closedBall_zero_iff (StrongDual ℂ A) _ _ 1).mpr hμ₁.1)
      (WeakDual.toStrongDual μ₂)
      ((@mem_closedBall_zero_iff (StrongDual ℂ A) _ _ 1).mpr hμ₂.1)
      ⟨(a : ℂ), (b : ℂ), Complex.zero_lt_real.mpr ha, Complex.zero_lt_real.mpr hb,
        by exact_mod_cast hab, hcomb_sd⟩
    exact ⟨WeakDual.toStrongDual.injective hst.1, WeakDual.toStrongDual.injective hst.2⟩

/-- The Choquet boundary of a subalgebra $A \subseteq C(K, \mathbb{C})$ coincides with the Choquet
boundary of its uniform closure `A.topologicalClosure`. -/
theorem choquetBoundary_topologicalClosure {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : choquetBoundary A.topologicalClosure = choquetBoundary A := by
  let ι : A →ₗ[ℂ] A.topologicalClosure :=
    { toFun := fun f ↦ ⟨f.val, Subalgebra.le_topologicalClosure A f.property⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hι_dense : DenseRange ι := by
    simp only [denseRange_iff_closure_range, eq_univ_iff_forall, Metric.mem_closure_iff]
    rintro ⟨g, hg⟩ ε hε
    obtain ⟨f, hfA, hd⟩ := Metric.mem_closure_iff.mp hg ε hε
    exact ⟨ι ⟨f, hfA⟩, ⟨⟨f, hfA⟩, rfl⟩, hd⟩
  let extFn : StrongDual ℂ A → StrongDual ℂ A.topologicalClosure :=
    fun φ ↦ φ.toLinearMap.extendOfNorm ι
  have hext_eq : ∀ (φ : StrongDual ℂ A) (f : A), extFn φ (ι f) = φ f := fun φ f ↦
    LinearMap.extendOfNorm_eq hι_dense ⟨‖φ‖, fun g ↦ φ.le_opNorm g⟩ f
  have h_dense : ∀ (ψ₁ ψ₂ : StrongDual ℂ A.topologicalClosure),
      (∀ f : A, ψ₁ (ι f) = ψ₂ (ι f)) → ψ₁ = ψ₂ :=
    fun ψ₁ ψ₂ h ↦ ContinuousLinearMap.ext fun y ↦
      hι_dense.induction_on y (isClosed_eq ψ₁.continuous ψ₂.continuous) h
  let Φ : StrongDual ℂ A ≃ₗᵢ[ℂ] StrongDual ℂ A.topologicalClosure :=
    { toFun := extFn, invFun := fun ψ ↦ ψ.comp (ι.mkContinuous 1 fun f ↦ by rw [one_mul]; rfl),
      left_inv := fun φ ↦ by ext f; exact hext_eq φ f,
      right_inv := fun ψ ↦ h_dense _ _ fun f ↦ hext_eq _ f,
      map_add' := fun _ _ ↦ h_dense _ _ fun f ↦ by simp only [add_apply, hext_eq],
      map_smul' := fun _ _ ↦ h_dense _ _ fun f ↦ by
        simp only [smul_apply, hext_eq, RingHom.id_apply],
      norm_map' := fun φ ↦ le_antisymm
        (LinearMap.opNorm_extendOfNorm_le hι_dense (norm_nonneg φ) fun g ↦ φ.le_opNorm g)
        (ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg (extFn φ)) fun f ↦ by
          rw [← hext_eq φ f]; exact (extFn φ).le_opNorm (ι f)) }
  have hΦ_eval : ∀ t : K, Φ (WeakDual.toStrongDual (evalState A t)) =
      WeakDual.toStrongDual (evalState A.topologicalClosure t) := fun t ↦
    h_dense _ _ fun f ↦ hext_eq (WeakDual.toStrongDual (evalState A t)) f
  have hmem_iff : ∀ φ : StrongDual ℂ A,
      Φ φ ∈ Metric.closedBall (0 : StrongDual ℂ A.topologicalClosure) 1 ↔
        φ ∈ Metric.closedBall (0 : StrongDual ℂ A) 1 := fun φ ↦ by
    rw [@mem_closedBall_zero_iff (StrongDual ℂ A.topologicalClosure) _ (Φ φ) 1,
      @mem_closedBall_zero_iff (StrongDual ℂ A) _ φ 1, Φ.norm_map]
  ext t; simp only [mem_choquetBoundary_iff_extremePoints_closedBall, mem_extremePoints]
  rw [← hΦ_eval t]; constructor
  · rintro ⟨_, hext⟩
    refine ⟨(@mem_closedBall_zero_iff (StrongDual ℂ A) _ _ 1).mpr
      (evalState_mem_stateSpace A t).1, fun φ₁ hφ₁ φ₂ hφ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hst := hext (Φ φ₁) ((hmem_iff φ₁).mpr hφ₁) (Φ φ₂) ((hmem_iff φ₂).mpr hφ₂)
      ⟨a, b, ha, hb, hab, by rw [← Φ.map_smul, ← Φ.map_smul, ← Φ.map_add, hcomb]⟩
    exact ⟨Φ.injective hst.1, Φ.injective hst.2⟩
  · rintro ⟨_, hext⟩
    refine ⟨(hmem_iff _).mpr ((@mem_closedBall_zero_iff (StrongDual ℂ A) _ _ 1).mpr
      (evalState_mem_stateSpace A t).1), fun ψ₁ hψ₁ ψ₂ hψ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hst := hext (Φ.symm ψ₁) ((hmem_iff _).mp (by rwa [Φ.apply_symm_apply]))
      (Φ.symm ψ₂) ((hmem_iff _).mp (by rwa [Φ.apply_symm_apply]))
      ⟨a, b, ha, hb, hab, by
        rw [← Φ.symm.map_smul, ← Φ.symm.map_smul, ← Φ.symm.map_add, hcomb, Φ.symm_apply_apply]⟩
    exact ⟨Φ.symm.injective (hst.1.trans (Φ.symm_apply_apply _).symm),
      Φ.symm.injective (hst.2.trans (Φ.symm_apply_apply _).symm)⟩

end ExtremePointsClosedBall

end StateSpaceAndChoquet

/-! ### 3. Strong Boundary Points and Characterization of the Shilov Boundary -/

section StrongBoundaryAndShilov

/-- A point $t_0 \in K$ is a **strong boundary point** for $A \subseteq C(K, \mathbb{C})$ if
for every open neighborhood $U$ of $t_0$, there exists $f \in A$ with $f(t_0) = 1 = \|f\|_\infty$
and a uniform bound $r < 1$ such that $|f(t)| \le r$ for all $t \in U^c$. -/
def StrongBoundaryPoint {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t₀ : K) : Prop :=
  ∀ U : Set K, IsOpen U → t₀ ∈ U →
    ∃ f ∈ A, f t₀ = 1 ∧ ‖f‖ = 1 ∧ ∃ r < 1, ∀ t ∈ Uᶜ, ‖f t‖ ≤ r

/-- Definitional equality for `FunctionAlgebra.StrongBoundaryPoint`. -/
theorem strongBoundaryPoint_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t₀ : K) :
    StrongBoundaryPoint A t₀ = (∀ U : Set K, IsOpen U → t₀ ∈ U →
      ∃ f ∈ A, f t₀ = 1 ∧ ‖f‖ = 1 ∧ ∃ r < 1, ∀ t ∈ Uᶜ, ‖f t‖ ≤ r) := by rfl

/-- Equivalence characterization of `FunctionAlgebra.StrongBoundaryPoint`. -/
@[simp, grind =]
theorem strongBoundaryPoint_iff {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t₀ : K) :
    StrongBoundaryPoint A t₀ ↔ ∀ U : Set K, IsOpen U → t₀ ∈ U →
      ∃ f ∈ A, f t₀ = 1 ∧ ‖f‖ = 1 ∧ ∃ r < 1, ∀ t ∈ Uᶜ, ‖f t‖ ≤ r := Iff.rfl

/-- The **strong boundary** of $A \subseteq C(K, \mathbb{C})$ is the set of strong boundary
points of $A$. -/
@[expose] def strongBoundary {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) : Set K := {t₀ : K | StrongBoundaryPoint A t₀}

/-- Definitional formula for `FunctionAlgebra.strongBoundary`. -/
theorem strongBoundary_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) :
    strongBoundary A = {t₀ : K | StrongBoundaryPoint A t₀} := rfl

/-- Membership characterization for `FunctionAlgebra.strongBoundary`. -/
@[simp, grind =]
theorem mem_strongBoundary_iff {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t₀ : K) :
    t₀ ∈ strongBoundary A ↔ StrongBoundaryPoint A t₀ := Iff.rfl

/-- Neighborhood-and-tolerance characterization of `FunctionAlgebra.StrongBoundaryPoint`: $t_0$ is
a strong boundary point if and only if for every neighborhood $U \in \mathcal{N}(t_0)$ and every
$\varepsilon > 0$, there exists $f \in A$ with $f(t_0) = 1 = \|f\|_\infty$ and
$\|f(t)\| \le \varepsilon$ for all $t \notin U$. -/
theorem strongBoundaryPoint_iff_forall_nhds {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (t₀ : K) :
    StrongBoundaryPoint A t₀ ↔
      ∀ U ∈ 𝓝 t₀, ∀ ε > 0, ∃ f ∈ A, f t₀ = 1 ∧ ‖f‖ = 1 ∧ ∀ t ∉ U, ‖f t‖ ≤ ε := by
  constructor
  · intro ht₀ U hU ε hε
    obtain ⟨V, hVU, hVopen, ht₀V⟩ := mem_nhds_iff.mp hU
    obtain ⟨f, hfA, hft₀, hfnorm, r, hrlt, hr⟩ := ht₀ V hVopen ht₀V
    let r₁ : ℝ := max r 0
    have hr₁0 : 0 ≤ r₁ := le_max_right _ _
    have hr₁1 : r₁ < 1 := max_lt hrlt zero_lt_one
    obtain ⟨n, hn⟩ : ∃ n : ℕ, r₁ ^ n ≤ ε := by
      rcases eq_or_lt_of_le hr₁0 with hr0 | _
      · exact ⟨1, by rw [← hr0, zero_pow one_ne_zero]; exact hε.le⟩
      · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hr₁1; exact ⟨n, hn.le⟩
    refine ⟨f ^ n, A.pow_mem hfA n, by simp [hft₀], le_antisymm ?_ ?_, fun t htU ↦ ?_⟩
    · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
      simp only [FunLike.coe_pow, Pi.pow_apply, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ((f.norm_coe_le_norm t).trans_eq hfnorm)
    · calc (1 : ℝ) = ‖(f ^ n) t₀‖ := by simp [hft₀]
      _ ≤ ‖f ^ n‖ := (f ^ n).norm_coe_le_norm t₀
    · simp only [FunLike.coe_pow, Pi.pow_apply, norm_pow]
      have htVc : t ∈ Vᶜ := fun htV ↦ htU (hVU htV)
      exact (pow_le_pow_left₀ (norm_nonneg _) ((hr t htVc).trans (le_max_left _ _)) n).trans hn
  · intro ht₀ U hU ht₀U
    obtain ⟨f, hfA, hft₀, hfnorm, hf_out⟩ := ht₀ U (hU.mem_nhds ht₀U) (1 / 2) (by norm_num)
    exact ⟨f, hfA, hft₀, hfnorm, 1 / 2, by norm_num, hf_out⟩

/-- Every strong peak point of a subalgebra $A \subseteq C(K, \mathbb{C})$ is a strong boundary
point. -/
theorem StrongPeakPointCompact.strongBoundaryPoint {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {A : Subalgebra ℂ C(K, ℂ)} {t₀ : K}
    (ht₀ : StrongPeakPointCompact A t₀) : StrongBoundaryPoint A t₀ := by
  obtain ⟨f, hfA, hf0, hft₀, hpeak⟩ := (strongPeakPointCompact_iff A t₀).mp ht₀
  have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  have hft₀_ne : f t₀ ≠ 0 := norm_pos_iff.mp (hft₀.symm ▸ hfpos)
  let c : ℂ := (f t₀)⁻¹
  let g : C(K, ℂ) := c • f
  have hgnorm : ‖g‖ = 1 := by rw [norm_smul, norm_inv, hft₀, inv_mul_cancel₀ hfpos.ne']
  have hgt₀ : g t₀ = 1 := inv_mul_cancel₀ hft₀_ne
  intro U hU ht₀U
  obtain ⟨r₀, hr₀lt, hr₀⟩ := hpeak U hU ht₀U
  refine ⟨g, A.smul_mem hfA c, hgt₀, hgnorm, r₀ / ‖f‖, (div_lt_one hfpos).mpr hr₀lt,
    fun t ht ↦ ?_⟩
  change ‖c * f t‖ ≤ r₀ / ‖f‖
  rw [norm_mul, norm_inv, hft₀, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (hr₀ t ht) hfpos.le

/-- Every strong boundary point of a subalgebra $A \subseteq C(K, \mathbb{C})$ on a compact
Hausdorff space belongs to its Choquet boundary. -/
theorem StrongBoundaryPoint.mem_choquetBoundary {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} {t₀ : K}
    (ht₀ : StrongBoundaryPoint A t₀) : t₀ ∈ choquetBoundary A := by
  rw [mem_choquetBoundary_iff, mem_extremePoints]
  refine ⟨evalState_mem_stateSpace A t₀, fun μ₁ hμ₁ μ₂ hμ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  obtain ⟨ν₁, hν₁_ext, hν₁_norm⟩ :=
    exists_extension_norm_eq A.toSubmodule (WeakDual.toStrongDual μ₁)
  obtain ⟨ν₂, hν₂_ext, hν₂_norm⟩ :=
    exists_extension_norm_eq A.toSubmodule (WeakDual.toStrongDual μ₂)
  let _ : MeasurableSpace K := borel K; have _ : BorelSpace K := ⟨rfl⟩
  let ρ₁ := MeasureTheory.ComplexRadon.totalVariationMeasure ν₁
  let ρ₂ := MeasureTheory.ComplexRadon.totalVariationMeasure ν₂
  have hρ₁_univ : ρ₁.real Set.univ ≤ 1 := by
    rw [MeasureTheory.ComplexRadon.real_totalVariationMeasure_univ, hν₁_norm]; exact hμ₁.1
  have hρ₂_univ : ρ₂.real Set.univ ≤ 1 := by
    rw [MeasureTheory.ComplexRadon.real_totalVariationMeasure_univ, hν₂_norm]; exact hμ₂.1
  have hcompl_zero : ∀ U : Set K, IsOpen U → t₀ ∈ U → ρ₁ Uᶜ = 0 ∧ ρ₂ Uᶜ = 0 := by
    intro U hU ht₀U
    obtain ⟨f, hfA, hft₀, hfnorm, r, hrlt, hr⟩ := ht₀ U hU ht₀U
    let r₁ : ℝ := max r 0; have hr₁_lt : r₁ < 1 := max_lt hrlt zero_lt_one
    have hf_le : ∀ t : K, ‖f t‖ ≤ 1 - (Uᶜ).indicator (fun _ : K ↦ 1 - r₁) t := fun t ↦ by
      by_cases ht : t ∈ Uᶜ
      · simp only [Set.indicator_of_mem ht]; linarith [(hr t ht).trans (le_max_left r 0)]
      · simp only [Set.indicator_of_notMem ht, sub_zero]
        exact (f.norm_coe_le_norm t).trans_eq hfnorm
    have hre_bound : ∀ (ν : StrongDual ℂ C(K, ℂ)),
        (MeasureTheory.ComplexRadon.totalVariationMeasure ν).real Set.univ ≤ 1 →
        (ν f).re ≤ 1 - (1 - r₁) *
          (MeasureTheory.ComplexRadon.totalVariationMeasure ν).real Uᶜ := by
      intro ν hν_univ
      let ρ := MeasureTheory.ComplexRadon.totalVariationMeasure ν
      let u := MeasureTheory.ComplexRadon.rnPhase ν
      rw [MeasureTheory.ComplexRadon.apply_eq_integral_rnPhase ν f]
      have hint_prod : MeasureTheory.Integrable (fun t ↦ f t * u t) ρ :=
        (MeasureTheory.ComplexRadon.integrable_rnPhase ν).norm.mono
          (f.continuous.measurable.mul
            (MeasureTheory.ComplexRadon.measurable_rnPhase ν)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t ↦ by
            rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
            exact mul_le_of_le_one_left (norm_nonneg (u t))
              ((f.norm_coe_le_norm t).trans_eq hfnorm))
      have hint_ind : MeasureTheory.Integrable
          (fun t ↦ 1 - (Uᶜ).indicator (fun _ : K ↦ 1 - r₁) t) ρ :=
        (MeasureTheory.integrable_const 1).sub
          ((MeasureTheory.integrable_const (1 - r₁)).indicator hU.isClosed_compl.measurableSet)
      have hle_int := MeasureTheory.integral_mono_ae hint_prod.re hint_ind <| by
        filter_upwards [MeasureTheory.ComplexRadon.ae_norm_rnPhase_eq_one ν] with t ht
        exact (Complex.re_le_norm _).trans
          ((by rw [norm_mul, ht, mul_one] : ‖f t * u t‖ = ‖f t‖).trans_le (hf_le t))
      have hind_int : (∫ t, 1 - (Uᶜ).indicator (fun _ : K ↦ 1 - r₁) t ∂ρ) =
          ρ.real Set.univ - (1 - r₁) * ρ.real Uᶜ := by
        rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const 1)
          ((MeasureTheory.integrable_const (1 - r₁)).indicator hU.isClosed_compl.measurableSet),
          MeasureTheory.integral_const, smul_eq_mul, mul_one,
          MeasureTheory.integral_indicator_const (1 - r₁) hU.isClosed_compl.measurableSet,
          smul_eq_mul, mul_comm]
      rw [_root_.integral_re hint_prod] at hle_int
      have hre_eq : RCLike.re (∫ t, f t * u t ∂ρ) = (∫ t, f t * u t ∂ρ).re := rfl; linarith
    have hsum_one : a * (ν₁ f).re + b * (ν₂ f).re = 1 := by
      have hval := congrArg (fun σ : WeakDual ℂ A ↦ (σ ⟨f, hfA⟩).re) hcomb
      have h1 : (μ₁ ⟨f, hfA⟩).re = (ν₁ f).re := congrArg Complex.re (hν₁_ext ⟨f, hfA⟩).symm
      have h2 : (μ₂ ⟨f, hfA⟩).re = (ν₂ f).re := congrArg Complex.re (hν₂_ext ⟨f, hfA⟩).symm
      change (a • μ₁ ⟨f, hfA⟩ + b • μ₂ ⟨f, hfA⟩).re = ((evalState A t₀) ⟨f, hfA⟩).re at hval
      simpa [Complex.add_re, Complex.real_smul, h1, h2, hft₀] using hval
    have hb1 := hre_bound ν₁ hρ₁_univ; have hb2 := hre_bound ν₂ hρ₂_univ
    have hp1 : 0 ≤ a * (1 - r₁) * ρ₁.real Uᶜ :=
      mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hr₁_lt.le)) MeasureTheory.measureReal_nonneg
    have hp2 : 0 ≤ b * (1 - r₁) * ρ₂.real Uᶜ :=
      mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hr₁_lt.le)) MeasureTheory.measureReal_nonneg
    have hsum_le : a * (1 - r₁) * ρ₁.real Uᶜ + b * (1 - r₁) * ρ₂.real Uᶜ ≤ 0 := by nlinarith
    have hz1 : ρ₁.real Uᶜ = 0 := (mul_eq_zero.mp (by linarith)).resolve_left
      (mul_pos ha (sub_pos.mpr hr₁_lt)).ne'
    have hz2 : ρ₂.real Uᶜ = 0 := (mul_eq_zero.mp (by linarith)).resolve_left
      (mul_pos hb (sub_pos.mpr hr₁_lt)).ne'
    exact ⟨(MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top ρ₁ _)).mp hz1,
      (MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top ρ₂ _)).mp hz2⟩
  have hrec : ∀ (μ : WeakDual ℂ A) (ν : StrongDual ℂ C(K, ℂ)), μ ∈ stateSpace A →
      (∀ x : A, ν x = μ x) → (∀ U : Set K, IsOpen U → t₀ ∈ U →
        MeasureTheory.ComplexRadon.totalVariationMeasure ν Uᶜ = 0) → μ = evalState A t₀ := by
    intro μ ν hμ_mem hν_ext hν_zero
    refine WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun g ↦ ?_)
    let ρ := MeasureTheory.ComplexRadon.totalVariationMeasure ν
    let u := MeasureTheory.ComplexRadon.rnPhase ν
    have hae_eq : ∀ᵐ t ∂ρ, (g : C(K, ℂ)) t = (g : C(K, ℂ)) t₀ := by
      have hae_n : ∀ n : ℕ, ∀ᵐ t ∂ρ, ‖(g : C(K, ℂ)) t - (g : C(K, ℂ)) t₀‖ < 1 / ((n : ℝ) + 1) :=
        fun n ↦ by
          rw [MeasureTheory.ae_iff]
          exact hν_zero _
            (isOpen_lt ((g : C(K, ℂ)).continuous.sub continuous_const).norm continuous_const)
            (by change ‖(g : C(K, ℂ)) t₀ - (g : C(K, ℂ)) t₀‖ < _
                rw [sub_self, norm_zero]; positivity)
      filter_upwards [MeasureTheory.ae_all_iff.mpr hae_n] with t ht
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε; rw [zero_add]; exact (ht n).le.trans hn.le)
        (norm_nonneg _)))
    have hu_int : (∫ t, u t ∂ρ) = 1 := by
      have hint1 : ν (1 : C(K, ℂ)) = 1 := (hν_ext 1).trans hμ_mem.2
      simpa [hint1] using
        (MeasureTheory.ComplexRadon.apply_eq_integral_rnPhase ν (1 : C(K, ℂ))).symm
    calc WeakDual.toStrongDual μ g = ν (g : C(K, ℂ)) := (hν_ext g).symm
    _ = ∫ t, (g : C(K, ℂ)) t * u t ∂ρ :=
        MeasureTheory.ComplexRadon.apply_eq_integral_rnPhase ν g.val
    _ = ∫ t, (g : C(K, ℂ)) t₀ * u t ∂ρ :=
        MeasureTheory.integral_congr_ae (hae_eq.mono fun t ht ↦ by dsimp only; rw [ht])
    _ = (g : C(K, ℂ)) t₀ * ∫ t, u t ∂ρ := MeasureTheory.integral_const_mul _ _
    _ = WeakDual.toStrongDual (evalState A t₀) g := by rw [hu_int, mul_one]; rfl
  exact ⟨hrec μ₁ ν₁ hμ₁ hν₁_ext fun U hU ht₀U ↦ (hcompl_zero U hU ht₀U).1,
    hrec μ₂ ν₂ hμ₂ hν₂_ext fun U hU ht₀U ↦ (hcompl_zero U hU ht₀U).2⟩

private theorem unique_representing_functional_of_mem_choquetBoundary {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] {A : Subalgebra ℂ C(K, ℂ)}
    (hA : IsUniformAlgebra A) {t₀ : K} (ht₀ : t₀ ∈ choquetBoundary A)
    {ν : WeakDual ℂ C(K, ℂ)} (hν_norm : ‖WeakDual.toStrongDual ν‖ ≤ 1)
    (hν_ext : ∀ f : A, ν (f : C(K, ℂ)) = (f : C(K, ℂ)) t₀) :
    ν = StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ t₀) := by
  have : Nonempty K := ⟨t₀⟩
  let F : Set (WeakDual ℂ C(K, ℂ)) :=
    {σ ∈ weakDualBall (K := K) | dualRestrictWeak A σ = evalState A t₀}
  have hF_comp : IsCompact F :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ C(K, ℂ)) 1).inter_right
      (isClosed_singleton.preimage (dualRestrictWeak A).continuous)
  have hF_conv : Convex ℝ F := by
    intro σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab
    have h1 : ‖WeakDual.toStrongDual σ₁‖ ≤ 1 := by
      simpa [weakDualBall, Metric.mem_closedBall, dist_zero_right] using hσ₁.1
    have h2 : ‖WeakDual.toStrongDual σ₂‖ ≤ 1 := by
      simpa [weakDualBall, Metric.mem_closedBall, dist_zero_right] using hσ₂.1
    refine ⟨by simpa [weakDualBall, Metric.mem_closedBall, dist_zero_right] using
      norm_convex_comb_le_one h1 h2 ha hb hab,
      WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun f ↦ ?_)⟩
    have h1f := DFunLike.congr_fun hσ₁.2 f; have h2f := DFunLike.congr_fun hσ₂.2 f
    calc WeakDual.toStrongDual (dualRestrictWeak A (a • σ₁ + b • σ₂)) f
        = (a : ℂ) * dualRestrictWeak A σ₁ f + (b : ℂ) * dualRestrictWeak A σ₂ f := by
          change a • dualRestrictWeak A σ₁ f + b • dualRestrictWeak A σ₂ f = _
          simp [Complex.real_smul]
    _ = ((a + b : ℝ) : ℂ) * evalState A t₀ f := by rw [h1f, h2f]; push_cast; ring
    _ = evalState A t₀ f := by rw [hab]; simp
  have hF_ext_sub : F.extremePoints ℝ ⊆ {StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ t₀)} := by
    intro σ hσ
    obtain ⟨t₁, ζ, _, hσ_eq⟩ := mem_extremePoints_weakDualBall_iff_eval.mp
      ((isExtreme_stateFiber A ht₀).extremePoints_subset_extremePoints hσ)
    have hσ_mem : σ ∈ F := extremePoints_subset hσ
    have hζ : ζ = 1 := by
      calc ζ = (ζ • ContinuousMap.evalCLM ℂ t₁) (1 : C(K, ℂ)) := by simp
      _ = WeakDual.toStrongDual σ ((1 : A) : C(K, ℂ)) := by simp [← hσ_eq]
      _ = evalState A t₀ (1 : A) := by
          change dualRestrictWeak A σ (1 : A) = _; rw [hσ_mem.2]
      _ = 1 := rfl
    have ht₁ : t₁ = t₀ := evalState_injective hA <| WeakDual.toStrongDual.injective <|
      ContinuousLinearMap.ext fun f ↦ by
        calc WeakDual.toStrongDual (evalState A t₁) f = (f : C(K, ℂ)) t₁ := rfl
        _ = (ζ • ContinuousMap.evalCLM ℂ t₁) (f : C(K, ℂ)) := by simp [hζ]
        _ = dualRestrictWeak A σ f := by rw [← hσ_eq]; rfl
        _ = evalState A t₀ f := by rw [hσ_mem.2]
    rw [Set.mem_singleton_iff]
    exact WeakDual.toStrongDual.injective <| ContinuousLinearMap.ext fun f ↦ by
      calc WeakDual.toStrongDual σ f = (ζ • ContinuousMap.evalCLM ℂ t₁) f := by rw [hσ_eq]
      _ = f t₀ := by simp [hζ, ht₁]
  have hF_sub : F ⊆ {StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ t₀)} := by
    rw [← weakDual_closure_convexHull_extremePoints hF_comp hF_conv]
    exact isClosed_singleton.closure_subset_iff.mpr (convexHull_min hF_ext_sub (convex_singleton _))
  exact hF_sub ⟨by simpa [weakDualBall, Metric.mem_closedBall, dist_zero_right] using hν_norm,
    WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun f ↦ hν_ext f)⟩

private def realPartCont {K : Type*} [TopologicalSpace K] : C(K, ℂ) →ₗ[ℝ] C(K, ℝ) where
  toFun f := ⟨fun t ↦ (f t).re, Complex.continuous_re.comp f.continuous⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def ofRealCont {K : Type*} [TopologicalSpace K] : C(K, ℝ) →ₗ[ℝ] C(K, ℂ) where
  toFun u := ⟨fun t ↦ (u t : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem exists_re_bound_of_mem_choquetBoundary {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A)
    {t₀ : K} (ht₀ : t₀ ∈ choquetBoundary A) (v : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ A, (∀ t : K, v t ≤ (f t).re) ∧ (f t₀).re < v t₀ + ε := by
  let S : C(K, ℝ) → Set ℝ := fun u ↦ {r : ℝ | ∃ f ∈ A, (∀ t : K, u t ≤ (f t).re) ∧ (f t₀).re = r}
  let p : C(K, ℝ) → ℝ := fun u ↦ sInf (S u)
  have hS_ne : ∀ u : C(K, ℝ), (S u).Nonempty := fun u ↦ ⟨‖u‖, (‖u‖ : ℂ) • 1, A.smul_mem A.one_mem _,
    fun t ↦ (le_abs_self _).trans ((u.norm_coe_le_norm t).trans (by simp)), by simp⟩
  have hS_bdd : ∀ u : C(K, ℝ), BddBelow (S u) := fun u ↦
    ⟨u t₀, by rintro _ ⟨f, _, h, rfl⟩; exact h t₀⟩
  have hp_ge : ∀ u : C(K, ℝ), u t₀ ≤ p u := fun u ↦
    le_csInf (hS_ne u) fun r ⟨f, _, h, hr⟩ ↦ hr ▸ h t₀
  have hp_le_norm : ∀ u : C(K, ℝ), p u ≤ ‖u‖ := fun u ↦ csInf_le (hS_bdd u) ⟨(‖u‖ : ℂ) • 1,
    A.smul_mem A.one_mem _, fun t ↦ (le_abs_self _).trans ((u.norm_coe_le_norm t).trans (by simp)),
    by simp⟩
  have hp_zero : p 0 = 0 := le_antisymm
    (csInf_le (hS_bdd 0) ⟨0, A.zero_mem, fun _ ↦ by simp, by simp⟩) (by simpa using hp_ge 0)
  have hp_hom : ∀ c : ℝ, 0 < c → ∀ u : C(K, ℝ), p (c • u) = c * p u := fun c hc u ↦ by
    have hS_eq : S (c • u) = (fun r ↦ c * r) '' S u := by
      ext r; constructor
      · rintro ⟨f, hfA, hle, rfl⟩
        refine ⟨c⁻¹ * (f t₀).re, ⟨(c⁻¹ : ℂ) • f, A.smul_mem hfA _, fun t ↦ ?_, by simp⟩,
          by simp [mul_inv_cancel_left₀ hc.ne']⟩
        simpa [inv_mul_cancel_left₀ hc.ne'] using
          mul_le_mul_of_nonneg_left (hle t) (inv_pos.mpr hc).le
      · rintro ⟨_, ⟨f, hfA, hle, rfl⟩, rfl⟩
        exact ⟨(c : ℂ) • f, A.smul_mem hfA _,
          fun t ↦ by simpa using mul_le_mul_of_nonneg_left (hle t) hc.le, by simp⟩
    change sInf (S (c • u)) = c * sInf (S u)
    rw [hS_eq, Monotone.map_csInf_of_continuousAt (f := fun r : ℝ ↦ c * r)
      (Continuous.continuousAt (by fun_prop)) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc.le)
      (hS_ne u) (hS_bdd u)]
  have hp_add : ∀ u₁ u₂ : C(K, ℝ), p (u₁ + u₂) ≤ p u₁ + p u₂ := fun u₁ u₂ ↦ by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨_, ⟨f₁, hf₁A, hle₁, rfl⟩, hr₁⟩ :=
      exists_lt_of_csInf_lt (hS_ne u₁) (by linarith : p u₁ < p u₁ + δ / 2)
    obtain ⟨_, ⟨f₂, hf₂A, hle₂, rfl⟩, hr₂⟩ :=
      exists_lt_of_csInf_lt (hS_ne u₂) (by linarith : p u₂ < p u₂ + δ / 2)
    have hmem : (f₁ t₀).re + (f₂ t₀).re ∈ S (u₁ + u₂) :=
      ⟨f₁ + f₂, A.add_mem hf₁A hf₂A, fun t ↦ by simpa using add_le_add (hle₁ t) (hle₂ t), by simp⟩
    exact (csInf_le (hS_bdd _) hmem).trans (by linarith)
  have hp_re : ∀ f ∈ A, p (realPartCont f) = (f t₀).re := fun f hfA ↦
    le_antisymm (csInf_le (hS_bdd _) ⟨f, hfA, fun _ ↦ le_rfl, rfl⟩) (hp_ge (realPartCont f))
  have hp_neg_re : ∀ f ∈ A, p (-realPartCont f) = -(f t₀).re := fun f hfA ↦ by
    have heq : -realPartCont f = realPartCont (-f) := by ext; simp [realPartCont]
    rw [heq, hp_re (-f) (A.neg_mem hfA)]; simp
  have hp_eq_val : p v = v t₀ := by
    have hH : ∀ c : ℝ, c • v = 0 → c • p v = 0 := fun c hc ↦ by
      rcases smul_eq_zero.mp hc with rfl | rfl <;> simp [hp_zero]
    let L₀ : C(K, ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' v (p v) hH
    have hL₀_le : ∀ x : L₀.domain, L₀ x ≤ p x := by
      rintro ⟨x, hx⟩; rw [LinearPMap.domain_mkSpanSingleton] at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [LinearPMap.mkSpanSingleton'_apply]
      rcases lt_trichotomy c 0 with hc | rfl | hc
      · have hsum : 0 ≤ p v + p (-v) := by
          simpa [hp_zero, add_neg_cancel] using hp_add v (-v)
        have hmul := mul_le_mul_of_nonneg_left hsum (neg_pos.mpr hc).le
        have h1 : (RingHom.id ℝ) c • p v ≤ (-c) * p (-v) := by change c * p v ≤ _; linarith
        simpa [neg_smul, smul_neg, neg_neg] using
          h1.trans_eq (hp_hom (-c) (neg_pos.mpr hc) (-v)).symm
      · simp [hp_zero]
      · rw [hp_hom c hc v]; simp [smul_eq_mul]
    obtain ⟨φ, hφ_ext, hφ_le⟩ := exists_extension_of_le_sublinear L₀ p hp_hom hp_add hL₀_le
    have hφ_re : ∀ f ∈ A, φ (realPartCont f) = (f t₀).re := fun f hfA ↦ by
      have h1 := (hφ_le (realPartCont f)).trans (hp_re f hfA).le
      have h2 := (hφ_le (-realPartCont f)).trans (hp_neg_re f hfA).le
      rw [map_neg] at h2; linarith
    let φC : StrongDual ℝ C(K, ℂ) := LinearMap.mkContinuous (φ.comp realPartCont) 1 fun g ↦ by
      rw [one_mul, Real.norm_eq_abs, abs_le]
      have hle1 : ∀ h : C(K, ℂ), (φ.comp realPartCont) h ≤ ‖h‖ := fun h ↦
        (hφ_le (realPartCont h)).trans ((hp_le_norm _).trans ((ContinuousMap.norm_le _
          (norm_nonneg _)).mpr fun t ↦ (Complex.abs_re_le_norm _).trans (h.norm_coe_le_norm t)))
      exact ⟨by simpa using neg_le_neg (hle1 (-g)), hle1 g⟩
    let ν : StrongDual ℂ C(K, ℂ) := StrongDual.extendRCLike φC
    have hν_norm : ‖ν‖ ≤ 1 :=
      (StrongDual.norm_extendRCLike φC).trans_le (LinearMap.mkContinuous_norm_le _ zero_le_one _)
    have hν_ext : ∀ f : A,
        (StrongDual.toWeakDual ν) (f : C(K, ℂ)) = (f : C(K, ℂ)) t₀ := fun f ↦ by
      refine Complex.ext ((StrongDual.re_extendRCLike_apply (𝕜 := ℂ) φC f.val).trans
        (hφ_re f.val f.property)) ?_
      calc (ν (f : C(K, ℂ))).im = RCLike.im (φC.extendRCLike (f : C(K, ℂ))) := rfl
      _ = -φC ((Complex.I : ℂ) • (f : C(K, ℂ))) := StrongDual.im_extendRCLike_apply (𝕜 :=
          ℂ) φC f.val
      _ = -φ (realPartCont ((Complex.I : ℂ) • f.val)) := rfl
      _ = -((Complex.I : ℂ) * (f : C(K, ℂ)) t₀).re := by rw [hφ_re _ (A.smul_mem f.property _)]; rfl
      _ = ((f : C(K, ℂ)) t₀).im := by simp
    have hν_eq := unique_representing_functional_of_mem_choquetBoundary hA ht₀ hν_norm hν_ext
    have hval : (StrongDual.toWeakDual ν (ofRealCont v)).re =
        (StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ t₀) (ofRealCont v)).re :=
      congrArg (fun σ : WeakDual ℂ C(K, ℂ) ↦ (σ (ofRealCont v)).re) hν_eq
    have hre_of : realPartCont (ofRealCont v) = v := by ext; simp [realPartCont, ofRealCont]
    have hlhs : (StrongDual.toWeakDual ν (ofRealCont v)).re = φ v :=
      (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) φC (ofRealCont v)).trans
        (by change φ (realPartCont (ofRealCont v)) = _; rw [hre_of])
    have hrhs : (StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ t₀) (ofRealCont v)).re = v t₀ := by
      simp [ofRealCont]
    have hφv : φ v = p v := (hφ_ext ⟨v, Submodule.mem_span_singleton_self v⟩).trans
      (LinearPMap.mkSpanSingleton'_apply_self v (p v) hH _)
    linarith
  obtain ⟨r, ⟨f, hfA, hle, rfl⟩, hrlt⟩ :=
    exists_lt_of_csInf_lt (hS_ne v) (by linarith : p v < v t₀ + ε)
  exact ⟨f, hfA, hle, hrlt⟩

private theorem exists_exp_peak_of_mem_choquetBoundary {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A)
    {t₀ : K} (ht₀ : t₀ ∈ choquetBoundary A) {W : Set K} (hW : IsOpen W) (ht₀W : t₀ ∈ W) :
    ∃ g ∈ A, g t₀ = 1 ∧ ‖g‖ ≤ 5 / 4 ∧ ∀ t ∈ Wᶜ, ‖g t‖ ≤ 1 / 2 := by
  obtain ⟨u, hut₀, huW, hu_icc⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := t₀)) hW.isClosed_compl
    (Set.disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr ht₀W))
  obtain ⟨h, hhA, hle, hlt⟩ := exists_re_bound_of_mem_choquetBoundary hA ht₀ ((2 : ℝ) • u)
    (by norm_num : (0 : ℝ) < 1 / 8)
  have hu0 : u t₀ = 0 := hut₀ (Set.mem_singleton t₀)
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hu0, mul_zero, zero_add] at hlt
  let g : C(K, ℂ) := NormedSpace.exp (-(h - algebraMap ℂ C(K, ℂ) (h t₀)))
  have hg_eval : ∀ t : K, g t = Complex.exp (h t₀ - h t) := fun t ↦ by
    let ev : C(K, ℂ) →ₐ[ℂ] ℂ := ContinuousMap.evalAlgHom ℂ ℂ t
    have hev := NormedSpace.map_exp ev (ContinuousMap.evalCLM ℂ t).continuous
      (-(h - algebraMap ℂ C(K, ℂ) (h t₀)))
    rw [← Complex.exp_eq_exp_ℂ] at hev; simpa [g, ev] using hev
  refine ⟨g, NormedSpace.exp_mem hA.isClosed (A.neg_mem (A.sub_mem hhA (A.algebraMap_mem _))),
    by rw [hg_eval t₀, sub_self, Complex.exp_zero],
    (ContinuousMap.norm_le g (by norm_num)).mpr fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hg_eval t, Complex.norm_exp, Complex.sub_re]
    have hht_nonneg : 0 ≤ (h t).re := (mul_nonneg zero_le_two (hu_icc t).1).trans (hle t)
    have hadd := Real.add_one_le_exp (-(1 / 8 : ℝ)); rw [Real.exp_neg] at hadd
    have h18_le : Real.exp (1 / 8 : ℝ) ≤ 5 / 4 := by
      have hpos : (0 : ℝ) < 7 / 8 := by norm_num
      have h78 : (7 / 8 : ℝ) ≤ (Real.exp (1 / 8 : ℝ))⁻¹ := by linarith
      calc Real.exp (1 / 8 : ℝ) = ((Real.exp (1 / 8 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (7 / 8 : ℝ)⁻¹ := (inv_le_inv₀ (inv_pos.mpr (Real.exp_pos _)) hpos).mpr h78
      _ ≤ 5 / 4 := by norm_num
    exact (Real.exp_le_exp.mpr (by linarith)).trans h18_le
  · rw [hg_eval t, Complex.norm_exp, Complex.sub_re]
    have hht_ge : 2 ≤ (h t).re := by simpa [huW ht] using hle t
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact ((inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr h2.le).trans (by norm_num)
    exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_neg1

private structure PeakPrefix {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) (U : Set K) (t₀ : K) (n : ℕ) where
  W : ℕ → {S : Set K // IsOpen S ∧ t₀ ∈ S}
  g : ℕ → A
  W_mono : ∀ k < n, (W (k + 1)).val ⊆ (W k).val
  W_zero : (W 0).val ⊆ U
  g_val : ∀ k ≤ n, (g k : C(K, ℂ)) t₀ = 1 ∧ ‖(g k : C(K, ℂ))‖ ≤ 5 / 4
  g_out : ∀ k ≤ n, ∀ t ∈ (W k).valᶜ, ‖(g k : C(K, ℂ)) t‖ ≤ 1 / 2
  g_in : ∀ m ≤ n, ∀ k < m, ∀ t ∈ (W m).val,
    ‖(g k : C(K, ℂ)) t‖ < 1 + (2⁻¹ : ℝ) ^ (m + 3)

private noncomputable def buildPeakPrefixStep {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) {t₀ : K}
    (ht₀ : t₀ ∈ choquetBoundary A) {U : Set K} (n : ℕ) (d : PeakPrefix A U t₀ n) :
    PeakPrefix A U t₀ (n + 1) :=
  let W_next_set : Set K :=
    (d.W n).val ∩ ⋂ k : Fin (n + 1), {t : K | ‖(d.g k : C(K, ℂ)) t‖ < 1 + (2⁻¹ : ℝ) ^ (n + 4)}
  have hW_next_open : IsOpen W_next_set :=
    (d.W n).property.1.inter (isOpen_iInter_of_finite fun k ↦
      isOpen_lt (d.g k : C(K, ℂ)).continuous.norm continuous_const)
  have ht₀_W_next : t₀ ∈ W_next_set := by
    refine ⟨(d.W n).property.2, Set.mem_iInter.mpr fun k ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, (d.g_val k (Nat.le_of_lt_succ k.isLt)).1, norm_one]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (n + 4)]
  let g_next_ex := exists_exp_peak_of_mem_choquetBoundary hA ht₀ hW_next_open ht₀_W_next
  have hg_next := Classical.choose_spec g_next_ex
  let W' : ℕ → {S : Set K // IsOpen S ∧ t₀ ∈ S} := fun i ↦
    if i ≤ n then d.W i else ⟨W_next_set, hW_next_open, ht₀_W_next⟩
  let g' : ℕ → A := fun i ↦
    if i ≤ n then d.g i else ⟨Classical.choose g_next_ex, hg_next.1⟩
  { W := W'
    g := g'
    W_mono := fun k hk ↦ by
      by_cases hkn : k < n
      · simp only [W', hkn.le, Nat.succ_le_of_lt hkn, ↓reduceIte]
        exact d.W_mono k hkn
      · have hkeq : k = n := by omega
        rw [hkeq]
        simp only [W', le_rfl, Nat.not_succ_le_self, ↓reduceIte]
        exact Set.inter_subset_left
    W_zero := by simp only [W', Nat.zero_le n, ↓reduceIte]; exact d.W_zero
    g_val := fun k hk ↦ by
      by_cases hkn : k ≤ n
      · simpa [g', hkn] using d.g_val k hkn
      · simp only [g', hkn, ↓reduceIte]
        exact ⟨hg_next.2.1, hg_next.2.2.1⟩
    g_out := fun k hk t ht ↦ by
      by_cases hkn : k ≤ n
      · simp only [W', g', hkn, ↓reduceIte] at ht ⊢; exact d.g_out k hkn t ht
      · simp only [W', g', hkn, ↓reduceIte] at ht ⊢; exact hg_next.2.2.2 t ht
    g_in := fun m hm k hkm t ht ↦ by
      by_cases hmn : m ≤ n
      · have hkn : k ≤ n := (hkm.trans_le hmn).le
        simp only [W', g', hmn, hkn, ↓reduceIte] at ht ⊢
        exact d.g_in m hmn k hkm t ht
      · have hm_eq : m = n + 1 := by omega
        subst hm_eq
        have hkn : k ≤ n := Nat.lt_succ_iff.mp hkm
        simp only [W', g', hkn, Nat.not_succ_le_self, ↓reduceIte] at ht ⊢
        simpa [W_next_set, add_assoc] using Set.mem_iInter.mp ht.2 ⟨k, hkm⟩ }

private noncomputable def buildPeakPrefix {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) {t₀ : K}
    (ht₀ : t₀ ∈ choquetBoundary A) {U : Set K} (hU : IsOpen U) (ht₀U : t₀ ∈ U) :
    (n : ℕ) → PeakPrefix A U t₀ n :=
  Nat.rec
    (let g0_ex := exists_exp_peak_of_mem_choquetBoundary hA ht₀ hU ht₀U
     have hg0 := Classical.choose_spec g0_ex
     { W := fun _ ↦ ⟨U, hU, ht₀U⟩
       g := fun _ ↦ ⟨Classical.choose g0_ex, hg0.1⟩
       W_mono := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
       W_zero := Subset.rfl
       g_val := fun _ _ ↦ ⟨hg0.2.1, hg0.2.2.1⟩
       g_out := fun _ _ t ht ↦ hg0.2.2.2 t ht
       g_in := fun _ hm k hkm ↦ False.elim (Nat.not_lt_zero k (lt_of_lt_of_le hkm hm)) })
    (buildPeakPrefixStep hA ht₀)

private theorem buildPeakPrefix_eq {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) {t₀ : K}
    (ht₀ : t₀ ∈ choquetBoundary A) {U : Set K} (hU : IsOpen U) (ht₀U : t₀ ∈ U) :
    ∀ d n : ℕ, (buildPeakPrefix hA ht₀ hU ht₀U (n + d)).W n =
        (buildPeakPrefix hA ht₀ hU ht₀U n).W n ∧
      (buildPeakPrefix hA ht₀ hU ht₀U (n + d)).g n =
        (buildPeakPrefix hA ht₀ hU ht₀U n).g n
  | 0, _ => ⟨rfl, rfl⟩
  | d + 1, n => by
    have ih := buildPeakPrefix_eq hA ht₀ hU ht₀U d n
    have hle : n ≤ n + d := Nat.le_add_right n d
    have hW : (buildPeakPrefix hA ht₀ hU ht₀U (n + d + 1)).W n =
        (buildPeakPrefix hA ht₀ hU ht₀U (n + d)).W n :=
      ite_eq_left_iff.mpr fun h ↦ absurd hle h
    have hg : (buildPeakPrefix hA ht₀ hU ht₀U (n + d + 1)).g n =
        (buildPeakPrefix hA ht₀ hU ht₀U (n + d)).g n :=
      ite_eq_left_iff.mpr fun h ↦ absurd hle h
    rw [← Nat.add_assoc]; exact ⟨hW.trans ih.1, hg.trans ih.2⟩

private theorem exists_peak_chain_seq {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) {t₀ : K}
    (ht₀ : t₀ ∈ choquetBoundary A) {U : Set K} (hU : IsOpen U) (ht₀U : t₀ ∈ U) :
    ∃ (W_seq : ℕ → Set K) (g_seq : ℕ → A), W_seq 0 ⊆ U ∧ Antitone W_seq ∧
      (∀ n, (g_seq n : C(K, ℂ)) t₀ = 1 ∧ ‖(g_seq n : C(K, ℂ))‖ ≤ 5 / 4) ∧
      (∀ n, ∀ t ∈ (W_seq n)ᶜ, ‖(g_seq n : C(K, ℂ)) t‖ ≤ 1 / 2) ∧
      (∀ m k : ℕ, k < m → ∀ t ∈ W_seq m,
        ‖(g_seq k : C(K, ℂ)) t‖ < 1 + (2⁻¹ : ℝ) ^ (m + 3)) := by
  let P := buildPeakPrefix hA ht₀ hU ht₀U
  refine ⟨fun n ↦ ((P n).W n).val, fun n ↦ (P n).g n, (P 0).W_zero,
    antitone_nat_of_succ_le fun n ↦ ((P (n + 1)).W_mono n (Nat.lt_succ_self n)).trans_eq
      (congrArg Subtype.val (buildPeakPrefix_eq hA ht₀ hU ht₀U 1 n).1),
    fun n ↦ (P n).g_val n le_rfl, fun n t ht ↦ (P n).g_out n le_rfl t ht, fun m k hkm t ht ↦ ?_⟩
  have hg := (buildPeakPrefix_eq hA ht₀ hU ht₀U (m - k) k).2
  rw [Nat.add_sub_cancel' hkm.le] at hg
  have hgm := (P m).g_in m le_rfl k hkm t ht
  dsimp only [P] at hgm ⊢; rwa [hg] at hgm

private theorem geom_half_range_sum (m : ℕ) :
    (∑ k ∈ Finset.range m, (2⁻¹ : ℝ) ^ (k + 1)) = 1 - (2⁻¹ : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem tsum_half_pow_succ : (∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1)) = 1 := by
  have hgeom : (∑' n : ℕ, (2⁻¹ : ℝ) ^ n) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hmul : (∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1)) = 2⁻¹ * ∑' n : ℕ, (2⁻¹ : ℝ) ^ n := by
    simp_rw [pow_succ']; exact tsum_mul_left
  rw [hmul, hgeom]; norm_num

private theorem strongBoundaryPoint_of_mem_choquetBoundary {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A)
    {t₀ : K} (ht₀ : t₀ ∈ choquetBoundary A) : StrongBoundaryPoint A t₀ := by
  classical
  intro U hU ht₀U
  have : CompleteSpace A := hA.completeSpace
  obtain ⟨W_seq, g_seq, hW_sub_U, hW_antitone, hg_val, hg_out, hg_in⟩ :=
    exists_peak_chain_seq hA ht₀ hU ht₀U
  let term : ℕ → A := fun n ↦ (2⁻¹ : ℝ) ^ (n + 1) • g_seq n
  have hsum_half : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) := by
    simp_rw [pow_succ']; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hmaj_sum : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * (5 / 4 : ℝ) := hsum_half.mul_right _
  have hsum_term : Summable term := Summable.of_norm_bounded hmaj_sum fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
    exact mul_le_mul_of_nonneg_left (hg_val n).2 (pow_nonneg (by norm_num) _)
  let fA : A := ∑' n : ℕ, term n; let f : C(K, ℂ) := (fA : C(K, ℂ))
  have hf_series : ∀ t : K, f t = ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) • (g_seq n : C(K, ℂ)) t :=
    fun t ↦ ((ContinuousMap.evalCLM ℂ t).comp A.toSubmodule.subtypeL).map_tsum hsum_term
  have hft₀ : f t₀ = 1 := by
    rw [hf_series t₀]
    have hterm1 : (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) • (g_seq n : C(K, ℂ)) t₀) =
        fun n : ℕ ↦ (((2⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) := by
      ext n; rw [(hg_val n).1, Complex.real_smul, mul_one]
    rw [hterm1, show (∑' n : ℕ, (((2⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ)) =
      Complex.ofRealCLM (∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1)) from
      (Complex.ofRealCLM.map_tsum hsum_half).symm, tsum_half_pow_succ]; simp
  have hsum_norm_t : ∀ t : K,
      Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * ‖(g_seq n : C(K, ℂ)) t‖ := fun t ↦
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg (by norm_num) _) (norm_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left
        (((g_seq n : C(K, ℂ)).norm_coe_le_norm t).trans (hg_val n).2) (pow_nonneg (by norm_num) _))
      hmaj_sum
  have hf_norm_pt : ∀ t : K,
      ‖f t‖ ≤ ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * ‖(g_seq n : C(K, ℂ)) t‖ := fun t ↦ by
    have hsum_t : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) • (g_seq n : C(K, ℂ)) t :=
      Summable.of_norm_bounded hmaj_sum fun n ↦ by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
        exact mul_le_mul_of_nonneg_left
          (((g_seq n : C(K, ℂ)).norm_coe_le_norm t).trans (hg_val n).2) (pow_nonneg (by norm_num) _)
    rw [hf_series t]; exact (norm_tsum_le_tsum_norm hsum_t.norm).trans_eq <| tsum_congr fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
  have hf_le_one : ∀ t : K, ‖f t‖ ≤ 1 := fun t ↦ (hf_norm_pt t).trans <| by
    by_cases hall : ∀ n : ℕ, t ∈ W_seq n
    · have hle1 : ∀ n : ℕ, ‖(g_seq n : C(K, ℂ)) t‖ ≤ 1 := fun n ↦
        le_of_forall_pos_le_add fun δ hδ ↦ by
          have htend : Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ (m + 3)) atTop (𝓝 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
              (tendsto_add_atTop_nat 3)
          obtain ⟨m, hm1, hm_lt⟩ :=
            ((eventually_ge_atTop (n + 1)).and (htend (Iio_mem_nhds hδ))).exists
          exact (hg_in m n hm1 t (hall m)).le.trans (by linarith [Set.mem_Iio.mp hm_lt])
      exact ((hsum_norm_t t).tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_left (hle1 n) (pow_nonneg (by norm_num) _))
        (hsum_half.mul_right 1)).trans_eq (by simpa using tsum_half_pow_succ)
    · push Not at hall
      have htail : ∀ k ≥ Nat.find hall, ‖(g_seq k : C(K, ℂ)) t‖ ≤ 1 / 2 := fun k hk ↦
        hg_out k t (fun hmem ↦ Nat.find_spec hall (hW_antitone hk hmem))
      cases hm : Nat.find hall with
      | zero =>
        rw [hm] at htail
        exact ((hsum_norm_t t).tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
          (htail n (Nat.zero_le _)) (pow_nonneg (by norm_num) _)) (hsum_half.mul_right _)).trans
          (by rw [tsum_mul_right, tsum_half_pow_succ, one_mul]; norm_num)
      | succ m₀ =>
        have hm₀_in : t ∈ W_seq m₀ :=
          not_not.mp (Nat.find_min hall (by omega : m₀ < Nat.find hall))
        rw [← (hsum_norm_t t).sum_add_tsum_nat_add (m₀ + 1), Finset.sum_range_succ]
        have hpref : ∑ k ∈ Finset.range m₀, (2⁻¹ : ℝ) ^ (k + 1) * ‖(g_seq k : C(K, ℂ)) t‖ ≤
            (1 - (2⁻¹ : ℝ) ^ m₀) * (1 + (2⁻¹ : ℝ) ^ (m₀ + 3)) :=
          (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (hg_in m₀ k (Finset.mem_range.mp hk) t hm₀_in).le
            (pow_nonneg (by norm_num) _)).trans_eq (by rw [← Finset.sum_mul, geom_half_range_sum])
        have hmid : (2⁻¹ : ℝ) ^ (m₀ + 1) * ‖(g_seq m₀ : C(K, ℂ)) t‖ ≤
            (2⁻¹ : ℝ) ^ (m₀ + 1) * (5 / 4) :=
          mul_le_mul_of_nonneg_left (((g_seq m₀ : C(K, ℂ)).norm_coe_le_norm t).trans
            (hg_val m₀).2) (pow_nonneg (by norm_num) _)
        have htail_sum : ∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + (m₀ + 1) + 1) *
            ‖(g_seq (j + (m₀ + 1)) : C(K, ℂ)) t‖ ≤ (2⁻¹ : ℝ) ^ (m₀ + 2) := by
          refine (((hsum_norm_t t).comp_injective (add_left_injective (m₀ + 1))).tsum_le_tsum
            (fun j ↦ mul_le_mul_of_nonneg_left (htail _ (by omega)) (pow_nonneg (by norm_num) _))
            ((hsum_half.comp_injective (add_left_injective (m₀ + 1))).mul_right _)).trans_eq ?_
          have hsc : (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ (j + (m₀ + 1) + 1) * (1 / 2 : ℝ)) =
              fun j : ℕ ↦ ((2⁻¹ : ℝ) ^ (m₀ + 1) * (1 / 2 : ℝ)) * (2⁻¹ : ℝ) ^ (j + 1) := by
            ext j; rw [show j + (m₀ + 1) + 1 = (m₀ + 1) + (j + 1) by omega, pow_add]; ring
          rw [hsc, tsum_mul_left, tsum_half_pow_succ, mul_one, ← one_div, pow_succ]; ring
        have h1 : (2⁻¹ : ℝ) ^ (m₀ + 1) = (2⁻¹ : ℝ) ^ m₀ * (1 / 2) := by rw [pow_add]; norm_num
        have h2 : (2⁻¹ : ℝ) ^ (m₀ + 2) = (2⁻¹ : ℝ) ^ m₀ * (1 / 4) := by rw [pow_add]; norm_num
        have h3 : (2⁻¹ : ℝ) ^ (m₀ + 3) = (2⁻¹ : ℝ) ^ m₀ * (1 / 8) := by rw [pow_add]; norm_num
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) m₀]
  have hfnorm : ‖f‖ = 1 := le_antisymm ((ContinuousMap.norm_le f zero_le_one).mpr hf_le_one)
    (by simpa [hft₀] using f.norm_coe_le_norm t₀)
  have hf_out : ∀ t ∈ Uᶜ, ‖f t‖ ≤ 1 / 2 := fun t ht ↦ (hf_norm_pt t).trans <| by
    exact ((hsum_norm_t t).tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left (hg_out n t
      fun hmem ↦ ht (hW_sub_U (hW_antitone (Nat.zero_le n) hmem))) (pow_nonneg (by norm_num) _))
      (hsum_half.mul_right _)).trans_eq (by rw [tsum_mul_right, tsum_half_pow_succ, one_mul])
  exact ⟨f, fA.property, hft₀, hfnorm, 1 / 2, by norm_num, hf_out⟩

/-- On a compact Hausdorff space, the strong boundary of a subalgebra $A \subseteq C(K, \mathbb{C})$
is contained in its Choquet boundary. -/
theorem strongBoundary_subset_choquetBoundary {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (A : Subalgebra ℂ C(K, ℂ)) : strongBoundary A ⊆ choquetBoundary A :=
  fun _ ht ↦ ht.mem_choquetBoundary

/-- On a compact Hausdorff space, a point $t_0 \in K$ lies in the Choquet boundary $\Gamma_0(A)$
of a uniform algebra $A$ if and only if $t_0$ is a strong boundary point for $A$. -/
theorem mem_choquetBoundary_iff_strongBoundaryPoint {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A)
    {t₀ : K} : t₀ ∈ choquetBoundary A ↔ StrongBoundaryPoint A t₀ :=
  ⟨strongBoundaryPoint_of_mem_choquetBoundary hA, StrongBoundaryPoint.mem_choquetBoundary⟩

/-- For any uniform algebra $A$ on a compact Hausdorff space $K$, the strong boundary coincides
with the Choquet boundary: `FunctionAlgebra.strongBoundary A =
FunctionAlgebra.choquetBoundary A`. -/
theorem strongBoundary_eq_choquetBoundary {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) :
    strongBoundary A = choquetBoundary A :=
  Set.ext fun _ ↦ (mem_choquetBoundary_iff_strongBoundaryPoint hA).symm

/-- For any uniform algebra $A$ on a compact Hausdorff space $K$, the Shilov boundary equals
the closure of the Choquet boundary: $\partial_S A = \overline{\Gamma_0(A)}$. -/
theorem shilovBoundary_eq_closure_choquetBoundary {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) :
    shilovBoundary A = closure (choquetBoundary A) := by
  by_cases hne : Nonempty K
  · refine le_antisymm ?_ ?_
    · exact shilovBoundary_subset_of_isClosed_isBoundary isClosed_closure
        ((isBoundary_choquetBoundary hA).mono subset_closure)
    · refine (isClosed_shilovBoundary A).closure_subset_iff.mpr fun t₀ ht₀ ↦ ?_
      rw [shilovBoundary_def, Set.mem_sInter]
      rintro S ⟨hSclosed, hSbound⟩
      by_contra ht₀S
      have hst := (mem_choquetBoundary_iff_strongBoundaryPoint hA).mp ht₀
      obtain ⟨f, hfA, _, hfnorm, r, hrlt, hr⟩ := hst Sᶜ hSclosed.isOpen_compl ht₀S
      obtain ⟨t₁, ht₁S, hft₁⟩ := hSbound f hfA
      have hle : ‖f t₁‖ ≤ r := hr t₁ (by simpa using ht₁S)
      linarith [hfnorm, hft₁]
  · rw [not_nonempty_iff] at hne
    ext t
    exact False.elim (IsEmpty.false t)

/-- For any uniform algebra $A$ on a nonempty compact Hausdorff space $K$, the Shilov boundary
$\partial_S A$ is a boundary for $A$. -/
theorem isBoundary_shilovBoundary {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [Nonempty K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) :
    IsBoundary A (shilovBoundary A) := by
  rw [shilovBoundary_eq_closure_choquetBoundary hA]
  exact (isBoundary_choquetBoundary hA).mono subset_closure

/-- If a uniform algebra $A \subseteq C(K, \mathbb{C})$ is infinite-dimensional over $\mathbb{C}$,
then its Shilov boundary is infinite. -/
theorem shilovBoundary_infinite_of_infiniteDimensional {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A)
    (hinf : ¬ FiniteDimensional ℂ A) : (shilovBoundary A).Infinite := by
  have : Nonempty K := nonempty_of_infiniteDimensional_continuousSubalgebra A hinf
  have hB : IsBoundary A (shilovBoundary A) := isBoundary_shilovBoundary hA
  intro hfin
  have := hfin.fintype
  let resMap : A →ₗ[ℂ] (shilovBoundary A → ℂ) :=
    { toFun := fun f t ↦ (f : C(K, ℂ)) t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective resMap := fun f g hfg ↦ by
    apply Subtype.ext
    rw [← sub_eq_zero]
    obtain ⟨t, htS, htmax⟩ := hB (f.val - g.val) (A.sub_mem f.property g.property)
    have ht0 : (f.val - g.val) t = 0 := sub_eq_zero.mpr (congrFun hfg ⟨t, htS⟩)
    rw [ht0, norm_zero] at htmax
    exact norm_eq_zero.mp htmax.symm
  exact hinf (FiniteDimensional.of_injective resMap hinj)

end StrongBoundaryAndShilov

/-! ### 4. Isometric Restriction to Closed Boundaries and Isolated Shilov Points -/

section RestrictionAndIsolatedPoints

/-- The restriction of a subalgebra $A \subseteq C(K, \mathbb{C})$ to a subset $L \subseteq K$,
as a unital $\mathbb{C}$-subalgebra of $C(L, \mathbb{C})$. -/
def restrictSubalgebra {K : Type*} [TopologicalSpace K] (A : Subalgebra ℂ C(K, ℂ))
    (L : Set K) : Subalgebra ℂ C(L, ℂ) :=
  A.map (ContinuousMap.compRightAlgHom ℂ ℂ ⟨Subtype.val, continuous_subtypeVal⟩)

/-- Definitional formula for `FunctionAlgebra.restrictSubalgebra`. -/
theorem restrictSubalgebra_def {K : Type*} [TopologicalSpace K] (A : Subalgebra ℂ C(K, ℂ))
    (L : Set K) :
    restrictSubalgebra A L =
      A.map (ContinuousMap.compRightAlgHom ℂ ℂ ⟨Subtype.val, continuous_subtypeVal⟩) := by
  rfl

/-- Membership characterization for `FunctionAlgebra.restrictSubalgebra`. -/
@[simp, grind =]
theorem mem_restrictSubalgebra_iff {K : Type*} [TopologicalSpace K] (A : Subalgebra ℂ C(K, ℂ))
    (L : Set K) (g : C(L, ℂ)) :
    g ∈ restrictSubalgebra A L ↔
      ∃ f ∈ A, f.comp ⟨Subtype.val, continuous_subtypeVal⟩ = g :=
  Iff.rfl

private theorem norm_restrict_eq_of_isBoundary {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {A : Subalgebra ℂ C(K, ℂ)} {L : Set K} [CompactSpace L] (hB : IsBoundary A L) {f : C(K, ℂ)}
    (hfA : f ∈ A) : ‖f.comp (⟨Subtype.val, continuous_subtypeVal⟩ : C(L, K))‖ = ‖f‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦
    f.norm_coe_le_norm x.val) ?_
  obtain ⟨t, htL, hft⟩ := hB f hfA
  calc ‖f‖ = ‖f t‖ := hft.symm
  _ ≤ ‖f.comp (⟨Subtype.val, continuous_subtypeVal⟩ : C(L, K))‖ :=
      (f.comp (⟨Subtype.val, continuous_subtypeVal⟩ : C(L, K))).norm_coe_le_norm ⟨t, htL⟩

/-- For any compact boundary $L \subseteq K$ of a subalgebra $A \subseteq C(K, \mathbb{C})$, the
restriction map induces a $\mathbb{C}$-linear isometric isomorphism
$A \simeq_{\mathbb{C}} A|_L$. -/
def restrictBoundaryLinearIsometryEquiv {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) {L : Set K} [CompactSpace L] (hB : IsBoundary A L) :
    A ≃ₗᵢ[ℂ] restrictSubalgebra A L :=
  let resLin : A →ₗ[ℂ] restrictSubalgebra A L :=
    { toFun := fun f ↦ ⟨f.val.comp ⟨Subtype.val, continuous_subtypeVal⟩, ⟨f.val, f.property, rfl⟩⟩,
      map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
  have hnorm : ∀ f : A, ‖resLin f‖ = ‖f‖ := fun f ↦ norm_restrict_eq_of_isBoundary hB f.property
  have hinj : Function.Injective resLin := fun f g hfg ↦ by
    rw [← sub_eq_zero]; have h0 : ‖resLin (f - g)‖ = 0 := by rw [map_sub, hfg, sub_self, norm_zero]
    rw [hnorm] at h0; exact norm_eq_zero.mp h0
  { LinearEquiv.ofBijective resLin ⟨hinj, by rintro ⟨_, f, hfA, rfl⟩; exact ⟨⟨f, hfA⟩, rfl⟩⟩ with
    norm_map' := hnorm }

/-- Unapplied formula for `FunctionAlgebra.restrictBoundaryLinearIsometryEquiv`. -/
theorem restrictBoundaryLinearIsometryEquiv_def {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : Subalgebra ℂ C(K, ℂ)) {L : Set K} [CompactSpace L] (hB : IsBoundary A L) (f : A) :
    (restrictBoundaryLinearIsometryEquiv A hB f : C(L, ℂ)) =
      (f : C(K, ℂ)).comp ⟨Subtype.val, continuous_subtypeVal⟩ := by rfl

/-- Pointwise evaluation formula for `FunctionAlgebra.restrictBoundaryLinearIsometryEquiv`. -/
@[simp, grind =]
theorem restrictBoundaryLinearIsometryEquiv_apply {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (A : Subalgebra ℂ C(K, ℂ)) {L : Set K} [CompactSpace L]
    (hB : IsBoundary A L) (f : A) (x : L) :
    (restrictBoundaryLinearIsometryEquiv A hB f : C(L, ℂ)) x = (f : C(K, ℂ)) x := by rfl

/-- Pointwise evaluation formula for the inverse of
`FunctionAlgebra.restrictBoundaryLinearIsometryEquiv`. -/
@[simp, grind =]
theorem restrictBoundaryLinearIsometryEquiv_symm_apply {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (A : Subalgebra ℂ C(K, ℂ)) {L : Set K} [CompactSpace L]
    (hB : IsBoundary A L) (g : restrictSubalgebra A L) (x : L) :
    ((restrictBoundaryLinearIsometryEquiv A hB).symm g : C(K, ℂ)) x = (g : C(L, ℂ)) x :=
  DFunLike.congr_fun
    (congrArg Subtype.val ((restrictBoundaryLinearIsometryEquiv A hB).apply_symm_apply g)) x

/-- Restricting a uniform algebra $A \subseteq C(K, \mathbb{C})$ to a compact boundary $L$ yields
a uniform algebra on $L$. -/
theorem isUniformAlgebra_restrictSubalgebra {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) {L : Set K} [CompactSpace L]
    (hB : IsBoundary A L) : IsUniformAlgebra (restrictSubalgebra A L) := by
  rw [isUniformAlgebra_iff]; refine ⟨?_, ?_⟩
  · have : CompleteSpace A := hA.completeSpace
    let emb : A →ₗᵢ[ℂ] C(L, ℂ) := (restrictSubalgebra A L).toSubmodule.subtypeₗᵢ.comp
      (restrictBoundaryLinearIsometryEquiv A hB).toLinearIsometry
    have hrange : Set.range emb = (restrictSubalgebra A L : Set C(L, ℂ)) := by
      ext g; constructor
      · rintro ⟨f, rfl⟩; exact (restrictBoundaryLinearIsometryEquiv A hB f).property
      · intro hg; refine ⟨(restrictBoundaryLinearIsometryEquiv A hB).symm ⟨g, hg⟩, ?_⟩
        change (((restrictBoundaryLinearIsometryEquiv A hB)
          ((restrictBoundaryLinearIsometryEquiv A hB).symm ⟨g, hg⟩) :
            restrictSubalgebra A L) : C(L, ℂ)) = g
        rw [(restrictBoundaryLinearIsometryEquiv A hB).apply_symm_apply]
    rw [← hrange]; exact emb.isometry.isClosedEmbedding.isClosed_range
  · intro x y hxy
    obtain ⟨_, ⟨f, hfA, rfl⟩, hfne⟩ := hA.separatesPoints (Subtype.coe_ne_coe.mpr hxy)
    exact ⟨_, ⟨f.comp ⟨Subtype.val, continuous_subtypeVal⟩, ⟨f, hfA, rfl⟩, rfl⟩, hfne⟩

/-- Restricting an infinite-dimensional subalgebra $A \subseteq C(K, \mathbb{C})$ to any boundary
$L \subseteq K$ preserves infinite dimensionality. -/
theorem not_finiteDimensional_restrictSubalgebra {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {A : Subalgebra ℂ C(K, ℂ)} {L : Set K} (hB : IsBoundary A L)
    (hinf : ¬ FiniteDimensional ℂ A) : ¬ FiniteDimensional ℂ (restrictSubalgebra A L) := by
  intro (_ : FiniteDimensional ℂ (restrictSubalgebra A L))
  let resLin : A →ₗ[ℂ] restrictSubalgebra A L :=
    { toFun := fun f ↦ ⟨f.val.comp ⟨Subtype.val, continuous_subtypeVal⟩, ⟨f.val, f.property, rfl⟩⟩,
      map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
  have hinj : Function.Injective resLin := fun f g hfg ↦ by
    apply Subtype.ext; rw [← sub_eq_zero]
    obtain ⟨t, htL, htmax⟩ := hB (f.val - g.val) (A.sub_mem f.property g.property)
    have h0 : (f.val - g.val) t = 0 :=
      sub_eq_zero.mpr (DFunLike.congr_fun (congrArg Subtype.val hfg) ⟨t, htL⟩)
    rw [h0, norm_zero] at htmax; exact norm_eq_zero.mp htmax.symm
  exact hinf (FiniteDimensional.of_injective (V₂ := restrictSubalgebra A L) resLin hinj)

/-- At any isolated point $t_0$ of the Shilov boundary $\partial_S A$ of a uniform algebra $A$,
there exists a peaking function $\varphi \in A$ with $\varphi(t_0) = 1 = \|\varphi\|_\infty$
that vanishes identically on $\partial_S A \setminus \{t_0\}$. -/
theorem exists_peak_isolated_shilovBoundary {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {A : Subalgebra ℂ C(K, ℂ)} (hA : IsUniformAlgebra A) {t₀ : K}
    (ht₀ : t₀ ∈ shilovBoundary A) {U : Set K} (hU : IsOpen U)
    (hiso : U ∩ shilovBoundary A = {t₀}) :
    ∃ φ ∈ A, φ t₀ = 1 ∧ ‖φ‖ = 1 ∧ ∀ t ∈ shilovBoundary A \ {t₀}, φ t = 0 := by
  have : Nonempty K := ⟨t₀⟩; have : CompleteSpace A := hA.completeSpace
  have ht₀U : t₀ ∈ U := (hiso ▸ Set.mem_singleton t₀).1
  have ht₀_choq : t₀ ∈ choquetBoundary A := by
    obtain ⟨s, hsU, hs_choq⟩ := mem_closure_iff.mp
      ((shilovBoundary_eq_closure_choquetBoundary hA) ▸ ht₀) U hU ht₀U
    have hs_eq : s = t₀ := Set.mem_singleton_iff.mp
      (hiso ▸ ⟨hsU, (shilovBoundary_eq_closure_choquetBoundary hA) ▸ subset_closure hs_choq⟩)
    exact hs_eq ▸ hs_choq
  obtain ⟨ψ, hψA, hψt₀, hψnorm, r, hrlt, hr⟩ :=
    (mem_choquetBoundary_iff_strongBoundaryPoint hA).mp ht₀_choq U hU ht₀U
  let r₁ : ℝ := max r 0
  have hr₁0 : 0 ≤ r₁ := le_max_right _ _; have hr₁_lt : r₁ < 1 := max_lt hrlt zero_lt_one
  have hψ_out : ∀ t ∈ shilovBoundary A \ {t₀}, ‖ψ t‖ ≤ r₁ := fun t ⟨htS, ht_ne⟩ ↦
    (hr t fun htU ↦ ht_ne (Set.mem_singleton_iff.mp (hiso ▸ ⟨htU, htS⟩))).trans (le_max_left r 0)
  have : CompactSpace (shilovBoundary A) :=
    isCompact_iff_compactSpace.mp (isClosed_shilovBoundary A).isCompact
  let e := restrictBoundaryLinearIsometryEquiv A (isBoundary_shilovBoundary hA)
  let seq : ℕ → A := fun n ↦ (⟨ψ, hψA⟩ : A) ^ (n + 1)
  have hseq_cauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ 2 * r₁ ^ (n + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₁0 hr₁_lt).comp
        (tendsto_add_atTop_nat 1)).const_mul 2
    obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← e.norm_map]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_) (hN N le_rfl)
    change ‖(ψ ^ (m + 1) - ψ ^ (n + 1)) x.val‖ ≤ 2 * r₁ ^ (N + 1)
    by_cases hx : x.val = t₀
    · rw [sub_apply, pow_apply, pow_apply, hx, hψt₀,
        one_pow, one_pow, sub_self, norm_zero]; positivity
    · have hx_out : ‖ψ x.val‖ ≤ r₁ := hψ_out x.val ⟨x.property, hx⟩
      calc ‖(ψ ^ (m + 1) - ψ ^ (n + 1)) x.val‖ = ‖(ψ x.val) ^ (m + 1) - (ψ x.val) ^ (n + 1)‖ :=
          by simp
      _ ≤ ‖ψ x.val‖ ^ (m + 1) + ‖ψ x.val‖ ^ (n + 1) := by
          simpa [norm_pow] using norm_sub_le ((ψ x.val) ^ (m + 1)) ((ψ x.val) ^ (n + 1))
      _ ≤ r₁ ^ (N + 1) + r₁ ^ (N + 1) := add_le_add
          ((pow_le_pow_left₀ (norm_nonneg _) hx_out _).trans
            (pow_le_pow_of_le_one hr₁0 hr₁_lt.le (Nat.succ_le_succ hm)))
          ((pow_le_pow_left₀ (norm_nonneg _) hx_out _).trans
            (pow_le_pow_of_le_one hr₁0 hr₁_lt.le (Nat.succ_le_succ hn)))
      _ = 2 * r₁ ^ (N + 1) := by ring
  obtain ⟨φA, hφ_lim⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
  have hev_pt : ∀ s : K, Tendsto (fun n : ℕ ↦ (seq n : C(K, ℂ)) s) atTop (𝓝 (φA.val s)) := fun s ↦
    ((ContinuousMap.evalCLM ℂ s).continuous.comp continuous_subtypeVal).continuousAt.tendsto.comp
      hφ_lim
  refine ⟨φA.val, φA.property, ?_, ?_, fun t ht ↦ ?_⟩
  · have hc : (fun n : ℕ ↦ (seq n : C(K, ℂ)) t₀) = fun _ ↦ 1 := funext fun n ↦ by simp [seq, hψt₀]
    exact (tendsto_const_nhds_iff.mp (hc ▸ hev_pt t₀)).symm
  · have hconst : (fun n : ℕ ↦ ‖seq n‖) = fun _ ↦ 1 := funext fun n ↦ le_antisymm
      ((norm_pow_le' ψ (Nat.succ_pos n)).trans (by rw [hψnorm, one_pow]))
      (by simpa [seq, hψt₀] using (seq n : C(K, ℂ)).norm_coe_le_norm t₀)
    have hnorm : Tendsto (fun n ↦ ‖seq n‖) atTop (𝓝 ‖φA‖) :=
      continuous_norm.continuousAt.tendsto.comp hφ_lim
    rw [hconst] at hnorm; exact (tendsto_const_nhds_iff.mp hnorm).symm
  · exact tendsto_nhds_unique (hev_pt t) <| tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun n ↦ by
        simpa [seq, norm_pow] using pow_le_pow_left₀ (norm_nonneg _) (hψ_out t ht) (n + 1))
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₁0 hr₁_lt).comp (tendsto_add_atTop_nat 1))
end RestrictionAndIsolatedPoints
end FunctionAlgebra
end
