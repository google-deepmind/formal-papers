/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Analysis.LocallyConvex.Bipolar
public import TauCeti.Analysis.LocallyConvex.Separation

import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.SeparationQuotient.Section
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.LocallyConvex.Bounded
import TauCeti.Analysis.LocallyConvex.Polar

/-!
# Strong-Operator Seminorms, Bornological Completeness, and Montel Reflexivity

This module provides locally convex duality and operator-topology infrastructure needed for
nuclear kernel theorems:

## Main declarations

1. **Supremum seminorms and `WithSeminorms` for `E →Lᵤ[𝕜, 𝔖] F`, `E →L[𝕜] F`, and
   `StrongDual 𝕜 E`**:
   - `UniformConvergenceCLM.boundedSupSeminorm`,
     `UniformConvergenceCLM.withSeminorms_boundedSupSeminorm`:
     the family `(S, q) ↦ sup_{x ∈ S} q (f x)` generates the topology of `E →Lᵤ[𝕜, 𝔖] F`.
   - `ContinuousLinearMap.boundedSupSeminorm`,
     `ContinuousLinearMap.withSeminorms_boundedSupSeminorm`, `StrongDual.boundedSupSeminorm`,
     `StrongDual.withSeminorms_boundedSupSeminorm`, `StrongDual.exists_bound_of_continuous`.
2. **Polars, strong boundedness, and equicontinuity**:
   - `StrongDual.isVonNBounded_tfae`: for a barrelled locally convex space `E` over `[RCLike 𝕜]`,
     strong boundedness, equicontinuity, inclusion in a 0-neighborhood polar, and pointwise
     boundedness on `E` are equivalent.
3. **Completeness for bornological domains**:
   - `BornologicalSpace.continuousLinearMap_completeSpace`: `E →L[𝕜] F` is complete whenever `E`
     is bornological and `F` is complete and polynormable.
4. **Reflexivity of Hausdorff barrelled Montel spaces**:
   - `MontelSpace.doubleDualCLE`: canonical topological isomorphism
     `E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` via Mackey–Arens duality, barrelled equicontinuity,
     and the bipolar theorem.
   - `MontelSpace.euclideanFinTwo_doubleDualCLE_witness`: concrete non-vacuity witness on
     `EuclideanSpace 𝕜 (Fin 2)`.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise UniformConvergence

/-! ### 1. Supremum seminorms on `UniformConvergenceCLM`, `ContinuousLinearMap`, and `StrongDual` -/

section UniformConvergenceSeminorms

namespace UniformConvergenceCLM

section BasicSupSeminorm

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

private lemma bddAbove_image_seminorm_of_isVonNBounded
    {S : Set E} (hS : IsVonNBounded 𝕜 S) {q : Seminorm 𝕜 F} (hq : Continuous q)
    (f : E →L[𝕜] F) : BddAbove ((fun x ↦ q (f x)) '' S) := by
  simpa only [Set.image_image] using (hS.image f).bddAbove_image_seminorm hq

variable [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] (𝔖 : Set (Set E))

/-- The supremum seminorm `f ↦ sSup ((fun x ↦ q (f x)) '' S)` on `E →Lᵤ[𝕜, 𝔖] F` associated to
a von Neumann bounded set `S ⊆ E` and a continuous seminorm `q` on `F`. -/
noncomputable def boundedSupSeminorm {S : Set E} (hS : IsVonNBounded 𝕜 S)
    {q : Seminorm 𝕜 F} (hq : Continuous q) :
    Seminorm 𝕜 (E →Lᵤ[𝕜, 𝔖] F) :=
  Seminorm.ofSMulLE (fun f ↦ sSup ((fun x ↦ q (f x)) '' S))
    (by
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · simp
      · have himg : (fun x : E ↦ q ((0 : E →Lᵤ[𝕜, 𝔖] F) x)) '' S = {(0 : ℝ)} := by
          ext r
          simp [hSne]
        rw [himg, csSup_singleton])
    (fun f g ↦ by
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · simp
      · have hbdd_f := bddAbove_image_seminorm_of_isVonNBounded hS hq
          ((ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) F 𝔖).symm f)
        have hbdd_g := bddAbove_image_seminorm_of_isVonNBounded hS hq
          ((ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) F 𝔖).symm g)
        refine csSup_le (hSne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        exact (map_add_le_add q (f x) (g x)).trans (add_le_add
          (le_csSup hbdd_f (mem_image_of_mem _ hx))
          (le_csSup hbdd_g (mem_image_of_mem _ hx))))
    (fun c f ↦ by
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · simp
      · have hbdd_f := bddAbove_image_seminorm_of_isVonNBounded hS hq
          ((ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) F 𝔖).symm f)
        refine csSup_le (hSne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        change q (c • f x) ≤ _
        rw [map_smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd_f (mem_image_of_mem _ hx)) (norm_nonneg c))

@[simp]
theorem boundedSupSeminorm_apply {S : Set E} (hS : IsVonNBounded 𝕜 S)
    {q : Seminorm 𝕜 F} (hq : Continuous q) (f : E →Lᵤ[𝕜, 𝔖] F) :
    boundedSupSeminorm 𝔖 hS hq f = sSup ((fun x ↦ q (f x)) '' S) := rfl

/-- Pointwise upper bound `q (f x) ≤ boundedSupSeminorm 𝔖 hS hq f` for `x ∈ S`. -/
theorem apply_le_boundedSupSeminorm {S : Set E} (hS : IsVonNBounded 𝕜 S)
    {q : Seminorm 𝕜 F} (hq : Continuous q) (f : E →Lᵤ[𝕜, 𝔖] F) {x : E} (hx : x ∈ S) :
    q (f x) ≤ boundedSupSeminorm 𝔖 hS hq f :=
  le_csSup (bddAbove_image_seminorm_of_isVonNBounded hS hq
    ((ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) F 𝔖).symm f))
    (mem_image_of_mem _ hx)

/-- Characterization of `boundedSupSeminorm 𝔖 hS hq f ≤ M` for `0 ≤ M`. -/
theorem boundedSupSeminorm_le_iff {S : Set E} (hS : IsVonNBounded 𝕜 S)
    {q : Seminorm 𝕜 F} (hq : Continuous q) {f : E →Lᵤ[𝕜, 𝔖] F} {M : ℝ} (hM : 0 ≤ M) :
    boundedSupSeminorm 𝔖 hS hq f ≤ M ↔ ∀ x ∈ S, q (f x) ≤ M := by
  constructor
  · intro h x hx
    exact (apply_le_boundedSupSeminorm 𝔖 hS hq f hx).trans h
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simpa using hM
    · refine csSup_le (hSne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact h x hx

/-- Monotonicity of `boundedSupSeminorm` in both the bounded set `S` and the seminorm `q`. -/
theorem boundedSupSeminorm_mono {S₁ S₂ : Set E}
    (hS₁ : IsVonNBounded 𝕜 S₁) (hS₂ : IsVonNBounded 𝕜 S₂)
    (hsub : S₁ ⊆ S₂) {q₁ q₂ : Seminorm 𝕜 F} (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    (hle : q₁ ≤ q₂) :
    boundedSupSeminorm 𝔖 hS₁ hq₁ ≤ boundedSupSeminorm 𝔖 hS₂ hq₂ := fun f ↦
  (boundedSupSeminorm_le_iff 𝔖 hS₁ hq₁ (apply_nonneg _ f)).2 fun x hx ↦
    (hle (f x)).trans (apply_le_boundedSupSeminorm 𝔖 hS₂ hq₂ f (hsub hx))

@[fun_prop]
theorem continuous_boundedSupSeminorm {S : Set E} (hS_mem : S ∈ 𝔖) (hS : IsVonNBounded 𝕜 S)
    {q : Seminorm 𝕜 F} (hq : Continuous q) :
    Continuous (boundedSupSeminorm 𝔖 hS hq) := by
  refine Seminorm.continuous' (r := 1) ?_
  have hmem : {f : E →Lᵤ[𝕜, 𝔖] F | MapsTo f S (q.ball 0 (1 / 2))} ∈
      𝓝 (0 : E →Lᵤ[𝕜, 𝔖] F) :=
    eventually_nhds_zero_mapsTo (RingHom.id 𝕜) hS_mem (q.ball_mem_nhds hq (by norm_num))
  refine mem_of_superset hmem fun f hf ↦ ?_
  rw [Seminorm.mem_closedBall_zero]
  have hle : boundedSupSeminorm 𝔖 hS hq f ≤ 1 / 2 :=
    (boundedSupSeminorm_le_iff 𝔖 hS hq (by norm_num)).2 fun x hx ↦
      ((Seminorm.mem_ball_zero _).1 (hf hx)).le
  linarith

end BasicSupSeminorm

section WithSeminormsUniform

/-- When `𝔖` is a nonempty directed family of von Neumann bounded subsets of `E` and `F` carries
`WithSeminorms q`, the topology of `E →Lᵤ[𝕜, 𝔖] F` is generated by the supremum seminorms
`(S, k) ↦ boundedSupSeminorm 𝔖 (h𝔖_bdd S.1 S.2) (hq.continuous_seminorm k)`. -/
theorem withSeminorms_boundedSupSeminorm {𝕜 E F κ : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]
    {𝔖 : Set (Set E)} (h𝔖₁ : 𝔖.Nonempty) (h𝔖₂ : DirectedOn (· ⊆ ·) 𝔖)
    (h𝔖_bdd : ∀ S ∈ 𝔖, IsVonNBounded 𝕜 S)
    {q : SeminormFamily 𝕜 F κ} (hq : WithSeminorms q) :
    WithSeminorms (fun Sk : {S : Set E // S ∈ 𝔖} × κ ↦
      boundedSupSeminorm 𝔖 (h𝔖_bdd Sk.1.val Sk.1.property) (hq.continuous_seminorm Sk.2)) := by
  classical
  let P : SeminormFamily 𝕜 (E →Lᵤ[𝕜, 𝔖] F) ({S : Set E // S ∈ 𝔖} × κ) :=
    fun Sk ↦ boundedSupSeminorm 𝔖 (h𝔖_bdd Sk.1.val Sk.1.property) (hq.continuous_seminorm Sk.2)
  have hP_cont : ∀ Sk, Continuous (P Sk) := fun Sk ↦
    continuous_boundedSupSeminorm 𝔖 Sk.1.property (h𝔖_bdd Sk.1.val Sk.1.property)
      (hq.continuous_seminorm Sk.2)
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun Sk ↦ ?_) ?_
  · rw [← Filter.tendsto_iff_comap]
    exact (hP_cont Sk).tendsto' 0 0 (map_zero _)
  · intro U hU
    have hbasis := hasBasis_nhds_zero_of_basis (RingHom.id 𝕜) F 𝔖 h𝔖₁ h𝔖₂ hq.hasBasis_zero_ball
    rw [hbasis.mem_iff] at hU
    obtain ⟨⟨S, ⟨s, r⟩⟩, ⟨hS, hr⟩, hsub⟩ := hU
    have hp_basis : (⨅ Sk, (𝓝 (0 : ℝ)).comap (P Sk)).HasBasis
        (fun tr : Finset ({S : Set E // S ∈ 𝔖} × κ) × ℝ ↦ 0 < tr.2)
        (fun tr ↦ (tr.1.sup P).ball 0 tr.2) := by
      rw [← P.filter_eq_iInf]
      exact (P.moduleFilterBasis.toFilterBasis.hasBasis).to_hasBasis
        (fun V hV ↦ by
          obtain ⟨t, ε, hε, rfl⟩ := P.basisSets_iff.1 hV
          exact ⟨⟨t, ε⟩, hε, subset_rfl⟩)
        (fun ⟨t, ε⟩ hε ↦ ⟨(t.sup P).ball 0 ε, P.basisSets_iff.2 ⟨t, ε, hε, rfl⟩, subset_rfl⟩)
    rw [hp_basis.mem_iff]
    refine ⟨⟨s.image (fun j ↦ ((⟨S, hS⟩ : {S : Set E // S ∈ 𝔖}), j)), r / 2⟩,
      half_pos hr, fun f hf ↦ hsub ?_⟩
    rw [Seminorm.mem_ball_zero] at hf
    intro x hx
    rw [Seminorm.mem_ball_zero]
    have h_sup : (s.sup q) (f x) ≤ r / 2 := by
      refine Seminorm.finset_sup_apply_le (by positivity) fun k hk ↦ ?_
      have hk_mem : ((⟨S, hS⟩, k) : {S : Set E // S ∈ 𝔖} × κ) ∈
          s.image (fun j ↦ ((⟨S, hS⟩ : {S : Set E // S ∈ 𝔖}), j)) :=
        Finset.mem_image_of_mem _ hk
      have hPk_lt : P (⟨S, hS⟩, k) f < r / 2 :=
        (Seminorm.le_finset_sup_apply hk_mem).trans_lt hf
      exact (apply_le_boundedSupSeminorm 𝔖 (h𝔖_bdd S hS) (hq.continuous_seminorm k) f hx).trans
        hPk_lt.le
    linarith

end WithSeminormsUniform

end UniformConvergenceCLM

namespace ContinuousLinearMap

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  (E F : Type*) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]

/-- The bounded-convergence supremum seminorm `f ↦ sSup ((fun x ↦ q (f x)) '' S)` on
`E →L[𝕜] F` for a von Neumann bounded set `S ⊆ E` and a continuous seminorm `q` on `F`. -/
noncomputable def boundedSupSeminorm {S : Set E} (hS : IsVonNBounded 𝕜 S)
    {q : Seminorm 𝕜 F} (hq : Continuous q) : Seminorm 𝕜 (E →L[𝕜] F) :=
  (UniformConvergenceCLM.boundedSupSeminorm {B : Set E | IsVonNBounded 𝕜 B} hS hq).comp
    (toUniformConvergenceCLM (RingHom.id 𝕜) F {B : Set E | IsVonNBounded 𝕜 B}).toLinearMap

@[simp]
theorem boundedSupSeminorm_apply {S : Set E} (hS : IsVonNBounded 𝕜 S)
    {q : Seminorm 𝕜 F} (hq : Continuous q) (f : E →L[𝕜] F) :
    boundedSupSeminorm 𝕜 E F hS hq f = sSup ((fun x ↦ q (f x)) '' S) := rfl

/-- Pointwise upper bound `q (f x) ≤ boundedSupSeminorm 𝕜 E F hS hq f` for `x ∈ S`. -/
theorem apply_le_boundedSupSeminorm {S : Set E} (hS : IsVonNBounded 𝕜 S)
    {q : Seminorm 𝕜 F} (hq : Continuous q) (f : E →L[𝕜] F) {x : E} (hx : x ∈ S) :
    q (f x) ≤ boundedSupSeminorm 𝕜 E F hS hq f :=
  UniformConvergenceCLM.apply_le_boundedSupSeminorm _ hS hq _ hx

/-- Characterization of `boundedSupSeminorm 𝕜 E F hS hq f ≤ M` for `0 ≤ M`. -/
theorem boundedSupSeminorm_le_iff {S : Set E} (hS : IsVonNBounded 𝕜 S)
    {q : Seminorm 𝕜 F} (hq : Continuous q) {f : E →L[𝕜] F} {M : ℝ} (hM : 0 ≤ M) :
    boundedSupSeminorm 𝕜 E F hS hq f ≤ M ↔ ∀ x ∈ S, q (f x) ≤ M :=
  UniformConvergenceCLM.boundedSupSeminorm_le_iff _ hS hq hM

@[fun_prop]
theorem continuous_boundedSupSeminorm {S : Set E} (hS : IsVonNBounded 𝕜 S)
    {q : Seminorm 𝕜 F} (hq : Continuous q) :
    Continuous (boundedSupSeminorm 𝕜 E F hS hq) :=
  UniformConvergenceCLM.continuous_boundedSupSeminorm {B : Set E | IsVonNBounded 𝕜 B} hS hS hq

/-- If `F` carries `WithSeminorms q`, then the strong topology of `E →L[𝕜] F` is generated by the
bounded-convergence supremum seminorms
`(B, k) ↦ boundedSupSeminorm 𝕜 E F B.2 (hq.continuous_seminorm k)`. -/
theorem withSeminorms_boundedSupSeminorm {κ : Type*}
    {q : SeminormFamily 𝕜 F κ} (hq : WithSeminorms q) :
    WithSeminorms (fun Bk : {B : Set E // IsVonNBounded 𝕜 B} × κ ↦
      boundedSupSeminorm 𝕜 E F Bk.1.property (hq.continuous_seminorm Bk.2)) := by
  have hw := UniformConvergenceCLM.withSeminorms_boundedSupSeminorm
    (𝔖 := {B : Set E | IsVonNBounded 𝕜 B})
    ⟨∅, isVonNBounded_empty 𝕜 E⟩
    (directedOn_of_sup_mem fun _ _ ↦ IsVonNBounded.union)
    (fun _ hB ↦ hB) hq
  exact IsInducing.withSeminorms hw
    (f := (toUniformConvergenceCLM (RingHom.id 𝕜) F {B : Set E | IsVonNBounded 𝕜 B}).toLinearMap)
    ⟨induced_id.symm⟩

end ContinuousLinearMap

namespace StrongDual

section StrongDualSeminorms

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  (E : Type*) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The strong-dual seminorm `φ ↦ sSup ((fun x ↦ ‖φ x‖) '' B)` on `StrongDual 𝕜 E` associated to
a von Neumann bounded subset `B ⊆ E`. -/
noncomputable def boundedSupSeminorm {B : Set E} (hB : IsVonNBounded 𝕜 B) :
    Seminorm 𝕜 (StrongDual 𝕜 E) :=
  ContinuousLinearMap.boundedSupSeminorm 𝕜 E 𝕜 hB
    ((norm_withSeminorms 𝕜 𝕜).continuous_seminorm ())

@[simp]
theorem boundedSupSeminorm_apply {B : Set E} (hB : IsVonNBounded 𝕜 B) (φ : StrongDual 𝕜 E) :
    boundedSupSeminorm 𝕜 E hB φ = sSup ((fun x ↦ ‖φ x‖) '' B) := rfl

/-- Pointwise upper bound `‖φ x‖ ≤ boundedSupSeminorm 𝕜 E hB φ` for `x ∈ B`. -/
theorem apply_le_boundedSupSeminorm {B : Set E} (hB : IsVonNBounded 𝕜 B) (φ : StrongDual 𝕜 E)
    {x : E} (hx : x ∈ B) : ‖φ x‖ ≤ boundedSupSeminorm 𝕜 E hB φ :=
  ContinuousLinearMap.apply_le_boundedSupSeminorm 𝕜 E 𝕜 hB
    ((norm_withSeminorms 𝕜 𝕜).continuous_seminorm ()) φ hx

/-- Characterization of `boundedSupSeminorm 𝕜 E hB φ ≤ M` for `0 ≤ M`. -/
theorem boundedSupSeminorm_le_iff {B : Set E} (hB : IsVonNBounded 𝕜 B)
    {φ : StrongDual 𝕜 E} {M : ℝ} (hM : 0 ≤ M) :
    boundedSupSeminorm 𝕜 E hB φ ≤ M ↔ ∀ x ∈ B, ‖φ x‖ ≤ M :=
  ContinuousLinearMap.boundedSupSeminorm_le_iff 𝕜 E 𝕜 hB
    ((norm_withSeminorms 𝕜 𝕜).continuous_seminorm ()) hM

@[fun_prop]
theorem continuous_boundedSupSeminorm {B : Set E} (hB : IsVonNBounded 𝕜 B) :
    Continuous (boundedSupSeminorm 𝕜 E hB) :=
  ContinuousLinearMap.continuous_boundedSupSeminorm 𝕜 E 𝕜 hB
    ((norm_withSeminorms 𝕜 𝕜).continuous_seminorm ())

/-- The strong topology on `StrongDual 𝕜 E` is generated by `boundedSupSeminorm 𝕜 E B.2` as `B`
ranges over all von Neumann bounded subsets of `E`. -/
theorem withSeminorms_boundedSupSeminorm :
    WithSeminorms (fun B : {B : Set E // IsVonNBounded 𝕜 B} ↦
      boundedSupSeminorm 𝕜 E B.property) := by
  have hw := ContinuousLinearMap.withSeminorms_boundedSupSeminorm 𝕜 E 𝕜 (norm_withSeminorms 𝕜 𝕜)
  let e : {B : Set E // IsVonNBounded 𝕜 B} ≃ {B : Set E // IsVonNBounded 𝕜 B} × Unit :=
    ⟨fun B ↦ (B, ()), fun p ↦ p.1, fun _ ↦ rfl, fun ⟨_, ()⟩ ↦ rfl⟩
  exact hw.congr_equiv e

end StrongDualSeminorms

section ExistsBound

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Every continuous seminorm on `StrongDual 𝕜 E` is bounded by a nonnegative multiple of a single
`boundedSupSeminorm 𝕜 E hB` for some von Neumann bounded `B ⊆ E`. -/
theorem exists_bound_of_continuous (p : Seminorm 𝕜 (StrongDual 𝕜 E)) (hp : Continuous p) :
    ∃ (B : Set E) (hB : IsVonNBounded 𝕜 B) (C : ℝ≥0),
      p ≤ C • boundedSupSeminorm 𝕜 E hB := by
  obtain ⟨s, C, -, hs⟩ := Seminorm.bound_of_continuous
    (withSeminorms_boundedSupSeminorm 𝕜 E) p hp
  let B : Set E := ⋃ b ∈ s, b.val
  have hB : IsVonNBounded 𝕜 B :=
    (isVonNBounded_biUnion s.finite_toSet).2 fun b _ ↦ b.property
  refine ⟨B, hB, C, fun φ ↦ (hs φ).trans ?_⟩
  simp only [smul_apply, NNReal.smul_def, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
  refine Seminorm.finset_sup_apply_le (apply_nonneg _ φ) fun b hb ↦ ?_
  exact (boundedSupSeminorm_le_iff 𝕜 E b.property (apply_nonneg _ φ)).2 fun x hx ↦
    apply_le_boundedSupSeminorm 𝕜 E hB φ (mem_biUnion hb hx)

end ExistsBound

end StrongDual

end UniformConvergenceSeminorms

/-! ### 2. Polars, strong boundedness, and equicontinuity -/

section PolarAndEquicontinuity

namespace StrongDual

/-- **Dual Boundedness–Equicontinuity Equivalence**: on a barrelled locally convex space `E` over
`[RCLike 𝕜]`, a set `H ⊆ StrongDual 𝕜 E` is strongly von Neumann bounded iff it is equicontinuous,
iff it lies in the polar of a 0-neighborhood, iff it is pointwise bounded on `E`. -/
theorem isVonNBounded_tfae {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [BarrelledSpace 𝕜 E] (H : Set (StrongDual 𝕜 E)) :
    List.TFAE
      [ IsVonNBounded 𝕜 H,
        Equicontinuous (fun (φ : H) (x : E) ↦ (φ : StrongDual 𝕜 E) x),
        ∃ U ∈ 𝓝 (0 : E), H ⊆ StrongDual.polar 𝕜 U,
        ∀ x : E, BddAbove ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' H) ] := by
  have h14 : IsVonNBounded 𝕜 H →
      ∀ x : E, BddAbove ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' H) := fun hH x ↦ by
    have hbdd : BddAbove (boundedSupSeminorm 𝕜 E (isVonNBounded_singleton x) '' H) :=
      ((withSeminorms_boundedSupSeminorm 𝕜 E).isVonNBounded_iff_seminorm_bddAbove.1 hH)
        ⟨{x}, isVonNBounded_singleton x⟩
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact (apply_le_boundedSupSeminorm 𝕜 E (isVonNBounded_singleton x) φ rfl).trans
      (hM (mem_image_of_mem _ hφ))
  have h43 : (∀ x : E, BddAbove ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' H)) →
      ∃ U ∈ 𝓝 (0 : E), H ⊆ StrongDual.polar 𝕜 U :=
    barrelledSpace_iff_polar_of_pointwise_bddAbove.1 inferInstance H
  have h32 : (∃ U ∈ 𝓝 (0 : E), H ⊆ StrongDual.polar 𝕜 U) →
      Equicontinuous (fun (φ : H) (x : E) ↦ (φ : StrongDual 𝕜 E) x) :=
    (StrongDual.equicontinuous_iff_exists_mem_nhds_polar).2
  have h23 : Equicontinuous (fun (φ : H) (x : E) ↦ (φ : StrongDual 𝕜 E) x) →
      ∃ U ∈ 𝓝 (0 : E), H ⊆ StrongDual.polar 𝕜 U :=
    (StrongDual.equicontinuous_iff_exists_mem_nhds_polar).1
  have h31 : (∃ U ∈ 𝓝 (0 : E), H ⊆ StrongDual.polar 𝕜 U) → IsVonNBounded 𝕜 H := by
    rintro ⟨U, hU, hHU⟩
    exact (StrongDual.isVonNBounded_polar hU).subset hHU
  tfae_have 1 → 4 := h14
  tfae_have 4 → 3 := h43
  tfae_have 3 → 2 := h32
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

end StrongDual

end PolarAndEquicontinuity

/-! ### 3. Completeness of `E →L[𝕜] F` for bornological domains -/

section BornologicalCompleteness

/-- If `E` is bornological over `[NontriviallyNormedField 𝕜]` and `F` is complete and polynormable
over `𝕜`, then `E →L[𝕜] F` (and in particular `StrongDual 𝕜 E`) is a complete uniform space. -/
theorem BornologicalSpace.continuousLinearMap_completeSpace {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [BornologicalSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul 𝕜 F] [CompleteSpace F] [PolynormableSpace 𝕜 F] :
    CompleteSpace (E →L[𝕜] F) := by
  wlog hF_t2 : T2Space F generalizing F
  · have h_ui : IsUniformInducing
        ((SeparationQuotient.mkCLM 𝕜 F).comp :
          (E →L[𝕜] F) → (E →L[𝕜] SeparationQuotient F)) :=
      ContinuousLinearMap.isUniformInducing_postcomp (SeparationQuotient.mkCLM 𝕜 F)
        SeparationQuotient.isUniformInducing_mk
    let inst_poly_sq : PolynormableSpace 𝕜 (SeparationQuotient F) :=
      (SeparationQuotient.isEmbedding_outCLM 𝕜 F).isInducing.polynormableSpace
    rw [h_ui.completeSpace_congr]
    · exact this inferInstance
    · exact SeparationQuotient.postcomp_mkCLM_surjective F (RingHom.id 𝕜) E
  let 𝔖 : Set (Set E) := {S : Set E | IsVonNBounded 𝕜 S}
  rw [completeSpace_iff_isComplete_range
    ContinuousLinearMap.isUniformEmbedding_toUniformOnFun.isUniformInducing]
  refine IsClosed.isComplete ?_
  rw [← closure_subset_iff_isClosed]
  rintro g hg
  let R : Set (E →ᵤ[𝔖] F) := range fun f : E →L[𝕜] F ↦ UniformOnFun.ofFun 𝔖 f
  change g ∈ closure R at hg
  have hl_ne : (𝓝 g ⊓ 𝓟 R).NeBot := (mem_closure_iff_clusterPt.1 hg).neBot
  have hl_tendsto : Tendsto (fun f : E →ᵤ[𝔖] F ↦ f) (𝓝 g ⊓ 𝓟 R) (𝓝 g) :=
    tendsto_id.mono_left inf_le_left
  have hl_mem : ∀ᶠ f in (𝓝 g ⊓ 𝓟 R), f ∈ R :=
    eventually_inf_principal.2 (Eventually.of_forall fun _ h ↦ h)
  have hlin : (UniformOnFun.toFun 𝔖 g) ∈ range (DFunLike.coe : (E →ₗ[𝕜] F) → E → F) := by
    have hsub_lin : R ⊆
        (UniformOnFun.toFun 𝔖) ⁻¹' range (DFunLike.coe : (E →ₗ[𝕜] F) → E → F) := by
      rintro _ ⟨f, rfl⟩
      exact ⟨f.toLinearMap, rfl⟩
    have hcl : IsClosed ((UniformOnFun.toFun 𝔖) ⁻¹'
        range (DFunLike.coe : (E →ₗ[𝕜] F) → E → F)) :=
      (LinearMap.isClosed_range_coe E F (RingHom.id 𝕜)).preimage
        (UniformOnFun.uniformContinuous_toFun Bornology.sUnion_isVonNBounded_eq_univ).continuous
    exact hcl.closure_subset (closure_mono hsub_lin hg)
  obtain ⟨L, hL⟩ := hlin
  have hcontOn : ∀ S ∈ 𝔖, ContinuousOn L S := by
    intro S hS
    have hunif : TendstoUniformlyOn (fun (f : E →ᵤ[𝔖] F) (x : E) ↦ UniformOnFun.toFun 𝔖 f x)
        (UniformOnFun.toFun 𝔖 g) (𝓝 g ⊓ 𝓟 R) S :=
      (UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 hl_tendsto) S hS
    have hcont_ev : ∀ᶠ f in (𝓝 g ⊓ 𝓟 R), ContinuousOn (fun x ↦ UniformOnFun.toFun 𝔖 f x) S :=
      hl_mem.mono fun _ ⟨f₀, hf₀⟩ ↦ hf₀ ▸ f₀.continuous.continuousOn
    simpa [hL] using hunif.continuousOn hcont_ev.frequently
  have hL_cont : Continuous L := by
    refine BornologicalSpace.continuous_of_isVonNBounded_image L fun B hB ↦ ?_
    obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt 𝕜 one_pos
    have hc_ne : c ≠ 0 := norm_pos_iff.mp hc0
    let ε : ℕ → 𝕜 := fun n ↦ c ^ (n + 1)
    have hε_ne : ∀ᶠ n in atTop, ε n ≠ 0 :=
      Eventually.of_forall fun n ↦ pow_ne_zero (n + 1) hc_ne
    have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc1).comp (tendsto_add_atTop_nat 1)
    refine Bornology.isVonNBounded_of_smul_tendsto_zero hε_ne fun y hy ↦ ?_
    choose x hxB hxy using hy
    have hεx_tendsto : Tendsto (fun n ↦ ε n • x n) atTop (𝓝 0) :=
      hB.smul_tendsto_zero (Eventually.of_forall hxB) hε_tendsto
    let S : Set E := insert (0 : E) (range (fun n ↦ ε n • x n))
    have hS : S ∈ 𝔖 := (hεx_tendsto.isVonNBounded_range 𝕜).insert 0
    have hS_cont : ContinuousWithinAt L S 0 :=
      (hcontOn S hS) 0 (mem_insert 0 _)
    have hL_tendsto : Tendsto (fun n ↦ L (ε n • x n)) atTop (𝓝 (L 0)) :=
      hS_cont.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hεx_tendsto,
        Eventually.of_forall fun n ↦ mem_insert_of_mem 0 (mem_range_self n)⟩)
    refine hL_tendsto.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans_eq (by rw [map_zero])
    rw [map_smul, hxy n, Pi.smul_def']
  exact ⟨⟨L, hL_cont⟩, funext fun x ↦ congrFun hL x⟩

end BornologicalCompleteness

/-! ### 4. Reflexivity of Hausdorff barrelled Montel spaces -/

section MontelReflexivity

variable (𝕜 E : Type*) [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E]

/-- Injectivity of `ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)` for Hausdorff locally convex
spaces over `[RCLike 𝕜]`. -/
theorem StrongDual.injective_applyₗ :
    Function.Injective (ContinuousLinearMap.applyₗ (E := E) 𝕜 (RingHom.id 𝕜)) := by
  intro x y hxy
  by_contra hne
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) (sub_ne_zero.2 hne)
  have h0 : φ (x - y) = 0 := by
    rw [map_sub, ← ContinuousLinearMap.applyₗ_apply_apply 𝕜 (RingHom.id 𝕜) x φ,
      ← ContinuousLinearMap.applyₗ_apply_apply 𝕜 (RingHom.id 𝕜) y φ, hxy, sub_self]
  exact hφ h0

section WithBarrelledAndMontel

variable [MontelSpace 𝕜 E]

/-- Surjectivity of `ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)` for Hausdorff locally convex
Montel spaces. -/
theorem StrongDual.surjective_applyₗ :
    Function.Surjective (ContinuousLinearMap.applyₗ (E := E) 𝕜 (RingHom.id 𝕜)) := by
  intro Λ
  obtain ⟨⟨B, V⟩, ⟨hB_bdd, hV_nhds⟩, hBV⟩ :=
    (ContinuousLinearMap.hasBasis_nhds_zero.tendsto_iff (Metric.nhds_basis_ball (x := (0 : 𝕜)))).1
      (Λ.continuous.tendsto' 0 0 (map_zero Λ)) 1 one_pos
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.1 hV_nhds
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  let K : Set E := closedAbsConvexHull 𝕜 (insert (0 : E) (((δ⁻¹ : ℝ) : 𝕜) • B))
  have hB_scale : IsVonNBounded 𝕜 (((δ⁻¹ : ℝ) : 𝕜) • B) := hB_bdd.smul_set _
  have hK_bdd : IsVonNBounded 𝕜 K := (hB_scale.insert 0).closedAbsConvexHull
  have hK_closed : IsClosed K := isClosed_closedAbsConvexHull
  have hK_compact : IsCompact K :=
    MontelSpace.isCompact_of_isClosed_of_isVonNBounded 𝕜 hK_closed hK_bdd
  have hK_abs : AbsConvex 𝕜 K := absConvex_convexClosedHull
  have hK_zero : (0 : E) ∈ K := subset_closedAbsConvexHull (mem_insert 0 _)
  let P : StrongDual 𝕜 E →ₗ[𝕜] E →ₗ[𝕜] 𝕜 := topDualPairing 𝕜 E
  have hP_cont : Continuous (WeakBilin.linearEquiv P.flip 𝕜).symm :=
    WeakBilin.continuous_of_continuous_eval P.flip fun φ ↦ φ.continuous
  have hK_mackey : P.IsMackeyDisk K :=
    ⟨hK_zero, hK_abs.1, hK_abs.2.lift ℝ, hK_compact.image hP_cont⟩
  have hbound : ∀ φ : StrongDual 𝕜 E, P.mackeySeminorm K hK_mackey φ ≤ 1 → ‖Λ φ‖ ≤ 1 := by
    intro φ hφ
    by_cases hΛ : Λ φ = 0
    · simp [hΛ]
    · have hφ_B : ∀ b ∈ B, ‖φ b‖ ≤ δ := fun b hb ↦ by
        have hmem : ((δ⁻¹ : ℝ) : 𝕜) • b ∈ K :=
          subset_closedAbsConvexHull (mem_insert_of_mem 0 (smul_mem_smul_set hb))
        have hle1 : ‖P φ (((δ⁻¹ : ℝ) : 𝕜) • b)‖ ≤ 1 :=
          (P.mackeySeminorm_le_iff hK_mackey).1 hφ _ hmem
        dsimp only [P, topDualPairing_apply] at hle1
        rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hδ_pos)] at hle1
        exact (inv_mul_le_iff₀ hδ_pos).1 hle1 |>.trans_eq (mul_one _)
      have h_le : ∀ ε : ℝ, 1 < ε → ‖Λ φ‖ < ε := fun ε hε ↦ by
        have h_inv_pos : 0 < ε⁻¹ := inv_pos.2 (zero_lt_one.trans hε)
        let c : 𝕜 := ((ε⁻¹ : ℝ) : 𝕜)
        have hc_norm : ‖c‖ = ε⁻¹ := by rw [RCLike.norm_ofReal, abs_of_pos h_inv_pos]
        have h_in_nbhd : c • φ ∈ {f : StrongDual 𝕜 E | ∀ x ∈ B, f x ∈ V} := fun b hb ↦ by
          refine hr ?_
          rw [Metric.mem_ball, dist_zero_right]
          change ‖c • φ b‖ < r
          rw [norm_smul, hc_norm]
          calc ε⁻¹ * ‖φ b‖ ≤ 1 * δ := by
                gcongr
                · exact (inv_le_one_iff₀.2 (Or.inr hε.le))
                · exact hφ_B b hb
            _ = r / 2 := one_mul δ
            _ < r := half_lt_self hr_pos
        have hΛ_lt := hBV (c • φ) h_in_nbhd
        rw [Metric.mem_ball, dist_zero_right, map_smul, norm_smul, hc_norm] at hΛ_lt
        exact (inv_mul_lt_iff₀ (zero_lt_one.trans hε)).1 hΛ_lt |>.trans_eq (mul_one _)
      exact le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ (h_le ε hε).le
  obtain ⟨x, -, hx⟩ := hK_mackey.exists_mem_forall_apply_eq hbound
  refine ⟨x, ContinuousLinearMap.ext fun φ ↦ ?_⟩
  exact (hx φ).symm

variable [BarrelledSpace 𝕜 E]

namespace MontelSpace

/-- **Montel Reflexivity Theorem**: every Hausdorff, locally convex, barrelled Montel space `E`
over `𝕜` (`ℝ` or `ℂ`) is canonically topologically isomorphic to its strong bidual
`StrongDual 𝕜 (StrongDual 𝕜 E)`. -/
noncomputable def doubleDualCLE :
    E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) := by
  let J_lin : E ≃ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
    LinearEquiv.ofBijective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜))
      ⟨StrongDual.injective_applyₗ 𝕜 E, StrongDual.surjective_applyₗ 𝕜 E⟩
  have hcont_to : Continuous J_lin := by
    refine continuous_of_continuousAt_zero J_lin.toLinearMap ?_
    rw [ContinuousAt, map_zero]
    rw [ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
    rintro ⟨H, W⟩ ⟨hH_bdd, hW_nhds⟩
    obtain ⟨r, hr_pos, hrW⟩ := Metric.mem_nhds_iff.1 hW_nhds
    have hH_eq : Equicontinuous (fun (φ : H) (x : E) ↦ (φ : StrongDual 𝕜 E) x) :=
      ((StrongDual.isVonNBounded_tfae H).out 1 2).1 hH_bdd
    obtain ⟨U, hU_nhds, hHU⟩ :=
      (StrongDual.equicontinuous_iff_exists_mem_nhds_polar).1 hH_eq
    obtain ⟨c, hc0, hc_lt⟩ := NormedField.exists_norm_lt 𝕜 hr_pos
    have hc_ne : c ≠ 0 := norm_pos_iff.mp hc0
    refine Filter.mem_of_superset ((set_smul_mem_nhds_zero_iff hc_ne).2 hU_nhds) ?_
    rintro _ ⟨u, hu, rfl⟩ φ hφ
    refine hrW ?_
    rw [Metric.mem_ball, dist_zero_right]
    change ‖φ (c • u)‖ < r
    rw [map_smul, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg c) (hHU hφ u hu)).trans_lt hc_lt
  have hcont_inv : Continuous J_lin.symm := by
    refine continuous_of_continuousAt_zero J_lin.symm.toLinearMap ?_
    rw [ContinuousAt, map_zero]
    intro W hW
    have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
    obtain ⟨V, ⟨hV_nhds, hV_closed, hV_abs⟩, hVW⟩ :=
      (nhds_hasBasis_absConvex_closed 𝕜 E).mem_iff.1 hW
    have hV_ne : V.Nonempty := ⟨0, mem_of_mem_nhds hV_nhds⟩
    let H : Set (StrongDual 𝕜 E) := StrongDual.polar 𝕜 V
    have hH_bdd : IsVonNBounded 𝕜 H := StrongDual.isVonNBounded_polar hV_nhds
    have hN_mem : {Ψ : StrongDual 𝕜 (StrongDual 𝕜 E) |
        ∀ φ ∈ H, Ψ φ ∈ Metric.ball (0 : 𝕜) 1} ∈ 𝓝 (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) :=
      ContinuousLinearMap.eventually_nhds_zero_mapsTo hH_bdd (Metric.ball_mem_nhds 0 one_pos)
    refine Filter.mem_map.2 (Filter.mem_of_superset hN_mem fun Ψ hΨ ↦ hVW ?_)
    have hbip : (topDualPairing 𝕜 E).polar H = V := by
      simpa only [H, hV_closed.closure_eq] using AbsConvex.bipolar_eq_closure hV_abs hV_ne
    rw [← hbip]
    intro φ hφ
    have hval : φ (J_lin.symm Ψ) = Ψ φ := by
      change (J_lin (J_lin.symm Ψ)) φ = Ψ φ
      rw [J_lin.apply_symm_apply Ψ]
    change ‖φ (J_lin.symm Ψ)‖ ≤ 1
    rw [hval]
    exact (mem_ball_zero_iff.1 (hΨ φ hφ)).le
  exact
    { J_lin with
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }

@[simp, grind =]
theorem doubleDualCLE_apply (x : E) (φ : StrongDual 𝕜 E) :
    doubleDualCLE 𝕜 E x φ = φ x := rfl

@[simp, grind =]
theorem apply_doubleDualCLE_symm (Ψ : StrongDual 𝕜 (StrongDual 𝕜 E))
    (φ : StrongDual 𝕜 E) :
    φ ((doubleDualCLE 𝕜 E).symm Ψ) = Ψ φ := by
  simpa only [← doubleDualCLE_apply 𝕜 E _ φ] using
    congrArg (fun Λ : StrongDual 𝕜 (StrongDual 𝕜 E) ↦ Λ φ)
      ((doubleDualCLE 𝕜 E).apply_symm_apply Ψ)

end MontelSpace

end WithBarrelledAndMontel

end MontelReflexivity

/-! ### 5. Non-vacuity witness on `EuclideanSpace 𝕜 (Fin 2)` -/

section ReflexivityWitness

namespace MontelSpace

private lemma euclideanFinTwo_doubleDualCLE_witness_aux (𝕜 : Type*) [RCLike 𝕜]
    [MontelSpace 𝕜 (EuclideanSpace 𝕜 (Fin 2))] :
    Nontrivial (EuclideanSpace 𝕜 (Fin 2)) ∧
      ∃ (e : EuclideanSpace 𝕜 (Fin 2) ≃L[𝕜]
        StrongDual 𝕜 (StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)))),
        e.symm (e (WithLp.toLp 2 ![1, 0])) = WithLp.toLp 2 ![1, 0] ∧
          ∀ (x : EuclideanSpace 𝕜 (Fin 2)) (φ : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))),
            e x φ = φ x :=
  ⟨inferInstance, ⟨doubleDualCLE 𝕜 (EuclideanSpace 𝕜 (Fin 2)),
    (doubleDualCLE 𝕜 (EuclideanSpace 𝕜 (Fin 2))).symm_apply_apply _, fun _ _ ↦ rfl⟩⟩

/-- Concrete non-vacuity witness for Montel reflexivity and strong-dual boundedness on
`EuclideanSpace 𝕜 (Fin 2)`. -/
theorem euclideanFinTwo_doubleDualCLE_witness (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (EuclideanSpace 𝕜 (Fin 2)) ∧
      ∃ (e : EuclideanSpace 𝕜 (Fin 2) ≃L[𝕜]
        StrongDual 𝕜 (StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)))),
        e.symm (e (WithLp.toLp 2 ![1, 0])) = WithLp.toLp 2 ![1, 0] ∧
          ∀ (x : EuclideanSpace 𝕜 (Fin 2)) (φ : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))),
            e x φ = φ x :=
  @euclideanFinTwo_doubleDualCLE_witness_aux 𝕜 _ ⟨fun _ hc hb ↦
    Metric.isCompact_of_isClosed_isBounded hc ((NormedSpace.isVonNBounded_iff 𝕜).1 hb)⟩

end MontelSpace

end ReflexivityWitness
