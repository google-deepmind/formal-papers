/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.SteinGermRing
public import PaperLib.Geometry.Lie.ComplexGroup.LinearizerMorimoto
public import PaperLib.Geometry.Lie.ComplexGroup.SubgroupQuotient
public import PaperLib.Meta.Megatheorem

import Mathlib.Basic.Countable.Defs
import Mathlib.Topology.Bases
import PaperLib.Geometry.Lie.ComplexGroup.ProductCarriers

/-!
# Morimoto's Holomorphic Reduction Theorem for Connected Complex Lie Groups

This module states Morimoto's holomorphic reduction theorem (`morimoto_holomorphic_reduction`)
for connected finite-dimensional complex analytic Lie groups and derives under standard Lean
axioms that the canonical reduction subgroup coincides with `LieGroup.morimotoSubgroup E G`,
implying both Steinness of `G ⧸ morimotoSubgroup E G` and connectedness plus holomorphic
constancy on `morimotoSubgroup E G`.

We also provide unconditional standard-Lean-axioms base cases across three distinct regimes
(0-dimensional `Fin 0 → ℂˣ`, non-compact Stein `ℂˣ`, and compact complex torus
`GaussianComplexTorus`) together with an unconditional hypothesis-sharpness counterexample showing
that the connectedness assumption `[ConnectedSpace G]` cannot be omitted.

## Main declarations

* `PaperLib.ComplexLieGroup.morimoto_holomorphic_reduction`: Morimoto's holomorphic reduction
  theorem (Morimoto 1965, Theorem 1; Hilgert--Neeb 2012, Theorems 15.3.2 & 15.3.4).
* `PaperLib.ComplexLieGroup.morimoto_quotient_and_const_of_holomorphic_reduction`: unconditional
  identification `N = morimotoSubgroup E G` and transport of Steinness, connectedness, and
  holomorphic constancy.
* `PaperLib.ComplexLieGroup.morimoto_holomorphic_reduction_pi_units_zero`,
  `PaperLib.ComplexLieGroup.morimoto_holomorphic_reduction_units_complex`,
  `PaperLib.ComplexLieGroup.morimoto_holomorphic_reduction_gaussianComplexTorus`:
  unconditional base cases.
* `PaperLib.ComplexLieGroup.not_morimoto_holomorphic_reduction_uncountableDiscrete`:
  unconditional sharpness counterexample dropping `[ConnectedSpace G]`.

## References

* A. Morimoto, "Non-compact complex Lie groups without non-constant holomorphic functions", in
  *Proceedings of the Conference on Complex Analysis (Minneapolis, 1964)*, Springer,
  Berlin--Heidelberg--New York, 1965, pp. 256--272, DOI: `10.1007/978-3-642-48016-4_22`,
  MR0181701, Theorem 1 and Lemma 4.
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer Monographs in
  Mathematics, Springer, New York, 2012, ISBN `978-0-387-84793-1`,
  DOI: `10.1007/978-0-387-84794-8`, MR3025417, Theorems 15.3.2 & 15.3.4.
* Oleg Aristov, *The structure of the linearizer of a connected complex Lie group*,
  arXiv:2203.04145 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function LieGroup Manifold Set Topology
open scoped ContDiff LieGroup Manifold

namespace PaperLib.ComplexLieGroup

/-! ### 1. Morimoto's Holomorphic Reduction Theorem -/

/-- **Morimoto's Holomorphic Reduction Theorem** (A. Morimoto, "Non-compact complex Lie groups
without non-constant holomorphic functions", in *Proceedings of the Conference on Complex Analysis
(Minneapolis, 1964)*, Springer, Berlin--Heidelberg--New York, 1965, pp. 256--272,
DOI `10.1007/978-3-642-48016-4_22`, MR0181701, Theorem 1; J. Hilgert and K.-H. Neeb, *Structure and
Geometry of Lie Groups*, Springer Monographs in Mathematics, Springer, New York, 2012,
ISBN `978-0-387-84793-1`, DOI `10.1007/978-0-387-84794-8`, MR3025417, Theorems 15.3.2 & 15.3.4):
every connected finite-dimensional complex analytic Lie group `G` admits a central, connected,
normal, closed complex Lie subgroup `N ◁ G` such that the complex quotient `G ⧸ N` is a Stein
manifold and every global holomorphic function `f : N → ℂ` is constant. -/
megatheorem morimoto_holomorphic_reduction {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] :
    ∃ (N : Subgroup G) (_ : N.Normal) (hN : IsComplexLieSubgroup E N),
      N ≤ Subgroup.center G ∧
      ConnectedSpace N ∧
      (let _ := hN.quotientChartedSpace
       AlgebraicGeometry.IsSteinManifold (E ⧸ hN.modelSubmodule) (G ⧸ N)) ∧
      (let _ := hN.chartedSpace
       ∀ (f : N → ℂ),
         MDifferentiable 𝓘(ℂ, hN.modelSubmodule) 𝓘(ℂ, ℂ) f → ∀ x : N, f x = f 1)

/-! ### 2. Unconditional Identification with `morimotoSubgroup` -/

private def quotientEquivOfEq {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {H₁ H₂ : Subgroup G} [H₁.Normal] [H₂.Normal]
    (h₁ : IsComplexLieSubgroup E H₁) (h₂ : IsComplexLieSubgroup E H₂) (heq : H₁ = H₂) :
    let _ := h₁.quotientChartedSpace
    let _ := h₂.quotientChartedSpace
    ComplexLieEquiv (E ⧸ h₁.modelSubmodule) (G ⧸ H₁)
      (E ⧸ h₂.modelSubmodule) (G ⧸ H₂) :=
  let _ := h₁.quotientChartedSpace
  let _ := h₂.quotientChartedSpace
  { toMulEquiv := QuotientGroup.quotientMulEquivOfEq heq
    mdifferentiable_toFun := h₁.mdifferentiable_quotient_iff.mpr h₂.mdifferentiable_quotientMk
    mdifferentiable_invFun :=
      h₂.mdifferentiable_quotient_iff.mpr h₁.mdifferentiable_quotientMk }

/-- Unconditional deduction from a Morimoto holomorphic reduction subgroup `N ◁ G`:
`N` coincides with `morimotoSubgroup E G`, so `G ⧸ morimotoSubgroup E G` is a Stein manifold,
`morimotoSubgroup E G` is connected and central, and every global holomorphic function
`morimotoSubgroup E G → ℂ` is constant. -/
theorem morimoto_quotient_and_const_of_holomorphic_reduction {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    (hRed : ∃ (N : Subgroup G) (_ : N.Normal) (hN : IsComplexLieSubgroup E N),
      N ≤ Subgroup.center G ∧
      ConnectedSpace N ∧
      (let _ := hN.quotientChartedSpace
       AlgebraicGeometry.IsSteinManifold (E ⧸ hN.modelSubmodule) (G ⧸ N)) ∧
      (let _ := hN.chartedSpace
       ∀ (f : N → ℂ),
         MDifferentiable 𝓘(ℂ, hN.modelSubmodule) 𝓘(ℂ, ℂ) f → ∀ x : N, f x = f 1)) :
    (let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
     let _ := hM.quotientChartedSpace
     AlgebraicGeometry.IsSteinManifold (E ⧸ hM.modelSubmodule) (G ⧸ morimotoSubgroup E G)) ∧
    (let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
     let _ := hM.chartedSpace
     ConnectedSpace (morimotoSubgroup E G) ∧
       ∀ (f : morimotoSubgroup E G → ℂ),
         MDifferentiable 𝓘(ℂ, hM.modelSubmodule) 𝓘(ℂ, ℂ) f →
         ∀ x : morimotoSubgroup E G, f x = f 1) ∧
    morimotoSubgroup E G ≤ Subgroup.center G := by
  obtain ⟨N, _, hN, hcent, hconn, hStein, hconst⟩ := hRed
  have hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
  have hEq : N = morimotoSubgroup E G := by
    apply le_antisymm
    · intro g hg
      rw [morimotoSubgroup_def]
      refine Subgroup.mem_sInf.mpr fun K ⟨_, hK, hKStein⟩ ↦ ?_
      let _ := hK.quotientChartedSpace
      let _ := hN.chartedSpace
      by_contra hgK
      have hne : QuotientGroup.mk' K g ≠ (1 : G ⧸ K) := fun h ↦
        hgK ((QuotientGroup.eq_one_iff g).mp h)
      obtain ⟨f, hf_mem, hf_ne⟩ := hKStein.separatesPoints hne
      have hf_diff : MDifferentiable 𝓘(ℂ, E ⧸ hK.modelSubmodule) 𝓘(ℂ, ℂ) f := hf_mem
      have hcomp : MDifferentiable 𝓘(ℂ, hN.modelSubmodule) 𝓘(ℂ, ℂ)
          (fun x : N ↦ f (QuotientGroup.mk' K x.val)) :=
        hf_diff.comp (hK.mdifferentiable_quotientMk.comp hN.mdifferentiable_subtypeVal)
      exact hf_ne (hconst _ hcomp ⟨g, hg⟩)
    · exact morimotoSubgroup_le hN hStein
  refine ⟨?_, ⟨?_, ?_⟩, hEq ▸ hcent⟩
  · let _ := hN.quotientChartedSpace
    let _ := hM.quotientChartedSpace
    let _ := hStein
    exact AlgebraicGeometry.isSteinManifold_of_complexLieEquiv
      (quotientEquivOfEq hM hN hEq.symm)
  · have hhomeo : N ≃ₜ morimotoSubgroup E G := Homeomorph.setCongr (congrArg SetLike.coe hEq)
    exact hhomeo.surjective.connectedSpace hhomeo.continuous
  · let _ := hN.chartedSpace
    let _ := hM.chartedSpace
    intro f hf x
    let e : N → morimotoSubgroup E G := fun y ↦ ⟨y.val, hEq ▸ y.property⟩
    have he : MDifferentiable 𝓘(ℂ, hN.modelSubmodule) 𝓘(ℂ, hM.modelSubmodule) e :=
      hM.mdifferentiable_into_iff.mpr hN.mdifferentiable_subtypeVal
    exact hconst (f ∘ e) (hf.comp he) ⟨x.val, hEq.symm ▸ x.property⟩

/-! ### 3. Unconditional Base Cases and Connectedness-Sharpness Counterexample -/

/-- Unconditional 0-dimensional base case of `morimoto_holomorphic_reduction` on `Fin 0 → ℂˣ`
with `N = ⊥`. -/
theorem morimoto_holomorphic_reduction_pi_units_zero :
    ∃ (N : Subgroup (Fin 0 → ℂˣ)) (_ : N.Normal) (hN : IsComplexLieSubgroup (Fin 0 → ℂ) N),
      N ≤ Subgroup.center (Fin 0 → ℂˣ) ∧
      ConnectedSpace N ∧
      (let _ := hN.quotientChartedSpace
       AlgebraicGeometry.IsSteinManifold
         ((Fin 0 → ℂ) ⧸ hN.modelSubmodule) ((Fin 0 → ℂˣ) ⧸ N)) ∧
      (let _ := hN.chartedSpace
       ∀ (f : N → ℂ),
         MDifferentiable 𝓘(ℂ, hN.modelSubmodule) 𝓘(ℂ, ℂ) f → ∀ x : N, f x = f 1) := by
  let hN := isComplexLieSubgroup_bot (E := Fin 0 → ℂ) (G := Fin 0 → ℂˣ)
  let _ : AlgebraicGeometry.IsSteinManifold (Fin 0 → ℂ) (Fin 0 → ℂˣ) :=
    AlgebraicGeometry.isSteinManifold_pi_units_complex 0
  refine ⟨⊥, inferInstance, hN, bot_le,
    { isPreconnected_univ := Set.subsingleton_univ.isPreconnected, toNonempty := ⟨1⟩ },
    ?_, fun f _ x ↦ congrArg f (Subsingleton.elim x 1)⟩
  let _ := hN.quotientChartedSpace
  exact AlgebraicGeometry.isSteinManifold_of_complexLieEquiv
    (complexLieEquivQuotientBot (E := Fin 0 → ℂ) (G := Fin 0 → ℂˣ))

/-- Unconditional non-compact Stein base case of `morimoto_holomorphic_reduction` on `ℂˣ`
with `N = ⊥`. -/
theorem morimoto_holomorphic_reduction_units_complex :
    ∃ (N : Subgroup ℂˣ) (_ : N.Normal) (hN : IsComplexLieSubgroup ℂ N),
      N ≤ Subgroup.center ℂˣ ∧
      ConnectedSpace N ∧
      (let _ := hN.quotientChartedSpace
       AlgebraicGeometry.IsSteinManifold (ℂ ⧸ hN.modelSubmodule) (ℂˣ ⧸ N)) ∧
      (let _ := hN.chartedSpace
       ∀ (f : N → ℂ),
         MDifferentiable 𝓘(ℂ, hN.modelSubmodule) 𝓘(ℂ, ℂ) f → ∀ x : N, f x = f 1) := by
  let hN := isComplexLieSubgroup_bot (E := ℂ) (G := ℂˣ)
  let _ : AlgebraicGeometry.IsSteinManifold ℂ ℂˣ :=
    AlgebraicGeometry.isSteinManifold_units_complex
  refine ⟨⊥, inferInstance, hN, bot_le,
    { isPreconnected_univ := Set.subsingleton_univ.isPreconnected, toNonempty := ⟨1⟩ },
    ?_, fun f _ x ↦ congrArg f (Subsingleton.elim x 1)⟩
  let _ := hN.quotientChartedSpace
  exact AlgebraicGeometry.isSteinManifold_of_complexLieEquiv
    (complexLieEquivQuotientBot (E := ℂ) (G := ℂˣ))

/-- Unconditional compact complex torus base case of `morimoto_holomorphic_reduction` on
`GaussianComplexTorus` with `N = ⊤`. -/
theorem morimoto_holomorphic_reduction_gaussianComplexTorus :
    ∃ (N : Subgroup GaussianComplexTorus) (_ : N.Normal) (hN : IsComplexLieSubgroup ℂ N),
      N ≤ Subgroup.center GaussianComplexTorus ∧
      ConnectedSpace N ∧
      (let _ := hN.quotientChartedSpace
       AlgebraicGeometry.IsSteinManifold (ℂ ⧸ hN.modelSubmodule) (GaussianComplexTorus ⧸ N)) ∧
      (let _ := hN.chartedSpace
       ∀ (f : N → ℂ),
         MDifferentiable 𝓘(ℂ, hN.modelSubmodule) 𝓘(ℂ, ℂ) f → ∀ x : N, f x = f 1) := by
  let hN := isComplexLieSubgroup_top (E := ℂ) (G := GaussianComplexTorus)
  have hcent : (⊤ : Subgroup GaussianComplexTorus) ≤ Subgroup.center GaussianComplexTorus := by
    intro g _; rw [Subgroup.mem_center_iff]; intro h; exact mul_comm h g
  have hconn : ConnectedSpace (⊤ : Subgroup GaussianComplexTorus) :=
    (Subgroup.topEquiv.toEquiv.symm.surjective).connectedSpace
      (Continuous.subtype_mk continuous_id fun _ ↦ Subgroup.mem_top _)
  refine ⟨⊤, inferInstance, hN, hcent, hconn, ?_, ?_⟩
  · let _ := hN.quotientChartedSpace
    let _ : Subsingleton (GaussianComplexTorus ⧸ (⊤ : Subgroup GaussianComplexTorus)) :=
      ⟨fun q₁ q₂ ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ q₁
        obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ q₂
        exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
    let _ : AlgebraicGeometry.IsSteinManifold (Fin 0 → ℂ) (Fin 0 → ℂˣ) :=
      AlgebraicGeometry.isSteinManifold_pi_units_complex 0
    exact AlgebraicGeometry.isSteinManifold_of_complexLieEquiv
      (complexLieEquivOfSubsingleton (E := ℂ ⧸ hN.modelSubmodule)
        (G := GaussianComplexTorus ⧸ (⊤ : Subgroup GaussianComplexTorus))
        (E' := Fin 0 → ℂ) (G' := Fin 0 → ℂˣ))
  · dsimp only
    let _ := hN.chartedSpace
    intro f hf x
    let g : GaussianComplexTorus → ℂ := fun y ↦ f ⟨y, Subgroup.mem_top y⟩
    have hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g :=
      hf.comp (hN.mdifferentiable_into_iff.mpr mdifferentiable_id)
    exact eq_const_of_mdifferentiable_compact_preconnected hg x.val

/-- Unconditional hypothesis-sharpness witness for `morimoto_holomorphic_reduction`: dropping
`[ConnectedSpace G]` falsifies the conclusion on the uncountable discrete `0`-dimensional complex
Lie group `Multiplicative (ℕ → ZMod 2)`, because any connected subgroup `N` must be trivial (`⊥`),
forcing `G ⧸ N` to be uncountable and discrete and hence not second countable (so not Stein). -/
theorem not_morimoto_holomorphic_reduction_uncountableDiscrete :
    let _ : TopologicalSpace (Multiplicative (ℕ → ZMod 2)) := ⊥
    let _ : DiscreteTopology (Multiplicative (ℕ → ZMod 2)) := ⟨rfl⟩
    let c : Multiplicative (ℕ → ZMod 2) →
        OpenPartialHomeomorph (Multiplicative (ℕ → ZMod 2)) (Fin 0 → ℂ) := fun x ↦
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ x
        source := {x}
        target := Set.univ
        map_source' := fun _ _ ↦ Set.mem_univ 0
        map_target' := fun _ _ ↦ Set.mem_singleton x
        left_inv' := fun _ hy ↦ (Set.mem_singleton_iff.mp hy).symm
        right_inv' := fun v _ ↦ Subsingleton.elim 0 v
        open_source := isOpen_discrete {x}
        open_target := isOpen_univ
        continuousOn_toFun := continuous_const.continuousOn
        continuousOn_invFun := continuous_const.continuousOn }
    let _ : ChartedSpace (Fin 0 → ℂ) (Multiplicative (ℕ → ZMod 2)) :=
      { atlas := Set.range c
        chartAt := c
        mem_chart_source := fun x ↦ Set.mem_singleton x
        chart_mem_atlas := fun x ↦ ⟨x, rfl⟩ }
    let _ : IsManifold 𝓘(ℂ, Fin 0 → ℂ) ω (Multiplicative (ℕ → ZMod 2)) :=
      isManifold_of_contDiffOn 𝓘(ℂ, Fin 0 → ℂ) ω (Multiplicative (ℕ → ZMod 2))
        fun _ _ _ _ _ _ ↦ by
          convert (contDiff_const (c := (0 : Fin 0 → ℂ))).contDiffWithinAt
    let _ : LieGroup 𝓘(ℂ, Fin 0 → ℂ) ω (Multiplicative (ℕ → ZMod 2)) :=
      { contMDiff_mul := fun _ ↦ contMDiffAt_iff.mpr
          ⟨continuous_of_discreteTopology.continuousAt, by
            convert (contDiff_const (c := (0 : Fin 0 → ℂ))).contDiffWithinAt⟩
        contMDiff_inv := fun _ ↦ contMDiffAt_iff.mpr
          ⟨continuous_of_discreteTopology.continuousAt, by
            convert (contDiff_const (c := (0 : Fin 0 → ℂ))).contDiffWithinAt⟩ }
    ¬ ∃ (N : Subgroup (Multiplicative (ℕ → ZMod 2))) (_ : N.Normal)
        (hN : IsComplexLieSubgroup (Fin 0 → ℂ) N),
      N ≤ Subgroup.center (Multiplicative (ℕ → ZMod 2)) ∧
      ConnectedSpace N ∧
      (let _ := hN.quotientChartedSpace
       AlgebraicGeometry.IsSteinManifold
         ((Fin 0 → ℂ) ⧸ hN.modelSubmodule) (Multiplicative (ℕ → ZMod 2) ⧸ N)) := by
  intro _ _ c _ _ _
  rintro ⟨N, _, hN, _, hconn, hStein⟩
  have hN_bot : N = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    have hclop : IsClopen ({(1 : N)} : Set N) := isClopen_discrete _
    have huniv : ({(1 : N)} : Set N) = Set.univ := hclop.eq_univ ⟨1, rfl⟩
    have hmem : (⟨g, hg⟩ : N) ∈ ({(1 : N)} : Set N) := by rw [huniv]; trivial
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)
  have _ : SecondCountableTopology (Multiplicative (ℕ → ZMod 2) ⧸ N) := hStein.secondCountable
  have hdiscQ : DiscreteTopology (Multiplicative (ℕ → ZMod 2) ⧸ N) := by
    rw [discreteTopology_iff_forall_isOpen]
    intro s
    rw [isOpen_coinduced]
    exact isOpen_discrete _
  have hcntQ : Countable (Multiplicative (ℕ → ZMod 2) ⧸ N) := by
    obtain ⟨B, hB_cnt, _, hB_basis⟩ :=
      TopologicalSpace.exists_countable_basis (Multiplicative (ℕ → ZMod 2) ⧸ N)
    have hmemB : ∀ q : Multiplicative (ℕ → ZMod 2) ⧸ N, ({q} : Set _) ∈ B := fun q ↦ by
      obtain ⟨U, hUB, hqU, hUq⟩ := hB_basis.isOpen_iff.mp (isOpen_discrete {q}) q rfl
      have hEq : U = {q} := Set.Subset.antisymm hUq (Set.singleton_subset_iff.mpr hqU)
      exact hEq ▸ hUB
    let _ : Countable B := hB_cnt.to_subtype
    have hinjB : Function.Injective
        (fun q : Multiplicative (ℕ → ZMod 2) ⧸ N ↦ (⟨{q}, hmemB q⟩ : B)) :=
      fun q₁ q₂ h ↦ Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val h)
    exact hinjB.countable
  have hinj : Function.Injective (QuotientGroup.mk' N) := by
    intro a b hab
    have hmem : a⁻¹ * b ∈ N := QuotientGroup.eq.mp hab
    rw [hN_bot, Subgroup.mem_bot] at hmem
    exact inv_mul_eq_one.mp hmem
  have hcntG : Countable (Multiplicative (ℕ → ZMod 2)) := hinj.countable
  have hcntFun : Countable (ℕ → ZMod 2) := hcntG
  have hunc : ¬ Countable (ℕ → ZMod 2) := by
    intro h
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ZMod 2)
    let diag : ℕ → ZMod 2 := fun n ↦ f n n + 1
    obtain ⟨m, hm⟩ := hf diag
    have hval := congrFun hm m
    dsimp only [diag] at hval
    have h1 : (1 : ZMod 2) = 0 := by simpa using hval.symm
    exact one_ne_zero h1
  exact hunc hcntFun

end PaperLib.ComplexLieGroup
