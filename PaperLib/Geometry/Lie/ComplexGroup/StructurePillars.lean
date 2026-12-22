/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.ComplexGroup.MaximalCompactSplitting
public import PaperLib.Geometry.Lie.ComplexGroup.RadicalLinearizer
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import PaperLib.Geometry.Lie.ComplexGroup.CompactSpanClosed
import PaperLib.Geometry.Lie.ComplexGroup.MorimotoAbelian
import PaperLib.Geometry.Lie.ComplexGroup.MorimotoReduction
import PaperLib.Geometry.Lie.ComplexGroup.SolvableIdealComplexification
import PaperLib.Geometry.Lie.ComplexGroup.SolvableLinearizer
import PaperLib.Geometry.Lie.IntegralLeaf.SolvableClosure
import PaperLib.Topology.LocallyCompactGroupLie.MalcevIwasawa
import TauCeti.Geometry.Lie.Covering
import TauCeti.Geometry.Lie.Subgroup.Torus

/-!
# Structure Pillars for Connected Finite-Dimensional Complex Lie Groups

This module provides structural theorems and external literature pillars for connected
finite-dimensional complex analytic Lie groups `[LieGroup 𝓘(ℂ, E) ω G]`:

1. **Unconditional Theorems, Base Cases, and Hypothesis-Sharpness Witnesses**
   (proved strictly under standard Lean axioms with zero megatheorem dependencies):
   * biholomorphic product unit equivalences for subsingleton factors and equal-subgroup quotient
     equivalences; Stein point-separation upper bound into `LieGroup.morimotoSubgroup`; inclusion
     of compact connected commutative subgroups into `LieGroup.complexSpanIntegralSubgroup`;
   * unconditional Morimoto abelian decomposition (`morimoto_abelian_decomposition`, Morimoto 1966,
     Theorem 3.2; Hilgert--Neeb 2012, Corollary 15.3.5, via `MorimotoAbelian`) and unconditional
     closedness and Lie subalgebra identification of `LieGroup.complexSolvableRadical`
     (Hilgert--Neeb 2012, Proposition 16.2.2(i));
   * unconditional base cases on `(ℂˣ)^k`, compact preconnected groups, and `Multiplicative ℂ`,
     plus hypothesis-sharpness witnesses for `[ConnectedSpace G]`, `[ConnectedSpace N]`, and
     the totally-real / `K*`-linearity condition on `GaussianComplexTorus`.
2. **Atomic Published Literature Pillars and `@[megatheorem_corollary]` Consequences**:
   * Morimoto's Stein quotient theorem and Morimoto subgroup connectedness and holomorphic
     constancy, derived as `@[megatheorem_corollary]` theorems from
     `morimoto_holomorphic_reduction` (Morimoto 1965, Theorem 1; Hilgert--Neeb 2012,
     Theorems 15.3.2 & 15.3.4);
   * compact generation of closed solvable subgroups (Hofmann--Neeb 2009);
   * Aristov's radical linearity criterion (Aristov 2019), implying linearizer quotient linearity
     (`hilgert_neeb_quotient_linearizer_isComplexLinear`, Hilgert--Neeb 2012, Lemma 15.2.14);
   * maximal compact existence, connectedness, solvable commutativity, quotient pushforward, and
     closedness of `K*` (Hilgert--Neeb 2012, Corollary 14.5.6, proved as `@[megatheorem_corollary]`
     via `CompactSpanClosed`);
   * the Hochschild--Mostow / Hilgert--Neeb characterization
     (`hilgert_neeb_isComplexLinear_iff_totallyReal_and_semidirect`, Hilgert--Neeb 2012,
     Theorem 16.3.7) with its semidirect and Corollary 16.3.9 corollaries.

## Main definitions

* `PaperLib.ComplexLieGroup.complexLieEquivProdSubsingletonRight`,
  `PaperLib.ComplexLieGroup.complexLieEquivProdSubsingletonLeft`,
  `PaperLib.ComplexLieGroup.complexLieEquivQuotientOfEq`.

## Main results

* `PaperLib.ComplexLieGroup.complexLieEquivProdSubsingletonRight_apply`,
  `PaperLib.ComplexLieGroup.complexLieEquivProdSubsingletonLeft_apply`,
  `PaperLib.ComplexLieGroup.complexLieEquivQuotientOfEq_apply`.
* `PaperLib.ComplexLieGroup.le_morimotoSubgroup_of_forall_mdifferentiable_const_of_isSteinManifold`,
  `PaperLib.ComplexLieGroup.le_complexSpanIntegralSubgroup_of_isCompact_connected_comm`,
  `PaperLib.ComplexLieGroup.morimoto_abelian_decomposition_pi_units`,
  `PaperLib.ComplexLieGroup.isSteinManifold_quotient_morimotoSubgroup_of_compact_preconnected`.
* `PaperLib.ComplexLieGroup.not_isComplexLinearLieGroup_quotient_linearizer_infiniteElemTwoGroup`,
  `PaperLib.ComplexLieGroup.not_exists_isCompact_closure_eq_top_infiniteElemTwoGroup`,
  `PaperLib.ComplexLieGroup.isMaximalCompactSubgroup_bot_multiplicative`,
  `PaperLib.ComplexLieGroup.not_isMaximalCompactSubgroup_bot_gaussianComplexTorus`,
  `PaperLib.ComplexLieGroup.semidirect_bot_top_gaussianComplexTorus_not_isComplexLinear`,
  `PaperLib.ComplexLieGroup.totallyReal_and_semidirect_multiplicative_complex`,
  `PaperLib.ComplexLieGroup.not_totallyReal_top_gaussianComplexTorus`,
  `PaperLib.ComplexLieGroup.complexLinearizer_units_prod_gaussianComplexTorus` and
  `isComplexLinearLieGroup_quotient_linearizer_units_prod_gaussianComplexTorus`
  (unconditional non-degeneracy witness).
* `PaperLib.ComplexLieGroup.morimoto_quotient_isSteinManifold`,
  `PaperLib.ComplexLieGroup.morimoto_connected_and_holomorphic_const`,
  `PaperLib.ComplexLieGroup.morimoto_abelian_decomposition`,
  `PaperLib.ComplexLieGroup.hilgert_neeb_quotient_linearizer_isComplexLinear`,
  `PaperLib.ComplexLieGroup.hofmann_neeb_exists_isCompact_closure_eq_top`,
  `PaperLib.ComplexLieGroup.hilgert_neeb_isComplexLieSubgroup_complexSolvableRadical`,
  `PaperLib.ComplexLieGroup.aristov_isComplexLinear_of_solvableRadical`,
  `PaperLib.ComplexLieGroup.hilgert_neeb_exists_isMaximalCompactSubgroup`,
  `PaperLib.ComplexLieGroup.hilgert_neeb_isMaximalCompactSubgroup_map_quotientMk`,
  `PaperLib.ComplexLieGroup.hilgert_neeb_isComplexLieSubgroup_complexSpanIntegralSubgroup`,
  `PaperLib.ComplexLieGroup.hilgert_neeb_isComplexLinear_iff_totallyReal_and_semidirect`,
  `PaperLib.ComplexLieGroup.hilgert_neeb_exists_semidirect_of_isComplexLinear`,
  `PaperLib.ComplexLieGroup.hilgert_neeb_isComplexLinear_of_semidirect`,
  `PaperLib.ComplexLieGroup.hilgert_neeb_isComplexLinear_of_finite_central_quotient`.
* `PaperLib.ComplexLieGroup.morimotoSubgroup_le_complexLinearizer`,
  `PaperLib.ComplexLieGroup.le_morimotoSubgroup_of_forall_mdifferentiable_const`,
  `PaperLib.ComplexLieGroup.isComplexLinearLieGroup_iff_complexLinearizer_eq_bot`,
  `PaperLib.ComplexLieGroup.isComplexLinearLieGroup_iff_solvableRadical`.

## References

* A. Morimoto, "Non-compact complex Lie groups without non-constant holomorphic functions",
  in *Proc. Conf. Complex Analysis (Minneapolis, 1964)*, Springer, Berlin, 1965, pp. 256--272.
* A. Morimoto, "On the classification of non-compact complex abelian Lie groups",
  *Trans. Amer. Math. Soc.* 123 (1966), 200--228.
* K. H. Hofmann and K.-H. Neeb, "The compact generation of closed subgroups of locally compact
  groups", *J. Group Theory* 12 (2009), 555--559.
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer Monographs in
  Mathematics, Springer, New York, 2012, ISBN 978-0-387-84793-1,
  DOI `10.1007/978-0-387-84794-8`, MR3025417 (Theorem 14.1.3, Lemma 14.3.3(4), Theorem 14.3.11,
  Theorem 14.3.13, Corollary 14.5.6, Lemma 15.2.14, Corollary 15.3.5, Proposition 16.2.2(i),
  Theorem 16.3.7, p. 601, and Corollary 16.3.9, p. 602).
* O. Yu. Aristov, "Holomorphic functions of exponential type on connected complex Lie groups",
  *J. Lie Theory* 29:4 (2019), 1045--1070.
* Oleg Aristov, *The structure of the linearizer of a connected complex Lie group*,
  arXiv:2203.04145 (2022) (CC BY 4.0).
-/

public section

open Filter Function LieGroup Manifold Set Topology TauCeti.Lie
open scoped ContDiff LieGroup Manifold Pointwise Topology

noncomputable section

namespace PaperLib.ComplexLieGroup

/-! ### 1. Standard-axiom equivalences, bounds, base cases, and sharpness counterexamples -/

section StandardAxiomResults

/-- Biholomorphic equivalence `G × G' ≃ G` when the right factor `G'` is a subsingleton group. -/
def complexLieEquivProdSubsingletonRight {E G E' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace G'] [ChartedSpace E' G']
    [Group G'] [Subsingleton G'] :
    ComplexLieEquiv (E × E') (G × G') E G where
  toFun p := p.1
  invFun g := (g, 1)
  left_inv p := Prod.ext rfl (Subsingleton.elim 1 p.2)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  mdifferentiable_toFun := mdifferentiable_fst_prodModel
  mdifferentiable_invFun :=
    mdifferentiable_prodMk_prodModel mdifferentiable_id mdifferentiable_const

@[simp]
theorem complexLieEquivProdSubsingletonRight_apply {E G E' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace G'] [ChartedSpace E' G']
    [Group G'] [Subsingleton G'] (p : G × G') :
    complexLieEquivProdSubsingletonRight (E := E) (E' := E') p = p.1 := by rfl

/-- Biholomorphic equivalence `G' × G ≃ G` when the left factor `G'` is a subsingleton group. -/
def complexLieEquivProdSubsingletonLeft {E' G' E G : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace G'] [ChartedSpace E' G']
    [Group G'] [Subsingleton G']
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G] :
    ComplexLieEquiv (E' × E) (G' × G) E G where
  toFun p := p.2
  invFun g := (1, g)
  left_inv p := Prod.ext (Subsingleton.elim 1 p.1) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  mdifferentiable_toFun := mdifferentiable_snd_prodModel
  mdifferentiable_invFun :=
    mdifferentiable_prodMk_prodModel mdifferentiable_const mdifferentiable_id

@[simp]
theorem complexLieEquivProdSubsingletonLeft_apply {E' G' E G : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace G'] [ChartedSpace E' G']
    [Group G'] [Subsingleton G']
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    (p : G' × G) :
    complexLieEquivProdSubsingletonLeft (E' := E') (E := E) p = p.2 := by rfl

/-- Canonical biholomorphic equivalence `G ⧸ H₁ ≃ G ⧸ H₂` associated with an equality
`H₁ = H₂` of normal closed complex Lie subgroups. -/
def complexLieEquivQuotientOfEq {E G : Type*}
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

/-- Evaluation of `complexLieEquivQuotientOfEq` on a coset `QuotientGroup.mk g`. -/
@[simp]
theorem complexLieEquivQuotientOfEq_apply {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {H₁ H₂ : Subgroup G} [H₁.Normal] [H₂.Normal]
    (h₁ : IsComplexLieSubgroup E H₁) (h₂ : IsComplexLieSubgroup E H₂) (heq : H₁ = H₂)
    (g : G) :
    complexLieEquivQuotientOfEq h₁ h₂ heq (QuotientGroup.mk g) = QuotientGroup.mk g := by
  rfl

/-- When `G ⧸ morimotoSubgroup E G` is a Stein manifold, every closed complex Lie subgroup
`H ≤ G` on which all global holomorphic functions are constant is contained in
`morimotoSubgroup E G`. -/
theorem le_morimotoSubgroup_of_forall_mdifferentiable_const_of_isSteinManifold {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    (hStein : let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
      let _ := hM.quotientChartedSpace
      AlgebraicGeometry.IsSteinManifold (E ⧸ hM.modelSubmodule) (G ⧸ morimotoSubgroup E G))
    {H : Subgroup G} (hH : IsComplexLieSubgroup E H)
    (hconst : let _ := hH.chartedSpace
      ∀ f : H → ℂ, MDifferentiable 𝓘(ℂ, hH.modelSubmodule) 𝓘(ℂ, ℂ) f →
        ∀ x : H, f x = f 1) :
    H ≤ morimotoSubgroup E G := by
  let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
  let _ := hM.quotientChartedSpace; let _ := hH.chartedSpace
  intro g hg; rw [← QuotientGroup.eq_one_iff]; by_contra hne
  obtain ⟨f, hf, hfg⟩ := hStein.separatesPoints hne
  have hf_holo : MDifferentiable 𝓘(ℂ, hH.modelSubmodule) 𝓘(ℂ, ℂ)
      (fun x : H ↦ f (QuotientGroup.mk' (morimotoSubgroup E G) x.val)) :=
    (AlgebraicGeometry.mem_globalHolomorphicFunctions_iff.mp hf).comp
      (hM.mdifferentiable_quotientMk.comp hH.mdifferentiable_subtypeVal)
  exact hfg (hconst _ hf_holo ⟨g, hg⟩)

private lemma of_complexLieGroup_realCtx {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G] {P : Prop}
    (h : [LieGroup 𝓘(ℝ, E) ∞ G] → [FiniteDimensional ℝ E] → [T2Space G] →
      [BoundarylessManifold 𝓘(ℝ, E) G] → [LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G] → P) : P :=
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  h

private lemma le_complexSpanIntegralSubgroup_of_isClosed_connected {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {K : Subgroup G} (hK : IsClosed (K : Set G)) [ConnectedSpace K] :
    K ≤ complexSpanIntegralSubgroup E G K := by
  refine of_complexLieGroup_realCtx (E := E) (G := G) ?_; intros
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, E)) hK
  let _ := d.chartedSpace; let _ := d.lieGroup
  have hle : ⊤ ≤ (complexSpanIntegralSubgroup E G K).comap d.subtypeVal.toMonoidHom := by
    rw [← TauCeti.closure_range_lieExp_eq_top
      (I := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K).toSubmodule)) (G := K),
      Subgroup.closure_le]
    rintro _ ⟨Y, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    change d.subtypeVal (lieExp Y) ∈ complexSpanIntegralSubgroup E G K
    rw [map_lieExp d.subtypeVal Y, ← d.lieMapSubtypeVal_apply]
    let r := realificationDerivationEquiv (E := E) (G := G)
    rw [show lieExp (I := 𝓘(ℝ, E)) (d.lieMapSubtypeVal Y) =
      complexLieExp (E := E) (G := G) (r.symm (d.lieMapSubtypeVal Y)) by
      rw [complexLieExp_def, r.apply_symm_apply]]
    exact complexLieExp_mem_complexSpanIntegralSubgroup
      (mem_complexSpanLieSubalgebra_of_mem_real
        (d.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup Y))
  intro g hg; have hg' := hle (Subgroup.mem_top ⟨g, hg⟩); rw [Subgroup.mem_comap] at hg'
  change d.subtypeVal ⟨g, hg⟩ ∈ complexSpanIntegralSubgroup E G K at hg'
  rwa [d.subtypeVal_apply] at hg'

/-- Every compact connected commutative subgroup `K ≤ G` of a finite-dimensional complex Lie group
is contained in its complex-span integral subgroup `complexSpanIntegralSubgroup E G K`. -/
theorem le_complexSpanIntegralSubgroup_of_isCompact_connected_comm {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {K : Subgroup G} (hK : IsCompact (K : Set G)) [ConnectedSpace K] [IsMulCommutative K] :
    K ≤ complexSpanIntegralSubgroup E G K := by
  refine of_complexLieGroup_realCtx (E := E) (G := G) ?_; intros
  have hT : TauCeti.Lie.IsTorus K :=
    ⟨hK, isConnected_iff_connectedSpace.mpr inferInstance, inferInstance⟩
  intro x (hx : x ∈ (K : Set G))
  rw [← hT.image_lieExp_lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E))] at hx
  rcases hx with ⟨D, hD, rfl⟩
  let r := realificationDerivationEquiv (E := E) (G := G)
  rw [show lieExp (I := 𝓘(ℝ, E)) D = complexLieExp (E := E) (G := G) (r.symm D) by
    rw [complexLieExp_def, r.apply_symm_apply]]
  exact complexLieExp_mem_complexSpanIntegralSubgroup (mem_complexSpanLieSubalgebra_of_mem_real hD)

/-- Unconditional base case of Morimoto's abelian decomposition on complex algebraic tori
`(Fin k → ℂˣ)` proved under standard Lean axioms (`m = 0`). -/
theorem morimoto_abelian_decomposition_pi_units (k : ℕ) :
    let hM := isComplexLieSubgroup_morimotoSubgroup (E := Fin k → ℂ) (G := Fin k → ℂˣ)
    let _ := hM.chartedSpace
    ∃ (k' m' : ℕ), Nonempty
      (ComplexLieEquiv (Fin k → ℂ) (Fin k → ℂˣ)
        ((hM.modelSubmodule × (Fin k' → ℂ)) × (Fin m' → ℂ))
        ((morimotoSubgroup (Fin k → ℂ) (Fin k → ℂˣ) × (Fin k' → ℂˣ)) ×
          Multiplicative (Fin m' → ℂ))) := by
  let _ : AlgebraicGeometry.IsSteinManifold (Fin k → ℂ) (Fin k → ℂˣ) :=
    AlgebraicGeometry.isSteinManifold_pi_units_complex k
  let hM := isComplexLieSubgroup_morimotoSubgroup (E := Fin k → ℂ) (G := Fin k → ℂˣ)
  let _ := hM.chartedSpace
  have hbot : morimotoSubgroup (Fin k → ℂ) (Fin k → ℂˣ) = ⊥ :=
    morimotoSubgroup_eq_bot_of_isSteinManifold (Fin k → ℂ) (Fin k → ℂˣ)
  let _ : Subsingleton (morimotoSubgroup (Fin k → ℂ) (Fin k → ℂˣ)) :=
    ⟨fun x y ↦ Subtype.ext <| by
      have hx : x.val ∈ (⊥ : Subgroup (Fin k → ℂˣ)) := hbot ▸ x.property
      have hy : y.val ∈ (⊥ : Subgroup (Fin k → ℂˣ)) := hbot ▸ y.property
      rw [Subgroup.mem_bot] at hx hy; exact hx.trans hy.symm⟩
  refine ⟨k, 0, ⟨(complexLieEquivProdSubsingletonLeft
    (E' := hM.modelSubmodule) (G' := morimotoSubgroup (Fin k → ℂ) (Fin k → ℂˣ))
    (E := Fin k → ℂ) (G := Fin k → ℂˣ)).symm.trans
    (complexLieEquivProdSubsingletonRight
      (E := hM.modelSubmodule × (Fin k → ℂ))
      (G := morimotoSubgroup (Fin k → ℂ) (Fin k → ℂˣ) × (Fin k → ℂˣ))
      (E' := Fin 0 → ℂ) (G' := Multiplicative (Fin 0 → ℂ))).symm⟩⟩

/-- Unconditional base case of Morimoto's Stein quotient theorem on compact preconnected complex Lie
groups proved under standard Lean axioms (`morimotoSubgroup = ⊤`, so the quotient is a
subsingleton Stein manifold). -/
theorem isSteinManifold_quotient_morimotoSubgroup_of_compact_preconnected {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [CompactSpace G] [PreconnectedSpace G] :
    let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
    let _ := hM.quotientChartedSpace
    AlgebraicGeometry.IsSteinManifold (E ⧸ hM.modelSubmodule) (G ⧸ morimotoSubgroup E G) := by
  let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
  let _ := hM.quotientChartedSpace
  have htop : morimotoSubgroup E G = ⊤ := morimotoSubgroup_eq_top_of_compact_preconnected
  let _ : Subsingleton (G ⧸ morimotoSubgroup E G) := ⟨fun q₁ q₂ ↦ by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective _ q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective _ q₂
    exact QuotientGroup.eq.mpr (htop.symm ▸ Subgroup.mem_top _)⟩
  let _ : AlgebraicGeometry.IsSteinManifold (Fin 0 → ℂ) (Fin 0 → ℂˣ) :=
    AlgebraicGeometry.isSteinManifold_pi_units_complex 0
  exact AlgebraicGeometry.isSteinManifold_of_complexLieEquiv
    (complexLieEquivOfSubsingleton (E := E ⧸ hM.modelSubmodule) (G := G ⧸ morimotoSubgroup E G)
      (E' := Fin 0 → ℂ) (G' := Fin 0 → ℂˣ))

/-- Hypothesis-sharpness witness for `[ConnectedSpace G]` in linearizer quotient linearity: on the
disconnected `0`-dimensional complex Lie group `InfiniteElemTwoGroup`, the quotient by its complex
linearizer is not complex-linear. -/
theorem not_isComplexLinearLieGroup_quotient_linearizer_infiniteElemTwoGroup :
    let hL := isComplexLieSubgroup_complexLinearizer
      (E := Fin 0 → ℂ) (G := InfiniteElemTwoGroup)
    let _ := hL.quotientChartedSpace
    ¬ IsComplexLinearLieGroup ((Fin 0 → ℂ) ⧸ hL.modelSubmodule)
        (InfiniteElemTwoGroup ⧸ complexLinearizer (Fin 0 → ℂ) InfiniteElemTwoGroup) := by
  let hL := isComplexLieSubgroup_complexLinearizer (E := Fin 0 → ℂ) (G := InfiniteElemTwoGroup)
  let _ := hL.quotientChartedSpace
  let hbot := isComplexLieSubgroup_bot (E := Fin 0 → ℂ) (G := InfiniteElemTwoGroup)
  let _ := hbot.quotientChartedSpace; dsimp only
  let e : ComplexLieEquiv ((Fin 0 → ℂ) ⧸ hL.modelSubmodule)
      (InfiniteElemTwoGroup ⧸ complexLinearizer (Fin 0 → ℂ) InfiniteElemTwoGroup)
      (Fin 0 → ℂ) InfiniteElemTwoGroup :=
    (complexLieEquivQuotientOfEq hL hbot complexLinearizer_infiniteElemTwoGroup).trans
      (complexLieEquivQuotientBot (E := Fin 0 → ℂ) (G := InfiniteElemTwoGroup))
  exact fun hlin ↦
    not_isComplexLinearLieGroup_infiniteElemTwoGroup (e.isComplexLinearLieGroup_iff.mp hlin)

/-- Hypothesis-sharpness witness for `[ConnectedSpace G]` in Hofmann--Neeb compact generation: on
the disconnected locally compact Hausdorff group `InfiniteElemTwoGroup`, the closed abelian
subgroup `⊤` is not compactly generated. -/
theorem not_exists_isCompact_closure_eq_top_infiniteElemTwoGroup :
    IsClosed ((⊤ : Subgroup InfiniteElemTwoGroup) : Set InfiniteElemTwoGroup) ∧
      Group.IsSolvable (⊤ : Subgroup InfiniteElemTwoGroup) ∧
      ¬ ∃ K : Set (⊤ : Subgroup InfiniteElemTwoGroup),
        IsCompact K ∧ Subgroup.closure K = ⊤ := by
  refine ⟨isClosed_univ, inferInstance, ?_⟩
  rintro ⟨K, hK, hgen⟩
  obtain ⟨S, hS, hS_fin⟩ := Group.fg_iff.mp (Subgroup.fg_of_discrete_compactlyGenerated hK hgen)
  let T := (⊤ : Subgroup InfiniteElemTwoGroup)
  let eTop : T ≃* InfiniteElemTwoGroup := Subgroup.topEquiv
  let spanSub : Submodule (ZMod 2) (ℕ →₀ ZMod 2) :=
    Submodule.span (ZMod 2) ((fun x : T ↦ Multiplicative.toAdd (eTop x)) '' S)
  have htop_le : (⊤ : Submodule (ZMod 2) (ℕ →₀ ZMod 2)) ≤ spanSub := fun v _ ↦
    Subgroup.closure_induction (p := fun y _ ↦ Multiplicative.toAdd (eTop y) ∈ spanSub)
      (fun y hy ↦ Submodule.subset_span ⟨y, hy, rfl⟩) (by simp [spanSub.zero_mem])
      (fun a b _ _ ha hb ↦ by rw [map_mul, toAdd_mul]; exact spanSub.add_mem ha hb)
      (fun a _ ha ↦ by rw [map_inv, toAdd_inv]; exact spanSub.neg_mem ha)
      (hS ▸ Subgroup.mem_top (eTop.symm (Multiplicative.ofAdd v)))
  have hfin_span : _root_.Finite spanSub := by
    let _ : Fintype S := hS_fin.fintype; have _ : Fintype (ZMod 2) := inferInstance
    let comb : (S → ZMod 2) → (ℕ →₀ ZMod 2) :=
      fun c ↦ ∑ s : S, c s • Multiplicative.toAdd (eTop s.val)
    refine Finite.Set.subset (Set.range comb) fun w hw ↦
      Submodule.span_induction (p := fun u _ ↦ u ∈ Set.range comb) ?_ ⟨0, by simp [comb]⟩
        (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
          rw [← h₁, ← h₂]; simp [comb, add_smul, Finset.sum_add_distrib]⟩)
        (fun r _ _ ⟨c, h⟩ ↦ ⟨r • c, by rw [← h]; simp [comb, mul_smul, Finset.smul_sum]⟩) hw
    rintro _ ⟨s, hs, rfl⟩; classical
    refine ⟨fun t ↦ if t = ⟨s, hs⟩ then 1 else 0, ?_⟩
    simp only [comb]; rw [Finset.sum_eq_single ⟨s, hs⟩]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have _ : _root_.Finite ℕ :=
    Finite.of_injective (fun k ↦ (⟨Finsupp.single k 1, htop_le Submodule.mem_top⟩ : spanSub))
      fun k₁ k₂ hk ↦ by
        by_contra hne
        have hval := Finsupp.ext_iff.mp (congrArg Subtype.val hk) k₁
        simp only [Finsupp.single_eq_same, Finsupp.single_apply, hne, ↓reduceIte] at hval
        exact one_ne_zero hval
  exact not_finite ℕ

/-- In `Multiplicative E` over a real normed space `E`, `⊥` is the unique maximal compact
subgroup. -/
theorem isMaximalCompactSubgroup_bot_multiplicative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Maximal (fun L : Subgroup (Multiplicative E) ↦ IsCompact (L : Set (Multiplicative E))) ⊥ :=
  ⟨by simp, fun _ hL _ ↦ (eq_bot_of_isCompact_multiplicative hL).le⟩

/-- Hypothesis-sharpness witness for `[ConnectedSpace N]` in maximal-compact quotient pushforward:
in the compact connected group `GaussianComplexTorus = ℂ / ℤ[i]`, `⊥` is the quotient image of
the maximal compact subgroup `⊥ ≤ Multiplicative ℂ` modulo the disconnected discrete lattice
`ℤ[i]`, yet `⊥` is not maximal compact in `GaussianComplexTorus`. -/
theorem not_isMaximalCompactSubgroup_bot_gaussianComplexTorus :
    ¬ Maximal (fun L : Subgroup GaussianComplexTorus ↦
      IsCompact (L : Set GaussianComplexTorus)) ⊥ := fun hmax ↦
  bot_ne_top (le_antisymm bot_le (hmax.2 (by simpa using isCompact_univ) bot_le))

/-- Hypothesis-sharpness witness for `IsComplexLinearLieGroup` on `K*` in Hilgert--Neeb's semidirect
characterization: on `GaussianComplexTorus`, taking `B = ⊥` and `K = ⊤` yields a normal simply
connected solvable closed complex Lie subgroup `B` and a maximal compact subgroup `K` satisfying
`B * K* = ⊤` and `B ⊓ K* = ⊥`, yet `GaussianComplexTorus` is not complex-linear. -/
theorem semidirect_bot_top_gaussianComplexTorus_not_isComplexLinear :
    let B : Subgroup GaussianComplexTorus := ⊥
    let K : Subgroup GaussianComplexTorus := ⊤
    let hB := isComplexLieSubgroup_bot (E := ℂ) (G := GaussianComplexTorus)
    Maximal (fun L : Subgroup GaussianComplexTorus ↦ IsCompact (L : Set GaussianComplexTorus)) K ∧
      SimplyConnectedSpace B ∧
      LieAlgebra.IsSolvable (complexLieSubalgebra ℂ B hB) ∧
      (∀ g : GaussianComplexTorus, ∃ b ∈ B,
        ∃ l ∈ complexSpanIntegralSubgroup ℂ GaussianComplexTorus K, g = b * l) ∧
      B ⊓ complexSpanIntegralSubgroup ℂ GaussianComplexTorus K = ⊥ ∧
      ¬ IsComplexLinearLieGroup ℂ GaussianComplexTorus := by
  let B : Subgroup GaussianComplexTorus := ⊥; let K : Subgroup GaussianComplexTorus := ⊤
  let hB := isComplexLieSubgroup_bot (E := ℂ) (G := GaussianComplexTorus)
  have hK_max : Maximal (fun L : Subgroup GaussianComplexTorus ↦
      IsCompact (L : Set GaussianComplexTorus)) K :=
    ⟨by simpa [K] using isCompact_univ, fun _ _ _ ↦ le_top⟩
  let _ : ConnectedSpace K := isConnected_iff_connectedSpace.mp
    (by simpa [K] using isConnected_univ (α := GaussianComplexTorus))
  have hKstar_top : complexSpanIntegralSubgroup ℂ GaussianComplexTorus K = ⊤ :=
    top_unique (le_complexSpanIntegralSubgroup_of_isCompact_connected_comm hK_max.prop)
  have _ : LieAlgebra.IsSolvable (complexLieSubalgebra ℂ B hB) :=
    isSolvable_complexLieSubalgebra_of_isMulCommutative hB
  refine ⟨hK_max, inferInstance, inferInstance, fun g ↦ ⟨1, Subgroup.one_mem B, g,
    hKstar_top.symm ▸ Subgroup.mem_top g, (one_mul g).symm⟩, bot_inf_eq _,
    not_isComplexLinearLieGroup_gaussianComplexTorus⟩

private lemma eq_zero_of_complexLieExp_smul_eq_one {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {X : GroupLieAlgebra 𝓘(ℂ, E) G}
    (h : ∀ z : ℂ, complexLieExp (E := E) (G := G) (z • X) = 1) : X = 0 := by
  have hder := congrArg (fun f : ℂ → G ↦
    tangentSpaceCast 𝓘(ℂ, E) (f 0) 1
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℂ) (0 : ℂ)).symm (1 : ℂ)))) (funext h)
  rw [mfderiv_complexLieExp_smul_zero, mfderiv_const, zero_apply, map_zero] at hder
  exact hder

private lemma mdifferentiable_complexLieExp_smul {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E)
      (fun z : ℂ ↦ complexLieExp (E := E) (G := G) (z • X)) := by
  let v : E := tangentSpaceCastModel 𝓘(ℂ, E) (1 : G) X
  rw [show (fun z : ℂ ↦ complexLieExp (E := E) (G := G) (z • X)) =
    (fun u : E ↦ complexLieExp (E := E) (G := G)
      ((tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm u)) ∘ (fun w : ℂ ↦ w • v) from
    funext fun w ↦ by simp [v, map_smul]]
  exact mdifferentiable_complexLieExp.comp
    ((ContinuousLinearMap.id ℂ ℂ).differentiable.smul_const v).mdifferentiable

/-- Unconditional base-case witness for Hilgert--Neeb Theorem 16.3.7 on `Multiplicative ℂ` with
maximal compact subgroup `K = ⊥` and `B = ⊤`: `Multiplicative ℂ` is complex-linear, `K = ⊥`
has no nontrivial complex one-parameter subgroup, and `Multiplicative ℂ = ⊤ * ⊥*` with
`⊤ ⊓ ⊥* = ⊥`. -/
theorem totallyReal_and_semidirect_multiplicative_complex :
    let K : Subgroup (Multiplicative ℂ) := ⊥
    Maximal (fun L : Subgroup (Multiplicative ℂ) ↦ IsCompact (L : Set (Multiplicative ℂ))) K ∧
      IsComplexLinearLieGroup ℂ (Multiplicative ℂ) ∧
      (∀ X : GroupLieAlgebra 𝓘(ℂ, ℂ) (Multiplicative ℂ),
        (∀ z : ℂ, complexLieExp (E := ℂ) (G := Multiplicative ℂ) (z • X) ∈ K) →
          X = 0) ∧
      ∃ (B : Subgroup (Multiplicative ℂ)) (_ : B.Normal) (hB : IsComplexLieSubgroup ℂ B),
        SimplyConnectedSpace B ∧
          LieAlgebra.IsSolvable (complexLieSubalgebra ℂ B hB) ∧
          (∀ g : Multiplicative ℂ, ∃ b ∈ B,
            ∃ l ∈ complexSpanIntegralSubgroup ℂ (Multiplicative ℂ) K, g = b * l) ∧
          B ⊓ complexSpanIntegralSubgroup ℂ (Multiplicative ℂ) K = ⊥ := by
  let K : Subgroup (Multiplicative ℂ) := ⊥
  let _ : LieGroup 𝓘(ℝ, ℂ) ∞ (Multiplicative ℂ) := lieGroup_real_infty
  let _ : BoundarylessManifold 𝓘(ℝ, ℂ) (Multiplicative ℂ) :=
    ContMDiffMul.boundarylessManifold
  let _ : LieGroup 𝓘(ℂ, ℂ) (minSmoothness ℂ 3) (Multiplicative ℂ) :=
    LieGroup.of_le le_top
  have hKstar_bot : complexSpanIntegralSubgroup ℂ (Multiplicative ℂ) K = ⊥ := by
    rw [eq_bot_iff, complexSpanIntegralSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨X, hX, rfl⟩
    have hspan : (complexSpanLieSubalgebra ℂ (Multiplicative ℂ) K).toSubmodule = ⊥ := by
      rw [complexSpanLieSubalgebra_toSubmodule, eq_bot_iff, Submodule.span_le]
      rintro _ ⟨D, hD, rfl⟩
      have hD0 : D = 0 := oneParameterSubgroup_injective (I := 𝓘(ℝ, ℂ)) <| by
        ext t; obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective t
        have hu := lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup
          (I := 𝓘(ℝ, ℂ)) (K := K) (by simp [K]) hD u
        simp only [K, Subgroup.mem_bot] at hu; simp [oneParameterSubgroup_apply, hu]
      simp [hD0]
    have hX0 : X = 0 := by simpa using (show X ∈ (⊥ : Submodule ℂ _) from hspan ▸ hX)
    simp [hX0]
  let B : Subgroup (Multiplicative ℂ) := ⊤
  let hB : IsComplexLieSubgroup ℂ B := isComplexLieSubgroup_top
  let _ : SimplyConnectedSpace ℂ := SimplyConnectedSpace.ofContractible ℂ
  let eB : B ≃ₜ ℂ :=
    { toFun := fun x ↦ Multiplicative.toAdd x.val
      invFun := fun z ↦ ⟨Multiplicative.ofAdd z, Subgroup.mem_top _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_id.subtype_mk _ }
  refine ⟨isMaximalCompactSubgroup_bot_multiplicative,
    isComplexLinearLieGroup_multiplicative_complex,
    fun X hX ↦ eq_zero_of_complexLieExp_smul_eq_one fun z ↦ Subgroup.mem_bot.mp (hX z),
    B, inferInstance, hB, eB.toHomotopyEquiv.simplyConnectedSpace,
    isSolvable_complexLieSubalgebra_of_isMulCommutative hB,
    fun g ↦ ⟨g, Subgroup.mem_top g, 1, Subgroup.one_mem _, (mul_one g).symm⟩,
    by rw [hKstar_bot, inf_bot_eq]⟩

/-- Hypothesis-sharpness witness for the totally-real condition in Hilgert--Neeb Theorem 16.3.7:
on `GaussianComplexTorus` with maximal compact subgroup `K = ⊤`, there exists a nonzero tangent
vector `X ≠ 0` whose entire complex one-parameter subgroup lies in `K`. -/
theorem not_totallyReal_top_gaussianComplexTorus :
    ∃ X : GroupLieAlgebra 𝓘(ℂ, ℂ) GaussianComplexTorus,
      X ≠ 0 ∧
        ∀ z : ℂ, complexLieExp (E := ℂ) (G := GaussianComplexTorus) (z • X) ∈
          (⊤ : Subgroup GaussianComplexTorus) := by
  let X : GroupLieAlgebra 𝓘(ℂ, ℂ) GaussianComplexTorus :=
    (tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : GaussianComplexTorus)).symm (1 : ℂ)
  refine ⟨X, fun h0 ↦ ?_, fun _ ↦ Subgroup.mem_top _⟩
  have h1 := congrArg (tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : GaussianComplexTorus)) h0
  simp [X] at h1

end StandardAxiomResults

/-! ### 2. Morimoto's Stein quotient and abelian decomposition pillars -/

/-- **Morimoto's Stein quotient theorem** (A. Morimoto, "Non-compact complex Lie groups without
non-constant holomorphic functions", in *Proc. Conf. Complex Analysis (Minneapolis, 1964)*,
Springer, Berlin, 1965, pp. 256--272, Theorem 1): for every connected finite-dimensional complex
analytic Lie group `G`, the quotient `G ⧸ morimotoSubgroup E G` is a Stein manifold. -/
@[megatheorem_corollary]
theorem morimoto_quotient_isSteinManifold {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] :
    let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
    let _ := hM.quotientChartedSpace
    AlgebraicGeometry.IsSteinManifold (E ⧸ hM.modelSubmodule) (G ⧸ morimotoSubgroup E G) :=
  (morimoto_quotient_and_const_of_holomorphic_reduction
    (morimoto_holomorphic_reduction (E := E) (G := G))).1

/-- **Connectedness and holomorphic constancy of the Morimoto subgroup** (A. Morimoto, "Non-compact
complex Lie groups without non-constant holomorphic functions", in *Proc. Conf. Complex Analysis
(Minneapolis, 1964)*, Springer, Berlin, 1965, pp. 256--272, Theorem 1 and Lemma 4): for every
connected finite-dimensional complex analytic Lie group `G`, `morimotoSubgroup E G` is connected
and every global holomorphic function `f : morimotoSubgroup E G → ℂ` is constant. -/
@[megatheorem_corollary]
theorem morimoto_connected_and_holomorphic_const {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] :
    let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
    let _ := hM.chartedSpace
    ConnectedSpace (morimotoSubgroup E G) ∧
      ∀ (f : morimotoSubgroup E G → ℂ),
        MDifferentiable 𝓘(ℂ, hM.modelSubmodule) 𝓘(ℂ, ℂ) f →
        ∀ x : morimotoSubgroup E G, f x = f 1 :=
  (morimoto_quotient_and_const_of_holomorphic_reduction
    (morimoto_holomorphic_reduction (E := E) (G := G))).2.1

/-- **Morimoto's classification of connected commutative complex Lie groups** (A. Morimoto, "On the
classification of non-compact complex abelian Lie groups", *Trans. Amer. Math. Soc.* 123 (1966),
200--228, Theorem 3.2; J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer,
2012, Corollary 15.3.5): every connected commutative finite-dimensional complex analytic Lie group
`A` is biholomorphically isomorphic to `(M(A) × (ℂˣ)^k) × ℂ^m` for some `k, m : ℕ`.
Proved unconditionally under standard Lean axioms via
`morimoto_abelian_decomposition_unconditional`. -/
theorem morimoto_abelian_decomposition {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace A] [ChartedSpace E A] [Group A] [LieGroup 𝓘(ℂ, E) ω A]
    [ConnectedSpace A] [IsMulCommutative A] :
    let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := A)
    let _ := hM.chartedSpace
    ∃ (k m : ℕ), Nonempty
      (ComplexLieEquiv E A
        ((hM.modelSubmodule × (Fin k → ℂ)) × (Fin m → ℂ))
        ((morimotoSubgroup E A × (Fin k → ℂˣ)) × Multiplicative (Fin m → ℂ))) :=
  morimoto_abelian_decomposition_unconditional (E := E) (A := A)

/-- For any connected finite-dimensional complex Lie group `G`, `morimotoSubgroup E G` is contained
in `complexLinearizer E G`. -/
@[megatheorem_corollary]
theorem morimotoSubgroup_le_complexLinearizer {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] :
    morimotoSubgroup E G ≤ complexLinearizer E G := by
  let hM := isComplexLieSubgroup_morimotoSubgroup (E := E) (G := G)
  let _ := hM.chartedSpace
  obtain ⟨_, hconst⟩ := morimoto_connected_and_holomorphic_const (E := E) (G := G)
  intro g hg
  rw [mem_complexLinearizer_iff]
  intro n ρ hρ
  refine Units.ext <| ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
  let evalL : ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.apply ℂ (Fin n → ℂ) v)
  have hf : MDifferentiable 𝓘(ℂ, hM.modelSubmodule) 𝓘(ℂ, ℂ)
      (fun x : morimotoSubgroup E G ↦ evalL (ρ x.val : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) :=
    evalL.differentiable.mdifferentiable.comp (hρ.comp hM.mdifferentiable_subtypeVal)
  simpa [evalL] using hconst _ hf ⟨g, hg⟩

/-- On any connected finite-dimensional complex Lie group `G`, every closed complex Lie subgroup
`H ≤ G` on which all global holomorphic functions are constant satisfies `H ≤ morimotoSubgroup E G`.
-/
@[megatheorem_corollary]
theorem le_morimotoSubgroup_of_forall_mdifferentiable_const {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] {H : Subgroup G} (hH : IsComplexLieSubgroup E H)
    (hconst : let _ := hH.chartedSpace
      ∀ f : H → ℂ, MDifferentiable 𝓘(ℂ, hH.modelSubmodule) 𝓘(ℂ, ℂ) f → ∀ x : H, f x = f 1) :
    H ≤ morimotoSubgroup E G :=
  le_morimotoSubgroup_of_forall_mdifferentiable_const_of_isSteinManifold
    (morimoto_quotient_isSteinManifold (E := E) (G := G)) hH hconst

/-! ### 3. Hofmann--Neeb compact generation -/

/-- **Hofmann--Neeb compact generation of closed solvable subgroups** (K. H. Hofmann and
K.-H. Neeb, "The compact generation of closed subgroups of locally compact groups", *J. Group
Theory* 12 (2009), 555--559, Theorem 1.2 and Corollary 1.3): every closed solvable subgroup `H` of
a connected locally compact Hausdorff topological group `G` admits a compact subset `K ⊆ H`
generating `H`. -/
megatheorem hofmann_neeb_exists_isCompact_closure_eq_top {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [ConnectedSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G)) [Group.IsSolvable H] :
    ∃ K : Set H, IsCompact K ∧ Subgroup.closure K = ⊤

/-! ### 4. Solvable radical closedness and Aristov's radical linearity criterion -/

/-- **Closedness and Lie algebra of the complex solvable radical** (J. Hilgert and K.-H. Neeb,
*Structure and Geometry of Lie Groups*, Springer, 2012, Proposition 16.2.2(i), p. 591): for every
connected finite-dimensional complex analytic Lie group `G`, `complexSolvableRadical E G` is a
closed complex Lie subgroup whose complex Lie subalgebra equals
`(LieAlgebra.radical ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)).toLieSubalgebra`. -/
theorem hilgert_neeb_isComplexLieSubgroup_complexSolvableRadical {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] :
    ∃ hR : IsComplexLieSubgroup E (complexSolvableRadical E G),
      complexLieSubalgebra E (complexSolvableRadical E G) hR =
        (LieAlgebra.radical ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)).toLieSubalgebra := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω
  refine of_complexLieGroup_realCtx (E := E) (G := G) ?_; intros
  let rC : LieIdeal ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) :=
    LieAlgebra.radical ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)
  let H0 : Subgroup G := complexIntegralSubgroup E G rC.toLieSubalgebra
  let M0 : Subgroup G := H0.topologicalClosure
  have _ : H0.Normal := normal_complexIntegralSubgroup_of_lieIdeal rC
  have _ : M0.Normal := Subgroup.is_normal_topologicalClosure H0
  have hM0_closed : IsClosed (M0 : Set G) := Subgroup.isClosed_topologicalClosure H0
  have _ : ConnectedSpace H0 := connectedSpace_complexIntegralSubgroup _
  have hM0_conn : IsPreconnected (M0 : Set G) := by
    rw [Subgroup.topologicalClosure_coe]
    exact (isPreconnected_iff_preconnectedSpace.mpr inferInstance).closure
  let _ : IsNoetherian ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) := inferInstanceAs (IsNoetherian ℂ E)
  have _ : LieAlgebra.IsSolvable rC :=
    LieAlgebra.radicalIsSolvable ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)
  have _ : Group.IsSolvable M0 := isSolvable_topologicalClosure_complexIntegralSubgroup rC
  obtain ⟨R, hR_norm, hR_closed, hR_conn, hR_solv, hM0_le_R, _⟩ :=
    exists_maximal_isPreconnected_isClosed_normal_isSolvable (I := 𝓘(ℝ, E)) hM0_closed hM0_conn
  let _ : R.Normal := hR_norm; let _ : Group.IsSolvable R := hR_solv
  let 𝔩R := lieIdealOfNormalSubgroup (I := 𝓘(ℝ, E)) R hR_closed
  let eR := realificationDerivationLieEquiv (E := E) (G := G)
  let addEq := RestrictScalars.addEquiv ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)
  let J_R : LieIdeal ℝ (RestrictScalars ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) :=
    𝔩R.comap eR.toLieHom
  let eJR : J_R ≃ₗ⁅ℝ⁆ 𝔩R :=
    { toFun := fun x ↦ ⟨eR x.val, x.property⟩
      invFun := fun y ↦ ⟨eR.symm y.val, by change eR (eR.symm y.val) ∈ 𝔩R; simp [y.property]⟩
      left_inv := fun x ↦ Subtype.ext (eR.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (eR.apply_symm_apply y.val)
      map_add' := fun x y ↦ Subtype.ext (eR.map_add x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (eR.map_smul r x.val)
      map_lie' := fun {x y} ↦ Subtype.ext (eR.map_lie x.val y.val) }
  have _ : LieAlgebra.IsSolvable 𝔩R :=
    isSolvable_lieIdealOfNormalSubgroup (I := 𝓘(ℝ, E)) R hR_closed
  have _ : LieAlgebra.IsSolvable J_R :=
    (LieAlgebra.solvable_iff_equiv_solvable eJR).mpr inferInstance
  let J_C : LieIdeal ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) := LieAlgebra.complexSpanIdealOfReal J_R
  have _ : LieAlgebra.IsSolvable J_C := LieAlgebra.isSolvable_complexSpanIdealOfReal J_R
  have hJC_le_rC : J_C ≤ rC :=
    (LieAlgebra.LieIdeal.solvable_iff_le_radical ℂ _ J_C).mp inferInstance
  have hiff_rad (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
      X ∈ rC ↔ ∀ t : ℝ, complexLieExp (E := E) (G := G) (t • X) ∈ R := by
    refine ⟨fun hX t ↦ hM0_le_R (Subgroup.le_topologicalClosure H0 (by
      simpa [Complex.real_smul] using complexLieExp_mem_complexIntegralSubgroup
        (h := rC.toLieSubalgebra) (rC.toLieSubalgebra.smul_mem (t : ℂ) hX))), fun ht ↦ ?_⟩
    have hreal : realificationDerivationEquiv (E := E) (G := G) X ∈
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) R := by
      rw [mem_lieSubalgebraOfSubgroup hR_closed]; intro t; rw [← map_smul, ← complexLieExp_def]
      exact ht t
    have hmem_JR : addEq.symm X ∈ J_R := by
      change eR (addEq.symm X) ∈ 𝔩R
      rw [(realificationDerivationEquiv_apply (E := E) (G := G) X).symm,
        mem_lieIdealOfNormalSubgroup]
      exact hreal
    exact hJC_le_rC (addEq.apply_symm_apply X ▸ LieAlgebra.le_complexSpanIdealOfReal J_R hmem_JR)
  have hR_is : IsComplexLieSubgroup E R :=
    isComplexLieSubgroup_iff.mpr ⟨hR_closed, fun X hX z ↦ by
      simpa only [one_smul] using (hiff_rad (z • X)).mp (rC.smul_mem z ((hiff_rad X).mpr hX)) 1⟩
  have hR_le_H0 : R ≤ H0 := by
    let d := EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, E)) hR_closed
    let _ := d.chartedSpace; let _ := d.lieGroup
    let _ : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.mp hR_conn
    have hle_comap : ⊤ ≤ H0.comap d.subtypeVal.toMonoidHom := by
      rw [← TauCeti.closure_range_lieExp_eq_top
        (I := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) R).toSubmodule)) (G := R),
        Subgroup.closure_le]
      rintro _ ⟨Y, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap]
      change d.subtypeVal (lieExp Y) ∈ H0
      rw [map_lieExp d.subtypeVal Y, ← d.lieMapSubtypeVal_apply]
      let D := d.lieMapSubtypeVal Y
      let X := (realificationDerivationEquiv (E := E) (G := G)).symm D
      have hX_real : realificationDerivationEquiv (E := E) (G := G) X = D :=
        (realificationDerivationEquiv (E := E) (G := G)).apply_symm_apply D
      have hX_rC : X ∈ rC := (hiff_rad X).mpr fun t ↦ by
        rw [complexLieExp_def, map_smul, hX_real]
        exact lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hR_closed
          (d.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup Y) t
      rw [show lieExp (I := 𝓘(ℝ, E)) D = complexLieExp (E := E) (G := G) X by
        rw [complexLieExp_def, hX_real]]
      exact complexLieExp_mem_complexIntegralSubgroup (h := rC.toLieSubalgebra) hX_rC
    intro g hg; have hg' := hle_comap (Subgroup.mem_top ⟨g, hg⟩); rw [Subgroup.mem_comap] at hg'
    change d.subtypeVal ⟨g, hg⟩ ∈ H0 at hg'; rwa [d.subtypeVal_apply] at hg'
  have hR_eq : R = complexSolvableRadical E G :=
    (le_antisymm hR_le_H0 ((Subgroup.le_topologicalClosure H0).trans hM0_le_R)).trans
      (complexSolvableRadical_def (E := E) (G := G)).symm
  refine ⟨hR_eq ▸ hR_is, ?_⟩; ext X
  rw [mem_complexLieSubalgebra_iff, LieIdeal.mem_toLieSubalgebra, hiff_rad X, ← hR_eq]
  exact ⟨fun hz t ↦ by simpa [Complex.real_smul] using hz t, fun ht z ↦ by
    simpa only [one_smul] using (hiff_rad (z • X)).mp (rC.smul_mem z ((hiff_rad X).mpr ht)) 1⟩

/-- **Aristov's radical linearity theorem** (O. Yu. Aristov, "Holomorphic functions of exponential
type on connected complex Lie groups", *J. Lie Theory* 29:4 (2019), 1045--1070, Theorem 2.1): if
`G` is a connected finite-dimensional complex analytic Lie group whose complex solvable radical is
complex-linear, then `G` is complex-linear. -/
megatheorem aristov_isComplexLinear_of_solvableRadical {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] (hR : IsComplexLieSubgroup E (complexSolvableRadical E G))
    (hR_lin : let _ := hR.chartedSpace
      IsComplexLinearLieGroup hR.modelSubmodule (complexSolvableRadical E G)) :
    IsComplexLinearLieGroup E G

/-- Equivalence form of Aristov's radical linearity criterion: a connected finite-dimensional
complex Lie group is complex-linear if and only if its complex solvable radical is complex-linear.
-/
@[megatheorem_corollary]
theorem isComplexLinearLieGroup_iff_solvableRadical {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] (hR : IsComplexLieSubgroup E (complexSolvableRadical E G)) :
    let _ := hR.chartedSpace
    IsComplexLinearLieGroup E G ↔
      IsComplexLinearLieGroup hR.modelSubmodule (complexSolvableRadical E G) :=
  ⟨hR.isComplexLinearLieGroup, aristov_isComplexLinear_of_solvableRadical hR⟩

private def complexLieSubalgebraEquiv {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {H : Subgroup G} (hH : IsComplexLieSubgroup E H) :
    let _ := hH.chartedSpace; let _ := hH.lieGroup
    GroupLieAlgebra 𝓘(ℂ, hH.modelSubmodule) H ≃ₗ⁅ℂ⁆ complexLieSubalgebra E H hH := by
  let _ := hH.chartedSpace; let _ := hH.lieGroup; dsimp only
  have hsub : MDifferentiable 𝓘(ℂ, hH.modelSubmodule) 𝓘(ℂ, E) H.subtype :=
    hH.mdifferentiable_subtypeVal
  let dι := complexLieHomOfHolomorphic H.subtype hsub
  have hinj : Function.Injective dι := fun X Y hXY ↦ by
    dsimp only [dι] at hXY
    rw [complexLieHomOfHolomorphic_apply, complexLieHomOfHolomorphic_apply] at hXY
    exact hH.injective_mfderiv_subtypeVal 1
      ((tangentSpaceCast 𝓘(ℂ, E) (H.subtype 1) 1).injective hXY)
  have hmem (Y : GroupLieAlgebra 𝓘(ℂ, hH.modelSubmodule) H) :
      dι Y ∈ complexLieSubalgebra E H hH := by
    rw [mem_complexLieSubalgebra_iff]; intro z
    have h := map_complexLieExp_hom H.subtype hsub (z • Y)
    rw [map_smul] at h; exact h ▸ (complexLieExp (E := hH.modelSubmodule) (G := H) (z • Y)).property
  let f : GroupLieAlgebra 𝓘(ℂ, hH.modelSubmodule) H →ₗ⁅ℂ⁆
      complexLieSubalgebra E H hH :=
    { toFun := fun Y ↦ ⟨dι Y, hmem Y⟩
      map_add' := fun X Y ↦ Subtype.ext (dι.map_add X Y)
      map_smul' := fun c X ↦ Subtype.ext (dι.map_smul c X)
      map_lie' := fun {X Y} ↦ Subtype.ext (dι.map_lie X Y) }
  refine LieEquiv.ofBijective f
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨X, hX⟩ ↦ ?_⟩
  let γ : ℂ → H := fun z ↦ ⟨complexLieExp (E := E) (G := G) (z • X),
    (mem_complexLieSubalgebra_iff.mp hX) z⟩
  have hγ_diff : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, hH.modelSubmodule) γ :=
    hH.mdifferentiable_into_iff.mpr (mdifferentiable_complexLieExp_smul X)
  have hγ0 : γ 0 = 1 := Subtype.ext (by simp [γ])
  let v₁ : TangentSpace 𝓘(ℂ, ℂ) (0 : ℂ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℂ) (0 : ℂ)).symm (1 : ℂ)
  let Y : GroupLieAlgebra 𝓘(ℂ, hH.modelSubmodule) H :=
    tangentSpaceCast 𝓘(ℂ, hH.modelSubmodule) (γ 0) 1
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, hH.modelSubmodule) γ 0 v₁)
  refine ⟨Y, Subtype.ext ?_⟩
  have hcomp := DFunLike.congr_fun
    (mfderiv_comp (0 : ℂ) (hγ0.symm ▸ hsub 1) (hγ_diff 0)) v₁
  have hcast : ∀ {p : H} (_ : p = 1) (ξ : TangentSpace 𝓘(ℂ, hH.modelSubmodule) p),
      tangentSpaceCast 𝓘(ℂ, E) (H.subtype 1) 1
        (mfderiv 𝓘(ℂ, hH.modelSubmodule) 𝓘(ℂ, E) H.subtype 1
          (tangentSpaceCast 𝓘(ℂ, hH.modelSubmodule) p 1 ξ)) =
      tangentSpaceCast 𝓘(ℂ, E) (H.subtype p) 1
        (mfderiv 𝓘(ℂ, hH.modelSubmodule) 𝓘(ℂ, E) H.subtype p ξ) := by rintro _ rfl _; rfl
  change dι Y = X; dsimp only [dι, Y]
  rw [complexLieHomOfHolomorphic_apply, hcast hγ0]
  rw [ContinuousLinearMap.comp_apply] at hcomp; rw [← hcomp]
  exact mfderiv_complexLieExp_smul_zero (E := E) (G := G) X

private lemma complexLieSubalgebraEquiv_val {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {H : Subgroup G} (hH : IsComplexLieSubgroup E H)
    (Y : let _ := hH.chartedSpace; GroupLieAlgebra 𝓘(ℂ, hH.modelSubmodule) H) :
    let _ := hH.chartedSpace; let _ := hH.lieGroup
    (complexLieSubalgebraEquiv hH Y).val =
      complexLieHomOfHolomorphic H.subtype hH.mdifferentiable_subtypeVal Y := rfl

/-- **Complex-linearity of the linearizer quotient of a connected complex Lie group** (J. Hilgert
and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer, 2012, Lemma 15.2.14, p. 578): for
every connected finite-dimensional complex analytic Lie group `G`, the quotient
`G ⧸ complexLinearizer E G` is a complex-linear Lie group.
Derived as a corollary of `aristov_isComplexLinear_of_solvableRadical` and
`TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient` via `SolvableLinearizer`. -/
@[megatheorem_corollary]
theorem hilgert_neeb_quotient_linearizer_isComplexLinear {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] :
    let hL := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
    let _ := hL.quotientChartedSpace
    IsComplexLinearLieGroup (E ⧸ hL.modelSubmodule) (G ⧸ complexLinearizer E G) := by
  let hL := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
  let _ := hL.quotientChartedSpace; let _ := hL.quotientLieGroup
  let Q := G ⧸ complexLinearizer E G; let EQ := E ⧸ hL.modelSubmodule
  have _ : ConnectedSpace Q :=
    (QuotientGroup.mk'_surjective _).connectedSpace hL.mdifferentiable_quotientMk.continuous
  have hQ_lin : complexLinearizer EQ Q = ⊥ :=
    complexLinearizer_quotient_self_eq_bot (E := E) (G := G)
  obtain ⟨hR, hR_alg⟩ := hilgert_neeb_isComplexLieSubgroup_complexSolvableRadical (E := EQ) (G := Q)
  let R := complexSolvableRadical EQ Q
  let _ := hR.chartedSpace; let _ := hR.lieGroup
  have _ : ConnectedSpace R := connectedSpace_complexSolvableRadical
  have _ : LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℂ, hR.modelSubmodule) R) := by
    let _ : IsNoetherian ℂ (GroupLieAlgebra 𝓘(ℂ, EQ) Q) := inferInstanceAs (IsNoetherian ℂ EQ)
    have hsolv : LieAlgebra.IsSolvable (complexLieSubalgebra EQ R hR) := by
      rw [hR_alg]; exact LieAlgebra.radicalIsSolvable ℂ (GroupLieAlgebra 𝓘(ℂ, EQ) Q)
    exact (LieAlgebra.solvable_iff_equiv_solvable (complexLieSubalgebraEquiv hR)).mpr hsolv
  have hR_lin_bot : complexLinearizer hR.modelSubmodule R = ⊥ := by
    rw [eq_bot_iff]; intro r hr; rw [Subgroup.mem_bot]
    have h1 : (r : Q) ∈ complexLinearizer EQ Q :=
      map_complexLinearizer_le R.subtype hR.mdifferentiable_subtypeVal
        (Subgroup.mem_map_of_mem R.subtype hr)
    rw [hQ_lin, Subgroup.mem_bot] at h1; exact Subtype.ext h1
  obtain ⟨n₀, ρ₀, hρ₀, hD₀_disc, _⟩ := exists_holomorphic_rep_discrete_ker hR_lin_bot
  refine of_complexLieGroup_realCtx (E := hR.modelSubmodule) (G := R) ?_; intros
  have hR_real := TopologicalGroup.isFiniteDimRealLieGroup_of_lieGroup (E := hR.modelSubmodule)
    (G := R)
  have hD₀_closed : IsClosed (ρ₀.ker : Set R) := by
    have hpre : (ρ₀.ker : Set R) =
        (fun g : R ↦ (ρ₀ g : (Fin n₀ → ℂ) →L[ℂ] (Fin n₀ → ℂ))) ⁻¹' {1} := by
      ext g
      exact ⟨fun hg ↦ by simpa using congrArg Units.val (MonoidHom.mem_ker.mp hg),
        fun hg ↦ MonoidHom.mem_ker.mpr (Units.ext hg)⟩
    exact hpre ▸ isClosed_singleton.preimage hρ₀.continuous
  have hRD₀_real := TopologicalGroup.IsFiniteDimRealLieGroup.quotient_normal hR_real ρ₀.ker
    hD₀_closed
  have _ : ConnectedSpace (R ⧸ ρ₀.ker) :=
    (QuotientGroup.mk'_surjective ρ₀.ker).connectedSpace continuous_quotient_mk'
  have _ := (TopologicalGroup.cartan_exact_fundamentalGroup_normal_quotient (R ⧸ ρ₀.ker)
    hRD₀_real).1
  have _ := group_fg_of_discrete_normal_of_fg_fundamentalGroup (E := hR.modelSubmodule) (G := R)
    (D := ρ₀.ker)
  exact aristov_isComplexLinear_of_solvableRadical hR
    (isComplexLinearLieGroup_of_exists_fg_discrete_ker hR_lin_bot ρ₀ hρ₀)

/-- A connected finite-dimensional complex Lie group `G` is complex-linear if and only if
`complexLinearizer E G = ⊥`. -/
@[megatheorem_corollary]
theorem isComplexLinearLieGroup_iff_complexLinearizer_eq_bot {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] :
    IsComplexLinearLieGroup E G ↔ complexLinearizer E G = ⊥ := by
  refine ⟨complexLinearizer_eq_bot_of_isComplexLinearLieGroup, fun hbot ↦ ?_⟩
  let hL := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
  let _ := hL.quotientChartedSpace
  let hB := isComplexLieSubgroup_bot (E := E) (G := G)
  let _ := hB.quotientChartedSpace
  let e : ComplexLieEquiv (E ⧸ hL.modelSubmodule) (G ⧸ complexLinearizer E G) E G :=
    (complexLieEquivQuotientOfEq hL hB hbot).trans (complexLieEquivQuotientBot (E := E) (G := G))
  exact e.isComplexLinearLieGroup_iff.mp
    (hilgert_neeb_quotient_linearizer_isComplexLinear (E := E) (G := G))

/-! ### 5. Maximal compact subgroups, complex-span closedness, and semidirect linearity -/

/-- **Existence, connectedness, and solvable commutativity of maximal compact subgroups**
(J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer, 2012, Theorem 14.1.3,
Lemma 14.3.3(4), and Theorem 14.3.11, pp. 531, 540, 544): every connected finite-dimensional complex
analytic Lie group `G` admits a maximal compact subgroup, and every maximal compact subgroup `K ≤ G`
is connected and is commutative whenever `GroupLieAlgebra 𝓘(ℂ, E) G` is solvable.
Derived as a corollary of `TopologicalGroup.malcev_iwasawa_exists_conjugate_maxCompact` and
`isMulCommutative_of_isCompact_connected_isSolvable`. -/
@[megatheorem_corollary]
theorem hilgert_neeb_exists_isMaximalCompactSubgroup {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] :
    (∃ K : Subgroup G, Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K) ∧
      ∀ K : Subgroup G, Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K →
        ConnectedSpace K ∧
          (LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℂ, E) G) → IsMulCommutative K) := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  have hG : TopologicalGroup.IsFiniteDimRealLieGroup G :=
    TopologicalGroup.isFiniteDimRealLieGroup_of_lieGroup (E := E) (G := G)
  obtain ⟨⟨K₀, hK₀⟩, hconn, _⟩ := TopologicalGroup.malcev_iwasawa_exists_conjugate_maxCompact G hG
  refine ⟨⟨K₀, ⟨hK₀.isCompact, fun L hL hle ↦ (hK₀.eq_of_le hL hle).ge⟩⟩, fun K hK ↦ ?_⟩
  have hK' : K.IsMaximalCompact := Subgroup.isMaximalCompact_iff.mpr
    ⟨hK.prop, fun L hL hle ↦ le_antisymm hle (hK.2 hL hle)⟩
  have _ : ConnectedSpace K := hconn K hK'
  exact ⟨inferInstance, fun hsolv ↦
    @isMulCommutative_of_isCompact_connected_isSolvable E G _ _ _ _ _ _ _ hsolv K hK.prop _⟩

/-- **Quotient pushforward of maximal compact subgroups modulo connected normal subgroups**
(J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer, 2012, Theorem 14.3.13,
p. 545): if `G` is a connected finite-dimensional complex analytic Lie group, `N ◁ G` is a connected
normal closed complex Lie subgroup, and `K ≤ G` is a maximal compact subgroup, then
`K.map (QuotientGroup.mk' N)` is a maximal compact subgroup of `G ⧸ N`.
Derived as a corollary of `TopologicalGroup.hilgert_neeb_maxCompact_map_quotient`. -/
@[megatheorem_corollary]
theorem hilgert_neeb_isMaximalCompactSubgroup_map_quotientMk {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] {N : Subgroup G} [N.Normal] (hN : IsComplexLieSubgroup E N)
    [ConnectedSpace N] {K : Subgroup G}
    (hK : Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K) :
    Maximal (fun L : Subgroup (G ⧸ N) ↦ IsCompact (L : Set (G ⧸ N)))
      (K.map (QuotientGroup.mk' N)) := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  have hG := TopologicalGroup.isFiniteDimRealLieGroup_of_lieGroup (E := E) (G := G)
  have hK' : K.IsMaximalCompact := Subgroup.isMaximalCompact_iff.mpr
    ⟨hK.prop, fun L hL hle ↦ le_antisymm hle (hK.2 hL hle)⟩
  have hres := TopologicalGroup.hilgert_neeb_maxCompact_map_quotient
    hG N (isComplexLieSubgroup_iff.mp hN).1 K hK'
  exact ⟨hres.isCompact, fun L hL hle ↦ (hres.eq_of_le hL hle).ge⟩

/-- **Closedness and Lie subalgebra of `K*` for a maximal compact subgroup `K`** (J. Hilgert and
K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer, 2012, Corollary 14.5.6, p. 556): for
any connected finite-dimensional complex analytic Lie group `G` and maximal compact subgroup
`K ≤ G`, `complexSpanIntegralSubgroup E G K` is a closed complex Lie subgroup whose complex Lie
subalgebra has underlying `ℂ`-submodule `(complexSpanLieSubalgebra E G K).toSubmodule`. -/
@[megatheorem_corollary]
theorem hilgert_neeb_isComplexLieSubgroup_complexSpanIntegralSubgroup {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] {K : Subgroup G}
    (hK : Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K) :
    ∃ hKstar : IsComplexLieSubgroup E (complexSpanIntegralSubgroup E G K),
      (complexLieSubalgebra E (complexSpanIntegralSubgroup E G K) hKstar).toSubmodule =
        (let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
         (complexSpanLieSubalgebra E G K).toSubmodule) :=
  isComplexLieSubgroup_complexSpanIntegralSubgroup hK

/-- **Hochschild--Mostow / Hilgert--Neeb characterization of connected complex-linear Lie groups**
(J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer Monographs in
Mathematics, Springer, New York, 2012, ISBN 978-0-387-84793-1,
DOI `10.1007/978-0-387-84794-8`, MR3025417, Theorem 16.3.7, p. 601): let `G` be a connected
finite-dimensional complex analytic Lie group and `K ≤ G` a maximal compact subgroup. Then `G` is
complex-linear if and only if:
1. `K` contains no nontrivial complex one-parameter subgroup (equivalently `𝔨 ∩ i 𝔨 = {0}`,
   so `K` is totally real in `G`), and
2. there exists a normal simply connected closed complex Lie subgroup `B ◁ G` with solvable
   complex Lie subalgebra such that `G = B * K*` and `B ⊓ K* = ⊥`. -/
megatheorem hilgert_neeb_isComplexLinear_iff_totallyReal_and_semidirect {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] {K : Subgroup G}
    (hK : Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K) :
    IsComplexLinearLieGroup E G ↔
      (∀ X : GroupLieAlgebra 𝓘(ℂ, E) G,
        (∀ z : ℂ, complexLieExp (E := E) (G := G) (z • X) ∈ K) → X = 0) ∧
      ∃ (B : Subgroup G) (_ : B.Normal) (hB : IsComplexLieSubgroup E B),
        SimplyConnectedSpace B ∧
          LieAlgebra.IsSolvable (complexLieSubalgebra E B hB) ∧
          (∀ g : G, ∃ b ∈ B, ∃ l ∈ complexSpanIntegralSubgroup E G K, g = b * l) ∧
          B ⊓ complexSpanIntegralSubgroup E G K = ⊥

/-- **Semidirect product decomposition of connected complex-linear Lie groups** (J. Hilgert and
K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer, 2012, Theorem 16.3.7, p. 601, forward
direction): if `G` is a connected complex-linear finite-dimensional complex Lie group and `K ≤ G`
is a maximal compact subgroup, there exists a normal simply connected closed complex Lie subgroup
`B ◁ G` with solvable complex Lie subalgebra such that `G = B * K*` and `B ⊓ K* = ⊥`. -/
@[megatheorem_corollary]
theorem hilgert_neeb_exists_semidirect_of_isComplexLinear {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] (hG : IsComplexLinearLieGroup E G)
    {K : Subgroup G} (hK : Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K) :
    ∃ (B : Subgroup G) (_ : B.Normal) (hB : IsComplexLieSubgroup E B),
      SimplyConnectedSpace B ∧
        LieAlgebra.IsSolvable (complexLieSubalgebra E B hB) ∧
        (∀ g : G, ∃ b ∈ B, ∃ l ∈ complexSpanIntegralSubgroup E G K, g = b * l) ∧
        B ⊓ complexSpanIntegralSubgroup E G K = ⊥ :=
  ((hilgert_neeb_isComplexLinear_iff_totallyReal_and_semidirect hK).mp hG).2

/-- **Semidirect product sufficiency for complex-linearity** (J. Hilgert and K.-H. Neeb, *Structure
and Geometry of Lie Groups*, Springer, 2012, Theorem 16.3.7, p. 601, reverse direction): if `G` is
a connected finite-dimensional complex analytic Lie group, `K ≤ G` is a maximal compact subgroup
whose complex-span integral subgroup `K*` is a complex-linear closed complex Lie subgroup, and
`B ◁ G` is a normal simply connected closed complex Lie subgroup with solvable complex Lie
subalgebra satisfying `G = B * K*` and `B ⊓ K* = ⊥`, then `G` is complex-linear. -/
@[megatheorem_corollary]
theorem hilgert_neeb_isComplexLinear_of_semidirect {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] {K : Subgroup G}
    (hK : Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K)
    (hKstar : IsComplexLieSubgroup E (complexSpanIntegralSubgroup E G K))
    (hKstar_lin : let _ := hKstar.chartedSpace
      IsComplexLinearLieGroup hKstar.modelSubmodule (complexSpanIntegralSubgroup E G K))
    {B : Subgroup G} [B.Normal] (hB : IsComplexLieSubgroup E B)
    [SimplyConnectedSpace B] [LieAlgebra.IsSolvable (complexLieSubalgebra E B hB)]
    (hmul : ∀ g : G, ∃ b ∈ B, ∃ l ∈ complexSpanIntegralSubgroup E G K, g = b * l)
    (hdisj : B ⊓ complexSpanIntegralSubgroup E G K = ⊥) :
    IsComplexLinearLieGroup E G := by
  refine of_complexLieGroup_realCtx (E := E) (G := G) ?_; intros
  let _ := hKstar.chartedSpace
  refine (hilgert_neeb_isComplexLinear_iff_totallyReal_and_semidirect hK).mpr
    ⟨fun X hX ↦ ?_, B, inferInstance, hB, inferInstance, inferInstance, hmul, hdisj⟩
  have hX_real : realificationDerivationEquiv (E := E) (G := G) X ∈
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K := by
    rw [mem_lieSubalgebraOfSubgroup hK.prop.isClosed]
    intro t; rw [← map_smul, ← complexLieExp_def]; simpa [Complex.real_smul] using hX (t : ℂ)
  have hX_span : X ∈ complexSpanLieSubalgebra E G K := by
    simpa only [LinearEquiv.symm_apply_apply] using
      mem_complexSpanLieSubalgebra_of_mem_real hX_real
  let γ : ℂ → complexSpanIntegralSubgroup E G K := fun z ↦
    ⟨complexLieExp (E := E) (G := G) (z • X),
      complexLieExp_mem_complexSpanIntegralSubgroup (Submodule.smul_mem _ z hX_span)⟩
  have hγ_diff : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, hKstar.modelSubmodule) γ :=
    hKstar.mdifferentiable_into_iff.mpr (mdifferentiable_complexLieExp_smul X)
  obtain ⟨n, ρ, hρ_diff, hρ_inj⟩ := isComplexLinearLieGroup_iff.mp hKstar_lin
  let f : ℂ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    fun z ↦ (ρ (γ z) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
  have hf_diff : Differentiable ℂ f :=
    mdifferentiable_iff_differentiable.mp (hρ_diff.comp hγ_diff)
  have hbdd : Bornology.IsBounded (Set.range f) := by
    let g : complexSpanIntegralSubgroup E G K → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
      fun x ↦ (ρ x : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
    have hcomp : IsCompact (g '' ((Subtype.val : complexSpanIntegralSubgroup E G K → G) ⁻¹'
        (K : Set G))) :=
      (hKstar.isClosedEmbedding_subtypeVal.isCompact_preimage
        hK.prop).image hρ_diff.continuous
    refine hcomp.isBounded.subset ?_; rintro _ ⟨z, rfl⟩; exact ⟨γ z, hX z, rfl⟩
  refine eq_zero_of_complexLieExp_smul_eq_one fun z ↦ ?_
  have hγz : γ z = γ 0 := hρ_inj (Units.ext (hf_diff.apply_eq_apply_of_bounded hbdd z 0))
  simpa [γ] using congrArg Subtype.val hγz

private lemma lieMap_holomorphic_realDeriv {E G E' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℂ, E') ω G']
    (f : G →* G') (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f)
    (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
    let _ : LieGroup 𝓘(ℝ, E') ∞ G' := lieGroup_real_infty
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let _ : FiniteDimensional ℝ E' := Module.Finite.trans ℂ E'
    _root_.lieMap (({ toMonoidHom := f, continuous_toFun := hf.continuous } : G →ₜ* G')
        |>.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E'))
        (realificationDerivationEquiv (E := E) (G := G) X) =
      realificationDerivationEquiv (E := E') (G := G') (complexLieHomOfHolomorphic f hf X) := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : LieGroup 𝓘(ℝ, E') ∞ G' := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : FiniteDimensional ℝ E' := Module.Finite.trans ℂ E'
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : T2Space G' := t2Space_of_complexLieGroup (E := E') (n := ω) (G := G')
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : BoundarylessManifold 𝓘(ℝ, E') G' := ContMDiffMul.boundarylessManifold
  let φ := ({ toMonoidHom := f, continuous_toFun := hf.continuous } : G →ₜ* G')
    |>.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E')
  have hφ : (φ : G → G') = f := by ext; simp [φ]
  apply oneParameterSubgroup_injective (I := 𝓘(ℝ, E')) (G := G'); ext t
  obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective t
  simp only [oneParameterSubgroup_apply]
  rw [← map_smul, ← map_lieExp φ, ← map_smul, ← complexLieExp_def, hφ, ← map_smul,
    ← complexLieExp_def]
  have hlin : complexLieHomOfHolomorphic f hf ((u : ℂ) • X) =
      u • complexLieHomOfHolomorphic f hf X := by rw [map_smul]; exact algebraMap_smul ℂ u _
  rw [← hlin]; simpa [Complex.real_smul] using map_complexLieExp_hom f hf ((u : ℂ) • X)

/-- **Complex-linearity of finite central extensions of connected complex-linear Lie groups**
(J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer, 2012,
Corollary 16.3.9, p. 602): if `G` is a connected finite-dimensional complex analytic Lie group
and `Z ≤ Subgroup.center G` is a finite central subgroup such that `G ⧸ Z` is complex-linear,
then `G` is complex-linear. Derived from
`hilgert_neeb_isComplexLinear_iff_totallyReal_and_semidirect`. -/
@[megatheorem_corollary]
theorem hilgert_neeb_isComplexLinear_of_finite_central_quotient {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] {Z : Subgroup G} [Z.Normal] (hZ_cent : Z ≤ Subgroup.center G) [Finite Z]
    (hQuot : let hZ := isComplexLieSubgroup_of_finite (E := E) (G := G) (H := Z)
      let _ := hZ.quotientChartedSpace
      IsComplexLinearLieGroup (E ⧸ hZ.modelSubmodule) (G ⧸ Z)) :
    IsComplexLinearLieGroup E G := by
  let _ := hZ_cent; let hZ := isComplexLieSubgroup_of_finite (E := E) (G := G) (H := Z)
  let _ := hZ.quotientChartedSpace; let _ := hZ.quotientLieGroup
  let EQ := E ⧸ hZ.modelSubmodule
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω
  let _ : IsTopologicalGroup (G ⧸ Z) := topologicalGroup_of_lieGroup 𝓘(ℂ, EQ) ω
  let _ : LocallyCompactSpace (G ⧸ Z) :=
    locallyCompactSpace_of_complexLieGroup (E := EQ) (G := G ⧸ Z)
  refine of_complexLieGroup_realCtx (E := E) (G := G) ?_; intros
  refine of_complexLieGroup_realCtx (E := EQ) (G := G ⧸ Z) ?_; intros
  let q : G →* G ⧸ Z := QuotientGroup.mk' Z
  have hq_cont : Continuous q := hZ.mdifferentiable_quotientMk.continuous
  have _ : ConnectedSpace (G ⧸ Z) := (QuotientGroup.mk'_surjective Z).connectedSpace hq_cont
  obtain ⟨⟨K, hK⟩, hK_props⟩ := hilgert_neeb_exists_isMaximalCompactSubgroup (E := E) (G := G)
  have _ : ConnectedSpace K := (hK_props K hK).1
  have hZ_le_K : Z ≤ K := by
    have hKZ_comp : IsCompact ((K ⊔ Z : Subgroup G) : Set G) := by
      rw [Subgroup.mul_normal K Z]
      exact hK.prop.mul (Set.toFinite (Z : Set G)).isCompact
    exact le_sup_right.trans (hK.2 hKZ_comp le_sup_left)
  have hmem_map (H : Subgroup G) (hZH : Z ≤ H) (g : G) : q g ∈ H.map q ↔ g ∈ H := by
    refine ⟨fun ⟨k, hk, hkg⟩ ↦ ?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
    have hinv : k⁻¹ * g ∈ Z := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv]
      change (q k)⁻¹ * q g = 1; rw [hkg, inv_mul_cancel]
    simpa using H.mul_mem hk (hZH hinv)
  have hcomap_compact : ∀ L : Subgroup (G ⧸ Z),
      IsCompact (L : Set (G ⧸ Z)) → IsCompact ((L.comap q : Subgroup G) : Set G) := by
    intro L hL
    have hcov : ∀ y : G ⧸ Z, ∃ (C : Set (G ⧸ Z)) (s : G ⧸ Z → G),
        IsCompact C ∧ y ∈ interior C ∧ ContinuousOn s C ∧ ∀ x ∈ C, q (s x) = x := by
      intro y
      obtain ⟨U, s, hU, hyU, hs, hsec⟩ := hZ.exists_holomorphic_localSection y
      obtain ⟨C, hC_comp, hy_int, hC_sub⟩ := exists_compact_subset hU hyU
      exact ⟨C, s, hC_comp, hy_int, hs.continuousOn.mono hC_sub,
        fun x hx ↦ hsec x (hC_sub hx)⟩
    choose C s hC_comp hy_int hs_cont hsec using hcov
    obtain ⟨t, ht_cov⟩ := hL.elim_finite_subcover (fun y ↦ interior (C y))
      (fun _ ↦ isOpen_interior) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hy_int y⟩)
    have hbig : IsCompact (⋃ y ∈ t, ⋃ z ∈ (Z : Set G), (fun x ↦ s y x * z) '' C y) :=
      t.isCompact_biUnion fun y _ ↦ (Set.toFinite (Z : Set G)).isCompact_biUnion fun _ _ ↦
        (hC_comp y).image_of_continuousOn ((hs_cont y).mul continuousOn_const)
    refine hbig.of_isClosed_subset (hL.isClosed.preimage hq_cont) fun g hg ↦ ?_
    obtain ⟨y, hy_t, hqg_int⟩ := Set.mem_iUnion₂.mp (ht_cov hg)
    have hqg_C : q g ∈ C y := interior_subset hqg_int
    have hz : (s y (q g))⁻¹ * g ∈ Z := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv]
      change (q (s y (q g)))⁻¹ * q g = 1; rw [hsec y (q g) hqg_C, inv_mul_cancel]
    exact Set.mem_iUnion₂.mpr
      ⟨y, hy_t, Set.mem_iUnion₂.mpr ⟨_, hz, q g, hqg_C, by simp⟩⟩
  let K_Q : Subgroup (G ⧸ Z) := K.map q
  have hK_Q : Maximal (fun L : Subgroup (G ⧸ Z) ↦ IsCompact (L : Set (G ⧸ Z))) K_Q := by
    refine ⟨hK.prop.image hq_cont, fun L hL hle ↦ ?_⟩
    have hcomap_le : L.comap q ≤ K := hK.2 (hcomap_compact L hL) fun g hg ↦ hle ⟨g, hg, rfl⟩
    intro y hy; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z y
    exact ⟨g, hcomap_le hy, rfl⟩
  obtain ⟨hTR_Q, B_Q, hB_Q_norm, hB_Q, hB_Q_sc, hB_Q_solv, hmul_Q, hdisj_Q⟩ :=
    (hilgert_neeb_isComplexLinear_iff_totallyReal_and_semidirect hK_Q).mp hQuot
  let dq := complexLieHomOfHolomorphic q hZ.mdifferentiable_quotientMk
  have hZ_alg_bot : complexLieSubalgebra E Z hZ = ⊥ := by
    rw [eq_bot_iff]; intro X hX
    have hcont : Continuous (fun z : ℂ ↦ (⟨complexLieExp (E := E) (G := G) (z • X),
        (mem_complexLieSubalgebra_iff.mp hX) z⟩ : Z)) :=
      (mdifferentiable_complexLieExp_smul X).continuous.subtype_mk _
    have _ : DiscreteTopology Z := Finite.instDiscreteTopology
    exact eq_zero_of_complexLieExp_smul_eq_one fun z ↦ by
      simpa using congrArg Subtype.val (IsPreconnected.subsingleton
        (isPreconnected_univ.image _ hcont.continuousOn) ⟨z, trivial, rfl⟩
        ⟨0, trivial, rfl⟩)
  have hdq_bij : Function.Bijective dq := by
    refine ⟨fun X Y hXY ↦ ?_, fun W ↦ ?_⟩
    · have hker : X - Y ∈ LinearMap.ker dq.toLinearMap := by
        rw [LinearMap.mem_ker, map_sub]; exact sub_eq_zero.mpr hXY
      rw [hZ.ker_mfderiv_quotientMk_one, LieSubalgebra.mem_toSubmodule, hZ_alg_bot] at hker
      exact sub_eq_zero.mp hker
    · obtain ⟨X, hX⟩ := hZ.surjective_mfderiv_quotientMk_one W; refine ⟨X, ?_⟩
      dsimp only [dq]; rw [complexLieHomOfHolomorphic_apply]
      change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E ⧸ hZ.modelSubmodule) QuotientGroup.mk 1) X = W
      exact hX
  have hTR : ∀ X : GroupLieAlgebra 𝓘(ℂ, E) G,
      (∀ z : ℂ, complexLieExp (E := E) (G := G) (z • X) ∈ K) → X = 0 := fun X hX ↦
    hdq_bij.1 ((hTR_Q (dq X) fun z ↦ by
      rw [← map_smul, ← map_complexLieExp_hom q hZ.mdifferentiable_quotientMk]
      exact ⟨_, hX z, rfl⟩).trans (map_zero dq).symm)
  have hKstar_map : (complexSpanIntegralSubgroup E G K).map q =
      complexSpanIntegralSubgroup (E ⧸ hZ.modelSubmodule) (G ⧸ Z) K_Q := by
    let r := realificationDerivationEquiv (E := E) (G := G)
    let r' := realificationDerivationEquiv (E := E ⧸ hZ.modelSubmodule) (G := G ⧸ Z)
    have hmap_alg : Submodule.map dq.toLinearMap (complexSpanLieSubalgebra E G K).toSubmodule =
        (complexSpanLieSubalgebra (E ⧸ hZ.modelSubmodule) (G ⧸ Z) K_Q).toSubmodule := by
      apply le_antisymm
      · rw [Submodule.map_le_iff_le_comap, complexSpanLieSubalgebra_toSubmodule, Submodule.span_le]
        rintro _ ⟨D, hD, rfl⟩
        change dq (r.symm D) ∈ (complexSpanLieSubalgebra _ _ K_Q).toSubmodule
        rw [complexSpanLieSubalgebra_toSubmodule]
        refine Submodule.subset_span ⟨r' (dq (r.symm D)), ?_, r'.symm_apply_apply _⟩
        rw [SetLike.mem_coe, mem_lieSubalgebraOfSubgroup hK_Q.prop.isClosed]; intro t
        have hexp : lieExp (I := 𝓘(ℝ, E ⧸ hZ.modelSubmodule)) (t • r' (dq (r.symm D))) =
            q (lieExp (I := 𝓘(ℝ, E)) (t • D)) := by
          rw [← map_smul, ← complexLieExp_def,
            show t • dq (r.symm D) = dq ((t : ℂ) • r.symm D) by
              rw [map_smul]; exact (algebraMap_smul ℂ t _).symm,
            ← map_complexLieExp_hom q hZ.mdifferentiable_quotientMk, complexLieExp_def,
            show (t : ℂ) • r.symm D = t • r.symm D from (algebraMap_smul ℂ t _).symm,
            map_smul, r.apply_symm_apply]
        exact hexp ▸ ⟨_, lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup
          hK.prop.isClosed hD t, rfl⟩
      · rw [complexSpanLieSubalgebra_toSubmodule, Submodule.span_le]
        rintro _ ⟨D', hD', rfl⟩
        obtain ⟨X, hX⟩ := hdq_bij.2 (r'.symm D'); refine ⟨X, ?_, hX⟩
        have hXr : r X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K := by
          rw [mem_lieSubalgebraOfSubgroup hK.prop.isClosed]; intro t
          rw [← hmem_map K hZ_le_K, ← map_smul, ← complexLieExp_def,
            show t • X = (t : ℂ) • X from (algebraMap_smul ℂ t X).symm,
            map_complexLieExp_hom q hZ.mdifferentiable_quotientMk, map_smul, hX,
            complexLieExp_def, show (t : ℂ) • r'.symm D' = t • r'.symm D' from
              (algebraMap_smul ℂ t _).symm, map_smul, r'.apply_symm_apply]
          exact lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hK_Q.prop.isClosed hD' t
        simpa only [SetLike.mem_coe, LieSubalgebra.mem_toSubmodule, r,
          LinearEquiv.symm_apply_apply] using mem_complexSpanLieSubalgebra_of_mem_real hXr
    rw [complexSpanIntegralSubgroup_def, complexSpanIntegralSubgroup_def, MonoidHom.map_closure]
    congr 1; ext y; constructor
    · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      refine ⟨dq X, ?_, (map_complexLieExp_hom q hZ.mdifferentiable_quotientMk X).symm⟩
      change dq X ∈ (complexSpanLieSubalgebra _ _ K_Q).toSubmodule
      rw [← hmap_alg]; exact ⟨X, hX, rfl⟩
    · rintro ⟨Y, hY, rfl⟩
      obtain ⟨X, hX, rfl⟩ : Y ∈ Submodule.map dq.toLinearMap
          (complexSpanLieSubalgebra E G K).toSubmodule := hmap_alg.symm ▸ hY
      exact ⟨complexLieExp X, ⟨X, hX, rfl⟩,
        map_complexLieExp_hom q hZ.mdifferentiable_quotientMk X⟩
  have hKstar_comap :
      (complexSpanIntegralSubgroup (E ⧸ hZ.modelSubmodule) (G ⧸ Z) K_Q).comap q =
        complexSpanIntegralSubgroup E G K := by
    rw [← hKstar_map]; ext g
    exact hmem_map _ (hZ_le_K.trans
      (le_complexSpanIntegralSubgroup_of_isClosed_connected hK.prop.isClosed)) g
  let hB_pre := hB_Q.comap q hZ.mdifferentiable_quotientMk
  let B : Subgroup G :=
    (Subgroup.connectedComponentOfOne (B_Q.comap q)).map (B_Q.comap q).subtype
  have hB : IsComplexLieSubgroup E B := hB_pre.connectedComponentOfOne
  have hB_norm : B.Normal := hB_pre.normal_connectedComponentOfOne
  have hB_conn : ConnectedSpace B := isConnected_iff_connectedSpace.mp
    ((show (B : Set G) = Subtype.val '' connectedComponent (1 : B_Q.comap q) from rfl) ▸
      isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn)
  have hB_le_pre : B ≤ B_Q.comap q := by rintro g ⟨x, _, rfl⟩; exact x.property
  let _ := hB.chartedSpace; let _ := hB.lieGroup
  let _ := hB_Q.chartedSpace; let _ := hB_Q.lieGroup
  let qB : B →* B_Q := (q.comp B.subtype).codRestrict B_Q fun x ↦ hB_le_pre x.property
  have hqB_diff : MDifferentiable 𝓘(ℂ, hB.modelSubmodule) 𝓘(ℂ, hB_Q.modelSubmodule) qB :=
    hB_Q.mdifferentiable_into_iff.mpr
      (hZ.mdifferentiable_quotientMk.comp hB.mdifferentiable_subtypeVal)
  have hB_alg_iff (X : GroupLieAlgebra 𝓘(ℂ, E) G) :
      X ∈ complexLieSubalgebra E B hB ↔ dq X ∈ complexLieSubalgebra _ B_Q hB_Q := by
    rw [hB_pre.complexLieSubalgebra_connectedComponentOfOne, mem_complexLieSubalgebra_iff,
      mem_complexLieSubalgebra_iff]
    refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
    · rw [← map_smul, ← map_complexLieExp_hom q hZ.mdifferentiable_quotientMk]; exact h z
    · change q (complexLieExp (z • X)) ∈ B_Q
      rw [map_complexLieExp_hom q hZ.mdifferentiable_quotientMk, map_smul]; exact h z
  let eAlg : complexLieSubalgebra E B hB ≃ₗ⁅ℂ⁆
      complexLieSubalgebra (E ⧸ hZ.modelSubmodule) B_Q hB_Q :=
    LieEquiv.ofBijective
      { toFun := fun X ↦ ⟨dq X.val, (hB_alg_iff X.val).mp X.property⟩
        map_add' := fun X Y ↦ Subtype.ext (dq.map_add X.val Y.val)
        map_smul' := fun c X ↦ Subtype.ext (dq.map_smul c X.val)
        map_lie' := fun {X Y} ↦ Subtype.ext (dq.map_lie X.val Y.val) }
      ⟨fun _ _ h ↦ Subtype.ext (hdq_bij.1 (congrArg Subtype.val h)), fun ⟨Y, hY⟩ ↦ by
        obtain ⟨X, rfl⟩ := hdq_bij.2 Y; exact ⟨⟨X, (hB_alg_iff X).mpr hY⟩, rfl⟩⟩
  have hB_solv : LieAlgebra.IsSolvable (complexLieSubalgebra E B hB) :=
    (LieAlgebra.solvable_iff_equiv_solvable eAlg).mpr hB_Q_solv
  have hdqB_bij : Function.Bijective (complexLieHomOfHolomorphic qB hqB_diff) := by
    let eB := complexLieSubalgebraEquiv hB; let eBQ := complexLieSubalgebraEquiv hB_Q
    have hcomm : ∀ X : GroupLieAlgebra 𝓘(ℂ, hB.modelSubmodule) B,
        eBQ (complexLieHomOfHolomorphic qB hqB_diff X) = eAlg (eB X) := fun X ↦ by
      apply Subtype.ext
      have h1 : (fun z : ℂ ↦ complexLieExp (E := E ⧸ hZ.modelSubmodule) (G := G ⧸ Z)
          (z • (eBQ (complexLieHomOfHolomorphic qB hqB_diff X)).val)) =
          (fun z : ℂ ↦ complexLieExp (E := E ⧸ hZ.modelSubmodule) (G := G ⧸ Z)
            (z • (eAlg (eB X)).val)) := funext fun z ↦ by
        have hL : complexLieExp (E := E ⧸ hZ.modelSubmodule) (G := G ⧸ Z)
            (z • (eBQ (complexLieHomOfHolomorphic qB hqB_diff X)).val) =
            B_Q.subtype (qB (complexLieExp (E := hB.modelSubmodule) (G := B) (z • X))) := by
          rw [map_complexLieExp_hom qB hqB_diff, map_complexLieExp_hom B_Q.subtype
            hB_Q.mdifferentiable_subtypeVal, map_smul, map_smul]
          exact congrArg (fun W ↦ complexLieExp (z • W))
            (complexLieSubalgebraEquiv_val hB_Q _)
        have hR : complexLieExp (E := E ⧸ hZ.modelSubmodule) (G := G ⧸ Z)
            (z • (eAlg (eB X)).val) =
            q (B.subtype (complexLieExp (E := hB.modelSubmodule) (G := B) (z • X))) := by
          rw [map_complexLieExp_hom B.subtype hB.mdifferentiable_subtypeVal,
            map_complexLieExp_hom q hZ.mdifferentiable_quotientMk, map_smul, map_smul]
          exact congrArg (fun W ↦ complexLieExp (z • dq W))
            (complexLieSubalgebraEquiv_val hB X)
        rw [hL, hR]; rfl
      have hdiff := congrArg (fun f : ℂ → G ⧸ Z ↦
        tangentSpaceCast 𝓘(ℂ, E ⧸ hZ.modelSubmodule) (f 0) 1
          (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E ⧸ hZ.modelSubmodule) f 0
            ((NormedSpace.fromTangentSpace (𝕜 := ℂ) (0 : ℂ)).symm (1 : ℂ)))) h1
      exact (mfderiv_complexLieExp_smul_zero _).symm.trans
        (hdiff.trans (mfderiv_complexLieExp_smul_zero _))
    rw [show (complexLieHomOfHolomorphic qB hqB_diff : GroupLieAlgebra _ B → _) =
      eBQ.symm ∘ eAlg ∘ eB from funext fun X ↦ by
        rw [Function.comp_apply, Function.comp_apply, ← hcomm X, LieEquiv.symm_apply_apply]]
    exact eBQ.symm.bijective.comp (eAlg.bijective.comp eB.bijective)
  refine of_complexLieGroup_realCtx (E := hB.modelSubmodule) (G := B) ?_; intros
  refine of_complexLieGroup_realCtx (E := hB_Q.modelSubmodule) (G := B_Q) ?_; intros
  let φB := ({ toMonoidHom := qB, continuous_toFun := hqB_diff.continuous } : B →ₜ* B_Q)
    |>.toContMDiffMonoidMorphism 𝓘(ℝ, hB.modelSubmodule) 𝓘(ℝ, hB_Q.modelSubmodule)
  have hφB : (φB : B → B_Q) = qB := by ext; simp [φB]
  have hlieMap_bij : Function.Bijective (_root_.lieMap φB) := by
    let rB := realificationDerivationEquiv (E := hB.modelSubmodule) (G := B)
    let rBQ := realificationDerivationEquiv (E := hB_Q.modelSubmodule) (G := B_Q)
    rw [show (_root_.lieMap φB : _ → _) =
      rBQ ∘ complexLieHomOfHolomorphic qB hqB_diff ∘ rB.symm from funext fun D ↦ by
        simpa [φB, rB, rBQ] using lieMap_holomorphic_realDeriv qB hqB_diff (rB.symm D)]
    exact rBQ.bijective.comp (hdqB_bij.comp rB.symm.bijective)
  have hqB_bij : Function.Bijective qB :=
    hφB ▸ φB.bijective_of_lieMap_bijective_of_simplyConnectedSpace hlieMap_bij
  have hqB_open : IsOpenMap qB :=
    hφB ▸ (φB.isLocalHomeomorph_iff_lieMap_bijective.mpr hlieMap_bij).isOpenMap
  let eB_homeo : B ≃ₜ B_Q :=
    { toEquiv := Equiv.ofBijective qB hqB_bij
      continuous_toFun := hqB_diff.continuous
      continuous_invFun := continuous_def.mpr fun U hU ↦
        (Equiv.image_eq_preimage_symm (Equiv.ofBijective qB hqB_bij) U) ▸ hqB_open U hU }
  refine (hilgert_neeb_isComplexLinear_iff_totallyReal_and_semidirect hK).mpr
    ⟨hTR, B, hB_norm, hB, eB_homeo.toHomotopyEquiv.simplyConnectedSpace, hB_solv,
      fun g ↦ ?_, ?_⟩
  · obtain ⟨bq, hbq, lq, hlq, hgq⟩ := hmul_Q (q g)
    obtain ⟨b, hb⟩ := hqB_bij.2 ⟨bq, hbq⟩
    have hqb : q b.val = bq := congrArg Subtype.val hb
    refine ⟨b.val, b.property, b.val⁻¹ * g, ?_, (mul_inv_cancel_left b.val g).symm⟩
    rw [← hKstar_comap, Subgroup.mem_comap, map_mul, map_inv, hqb, hgq, inv_mul_cancel_left]
    exact hlq
  · rw [eq_bot_iff]; rintro g ⟨hgB, hgK⟩
    have hqg : q g ∈
        B_Q ⊓ complexSpanIntegralSubgroup (E ⧸ hZ.modelSubmodule) (G ⧸ Z) K_Q :=
      ⟨hB_le_pre hgB, hKstar_map ▸ ⟨g, hgK, rfl⟩⟩
    rw [hdisj_Q, Subgroup.mem_bot] at hqg
    have hb1 : qB ⟨g, hgB⟩ = qB 1 := Subtype.ext (by change q g = 1; exact hqg)
    exact congrArg Subtype.val (hqB_bij.1 hb1)

/-! ### 6. Unconditional non-degenerate quotient-linearizer instance -/

section LinearizerQuotientInstance

/-- Exact complex linearizer of the connected non-compact, non-linear complex Lie group
`ℂˣ × GaussianComplexTorus`: it equals `{1} × GaussianComplexTorus`. -/
theorem complexLinearizer_units_prod_gaussianComplexTorus :
    complexLinearizer (ℂ × ℂ) (ℂˣ × GaussianComplexTorus) =
      (⊥ : Subgroup ℂˣ).prod ⊤ := by
  let fstH := MonoidHom.fst ℂˣ GaussianComplexTorus
  let inrH := MonoidHom.inr ℂˣ GaussianComplexTorus
  have hfst_holo : MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) fstH :=
    mdifferentiable_fst_prodModel
  have hinr_holo : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) inrH :=
    mdifferentiable_prodMk_prodModel mdifferentiable_const mdifferentiable_id
  refine le_antisymm ?_ ?_
  · intro ⟨z, t⟩ hz
    have hz' : z ∈ complexLinearizer ℂ ℂˣ :=
      map_complexLinearizer_le fstH hfst_holo ⟨(z, t), hz, rfl⟩
    rw [complexLinearizer_eq_bot_of_isComplexLinearLieGroup isComplexLinearLieGroup_units_complex,
      Subgroup.mem_bot] at hz'
    exact ⟨hz', Subgroup.mem_top t⟩
  · rintro ⟨z, t⟩ hmem
    rw [Subgroup.mem_prod, Subgroup.mem_bot] at hmem; rcases hmem with ⟨rfl, -⟩
    have ht : t ∈ complexLinearizer ℂ GaussianComplexTorus := by
      rw [complexLinearizer_eq_top_of_compact_preconnected]; trivial
    exact map_complexLinearizer_le inrH hinr_holo ⟨t, ht, rfl⟩

/-- Unconditional standard-Lean-axioms non-degeneracy witness for
`hilgert_neeb_quotient_linearizer_isComplexLinear`: on the connected complex Lie group
`G = ℂˣ × GaussianComplexTorus`, `G` is not complex-linear and
`complexLinearizer (ℂ × ℂ) G` is infinite (not a finite central subgroup), yet
`G ⧸ complexLinearizer (ℂ × ℂ) G` is nontrivial, biholomorphically isomorphic to `ℂˣ`, and
complex-linear. -/
theorem isComplexLinearLieGroup_quotient_linearizer_units_prod_gaussianComplexTorus :
    let G := ℂˣ × GaussianComplexTorus
    let hL := isComplexLieSubgroup_complexLinearizer (E := ℂ × ℂ) (G := G)
    let _ := hL.quotientChartedSpace
    ConnectedSpace G ∧
      ¬ IsComplexLinearLieGroup (ℂ × ℂ) G ∧
      Infinite (complexLinearizer (ℂ × ℂ) G) ∧
      Nontrivial (G ⧸ complexLinearizer (ℂ × ℂ) G) ∧
      Nonempty
        (ComplexLieEquiv ((ℂ × ℂ) ⧸ hL.modelSubmodule)
          (G ⧸ complexLinearizer (ℂ × ℂ) G) ℂ ℂˣ) ∧
      IsComplexLinearLieGroup ((ℂ × ℂ) ⧸ hL.modelSubmodule)
        (G ⧸ complexLinearizer (ℂ × ℂ) G) := by
  let G := ℂˣ × GaussianComplexTorus; let L := complexLinearizer (ℂ × ℂ) G
  let hL := isComplexLieSubgroup_complexLinearizer (E := ℂ × ℂ) (G := G)
  let _ := hL.quotientChartedSpace
  have hconn_units : ConnectedSpace ℂˣ :=
    Function.Surjective.connectedSpace (α := ℂ)
      (f := fun z ↦ Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))
      (fun u ↦ ⟨Complex.log (u : ℂ), Units.ext (Complex.exp_log u.ne_zero)⟩)
      (Units.isEmbedding_val₀.isInducing.continuous_iff.mpr Complex.continuous_exp)
  have hconn_G : ConnectedSpace G := inferInstance
  let fstH := MonoidHom.fst ℂˣ GaussianComplexTorus
  let inrH := MonoidHom.inr ℂˣ GaussianComplexTorus
  have hfst_holo : MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) fstH :=
    mdifferentiable_fst_prodModel
  have hinr_holo : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) inrH :=
    mdifferentiable_prodMk_prodModel mdifferentiable_const mdifferentiable_id
  have hnotlin_G : ¬ IsComplexLinearLieGroup (ℂ × ℂ) G := fun hlin ↦
    not_isComplexLinearLieGroup_gaussianComplexTorus
      (IsComplexLinearLieGroup.of_injective_holomorphic inrH hinr_holo
        (fun _ _ h ↦ congrArg Prod.snd h) hlin)
  have hinf_torus : Infinite GaussianComplexTorus := by
    let _ : T2Space GaussianComplexTorus :=
      t2Space_of_complexLieGroup (E := ℂ) (n := ω) (G := GaussianComplexTorus)
    by_contra hnot; rw [not_infinite_iff_finite] at hnot
    let s : Set GaussianComplexTorus := {1}
    have hcl : IsClopen s :=
      ⟨isClosed_singleton, isClosed_compl_iff.mp (Set.toFinite sᶜ).isClosed⟩
    obtain h0 | huniv := isClopen_iff.mp hcl
    · exact (Set.singleton_nonempty _).ne_empty h0
    · obtain ⟨x, hx⟩ := exists_ne (1 : GaussianComplexTorus)
      exact hx (Set.mem_singleton_iff.mp (show x ∈ s from huniv.symm ▸ Set.mem_univ x))
  have hinf_L : Infinite L := by
    have hmem : ∀ t : GaussianComplexTorus, (1, t) ∈ L := fun t ↦ by
      dsimp only [L, G]
      rw [complexLinearizer_units_prod_gaussianComplexTorus, Subgroup.mem_prod]
      exact ⟨Subgroup.one_mem _, Subgroup.mem_top t⟩
    exact Infinite.of_injective (fun t : GaussianComplexTorus ↦ (⟨(1, t), hmem t⟩ : L))
      fun _ _ h ↦ congrArg (fun x : L ↦ x.val.2) h
  have hL_ker : L = fstH.ker := by
    dsimp only [L, G]; rw [complexLinearizer_units_prod_gaussianComplexTorus]
    ext ⟨z, t⟩; simp [fstH, Subgroup.mem_prod]
  let eMul : G ⧸ L ≃* ℂˣ := (QuotientGroup.quotientMulEquivOfEq hL_ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective fstH Prod.fst_surjective)
  have heMul_mk (p : G) : eMul (QuotientGroup.mk' L p) = p.1 := rfl
  have heMul_symm (z : ℂˣ) : eMul.symm z = QuotientGroup.mk' L (z, 1) := by
    apply eMul.injective; rw [eMul.apply_symm_apply]; exact (heMul_mk (z, 1)).symm
  let e : ComplexLieEquiv ((ℂ × ℂ) ⧸ hL.modelSubmodule) (G ⧸ L) ℂ ℂˣ :=
    { toMulEquiv := eMul
      mdifferentiable_toFun := hL.mdifferentiable_quotient_iff.mpr (by
        have hcomp : (fun p : G ↦ eMul (QuotientGroup.mk p)) = fstH := funext heMul_mk
        change MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ)
          (fun p : G ↦ eMul (QuotientGroup.mk p))
        rw [hcomp]; exact hfst_holo)
      mdifferentiable_invFun := by
        have hcomp : (eMul.symm : ℂˣ → G ⧸ L) =
            (QuotientGroup.mk' L) ∘ (fun z : ℂˣ ↦ (z, (1 : GaussianComplexTorus))) :=
          funext heMul_symm
        change MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, (ℂ × ℂ) ⧸ hL.modelSubmodule)
          (eMul.symm : ℂˣ → G ⧸ L)
        rw [hcomp]
        exact hL.mdifferentiable_quotientMk.comp
          (mdifferentiable_prodMk_prodModel mdifferentiable_id mdifferentiable_const) }
  have hnt_Q : Nontrivial (G ⧸ L) :=
    ⟨⟨e.symm 1, e.symm (-1), fun h ↦ by
      have h1 : (1 : ℂ) = -1 := by simpa using congrArg (fun q ↦ (e q : ℂ)) h
      norm_num at h1⟩⟩
  have hlin_Q : IsComplexLinearLieGroup ((ℂ × ℂ) ⧸ hL.modelSubmodule) (G ⧸ L) :=
    e.isComplexLinearLieGroup_iff.mpr isComplexLinearLieGroup_units_complex
  exact ⟨hconn_G, hnotlin_G, hinf_L, hnt_Q, ⟨e⟩, hlin_Q⟩

end LinearizerQuotientInstance

end PaperLib.ComplexLieGroup
