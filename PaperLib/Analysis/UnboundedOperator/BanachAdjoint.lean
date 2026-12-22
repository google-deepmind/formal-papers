/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Topology.Algebra.Module.LinearPMap

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Banach Dual Adjoints of Densely Defined Partial Linear Maps

Theory of the Banach dual adjoint `PaperLib.LinearPMap.dualAdjoint` for a densely defined partial
linear map `T : E →ₗ.[𝕜] F` between normed spaces over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`).

## Main definitions

* `PaperLib.LinearPMap.dualAdjointGraph`: the submodule of pairs `(ψ, η)` in
  `StrongDual 𝕜 F × StrongDual 𝕜 E` satisfying `ψ (T x) = η x` for all `x : T.domain`.
* `PaperLib.LinearPMap.dualAdjoint`: the Banach dual adjoint
  `StrongDual 𝕜 F →ₗ.[𝕜] StrongDual 𝕜 E` constructed via `(dualAdjointGraph T).toLinearPMap` when
  `Dense (T.domain : Set E)`.
* `PaperLib.LinearPMap.dyadicWeightDomain` and `PaperLib.LinearPMap.dyadicWeightOp`: the
  unbounded dyadic-weight operator `ℓ²(ℕ, ℝ) →ₗ.[ℝ] ℓ¹(ℕ, ℝ)` used in the sharpness
  counterexample.

## Main results

* `PaperLib.LinearPMap.dualAdjointGraph_def`, `PaperLib.LinearPMap.mem_dualAdjointGraph_iff`, and
  `PaperLib.LinearPMap.dualAdjointGraph_fst_eq_zero_snd`: graph characterization and
  single-valuedness of `PaperLib.LinearPMap.dualAdjointGraph`.
* `PaperLib.LinearPMap.dualAdjoint_def`, `PaperLib.LinearPMap.dualAdjoint_graph`,
  `PaperLib.LinearPMap.mem_dualAdjoint_graph_iff`,
  `PaperLib.LinearPMap.mem_dualAdjoint_domain_iff`,
  `PaperLib.LinearPMap.mem_dualAdjoint_domain_iff_continuous`,
  `PaperLib.LinearPMap.mem_dualAdjoint_domain_iff_exists_bound`,
  `PaperLib.LinearPMap.dualAdjoint_apply`, `PaperLib.LinearPMap.dualAdjoint_apply_eq`,
  `PaperLib.LinearPMap.dualAdjoint_apply_eq_iff`, `PaperLib.LinearPMap.dualAdjoint_antitone`,
  `PaperLib.LinearPMap.mem_ker_dualAdjoint_iff`,
  `PaperLib.LinearPMap.ker_dualAdjoint_eq_orthogonalBilin_range`,
  `PaperLib.LinearPMap.dualAdjoint_toPMap_of_dense`,
  `PaperLib.LinearPMap.dualAdjoint_toPMap_top`, `PaperLib.LinearPMap.dualAdjoint_isClosed`, and
  `PaperLib.LinearPMap.IsClosable.dualAdjoint_closure`: core API, closedness, and closure
  invariance of `PaperLib.LinearPMap.dualAdjoint`.
* `PaperLib.LinearPMap.IsClosed.dualAdjoint_domain_separatesPoints`: unconditional Hahn–Banach
  point separation on `F` for any closed densely defined operator
  (`(∀ ψ ∈ D(T'), ψ y = 0) → y = 0`), together with
  `PaperLib.LinearPMap.IsClosed.orthogonalBilin_dualAdjoint_domain_eq_bot`.
* `PaperLib.LinearPMap.IsClosed.dense_dualAdjoint_domain_of_reflexive`: Kato's theorem that the
  dual adjoint of a closed densely defined operator into a reflexive normed space has norm-dense
  domain in `StrongDual 𝕜 F`.
* `PaperLib.LinearPMap.dense_dyadicWeightOp_domain`,
  `PaperLib.LinearPMap.isClosed_dyadicWeightOp`,
  `PaperLib.LinearPMap.not_dense_dualAdjoint_dyadicWeightOp_domain`,
  `PaperLib.LinearPMap.surjective_inclusionInDoubleDual_lp_two`, and
  `PaperLib.LinearPMap.exists_isClosed_not_dense_dualAdjoint_domain_of_reflexive_domain`: concrete
  `[Nontrivial]` counterexample showing that reflexivity of the domain `E` alone (`ℓ²(ℕ, ℝ)`)
  does not imply norm-density of `D(T')` in `StrongDual ℝ F` when the codomain `F` (`ℓ¹(ℕ, ℝ)`)
  is non-reflexive.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Springer (1976), Chapter III, §5.5.
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill (1991), Chapter 13.
* Tadashi Matsumoto, T. J. Sullivan, *Images of Gaussian and other stochastic processes under
  closed, densely-defined, unbounded linear operators*, arXiv:2305.03594 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.LinearPMap

open Set Topology

section Definition

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]

/-- The graph submodule of the Banach dual adjoint of `T : E →ₗ.[𝕜] F`, consisting of pairs
`(ψ, η) : StrongDual 𝕜 F × StrongDual 𝕜 E` such that `ψ (T x) = η x` for all `x : T.domain`. -/
def dualAdjointGraph (T : E →ₗ.[𝕜] F) : Submodule 𝕜 (StrongDual 𝕜 F × StrongDual 𝕜 E) where
  carrier := {p | ∀ x : T.domain, p.1 (T x) = p.2 x}
  zero_mem' x := by simp
  add_mem' {p q} hp hq x := by simp [hp x, hq x]
  smul_mem' c {p} hp x := by simp [hp x]

/-- Set-level unfolding of `PaperLib.LinearPMap.dualAdjointGraph`. -/
theorem dualAdjointGraph_def (T : E →ₗ.[𝕜] F) :
    (dualAdjointGraph T : Set (StrongDual 𝕜 F × StrongDual 𝕜 E)) =
      {p | ∀ x : T.domain, p.1 (T x) = p.2 x} := by
  rfl

/-- Membership characterization for `PaperLib.LinearPMap.dualAdjointGraph`. -/
@[grind =]
theorem mem_dualAdjointGraph_iff (T : E →ₗ.[𝕜] F) (p : StrongDual 𝕜 F × StrongDual 𝕜 E) :
    p ∈ dualAdjointGraph T ↔ ∀ x : T.domain, p.1 (T x) = p.2 x :=
  Iff.rfl

/-- When `T` is densely defined, `(0, η) ∈ dualAdjointGraph T` forces `η = 0`, so the adjoint
graph is single-valued. -/
theorem dualAdjointGraph_fst_eq_zero_snd {T : E →ₗ.[𝕜] F} (hT : Dense (T.domain : Set E))
    {p : StrongDual 𝕜 F × StrongDual 𝕜 E} (hp : p ∈ dualAdjointGraph T) (hp1 : p.1 = 0) :
    p.2 = 0 := by
  refine ContinuousLinearMap.coeFn_injective ?_
  refine hT.denseRange_subtypeVal.equalizer p.2.continuous continuous_zero (funext fun x ↦ ?_)
  have hx' := (mem_dualAdjointGraph_iff T p).mp hp x
  simp only [hp1] at hx'
  exact hx'.symm

/-- The **Banach dual adjoint** `T' : StrongDual 𝕜 F →ₗ.[𝕜] StrongDual 𝕜 E` of a densely defined
partial linear map `T : E →ₗ.[𝕜] F`, defined from its graph `dualAdjointGraph T`. -/
noncomputable def dualAdjoint (T : E →ₗ.[𝕜] F) (_hT : Dense (T.domain : Set E)) :
    StrongDual 𝕜 F →ₗ.[𝕜] StrongDual 𝕜 E :=
  (dualAdjointGraph T).toLinearPMap

/-- Definitional unfolding of `PaperLib.LinearPMap.dualAdjoint` via `Submodule.toLinearPMap`. -/
theorem dualAdjoint_def (T : E →ₗ.[𝕜] F) (hT : Dense (T.domain : Set E)) :
    dualAdjoint T hT = (dualAdjointGraph T).toLinearPMap := by
  rfl

/-- The graph of `dualAdjoint T hT` equals `dualAdjointGraph T`. -/
@[simp]
theorem dualAdjoint_graph (T : E →ₗ.[𝕜] F) (hT : Dense (T.domain : Set E)) :
    (dualAdjoint T hT).graph = dualAdjointGraph T :=
  Submodule.toLinearPMap_graph_eq (dualAdjointGraph T)
    fun _ hx hx' ↦ dualAdjointGraph_fst_eq_zero_snd hT hx hx'

/-- Graph membership characterization for `PaperLib.LinearPMap.dualAdjoint`. -/
@[grind =]
theorem mem_dualAdjoint_graph_iff (T : E →ₗ.[𝕜] F) (hT : Dense (T.domain : Set E))
    (p : StrongDual 𝕜 F × StrongDual 𝕜 E) :
    p ∈ (dualAdjoint T hT).graph ↔ ∀ x : T.domain, p.1 (T x) = p.2 x := by
  rw [dualAdjoint_graph, mem_dualAdjointGraph_iff]

/-- Domain membership characterization for `PaperLib.LinearPMap.dualAdjoint` in terms of continuous
dual extensions on `E`. -/
@[grind =]
theorem mem_dualAdjoint_domain_iff (T : E →ₗ.[𝕜] F) (hT : Dense (T.domain : Set E))
    (ψ : StrongDual 𝕜 F) :
    ψ ∈ (dualAdjoint T hT).domain ↔ ∃ η : StrongDual 𝕜 E, ∀ x : T.domain, ψ (T x) = η x := by
  rw [_root_.LinearPMap.mem_domain_iff]
  exact exists_congr fun η ↦ mem_dualAdjoint_graph_iff T hT (ψ, η)

/-- Fundamental pairing identity of the Banach dual adjoint: `(T' ψ) x = ψ (T x)` for every
`ψ ∈ D(T')` and `x ∈ D(T)`. -/
@[simp, grind =]
theorem dualAdjoint_apply {T : E →ₗ.[𝕜] F} (hT : Dense (T.domain : Set E))
    (ψ : (dualAdjoint T hT).domain) (x : T.domain) :
    dualAdjoint T hT ψ (x : E) = (ψ : StrongDual 𝕜 F) (T x) := by
  have hmem : ((ψ : StrongDual 𝕜 F), dualAdjoint T hT ψ) ∈ (dualAdjoint T hT).graph :=
    (dualAdjoint T hT).mem_graph ψ
  exact ((mem_dualAdjoint_graph_iff T hT _).mp hmem x).symm

/-- Uniqueness characterization of `dualAdjoint T hT ψ`: any `η : StrongDual 𝕜 E` satisfying
`ψ (T x) = η x` on `T.domain` equals `dualAdjoint T hT ψ`. -/
theorem dualAdjoint_apply_eq {T : E →ₗ.[𝕜] F} (hT : Dense (T.domain : Set E))
    (ψ : (dualAdjoint T hT).domain) {η : StrongDual 𝕜 E}
    (hη : ∀ x : T.domain, (ψ : StrongDual 𝕜 F) (T x) = η x) :
    dualAdjoint T hT ψ = η := by
  have hmem : ((0 : StrongDual 𝕜 F), dualAdjoint T hT ψ - η) ∈ dualAdjointGraph T := by
    rw [mem_dualAdjointGraph_iff]
    intro x
    simp [hη x]
  exact sub_eq_zero.mp (dualAdjointGraph_fst_eq_zero_snd hT hmem rfl)

/-- Equivalence characterizing `dualAdjoint T hT ψ = η`. -/
theorem dualAdjoint_apply_eq_iff {T : E →ₗ.[𝕜] F} (hT : Dense (T.domain : Set E))
    (ψ : (dualAdjoint T hT).domain) (η : StrongDual 𝕜 E) :
    dualAdjoint T hT ψ = η ↔ ∀ x : T.domain, (ψ : StrongDual 𝕜 F) (T x) = η x :=
  ⟨fun h x ↦ h ▸ (dualAdjoint_apply hT ψ x).symm, dualAdjoint_apply_eq hT ψ⟩

/-- Extension reverses the Banach dual adjoint: if `T ≤ S`, then `S' ≤ T'`. -/
theorem dualAdjoint_antitone {T S : E →ₗ.[𝕜] F} (hT : Dense (T.domain : Set E))
    (hS : Dense (S.domain : Set E)) (hTS : T ≤ S) :
    dualAdjoint S hS ≤ dualAdjoint T hT := by
  refine _root_.LinearPMap.le_of_le_graph ?_
  rw [dualAdjoint_graph, dualAdjoint_graph]
  intro p hp x
  have hx := (mem_dualAdjointGraph_iff S p).mp hp ⟨(x : E), hTS.1 x.property⟩
  rwa [← hTS.2 rfl] at hx

/-- Kernel membership characterization for `PaperLib.LinearPMap.dualAdjoint`: `ψ ∈ ker T'` iff `ψ`
annihilates `range T`. -/
theorem mem_ker_dualAdjoint_iff {T : E →ₗ.[𝕜] F} (hT : Dense (T.domain : Set E))
    (ψ : StrongDual 𝕜 F) :
    ψ ∈ (dualAdjoint T hT).ker ↔ ∀ x : T.domain, ψ (T x) = 0 := by
  rw [_root_.LinearPMap.mem_ker_iff]
  constructor
  · rintro ⟨φ, rfl, hφ⟩ x
    have h0 := dualAdjoint_apply hT φ x
    rw [hφ, _root_.zero_apply] at h0
    exact h0.symm
  · intro hψ
    have hdom : ψ ∈ (dualAdjoint T hT).domain :=
      (mem_dualAdjoint_domain_iff T hT ψ).mpr ⟨0, fun x ↦ by simp [hψ x]⟩
    refine ⟨⟨ψ, hdom⟩, rfl, dualAdjoint_apply_eq hT ⟨ψ, hdom⟩ fun x ↦ by simp [hψ x]⟩

/-- The kernel of `dualAdjoint T hT` is the continuous annihilator of the range of `T`. -/
theorem ker_dualAdjoint_eq_orthogonalBilin_range {T : E →ₗ.[𝕜] F}
    (hT : Dense (T.domain : Set E)) :
    (dualAdjoint T hT).ker =
      (LinearMap.range T.toFun).orthogonalBilin (topDualPairing 𝕜 F).flip := by
  ext ψ
  rw [mem_ker_dualAdjoint_iff hT, Submodule.mem_orthogonalBilin]
  simp only [LinearMap.mem_range, LinearMap.flip_apply, topDualPairing_apply,
    forall_exists_index, forall_apply_eq_imp_iff, _root_.LinearPMap.toFun_eq_coe]

/-- For a bounded operator `L : E →L[𝕜] F` restricted to a dense submodule `p`, the Banach dual
adjoint equals the bounded precomposition adjoint `ContinuousLinearMap.precomp 𝕜 L`. -/
theorem dualAdjoint_toPMap_of_dense (L : E →L[𝕜] F) {p : Submodule 𝕜 E}
    (hp : Dense ((L.toLinearMap.toPMap p).domain : Set E)) :
    dualAdjoint (L.toLinearMap.toPMap p) hp =
      (ContinuousLinearMap.precomp 𝕜 L : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).toLinearMap.toPMap
        ⊤ := by
  refine _root_.LinearPMap.ext ?_ fun ψ h1 h2 ↦ ?_
  · ext ψ
    simp only [mem_dualAdjoint_domain_iff, LinearMap.toPMap_domain, Submodule.mem_top, iff_true]
    refine ⟨ψ.comp L, fun x ↦ ?_⟩
    simp [LinearMap.toPMap_apply]
  · refine dualAdjoint_apply_eq hp ⟨ψ, h1⟩ fun x ↦ ?_
    rfl

/-- The Banach dual adjoint of a globally defined bounded linear operator `L : E →L[𝕜] F`
(viewed as `L.toLinearMap.toPMap ⊤`) equals `ContinuousLinearMap.precomp 𝕜 L`. -/
@[simp]
theorem dualAdjoint_toPMap_top (L : E →L[𝕜] F)
    (hL : Dense ((L.toLinearMap.toPMap ⊤).domain : Set E) := by
      rw [LinearMap.toPMap_domain, Submodule.top_coe]; exact dense_univ) :
    dualAdjoint (L.toLinearMap.toPMap ⊤) hL =
      (ContinuousLinearMap.precomp 𝕜 L : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).toLinearMap.toPMap
        ⊤ :=
  dualAdjoint_toPMap_of_dense L hL

end Definition

section ClosedAndDomain

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The Banach dual adjoint `dualAdjoint T hT` is always a closed partial linear map. -/
theorem dualAdjoint_isClosed (T : E →ₗ.[𝕜] F) (hT : Dense (T.domain : Set E)) :
    (dualAdjoint T hT).IsClosed := by
  rw [_root_.LinearPMap.IsClosed, dualAdjoint_graph]
  have heq : (dualAdjointGraph T : Set (StrongDual 𝕜 F × StrongDual 𝕜 E)) =
      ⋂ x : T.domain, {p | p.1 (T x) = p.2 x} := by
    ext p
    simp [mem_dualAdjointGraph_iff]
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_eq ?_ ?_
  · exact (ContinuousLinearMap.apply 𝕜 𝕜 (T x)).continuous.comp continuous_fst
  · exact (ContinuousLinearMap.apply 𝕜 𝕜 (x : E)).continuous.comp continuous_snd

/-- Taking the closure of a closable densely defined operator preserves its Banach dual adjoint. -/
theorem IsClosable.dualAdjoint_closure {T : E →ₗ.[𝕜] F} (hTc : T.IsClosable)
    (hT : Dense (T.domain : Set E)) :
    dualAdjoint T.closure (hT.mono T.le_closure.1) = dualAdjoint T hT := by
  refine _root_.LinearPMap.eq_of_eq_graph ?_
  rw [dualAdjoint_graph, dualAdjoint_graph]
  refine le_antisymm (fun p hp x ↦ ?_) fun p hp ↦ ?_
  · have hx := (mem_dualAdjointGraph_iff T.closure p).mp hp ⟨(x : E), T.le_closure.1 x.property⟩
    rwa [← T.le_closure.2 rfl] at hx
  · let Φ : E × F → 𝕜 := fun q ↦ p.1 q.2 - p.2 q.1
    have hΦ : Continuous Φ :=
      (p.1.continuous.comp continuous_snd).sub (p.2.continuous.comp continuous_fst)
    have hsub : (T.graph : Set (E × F)) ⊆ Φ ⁻¹' {0} := by
      rintro q hq
      obtain ⟨x, hx1, hx2⟩ := T.mem_graph_iff.mp hq
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Φ, ← hx1, ← hx2, sub_eq_zero]
      exact (mem_dualAdjointGraph_iff T p).mp hp x
    have hcl : (T.closure.graph : Set (E × F)) ⊆ Φ ⁻¹' {0} := by
      rw [← hTc.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
      exact closure_minimal hsub (isClosed_singleton.preimage hΦ)
    intro x
    have hx := hcl (T.closure.mem_graph x)
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Φ, sub_eq_zero] at hx
    exact hx

variable [CompleteSpace 𝕜]

/-- A functional `ψ : StrongDual 𝕜 F` belongs to the domain of `dualAdjoint T hT` if and only if
`x ↦ ψ (T x)` is continuous on `T.domain`. -/
theorem mem_dualAdjoint_domain_iff_continuous (T : E →ₗ.[𝕜] F) (hT : Dense (T.domain : Set E))
    (ψ : StrongDual 𝕜 F) :
    ψ ∈ (dualAdjoint T hT).domain ↔ Continuous ((ψ : F →ₗ[𝕜] 𝕜).comp T.toFun) := by
  rw [mem_dualAdjoint_domain_iff]
  constructor
  · rintro ⟨η, hη⟩
    have heq : ⇑((ψ : F →ₗ[𝕜] 𝕜).comp T.toFun) = η ∘ T.domain.subtype :=
      funext fun x ↦ hη x
    rw [heq]
    exact η.continuous.comp continuous_subtypeVal
  · intro hcont
    let f : StrongDual 𝕜 T.domain := ⟨(ψ : F →ₗ[𝕜] 𝕜).comp T.toFun, hcont⟩
    refine ⟨f.extend T.domain.subtypeL, fun x ↦ ?_⟩
    have hdense : DenseRange T.domain.subtypeL := hT.denseRange_subtypeVal
    have hind : IsUniformInducing T.domain.subtypeL :=
      isUniformEmbedding_subtypeVal.isUniformInducing
    exact (ContinuousLinearMap.extend_eq f hdense hind x).symm

/-- A functional `ψ : StrongDual 𝕜 F` belongs to the domain of `dualAdjoint T hT` if and only if
`x ↦ ψ (T x)` is bounded on `T.domain` relative to the norm on `E`. -/
theorem mem_dualAdjoint_domain_iff_exists_bound (T : E →ₗ.[𝕜] F)
    (hT : Dense (T.domain : Set E)) (ψ : StrongDual 𝕜 F) :
    ψ ∈ (dualAdjoint T hT).domain ↔ ∃ C : ℝ, ∀ x : T.domain, ‖ψ (T x)‖ ≤ C * ‖(x : E)‖ := by
  rw [mem_dualAdjoint_domain_iff_continuous]
  constructor
  · intro hcont
    obtain ⟨C, _, hC⟩ := SemilinearMapClass.bound_of_continuous ((ψ : F →ₗ[𝕜] 𝕜).comp T.toFun)
      hcont
    exact ⟨C, hC⟩
  · rintro ⟨C, hC⟩
    exact AddMonoidHomClass.continuous_of_bound ((ψ : F →ₗ[𝕜] 𝕜).comp T.toFun) C hC

end ClosedAndDomain

section HahnBanachAndKato

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Unconditional point separation for the Banach dual adjoint.** If `T : E →ₗ.[𝕜] F` is closed
and densely defined, then `(dualAdjoint T hT).domain` separates the points of `F`: any `y : F`
annihilated by every `ψ ∈ (dualAdjoint T hT).domain` must vanish. -/
theorem IsClosed.dualAdjoint_domain_separatesPoints {T : E →ₗ.[𝕜] F} (hTc : T.IsClosed)
    (hT : Dense (T.domain : Set E)) (y : F)
    (hy : ∀ ψ ∈ (dualAdjoint T hT).domain, ψ y = 0) : y = 0 := by
  by_contra hy0
  have hygraph : ((0 : E), y) ∉ (T.graph : Set (E × F)) := fun hmem ↦
    hy0 (T.graph_fst_eq_zero_snd hmem rfl)
  let : NormedSpace ℝ (E × F) := .restrictScalars ℝ 𝕜 (E × F)
  have : IsScalarTower ℝ 𝕜 (E × F) := .restrictScalars ℝ 𝕜 (E × F)
  have hconv : Convex ℝ (T.graph : Set (E × F)) := (T.graph.restrictScalars ℝ).convex
  obtain ⟨Φ, u, hgraph, hysep⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hconv hTc hygraph
  have hzero : ∀ p ∈ T.graph, Φ p = 0 := by
    intro p hp
    by_contra hp0
    let c : 𝕜 := (u : 𝕜) * (Φ p)⁻¹
    have hre : RCLike.re (Φ (c • p)) = u := by
      rw [Φ.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hp0, mul_one,
        RCLike.ofReal_re]
    exact (hre.symm ▸ (hgraph (c • p) (T.graph.smul_mem c hp))).false
  let φ : StrongDual 𝕜 E := Φ.comp (ContinuousLinearMap.inl 𝕜 E F)
  let ψ : StrongDual 𝕜 F := Φ.comp (ContinuousLinearMap.inr 𝕜 E F)
  have hψ_dom : ψ ∈ (dualAdjoint T hT).domain := by
    rw [mem_dualAdjoint_domain_iff]
    refine ⟨-φ, fun x ↦ ?_⟩
    have hpx := hzero ((x : E), T x) (T.mem_graph x)
    have hsplit : ((x : E), T x) =
        ContinuousLinearMap.inl 𝕜 E F (x : E) + ContinuousLinearMap.inr 𝕜 E F (T x) := by
      ext <;> simp
    rw [hsplit, Φ.map_add] at hpx
    change φ (x : E) + ψ (T x) = 0 at hpx
    rw [_root_.neg_apply]
    exact eq_neg_of_add_eq_zero_right hpx
  have hψy : ψ y = 0 := hy ψ hψ_dom
  have hΦy : Φ (0, y) = 0 := by
    change Φ (ContinuousLinearMap.inr 𝕜 E F y) = 0
    exact hψy
  have h0lt : 0 < u := by
    simpa using hgraph 0 T.graph.zero_mem
  have hult : u < 0 := by
    simpa [hΦy] using hysep
  exact (h0lt.trans hult).false

/-- For a closed densely defined operator `T : E →ₗ.[𝕜] F`, the preannihilator of
`(dualAdjoint T hT).domain` in `F` is `⊥`. -/
theorem IsClosed.orthogonalBilin_dualAdjoint_domain_eq_bot {T : E →ₗ.[𝕜] F}
    (hTc : T.IsClosed) (hT : Dense (T.domain : Set E)) :
    (dualAdjoint T hT).domain.orthogonalBilin (topDualPairing 𝕜 F) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  rw [Submodule.mem_orthogonalBilin] at hy
  exact IsClosed.dualAdjoint_domain_separatesPoints hTc hT y fun ψ hψ ↦ hy ψ hψ

/-- **Kato's norm-density theorem.** If `T : E →ₗ.[𝕜] F` is closed, densely defined, and its
codomain `F` is reflexive, then `(dualAdjoint T hT).domain` is norm-dense in `StrongDual 𝕜 F`. -/
theorem IsClosed.dense_dualAdjoint_domain_of_reflexive {T : E →ₗ.[𝕜] F}
    (hTc : T.IsClosed) (hT : Dense (T.domain : Set E))
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 F)) :
    Dense ((dualAdjoint T hT).domain : Set (StrongDual 𝕜 F)) := by
  rw [Submodule.dense_iff_orthogonalBilin_topDualPairing_flip_eq_bot, Submodule.eq_bot_iff]
  intro Φ hΦ
  rw [Submodule.mem_orthogonalBilin] at hΦ
  obtain ⟨y, rfl⟩ := hF Φ
  have hy0 : y = 0 := IsClosed.dualAdjoint_domain_separatesPoints hTc hT y fun ψ hψ ↦ by
    have h := hΦ ψ hψ
    simpa only [LinearMap.flip_apply, topDualPairing_apply,
      NormedSpace.dual_def] using h
  rw [hy0, ContinuousLinearMap.map_zero]

end HahnBanachAndKato

section Counterexample

open scoped ENNReal lp

/-- Domain of the dyadic-weight operator `ℓ²(ℕ, ℝ) →ₗ.[ℝ] ℓ¹(ℕ, ℝ)`, consisting of sequences
`x ∈ ℓ²(ℕ, ℝ)` for which `(2 ^ n * x n)` lies in `ℓ¹(ℕ, ℝ)`. -/
noncomputable def dyadicWeightDomain : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {x | Memℓp (fun n ↦ (2 : ℝ) ^ n * x n) 1}
  zero_mem' := by
    change Memℓp (fun n ↦ (2 : ℝ) ^ n * (0 : lp (fun _ : ℕ ↦ ℝ) 2) n) 1
    have h0 : (fun n : ℕ ↦ (2 : ℝ) ^ n * (0 : lp (fun _ : ℕ ↦ ℝ) 2) n) = 0 := by
      ext n
      simp
    rw [h0]
    exact zero_memℓp
  add_mem' {x y} hx hy := by
    have hadd : (fun n ↦ (2 : ℝ) ^ n * (x + y) n) =
        (fun n ↦ (2 : ℝ) ^ n * x n) + fun n ↦ (2 : ℝ) ^ n * y n := by
      ext n
      simp [mul_add]
    change Memℓp (fun n ↦ (2 : ℝ) ^ n * (x + y) n) 1
    rw [hadd]
    exact hx.add hy
  smul_mem' c {x} hx := by
    have hsmul : (fun n ↦ (2 : ℝ) ^ n * (c • x) n) =
        c • fun n ↦ (2 : ℝ) ^ n * x n := by
      ext n
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    change Memℓp (fun n ↦ (2 : ℝ) ^ n * (c • x) n) 1
    rw [hsmul]
    exact hx.const_smul c

/-- Set-level unfolding of `PaperLib.LinearPMap.dyadicWeightDomain`. -/
theorem dyadicWeightDomain_def :
    (dyadicWeightDomain : Set (lp (fun _ : ℕ ↦ ℝ) 2)) =
      {x | Memℓp (fun n ↦ (2 : ℝ) ^ n * x n) 1} := by
  rfl

/-- Membership characterization for `PaperLib.LinearPMap.dyadicWeightDomain`. -/
@[simp, grind =]
theorem mem_dyadicWeightDomain_iff (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    x ∈ dyadicWeightDomain ↔ Memℓp (fun n ↦ (2 : ℝ) ^ n * x n) 1 :=
  Iff.rfl

/-- The unbounded dyadic-weight operator `T : ℓ²(ℕ, ℝ) →ₗ.[ℝ] ℓ¹(ℕ, ℝ)` sending `x` to
`(2 ^ n * x n)_n`. -/
noncomputable def dyadicWeightOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 where
  domain := dyadicWeightDomain
  toFun :=
    { toFun := fun x ↦ ⟨fun n ↦ (2 : ℝ) ^ n * (x : lp (fun _ : ℕ ↦ ℝ) 2) n, x.property⟩
      map_add' := fun x y ↦ by
        ext n
        change (2 : ℝ) ^ n * (x + y : lp (fun _ : ℕ ↦ ℝ) 2) n =
          (2 : ℝ) ^ n * (x : lp (fun _ : ℕ ↦ ℝ) 2) n +
          (2 : ℝ) ^ n * (y : lp (fun _ : ℕ ↦ ℝ) 2) n
        simp [mul_add]
      map_smul' := fun c x ↦ by
        ext n
        change (2 : ℝ) ^ n * (c • (x : lp (fun _ : ℕ ↦ ℝ) 2)) n =
          c * ((2 : ℝ) ^ n * (x : lp (fun _ : ℕ ↦ ℝ) 2) n)
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring }

/-- Domain of `PaperLib.LinearPMap.dyadicWeightOp`. -/
@[simp]
theorem dyadicWeightOp_domain : dyadicWeightOp.domain = dyadicWeightDomain := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.LinearPMap.dyadicWeightOp`. -/
@[simp, grind =]
theorem dyadicWeightOp_apply (x : dyadicWeightOp.domain) (n : ℕ) :
    dyadicWeightOp x n = (2 : ℝ) ^ n * (x : lp (fun _ : ℕ ↦ ℝ) 2) n := by
  rfl

private theorem single_mem_dyadicWeightOp_domain (n : ℕ) (a : ℝ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 n a ∈ dyadicWeightOp.domain := by
  rw [dyadicWeightOp_domain, mem_dyadicWeightDomain_iff]
  have heq : (fun k ↦ (2 : ℝ) ^ k * lp.single (E := fun _ : ℕ ↦ ℝ) 2 n a k) =
      (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n ((2 : ℝ) ^ n * a) : ℕ → ℝ) := by
    ext k
    by_cases h : k = n
    · subst h
      simp [lp.single_apply]
    · simp [lp.single_apply, h]
  rw [heq]
  exact lp.memℓp _

/-- The dyadic-weight operator `dyadicWeightOp` is densely defined in `ℓ²(ℕ, ℝ)`. -/
theorem dense_dyadicWeightOp_domain :
    Dense (dyadicWeightOp.domain : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) x)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem _ fun n _ ↦ single_mem_dyadicWeightOp_domain n (x n)

/-- The dyadic-weight operator `dyadicWeightOp` has a closed graph in `ℓ²(ℕ, ℝ) × ℓ¹(ℕ, ℝ)`. -/
theorem isClosed_dyadicWeightOp : dyadicWeightOp.IsClosed := by
  rw [_root_.LinearPMap.IsClosed]
  have heq : (dyadicWeightOp.graph : Set (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 1)) =
      ⋂ n : ℕ, {p | p.2 n = (2 : ℝ) ^ n * p.1 n} := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, _root_.LinearPMap.mem_graph_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, rfl, rfl⟩ n
      exact (dyadicWeightOp_apply z n).symm
    · intro h
      have hx : x ∈ dyadicWeightOp.domain := by
        rw [dyadicWeightOp_domain, mem_dyadicWeightDomain_iff]
        have hfun : (fun n ↦ (2 : ℝ) ^ n * x n) = ⇑y := funext fun n ↦ (h n).symm
        rw [hfun]
        exact lp.memℓp y
      refine ⟨⟨x, hx⟩, rfl, lp.ext (funext fun n ↦ ?_)⟩
      exact (dyadicWeightOp_apply ⟨x, hx⟩ n).trans (h n).symm
  rw [heq]
  refine isClosed_iInter fun n ↦ isClosed_eq ?_ ?_
  · exact (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n).continuous.comp continuous_snd
  · exact continuous_const.mul ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.comp continuous_fst)

/-- **Sharpness counterexample (codomain non-reflexive).** The Banach dual adjoint of the closed
densely defined operator `dyadicWeightOp : ℓ²(ℕ, ℝ) →ₗ.[ℝ] ℓ¹(ℕ, ℝ)` does not have norm-dense
domain in `StrongDual ℝ ℓ¹(ℕ, ℝ)`, even though the domain space `ℓ²(ℕ, ℝ)` is reflexive. -/
theorem not_dense_dualAdjoint_dyadicWeightOp_domain :
    ¬ Dense ((dualAdjoint dyadicWeightOp dense_dyadicWeightOp_domain).domain :
      Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))) := by
  intro hdense
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun n ↦ lp.single 1 n (1 : ℝ)
  have he_norm (n : ℕ) : ‖e n‖ = 1 := by
    simp [e, lp.norm_single]
  let σ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := lp.tsumCLM ℝ ℕ ℝ
  have hσ (n : ℕ) : σ (e n) = 1 := by
    simp only [σ, e, lp.tsumCLM_apply, lp.coeFn_single]
    exact tsum_pi_single n (1 : ℝ)
  obtain ⟨ψ, hψ_dist, hψ_mem⟩ := Metric.dense_iff.mp hdense σ 1 zero_lt_one
  rw [Metric.mem_ball] at hψ_dist
  rw [SetLike.mem_coe, mem_dualAdjoint_domain_iff] at hψ_mem
  obtain ⟨η, hη⟩ := hψ_mem
  have hdecay (n : ℕ) : |ψ (e n)| ≤ ‖η‖ * (2⁻¹ : ℝ) ^ n := by
    let xn : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (1 : ℝ)
    have hxn_mem : xn ∈ dyadicWeightOp.domain := single_mem_dyadicWeightOp_domain n 1
    have hTx : dyadicWeightOp ⟨xn, hxn_mem⟩ = ((2 : ℝ) ^ n) • e n := by
      ext k
      rw [dyadicWeightOp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hkn : k = n
      · subst hkn
        simp [xn, e, lp.single_apply]
      · simp [xn, e, lp.single_apply, hkn]
    have hpair : (2 : ℝ) ^ n * ψ (e n) = η xn := by
      have h := hη ⟨xn, hxn_mem⟩
      rw [hTx, ContinuousLinearMap.map_smul, smul_eq_mul] at h
      exact h
    have hxn_norm : ‖xn‖ = 1 := by
      simp [xn]
    have hη_bound : |η xn| ≤ ‖η‖ := by
      simpa [hxn_norm] using η.le_opNorm xn
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc |ψ (e n)| = |(2 : ℝ) ^ n * ψ (e n)| / (2 : ℝ) ^ n := by
          rw [abs_mul, abs_of_pos h2pos, mul_div_cancel_left₀ _ h2pos.ne']
      _ = |η xn| / (2 : ℝ) ^ n := by rw [hpair]
      _ ≤ ‖η‖ / (2 : ℝ) ^ n := by gcongr
      _ = ‖η‖ * (2⁻¹ : ℝ) ^ n := by rw [div_eq_mul_inv, inv_pow]
  have htend_zero : Filter.Tendsto (fun n : ℕ ↦ ‖η‖ * (2⁻¹ : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul ‖η‖
  have hge (n : ℕ) : 1 - ‖η‖ * (2⁻¹ : ℝ) ^ n ≤ dist ψ σ := by
    have h1 : 1 - |ψ (e n)| ≤ |σ (e n) - ψ (e n)| := by
      rw [hσ n]
      have htri := abs_sub_le (1 : ℝ) (ψ (e n)) 0
      simpa only [sub_zero, abs_one] using sub_le_iff_le_add.mpr htri
    have h2 : |σ (e n) - ψ (e n)| ≤ ‖σ - ψ‖ := by
      simpa only [_root_.sub_apply, Real.norm_eq_abs, he_norm n, mul_one] using
        (σ - ψ).le_opNorm (e n)
    rw [dist_eq_norm, norm_sub_rev]
    linarith [hdecay n]
  have h1le : 1 ≤ dist ψ σ := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ 1 - ‖η‖ * (2⁻¹ : ℝ) ^ n) Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub htend_zero
    exact le_of_tendsto_of_tendsto' htend tendsto_const_nhds hge
  exact h1le.not_gt hψ_dist

/-- The real Hilbert space `ℓ²(ℕ, ℝ)` is reflexive, proved directly from the Fréchet–Riesz
isomorphism `InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`. -/
theorem surjective_inclusionInDoubleDual_lp_two :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro Φ
  let e := InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let ψ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    Φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨e.symm ψ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  rw [NormedSpace.dual_def, ← e.apply_symm_apply f, InnerProductSpace.toDual_apply_apply,
    real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rfl

/-- **Existence form of the sharpness counterexample.** There exist nontrivial Banach spaces `E`
and `F`, with `E` reflexive, and a closed densely defined partial linear map `T : E →ₗ.[ℝ] F` whose
Banach dual adjoint does not have norm-dense domain in `StrongDual ℝ F`. -/
theorem exists_isClosed_not_dense_dualAdjoint_domain_of_reflexive_domain :
    ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : CompleteSpace E) (_ : CompleteSpace F)
      (_ : Nontrivial E) (_ : Nontrivial F)
      (T : E →ₗ.[ℝ] F) (hT : Dense (T.domain : Set E)),
      T.IsClosed ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ∧
      ¬ Dense ((dualAdjoint T hT).domain : Set (StrongDual ℝ F)) := by
  refine ⟨lp (fun _ : ℕ ↦ ℝ) 2, lp (fun _ : ℕ ↦ ℝ) 1, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, dyadicWeightOp,
    dense_dyadicWeightOp_domain, isClosed_dyadicWeightOp,
    surjective_inclusionInDoubleDual_lp_two,
    not_dense_dualAdjoint_dyadicWeightOp_domain⟩
  · exact ⟨⟨lp.single 2 0 1, 0, fun h ↦ by
      have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0) h
      simp [lp.single_apply] at h0⟩⟩
  · exact ⟨⟨lp.single 1 0 1, 0, fun h ↦ by
      have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 1 ↦ x 0) h
      simp [lp.single_apply] at h0⟩⟩

end Counterexample

end PaperLib.LinearPMap
