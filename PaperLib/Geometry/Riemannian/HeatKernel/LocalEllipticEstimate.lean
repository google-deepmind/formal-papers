/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HeatKernel.LocalElliptic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Quantitative Local Elliptic Estimates on Riemannian Manifolds

Provides smoothness of `laplaceBeltrami` and its iterates on open sets, a quantitative local
`L²`-to-`C^j` elliptic estimate in Euclidean chart coordinates whose constant and iteration count
depend only on the chart ball and derivative order (independent of any ambient domain), and a
Parseval derivative bound for exponentially damped eigenfunction expansions.

All results are proved under standard Lean axioms.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Bundle FiberBundle Filter Matrix MeasureTheory Metric Module Riemannian.Tensor Set
  TauCeti TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal
  RealInnerProductSpace Topology

namespace PaperLib.RiemannianGeometry

/-! ### Section 1: Smoothness of `laplaceBeltrami` and its iterates on open sets -/

section SmoothLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On an open subset `U` of a smooth Riemannian manifold, the Laplace–Beltrami operator maps
`C^∞` functions on `U` to `C^∞` functions on `U`. -/
theorem contMDiffOn_laplaceBeltrami {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) ∞ u U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (laplaceBeltrami I u) U := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgrad : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ((∞ : ℕ∞ω) + 1)
      (fun y ↦ TotalSpace.mk' E y (mgradient I u y)) U := fun x hx ↦ by
    have hg := contMDiffAt_mgradient (I := I) (n := ∞)
      (by simpa using hu.contMDiffAt (hU.mem_nhds hx))
    simpa only [show ((∞ : ℕ∞ω) + 1) = (∞ : ℕ∞ω) by simp] using hg.contMDiffWithinAt
  have hA := CovariantDerivative.contMDiffOn_leviCivitaConnection (n := ∞) (m := ∞) (k := ∞)
    hU (by simp) (by simp) hgrad
  intro x hx
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) x
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have hUe_open : IsOpen (U ∩ e.baseSet) := hU.inter e.open_baseSet
  have heh : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y ↦ (eh ⟨y, CovariantDerivative.leviCivitaConnection I M (mgradient I u) y⟩).2)
      (U ∩ e.baseSet) := by
    rw [← eh.contMDiffOn_section_iff hUe_open (inter_subset_right.trans (by simp [eh]))]
    exact hA.mono inter_subset_left
  have ht : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ TauCeti.traceCLM ℝ E
      ((eh ⟨y, CovariantDerivative.leviCivitaConnection I M (mgradient I u) y⟩).2))
      (U ∩ e.baseSet) := ContMDiffOn.clm_apply contMDiffOn_const heh
  have hEq : ∀ y ∈ U ∩ e.baseSet, TauCeti.traceCLM ℝ E
      ((eh ⟨y, CovariantDerivative.leviCivitaConnection I M (mgradient I u) y⟩).2) =
      laplaceBeltrami I u y := fun y hy ↦ by
    let L := e.continuousLinearEquivAt ℝ y hy.2
    have hconj : (eh ⟨y, CovariantDerivative.leviCivitaConnection I M (mgradient I u) y⟩).2 =
        L.toContinuousLinearMap.comp
          ((CovariantDerivative.leviCivitaConnection I M (mgradient I u) y).comp
            L.symm.toContinuousLinearMap) := by
      ext v; simp [eh, L, Bundle.Trivialization.continuousLinearMap_apply,
        Bundle.Trivialization.symm_continuousLinearEquivAt_eq',
        e.continuousLinearMapAt_apply_of_mem ℝ hy.2]
    rw [hconj, TauCeti.traceCLM_apply, laplaceBeltrami_def, divergence_def]
    exact LinearMap.trace_conj' _ L.toLinearEquiv
  exact ((ht.congr (fun y hy ↦ (hEq y hy).symm)).contMDiffAt
    (hUe_open.mem_nhds ⟨hx, mem_baseSet_trivializationAt E (TangentSpace I) x⟩)).contMDiffWithinAt

/-- Iterates of `-laplaceBeltrami` preserve smoothness on an open set `U`. -/
theorem contMDiffOn_iterated_neg_laplaceBeltrami {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) ∞ u U) (i : ℕ) :
    ContMDiffOn I 𝓘(ℝ) ∞ ((fun f ↦ -laplaceBeltrami I f)^[i] u) U := by
  induction i with
  | zero => exact hu
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (contMDiffOn_laplaceBeltrami hU ih).neg

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Finite real linear combinations of smooth functions on `U` are smooth on `U`. -/
private lemma contMDiffOn_sum_const_mul {U : Set M} {φ : ℕ → M → ℝ}
    (hφ : ∀ k, ContMDiffOn I 𝓘(ℝ) ∞ (φ k) U) (F : Finset ℕ) (c : ℕ → ℝ) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ ∑ k ∈ F, c k * φ k x) U := by
  classical
  refine Finset.induction_on F (by simpa using contMDiffOn_const) fun a s ha ih ↦ ?_
  have heq : (fun x ↦ ∑ k ∈ insert a s, c k * φ k x) =
      fun x ↦ c a * φ a x + ∑ k ∈ s, c k * φ k x := by ext x; exact Finset.sum_insert ha
  rw [heq]; exact (contMDiffOn_const.mul (hφ a)).add ih

/-- Locality of `laplaceBeltrami` for `C²` functions agreeing on a neighborhood of `x`. -/
private lemma laplaceBeltrami_congr_of_eventuallyEq {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hfg : f =ᶠ[𝓝 x] g) :
    laplaceBeltrami I f x = laplaceBeltrami I g x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hg : ContMDiffAt I 𝓘(ℝ) 2 g x := hf.congr_of_eventuallyEq hfg.symm
  have hgrad {u : M → ℝ} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
      MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I u y⟩ : TangentBundle I M)) x :=
    (contMDiffAt_mgradient (I := I) (n := 1)
      (by simpa only [one_add_one_eq_two] using hu)).mdifferentiableAt (by simp)
  have hev : ∀ᶠ y in 𝓝 x, mgradient I f y = mgradient I g y := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy
    apply ext_inner_right ℝ; intro v; rw [inner_mgradient, inner_mgradient, hy.mvfderiv_eq]
  have hcov := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
  rw [laplaceBeltrami_def, divergence_def,
    hcov.congr_of_eventuallyEq (hgrad hf) (hgrad hg) Filter.univ_mem hev,
    ← divergence_def, ← laplaceBeltrami_def]

/-- Action of `(-Δ)^[i]` on a finite linear combination of eigenfunctions on an open set `Ω`. -/
private lemma iterated_neg_laplaceBeltrami_sum_eigenfun {Ω : Opens M}
    {eig : ℕ → ℝ} {φ : ℕ → M → ℝ} (hφ_cd : ∀ k, ContMDiffOn I 𝓘(ℝ) ∞ (φ k) (Ω : Set M))
    (hφ_eig : ∀ k, ∀ x ∈ (Ω : Set M), -laplaceBeltrami I (φ k) x = eig k * φ k x)
    (F : Finset ℕ) (c : ℕ → ℝ) :
    ∀ (i : ℕ), ∀ x ∈ (Ω : Set M),
      ((fun f ↦ -laplaceBeltrami I f)^[i] (fun y ↦ ∑ k ∈ F, c k * φ k y)) x =
        ∑ k ∈ F, (c k * (eig k) ^ i) * φ k x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hlin : ∀ (d : ℕ → ℝ), ∀ x ∈ (Ω : Set M),
      -laplaceBeltrami I (fun y ↦ ∑ k ∈ F, d k * φ k y) x =
        ∑ k ∈ F, (d k * eig k) * φ k x := fun d x hx ↦ by
    classical
    refine Finset.induction_on F (by
      simp only [Finset.sum_empty]
      exact show -laplaceBeltrami I (0 : M → ℝ) x = 0 by rw [laplaceBeltrami_zero, neg_zero])
      fun a s ha ih ↦ ?_
    have heq : (fun y ↦ ∑ k ∈ insert a s, d k * φ k y) =
        (d a • φ a) + (fun y ↦ ∑ k ∈ s, d k * φ k y) := by ext y; simp [Finset.sum_insert ha]
    have ha2 : ContMDiffAt I 𝓘(ℝ) 2 (d a • φ a) x :=
      ((contMDiffOn_const.mul (hφ_cd a)).contMDiffAt (Ω.isOpen.mem_nhds hx)).of_le
        (WithTop.coe_le_coe.2 le_top)
    have hs2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ∑ k ∈ s, d k * φ k y) x :=
      ((contMDiffOn_sum_const_mul hφ_cd s d).contMDiffAt (Ω.isOpen.mem_nhds hx)).of_le
        (WithTop.coe_le_coe.2 le_top)
    have hφa2 : ContMDiffAt I 𝓘(ℝ) 2 (φ a) x :=
      ((hφ_cd a).contMDiffAt (Ω.isOpen.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
    rw [heq, laplaceBeltrami_add_of_contMDiffAt I ha2 hs2,
      laplaceBeltrami_smul_of_contMDiffAt I (d a) hφa2, neg_add, ih, Finset.sum_insert ha,
      show -(d a * laplaceBeltrami I (φ a) x) = d a * (-laplaceBeltrami I (φ a) x) by ring,
      hφ_eig a x hx, ← mul_assoc]
  intro i
  induction i with
  | zero => intro x _; simp
  | succ i ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    have hcd_i : ContMDiffAt I 𝓘(ℝ) 2
        ((fun f ↦ -laplaceBeltrami I f)^[i] (fun y ↦ ∑ k ∈ F, c k * φ k y)) x :=
      ((contMDiffOn_iterated_neg_laplaceBeltrami Ω.isOpen
        (contMDiffOn_sum_const_mul hφ_cd F c) i).contMDiffAt (Ω.isOpen.mem_nhds hx)).of_le
          (WithTop.coe_le_coe.2 le_top)
    change -laplaceBeltrami I _ x = _
    rw [laplaceBeltrami_congr_of_eventuallyEq hcd_i
        (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) ih),
      hlin (fun k ↦ c k * (eig k) ^ i) x hx]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

end SmoothLaplacian

/-! ### Section 2: Quantitative `W^{k+2,2}` elliptic gain and smooth multiplication -/

section QuantitativeEllipticGain

private def weakSolResidual {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hcoeff : MemLp (fun ξ ↦ energyIntegrand (a ξ)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) ξ)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ξ)) ⊤ (volume.restrict (Ω : Set _)))
    (k : ℕ) (v : W1p0 volume Ω 2) : (W1p volume Ω 2 × Wkp volume Ω 2 k) →L[ℝ] ℝ :=
  ((energyFormH1L hcoeff).flip (v : W1p volume Ω 2)).comp (ContinuousLinearMap.fst ℝ _ _) -
    ((innerSL ℝ (W1p.value (v : W1p volume Ω 2))).comp (Wkp.valueL k)).comp
      (ContinuousLinearMap.snd ℝ _ _)

private def weakSolSubmodule {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hcoeff : MemLp (fun ξ ↦ energyIntegrand (a ξ)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) ξ)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ξ)) ⊤ (volume.restrict (Ω : Set _)))
    (k : ℕ) : Submodule ℝ (W1p volume Ω 2 × Wkp volume Ω 2 k) :=
  ⨅ v : W1p0 volume Ω 2, LinearMap.ker (weakSolResidual hcoeff k v).toLinearMap

/-- Abstract Closed Graph Theorem lifting on a closed submodule. -/
private lemma exists_clm_of_exists_value_eq_on_closedSubmodule {n : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : Submodule ℝ X) (hS : IsClosed (S : Set X))
    {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (m : ℕ)
    (L : X →L[ℝ] Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hex : ∀ x ∈ S, ∃ U : Wkp volume V 2 m, Wkp.value m U = L x) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ S, ∀ (U : Wkp volume V 2 m), Wkp.value m U = L x → ‖U‖ ≤ C * ‖x‖ := by
  have _ : CompleteSpace S := hS.completeSpace_coe
  let Tfun : S → Wkp volume V 2 m := fun x ↦ (hex x.val x.property).choose
  have hTfun : ∀ x : S, Wkp.value m (Tfun x) = L x.val := fun x ↦ (hex x.val x.property).choose_spec
  let T : S →ₗ[ℝ] Wkp volume V 2 m :=
    { toFun := Tfun
      map_add' := fun x y ↦ Wkp.ext m <| by
        rw [Wkp.value_add, hTfun, hTfun, hTfun, Submodule.coe_add, map_add]
      map_smul' := fun c x ↦ Wkp.ext m <| by
        simp only [RingHom.id_apply]
        rw [Wkp.value_smul, hTfun, hTfun, SetLike.val_smul, map_smul] }
  let Tclm : S →L[ℝ] Wkp volume V 2 m :=
    ContinuousLinearMap.ofSeqClosedGraph (g := T) fun seq x U hseq hTseq ↦ by
      have h1 : Tendsto (fun i ↦ Wkp.value m (T (seq i))) atTop (𝓝 (Wkp.value m U)) := by
        simpa only [Function.comp_def, Wkp.valueL_apply] using
          (Wkp.valueL m).continuous.continuousAt.tendsto.comp hTseq
      have h2 : Tendsto (fun i ↦ Wkp.value m (T (seq i))) atTop (𝓝 (L x.val)) :=
        (L.continuous.continuousAt.tendsto.comp
          (continuous_subtypeVal.continuousAt.tendsto.comp hseq)).congr fun i ↦
            (hTfun (seq i)).symm
      exact Wkp.ext m <| (tendsto_nhds_unique h1 h2).trans (hTfun x).symm
  refine ⟨‖Tclm‖, norm_nonneg Tclm, fun x hx U hU ↦ ?_⟩
  have hUT : U = Tclm ⟨x, hx⟩ := Wkp.ext m <| by
    rw [hU, ContinuousLinearMap.coeFn_ofSeqClosedGraph]; exact (hTfun ⟨x, hx⟩).symm
  rw [hUT]; exact Tclm.le_opNorm ⟨x, hx⟩

/-- Quantitative interior `W^{k+2,2}` elliptic gain on `V ⊂⊂ Ω` via the Closed Graph Theorem. -/
private lemma exists_wkp_elliptic_gain_bound {n : ℕ}
    {Ω V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ (Ω : Set _))
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha_ell : UniformlyEllipticOn (Ω : Set _) a lam Lam)
    (ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ a ξ i j) (Ω : Set _))
    (hcoeff : MemLp (fun ξ ↦ energyIntegrand (a ξ) 0 0) ⊤ (volume.restrict (Ω : Set _)))
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : W1p volume Ω 2) (F : Wkp volume Ω 2 k),
        (∀ v : W1p0 volume Ω 2,
          energyFormH1 a 0 0 u (v : W1p volume Ω 2) =
            ∫ ξ in Ω, Wkp.value k F ξ * W1p.value (v : W1p volume Ω 2) ξ) →
        ∀ (U : Wkp volume V 2 (k + 2)),
          Wkp.value (k + 2) U =
            W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) →
          ‖U‖ ≤ C * (‖u‖ + ‖F‖) := by
  have hVΩ_le : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
  have hcoeff' : MemLp (fun ξ ↦ energyIntegrand (a ξ)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) ξ)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ξ)) ⊤ (volume.restrict (Ω : Set _)) := hcoeff
  have hmem_iff : ∀ p : W1p volume Ω 2 × Wkp volume Ω 2 k,
      p ∈ weakSolSubmodule hcoeff' k ↔ ∀ v : W1p0 volume Ω 2,
        energyFormH1 a 0 0 p.1 (v : W1p volume Ω 2) =
          ∫ ξ in Ω, Wkp.value k p.2 ξ * W1p.value (v : W1p volume Ω 2) ξ := fun p ↦ by
    simp only [weakSolSubmodule, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, weakSolResidual, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, innerSL_apply_apply, energyFormH1L_apply, Wkp.valueL_apply,
      sub_eq_zero, L2.inner_def, RCLike.inner_apply, conj_trivial]
    rfl
  have hS_closed :
      IsClosed (weakSolSubmodule hcoeff' k : Set (W1p volume Ω 2 × Wkp volume Ω 2 k)) := by
    have hEq : (weakSolSubmodule hcoeff' k : Set (W1p volume Ω 2 × Wkp volume Ω 2 k)) =
        ⋂ v : W1p0 volume Ω 2, weakSolResidual hcoeff' k v ⁻¹' {0} := by
      ext p; simp only [weakSolSubmodule, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    rw [hEq]
    exact isClosed_iInter fun v ↦
      isClosed_singleton.preimage (weakSolResidual hcoeff' k v).continuous
  let L : W1p volume Ω 2 × Wkp volume Ω 2 k →L[ℝ]
      Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (W1p.value.comp (W1p.restrictL hVΩ_le)).comp (ContinuousLinearMap.fst ℝ _ _)
  have hL : ∀ p : W1p volume Ω 2 × Wkp volume Ω 2 k,
      L p = W1p.value (W1p.restrictL hVΩ_le p.1) := fun _ ↦ rfl
  obtain ⟨C, hC_nn, hC⟩ := exists_clm_of_exists_value_eq_on_closedSubmodule
    (weakSolSubmodule hcoeff' k) hS_closed (V := V) (k + 2) L fun p hp ↦ by
      rw [hL]
      exact ha_ell.exists_value_eq_value_restrictL_of_contDiffOn k
        (fun i j ↦ (ha_smooth i j).of_le (by simp)) contDiffOn_const contDiffOn_const
        ((hmem_iff p).mp hp) hV hVΩ
  refine ⟨C, hC_nn, fun u F hu U hU ↦ ?_⟩
  calc ‖U‖ ≤ C * ‖(u, F)‖ := hC (u, F) ((hmem_iff (u, F)).mpr hu) U (hU.trans (hL (u, F)).symm)
    _ ≤ C * (‖u‖ + ‖F‖) := mul_le_mul_of_nonneg_left
        (max_le (le_add_of_nonneg_right (norm_nonneg F)) (le_add_of_nonneg_left (norm_nonneg u)))
        hC_nn

/-- Quantitative multiplication by a smooth function `ρ` on `W^{k,2}(Ω)` via the Closed Graph
Theorem. -/
private lemma exists_wkp_mul_contDiffOn_bound {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hΩ_comp : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hΩU : closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ U)
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hρ : ContDiffOn ℝ ∞ ρ U) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : Wkp volume Ω 2 k),
        ∃ F : Wkp volume Ω 2 k,
          (Wkp.value k F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun ξ ↦ ρ ξ * Wkp.value k w ξ) ∧
          ‖F‖ ≤ C * ‖w‖ := by
  have hex : ∀ w : Wkp volume Ω 2 k, ∃ F : Wkp volume Ω 2 k,
      (Wkp.value k F : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)] fun ξ ↦ ρ ξ * Wkp.value k w ξ :=
    fun w ↦ Wkp.exists_value_ae_eq_mul_of_contDiffOn hU.uniqueDiffOn hΩ_comp hΩU k
      (hρ.of_le (by simp)) w
  let Mfun : Wkp volume Ω 2 k → Wkp volume Ω 2 k := fun w ↦ (hex w).choose
  have hMfun : ∀ w, (Wkp.value k (Mfun w) : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun ξ ↦ ρ ξ * Wkp.value k w ξ := fun w ↦ (hex w).choose_spec
  let M : Wkp volume Ω 2 k →ₗ[ℝ] Wkp volume Ω 2 k :=
    { toFun := Mfun
      map_add' := fun w₁ w₂ ↦ Wkp.ext k <| Lp.ext <| by
        filter_upwards [hMfun (w₁ + w₂), hMfun w₁, hMfun w₂,
          Lp.coeFn_add (Wkp.value k (Mfun w₁)) (Wkp.value k (Mfun w₂)),
          Lp.coeFn_add (Wkp.value k w₁) (Wkp.value k w₂)] with ξ h12 h1 h2 ha1 ha2
        rw [Wkp.value_add, ha1, Pi.add_apply, h12, h1, h2, Wkp.value_add, ha2, Pi.add_apply]; ring
      map_smul' := fun c w ↦ Wkp.ext k <| Lp.ext <| by
        filter_upwards [hMfun (c • w), hMfun w, Lp.coeFn_smul c (Wkp.value k (Mfun w)),
          Lp.coeFn_smul c (Wkp.value k w)] with ξ hcw hw hs1 hs2
        simp only [RingHom.id_apply]
        rw [Wkp.value_smul, hs1, Pi.smul_apply, smul_eq_mul, hcw, hw, Wkp.value_smul, hs2,
          Pi.smul_apply, smul_eq_mul]; ring }
  obtain ⟨B, hB⟩ := hΩ_comp.exists_bound_of_continuousOn (hρ.continuousOn.mono hΩU)
  set B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  let Mclm : Wkp volume Ω 2 k →L[ℝ] Wkp volume Ω 2 k :=
    ContinuousLinearMap.ofSeqClosedGraph (g := M) fun seq w z hseq hMseq ↦ by
      refine Wkp.ext k <| tendsto_nhds_unique
        (by simpa only [Function.comp_def, Wkp.valueL_apply] using
          (Wkp.valueL k).continuous.continuousAt.tendsto.comp hMseq) ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hval_tend : Tendsto (fun m ↦ ‖Wkp.value k (seq m) - Wkp.value k w‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (by
          simpa only [Function.comp_def, Wkp.valueL_apply] using
            (Wkp.valueL k).continuous.continuousAt.tendsto.comp hseq)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (by simpa only [mul_zero] using hval_tend.const_mul B₀)
      rw [Lp.norm_def, Lp.norm_def]
      have hae : ∀ᵐ ξ ∂volume.restrict (Ω : Set _),
          ‖(Wkp.value k (M (seq m)) - Wkp.value k (M w)) ξ‖ ≤
            ‖(B₀ • (Wkp.value k (seq m) - Wkp.value k w : _ → ℝ)) ξ‖ := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
          Lp.coeFn_sub (Wkp.value k (M (seq m))) (Wkp.value k (M w)),
          Lp.coeFn_sub (Wkp.value k (seq m)) (Wkp.value k w), hMfun (seq m), hMfun w]
          with ξ hξ hsub1 hsub2 hm hw
        rw [hsub1, Pi.sub_apply, Pi.smul_apply, hsub2, Pi.sub_apply]
        change ‖Wkp.value k (Mfun (seq m)) ξ - Wkp.value k (Mfun w) ξ‖ ≤ _
        rw [hm, hw, ← mul_sub, Real.norm_eq_abs, abs_mul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hB₀]
        exact mul_le_mul_of_nonneg_right
          ((Real.norm_eq_abs (ρ ξ) ▸ hB ξ (subset_closure hξ)).trans (le_max_left _ _))
          (abs_nonneg _)
      have hel := (eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable _) hae).trans_eq (by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hB₀])
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp _).eLpNorm_ne_top) hel
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB₀] at htoReal
  exact ⟨‖Mclm‖, norm_nonneg Mclm, fun w ↦ ⟨Mclm w, hMfun w, Mclm.le_opNorm w⟩⟩

end QuantitativeEllipticGain

/-! ### Section 3: Caccioppoli inequality and quantitative Sobolev embedding -/

section CaccioppoliAndSobolev

/-- Norm squared of an `L²` function on a measure space equals the integral of its square. -/
private lemma lp_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (f : Lp E' 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))

/-- Pointwise Young-type estimate for Caccioppoli testing with `ζ² v`. -/
private lemma caccioppoli_pointwise_bound {n : ℕ}
    {a : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam M z v_val : ℝ}
    {gv gz : EuclideanSpace ℝ (Fin (n + 1))} (hlam : 0 < lam)
    (hcoerc : lam * ‖gv‖ ^ 2 ≤ matrixBilinearForm a gv gv)
    (hupper : |matrixBilinearForm a gz gv| ≤ Lam * M * ‖gv‖) :
    (lam / 2) * (z ^ 2 * ‖gv‖ ^ 2) ≤
      (z ^ 2 * matrixBilinearForm a gv gv + 2 * z * v_val * matrixBilinearForm a gz gv) +
        (2 * (Lam * M) ^ 2 / lam) * v_val ^ 2 := by
  have h1 : |2 * z * v_val * matrixBilinearForm a gz gv| ≤
      2 * (|z| * ‖gv‖) * (Lam * M * |v_val|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [mul_le_mul_of_nonneg_left hupper (by positivity : 0 ≤ 2 * |z| * |v_val|)]
  have hyoung : 2 * (|z| * ‖gv‖) * (Lam * M * |v_val|) ≤
      (lam / 2) * (z ^ 2 * ‖gv‖ ^ 2) + (2 * (Lam * M) ^ 2 / lam) * v_val ^ 2 := by
    have hdiff : (lam / 2) * (z ^ 2 * ‖gv‖ ^ 2) + (2 * (Lam * M) ^ 2 / lam) * v_val ^ 2 -
        2 * (|z| * ‖gv‖) * (Lam * M * |v_val|) =
        (lam * (|z| * ‖gv‖) - 2 * (Lam * M * |v_val|)) ^ 2 / (2 * lam) := by
      field_simp [hlam.ne']
      rw [sub_sq, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
    linarith [div_nonneg (sq_nonneg (lam * (|z| * ‖gv‖) - 2 * (Lam * M * |v_val|)))
      (by positivity : (0 : ℝ) ≤ 2 * lam)]
  linarith [neg_le_of_abs_le (h1.trans hyoung), mul_le_mul_of_nonneg_left hcoerc (sq_nonneg z)]

/-- Test-function integration by parts identity and integrability for Caccioppoli testing
with `φ = ζ² v` on `ball ξ₀ r₂`. -/
private lemma caccioppoli_test_ibp {n : ℕ}
    {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₂ : ℝ}
    (ζ : ContDiffBump ξ₀) (hζ_out : ζ.rOut < r₂)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha_c1 : ∀ i j, ContDiffOn ℝ 1 (fun ξ ↦ a ξ i j) (ball ξ₀ r₂))
    {W : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hW : IsOpen W) (hW_sub : closedBall ξ₀ r₂ ⊆ W)
    {v f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : ContDiffOn ℝ ∞ v W)
    (hdiv : ∀ ξ ∈ ball ξ₀ r₂, divMatrixGradient a v ξ = -f ξ) :
    IntegrableOn (fun ξ ↦ matrixBilinearForm (a ξ) (∇ (fun y ↦ ζ y ^ 2 * v y) ξ) (∇ v ξ))
        (ball ξ₀ r₂) volume ∧
      ∫ ξ in ball ξ₀ r₂, matrixBilinearForm (a ξ) (∇ (fun y ↦ ζ y ^ 2 * v y) ξ) (∇ v ξ) =
        ∫ ξ in ball ξ₀ r₂, (ζ ξ ^ 2 * v ξ) * f ξ := by
  let B₂ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball ξ₀ r₂, isOpen_ball⟩
  have hζ_cd : ContDiff ℝ ∞ (ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := ζ.contDiff (n := (⊤ : ℕ∞))
  have hζ_tsupp : tsupport (ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ⊆ ball ξ₀ r₂ := by
    rw [ζ.tsupport_eq]; exact closedBall_subset_ball hζ_out
  have hv_ball₂ : ContDiffOn ℝ 2 v (B₂ : Set _) :=
    (hv.mono (ball_subset_closedBall.trans hW_sub)).of_le (WithTop.coe_le_coe.2 le_top)
  have hφ_cd : ContDiff ℝ ∞ (fun ξ ↦ ζ ξ ^ 2 * v ξ) := contDiff_iff_contDiffAt.2 fun ξ ↦ by
    by_cases hξ : ξ ∈ ball ξ₀ r₂
    · exact ((hζ_cd.pow 2).contDiffAt).mul
        (hv.contDiffAt (hW.mem_nhds (hW_sub (ball_subset_closedBall hξ))))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (ζ : _ → ℝ)).isOpen_compl.mem_nhds
        (fun h ↦ hξ (hζ_tsupp h))] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have hφ_tsupp_mid : tsupport (fun ξ ↦ ζ ξ ^ 2 * v ξ) ⊆ closedBall ξ₀ ζ.rOut :=
    closure_minimal (fun y hy ↦ ζ.tsupport_eq ▸ by
      by_contra h; exact hy (by simp [image_eq_zero_of_notMem_tsupport h])) isClosed_closedBall
  let φ : 𝓓(B₂, ℝ) := ⟨fun ξ ↦ ζ ξ ^ 2 * v ξ, hφ_cd,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ξ₀ ζ.rOut)
      ((subset_tsupport _).trans hφ_tsupp_mid),
    hφ_tsupp_mid.trans (closedBall_subset_ball hζ_out)⟩
  have hgradv_cont_cl : ContinuousOn (∇ v) (closedBall ξ₀ r₂) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.continuous.comp_continuousOn
      (hv.fderiv_of_isOpen hW (m := 1) (by simp)).continuousOn).mono hW_sub
  have hbilin_int : IntegrableOn (fun ξ ↦ matrixBilinearForm (a ξ)
      (∇ (fun y ↦ ζ y ^ 2 * v y) ξ) (∇ v ξ)) (ball ξ₀ r₂) volume := by
    have hφ_grad : Continuous (∇ (fun y ↦ ζ y ^ 2 * v y)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.continuous.comp
        (hφ_cd.continuous_fderiv (by simp))
    have hcont_mid : ContinuousOn (fun ξ ↦ matrixBilinearForm (a ξ)
        (∇ (fun y ↦ ζ y ^ 2 * v y) ξ) (∇ v ξ)) (closedBall ξ₀ ζ.rOut) := by
      have heq_sum : ∀ ξ, matrixBilinearForm (a ξ) (∇ (fun y ↦ ζ y ^ 2 * v y) ξ) (∇ v ξ) =
          ∑ i, ∑ j, (∇ (fun y ↦ ζ y ^ 2 * v y) ξ i) * (a ξ i j * (∇ v ξ j)) := fun ξ ↦ by
        simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      simp_rw [heq_sum]
      exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        (((EuclideanSpace.proj i).continuous.comp hφ_grad).continuousOn).mul
          (((ha_c1 i j).continuousOn.mono (closedBall_subset_ball hζ_out)).mul
            ((EuclideanSpace.proj j).continuous.comp_continuousOn
              (hgradv_cont_cl.mono (closedBall_subset_closedBall hζ_out.le))))
    have hsupp : Function.support (fun ξ ↦ matrixBilinearForm (a ξ)
        (∇ (fun y ↦ ζ y ^ 2 * v y) ξ) (∇ v ξ)) ⊆ closedBall ξ₀ ζ.rOut := fun ξ hξ ↦ by
      by_contra hnot
      exact hξ (by dsimp only; rw [gradient_of_notMem_tsupport (fun h ↦ hnot (hφ_tsupp_mid h)),
        map_zero, zero_apply])
    exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp
      (hcont_mid.integrableOn_compact (isCompact_closedBall ξ₀ ζ.rOut))).integrableOn
  refine ⟨hbilin_int, ?_⟩
  have h1 : ∫ ξ in ball ξ₀ r₂,
      matrixBilinearForm (a ξ) (∇ (fun y ↦ ζ y ^ 2 * v y) ξ) (∇ v ξ) =
      -∫ ξ in ball ξ₀ r₂, φ ξ * divMatrixGradient a v ξ := by
    change ∫ ξ in ball ξ₀ r₂, matrixBilinearForm (a ξ) (∇ (φ : _ → ℝ) ξ) (∇ v ξ) = _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ ↦ by
          rw [gradient_of_notMem_tsupport (fun h ↦ hξ (φ.tsupport_subset h)), map_zero,
            zero_apply]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ hξ ↦ by simp [φ.zero_on_compl hξ])]
    exact integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient ha_c1 hv_ball₂ φ
  rw [h1, ← integral_neg]
  exact setIntegral_congr_fun isOpen_ball.measurableSet fun ξ hξ ↦ by
    change -(ζ ξ ^ 2 * v ξ * divMatrixGradient a v ξ) = _; rw [hdiv ξ hξ]; ring

/-- Product rule for the Euclidean gradient of `z^2 * v`. -/
private lemma gradient_sq_mul {n : ℕ}
    {z v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : DifferentiableAt ℝ z ξ) (hv : DifferentiableAt ℝ v ξ) :
    ∇ (fun y ↦ z y ^ 2 * v y) ξ = (z ξ ^ 2) • ∇ v ξ + (2 * z ξ * v ξ) • ∇ z ξ := by
  refine ext_inner_left ℝ fun w ↦ ?_
  have heq : (fun y ↦ z y ^ 2 * v y) = fun y ↦ (z y * z y) * v y := by ext y; ring
  rw [inner_gradient_right, heq, fderiv_fun_mul (hz.fun_mul hz) hv, add_apply, smul_apply,
    smul_apply, fderiv_fun_mul hz hz, add_apply, smul_apply, inner_add_right, inner_smul_right,
    inner_smul_right, inner_gradient_right, inner_gradient_right]
  simp only [smul_eq_mul, starRingEnd_apply, star_trivial]; ring

/-- Pure integral inequality step for Caccioppoli on concentric balls `ball ξ₀ r₁ ⊂ ball ξ₀ r₂`. -/
private lemma caccioppoli_integral_algebra {n : ℕ}
    {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₁ r₂ lam C₀ : ℝ} (hr₁₂ : r₁ < r₂)
    (hlam : 0 < lam) (hC₀ : 0 ≤ C₀)
    {z g v f B : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hz_one : ∀ ξ ∈ ball ξ₀ r₁, z ξ = 1)
    (hz_bounds : ∀ ξ ∈ ball ξ₀ r₂, 0 ≤ z ξ ∧ z ξ ≤ 1)
    (hg_nn : ∀ ξ, 0 ≤ g ξ)
    (hzg_int : IntegrableOn (fun ξ ↦ z ξ ^ 2 * g ξ) (ball ξ₀ r₂) volume)
    (hv_int : IntegrableOn (fun ξ ↦ (v ξ) ^ 2) (ball ξ₀ r₂) volume)
    (hf_int : IntegrableOn (fun ξ ↦ (f ξ) ^ 2) (ball ξ₀ r₂) volume)
    (hB_int : IntegrableOn B (ball ξ₀ r₂) volume)
    (hprod_int : IntegrableOn (fun ξ ↦ (z ξ ^ 2 * v ξ) * f ξ) (ball ξ₀ r₂) volume)
    (hibp : ∫ ξ in ball ξ₀ r₂, B ξ = ∫ ξ in ball ξ₀ r₂, (z ξ ^ 2 * v ξ) * f ξ)
    (hpt : ∀ ξ ∈ ball ξ₀ r₂, (lam / 2) * (z ξ ^ 2 * g ξ) ≤ B ξ + C₀ * (v ξ) ^ 2) :
    ∫ ξ in ball ξ₀ r₁, g ξ ≤
      (2 * (C₀ + 1) / lam) *
        ((∫ ξ in ball ξ₀ r₂, (v ξ) ^ 2) + ∫ ξ in ball ξ₀ r₂, (f ξ) ^ 2) := by
  have hrhs_pt : ∀ ξ ∈ ball ξ₀ r₂, (z ξ ^ 2 * v ξ) * f ξ ≤ (v ξ) ^ 2 + (f ξ) ^ 2 := fun ξ hξ ↦ by
    have ⟨hz0, hz1⟩ := hz_bounds ξ hξ
    nlinarith [sq_nonneg (v ξ - f ξ), sq_nonneg (v ξ + f ξ), sq_nonneg (z ξ),
      mul_nonneg hz0 (sub_nonneg.2 hz1)]
  have hstep1 : ∫ ξ in ball ξ₀ r₁, g ξ ≤ ∫ ξ in ball ξ₀ r₂, z ξ ^ 2 * g ξ := by
    have heq : ∫ ξ in ball ξ₀ r₁, g ξ = ∫ ξ in ball ξ₀ r₁, z ξ ^ 2 * g ξ :=
      setIntegral_congr_fun isOpen_ball.measurableSet fun ξ hξ ↦ by rw [hz_one ξ hξ]; ring
    rw [heq]
    exact setIntegral_mono_set hzg_int
      (Filter.Eventually.of_forall fun ξ ↦ mul_nonneg (sq_nonneg _) (hg_nn ξ))
      (Filter.Eventually.of_forall (ball_subset_ball hr₁₂.le))
  have hstep2 : (lam / 2) * ∫ ξ in ball ξ₀ r₂, z ξ ^ 2 * g ξ ≤
      (∫ ξ in ball ξ₀ r₂, (z ξ ^ 2 * v ξ) * f ξ) + C₀ * ∫ ξ in ball ξ₀ r₂, (v ξ) ^ 2 := by
    rw [← hibp, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hB_int (hv_int.const_mul C₀)]
    exact setIntegral_mono_on (hzg_int.const_mul _)
      (hB_int.add (hv_int.const_mul C₀)) isOpen_ball.measurableSet hpt
  have hstep3 : ∫ ξ in ball ξ₀ r₂, (z ξ ^ 2 * v ξ) * f ξ ≤
      (∫ ξ in ball ξ₀ r₂, (v ξ) ^ 2) + ∫ ξ in ball ξ₀ r₂, (f ξ) ^ 2 := by
    rw [← integral_add hv_int hf_int]
    exact setIntegral_mono_on hprod_int (hv_int.add hf_int) isOpen_ball.measurableSet hrhs_pt
  have hnn_f : 0 ≤ ∫ ξ in ball ξ₀ r₂, (f ξ) ^ 2 :=
    setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
  have hstep4 : (lam / 2) * ∫ ξ in ball ξ₀ r₁, g ξ ≤
      (C₀ + 1) * ((∫ ξ in ball ξ₀ r₂, (v ξ) ^ 2) + ∫ ξ in ball ξ₀ r₂, (f ξ) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hstep1 (by linarith : 0 ≤ lam / 2), mul_nonneg hC₀ hnn_f]
  have hdiv_le := mul_le_mul_of_nonneg_left hstep4 (by positivity : 0 ≤ 2 / lam)
  have hlhs : (2 / lam) * ((lam / 2) * ∫ ξ in ball ξ₀ r₁, g ξ) = ∫ ξ in ball ξ₀ r₁, g ξ := by
    field_simp [hlam.ne']
  have hrhs : (2 / lam) * ((C₀ + 1) *
      ((∫ ξ in ball ξ₀ r₂, (v ξ) ^ 2) + ∫ ξ in ball ξ₀ r₂, (f ξ) ^ 2)) =
      (2 * (C₀ + 1) / lam) *
        ((∫ ξ in ball ξ₀ r₂, (v ξ) ^ 2) + ∫ ξ in ball ξ₀ r₂, (f ξ) ^ 2) := by ring
  linarith

/-- Pointwise Caccioppoli estimate for a smooth bump `ζ` and smooth function `v` at `ξ ∈ ball`. -/
private lemma caccioppoli_bump_pointwise {n : ℕ}
    {ξ₀ ξ : EuclideanSpace ℝ (Fin (n + 1))} {r₂ M lam Lam : ℝ} (hξ : ξ ∈ ball ξ₀ r₂)
    (ζ : ContDiffBump ξ₀) (hM_bound : ‖∇ (ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ξ‖ ≤ M)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha_ell : UniformlyEllipticOn (ball ξ₀ r₂) a lam Lam)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv_diff : DifferentiableAt ℝ v ξ) :
    (lam / 2) * (ζ ξ ^ 2 * ‖∇ v ξ‖ ^ 2) ≤
      matrixBilinearForm (a ξ) (∇ (fun y ↦ ζ y ^ 2 * v y) ξ) (∇ v ξ) +
        (2 * (Lam * M) ^ 2 / lam) * (v ξ) ^ 2 := by
  have hlam : 0 < lam := (uniformlyEllipticOn_iff.mp ha_ell).1
  have hLam_nn : 0 ≤ Lam := hlam.le.trans (uniformlyEllipticOn_iff.mp ha_ell).2.1
  have hζ_diff : DifferentiableAt ℝ (ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ξ :=
    (ζ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) ξ
  rw [gradient_sq_mul hζ_diff hv_diff]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  have hell := (uniformlyEllipticOn_iff.mp ha_ell).2.2 hξ
  refine caccioppoli_pointwise_bound hlam
    (by
      rw [matrixBilinearForm_apply]
      simpa only [Matrix.toQuadraticForm'_apply] using hell.1 (∇ v ξ))
    (by
      rw [matrixBilinearForm_apply]
      exact (hell.2 (∇ (ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ξ) (∇ v ξ)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_bound hLam_nn) (norm_nonneg _)))

/-- Smooth Caccioppoli gradient integral inequality on concentric balls
`ball ξ₀ r₁ ⊂⊂ ball ξ₀ r₂` for `-div(a ∇v) = f`, given a fixed smooth bump `ζ`. -/
private lemma caccioppoli_grad_integral_le_of_bump {n : ℕ}
    {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₁ r₂ M : ℝ} (hr₁₂ : r₁ < r₂)
    (ζ : ContDiffBump ξ₀) (hζ_in : ζ.rIn = r₁) (hζ_out : ζ.rOut < r₂)
    (hM_bound : ∀ ξ, ‖∇ (ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ξ‖ ≤ M)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha_ell : UniformlyEllipticOn (ball ξ₀ r₂) a lam Lam)
    (ha_c1 : ∀ i j, ContDiffOn ℝ 1 (fun ξ ↦ a ξ i j) (ball ξ₀ r₂))
    {W : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hW : IsOpen W) (hW_sub : closedBall ξ₀ r₂ ⊆ W)
    {v f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : ContDiffOn ℝ ∞ v W)
    (hf : ContinuousOn f (closedBall ξ₀ r₂))
    (hdiv : ∀ ξ ∈ ball ξ₀ r₂, divMatrixGradient a v ξ = -f ξ) :
    ∫ ξ in ball ξ₀ r₁, ‖∇ v ξ‖ ^ 2 ≤
      (2 * (2 * (Lam * M) ^ 2 / lam + 1) / lam) *
        ((∫ ξ in ball ξ₀ r₂, (v ξ) ^ 2) + ∫ ξ in ball ξ₀ r₂, (f ξ) ^ 2) := by
  have hlam : 0 < lam := (uniformlyEllipticOn_iff.mp ha_ell).1
  obtain ⟨hbilin_int, hibp_B₂⟩ := caccioppoli_test_ibp ζ hζ_out ha_c1 hW hW_sub hv hdiv
  have hK : IsCompact (closedBall ξ₀ r₂) := isCompact_closedBall ξ₀ r₂
  have hζ_cont : ContinuousOn (fun ξ ↦ ζ ξ) (closedBall ξ₀ r₂) := ζ.continuous.continuousOn
  have hv_cont : ContinuousOn v (closedBall ξ₀ r₂) := (hv.mono hW_sub).continuousOn
  have hgradv_cont : ContinuousOn (∇ v) (closedBall ξ₀ r₂) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.continuous.comp_continuousOn
      (hv.fderiv_of_isOpen hW (m := 1) (by simp)).continuousOn).mono hW_sub
  exact caccioppoli_integral_algebra
    (z := fun ξ ↦ ζ ξ) (g := fun ξ ↦ ‖∇ v ξ‖ ^ 2) (v := v) (f := f)
    (B := fun ξ ↦ matrixBilinearForm (a ξ) (∇ (fun y ↦ ζ y ^ 2 * v y) ξ) (∇ v ξ))
    (C₀ := 2 * (Lam * M) ^ 2 / lam) hr₁₂ hlam (by positivity)
    (fun ξ hξ ↦ ζ.one_of_mem_closedBall (by rw [hζ_in]; exact ball_subset_closedBall hξ))
    (fun _ _ ↦ ⟨ζ.nonneg, ζ.le_one⟩) (fun _ ↦ sq_nonneg _)
    ((((hζ_cont.pow 2).mul (hgradv_cont.norm.pow 2)).integrableOn_compact hK).mono_set
      ball_subset_closedBall)
    (((hv_cont.pow 2).integrableOn_compact hK).mono_set ball_subset_closedBall)
    (((hf.pow 2).integrableOn_compact hK).mono_set ball_subset_closedBall)
    hbilin_int
    (((((hζ_cont.pow 2).mul hv_cont).mul hf).integrableOn_compact hK).mono_set
      ball_subset_closedBall)
    hibp_B₂ fun ξ hξ ↦ caccioppoli_bump_pointwise hξ ζ (hM_bound ξ) ha_ell
      ((hv.contDiffAt (hW.mem_nhds (hW_sub (ball_subset_closedBall hξ)))).differentiableAt
        (by simp))

/-- Smooth Caccioppoli `H¹` bound on concentric balls `ball ξ₀ r₁ ⊂⊂ ball ξ₀ r₂`. -/
private lemma exists_caccioppoli_w1p_bound_ball {n : ℕ}
    {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha_ell : UniformlyEllipticOn (ball ξ₀ r₂) a lam Lam)
    (ha_c1 : ∀ i j, ContDiffOn ℝ 1 (fun ξ ↦ a ξ i j) (ball ξ₀ r₂)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {W : Set (EuclideanSpace ℝ (Fin (n + 1)))}, IsOpen W → closedBall ξ₀ r₂ ⊆ W →
        ∀ {v f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, ContDiffOn ℝ ∞ v W →
          ContinuousOn f (closedBall ξ₀ r₂) →
          (∀ ξ ∈ ball ξ₀ r₂, divMatrixGradient a v ξ = -f ξ) →
          ∀ (u₁ : W1p volume (⟨ball ξ₀ r₁, isOpen_ball⟩ : Opens _) 2),
            (W1p.value u₁ : _ → ℝ) =ᵐ[volume.restrict (ball ξ₀ r₁)] v →
            ‖u₁‖ ≤ C * (Real.sqrt (∫ ξ in ball ξ₀ r₂, (v ξ) ^ 2) +
              Real.sqrt (∫ ξ in ball ξ₀ r₂, (f ξ) ^ 2)) := by
  have hlam : 0 < lam := (uniformlyEllipticOn_iff.mp ha_ell).1
  let ζ : ContDiffBump ξ₀ := ⟨r₁, (r₁ + r₂) / 2, hr₁, by linarith⟩
  have hζ_grad_cont : Continuous (∇ (ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.continuous.comp
      ((ζ.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp))
  obtain ⟨M₀, hM₀⟩ :=
    ζ.hasCompactSupport.gradient.isCompact.exists_bound_of_continuousOn hζ_grad_cont.continuousOn
  set M : ℝ := max M₀ 0
  have hM_bound : ∀ ξ, ‖∇ (ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ξ‖ ≤ M := fun ξ ↦ by
    by_cases hξ : ξ ∈ tsupport (∇ (ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
    · exact (hM₀ ξ hξ).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hξ, norm_zero]; exact le_max_right _ _
  set K : ℝ := 2 * (2 * (Lam * M) ^ 2 / lam + 1) / lam
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨1 + Real.sqrt K, by positivity, fun {W} hW hW_sub {v f} hv hf hdiv u₁ hu₁ ↦ ?_⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball ξ₀ r₁, isOpen_ball⟩
  have hv_sq_int : IntegrableOn (fun ξ ↦ (v ξ) ^ 2) (ball ξ₀ r₂) volume :=
    (((hv.mono hW_sub).continuousOn.pow 2).integrableOn_compact
      (isCompact_closedBall ξ₀ r₂)).mono_set ball_subset_closedBall
  have hval_le : ‖W1p.value u₁‖ ≤ Real.sqrt (∫ ξ in ball ξ₀ r₂, (v ξ) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [lp_norm_sq_eq_integral_sq]
    have heq : ∫ ξ in ball ξ₀ r₁, ‖W1p.value u₁ ξ‖ ^ 2 = ∫ ξ in ball ξ₀ r₁, (v ξ) ^ 2 :=
      integral_congr_ae (hu₁.mono fun ξ hξ ↦ by dsimp only; rw [hξ, Real.norm_eq_abs, sq_abs])
    change ∫ ξ in ball ξ₀ r₁, ‖W1p.value u₁ ξ‖ ^ 2 ≤ _
    rw [heq]
    exact setIntegral_mono_set hv_sq_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall (ball_subset_ball hr₁₂.le))
  have hgrad_le : ‖W1p.gradient u₁‖ ≤ Real.sqrt K * (Real.sqrt (∫ ξ in ball ξ₀ r₂, (v ξ) ^ 2) +
      Real.sqrt (∫ ξ in ball ξ₀ r₂, (f ξ) ^ 2)) := by
    have hgrad_ae := W1p.gradient_ae_eq_of_contDiffOn u₁
      ((hv.mono ((ball_subset_ball hr₁₂.le).trans (ball_subset_closedBall.trans hW_sub))).of_le
        (WithTop.coe_le_coe.2 le_top)) hu₁
    have hsq : ‖W1p.gradient u₁‖ ^ 2 ≤
        K * ((∫ ξ in ball ξ₀ r₂, (v ξ) ^ 2) + ∫ ξ in ball ξ₀ r₂, (f ξ) ^ 2) := by
      rw [lp_norm_sq_eq_integral_sq]
      have heq : ∫ ξ in ball ξ₀ r₁, ‖W1p.gradient u₁ ξ‖ ^ 2 = ∫ ξ in ball ξ₀ r₁, ‖∇ v ξ‖ ^ 2 :=
        integral_congr_ae (hgrad_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
      change ∫ ξ in ball ξ₀ r₁, ‖W1p.gradient u₁ ξ‖ ^ 2 ≤ _
      rw [heq]
      exact caccioppoli_grad_integral_le_of_bump hr₁₂ ζ rfl
        (by change (r₁ + r₂) / 2 < r₂; linarith) hM_bound ha_ell ha_c1 hW hW_sub hv hf hdiv
    have hsqrt_add : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
        Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := fun {a b} ha hb ↦
      Real.sqrt_le_iff.2 ⟨by positivity, by
        rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
        nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
    exact ((Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_mul hK_nn _)).trans
      (mul_le_mul_of_nonneg_left
        (hsqrt_add (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
          (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _))
        (Real.sqrt_nonneg _))
  have hu₁_le : ‖u₁‖ ≤ ‖W1p.value u₁‖ + ‖W1p.gradient u₁‖ := by
    have h := Sobolev1JetLp.norm_le_norm_value_add_norm_gradient (u₁ : Sobolev1JetLp volume B₁ 2)
    rwa [← W1p.value_coe, ← W1p.gradient_coe] at h
  nlinarith [Real.sqrt_nonneg (∫ ξ in ball ξ₀ r₂, (f ξ) ^ 2)]

/-- Quantitative `W^{k₀,2}(ball ξ₀ r₂) → C(closedBall ξ₀ r₁)` Sobolev embedding for `n + 1 < 2 * k₀`
and `0 < r₁ < r₂`, via the Closed Graph Theorem. -/
private lemma exists_sup_le_mul_wkp_norm_ball {n : ℕ}
    {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {k₀ : ℕ} (hk₀ : n + 1 < 2 * k₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Wkp volume (⟨ball ξ₀ r₂, isOpen_ball⟩ : Opens _) 2 k₀)
        (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        ContinuousOn g (ball ξ₀ r₂) →
        (Wkp.value k₀ u : _ → ℝ) =ᵐ[volume.restrict (ball ξ₀ r₂)] g →
        ∀ ξ ∈ closedBall ξ₀ r₁, |g ξ| ≤ C * ‖u‖ := by
  let V : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball ξ₀ r₂, isOpen_ball⟩
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBall ξ₀ r₁
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall ξ₀ r₁)
  have hKV : K ⊆ (V : Set _) := closedBall_subset_ball hr₁₂
  have hex : ∀ u : Wkp volume V 2 k₀, ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContinuousOn g (V : Set _) ∧ (Wkp.value k₀ u : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] g :=
    fun u ↦ Wkp.exists_continuousOn_ae_eq (by simpa [finrank_euclideanSpace_fin] using hk₀) u
  let rep : Wkp volume V 2 k₀ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun u ↦ (hex u).choose
  have hrep_cont : ∀ u, ContinuousOn (rep u) (V : Set _) := fun u ↦ (hex u).choose_spec.1
  have hrep_ae : ∀ u, (Wkp.value k₀ u : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] rep u :=
    fun u ↦ (hex u).choose_spec.2
  have hrep_unique : ∀ (u : Wkp volume V 2 k₀) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
      ContinuousOn g (V : Set _) →
      (Wkp.value k₀ u : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] g →
      EqOn (rep u) g (V : Set _) := fun u {g} hg hgu ↦
    Measure.eqOn_open_of_ae_eq ((hrep_ae u).symm.trans hgu) V.isOpen (hrep_cont u) hg
  let evalL : Wkp volume V 2 k₀ →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun u ↦
        ⟨fun x ↦ rep u x.val, (hrep_cont u).domRestrict.comp (continuous_inclusion hKV)⟩
      map_add' := fun u v ↦ by
        ext ⟨ξ, hξ⟩
        refine hrep_unique (u + v) ((hrep_cont u).add (hrep_cont v)) ?_ (hKV hξ)
        filter_upwards [Lp.coeFn_add (Wkp.value k₀ u) (Wkp.value k₀ v), hrep_ae u, hrep_ae v]
          with x hx hu hv; rw [Wkp.value_add, hx, Pi.add_apply, hu, hv]; rfl
      map_smul' := fun c u ↦ by
        ext ⟨ξ, hξ⟩
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        refine hrep_unique (c • u) (continuousOn_const.mul (hrep_cont u)) ?_ (hKV hξ)
        filter_upwards [Lp.coeFn_smul c (Wkp.value k₀ u), hrep_ae u] with x hx hu
        rw [Wkp.value_smul, hx, Pi.smul_apply, smul_eq_mul, hu]; rfl }
  let evalCLM : Wkp volume V 2 k₀ →L[ℝ] C(K, ℝ) :=
    ContinuousLinearMap.ofSeqClosedGraph (g := evalL) <| by
      classical
      intro seq u h hseq heval
      let W : Set (EuclideanSpace ℝ (Fin (n + 1))) := ball ξ₀ r₁
      have hWK : W ⊆ K := ball_subset_closedBall
      have hWV : W ⊆ (V : Set _) := hWK.trans hKV
      let hExt : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
        fun ξ ↦ if hξ : ξ ∈ K then h ⟨ξ, hξ⟩ else 0
      have hhExt_cont : ContinuousOn hExt W :=
        (continuousOn_iff_continuous_domRestrict.2
          (by convert h.continuous; ext ⟨ξ, hξ⟩; simp [hExt, hξ])).mono hWK
      have htend_W : Tendsto (fun m ↦ eLpNorm (rep (seq m) - rep u) 2 (volume.restrict W))
          atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (Wkp.tendsto_eLpNorm_sub_of_tendsto hseq (fun m ↦ hrep_ae (seq m)) (hrep_ae u))
          (fun _ ↦ bot_le) fun m ↦ eLpNorm_mono_measure _ (Measure.restrict_mono hWV le_rfl)
      have htend_h : Tendsto (fun m ↦ eLpNorm (rep (seq m) - hExt) 2 (volume.restrict W))
          atTop (𝓝 0) := by
        have hvol_ne : (volume W) ^ ((2 : ℝ≥0∞).toReal)⁻¹ ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
        have h0 : Tendsto (fun m ↦ ENNReal.ofReal ‖evalL (seq m) - h‖) atTop (𝓝 0) := by
          have h0' : Tendsto (fun m ↦ ENNReal.ofReal ‖evalL (seq m) - h‖) atTop
              (𝓝 (ENNReal.ofReal 0)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_iff_norm_sub_tendsto_zero.mp heval)
          rwa [ENNReal.ofReal_zero] at h0'
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul h0 (Or.inr hvol_ne))
          (fun _ ↦ bot_le) fun m ↦ ?_
        have hbound : ∀ᵐ ξ ∂volume.restrict W, ‖(rep (seq m) - hExt) ξ‖ ≤ ‖evalL (seq m) - h‖ := by
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with ξ hξ
          have hval : (rep (seq m) - hExt) ξ = (evalL (seq m) - h) ⟨ξ, hWK hξ⟩ := by
            simp only [Pi.sub_apply, hExt, hWK hξ, ↓reduceDIte, FunLike.coe_sub]; rfl
          rw [hval]; exact ContinuousMap.norm_coe_le_norm (evalL (seq m) - h) ⟨ξ, hWK hξ⟩
        simpa only [Measure.restrict_apply_univ] using eLpNorm_le_of_ae_bound
          ((((hrep_cont (seq m)).mono hWV).sub hhExt_cont).aestronglyMeasurable
            isOpen_ball.measurableSet) hbound
      have hzero : eLpNorm (rep u - hExt) 2 (volume.restrict W) = 0 := by
        refine le_antisymm (ge_of_tendsto (by simpa only [add_zero] using htend_W.add htend_h)
          (Filter.Eventually.of_forall fun m ↦ ?_)) bot_le
        have hsub : rep u - hExt = -(rep (seq m) - rep u) + (rep (seq m) - hExt) := by
          funext ξ; simp
        rw [hsub, ← eLpNorm_neg (rep (seq m) - rep u)]
        exact eLpNorm_add_le (by norm_num)
      have heq_W : EqOn (rep u) hExt W := Measure.eqOn_open_of_ae_eq
        (((eLpNorm_eq_zero_iff (by norm_num)).mp hzero).mono fun _ h ↦ sub_eq_zero.mp h)
        isOpen_ball ((hrep_cont u).mono hWV) hhExt_cont
      have hdense : Dense ({x : K | x.val ∈ W}) := by
        rw [dense_iff_closure_eq]; ext ⟨ξ, hξ⟩; simp only [mem_univ, iff_true]
        have hξ_cl : ξ ∈ closure W := by rwa [closure_ball ξ₀ hr₁.ne']
        obtain ⟨xseq, hxW, hxtend⟩ := mem_closure_iff_seq_limit.1 hξ_cl
        exact mem_closure_iff_seq_limit.2
          ⟨fun m ↦ ⟨xseq m, hWK (hxW m)⟩, hxW, tendsto_subtype_rng.mpr hxtend⟩
      refine ContinuousMap.ext (congrFun (Continuous.ext_on hdense h.continuous
        (evalL u).continuous ?_))
      rintro ⟨ξ, hξ⟩ hξW
      change h ⟨ξ, hξ⟩ = rep u ξ
      simpa only [hExt, hξ, ↓reduceDIte] using (heq_W hξW).symm
  refine ⟨‖evalCLM‖, norm_nonneg evalCLM, fun u g hg hug ξ hξ ↦ ?_⟩
  have h1 : g ξ = evalCLM u ⟨ξ, hξ⟩ := by
    rw [ContinuousLinearMap.coeFn_ofSeqClosedGraph]
    exact (hrep_unique u hg hug (hKV hξ)).symm
  rw [h1, ← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm (evalCLM u) ⟨ξ, hξ⟩).trans (evalCLM.le_opNorm u)

/-- Multilinear Cauchy–Schwarz norm bound in the standard basis of `EuclideanSpace ℝ (Fin d)`. -/
private lemma norm_multilinear_sq_le_sum_basis_sq {d j : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin d)) ℝ) :
    ‖A‖ ^ 2 ≤ ∑ α : Fin j → Fin d, (A (fun l ↦ EuclideanSpace.single (α l) 1)) ^ 2 := by
  have hS_nn : 0 ≤ ∑ α : Fin j → Fin d, (A (fun l ↦ EuclideanSpace.single (α l) 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  suffices h : ‖A‖ ≤ Real.sqrt (∑ α : Fin j → Fin d,
      (A (fun l ↦ EuclideanSpace.single (α l) 1)) ^ 2) by
    simpa only [Real.sq_sqrt hS_nn] using pow_le_pow_left₀ (norm_nonneg _) h 2
  refine ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ ?_
  have hexpand : A v = ∑ α : Fin j → Fin d,
      (∏ l, v l (α l)) * A (fun l ↦ EuclideanSpace.single (α l) 1) := by
    have hv_eq : v = fun l ↦ ∑ i : Fin d, (v l i) • EuclideanSpace.single i (1 : ℝ) := by
      funext l; ext i; simp [Pi.single_apply]
    conv_lhs => rw [hv_eq]
    rw [ContinuousMultilinearMap.map_sum_finset]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [A.map_smul_univ]; rfl
  have hprod_sq : ∑ α : Fin j → Fin d, (∏ l, v l (α l)) ^ 2 = (∏ l, ‖v l‖) ^ 2 := by
    have h1 : ∀ α : Fin j → Fin d, (∏ l, v l (α l)) ^ 2 = ∏ l, (v l (α l)) ^ 2 :=
      fun α ↦ (Finset.prod_pow Finset.univ 2 (fun l ↦ v l (α l))).symm
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun l i ↦ (v l i) ^ 2), ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun l _ ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun α : Fin j → Fin d ↦ ∏ l, v l (α l))
    (fun α : Fin j → Fin d ↦ A (fun l ↦ EuclideanSpace.single (α l) 1))
  rw [← hexpand, hprod_sq] at hcs
  rw [Real.norm_eq_abs]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  rwa [sq_abs, mul_pow, Real.sq_sqrt hS_nn, mul_comm]

/-- Iterated `Wkp.lineDerivL` operator along a multi-index `α : Fin j → Fin (n + 1)`. -/
private def wkpIteratedLineDerivL {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (k : ℕ) : (j : ℕ) → (Fin j → Fin (n + 1)) →
    Wkp volume V 2 (k + j) →L[ℝ] Wkp volume V 2 k
  | 0, _ => ContinuousLinearMap.id ℝ _
  | j + 1, α =>
      (wkpIteratedLineDerivL k j (Fin.init α)).comp
        (Wkp.lineDerivL (EuclideanSpace.single (α (Fin.last j)) 1) (k + j))

/-- For a `C^j` representative `g` of `u ∈ W^{k + j, 2}(V)`, applying `wkpIteratedLineDerivL`
produces a `W^{k, 2}(V)` representative of the iterated directional derivative. -/
private lemma value_wkpIteratedLineDerivL_ae_eq {n : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (k : ℕ) :
    ∀ (j : ℕ) (α : Fin j → Fin (n + 1)) (u : Wkp volume V 2 (k + j))
      {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
      ContDiffOn ℝ j g (V : Set _) →
      (Wkp.value (k + j) u : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] g →
      (Wkp.value k (wkpIteratedLineDerivL k j α u) : _ → ℝ) =ᵐ[volume.restrict (V : Set _)]
        fun ξ ↦ iteratedFDeriv ℝ j g ξ (fun l ↦ EuclideanSpace.single (α l) 1)
  | 0, α, u, g, _, hug => by
      have h0 : (Wkp.value k u : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] g := hug
      exact h0.mono fun _ hξ ↦ by
        simpa only [wkpIteratedLineDerivL, ContinuousLinearMap.id_apply, iteratedFDeriv_zero_apply]
          using hξ
  | j + 1, α, u, g, hg, hug => by
      let v₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (α (Fin.last j)) 1
      let g₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun ξ ↦ fderiv ℝ g ξ v₀
      have hg₁_cd : ContDiffOn ℝ j g₁ (V : Set _) :=
        (hg.fderiv_of_isOpen V.isOpen (by norm_cast)).clm_apply contDiffOn_const
      have hdiff : ∀ ξ ∈ (V : Set _), DifferentiableAt ℝ g ξ := fun ξ hξ ↦
        ((hg.of_le (by norm_cast; omega : (1 : ℕ∞ω) ≤ (j + 1 : ℕ))).contDiffAt
          (V.isOpen.mem_nhds hξ)).differentiableAt one_ne_zero
      have hline_eq : ∀ ξ ∈ (V : Set _), lineDeriv ℝ g ξ v₀ = g₁ ξ :=
        fun ξ hξ ↦ (hdiff ξ hξ).lineDeriv_eq_fderiv
      have hu₁_ae : (Wkp.value (k + j) (Wkp.lineDerivL v₀ (k + j) u) : _ → ℝ) =ᵐ[
          volume.restrict (V : Set _)] g₁ := by
        filter_upwards [((Wkp.hasWeakLineDerivOn_lineDerivL v₀ (k + j) u).congr_ae hug
            ).ae_eq_lineDeriv
              ((hg₁_cd.continuousOn.congr hline_eq).locallyIntegrableOn V.isOpen.measurableSet)
              (fun ξ hξ ↦ (hdiff ξ hξ).lineDifferentiableAt),
          ae_restrict_mem V.isOpen.measurableSet] with ξ hξ hξV
        exact hξ.trans (hline_eq ξ hξV)
      refine (value_wkpIteratedLineDerivL_ae_eq k j (Fin.init α)
        (Wkp.lineDerivL v₀ (k + j) u) hg₁_cd hu₁_ae).trans ?_
      filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with ξ hξV
      let ev : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ v₀
      have hcomp := ev.iteratedFDeriv_comp_left
        ((hg.fderiv_of_isOpen V.isOpen (by norm_cast)).contDiffAt (V.isOpen.mem_nhds hξV)) le_rfl
      have h1 : iteratedFDeriv ℝ j g₁ ξ (fun l ↦ EuclideanSpace.single (Fin.init α l) 1) =
          iteratedFDeriv ℝ j (fderiv ℝ g) ξ
            (fun l ↦ EuclideanSpace.single (Fin.init α l) 1) v₀ := by
        change iteratedFDeriv ℝ j (ev ∘ fderiv ℝ g) ξ _ = _; rw [hcomp]; rfl
      rw [h1]
      exact (iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := g) (n := j) (x := ξ)
        (fun l ↦ EuclideanSpace.single (α l) 1)).symm

/-- Quantitative Sobolev embedding `W^{k₀ + j, 2}(ball ξ₀ r₂) → C^j(closedBall ξ₀ r₁)` for
`n + 1 < 2 * k₀` and `0 < r₁ < r₂`. -/
private lemma exists_iteratedFDeriv_le_mul_wkp_norm_ball {n : ℕ}
    {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {k₀ : ℕ} (hk₀ : n + 1 < 2 * k₀) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Wkp volume (⟨ball ξ₀ r₂, isOpen_ball⟩ : Opens _) 2 (k₀ + j))
        (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        ContDiffOn ℝ j g (ball ξ₀ r₂) →
        (Wkp.value (k₀ + j) u : _ → ℝ) =ᵐ[volume.restrict (ball ξ₀ r₂)] g →
        ∀ ξ ∈ closedBall ξ₀ r₁, ‖iteratedFDeriv ℝ j g ξ‖ ≤ C * ‖u‖ := by
  let V : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball ξ₀ r₂, isOpen_ball⟩
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_sup_le_mul_wkp_norm_ball hr₁ hr₁₂ hk₀
  set C : ℝ := ∑ α : Fin j → Fin (n + 1), C₀ * ‖wkpIteratedLineDerivL (V := V) k₀ j α‖
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ mul_nonneg hC₀_nn (norm_nonneg _),
    fun u g hg hug ξ hξ ↦ ?_⟩
  have hcomp_bound : ∀ α : Fin j → Fin (n + 1),
      |iteratedFDeriv ℝ j g ξ (fun l ↦ EuclideanSpace.single (α l) 1)| ≤
        C₀ * ‖wkpIteratedLineDerivL (V := V) k₀ j α‖ * ‖u‖ := fun α ↦ by
    have hcont : ContinuousOn
        (fun y ↦ iteratedFDeriv ℝ j g y (fun l ↦ EuclideanSpace.single (α l) 1)) (ball ξ₀ r₂) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin (n + 1))) ℝ
        (fun l ↦ EuclideanSpace.single (α l) 1)).continuous.comp_continuousOn
        ((hg.continuousOn_iteratedFDerivWithin le_rfl isOpen_ball.uniqueDiffOn).congr fun y hy ↦
          (iteratedFDerivWithin_of_isOpen j isOpen_ball hy).symm)
    calc |iteratedFDeriv ℝ j g ξ (fun l ↦ EuclideanSpace.single (α l) 1)|
        ≤ C₀ * ‖wkpIteratedLineDerivL (V := V) k₀ j α u‖ :=
          hC₀ _ _ hcont (value_wkpIteratedLineDerivL_ae_eq (V := V) k₀ j α u hg hug) ξ hξ
      _ ≤ C₀ * (‖wkpIteratedLineDerivL (V := V) k₀ j α‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((wkpIteratedLineDerivL (V := V) k₀ j α).le_opNorm u) hC₀_nn
      _ = C₀ * ‖wkpIteratedLineDerivL (V := V) k₀ j α‖ * ‖u‖ := by ring
  have hsq : ‖iteratedFDeriv ℝ j g ξ‖ ^ 2 ≤ (C * ‖u‖) ^ 2 :=
    calc ‖iteratedFDeriv ℝ j g ξ‖ ^ 2
        ≤ ∑ α : Fin j → Fin (n + 1),
            (iteratedFDeriv ℝ j g ξ (fun l ↦ EuclideanSpace.single (α l) 1)) ^ 2 :=
          norm_multilinear_sq_le_sum_basis_sq (iteratedFDeriv ℝ j g ξ)
      _ ≤ ∑ α : Fin j → Fin (n + 1), (C₀ * ‖wkpIteratedLineDerivL (V := V) k₀ j α‖ * ‖u‖) ^ 2 :=
          Finset.sum_le_sum fun α _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcomp_bound α) 2
      _ ≤ (∑ α : Fin j → Fin (n + 1), C₀ * ‖wkpIteratedLineDerivL (V := V) k₀ j α‖ * ‖u‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun α _ ↦ by positivity
      _ = (C * ‖u‖) ^ 2 := by rw [← Finset.sum_mul]
  exact le_of_sq_le_sq hsq (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (norm_nonneg _))

end CaccioppoliAndSobolev

/-! ### Section 4: Quantitative chart elliptic estimate and Parseval derivative bound -/

section QuantitativeChartEllipticEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A classical `C²` solution to `-div(a ∇g) = f` on `B` satisfies the weak equation on `H¹₀(B)`. -/
private lemma energyFormH1_eq_setIntegral_of_divMatrixGradient {n : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha_c1 : ∀ i j, ContDiffOn ℝ 1 (fun ξ ↦ a ξ i j) (B : Set _))
    (hcoeff : MemLp (fun ξ ↦ energyIntegrand (a ξ) 0 0) ⊤ (volume.restrict (B : Set _)))
    {g f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : ContDiffOn ℝ 2 g (B : Set _))
    {u : W1p volume B 2} (hug : W1p.value u =ᵐ[volume.restrict (B : Set _)] g)
    {F : Lp ℝ 2 (volume.restrict (B : Set _))}
    (hFf : (F : _ → ℝ) =ᵐ[volume.restrict (B : Set _)] f)
    (hdiv : ∀ ξ ∈ (B : Set _), divMatrixGradient a g ξ = -f ξ) :
    ∀ v : W1p0 volume B 2,
      energyFormH1 a 0 0 u (v : W1p volume B 2) =
        ∫ ξ in B, F ξ * W1p.value (v : W1p volume B 2) ξ := by
  let Φ : W1p volume B 2 →L[ℝ] ℝ := energyFormH1L hcoeff u - (innerSL ℝ F).comp W1p.value
  have hΦ_eq : ∀ w : W1p volume B 2,
      Φ w = energyFormH1 a 0 0 u w - ∫ ξ in B, F ξ * W1p.value w ξ := fun w ↦ by
    simp only [Φ, sub_apply, ContinuousLinearMap.comp_apply, energyFormH1L_apply,
      innerSL_apply_apply, L2.inner_def, RCLike.inner_apply, conj_trivial]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hgrad := W1p.gradient_ae_eq_of_contDiffOn u (hg.of_le one_le_two) hug
  have hzero : ∀ φ : 𝓓(B, ℝ), W1p.ofTestFunctionₗ volume B 2 φ ∈ Φ ⁻¹' ({0} : Set ℝ) := fun φ ↦ by
    simp only [mem_preimage, mem_singleton_iff, hΦ_eq, sub_eq_zero]
    rw [energyFormH1_zero_zero_eq_setIntegral]
    calc ∫ ξ in B, matrixBilinearForm (a ξ)
            (W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) ξ) (W1p.gradient u ξ)
        = ∫ ξ in B, matrixBilinearForm (a ξ) (∇ (φ : _ → ℝ) ξ) (∇ g ξ) := by
          refine integral_congr_ae ?_
          filter_upwards [hgrad, gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with ξ hξ hφξ
          rw [W1p.gradient_ofTestFunctionₗ, hφξ, hξ]
      _ = ∫ ξ, matrixBilinearForm (a ξ) (∇ (φ : _ → ℝ) ξ) (∇ g ξ) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
            rw [gradient_of_notMem_tsupport fun h ↦ hξ (φ.tsupport_subset h), map_zero, zero_apply]
      _ = -∫ ξ, φ ξ * divMatrixGradient a g ξ :=
          integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient ha_c1 hg φ
      _ = -∫ ξ in B, φ ξ * divMatrixGradient a g ξ := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
            simp [φ.zero_on_compl hξ]]
      _ = ∫ ξ in B, f ξ * φ ξ := by
          rw [← integral_neg]
          exact setIntegral_congr_fun B.isOpen.measurableSet fun ξ hξ ↦ by rw [hdiv ξ hξ]; ring
      _ = ∫ ξ in B, F ξ * W1p.value (W1p.ofTestFunctionₗ volume B 2 φ) ξ := by
          refine integral_congr_ae ?_
          filter_upwards [hFf, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ]
            with ξ hF hφ; rw [hF, hφ]
  intro v
  exact sub_eq_zero.mp ((hΦ_eq _).symm.trans
    (w1p0Submodule_subset_of_isClosed (isClosed_singleton.preimage Φ.continuous) hzero v.property))

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Open chart preimage and smoothness of `u ∘ hkCoordFromEuc` for `u ∈ C^∞(U)`. -/
private lemma chart_pullback_smooth {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {r₂ : ℝ} (hr₂ : closedBall (hkCoordToEuc I hdim p p) r₂ ⊆ hkCoordTarget I hdim p)
    {U : Set M} (hU : IsOpen U)
    (hclU : hkCoordFromEuc I hdim p '' closedBall (hkCoordToEuc I hdim p p) r₂ ⊆ U)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) ∞ u U) :
    IsOpen (hkCoordTarget I hdim p ∩ hkCoordFromEuc I hdim p ⁻¹' U) ∧
      closedBall (hkCoordToEuc I hdim p p) r₂ ⊆
        hkCoordTarget I hdim p ∩ hkCoordFromEuc I hdim p ⁻¹' U ∧
      ContDiffOn ℝ ∞ (u ∘ hkCoordFromEuc I hdim p)
        (hkCoordTarget I hdim p ∩ hkCoordFromEuc I hdim p ⁻¹' U) :=
  ⟨((contMDiffOn_hkCoordFromEuc hdim p).continuousOn).isOpen_inter_preimage
      (isOpen_hkCoordTarget hdim p) hU,
    fun ξ hξ ↦ ⟨hr₂ hξ, hclU ⟨ξ, hξ, rfl⟩⟩,
    contMDiffOn_iff_contDiffOn.1 (hu.comp
      ((contMDiffOn_hkCoordFromEuc hdim p).mono inter_subset_left) fun _ hξ ↦ hξ.2)⟩

omit [I.Boundaryless] in
/-- Positive chart-density `L²` comparison constants between Euclidean balls and
`riemannianVolume`. -/
private lemma exists_chart_l2_comparison {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (p : M) {r₂ : ℝ} (hr₂_pos : 0 < r₂)
    (hr₂ : closedBall (hkCoordToEuc I hdim p p) r₂ ⊆ hkCoordTarget I hdim p) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      ∀ {r : ℝ}, r ≤ r₂ → ∀ {g : M → ℝ},
        ContinuousOn (g ∘ hkCoordFromEuc I hdim p)
          (closedBall (hkCoordToEuc I hdim p p) r₂) →
        (∫ ξ in ball (hkCoordToEuc I hdim p p) r, (g (hkCoordFromEuc I hdim p ξ)) ^ 2 ≤
          c₁ * ∫ x in hkCoordFromEuc I hdim p '' ball (hkCoordToEuc I hdim p p) r₂,
            (g x) ^ 2 ∂riemannianVolume I M) ∧
        (∫ ξ in ball (hkCoordToEuc I hdim p p) r₂,
            (hkChartDensityCoord I hdim p ξ * g (hkCoordFromEuc I hdim p ξ)) ^ 2 ≤
          c₂ * ∫ x in hkCoordFromEuc I hdim p '' ball (hkCoordToEuc I hdim p p) r₂,
            (g x) ^ 2 ∂riemannianVolume I M) := by
  let ξ₀ := hkCoordToEuc I hdim p p
  let B₂ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball ξ₀ r₂, isOpen_ball⟩
  have hK : IsCompact (closedBall ξ₀ r₂) := isCompact_closedBall ξ₀ r₂
  have hρ_cont : ContinuousOn (hkChartDensityCoord I hdim p) (closedBall ξ₀ r₂) :=
    ((contDiffOn_hkChartDensityCoord hdim p).mono hr₂).continuousOn
  obtain ⟨ξ_min, hξ_min, hmin⟩ := hK.exists_isMinOn ⟨ξ₀, mem_closedBall_self hr₂_pos.le⟩ hρ_cont
  obtain ⟨ξ_max, hξ_max, hmax⟩ := hK.exists_isMaxOn ⟨ξ₀, mem_closedBall_self hr₂_pos.le⟩ hρ_cont
  set ρ_min := hkChartDensityCoord I hdim p ξ_min
  set ρ_max := hkChartDensityCoord I hdim p ξ_max
  have hρ_min : 0 < ρ_min := hkChartDensityCoord_pos hdim p (hr₂ hξ_min)
  refine ⟨1 / ρ_min, ρ_max, by positivity, (hkChartDensityCoord_pos hdim p (hr₂ hξ_max)).le,
    fun {r} hrr₂ {g} hg_cont ↦ ?_⟩
  have hg_int :=
    ((hg_cont.pow 2).integrableOn_compact (μ := volume) hK).mono_set ball_subset_closedBall
  have hρg_int := ((hρ_cont.mul (hg_cont.pow 2)).integrableOn_compact (μ := volume) hK).mono_set
    ball_subset_closedBall
  have hchg : ∫ x in hkCoordFromEuc I hdim p '' ball ξ₀ r₂, (g x) ^ 2 ∂riemannianVolume I M =
      ∫ ξ in ball ξ₀ r₂, hkChartDensityCoord I hdim p ξ * (g (hkCoordFromEuc I hdim p ξ)) ^ 2 :=
    setIntegral_riemannianVolume_eq_hkCoord hdim p (B := B₂) (ball_subset_closedBall.trans hr₂) _
  refine ⟨?_, ?_⟩
  · have hmono := setIntegral_mono_set hg_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall (ball_subset_ball hrr₂))
    rw [hchg, one_div, le_inv_mul_iff₀ hρ_min]
    refine (mul_le_mul_of_nonneg_left hmono hρ_min.le).trans ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hg_int.const_mul _) hρg_int isOpen_ball.measurableSet
      fun ξ hξ ↦ mul_le_mul_of_nonneg_right (hmin (ball_subset_closedBall hξ)) (sq_nonneg _)
  · rw [hchg, ← integral_const_mul]
    refine setIntegral_mono_on
      ((((hρ_cont.mul hg_cont).pow 2).integrableOn_compact hK).mono_set ball_subset_closedBall)
      (hρg_int.const_mul _) isOpen_ball.measurableSet fun ξ hξ ↦ ?_
    rw [show (hkChartDensityCoord I hdim p ξ * g (hkCoordFromEuc I hdim p ξ)) ^ 2 =
      hkChartDensityCoord I hdim p ξ *
        (hkChartDensityCoord I hdim p ξ * (g (hkCoordFromEuc I hdim p ξ)) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (hmax (ball_subset_closedBall hξ))
      (mul_nonneg (hρ_min.le.trans (hmin (ball_subset_closedBall hξ))) (sq_nonneg _))

/-- Cast a `W^{k₁,2}` element along an equality `k₁ = k₂` preserving value and norm. -/
private lemma wkp_cast_eq {n k₁ k₂ : ℕ} {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (h : k₁ = k₂) (W : Wkp volume V 2 k₁) :
    ∃ W' : Wkp volume V 2 k₂,
      (Wkp.value k₂ W' : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] Wkp.value k₁ W ∧ ‖W'‖ = ‖W‖ := by
  subst h; exact ⟨W, Filter.EventuallyEq.rfl, rfl⟩

/-- Inductive quantitative `W^{2k, 2}` elliptic estimate on concentric Euclidean chart balls,
with constant independent of the ambient open neighborhood `U`. -/
private lemma exists_chart_wkp_bound_of_iteratedLaplace {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (p : M) :
    ∀ (k : ℕ) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ →
      closedBall (hkCoordToEuc I hdim p p) r₂ ⊆ hkCoordTarget I hdim p →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {U : Set M}, IsOpen U →
          hkCoordFromEuc I hdim p '' closedBall (hkCoordToEuc I hdim p p) r₂ ⊆ U →
          ∀ {u : M → ℝ}, ContMDiffOn I 𝓘(ℝ) ∞ u U →
            ∃ W : Wkp volume
                (⟨ball (hkCoordToEuc I hdim p p) r₁, isOpen_ball⟩ :
                  Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2 (2 * k),
              (Wkp.value (2 * k) W : _ → ℝ) =ᵐ[
                  volume.restrict (ball (hkCoordToEuc I hdim p p) r₁)]
                (u ∘ hkCoordFromEuc I hdim p) ∧
              ‖W‖ ≤ C * ∑ i ∈ Finset.range (k + 1),
                Real.sqrt (∫ x in hkCoordFromEuc I hdim p ''
                    ball (hkCoordToEuc I hdim p p) r₂,
                  ((fun f ↦ -laplaceBeltrami I f)^[i] u x) ^ 2 ∂riemannianVolume I M) := by
  let ξ₀ := hkCoordToEuc I hdim p p
  intro k
  induction k with
  | zero =>
    intro r₁ r₂ hr₁ hr₁₂ hr₂
    obtain ⟨c₁, _, hc₁, _, hl2⟩ := exists_chart_l2_comparison hdim p (hr₁.trans hr₁₂) hr₂
    refine ⟨Real.sqrt c₁, Real.sqrt_nonneg _, fun {U} hU hclU {u} hu ↦ ?_⟩
    obtain ⟨hUc_open, hcl_Uc, hv_cd⟩ := chart_pullback_smooth hdim p hr₂ hU hclU hu
    let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball ξ₀ r₁, isOpen_ball⟩
    obtain ⟨W, hW_ae⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := B₁) (p := 2) 0 hUc_open (hv_cd.of_le (WithTop.coe_le_coe.2 le_top))
      (isCompact_closedBall ξ₀ r₂)
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hr₁₂.le)) hcl_Uc
    refine ⟨W, hW_ae, ?_⟩
    have hsq : ‖W‖ ^ 2 ≤ c₁ *
        ∫ x in hkCoordFromEuc I hdim p '' ball ξ₀ r₂, (u x) ^ 2 ∂riemannianVolume I M := by
      rw [show ‖W‖ = ‖Wkp.value 0 W‖ by rw [Wkp.value_zero], lp_norm_sq_eq_integral_sq]
      have heq : ∫ ξ in ball ξ₀ r₁, ‖Wkp.value 0 W ξ‖ ^ 2 =
          ∫ ξ in ball ξ₀ r₁, (u (hkCoordFromEuc I hdim p ξ)) ^ 2 :=
        integral_congr_ae (hW_ae.mono fun ξ hξ ↦ by
          dsimp only; rw [hξ, Real.norm_eq_abs, sq_abs]; rfl)
      change ∫ ξ in ball ξ₀ r₁, ‖Wkp.value 0 W ξ‖ ^ 2 ≤ _
      rw [heq]; exact (hl2 hr₁₂.le (hv_cd.continuousOn.mono hcl_Uc)).1
    have hle := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_mul hc₁] at hle
    simpa only [zero_add, Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq]
      using hle
  | succ k ih =>
    intro r₁ r₂ hr₁ hr₁₂ hr₂
    set r' : ℝ := (r₁ + r₂) / 2 with hr'_def
    have hr₁' : r₁ < r' := by linarith
    have hr'₂ : r' < r₂ := by linarith
    let B₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball ξ₀ r₁, isOpen_ball⟩
    let B' : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball ξ₀ r', isOpen_ball⟩
    have hcl_comp : ∀ r : ℝ, IsCompact (closure (ball ξ₀ r)) := fun r ↦
      (isCompact_closedBall ξ₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
    have hcl_B₁_sub : closure (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ (B' : Set _) :=
      closure_ball_subset_closedBall.trans (closedBall_subset_ball hr₁')
    have hcl_B'_t : closure (B' : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
        hkCoordTarget I hdim p :=
      closure_ball_subset_closedBall.trans ((closedBall_subset_closedBall hr'₂.le).trans hr₂)
    have hB₂_t : ball ξ₀ r₂ ⊆ hkCoordTarget I hdim p := ball_subset_closedBall.trans hr₂
    obtain ⟨c₁, c₂, hc₁, hc₂, hl2⟩ := exists_chart_l2_comparison hdim p (hr₁.trans hr₁₂) hr₂
    obtain ⟨lam, Lam, hell_cl⟩ :=
      exists_uniformlyEllipticOn_hkChartDivMatrix hdim p (isCompact_closedBall ξ₀ r₂) hr₂
    have hell₂ := hell_cl.mono_set (ball_subset_closedBall (x := ξ₀) (ε := r₂))
    have ha_c1_₂ : ∀ i j, ContDiffOn ℝ 1 (fun ξ ↦ hkChartDivMatrix I hdim p ξ i j) (ball ξ₀ r₂) :=
      fun i j ↦ ((contDiffOn_hkChartDivMatrix_entry hdim p i j).mono hB₂_t).of_le
        (WithTop.coe_le_coe.2 le_top)
    have hcoeff' : MemLp (fun ξ ↦ energyIntegrand (hkChartDivMatrix I hdim p ξ) 0 0) ⊤
        (volume.restrict (B' : Set _)) :=
      memLp_energyIntegrand_of_continuousOn (hcl_comp r')
        (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
          ((contDiffOn_hkChartDivMatrix_entry hdim p i j).mono hcl_B'_t).continuousOn)
        continuousOn_const continuousOn_const
    obtain ⟨C_cac, hC_cac_nn, hC_cac⟩ :=
      exists_caccioppoli_w1p_bound_ball (hr₁.trans hr₁') hr'₂ hell₂ ha_c1_₂
    obtain ⟨C_ih, hC_ih_nn, hC_ih⟩ := ih (hr₁.trans hr₁') hr'₂ hr₂
    obtain ⟨C_mul, hC_mul_nn, hC_mul⟩ := exists_wkp_mul_contDiffOn_bound
      (isOpen_hkCoordTarget hdim p) (hcl_comp r') hcl_B'_t (contDiffOn_hkChartDensityCoord hdim p)
      (2 * k)
    obtain ⟨C_gain, hC_gain_nn, hC_gain⟩ := exists_wkp_elliptic_gain_bound (hcl_comp r₁) hcl_B₁_sub
      (hell₂.mono_set (ball_subset_ball hr'₂.le))
      (fun i j ↦ (contDiffOn_hkChartDivMatrix_entry hdim p i j).mono
        (subset_closure.trans hcl_B'_t)) hcoeff' (2 * k)
    let C : ℝ := C_gain * (C_cac * (Real.sqrt c₁ + Real.sqrt c₂) + C_mul * C_ih)
    refine ⟨C, by positivity, fun {U} hU hclU {u} hu ↦ ?_⟩
    obtain ⟨hUc_open, hcl_Uc, hv_cd⟩ := chart_pullback_smooth hdim p hr₂ hU hclU hu
    let w : M → ℝ := -laplaceBeltrami I u
    have hw : ContMDiffOn I 𝓘(ℝ) ∞ w U := (contMDiffOn_laplaceBeltrami hU hu).neg
    have hw_cd := (chart_pullback_smooth hdim p hr₂ hU hclU hw).2.2
    let f_coord := fun ξ ↦ hkChartDensityCoord I hdim p ξ * w (hkCoordFromEuc I hdim p ξ)
    have hf_cont : ContinuousOn f_coord (closedBall ξ₀ r₂) :=
      (((contDiffOn_hkChartDensityCoord hdim p).mono hr₂).continuousOn).mul
        (hw_cd.continuousOn.mono hcl_Uc)
    have hdiv : ∀ ξ ∈ ball ξ₀ r₂,
        divMatrixGradient (hkChartDivMatrix I hdim p) (u ∘ hkCoordFromEuc I hdim p) ξ =
          -f_coord ξ := fun ξ hξ ↦ by
      have hform := hkChartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim p
        (hkCoordFromEuc_mem_chart_source hdim (hB₂_t hξ))
        ((hu.contMDiffAt (hU.mem_nhds (hclU ⟨ξ, ball_subset_closedBall hξ, rfl⟩))).of_le
          (WithTop.coe_le_coe.2 le_top))
      rw [hkCoordToEuc_hkCoordFromEuc hdim (hB₂_t hξ), ← hkChartDensityCoord_apply] at hform
      dsimp only [f_coord, w, Pi.neg_apply]; linarith
    obtain ⟨u_H1, hu_H1_ae, _⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := B') (p := 2) hUc_open (hv_cd.of_le (WithTop.coe_le_coe.2 le_top))
      (isCompact_closedBall ξ₀ r₂)
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hr'₂.le)) hcl_Uc
    let N : (M → ℝ) → ℝ := fun g ↦
      Real.sqrt (∫ x in hkCoordFromEuc I hdim p '' ball ξ₀ r₂, (g x) ^ 2 ∂riemannianVolume I M)
    let S_sum : ℝ := ∑ i ∈ Finset.range (k + 2), N ((fun f ↦ -laplaceBeltrami I f)^[i] u)
    have hterm_le : ∀ i < k + 2, N ((fun f ↦ -laplaceBeltrami I f)^[i] u) ≤ S_sum := fun i hi ↦
      Finset.single_le_sum (f := fun i ↦ N ((fun f ↦ -laplaceBeltrami I f)^[i] u))
        (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_range.2 hi)
    have hu_H1_le : ‖u_H1‖ ≤ C_cac * (Real.sqrt c₁ + Real.sqrt c₂) * S_sum := by
      have h1 : Real.sqrt (∫ ξ in ball ξ₀ r₂, (u (hkCoordFromEuc I hdim p ξ)) ^ 2) ≤
          Real.sqrt c₁ * S_sum :=
        ((Real.sqrt_le_sqrt (hl2 le_rfl (hv_cd.continuousOn.mono hcl_Uc)).1).trans_eq
          (Real.sqrt_mul hc₁ _)).trans
          (mul_le_mul_of_nonneg_left (hterm_le 0 (by omega)) (Real.sqrt_nonneg _))
      have h2 : Real.sqrt (∫ ξ in ball ξ₀ r₂, (f_coord ξ) ^ 2) ≤ Real.sqrt c₂ * S_sum :=
        ((Real.sqrt_le_sqrt (hl2 le_rfl (hw_cd.continuousOn.mono hcl_Uc)).2).trans_eq
          (Real.sqrt_mul hc₂ _)).trans
          (mul_le_mul_of_nonneg_left (hterm_le 1 (by omega)) (Real.sqrt_nonneg _))
      exact ((hC_cac hUc_open hcl_Uc hv_cd hf_cont hdiv u_H1 hu_H1_ae).trans
        (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_cac_nn)).trans_eq (by ring)
    obtain ⟨W_w, hW_w_ae, hW_w_le⟩ := hC_ih hU hclU hw
    obtain ⟨F_wkp, hF_wkp_ae, hF_wkp_le⟩ := hC_mul W_w
    have hF_ae : (Wkp.value (2 * k) F_wkp : _ → ℝ) =ᵐ[volume.restrict (B' : Set _)] f_coord := by
      filter_upwards [hF_wkp_ae, hW_w_ae] with ξ h1 h2; rw [h1, h2]; rfl
    have hF_le : ‖F_wkp‖ ≤ C_mul * C_ih * S_sum := by
      have hshift : ∑ i ∈ Finset.range (k + 1), N ((fun f ↦ -laplaceBeltrami I f)^[i] w) ≤
          S_sum := by
        have heq : ∑ i ∈ Finset.range (k + 1), N ((fun f ↦ -laplaceBeltrami I f)^[i] w) =
            ∑ i ∈ Finset.range (k + 1), N ((fun f ↦ -laplaceBeltrami I f)^[i + 1] u) :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp only [N, w]; rw [Function.iterate_succ_apply]
        rw [show S_sum = ∑ i ∈ Finset.range (k + 1), N ((fun f ↦ -laplaceBeltrami I f)^[i + 1] u) +
            N ((fun f ↦ -laplaceBeltrami I f)^[0] u) from
          Finset.sum_range_succ' (fun i ↦ N ((fun f ↦ -laplaceBeltrami I f)^[i] u)) (k + 1), heq]
        exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      exact (hF_wkp_le.trans (mul_le_mul_of_nonneg_left
        (hW_w_le.trans (mul_le_mul_of_nonneg_left hshift hC_ih_nn)) hC_mul_nn)).trans_eq (by ring)
    have hweak := energyFormH1_eq_setIntegral_of_divMatrixGradient
      (fun i j ↦ (ha_c1_₂ i j).mono (ball_subset_ball hr'₂.le)) hcoeff'
      ((hv_cd.mono ((ball_subset_ball hr'₂.le).trans
        (ball_subset_closedBall.trans hcl_Uc))).of_le (WithTop.coe_le_coe.2 le_top))
      hu_H1_ae hF_ae (fun ξ hξ ↦ hdiv ξ (ball_subset_ball hr'₂.le hξ))
    obtain ⟨U_wkp, hU_wkp_ae⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := B₁) (p := 2) (2 * k + 2) hUc_open (hv_cd.of_le (WithTop.coe_le_coe.2 le_top))
      (isCompact_closedBall ξ₀ r₂)
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hr₁₂.le)) hcl_Uc
    have hU_eq : Wkp.value (2 * k + 2) U_wkp =
        W1p.value (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hcl_B₁_sub))
          u_H1) := Lp.ext <| by
      filter_upwards [hU_wkp_ae, ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr₁'.le)
        hu_H1_ae, W1p.value_restrictL_ae
          (SetLike.coe_subset_coe.mp (subset_closure.trans hcl_B₁_sub)) u_H1] with ξ h1 h2 h3
      rw [h1, ← h2, ← h3]
    refine ⟨U_wkp, hU_wkp_ae, ?_⟩
    exact ((hC_gain u_H1 F_wkp hweak U_wkp hU_eq).trans
      (mul_le_mul_of_nonneg_left (add_le_add hu_H1_le hF_le) hC_gain_nn)).trans_eq (by
        dsimp only [C]; ring)

/-- **Quantitative chart `L²`-to-`C^j` elliptic estimate.**
On concentric Euclidean chart balls `ball ξ₀ r₁ ⊂⊂ ball ξ₀ r₂ ⊂ hkCoordTarget`, every smooth
function `u` on an open neighborhood `U` of the image of `closedBall ξ₀ r₂` has its `j`-th
coordinate Fréchet derivative on `closedBall ξ₀ r₁` bounded by a finite sum of `L²` norms of
iterated Laplacians `(-Δ)^i u` over `hkCoordFromEuc '' ball ξ₀ r₂`, with iteration count `m` and
constant `C` independent of `U` and `u`. -/
theorem exists_chart_iteratedFDeriv_bound_of_iteratedLaplace {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (p : M) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hr₂ : Metric.closedBall (hkCoordToEuc I hdim p p) r₂ ⊆ hkCoordTarget I hdim p) (j : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ {U : Set M}, IsOpen U →
        hkCoordFromEuc I hdim p '' Metric.closedBall (hkCoordToEuc I hdim p p) r₂ ⊆ U →
        ∀ {u : M → ℝ}, ContMDiffOn I 𝓘(ℝ) ∞ u U →
          ∀ ξ ∈ Metric.closedBall (hkCoordToEuc I hdim p p) r₁,
            ‖iteratedFDeriv ℝ j (u ∘ hkCoordFromEuc I hdim p) ξ‖ ≤
              C * ∑ i ∈ Finset.range (m + 1),
                Real.sqrt (∫ x in hkCoordFromEuc I hdim p ''
                    Metric.ball (hkCoordToEuc I hdim p p) r₂,
                  ((fun f ↦ -laplaceBeltrami I f)^[i] u x) ^ 2 ∂riemannianVolume I M) := by
  let ξ₀ := hkCoordToEuc I hdim p p
  set k₀ : ℕ := (n + 1) / 2 + 1 + ((n + 1) / 2 + 1 + j) % 2
  set m : ℕ := (k₀ + j) / 2
  have hk₀ : n + 1 < 2 * k₀ := by omega
  have h2m : 2 * m = k₀ + j := by omega
  set r' : ℝ := (r₁ + r₂) / 2 with hr'_def
  have hr₁' : r₁ < r' := by linarith
  have hr'₂ : r' < r₂ := by linarith
  obtain ⟨C_sob, hC_sob_nn, hC_sob⟩ :=
    exists_iteratedFDeriv_le_mul_wkp_norm_ball (ξ₀ := ξ₀) hr₁ hr₁' hk₀ j
  obtain ⟨C_wkp, hC_wkp_nn, hC_wkp⟩ :=
    exists_chart_wkp_bound_of_iteratedLaplace hdim p m (hr₁.trans hr₁') hr'₂ hr₂
  refine ⟨m, C_sob * C_wkp, mul_nonneg hC_sob_nn hC_wkp_nn, fun {U} hU hclU {u} hu ξ hξ ↦ ?_⟩
  obtain ⟨W, hW_ae, hW_le⟩ := hC_wkp hU hclU hu
  obtain ⟨W', hW'_ae, hW'_norm⟩ := wkp_cast_eq h2m W
  obtain ⟨_, hcl_Uc, hv_cd⟩ := chart_pullback_smooth hdim p hr₂ hU hclU hu
  have hv_b' : ContDiffOn ℝ j (u ∘ hkCoordFromEuc I hdim p) (ball ξ₀ r') :=
    (hv_cd.mono ((ball_subset_closedBall.trans (closedBall_subset_closedBall hr'₂.le)).trans
      hcl_Uc)).of_le (WithTop.coe_le_coe.2 le_top)
  calc ‖iteratedFDeriv ℝ j (u ∘ hkCoordFromEuc I hdim p) ξ‖
      ≤ C_sob * ‖W‖ := hW'_norm ▸ hC_sob W' _ hv_b' (hW'_ae.trans hW_ae) ξ hξ
    _ ≤ C_sob * (C_wkp * _) := mul_le_mul_of_nonneg_left hW_le hC_sob_nn
    _ = C_sob * C_wkp * _ := by ring

/-- Elementary exponential-polynomial decay bound `μ^k * exp(-μ * t) ≤ k! / t₀^k`. -/
private lemma pow_mul_exp_neg_le_factorial_div (k : ℕ) {t₀ t μ : ℝ}
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hμ : 0 ≤ μ) :
    μ ^ k * Real.exp (-μ * t) ≤ (k.factorial : ℝ) / t₀ ^ k := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hterm : (μ * t) ^ k / (k.factorial : ℝ) ≤ Real.exp (μ * t) :=
    (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (mul_nonneg hμ ht_pos.le) (k + 1))
  have h1 : (μ * t) ^ k ≤ Real.exp (μ * t) * (k.factorial : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos k))).1 hterm
  have h2 : μ ^ k * t₀ ^ k ≤ (k.factorial : ℝ) * Real.exp (μ * t) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.le ht k) (pow_nonneg hμ k)).trans
      (by rw [← mul_pow, mul_comm (k.factorial : ℝ)]; exact h1)
  refine (le_div_iff₀ (pow_pos ht₀ k)).2 ?_
  calc (μ ^ k * Real.exp (-μ * t)) * t₀ ^ k
      = (μ ^ k * t₀ ^ k) * Real.exp (-(μ * t)) := by rw [neg_mul]; ring
    _ ≤ ((k.factorial : ℝ) * Real.exp (μ * t)) * Real.exp (-(μ * t)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (k.factorial : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- `L²` norm bound on a subset `s ⊆ Ω` for a finite linear combination of orthonormal `L²(Ω)`
basis elements represented by `φ`. -/
private lemma setIntegral_sum_eigenfun_sq_le {Ω : Opens M} {s : Set M} (hsΩ : s ⊆ (Ω : Set M))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
    {φ : ℕ → M → ℝ}
    (hbφ : ∀ k, (b k : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] φ k)
    (F : Finset ℕ) (c : ℕ → ℝ) :
    ∫ x in s, (∑ k ∈ F, c k * φ k x) ^ 2 ∂riemannianVolume I M ≤ ∑ k ∈ F, (c k) ^ 2 := by
  let μ := riemannianVolume I M
  have hg_ae : ∀ G : Finset ℕ, ((∑ k ∈ G, c k • b k : Lp ℝ 2 (μ.restrict (Ω : Set M))) : M → ℝ)
      =ᵐ[μ.restrict (Ω : Set M)] fun x ↦ ∑ k ∈ G, c k * φ k x := fun G ↦ by
    classical
    refine Finset.induction_on G ?_ fun a t ha ih ↦ ?_
    · simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ 2 (μ.restrict (Ω : Set M))).mono fun _ hx ↦ hx
    · have h1 : (∑ k ∈ insert a t, c k • b k : Lp ℝ 2 (μ.restrict (Ω : Set M))) =
          c a • b a + ∑ k ∈ t, c k • b k := Finset.sum_insert ha
      filter_upwards [Lp.coeFn_add (c a • b a) (∑ k ∈ t, c k • b k),
        Lp.coeFn_smul (c a) (b a), hbφ a, ih] with x hadd hsmul hba iht
      rw [h1, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hba, iht, Finset.sum_insert ha]
  let g_Lp : Lp ℝ 2 (μ.restrict (Ω : Set M)) := ∑ k ∈ F, c k • b k
  have hint_Ω : IntegrableOn (fun x ↦ (∑ k ∈ F, c k * φ k x) ^ 2) (Ω : Set M) μ :=
    ((Lp.memLp g_Lp).integrable_sq).congr ((hg_ae F).mono fun x hx ↦ by dsimp only; rw [hx])
  have hnorm_sq : ‖g_Lp‖ ^ 2 = ∑ k ∈ F, (c k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.1 k]; ring
    · intro l _ hlk
      rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 (Ne.symm hlk)]; ring
    · intro h; exact (h hk).elim
  calc ∫ x in s, (∑ k ∈ F, c k * φ k x) ^ 2 ∂μ
      ≤ ∫ x in (Ω : Set M), (∑ k ∈ F, c k * φ k x) ^ 2 ∂μ :=
        setIntegral_mono_set hint_Ω (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall hsΩ)
    _ = ∫ x in (Ω : Set M), ‖g_Lp x‖ ^ 2 ∂μ :=
        integral_congr_ae ((hg_ae F).mono fun x hx ↦ by
          dsimp only; rw [show g_Lp x = ∑ k ∈ F, c k * φ k x from hx, Real.norm_eq_abs, sq_abs])
    _ = ‖g_Lp‖ ^ 2 := (lp_norm_sq_eq_integral_sq g_Lp).symm
    _ = ∑ k ∈ F, (c k) ^ 2 := hnorm_sq

/-- **Domain-independent Parseval eigenfunction derivative bound.**
For any `L²(Ω)` orthonormal eigenbasis `(φ_k, eig_k)` of `-Δ` on an open set `Ω` containing the
compact chart ball `hkCoordFromEuc '' closedBall ξ₀ r₂`, the exponentially weighted Parseval sum
`∑_{k ∈ F} eig_k^{2r} exp(-eig_k t) ‖D^j (φ_k ∘ chart)(ξ)‖²` is uniformly bounded for `t ≥ t_min`
and `ξ ∈ closedBall ξ₀ r₁` by a constant `B` depending only on `p`, `r₁`, `r₂`, `j`, `r`, and
`t_min` (independent of `Ω`, `b`, `eig`, `φ`, `t`, `ξ`, and `F`). -/
theorem exists_parseval_chart_iteratedFDeriv_bound {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (p : M) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hr₂ : Metric.closedBall (hkCoordToEuc I hdim p p) r₂ ⊆ hkCoordTarget I hdim p)
    (j r : ℕ) {t_min : ℝ} (ht_min : 0 < t_min) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (Ω : Opens M),
        hkCoordFromEuc I hdim p '' Metric.closedBall (hkCoordToEuc I hdim p p) r₂ ⊆ (Ω : Set M) →
        ∀ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
          (eig : ℕ → ℝ), (∀ k, 0 ≤ eig k) →
          ∀ (φ : ℕ → M → ℝ),
            (∀ k, ContMDiffOn I 𝓘(ℝ) ∞ (φ k) (Ω : Set M)) →
            (∀ k, (b k : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] φ k) →
            (∀ k, ∀ x ∈ (Ω : Set M), -laplaceBeltrami I (φ k) x = eig k * φ k x) →
            ∀ {t : ℝ}, t_min ≤ t →
              ∀ ξ ∈ Metric.closedBall (hkCoordToEuc I hdim p p) r₁,
                ∀ F : Finset ℕ,
                  ∑ k ∈ F, (eig k) ^ (2 * r) * Real.exp (-eig k * t) *
                      ‖iteratedFDeriv ℝ j (φ k ∘ hkCoordFromEuc I hdim p) ξ‖ ^ 2 ≤ B := by
  let ξ₀ := hkCoordToEuc I hdim p p
  have ht_half : 0 < t_min / 2 := by linarith
  obtain ⟨m, C, hC_nn, hC⟩ :=
    exists_chart_iteratedFDeriv_bound_of_iteratedLaplace hdim p hr₁ hr₁₂ hr₂ j
  let K : ℝ := C * ∑ i ∈ Finset.range (m + 1),
    Real.sqrt (((2 * i).factorial : ℝ) / (t_min / 2) ^ (2 * i))
  let M_r : ℝ := ((2 * r).factorial : ℝ) / (t_min / 2) ^ (2 * r)
  have hM_r_nn : 0 ≤ M_r := by positivity
  refine ⟨M_r * (((n + 1) ^ j : ℝ) * K ^ 2), by positivity,
    fun Ω hclΩ b eig heig φ hφ_cd hbφ hφ_eig {t} ht ξ hξ F ↦ ?_⟩
  have hcomp_bound : ∀ α : Fin j → Fin (n + 1),
      ∑ k ∈ F, Real.exp (-eig k * (t / 2)) *
          (iteratedFDeriv ℝ j (φ k ∘ hkCoordFromEuc I hdim p) ξ
            (fun l ↦ EuclideanSpace.single (α l) 1)) ^ 2 ≤ K ^ 2 := fun α ↦ by
    let e_α : Fin j → EuclideanSpace ℝ (Fin (n + 1)) := fun l ↦ EuclideanSpace.single (α l) 1
    let a : ℕ → ℝ := fun k ↦ iteratedFDeriv ℝ j (φ k ∘ hkCoordFromEuc I hdim p) ξ e_α
    let S : ℝ := ∑ k ∈ F, Real.exp (-eig k * (t / 2)) * (a k) ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    let c : ℕ → ℝ := fun k ↦ Real.exp (-eig k * (t / 2)) * a k
    let v : M → ℝ := fun x ↦ ∑ k ∈ F, c k * φ k x
    have hv_cd : ContMDiffOn I 𝓘(ℝ) ∞ v (Ω : Set M) := contMDiffOn_sum_const_mul hφ_cd F c
    have hS_eq : iteratedFDeriv ℝ j (v ∘ hkCoordFromEuc I hdim p) ξ e_α = S := by
      have hφk_at : ∀ k, ContDiffAt ℝ j (φ k ∘ hkCoordFromEuc I hdim p) ξ := fun k ↦ by
        obtain ⟨hUc_open, hcl_Uc, hcd⟩ := chart_pullback_smooth hdim p hr₂ Ω.isOpen hclΩ (hφ_cd k)
        exact (hcd.contDiffAt (hUc_open.mem_nhds
          (hcl_Uc (closedBall_subset_closedBall hr₁₂.le hξ)))).of_le (WithTop.coe_le_coe.2 le_top)
      have hcomp_eq : v ∘ hkCoordFromEuc I hdim p =
          fun z ↦ ∑ k ∈ F, c k • (φ k ∘ hkCoordFromEuc I hdim p) z := by
        ext z; simp [v, smul_eq_mul]
      rw [hcomp_eq, iteratedFDeriv_fun_sum_apply fun k _ ↦ (hφk_at k).const_smul (c k), sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedFDeriv_const_smul_apply' (hφk_at k), smul_apply, smul_eq_mul]
      dsimp only [c, a]; ring
    have hS_le_norm : S ≤ ‖iteratedFDeriv ℝ j (v ∘ hkCoordFromEuc I hdim p) ξ‖ := by
      have hprod : ∏ l : Fin j, ‖e_α l‖ = 1 := Finset.prod_eq_one fun l _ ↦ by simp [e_α]
      simpa only [hS_eq, Real.norm_eq_abs, abs_of_nonneg hS_nn, hprod, mul_one] using
        ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ j (v ∘ hkCoordFromEuc I hdim p) ξ) e_α
    have himg_sub : hkCoordFromEuc I hdim p '' ball ξ₀ r₂ ⊆ (Ω : Set M) :=
      (Set.image_mono ball_subset_closedBall).trans hclΩ
    have himg_meas : MeasurableSet (hkCoordFromEuc I hdim p '' ball ξ₀ r₂) :=
      (isOpen_hkCoordFromEuc_image hdim p isOpen_ball
        (ball_subset_closedBall.trans hr₂)).measurableSet
    have hterm : ∀ i, Real.sqrt (∫ x in hkCoordFromEuc I hdim p '' ball ξ₀ r₂,
        ((fun f ↦ -laplaceBeltrami I f)^[i] v x) ^ 2 ∂riemannianVolume I M) ≤
        Real.sqrt (((2 * i).factorial : ℝ) / (t_min / 2) ^ (2 * i)) * Real.sqrt S := fun i ↦ by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [setIntegral_congr_fun himg_meas fun x hx ↦ by
        rw [iterated_neg_laplaceBeltrami_sum_eigenfun hφ_cd hφ_eig F c i x (himg_sub hx)]]
      calc _ ≤ ∑ k ∈ F, (c k * (eig k) ^ i) ^ 2 :=
            setIntegral_sum_eigenfun_sq_le himg_sub b hbφ F _
        _ ≤ ∑ k ∈ F, (((2 * i).factorial : ℝ) / (t_min / 2) ^ (2 * i)) *
              (Real.exp (-eig k * (t / 2)) * (a k) ^ 2) := Finset.sum_le_sum fun k _ ↦ by
            rw [show (c k * (eig k) ^ i) ^ 2 = ((eig k) ^ (2 * i) * Real.exp (-eig k * (t / 2))) *
              (Real.exp (-eig k * (t / 2)) * (a k) ^ 2) by
                dsimp only [c]; rw [show (2 * i : ℕ) = i * 2 by omega, pow_mul]; ring]
            exact mul_le_mul_of_nonneg_right
              (pow_mul_exp_neg_le_factorial_div (2 * i) ht_half (by linarith) (heig k))
              (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        _ = _ := (Finset.mul_sum _ _ _).symm
    have hboot : S ≤ K * Real.sqrt S :=
      (hS_le_norm.trans ((hC Ω.isOpen hclΩ hv_cd ξ hξ).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) hC_nn))).trans_eq
        (by rw [← Finset.sum_mul, mul_assoc])
    change S ≤ K ^ 2
    rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
    · rw [← hS0]; exact sq_nonneg K
    · have hsq_pos : 0 < Real.sqrt S := Real.sqrt_pos.2 hSpos
      have hsqrt_le : Real.sqrt S ≤ K := by nlinarith [Real.mul_self_sqrt hS_nn]
      simpa only [Real.sq_sqrt hS_nn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hB₀ : ∑ k ∈ F, Real.exp (-eig k * (t / 2)) *
      ‖iteratedFDeriv ℝ j (φ k ∘ hkCoordFromEuc I hdim p) ξ‖ ^ 2 ≤ ((n + 1) ^ j : ℝ) * K ^ 2 := by
    have h1 := Finset.sum_le_sum (s := F) fun k _ ↦
      mul_le_mul_of_nonneg_left (norm_multilinear_sq_le_sum_basis_sq
        (iteratedFDeriv ℝ j (φ k ∘ hkCoordFromEuc I hdim p) ξ))
        (Real.exp_pos (-eig k * (t / 2))).le
    simp_rw [Finset.mul_sum] at h1
    rw [Finset.sum_comm] at h1
    exact h1.trans ((Finset.sum_le_sum fun α _ ↦ hcomp_bound α).trans_eq
      (by simp [Finset.sum_const, Fintype.card_fin]))
  have hMr : ∀ k, (eig k) ^ (2 * r) * Real.exp (-eig k * t) *
      ‖iteratedFDeriv ℝ j (φ k ∘ hkCoordFromEuc I hdim p) ξ‖ ^ 2 ≤
      M_r * (Real.exp (-eig k * (t / 2)) *
        ‖iteratedFDeriv ℝ j (φ k ∘ hkCoordFromEuc I hdim p) ξ‖ ^ 2) := fun k ↦ by
    have hexp : Real.exp (-eig k * t) =
        Real.exp (-eig k * (t / 2)) * Real.exp (-eig k * (t / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, show (eig k) ^ (2 * r) * (Real.exp (-eig k * (t / 2)) * Real.exp (-eig k * (t / 2))) *
      ‖iteratedFDeriv ℝ j (φ k ∘ hkCoordFromEuc I hdim p) ξ‖ ^ 2 =
      ((eig k) ^ (2 * r) * Real.exp (-eig k * (t / 2))) * (Real.exp (-eig k * (t / 2)) *
        ‖iteratedFDeriv ℝ j (φ k ∘ hkCoordFromEuc I hdim p) ξ‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right
      (pow_mul_exp_neg_le_factorial_div (2 * r) ht_half (by linarith) (heig k))
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  exact ((Finset.sum_le_sum fun k _ ↦ hMr k).trans_eq (Finset.mul_sum _ _ _).symm).trans
    (mul_le_mul_of_nonneg_left hB₀ hM_r_nn)

end QuantitativeChartEllipticEstimate

end PaperLib.RiemannianGeometry
