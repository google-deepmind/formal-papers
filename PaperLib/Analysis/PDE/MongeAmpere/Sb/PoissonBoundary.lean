/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.HolderSpaces

import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace
import PaperLib.Analysis.EllipticPDE.DirichletLaplacian
import PaperLib.Analysis.EllipticPDE.DomainGeometry
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global `C^{2,α}(closure Ω)` solvability of the Dirichlet Poisson problem

This module constructs the negative Laplacian `-Δ` as a continuous linear operator on
`PaperLib.PDE.DomainCkHolderSpace` and proves global `C^{2,α}` Dirichlet solvability and
bijectivity on arbitrary bounded `C^{2,α}` domains, all under standard Lean axioms.

## Main declarations

* `PaperLib.PDE.negLaplacianCLM`: continuous linear map `-Δ` from `C^{2,α}(closure U)` to
  `C^{0,α}(closure U)` on an arbitrary open set `U ⊆ ℝ^{m+1}` and `α : ℝ≥0`.
* `PaperLib.PDE.negLaplacianZeroCLM`: restriction of `negLaplacianCLM` to the zero-boundary
  Banach subspace `C^{2,α}_0(closure U) := DomainCkHolderSpace.zeroBoundarySubmodule 2 α U ℝ`.
* `PaperLib.PDE.injective_negLaplacianZeroCLM`: injectivity of `negLaplacianZeroCLM` on any
  bounded open set `U ⊆ ℝ^{m+1}` via the classical elliptic comparison principle.
* `PaperLib.PDE.exists_negLaplacianZeroCLM_eq` and `PaperLib.PDE.bijective_negLaplacianZeroCLM`:
  surjectivity and bijectivity of `negLaplacianZeroCLM` on any bounded `C^{2,α}` domain
  `Ω ⊆ ℝ^{m+1}` (`0 < α < 1`).
-/

noncomputable section

open InnerProductSpace Laplacian Metric Set TopologicalSpace
open TauCeti (HolderSpace)
open TauCeti.PDE (DirichletC2AlphaSpace IsC2AlphaDomain exists_dirichlet_laplacian_solution
  exists_holderOnWith_of_contDiffOn_one holderSpaceOfHolderOnWith holderSpaceOfHolderOnWith_apply
  isC2AlphaDomain_ball)
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.PDE

abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 1: Continuous linear negative Laplacian on `DomainCkHolderSpace` -/

section NegLaplacianCLM

theorem curry0_iteratedFDeriv_zero_eq {m k : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (f : DomainCkHolderSpace k α U ℝ) (y : closure (U : Set (Euc m))) :
    (f.iteratedFDeriv ⟨0, k.succ_pos⟩ y).curry0 = f y := by
  have h1 : Continuous fun z : closure (U : Set (Euc m)) ↦
      (f.iteratedFDeriv ⟨0, k.succ_pos⟩ z).curry0 :=
    (continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).continuous.comp
      (f.iteratedFDeriv ⟨0, k.succ_pos⟩).continuous
  have h2 : Continuous fun z : closure (U : Set (Euc m)) ↦ f z :=
    (continuousOn_iff_continuous_domRestrict.1 f.continuousOn_closure).congr fun z ↦ by
      change f.toAmbientFun z.val = f z
      rw [f.toAmbientFun_of_mem z.property, DomainCkHolderSpace.toFun_eq_coe]
  have hsub : {z : closure (U : Set (Euc m)) | (z : Euc m) ∈ (U : Set (Euc m))} ⊆
      {z : closure (U : Set (Euc m)) | (f.iteratedFDeriv ⟨0, k.succ_pos⟩ z).curry0 = f z} := by
    intro z hz
    have hzeq : z = ⟨z.val, subset_closure hz⟩ := rfl
    change (f.iteratedFDeriv ⟨0, k.succ_pos⟩ z).curry0 = f z
    rw [hzeq, ← f.iteratedFDeriv_toAmbientFun_eq ⟨0, k.succ_pos⟩ hz,
      ContinuousMultilinearMap.curry0_apply, iteratedFDeriv_zero_apply,
      f.toAmbientFun_of_mem (subset_closure hz), DomainCkHolderSpace.toFun_eq_coe]
  have hcl := closure_minimal hsub (isClosed_eq h1 h2)
  rw [(dense_open_in_closure (U : Set (Euc m))).closure_eq] at hcl
  exact hcl (mem_univ y)

def negTraceMultilinL (m : ℕ) : (Euc m [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  -(∑ i,
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc m) ℝ
      ![stdOrthonormalBasis ℝ (Euc m) i, stdOrthonormalBasis ℝ (Euc m) i])

theorem negTraceMultilinL_iteratedFDeriv {m : ℕ} (f : Euc m → ℝ) (x : Euc m) :
    negTraceMultilinL m (iteratedFDeriv ℝ 2 f x) = -Δ f x := by
  rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv]
  simp [negTraceMultilinL]

def negLaplacianHolder {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (u : DomainCkHolderSpace 2 α U ℝ) : HolderSpace α (closure (U : Set (Euc m))) ℝ :=
  let T := negTraceMultilinL m
  let bcf : closure (U : Set (Euc m)) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y ↦ T (u.iteratedFDeriv 2 y))
      (T.continuous.comp (u.iteratedFDeriv 2).continuous)
      (‖T‖ * ‖u.iteratedFDeriv 2‖)
      (fun y ↦ (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((u.iteratedFDeriv 2).norm_coe_le_norm y) (norm_nonneg _)))
  have hux : ∀ z : closure (U : Set (Euc m)), u.iteratedFDeriv 2 z = u.iteratedFDerivHolder z :=
    fun z ↦ by
      change u.iteratedFDeriv (Fin.last 2) z = u.iteratedFDerivHolder z
      rw [← u.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
  have hH : HolderWith (‖T‖₊ *
      nnHolderNorm α (u.iteratedFDerivHolder : closure (U : Set (Euc m)) → _)) α
      (bcf : closure (U : Set (Euc m)) → ℝ) := fun x y ↦ by
    change edist (T (u.iteratedFDeriv 2 x)) (T (u.iteratedFDeriv 2 y)) ≤ _
    calc edist (T (u.iteratedFDeriv 2 x)) (T (u.iteratedFDeriv 2 y))
        ≤ ‖T‖₊ * edist (u.iteratedFDeriv 2 x) (u.iteratedFDeriv 2 y) := T.lipschitzWith _ _
      _ = ‖T‖₊ * edist (u.iteratedFDerivHolder x) (u.iteratedFDerivHolder y) := by
          rw [hux x, hux y]
      _ ≤ ‖T‖₊ * (nnHolderNorm α (u.iteratedFDerivHolder : _) * edist x y ^ (α : ℝ)) := by
          gcongr; exact u.iteratedFDerivHolder.holderWith x y
      _ = ((‖T‖₊ * nnHolderNorm α (u.iteratedFDerivHolder : _) : ℝ≥0) : ℝ≥0∞) *
            edist x y ^ (α : ℝ) := by
          push_cast; ring
  HolderSpace.ofBoundedContinuousFunction bcf hH.memHolder

def negLaplacianRaw {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (u : DomainCkHolderSpace 2 α U ℝ) : DomainCkHolderSpace 0 α U ℝ :=
  DomainCkHolderSpace.ofHolderSpaceZero (negLaplacianHolder u)

theorem negLaplacianRaw_apply {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (u : DomainCkHolderSpace 2 α U ℝ) (y : closure (U : Set (Euc m))) :
    negLaplacianRaw u y = negTraceMultilinL m (u.iteratedFDeriv 2 y) := by
  dsimp only [negLaplacianRaw]
  rw [DomainCkHolderSpace.ofHolderSpaceZero_apply]
  exact HolderSpace.ofBoundedContinuousFunction_apply _ _ y

theorem norm_negLaplacianRaw_le {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (u : DomainCkHolderSpace 2 α U ℝ) :
    ‖negLaplacianRaw u‖ ≤ ‖negTraceMultilinL m‖ * ‖u‖ := by
  let f := negLaplacianRaw u
  have hpt : ∀ y : closure (U : Set (Euc m)),
      (f.iteratedFDeriv 0 y).curry0 = negTraceMultilinL m (u.iteratedFDeriv 2 y) := fun y ↦
    (curry0_iteratedFDeriv_zero_eq f y).trans (negLaplacianRaw_apply u y)
  have hnorm0 : ‖f.iteratedFDeriv 0‖ ≤ ‖negTraceMultilinL m‖ * ‖u.iteratedFDeriv 2‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun y ↦ ?_
    have hcur : ‖f.iteratedFDeriv 0 y‖ = ‖(f.iteratedFDeriv 0 y).curry0‖ :=
      ((continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).norm_map _).symm
    rw [hcur, hpt y]
    exact ((negTraceMultilinL m).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((u.iteratedFDeriv 2).norm_coe_le_norm y) (norm_nonneg _))
  have hH : HolderWith (‖negTraceMultilinL m‖₊ *
      nnHolderNorm α (u.iteratedFDerivHolder : closure (U : Set (Euc m)) → _)) α
      (f.iteratedFDerivHolder : closure (U : Set (Euc m)) → _) := fun x y ↦ by
    have hfx : f.iteratedFDeriv 0 x = f.iteratedFDerivHolder x := by
      change f.iteratedFDeriv (Fin.last 0) x = f.iteratedFDerivHolder x
      rw [← f.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
    have hfy : f.iteratedFDeriv 0 y = f.iteratedFDerivHolder y := by
      change f.iteratedFDeriv (Fin.last 0) y = f.iteratedFDerivHolder y
      rw [← f.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
    have hux : u.iteratedFDeriv 2 x = u.iteratedFDerivHolder x := by
      change u.iteratedFDeriv (Fin.last 2) x = u.iteratedFDerivHolder x
      rw [← u.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
    have huy : u.iteratedFDeriv 2 y = u.iteratedFDerivHolder y := by
      change u.iteratedFDeriv (Fin.last 2) y = u.iteratedFDerivHolder y
      rw [← u.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
    have hcur : edist (f.iteratedFDerivHolder x) (f.iteratedFDerivHolder y) =
        edist (f.iteratedFDeriv 0 x).curry0 (f.iteratedFDeriv 0 y).curry0 := by
      rw [← hfx, ← hfy, ← (continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).isometry.edist_eq]
      rfl
    rw [hcur, hpt x, hpt y]
    calc edist (negTraceMultilinL m (u.iteratedFDeriv 2 x))
          (negTraceMultilinL m (u.iteratedFDeriv 2 y))
        ≤ ‖negTraceMultilinL m‖₊ * edist (u.iteratedFDeriv 2 x) (u.iteratedFDeriv 2 y) :=
          (negTraceMultilinL m).lipschitzWith _ _
      _ = ‖negTraceMultilinL m‖₊ *
            edist (u.iteratedFDerivHolder x) (u.iteratedFDerivHolder y) := by
          rw [hux, huy]
      _ ≤ ‖negTraceMultilinL m‖₊ *
            (nnHolderNorm α (u.iteratedFDerivHolder : _) * edist x y ^ (α : ℝ)) := by
          gcongr; exact u.iteratedFDerivHolder.holderWith x y
      _ = ((‖negTraceMultilinL m‖₊ *
            nnHolderNorm α (u.iteratedFDerivHolder : _) : ℝ≥0) : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
          push_cast; ring
  have hH_le : (nnHolderNorm α (f.iteratedFDerivHolder : _) : ℝ) ≤
      ‖negTraceMultilinL m‖ * nnHolderNorm α (u.iteratedFDerivHolder : _) := by
    exact_mod_cast hH.nnholderNorm_le
  have hsum_le : ‖u.iteratedFDeriv 2‖ + nnHolderNorm α (u.iteratedFDerivHolder : _) ≤ ‖u‖ := by
    rw [u.norm_eq]
    have hsingle : ‖u.iteratedFDeriv 2‖ ≤ ∑ i : Fin 3, ‖u.iteratedFDeriv i‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (u.iteratedFDeriv j)) (Finset.mem_univ 2)
    linarith
  rw [f.norm_eq, Fin.sum_univ_one]
  calc ‖f.iteratedFDeriv 0‖ + nnHolderNorm α (f.iteratedFDerivHolder : _)
      ≤ ‖negTraceMultilinL m‖ * ‖u.iteratedFDeriv 2‖ +
          ‖negTraceMultilinL m‖ * nnHolderNorm α (u.iteratedFDerivHolder : _) :=
        add_le_add hnorm0 hH_le
    _ = ‖negTraceMultilinL m‖ *
          (‖u.iteratedFDeriv 2‖ + nnHolderNorm α (u.iteratedFDerivHolder : _)) := by ring
    _ ≤ ‖negTraceMultilinL m‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)

/-- The negative Laplacian `-Δ` as a continuous linear map from `C^{2,α}(closure U)` to
`C^{0,α}(closure U)` on an arbitrary open set `U ⊆ ℝ^{m+1}` and Hölder exponent `α : ℝ≥0`. -/
public def negLaplacianCLM {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))} :
    DomainCkHolderSpace 2 α U ℝ →L[ℝ] DomainCkHolderSpace 0 α U ℝ :=
  LinearMap.mkContinuous
    { toFun := negLaplacianRaw
      map_add' := fun u v ↦ DomainCkHolderSpace.ext fun y ↦ by
        rw [DomainCkHolderSpace.coe_add, Pi.add_apply, negLaplacianRaw_apply,
          negLaplacianRaw_apply, negLaplacianRaw_apply, DomainCkHolderSpace.iteratedFDeriv_add,
          add_apply, map_add]
      map_smul' := fun c u ↦ DomainCkHolderSpace.ext fun y ↦ by
        rw [RingHom.id_apply, DomainCkHolderSpace.coe_smul, Pi.smul_apply, negLaplacianRaw_apply,
          negLaplacianRaw_apply, DomainCkHolderSpace.iteratedFDeriv_smul,
          smul_apply, map_smul, smul_eq_mul] }
    ‖negTraceMultilinL m‖ norm_negLaplacianRaw_le

/-- On interior points `x ∈ U`, `negLaplacianCLM` evaluates `-Δ u.toAmbientFun x`. -/
@[simp]
public theorem negLaplacianCLM_apply_mem {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))} (u : DomainCkHolderSpace 2 α U ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    negLaplacianCLM u ⟨x, subset_closure hx⟩ = -Δ u.toAmbientFun x := by
  change negLaplacianRaw u ⟨x, subset_closure hx⟩ = -Δ u.toAmbientFun x
  rw [negLaplacianRaw_apply, ← u.iteratedFDeriv_toAmbientFun_eq 2 hx]
  exact negTraceMultilinL_iteratedFDeriv u.toAmbientFun x

/-- Restriction of `negLaplacianCLM` to the zero-boundary Banach subspace
`C^{2,α}_0(closure U) := zeroBoundarySubmodule 2 α U ℝ`. -/
public def negLaplacianZeroCLM {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))} :
    DomainCkHolderSpace.zeroBoundarySubmodule 2 α U ℝ →L[ℝ] DomainCkHolderSpace 0 α U ℝ :=
  (negLaplacianCLM (m := m) (α := α) (U := U)).comp
    (DomainCkHolderSpace.zeroBoundarySubmodule 2 α U ℝ).subtypeL

/-- Pointwise evaluation of `negLaplacianZeroCLM` via the ambient `negLaplacianCLM`. -/
@[simp]
public theorem negLaplacianZeroCLM_apply {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace.zeroBoundarySubmodule 2 α U ℝ) :
    negLaplacianZeroCLM u = negLaplacianCLM u.val := by
  simp only [negLaplacianZeroCLM, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL]
  rfl

/-- Injectivity of `negLaplacianZeroCLM` on any bounded open set `U ⊆ ℝ^{m+1}`. -/
public theorem injective_negLaplacianZeroCLM {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    Function.Injective (negLaplacianZeroCLM (m := m) (α := α) (U := U)) := by
  intro u v huv
  apply Subtype.ext
  have hΔ : ∀ x ∈ (U : Set (Euc m)), Δ u.val.toAmbientFun x = Δ v.val.toAmbientFun x :=
      fun x hx ↦ by
    have h1 := congrArg (fun g : DomainCkHolderSpace 0 α U ℝ ↦ g ⟨x, subset_closure hx⟩) huv
    simp only [negLaplacianZeroCLM_apply, negLaplacianCLM_apply_mem _ hx] at h1
    linarith
  have hfr : EqOn u.val.toAmbientFun v.val.toAmbientFun (frontier (U : Set (Euc m))) :=
      fun z hz ↦ by
    rw [u.val.toAmbientFun_of_mem (frontier_subset_closure hz),
      v.val.toAmbientFun_of_mem (frontier_subset_closure hz)]
    have hu0 := (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1 u.property) z hz
    have hv0 := (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1 v.property) z hz
    simpa [DomainCkHolderSpace.toFun_eq_coe] using hu0.trans hv0.symm
  have heq := TauCeti.eqOn_closure_of_laplacian_eq_of_eqOn_frontier U.isOpen hU_bdd
    u.val.contDiffOn v.val.contDiffOn u.val.continuousOn_closure v.val.continuousOn_closure hΔ hfr
  refine DomainCkHolderSpace.ext fun y ↦ ?_
  have h := heq y.property
  rw [u.val.toAmbientFun_of_mem y.property, v.val.toAmbientFun_of_mem y.property] at h
  exact h

end NegLaplacianCLM

/-! ## Section 2: Global `C^{2,α}` solvability and isomorphism on `C^{2,α}` domains -/

section GlobalPoisson

/-- Restrict `-f` for `f ∈ C^{0,α}(closure Ω)` to a `HolderSpace α Ω ℝ` element on `Ω`. -/
def negToHolderSpace {m : ℕ} {α : ℝ≥0} (hα : 0 < α)
    {U : Opens (Euc m)} (f : DomainCkHolderSpace 0 α U ℝ) :
    HolderSpace α (U : Set (Euc m)) ℝ :=
  have hbdd : ∀ x ∈ (U : Set (Euc m)), ‖-f.toAmbientFun x‖ ≤ ‖f‖ := fun x hx ↦ by
    rw [norm_neg, f.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
    exact f.norm_apply_le ⟨x, subset_closure hx⟩
  have hhol : HolderOnWith ‖f‖₊ α (fun x ↦ -f.toAmbientFun x) (U : Set (Euc m)) := by
    have h0 := f.holderOnWith_iteratedFDeriv
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hcur : dist (-f.toAmbientFun x) (-f.toAmbientFun y) =
        dist (iteratedFDeriv ℝ 0 f.toAmbientFun x) (iteratedFDeriv ℝ 0 f.toAmbientFun y) := by
      rw [dist_neg_neg, iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
        (continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).symm.isometry.dist_eq]
    rw [hcur]
    exact h0.dist_le hx hy
  holderSpaceOfHolderOnWith hα (fun x ↦ -f.toAmbientFun x) hbdd hhol

/-- Lift a `DirichletC2AlphaSpace α hΩ.isOpen` solution on a bounded `C^{2,α}` domain `Ω` into
`DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ`. -/
def liftDirichletC2Alpha {m : ℕ} {Ω : Set (Euc m)} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α) (u : DirichletC2AlphaSpace α hΩ.isOpen) :
    DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := by
  let Ω_open : Opens (Euc m) := ⟨Ω, hΩ.isOpen⟩
  have hu_bdd : ∀ i ≤ 2, ∃ C, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i (u : Euc m → ℝ) x‖ ≤ C := by
    intro i hi
    refine ⟨‖u‖, fun x hx ↦ ?_⟩
    interval_cases i
    · rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        (continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).symm.norm_map, Real.norm_eq_abs]
      exact u.abs_le_norm (subset_closure hx)
    · rw [norm_iteratedFDeriv_one]
      exact u.norm_fderiv_le_norm hx
    · exact u.norm_iteratedFDeriv_two_le_norm hx
  have hu_unif : ∀ i : Fin 3, UniformContinuousOn (iteratedFDeriv ℝ i (u : Euc m → ℝ)) Ω := by
    obtain ⟨C_hol, -, hC_hol⟩ := exists_holderOnWith_of_contDiffOn_one hα1.le hΩ
    intro i
    fin_cases i
    · have h0_hol : HolderOnWith (C_hol * ‖u‖).toNNReal α (u : Euc m → ℝ) Ω :=
        hC_hol (norm_nonneg u) (u.contDiffOn_two.of_le (by norm_num))
          (fun x hx ↦ by rw [Real.norm_eq_abs]; exact u.abs_le_norm (subset_closure hx))
          (fun x hx ↦ u.norm_fderiv_le_norm hx)
      have h0_eq : iteratedFDeriv ℝ 0 (u : Euc m → ℝ) =
          (continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).symm ∘ (u : Euc m → ℝ) :=
        iteratedFDeriv_zero_eq_comp
      rw [h0_eq]
      have he0 := (continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).symm.isometry.uniformContinuous
      exact he0.comp_uniformContinuousOn (h0_hol.uniformContinuousOn hα)
    · have h1_hol : HolderOnWith (C_hol * ‖u‖).toNNReal α (fderiv ℝ (u : Euc m → ℝ)) Ω :=
        hC_hol (norm_nonneg u)
          (u.contDiffOn_two.fderiv_of_isOpen hΩ.isOpen (m := 1) le_rfl)
          (fun x hx ↦ u.norm_fderiv_le_norm hx)
          (fun x hx ↦ by
            rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
              LinearIsometryEquiv.norm_map]
            exact u.norm_iteratedFDeriv_two_le_norm hx)
      have h1_eq : iteratedFDeriv ℝ 1 (u : Euc m → ℝ) =
          (continuousMultilinearCurryFin1 ℝ (Euc m) ℝ).symm ∘ fderiv ℝ (u : Euc m → ℝ) := by
        ext x v
        simp [iteratedFDeriv_one_apply]
      rw [h1_eq]
      have he1 := (continuousMultilinearCurryFin1 ℝ (Euc m) ℝ).symm.isometry.uniformContinuous
      exact he1.comp_uniformContinuousOn (h1_hol.uniformContinuousOn hα)
    · exact u.holderOnWith_iteratedFDeriv_two.uniformContinuousOn hα
  let u_sp : DomainCkHolderSpace 2 α Ω_open ℝ :=
    DomainCkHolderSpace.ofContDiffOnUniform (u : Euc m → ℝ) u.contDiffOn_two hu_bdd hu_unif
      u.holderOnWith_iteratedFDeriv_two
  have hu_zero : u_sp ∈ DomainCkHolderSpace.zeroBoundarySubmodule 2 α Ω_open ℝ := by
    rw [DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff]
    intro z hz
    rw [DomainCkHolderSpace.ofContDiffOnUniform_apply_closure (u : Euc m → ℝ)
      u.continuousOn_closure u.contDiffOn_two hu_bdd hu_unif u.holderOnWith_iteratedFDeriv_two]
    exact u.eq_zero_of_mem_frontier hz
  exact ⟨u_sp, hu_zero⟩

theorem liftDirichletC2Alpha_apply_mem {m : ℕ} {Ω : Set (Euc m)} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    (u : DirichletC2AlphaSpace α hΩ.isOpen) {x : Euc m} (hx : x ∈ Ω) :
    (liftDirichletC2Alpha hα hα1 hΩ u).val.toAmbientFun x = u x := by
  rw [(liftDirichletC2Alpha hα hα1 hΩ u).val.toAmbientFun_of_mem (subset_closure hx),
    DomainCkHolderSpace.toFun_eq_coe]
  unfold liftDirichletC2Alpha
  exact DomainCkHolderSpace.ofContDiffOnUniform_apply_of_mem (U := ⟨Ω, hΩ.isOpen⟩) (u : Euc m → ℝ)
    u.contDiffOn_two _ _ u.holderOnWith_iteratedFDeriv_two hx

/-- Surjectivity of `negLaplacianZeroCLM` on any bounded `C^{2,α}` domain `Ω ⊆ ℝ^{m+1}` for
`0 < α < 1`. -/
public theorem exists_negLaplacianZeroCLM_eq {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α)
    (f : DomainCkHolderSpace 0 α ⟨Ω, hΩ.isOpen⟩ ℝ) :
    ∃ u : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
      negLaplacianZeroCLM u = f := by
  let Ω_open : Opens (Euc m) := ⟨Ω, hΩ.isOpen⟩
  obtain ⟨u, hu_lap⟩ := exists_dirichlet_laplacian_solution hα hα1 hΩ (negToHolderSpace hα f)
  refine ⟨liftDirichletC2Alpha hα hα1 hΩ u, DomainCkHolderSpace.ext_on_open fun x hx ↦ ?_⟩
  simp only [DomainCkHolderSpace.toFun_eq_coe, negLaplacianZeroCLM_apply,
    negLaplacianCLM_apply_mem _ hx]
  have hev : (liftDirichletC2Alpha hα hα1 hΩ u).val.toAmbientFun =ᶠ[𝓝 x] (u : Euc m → ℝ) :=
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦
      liftDirichletC2Alpha_apply_mem hα hα1 hΩ u hy
  rw [(laplacian_congr_nhds hev).self_of_nhds, hu_lap ⟨x, hx⟩, negToHolderSpace,
    holderSpaceOfHolderOnWith_apply, neg_neg, f.toAmbientFun_of_mem (subset_closure hx),
    DomainCkHolderSpace.toFun_eq_coe]

/-- Bijectivity of `negLaplacianZeroCLM` on any bounded `C^{2,α}` domain `Ω ⊆ ℝ^{m+1}` for
`0 < α < 1`. -/
public theorem bijective_negLaplacianZeroCLM {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain (Nat.succ_pos m) Ω α) :
    Function.Bijective (negLaplacianZeroCLM (m := m) (α := α) (U := ⟨Ω, hΩ.isOpen⟩)) :=
  ⟨injective_negLaplacianZeroCLM hΩ.isBounded, exists_negLaplacianZeroCLM_eq hα hα1 hΩ⟩

/-- Non-vacuity witness: `bijective_negLaplacianZeroCLM` holds on the open unit ball in `ℝ²`
with Hölder exponent `α = 1 / 2`. -/
example :
    Function.Bijective
      (negLaplacianZeroCLM (m := 1) (α := (1 / 2 : ℝ≥0))
        (U := ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩)) :=
  bijective_negLaplacianZeroCLM (by norm_num) (by norm_num)
    (isC2AlphaDomain_ball (Nat.succ_pos 1) 0 zero_lt_one (by norm_num))

end GlobalPoisson

end PaperLib.PDE

end
