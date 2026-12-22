/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Normed.Module.Convex
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Lattice-Closed Domains, Jacobians, Quasimonotonicity, and Kamke–Müller Comparison

This module develops lattice-closed state domains, state and input Jacobian matrices,
quasimonotonicity criteria, and Kamke–Müller comparison principles on `EuclideanSpace ℝ ι`:

1. **Coordinate lattice operations and lattice-closed subsets** (`namespace ODE`):
   `ODE.supCoord`, `ODE.infCoord`, and `ODE.IsLatticeSet` with closure for `Set.univ`,
   `ODE.boxCube`, `Set.Ici`, `Set.Iic`, `ODE.nonnegOrthant`, intersections, linear-difference
   regions `{x | ∀ k, b k < a k * x (src k) - c k * x (tgt k)}` (and `≤`) with `0 ≤ a k`,
   `0 ≤ c k`, and topological interiors.
2. **State and input Jacobian matrices**: `ODE.stateJacobian` and `ODE.inputJacobian` along
   `EuclideanSpace.single j 1`, with `_def`, `@[simp, grind =] _apply`, and `HasFDerivAt`
   matrix-vector expansion lemmas.
3. **Quasimonotonicity and Kamke–Müller comparison**: `ODE.IsCtrlQuasimonotoneOn`,
   differentiable and almost-everywhere Metzler / nonnegative Jacobian criteria
   (`ODE.isCtrlQuasimonotoneOn_of_differentiableOn`,
   `ODE.isCtrlQuasimonotoneOn_of_ae_metzler_nonneg`), and
   `ODE.kamke_muller_le_of_isCtrlQuasimonotoneOn` / `ODE.kamke_muller_le_of_metzler_nonneg`, plus
   the supporting measure-theoretic and positive-part comparison lemmas used by
   `PaperLib.Analysis.ODE.MonotoneControl`.

## Main declarations

- `ODE.supCoord`, `ODE.infCoord`, `ODE.supCoord_def`, `ODE.infCoord_def`, `ODE.supCoord_apply`,
  `ODE.infCoord_apply`, `ODE.le_supCoord_left`, `ODE.le_supCoord_right`,
  `ODE.supCoord_eq_left_of_le`, `ODE.supCoord_sub_apply`.
- `ODE.IsLatticeSet`, `ODE.isLatticeSet_def`, `ODE.isLatticeSet_iff`, `ODE.isLatticeSet_univ`,
  `ODE.isLatticeSet_boxCube`, `ODE.isLatticeSet_Ici`, `ODE.isLatticeSet_Iic`,
  `ODE.IsLatticeSet.inter`, `ODE.isLatticeSet_iInter`, `ODE.isLatticeSet_linearDiff_lt`,
  `ODE.isLatticeSet_linearDiff_le`.
- `ODE.stateJacobian`, `ODE.stateJacobian_def`, `ODE.stateJacobian_apply`,
  `ODE.stateJacobian_apply_eq_of_hasFDerivAt`, `ODE.hasFDerivAt_state_apply_eq_sum`,
  `ODE.inputJacobian`, `ODE.inputJacobian_def`, `ODE.inputJacobian_apply`,
  `ODE.inputJacobian_apply_eq_of_hasFDerivAt`, `ODE.hasFDerivAt_input_apply_eq_sum`,
  `ODE.hasFDerivAt_state_input_apply_eq_sum`.
- `ODE.IsCtrlQuasimonotoneOn`, `ODE.isCtrlQuasimonotoneOn_def`,
  `ODE.isCtrlQuasimonotoneOn_of_differentiableOn`,
  `ODE.isCtrlQuasimonotoneOn_of_ae_metzler_nonneg`,
  `ODE.kamke_muller_le_of_isCtrlQuasimonotoneOn`, `ODE.kamke_muller_le_of_metzler_nonneg`.

## References

* Luke S. Baker, Saif R. Kazi, Anatoly Zlotnik, *Transitions from Monotonicity to Chaos in Gas
  Mixture Dynamics in Pipeline Networks*, arXiv:2303.17692 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal RealInnerProductSpace Topology

namespace ODE

/-! ## 1. Coordinate Lattice Operations and Lattice-Closed Subsets -/

section LatticeSets

/-- Coordinatewise supremum `x ⊔ y` on `EuclideanSpace ℝ ι`. -/
def supCoord {ι : Type*} (x y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ max (x i) (y i))

/-- Defining equality for `ODE.supCoord`. -/
theorem supCoord_def {ι : Type*} (x y : EuclideanSpace ℝ ι) :
    supCoord x y = WithLp.toLp 2 (fun i ↦ max (x i) (y i)) := rfl

/-- Coordinatewise evaluation formula for `ODE.supCoord x y`. -/
@[simp, grind =] theorem supCoord_apply {ι : Type*} (x y : EuclideanSpace ℝ ι) (i : ι) :
    supCoord x y i = max (x i) (y i) := rfl

/-- `ODE.supCoord` agrees with `x ⊔ y`. -/
theorem supCoord_eq_sup {ι : Type*} (x y : EuclideanSpace ℝ ι) : supCoord x y = x ⊔ y := rfl

/-- `x ≤ ODE.supCoord x y` coordinatewise. -/
theorem le_supCoord_left {ι : Type*} (x y : EuclideanSpace ℝ ι) : x ≤ supCoord x y :=
  fun i ↦ le_max_left (x i) (y i)

/-- `y ≤ ODE.supCoord x y` coordinatewise. -/
theorem le_supCoord_right {ι : Type*} (x y : EuclideanSpace ℝ ι) : y ≤ supCoord x y :=
  fun i ↦ le_max_right (x i) (y i)

/-- When `y ≤ x`, `ODE.supCoord x y = x`. -/
theorem supCoord_eq_left_of_le {ι : Type*} {x y : EuclideanSpace ℝ ι} (h : y ≤ x) :
    supCoord x y = x := by ext i; exact max_eq_left (h i)

/-- Positive-part formula `(ODE.supCoord x y - y) i = max (x i - y i) 0`. -/
theorem supCoord_sub_apply {ι : Type*} (x y : EuclideanSpace ℝ ι) (i : ι) :
    (supCoord x y - y) i = max (x i - y i) 0 := by
  change max (x i) (y i) - y i = max (x i - y i) 0
  rcases le_total (x i) (y i) with hle | hge
  · rw [max_eq_right hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
  · rw [max_eq_left hge, max_eq_left (sub_nonneg.mpr hge)]

/-- Coordinatewise infimum `x ⊓ y` on `EuclideanSpace ℝ ι`. -/
def infCoord {ι : Type*} (x y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ min (x i) (y i))

/-- Defining equality for `ODE.infCoord`. -/
theorem infCoord_def {ι : Type*} (x y : EuclideanSpace ℝ ι) :
    infCoord x y = WithLp.toLp 2 (fun i ↦ min (x i) (y i)) := rfl

/-- Coordinatewise evaluation formula for `ODE.infCoord x y`. -/
@[simp, grind =] theorem infCoord_apply {ι : Type*} (x y : EuclideanSpace ℝ ι) (i : ι) :
    infCoord x y i = min (x i) (y i) := rfl

/-- `ODE.infCoord` agrees with `x ⊓ y`. -/
theorem infCoord_eq_inf {ι : Type*} (x y : EuclideanSpace ℝ ι) : infCoord x y = x ⊓ y := rfl

/-- `ODE.infCoord x y ≤ x` coordinatewise. -/
theorem infCoord_le_left {ι : Type*} (x y : EuclideanSpace ℝ ι) : infCoord x y ≤ x :=
  fun i ↦ min_le_left (x i) (y i)

/-- `ODE.infCoord x y ≤ y` coordinatewise. -/
theorem infCoord_le_right {ι : Type*} (x y : EuclideanSpace ℝ ι) : infCoord x y ≤ y :=
  fun i ↦ min_le_right (x i) (y i)

/-- When `x ≤ y`, `ODE.infCoord x y = x`. -/
theorem infCoord_eq_left_of_le {ι : Type*} {x y : EuclideanSpace ℝ ι} (h : x ≤ y) :
    infCoord x y = x := by ext i; exact min_eq_left (h i)

/-- Positive-part formula `(x - ODE.infCoord x y) i = max (x i - y i) 0`. -/
theorem sub_infCoord_apply {ι : Type*} (x y : EuclideanSpace ℝ ι) (i : ι) :
    (x - infCoord x y) i = max (x i - y i) 0 := by
  change x i - min (x i) (y i) = max (x i - y i) 0
  rcases le_total (x i) (y i) with hle | hge
  · rw [min_eq_left hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
  · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]

/-- A subset `S ⊆ EuclideanSpace ℝ ι` is **lattice-closed** under `ODE.supCoord`/`ODE.infCoord`. -/
def IsLatticeSet {ι : Type*} (S : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, supCoord x y ∈ S ∧ infCoord x y ∈ S

/-- Defining equality for `ODE.IsLatticeSet`. -/
theorem isLatticeSet_def {ι : Type*} (S : Set (EuclideanSpace ℝ ι)) :
    IsLatticeSet S ↔ ∀ x ∈ S, ∀ y ∈ S, supCoord x y ∈ S ∧ infCoord x y ∈ S := Iff.rfl

/-- Characterization of `ODE.IsLatticeSet S`. -/
@[simp, grind =] theorem isLatticeSet_iff {ι : Type*} {S : Set (EuclideanSpace ℝ ι)} :
    IsLatticeSet S ↔ ∀ x ∈ S, ∀ y ∈ S, supCoord x y ∈ S ∧ infCoord x y ∈ S := Iff.rfl

/-- `Set.univ` is lattice-closed. -/
theorem isLatticeSet_univ (ι : Type*) : IsLatticeSet (univ : Set (EuclideanSpace ℝ ι)) :=
  fun _ _ _ _ ↦ ⟨mem_univ _, mem_univ _⟩

/-- `ODE.boxCube ι l u` is lattice-closed. -/
theorem isLatticeSet_boxCube (ι : Type*) (l u : ℝ) : IsLatticeSet (boxCube ι l u) :=
  fun _ hx _ hy ↦
    ⟨fun i ↦ ⟨(hx i).1.trans (le_max_left _ _), max_le (hx i).2 (hy i).2⟩,
     fun i ↦ ⟨le_min (hx i).1 (hy i).1, (min_le_left _ _).trans (hx i).2⟩⟩

/-- `Set.Ici a` in `EuclideanSpace ℝ ι` is lattice-closed. -/
theorem isLatticeSet_Ici {ι : Type*} (a : EuclideanSpace ℝ ι) : IsLatticeSet (Ici a) :=
  fun _ hx _ hy ↦ ⟨fun i ↦ (hx i).trans (le_max_left _ _), fun i ↦ le_min (hx i) (hy i)⟩

/-- `Set.Iic b` in `EuclideanSpace ℝ ι` is lattice-closed. -/
theorem isLatticeSet_Iic {ι : Type*} (b : EuclideanSpace ℝ ι) : IsLatticeSet (Iic b) :=
  fun _ hx _ hy ↦ ⟨fun i ↦ max_le (hx i) (hy i), fun i ↦ (min_le_left _ _).trans (hx i)⟩

/-- `ODE.nonnegOrthant ι` is lattice-closed. -/
theorem isLatticeSet_nonnegOrthant (ι : Type*) : IsLatticeSet (nonnegOrthant ι) :=
  isLatticeSet_Ici 0

/-- Binary intersections preserve `ODE.IsLatticeSet`. -/
theorem IsLatticeSet.inter {ι : Type*} {S T : Set (EuclideanSpace ℝ ι)}
    (hS : IsLatticeSet S) (hT : IsLatticeSet T) : IsLatticeSet (S ∩ T) :=
  fun x hx y hy ↦ ⟨⟨(hS x hx.1 y hy.1).1, (hT x hx.2 y hy.2).1⟩,
    ⟨(hS x hx.1 y hy.1).2, (hT x hx.2 y hy.2).2⟩⟩

/-- Indexed intersections preserve `ODE.IsLatticeSet`. -/
theorem isLatticeSet_iInter {ι α : Type*} {S : α → Set (EuclideanSpace ℝ ι)}
    (hS : ∀ a, IsLatticeSet (S a)) : IsLatticeSet (⋂ a, S a) :=
  fun x hx y hy ↦
    ⟨mem_iInter.mpr fun a ↦ (hS a x (mem_iInter.mp hx a) y (mem_iInter.mp hy a)).1,
     mem_iInter.mpr fun a ↦ (hS a x (mem_iInter.mp hx a) y (mem_iInter.mp hy a)).2⟩

/-- Arbitrary intersections preserve `ODE.IsLatticeSet`. -/
theorem isLatticeSet_sInter {ι : Type*} {ℱ : Set (Set (EuclideanSpace ℝ ι))}
    (hℱ : ∀ S ∈ ℱ, IsLatticeSet S) : IsLatticeSet (⋂₀ ℱ) :=
  fun x hx y hy ↦ ⟨fun S hS ↦ (hℱ S hS x (hx S hS) y (hy S hS)).1,
    fun S hS ↦ (hℱ S hS x (hx S hS) y (hy S hS)).2⟩

private lemma linearDiff_sup_ge {a c : ℝ} (ha : 0 ≤ a) (x₁ x₂ y₁ y₂ : ℝ) :
    min (a * x₁ - c * y₁) (a * x₂ - c * y₂) ≤ a * max x₁ x₂ - c * max y₁ y₂ := by
  rcases le_total y₁ y₂ with hle | hge
  · rw [max_eq_right hle]; exact (min_le_right _ _).trans
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (le_max_right _ _) ha) _)
  · rw [max_eq_left hge]; exact (min_le_left _ _).trans
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) _)

private lemma linearDiff_inf_ge {a c : ℝ} (hc : 0 ≤ c) (x₁ x₂ y₁ y₂ : ℝ) :
    min (a * x₁ - c * y₁) (a * x₂ - c * y₂) ≤ a * min x₁ x₂ - c * min y₁ y₂ := by
  rcases le_total x₁ x₂ with hle | hge
  · rw [min_eq_left hle]; exact (min_le_left _ _).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hc) _)
  · rw [min_eq_right hge]; exact (min_le_right _ _).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hc) _)

/-- Open linear-difference regions with `0 ≤ a k`, `0 ≤ c k` are lattice-closed. -/
theorem isLatticeSet_linearDiff_lt {ι κ : Type*} {a b c : κ → ℝ} {src tgt : κ → ι}
    (ha : ∀ k, 0 ≤ a k) (hc : ∀ k, 0 ≤ c k) :
    IsLatticeSet {x : EuclideanSpace ℝ ι | ∀ k, b k < a k * x (src k) - c k * x (tgt k)} :=
  fun _ hx _ hy ↦
    ⟨fun k ↦ (lt_min (hx k) (hy k)).trans_le (linearDiff_sup_ge (ha k) _ _ _ _),
     fun k ↦ (lt_min (hx k) (hy k)).trans_le (linearDiff_inf_ge (hc k) _ _ _ _)⟩

/-- Closed linear-difference regions with `0 ≤ a k`, `0 ≤ c k` are lattice-closed. -/
theorem isLatticeSet_linearDiff_le {ι κ : Type*} {a b c : κ → ℝ} {src tgt : κ → ι}
    (ha : ∀ k, 0 ≤ a k) (hc : ∀ k, 0 ≤ c k) :
    IsLatticeSet {x : EuclideanSpace ℝ ι | ∀ k, b k ≤ a k * x (src k) - c k * x (tgt k)} :=
  fun _ hx _ hy ↦
    ⟨fun k ↦ (le_min (hx k) (hy k)).trans (linearDiff_sup_ge (ha k) _ _ _ _),
     fun k ↦ (le_min (hx k) (hy k)).trans (linearDiff_inf_ge (hc k) _ _ _ _)⟩

/-- Topological interior preserves `ODE.IsLatticeSet`. -/
theorem IsLatticeSet.interior {ι : Type*} [Finite ι] {S : Set (EuclideanSpace ℝ ι)}
    (hS : IsLatticeSet S) : IsLatticeSet (interior S) := by
  have := Fintype.ofFinite ι; intro x hx y hy
  obtain ⟨rx, hrx, hbx⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨ry, hry, hby⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  refine ⟨mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨min rx ry, lt_min hrx hry,
    fun z hz ↦ ?_⟩), mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨min rx ry,
    lt_min hrx hry, fun z hz ↦ ?_⟩)⟩
  · let δ := z - supCoord x y
    have hδx : x + δ ∈ S := hbx (by
      simpa [δ, dist_eq_norm] using (mem_ball.mp hz).trans_le (min_le_left rx ry))
    have hδy : y + δ ∈ S := hby (by
      simpa [δ, dist_eq_norm] using (mem_ball.mp hz).trans_le (min_le_right rx ry))
    have hsup : supCoord (x + δ) (y + δ) = z := by
      ext i; simp only [supCoord_apply, PiLp.add_apply, δ, PiLp.sub_apply]
      rw [max_add_add_right]; ring
    exact hsup ▸ (hS _ hδx _ hδy).1
  · let δ := z - infCoord x y
    have hδx : x + δ ∈ S := hbx (by
      simpa [δ, dist_eq_norm] using (mem_ball.mp hz).trans_le (min_le_left rx ry))
    have hδy : y + δ ∈ S := hby (by
      simpa [δ, dist_eq_norm] using (mem_ball.mp hz).trans_le (min_le_right rx ry))
    have hinf : infCoord (x + δ) (y + δ) = z := by
      ext i; simp only [infCoord_apply, PiLp.add_apply, δ, PiLp.sub_apply]
      rw [min_add_add_right]; ring
    exact hinf ▸ (hS _ hδx _ hδy).2

end LatticeSets

/-! ## 2. State and Input Jacobian Matrices -/

section Jacobians

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
  have h := (EuclideanSpace.basisFun ι ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h; exact h.symm

/-- The **state Jacobian matrix** `∂g/∂x(x, u, d)` of `g : E_x → E_u → E_d → E_x`. -/
noncomputable def stateJacobian {ι κ μ : Type*} [DecidableEq ι]
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ μ) (d : EuclideanSpace ℝ κ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ g y u d) x (EuclideanSpace.single j 1) i

/-- Defining equality for `ODE.stateJacobian`. -/
theorem stateJacobian_def {ι κ μ : Type*} [DecidableEq ι]
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ μ) (d : EuclideanSpace ℝ κ) :
    stateJacobian g x u d =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ g y u d) x (EuclideanSpace.single j 1) i := rfl

/-- Entrywise evaluation formula for `ODE.stateJacobian`. -/
@[simp, grind =] theorem stateJacobian_apply {ι κ μ : Type*} [DecidableEq ι]
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ μ) (d : EuclideanSpace ℝ κ) (i j : ι) :
    stateJacobian g x u d i j = fderiv ℝ (fun y ↦ g y u d) x (EuclideanSpace.single j 1) i := rfl

/-- Evaluating `ODE.stateJacobian` from a `HasFDerivAt` witness for `y ↦ g y u d`. -/
theorem stateJacobian_apply_eq_of_hasFDerivAt {ι κ μ : Type*} [Finite ι] [DecidableEq ι]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ μ} {d : EuclideanSpace ℝ κ}
    {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hL : HasFDerivAt (fun y ↦ g y u d) L x) (i j : ι) :
    stateJacobian g x u d i j = L (EuclideanSpace.single j 1) i := by
  have := Fintype.ofFinite ι
  rw [stateJacobian_apply, hL.fderiv]

/-- Matrix-vector expansion of the state Fréchet derivative along `ODE.stateJacobian`. -/
theorem hasFDerivAt_state_apply_eq_sum {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ μ} {d : EuclideanSpace ℝ κ}
    {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hL : HasFDerivAt (fun y ↦ g y u d) L x) (v : EuclideanSpace ℝ ι) (i : ι) :
    L v i = ∑ j, stateJacobian g x u d i j * v j := by
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  simp only [map_sum, map_smul]
  have hsum : (∑ j, v j • L (EuclideanSpace.single j 1)) i =
      ∑ j, (v j • L (EuclideanSpace.single j 1)) i := by
    change (WithLp.ofLp (∑ j, v j • L (EuclideanSpace.single j 1))) i = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hsum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, mul_comm, stateJacobian_apply_eq_of_hasFDerivAt hL i j]

/-- The **input Jacobian matrix** `∂g/∂d(x, u, d)` of `g : E_x → E_u → E_d → E_x`. -/
noncomputable def inputJacobian {ι κ μ : Type*} [DecidableEq κ]
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ μ) (d : EuclideanSpace ℝ κ) : Matrix ι κ ℝ :=
  Matrix.of fun i k ↦ fderiv ℝ (fun w ↦ g x u w) d (EuclideanSpace.single k 1) i

/-- Defining equality for `ODE.inputJacobian`. -/
theorem inputJacobian_def {ι κ μ : Type*} [DecidableEq κ]
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ μ) (d : EuclideanSpace ℝ κ) :
    inputJacobian g x u d =
      Matrix.of fun i k ↦ fderiv ℝ (fun w ↦ g x u w) d (EuclideanSpace.single k 1) i := rfl

/-- Entrywise evaluation formula for `ODE.inputJacobian`. -/
@[simp, grind =] theorem inputJacobian_apply {ι κ μ : Type*} [DecidableEq κ]
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ μ) (d : EuclideanSpace ℝ κ) (i : ι) (k : κ) :
    inputJacobian g x u d i k = fderiv ℝ (fun w ↦ g x u w) d (EuclideanSpace.single k 1) i := rfl

/-- Evaluating `ODE.inputJacobian` from a `HasFDerivAt` witness for `w ↦ g x u w`. -/
theorem inputJacobian_apply_eq_of_hasFDerivAt {ι κ μ : Type*} [Finite ι] [Finite κ] [DecidableEq κ]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ μ} {d : EuclideanSpace ℝ κ}
    {M : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hM : HasFDerivAt (fun w ↦ g x u w) M d) (i : ι) (k : κ) :
    inputJacobian g x u d i k = M (EuclideanSpace.single k 1) i := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [inputJacobian_apply, hM.fderiv]

/-- Matrix-vector expansion of the input Fréchet derivative along `ODE.inputJacobian`. -/
theorem hasFDerivAt_input_apply_eq_sum {ι κ μ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ μ} {d : EuclideanSpace ℝ κ}
    {M : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hM : HasFDerivAt (fun w ↦ g x u w) M d) (w : EuclideanSpace ℝ κ) (i : ι) :
    M w i = ∑ k, inputJacobian g x u d i k * w k := by
  conv_lhs => rw [euclideanSpace_eq_sum_single w]
  simp only [map_sum, map_smul]
  have hsum : (∑ k, w k • M (EuclideanSpace.single k 1)) i =
      ∑ k, (w k • M (EuclideanSpace.single k 1)) i := by
    change (WithLp.ofLp (∑ k, w k • M (EuclideanSpace.single k 1))) i = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hsum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, mul_comm, inputJacobian_apply_eq_of_hasFDerivAt hM i k]

/-- Combined Jacobian expansion of the joint state-input Fréchet derivative `D_{(x, d)} g`. -/
theorem hasFDerivAt_state_input_apply_eq_sum {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ μ} {d : EuclideanSpace ℝ κ}
    {L : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hL : HasFDerivAt (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 u p.2) L (x, d))
    (v : EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ κ) (i : ι) :
    L (v, w) i =
      ∑ j, stateJacobian g x u d i j * v j + ∑ k, inputJacobian g x u d i k * w k := by
  let inlL : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod 0
  let inrL : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
    (0 : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι).prod
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (y, d)) inlL x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const d x)
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ κ ↦ (x, z)) inrL d :=
    (hasFDerivAt_const x d).prodMk (hasFDerivAt_id d)
  have hfst : HasFDerivAt (fun y ↦ g y u d) (L.comp inlL) x := by
    simpa only [Function.comp_def] using hL.comp x h1
  have hsnd : HasFDerivAt (fun z ↦ g x u z) (L.comp inrL) d := by
    simpa only [Function.comp_def] using hL.comp d h2
  have hsplit : (v, w) = inlL v + inrL w := by ext <;> simp [inlL, inrL]
  rw [hsplit, map_add, PiLp.add_apply,
    ← ContinuousLinearMap.comp_apply, hasFDerivAt_state_apply_eq_sum hfst v i,
    ← ContinuousLinearMap.comp_apply, hasFDerivAt_input_apply_eq_sum hsnd w i]

end Jacobians

/-! ## 3. Quasimonotonicity and Kamke–Müller Comparison -/

section Quasimonotonicity

/-- **Quasimonotonicity** (Kamke–Müller condition) on `S t ×ˢ D t` over `t ∈ I`. -/
def IsCtrlQuasimonotoneOn {ι κ : Type*}
    (g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (S : ℝ → Set (EuclideanSpace ℝ ι)) (D : ℝ → Set (EuclideanSpace ℝ κ)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ x₁ ∈ S t, ∀ x₂ ∈ S t, ∀ d₁ ∈ D t, ∀ d₂ ∈ D t, ∀ i : ι,
    (∀ j, x₁ j ≤ x₂ j) → x₁ i = x₂ i → (∀ k, d₁ k ≤ d₂ k) → g t x₁ d₁ i ≤ g t x₂ d₂ i

/-- Defining equality for `ODE.IsCtrlQuasimonotoneOn`. -/
theorem isCtrlQuasimonotoneOn_def {ι κ : Type*}
    (g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (S : ℝ → Set (EuclideanSpace ℝ ι)) (D : ℝ → Set (EuclideanSpace ℝ κ)) (I : Set ℝ) :
    IsCtrlQuasimonotoneOn g S D I ↔
      ∀ t ∈ I, ∀ x₁ ∈ S t, ∀ x₂ ∈ S t, ∀ d₁ ∈ D t, ∀ d₂ ∈ D t, ∀ i : ι,
        (∀ j, x₁ j ≤ x₂ j) → x₁ i = x₂ i → (∀ k, d₁ k ≤ d₂ k) → g t x₁ d₁ i ≤ g t x₂ d₂ i :=
  Iff.rfl

/-- Radial interior sequence `(1 - 1/(n+2)) x + (1/(n+2)) x₀` in a real vector space. -/
noncomputable def interiorSeq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ x : E) (n : ℕ) : E :=
  (1 - (1 : ℝ) / (n + 2)) • x + ((1 : ℝ) / (n + 2)) • x₀

private lemma convex_combo_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x₀ x : E} (hx₀ : x₀ ∈ interior S) (hx : x ∈ S)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : (1 - θ) • x + θ • x₀ ∈ interior S := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨θ * r, mul_pos hθ0 hr, ?_⟩)
  convert hS.ball_add_smul_sub_subset hball hx (sub_nonneg.mpr hθ1) (sub_le_self 1 hθ0.le) using 2
  · module
  · ring

/-- Radial sequence properties for `ODE.interiorSeq`: interior membership and convergence to `x`. -/
theorem interiorSeq_mem_and_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x₀ x : E} (hx₀ : x₀ ∈ interior S) (hx : x ∈ S) :
    (∀ n, interiorSeq x₀ x n ∈ interior S) ∧ Tendsto (interiorSeq x₀ x) atTop (𝓝 x) := by
  refine ⟨fun n ↦ convex_combo_mem_interior hS hx₀ hx (by positivity)
    (by rw [div_le_one (by positivity)]; linarith), ?_⟩
  have hθ : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  change Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / (n + 2)) • x + ((1 : ℝ) / (n + 2)) • x₀)
    atTop (𝓝 x)
  simpa only [sub_zero, one_smul, zero_smul, add_zero] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hθ).smul (tendsto_const_nhds (x := x))
      |>.add (hθ.smul (tendsto_const_nhds (x := x₀)))

/-- Coordinatewise monotonicity along `ODE.interiorSeq`. -/
theorem interiorSeq_le {ι : Type*} {x₀ x₁ x₂ : EuclideanSpace ℝ ι}
    (hx : ∀ j, x₁ j ≤ x₂ j) (n : ℕ) (j : ι) :
    interiorSeq x₀ x₁ n j ≤ interiorSeq x₀ x₂ n j := by
  simp only [interiorSeq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hθ : (0 : ℝ) ≤ 1 - (1 : ℝ) / (n + 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  gcongr; exact hx j

private lemma quasimonotone_of_interior {ι κ : Type*} [Finite ι] [Finite κ]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {S : Set (EuclideanSpace ℝ ι)} {D : Set (EuclideanSpace ℝ κ)}
    (hS_conv : Convex ℝ S) (hS_int : (interior S).Nonempty)
    (hD_conv : Convex ℝ D) (hD_int : (interior D).Nonempty)
    (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 p.2) (S ×ˢ D))
    (hint : ∀ y₁ ∈ interior S, ∀ y₂ ∈ interior S, ∀ w₁ ∈ interior D, ∀ w₂ ∈ interior D,
      ∀ i : ι, (∀ j, y₁ j ≤ y₂ j) → y₁ i = y₂ i → (∀ k, w₁ k ≤ w₂ k) → g y₁ w₁ i ≤ g y₂ w₂ i)
    {x₁ x₂ : EuclideanSpace ℝ ι} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    {d₁ d₂ : EuclideanSpace ℝ κ} (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) {i : ι}
    (hx : ∀ j, x₁ j ≤ x₂ j) (hxi : x₁ i = x₂ i) (hd : ∀ k, d₁ k ≤ d₂ k) :
    g x₁ d₁ i ≤ g x₂ d₂ i := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  obtain ⟨x₀, hx₀⟩ := hS_int; obtain ⟨d₀, hd₀⟩ := hD_int
  obtain ⟨hx₁m, hx₁t⟩ := interiorSeq_mem_and_tendsto hS_conv hx₀ hx₁
  obtain ⟨hx₂m, hx₂t⟩ := interiorSeq_mem_and_tendsto hS_conv hx₀ hx₂
  obtain ⟨hd₁m, hd₁t⟩ := interiorSeq_mem_and_tendsto hD_conv hd₀ hd₁
  obtain ⟨hd₂m, hd₂t⟩ := interiorSeq_mem_and_tendsto hD_conv hd₀ hd₂
  have hL1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp
    (hg_cont (x₁, d₁) ⟨hx₁, hd₁⟩)).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hx₁t.prodMk_nhds hd₁t) (Eventually.of_forall fun n ↦
        ⟨interior_subset (hx₁m n), interior_subset (hd₁m n)⟩))
  have hL2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp
    (hg_cont (x₂, d₂) ⟨hx₂, hd₂⟩)).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hx₂t.prodMk_nhds hd₂t) (Eventually.of_forall fun n ↦
        ⟨interior_subset (hx₂m n), interior_subset (hd₂m n)⟩))
  exact le_of_tendsto_of_tendsto hL1 hL2 (Eventually.of_forall fun n ↦
    hint _ (hx₁m n) _ (hx₂m n) _ (hd₁m n) _ (hd₂m n) i (interiorSeq_le hx n)
      (by simp only [interiorSeq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hxi])
      (interiorSeq_le hd n))

private lemma hasDerivAt_segment {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x₁ x₂ : E) (d₁ d₂ : F) (δ : E × F) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ((1 - r) • x₁ + r • x₂, (1 - r) • d₁ + r • d₂) + δ)
      (x₂ - x₁, d₂ - d₁) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) • x₁ + r • x₂) (x₂ - x₁) s := by
    convert (((hasDerivAt_id' s).const_sub (1 : ℝ)).smul_const x₁).add
      ((hasDerivAt_id' s).smul_const x₂) using 1; module
  have h2 : HasDerivAt (fun r : ℝ ↦ (1 - r) • d₁ + r • d₂) (d₂ - d₁) s := by
    convert (((hasDerivAt_id' s).const_sub (1 : ℝ)).smul_const d₁).add
      ((hasDerivAt_id' s).smul_const d₂) using 1; module
  exact (h1.prodMk h2).add_const δ

private lemma metzler_nonneg_deriv_nonneg {ι μ κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {x₁ x₂ : EuclideanSpace ℝ ι} {d₁ d₂ : EuclideanSpace ℝ κ} {x : EuclideanSpace ℝ ι}
    {u : EuclideanSpace ℝ μ} {d : EuclideanSpace ℝ κ} {i : ι}
    (hx : ∀ j, x₁ j ≤ x₂ j) (hxi : x₁ i = x₂ i) (hd : ∀ k, d₁ k ≤ d₂ k)
    (hM : (stateJacobian g x u d).IsMetzler)
    (hN : (inputJacobian g x u d).IsEntrywiseNonneg) :
    0 ≤ ∑ j, stateJacobian g x u d i j * (x₂ j - x₁ j) +
      ∑ k, inputJacobian g x u d i k * (d₂ k - d₁ k) := by
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Finset.sum_nonneg fun k _ ↦ ?_)
  · by_cases hij : i = j
    · subst hij; simp [hxi]
    · exact mul_nonneg (hM i j hij) (sub_nonneg.mpr (hx j))
  · exact mul_nonneg (hN i k) (sub_nonneg.mpr (hd k))

private lemma exists_mem_ball_of_pos_measure {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {μ : Measure E} {x : E} {r : ℝ} (hpos : 0 < μ (ball x r))
    {Bad : Set E} (hBad : μ Bad = 0) : ∃ y ∈ ball x r, y ∉ Bad := by
  by_contra hnone
  exact hpos.ne' (measure_mono_null (fun y hy ↦ by by_contra hyB; exact hnone ⟨y, hy, hyB⟩) hBad)

/-- Continuity convergence of `g (xn n) (un n) (dn n) → g x u d` inside `X ×ˢ U ×ˢ D`. -/
theorem tendsto_g_along_seq {ι μ κ : Type*} [Fintype ι] [Fintype μ] [Fintype κ]
    {X : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ μ)} {D : Set (EuclideanSpace ℝ κ)}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {K : ℝ≥0}
    (hg_lip : LipschitzOnWith K
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
        g p.1 p.2.1 p.2.2) (X ×ˢ U ×ˢ D))
    {xn : ℕ → EuclideanSpace ℝ ι} {un : ℕ → EuclideanSpace ℝ μ} {dn : ℕ → EuclideanSpace ℝ κ}
    {x : EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ μ} {d : EuclideanSpace ℝ κ}
    (hx_lim : Tendsto xn atTop (𝓝 x)) (hu_lim : Tendsto un atTop (𝓝 u))
    (hd_lim : Tendsto dn atTop (𝓝 d))
    (hx_mem : ∀ n, xn n ∈ X) (hu_mem : ∀ n, un n ∈ U) (hd_mem : ∀ n, dn n ∈ D)
    (hx : x ∈ X) (hu : u ∈ U) (hd : d ∈ D) :
    Tendsto (fun n ↦ g (xn n) (un n) (dn n)) atTop (𝓝 (g x u d)) :=
  (hg_lip.continuousOn (x, u, d) ⟨hx, hu, hd⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hx_lim.prodMk_nhds (hu_lim.prodMk_nhds hd_lim))
      (Eventually.of_forall fun n ↦ ⟨hx_mem n, hu_mem n, hd_mem n⟩))

/-- **Differentiable quasimonotonicity criterion**. -/
theorem isCtrlQuasimonotoneOn_of_differentiableOn {ι κ : Type*} [Finite ι] [DecidableEq ι]
    [Finite κ] [DecidableEq κ]
    {g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {S : ℝ → Set (EuclideanSpace ℝ ι)} {D : ℝ → Set (EuclideanSpace ℝ κ)} {I : Set ℝ}
    (hS_conv : ∀ t ∈ I, Convex ℝ (S t)) (hS_int : ∀ t ∈ I, (interior (S t)).Nonempty)
    (hD_conv : ∀ t ∈ I, Convex ℝ (D t)) (hD_int : ∀ t ∈ I, (interior (D t)).Nonempty)
    (hg_cont : ∀ t ∈ I, ContinuousOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      g t p.1 p.2) (S t ×ˢ D t))
    (hg_diff : ∀ t ∈ I, DifferentiableOn ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      g t p.1 p.2) (interior (S t) ×ˢ interior (D t)))
    (hg_jac : ∀ t ∈ I, ∀ x ∈ interior (S t), ∀ d ∈ interior (D t),
      (stateJacobian (fun y (_ : EuclideanSpace ℝ Empty) w ↦ g t y w) x 0 d).IsMetzler ∧
        (inputJacobian (fun y (_ : EuclideanSpace ℝ Empty) w ↦ g t y w) x 0 d).IsEntrywiseNonneg) :
    IsCtrlQuasimonotoneOn g S D I := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  intro t ht x₁ hx₁ x₂ hx₂ d₁ hd₁ d₂ hd₂ i hx hxi hd
  let g₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ Empty → EuclideanSpace ℝ κ →
      EuclideanSpace ℝ ι := fun y _ w ↦ g t y w
  refine quasimonotone_of_interior (hS_conv t ht) (hS_int t ht) (hD_conv t ht) (hD_int t ht)
    (hg_cont t ht) (fun y₁ hy₁ y₂ hy₂ w₁ hw₁ w₂ hw₂ j hy hyj hw ↦ ?_) hx₁ hx₂ hd₁ hd₂ hx hxi hd
  let γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
    fun s ↦ ((1 - s) • y₁ + s • y₂, (1 - s) • w₁ + s • w₂)
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ interior (S t) ×ˢ interior (D t) := fun s hs ↦
    ⟨(hS_conv t ht).interior hy₁ hy₂ (sub_nonneg.mpr hs.2) hs.1 (by ring),
     (hD_conv t ht).interior hw₁ hw₂ (sub_nonneg.mpr hs.2) hs.1 (by ring)⟩
  let φ : ℝ → ℝ := fun s ↦ (g t (γ s).1 (γ s).2) j
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
      (((hg_cont t ht).mono (prod_mono interior_subset interior_subset)).comp
        (by fun_prop : Continuous γ).continuousOn (fun s hs ↦ hγ_mem s hs))
  have hφ_step : ∀ s ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt φ (derivWithin φ (interior (Icc 0 1)) s) (interior (Icc 0 1)) s ∧
        0 ≤ derivWithin φ (interior (Icc 0 1)) s := fun s hs ↦ by
    have hs' := hs; rw [interior_Icc] at hs'
    have hmem := hγ_mem s (Ioo_subset_Icc_self hs')
    have hdiffAt : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        g₀ p.1 0 p.2) (γ s) := ((hg_diff t ht) _ hmem).differentiableAt
      ((isOpen_interior.prod isOpen_interior).mem_nhds hmem)
    have hcomp : HasDerivAt φ ((EuclideanSpace.proj (𝕜 := ℝ) j ∘SL
        fderiv ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g₀ p.1 0 p.2) (γ s))
          (y₂ - y₁, w₂ - w₁)) s :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp (γ s) hdiffAt.hasFDerivAt).comp_hasDerivAt
        s (by simpa [γ] using hasDerivAt_segment y₁ y₂ w₁ w₂ 0 s)
    have hnonneg : 0 ≤ ((EuclideanSpace.proj (𝕜 := ℝ) j ∘SL
        fderiv ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g₀ p.1 0 p.2) (γ s))
          (y₂ - y₁, w₂ - w₁)) := by
      simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]
      have hfd : HasFDerivAt (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g₀ p.1 0 p.2)
          (fderiv ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g₀ p.1 0 p.2) (γ s))
          ((γ s).1, (γ s).2) := hdiffAt.hasFDerivAt
      rw [hasFDerivAt_state_input_apply_eq_sum (g := g₀)
        (u := (0 : EuclideanSpace ℝ Empty)) hfd (y₂ - y₁) (w₂ - w₁) j]
      have hjac := hg_jac t ht (γ s).1 hmem.1 (γ s).2 hmem.2
      simpa only [PiLp.sub_apply] using metzler_nonneg_deriv_nonneg hy hyj hw hjac.1 hjac.2
    rw [hcomp.hasDerivWithinAt.derivWithin (by rw [interior_Icc]; exact uniqueDiffOn_Ioo 0 1 s hs')]
    exact ⟨hcomp.hasDerivWithinAt, hnonneg⟩
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hφ_cont
    (fun s hs ↦ (hφ_step s hs).1) (fun s hs ↦ (hφ_step s hs).2)
  have h0 : φ 0 = g t y₁ w₁ j := by simp [φ, γ]
  have h1 : φ 1 = g t y₂ w₂ j := by simp [φ, γ]
  simpa only [h0, h1] using hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_le_one

private lemma volume_prod_preimage_add_left {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (p : E × F) {N : Set (E × F)} (hN : MeasurableSet N) :
    (volume : Measure (E × F)) ((fun δ : E × F ↦ p + δ) ⁻¹' N) = volume N := by
  have hN' : MeasurableSet ((fun δ : E × F ↦ p + δ) ⁻¹' N) :=
    (continuous_const.add continuous_id).measurable hN
  rw [Measure.volume_eq_prod, Measure.prod_apply hN', Measure.prod_apply hN]
  have hpre : ∀ δx, (volume : Measure F) (Prod.mk δx ⁻¹' ((fun δ ↦ p + δ) ⁻¹' N)) =
      (volume : Measure F) (Prod.mk (p.1 + δx) ⁻¹' N) := fun δx ↦ by
    have heq : Prod.mk δx ⁻¹' ((fun δ ↦ p + δ) ⁻¹' N) =
        (fun δd ↦ δd + p.2) ⁻¹' (Prod.mk (p.1 + δx) ⁻¹' N) := by
      ext δd; simp [Prod.add_def, add_comm]
    rw [heq, measure_preimage_add_right]
  simp_rw [hpre]
  exact lintegral_add_left_eq_self (fun y ↦ (volume : Measure F) (Prod.mk y ⁻¹' N)) p.1

/-- For convex domains `X, U, D` and a `LipschitzOnWith K` field `g` on `X ×ˢ U ×ˢ D`,
`volume`-almost every `p ∈ X ×ˢ U ×ˢ D` lies in `interior X ×ˢ interior U ×ˢ interior D` and is
a point of joint Fréchet differentiability of `g`. -/
theorem ae_differentiableAt_and_mem_interior_triple {ι μ κ : Type*} [Fintype ι] [Fintype μ]
    [Fintype κ]
    {X : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ μ)} {D : Set (EuclideanSpace ℝ κ)}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {K : ℝ≥0} (hX : Convex ℝ X) (hU : Convex ℝ U) (hD : Convex ℝ D)
    (hg_lip : LipschitzOnWith K
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
        g p.1 p.2.1 p.2.2) (X ×ˢ U ×ˢ D)) :
    ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ)),
      p ∈ X ×ˢ U ×ˢ D →
        p ∈ interior X ×ˢ interior U ×ˢ interior D ∧
          DifferentiableAt ℝ
            (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
              g q.1 q.2.1 q.2.2) p := by
  have hx := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (ν := (volume : Measure (EuclideanSpace ℝ μ × EuclideanSpace ℝ κ)))).ae hX.ae_mem_interior
  have hud : ∀ᵐ q ∂(volume : Measure (EuclideanSpace ℝ μ × EuclideanSpace ℝ κ)),
      q ∈ U ×ˢ D → q ∈ interior U ×ˢ interior D := by
    have hu := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (EuclideanSpace ℝ μ)))
      (ν := (volume : Measure (EuclideanSpace ℝ κ)))).ae hU.ae_mem_interior
    have hd := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (EuclideanSpace ℝ μ)))
      (ν := (volume : Measure (EuclideanSpace ℝ κ)))).ae hD.ae_mem_interior
    filter_upwards [hu, hd] with q hqu hqd hq; exact ⟨hqu hq.1, hqd hq.2⟩
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (ν := (volume : Measure (EuclideanSpace ℝ μ × EuclideanSpace ℝ κ)))).ae hud
  let E_x := EuclideanSpace ℝ ι; let E_u := EuclideanSpace ℝ μ; let E_d := EuclideanSpace ℝ κ
  let W := WithLp 2 (E_x × WithLp 2 (E_u × E_d))
  let L : W ≃L[ℝ] (E_x × E_u × E_d) :=
    { toFun := fun z ↦ (z.fst, z.snd.fst, z.snd.snd)
      invFun := fun p ↦ WithLp.toLp 2 (p.1, WithLp.toLp 2 (p.2.1, p.2.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let L_me : W ≃ᵐ (E_x × E_u × E_d) :=
    ((MeasurableEquiv.toLp 2 (E_x × WithLp 2 (E_u × E_d))).symm).trans
      ((MeasurableEquiv.refl E_x).prodCongr (MeasurableEquiv.toLp 2 (E_u × E_d)).symm)
  have hL_mp : MeasurePreserving L_me :=
    ((MeasurePreserving.id (volume : Measure E_x)).prod
      (WithLp.volume_preserving_ofLp E_u E_d)).comp
        (WithLp.volume_preserving_ofLp E_x (WithLp 2 (E_u × E_d)))
  have hL_coe : (L_me : W → E_x × E_u × E_d) = L := by ext z <;> rfl
  have : FiniteDimensional ℝ W := L.symm.toLinearEquiv.finiteDimensional
  let S_W : Set W := L ⁻¹' (interior X ×ˢ interior U ×ˢ interior D)
  have hS_W_open : IsOpen S_W :=
    (isOpen_interior.prod (isOpen_interior.prod isOpen_interior)).preimage L.continuous
  have hlip_W : LipschitzOnWith (K * ‖(L : W →L[ℝ] (E_x × E_u × E_d))‖₊)
      (fun z : W ↦ g (L z).1 (L z).2.1 (L z).2.2) S_W :=
    (hg_lip.mono (prod_mono interior_subset (prod_mono interior_subset interior_subset))).comp
      (L : W →L[ℝ] (E_x × E_u × E_d)).lipschitzWith.lipschitzOnWith fun _ hz ↦ hz
  filter_upwards [hx, h2, hL_mp.symm.quasiMeasurePreserving.ae
    (hlip_W.ae_differentiableWithinAt_of_mem (μ := (volume : Measure W)))] with p hpx hpud hp hm
  have hint : p ∈ interior X ×ˢ interior U ×ˢ interior D := ⟨hpx hm.1, hpud hm.2⟩
  have hLsymm : L_me.symm p = L.symm p := by
    apply L_me.injective; rw [L_me.apply_symm_apply, hL_coe, L.apply_symm_apply]
  have hmem' : L_me.symm p ∈ S_W := by simpa [S_W, hLsymm] using hint
  have hcomp := (hLsymm ▸ (hp hmem').differentiableAt (hS_W_open.mem_nhds hmem')).comp p
    L.symm.differentiableAt
  refine ⟨hint, ?_⟩
  convert hcomp using 1; funext q; simp [L.apply_symm_apply]

/-- Fubini slice lemma: for `volume`-almost every `u ∈ interior U`, `volume`-almost every
`(x, d) ∈ interior X ×ˢ interior D` is a differentiability point of `(x, d) ↦ g x u d` with
Metzler state Jacobian and entrywise nonnegative input Jacobian. -/
theorem ae_u_ae_xd_metzler_nonneg {ι μ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ]
    [Fintype κ] [DecidableEq κ]
    {X : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ μ)} {D : Set (EuclideanSpace ℝ κ)}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {K : ℝ≥0} (hX : Convex ℝ X) (hU : Convex ℝ U) (hD : Convex ℝ D)
    (hg_lip : LipschitzOnWith K
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
        g p.1 p.2.1 p.2.2) (X ×ˢ U ×ˢ D))
    (hg_ae : ∀ᵐ p ∂(volume : Measure
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ)),
      p ∈ X ×ˢ U ×ˢ D →
        (stateJacobian g p.1 p.2.1 p.2.2).IsMetzler ∧
          (inputJacobian g p.1 p.2.1 p.2.2).IsEntrywiseNonneg) :
    ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ μ)), u ∈ interior U →
      ∀ᵐ q ∂(volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)),
        q ∈ interior X ×ˢ interior D →
          DifferentiableAt ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 u p.2) q ∧
            (stateJacobian g q.1 u q.2).IsMetzler ∧
              (inputJacobian g q.1 u q.2).IsEntrywiseNonneg := by
  let E_x := EuclideanSpace ℝ ι; let E_u := EuclideanSpace ℝ μ; let E_d := EuclideanSpace ℝ κ
  let e : E_x × E_u × E_d ≃ᵐ E_u × (E_x × E_d) := (MeasurableEquiv.prodAssoc.symm).trans
    (((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl E_d)).trans
      MeasurableEquiv.prodAssoc)
  have he_mp : MeasurePreserving e :=
    (volume_preserving_prodAssoc (α₁ := E_u) (β₁ := E_x) (γ₁ := E_d)).comp
      (((Measure.measurePreserving_swap (μ := (volume : Measure E_x))
        (ν := (volume : Measure E_u))).prod (MeasurePreserving.id (volume : Measure E_d))).comp
          (volume_preserving_prodAssoc (α₁ := E_x) (β₁ := E_u) (γ₁ := E_d)).symm)
  have hae_all : ∀ᵐ p ∂(volume : Measure (E_x × E_u × E_d)),
      p ∈ interior X ×ˢ interior U ×ˢ interior D →
        DifferentiableAt ℝ (fun r : E_x × E_d ↦ g r.1 p.2.1 r.2) (p.1, p.2.2) ∧
          (stateJacobian g p.1 p.2.1 p.2.2).IsMetzler ∧
            (inputJacobian g p.1 p.2.1 p.2.2).IsEntrywiseNonneg := by
    filter_upwards [ae_differentiableAt_and_mem_interior_triple hX hU hD hg_lip, hg_ae]
      with p hdiff hjac hmem
    rcases p with ⟨x, u, d⟩; dsimp only
    have hmemXUD : (x, u, d) ∈ X ×ˢ U ×ˢ D :=
      ⟨interior_subset hmem.1, interior_subset hmem.2.1, interior_subset hmem.2.2⟩
    have hmap : DifferentiableAt ℝ (fun r : E_x × E_d ↦ (r.1, u, r.2)) (x, d) :=
      ((hasFDerivAt_fst (E := E_x) (F := E_d)).prodMk
        ((hasFDerivAt_const u (x, d)).prodMk
          (hasFDerivAt_snd (E := E_x) (F := E_d)))).differentiableAt
    have hcomp : DifferentiableAt ℝ ((fun q : E_x × E_u × E_d ↦ g q.1 q.2.1 q.2.2) ∘
        fun r : E_x × E_d ↦ (r.1, u, r.2)) (x, d) := (hdiff hmemXUD).2.comp (x, d) hmap
    exact ⟨hcomp, hjac hmemXUD⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (he_mp.symm.quasiMeasurePreserving.ae hae_all)]
    with u hu hu_mem
  filter_upwards [hu] with q hq hq_mem; exact hq ⟨hq_mem.1, hu_mem, hq_mem.2⟩

private lemma exists_good_segment_shift {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Set (EuclideanSpace ℝ ι)} {D : Set (EuclideanSpace ℝ κ)}
    (hX_conv : Convex ℝ X) (hD_conv : Convex ℝ D)
    {x₁ x₂ : EuclideanSpace ℝ ι} (hx₁ : x₁ ∈ interior X) (hx₂ : x₂ ∈ interior X)
    {d₁ d₂ : EuclideanSpace ℝ κ} (hd₁ : d₁ ∈ interior D) (hd₂ : d₂ ∈ interior D)
    {P : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → Prop}
    (hP : ∀ᵐ q ∂(volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)),
      q ∈ interior X ×ˢ interior D → P q) (n : ℕ) :
    ∃ δ : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ, ‖δ‖ < 1 / ((n : ℝ) + 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ((1 - s) • x₁ + s • x₂ + δ.1, (1 - s) • d₁ + s • d₂ + δ.2) ∈
        interior X ×ˢ interior D) ∧
      (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)),
        P ((1 - s) • x₁ + s • x₂ + δ.1, (1 - s) • d₁ + s • d₂ + δ.2)) := by
  obtain ⟨rx₁, hrx₁, hbx₁⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₁)
  obtain ⟨rx₂, hrx₂, hbx₂⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₂)
  obtain ⟨rd₁, hrd₁, hbd₁⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hd₁)
  obtain ⟨rd₂, hrd₂, hbd₂⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hd₂)
  let r : ℝ := min (min (min rx₁ rx₂) (min rd₁ rd₂)) (1 / ((n : ℝ) + 1))
  have hr : 0 < r := lt_min (lt_min (lt_min hrx₁ hrx₂) (lt_min hrd₁ hrd₂)) (by positivity)
  let p : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
    fun s ↦ ((1 - s) • x₁ + s • x₂, (1 - s) • d₁ + s • d₂)
  have hBad_null : (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))
      {q | q ∈ interior X ×ˢ interior D ∧ ¬ P q} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hP] with q hq hm; exact hm.2 (hq hm.1)
  obtain ⟨N, hBadN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hBad_null
  let S : Set ((EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) × ℝ) :=
    (fun q : (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) × ℝ ↦ p q.2 + q.1) ⁻¹' N
  have hS_meas : MeasurableSet S :=
    ((by fun_prop : Continuous p).snd'.add continuous_fst).measurable hN_meas
  have hS_null : ((volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)).prod
      (volume.restrict (Icc (0 : ℝ) 1))) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    have hzero : ∀ s : ℝ, (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))
        ((fun δ ↦ (δ, s)) ⁻¹' S) = 0 := fun s ↦ by
      have heq : (fun δ : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ (δ, s)) ⁻¹' S =
          (fun δ ↦ p s + δ) ⁻¹' N := by ext δ; rfl
      rw [heq, volume_prod_preimage_add_left (p s) hN_meas, hN_null]
    simp [hzero]
  have hae_δ := Measure.ae_ae_of_ae_prod (p := fun q ↦ q ∉ S)
    (measure_eq_zero_iff_ae_notMem.mp hS_null)
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) (ball 0 r) := by
    have hball_eq : ball (0 : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) r =
        ball (0 : EuclideanSpace ℝ ι) r ×ˢ ball (0 : EuclideanSpace ℝ κ) r := by
      ext ⟨a, b⟩; simp [Metric.mem_ball, max_lt_iff]
    rw [hball_eq, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos (Metric.measure_ball_pos volume 0 hr).ne'
      (Metric.measure_ball_pos volume 0 hr).ne'
  let Badδ : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
    {δ | ¬ ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), p s + δ ∉ N}
  have hBadδ : (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) Badδ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hae_δ] with δ hδ hm; exact hm hδ
  obtain ⟨δ, hδ_ball, hδ_notBad⟩ := exists_mem_ball_of_pos_measure
    (E := EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) hball_pos hBadδ
  have hδ_ae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), p s + δ ∉ N := by
    by_contra hnot; exact hδ_notBad hnot
  have hδ_norm : ‖δ‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hδ_ball
  have hmem_seg : ∀ s ∈ Icc (0 : ℝ) 1,
      ((1 - s) • x₁ + s • x₂ + δ.1, (1 - s) • d₁ + s • d₂ + δ.2) ∈
        interior X ×ˢ interior D := fun s hs ↦ by
    have hδx := (norm_fst_le δ).trans_lt hδ_norm; have hδd := (norm_snd_le δ).trans_lt hδ_norm
    have hx₁' : x₁ + δ.1 ∈ interior X := hbx₁ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hδx.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    have hx₂' : x₂ + δ.1 ∈ interior X := hbx₂ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hδx.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    have hd₁' : d₁ + δ.2 ∈ interior D := hbd₁ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hδd.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hd₂' : d₂ + δ.2 ∈ interior D := hbd₂ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hδd.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have h1 : (1 - s) • (x₁ + δ.1) + s • (x₂ + δ.1) = (1 - s) • x₁ + s • x₂ + δ.1 := by module
    have h2 : (1 - s) • (d₁ + δ.2) + s • (d₂ + δ.2) = (1 - s) • d₁ + s • d₂ + δ.2 := by module
    exact ⟨h1 ▸ hX_conv.interior hx₁' hx₂' (sub_nonneg.mpr hs.2) hs.1 (by ring),
      h2 ▸ hD_conv.interior hd₁' hd₂' (sub_nonneg.mpr hs.2) hs.1 (by ring)⟩
  refine ⟨δ, hδ_norm.trans_le (min_le_right _ _), hmem_seg, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hδ_ae] with s hs hnotN
  by_contra hnotP; exact hnotN (hBadN ⟨hmem_seg s hs, hnotP⟩)

/-- For a convex domain `U` with nonempty interior and an almost-everywhere predicate `P` on
`interior U`, every `u ∈ U` is a limit of points in `interior U` satisfying `P`. -/
theorem exists_seq_interior_ae {μ : Type*} [Fintype μ]
    {U : Set (EuclideanSpace ℝ μ)} (hU_conv : Convex ℝ U) (hU_int : (interior U).Nonempty)
    {P : EuclideanSpace ℝ μ → Prop}
    (hP : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ μ)), u ∈ interior U → P u)
    {u : EuclideanSpace ℝ μ} (hu : u ∈ U) :
    ∃ un : ℕ → EuclideanSpace ℝ μ,
      (∀ n, un n ∈ interior U ∧ P (un n)) ∧ Tendsto un atTop (𝓝 u) := by
  obtain ⟨u₀, hu₀⟩ := hU_int
  have hBad_null : (volume : Measure (EuclideanSpace ℝ μ)) {w | w ∈ interior U ∧ ¬ P w} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hP] with w hw hm; exact hm.2 (hw hm.1)
  have hex : ∀ n : ℕ, ∃ w ∈ interior U, P w ∧ dist w u < 1 / ((n : ℝ) + 1) := fun n ↦ by
    let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
    let θ : ℝ := min (1 / 2) (ε / (2 * (‖u₀ - u‖ + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    let u' : EuclideanSpace ℝ μ := (1 - θ) • u + θ • u₀
    have hu'_int : u' ∈ interior U :=
      convex_combo_mem_interior hU_conv hu₀ hu hθ_pos ((min_le_left _ _).trans (by norm_num))
    have hu'_dist : dist u' u < ε / 2 := by
      rw [dist_eq_norm, show u' - u = θ • (u₀ - u) by simp only [u']; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
      calc θ * ‖u₀ - u‖
        _ ≤ (ε / (2 * (‖u₀ - u‖ + 1))) * ‖u₀ - u‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ < (ε / (2 * (‖u₀ - u‖ + 1))) * (‖u₀ - u‖ + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
        _ = ε / 2 := by field_simp
    obtain ⟨ru, hru, hbu⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hu'_int)
    let r : ℝ := min ru (ε / 2)
    have hr : 0 < r := lt_min hru (by positivity)
    obtain ⟨w, hw_ball, hw_notBad⟩ := exists_mem_ball_of_pos_measure
      (E := EuclideanSpace ℝ μ) (Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ μ))
        u' hr) hBad_null
    have hw_int : w ∈ interior U :=
      hbu (mem_ball.mpr ((mem_ball.mp hw_ball).trans_le (min_le_left ru (ε / 2))))
    exact ⟨w, hw_int, by by_contra hn; exact hw_notBad ⟨hw_int, hn⟩,
      (dist_triangle w u' u).trans_lt ((add_lt_add ((mem_ball.mp hw_ball).trans_le
        (min_le_right ru (ε / 2))) hu'_dist).trans_eq (add_halves ε))⟩
  choose un hun using hex
  refine ⟨un, fun n ↦ ⟨(hun n).1, (hun n).2.1⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  exact ⟨N, fun n hn ↦ (hun n).2.2.trans_le (le_trans (by gcongr) hN.le)⟩

/-- Segment FTC comparison on `interior X ×ˢ interior D` for a Lipschitz field `g` and
almost-everywhere differentiable slice at `u ∈ interior U`. -/
theorem segment_ac_ineq_interior {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ]
    [Fintype κ] [DecidableEq κ]
    {X : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ μ)} {D : Set (EuclideanSpace ℝ κ)}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {K : ℝ≥0} (hX_conv : Convex ℝ X) (hD_conv : Convex ℝ D)
    (hg_lip : LipschitzOnWith K
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
        g p.1 p.2.1 p.2.2) (X ×ˢ U ×ˢ D))
    {u : EuclideanSpace ℝ μ} (hu : u ∈ interior U)
    (hxd_ae : ∀ᵐ q ∂(volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)),
      q ∈ interior X ×ˢ interior D →
        DifferentiableAt ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 u p.2) q ∧
          (stateJacobian g q.1 u q.2).IsMetzler ∧
            (inputJacobian g q.1 u q.2).IsEntrywiseNonneg)
    {x₁ x₂ : EuclideanSpace ℝ ι} (hx₁ : x₁ ∈ interior X) (hx₂ : x₂ ∈ interior X)
    {d₁ d₂ : EuclideanSpace ℝ κ} (hd₁ : d₁ ∈ interior D) (hd₂ : d₂ ∈ interior D)
    (f : EuclideanSpace ℝ ι → ℝ) (hf_lip : ∃ C : ℝ≥0, LipschitzWith C f)
    (hf_deriv : ∀ y : EuclideanSpace ℝ ι, DifferentiableAt ℝ f y) {B : ℝ}
    (hbound : ∀ q ∈ interior X ×ˢ interior D,
      DifferentiableAt ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 u p.2) q →
        (stateJacobian g q.1 u q.2).IsMetzler →
        (inputJacobian g q.1 u q.2).IsEntrywiseNonneg →
        fderiv ℝ f (g q.1 u q.2)
          (fderiv ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 u p.2)
            q (x₂ - x₁, d₂ - d₁)) ≤ B) :
    f (g x₂ u d₂) - f (g x₁ u d₁) ≤ B := by
  obtain ⟨Cf, hCf⟩ := hf_lip
  have hg_u_lip : LipschitzOnWith K
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g q.1 u q.2) (X ×ˢ D) :=
    fun q₁ hq₁ q₂ hq₂ ↦ by
      have h1 := hg_lip (x := (q₁.1, u, q₁.2)) ⟨hq₁.1, interior_subset hu, hq₁.2⟩
        (y := (q₂.1, u, q₂.2)) ⟨hq₂.1, interior_subset hu, hq₂.2⟩
      simp only [Prod.edist_eq, edist_self] at h1
      exact h1.trans_eq (by simp [Prod.edist_eq])
  have hseq : ∀ n : ℕ, ∃ δ : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ,
      ‖δ‖ < 1 / ((n : ℝ) + 1) ∧
      (x₁ + δ.1, d₁ + δ.2) ∈ X ×ˢ D ∧ (x₂ + δ.1, d₂ + δ.2) ∈ X ×ˢ D ∧
      f (g (x₂ + δ.1) u (d₂ + δ.2)) - f (g (x₁ + δ.1) u (d₁ + δ.2)) ≤ B := fun n ↦ by
    obtain ⟨δ, hδ_norm, hδ_mem, hδ_ae⟩ :=
      exists_good_segment_shift hX_conv hD_conv hx₁ hx₂ hd₁ hd₂ hxd_ae n
    let γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
      fun s ↦ ((1 - s) • x₁ + s • x₂ + δ.1, (1 - s) • d₁ + s • d₂ + δ.2)
    let φ : ℝ → ℝ := fun s ↦ f (g (γ s).1 u (γ s).2)
    have hγ_lip : LipschitzWith (‖(x₂ - x₁, d₂ - d₁)‖₊) γ :=
      LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
        have hdiff : γ s₁ - γ s₂ = (s₁ - s₂) • (x₂ - x₁, d₂ - d₁) := by
          rw [Prod.ext_iff]; constructor <;> ext _ <;>
            simp only [γ, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
              PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm]; rfl
    have hφ_ac : AbsolutelyContinuousOnInterval φ 0 1 := by
      have hφ_lip : LipschitzOnWith (Cf * (K * ‖(x₂ - x₁, d₂ - d₁)‖₊)) φ (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact hCf.lipschitzOnWith.comp (hg_u_lip.comp hγ_lip.lipschitzOnWith fun s hs ↦
          ⟨interior_subset (hδ_mem s hs).1, interior_subset (hδ_mem s hs).2⟩) (mapsTo_univ _ _)
      exact hφ_lip.absolutelyContinuousOnInterval
    have hderiv_le : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), deriv φ s ≤ B := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hδ_ae] with s hs ⟨hdiff, hM, hN⟩
      have hcomp : HasDerivAt φ
          (fderiv ℝ f (g (γ s).1 u (γ s).2)
            (fderiv ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 u p.2)
              (γ s) (x₂ - x₁, d₂ - d₁))) s :=
        ((hf_deriv _).hasFDerivAt.comp (γ s) hdiff.hasFDerivAt).comp_hasDerivAt s
          (by simpa [γ, Prod.add_def] using hasDerivAt_segment x₁ x₂ d₁ d₂ δ s)
      rw [hcomp.deriv]; exact hbound (γ s) (hδ_mem s hs) hdiff hM hN
    have hint_le := intervalIntegral.integral_mono_ae_restrict zero_le_one
      hφ_ac.intervalIntegrable_deriv intervalIntegrable_const hderiv_le
    rw [hφ_ac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      one_mul] at hint_le
    have h0 : γ 0 = (x₁ + δ.1, d₁ + δ.2) := by simp [γ]
    have h1 : γ 1 = (x₂ + δ.1, d₂ + δ.2) := by simp [γ]
    refine ⟨δ, hδ_norm, ?_, ?_, by simpa [φ, h0, h1] using hint_le⟩
    · have hm := hδ_mem 0 ⟨le_rfl, zero_le_one⟩; rw [← h0]
      exact ⟨interior_subset hm.1, interior_subset hm.2⟩
    · have hm := hδ_mem 1 ⟨zero_le_one, le_rfl⟩; rw [← h1]
      exact ⟨interior_subset hm.1, interior_subset hm.2⟩
  choose δ hδ using hseq
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hδ n).1.le)
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  have hδ1x : Tendsto (fun n ↦ x₁ + (δ n).1) atTop (𝓝 x₁) := by
    simpa using (tendsto_const_nhds (x := x₁)).add (continuous_fst.continuousAt.tendsto.comp hδ_lim)
  have hδ1d : Tendsto (fun n ↦ d₁ + (δ n).2) atTop (𝓝 d₁) := by
    simpa using (tendsto_const_nhds (x := d₁)).add (continuous_snd.continuousAt.tendsto.comp hδ_lim)
  have hδ2x : Tendsto (fun n ↦ x₂ + (δ n).1) atTop (𝓝 x₂) := by
    simpa using (tendsto_const_nhds (x := x₂)).add (continuous_fst.continuousAt.tendsto.comp hδ_lim)
  have hδ2d : Tendsto (fun n ↦ d₂ + (δ n).2) atTop (𝓝 d₂) := by
    simpa using (tendsto_const_nhds (x := d₂)).add (continuous_snd.continuousAt.tendsto.comp hδ_lim)
  have hL1 := (hCf.continuous.continuousAt.tendsto.comp (hg_u_lip.continuousOn (x₁, d₁)
    ⟨interior_subset hx₁, interior_subset hd₁⟩)).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hδ1x.prodMk_nhds hδ1d)
      (Eventually.of_forall fun n ↦ (hδ n).2.1))
  have hL2 := (hCf.continuous.continuousAt.tendsto.comp (hg_u_lip.continuousOn (x₂, d₂)
    ⟨interior_subset hx₂, interior_subset hd₂⟩)).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hδ2x.prodMk_nhds hδ2d)
      (Eventually.of_forall fun n ↦ (hδ n).2.2.1))
  exact le_of_tendsto (hL2.sub hL1) (Eventually.of_forall fun n ↦ (hδ n).2.2.2)

/-- **Almost-everywhere Metzler / nonnegative Jacobian criterion for quasimonotonicity**. -/
theorem isCtrlQuasimonotoneOn_of_ae_metzler_nonneg {ι μ κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [Fintype κ] [DecidableEq κ]
    {X : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ μ)} {D : Set (EuclideanSpace ℝ κ)}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {K : ℝ≥0}
    (hX_conv : Convex ℝ X) (hX_int : (interior X).Nonempty)
    (hU_conv : Convex ℝ U) (hU_int : (interior U).Nonempty)
    (hD_conv : Convex ℝ D) (hD_int : (interior D).Nonempty)
    (hg_lip : LipschitzOnWith K
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
        g p.1 p.2.1 p.2.2) (X ×ˢ U ×ˢ D))
    (hg_ae : ∀ᵐ p ∂(volume : Measure
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ)),
      p ∈ X ×ˢ U ×ˢ D →
        (stateJacobian g p.1 p.2.1 p.2.2).IsMetzler ∧
          (inputJacobian g p.1 p.2.1 p.2.2).IsEntrywiseNonneg) :
    ∀ u ∈ U, IsCtrlQuasimonotoneOn (fun _ x d ↦ g x u d) (fun _ ↦ X) (fun _ ↦ D) univ := by
  have hFub := ae_u_ae_xd_metzler_nonneg hX_conv hU_conv hD_conv hg_lip hg_ae
  have hgood_u : ∀ u ∈ interior U,
      (∀ᵐ q ∂(volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)),
        q ∈ interior X ×ˢ interior D →
          DifferentiableAt ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 u p.2) q ∧
            (stateJacobian g q.1 u q.2).IsMetzler ∧
              (inputJacobian g q.1 u q.2).IsEntrywiseNonneg) →
      ∀ x₁ ∈ interior X, ∀ x₂ ∈ interior X, ∀ d₁ ∈ interior D, ∀ d₂ ∈ interior D, ∀ i : ι,
        (∀ j, x₁ j ≤ x₂ j) → x₁ i = x₂ i → (∀ k, d₁ k ≤ d₂ k) → g x₁ u d₁ i ≤ g x₂ u d₂ i := by
    intro u hu hxd_ae x₁ hx₁ x₂ hx₂ d₁ hd₁ d₂ hd₂ i hx hxi hd
    have hle := segment_ac_ineq_interior hX_conv hD_conv hg_lip hu hxd_ae hx₁ hx₂ hd₁ hd₂
      (fun y ↦ -(y i)) ⟨1, LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, NNReal.coe_one, one_mul, dist_eq_norm]
        exact PiLp.norm_apply_le (a - b) i⟩
      (fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.neg) (B := 0) ?_
    · linarith
    · intro q _ hdiff hM hN
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ -(y i))
          (-(EuclideanSpace.proj (𝕜 := ℝ) i)) (g q.1 u q.2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.neg
      rw [hproj.fderiv, neg_apply]
      change -((fderiv ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 u p.2)
        q (x₂ - x₁, d₂ - d₁)) i) ≤ 0
      rw [hasFDerivAt_state_input_apply_eq_sum hdiff.hasFDerivAt (x₂ - x₁) (d₂ - d₁) i]
      simp only [PiLp.sub_apply, neg_nonpos]
      exact metzler_nonneg_deriv_nonneg hx hxi hd hM hN
  intro u hu _ _ x₁ hx₁ x₂ hx₂ d₁ hd₁ d₂ hd₂ i hx hxi hd
  have hg_u_cont : ContinuousOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 u p.2)
      (X ×ˢ D) := hg_lip.continuousOn.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
    fun p hp ↦ ⟨hp.1, hu, hp.2⟩
  refine quasimonotone_of_interior (g := fun y w ↦ g y u w) hX_conv hX_int hD_conv hD_int hg_u_cont
    (fun y₁ hy₁ y₂ hy₂ w₁ hw₁ w₂ hw₂ j hy hyj hw ↦ ?_) hx₁ hx₂ hd₁ hd₂ hx hxi hd
  obtain ⟨un, hun, hun_lim⟩ := exists_seq_interior_ae hU_conv hU_int hFub hu
  have hL1 := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.tendsto.comp
    (tendsto_g_along_seq hg_lip tendsto_const_nhds hun_lim tendsto_const_nhds
      (fun _ ↦ interior_subset hy₁) (fun n ↦ interior_subset (hun n).1)
      (fun _ ↦ interior_subset hw₁) (interior_subset hy₁) hu (interior_subset hw₁))
  have hL2 := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.tendsto.comp
    (tendsto_g_along_seq hg_lip tendsto_const_nhds hun_lim tendsto_const_nhds
      (fun _ ↦ interior_subset hy₂) (fun n ↦ interior_subset (hun n).1)
      (fun _ ↦ interior_subset hw₂) (interior_subset hy₂) hu (interior_subset hw₂))
  exact le_of_tendsto_of_tendsto hL1 hL2 (Eventually.of_forall fun n ↦
    hgood_u (un n) (hun n).1 (hun n).2 y₁ hy₁ y₂ hy₂ w₁ hw₁ w₂ hw₂ j hy hyj hw)

private theorem hasDerivAt_sq_max_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [max_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hr] with s hs; simp [max_eq_right hs.le])
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmax_le : |max h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [max_eq_right h0, abs_zero]; exact abs_nonneg h
      · rw [max_eq_left h0]
    calc |h|⁻¹ * (|max h 0| * |max h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmax_le hmax_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · rw [max_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hr] with s hs; simp [max_eq_left hs.le])

/-- Positive-part `C¹` energy comparison lemma on `[a, b]` for differentiable trajectories. -/
theorem le_on_Icc_of_posPart_ineq {ι : Type*} [Fintype ι] {a b : ℝ} (L : ℝ)
    {x₁ x₂ v₁ v₂ : ℝ → EuclideanSpace ℝ ι}
    (hx₁_cont : ContinuousOn x₁ (Icc a b)) (hx₂_cont : ContinuousOn x₂ (Icc a b))
    (hx₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt x₁ (v₁ t) t)
    (hx₂_deriv : ∀ t ∈ Ioo a b, HasDerivAt x₂ (v₂ t) t)
    (hineq : ∀ t ∈ Ioo a b,
      ∑ i, max (x₁ t i - x₂ t i) 0 * (v₁ t i - v₂ t i) ≤
        L * ∑ i, (max (x₁ t i - x₂ t i) 0) ^ 2)
    (hinit : x₁ a ≤ x₂ a) :
    ∀ t ∈ Icc a b, x₁ t ≤ x₂ t := by
  let E : ℝ → ℝ := fun t ↦ ∑ i, (max (x₁ t i - x₂ t i) 0) ^ 2
  have hE_cont : ContinuousOn E (Icc a b) := by
    have hterm (i : ι) : ContinuousOn (fun t ↦ (max (x₁ t i - x₂ t i) 0) ^ 2) (Icc a b) := by
      have hi : ContinuousOn (fun t ↦ x₁ t i - x₂ t i) (Icc a b) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx₁_cont).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx₂_cont)
      fun_prop
    change ContinuousOn (fun t ↦ ∑ i : ι, (max (x₁ t i - x₂ t i) 0) ^ 2) (Icc a b); fun_prop
  have hE_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt E (2 * ∑ i, max (x₁ t i - x₂ t i) 0 * (v₁ t i - v₂ t i)) t := fun t ht ↦ by
    have hsum : HasDerivAt E (∑ i, 2 * max (x₁ t i - x₂ t i) 0 * (v₁ t i - v₂ t i)) t :=
      HasDerivAt.fun_sum fun i _ ↦ by
        have hd1 : HasDerivAt (fun s ↦ x₁ s i - x₂ s i) (v₁ t i - v₂ t i) t :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hx₁_deriv t ht)).sub
            ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hx₂_deriv t ht))
        exact (hasDerivAt_sq_max_zero (x₁ t i - x₂ t i)).comp t hd1
    simpa only [Finset.mul_sum, mul_assoc] using hsum
  have hE_a : E a = 0 := Finset.sum_eq_zero fun i _ ↦ by
    have hi : (x₁ a).ofLp i - (x₂ a).ofLp i ≤ 0 := sub_nonpos.mpr (hinit i)
    rw [max_eq_right hi, zero_pow two_ne_zero]
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := 2 * L) hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE_a
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun t ht ↦ by rw [(hE_deriv t ht).deriv]; linarith [hineq t ht])
  intro t ht i
  have hsq0 : (max (x₁ t i - x₂ t i) 0) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp (hE_zero ht) i (Finset.mem_univ i)
  exact sub_nonpos.mp (max_eq_right_iff.mp (sq_eq_zero_iff.mp hsq0))

/-- **Kamke–Müller comparison theorem** for quasimonotone nonautonomous systems. -/
theorem kamke_muller_le_of_isCtrlQuasimonotoneOn {ι κ : Type*} [Fintype ι]
    {g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {Ω : ℝ → Set (EuclideanSpace ℝ ι)} {Δ : ℝ → Set (EuclideanSpace ℝ κ)}
    {a b L : ℝ} {x₁ x₂ : ℝ → EuclideanSpace ℝ ι} {d₁ d₂ : ℝ → EuclideanSpace ℝ κ}
    (hx₁_cont : ContinuousOn x₁ (Icc a b)) (hx₂_cont : ContinuousOn x₂ (Icc a b))
    (hx₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt x₁ (g t (x₁ t) (d₁ t)) t)
    (hx₂_deriv : ∀ t ∈ Ioo a b, HasDerivAt x₂ (g t (x₂ t) (d₂ t)) t)
    (hx₁_mem : ∀ t ∈ Ioo a b, x₁ t ∈ Ω t)
    (hsup_mem : ∀ t ∈ Ioo a b, supCoord (x₁ t) (x₂ t) ∈ Ω t)
    (hd₁_mem : ∀ t ∈ Ioo a b, d₁ t ∈ Δ t) (hd₂_mem : ∀ t ∈ Ioo a b, d₂ t ∈ Δ t)
    (hg_lip : ∀ t ∈ Ioo a b,
      ‖g t (supCoord (x₁ t) (x₂ t)) (d₂ t) - g t (x₂ t) (d₂ t)‖ ≤
        L * ‖supCoord (x₁ t) (x₂ t) - x₂ t‖)
    (hg_qm : IsCtrlQuasimonotoneOn g Ω Δ (Ioo a b))
    (hx_init : x₁ a ≤ x₂ a) (hd_le : ∀ t ∈ Ioo a b, d₁ t ≤ d₂ t) :
    ∀ t ∈ Icc a b, x₁ t ≤ x₂ t := by
  refine le_on_Icc_of_posPart_ineq L hx₁_cont hx₂_cont hx₁_deriv hx₂_deriv (fun t ht ↦ ?_) hx_init
  let z := supCoord (x₁ t) (x₂ t)
  have hnorm_sq : ‖z - x₂ t‖ ^ 2 = ∑ i, (max (x₁ t i - x₂ t i) 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [supCoord_sub_apply]
  have hsum_le :
      ∑ i, max (x₁ t i - x₂ t i) 0 * (g t (x₁ t) (d₁ t) i - g t (x₂ t) (d₂ t) i) ≤
        ⟪z - x₂ t, g t z (d₂ t) - g t (x₂ t) (d₂ t)⟫ := by
    calc ∑ i, max (x₁ t i - x₂ t i) 0 * (g t (x₁ t) (d₁ t) i - g t (x₂ t) (d₂ t) i)
      _ ≤ ∑ i, max (x₁ t i - x₂ t i) 0 * (g t z (d₂ t) i - g t (x₂ t) (d₂ t) i) :=
          Finset.sum_le_sum fun i _ ↦ by
            rcases le_or_gt (x₁ t i) (x₂ t i) with hle | hgt
            · rw [max_eq_right (sub_nonpos.mpr hle), zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (sub_le_sub_right
                (hg_qm t ht (x₁ t) (hx₁_mem t ht) z (hsup_mem t ht) (d₁ t) (hd₁_mem t ht)
                  (d₂ t) (hd₂_mem t ht) i (fun j ↦ le_supCoord_left (x₁ t) (x₂ t) j)
                  (by rw [supCoord_apply, max_eq_left hgt.le]) (fun k ↦ hd_le t ht k)) _)
                (le_max_right _ _)
      _ = ⟪z - x₂ t, g t z (d₂ t) - g t (x₂ t) (d₂ t)⟫ := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [RCLike.inner_apply, conj_trivial, supCoord_sub_apply, PiLp.sub_apply, mul_comm]
  exact hsum_le.trans <| (real_inner_le_norm _ _).trans <|
    (mul_le_mul_of_nonneg_left (hg_lip t ht) (norm_nonneg _)).trans_eq
      (by rw [← hnorm_sq]; ring)

/-- **Differentiable Kamke–Müller comparison on convex lattice sets**. -/
theorem kamke_muller_le_of_metzler_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] [DecidableEq κ]
    {g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {Ω : ℝ → Set (EuclideanSpace ℝ ι)} {Δ : ℝ → Set (EuclideanSpace ℝ κ)}
    {a b L : ℝ} {x₁ x₂ : ℝ → EuclideanSpace ℝ ι} {d₁ d₂ : ℝ → EuclideanSpace ℝ κ}
    (hx₁_cont : ContinuousOn x₁ (Icc a b)) (hx₂_cont : ContinuousOn x₂ (Icc a b))
    (hx₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt x₁ (g t (x₁ t) (d₁ t)) t)
    (hx₂_deriv : ∀ t ∈ Ioo a b, HasDerivAt x₂ (g t (x₂ t) (d₂ t)) t)
    (hΩ_conv : ∀ t ∈ Ioo a b, Convex ℝ (Ω t)) (hΩ_int : ∀ t ∈ Ioo a b, (interior (Ω t)).Nonempty)
    (hΩ_lat : ∀ t ∈ Ioo a b, IsLatticeSet (Ω t))
    (hΔ_conv : ∀ t ∈ Ioo a b, Convex ℝ (Δ t)) (hΔ_int : ∀ t ∈ Ioo a b, (interior (Δ t)).Nonempty)
    (hx₁_mem : ∀ t ∈ Ioo a b, x₁ t ∈ Ω t) (hx₂_mem : ∀ t ∈ Ioo a b, x₂ t ∈ Ω t)
    (hd₁_mem : ∀ t ∈ Ioo a b, d₁ t ∈ Δ t) (hd₂_mem : ∀ t ∈ Ioo a b, d₂ t ∈ Δ t)
    (hg_cont : ∀ t ∈ Ioo a b, ContinuousOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      g t p.1 p.2) (Ω t ×ˢ Δ t))
    (hg_diff : ∀ t ∈ Ioo a b, DifferentiableOn ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      g t p.1 p.2) (interior (Ω t) ×ˢ interior (Δ t)))
    (hg_jac : ∀ t ∈ Ioo a b, ∀ x ∈ interior (Ω t), ∀ d ∈ interior (Δ t),
      (stateJacobian (fun y (_ : EuclideanSpace ℝ Empty) w ↦ g t y w) x 0 d).IsMetzler ∧
        (inputJacobian (fun y (_ : EuclideanSpace ℝ Empty) w ↦ g t y w) x 0 d).IsEntrywiseNonneg)
    (hg_lip : ∀ t ∈ Ioo a b, ∀ y₁ ∈ Ω t, ∀ y₂ ∈ Ω t,
      ‖g t y₁ (d₂ t) - g t y₂ (d₂ t)‖ ≤ L * ‖y₁ - y₂‖)
    (hx_init : x₁ a ≤ x₂ a) (hd_le : ∀ t ∈ Ioo a b, d₁ t ≤ d₂ t) :
    ∀ t ∈ Icc a b, x₁ t ≤ x₂ t := by
  have := Fintype.ofFinite κ
  have hsup_mem : ∀ t ∈ Ioo a b, supCoord (x₁ t) (x₂ t) ∈ Ω t := fun t ht ↦
    (hΩ_lat t ht (x₁ t) (hx₁_mem t ht) (x₂ t) (hx₂_mem t ht)).1
  exact kamke_muller_le_of_isCtrlQuasimonotoneOn hx₁_cont hx₂_cont hx₁_deriv hx₂_deriv hx₁_mem
    hsup_mem hd₁_mem hd₂_mem
    (fun t ht ↦ hg_lip t ht (supCoord (x₁ t) (x₂ t)) (hsup_mem t ht) (x₂ t) (hx₂_mem t ht))
    (isCtrlQuasimonotoneOn_of_differentiableOn
      hΩ_conv hΩ_int hΔ_conv hΔ_int hg_cont hg_diff hg_jac)
    hx_init hd_le

end Quasimonotonicity

end ODE
