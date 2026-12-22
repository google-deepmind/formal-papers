/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.IndexTheory.ChernTransgression
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame.Orthonormal

/-!
# Smoothness and Normal-Frame Structure Equations for Chern Forms

This module establishes:
1. Local `C^∞` regularity of the Chern frame components `chernU`, `chernTheta`, `chernOmega`,
   `chernPhiFrame`, the intrinsic forms `chernPhi`, and `chernTransgressionForm` on any open set
   where the vector field `s` is smooth.
2. Cartan's second structure equation and the center-point identities at the center `p` of a
   normal orthonormal frame `e` with `e 0 p = s p`: `d Ω_{i j}(p) = 0`, `θ_0(p) = 0`,
   `du_i(p) = θ_i(p)`, and `d θ_i(p) = -Ω_{0 i}(p)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Metric Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti

/-! ### Section 1: Local Exterior-Derivative Rules -/

section LocalExtDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
/-- Local finite-sum rule for `mextDeriv` at a single point `x`. -/
theorem mextDeriv_sum_at [IsManifold I 1 M] {k : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → RoughForm I M ℝ k) (x : M)
    (hφ : ∀ i ∈ s, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y (φ i y)) x) :
    mextDeriv (∑ i ∈ s, φ i) x = ∑ i ∈ s, mextDeriv (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hrest : ∀ j ∈ s, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y (φ j y)) x :=
      fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    have hi_diff : DifferentiableWithinAt ℝ ((φ i).inChartAt x) (range I) (extChartAt I x x) :=
      ((φ i).contDiffWithinAt_range_inChartAt_of_contMDiffAt
        (hφ i (Finset.mem_insert_self i s))).differentiableWithinAt one_ne_zero
    have hs_diff : DifferentiableWithinAt ℝ ((∑ j ∈ s, φ j).inChartAt x) (range I)
        (extChartAt I x x) := by
      have hsum_eq : (∑ j ∈ s, φ j).inChartAt x = ∑ j ∈ s, (φ j).inChartAt x := by
        clear hi ih hφ hrest hi_diff
        induction s using Finset.induction_on with
        | empty => ext z v; simp [RoughForm.inChartAt_zero]
        | @insert a t ha iht =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, RoughForm.inChartAt_add, iht]
      rw [hsum_eq]
      have hfun : (∑ j ∈ s, (φ j).inChartAt x) = fun z ↦ ∑ j ∈ s, (φ j).inChartAt x z := by
        funext z; simp
      rw [hfun]
      exact DifferentiableWithinAt.fun_sum fun j hj ↦
        ((φ j).contDiffWithinAt_range_inChartAt_of_contMDiffAt
          (hrest j hj)).differentiableWithinAt one_ne_zero
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mextDeriv_add hi_diff hs_diff, ih hrest]

omit [FiniteDimensional ℝ E] in
/-- Local `d² = 0` at a point `x` in an open set `V` where `φ` is `C²`. -/
theorem mextDeriv_mextDeriv_at [IsManifold I 2 M] {k : ℕ} {V : Set M}
    (hV : IsOpen V) {x : M} (hx : x ∈ V) (φ : RoughForm I M ℝ k)
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 2
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y (φ y)) V) :
    mextDeriv (mextDeriv φ) x = 0 := by
  have heq : ∀ᶠ y in 𝓝 x, mextDeriv φ y = mextDerivWithin φ V y := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact (mextDerivWithin_of_mem_nhds (hV.mem_nhds hy)).symm
  rw [mextDeriv_congr_of_eventuallyEq heq, ← mextDerivWithin_of_mem_nhds (hV.mem_nhds hx)]
  exact mextDerivWithin_mextDerivWithin φ hφ hV.uniqueMDiffOn
    (by rw [hV.interior_eq]; exact subset_closure) hx

end LocalExtDeriv

/-! ### Section 2: Smoothness of Chern Forms -/

section ChernSmoothness

variable {r : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M] [T2Space M]
  [IsManifold (𝓡 (2 * r)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
    (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]

omit [T2Space M] in
/-- `chernU s e i` is `C^∞` at `x` whenever `s` and `e i` are `C^∞` at `x`. -/
theorem contMDiffAt_chernU {s : Π y : M, TangentSpace (𝓡 (2 * r)) y}
    {e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y} (i : Fin (2 * r)) {x : M}
    (hs : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (s y)) x)
    (he : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (e i y)) x) :
    ContMDiffAt (𝓡 (2 * r)) 𝓘(ℝ) ∞ (chernU s e i) x := by
  have heq : chernU s e i = fun y ↦ ⟪s y, e i y⟫_ℝ := funext (chernU_apply s e i)
  rw [heq]
  exact hs.inner_bundle (IB := 𝓡 (2 * r)) (F := EuclideanSpace ℝ (Fin (2 * r)))
    (E := fun y : M ↦ TangentSpace (𝓡 (2 * r)) y) (b := fun y : M ↦ y)
    (h := (inferInstance : IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞
      (EuclideanSpace ℝ (Fin (2 * r))) (fun y : M ↦ TangentSpace (𝓡 (2 * r)) y))) he

omit [T2Space M] in
/-- `chernTheta s e i` is `C^∞` at `x ∈ U` when `s` is `C^∞` on open `U` and `e i` at `x`. -/
theorem contMDiffAt_chernTheta {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {s : Π y : M, TangentSpace (𝓡 (2 * r)) y}
    {e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y} (i : Fin (2 * r))
    (hs : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (s y)) U)
    (he : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (e i y)) x) :
    ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod
        𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ) y
        (chernTheta s e i y)) x := by
  have : IsManifold (𝓡 (2 * r)) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 (2 * r)) ∞ M)
  rw [contMDiffAt_continuousAlternatingMap_bundle]
  refine ⟨contMDiffAt_id, contMDiffAt_continuousAlternatingMap_apply.2 fun v ↦ ?_⟩
  let tr := trivializationAt (EuclideanSpace ℝ (Fin (2 * r))) (TangentSpace (𝓡 (2 * r))) x
  have htr : x ∈ tr.baseSet :=
    mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin (2 * r))) (TangentSpace (𝓡 (2 * r))) x
  have hcov : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk'
        (EuclideanSpace ℝ (Fin (2 * r)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * r)))
        (E := fun y : M ↦
          (TangentSpace (𝓡 (2 * r)) y →L[ℝ] TangentSpace (𝓡 (2 * r)) y)) y
        ((leviCivitaConnection (𝓡 (2 * r)) M) s y)) x :=
    (contMDiffOn_leviCivitaConnection (I := 𝓡 (2 * r)) (M := M) (n := ∞) (m := ∞) (k := ∞)
      hU (by simp) (by simp) (by simpa using hs)).contMDiffAt (hU.mem_nhds hx)
  have hdir : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (tr.symmL ℝ y (v 0))) x :=
    (tr.contMDiffAt_symmL htr).clm_bundle_apply (by
      rw [contMDiffAt_section_iff]
      simpa using (contMDiffAt_const (I := 𝓡 (2 * r)) (c := v 0) (n := ∞) (x := x)))
  have hinner : ContMDiffAt (𝓡 (2 * r)) 𝓘(ℝ) ∞
      (fun y ↦ ⟪(leviCivitaConnection (𝓡 (2 * r)) M) s y (tr.symmL ℝ y (v 0)),
        e i y⟫_ℝ) x :=
    (hcov.clm_bundle_apply hdir).inner_bundle (IB := 𝓡 (2 * r))
      (F := EuclideanSpace ℝ (Fin (2 * r))) (E := fun y : M ↦ TangentSpace (𝓡 (2 * r)) y)
      (b := fun y : M ↦ y)
      (h := (inferInstance : IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞
        (EuclideanSpace ℝ (Fin (2 * r))) (fun y : M ↦ TangentSpace (𝓡 (2 * r)) y))) he
  refine hinner.congr_of_eventuallyEq ?_
  filter_upwards [tr.open_baseSet.mem_nhds htr] with y hy
  simp [ContinuousAlternatingMap.inCoordinates, chernTheta_apply, tr]

/-- `chernOmega e i j` is `C^∞` at `x` whenever `e i` and `e j` are `C^∞` at `x`. -/
theorem contMDiffAt_chernOmega {x : M}
    {e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y} (i j : Fin (2 * r))
    (hei : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (e i y)) x)
    (hej : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (e j y)) x) :
    ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod
        𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 2]→L[ℝ] ℝ) y
        (chernOmega e i j y)) x := by
  have : IsManifold (𝓡 (2 * r)) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 (2 * r)) ∞ M)
  rw [contMDiffAt_continuousAlternatingMap_bundle]
  refine ⟨contMDiffAt_id, contMDiffAt_continuousAlternatingMap_apply.2 fun v ↦ ?_⟩
  let tr := trivializationAt (EuclideanSpace ℝ (Fin (2 * r))) (TangentSpace (𝓡 (2 * r))) x
  have htr : x ∈ tr.baseSet :=
    mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin (2 * r))) (TangentSpace (𝓡 (2 * r))) x
  have hdir (w : EuclideanSpace ℝ (Fin (2 * r))) :
      ContMDiffAt (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
        (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (tr.symmL ℝ y w)) x :=
    (tr.contMDiffAt_symmL htr).clm_bundle_apply (by
      rw [contMDiffAt_section_iff]
      simpa using (contMDiffAt_const (I := 𝓡 (2 * r)) (c := w) (n := ∞) (x := x)))
  let _ : NormedAddCommGroup
      (EuclideanSpace ℝ (Fin (2 * r)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * r))) := inferInstance
  let _ : NormedSpace ℝ
      (EuclideanSpace ℝ (Fin (2 * r)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * r))) := inferInstance
  let _ : ∀ y : M, NormedAddCommGroup
      (TangentSpace (𝓡 (2 * r)) y →L[ℝ] TangentSpace (𝓡 (2 * r)) y) :=
    fun _ ↦ inferInstance
  let _ : ∀ y : M, NormedSpace ℝ
      (TangentSpace (𝓡 (2 * r)) y →L[ℝ] TangentSpace (𝓡 (2 * r)) y) :=
    fun _ ↦ inferInstance
  let _ : ∀ y : M, NormedAddCommGroup
      (TangentSpace (𝓡 (2 * r)) y →L[ℝ] TangentSpace (𝓡 (2 * r)) y →L[ℝ]
        TangentSpace (𝓡 (2 * r)) y) := fun _ ↦ inferInstance
  let _ : ∀ y : M, NormedSpace ℝ
      (TangentSpace (𝓡 (2 * r)) y →L[ℝ] TangentSpace (𝓡 (2 * r)) y →L[ℝ]
        TangentSpace (𝓡 (2 * r)) y) := fun _ ↦ inferInstance
  let _ : ∀ y : M, AddCommMonoid
      (TangentSpace (𝓡 (2 * r)) y →L[ℝ] TangentSpace (𝓡 (2 * r)) y →L[ℝ]
        TangentSpace (𝓡 (2 * r)) y) :=
    fun y ↦ (inferInstance : NormedAddCommGroup
      (TangentSpace (𝓡 (2 * r)) y →L[ℝ] TangentSpace (𝓡 (2 * r)) y →L[ℝ]
        TangentSpace (𝓡 (2 * r)) y)).toAddCommMonoid
  have hR : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y
        ((leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor y
          (tr.symmL ℝ y (v 0)) (tr.symmL ℝ y (v 1)) (e j y))) x := by
    simpa only [curvatureTensorCLM_apply] using
      (((contMDiff_curvatureTensorCLM (I := 𝓡 (2 * r)) (F := EuclideanSpace ℝ (Fin (2 * r)))
        (V := fun y : M ↦ TangentSpace (𝓡 (2 * r)) y)
        (leviCivitaConnection (𝓡 (2 * r)) M) x).clm_bundle_apply
          (hdir (v 0))).clm_bundle_apply (hdir (v 1))).clm_bundle_apply hej
  have hinner : ContMDiffAt (𝓡 (2 * r)) 𝓘(ℝ) ∞
      (fun y ↦ ⟪(leviCivitaConnection (𝓡 (2 * r)) M).curvatureTensor y
        (tr.symmL ℝ y (v 0)) (tr.symmL ℝ y (v 1)) (e j y), e i y⟫_ℝ) x :=
    hR.inner_bundle (IB := 𝓡 (2 * r)) (F := EuclideanSpace ℝ (Fin (2 * r)))
      (E := fun y : M ↦ TangentSpace (𝓡 (2 * r)) y) (b := fun y : M ↦ y)
      (h := (inferInstance : IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞
        (EuclideanSpace ℝ (Fin (2 * r))) (fun y : M ↦ TangentSpace (𝓡 (2 * r)) y))) hei
  refine hinner.congr_of_eventuallyEq ?_
  filter_upwards [tr.open_baseSet.mem_nhds htr] with y hy
  simp [ContinuousAlternatingMap.inCoordinates, chernOmega_apply, tr]

/-- `chernPhiFrame` is `C^∞` at `x ∈ U` whenever `s` is `C^∞` on open `U` and `e` at `x`. -/
theorem contMDiffAt_chernPhiFrame (hr : 1 ≤ r) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {s : Π y : M, TangentSpace (𝓡 (2 * r)) y}
    {e : Fin (2 * r) → Π y : M, TangentSpace (𝓡 (2 * r)) y} (k : Fin r)
    (hs : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (s y)) U)
    (he : ∀ i, ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (e i y)) x) :
    ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod
        𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk'
        ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) y
        (chernPhiFrame hr s e k y)) x := by
  have hterm (σ : Equiv.Perm (Fin (2 * r))) :
      ContMDiffAt (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod
          𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk'
          ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) y
          ((Equiv.Perm.sign σ : ℝ) •
            (chernU s e (σ ⟨0, by omega⟩) y •
              castForm (by have := k.isLt; omega : 2 * (r - 1 - k.val) + 1 + 2 * k.val = 2 * r - 1)
                ((wedgeOneList (2 * (r - 1 - k.val) + 1)
                    (fun j ↦ chernTheta s e (σ ⟨j.val + 1, by have := j.isLt; omega⟩))).wedge
                  (wedgeTwoList k.val (fun c ↦
                    chernOmega e
                      (σ ⟨2 * (r - 1 - k.val) + 1 + 1 + 2 * c.val, by have := c.isLt; omega⟩)
                      (σ ⟨2 * (r - 1 - k.val) + 1 + 1 + 2 * c.val + 1,
                        by have := c.isLt; omega⟩)))) y))) x := by
    have hu := contMDiffAt_chernU (σ ⟨0, by omega⟩) (hs.contMDiffAt (hU.mem_nhds hx)) (he _)
    have hw1 := contMDiffAt_wedgeOneList (2 * (r - 1 - k.val) + 1)
      (fun j ↦ chernTheta s e (σ ⟨j.val + 1, by have := j.isLt; omega⟩))
      (fun j ↦ contMDiffAt_chernTheta hU hx _ hs (he _))
    have hw2 := contMDiffAt_wedgeTwoList k.val
      (fun c ↦ chernOmega e
        (σ ⟨2 * (r - 1 - k.val) + 1 + 1 + 2 * c.val, by have := c.isLt; omega⟩)
        (σ ⟨2 * (r - 1 - k.val) + 1 + 1 + 2 * c.val + 1, by have := c.isLt; omega⟩))
      (fun c ↦ contMDiffAt_chernOmega _ _ (he _) (he _))
    have hwedge : ContMDiffAt (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod
          𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r)))
            [⋀^Fin (2 * (r - 1 - k.val) + 1 + 2 * k.val)]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk'
          ((EuclideanSpace ℝ (Fin (2 * r)))
            [⋀^Fin (2 * (r - 1 - k.val) + 1 + 2 * k.val)]→L[ℝ] ℝ) y
          (((wedgeOneList (2 * (r - 1 - k.val) + 1)
              (fun j ↦ chernTheta s e (σ ⟨j.val + 1, by have := j.isLt; omega⟩))).wedge
            (wedgeTwoList k.val (fun c ↦
              chernOmega e
                (σ ⟨2 * (r - 1 - k.val) + 1 + 1 + 2 * c.val, by have := c.isLt; omega⟩)
                (σ ⟨2 * (r - 1 - k.val) + 1 + 1 + 2 * c.val + 1,
                  by have := c.isLt; omega⟩)))) y)) x := by
      simpa only [RoughForm.wedge_def] using
        hw1.wedgeWith_form (ContinuousLinearMap.mul ℝ ℝ) hw2
    have hcast := contMDiffAt_castForm
      (by have := k.isLt; omega : 2 * (r - 1 - k.val) + 1 + 2 * k.val = 2 * r - 1) hwedge
    exact (contMDiffAt_const.smul_section (hu.smul_section hcast))
  simpa only [chernPhiFrame_def, Finset.sum_apply, Pi.smul_apply] using
    ContMDiffAt.sum_section (s := Finset.univ) fun σ _ ↦ hterm σ

/-- Locally near `x`, `chernPhi` agrees with `chernPhiFrame` in a normal orthonormal frame. -/
theorem chernPhi_eventuallyEq_normalFrame
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r) (x : M)
    (s : Π y : M, TangentSpace (𝓡 (2 * r)) y)
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) x))
    (hb : b.toBasis.orientation = Manifold.Orientation.orientationAt o x)
    {R : ℝ} (hN : IsNormalDomain (𝓡 (2 * r)) M x (ball 0 R)) (k : Fin r) :
    ∀ᶠ y in 𝓝 x, chernPhi o hr s k y =
      chernPhiFrame hr s (normalOrthonormalFrame (𝓡 (2 * r)) M x (ball 0 R) b) k y := by
  have hR : 0 < R := by
    obtain ⟨v, hv, _⟩ := hN.self_mem_image
    exact lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hv)
  filter_upwards [hN.image_mem_nhds] with y hy
  let e := normalOrthonormalFrame (𝓡 (2 * r)) M x (ball 0 R) b
  let b_y := ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt hy).toOrthonormalBasis
    (by
      convert hN.orthonormal_normalOrthonormalFrame b hy using 1
      funext i
      exact (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe hy i)
  have hby_orient : b_y.toBasis.orientation = Manifold.Orientation.orientationAt o y := by
    rw [Module.Basis.toBasis_toOrthonormalBasis]
    exact orientation_normalOrthonormalFrame o hR hN b hb hy
  have hby_eq : ∀ i, e i y = b_y i := fun i ↦ by
    rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]
    exact ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe hy i).symm
  exact chernPhi_eq_chernPhiFrame_at o hr s e k y b_y hby_orient hby_eq

/-- `chernPhi o hr s k` is `C^∞` at `x ∈ U` when `s` is `C^∞` on open `U`. -/
theorem contMDiffAt_chernPhi
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {s : Π y : M, TangentSpace (𝓡 (2 * r)) y} (k : Fin r)
    (hs : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (s y)) U) :
    ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod
        𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk'
        ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) y
        (chernPhi o hr s k y)) x := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_orientation o hr x
  obtain ⟨R, _, hN⟩ := exists_isNormalDomain_ball (I := 𝓡 (2 * r)) x
  have hframe := contMDiffAt_chernPhiFrame hr hU hx k hs fun i ↦
    (hN.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt hN.image_mem_nhds
  refine hframe.congr_of_eventuallyEq ?_
  filter_upwards [chernPhi_eventuallyEq_normalFrame o hr x s b hb hN k] with y hy
  simp only [hy]

/-- `chernTransgressionForm o hr s` is `C^∞` at `x ∈ U` when `s` is `C^∞` on open `U`. -/
theorem contMDiffAt_chernTransgressionForm
    (o : Manifold.Orientation (𝓡 (2 * r)) M (Fin (2 * r))) (hr : 1 ≤ r)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {s : Π y : M, TangentSpace (𝓡 (2 * r)) y}
    (hs : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (s y)) U) :
    ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod
        𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk'
        ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) y
        (chernTransgressionForm o hr s y)) x := by
  have hterm (k : Fin r) : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod
        𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk'
        ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin (2 * r - 1)]→L[ℝ] ℝ) y
        (chernCoeff r k • chernPhi o hr s k y)) x :=
    contMDiffAt_const.smul_section (contMDiffAt_chernPhi o hr hU hx k hs)
  simpa only [chernTransgressionForm_def, Finset.sum_apply, Pi.smul_apply] using
    ContMDiffAt.sum_section (s := Finset.univ) fun k _ ↦ hterm k

end ChernSmoothness

/-! ### Section 3: Structure Equations at the Center of a Normal Orthonormal Frame -/

section NormalFrameEquations

variable {r : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M] [T2Space M]
  [IsManifold (𝓡 (2 * r)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
  [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
    (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]

/-- Cartan's second structure equation in a normal orthonormal frame `e`:
`Ω_{i j} = d ω_{i j} + ∑ m, ω_{i m} ∧ ω_{m j}` on `V = exp_p '' ball 0 R`. -/
theorem chernOmega_eq_cartan_on_normalBall {p : M} {R : ℝ}
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (ball 0 R)) (i j : Fin (2 * r)) {y : M}
    (hy : y ∈ riemannianExp (𝓡 (2 * r)) M p '' ball 0 R) :
    let e := normalOrthonormalFrame (𝓡 (2 * r)) M p (ball 0 R) b
    let conn := fun a c ↦ chernTheta (e c) e a
    chernOmega e i j y =
      mextDeriv (conn i j) y + ∑ m : Fin (2 * r), ((conn i m).wedge (conn m j)) y := by
  intro e conn
  set V := riemannianExp (𝓡 (2 * r)) M p '' ball 0 R
  have hV : IsOpen V := hN.isOpen_image
  let cov := leviCivitaConnection (𝓡 (2 * r)) M
  let hsInf := hN.isLocalFrameOn_normalOrthonormalFrame b
  let hs2 : IsLocalFrameOn (𝓡 (2 * r)) (EuclideanSpace ℝ (Fin (2 * r))) 2 e V :=
    ⟨hsInf.linearIndependent, hsInf.generating, fun a ↦ (hsInf.contMDiffOn a).of_le (by simp)⟩
  have _ : ContMDiffCovariantDerivativeOn (EuclideanSpace ℝ (Fin (2 * r))) 1 cov.toFun V :=
    contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞) hV (by simp) (by simp)
  have hconn (a c : Fin (2 * r)) : ∀ z ∈ V, hs2.connectionForm cov c a z = conn a c z := by
    intro z hz
    ext w
    rw [hs2.connectionForm_apply,
      hs2.coeff_eq_inner hz (hN.orthonormal_normalOrthonormalFrame b hz),
      chernTheta_apply, real_inner_comm]
  have hconn_ev (a c : Fin (2 * r)) :
      ∀ᶠ z in 𝓝 y, hs2.connectionForm cov c a z = conn a c z := by
    filter_upwards [hV.mem_nhds hy] with z hz
    exact hconn a c z hz
  ext v
  let b_y := ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt hy).toOrthonormalBasis
    (by
      convert hN.orthonormal_normalOrthonormalFrame b hy using 1
      funext a
      exact (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe hy a)
  have hby (a : Fin (2 * r)) : b_y a = e a y := by
    rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]
    exact (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe hy a
  let X : Π z : M, TangentSpace (𝓡 (2 * r)) z := fun z ↦ ∑ a, ⟪e a y, v 0⟫_ℝ • e a z
  let Y : Π z : M, TangentSpace (𝓡 (2 * r)) z := fun z ↦ ∑ a, ⟪e a y, v 1⟫_ℝ • e a z
  have hXy : X y = v 0 := by
    simp only [X, ← hby]
    exact b_y.sum_repr' (v 0)
  have hYy : Y y = v 1 := by
    simp only [Y, ← hby]
    exact b_y.sum_repr' (v 1)
  have hX : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun z ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) z (X z)) V :=
    ContMDiffOn.sum_section (s := Finset.univ) fun a _ ↦
      contMDiffOn_const.smul_section (hN.contMDiffOn_normalOrthonormalFrame b a)
  have hY : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun z ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) z (Y z)) V :=
    ContMDiffOn.sum_section (s := Finset.univ) fun a _ ↦
      contMDiffOn_const.smul_section (hN.contMDiffOn_normalOrthonormalFrame b a)
  have hcurv := cov.curvatureTensor_apply_of_contMDiffOn y hV hy hX hY
    (hN.contMDiffOn_normalOrthonormalFrame b j)
  have hcartan := hs2.coeff_curvatureOperator_eq_mextDeriv_add_wedge cov le_rfl hV hy
    (hX.of_le (by simp)) (hY.of_le (by simp)) j i
  have hv_eq : ![X y, Y y] = v := by
    ext k; fin_cases k <;> simp [hXy, hYy]
  rw [hv_eq] at hcartan
  have hlhs : chernOmega e i j y v = hs2.coeff i y (cov.curvatureOperator X Y (e j) y) := by
    rw [hs2.coeff_eq_inner hy (hN.orthonormal_normalOrthonormalFrame b hy), ← hcurv, hXy, hYy,
      chernOmega_apply, real_inner_comm]
  rw [hlhs, hcartan, mextDeriv_congr_of_eventuallyEq (hconn_ev i j)]
  simp only [add_apply, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [RoughForm.wedge_apply, RoughForm.wedge_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hconn i m y hy, hconn m j y hy]

/-- At the center `p` of a normal orthonormal frame `e`, `d Ω_{i j}(p) = 0`. -/
theorem mextDeriv_chernOmega_center {p : M} {R : ℝ}
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (ball 0 R)) (i j : Fin (2 * r)) :
    mextDeriv (chernOmega (normalOrthonormalFrame (𝓡 (2 * r)) M p (ball 0 R) b) i j) p = 0 := by
  let e := normalOrthonormalFrame (𝓡 (2 * r)) M p (ball 0 R) b
  let conn := fun a c ↦ chernTheta (e c) e a
  set V := riemannianExp (𝓡 (2 * r)) M p '' ball 0 R
  have hV : IsOpen V := hN.isOpen_image
  have hp : p ∈ V := hN.self_mem_image
  have hconn_smooth (a c : Fin (2 * r)) :
      ContMDiffOn (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod
          𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ) y
          (conn a c y)) V := fun y hy ↦
    (contMDiffAt_chernTheta hV hy a (hN.contMDiffOn_normalOrthonormalFrame b c)
      ((hN.contMDiffOn_normalOrthonormalFrame b a).contMDiffAt
        (hV.mem_nhds hy))).contMDiffWithinAt
  have hconn_zero (a c : Fin (2 * r)) : conn a c p = 0 := by
    ext v
    simp [conn, e, chernTheta_apply, hN.leviCivitaConnection_normalOrthonormalFrame_self b c]
  have hev : ∀ᶠ y in 𝓝 p,
      chernOmega e i j y =
        (mextDeriv (conn i j) + ∑ m : Fin (2 * r), (conn i m).wedge (conn m j)) y := by
    filter_upwards [hV.mem_nhds hp] with y hy
    simpa [Pi.add_apply, Finset.sum_apply] using chernOmega_eq_cartan_on_normalBall b hN i j hy
  rw [mextDeriv_congr_of_eventuallyEq hev]
  have hwedge_smooth (m : Fin (2 * r)) : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 2]→L[ℝ] ℝ) y
        (((conn i m).wedge (conn m j)) y)) p := by
    simpa only [RoughForm.wedge_def] using
      ((hconn_smooth i m).contMDiffAt (hV.mem_nhds hp)).wedgeWith_form
        (ContinuousLinearMap.mul ℝ ℝ) ((hconn_smooth m j).contMDiffAt (hV.mem_nhds hp))
  have hdconn_smooth : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 2]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 2]→L[ℝ] ℝ) y
        (mextDeriv (conn i j) y)) p := by
    have hdiff : ContMDiffAt (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod
          𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 2]→L[ℝ] ℝ) y
          (chernOmega e i j y - ∑ m : Fin (2 * r), ((conn i m).wedge (conn m j)) y)) p := by
      refine (contMDiffAt_chernOmega i j
        ((hN.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt (hV.mem_nhds hp))
        ((hN.contMDiffOn_normalOrthonormalFrame b j).contMDiffAt (hV.mem_nhds hp))).sub_section ?_
      exact ContMDiffAt.sum_section (s := Finset.univ) fun m _ ↦ hwedge_smooth m
    refine (hdiff.of_le (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hp] with y hy
    have hcart := chernOmega_eq_cartan_on_normalBall b hN i j hy
    have hsub : mextDeriv (conn i j) y =
        chernOmega e i j y - ∑ m : Fin (2 * r), ((conn i m).wedge (conn m j)) y :=
      eq_sub_of_add_eq hcart.symm
    exact congrArg (TotalSpace.mk' _ y) hsub
  have hsum_smooth : ∀ m : Fin (2 * r), ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 2]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 2]→L[ℝ] ℝ) y
        (((conn i m).wedge (conn m j)) y)) p := fun m ↦
    (hwedge_smooth m).of_le (by simp)
  have hsum_tot : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 2]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 2]→L[ℝ] ℝ) y
        ((∑ m : Fin (2 * r), (conn i m).wedge (conn m j)) y)) p := by
    simpa only [Finset.sum_apply] using
      ContMDiffAt.sum_section (s := Finset.univ) fun m _ ↦ hsum_smooth m
  have hsum_diff : DifferentiableWithinAt ℝ
      ((∑ m : Fin (2 * r), (conn i m).wedge (conn m j)).inChartAt p) (range (𝓡 (2 * r)))
      (extChartAt (𝓡 (2 * r)) p p) :=
    ((∑ m : Fin (2 * r), (conn i m).wedge (conn m j)
      ).contDiffWithinAt_range_inChartAt_of_contMDiffAt hsum_tot).differentiableWithinAt
      one_ne_zero
  have hdconn_diff : DifferentiableWithinAt ℝ
      ((mextDeriv (conn i j)).inChartAt p) (range (𝓡 (2 * r))) (extChartAt (𝓡 (2 * r)) p p) :=
    ((mextDeriv (conn i j)).contDiffWithinAt_range_inChartAt_of_contMDiffAt
      hdconn_smooth).differentiableWithinAt one_ne_zero
  rw [mextDeriv_add hdconn_diff hsum_diff,
    mextDeriv_mextDeriv_at hV hp (conn i j) ((hconn_smooth i j).of_le (by simp)), zero_add,
    mextDeriv_sum_at Finset.univ _ p fun m _ ↦ hsum_smooth m]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  ext v
  rw [mextDeriv_wedge
    (((hconn_smooth i m).contMDiffAt (hV.mem_nhds hp)).mdifferentiableAt (by simp))
    (((hconn_smooth m j).contMDiffAt (hV.mem_nhds hp)).mdifferentiableAt (by simp))]
  simp [RoughForm.wedge_def, RoughForm.wedgeWith_apply', hconn_zero]

omit [T2Space M] in
/-- On `V ∩ U`, `θ_i = du_i + ∑ j, u_j • ω_{i j}`. -/
theorem chernTheta_eq_du_add_sum {p : M} {R : ℝ} {U : Set M} (hU : IsOpen U)
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (ball 0 R))
    {s : Π y : M, TangentSpace (𝓡 (2 * r)) y}
    (hs : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (s y)) U)
    (i : Fin (2 * r)) {y : M}
    (hy : y ∈ riemannianExp (𝓡 (2 * r)) M p '' ball 0 R ∩ U) :
    let e := normalOrthonormalFrame (𝓡 (2 * r)) M p (ball 0 R) b
    let conn := fun a c ↦ chernTheta (e c) e a
    chernTheta s e i y =
      mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (chernU s e i)) y +
        ∑ j : Fin (2 * r), chernU s e j y • conn i j y := by
  intro e conn
  set V := riemannianExp (𝓡 (2 * r)) M p '' ball 0 R
  have hVU : IsOpen (V ∩ U) := hN.isOpen_image.inter hU
  let cov := leviCivitaConnection (𝓡 (2 * r)) M
  have he_diff (j : Fin (2 * r)) : MDiffAt (T% (e j)) y :=
    ((hN.contMDiffOn_normalOrthonormalFrame b j).contMDiffAt
      (hN.isOpen_image.mem_nhds hy.1)).mdifferentiableAt (by simp)
  have hu_diff (j : Fin (2 * r)) : MDiffAt (chernU s e j) y :=
    (contMDiffAt_chernU j (hs.contMDiffAt (hU.mem_nhds hy.2))
      ((hN.contMDiffOn_normalOrthonormalFrame b j).contMDiffAt
        (hN.isOpen_image.mem_nhds hy.1))).mdifferentiableAt (by simp)
  have hs_diff : MDiffAt (T% s) y :=
    (hs.contMDiffAt (hU.mem_nhds hy.2)).mdifferentiableAt (by simp)
  have hsum_diff : MDiffAt (T% (∑ j : Fin (2 * r), chernU s e j • e j)) y := by
    have hsm : MDiffAt (fun z ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) z
        (∑ j : Fin (2 * r), chernU s e j z • e j z)) y :=
      MDifferentiableAt.sum_section fun j _ ↦ (hu_diff j).smul_section (he_diff j)
    refine hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Finset.sum_apply]
    rfl
  have hs_exp : ∀ᶠ z in 𝓝 y, s z = (∑ j : Fin (2 * r), chernU s e j • e j) z := by
    filter_upwards [hVU.mem_nhds hy] with z hz
    let b_z := ((hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt hz.1).toOrthonormalBasis
      (by
        convert hN.orthonormal_normalOrthonormalFrame b hz.1 using 1
        funext j
        exact (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe hz.1 j)
    have hbz (j : Fin (2 * r)) : b_z j = e j z := by
      rw [← OrthonormalBasis.coe_toBasis, Module.Basis.toBasis_toOrthonormalBasis]
      exact (hN.isLocalFrameOn_normalOrthonormalFrame b).toBasisAt_coe hz.1 j
    have hrepr := (b_z.sum_repr' (s z)).symm
    simp only [Finset.sum_apply]
    refine hrepr.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    change ⟪b_z j, s z⟫_ℝ • b_z j = chernU s e j z • e j z
    rw [chernU_apply, hbz, real_inner_comm]
  have hcov_eq : cov s y = ∑ j : Fin (2 * r), cov (chernU s e j • e j) y := by
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs_diff hsum_diff Filter.univ_mem
      hs_exp]
    exact cov.isCovariantDerivativeOnUniv.sum (fun j _ ↦ (hu_diff j).smul_section (he_diff j))
      (mem_univ y)
  ext v
  rw [chernTheta_apply, hcov_eq]
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, sum_inner, conn, chernTheta_apply]
  have hon := orthonormal_iff_ite.mp (hN.orthonormal_normalOrthonormalFrame b hy.1)
  have hterm (j : Fin (2 * r)) :
      ⟪cov (chernU s e j • e j) y (v 0), e i y⟫_ℝ =
        chernU s e j y * ⟪cov (e j) y (v 0), e i y⟫_ℝ +
          (if j = i then mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (chernU s e i)) y v
            else 0) := by
    rw [cov.isCovariantDerivativeOnUniv.leibniz_apply (he_diff j) (hu_diff j) (v 0),
      inner_add_left, real_inner_smul_left, real_inner_smul_left, hon j i]
    congr 1
    split_ifs with hji
    · subst hji
      rw [mul_one, mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    · rw [mul_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [add_comm]

/-- At the center `p` with `b 0 = s p`, `d θ_i(p) = -Ω_{0 i}(p)`. -/
theorem mextDeriv_chernTheta_center {hr : 1 ≤ r} {p : M} {R : ℝ} {U : Set M}
    (hU : IsOpen U) (hpU : p ∈ U)
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (ball 0 R))
    {s : Π y : M, TangentSpace (𝓡 (2 * r)) y}
    (hs : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (s y)) U)
    (hb0 : b ⟨0, by omega⟩ = s p) (i : Fin (2 * r)) :
    let e := normalOrthonormalFrame (𝓡 (2 * r)) M p (ball 0 R) b
    mextDeriv (chernTheta s e i) p = -chernOmega e ⟨0, by omega⟩ i p := by
  intro e
  let conn := fun a c ↦ chernTheta (e c) e a
  set V := riemannianExp (𝓡 (2 * r)) M p '' ball 0 R
  have hV : IsOpen V := hN.isOpen_image
  have hVU : IsOpen (V ∩ U) := hV.inter hU
  have hpVU : p ∈ V ∩ U := ⟨hN.self_mem_image, hpU⟩
  have hconn_zero (a c : Fin (2 * r)) : conn a c p = 0 := by
    ext v
    simp [conn, e, chernTheta_apply, hN.leviCivitaConnection_normalOrthonormalFrame_self b c]
  have hu_at (j : Fin (2 * r)) :
      chernU s e j p = if j = ⟨0, by omega⟩ then 1 else 0 := by
    simp only [chernU_apply, e, hN.normalOrthonormalFrame_self, ← hb0]
    rw [orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : j = ⟨0, by omega⟩ <;> simp [h, eq_comm]
  have hu_smooth (j : Fin (2 * r)) :
      ContMDiffOn (𝓡 (2 * r)) 𝓘(ℝ) ∞ (chernU s e j) (V ∩ U) := fun y hy ↦
    (contMDiffAt_chernU j (hs.contMDiffAt (hU.mem_nhds hy.2))
      ((hN.contMDiffOn_normalOrthonormalFrame b j).contMDiffAt
        (hV.mem_nhds hy.1))).contMDiffWithinAt
  have hconn_smooth (a c : Fin (2 * r)) :
      ContMDiffOn (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod
          𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ) y
          (conn a c y)) V := fun y hy ↦
    (contMDiffAt_chernTheta hV hy a (hN.contMDiffOn_normalOrthonormalFrame b c)
      ((hN.contMDiffOn_normalOrthonormalFrame b a).contMDiffAt
        (hV.mem_nhds hy))).contMDiffWithinAt
  let sumForm : RoughForm (𝓡 (2 * r)) M ℝ 1 :=
    ∑ j : Fin (2 * r), (fun z ↦ chernU s e j z • conn i j z : RoughForm (𝓡 (2 * r)) M ℝ 1)
  have hev : ∀ᶠ y in 𝓝 p,
      chernTheta s e i y =
        (mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (chernU s e i)) + sumForm) y := by
    filter_upwards [hVU.mem_nhds hpVU] with y hy
    simpa [sumForm, Pi.add_apply, Finset.sum_apply] using chernTheta_eq_du_add_sum hU b hN hs i hy
  have hdu_smooth : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ) y
        (mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (chernU s e i)) y)) p := by
    have hdiff : ContMDiffAt (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod
          𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ) y
          (chernTheta s e i y - ∑ j : Fin (2 * r), chernU s e j y • conn i j y)) p := by
      refine (contMDiffAt_chernTheta hU hpU i hs
        ((hN.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt
          (hV.mem_nhds hpVU.1))).sub_section ?_
      exact ContMDiffAt.sum_section (s := Finset.univ) fun j _ ↦
        ((hu_smooth j).contMDiffAt (hVU.mem_nhds hpVU)).smul_section
          ((hconn_smooth i j).contMDiffAt (hV.mem_nhds hpVU.1))
    refine (hdiff.of_le (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hVU.mem_nhds hpVU] with y hy
    have hth := chernTheta_eq_du_add_sum hU b hN hs i hy
    exact congrArg (TotalSpace.mk' _ y) (eq_sub_of_add_eq hth.symm)
  have hterm_smooth (j : Fin (2 * r)) : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ) y
        (chernU s e j y • conn i j y)) p :=
    (((hu_smooth j).contMDiffAt (hVU.mem_nhds hpVU)).smul_section
      ((hconn_smooth i j).contMDiffAt (hV.mem_nhds hpVU.1))).of_le (by simp)
  have hsum_tot : ContMDiffAt (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 1]→L[ℝ] ℝ) y
        (sumForm y)) p := by
    simpa only [sumForm, Finset.sum_apply] using
      ContMDiffAt.sum_section (s := Finset.univ) fun j _ ↦ hterm_smooth j
  have hof_smooth : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 0]→L[ℝ] ℝ)) 2
      (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 0]→L[ℝ] ℝ) y
        (RoughForm.ofFunction (𝓡 (2 * r)) (chernU s e i) y)) (V ∩ U) := fun y hy ↦ by
    have hcont : ContMDiffAt (𝓡 (2 * r))
        ((𝓡 (2 * r)).prod
          𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 0]→L[ℝ] ℝ)) 2
        (fun z ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * r))) [⋀^Fin 0]→L[ℝ] ℝ) z
          (RoughForm.ofFunction (𝓡 (2 * r)) (chernU s e i) z)) y := by
      rw [contMDiffAt_continuousAlternatingMap_bundle]
      refine ⟨contMDiffAt_id, contMDiffAt_continuousAlternatingMap_apply.2 fun _ ↦ ?_⟩
      exact (((hu_smooth i).contMDiffAt (hVU.mem_nhds hy)).of_le (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by
          simp [ContinuousAlternatingMap.inCoordinates, RoughForm.ofFunction_apply])
    exact hcont.contMDiffWithinAt
  have hdu_diff : DifferentiableWithinAt ℝ
      ((mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (chernU s e i))).inChartAt p)
      (range (𝓡 (2 * r))) (extChartAt (𝓡 (2 * r)) p p) :=
    ((mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (chernU s e i))
      ).contDiffWithinAt_range_inChartAt_of_contMDiffAt hdu_smooth).differentiableWithinAt
      one_ne_zero
  have hsum_diff : DifferentiableWithinAt ℝ
      (sumForm.inChartAt p) (range (𝓡 (2 * r))) (extChartAt (𝓡 (2 * r)) p p) :=
    (sumForm.contDiffWithinAt_range_inChartAt_of_contMDiffAt hsum_tot).differentiableWithinAt
      one_ne_zero
  rw [mextDeriv_congr_of_eventuallyEq hev, mextDeriv_add hdu_diff hsum_diff,
    mextDeriv_mextDeriv_at hVU hpVU _ hof_smooth, zero_add,
    mextDeriv_sum_at Finset.univ _ p fun j _ ↦ hterm_smooth j]
  ext v
  simp only [sum_apply, neg_apply]
  have hterm_val (j : Fin (2 * r)) :
      mextDeriv (fun z ↦ chernU s e j z • conn i j z) p v =
        if j = ⟨0, by omega⟩ then chernOmega e i ⟨0, by omega⟩ p v else 0 := by
    rw [mextDeriv_fun_smul
      (((hu_smooth j).contMDiffAt (hVU.mem_nhds hpVU)).mdifferentiableAt (by simp))
      (((hconn_smooth i j).contMDiffAt (hV.mem_nhds hpVU.1)).mdifferentiableAt (by simp))]
    have hw0 : ((mextDeriv (RoughForm.ofFunction (𝓡 (2 * r)) (chernU s e j))).wedge (conn i j)) p
        (v ∘ Fin.cast (by omega : 0 + 1 + 1 = 1 + 1)) = 0 := by
      simp [RoughForm.wedge_def, RoughForm.wedgeWith_apply', hconn_zero]
    rw [hw0, zero_add, hu_at j]
    split_ifs with hj
    · subst hj
      rw [one_mul]
      have hcart := chernOmega_eq_cartan_on_normalBall b hN i ⟨0, by omega⟩ hpVU.1
      dsimp only at hcart
      have hsum0 : (∑ m : Fin (2 * r), ((conn i m).wedge (conn m ⟨0, by omega⟩)) p) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        ext w; simp [RoughForm.wedge_def, RoughForm.wedgeWith_apply', hconn_zero]
      rw [hsum0, add_zero] at hcart
      exact (congrArg (fun f ↦ f v) hcart).symm
    · simp
  simp_rw [hterm_val]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [chernOmega_swap]

/-- At the center `p` with `b 0 = s p` and `‖s‖ = 1` on `U`, `θ_0(p) = 0`. -/
theorem chernTheta_zero_center {hr : 1 ≤ r} {p : M} {R : ℝ} {U : Set M}
    (hU : IsOpen U) (hpU : p ∈ U)
    (b : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace (𝓡 (2 * r)) p))
    (hN : IsNormalDomain (𝓡 (2 * r)) M p (ball 0 R))
    {s : Π y : M, TangentSpace (𝓡 (2 * r)) y}
    (hs : ContMDiffOn (𝓡 (2 * r))
      ((𝓡 (2 * r)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * r)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * r))) y (s y)) U)
    (hunit : ∀ y ∈ U, ‖s y‖ = 1) (hb0 : b ⟨0, by omega⟩ = s p) :
    chernTheta s (normalOrthonormalFrame (𝓡 (2 * r)) M p (ball 0 R) b)
      ⟨0, by omega⟩ p = 0 := by
  classical
  ext v
  rw [chernTheta_apply, hN.normalOrthonormalFrame_self, hb0]
  simp only [FunLike.coe_zero, Pi.zero_apply]
  have hs_diff : MDiffAt (T% s) p :=
    (hs.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp)
  let X : Π y : M, TangentSpace (𝓡 (2 * r)) y := fun y ↦
    if h : y = p then h ▸ v 0 else 0
  have hXp : X p = v 0 := by simp [X]
  have hmc := (isMetricCompatible_leviCivitaConnection (I := 𝓡 (2 * r)) (M := M)
    ).mvfderiv_inner_eq X hs_diff hs_diff
  dsimp only at hmc
  rw [hXp] at hmc
  have hconst : (fun y ↦ ⟪s y, s y⟫_ℝ) =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU.mem_nhds hpU] with y hy
    rw [real_inner_self_eq_norm_sq, hunit y hy, one_pow]
  have hderiv0 : d% (fun y ↦ ⟪s y, s y⟫_ℝ) p (v 0) = 0 := by
    have hmf := Filter.EventuallyEq.mfderiv_eq (I := 𝓡 (2 * r)) (I' := 𝓘(ℝ)) hconst
    simp only [mvfderiv, ContinuousLinearMap.comp_apply, hmf, mfderiv_const,
      zero_apply, map_zero]
  rw [hderiv0, real_inner_comm (s p)] at hmc
  rw [real_inner_comm]
  linarith

end NormalFrameEquations

end TauCeti
