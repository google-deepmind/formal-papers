/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.Diffeomorphism.Topology
import PaperLib.Dynamics.Attractor.LocalPerturbation
import PaperLib.Dynamics.Attractor.ParametricAvoidance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Genericity of Nondegenerate and Cyclic Periodic Points

This module establishes the finite-horizon Kupka--Smale and Krylov cyclicity genericity theorems
for smooth diffeomorphisms of a compact boundaryless manifold `M` in the weak Whitney `C^∞`
topology, entirely under standard Lean axioms.

## Main definitions

* `Dynamics.IsNondegeneratePeriodicUpTo`: every periodic point of period `1 ≤ k ≤ N` of a smooth
  diffeomorphism `φ` is nondegenerate, i.e., `d(φ^k)_x - id` is bijective.
* `Dynamics.HasGenericPeriodicPoints`: `φ` satisfies `IsNondegeneratePeriodicUpTo I φ N` and at
  every periodic point `x` of minimal period `1 ≤ p ≤ N`, the return differential `d(φ^p)_x`
  admits a cyclic covector.

## Main results

* `Dynamics.finite_periodicPts_of_isNondegeneratePeriodicUpTo`: on a compact manifold, every
  diffeomorphism with nondegenerate periodic points up to period `N` has only finitely many
  periodic points of period at most `N`.
* `Dynamics.isOpen_isNondegeneratePeriodicUpTo`: the set of diffeomorphisms with nondegenerate
  periodic points up to period `N` is open in the weak Whitney topology.
* `Dynamics.dense_hasGenericPeriodicPoints`: the set of diffeomorphisms with generic
  (nondegenerate and cyclic) periodic points up to period `N` is dense in the weak Whitney
  topology.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976.
* I. Kupka, *Contribution à la théorie des champs génériques*, Contrib. Differential Equations 2
  (1963), 457--484.
* S. Smale, *Stable manifolds for differential equations and diffeomorphisms*, Ann. Scuola Norm.
  Sup. Pisa (3) 17 (1963), 97--116.
* F. Takens, *Detecting strange attractors in turbulence*, Lecture Notes in Mathematics 898,
  Springer, 1981, pp. 366--381.

All results are proved under standard Lean axioms.
-/

public section

open Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Dynamics

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth diffeomorphism `φ` has nondegenerate periodic points up to period `N` if for every
`1 ≤ k ≤ N` and every fixed point `x` of `φ^[k]`, the linear map `d(φ^[k])_x - id` is
bijective. -/
def IsNondegeneratePeriodicUpTo (φ : M ≃ₘ^∞⟮I, I⟯ M) (N : ℕ) : Prop :=
  ∀ x : M, ∀ k : ℕ, 1 ≤ k → k ≤ N → φ^[k] x = x →
    let A : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[k]) x
    Function.Bijective (A - ContinuousLinearMap.id ℝ (TangentSpace I x))

/-- Definitional characterization of `IsNondegeneratePeriodicUpTo`. -/
theorem isNondegeneratePeriodicUpTo_def (φ : M ≃ₘ^∞⟮I, I⟯ M) (N : ℕ) :
    IsNondegeneratePeriodicUpTo I φ N ↔
      ∀ x : M, ∀ k : ℕ, 1 ≤ k → k ≤ N → φ^[k] x = x →
        let A : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[k]) x
        Function.Bijective (A - ContinuousLinearMap.id ℝ (TangentSpace I x)) :=
  Iff.rfl

/-- A smooth diffeomorphism `φ` has generic periodic points up to period `N` if all periodic
points of period at most `N` are nondegenerate and at every point `x` of minimal period
`1 ≤ p ≤ N`, the return differential `d(φ^[p])_x` admits a cyclic covector. -/
def HasGenericPeriodicPoints (φ : M ≃ₘ^∞⟮I, I⟯ M) (N : ℕ) : Prop :=
  IsNondegeneratePeriodicUpTo I φ N ∧
    ∀ x : M, ∀ p : ℕ, 1 ≤ p → p ≤ N → φ^[p] x = x →
      (∀ j : ℕ, 1 ≤ j → j < p → φ^[j] x ≠ x) →
      let A : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[p]) x
      ∃ α : TangentSpace I x →L[ℝ] ℝ,
        Function.Injective (fun v : TangentSpace I x ↦
          fun m : Fin (Module.finrank ℝ E) ↦ α ((A ^ m.val) v))

/-- Definitional characterization of `HasGenericPeriodicPoints`. -/
theorem hasGenericPeriodicPoints_def (φ : M ≃ₘ^∞⟮I, I⟯ M) (N : ℕ) :
    HasGenericPeriodicPoints I φ N ↔
      IsNondegeneratePeriodicUpTo I φ N ∧
        ∀ x : M, ∀ p : ℕ, 1 ≤ p → p ≤ N → φ^[p] x = x →
          (∀ j : ℕ, 1 ≤ j → j < p → φ^[j] x ≠ x) →
          let A : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[p]) x
          ∃ α : TangentSpace I x →L[ℝ] ℝ,
            Function.Injective (fun v : TangentSpace I x ↦
              fun m : Fin (Module.finrank ℝ E) ↦ α ((A ^ m.val) v)) :=
  Iff.rfl

/-- Generic periodic points up to period `N` are in particular nondegenerate up to period `N`. -/
theorem HasGenericPeriodicPoints.isNondegeneratePeriodicUpTo
    {I : ModelWithCorners ℝ E H} {φ : M ≃ₘ^∞⟮I, I⟯ M} {N : ℕ}
    (h : HasGenericPeriodicPoints I φ N) : IsNondegeneratePeriodicUpTo I φ N :=
  h.1

private def NondegAt (φ : M ≃ₘ^∞⟮I, I⟯ M) (k : ℕ) (x : M) : Prop :=
  let A : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[k]) x
  Function.Bijective (A - ContinuousLinearMap.id ℝ (TangentSpace I x))

end Definitions

/-! ### Auxiliary Linear Algebra and Mean-Value Lemmas -/

section LinearHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma bijective_iff_surjective_clm (L : E →L[ℝ] E) :
    Function.Bijective L ↔ Function.Surjective L :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨LinearMap.injective_iff_surjective.mpr h, h⟩⟩

private lemma bijective_iff_isUnit_clm (L : E →L[ℝ] E) :
    Function.Bijective L ↔ IsUnit L := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸
    ⟨Function.LeftInverse.injective (g := (u⁻¹ : (E →L[ℝ] E)ˣ)) fun v ↦ by
        change ((u⁻¹ * u : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) v = v; simp,
     Function.RightInverse.surjective (g := (u⁻¹ : (E →L[ℝ] E)ˣ)) fun v ↦ by
        change ((u * u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) v = v; simp⟩⟩
  let e := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)
  exact ⟨⟨L, e.symm.toContinuousLinearMap, by ext v; exact e.apply_symm_apply v,
    by ext v; exact e.symm_apply_apply v⟩, rfl⟩

private lemma isOpen_bijective_clm : IsOpen {L : E →L[ℝ] E | Function.Bijective L} := by
  convert Units.isOpen (R := E →L[ℝ] E) using 1; ext L; exact bijective_iff_isUnit_clm L

private lemma exists_lower_bound_of_bijective {L : E →L[ℝ] E} (hL : Function.Bijective L) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : E, ‖v‖ ≤ c * ‖L v‖ := by
  let e := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hL.1) (LinearMap.range_eq_top.mpr hL.2)
  refine ⟨‖(e.symm : E →L[ℝ] E)‖ + 1, by positivity, fun v ↦ ?_⟩
  calc ‖v‖ = ‖(e.symm : E →L[ℝ] E) (L v)‖ := congrArg norm (e.symm_apply_apply v).symm
    _ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖L v‖ := (e.symm : E →L[ℝ] E).le_opNorm (L v)
    _ ≤ (‖(e.symm : E →L[ℝ] E)‖ + 1) * ‖L v‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

omit [FiniteDimensional ℝ E] in
private lemma injOn_of_norm_fderiv_sub_le {S : Set E} (hS : Convex ℝ S)
    {F : E → E} {L : E →L[ℝ] E} {c : ℝ} (hc : 0 < c) (hL : ∀ v : E, ‖v‖ ≤ c * ‖L v‖)
    (hF : ∀ u ∈ S, DifferentiableAt ℝ F u) (hbound : ∀ u ∈ S, ‖fderiv ℝ F u - L‖ ≤ 1 / (2 * c)) :
    Set.InjOn F S := by
  intro u hu v hv huv
  have hmvt := hS.norm_image_sub_le_of_norm_fderiv_le' hF hbound hu hv
  rw [huv, sub_self, zero_sub, norm_neg] at hmvt
  have h2 : ‖v - u‖ ≤ (1 / 2 : ℝ) * ‖v - u‖ := calc
    ‖v - u‖ ≤ c * ‖L (v - u)‖ := hL (v - u)
    _ ≤ c * ((1 / (2 * c)) * ‖v - u‖) := mul_le_mul_of_nonneg_left hmvt hc.le
    _ = (1 / 2 : ℝ) * ‖v - u‖ := by field_simp [hc.ne']
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (v - u)]))).symm

private lemma bijective_conj_iff {F₁ F₂ : Type*}
    [AddCommGroup F₁] [TopologicalSpace F₁] [Module ℝ F₁]
    [AddCommGroup F₂] [TopologicalSpace F₂] [Module ℝ F₂]
    (D : F₁ →L[ℝ] F₂) (Dinv : F₂ →L[ℝ] F₁)
    (hLR : D.comp Dinv = ContinuousLinearMap.id ℝ F₂)
    (hRL : Dinv.comp D = ContinuousLinearMap.id ℝ F₁) (T : F₁ →L[ℝ] F₁) :
    Function.Bijective (D.comp (T.comp Dinv)) ↔ Function.Bijective T := by
  have hD : Function.Bijective D :=
    ⟨Function.LeftInverse.injective fun x ↦ DFunLike.congr_fun hRL x,
      Function.RightInverse.surjective fun y ↦ DFunLike.congr_fun hLR y⟩
  have hDinv : Function.Bijective Dinv :=
    ⟨Function.LeftInverse.injective fun y ↦ DFunLike.congr_fun hLR y,
      Function.RightInverse.surjective fun x ↦ DFunLike.congr_fun hRL x⟩
  refine ⟨fun h ↦ ?_, fun h ↦ hD.comp (h.comp hDinv)⟩
  have hcomp : T = Dinv.comp ((D.comp (T.comp Dinv)).comp D) := by
    ext x; simp only [ContinuousLinearMap.comp_apply]
    rw [show Dinv (D (T (Dinv (D x)))) = T (Dinv (D x)) from DFunLike.congr_fun hRL _,
      show Dinv (D x) = x from DFunLike.congr_fun hRL x]
  rw [hcomp]; exact hDinv.comp (h.comp hD)

private lemma clm_conj_pow {F₁ F₂ : Type*}
    [AddCommGroup F₁] [TopologicalSpace F₁] [Module ℝ F₁]
    [AddCommGroup F₂] [TopologicalSpace F₂] [Module ℝ F₂]
    (D : F₁ →L[ℝ] F₂) (Dinv : F₂ →L[ℝ] F₁)
    (hLR : D.comp Dinv = ContinuousLinearMap.id ℝ F₂)
    (hRL : Dinv.comp D = ContinuousLinearMap.id ℝ F₁) (T : F₁ →L[ℝ] F₁) (r : ℕ) :
    (D.comp (T.comp Dinv)) ^ r = D.comp ((T ^ r).comp Dinv) := by
  induction r with
  | zero => rw [pow_zero, pow_zero]; exact hLR.symm
  | succ r ih =>
    rw [pow_succ, pow_succ, ih]; ext v
    change D ((T ^ r) (Dinv (D (T (Dinv v))))) = D ((T ^ r) (T (Dinv v)))
    rw [show Dinv (D (T (Dinv v))) = T (Dinv v) from DFunLike.congr_fun hRL _]

private lemma bijective_sub_id_of_pow_one {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module ℝ F] {A : F →L[ℝ] F}
    (h : Function.Bijective ⇑(A ^ 1 - ContinuousLinearMap.id ℝ F)) :
    Function.Bijective ⇑(A - ContinuousLinearMap.id ℝ F) := by rwa [pow_one] at h

end LinearHelpers

/-! ### Manifold Differential, Chart Conjugation, and Topology Helpers -/

section ManifoldHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma mdifferentiable_diffeo_iterate (φ : M ≃ₘ^∞⟮I, I⟯ M) (k : ℕ) :
    MDifferentiable I I (φ^[k]) := by
  rw [← Diffeomorph.coe_pow φ k]; exact (φ ^ k).contMDiff.mdifferentiable (by simp)

private lemma mfderiv_diffeo_pow_eq_iterate (φ : M ≃ₘ^∞⟮I, I⟯ M) (k : ℕ) (x : M) :
    (mfderiv I I (φ ^ k) x : TangentSpace I x →L[ℝ] TangentSpace I x) =
      (mfderiv I I (φ^[k]) x : TangentSpace I x →L[ℝ] TangentSpace I x) := by
  ext v; change mfderiv I I (⇑(φ ^ k)) x v = mfderiv I I ((⇑φ)^[k]) x v; rw [Diffeomorph.coe_pow]

private lemma mfderiv_diffeo_comp_symm (ψ : M ≃ₘ^∞⟮I, I⟯ M) (x : M) :
    (mfderiv I I ψ.symm (ψ x)).comp (mfderiv I I ψ x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have h1 := mfderiv_comp x (ψ.symm.contMDiff.mdifferentiableAt (by simp))
    (ψ.contMDiff.mdifferentiableAt (by simp))
  rw [show (ψ.symm : M → M) ∘ (ψ : M → M) = id from funext ψ.symm_apply_apply, mfderiv_id] at h1
  exact h1.symm

private lemma mfderiv_diffeo_symm_comp (ψ : M ≃ₘ^∞⟮I, I⟯ M) (y : M) :
    (mfderiv I I ψ (ψ.symm y)).comp (mfderiv I I ψ.symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace I y) := by
  have h1 := mfderiv_comp y (ψ.contMDiff.mdifferentiableAt (by simp))
    (ψ.symm.contMDiff.mdifferentiableAt (by simp))
  rw [show (ψ : M → M) ∘ (ψ.symm : M → M) = id from funext ψ.apply_symm_apply, mfderiv_id] at h1
  exact h1.symm

private lemma mfderiv_iterate_mul (φ : M ≃ₘ^∞⟮I, I⟯ M) {x : M} {k : ℕ} (hx : φ^[k] x = x)
    (r : ℕ) :
    let A : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[k]) x
    let B : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[r * k]) x
    φ^[r * k] x = x ∧ B = A ^ r := by
  intro A
  induction r with
  | zero => refine ⟨by simp, ?_⟩; rw [zero_mul, Function.iterate_zero, pow_zero]; exact mfderiv_id
  | succ r ih =>
    have hmul : (r + 1) * k = k + r * k := by ring
    refine ⟨by rw [hmul, Function.iterate_add_apply, ih.1, hx], ?_⟩
    have hcomp := mfderiv_comp x ((mdifferentiable_diffeo_iterate φ k) (φ^[r * k] x))
      ((mdifferentiable_diffeo_iterate φ (r * k)) x)
    ext v
    have hiter : (φ^[(r + 1) * k] : M → M) = φ^[k] ∘ φ^[r * k] := by rw [hmul, Function.iterate_add]
    change mfderiv I I (φ^[(r + 1) * k]) x v = (A ^ (r + 1)) v
    rw [hiter, DFunLike.congr_fun hcomp v, ContinuousLinearMap.comp_apply, pow_succ']
    change mfderiv I I (φ^[k]) (φ^[r * k] x) (mfderiv I I (φ^[r * k]) x v) = A ((A ^ r) v)
    rw [show mfderiv I I (φ^[r * k]) x v = (A ^ r) v from DFunLike.congr_fun ih.2 v, ih.1]; rfl

private lemma mfderiv_iterate_conj (φ : M ≃ₘ^∞⟮I, I⟯ M) {x : M} {p : ℕ} (hx : φ^[p] x = x)
    (j : ℕ) :
    let y := φ^[j] x
    let D : TangentSpace I x →L[ℝ] TangentSpace I y := mfderiv I I (φ^[j]) x
    let Dinv : TangentSpace I y →L[ℝ] TangentSpace I x := mfderiv I I ((φ ^ j).symm) y
    let Ax : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[p]) x
    let Ay : TangentSpace I y →L[ℝ] TangentSpace I y := mfderiv I I (φ^[p]) y
    φ^[p] y = y ∧
      D.comp Dinv = ContinuousLinearMap.id ℝ (TangentSpace I y) ∧
      Dinv.comp D = ContinuousLinearMap.id ℝ (TangentSpace I x) ∧
      Ay = D.comp (Ax.comp Dinv) := by
  intro y D Dinv Ax Ay
  have hy_eq : (φ ^ j) x = y := by rw [Diffeomorph.coe_pow]
  have hy_symm : (φ ^ j).symm y = x := by rw [← hy_eq, Diffeomorph.symm_apply_apply]
  have hLR : D.comp Dinv = ContinuousLinearMap.id ℝ (TangentSpace I y) := by
    dsimp only [D, Dinv]; rw [← Diffeomorph.coe_pow φ j]
    have h := mfderiv_diffeo_symm_comp (φ ^ j) y; rwa [hy_symm] at h
  have hRL : Dinv.comp D = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    dsimp only [D, Dinv]; rw [← Diffeomorph.coe_pow φ j]
    have h := mfderiv_diffeo_comp_symm (φ ^ j) x; rwa [hy_eq] at h
  refine ⟨by dsimp only [y]; rw [← Function.iterate_add_apply, add_comm,
      Function.iterate_add_apply, hx], hLR, hRL, ?_⟩
  have hcomm : (φ^[p] : M → M) ∘ (φ^[j] : M → M) = (φ^[j] : M → M) ∘ (φ^[p] : M → M) := by
    funext z; simp only [Function.comp_apply, ← Function.iterate_add_apply, add_comm]
  have h1 := mfderiv_comp x ((mdifferentiable_diffeo_iterate φ p) y)
    ((mdifferentiable_diffeo_iterate φ j) x)
  have h2 := mfderiv_comp x ((mdifferentiable_diffeo_iterate φ j) (φ^[p] x))
    ((mdifferentiable_diffeo_iterate φ p) x)
  rw [hcomm] at h1
  have h3 : Ay.comp D = D.comp Ax := by
    ext v; have hEq : Ay (D v) = mfderiv I I (φ^[j]) (φ^[p] x) (Ax v) :=
      (DFunLike.congr_fun h1 v).symm.trans (DFunLike.congr_fun h2 v)
    change Ay (D v) = D (Ax v); rw [hEq, hx]
  ext v; have hv := DFunLike.congr_fun hLR v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv ⊢
  calc Ay v = (Ay.comp D) (Dinv v) := by rw [ContinuousLinearMap.comp_apply, hv]
    _ = D (Ax (Dinv v)) := by rw [h3]; rfl

private lemma bijective_mfderiv_sub_id_iff_fderivWithin_extChartAt
    [I.Boundaryless] [IsManifold I ∞ M]
    (ψ : M ≃ₘ^∞⟮I, I⟯ M) {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) (hfix : ψ y = y) :
    let A : TangentSpace I y →L[ℝ] TangentSpace I y := mfderiv I I ψ y
    Function.Bijective (A - ContinuousLinearMap.id ℝ (TangentSpace I y)) ↔
      Function.Bijective
        (fderivWithin ℝ (extChartAt I x₀ ∘ ψ ∘ (extChartAt I x₀).symm)
            (extChartAt I x₀).target (extChartAt I x₀ y) -
          ContinuousLinearMap.id ℝ E) := by
  intro A
  let u : E := extChartAt I x₀ y
  have hu : u ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hy
  have hopen : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  have hleft : (extChartAt I x₀).symm u = y := (extChartAt I x₀).left_inv hy
  let L : TangentSpace I y →L[ℝ] TangentSpace 𝓘(ℝ, E) u := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y
  let R : TangentSpace 𝓘(ℝ, E) u →L[ℝ] TangentSpace I y :=
    mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm u
  have hLR : L.comp R = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) u) := by
    have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) hu
    rwa [hleft, ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  have hRL : R.comp L = ContinuousLinearMap.id ℝ (TangentSpace I y) := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) hu
    rwa [hleft, ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  have hmd1 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm u :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt (hopen.mem_nhds hu)).mdifferentiableAt
      (by simp)
  have hmd2 : MDifferentiableAt I I ψ y := ψ.contMDiff.mdifferentiableAt (by simp)
  have hmd3 : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x₀) y :=
    (contMDiffAt_extChartAt' (n := ∞) (by rwa [← extChartAt_source (I := I)])).mdifferentiableAt
      (by simp)
  have hcomp_pt : (ψ ∘ (extChartAt I x₀).symm) u = y := by
    simp only [Function.comp_apply, hleft, hfix]
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt I x₀ ∘ ψ ∘ (extChartAt I x₀).symm) u =
      L.comp (A.comp R) := by
    have h1 := mfderiv_comp u (g := extChartAt I x₀) (f := ψ ∘ (extChartAt I x₀).symm)
      (by rw [hcomp_pt]; exact hmd3) (MDifferentiableAt.comp u (by rwa [hleft]) hmd1)
    have h2 := mfderiv_comp u (g := ψ) (f := (extChartAt I x₀).symm) (by rwa [hleft]) hmd1
    ext v
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt I x₀ ∘ ψ ∘ (extChartAt I x₀).symm) u v = L (A (R v))
    rw [DFunLike.congr_fun h1 v, ContinuousLinearMap.comp_apply, DFunLike.congr_fun h2 v,
      ContinuousLinearMap.comp_apply, hcomp_pt, hleft]
    rfl
  have hfd_eq : ∀ v : E,
      fderivWithin ℝ (extChartAt I x₀ ∘ ψ ∘ (extChartAt I x₀).symm)
        (extChartAt I x₀).target u v = L (A (R v)) := fun v ↦ by
    rw [fderivWithin_of_isOpen hopen hu]
    have hv := DFunLike.congr_fun hmf v; rw [mfderiv_eq_fderiv] at hv; exact hv
  have hsub : (fderivWithin ℝ (extChartAt I x₀ ∘ ψ ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀).target u - ContinuousLinearMap.id ℝ E :
      TangentSpace 𝓘(ℝ, E) u →L[ℝ] TangentSpace 𝓘(ℝ, E) u) =
      L.comp ((A - ContinuousLinearMap.id ℝ (TangentSpace I y)).comp R) := by
    ext v
    change fderivWithin ℝ (extChartAt I x₀ ∘ ψ ∘ (extChartAt I x₀).symm)
        (extChartAt I x₀).target u v - v = L (A (R v) - R v)
    rw [map_sub]
    exact congrArg₂ (· - ·) (hfd_eq v) (DFunLike.congr_fun hLR v).symm
  change Function.Bijective (A - ContinuousLinearMap.id ℝ (TangentSpace I y)) ↔
    Function.Bijective (fderivWithin ℝ (extChartAt I x₀ ∘ ψ ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀).target u - ContinuousLinearMap.id ℝ E :
      TangentSpace 𝓘(ℝ, E) u →L[ℝ] TangentSpace 𝓘(ℝ, E) u)
  rw [hsub]
  exact (bijective_conj_iff L R hLR hRL _).symm

private lemma continuous_diffeo_iterate_eval
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] (k : ℕ) :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
    Continuous (fun p : (M ≃ₘ^∞⟮I, I⟯ M) × M ↦ p.1^[k] p.2) := by
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
  have hcomp := (ContMDiffMap.continuous_eval_manifoldWeakWhitney
      (𝕜 := ℝ) (I := I) (J := I) (M := M) (N := M) (n := ∞)).comp
    ((Diffeomorph.continuous_toContMDiffMap.comp (continuous_pow k)).prodMap continuous_id)
  refine hcomp.congr fun p ↦ ?_
  change (p.1 ^ k) p.2 = p.1^[k] p.2; rw [Diffeomorph.coe_pow]

private lemma isOpen_forall_mem_open_of_isCompact
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] (k : ℕ)
    {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
    IsOpen {φ : M ≃ₘ^∞⟮I, I⟯ M | ∀ x ∈ K, φ^[k] x ∈ O} := by
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
  rw [isOpen_iff_forall_mem_open]; intro φ₀ hφ₀
  obtain ⟨U, V, hU, _, hφU, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hK
    (hO.preimage (continuous_diffeo_iterate_eval (I := I) (M := M) k))
    (by rintro ⟨φ, x⟩ ⟨hφ, hx⟩; have hEq : φ = φ₀ := mem_singleton_iff.mp hφ; exact hEq ▸ hφ₀ x hx)
  exact ⟨U, fun φ hφ x hx ↦ hUV (⟨hφ, hKV hx⟩ : (φ, x) ∈ U ×ˢ V), hU, hφU (mem_singleton φ₀)⟩

private lemma exists_no_fix_nhds [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M]
    [T2Space M] (φ₀ : M ≃ₘ^∞⟮I, I⟯ M) (k : ℕ) {x : M} (hne : φ₀^[k] x ≠ x) :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
    ∃ (W : Set M) (U : Set (M ≃ₘ^∞⟮I, I⟯ M)),
      IsOpen W ∧ x ∈ W ∧ IsOpen U ∧ φ₀ ∈ U ∧ ∀ φ ∈ U, ∀ y ∈ W, φ^[k] y ≠ y := by
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
  obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, hfxV₂, hdisj⟩ := t2_separation (Ne.symm hne)
  have hmem : (fun p : (M ≃ₘ^∞⟮I, I⟯ M) × M ↦ p.1^[k] p.2) ⁻¹' V₂ ∈ 𝓝 (φ₀, x) :=
    (hV₂.preimage (continuous_diffeo_iterate_eval (I := I) (M := M) k)).mem_nhds hfxV₂
  rw [nhds_prod_eq] at hmem
  obtain ⟨U, hU, W', hW', hUW'⟩ := mem_prod_iff.mp hmem
  obtain ⟨U₀, hU₀_sub, hU₀_open, hφ₀U₀⟩ := mem_nhds_iff.mp hU
  obtain ⟨W₀, hW₀_sub, hW₀_open, hxW₀⟩ := mem_nhds_iff.mp hW'
  refine ⟨W₀ ∩ V₁, U₀, hW₀_open.inter hV₁, ⟨hxW₀, hxV₁⟩, hU₀_open, hφ₀U₀, fun φ hφ y hy hfy ↦ ?_⟩
  have hyV₂ : φ^[k] y ∈ V₂ := hUW' (⟨hU₀_sub hφ, hW₀_sub hy.1⟩ : (φ, y) ∈ U ×ˢ W')
  rw [hfy] at hyV₂; exact Set.disjoint_left.mp hdisj hy.2 hyV₂

private lemma exists_disjoint_open_of_finite [T2Space M]
    {S : Set M} (hS : S.Finite) {x : M} (hx : x ∉ S) :
    ∃ U O : Set M, IsOpen U ∧ IsOpen O ∧ x ∈ U ∧ S ⊆ O ∧ Disjoint U O := by
  classical
  have hfin : ∀ s : Finset M, x ∉ (s : Set M) →
      ∃ U O : Set M, IsOpen U ∧ IsOpen O ∧ x ∈ U ∧ (s : Set M) ⊆ O ∧ Disjoint U O := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      exact fun _ ↦ ⟨univ, ∅, isOpen_univ, isOpen_empty, trivial, by simp, disjoint_empty _⟩
    | @insert a s _ ih =>
      intro hx_ins
      have hx_ne : x ≠ a := fun h ↦ hx_ins (by simp [h])
      obtain ⟨U₁, O₁, hU₁, hO₁, hxU₁, hsO₁, hdisj₁⟩ := ih fun h ↦ hx_ins (by simp [h])
      obtain ⟨U₂, O₂, hU₂, hO₂, hxU₂, haO₂, hdisj₂⟩ := t2_separation hx_ne
      refine ⟨U₁ ∩ U₂, O₁ ∪ O₂, hU₁.inter hU₂, hO₁.union hO₂, ⟨hxU₁, hxU₂⟩, fun y hy ↦ ?_,
        disjoint_union_right.mpr
          ⟨hdisj₁.mono_left inter_subset_left, hdisj₂.mono_left inter_subset_right⟩⟩
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact Or.inr haO₂
      · exact Or.inl (hsO₁ hys)
  obtain ⟨U, O, hU, hO, hxU, hSO, hdisj⟩ := hfin hS.toFinset (by simpa [hS.coe_toFinset] using hx)
  exact ⟨U, O, hU, hO, hxU, hS.coe_toFinset ▸ hSO, hdisj⟩

private lemma exists_compact_nhds_subset (I : ModelWithCorners ℝ E H)
    [FiniteDimensional ℝ E] [I.Boundaryless] {x : M} {U : Set M} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ x ∈ interior K := by
  let u₀ : E := extChartAt I x x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU) u₀
    ⟨mem_extChartAt_target x, by simpa [u₀] using hx⟩
  have hcb_sub : closedBall u₀ (r / 2) ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U :=
    (closedBall_subset_ball (by linarith)).trans hball
  refine ⟨(extChartAt I x).symm '' closedBall u₀ (r / 2),
    (isCompact_closedBall u₀ (r / 2)).image_of_continuousOn
      ((continuousOn_extChartAt_symm x).mono (hcb_sub.trans inter_subset_left)),
    by rintro _ ⟨u, hu, rfl⟩; exact (hcb_sub hu).2, mem_interior.mpr
      ⟨(extChartAt I x).source ∩ (extChartAt I x) ⁻¹' ball u₀ (r / 2),
        fun y hy ↦ ⟨extChartAt I x y, ball_subset_closedBall hy.2, (extChartAt I x).left_inv hy.1⟩,
        isOpen_extChartAt_preimage' (I := I) x isOpen_ball,
        ⟨mem_extChartAt_source x, mem_ball_self (by linarith)⟩⟩⟩

end ManifoldHelpers

/-! ### Finiteness, Openness, and Local Persistence of Periodic Points -/

section FinitenessAndOpenness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
private lemma bijective_fderivWithin_extChartAt_iff_nondeg (φ : M ≃ₘ^∞⟮I, I⟯ M) (k : ℕ)
    {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) (hfix : φ^[k] y = y) :
    NondegAt I φ k y ↔ Function.Bijective
      (fderivWithin ℝ
          (extChartAt I x₀ ∘ ((φ ^ k : M ≃ₘ^∞⟮I, I⟯ M) : M → M) ∘ (extChartAt I x₀).symm)
          (extChartAt I x₀).target (extChartAt I x₀ y) -
        ContinuousLinearMap.id ℝ E) := by
  have h1 := bijective_mfderiv_sub_id_iff_fderivWithin_extChartAt (I := I) (φ ^ k) hy
    (by rw [Diffeomorph.coe_pow]; exact hfix)
  dsimp only [NondegAt]; rw [← mfderiv_diffeo_pow_eq_iterate φ k y]; exact h1

omit [T2Space M] in
private lemma exists_unique_fixed_ball (φ₀ : M ≃ₘ^∞⟮I, I⟯ M) (k : ℕ) {z : M}
    (hfix : φ₀^[k] z = z) (hnd : NondegAt I φ₀ k z) :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
    ∃ (W : Set M) (U : Set (M ≃ₘ^∞⟮I, I⟯ M)),
      IsOpen W ∧ z ∈ W ∧ IsOpen U ∧ φ₀ ∈ U ∧
      ∀ φ ∈ U, ∀ x ∈ W, ∀ y ∈ W, φ^[k] x = x → φ^[k] y = y → x = y := by
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
  let u₀ : E := extChartAt I z z
  let ψ₀ : M ≃ₘ^∞⟮I, I⟯ M := φ₀ ^ k
  let g₀ : E → E := extChartAt I z ∘ (ψ₀ : M → M) ∘ (extChartAt I z).symm
  have hfix' : ψ₀ z = z := by simp only [ψ₀, Diffeomorph.coe_pow]; exact hfix
  set L : E →L[ℝ] E := fderivWithin ℝ g₀ (extChartAt I z).target u₀ - ContinuousLinearMap.id ℝ E
  obtain ⟨c, hc, hL⟩ := exists_lower_bound_of_bijective
    ((bijective_fderivWithin_extChartAt_iff_nondeg (I := I) φ₀ k (mem_extChartAt_source z) hfix).mp
      hnd)
  have hopen_t : IsOpen (extChartAt I z).target := isOpen_extChartAt_target z
  have hu₀_t : u₀ ∈ (extChartAt I z).target := mem_extChartAt_target z
  have hsrc₀ : ψ₀ ((extChartAt I z).symm u₀) ∈ (extChartAt I z).source := by
    simp only [u₀, (extChartAt I z).left_inv (mem_extChartAt_source z), hfix',
      mem_extChartAt_source]
  have hcont_g₀ : ContinuousAt (fun u : E ↦
      fderivWithin ℝ g₀ (extChartAt I z).target u - ContinuousLinearMap.id ℝ E) u₀ := by
    have hcd := (ContMDiffMap.contDiffWithinAt_extChartAt
      (I := I) (J := I) ψ₀.toContMDiffMap (x := z) (y := z) (w := u₀) hu₀_t hsrc₀).contDiffAt
      (hopen_t.mem_nhds hu₀_t)
    have hev : (fun u ↦ fderivWithin ℝ g₀ (extChartAt I z).target u) =ᶠ[𝓝 u₀] fderiv ℝ g₀ := by
      filter_upwards [hopen_t.mem_nhds hu₀_t] with u hu; exact fderivWithin_of_isOpen hopen_t hu
    exact ((hcd.continuousAt_fderiv (by simp)).congr hev.symm).sub continuousAt_const
  have hopen_src : IsOpen ((extChartAt I z).target ∩
      ((ψ₀ : M → M) ∘ (extChartAt I z).symm) ⁻¹' (extChartAt I z).source) :=
    (ψ₀.continuous.comp_continuousOn (continuousOn_extChartAt_symm z)).isOpen_inter_preimage
      hopen_t (isOpen_extChartAt_source z)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (by
    filter_upwards [hopen_src.mem_nhds ⟨hu₀_t, hsrc₀⟩,
      hcont_g₀.tendsto (Metric.ball_mem_nhds L (show (0 : ℝ) < 1 / (4 * c) by positivity))] with
      u hu1 hu2
    exact ⟨hu1.1, hu1.2, by simpa [Metric.mem_ball, dist_eq_norm] using hu2⟩ :
    ∀ᶠ u in 𝓝 u₀, u ∈ (extChartAt I z).target ∧
      ψ₀ ((extChartAt I z).symm u) ∈ (extChartAt I z).source ∧
      ‖(fderivWithin ℝ g₀ (extChartAt I z).target u - ContinuousLinearMap.id ℝ E) -
        L‖ < 1 / (4 * c))
  let K : Set E := closedBall u₀ (r / 2)
  have hK_comp : IsCompact K := isCompact_closedBall u₀ (r / 2)
  have hK_sub : K ⊆ ball u₀ r := closedBall_subset_ball (by linarith)
  have hKt : K ⊆ (extChartAt I z).target := fun u hu ↦ (hball (hK_sub hu)).1
  have hKs : ∀ u ∈ K, ψ₀.toContMDiffMap ((extChartAt I z).symm u) ∈ (extChartAt I z).source :=
    fun u hu ↦ (hball (hK_sub hu)).2.1
  have hfd_ev : ∀ᶠ φ : M ≃ₘ^∞⟮I, I⟯ M in 𝓝 φ₀, ∀ u ∈ K,
      ‖fderivWithin ℝ (extChartAt I z ∘ ((φ ^ k : M ≃ₘ^∞⟮I, I⟯ M) : M → M) ∘ (extChartAt I z).symm)
          (extChartAt I z).target u -
        fderivWithin ℝ g₀ (extChartAt I z).target u‖ < 1 / (4 * c) := by
    have hpow : Continuous (fun φ : M ≃ₘ^∞⟮I, I⟯ M ↦ (φ ^ k).toContMDiffMap) :=
      Diffeomorph.continuous_toContMDiffMap.comp (continuous_pow k)
    have hfd_unif := TauCeti.tendstoUniformlyOn_fderivWithin_extChartAt
      (𝕜 := ℝ) (I := I) (J := I) (f₀ := ψ₀.toContMDiffMap) (x := z) (y := z) (C := K)
      (by simp) hK_comp hKt hKs
    filter_upwards [hpow.continuousAt.tendsto
      ((Metric.tendstoUniformlyOn_iff.mp hfd_unif) (1 / (4 * c)) (by positivity))] with φ hφ u hu
    have := hφ u hu; rw [dist_comm, dist_eq_norm] at this; exact this
  have hsrc_ev : ∀ᶠ φ : M ≃ₘ^∞⟮I, I⟯ M in 𝓝 φ₀, ∀ u ∈ K,
      (φ ^ k) ((extChartAt I z).symm u) ∈ (extChartAt I z).source := by
    have hopen := isOpen_forall_mem_open_of_isCompact (I := I) (M := M) k
      (hK_comp.image_of_continuousOn ((continuousOn_extChartAt_symm z).mono hKt))
      (isOpen_extChartAt_source (I := I) z)
    filter_upwards [hopen.mem_nhds (by
      rintro _ ⟨u, hu, rfl⟩; rw [← Diffeomorph.coe_pow]; exact hKs u hu)] with φ hφ u hu
    rw [Diffeomorph.coe_pow]; exact hφ _ ⟨u, hu, rfl⟩
  obtain ⟨U, hU_sub, hU_open, hφ₀U⟩ := eventually_nhds_iff.mp (hfd_ev.and hsrc_ev)
  let W : Set M := (extChartAt I z).source ∩ (extChartAt I z) ⁻¹' ball u₀ (r / 2)
  refine ⟨W, U, isOpen_extChartAt_preimage' (I := I) z isOpen_ball,
    ⟨mem_extChartAt_source z, mem_ball_self (by linarith)⟩, hU_open, hφ₀U,
    fun φ hφ x hx y hy hfx hfy ↦ ?_⟩
  obtain ⟨hφ_fd, hφ_src⟩ := hU_sub φ hφ
  let ψ : M ≃ₘ^∞⟮I, I⟯ M := φ ^ k
  let F : E → E := fun u ↦ extChartAt I z (ψ ((extChartAt I z).symm u)) - u
  have hdiff : ∀ u ∈ K, DifferentiableAt ℝ (extChartAt I z ∘ (ψ : M →
    M) ∘ (extChartAt I z).symm) u :=
    fun u hu ↦ ((ContMDiffMap.contDiffWithinAt_extChartAt (I := I) (J := I)
      ψ.toContMDiffMap (x := z) (y := z) (w := u) (hKt hu) (hφ_src u hu)).contDiffAt
      (hopen_t.mem_nhds (hKt hu))).differentiableAt (by simp)
  have hF_bound : ∀ u ∈ K, ‖fderiv ℝ F u - L‖ ≤ 1 / (2 * c) := fun u hu ↦ by
    have hfdF : fderiv ℝ F u =
        fderivWithin ℝ (extChartAt I z ∘ (ψ : M → M) ∘ (extChartAt I z).symm)
          (extChartAt I z).target u - ContinuousLinearMap.id ℝ E := by
      rw [fderivWithin_of_isOpen hopen_t (hKt hu)]
      exact ((hdiff u hu).hasFDerivAt.sub (hasFDerivAt_id u)).fderiv
    rw [hfdF, show (fderivWithin ℝ (extChartAt I z ∘ (ψ : M → M) ∘ (extChartAt I z).symm)
        (extChartAt I z).target u - ContinuousLinearMap.id ℝ E) - L =
      (fderivWithin ℝ (extChartAt I z ∘ (ψ : M → M) ∘ (extChartAt I z).symm)
          (extChartAt I z).target u - fderivWithin ℝ g₀ (extChartAt I z).target u) +
      ((fderivWithin ℝ g₀ (extChartAt I z).target u - ContinuousLinearMap.id ℝ E) - L) by abel]
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ 1 / (4 * c) + 1 / (4 * c) := add_le_add (hφ_fd u hu).le (hball (hK_sub hu)).2.2.le
      _ = 1 / (2 * c) := by ring
  have hinj := injOn_of_norm_fderiv_sub_le (F := F) (convex_closedBall u₀ (r / 2)) hc hL
    (fun u hu ↦ (hdiff u hu).sub differentiableAt_id) hF_bound
  have heq : extChartAt I z x = extChartAt I z y := hinj (ball_subset_closedBall hx.2)
    (ball_subset_closedBall hy.2) (by
      change extChartAt I z (ψ ((extChartAt I z).symm (extChartAt I z x))) - extChartAt I z x =
        extChartAt I z (ψ ((extChartAt I z).symm (extChartAt I z y))) - extChartAt I z y
      simp only [ψ, (extChartAt I z).left_inv hx.1, (extChartAt I z).left_inv hy.1,
        Diffeomorph.coe_pow, hfx, hfy, sub_self])
  calc x = (extChartAt I z).symm (extChartAt I z x) := ((extChartAt I z).left_inv hx.1).symm
    _ = (extChartAt I z).symm (extChartAt I z y) := by rw [heq]
    _ = y := (extChartAt I z).left_inv hy.1

private lemma finite_fixedPoints_of_nondegenerate (φ : M ≃ₘ^∞⟮I, I⟯ M) (k : ℕ)
    (hnd : ∀ x : M, φ^[k] x = x → NondegAt I φ k x) :
    {x : M | φ^[k] x = x}.Finite := by
  classical
  let Fix : Set M := {x : M | φ^[k] x = x}
  have hisol : ∀ z : M, ∃ W : Set M, z ∈ Fix → IsOpen W ∧ z ∈ W ∧ W ∩ Fix ⊆ {z} := fun z ↦ by
    by_cases hz : z ∈ Fix
    · obtain ⟨W, _, hW_open, hzW, _, hφU, huniq⟩ := exists_unique_fixed_ball (I :=
      I) φ k hz (hnd z hz)
      exact ⟨W, fun _ ↦ ⟨hW_open, hzW, fun x hx ↦
        mem_singleton_iff.mpr (huniq φ hφU x hx.1 z hzW hx.2 hz)⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hz⟩
  choose W hW using hisol
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    (isClosed_eq (φ.continuous.iterate k) continuous_id).isCompact.elim_finite_subcover_image
    (fun z hz ↦ (hW z hz).1) (fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, (hW z hz).2.1⟩)
  refine ht_fin.subset fun x hx ↦ ?_
  obtain ⟨z, hzt, hxW⟩ := mem_iUnion₂.mp (ht_cov hx)
  rwa [mem_singleton_iff.mp ((hW z (ht_sub hzt)).2.2 ⟨hxW, hx⟩)]

/-- On a compact boundaryless manifold `M`, a smooth diffeomorphism with nondegenerate periodic
points up to period `N` has only finitely many periodic points of period at most `N`. -/
theorem finite_periodicPts_of_isNondegeneratePeriodicUpTo
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (N : ℕ) (hφ : IsNondegeneratePeriodicUpTo I φ N) :
    {x : M | ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ φ^[k] x = x}.Finite := by
  have heq : {x : M | ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ φ^[k] x = x} =
      ⋃ k ∈ Finset.Icc 1 N, {x : M | φ^[k] x = x} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Icc, exists_prop]
    exact ⟨fun ⟨k, h1, h2, h3⟩ ↦ ⟨k, ⟨h1, h2⟩, h3⟩, fun ⟨k, ⟨h1, h2⟩, h3⟩ ↦ ⟨k, h1, h2, h3⟩⟩
  rw [heq]; refine (Finset.finite_toSet _).biUnion fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_Icc] at hk
  exact finite_fixedPoints_of_nondegenerate (I := I) φ k (fun x hx ↦ hφ x k hk.1 hk.2 hx)

private lemma isOpen_nondegenerate_on_compact (k : ℕ) {K : Set M} (hK : IsCompact K) :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
    IsOpen {φ : M ≃ₘ^∞⟮I, I⟯ M | ∀ x ∈ K, φ^[k] x = x → NondegAt I φ k x} := by
  classical
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
  rw [isOpen_iff_forall_mem_open]; intro φ₀ hφ₀
  have hloc : ∀ x : M, ∃ (W : Set M) (U : Set (M ≃ₘ^∞⟮I, I⟯ M)),
      x ∈ K → IsOpen W ∧ x ∈ W ∧ IsOpen U ∧ φ₀ ∈ U ∧
      ∀ φ ∈ U, ∀ y ∈ W, φ^[k] y = y → NondegAt I φ k y := fun x ↦ by
    by_cases hx : x ∈ K
    · by_cases hfix : φ₀^[k] x = x
      · let ψ₀ : M ≃ₘ^∞⟮I, I⟯ M := φ₀ ^ k
        have hfix' : ψ₀ x = x := by simp only [ψ₀, Diffeomorph.coe_pow]; exact hfix
        have hL_bij := (bijective_fderivWithin_extChartAt_iff_nondeg (I := I) φ₀ k
          (mem_extChartAt_source x) hfix).mp (hφ₀ x hx hfix)
        have htend := TauCeti.tendsto_fderivWithin_extChartAt
          (𝕜 := ℝ) (I := I) (J := I) (f₀ := ψ₀.toContMDiffMap) (x := x) (y := x)
          (w₀ := extChartAt I x x) (by simp) (mem_extChartAt_target x)
          (by change ψ₀ ((extChartAt I x).symm (extChartAt I x x)) ∈ (extChartAt I x).source
              simp [hfix'])
        rw [(isOpen_extChartAt_target x).nhdsWithin_eq (mem_extChartAt_target x)] at htend
        have hmap_cont : ContinuousAt
            (fun p : (M ≃ₘ^∞⟮I, I⟯ M) × M ↦ ((p.1 ^ k).toContMDiffMap, extChartAt I x p.2))
            (φ₀, x) :=
          (Diffeomorph.continuous_toContMDiffMap.comp (continuous_pow k)).continuousAt.prodMap
            ((continuousOn_extChartAt x).continuousAt (extChartAt_source_mem_nhds x))
        have hcomp_tend : Tendsto (fun p : (M ≃ₘ^∞⟮I, I⟯ M) × M ↦
            fderivWithin ℝ
                (extChartAt I x ∘ ((p.1 ^ k : M ≃ₘ^∞⟮I, I⟯ M) : M → M) ∘ (extChartAt I x).symm)
                (extChartAt I x).target (extChartAt I x p.2) -
              ContinuousLinearMap.id ℝ E)
            (𝓝 (φ₀, x))
            (𝓝 (fderivWithin ℝ (extChartAt I x ∘ (ψ₀ : M → M) ∘ (extChartAt I x).symm)
                (extChartAt I x).target (extChartAt I x x) -
              ContinuousLinearMap.id ℝ E)) := by
          have h := (htend.sub (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ E))).comp (by
            simpa [nhds_prod_eq] using hmap_cont.tendsto)
          rwa [← nhds_prod_eq] at h
        have hmem : ∀ᶠ p : (M ≃ₘ^∞⟮I, I⟯ M) × M in 𝓝 (φ₀, x),
            p.2 ∈ (extChartAt I x).source ∧ Function.Bijective
              (fderivWithin ℝ
                  (extChartAt I x ∘ ((p.1 ^ k : M ≃ₘ^∞⟮I, I⟯ M) : M → M) ∘ (extChartAt I x).symm)
                  (extChartAt I x).target (extChartAt I x p.2) -
                ContinuousLinearMap.id ℝ E) := by
          filter_upwards [prod_mem_nhds univ_mem (extChartAt_source_mem_nhds (I := I) x),
            hcomp_tend (isOpen_bijective_clm.mem_nhds hL_bij)] with p hp1 hp2
          exact ⟨hp1.2, hp2⟩
        rw [nhds_prod_eq, eventually_prod_iff] at hmem
        obtain ⟨P₁, hP₁, P₂, hP₂, hP⟩ := hmem
        obtain ⟨U, hU_sub, hU_open, hφ₀U⟩ := eventually_nhds_iff.mp hP₁
        obtain ⟨W, hW_sub, hW_open, hxW⟩ := eventually_nhds_iff.mp hP₂
        refine ⟨W, U, fun _ ↦ ⟨hW_open, hxW, hU_open, hφ₀U, fun φ hφ y hy hfy ↦ ?_⟩⟩
        obtain ⟨hy_src, hbij⟩ := hP (hU_sub φ hφ) (hW_sub y hy)
        exact (bijective_fderivWithin_extChartAt_iff_nondeg (I := I) φ k hy_src hfy).mpr hbij
      · obtain ⟨W, U, hW, hxW, hU, hφ₀U, hno⟩ := exists_no_fix_nhds (I := I) φ₀ k hfix
        exact ⟨W, U, fun _ ↦ ⟨hW, hxW, hU, hφ₀U, fun φ hφ y hy hfy ↦ absurd hfy (hno φ hφ y hy)⟩⟩
    · exact ⟨∅, univ, fun h ↦ absurd h hx⟩
  choose W U hWU using hloc
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun x hx ↦ (hWU x hx).1) (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, (hWU x hx).2.1⟩)
  refine ⟨⋂ x ∈ t, U x, fun φ hφ y hy hfy ↦ ?_,
    ht_fin.isOpen_biInter fun x hx ↦ (hWU x (ht_sub hx)).2.2.1,
    mem_iInter₂.mpr fun x hx ↦ (hWU x (ht_sub hx)).2.2.2.1⟩
  obtain ⟨x, hxt, hyW⟩ := mem_iUnion₂.mp (ht_cov hy)
  exact (hWU x (ht_sub hxt)).2.2.2.2 φ (mem_iInter₂.mp hφ x hxt) y hyW hfy

/-- The set of smooth diffeomorphisms with nondegenerate periodic points up to period `N` is open
in the weak Whitney topology on a compact boundaryless manifold `M`. -/
theorem isOpen_isNondegeneratePeriodicUpTo (N : ℕ) :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
    IsOpen {φ : M ≃ₘ^∞⟮I, I⟯ M | IsNondegeneratePeriodicUpTo I φ N} := by
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
  have heq : {φ : M ≃ₘ^∞⟮I, I⟯ M | IsNondegeneratePeriodicUpTo I φ N} =
      ⋂ k ∈ Finset.Icc 1 N, {φ : M ≃ₘ^∞⟮I, I⟯ M | ∀ x ∈ (univ : Set M), φ^[k] x = x →
        NondegAt I φ k x} := by
    ext φ; simp only [IsNondegeneratePeriodicUpTo, NondegAt, mem_ofPred_eq, mem_iInter,
      Finset.mem_Icc, mem_univ, forall_true_left]
    exact ⟨fun h k hk x hx ↦ h x k hk.1 hk.2 hx, fun h x k hk1 hkN hx ↦ h k ⟨hk1, hkN⟩ x hx⟩
  rw [heq]; exact isOpen_biInter_finset fun k _ ↦
    isOpen_nondegenerate_on_compact (I := I) k isCompact_univ

private lemma exists_nhds_preserve_periodic (φ₀ : M ≃ₘ^∞⟮I, I⟯ M) (m : ℕ)
    (hφ₀ : IsNondegeneratePeriodicUpTo I φ₀ m) :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
    ∃ U : Set (M ≃ₘ^∞⟮I, I⟯ M), IsOpen U ∧ φ₀ ∈ U ∧
      ∀ φ ∈ U, (∀ x, (∃ k, 1 ≤ k ∧ k ≤ m ∧ φ₀^[k] x = x) → φ x = φ₀ x) →
        ∀ k, 1 ≤ k → k ≤ m → {x : M | φ^[k] x = x} = {x : M | φ₀^[k] x = x} := by
  classical
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
  have hsingle : ∀ k : ℕ, ∃ U_k : Set (M ≃ₘ^∞⟮I, I⟯ M),
      (1 ≤ k ∧ k ≤ m) → IsOpen U_k ∧ φ₀ ∈ U_k ∧
        ∀ φ ∈ U_k, (∀ x, (∃ j, 1 ≤ j ∧ j ≤ m ∧ φ₀^[j] x = x) → φ x = φ₀ x) →
          {x : M | φ^[k] x = x} = {x : M | φ₀^[k] x = x} := fun k ↦ by
    by_cases hk : 1 ≤ k ∧ k ≤ m
    · let Fix : Set M := {x : M | φ₀^[k] x = x}
      have hFix_fin : Fix.Finite :=
        finite_fixedPoints_of_nondegenerate (I := I) φ₀ k (fun x hx ↦ hφ₀ x k hk.1 hk.2 hx)
      have hball : ∀ z : M, ∃ (W : Set M) (U : Set (M ≃ₘ^∞⟮I, I⟯ M)),
          z ∈ Fix → IsOpen W ∧ z ∈ W ∧ IsOpen U ∧ φ₀ ∈ U ∧
          ∀ φ ∈ U, ∀ x ∈ W, ∀ y ∈ W, φ^[k] x = x → φ^[k] y = y → x = y := fun z ↦ by
        by_cases hz : z ∈ Fix
        · obtain ⟨W, U, hW, hzW, hU, hφ₀U, huniq⟩ :=
            exists_unique_fixed_ball (I := I) φ₀ k hz (hφ₀ z k hk.1 hk.2 hz)
          exact ⟨W, U, fun _ ↦ ⟨hW, hzW, hU, hφ₀U, huniq⟩⟩
        · exact ⟨∅, univ, fun h ↦ absurd h hz⟩
      choose W U hWU using hball
      let W_all : Set M := ⋃ z ∈ Fix, W z
      have hC_comp : IsCompact (W_allᶜ : Set M) :=
        (isOpen_biUnion fun z hz ↦ (hWU z hz).1).isClosed_compl.isCompact
      have hno_fix : ∀ x : M, ∃ (Vx : Set M) (Ux : Set (M ≃ₘ^∞⟮I, I⟯ M)),
          x ∈ W_allᶜ → IsOpen Vx ∧ x ∈ Vx ∧ IsOpen Ux ∧ φ₀ ∈ Ux ∧
          ∀ φ ∈ Ux, ∀ y ∈ Vx, φ^[k] y ≠ y := fun x ↦ by
        by_cases hx : x ∈ W_allᶜ
        · obtain ⟨Vx, Ux, hVx, hxVx, hUx, hφ₀Ux, hno⟩ := exists_no_fix_nhds (I := I) φ₀ k
            fun heq ↦ hx (mem_iUnion₂.mpr ⟨x, heq, (hWU x heq).2.1⟩)
          exact ⟨Vx, Ux, fun _ ↦ ⟨hVx, hxVx, hUx, hφ₀Ux, hno⟩⟩
        · exact ⟨∅, univ, fun h ↦ absurd h hx⟩
      choose Vx Ux hVxUx using hno_fix
      obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hC_comp.elim_finite_subcover_image
        (fun x hx ↦ (hVxUx x hx).1) (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, (hVxUx x hx).2.1⟩)
      refine ⟨(⋂ z ∈ hFix_fin.toFinset, U z) ∩ (⋂ x ∈ t, Ux x), fun _ ↦
        ⟨(isOpen_biInter_finset fun z hz ↦ (hWU z (hFix_fin.mem_toFinset.mp hz)).2.2.1).inter
          (ht_fin.isOpen_biInter fun x hx ↦ (hVxUx x (ht_sub hx)).2.2.1),
        ⟨mem_iInter₂.mpr fun z hz ↦ (hWU z (hFix_fin.mem_toFinset.mp hz)).2.2.2.1,
          mem_iInter₂.mpr fun x hx ↦ (hVxUx x (ht_sub hx)).2.2.2.1⟩, fun φ hφ hagree ↦ ?_⟩⟩
      have hiter_eq : ∀ z ∈ Fix, ∀ j : ℕ, φ^[j] z = φ₀^[j] z := fun z hz j ↦ by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          exact hagree (φ₀^[j] z) ⟨k, hk.1, hk.2, by
            rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hz]⟩
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ (hiter_eq x hx k).trans hx⟩
      by_cases hxW : x ∈ W_all
      · obtain ⟨z, hz, hxWz⟩ := mem_iUnion₂.mp hxW
        have hxz := (hWU z hz).2.2.2.2 φ (mem_iInter₂.mp hφ.1 z (hFix_fin.mem_toFinset.mpr hz))
          x hxWz z (hWU z hz).2.1 hx ((hiter_eq z hz k).trans hz)
        rwa [hxz]
      · exfalso; obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht_cov hxW)
        exact (hVxUx y (ht_sub hyt)).2.2.2.2 φ (mem_iInter₂.mp hφ.2 y hyt) x hxy hx
    · exact ⟨univ, fun h ↦ absurd h hk⟩
  choose Uk hUk using hsingle
  exact ⟨⋂ k ∈ Finset.Icc 1 m, Uk k,
    isOpen_biInter_finset fun k hk ↦ (hUk k (Finset.mem_Icc.mp hk)).1,
    mem_iInter₂.mpr fun k hk ↦ (hUk k (Finset.mem_Icc.mp hk)).2.1,
    fun φ hφ hagree k hk1 hkm ↦
      (hUk k ⟨hk1, hkm⟩).2.2 φ (mem_iInter₂.mp hφ k (Finset.mem_Icc.mpr ⟨hk1, hkm⟩)) hagree⟩

end FinitenessAndOpenness

/-! ### Density of Generic Periodic Points -/

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

private def GoodMinPer (I : ModelWithCorners ℝ E H) (N p : ℕ)
    (φ : M ≃ₘ^∞⟮I, I⟯ M) (x : M) : Prop :=
  let A : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[p]) x
  (∀ r : ℕ, 1 ≤ r → r * p ≤ N →
    Function.Bijective (A ^ r - ContinuousLinearMap.id ℝ (TangentSpace I x))) ∧
  (∃ α : TangentSpace I x →L[ℝ] ℝ,
    Function.Injective (fun v : TangentSpace I x ↦
      fun i : Fin (Module.finrank ℝ E) ↦ α ((A ^ i.val) v)))

private def BadMinPerSet (I : ModelWithCorners ℝ E H) (N p : ℕ) (φ : M ≃ₘ^∞⟮I, I⟯ M) : Set M :=
  {x : M | φ^[p] x = x ∧ (∀ j : ℕ, 1 ≤ j → j < p → φ^[j] x ≠ x) ∧ ¬ GoodMinPer I N p φ x}

private def PeriodicInvariant (I : ModelWithCorners ℝ E H) (N m : ℕ)
    (φ : M ≃ₘ^∞⟮I, I⟯ M) : Prop :=
  (∀ x : M, ∀ k : ℕ, 1 ≤ k → k ≤ m → φ^[k] x = x →
    ∀ r : ℕ, 1 ≤ r → r * k ≤ N →
      let A : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[k]) x
      Function.Bijective (A ^ r - ContinuousLinearMap.id ℝ (TangentSpace I x))) ∧
  (∀ x : M, ∀ p : ℕ, 1 ≤ p → p ≤ m → φ^[p] x = x →
    (∀ j : ℕ, 1 ≤ j → j < p → φ^[j] x ≠ x) →
    let A : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[p]) x
    ∃ α : TangentSpace I x →L[ℝ] ℝ,
      Function.Injective (fun v : TangentSpace I x ↦
        fun i : Fin (Module.finrank ℝ E) ↦ α ((A ^ i.val) v)))

private lemma exists_minimal_period_dvd {α : Type*} {f : α → α} {x : α} {k : ℕ}
    (hk : 1 ≤ k) (hx : f^[k] x = x) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ k ∧ f^[p] x = x ∧
      (∀ j : ℕ, 1 ≤ j → j < p → f^[j] x ≠ x) ∧ ∀ n : ℕ, f^[n] x = x → p ∣ n := by
  classical
  have hex : ∃ p : ℕ, 1 ≤ p ∧ f^[p] x = x := ⟨k, hk, hx⟩
  let p : ℕ := Nat.find hex
  have hp : 1 ≤ p ∧ f^[p] x = x := Nat.find_spec hex
  have hp_min : ∀ j : ℕ, 1 ≤ j → j < p → f^[j] x ≠ x := fun j hj1 hjp hfx ↦
    Nat.find_min hex hjp ⟨hj1, hfx⟩
  refine ⟨p, hp.1, Nat.find_min' hex ⟨hk, hx⟩, hp.2, hp_min, fun n hn ↦ ?_⟩
  have hpow : ∀ q : ℕ, f^[q * p] x = x := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [show (q + 1) * p = p + q * p by ring, Function.iterate_add_apply, ih, hp.2]
  have hrem : f^[n % p] x = x := by
    have h1 : f^[n] x = f^[n % p] (f^[(n / p) * p] x) := by
      conv_lhs => rw [show n =
        n % p + (n / p) * p by linarith [Nat.div_add_mod n p, Nat.mul_comm p (n / p)]]
      exact Function.iterate_add_apply f (n % p) ((n / p) * p) x
    rw [hpow (n / p)] at h1; exact h1.symm.trans hn
  exact Nat.dvd_of_mod_eq_zero (by
    by_contra hne; exact hp_min (n % p) (Nat.pos_of_ne_zero hne) (Nat.mod_lt n (by omega)) hrem)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
private lemma iterate_eventuallyEq_of_agree_on_open
    {φ φ₀ : M ≃ₘ^∞⟮I, I⟯ M} {O : Set M} (hO : IsOpen O)
    (hagree : ∀ y ∈ O, φ y = φ₀ y) {x : M} {k : ℕ}
    (horb : ∀ j : ℕ, j < k → φ₀^[j] x ∈ O) :
    (φ^[k] : M → M) =ᶠ[𝓝 x] (φ₀^[k] : M → M) := by
  induction k with
  | zero => exact EventuallyEq.rfl
  | succ k ih =>
    have hstep : (φ : M → M) =ᶠ[𝓝 (φ₀^[k] x)] (φ₀ : M → M) := by
      filter_upwards [hO.mem_nhds (horb k (Nat.lt_succ_self k))] with y hy; exact hagree y hy
    filter_upwards [ih fun j hj ↦ horb j (Nat.lt_succ_of_lt hj),
      hstep.comp_tendsto (φ₀.continuous.iterate k).continuousAt.tendsto] with y hy1 hy2
    simp only [Function.iterate_succ_apply', hy1]; exact hy2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
private lemma mfderiv_eq_of_eventuallyEq (I : ModelWithCorners ℝ E H) {f g : M → M} {x : M}
    (h : f =ᶠ[𝓝 x] g) :
    (mfderiv I I f x : TangentSpace I x →L[ℝ] TangentSpace I x) =
      (mfderiv I I g x : TangentSpace I x →L[ℝ] TangentSpace I x) := by
  ext v; exact DFunLike.congr_fun h.mfderiv_eq v

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
private lemma periodicInvariant_of_agree_on_open {N m : ℕ} {φ φ₁ : M ≃ₘ^∞⟮I, I⟯ M}
    (hφ₁ : PeriodicInvariant I N m φ₁) {O : Set M} (hO : IsOpen O)
    (hper_sub : ∀ y : M, (∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ φ₁^[k] y = y) → y ∈ O)
    (hagree : ∀ y ∈ O, φ y = φ₁ y)
    (hfix_eq : ∀ k : ℕ, 1 ≤ k → k ≤ m → {x : M | φ^[k] x = x} = {x : M | φ₁^[k] x = x}) :
    PeriodicInvariant I N m φ := by
  have hmf_eq : ∀ x k, 1 ≤ k → k ≤ m → φ₁^[k] x = x →
      (mfderiv I I (φ^[k]) x : TangentSpace I x →L[ℝ] TangentSpace I x) =
        (mfderiv I I (φ₁^[k]) x : TangentSpace I x →L[ℝ] TangentSpace I x) := fun x k hk1 hkm hfx ↦
    mfderiv_eq_of_eventuallyEq I (iterate_eventuallyEq_of_agree_on_open hO hagree fun j _ ↦
      hper_sub (φ₁^[j] x) ⟨k, hk1, hkm, by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfx]⟩)
  refine ⟨fun x k hk1 hkm hfx r hr1 hrN ↦ ?_, fun x p hp1 hpm hfx hmin ↦ ?_⟩
  · have hfx₁ : φ₁^[k] x = x := by
      have hx : x ∈ {y : M | φ^[k] y = y} := hfx; rwa [hfix_eq k hk1 hkm] at hx
    dsimp only; rw [hmf_eq x k hk1 hkm hfx₁]; exact hφ₁.1 x k hk1 hkm hfx₁ r hr1 hrN
  · have hfx₁ : φ₁^[p] x = x := by
      have hx : x ∈ {y : M | φ^[p] y = y} := hfx; rwa [hfix_eq p hp1 hpm] at hx
    have hmin₁ : ∀ j, 1 ≤ j → j < p → φ₁^[j] x ≠ x := fun j hj1 hjp hfj ↦ by
      have hj : x ∈ {y : M | φ₁^[j] y = y} := hfj
      rw [← hfix_eq j hj1 (by omega)] at hj; exact hmin j hj1 hjp hj
    dsimp only; rw [hmf_eq x p hp1 hpm hfx₁]; exact hφ₁.2 x p hp1 hpm hfx₁ hmin₁

omit [T2Space M] in
private lemma local_sard_clean_compact (m : ℕ) (φ : M ≃ₘ^∞⟮I, I⟯ M)
    (x : M) {U_x O_x V_x K_x : Set M}
    (hO_x : IsOpen O_x) (hdisj : Disjoint U_x O_x)
    (hV_x : IsOpen V_x) (hV_sub : V_x ⊆ U_x ∩ (extChartAt I x).source) (hK_sub : K_x ⊆ V_x)
    {δ : ℝ} (hδ : 0 < δ) (ψ : ball (0 : E) δ → (M ≃ₘ^∞⟮I, I⟯ M))
    (hψ0 : ψ ⟨0, mem_ball_self hδ⟩ = Diffeomorph.refl I M ∞)
    (hψ_cont :
      let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
      Continuous ψ)
    (hψ_supp : ∀ v y, y ∉ U_x → ψ v y = y)
    (hψ_trans : ∀ v y, y ∈ V_x →
      ψ v y ∈ (extChartAt I x).source ∧ extChartAt I x (ψ v y) = extChartAt I x y + v.val)
    {U_cur : Set (M ≃ₘ^∞⟮I, I⟯ M)}
    (hU_cur :
      let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
      IsOpen U_cur)
    (hφ_cur : φ ∈ U_cur)
    (horb : ∀ y ∈ K_x, (∀ j, 1 ≤ j → j ≤ m → φ^[j] y ∈ O_x) ∧ φ^[m + 1] y ∈ V_x) :
    ∃ v : ball (0 : E) δ, ψ v * φ ∈ U_cur ∧
      ∀ y ∈ K_x, (ψ v * φ)^[m + 1] y = y → NondegAt I (ψ v * φ) (m + 1) y := by
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let W' : Set M := V_x ∩ (⋂ j ∈ Finset.Icc 1 m, (φ^[j]) ⁻¹' O_x) ∩ (φ^[m + 1]) ⁻¹' V_x
  have hW'_open : IsOpen W' :=
    (hV_x.inter (isOpen_biInter_finset fun j _ ↦ hO_x.preimage (φ.continuous.iterate j))).inter
      (hV_x.preimage (φ.continuous.iterate (m + 1)))
  have hK_W' : K_x ⊆ W' := fun y hy ↦
    ⟨⟨hK_sub hy, mem_iInter₂.mpr fun j hj ↦ (horb y hy).1 j (Finset.mem_Icc.mp hj).1
      (Finset.mem_Icc.mp hj).2⟩, (horb y hy).2⟩
  have hiter_eq : ∀ (v : ball (0 : E) δ) (y : M), y ∈ W' →
      (ψ v * φ)^[m + 1] y = ψ v (φ^[m + 1] y) := fun v y hy ↦ by
    have haux : ∀ j : ℕ, j ≤ m → (ψ v * φ)^[j] y = φ^[j] y := fun j hj ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        change ψ v (φ (φ^[j] y)) = φ^[j + 1] y
        rw [← Function.iterate_succ_apply' φ]
        exact hψ_supp v _ (Set.disjoint_right.mp hdisj
          (mem_iInter₂.mp hy.1.2 (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hj⟩)))
    rw [Function.iterate_succ_apply', haux m le_rfl]
    change ψ v (φ (φ^[m] y)) = ψ v (φ^[m + 1] y)
    rw [← Function.iterate_succ_apply' φ]
  let U_E : Set E := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' W'
  have hU_E_open : IsOpen U_E :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hW'_open
  let S : Set E := extChartAt I x '' K_x
  have hS_sub : S ⊆ U_E := by
    rintro _ ⟨y, hy, rfl⟩
    have hy_src : y ∈ (extChartAt I x).source := (hV_sub (hK_sub hy)).2
    refine ⟨(extChartAt I x).map_source hy_src, ?_⟩
    change (extChartAt I x).symm (extChartAt I x y) ∈ W'
    rw [(extChartAt I x).left_inv hy_src]; exact hK_W' hy
  let g : E → E := fun u ↦ u - extChartAt I x (φ^[m + 1] ((extChartAt I x).symm u))
  have hg_diff : ∀ u ∈ U_E, DifferentiableAt ℝ g u := fun u hu ↦ by
    have hsrc : (φ ^ (m +
      1)).toContMDiffMap ((extChartAt I x).symm u) ∈ (extChartAt I x).source := by
      change (φ ^ (m + 1)) ((extChartAt I x).symm u) ∈ (extChartAt I x).source
      rw [Diffeomorph.coe_pow]; exact (hV_sub hu.2.2).2
    have hcd := (ContMDiffMap.contDiffWithinAt_extChartAt (I := I) (J := I)
      (φ ^ (m + 1)).toContMDiffMap (x := x) (y := x) (w := u) hu.1 hsrc).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hu.1)
    have hfn : (fun w ↦ extChartAt I x (φ^[m + 1] ((extChartAt I x).symm w))) =
        (extChartAt I x ∘ (φ ^ (m + 1)).toContMDiffMap ∘ (extChartAt I x).symm) := by
      funext w; change extChartAt I x (φ^[m + 1] ((extChartAt I x).symm w)) =
        extChartAt I x ((φ ^ (m + 1)) ((extChartAt I x).symm w)); rw [Diffeomorph.coe_pow]
    exact differentiableAt_id.sub (hfn ▸ hcd.differentiableAt (by simp))
  have hdense := TauCeti.dense_setOf_forall_surjective_fderiv (s := S) (f := g)
    (fun u hu ↦ hg_diff u (hS_sub hu)) rfl
  have hsub_nhds : ((fun v : ball (0 : E) δ ↦ ψ v * φ) ⁻¹' U_cur) ∈
      𝓝 (⟨0, mem_ball_self hδ⟩ : ball (0 : E) δ) :=
    (hU_cur.preimage (hψ_cont.mul continuous_const)).mem_nhds (by
      change ψ ⟨0, mem_ball_self hδ⟩ * φ ∈ U_cur
      rw [hψ0, ← Diffeomorph.one_def, one_mul]; exact hφ_cur)
  obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp hsub_nhds
  obtain ⟨w, hw_ball, hw_reg⟩ :=
    hdense.inter_open_nonempty _ isOpen_ball ⟨0, mem_ball_self (lt_min hr hδ)⟩
  let v : ball (0 : E) δ := ⟨w, ball_subset_ball (min_le_right r δ) hw_ball⟩
  refine ⟨v, hball_sub (by
      change dist w 0 < r; exact (mem_ball.mp hw_ball).trans_le (min_le_left r δ)),
    fun y hy hfix ↦ ?_⟩
  have hy_src : y ∈ (extChartAt I x).source := (hV_sub (hK_sub hy)).2
  let u : E := extChartAt I x y
  have huS : u ∈ S := ⟨y, hy, rfl⟩
  have huU : u ∈ U_E := hS_sub huS
  have hgu : g u = w := by
    have h1 : extChartAt I x (φ^[m + 1] y) + w = u := by
      rw [← (hψ_trans v (φ^[m + 1] y) (horb y hy).2).2, ← hiter_eq v y (hK_W' hy), hfix]
    have h2 : g u = u - extChartAt I x (φ^[m + 1] y) := by
      simp only [g, u, (extChartAt I x).left_inv hy_src]
    rw [h2, ← h1]; abel
  have hbij_neg : Function.Bijective (-fderiv ℝ g u) := by
    have hbij := (bijective_iff_surjective_clm _).mpr (hw_reg u huS hgu)
    exact ⟨fun a b hab ↦ hbij.1 (neg_inj.mp hab), fun b ↦
      let ⟨a, ha⟩ := hbij.2 (-b); ⟨a, by change -(fderiv ℝ g u a) = b; rw [ha, neg_neg]⟩⟩
  have hev_chart :
      (extChartAt I x ∘ (((ψ v * φ) ^ (m + 1) : M ≃ₘ^∞⟮I, I⟯ M) : M → M) ∘ (extChartAt I x).symm)
        =ᶠ[𝓝 u] fun z : E ↦ z - g z + w := by
    filter_upwards [hU_E_open.mem_nhds huU] with z hz
    simp only [Function.comp_apply, Diffeomorph.coe_pow]
    rw [hiter_eq v ((extChartAt I x).symm z) hz.2,
      (hψ_trans v (φ^[m + 1] ((extChartAt I x).symm z)) hz.2.2).2]
    simp only [g]; abel
  have hfd_chart : fderivWithin ℝ
      (extChartAt I x ∘ (((ψ v * φ) ^ (m + 1) : M ≃ₘ^∞⟮I, I⟯ M) : M → M) ∘ (extChartAt I x).symm)
      (extChartAt I x).target u - ContinuousLinearMap.id ℝ E = -fderiv ℝ g u := by
    have hfd : HasFDerivAt (fun z : E ↦ z - g z + w)
        (ContinuousLinearMap.id ℝ E - fderiv ℝ g u) u :=
      ((hasFDerivAt_id u).sub (hg_diff u huU).hasFDerivAt).add_const w
    rw [fderivWithin_of_isOpen (isOpen_extChartAt_target x) huU.1, hev_chart.fderiv_eq, hfd.fderiv]
    abel
  have hres := (bijective_mfderiv_sub_id_iff_fderivWithin_extChartAt (I := I)
    ((ψ v * φ) ^ (m + 1)) hy_src (by rw [Diffeomorph.coe_pow]; exact hfix)).mpr
    (by rw [hfd_chart]; exact hbij_neg)
  dsimp only [NondegAt]; rw [← mfderiv_diffeo_pow_eq_iterate (ψ v * φ) (m + 1) y]; exact hres

private lemma step_sard_nondegenerate {N m : ℕ} (hm : m < N)
    {U_φ : Set (M ≃ₘ^∞⟮I, I⟯ M)}
    (hU_φ :
      let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
      IsOpen U_φ)
    {φ₁ : M ≃ₘ^∞⟮I, I⟯ M} (hφ₁U : φ₁ ∈ U_φ) (hφ₁ : PeriodicInvariant I N m φ₁) :
    ∃ φ₂ ∈ U_φ, PeriodicInvariant I N m φ₂ ∧ IsNondegeneratePeriodicUpTo I φ₂ (m + 1) := by
  classical
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
  have hnd_m : IsNondegeneratePeriodicUpTo I φ₁ m := fun x k hk1 hkm hx ↦
    bijective_sub_id_of_pow_one (hφ₁.1 x k hk1 hkm hx 1 le_rfl (by omega))
  let Per_m : Set M := {y : M | ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ φ₁^[k] y = y}
  have hPer_fin : Per_m.Finite := finite_periodicPts_of_isNondegeneratePeriodicUpTo φ₁ m hnd_m
  obtain ⟨U_per, hU_per_open, hφ₁_per, hper_pres⟩ :=
    exists_nhds_preserve_periodic (I := I) φ₁ m hnd_m
  have hgood_per : ∀ z ∈ Per_m, φ₁^[m + 1] z = z → NondegAt I φ₁ (m + 1) z := by
    rintro z ⟨k, hk1, hkm, hfk⟩ hfm
    obtain ⟨p, hp1, hpk, hfp, _, hdvd⟩ := exists_minimal_period_dvd hk1 hfk
    obtain ⟨q, hq⟩ := hdvd (m + 1) hfm
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
    have hcomm : q * p = m + 1 := by linarith
    have hbij := hφ₁.1 z p hp1 (hpk.trans hkm) hfp q hq1 (by omega)
    dsimp only [NondegAt] at hbij ⊢
    rw [← hcomm]
    let Ap : TangentSpace I z →L[ℝ] TangentSpace I z := mfderiv I I (φ₁^[p]) z
    have hEq : (mfderiv I I (φ₁^[q * p]) z : TangentSpace I z →L[ℝ] TangentSpace I z) = Ap ^ q :=
      (mfderiv_iterate_mul φ₁ hfp q).2
    rwa [hEq]
  let IsGood (x : M) : Prop := φ₁^[m + 1] x = x → NondegAt I φ₁ (m + 1) x
  have hcov_all : ∀ x : M,
      ∃ (K : Set M) (U_orb : Set (M ≃ₘ^∞⟮I, I⟯ M)) (O_x : Set M),
        IsCompact K ∧ x ∈ interior K ∧ IsOpen U_orb ∧ φ₁ ∈ U_orb ∧ IsOpen O_x ∧ Per_m ⊆ O_x ∧
        (IsGood x → ∀ y ∈ K, φ₁^[m + 1] y = y → NondegAt I φ₁ (m + 1) y) ∧
        (¬ IsGood x → ∀ φ ∈ U_orb, ∀ U_cur : Set (M ≃ₘ^∞⟮I, I⟯ M), IsOpen U_cur → φ ∈ U_cur →
          ∃ φ' ∈ U_cur, (∀ y : M, φ y ∈ O_x → φ' y = φ y) ∧
            ∀ y ∈ K, φ'^[m + 1] y = y → NondegAt I φ' (m + 1) y) := fun x ↦ by
    by_cases hg : IsGood x
    · by_cases hfix : φ₁^[m + 1] x = x
      · obtain ⟨W, _, hW_open, hxW, _, hφ₁U', huniq⟩ :=
          exists_unique_fixed_ball (I := I) φ₁ (m + 1) hfix (hg hfix)
        obtain ⟨K, hK_comp, hKW, hxK⟩ := exists_compact_nhds_subset I hW_open hxW
        refine ⟨K, univ, univ, hK_comp, hxK, isOpen_univ, trivial, isOpen_univ, subset_univ _,
          fun _ y hy hfy ↦ ?_, fun h ↦ absurd hg h⟩
        rw [huniq φ₁ hφ₁U' y (hKW hy) x hxW hfy hfix]; exact hg hfix
      · obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, hfxV₂, hdisj⟩ := t2_separation (Ne.symm hfix)
        obtain ⟨K, hK_comp, hKV, hxK⟩ := exists_compact_nhds_subset I
          (hV₁.inter (hV₂.preimage (φ₁.continuous.iterate (m + 1)))) ⟨hxV₁, hfxV₂⟩
        refine ⟨K, univ, univ, hK_comp, hxK, isOpen_univ, trivial, isOpen_univ, subset_univ _,
          fun _ y hy hfy ↦ ?_, fun h ↦ absurd hg h⟩
        exfalso; have hy2 : φ₁^[m + 1] y ∈ V₂ := (hKV hy).2; rw [hfy] at hy2
        exact Set.disjoint_left.mp hdisj (hKV hy).1 hy2
    · have hfix : φ₁^[m + 1] x = x := by by_contra hne; exact hg fun h ↦ absurd h hne
      have hx_not_per : x ∉ Per_m := fun hmem ↦ hg (hgood_per x hmem)
      let S_x : Set M := Per_m ∪ ((Finset.Icc 1 m : Set ℕ).image fun j ↦ φ₁^[j] x)
      have hx_not_S : x ∉ S_x := by
        rintro (h1 | ⟨j, hj, hfj⟩)
        · exact hx_not_per h1
        · rw [Finset.mem_coe, Finset.mem_Icc] at hj; exact hx_not_per ⟨j, hj.1, hj.2, hfj⟩
      obtain ⟨U_x, O_x, hU_x, hO_x, hxU, hSO, hdisj⟩ :=
        exists_disjoint_open_of_finite (hPer_fin.union ((Finset.finite_toSet _).image _)) hx_not_S
      obtain ⟨V_x, δ, hδ, ψ, hV_open, hxV, hV_sub, hψ0, hψ_cont, hψ_supp, hψ_trans⟩ :=
        exists_chartTranslationDiffeo (I := I) x hU_x hxU
      let W_good : Set M :=
        V_x ∩ (⋂ j ∈ Finset.Icc 1 m, (φ₁^[j]) ⁻¹' O_x) ∩ (φ₁^[m + 1]) ⁻¹' V_x
      have hxW : x ∈ W_good :=
        ⟨⟨hxV, mem_iInter₂.mpr fun j hj ↦ hSO (Or.inr ⟨j, hj, rfl⟩)⟩,
          by change φ₁^[m + 1] x ∈ V_x; rwa [hfix]⟩
      obtain ⟨K, hK_comp, hKW, hxK⟩ := exists_compact_nhds_subset I
        ((hV_open.inter (isOpen_biInter_finset fun j _ ↦
          hO_x.preimage (φ₁.continuous.iterate j))).inter
          (hV_open.preimage (φ₁.continuous.iterate (m + 1)))) hxW
      let U_orb : Set (M ≃ₘ^∞⟮I, I⟯ M) :=
        (⋂ j ∈ Finset.Icc 1 m, {φ : M ≃ₘ^∞⟮I, I⟯ M | ∀ y ∈ K, φ^[j] y ∈ O_x}) ∩
          {φ : M ≃ₘ^∞⟮I, I⟯ M | ∀ y ∈ K, φ^[m + 1] y ∈ V_x}
      refine ⟨K, U_orb, O_x, hK_comp, hxK,
        (isOpen_biInter_finset fun j _ ↦
          isOpen_forall_mem_open_of_isCompact (I := I) (M := M) j hK_comp hO_x).inter
          (isOpen_forall_mem_open_of_isCompact (I := I) (M := M) (m + 1) hK_comp hV_open),
        ⟨mem_iInter₂.mpr fun j hj y hy ↦ mem_iInter₂.mp (hKW hy).1.2 j hj,
          fun y hy ↦ (hKW hy).2⟩, hO_x, subset_union_left.trans hSO, fun h ↦ absurd h hg,
        fun _ φ hφ U_cur hU_cur hφ_cur ↦ ?_⟩
      obtain ⟨v, hv_cur, hv_nd⟩ := local_sard_clean_compact (I := I) m φ x hO_x hdisj
        hV_open hV_sub (hKW.trans (inter_subset_left.trans inter_subset_left)) hδ ψ hψ0
        hψ_cont hψ_supp hψ_trans hU_cur hφ_cur
        (fun y hy ↦ ⟨fun j hj1 hjm ↦
          mem_iInter₂.mp hφ.1 j (Finset.mem_Icc.mpr ⟨hj1, hjm⟩) y hy, hφ.2 y hy⟩)
      exact ⟨ψ v * φ, hv_cur, fun y hyO ↦ hψ_supp v (φ y) (Set.disjoint_right.mp hdisj hyO), hv_nd⟩
  choose K U_orb O_x hcov using hcov_all
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ interior (K x))
    (fun _ ↦ isOpen_interior) (fun x _ ↦ mem_iUnion.mpr ⟨x, (hcov x).2.1⟩)
  let t_good : Finset M := t.filter (fun x ↦ IsGood x)
  let t_bad : Finset M := t.filter (fun x ↦ ¬ IsGood x)
  let K_good : Set M := ⋃ x ∈ t_good, K x
  have hK_good_comp : IsCompact K_good := t_good.finite_toSet.isCompact_biUnion fun x _ ↦ (hcov x).1
  let U_base : Set (M ≃ₘ^∞⟮I, I⟯ M) := U_φ ∩ U_per ∩ ⋂ x ∈ t_bad, U_orb x
  have hU_base_open : IsOpen U_base :=
    (hU_φ.inter hU_per_open).inter (isOpen_biInter_finset fun x _ ↦ (hcov x).2.2.1)
  have hφ₁_base : φ₁ ∈ U_base := ⟨⟨hφ₁U, hφ₁_per⟩, mem_iInter₂.mpr fun x _ ↦ (hcov x).2.2.2.1⟩
  have hind : ∀ s : Finset M, s ⊆ t_bad →
      ∃ φ ∈ U_base, (∃ O : Set M, IsOpen O ∧ Per_m ⊆ O ∧ ∀ y ∈ O, φ y = φ₁ y) ∧
        ∀ y ∈ K_good ∪ ⋃ x ∈ s, K x, φ^[m + 1] y = y → NondegAt I φ (m + 1) y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨φ₁, hφ₁_base, ⟨univ, isOpen_univ, subset_univ _, fun _ _ ↦ rfl⟩, fun y hy hfy ↦ ?_⟩
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] at hy
      obtain ⟨x, hx, hyK⟩ := mem_iUnion₂.mp hy
      exact (hcov x).2.2.2.2.2.2.1 (Finset.mem_filter.mp hx).2 y hyK hfy
    | @insert x s _ ih =>
      intro hsub
      have hx_bad : x ∈ t_bad := hsub (Finset.mem_insert_self x s)
      obtain ⟨φ, hφ_base, ⟨O, hO_open, hPerO, hO_agree⟩, hφ_nd⟩ :=
        ih ((Finset.subset_insert x s).trans hsub)
      let K_prev : Set M := K_good ∪ ⋃ z ∈ s, K z
      have hK_prev_comp : IsCompact K_prev :=
        hK_good_comp.union (s.finite_toSet.isCompact_biUnion fun z _ ↦ (hcov z).1)
      let U_cur : Set (M ≃ₘ^∞⟮I, I⟯ M) :=
        U_base ∩ {ψ : M ≃ₘ^∞⟮I, I⟯ M | ∀ y ∈ K_prev, ψ^[m + 1] y = y → NondegAt I ψ (m + 1) y}
      obtain ⟨φ', hφ'_cur, hφ'_agree, hφ'_Kx⟩ :=
        (hcov x).2.2.2.2.2.2.2 (Finset.mem_filter.mp hx_bad).2 φ
          (mem_iInter₂.mp hφ_base.2 x hx_bad) U_cur
          (hU_base_open.inter (isOpen_nondegenerate_on_compact (I := I) (m + 1) hK_prev_comp))
          ⟨hφ_base, hφ_nd⟩
      refine ⟨φ', hφ'_cur.1, ⟨O ∩ φ₁ ⁻¹' O_x x,
          hO_open.inter ((hcov x).2.2.2.2.1.preimage φ₁.continuous), fun y hy ↦ ?_, fun y hy ↦ ?_⟩,
        fun y hy hfy ↦ ?_⟩
      · obtain ⟨k, hk1, hkm, hfk⟩ := hy
        exact ⟨hPerO ⟨k, hk1, hkm, hfk⟩, (hcov x).2.2.2.2.2.1 ⟨k, hk1, hkm, by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfk]⟩⟩
      · have h1 := hO_agree y hy.1
        exact (hφ'_agree y (by rw [h1]; exact hy.2)).trans h1
      · rcases hy with hy_good | hy_ins
        · exact hφ'_cur.2 y (Or.inl hy_good) hfy
        · obtain ⟨z, hz, hyK⟩ := mem_iUnion₂.mp hy_ins
          rcases Finset.mem_insert.mp hz with rfl | hzs
          · exact hφ'_Kx y hyK hfy
          · exact hφ'_cur.2 y (Or.inr (mem_iUnion₂.mpr ⟨z, hzs, hyK⟩)) hfy
  obtain ⟨φ₂, hφ₂_base, ⟨O, hO_open, hPerO, hO_agree⟩, hφ₂_nd⟩ := hind t_bad Subset.rfl
  have hinv_m : PeriodicInvariant I N m φ₂ := periodicInvariant_of_agree_on_open hφ₁ hO_open hPerO
    hO_agree (hper_pres φ₂ hφ₂_base.1.2 fun y hy ↦ hO_agree y (hPerO hy))
  refine ⟨φ₂, hφ₂_base.1.1, hinv_m, fun x k hk1 hkm hfx ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
  · exact bijective_sub_id_of_pow_one
      (hinv_m.1 x k hk1 (Nat.lt_succ_iff.mp hlt) hfx 1 le_rfl (by omega))
  · obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
    refine hφ₂_nd x ?_ hfx
    by_cases hgz : IsGood z
    · exact Or.inl (mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨hzt, hgz⟩, interior_subset hxz⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨hzt, hgz⟩, interior_subset hxz⟩)

private lemma orbit_linear_perturb {N m : ℕ} (hm : m < N)
    {U_φ : Set (M ≃ₘ^∞⟮I, I⟯ M)}
    (hU_φ :
      let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
      IsOpen U_φ)
    {φ : M ≃ₘ^∞⟮I, I⟯ M} (hφU : φ ∈ U_φ) (hinv : PeriodicInvariant I N m φ)
    (hnd : IsNondegeneratePeriodicUpTo I φ (m + 1))
    {x : M} (hx_fix : φ^[m + 1] x = x)
    (hx_min : ∀ j : ℕ, 1 ≤ j → j < m + 1 → φ^[j] x ≠ x) :
    ∃ φ' ∈ U_φ, PeriodicInvariant I N m φ' ∧ IsNondegeneratePeriodicUpTo I φ' (m + 1) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ m + 1 → {y : M | φ'^[k] y = y} = {y : M | φ^[k] y = y}) ∧
      (∀ j : ℕ, GoodMinPer I N (m + 1) φ' (φ^[j] x)) ∧
      (∀ y : M, (∃ k : ℕ, 1 ≤ k ∧ k ≤ m + 1 ∧ φ^[k] y = y) →
        (∀ j : ℕ, y ≠ φ^[j] x) →
        (mfderiv I I (φ'^[m + 1]) y : TangentSpace I y →L[ℝ] TangentSpace I y) =
          (mfderiv I I (φ^[m + 1]) y : TangentSpace I y →L[ℝ] TangentSpace I y)) := by
  classical
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
  let Per : Set M := {y : M | ∃ k : ℕ, 1 ≤ k ∧ k ≤ m + 1 ∧ φ^[k] y = y}
  have hPer_fin : Per.Finite := finite_periodicPts_of_isNondegeneratePeriodicUpTo φ (m + 1) hnd
  obtain ⟨U_per, hU_per_open, hφ_per, hper_pres⟩ :=
    exists_nhds_preserve_periodic (I := I) φ (m + 1) hnd
  obtain ⟨U_x, O_rest, hU_x, hO_rest, hxU, hS_O, hdisj⟩ :=
    exists_disjoint_open_of_finite (S := Per \ {x}) (hPer_fin.subset sdiff_subset) (fun h ↦ h.2 rfl)
  let A : E →L[ℝ] E := mfderiv I I (φ^[m + 1]) x
  let Ainv : E →L[ℝ] E := mfderiv I I ((φ ^ (m + 1)).symm) x
  have hAinv_comp : Ainv.comp A = ContinuousLinearMap.id ℝ E := by
    have h1 := mfderiv_diffeo_comp_symm (φ ^ (m + 1)) x
    have hfix' : (φ ^ (m + 1)) x = x := by rw [Diffeomorph.coe_pow]; exact hx_fix
    ext v
    have hv := DFunLike.congr_fun h1 v
    rw [hfix'] at hv
    change Ainv (mfderiv I I (φ ^ (m + 1)) x v) = v at hv
    have h2 : mfderiv I I (φ ^ (m + 1)) x v = A v :=
      DFunLike.congr_fun (mfderiv_diffeo_pow_eq_iterate φ (m + 1) x) v
    rwa [h2] at hv
  obtain ⟨C, α, hbad_fin⟩ := exists_cyclic_nonresonant_add_smul A N
  let B : E →L[ℝ] E := C.comp Ainv
  obtain ⟨V_x, δ, hδ, τ, hV_open, hxV, _, hτ0, hτ_cont, hτ_supp, hτ_fix, hτ_lin⟩ :=
    exists_chartLinearDiffeo (I := I) x hU_x hxU B
  have hnhds : ((fun t : ball (0 : ℝ) δ ↦ τ t * φ) ⁻¹' (U_φ ∩ U_per)) ∈
      𝓝 (⟨0, mem_ball_self hδ⟩ : ball (0 : ℝ) δ) :=
    ((hU_φ.inter hU_per_open).preimage (hτ_cont.mul continuous_const)).mem_nhds (by
      change τ ⟨0, mem_ball_self hδ⟩ * φ ∈ U_φ ∩ U_per
      rw [hτ0, ← Diffeomorph.one_def, one_mul]; exact ⟨hφU, hφ_per⟩)
  obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨t₀, ht₀_Ioo, ht₀_good⟩ := ((Set.Ioo_infinite (lt_min hr hδ)).sdiff hbad_fin).nonempty
  have ht₀_good' : Function.Bijective (A + t₀ • C) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ N →
        Function.Bijective ((A + t₀ • C) ^ k - ContinuousLinearMap.id ℝ E)) ∧
      Function.Injective (fun v : E ↦ fun j : Fin (Module.finrank ℝ E) ↦
        α (((A + t₀ • C) ^ j.val) v)) := by by_contra hnot; exact ht₀_good hnot
  let t : ball (0 : ℝ) δ := ⟨t₀, by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht₀_Ioo.1]
    exact ht₀_Ioo.2.trans_le (min_le_right r δ)⟩
  let φ' : M ≃ₘ^∞⟮I, I⟯ M := τ t * φ
  have hφ'_tgt : φ' ∈ U_φ ∩ U_per := hball_sub (by
    change dist t₀ 0 < r; rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_Ioo.1]
    exact ht₀_Ioo.2.trans_le (min_le_left r δ))
  have hagree_Per : ∀ y ∈ Per, φ' y = φ y := fun y hy ↦ by
    change τ t (φ y) = φ y
    by_cases hfy : φ y = x
    · rw [hfy, hτ_fix]
    · obtain ⟨k, hk1, hkm, hfk⟩ := hy
      exact hτ_supp t (φ y) (Set.disjoint_right.mp hdisj (hS_O ⟨⟨k, hk1, hkm, by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfk]⟩, hfy⟩))
  have hfix_eq : ∀ k, 1 ≤ k → k ≤ m + 1 → {y : M | φ'^[k] y = y} = {y : M | φ^[k] y = y} :=
    hper_pres φ' hφ'_tgt.2 hagree_Per
  have hiter_Per : ∀ y ∈ Per, ∀ j : ℕ, φ'^[j] y = φ^[j] y := fun y hy j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      obtain ⟨k, hk1, hkm, hfk⟩ := hy
      exact hagree_Per (φ^[j] y) ⟨k, hk1, hkm, by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfk]⟩
  let O_φ : Set M := φ ⁻¹' O_rest
  have hO_φ_open : IsOpen O_φ := hO_rest.preimage φ.continuous
  have hO_φ_agree : ∀ y ∈ O_φ, φ' y = φ y := fun y hy ↦
    hτ_supp t (φ y) (Set.disjoint_right.mp hdisj hy)
  have horb_not_x : ∀ y ∈ Per, (∀ j : ℕ, y ≠ φ^[j] x) → ∀ j : ℕ, φ^[j] y ∈ O_φ :=
    fun y hy hne j ↦ by
      obtain ⟨k, hk1, hkm, hfk⟩ := hy
      refine hS_O ⟨⟨k, hk1, hkm, by
        rw [← Function.iterate_succ_apply' φ, ← Function.iterate_add_apply, add_comm,
          Function.iterate_add_apply, hfk]⟩, fun heq ↦ ?_⟩
      have h1 : φ^[j + 1] y = x := by rwa [Function.iterate_succ_apply']
      have hmul : φ^[(j + 1) * k] y = y := (mfderiv_iterate_mul φ hfk (j + 1)).1
      exact hne ((j + 1) * k - (j + 1)) (by
        rw [← h1, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right (j + 1) hk1), hmul])
  have hinv_m : PeriodicInvariant I N m φ' := by
    refine periodicInvariant_of_agree_on_open hinv hO_φ_open (fun y ⟨k, hk1, hkm, hfk⟩ ↦ ?_)
      hO_φ_agree (fun k hk1 hkm ↦ hfix_eq k hk1 (by omega))
    refine horb_not_x y ⟨k, hk1, by omega, hfk⟩ (fun j hj ↦ ?_) 0
    subst hj
    have hinj : Function.Injective (φ : M → M) := φ.injective
    have hfx : φ^[k] x = x := (hinj.iterate j) (by
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfk])
    exact hx_min k hk1 (by omega) hfx
  have hmf_τ : (mfderiv I I (τ t) x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + t₀ • B := by
    have hconj := (τ t).contMDiff.mdifferentiableAt (by simp) |>.mfderiv_eq_fderiv_extChartAt_conj
      (hτ_fix t)
    let u₀ : E := extChartAt I x x
    have hU_E_open := (continuousOn_extChartAt_symm (I := I) x).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := I) x) hV_open
    have hev : (extChartAt I x ∘ (τ t : M → M) ∘ (extChartAt I x).symm) =ᶠ[𝓝 u₀]
        fun u : E ↦ u + t₀ • B (u - u₀) := by
      filter_upwards [hU_E_open.mem_nhds ⟨mem_extChartAt_target x,
        by simpa [u₀] using hxV⟩] with u hu
      simp only [Function.comp_apply]
      rw [(hτ_lin t ((extChartAt I x).symm u) hu.2).2, (extChartAt I x).right_inv hu.1]
    have hfd : HasFDerivAt (fun u : E ↦ u + t₀ • B (u - u₀))
        (ContinuousLinearMap.id ℝ E + t₀ • B) u₀ := by
      have h2 : HasFDerivAt (fun u : E ↦ B (u - u₀)) B u₀ := by
        simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
          B.hasFDerivAt.comp u₀ ((hasFDerivAt_id u₀).sub_const u₀)
      exact (hasFDerivAt_id u₀).add (h2.const_smul t₀)
    change mfderiv I I (τ t) x = ContinuousLinearMap.id ℝ E + t₀ • B
    rw [hconj, hev.fderiv_eq, hfd.fderiv]
  have hmf_x : (mfderiv I I (φ'^[m + 1]) x : E →L[ℝ] E) = A + t₀ • C := by
    have hx_ev_m : (φ'^[m] : M → M) =ᶠ[𝓝 x] (φ^[m] : M → M) :=
      iterate_eventuallyEq_of_agree_on_open hO_φ_open hO_φ_agree fun j hj ↦
        hS_O ⟨⟨m + 1, by omega, le_rfl, by
          rw [← Function.iterate_succ_apply' φ, ← Function.iterate_add_apply, add_comm,
            Function.iterate_add_apply, hx_fix]⟩,
          by rw [← Function.iterate_succ_apply' φ]; exact hx_min (j + 1) (by omega) (by omega)⟩
    have hx_ev_m1 : (φ'^[m + 1] : M → M) =ᶠ[𝓝 x] ((τ t : M → M) ∘ φ^[m + 1]) := by
      filter_upwards [hx_ev_m] with y hy
      rw [Function.iterate_succ_apply', Function.comp_apply, Function.iterate_succ_apply']
      change τ t (φ (φ'^[m] y)) = τ t (φ (φ^[m] y)); rw [hy]
    have hcomp := mfderiv_comp x (g := (τ t : M → M)) (f := φ^[m + 1])
      ((τ t).contMDiff.mdifferentiableAt (by simp)) ((mdifferentiable_diffeo_iterate φ (m + 1)) x)
    ext v
    have h1 : mfderiv I I (φ'^[m + 1]) x v = mfderiv I I ((τ t : M → M) ∘ φ^[m + 1]) x v :=
      DFunLike.congr_fun hx_ev_m1.mfderiv_eq v
    change mfderiv I I (φ'^[m + 1]) x v = (A + t₀ • C) v
    rw [h1, DFunLike.congr_fun hcomp v, ContinuousLinearMap.comp_apply, hx_fix]
    have h3 : mfderiv I I (τ t) x (A v) = (ContinuousLinearMap.id ℝ E + t₀ • B) (A v) :=
      DFunLike.congr_fun hmf_τ (A v)
    have h4 : Ainv (A v) = v := DFunLike.congr_fun hAinv_comp v
    change mfderiv I I (τ t) x (A v) = (A + t₀ • C) v
    rw [h3]
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply, B,
      ContinuousLinearMap.comp_apply, h4]
    rfl
  have horb_good : ∀ j : ℕ, GoodMinPer I N (m + 1) φ' (φ^[j] x) := fun j ↦ by
    have hx_fix' : φ'^[m + 1] x = x :=
      (hiter_Per x ⟨m + 1, by omega, le_rfl, hx_fix⟩ (m + 1)).trans hx_fix
    have hy_eq : φ'^[j] x = φ^[j] x := hiter_Per x ⟨m + 1, by omega, le_rfl, hx_fix⟩ j
    obtain ⟨_, hLR, hRL, hAy⟩ := mfderiv_iterate_conj φ' hx_fix' j
    rw [hy_eq] at hLR hRL hAy
    let y : M := φ^[j] x
    let D : TangentSpace I x →L[ℝ] TangentSpace I y := mfderiv I I (φ'^[j]) x
    let Dinv : TangentSpace I y →L[ℝ] TangentSpace I x := mfderiv I I ((φ' ^ j).symm) y
    let Ax : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ'^[m + 1]) x
    let Ay : TangentSpace I y →L[ℝ] TangentSpace I y := mfderiv I I (φ'^[m + 1]) y
    have hAy' : Ay = D.comp (Ax.comp Dinv) := hAy
    let AxE : E →L[ℝ] E := Ax
    have hAx' : AxE = A + t₀ • C := hmf_x
    refine ⟨fun r hr1 hrN ↦ ?_, (α : TangentSpace I x →L[ℝ] ℝ).comp Dinv, fun v₁ v₂ hv ↦ ?_⟩
    · have hsub : Ay ^ r - ContinuousLinearMap.id ℝ (TangentSpace I y) =
          D.comp ((Ax ^ r - ContinuousLinearMap.id ℝ (TangentSpace I x)).comp Dinv) := by
        rw [hAy', clm_conj_pow D Dinv hLR hRL Ax r]; ext v
        simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub]
        rw [show D (Dinv v) = v from DFunLike.congr_fun hLR v]
      change Function.Bijective ⇑(Ay ^ r - ContinuousLinearMap.id ℝ (TangentSpace I y))
      rw [hsub, bijective_conj_iff D Dinv hLR hRL]
      change Function.Bijective ⇑(AxE ^ r - ContinuousLinearMap.id ℝ E)
      rw [hAx']; exact ht₀_good'.2.1 r hr1 (by nlinarith)
    · apply (Function.LeftInverse.injective (g := D) fun v ↦ DFunLike.congr_fun hLR v)
      apply ht₀_good'.2.2; ext i
      have hi : α (Dinv ((Ay ^ i.val) v₁)) = α (Dinv ((Ay ^ i.val) v₂)) := congr_fun hv i
      rw [hAy', clm_conj_pow D Dinv hLR hRL Ax i.val] at hi
      simp only [ContinuousLinearMap.comp_apply,
        show Dinv (D ((Ax ^ i.val) (Dinv v₁))) = (Ax ^ i.val) (Dinv v₁) from
          DFunLike.congr_fun hRL _,
        show Dinv (D ((Ax ^ i.val) (Dinv v₂))) = (Ax ^ i.val) (Dinv v₂) from
          DFunLike.congr_fun hRL _]
        at hi
      change α (((A + t₀ • C) ^ i.val) (Dinv v₁)) = α (((A + t₀ • C) ^ i.val) (Dinv v₂))
      rw [← hAx']; exact hi
  have hother : ∀ y ∈ Per, (∀ j : ℕ, y ≠ φ^[j] x) →
      (mfderiv I I (φ'^[m + 1]) y : TangentSpace I y →L[ℝ] TangentSpace I y) =
        (mfderiv I I (φ^[m + 1]) y : TangentSpace I y →L[ℝ] TangentSpace I y) := fun y hy hne ↦
    mfderiv_eq_of_eventuallyEq I
      (iterate_eventuallyEq_of_agree_on_open hO_φ_open hO_φ_agree fun j _ ↦ horb_not_x y hy hne j)
  have hnd' : IsNondegeneratePeriodicUpTo I φ' (m + 1) := fun y k hk1 hkm hfy ↦ by
    rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
    · exact bijective_sub_id_of_pow_one
        (hinv_m.1 y k hk1 (Nat.lt_succ_iff.mp hlt) hfy 1 le_rfl (by omega))
    · have hfy₀ : φ^[m + 1] y = y := by
        have hy : y ∈ {z : M | φ'^[m + 1] z = z} := hfy
        rwa [hfix_eq (m + 1) (by omega) le_rfl] at hy
      by_cases horb : ∃ j : ℕ, y = φ^[j] x
      · obtain ⟨j, rfl⟩ := horb
        exact bijective_sub_id_of_pow_one ((horb_good j).1 1 le_rfl (by omega))
      · push Not at horb; dsimp only
        rw [hother y ⟨m + 1, by omega, le_rfl, hfy₀⟩ horb]
        exact hnd y (m + 1) (by omega) le_rfl hfy₀
  exact ⟨φ', hφ'_tgt.1, hinv_m, hnd', hfix_eq, horb_good, hother⟩

private lemma step_linear_cyclic_nonresonant {N m : ℕ} (hm : m < N)
    {U_φ : Set (M ≃ₘ^∞⟮I, I⟯ M)}
    (hU_φ :
      let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
      IsOpen U_φ) :
    ∀ n : ℕ, ∀ φ ∈ U_φ, PeriodicInvariant I N m φ →
      IsNondegeneratePeriodicUpTo I φ (m + 1) → (BadMinPerSet I N (m + 1) φ).ncard ≤ n →
      ∃ φ' ∈ U_φ, PeriodicInvariant I N (m + 1) φ' := by
  classical
  intro n
  induction n with
  | zero =>
    intro φ hφU hinv hnd hcard
    have hBad_fin : (BadMinPerSet I N (m + 1) φ).Finite :=
      (finite_periodicPts_of_isNondegeneratePeriodicUpTo φ (m + 1) hnd).subset
        fun x hx ↦ ⟨m + 1, by omega, le_rfl, hx.1⟩
    have hBad_empty : BadMinPerSet I N (m + 1) φ = ∅ :=
      (Set.ncard_eq_zero hBad_fin).mp (Nat.eq_zero_of_le_zero hcard)
    have hgood_all : ∀ x : M, φ^[m + 1] x = x →
        (∀ j : ℕ, 1 ≤ j → j < m + 1 → φ^[j] x ≠ x) → GoodMinPer I N (m + 1) φ x :=
      fun x hx hmin ↦ by
        by_contra hnot
        have hxBad : x ∈ BadMinPerSet I N (m + 1) φ := ⟨hx, hmin, hnot⟩
        rwa [hBad_empty] at hxBad
    refine ⟨φ, hφU, fun x k hk1 hkm hfk r hr1 hrN ↦ ?_, fun x p hp1 hpm hfp hmin ↦ ?_⟩
    · rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
      · exact hinv.1 x k hk1 (Nat.lt_succ_iff.mp hlt) hfk r hr1 hrN
      · by_cases hmin : ∀ j : ℕ, 1 ≤ j → j < m + 1 → φ^[j] x ≠ x
        · exact (hgood_all x hfk hmin).1 r hr1 hrN
        · push Not at hmin; obtain ⟨j, hj1, hjm, hfj⟩ := hmin
          obtain ⟨p, hp1, hpj, hfp, _, hdvd⟩ := exists_minimal_period_dvd hj1 hfj
          obtain ⟨q, hq⟩ := hdvd (m + 1) hfk
          have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
          let Ap : TangentSpace I x →L[ℝ] TangentSpace I x := mfderiv I I (φ^[p]) x
          have hEq : (mfderiv I I (φ^[m + 1]) x : TangentSpace I x →L[ℝ] TangentSpace I x) =
              Ap ^ q := by
            rw [show m + 1 = q * p by linarith]; exact (mfderiv_iterate_mul φ hfp q).2
          have hbij := hinv.1 x p hp1 (by omega) hfp (q * r) (Nat.mul_pos hq1 hr1) (by nlinarith)
          dsimp only at hbij ⊢; rw [hEq, ← pow_mul]; exact hbij
    · rcases Nat.lt_or_eq_of_le hpm with hlt | rfl
      · exact hinv.2 x p hp1 (Nat.lt_succ_iff.mp hlt) hfp hmin
      · exact (hgood_all x hfp hmin).2
  | succ n ih =>
    intro φ hφU hinv hnd hcard
    have hBad_fin : (BadMinPerSet I N (m + 1) φ).Finite :=
      (finite_periodicPts_of_isNondegeneratePeriodicUpTo φ (m + 1) hnd).subset
        fun x hx ↦ ⟨m + 1, by omega, le_rfl, hx.1⟩
    by_cases hempty : BadMinPerSet I N (m + 1) φ = ∅
    · exact ih φ hφU hinv hnd (by rw [hempty, Set.ncard_empty]; exact Nat.zero_le n)
    · obtain ⟨x, hxBad⟩ := Set.ne_empty_iff_nonempty.mp hempty
      obtain ⟨φ', hφ'U, hinv', hnd', hfix_eq, horb_good, hother⟩ :=
        orbit_linear_perturb (I := I) hm hU_φ hφU hinv hnd hxBad.1 hxBad.2.1
      have hssub : BadMinPerSet I N (m + 1) φ' ⊂ BadMinPerSet I N (m + 1) φ := by
        refine ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
        · have hfy : φ^[m + 1] y = y := by
            have h1 : y ∈ {z : M | φ'^[m + 1] z = z} := hy.1
            rwa [hfix_eq (m + 1) (by omega) le_rfl] at h1
          have hmin : ∀ j : ℕ, 1 ≤ j → j < m + 1 → φ^[j] y ≠ y := fun j hj1 hjm hfj ↦ by
            have h1 : y ∈ {z : M | φ^[j] z = z} := hfj
            rw [← hfix_eq j hj1 (by omega)] at h1; exact hy.2.1 j hj1 hjm h1
          have hnot_orb : ∀ j : ℕ, y ≠ φ^[j] x := fun j hj ↦ by
            subst hj; exact hy.2.2 (horb_good j)
          refine ⟨hfy, hmin, fun hgood ↦ hy.2.2 ?_⟩
          have hmf := hother y ⟨m + 1, by omega, le_rfl, hfy⟩ hnot_orb
          dsimp only [GoodMinPer] at hgood ⊢; rwa [hmf]
        · have h0 := horb_good 0; simp only [Function.iterate_zero, id_eq] at h0
          exact (heq.symm ▸ hxBad : x ∈ BadMinPerSet I N (m + 1) φ').2.2 h0
      exact ih φ' hφ'U hinv' hnd' (by have := Set.ncard_lt_ncard hssub hBad_fin; omega)

/-- **Density of generic periodic points**: on a compact boundaryless smooth manifold `M`,
the set of smooth diffeomorphisms whose periodic points up to period `N` are all nondegenerate
and have cyclic return differentials at every minimal-period orbit is dense in the weak Whitney
topology. -/
theorem dense_hasGenericPeriodicPoints (N : ℕ) :
    let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
    Dense {φ : M ≃ₘ^∞⟮I, I⟯ M | HasGenericPeriodicPoints I φ N} := by
  let _ := Diffeomorph.weakWhitneyTopology (I := I) (J := I) (n := ∞) (M := M) (N := M)
  have hind : ∀ m : ℕ, m ≤ N → Dense {φ : M ≃ₘ^∞⟮I, I⟯ M | PeriodicInvariant I N m φ} := fun m ↦ by
    induction m with
    | zero =>
      intro _; convert dense_univ using 1
      ext φ; simp only [PeriodicInvariant, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨fun _ k hk1 hk0 ↦ by omega, fun _ p hp1 hp0 ↦ by omega⟩
    | succ m ih =>
      intro hm; rw [dense_iff_inter_open]; intro U_φ hU_φ hU_ne
      obtain ⟨φ₁, hφ₁U, hφ₁⟩ :=
        (dense_iff_inter_open.mp (ih (Nat.le_of_succ_le hm))) U_φ hU_φ hU_ne
      obtain ⟨φ₂, hφ₂U, hφ₂_inv, hφ₂_nd⟩ :=
        step_sard_nondegenerate (I := I) (Nat.lt_of_succ_le hm) hU_φ hφ₁U hφ₁
      exact step_linear_cyclic_nonresonant (I := I) (Nat.lt_of_succ_le hm) hU_φ _ φ₂ hφ₂U
        hφ₂_inv hφ₂_nd le_rfl
  refine (hind N le_rfl).mono ?_
  intro φ hφ; exact ⟨fun x k hk1 hkN hfx ↦
    bijective_sub_id_of_pow_one (hφ.1 x k hk1 hkN hfx 1 le_rfl (by omega)), hφ.2⟩

end Density

end Dynamics
