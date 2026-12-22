/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Symbol
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Homogeneous Differential Identity for $\mathbb{C}$-Elliptic First-Order Operators

Under standard Lean axioms, for finite-dimensional real inner product spaces `E`, `V`, `W` and a
$\mathbb{C}$-elliptic constant-coefficient symbol `A : E →L[ℝ] (V →L[ℝ] W)`, this module defines
fixed-order multi-indices `PaperLib.OperatorBV.multiIndicesEq` and pointwise iterated coordinate
derivatives `PaperLib.OperatorBV.iteratedCoordDerivFun`, establishes their `C^∞`, compact-support,
linear-composition, affine-rescaling, and Haar integration-by-parts API, and proves
`PaperLib.OperatorBV.IsCEllipticSymbol.exists_homogeneous_deriv_identity`: there exist `L ≥ 1` and
`C α β : W →L[ℝ] V` recovering every `L`-th coordinate derivative `∂^α u` of a smooth map `u : E →
V` from `(L - 1)`-st coordinate derivatives `∂^β (firstOrderApply A u)`.

## Main declarations

* `PaperLib.OperatorBV.multiIndicesEq`, `PaperLib.OperatorBV.multiIndicesEq_def`,
  `PaperLib.OperatorBV.mem_multiIndicesEq`.
* `PaperLib.OperatorBV.iteratedCoordDerivFun`, `PaperLib.OperatorBV.iteratedCoordDerivFun_def`,
  `PaperLib.OperatorBV.iteratedCoordDerivFun_zero`,
  `PaperLib.OperatorBV.iteratedCoordDerivFun_single`,
  `PaperLib.OperatorBV.contDiff_iteratedCoordDerivFun`,
  `PaperLib.OperatorBV.iteratedCoordDerivFun_add_single`,
  `PaperLib.OperatorBV.iteratedCoordDerivFun_add`,
  `PaperLib.OperatorBV.hasCompactSupport_iteratedCoordDerivFun`,
  `PaperLib.OperatorBV.iteratedCoordDerivFun_comp_clm`,
  `PaperLib.OperatorBV.iteratedCoordDerivFun_comp_affine`,
  `PaperLib.OperatorBV.integral_smul_iteratedCoordDerivFun_eq`.
* `PaperLib.OperatorBV.IsCEllipticSymbol.exists_homogeneous_deriv_identity`.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped ContDiff InnerProductSpace IsMulCommutative Matrix

open OperatorBV

namespace PaperLib.OperatorBV

/-! ### Section 1: Fixed-Order Multi-Indices -/

section MultiIndices

/-- The finite set of multi-indices `α : Fin d → ℕ` of total order `∑ i, α i = n`. -/
def multiIndicesEq (d n : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1)).filter fun α ↦ ∑ i, α i = n

/-- Definitional expansion of `multiIndicesEq`. -/
theorem multiIndicesEq_def (d n : ℕ) :
    multiIndicesEq d n =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1)).filter fun α ↦ ∑ i, α i = n := (rfl)

/-- Membership characterization for `multiIndicesEq`. -/
@[simp, grind =] theorem mem_multiIndicesEq {d n : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndicesEq d n ↔ ∑ i, α i = n := by
  rw [multiIndicesEq_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  exact Nat.lt_succ_of_le (h ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private theorem multiIndex_induction {d : ℕ} (P : (Fin d → ℕ) → Prop) (h0 : P 0)
    (hstep : ∀ α i, P α → P (α + Pi.single i 1)) (α : Fin d → ℕ) : P α := by
  classical
  suffices ∀ (n : ℕ) (β : Fin d → ℕ), (∑ i, β i = n) → P β from this (∑ i, α i) α rfl
  intro n; induction n with
  | zero =>
    intro β hβ; have hzero : β = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
      (hβ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    rwa [hzero]
  | succ n ih =>
    intro β hβ
    obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
      by_contra! hall; rw [Finset.sum_eq_zero fun i _ ↦ hall i] at hβ; omega
    let β' : Fin d → ℕ := Function.update β i (β i - 1)
    have hβ_eq : β = β' + Pi.single i 1 := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp only [β', Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
      · simp [β', hj]
    have hsum : ∑ j, β' j = n := by
      have h1 : ∑ j, β j = ∑ j, β' j + ∑ j, (Pi.single i 1 : Fin d → ℕ) j := by
        conv_lhs => rw [hβ_eq]; exact Finset.sum_add_distrib
      have h2 : ∑ j, (Pi.single i 1 : Fin d → ℕ) j = 1 := by simp [Pi.single_apply]
      omega
    rw [hβ_eq]; exact hstep β' i (ih β' hsum)
end MultiIndices

/-! ### Section 2: Pointwise Iterated Coordinate Derivatives for Smooth Functions -/

section LineDerivHelpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem contDiff_lineDeriv {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun x ↦ lineDeriv ℝ f x v) := by
  rw [show (fun x ↦ lineDeriv ℝ f x v) = fun x ↦ fderiv ℝ f x v from
    funext fun x ↦ (hf.differentiable (by simp) x).lineDeriv_eq_fderiv]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem contDiff_iterate_lineDeriv {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) (k : ℕ) :
    ContDiff ℝ ∞ ((fun h : E → F ↦ fun x ↦ lineDeriv ℝ h x v)^[k] f) := by
  induction k with | zero => exact hf | succ k ih =>
    rw [Function.iterate_succ_apply']; exact contDiff_lineDeriv ih v

private theorem lineDeriv_comm {f : E → F} (hf : ContDiff ℝ ∞ f) (v w x : E) :
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y w) x v = lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y v) x w := by
  have h1 : (fun y ↦ lineDeriv ℝ f y w) = fun y ↦ fderiv ℝ f y w :=
    funext fun y ↦ (hf.differentiable (by simp) y).lineDeriv_eq_fderiv
  have h2 : (fun y ↦ lineDeriv ℝ f y v) = fun y ↦ fderiv ℝ f y v :=
    funext fun y ↦ (hf.differentiable (by simp) y).lineDeriv_eq_fderiv
  have hfd_at : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hw : HasFDerivAt (fun y ↦ fderiv ℝ f y w)
      ((ContinuousLinearMap.apply ℝ F w).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp x hfd_at
  have hv : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x hfd_at
  rw [h1, h2, (hw.hasLineDerivAt v).lineDeriv, (hv.hasLineDerivAt w).lineDeriv]
  exact second_derivative_symmetric (fun y ↦ (hf.differentiable (by simp) y).hasFDerivAt) hfd_at v w

private theorem lineDeriv_iterate_comm {f : E → F} (hf : ContDiff ℝ ∞ f) (v w : E) (k : ℕ) :
    (fun x ↦ lineDeriv ℝ ((fun h : E → F ↦ fun y ↦ lineDeriv ℝ h y w)^[k] f) x v) =
      (fun h : E → F ↦ fun y ↦ lineDeriv ℝ h y w)^[k] (fun y ↦ lineDeriv ℝ f y v) := by
  induction k with | zero => rfl | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    funext x; rw [lineDeriv_comm (contDiff_iterate_lineDeriv hf w k) v w x, ih]

private theorem hasCompactSupport_lineDeriv {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (v : E) : HasCompactSupport (fun x ↦ lineDeriv ℝ f x v) := by
  have hsub : tsupport (fun x ↦ lineDeriv ℝ f x v) ⊆ tsupport f := by
    rw [show (fun x ↦ lineDeriv ℝ f x v) = fun x ↦ fderiv ℝ f x v from
      funext fun x ↦ (hf.differentiable (by simp) x).lineDeriv_eq_fderiv]
    exact (closure_mono fun x hx ↦
      Function.mem_support.mpr fun h0 ↦ Function.mem_support.mp hx (by simp [h0])).trans
      (tsupport_fderiv_subset ℝ)
  exact HasCompactSupport.of_support_subset_isCompact hfc.isCompact (subset_closure.trans hsub)
end LineDerivHelpers

section IteratedCoordDerivFun

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pointwise iterated coordinate directional derivative `∂^α f` along `stdOrthonormalBasis ℝ E`,
matching the fold order of `OperatorBV.iteratedCoordDeriv`. -/
def iteratedCoordDerivFun (α : Fin (Module.finrank ℝ E) → ℕ) (f : E → F) : E → F :=
  (List.finRange (Module.finrank ℝ E)).foldr
    (fun i g ↦ (fun h : E → F ↦ fun x ↦ lineDeriv ℝ h x (stdOrthonormalBasis ℝ E i))^[α i] g) f

/-- Definitional expansion of `iteratedCoordDerivFun`. -/
theorem iteratedCoordDerivFun_def (α : Fin (Module.finrank ℝ E) → ℕ) (f : E → F) :
    iteratedCoordDerivFun α f =
      (List.finRange (Module.finrank ℝ E)).foldr
        (fun i g ↦ (fun h : E → F ↦ fun x ↦ lineDeriv ℝ h x (stdOrthonormalBasis ℝ E i))^[α i] g)
        f := (rfl)

private theorem list_foldr_congr {ι β : Type*} (l : List ι) {F₁ F₂ : ι → β → β} (b : β)
    (h : ∀ x ∈ l, F₁ x = F₂ x) : l.foldr F₁ b = l.foldr F₂ b := by
  induction l with | nil => rfl | cons a _ ih =>
    simp only [List.foldr_cons, h a List.mem_cons_self,
      ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

private theorem foldr_iterate_zero {ι β : Type*} (D : ι → β → β) (l : List ι) (b : β) :
    l.foldr (fun k g ↦ (D k)^[0] g) b = b := by
  induction l with | nil => rfl | cons _ _ ih => simpa only [List.foldr_cons,
    Function.iterate_zero_apply] using ih

/-- Zero multi-index derivative is the identity. -/
@[simp, grind =] theorem iteratedCoordDerivFun_zero (f : E → F) :
    iteratedCoordDerivFun (0 : Fin (Module.finrank ℝ E) → ℕ) f = f :=
  foldr_iterate_zero (fun j h x ↦ lineDeriv ℝ h x (stdOrthonormalBasis ℝ E j)) (List.finRange _) f

/-- Single-coordinate derivative `iteratedCoordDerivFun (Pi.single i 1)`. -/
@[simp] theorem iteratedCoordDerivFun_single (i : Fin (Module.finrank ℝ E)) (f : E → F) :
    iteratedCoordDerivFun (Pi.single i 1) f =
      fun x ↦ lineDeriv ℝ f x (stdOrthonormalBasis ℝ E i) := by
  classical
  rw [iteratedCoordDerivFun_def]
  let D : Fin (Module.finrank ℝ E) → (E → F) → (E → F) :=
    fun j h x ↦ lineDeriv ℝ h x (stdOrthonormalBasis ℝ E j)
  suffices h : ∀ (l : List (Fin (Module.finrank ℝ E))), l.Nodup → i ∈ l →
      l.foldr (fun k g ↦ (D k)^[(Pi.single i 1 : Fin (Module.finrank ℝ E) → ℕ) k] g) f = D i f from
    h (List.finRange _) (List.nodup_finRange _) (List.mem_finRange i)
  intro l hnd hi; induction l with
  | nil => simp at hi
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, htl_nd⟩
    rcases List.mem_cons.mp hi with rfl | hitl
    · have hzero : tl.foldr
          (fun k g ↦ (D k)^[(Pi.single i 1 : Fin (Module.finrank ℝ E) → ℕ) k] g) f =
          tl.foldr (fun k g ↦ (D k)^[0] g) f := list_foldr_congr tl f fun k hk ↦ by
        have hki : k ≠ i := fun h0 ↦ ha_not (h0 ▸ hk); simp [hki]
      rw [List.foldr_cons, hzero, foldr_iterate_zero, Pi.single_eq_same, Function.iterate_one]
    · have hai : a ≠ i := fun h0 ↦ ha_not (h0 ▸ hitl)
      rw [List.foldr_cons, Pi.single_eq_of_ne hai, Function.iterate_zero_apply, ih htl_nd hitl]

/-- Iterated coordinate derivatives preserve `C^∞` smoothness. -/
theorem contDiff_iteratedCoordDerivFun (α : Fin (Module.finrank ℝ E) → ℕ) {f : E → F}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (iteratedCoordDerivFun α f) := by
  rw [iteratedCoordDerivFun_def]
  suffices ∀ l : List (Fin (Module.finrank ℝ E)), ContDiff ℝ ∞ (l.foldr (fun i g ↦
      (fun h : E → F ↦ fun x ↦ lineDeriv ℝ h x (stdOrthonormalBasis ℝ E i))^[α i] g) f) from
    this _
  intro l
  induction l with | nil => exact hf | cons a _ ih => exact contDiff_iterate_lineDeriv ih _ _

/-- Adding a unit multi-index `Pi.single i 1` applies `lineDeriv` along `stdOrthonormalBasis ℝ E i`
for smooth functions. -/
theorem iteratedCoordDerivFun_add_single (α : Fin (Module.finrank ℝ E) → ℕ)
    (i : Fin (Module.finrank ℝ E)) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    iteratedCoordDerivFun (α + Pi.single i 1) f =
      fun x ↦ lineDeriv ℝ (iteratedCoordDerivFun α f) x (stdOrthonormalBasis ℝ E i) := by
  classical
  let D : Fin (Module.finrank ℝ E) → (E → F) → (E → F) :=
    fun j h x ↦ lineDeriv ℝ h x (stdOrthonormalBasis ℝ E j)
  suffices h : ∀ (l : List (Fin (Module.finrank ℝ E))), l.Nodup → i ∈ l →
      l.foldr (fun k g ↦ (D k)^[((α + Pi.single i 1 : Fin (Module.finrank ℝ E) → ℕ) k)] g) f =
        D i (l.foldr (fun k g ↦ (D k)^[α k] g) f) from
    h (List.finRange _) (List.nodup_finRange _) (List.mem_finRange i)
  have hcd_fold : ∀ l : List (Fin (Module.finrank ℝ E)),
      ContDiff ℝ ∞ (l.foldr (fun k g ↦ (D k)^[α k] g) f) := fun l ↦ by
    induction l with | nil => exact hf | cons a _ ih => exact contDiff_iterate_lineDeriv ih _ (α a)
  intro l hnd hi; induction l with
  | nil => simp at hi
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, htl_nd⟩
    rcases List.mem_cons.mp hi with rfl | hitl
    · have heq : tl.foldr
          (fun k g ↦ (D k)^[((α + Pi.single i 1 : Fin (Module.finrank ℝ E) → ℕ) k)] g) f =
          tl.foldr (fun k g ↦ (D k)^[α k] g) f := list_foldr_congr tl f fun k hk ↦ by
        have hki : k ≠ i := fun h0 ↦ ha_not (h0 ▸ hk); simp [hki]
      rw [List.foldr_cons, heq, Pi.add_apply, Pi.single_eq_same, Function.iterate_succ_apply']; rfl
    · have hai : a ≠ i := fun h0 ↦ ha_not (h0 ▸ hitl)
      rw [List.foldr_cons, Pi.add_apply, Pi.single_eq_of_ne hai, add_zero, ih htl_nd hitl]
      conv_rhs => rw [List.foldr_cons]
      exact (lineDeriv_iterate_comm (hcd_fold tl) _ _ (α a)).symm

/-- Additivity of `iteratedCoordDerivFun` in the multi-index for smooth functions. -/
theorem iteratedCoordDerivFun_add (α β : Fin (Module.finrank ℝ E) → ℕ) {f : E → F}
    (hf : ContDiff ℝ ∞ f) :
    iteratedCoordDerivFun (α + β) f = iteratedCoordDerivFun α (iteratedCoordDerivFun β f) := by
  refine multiIndex_induction
    (fun γ ↦ iteratedCoordDerivFun (γ + β) f = iteratedCoordDerivFun γ (iteratedCoordDerivFun β f))
    (by rw [zero_add, iteratedCoordDerivFun_zero]) (fun γ i ih ↦ ?_) α
  rw [add_assoc, add_comm (Pi.single i 1), ← add_assoc, iteratedCoordDerivFun_add_single _ i hf, ih,
    iteratedCoordDerivFun_add_single γ i (contDiff_iteratedCoordDerivFun β hf)]

/-- Iterated coordinate derivatives preserve compact support on `C^∞` functions. -/
theorem hasCompactSupport_iteratedCoordDerivFun (α : Fin (Module.finrank ℝ E) → ℕ) {f : E → F}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    HasCompactSupport (iteratedCoordDerivFun α f) := by
  refine multiIndex_induction (fun γ ↦ HasCompactSupport (iteratedCoordDerivFun γ f))
    (by simpa using hfc) (fun γ i ih ↦ ?_) α
  rw [iteratedCoordDerivFun_add_single γ i hf]
  exact hasCompactSupport_lineDeriv (contDiff_iteratedCoordDerivFun γ hf) ih _

/-- Iterated coordinate derivatives commute with postcomposition by a continuous linear map. -/
theorem iteratedCoordDerivFun_comp_clm (L : F →L[ℝ] G) (α : Fin (Module.finrank ℝ E) → ℕ)
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    iteratedCoordDerivFun α (fun x ↦ L (f x)) = fun x ↦ L (iteratedCoordDerivFun α f x) := by
  have hLf : ContDiff ℝ ∞ (fun x ↦ L (f x)) := L.contDiff.comp hf
  refine multiIndex_induction
    (fun γ ↦ iteratedCoordDerivFun γ (fun x ↦ L (f x)) = fun x ↦ L (iteratedCoordDerivFun γ f x))
    (by simp) (fun γ i ih ↦ ?_) α
  rw [iteratedCoordDerivFun_add_single γ i hLf, ih, iteratedCoordDerivFun_add_single γ i hf]
  funext x; have hcd := contDiff_iteratedCoordDerivFun γ hf
  have hfd : HasFDerivAt (fun y ↦ L (iteratedCoordDerivFun γ f y))
      (L.comp (fderiv ℝ (iteratedCoordDerivFun γ f) x)) x :=
    L.hasFDerivAt.comp x (hcd.differentiable (by simp) x).hasFDerivAt
  dsimp only; rw [(hfd.hasLineDerivAt _).lineDeriv, ContinuousLinearMap.comp_apply,
    (hcd.differentiable (by simp) x).lineDeriv_eq_fderiv]

private theorem sum_add_single {d : ℕ} (γ : Fin d → ℕ) (i : Fin d) :
    ∑ j, (γ + Pi.single i 1 : Fin d → ℕ) j = (∑ j, γ j) + 1 := by
  rw [Pi.add_def, Finset.sum_add_distrib]; simp [Pi.single_apply]

/-- Affine chain rule for `iteratedCoordDerivFun` (valid for all `t : ℝ`, including `t = 0`). -/
theorem iteratedCoordDerivFun_comp_affine (α : Fin (Module.finrank ℝ E) → ℕ) {f : E → F}
    (hf : ContDiff ℝ ∞ f) (x y : E) (t : ℝ) :
    iteratedCoordDerivFun α (fun z ↦ f ((1 - t) • x + t • z)) y =
      t ^ (∑ i, α i) • iteratedCoordDerivFun α f ((1 - t) • x + t • y) := by
  have hcomp_cd : ContDiff ℝ ∞ (fun z : E ↦ f ((1 - t) • x + t • z)) :=
    hf.comp (contDiff_const.add (contDiff_id.const_smul t))
  suffices ∀ γ z, iteratedCoordDerivFun γ (fun w ↦ f ((1 - t) • x + t • w)) z =
      t ^ (∑ i, γ i) • iteratedCoordDerivFun γ f ((1 - t) • x + t • z) from this α y
  refine multiIndex_induction _ (fun z ↦ by simp) (fun γ i ih z ↦ ?_)
  have hg_cd := contDiff_iteratedCoordDerivFun γ hf
  have haff_fd : HasFDerivAt (fun w : E ↦ (1 - t) • x + t • w)
      (t • ContinuousLinearMap.id ℝ E) z := by
    rw [← zero_add (t • ContinuousLinearMap.id ℝ E)]
    exact (hasFDerivAt_const ((1 - t) • x) z).add ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul t)
  have hfd : HasFDerivAt
      (fun w : E ↦ t ^ (∑ j, γ j) • iteratedCoordDerivFun γ f ((1 - t) • x + t • w))
      (t ^ (∑ j, γ j) • ((fderiv ℝ (iteratedCoordDerivFun γ f) ((1 - t) • x + t • z)).comp
        (t • ContinuousLinearMap.id ℝ E))) z :=
    ((hg_cd.differentiable (by simp) _).hasFDerivAt.comp z haff_fd).const_smul _
  rw [iteratedCoordDerivFun_add_single γ i hcomp_cd, funext ih]; dsimp only
  rw [(hfd.hasLineDerivAt _).lineDeriv, iteratedCoordDerivFun_add_single γ i hf, sum_add_single]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_smul, pow_succ]
  rw [(hg_cd.differentiable (by simp) _).lineDeriv_eq_fderiv]

/-- Iterated integration by parts for `iteratedCoordDerivFun` against an additive Haar measure. -/
theorem integral_smul_iteratedCoordDerivFun_eq [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (α : Fin (Module.finrank ℝ E) → ℕ) {φ : E → ℝ} {f : E → F}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hf : ContDiff ℝ ∞ f) :
    ∫ y, φ y • iteratedCoordDerivFun α f y ∂μ =
      (-1 : ℝ) ^ (∑ i, α i) • ∫ y, iteratedCoordDerivFun α φ y • f y ∂μ := by
  suffices ∀ γ, ∀ {ψ : E → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ y, ψ y • iteratedCoordDerivFun γ f y ∂μ =
        (-1 : ℝ) ^ (∑ i, γ i) • ∫ y, iteratedCoordDerivFun γ ψ y • f y ∂μ from this α hφ hφc
  refine multiIndex_induction _ (fun _ _ ↦ by simp) (fun γ i ih {ψ} hψ hψc ↦ ?_)
  set v := stdOrthonormalBasis ℝ E i; set g := iteratedCoordDerivFun γ f
  have hg := contDiff_iteratedCoordDerivFun γ hf; set ψ' : E → ℝ := fun y ↦ lineDeriv ℝ ψ y v
  have hψ'_cd := contDiff_lineDeriv hψ v; have hψ'_supp := hasCompactSupport_lineDeriv hψ hψc v
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := μ)
    (B := ContinuousLinearMap.lsmul ℝ ℝ (E := F))
    (f := ψ) (f' := ψ') (g := g) (g' := fun y ↦ lineDeriv ℝ g y v) (v := v)
    ((hψ'_cd.continuous.smul hg.continuous).integrable_of_hasCompactSupport hψ'_supp.smul_right)
    ((hψ.continuous.smul (contDiff_lineDeriv hg v).continuous).integrable_of_hasCompactSupport
      hψc.smul_right)
    ((hψ.continuous.smul hg.continuous).integrable_of_hasCompactSupport hψc.smul_right)
    (fun y _ ↦ by have h := (hψ.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt v
                  rwa [← (hψ.differentiable (by simp) y).lineDeriv_eq_fderiv] at h)
    (fun y _ ↦ by have h := (hg.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt v
                  rwa [← (hg.differentiable (by simp) y).lineDeriv_eq_fderiv] at h)
  simp only [ContinuousLinearMap.lsmul_apply] at hibp
  rw [iteratedCoordDerivFun_add_single γ i hf]; change ∫ y, ψ y • lineDeriv ℝ g y v ∂μ = _
  rw [hibp, ih hψ'_cd hψ'_supp, sum_add_single, pow_succ', neg_one_mul, neg_smul,
    show iteratedCoordDerivFun γ ψ' = iteratedCoordDerivFun (γ + Pi.single i 1) ψ by
      rw [iteratedCoordDerivFun_add γ (Pi.single i 1) hψ, iteratedCoordDerivFun_single]]

end IteratedCoordDerivFun

/-! ### Section 3: Homogeneous Differential Identity for $\mathbb{C}$-Elliptic Symbols -/

section PolyHelpers

private theorem complexification_sum_re {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (f : ι → Complexification M) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum ({ toFun := Complexification.re, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    Complexification M →+ M) f s

private theorem complexification_sum_im {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (f : ι → Complexification M) : (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum ({ toFun := Complexification.im, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    Complexification M →+ M) f s

private theorem complexification_ofReal_sum {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (f : ι → M) : Complexification.ofReal (∑ i ∈ s, f i) =
      ∑ i ∈ s, Complexification.ofReal (f i) :=
  map_sum ({ toFun := Complexification.ofReal, map_zero' := by ext <;> simp,
             map_add' := fun _ _ ↦ by ext <;> simp } : M →+ Complexification M) f s

private theorem complexification_sum_orthonormal_eq_zero {M ι : Type*} [Fintype ι]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] (b : OrthonormalBasis ι ℝ M) {c : ι → ℂ}
    (hc : ∑ i, c i • Complexification.ofReal (b i) = 0) : c = 0 := funext fun i ↦ by
  have hre := congrArg (fun u ↦ ⟪b i, u.re⟫_ℝ) hc; have him := congrArg (fun u ↦ ⟪b i, u.im⟫_ℝ) hc
  simp only [complexification_sum_re, complexification_sum_im, Complexification.smul_re,
    Complexification.smul_im, Complexification.ofReal_re, Complexification.ofReal_im, smul_zero,
    sub_zero, add_zero, inner_sum, real_inner_smul_right, Complexification.zero_re,
    Complexification.zero_im, inner_zero_right] at hre him
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [b.inner_eq_zero hji.symm, mul_zero])
    (by simp), b.inner_eq_one, mul_one] at hre him; exact Complex.ext hre him

private theorem isHomogeneous_prod {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (deg : ι → ℕ) (hf : ∀ i ∈ s, (f i).IsHomogeneous (deg i)) :
    (∏ i ∈ s, f i).IsHomogeneous (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_C σ (1 : R)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isHomogeneous_det_of_degree_one {d N : ℕ}
    {M : Matrix (Fin N) (Fin N) (MvPolynomial (Fin d) ℝ)}
    (hM : ∀ i j, (M i j).IsHomogeneous 1) : M.det.IsHomogeneous N := by
  rw [Matrix.det_apply]; refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun τ _ ↦ ?_
  have hprod : (∏ j : Fin N, M (τ j) j).IsHomogeneous N := by
    simpa using isHomogeneous_prod Finset.univ (fun j ↦ M (τ j) j) (fun _ ↦ 1) fun j _ ↦ hM _ j
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h, hprod, hprod.neg]

private theorem isHomogeneous_adjugate_of_degree_one {d N : ℕ}
    {M : Matrix (Fin N) (Fin N) (MvPolynomial (Fin d) ℝ)}
    (hM : ∀ i j, (M i j).IsHomogeneous 1) (i j : Fin N) :
    (M.adjugate i j).IsHomogeneous (N - 1) := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun τ _ ↦ ?_
  have hterm : (∏ r : Fin N, M.updateRow j (Pi.single i 1) (τ r) r).IsHomogeneous (N - 1) := by
    by_cases hτ : τ i = j
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [hτ, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
      have heq : ∏ r ∈ Finset.univ.erase i, M.updateRow j (Pi.single i 1) (τ r) r =
          ∏ r ∈ Finset.univ.erase i, M (τ r) r := Finset.prod_congr rfl fun r hr ↦ by
        have hne : τ r ≠ j := fun h0 ↦ Finset.ne_of_mem_erase hr (τ.injective (h0.trans hτ.symm))
        simp [Matrix.updateRow_ne hne]
      have hcard : ∑ _r ∈ Finset.univ.erase i, (1 : ℕ) = N - 1 := by simp [Finset.card_erase_of_mem]
      rw [heq, ← hcard]; exact isHomogeneous_prod _ _ (fun _ ↦ 1) fun r _ ↦ hM (τ r) r
    · have h0 : ∏ r : Fin N, M.updateRow j (Pi.single i 1) (τ r) r = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (τ.symm j)) <| by
          have hne : τ.symm j ≠ i := fun h ↦ hτ (by rw [← h, Equiv.apply_symm_apply])
          simp [Matrix.updateRow_self, Pi.single_eq_of_ne hne]
      rw [h0]; exact MvPolynomial.isHomogeneous_zero _ _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h, hterm, hterm.neg]

private theorem isHomogeneous_eq_sum_multiIndicesEq {d n : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.IsHomogeneous n) :
    p = ∑ β ∈ multiIndicesEq d n, MvPolynomial.C (p.coeff (Finsupp.equivFunOnFinite.symm β)) *
        ∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (β i) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  have hsub : p.support ⊆ (multiIndicesEq d n).image (Finsupp.equivFunOnFinite.symm) := fun s hs ↦
    Finset.mem_image.mpr ⟨(s : Fin d → ℕ), mem_multiIndicesEq.mpr (by
      simpa [Finsupp.weight_apply,
        Finsupp.sum_fintype] using hp (MvPolynomial.mem_support_iff.mp hs)),
      by ext i; rfl⟩
  rw [Finset.sum_subset hsub (fun s _ hns ↦ by simp [MvPolynomial.notMem_support_iff.mp hns]),
    Finset.sum_image (fun _ _ _ _ h ↦ Finsupp.equivFunOnFinite.symm.injective h)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl

private theorem matrix_mul_actVec_rect {N k : ℕ} {R M : Type*} [CommSemiring R] [AddCommGroup M]
    [Module R M] (S : Subalgebra R (Module.End R M))
    (P : Matrix (Fin N) (Fin k) S) (Q : Matrix (Fin k) (Fin N) S) (u : Fin N → M) (j : Fin N) :
    ∑ j' : Fin N, S.val ((P * Q) j j') (u j') =
      ∑ r : Fin k, S.val (P j r) (∑ j' : Fin N, S.val (Q r j') (u j')) := by
  simp only [Matrix.mul_apply, map_sum, map_mul, LinearMap.sum_apply, mul_apply_eq_comp]
  rw [Finset.sum_comm]

private def smoothSubmodule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (E → ℝ) where
  carrier := { f : E → ℝ | ContDiff ℝ ∞ f }
  zero_mem' := by change ContDiff ℝ ∞ (0 : E → ℝ); exact contDiff_const
  add_mem' {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) := hf.add hg
  smul_mem' c {f} (hf : ContDiff ℝ ∞ f) := hf.const_smul c

private theorem mem_smoothSubmodule_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} : f ∈ smoothSubmodule E ↔ ContDiff ℝ ∞ f := Iff.rfl

private theorem eval_monomial_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Subalgebra ℝ (Module.End ℝ (smoothSubmodule E)))
    (ev : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ →+* S)
    (hX : ∀ i (f : smoothSubmodule E),
      (S.val (ev (MvPolynomial.X i)) f).val =
          fun x ↦ lineDeriv ℝ f.val x (stdOrthonormalBasis ℝ E i))
    (γ : Fin (Module.finrank ℝ E) → ℕ) (f : smoothSubmodule E) :
    (S.val (ev (∏ i, (MvPolynomial.X i) ^ (γ i))) f).val = iteratedCoordDerivFun γ f.val := by
  refine multiIndex_induction
    (fun δ ↦ (S.val (ev (∏ i, (MvPolynomial.X i) ^ (δ i))) f).val = iteratedCoordDerivFun δ f.val)
    (by simp [iteratedCoordDerivFun_zero]) (fun δ j ih ↦ ?_) γ
  have heq : ∏ i ∈ Finset.univ.erase j,
        (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) ^
          ((δ + Pi.single j 1 : Fin (Module.finrank ℝ E) → ℕ) i) =
      ∏ i ∈ Finset.univ.erase j,
        (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) ^ (δ i) :=
    Finset.prod_congr rfl fun i hi ↦ by have hne : i ≠ j := Finset.ne_of_mem_erase hi; simp [hne]
  have hprod : (∏ i, (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) ^
        ((δ + Pi.single j 1 : Fin (Module.finrank ℝ E) → ℕ) i)) =
      MvPolynomial.X j * ∏ i, (MvPolynomial.X i) ^ (δ i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ (MvPolynomial.X i : MvPolynomial _ ℝ) ^ (δ i)) (Finset.mem_univ j),
      Pi.add_apply, Pi.single_eq_same, pow_succ', heq]; ring
  rw [hprod, RingHom.map_mul, map_mul S.val, mul_apply_eq_comp, hX j, ih,
    iteratedCoordDerivFun_add_single δ j (mem_smoothSubmodule_iff.mp f.property)]
end PolyHelpers

section CEllipticIdentity

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private def symbolMatrix (A : E →L[ℝ] (V →L[ℝ] W)) :
    Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ V))
      (MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) :=
  ∑ i : Fin (Module.finrank ℝ E), (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) •
    Matrix.of fun r j ↦ MvPolynomial.C
      ⟪stdOrthonormalBasis ℝ W r, A (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ V j)⟫_ℝ

private theorem eval_symbolMatrix_mulVec_eq_zero_iff (A : E →L[ℝ] (V →L[ℝ] W))
    (z : Fin (Module.finrank ℝ E) → ℂ) (v : Fin (Module.finrank ℝ V) → ℂ) :
    complexSymbol A (∑ i, z i • Complexification.ofReal (stdOrthonormalBasis ℝ E i))
        (∑ j, v j • Complexification.ofReal (stdOrthonormalBasis ℝ V j)) = 0 ↔
      ((symbolMatrix A).map (MvPolynomial.aeval z).toRingHom) *ᵥ v = 0 := by
  let bE := stdOrthonormalBasis ℝ E; let bV := stdOrthonormalBasis ℝ V
  let bW := stdOrthonormalBasis ℝ W
  have hA_repr (i j) : Complexification.ofReal (A (bE i) (bV j)) =
      ∑ r : Fin (Module.finrank ℝ W),
        (⟪bW r, A (bE i) (bV j)⟫_ℝ : ℂ) • Complexification.ofReal (bW r) := by
    conv_lhs => rw [← bW.sum_repr' (A (bE i) (bV j))]
    rw [complexification_ofReal_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ext <;> simp
  have hcs : complexSymbol A (∑ i, z i • Complexification.ofReal (bE i))
        (∑ j, v j • Complexification.ofReal (bV j)) =
      ∑ r : Fin (Module.finrank ℝ W),
        (((symbolMatrix A).map (MvPolynomial.aeval z).toRingHom *ᵥ v) r) •
          Complexification.ofReal (bW r) := by
    rw [complexSymbol_sum_smul_ofReal]
    simp only [sum_apply, smul_apply, map_sum, map_smul, ContinuousLinearMap.complexify_ofReal,
      hA_repr, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, symbolMatrix, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_sum, map_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Complex.coe_algebraMap,
      Finset.sum_mul, Finset.sum_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by congr 1; ring
  rw [hcs]
  exact ⟨fun h0 ↦ complexification_sum_orthonormal_eq_zero bW h0, fun hv ↦ by rw [hv]; simp⟩

private theorem exists_homogeneous_leftInverse_polyMatrix {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsCEllipticSymbol A) (hN : Module.finrank ℝ V ≠ 0) (hd : Module.finrank ℝ E ≠ 0) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ α : Fin (Module.finrank ℝ E) → ℕ, (∑ i, α i = L) →
      ∃ P : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ W))
          (MvPolynomial (Fin (Module.finrank ℝ E)) ℝ),
        (∀ j r, (P j r).IsHomogeneous (L - 1)) ∧
        P * symbolMatrix A = (∏ i : Fin (Module.finrank ℝ E),
            (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) ^ (α i)) •
          (1 : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V))
            (MvPolynomial (Fin (Module.finrank ℝ E)) ℝ)) := by
  classical
  let d := Module.finrank ℝ E; let N := Module.finrank ℝ V; let k := Module.finrank ℝ W
  let M_mv := symbolMatrix A
  have hM_hom (r : Fin k) (j : Fin N) : (M_mv r j).IsHomogeneous 1 := by
    simp only [M_mv, symbolMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    exact MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun i _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_C _ _)
  let I : Ideal (MvPolynomial (Fin d) ℝ) :=
    Ideal.span (Set.range fun σ : Fin N ↪ Fin k ↦ (M_mv.submatrix σ id).det)
  have hzeroLocus : MvPolynomial.zeroLocus ℂ I ⊆ {(0 : Fin d → ℂ)} := by
    intro z hz; rw [Set.mem_singleton_iff]; by_contra hz0
    let ξ : Complexification E :=
      ∑ i : Fin d, z i • Complexification.ofReal (stdOrthonormalBasis ℝ E i)
    have hξ0 : ξ ≠ 0 := fun h0 ↦ hz0 (complexification_sum_orthonormal_eq_zero _ h0)
    have hinj : Function.Injective (M_mv.map (MvPolynomial.aeval z).toRingHom).mulVec := by
      change Function.Injective (M_mv.map (MvPolynomial.aeval z).toRingHom).mulVecLin
      rw [injective_iff_map_eq_zero]; intro v hv
      have hev := (eval_symbolMatrix_mulVec_eq_zero_iff A z v).mpr
        (by simpa [Matrix.mulVecLin_apply] using hv)
      exact complexification_sum_orthonormal_eq_zero (stdOrthonormalBasis ℝ V) <|
        (injective_iff_map_eq_zero (complexSymbol A ξ)).mp ((isCEllipticSymbol_iff A).mp hA ξ hξ0)
          _ hev
    have hli : LinearIndependent ℂ ((M_mv.map (MvPolynomial.aeval z).toRingHom)ᵀ).row :=
      Matrix.mulVec_injective_iff.mp hinj
    rw [Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero] at hli; obtain ⟨σ, hσ⟩ := hli
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose] at hσ
    have hdet0 :=
      (MvPolynomial.mem_zeroLocus_iff.mp hz) _ (Ideal.subset_span (Set.mem_range_self σ))
    change (MvPolynomial.aeval z).toRingHom ((M_mv.submatrix σ id).det) = 0 at hdet0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map] at hdet0; exact hσ hdet0
  have hm_ex : ∀ i : Fin d, ∃ m : ℕ, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ m ∈ I := by
    intro i; change (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ∈ I.radical
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℝ) (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz; obtain rfl := Set.mem_singleton_iff.mp (hzeroLocus hz); simp
  choose m hm using hm_ex; let L : ℕ := ∑ i : Fin d, m i + 1; refine ⟨L, by omega, fun α hα ↦ ?_⟩
  set mon : MvPolynomial (Fin d) ℝ :=
    ∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (α i)
  have hmon_hom : mon.IsHomogeneous L := by
    rw [← hα]
    exact isHomogeneous_prod Finset.univ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_X_pow i _
  have hmon_I : mon ∈ I := by
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, m i ≤ α i := by
      by_contra! hall
      have hsum : ∑ i : Fin d, (α i + 1) ≤ ∑ i : Fin d, m i := Finset.sum_le_sum fun i _ ↦ hall i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hsum
      have hα' : ∑ i : Fin d, α i = ∑ i : Fin d, m i + 1 := hα; have hd' : d ≠ 0 := hd; omega
    have hfact : mon = ((MvPolynomial.X i₀ : MvPolynomial (Fin d) ℝ) ^ (α i₀ - m i₀) *
          ∏ i ∈ Finset.univ.erase i₀, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (α i)) *
          (MvPolynomial.X i₀ : MvPolynomial (Fin d) ℝ) ^ (m i₀) := by
      dsimp only [mon]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        show (MvPolynomial.X i₀ : MvPolynomial (Fin d) ℝ) ^ (α i₀) =
          (MvPolynomial.X i₀) ^ (α i₀ - m i₀) * (MvPolynomial.X i₀) ^ (m i₀) from by
            rw [← pow_add, Nat.sub_add_cancel hi₀]]; ring
    rw [hfact]; exact I.mul_mem_left _ (hm i₀)
  rw [Submodule.mem_span_range_iff_exists_fun] at hmon_I; obtain ⟨c, hc⟩ := hmon_I
  have hdet_hom (σ : Fin N ↪ Fin k) : ((M_mv.submatrix σ id).det).IsHomogeneous N :=
    isHomogeneous_det_of_degree_one fun r j ↦ hM_hom (σ r) j
  have hhc : mon = ∑ σ : Fin N ↪ Fin k,
      MvPolynomial.homogeneousComponent L (c σ * (M_mv.submatrix σ id).det) := by
    have h1 := congrArg (MvPolynomial.homogeneousComponent L) hc.symm
    rw [MvPolynomial.homogeneousComponent_of_mem hmon_hom, map_sum] at h1
    simpa only [↓reduceIte, smul_eq_mul] using h1
  have hNL : N ≤ L := by
    by_contra hlt
    have hzero : mon = 0 := by
      rw [hhc]; exact Finset.sum_eq_zero fun σ _ ↦ by
        rw [(hdet_hom σ).homogeneousComponent_mul_right, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
    have heval := congrArg (MvPolynomial.eval (fun _ : Fin d ↦ (1 : ℝ))) hzero; simp [mon] at heval
  let q : (Fin N ↪ Fin k) → MvPolynomial (Fin d) ℝ :=
    fun σ ↦ MvPolynomial.homogeneousComponent (L - N) (c σ)
  have hmon_eq : mon = ∑ σ : Fin N ↪ Fin k, q σ * (M_mv.submatrix σ id).det := by
    rw [hhc]; exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [(hdet_hom σ).homogeneousComponent_mul_right, ite_eq_left_iff.mpr fun h ↦ absurd hNL h]
  let liftAdj (σ : Fin N ↪ Fin k) : Matrix (Fin N) (Fin k) (MvPolynomial (Fin d) ℝ) :=
    Matrix.of fun j r ↦ ∑ l : Fin N, if σ l = r then (M_mv.submatrix σ id).adjugate j l else 0
  have hlift_hom (σ : Fin N ↪ Fin k) (j : Fin N) (r : Fin k) :
      (liftAdj σ j r).IsHomogeneous (N - 1) := by
    dsimp only [liftAdj, Matrix.of_apply]
    refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun l _ ↦ ?_
    split_ifs
    · exact isHomogeneous_adjugate_of_degree_one (fun r' j' ↦ hM_hom (σ r') j') j l
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  have hlift_mul (σ : Fin N ↪ Fin k) : liftAdj σ * M_mv = (M_mv.submatrix σ id).det • 1 := by
    refine Matrix.ext fun j j' ↦ ?_
    simp only [Matrix.mul_apply, liftAdj, Matrix.of_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    have hsum : ∑ l : Fin N, ∑ r : Fin k,
          (if σ l = r then (M_mv.submatrix σ id).adjugate j l else 0) * M_mv r j' =
        ∑ l : Fin N, (M_mv.submatrix σ id).adjugate j l * (M_mv.submatrix σ id) l j' :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [Finset.sum_eq_single (σ l) (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]; simp
    rw [hsum]; change ((M_mv.submatrix σ id).adjugate * (M_mv.submatrix σ id)) j j' = _
    rw [Matrix.adjugate_mul]
  let P : Matrix (Fin N) (Fin k) (MvPolynomial (Fin d) ℝ) := ∑ σ : Fin N ↪ Fin k, q σ • liftAdj σ
  refine ⟨P, fun j r ↦ ?_, ?_⟩
  · have hdeg : (L - N) + (N - 1) = L - 1 := by omega
    rw [← hdeg]; simp only [P, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦
      (MvPolynomial.homogeneousComponent_isHomogeneous (L - N) (c σ)).mul (hlift_hom σ j r)
  · change P * M_mv = mon • 1; dsimp only [P]; rw [Matrix.sum_mul]
    have hterm (σ : Fin N ↪ Fin k) :
        (q σ • liftAdj σ) * M_mv = (q σ * (M_mv.submatrix σ id).det) • 1 := by
      rw [Matrix.smul_mul, hlift_mul, smul_smul]
    simp_rw [hterm, ← Finset.sum_smul, ← hmon_eq]

/-- **Homogeneous differential identity for $\mathbb{C}$-elliptic operators.**
If `A : E →L[ℝ] (V →L[ℝ] W)` is $\mathbb{C}$-elliptic, there exist an order `L ≥ 1` and
continuous linear maps `C α β : W →L[ℝ] V` such that every `L`-th coordinate derivative of a
smooth map `u : E → V` is a finite linear combination of `(L - 1)`-st coordinate derivatives of
`firstOrderApply A u`. -/
theorem IsCEllipticSymbol.exists_homogeneous_deriv_identity {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA : IsCEllipticSymbol A) :
    ∃ (L : ℕ) (C : (Fin (Module.finrank ℝ E) → ℕ) → (Fin (Module.finrank ℝ E) → ℕ) → (W →L[ℝ] V)),
      1 ≤ L ∧
      ∀ (u : E → V), ContDiff ℝ ∞ u →
        ∀ (α : Fin (Module.finrank ℝ E) → ℕ), (∑ i, α i = L) →
          ∀ x : E,
            iteratedCoordDerivFun α u x =
              ∑ β ∈ multiIndicesEq (Module.finrank ℝ E) (L - 1),
                C α β (iteratedCoordDerivFun β (firstOrderApply A u) x) := by
  classical
  let d := Module.finrank ℝ E; let N := Module.finrank ℝ V; let k := Module.finrank ℝ W
  by_cases hN : N = 0
  · refine ⟨1, fun _ _ ↦ 0, le_rfl, fun _ _ _ _ _ ↦ ?_⟩
    have _ : Subsingleton V := Module.finrank_zero_iff.mp hN; exact Subsingleton.elim _ _
  by_cases hd : d = 0
  · refine ⟨1, fun _ _ ↦ 0, le_rfl, fun _ _ α hα _ ↦ ?_⟩
    have h0 : ∑ i : Fin d, α i = 0 := Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
    dsimp only [d] at h0; omega
  obtain ⟨L, hL, hP_ex⟩ := exists_homogeneous_leftInverse_polyMatrix hA hN hd
  let bE := stdOrthonormalBasis ℝ E; let bV := stdOrthonormalBasis ℝ V
  let bW := stdOrthonormalBasis ℝ W
  let P_of : (Fin d → ℕ) → Matrix (Fin N) (Fin k) (MvPolynomial (Fin d) ℝ) := fun α ↦
    if h : ∑ i, α i = L then Classical.choose (hP_ex α h) else 0
  let C : (Fin d → ℕ) → (Fin d → ℕ) → (W →L[ℝ] V) := fun α β ↦
    ∑ j : Fin N, ∑ r : Fin k, ((P_of α j r).coeff (Finsupp.equivFunOnFinite.symm β)) •
      ((innerSL ℝ (bW r)).smulRight (bV j))
  have hC_inner (α β : Fin d → ℕ) (w : W) (j : Fin N) : ⟪bV j, C α β w⟫_ℝ =
      ∑ r : Fin k, ((P_of α j r).coeff (Finsupp.equivFunOnFinite.symm β)) * ⟪bW r, w⟫_ℝ := by
    simp only [C, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_sum, real_inner_smul_right]
    rw [Finset.sum_eq_single j (fun j' _ hjj' ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [bV.inner_eq_zero hjj'.symm, mul_zero, mul_zero]) (by simp)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [bV.inner_eq_one, mul_one]
  refine ⟨L, C, hL, fun u hu α hα x ↦ ?_⟩
  have hP_spec := Classical.choose_spec (hP_ex α hα)
  have hP_eq : P_of α = Classical.choose (hP_ex α hα) := by
    dsimp only [P_of]; rw [dite_eq_left_of_eq_true (eq_true hα)]
  have hP_hom : ∀ j r, (P_of α j r).IsHomogeneous (L - 1) := by rw [hP_eq]; exact hP_spec.1
  have hP_mul : P_of α * symbolMatrix A =
      (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (α i)) • 1 := by
    rw [hP_eq]; exact hP_spec.2
  let D : Fin d → Module.End ℝ (smoothSubmodule E) := fun i ↦
    { toFun := fun f ↦ ⟨fun y ↦ lineDeriv ℝ f.val y (bE i),
        mem_smoothSubmodule_iff.mpr (contDiff_lineDeriv (mem_smoothSubmodule_iff.mp f.property)
            (bE i))⟩
      map_add' := fun f g ↦ Subtype.ext <| funext fun y ↦ by
        have hf := mem_smoothSubmodule_iff.mp f.property; have hg :=
            mem_smoothSubmodule_iff.mp g.property
        change lineDeriv ℝ (fun z ↦ f.val z + g.val z) y (bE i) =
          lineDeriv ℝ f.val y (bE i) + lineDeriv ℝ g.val y (bE i)
        rw [(hf.add hg |>.differentiable (by simp) y).lineDeriv_eq_fderiv,
          fderiv_fun_add (hf.differentiable (by simp) y) (hg.differentiable (by simp) y), add_apply,
          (hf.differentiable (by simp) y).lineDeriv_eq_fderiv,
          (hg.differentiable (by simp) y).lineDeriv_eq_fderiv]
      map_smul' := fun c f ↦ Subtype.ext <| funext fun y ↦ by
        have hf := mem_smoothSubmodule_iff.mp f.property
        change lineDeriv ℝ (fun z ↦ c • f.val z) y (bE i) = c • lineDeriv ℝ f.val y (bE i)
        rw [((hf.const_smul c).differentiable (by simp) y).lineDeriv_eq_fderiv,
          fderiv_fun_const_smul (hf.differentiable (by simp) y), smul_apply,
          (hf.differentiable (by simp) y).lineDeriv_eq_fderiv] }
  have hcomm : (Set.range D).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; ext f y
    exact lineDeriv_comm (mem_smoothSubmodule_iff.mp f.property) (bE i) (bE j) y
  let S := Algebra.adjoin ℝ (Set.range D)
  let _ : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℝ hcomm
  let _ : CommSemiring S := { mul_comm := mul_comm }
  let evS : MvPolynomial (Fin d) ℝ →+* S := (MvPolynomial.aeval (R := ℝ) (S₁ := S)
    fun i ↦ ⟨D i, Algebra.subset_adjoin (Set.mem_range_self i)⟩).toRingHom
  have hX (i : Fin d) (f : smoothSubmodule E) :
      (S.val (evS (MvPolynomial.X i)) f).val = fun y ↦ lineDeriv ℝ f.val y (bE i) := by
    dsimp only [evS, D, bE]; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    rfl
  let u_vec : Fin N → smoothSubmodule E := fun j ↦
    ⟨fun y ↦ ⟪bV j, u y⟫_ℝ, mem_smoothSubmodule_iff.mpr ((innerSL ℝ (bV j)).contDiff.comp hu)⟩
  let Au_vec : Fin k → smoothSubmodule E := fun r ↦ ⟨fun y ↦ ⟪bW r, firstOrderApply A u y⟫_ℝ,
    mem_smoothSubmodule_iff.mpr ((innerSL ℝ (bW r)).contDiff.comp (contDiff_firstOrderApply A hu))⟩
  have hM_act (r : Fin k) : ∑ j : Fin N, S.val (evS (symbolMatrix A r j)) (u_vec j) = Au_vec r := by
    apply Subtype.ext; funext y
    have hterm (j : Fin N) : (S.val (evS (symbolMatrix A r j)) (u_vec j)).val y =
        ∑ i : Fin d, ⟪bW r, A (bE i) (bV j)⟫_ℝ * ⟪bV j, fderiv ℝ u y (bE i)⟫_ℝ := by
      have hM : evS (symbolMatrix A r j) = ∑ i : Fin d,
          ⟨D i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ *
            algebraMap ℝ S ⟪bW r, A (bE i) (bV j)⟫_ℝ := by
        dsimp only [evS, bE, bV, bW]
        simp only [symbolMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          map_sum, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C]; rfl
      rw [hM, map_sum, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_mul S.val, mul_apply_eq_comp]
      change lineDeriv ℝ (fun z ↦ ⟪bW r, A (bE i) (bV j)⟫_ℝ • ⟪bV j, u z⟫_ℝ) y (bE i) = _
      have hfd : HasFDerivAt (fun z ↦ ⟪bW r, A (bE i) (bV j)⟫_ℝ • ⟪bV j, u z⟫_ℝ)
          (⟪bW r, A (bE i) (bV j)⟫_ℝ • ((innerSL ℝ (bV j)).comp (fderiv ℝ u y))) y :=
        ((innerSL ℝ (bV j)).hasFDerivAt.comp y
          (hu.differentiable (by simp) y).hasFDerivAt).const_smul ⟪bW r, A (bE i) (bV j)⟫_ℝ
      rw [(hfd.hasLineDerivAt (bE i)).lineDeriv]; simp [smul_eq_mul]
    rw [Submodule.coe_sum, Finset.sum_apply]; simp_rw [hterm]; rw [Finset.sum_comm]
    change ∑ i : Fin d, ∑ j : Fin N, ⟪bW r, A (bE i) (bV j)⟫_ℝ * ⟪bV j, fderiv ℝ u y (bE i)⟫_ℝ =
      ⟪bW r, firstOrderApply A u y⟫_ℝ
    rw [firstOrderApply_def, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [← bV.sum_repr' (fderiv ℝ u y (bE i))]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcoord (j : Fin N) : ⟪bV j, iteratedCoordDerivFun α u x⟫_ℝ = ⟪bV j,
      ∑ β ∈ multiIndicesEq d (L - 1),
        C α β (iteratedCoordDerivFun β (firstOrderApply A u) x)⟫_ℝ := by
    set mon : MvPolynomial (Fin d) ℝ := ∏ i : Fin d, (MvPolynomial.X i) ^ (α i)
    have hdiag : S.val (evS mon) (u_vec j) = ∑ r : Fin k, S.val (evS (P_of α j r)) (Au_vec r) := by
      have hmul : (P_of α).map evS * (symbolMatrix A).map evS = (evS mon) • 1 := by
        rw [← Matrix.map_mul, hP_mul]; refine Matrix.ext fun a b ↦ ?_
        by_cases hab : a = b <;> simp [hab]
      have hL_eq : ∑ j' : Fin N,
          S.val (((P_of α).map evS * (symbolMatrix A).map evS) j j') (u_vec j') =
          S.val (evS mon) (u_vec j) := by
        rw [hmul, Finset.sum_eq_single j (fun j' _ hjj' ↦ by simp [Matrix.smul_apply, hjj'.symm])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
      rw [← hL_eq, matrix_mul_actVec_rect]
      exact Finset.sum_congr rfl fun r _ ↦ by simp only [Matrix.map_apply, hM_act r]
    have hval := congrArg (fun f : smoothSubmodule E ↦ f.val x) hdiag
    have hLHS : (S.val (evS mon) (u_vec j)).val x = ⟪bV j, iteratedCoordDerivFun α u x⟫_ℝ := by
      rw [eval_monomial_smooth S evS hX α (u_vec j)]
      exact congrFun (iteratedCoordDerivFun_comp_clm (innerSL ℝ (bV j)) α hu) x
    have hRHS_term (r : Fin k) : (S.val (evS (P_of α j r)) (Au_vec r)).val x =
        ∑ β ∈ multiIndicesEq d (L - 1), ((P_of α j r).coeff (Finsupp.equivFunOnFinite.symm β)) *
          ⟪bW r, iteratedCoordDerivFun β (firstOrderApply A u) x⟫_ℝ := by
      conv_lhs => rw [isHomogeneous_eq_sum_multiIndicesEq (hP_hom j r)]
      simp only [map_sum, map_mul, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [mul_apply_eq_comp]
      set cβ := (P_of α j r).coeff (Finsupp.equivFunOnFinite.symm β)
      have hC : S.val (evS (MvPolynomial.C cβ)) =
          algebraMap ℝ (Module.End ℝ (smoothSubmodule E)) cβ := by dsimp only [evS]; simp
      rw [hC, Module.algebraMap_end_apply]
      change cβ * (S.val (evS (∏ i : Fin d, (MvPolynomial.X i) ^ (β i))) (Au_vec r)).val x = _
      rw [eval_monomial_smooth S evS hX β (Au_vec r)]; congr 1
      exact congrFun
        (iteratedCoordDerivFun_comp_clm (innerSL ℝ (bW r)) β (contDiff_firstOrderApply A hu)) x
    rw [hLHS, Submodule.coe_sum, Finset.sum_apply] at hval; simp_rw [hRHS_term] at hval
    rw [hval, Finset.sum_comm, inner_sum]
    exact Finset.sum_congr rfl fun β _ ↦ (hC_inner α β _ j).symm
  rw [← bV.sum_repr' (iteratedCoordDerivFun α u x), ← bV.sum_repr' (∑ β ∈ multiIndicesEq d (L - 1),
    C α β (iteratedCoordDerivFun β (firstOrderApply A u) x))]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j]

end CEllipticIdentity

end PaperLib.OperatorBV
