/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import PaperLib.Analysis.FunctionSpace.ContDiffSpace.Basic

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.AELeOfIntegral
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Smooth Linear Differential Operators, Formal Adjoints, and Weak Hypoellipticity

This module defines smooth-coefficient linear differential operators on open subsets
$\Omega \subseteq \mathbb{R}^n$, their formal adjoints on test functions $\mathcal{D}(\Omega, F)$,
integration-by-parts duality, weak solutions, weak hypoellipticity, the smooth classical solution
kernel $\mathscr{H}(\Omega, P)$, and the fundamental lemma of the calculus of variations on
$\Omega$.

## Main declarations

- `MeasureTheory.coordIteratedDeriv`, `MeasureTheory.contDiffOn_coordIteratedDeriv`,
  `MeasureTheory.coordIteratedDeriv_congr_on`: iterated coordinate partial derivatives.
- `MeasureTheory.SmoothLinearDiffOp`, `MeasureTheory.SmoothLinearDiffOp.apply`,
  `MeasureTheory.SmoothLinearDiffOp.formalAdjoint`,
  `MeasureTheory.SmoothLinearDiffOp.integral_inner_apply_eq_integral_inner_formalAdjoint`:
  smooth-coefficient linear differential operators, formal adjoints, and duality.
- `MeasureTheory.IsWeakSolution`, `MeasureTheory.IsWeaklyHypoelliptic`,
  `MeasureTheory.hypoellipticKernel`: weak solutions, weak hypoellipticity, and smooth kernel.
- `MeasureTheory.ae_eq_zero_of_locallyIntegrableOn_of_forall_integral_inner_eq_zero`,
  `MeasureTheory.eq_zero_on_of_continuousOn_of_forall_integral_inner_eq_zero`: fundamental lemma
  of the calculus of variations against test functions.
- `MeasureTheory.SmoothLinearDiffOp.id`, `MeasureTheory.SmoothLinearDiffOp.formalAdjoint_id`,
  `MeasureTheory.SmoothLinearDiffOp.deriv1D`,
  `MeasureTheory.SmoothLinearDiffOp.formalAdjoint_deriv1D_apply`: identity and 1D derivative
  operators and their formal adjoint formulas.

## References

* Erik Duse, *A generalized Montel theorem for a class of first order elliptic equations with
  measurable coefficients*, arXiv:2011.12185 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter LineDeriv Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions InnerProductSpace NNReal Pointwise Uniformity

namespace MeasureTheory

open PaperLib (ContDiffCompactMap)
open scoped PaperLib.ContDiffCompactMap

/-! ### Coordinate partial derivatives and formal adjoints on test functions -/

section CoordDerivs

section
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated coordinate partial derivative along a list of coordinate indices
`w : List (Fin n)`. -/
noncomputable def coordIteratedDeriv :
    List (Fin n) → (EuclideanSpace ℝ (Fin n) → E) → (EuclideanSpace ℝ (Fin n) → E)
  | [], u => u
  | i :: w, u => fun x ↦ fderiv ℝ (coordIteratedDeriv w u) x (EuclideanSpace.single i (1 : ℝ))

@[simp]
theorem coordIteratedDeriv_nil (u : EuclideanSpace ℝ (Fin n) → E) :
    coordIteratedDeriv [] u = u := by rfl

@[simp]
theorem coordIteratedDeriv_cons (i : Fin n) (w : List (Fin n)) (u : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordIteratedDeriv (i :: w) u x =
      fderiv ℝ (coordIteratedDeriv w u) x (EuclideanSpace.single i (1 : ℝ)) := by rfl

section
variable {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Iterated coordinate partial derivatives preserve smoothness (`C^∞`) on `Ω`. -/
theorem contDiffOn_coordIteratedDeriv (w : List (Fin n)) {u : EuclideanSpace ℝ (Fin n) → E}
    (hu : ContDiffOn ℝ ∞ u Ω) : ContDiffOn ℝ ∞ (coordIteratedDeriv w u) Ω := by
  induction w with
  | nil => exact hu
  | cons _ _ ih => exact (ih.fderiv_of_isOpen Ω.isOpen (by norm_cast)).clm_apply contDiffOn_const

/-- Congruence of `coordIteratedDeriv` on an open set `Ω`. -/
theorem coordIteratedDeriv_congr_on (w : List (Fin n)) {u v : EuclideanSpace ℝ (Fin n) → E}
    (huv : ∀ x ∈ Ω, u x = v x) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    coordIteratedDeriv w u x = coordIteratedDeriv w v x := by
  induction w generalizing x with
  | nil => exact huv x hx
  | cons _ _ ih =>
    rw [coordIteratedDeriv_cons, coordIteratedDeriv_cons,
      (eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun _ hy ↦ ih hy).fderiv_eq]

private lemma coordIteratedDeriv_add_on (w : List (Fin n)) {u v : EuclideanSpace ℝ (Fin n) → E}
    (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) :
    coordIteratedDeriv w (u + v) x = coordIteratedDeriv w u x + coordIteratedDeriv w v x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have hd {f : EuclideanSpace ℝ (Fin n) → E} (hf : ContDiffOn ℝ ∞ f Ω) :=
      ((contDiffOn_coordIteratedDeriv w hf).differentiableOn (by simp) x hx).differentiableAt
        (Ω.isOpen.mem_nhds hx)
    rw [coordIteratedDeriv_cons,
      (eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun _ hy ↦ ih hy).fderiv_eq]
    change fderiv ℝ (coordIteratedDeriv w u + coordIteratedDeriv w v) x _ = _
    rw [((hd hu).hasFDerivAt.add (hd hv).hasFDerivAt).fderiv]; rfl

private lemma coordIteratedDeriv_smul_on (w : List (Fin n)) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → E} (hu : ContDiffOn ℝ ∞ u Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) : coordIteratedDeriv w (c • u) x = c • coordIteratedDeriv w u x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have hdu := ((contDiffOn_coordIteratedDeriv w hu).differentiableOn (by simp) x
      hx).differentiableAt (Ω.isOpen.mem_nhds hx)
    rw [coordIteratedDeriv_cons,
      (eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun _ hy ↦ ih hy).fderiv_eq]
    change fderiv ℝ (c • coordIteratedDeriv w u) x _ = _
    rw [(hdu.hasFDerivAt.const_smul c).fderiv]; rfl

private lemma coordIteratedDeriv_zero_on (w : List (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) : coordIteratedDeriv w (0 : EuclideanSpace ℝ (Fin n) → E) x = 0 := by
  simpa [zero_smul] using coordIteratedDeriv_smul_on w 0 (contDiffOn_const (c := (0 : E))) hx

private noncomputable def formalAdjointCoord : List (Fin n) → 𝓓(Ω, E) →ₗ[ℝ] 𝓓(Ω, E)
  | [] => LinearMap.id
  | i :: w => (formalAdjointCoord w).comp
      (- (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ))).toLinearMap)

end
end

section
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def testFuncAdjMul [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (A : EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F))
    (hA : ContDiffOn ℝ ∞ A Ω) : 𝓓(Ω, F) →ₗ[ℝ] 𝓓(Ω, E) where
  toFun φ :=
    { toFun := fun x ↦ (A x).adjoint (φ x)
      contDiff' := contDiff_of_contDiffOn_union_of_isOpen
        ((((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).toContinuousLinearEquiv
          |>.toContinuousLinearMap.contDiff).comp_contDiffOn hA).clm_apply φ.contDiff.contDiffOn)
        ((contDiffOn_const (c := (0 : E))).congr fun _ hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport (f := (φ : _ → F)) hx])
        (eq_univ_of_forall fun x ↦ (em (x ∈ tsupport φ)).imp (φ.tsupport_subset ·) id)
        Ω.isOpen (isClosed_tsupport (φ : EuclideanSpace ℝ (Fin n) → F)).isOpen_compl
      hasCompactSupport' := φ.hasCompactSupport.mono' fun _ hx ↦ subset_closure fun h0 ↦ by
        simp [h0] at hx
      tsupport_subset' := Subset.trans (closure_minimal
        (fun _ hx ↦ subset_closure fun h0 ↦ by simp [h0] at hx) (isClosed_tsupport _))
        φ.tsupport_subset }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma integrable_inner_of_hasCompactSupport {f g : EuclideanSpace ℝ (Fin n) → E}
    (hf : Continuous f) (hg : Continuous g) (hfc : HasCompactSupport f) :
    Integrable (fun x ↦ innerSL ℝ (f x) (g x)) volume :=
  Continuous.integrable_of_hasCompactSupport (by simp_rw [innerSL_apply_apply]; exact hf.inner hg)
    (hfc.mono' fun _ hx ↦ subset_closure fun h0 ↦ hx (by simp [h0]))

private lemma integral_inner_fderiv_testFunc_eq_neg {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → E} (hv : ContDiffOn ℝ ∞ v Ω) (ψ : 𝓓(Ω, E))
    (e : EuclideanSpace ℝ (Fin n)) :
    ∫ x in Ω, ⟪fderiv ℝ v x e, ψ x⟫_ℝ = - ∫ x in Ω, ⟪v x, fderiv ℝ ψ x e⟫_ℝ := by
  obtain ⟨χ, hχ, -, hχ1, hχc, hχs⟩ :=
    ψ.hasCompactSupport.exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen ψ.tsupport_subset
  let vcut x := χ x • v x
  have hvcut : ContDiff ℝ ∞ vcut := hv.contDiff_smul_of_tsupport_subset Ω.isOpen hχ.contDiffOn hχs
  have hnear : ∀ x ∈ tsupport ψ, vcut =ᶠ[𝓝 x] v := fun x hx ↦ by
    filter_upwards [hχ1 x hx] with y hy; simp [vcut, hy]
  have h1 (x) : innerSL ℝ (fderiv ℝ vcut x e) (ψ x) = ⟪fderiv ℝ v x e, ψ x⟫_ℝ := by
    rw [innerSL_apply_apply]; by_cases hx : x ∈ tsupport ψ
    · rw [(hnear x hx).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have h2 (x) : innerSL ℝ (vcut x) (fderiv ℝ ψ x e) = ⟪v x, fderiv ℝ ψ x e⟫_ℝ := by
    rw [innerSL_apply_apply]; by_cases hx : x ∈ tsupport ψ
    · rw [(hnear x hx).eq_of_nhds]
    · simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]
  have hibp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (f := vcut) (g := (ψ : EuclideanSpace ℝ (Fin n) → E)) (v := e) (B := innerSL ℝ)
    (integrable_inner_of_hasCompactSupport
      ((hvcut.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const).continuous
      ψ.continuous (((hχc.smul_right (f' := v)).fderiv ℝ).mono' fun _ hx ↦
        subset_closure fun h0 ↦ hx (congrArg (· e) h0)))
    (integrable_inner_of_hasCompactSupport hvcut.continuous
      ((ψ.contDiff.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const).continuous
      hχc.smul_right)
    (integrable_inner_of_hasCompactSupport hvcut.continuous ψ.continuous hχc.smul_right)
    (fun x _ ↦ (hvcut.differentiable (by simp)) x)
    (fun x _ ↦ (ψ.contDiff.differentiable (by simp)) x)
  simp_rw [h1, h2] at hibp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ψ.tsupport_subset h)],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦ by
      simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h ↦ hx (ψ.tsupport_subset h)],
    hibp, neg_neg]

private lemma integral_inner_coordIteratedDeriv_eq {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (w : List (Fin n)) {u : EuclideanSpace ℝ (Fin n) → E} (hu : ContDiffOn ℝ ∞ u Ω)
    (ψ : 𝓓(Ω, E)) :
    ∫ x in Ω, ⟪coordIteratedDeriv w u x, ψ x⟫_ℝ =
      ∫ x in Ω, ⟪u x, formalAdjointCoord w ψ x⟫_ℝ := by
  induction w generalizing ψ with
  | nil => rfl
  | cons i w ih =>
    dsimp only [coordIteratedDeriv]
    rw [integral_inner_fderiv_testFunc_eq_neg (contDiffOn_coordIteratedDeriv w hu) ψ
      (EuclideanSpace.single i 1), ← integral_neg]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (ih _)
    simp [(ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]

end
end CoordDerivs

/-! ### Smooth-coefficient linear differential operators and weak hypoellipticity -/

section DiffOpDefs

/-- Scoped additive commutative monoid structure on smooth functions on an open set `Ω`. -/
scoped instance instAddCommMonoidSubtypeContDiffOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    AddCommMonoid { u : EuclideanSpace ℝ (Fin n) → E // ContDiffOn ℝ ∞ u Ω } where
  add u v := ⟨u.val + v.val, u.property.add v.property⟩
  zero := ⟨0, contDiffOn_const (c := (0 : E)) |>.congr fun _ _ ↦ rfl⟩
  nsmul k u := ⟨k • u.val, (contDiffOn_const (c := (k : ℝ))).smul u.property |>.congr
    fun _ _ ↦ (Nat.cast_smul_eq_nsmul ℝ k _).symm⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _); add_comm _ _ := Subtype.ext (add_comm _ _)
  zero_add _ := Subtype.ext (zero_add _); add_zero _ := Subtype.ext (add_zero _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _); nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)

/-- Scoped `ℝ`-module structure on smooth functions on an open set `Ω`. -/
scoped instance instModuleSubtypeContDiffOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Module ℝ { u : EuclideanSpace ℝ (Fin n) → E // ContDiffOn ℝ ∞ u Ω } where
  smul c u := ⟨c • u.val, contDiffOn_const.smul u.property⟩
  one_smul _ := Subtype.ext (one_smul ℝ _); mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _); zero_smul _ := Subtype.ext (zero_smul ℝ _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _); add_smul _ _ _ := Subtype.ext (add_smul _ _ _)

/-- A smooth-coefficient linear differential operator of order at most `order` on an open set
`Ω ⊆ EuclideanSpace ℝ (Fin n)` between finite-dimensional real inner product spaces `E` and `F`.
-/
@[ext]
structure SmoothLinearDiffOp {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] where
  /-- Upper bound on the differential order of the operator. -/
  order : ℕ
  /-- Smooth matrix-valued coefficients `A_α : Ω → (E →L[ℝ] F)` indexed by multi-indices `α`. -/
  coeff : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F)
  /-- Each coefficient map `A_α` is smooth (`C^∞`) on `Ω`. -/
  smooth_coeff : ∀ α, ContDiffOn ℝ ∞ (coeff α) Ω

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Pointwise action `(P.apply u) x = ∑_{|α| ≤ P.order} A_α(x) (∂^α u(x))` of a smooth-coefficient
linear differential operator `P`. -/
noncomputable def SmoothLinearDiffOp.apply (P : SmoothLinearDiffOp Ω E F)
    (u : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) : F :=
  ∑ α : {α : Fin n → ℕ // ∑ i, α i ≤ P.order},
    P.coeff α.val x (coordIteratedDeriv (ContDiffCompactMap.wordOfMultiIndex α.val) u x)

/-- Definitional expansion of `SmoothLinearDiffOp.apply`. -/
theorem SmoothLinearDiffOp.apply_def (P : SmoothLinearDiffOp Ω E F)
    (u : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) :
    P.apply u x = ∑ α : {α : Fin n → ℕ // ∑ i, α i ≤ P.order},
      P.coeff α.val x (coordIteratedDeriv (ContDiffCompactMap.wordOfMultiIndex α.val) u x) := by rfl

/-- Applying `P` to a smooth function on `Ω` produces a smooth function on `Ω`. -/
theorem SmoothLinearDiffOp.contDiffOn_apply (P : SmoothLinearDiffOp Ω E F)
    {u : EuclideanSpace ℝ (Fin n) → E} (hu : ContDiffOn ℝ ∞ u Ω) :
    ContDiffOn ℝ ∞ (P.apply u) Ω :=
  ContDiffOn.sum fun α _ ↦ (P.smooth_coeff α.val).clm_apply (contDiffOn_coordIteratedDeriv _ hu)

/-- `P.apply 0 x = 0` at every point `x ∈ Ω`. -/
theorem SmoothLinearDiffOp.apply_zero_on (P : SmoothLinearDiffOp Ω E F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : P.apply 0 x = 0 := by
  simp [SmoothLinearDiffOp.apply_def, coordIteratedDeriv_zero_on _ hx]

/-- Additivity of `P.apply` on smooth functions at every point `x ∈ Ω`. -/
theorem SmoothLinearDiffOp.apply_add_on (P : SmoothLinearDiffOp Ω E F)
    {u v : EuclideanSpace ℝ (Fin n) → E} (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    P.apply (u + v) x = P.apply u x + P.apply v x := by
  simp only [SmoothLinearDiffOp.apply_def, coordIteratedDeriv_add_on _ hu hv hx, map_add,
    Finset.sum_add_distrib]

/-- Scalar homogeneity of `P.apply` on smooth functions at every point `x ∈ Ω`. -/
theorem SmoothLinearDiffOp.apply_smul_on (P : SmoothLinearDiffOp Ω E F) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → E} (hu : ContDiffOn ℝ ∞ u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    P.apply (c • u) x = c • P.apply u x := by
  simp only [SmoothLinearDiffOp.apply_def, coordIteratedDeriv_smul_on _ c hu hx, map_smul,
    Finset.smul_sum]

/-- The formal transpose/adjoint operator `P^* : 𝓓(Ω, F) →ₗ[ℝ] 𝓓(Ω, E)` of `P`. -/
noncomputable def SmoothLinearDiffOp.formalAdjoint (P : SmoothLinearDiffOp Ω E F) :
    𝓓(Ω, F) →ₗ[ℝ] 𝓓(Ω, E) :=
  ∑ α : {α : Fin n → ℕ // ∑ i, α i ≤ P.order},
    (formalAdjointCoord (ContDiffCompactMap.wordOfMultiIndex α.val)).comp
      (testFuncAdjMul (P.coeff α.val) (P.smooth_coeff α.val))

private lemma integrableOn_inner_testFunc {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {g : EuclideanSpace ℝ (Fin n) → G} (hg : ContinuousOn g Ω) (ψ : 𝓓(Ω, G)) :
    IntegrableOn (fun x ↦ ⟪g x, ψ x⟫_ℝ) Ω volume := by
  rw [← Set.union_sdiff_cancel ψ.tsupport_subset]
  exact (((hg.mono ψ.tsupport_subset).inner ψ.continuous.continuousOn).integrableOn_compact
    ψ.hasCompactSupport.isCompact).union ((integrableOn_zero (μ := volume)
      (s := Ω \ tsupport ψ)).congr_fun (fun _ hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx.2])
      (Ω.isOpen.measurableSet.diff (isClosed_tsupport _).measurableSet))

private lemma testFunction_finsetSum_apply {ι : Type*} (s : Finset ι) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : ι → 𝓓(Ω, G)) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on <;> simp [*]

/-- **Integration-by-parts duality** between `P` and its formal adjoint `P.formalAdjoint`:
for every smooth `u ∈ C^∞(Ω, E)` and test function `φ ∈ 𝓓(Ω, F)`,
`∫ x in Ω, ⟪P.apply u x, φ x⟫_ℝ = ∫ x in Ω, ⟪u x, P.formalAdjoint φ x⟫_ℝ`. -/
theorem SmoothLinearDiffOp.integral_inner_apply_eq_integral_inner_formalAdjoint
    (P : SmoothLinearDiffOp Ω E F) {u : EuclideanSpace ℝ (Fin n) → E} (hu : ContDiffOn ℝ ∞ u Ω)
    (φ : 𝓓(Ω, F)) :
    ∫ x in Ω, ⟪P.apply u x, φ x⟫_ℝ = ∫ x in Ω, ⟪u x, P.formalAdjoint φ x⟫_ℝ := by
  have hsumL : (fun x ↦ ⟪P.apply u x, φ x⟫_ℝ) =
      fun x ↦ ∑ α : {α : Fin n → ℕ // ∑ i, α i ≤ P.order},
        ⟪coordIteratedDeriv (ContDiffCompactMap.wordOfMultiIndex α.val) u x,
          testFuncAdjMul (P.coeff α.val) (P.smooth_coeff α.val) φ x⟫_ℝ := by
    ext x; simp only [SmoothLinearDiffOp.apply_def, sum_inner, testFuncAdjMul, LinearMap.coe_mk,
      AddHom.coe_mk, TestFunction.coe_mk, ContinuousLinearMap.adjoint_inner_right]
  have hsumR : (fun x ↦ ⟪u x, P.formalAdjoint φ x⟫_ℝ) =
      fun x ↦ ∑ α : {α : Fin n → ℕ // ∑ i, α i ≤ P.order},
        ⟪u x, formalAdjointCoord (ContDiffCompactMap.wordOfMultiIndex α.val)
          (testFuncAdjMul (P.coeff α.val) (P.smooth_coeff α.val) φ) x⟫_ℝ := by
    ext x; simp only [SmoothLinearDiffOp.formalAdjoint, LinearMap.sum_apply,
      testFunction_finsetSum_apply, LinearMap.comp_apply, inner_sum]
  rw [hsumL, MeasureTheory.integral_finsetSum _ (fun _ _ ↦
      integrableOn_inner_testFunc (contDiffOn_coordIteratedDeriv _ hu).continuousOn _),
    hsumR, MeasureTheory.integral_finsetSum _ (fun _ _ ↦
      integrableOn_inner_testFunc hu.continuousOn _)]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_inner_coordIteratedDeriv_eq _ hu _

/-- A locally integrable function `u : EuclideanSpace ℝ (Fin n) → E` on `Ω` is a **weak solution**
to `P u = 0` (`IsWeakSolution P u`) if `∫ x in Ω, ⟪u x, P.formalAdjoint φ x⟫_ℝ = 0` for every
test function `φ ∈ 𝓓(Ω, F)`. -/
@[expose] def IsWeakSolution (P : SmoothLinearDiffOp Ω E F)
    (u : EuclideanSpace ℝ (Fin n) → E) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ ∀ φ : 𝓓(Ω, F), ∫ x in Ω, ⟪u x, P.formalAdjoint φ x⟫_ℝ = 0

/-- Definitional expansion of `MeasureTheory.IsWeakSolution`. -/
theorem isWeakSolution_def (P : SmoothLinearDiffOp Ω E F) (u : EuclideanSpace ℝ (Fin n) → E) :
    IsWeakSolution P u = (LocallyIntegrableOn u Ω volume ∧
      ∀ φ : 𝓓(Ω, F), ∫ x in Ω, ⟪u x, P.formalAdjoint φ x⟫_ℝ = 0) := rfl

/-- Characterization of `MeasureTheory.IsWeakSolution`. -/
@[simp, grind =]
theorem isWeakSolution_iff {P : SmoothLinearDiffOp Ω E F} {u : EuclideanSpace ℝ (Fin n) → E} :
    IsWeakSolution P u ↔ LocallyIntegrableOn u Ω volume ∧
      ∀ φ : 𝓓(Ω, F), ∫ x in Ω, ⟪u x, P.formalAdjoint φ x⟫_ℝ = 0 := Iff.rfl

/-- Every smooth classical solution `P u = 0` on `Ω` is a weak solution. -/
theorem ContDiffOn.isWeakSolution_of_apply_eq_zero {P : SmoothLinearDiffOp Ω E F}
    {u : EuclideanSpace ℝ (Fin n) → E} (hu : ContDiffOn ℝ ∞ u Ω)
    (hPu : ∀ x ∈ Ω, P.apply u x = 0) : IsWeakSolution P u := by
  refine ⟨hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet, fun φ ↦ ?_⟩
  rw [← P.integral_inner_apply_eq_integral_inner_formalAdjoint hu φ]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hPu x hx]

/-- A smooth-coefficient linear differential operator `P` is **weakly hypoelliptic**
(`IsWeaklyHypoelliptic P`) if every weak solution `u` of `P u = 0` on `Ω` agrees almost
everywhere on `Ω` with a smooth function `v ∈ C^∞(Ω, E)`. -/
@[expose] def IsWeaklyHypoelliptic (P : SmoothLinearDiffOp Ω E F) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin n) → E, IsWeakSolution P u →
    ∃ v : EuclideanSpace ℝ (Fin n) → E, ContDiffOn ℝ ∞ v Ω ∧ u =ᵐ[volume.restrict Ω] v

/-- Definitional expansion of `MeasureTheory.IsWeaklyHypoelliptic`. -/
theorem isWeaklyHypoelliptic_def (P : SmoothLinearDiffOp Ω E F) :
    IsWeaklyHypoelliptic P = (∀ u : EuclideanSpace ℝ (Fin n) → E, IsWeakSolution P u →
      ∃ v : EuclideanSpace ℝ (Fin n) → E, ContDiffOn ℝ ∞ v Ω ∧ u =ᵐ[volume.restrict Ω] v) := rfl

/-- Characterization of `MeasureTheory.IsWeaklyHypoelliptic`. -/
@[simp, grind =]
theorem isWeaklyHypoelliptic_iff {P : SmoothLinearDiffOp Ω E F} :
    IsWeaklyHypoelliptic P ↔ ∀ u : EuclideanSpace ℝ (Fin n) → E, IsWeakSolution P u →
      ∃ v : EuclideanSpace ℝ (Fin n) → E, ContDiffOn ℝ ∞ v Ω ∧
        u =ᵐ[volume.restrict Ω] v := Iff.rfl

/-- The real vector subspace of smooth classical solutions
`{ u ∈ C^∞(Ω, E) | ∀ x ∈ Ω, P u x = 0 }` of `P` on `Ω`. -/
@[expose] def hypoellipticKernel (P : SmoothLinearDiffOp Ω E F) :
    Submodule ℝ { u : EuclideanSpace ℝ (Fin n) → E // ContDiffOn ℝ ∞ u Ω } where
  carrier := { u | ∀ x ∈ Ω, P.apply u.val x = 0 }
  zero_mem' _ hx := P.apply_zero_on hx
  add_mem' {u v} hu hv x hx :=
    (P.apply_add_on u.property v.property hx).trans (by rw [hu x hx, hv x hx, add_zero])
  smul_mem' c {u} hu x hx := (P.apply_smul_on c u.property hx).trans (by rw [hu x hx, smul_zero])

/-- Characterization of membership in `MeasureTheory.hypoellipticKernel P`. -/
@[simp, grind =]
theorem mem_hypoellipticKernel_iff {P : SmoothLinearDiffOp Ω E F}
    {u : { u : EuclideanSpace ℝ (Fin n) → E // ContDiffOn ℝ ∞ u Ω }} :
    u ∈ hypoellipticKernel P ↔ ∀ x ∈ Ω, P.apply u.val x = 0 := Iff.rfl

end DiffOpDefs

/-! ### Fundamental lemma of calculus of variations -/

section FundamentalLemma

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Fundamental lemma of calculus of variations (almost-everywhere form)**: a locally integrable
function `u` on `Ω` whose pairing with every smooth compactly supported test function `φ ∈ 𝓓(Ω, G)`
vanishes must vanish almost everywhere on `Ω`. -/
theorem ae_eq_zero_of_locallyIntegrableOn_of_forall_integral_inner_eq_zero
    {u : EuclideanSpace ℝ (Fin n) → G} (hu : LocallyIntegrableOn u Ω volume)
    (h : ∀ φ : 𝓓(Ω, G), ∫ x in Ω, ⟪u x, φ x⟫_ℝ = 0) : u =ᵐ[volume.restrict Ω] 0 := by
  let : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  let u' := hu.aestronglyMeasurable.mk u
  have hu_ae : u =ᵐ[volume.restrict Ω] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hu'_meas : Measurable (fun x : Ω ↦ u' x.val) :=
    hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
      continuous_subtypeVal.measurable
  let : MeasureSpace Ω := Measure.Subtype.measureSpace
  have hu_sub : LocallyIntegrable (fun x : Ω ↦ u' x.val) volume := by
    rw [Measure.Subtype.volume_def]
    exact (locallyIntegrable_comap Ω.isOpen.measurableSet).mpr (hu.congr hu_ae)
  have hae := TauCeti.ae_enorm_le_of_forall_enorm_integral_inner_le
    (Ω := Ω) (ρ := volume) (k := 0) hu_sub measurable_zero (fun _ _ ↦ by simp) fun _ _ φ _ _ ↦ by
      have hzero : ∫ (x : ↥Ω), ⟪φ x, u' x⟫_ℝ ∂volume = 0 := by
        rw [Measure.Subtype.volume_def]
        exact (MeasureTheory.integral_subtype_comap Ω.isOpen.measurableSet
          (fun x ↦ ⟪φ x, u' x⟫_ℝ)).trans ((integral_congr_ae (by
            filter_upwards [hu_ae] with x hx; rw [real_inner_comm, hx])).trans (h φ))
      rw [hzero]; simp
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet] at *
  rw [ae_iff, Measure.Subtype.volume_def, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs ↦ Ω.isOpen.measurableSet.subtype_image hs) _] at hae
  · have hae' : ∀ᵐ x ∂volume, x ∈ Ω → u' x = 0 :=
      Filter.mem_of_superset (compl_mem_ae_iff.mpr hae) fun x hx hxΩ ↦ by
        by_contra hne; exact hx ⟨⟨x, hxΩ⟩, by simp [hne], rfl⟩
    filter_upwards [hu_ae, hae'] with x hxu hxu' hxΩ; rw [hxu hxΩ, hxu' hxΩ, Pi.zero_apply]
  · exact (measurableSet_le hu'_meas.eNorm measurable_const).compl

/-- **Fundamental lemma of calculus of variations (pointwise continuous form)**: a function
continuous on `Ω` whose pairing with every test function `φ ∈ 𝓓(Ω, G)` vanishes must vanish
everywhere on `Ω`. -/
theorem eq_zero_on_of_continuousOn_of_forall_integral_inner_eq_zero
    {u : EuclideanSpace ℝ (Fin n) → G} (hu : ContinuousOn u Ω)
    (h : ∀ φ : 𝓓(Ω, G), ∫ x in Ω, ⟪u x, φ x⟫_ℝ = 0) : ∀ x ∈ Ω, u x = 0 := by
  have hae := ae_eq_zero_of_locallyIntegrableOn_of_forall_integral_inner_eq_zero
    (hu.locallyIntegrableOn Ω.isOpen.measurableSet) h
  intro x hx; by_contra hne
  have hpos := (hu.isOpen_inter_preimage Ω.isOpen isClosed_singleton.isOpen_compl).measure_pos
    volume ⟨x, ⟨hx, hne⟩⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff] at hae
  exact hpos.ne' (le_antisymm (hae ▸ measure_mono fun _ hy himpl ↦ hy.2 (himpl hy.1))
    (by positivity))

end FundamentalLemma

/-! ### Basic operator examples and their formal adjoints -/

section BasicExamples

private lemma wordOfMultiIndex_zero {n : ℕ} :
    ContDiffCompactMap.wordOfMultiIndex (0 : Fin n → ℕ) = [] := by
  rw [ContDiffCompactMap.wordOfMultiIndex_def]; simp [List.flatMap_eq_nil_iff]

private lemma wordOfMultiIndex_one_fin1 :
    ContDiffCompactMap.wordOfMultiIndex (fun _ : Fin 1 ↦ 1) = [0] := by
  rw [ContDiffCompactMap.wordOfMultiIndex_def]; simp [List.finRange_succ]

private lemma apply_constId {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : SmoothLinearDiffOp Ω E E) (α₀ : Fin n → ℕ) (hα₀ : ∑ i, α₀ i ≤ P.order)
    (hcoeff : ∀ α x, P.coeff α x = if α = α₀ then ContinuousLinearMap.id ℝ E else 0)
    (u : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) :
    P.apply u x = coordIteratedDeriv (ContDiffCompactMap.wordOfMultiIndex α₀) u x := by
  rw [SmoothLinearDiffOp.apply_def, Finset.sum_eq_single ⟨α₀, hα₀⟩ (fun α _ hne ↦ by
    have h0 : α.val ≠ α₀ := fun h ↦ hne (Subtype.ext h); simp [hcoeff, h0]) (by simp)]
  simp [hcoeff]

private lemma formalAdjoint_constId {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : SmoothLinearDiffOp Ω E E) (α₀ : Fin n → ℕ) (hα₀ : ∑ i, α₀ i ≤ P.order)
    (hcoeff : ∀ α x, P.coeff α x = if α = α₀ then ContinuousLinearMap.id ℝ E else 0)
    (φ : 𝓓(Ω, E)) :
    P.formalAdjoint φ = formalAdjointCoord (ContDiffCompactMap.wordOfMultiIndex α₀) φ := by
  ext x
  rw [SmoothLinearDiffOp.formalAdjoint, LinearMap.sum_apply, testFunction_finsetSum_apply,
    Finset.sum_eq_single ⟨α₀, hα₀⟩ (fun α _ hne ↦ by
      have h0 : α.val ≠ α₀ := fun h ↦ hne (Subtype.ext h)
      have hz : testFuncAdjMul (P.coeff α.val) (P.smooth_coeff α.val) φ = 0 := by
        ext y; simp [testFuncAdjMul, hcoeff, h0]
      rw [LinearMap.comp_apply, hz, map_zero, FunLike.coe_zero, Pi.zero_apply]) (by simp)]
  rw [LinearMap.comp_apply, show testFuncAdjMul (P.coeff α₀) (P.smooth_coeff α₀) φ = φ from by
    ext y; simp [testFuncAdjMul, hcoeff, ContinuousLinearMap.adjoint_id]]

/-- The identity differential operator `u ↦ u` on `Ω` with values in `E`. -/
noncomputable def SmoothLinearDiffOp.id {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    SmoothLinearDiffOp Ω E E where
  order := 0
  coeff α _ := if α = 0 then ContinuousLinearMap.id ℝ E else 0
  smooth_coeff α := by split_ifs <;> exact contDiffOn_const

/-- Pointwise evaluation `(SmoothLinearDiffOp.id Ω E).apply u x = u x`. -/
@[simp]
theorem SmoothLinearDiffOp.id_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) :
    (SmoothLinearDiffOp.id Ω E).apply u x = u x :=
  (apply_constId _ 0 (by simp [SmoothLinearDiffOp.id]) (fun _ _ ↦ rfl) u x).trans
    (by simp [wordOfMultiIndex_zero])

/-- Formal adjoint of `SmoothLinearDiffOp.id`: `(SmoothLinearDiffOp.id Ω E).formalAdjoint φ = φ`.
-/
@[simp]
theorem SmoothLinearDiffOp.formalAdjoint_id {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : 𝓓(Ω, E)) : (SmoothLinearDiffOp.id Ω E).formalAdjoint φ = φ :=
  (formalAdjoint_constId _ 0 (by simp [SmoothLinearDiffOp.id]) (fun _ _ ↦ rfl) φ).trans
    (by simp [wordOfMultiIndex_zero, formalAdjointCoord])

/-- The first-order derivative operator `d/dx` on an open subset `Ω` of the real line
`EuclideanSpace ℝ (Fin 1)` with values in `E`. -/
noncomputable def SmoothLinearDiffOp.deriv1D (Ω : Opens (EuclideanSpace ℝ (Fin 1)))
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    SmoothLinearDiffOp Ω E E where
  order := 1
  coeff α _ := if α = fun _ ↦ 1 then ContinuousLinearMap.id ℝ E else 0
  smooth_coeff α := by split_ifs <;> exact contDiffOn_const

/-- Pointwise evaluation `(SmoothLinearDiffOp.deriv1D Ω E).apply u x`. -/
@[simp]
theorem SmoothLinearDiffOp.deriv1D_apply (Ω : Opens (EuclideanSpace ℝ (Fin 1))) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : EuclideanSpace ℝ (Fin 1) → E) (x : EuclideanSpace ℝ (Fin 1)) :
    (SmoothLinearDiffOp.deriv1D Ω E).apply u x =
      fderiv ℝ u x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
  (apply_constId _ (fun _ ↦ 1) (by simp [SmoothLinearDiffOp.deriv1D])
    (fun _ _ ↦ rfl) u x).trans (by simp [wordOfMultiIndex_one_fin1])

/-- Pointwise formula for the formal adjoint of `SmoothLinearDiffOp.deriv1D`. -/
theorem SmoothLinearDiffOp.formalAdjoint_deriv1D_apply (Ω : Opens (EuclideanSpace ℝ (Fin 1)))
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : 𝓓(Ω, E)) (x : EuclideanSpace ℝ (Fin 1)) :
    (SmoothLinearDiffOp.deriv1D Ω E).formalAdjoint φ x =
      - fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → E) x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    := by
  rw [formalAdjoint_constId _ (fun _ ↦ 1) (by simp [SmoothLinearDiffOp.deriv1D])
      (fun _ _ ↦ rfl) φ, wordOfMultiIndex_one_fin1]
  dsimp only [formalAdjointCoord, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.neg_apply,
    ContinuousLinearMap.coe_coe]
  rw [FunLike.coe_neg, Pi.neg_apply, TestFunction.coe_lineDerivCLM (hk := le_top)]
  exact congrArg Neg.neg ((φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv)

end BasicExamples

end MeasureTheory
end
