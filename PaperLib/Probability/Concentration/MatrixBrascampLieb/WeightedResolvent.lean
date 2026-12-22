module

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Regularity.Interior.Basic
import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
import TauCeti.Analysis.PDE.Regularity.Interior.Estimate
import TauCeti.Analysis.PDE.Regularity.Interior.Families
import TauCeti.Analysis.PDE.Regularity.Interior.HigherOrderEstimate
import TauCeti.Analysis.PDE.Regularity.Interior.Localization
import TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients
import TauCeti.Analysis.PDE.Regularity.Interior.ThirdOrder
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Topology.Instances.Matrix

/-!
# Weighted Elliptic Resolvent for Matrix-Weighted Measures on $\mathbb{R}^n$

This module constructs the shifted weighted elliptic resolvent $u_\varepsilon$ solving
$(-L + \varepsilon I) u_\varepsilon = f - \bar{f}_M$ on $\mathbb{R}^n$ for a smooth, pointwise
positive-definite, integrable matrix weight
`M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ`, via Hilbert-space orthogonal
projection in the weighted $L^2(\mathbb{R}^n; M)$ jet space, together with its weak PDE,
constant-orthogonality, and energy identities, and local $W^{2,2}_{\mathrm{loc}}(\mathbb{R}^n)$
regularity of each component via decoupling and interior elliptic regularity.

## Main results

- `PaperLib.ProbabilityTheory.exists_weightedResolvent_wkp_two`: existence of the weighted
  elliptic resolvent `(u, du)` solving $(-L + \varepsilon I) u = f - \bar{f}_M$ weakly in
  $L^2(\mathbb{R}^n; M)$, satisfying constant orthogonality, both energy identities, and local
  $W^{2,2}(B_R)$ regularity for each component together with $W^{1,2}(B_R)$ regularity of
  $\tilde{f}_a - \varepsilon u_a$.

## References

* D. Cordero-Erausquin, *On matrix-valued log-concavity and related Prékopa and Brascamp--Lieb
  inequalities* (2019), Advances in Mathematics 351, 96--116, Section 2,
  doi:10.1016/j.aim.2019.04.046.
* L. C. Evans, *Partial Differential Equations* (2010), Graduate Studies in Mathematics 19, Chapters
  5 and 6, doi:10.1090/gsm/019, ISBN 978-0-8218-4974-3.
* Nikhil Bansal, Yunbum Kook, *A simpler proof of the Matrix Spencer Theorem*, arXiv:2609.16100
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Real TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix.Norms.L2Operator
  MatrixOrder Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Matrix Square Root, Smooth Matrix Inverse, and Differentiation Helpers -/

section MatrixHelpers

private lemma sqrt_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    (CFC.sqrt A).IsHermitian :=
  let _ := hA
  (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian

private lemma sqrt_mulVec_dotProduct {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (u v : Fin d → ℝ) :
    (CFC.sqrt A *ᵥ u) ⬝ᵥ (CFC.sqrt A *ᵥ v) = u ⬝ᵥ (A *ᵥ v) := by
  have hcomm := (sqrt_isHermitian hA).star_dotProduct_mulVec_comm u (CFC.sqrt A *ᵥ v)
  simp only [star_trivial] at hcomm
  rw [dotProduct_comm, ← hcomm, mulVec_mulVec, CFC.sqrt_mul_sqrt_self A hA.nonneg]

private lemma sqrt_eq_cfc_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    CFC.sqrt A = cfc Real.sqrt A := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ hA.nonneg]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA.nonneg hx
  calc (NNReal.sqrt x.toNNReal : ℝ)
      = Real.sqrt ((NNReal.sqrt x.toNNReal : ℝ) ^ 2) := (Real.sqrt_sq (NNReal.coe_nonneg _)).symm
    _ = Real.sqrt x := by
        congr 1; norm_cast; rw [NNReal.sq_sqrt, Real.coe_toNNReal x hx0]

private lemma continuous_cfc_sqrt_comp {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef) :
    Continuous (fun g ↦ CFC.sqrt (M g)) := by
  rw [show (fun g ↦ CFC.sqrt (M g)) = fun g ↦ cfc Real.sqrt (M g) from
    funext fun g ↦ sqrt_eq_cfc_real (hM_pos g).posSemidef]
  exact (TauCeti.continuousOn_matrix_cfc Real.continuous_sqrt).comp_continuous hM_cont
    fun g ↦ (hM_pos g).isHermitian

private lemma continuous_cfc_sqrt_inv_comp {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef) :
    Continuous (fun g ↦ (CFC.sqrt (M g))⁻¹) :=
  continuous_iff_continuousAt.2 fun g ↦
    (continuous_cfc_sqrt_comp hM_cont hM_pos).continuousAt.matrix_inv
      (hM_pos g).isUnit_det_sqrt.ne_zero

private def matEntryCLM (d : ℕ) (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private def matOfCLM (d : ℕ) : (Fin d → Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma matOfCLM_apply {d : ℕ} (f : Fin d → Fin d → ℝ) : matOfCLM d f = Matrix.of f := rfl

private def matMulLeftCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ A * B
          map_add' := fun B₁ B₂ ↦ Matrix.mul_add A B₁ B₂
          map_smul' := fun c B ↦ Matrix.mul_smul A c B }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by ext B i j; simp }

private lemma matMulLeftCLM_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matMulLeftCLM d A B = A * B := rfl

private lemma contDiff_matrix_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ} {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun x ↦ (A x).det) := by
  have h_eq : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, matEntryCLM d (σ i) i (A x) := by
    ext x; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [h_eq]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul
    (contDiff_prod fun i _ ↦ (matEntryCLM d (σ i) i).contDiff.comp hA)

private lemma contDiff_matrix_adjugate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ} {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun x ↦ (A x).adjugate) := by
  have h_eq : (fun x ↦ (A x).adjugate) =
      fun x ↦ matOfCLM d (fun i j ↦ (A x).adjugate i j) := by ext x i j; rfl
  rw [h_eq]
  refine (matOfCLM d).contDiff.comp ?_
  rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
  simp_rw [Matrix.adjugate_apply]
  refine contDiff_matrix_det ?_
  have h_upd : (fun x ↦ (A x).updateRow j (Pi.single i 1)) =
      fun x ↦ matOfCLM d (fun a b ↦
        if a = j then (Pi.single i (1 : ℝ) : Fin d → ℝ) b else A x a b) := by
    ext x a b; by_cases ha : a = j <;> simp [ha, matOfCLM_apply]
  rw [h_upd]
  refine (matOfCLM d).contDiff.comp ?_
  rw [contDiff_pi]; intro a; rw [contDiff_pi]; intro b
  by_cases ha : a = j
  · simp [ha, contDiff_const]
  · simp only [ha, ↓reduceIte]; exact (matEntryCLM d a b).contDiff.comp hA

private lemma contDiff_matrix_inv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ} {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : ContDiff ℝ ∞ A)
    (hdet : ∀ x, (A x).det ≠ 0) :
    ContDiff ℝ ∞ (fun x ↦ (A x)⁻¹) := by
  have h_eq : (fun x ↦ (A x)⁻¹) = fun x ↦ ((A x).det)⁻¹ • (A x).adjugate := by
    ext x i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [h_eq]
  exact ((contDiff_matrix_det hA).inv hdet).smul (contDiff_matrix_adjugate hA)

private lemma mul_fderiv_inv_eq {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_diff : ContDiff ℝ ∞ M) (hM_pos : ∀ g, (M g).PosDef)
    (g : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    M g * fderiv ℝ (fun y ↦ (M y)⁻¹) g v = - (fderiv ℝ M g v * (M g)⁻¹) := by
  have hInv_diff := contDiff_matrix_inv hM_diff fun y ↦ (hM_pos y).det_pos.ne'
  have hmul := (matMulLeftCLM d).hasFDerivAt.comp g
    ((hM_diff.differentiable (by simp)) g).hasFDerivAt
  have hprod := hmul.clm_apply ((hInv_diff.differentiable (by simp)) g).hasFDerivAt
  have hconst : (fun y ↦ matMulLeftCLM d (M y) (M y)⁻¹) =
      fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext y i j
    rw [matMulLeftCLM_apply, Matrix.mul_nonsing_inv _ (Ne.isUnit (hM_pos y).det_pos.ne')]
  have hzero : fderiv ℝ (fun y ↦ matMulLeftCLM d (M y) (M y)⁻¹) g = 0 := by
    rw [hconst, fderiv_const_apply]
  have heq := congrArg (fun L ↦ L v) (hprod.fderiv.symm.trans hzero)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    matMulLeftCLM_apply, zero_apply] at heq
  exact eq_neg_of_add_eq_zero_left heq

end MatrixHelpers

/-! ### 2. Weighted Hilbert Space, Test Submodule, and Constant Truncation -/

section HilbertProjection

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev GradVec (n d : ℕ) := PiLp 2 (fun _ : Fin n ↦ Vec d)

private abbrev JetFiber (n d : ℕ) := WithLp 2 (Vec d × GradVec n d)

private abbrev WeightedHilbert (n d : ℕ) :=
  Lp (JetFiber n d) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

private def mkJetFiber {n d : ℕ} (v : Fin d → ℝ) (dv : Fin n → Fin d → ℝ) : JetFiber n d :=
  WithLp.toLp 2 (WithLp.toLp 2 v, WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (dv i))

private lemma mkJetFiber_sub {n d : ℕ} (v₁ v₂ : Fin d → ℝ) (dv₁ dv₂ : Fin n → Fin d → ℝ) :
    mkJetFiber v₁ dv₁ - mkJetFiber v₂ dv₂ = mkJetFiber (v₁ - v₂) (dv₁ - dv₂) :=
  rfl

private lemma mkJetFiber_smul {n d : ℕ} (r : ℝ) (v : Fin d → ℝ) (dv : Fin n → Fin d → ℝ) :
    r • mkJetFiber v dv = mkJetFiber (r • v) (r • dv) :=
  rfl

private lemma continuous_mkJetFiber {X : Type*} [TopologicalSpace X] {n d : ℕ}
    {v : X → Fin d → ℝ} {dv : X → Fin n → Fin d → ℝ}
    (hv : Continuous v) (hdv : Continuous dv) :
    Continuous (fun x ↦ mkJetFiber (v x) (dv x)) := by
  have h1 : Continuous (fun x ↦ WithLp.toLp 2 (v x)) :=
    (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp hv
  have h2 : Continuous (fun x ↦ WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (dv x i))) :=
    (PiLp.continuous_toLp 2 fun _ : Fin n ↦ Vec d).comp
      (continuous_pi fun i ↦ (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp
        ((continuous_apply i).comp hdv))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Vec d) (GradVec n d)).symm.continuous.comp
    (h1.prodMk h2)

private lemma inner_mkJetFiber {n d : ℕ} (v₁ v₂ : Fin d → ℝ) (dv₁ dv₂ : Fin n → Fin d → ℝ) :
    ⟪mkJetFiber v₁ dv₁, mkJetFiber v₂ dv₂⟫_ℝ =
      v₁ ⬝ᵥ v₂ + ∑ i : Fin n, dv₁ i ⬝ᵥ dv₂ i := by
  simp only [mkJetFiber, WithLp.prod_inner_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  congr 1
  · simp [dotProduct, mul_comm]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [dotProduct, mul_comm]

private lemma norm_sq_mkJetFiber {n d : ℕ} (v : Fin d → ℝ) (dv : Fin n → Fin d → ℝ) :
    ‖mkJetFiber v dv‖ ^ 2 = v ⬝ᵥ v + ∑ i : Fin n, dv i ⬝ᵥ dv i := by
  rw [← real_inner_self_eq_norm_sq, inner_mkJetFiber]

private def mulVecRightCLM (d : ℕ) (c : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Fin d → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A *ᵥ c
      map_add' := fun A B ↦ add_mulVec A B c
      map_smul' := fun r A ↦ smul_mulVec r A c }

private def dotCLM (d : ℕ) (c : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ c ⬝ᵥ v
      map_add' := fun v₁ v₂ ↦ dotProduct_add c v₁ v₂
      map_smul' := fun r v ↦ by simp [dotProduct_smul] }

private def quadFormCLM (d : ℕ) (c : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ c ⬝ᵥ (A *ᵥ c)
      map_add' := fun A B ↦ by rw [add_mulVec, dotProduct_add]
      map_smul' := fun r A ↦ by simp [smul_mulVec, dotProduct_smul] }

private def embedRaw {n d : ℕ} (ε : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) (g : EuclideanSpace ℝ (Fin n)) : JetFiber n d :=
  mkJetFiber (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ φ g))
    (fun i ↦ CFC.sqrt (M g) *ᵥ fderiv ℝ φ g (EuclideanSpace.single i 1))

private lemma continuous_embedRaw {n d : ℕ} (ε : ℝ)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef)
    {φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} (hφ_diff : ContDiff ℝ ∞ φ) :
    Continuous (embedRaw ε M φ) :=
  have hS := continuous_cfc_sqrt_comp hM_cont hM_pos
  continuous_mkJetFiber ((hS.matrix_mulVec hφ_diff.continuous).const_smul (Real.sqrt ε))
    (continuous_pi fun _ ↦ hS.matrix_mulVec
      ((hφ_diff.continuous_fderiv (by simp)).clm_apply continuous_const))

private lemma hasCompactSupport_embedRaw {n d : ℕ} (ε : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} (hφ_supp : HasCompactSupport φ) :
    HasCompactSupport (embedRaw ε M φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun g hg ↦ ?_
  by_contra hnot
  have hev : φ =ᶠ[𝓝 g] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hφg : φ g = 0 := hev.eq_of_nhds
  have hfdg : fderiv ℝ φ g = 0 := by rw [hev.fderiv_eq, fderiv_zero]; rfl
  apply hg; apply (WithLp.equiv 2 _).injective; ext <;> simp [embedRaw, hφg, hfdg, mkJetFiber]

private lemma memLp_embedRaw {n d : ℕ} (ε : ℝ)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef)
    {φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hφ_diff : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    MemLp (embedRaw ε M φ) 2 volume :=
  (continuous_embedRaw ε hM_cont hM_pos hφ_diff).memLp_of_hasCompactSupport
    (hasCompactSupport_embedRaw ε M hφ_supp)

private def embedTest {n d : ℕ} (ε : ℝ)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef)
    {φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hφ_diff : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) : WeightedHilbert n d :=
  (memLp_embedRaw ε hM_cont hM_pos hφ_diff hφ_supp).toLp (embedRaw ε M φ)

private lemma embedTest_ae {n d : ℕ} (ε : ℝ)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef)
    {φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hφ_diff : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    (embedTest ε hM_cont hM_pos hφ_diff hφ_supp : EuclideanSpace ℝ (Fin n) →
      JetFiber n d) =ᵐ[volume]
      embedRaw ε M φ :=
  (memLp_embedRaw ε hM_cont hM_pos hφ_diff hφ_supp).coeFn_toLp

private def testSubmodule {n d : ℕ} (ε : ℝ)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef) :
    Submodule ℝ (WeightedHilbert n d) :=
  Submodule.span ℝ { v : WeightedHilbert n d |
    ∃ (φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ)
      (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ), v = embedTest ε hM_cont hM_pos h1 h2 }

private def constRaw {n d : ℕ} (ε : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (c : Fin d → ℝ) (g : EuclideanSpace ℝ (Fin n)) : JetFiber n d :=
  mkJetFiber (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ c)) 0

private lemma continuous_constRaw {n d : ℕ} (ε : ℝ)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef) (c : Fin d → ℝ) :
    Continuous (constRaw ε M c) :=
  continuous_mkJetFiber (((continuous_cfc_sqrt_comp hM_cont hM_pos).matrix_mulVec
    continuous_const).const_smul (Real.sqrt ε)) continuous_const

private lemma norm_sq_constRaw {n d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_pos : ∀ g, (M g).PosDef) (c : Fin d → ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    ‖constRaw ε M c g‖ ^ 2 = ε * (c ⬝ᵥ (M g *ᵥ c)) := by
  rw [constRaw, norm_sq_mkJetFiber]
  simp only [Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero, add_zero, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hε.le,
    sqrt_mulVec_dotProduct (hM_pos g).posSemidef]

private lemma memLp_constRaw {n d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef) (hM_int : Integrable M volume)
    (c : Fin d → ℝ) : MemLp (constRaw ε M c) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (continuous_constRaw ε hM_cont hM_pos c).aestronglyMeasurable).2 ?_
  rw [show (fun g ↦ ‖constRaw ε M c g‖ ^ 2) = fun g ↦ ε * (quadFormCLM d c (M g)) from
    funext fun g ↦ norm_sq_constRaw hε hM_pos c g]
  exact ((quadFormCLM d c).integrable_comp hM_int).const_mul ε

private def constHilb {n d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef) (hM_int : Integrable M volume)
    (c : Fin d → ℝ) : WeightedHilbert n d :=
  (memLp_constRaw hε hM_cont hM_pos hM_int c).toLp (constRaw ε M c)

private lemma constHilb_ae {n d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef) (hM_int : Integrable M volume)
    (c : Fin d → ℝ) :
    (constHilb hε hM_cont hM_pos hM_int c : EuclideanSpace ℝ (Fin n) → JetFiber n d) =ᵐ[volume]
      constRaw ε M c :=
  (memLp_constRaw hε hM_cont hM_pos hM_int c).coeFn_toLp

private lemma constHilb_mem_closure {n d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef) (hM_int : Integrable M volume)
    (c : Fin d → ℝ) :
    constHilb hε hM_cont hM_pos hM_int c ∈
      (testSubmodule ε hM_cont hM_pos).topologicalClosure := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_cd : ContDiff ℝ ∞ (b : EuclideanSpace ℝ (Fin n) → ℝ) := b.contDiff (n := (⊤ : ℕ∞))
  obtain ⟨B₀, hB₀⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb_cd.continuous_fderiv (by simp))
  let B : ℝ := max B₀ 0
  have hB : ∀ y, ‖fderiv ℝ b y‖ ≤ B := fun y ↦ (hB₀ y).trans (le_max_left _ _)
  let scale : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun k ↦ ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _
  let χ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k g ↦ b (scale k g)
  let φ : ℕ → EuclideanSpace ℝ (Fin n) → Fin d → ℝ := fun k g ↦ χ k g • c
  have hχ_diff : ∀ k, ContDiff ℝ ∞ (χ k) := fun k ↦ hb_cd.comp (scale k).contDiff
  have hφ_diff : ∀ k, ContDiff ℝ ∞ (φ k) := fun k ↦ (hχ_diff k).smul contDiff_const
  have hφ_supp : ∀ k, HasCompactSupport (φ k) := fun k ↦
    (b.hasCompactSupport.comp_homeomorph
      (Homeomorph.smulOfNeZero ((k : ℝ) + 1)⁻¹ (inv_ne_zero (by positivity)))).smul_right
  let w : ℕ → WeightedHilbert n d := fun k ↦
    embedTest ε hM_cont hM_pos (hφ_diff k) (hφ_supp k)
  let ζ₀ := constHilb hε hM_cont hM_pos hM_int c
  have hw_mem : ∀ k, w k ∈ (testSubmodule ε hM_cont hM_pos : Set _) := fun k ↦
    Submodule.subset_span ⟨φ k, hφ_diff k, hφ_supp k, rfl⟩
  have h_fderiv_χ : ∀ k g, fderiv ℝ (χ k) g = (fderiv ℝ b (scale k g)).comp (scale k) := fun k g ↦
    (((hb_cd.differentiable (by simp)) (scale k g)).hasFDerivAt.comp g
      (scale k).hasFDerivAt).fderiv
  have h_fderiv_φ : ∀ k g v, fderiv ℝ (φ k) g v = fderiv ℝ (χ k) g v • c := fun k g v ↦ by
    have hs := ((hχ_diff k).differentiable (by simp) g).hasFDerivAt.smul_const c
    rw [hs.fderiv]; rfl
  have h_diff_eq : ∀ k g, ‖embedRaw ε M (φ k) g - constRaw ε M c g‖ ^ 2 =
      (ε * (χ k g - 1) ^ 2 + ∑ i : Fin n, (fderiv ℝ (χ k) g (EuclideanSpace.single i 1)) ^ 2) *
        (c ⬝ᵥ (M g *ᵥ c)) := by
    intro k g
    have h_sub : embedRaw ε M (φ k) g - constRaw ε M c g =
        mkJetFiber ((Real.sqrt ε * (χ k g - 1)) • (CFC.sqrt (M g) *ᵥ c))
          (fun i ↦ fderiv ℝ (χ k) g (EuclideanSpace.single i 1) • (CFC.sqrt (M g) *ᵥ c)) := by
      rw [embedRaw, constRaw, mkJetFiber_sub]
      congr 1
      · simp [φ, Matrix.mulVec_smul, sub_smul, smul_sub, mul_smul]
      · ext i a; simp [h_fderiv_φ, Matrix.mulVec_smul]
    rw [h_sub, norm_sq_mkJetFiber]
    have hS := sqrt_mulVec_dotProduct (hM_pos g).posSemidef c c
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hS]
    have h1 : Real.sqrt ε * (χ k g - 1) * (Real.sqrt ε * (χ k g - 1) * (c ⬝ᵥ (M g *ᵥ c))) =
        ε * (χ k g - 1) ^ 2 * (c ⬝ᵥ (M g *ᵥ c)) := by
      calc _ = (Real.sqrt ε * Real.sqrt ε) * (χ k g - 1) ^ 2 * (c ⬝ᵥ (M g *ᵥ c)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hε.le]
    have h2 : ∑ i : Fin n, fderiv ℝ (χ k) g (EuclideanSpace.single i 1) *
        (fderiv ℝ (χ k) g (EuclideanSpace.single i 1) * (c ⬝ᵥ (M g *ᵥ c))) =
        (∑ i : Fin n, (fderiv ℝ (χ k) g (EuclideanSpace.single i 1)) ^ 2) *
          (c ⬝ᵥ (M g *ᵥ c)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2, ← add_mul]
  let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun g ↦ (ε + (n : ℝ) * B ^ 2) * (quadFormCLM d c (M g))
  have hbound_int : Integrable bound volume :=
    ((quadFormCLM d c).integrable_comp hM_int).const_mul _
  have hF_meas : ∀ k, AEStronglyMeasurable (fun g ↦ ‖w k g - ζ₀ g‖ ^ 2) volume := fun k ↦
    ((Lp.aestronglyMeasurable (w k)).sub (Lp.aestronglyMeasurable ζ₀)).norm.pow 2
  have hF_bound : ∀ k, ∀ᵐ g ∂volume, ‖‖w k g - ζ₀ g‖ ^ 2‖ ≤ bound g := fun k ↦ by
    filter_upwards [embedTest_ae ε hM_cont hM_pos (hφ_diff k) (hφ_supp k),
      constHilb_ae hε hM_cont hM_pos hM_int c] with g hwg hζg
    rw [Real.norm_of_nonneg (sq_nonneg _), hwg, hζg, h_diff_eq]
    have h_quad_nn : 0 ≤ c ⬝ᵥ (M g *ᵥ c) := by
      simpa [star_trivial] using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg c
    have h_chi : (χ k g - 1) ^ 2 ≤ 1 := by
      have h0 := b.nonneg (x := scale k g); have h1 := b.le_one (x := scale k g); nlinarith
    have h_fd : ∀ i : Fin n, (fderiv ℝ (χ k) g (EuclideanSpace.single i 1)) ^ 2 ≤ B ^ 2 := by
      intro i
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h_scale_norm : ‖scale k (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 := by
        simp only [scale, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hk_pos)]
        calc ((k : ℝ) + 1)⁻¹ * ‖EuclideanSpace.single i (1 : ℝ)‖
            ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ (by linarith))
              (by simp [PiLp.norm_single]) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have h_abs : |fderiv ℝ (χ k) g (EuclideanSpace.single i 1)| ≤ B := by
        rw [← Real.norm_eq_abs, h_fderiv_χ, ContinuousLinearMap.comp_apply]
        exact (ContinuousLinearMap.le_opNorm _ _).trans <|
          (mul_le_mul (hB (scale k g)) h_scale_norm (norm_nonneg _)
            (le_trans (norm_nonneg _) (hB 0))).trans_eq (mul_one B)
      calc _ = |fderiv ℝ (χ k) g (EuclideanSpace.single i 1)| ^ 2 := (sq_abs _).symm
        _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    exact mul_le_mul_of_nonneg_right
      (add_le_add ((mul_le_mul_of_nonneg_left h_chi hε.le).trans_eq (mul_one ε))
        ((Finset.sum_le_sum fun i _ ↦ h_fd i).trans_eq (by simp))) h_quad_nn
  have hF_lim : ∀ᵐ g ∂volume, Tendsto (fun k ↦ ‖w k g - ζ₀ g‖ ^ 2) atTop (𝓝 0) := by
    have h_all : ∀ g, ∃ N : ℕ, ∀ k ≥ N, embedRaw ε M (φ k) g - constRaw ε M c g = 0 := by
      intro g
      have h_tend : Tendsto (fun k : ℕ ↦ ‖scale k g‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simp_rw [← one_div]; exact tendsto_one_div_add_atTop_nhds_zero_nat
        rw [show (fun k : ℕ ↦ ‖scale k g‖) = fun k : ℕ ↦ |((k : ℝ) + 1)⁻¹| * ‖g‖ from
          funext fun k ↦ by simp [scale, norm_smul]]
        simpa using h1.abs.mul_const ‖g‖
      obtain ⟨N, hN⟩ := eventually_atTop.mp (h_tend.eventually (gt_mem_nhds zero_lt_one))
      refine ⟨N, fun k hk ↦ ?_⟩
      have hball : scale k g ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hN k hk
      have hev_b : (b : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 (scale k g)] fun _ ↦ 1 :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hball) fun y hy ↦
          b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      have hb1 : χ k g = 1 := by simpa [χ] using hev_b.eq_of_nhds
      have hfd0 : fderiv ℝ (χ k) g = 0 := by
        rw [h_fderiv_χ, hev_b.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_comp]
      have h_norm0 : ‖embedRaw ε M (φ k) g - constRaw ε M c g‖ ^ 2 = 0 := by
        rw [h_diff_eq, hb1, hfd0]; simp
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm0)
    have h_ae_eq : ∀ k, ∀ᵐ g ∂volume,
        ‖w k g - ζ₀ g‖ ^ 2 = ‖embedRaw ε M (φ k) g - constRaw ε M c g‖ ^ 2 := fun k ↦ by
      filter_upwards [embedTest_ae ε hM_cont hM_pos (hφ_diff k) (hφ_supp k),
        constHilb_ae hε hM_cont hM_pos hM_int c] with g hwg hζg
      rw [hwg, hζg]
    filter_upwards [ae_all_iff.2 h_ae_eq] with g hg
    obtain ⟨N, hN⟩ := h_all g
    exact tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ by
      rw [hg k, hN k hk, norm_zero, sq, zero_mul]
  have h_int_tend : Tendsto (fun k ↦ ∫ g, ‖w k g - ζ₀ g‖ ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  have h_norm_sq : ∀ k, ‖w k - ζ₀‖ ^ 2 = ∫ g, ‖w k g - ζ₀ g‖ ^ 2 := fun k ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (w k) ζ₀] with g hg
    dsimp only [Pi.sub_apply] at hg; rw [hg, real_inner_self_eq_norm_sq]
  have h_tend_norm : Tendsto (fun k ↦ ‖w k - ζ₀‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp (h_int_tend.congr fun k ↦ (h_norm_sq k).symm)
    simpa only [Function.comp_apply, Real.sqrt_zero] using
      h.congr (fun k ↦ Real.sqrt_sq (norm_nonneg _))
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact mem_closure_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.2 h_tend_norm)
    (Filter.Eventually.of_forall hw_mem)

end HilbertProjection

/-! ### 3. Resolvent Pairing, Local $W^{1,2}$ and $W^{2,2}$ Helpers -/

section ResolventHelpers

private lemma continuous_jetFst {n d : ℕ} :
    Continuous (fun z : JetFiber n d ↦ z.ofLp.1) :=
  continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (Vec d) (GradVec n d)).continuous

private lemma continuous_jetSnd {n d : ℕ} :
    Continuous (fun z : JetFiber n d ↦ z.ofLp.2) :=
  continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (Vec d) (GradVec n d)).continuous

private lemma aestronglyMeasurable_fin_fun {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : ℕ} {F : X → Fin m → ℝ} (hF : ∀ i, AEStronglyMeasurable (fun x ↦ F x i) μ) :
    AEStronglyMeasurable F μ := by
  rw [show F = fun x ↦ ∑ i : Fin m, (F x i) • (Pi.single i (1 : ℝ) : Fin m → ℝ) from
    funext fun x ↦ funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (continuous_id.smul continuous_const).comp_aestronglyMeasurable (hF i)

private lemma exists_sqrt_inv_bound {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖(CFC.sqrt (M g))⁻¹‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    R).exists_bound_of_continuousOn (continuous_cfc_sqrt_inv_comp hM_cont hM_pos).continuousOn
  exact ⟨max C₀ 0, le_max_right _ _, fun g hg ↦
    (hC₀ g (Metric.ball_subset_closedBall hg)).trans (le_max_left _ _)⟩

private lemma du_norm_bound_component {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_pos : ∀ g, (M g).PosDef) {ε : ℝ} {ζ : WeightedHilbert n d}
    {u : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    {du : Fin n → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hζ_repr : ∀ g, ζ g = mkJetFiber (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g))
      (fun i ↦ CFC.sqrt (M g) *ᵥ du i g))
    {Cinv : ℝ} (g : EuclideanSpace ℝ (Fin n))
    (hCg : ‖(CFC.sqrt (M g))⁻¹‖ ≤ Cinv) (i : Fin n) :
    ‖WithLp.toLp 2 (du i g)‖ ≤ Cinv * ‖(ζ g).ofLp.2.ofLp i‖ := by
  have h1 : CFC.sqrt (M g) *ᵥ du i g = ((ζ g).ofLp.2.ofLp i).ofLp := by
    have h := congrArg (fun z : JetFiber n d ↦ (z.ofLp.2.ofLp i).ofLp) (hζ_repr g)
    simpa [mkJetFiber] using h.symm
  have hdu_eq : du i g = (CFC.sqrt (M g))⁻¹ *ᵥ ((ζ g).ofLp.2.ofLp i).ofLp := by
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hM_pos g).isUnit_det_sqrt,
      Matrix.one_mulVec]
  rw [show WithLp.toLp 2 (du i g) = (EuclideanSpace.equiv (Fin d) ℝ).symm
      ((CFC.sqrt (M g))⁻¹ *ᵥ ((ζ g).ofLp.2.ofLp i).ofLp) from by
    ext b; simpa using congrFun hdu_eq b]
  exact ((CFC.sqrt (M g))⁻¹.l2_opNorm_mulVec ((ζ g).ofLp.2.ofLp i)).trans
    (mul_le_mul_of_nonneg_right hCg (norm_nonneg _))

private lemma du_norm_bound {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_pos : ∀ g, (M g).PosDef) {ε : ℝ} {ζ : WeightedHilbert n d}
    {u : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    {du : Fin n → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hζ_repr : ∀ g, ζ g = mkJetFiber (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g))
      (fun i ↦ CFC.sqrt (M g) *ᵥ du i g))
    {Cinv : ℝ} (hCinv_nn : 0 ≤ Cinv) (g : EuclideanSpace ℝ (Fin n))
    (hCg : ‖(CFC.sqrt (M g))⁻¹‖ ≤ Cinv) (i : Fin n) : ‖WithLp.toLp 2 (du i g)‖ ≤ Cinv * ‖ζ g‖ :=
  (du_norm_bound_component hM_pos hζ_repr g hCg i).trans (mul_le_mul_of_nonneg_left
    ((PiLp.norm_apply_le (ζ g).ofLp.2 i).trans (WithLp.norm_snd_le (Vec d) (ζ g))) hCinv_nn)

private lemma jet_pairing_eq {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_pos : ∀ g, (M g).PosDef) {ε : ℝ} (hε : 0 < ε)
    {ftilde : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} {rhsHilb ζ : WeightedHilbert n d}
    (hrhs_ae : (rhsHilb : EuclideanSpace ℝ (Fin n) → JetFiber n d) =ᵐ[volume]
      fun g ↦ mkJetFiber ((Real.sqrt ε)⁻¹ • (CFC.sqrt (M g) *ᵥ ftilde g)) 0)
    {u : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    {du : Fin n → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hζ_repr : ∀ g, ζ g = mkJetFiber (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g))
      (fun i ↦ CFC.sqrt (M g) *ᵥ du i g))
    {v : WeightedHilbert n d}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    {dψ : Fin n → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (h_inn_eq : ⟪ζ, v⟫_ℝ = ⟪rhsHilb, v⟫_ℝ)
    (hv_ae : (v : EuclideanSpace ℝ (Fin n) → JetFiber n d) =ᵐ[volume]
      fun g ↦ mkJetFiber (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ ψ g))
        (fun i ↦ CFC.sqrt (M g) *ᵥ dψ i g)) :
    (∫ g, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ dψ i g)) + ε * ∫ g, u g ⬝ᵥ (M g *ᵥ ψ g) =
      ∫ g, ftilde g ⬝ᵥ (M g *ᵥ ψ g) := by
  have h_lhs : ⟪ζ, v⟫_ℝ =
      (∫ g, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ dψ i g)) + ε * ∫ g, u g ⬝ᵥ (M g *ᵥ ψ g) := by
    rw [L2.inner_def]
    have h_split : (fun g ↦ ⟪ζ g, v g⟫_ℝ) =ᵐ[volume]
        fun g ↦ (∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ dψ i g)) + ε * (u g ⬝ᵥ (M g *ᵥ ψ g)) := by
      filter_upwards [hv_ae] with g hg
      rw [hζ_repr g, hg, inner_mkJetFiber]
      have h1 : (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g)) ⬝ᵥ
          (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ ψ g)) = ε * (u g ⬝ᵥ (M g *ᵥ ψ g)) := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          Real.mul_self_sqrt hε.le, sqrt_mulVec_dotProduct (hM_pos g).posSemidef]
      have h2 : ∀ i : Fin n, (CFC.sqrt (M g) *ᵥ du i g) ⬝ᵥ (CFC.sqrt (M g) *ᵥ dψ i g) =
          du i g ⬝ᵥ (M g *ᵥ dψ i g) := fun i ↦
        sqrt_mulVec_dotProduct (hM_pos g).posSemidef _ _
      simp_rw [h1, h2]; ring
    have h_fst_int : Integrable (fun g ↦ ε * (u g ⬝ᵥ (M g *ᵥ ψ g))) volume := by
      have h_fst_eq : (fun g ↦ ε * (u g ⬝ᵥ (M g *ᵥ ψ g))) =ᵐ[volume]
          fun g ↦ ⟪(ζ g).ofLp.1, (v g).ofLp.1⟫_ℝ := by
        filter_upwards [hv_ae] with g hg
        rw [hζ_repr g, hg, mkJetFiber, mkJetFiber]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc,
          Real.mul_self_sqrt hε.le, sqrt_mulVec_dotProduct (hM_pos g).posSemidef]
        have hc := (hM_pos g).isHermitian.star_dotProduct_mulVec_comm (u g) (ψ g)
        simp only [star_trivial] at hc; rw [hc, dotProduct_comm]
      have h1 : MemLp (fun g ↦ (ζ g).ofLp.1) 2 volume := (Lp.memLp ζ).of_le
        (continuous_jetFst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ζ))
        (Filter.Eventually.of_forall fun g ↦ WithLp.norm_fst_le (Vec d) (ζ g))
      have h2 : MemLp (fun g ↦ (v g).ofLp.1) 2 volume := (Lp.memLp v).of_le
        (continuous_jetFst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
        (Filter.Eventually.of_forall fun g ↦ WithLp.norm_fst_le (Vec d) (v g))
      exact (MeasureTheory.L2.integrable_inner (h1.toLp _) (h2.toLp _)).congr (by
        filter_upwards [h_fst_eq, h1.coeFn_toLp, h2.coeFn_toLp] with g ha hb hc
        rw [hb, hc, ← ha])
    have h_snd_int : Integrable (fun g ↦ ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ dψ i g)) volume := by
      have h_snd_eq : (fun g ↦ ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ dψ i g)) =ᵐ[volume]
          fun g ↦ ⟪(ζ g).ofLp.2, (v g).ofLp.2⟫_ℝ := by
        filter_upwards [hv_ae] with g hg
        rw [hζ_repr g, hg, mkJetFiber, mkJetFiber]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← sqrt_mulVec_dotProduct (hM_pos g).posSemidef (du i g) (dψ i g)]
        simp [dotProduct, mul_comm]
      have h1 : MemLp (fun g ↦ (ζ g).ofLp.2) 2 volume := (Lp.memLp ζ).of_le
        (continuous_jetSnd.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ζ))
        (Filter.Eventually.of_forall fun g ↦ WithLp.norm_snd_le (Vec d) (ζ g))
      have h2 : MemLp (fun g ↦ (v g).ofLp.2) 2 volume := (Lp.memLp v).of_le
        (continuous_jetSnd.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
        (Filter.Eventually.of_forall fun g ↦ WithLp.norm_snd_le (Vec d) (v g))
      exact (MeasureTheory.L2.integrable_inner (h1.toLp _) (h2.toLp _)).congr (by
        filter_upwards [h_snd_eq, h1.coeFn_toLp, h2.coeFn_toLp] with g ha hb hc
        rw [hb, hc, ← ha])
    rw [integral_congr_ae h_split, integral_add h_snd_int h_fst_int, integral_const_mul]
  have h_rhs : ⟪rhsHilb, v⟫_ℝ = ∫ g, ftilde g ⬝ᵥ (M g *ᵥ ψ g) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hrhs_ae, hv_ae] with g hrhs hg
    rw [hrhs, hg, inner_mkJetFiber]
    simp only [Pi.zero_apply, zero_dotProduct, Finset.sum_const_zero, add_zero,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne', one_mul,
      sqrt_mulVec_dotProduct (hM_pos g).posSemidef]
  rw [← h_lhs, h_inn_eq, h_rhs]

private lemma integral_ftilde_mulVec_const_eq_zero {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef) (hM_int : Integrable M volume)
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (c : Fin d → ℝ) :
    ∫ g, (f g - matrixWeightedMean M Set.univ f) ⬝ᵥ (M g *ᵥ c) = 0 := by
  let c₀ := matrixWeightedMean M Set.univ f
  have hZ_pos := posDef_matrixWeightTotal M Set.univ ⟨0, Set.mem_univ 0⟩ isOpen_univ
    hM_cont.continuousOn hM_int.integrableOn fun g _ ↦ hM_pos g
  have h_int_Mf : Integrable (fun g ↦ M g *ᵥ f g) volume :=
    (hM_cont.matrix_mulVec hf_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hf_supp fun g hg ↦ by
        by_contra hnot; exact hg (by simp [image_eq_zero_of_notMem_tsupport hnot]))
  have h_int_Mc₀ : Integrable (fun g ↦ M g *ᵥ c₀) volume :=
    (mulVecRightCLM d c₀).integrable_comp hM_int
  have h_comm : ∫ g, M g *ᵥ c₀ = matrixWeightTotal M Set.univ *ᵥ c₀ := by
    have hc := (mulVecRightCLM d c₀).integral_comp_comm hM_int
    change ∫ g, mulVecRightCLM d c₀ (M g) = mulVecRightCLM d c₀ (∫ g, M g) at hc
    simpa [mulVecRightCLM, matrixWeightTotal_def, setIntegral_univ] using hc
  have h_mean_eq : matrixWeightTotal M Set.univ *ᵥ c₀ = ∫ g, M g *ᵥ f g := by
    change matrixWeightTotal M Set.univ *ᵥ matrixWeightedMean M Set.univ f = ∫ g, M g *ᵥ f g
    rw [matrixWeightedMean_def, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (Ne.isUnit hZ_pos.det_pos.ne'), one_mulVec, setIntegral_univ]
  have h_sub_eq : (fun g ↦ (f g - c₀) ⬝ᵥ (M g *ᵥ c)) =
      fun g ↦ dotCLM d c (((fun y ↦ M y *ᵥ f y) - (fun y ↦ M y *ᵥ c₀)) g) := by
    ext g
    have h := (hM_pos g).isHermitian.star_dotProduct_mulVec_comm (f g - c₀) c
    simp only [star_trivial] at h; rw [h, Matrix.mulVec_sub]; rfl
  rw [h_sub_eq]
  have hc2 := (dotCLM d c).integral_comp_comm (h_int_Mf.sub h_int_Mc₀)
  dsimp only [Pi.sub_apply] at hc2
  exact hc2.trans (by
    rw [integral_sub h_int_Mf h_int_Mc₀, h_comm, h_mean_eq, sub_self, map_zero])

private lemma row_sqrt_inv_dot_sqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (a : Fin d) (z : Fin d → ℝ) :
    ((CFC.sqrt A)⁻¹ a) ⬝ᵥ (CFC.sqrt A *ᵥ z) = z a := by
  change (((CFC.sqrt A)⁻¹ *ᵥ (CFC.sqrt A *ᵥ z)) a) = z a
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA.isUnit_det_sqrt, Matrix.one_mulVec]

private lemma weakLineDeriv_of_resolvent {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef)
    {ε : ℝ} (hε : 0 < ε) {ζ : WeightedHilbert n d}
    (hζ_mem : ζ ∈ (testSubmodule ε hM_cont hM_pos).topologicalClosure)
    {u : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    {du : Fin n → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hζ_repr : ∀ g, ζ g = mkJetFiber (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g))
      (fun i ↦ CFC.sqrt (M g) *ᵥ du i g))
    {R : ℝ} (a : Fin d)
    (hu_a_mem : MemLp (fun g ↦ u g a) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)))
    (hG_a_mem : MemLp (fun g ↦ WithLp.toLp 2 (fun i : Fin n ↦ du i g a)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)))
    (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.HasWeakLineDerivOn volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ (fun g ↦ u g a)
      (fun g ↦ innerSL ℝ (WithLp.toLp 2 (fun i : Fin n ↦ du i g a)) v) v := by
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let u_a : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ u g a
  let G_a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun g ↦ WithLp.toLp 2 (fun i : Fin n ↦ du i g a)
  have hS_inv_cont := continuous_cfc_sqrt_inv_comp hM_cont hM_pos
  have hloc1 : LocallyIntegrableOn u_a (Ω : Set _) volume :=
    MeasureTheory.locallyIntegrableOn_of_locallyIntegrable_restrict
      (hu_a_mem.locallyIntegrable (by norm_num))
  have hloc2 : LocallyIntegrableOn (fun g ↦ innerSL ℝ (G_a g) v) (Ω : Set _) volume := by
    have hm : MemLp (fun g ↦ innerSL ℝ (G_a g) v) 2 (volume.restrict (Ω : Set _)) := by
      refine (hG_a_mem.norm.const_mul ‖v‖).mono
        (((ContinuousLinearMap.apply ℝ ℝ v).comp
          (innerSL ℝ)).continuous.comp_aestronglyMeasurable hG_a_mem.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun g ↦ ?_)
      simp only [innerSL_apply_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg (G_a g)))]
      exact (abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)
    exact MeasureTheory.locallyIntegrableOn_of_locallyIntegrable_restrict
      (hm.locallyIntegrable (by norm_num))
  refine (TauCeti.hasWeakLineDerivOn_iff_testFunction).2 ⟨inferInstance, hloc1, hloc2, fun η ↦ ?_⟩
  let ψRaw : EuclideanSpace ℝ (Fin n) → JetFiber n d := fun g ↦
    mkJetFiber
      (((Real.sqrt ε)⁻¹ * lineDeriv ℝ (η : EuclideanSpace ℝ (Fin n) → ℝ) g v) •
        (CFC.sqrt (M g))⁻¹ a)
      (fun i ↦ ((η : EuclideanSpace ℝ (Fin n) → ℝ) g * v.ofLp i) • (CFC.sqrt (M g))⁻¹ a)
  have hψ_cont : Continuous ψRaw :=
    continuous_mkJetFiber
      ((continuous_const.mul (((η.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const).congr fun g ↦
          ((η.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv).symm)).smul
        ((continuous_apply a).comp hS_inv_cont))
      (continuous_pi fun i ↦ (η.continuous.mul continuous_const).smul
        ((continuous_apply a).comp hS_inv_cont))
  have hψ_supp : HasCompactSupport ψRaw := by
    refine HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport fun g hg ↦ ?_
    by_contra hnot
    have hev : (η : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 g] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hη0 : (η : EuclideanSpace ℝ (Fin n) → ℝ) g = 0 := hev.eq_of_nhds
    have hld0 : lineDeriv ℝ (η : EuclideanSpace ℝ (Fin n) → ℝ) g v = 0 := by
      rw [(η.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv, hev.fderiv_eq, fderiv_zero]
      rfl
    apply hg; apply (WithLp.equiv 2 _).injective; ext <;> simp [ψRaw, hη0, hld0, mkJetFiber]
  let ψHilb : WeightedHilbert n d := (hψ_cont.memLp_of_hasCompactSupport hψ_supp).toLp ψRaw
  have h_ortho_test : ∀ w ∈ testSubmodule ε hM_cont hM_pos, ⟪ψHilb, w⟫_ℝ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨φ, hφ_diff, hφ_supp, rfl⟩
        rw [L2.inner_def]
        have h_eq : (fun g ↦ ⟪ψHilb g, embedTest ε hM_cont hM_pos hφ_diff hφ_supp g⟫_ℝ) =ᵐ[volume]
            fun g ↦ lineDeriv ℝ (η : _ → ℝ) g v * φ g a +
              (η : _ → ℝ) g * fderiv ℝ (fun y ↦ φ y a) g v := by
          filter_upwards [(hψ_cont.memLp_of_hasCompactSupport hψ_supp).coeFn_toLp,
            embedTest_ae ε hM_cont hM_pos hφ_diff hφ_supp] with g hg1 hg2
          rw [hg1, hg2]; dsimp only [ψRaw, embedRaw]; rw [inner_mkJetFiber]
          have h_t1 :
              (((Real.sqrt ε)⁻¹ * lineDeriv ℝ (η : _ → ℝ) g v) • (CFC.sqrt (M g))⁻¹ a) ⬝ᵥ
                (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ φ g)) =
                lineDeriv ℝ (η : _ → ℝ) g v * φ g a := by
            rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
              row_sqrt_inv_dot_sqrt (hM_pos g) a (φ g), ← mul_assoc,
              mul_comm ((Real.sqrt ε)⁻¹ * _), ← mul_assoc,
              mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne', one_mul]
          have h_t2 :
              ∑ i : Fin n,
                (((η : _ → ℝ) g * v.ofLp i) • (CFC.sqrt (M g))⁻¹ a) ⬝ᵥ
                  (CFC.sqrt (M g) *ᵥ fderiv ℝ φ g (EuclideanSpace.single i 1)) =
                (η : _ → ℝ) g * fderiv ℝ (fun y ↦ φ y a) g v := by
            have h_fd : fderiv ℝ (fun y ↦ φ y a) g v =
                ∑ i : Fin n, v.ofLp i * fderiv ℝ φ g (EuclideanSpace.single i 1) a := by
              have hcomp := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d)
                (φ := fun _ ↦ ℝ) a).hasFDerivAt.comp g
                  ((hφ_diff.differentiable (by simp)) g).hasFDerivAt
              have h_proj : fderiv ℝ (fun y ↦ φ y a) g v = fderiv ℝ φ g v a := by
                rw [show (fun y ↦ φ y a) = (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d)
                  (φ := fun _ ↦ ℝ) a) ∘ φ from rfl, hcomp.fderiv]; rfl
              rw [h_proj]
              have hv_sum : v = ∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
                ext j
                simp only [EuclideanSpace.single, WithLp.ofLp_sum, WithLp.ofLp_smul,
                  PiLp.ofLp_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm])
                  (fun h ↦ (h (Finset.mem_univ j)).elim)]
                simp
              conv_lhs => rw [hv_sum, map_sum]
              simp [map_smul, Finset.sum_apply]
            rw [h_fd, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_dotProduct, smul_eq_mul, row_sqrt_inv_dot_sqrt (hM_pos g)]; ring
          rw [h_t1, h_t2]
        rw [integral_congr_ae h_eq]
        have h_φa_weak : TauCeti.HasWeakFDerivOn volume Ω (fun y ↦ φ y a)
            (fun y ↦ fderiv ℝ (fun z ↦ φ z a) y) :=
          TauCeti.hasWeakFDerivOn_of_differentiableOn
            ((((contDiff_pi.1 hφ_diff) a).continuous_fderiv
              (by simp)).locallyIntegrable.locallyIntegrableOn _)
            fun y _ ↦ (((contDiff_pi.1 hφ_diff) a).differentiable (by simp)) y
        have h_ibp :=
          (TauCeti.hasWeakFDerivOn_iff.1 h_φa_weak v).integral_lineDeriv_smul_eq_neg_integral_smul η
        have h_int1 : Integrable (fun g ↦ lineDeriv ℝ (η : _ → ℝ) g v * φ g a) volume :=
          TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
            (((continuous_apply a).comp
              hφ_diff.continuous).locallyIntegrable.locallyIntegrableOn _) η v
        have h_int2 : Integrable (fun g ↦ (η : _ → ℝ) g * fderiv ℝ (fun y ↦ φ y a) g v) volume :=
          η.integrable_smul (((((contDiff_pi.1 hφ_diff) a).continuous_fderiv (by simp)).clm_apply
            (continuous_const : Continuous fun _ ↦ v)).locallyIntegrable.locallyIntegrableOn
              (Ω : Set _))
        rw [integral_add h_int1 h_int2]; simp only [smul_eq_mul] at h_ibp; linarith
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul r x _ hx => rw [inner_smul_right, hx, mul_zero]
  have h_psi_zeta : ⟪ψHilb, ζ⟫_ℝ = 0 :=
    (closure_minimal (fun w hw ↦ h_ortho_test w hw)
      (isClosed_eq (innerSL ℝ ψHilb).continuous continuous_const)) hζ_mem
  rw [L2.inner_def] at h_psi_zeta
  have h_eq_z : (fun g ↦ ⟪ψHilb g, ζ g⟫_ℝ) =ᵐ[volume]
      fun g ↦ lineDeriv ℝ (η : _ → ℝ) g v * u_a g + (η : _ → ℝ) g * innerSL ℝ (G_a g) v := by
    filter_upwards [(hψ_cont.memLp_of_hasCompactSupport hψ_supp).coeFn_toLp] with g hg
    rw [hg]; dsimp only [ψRaw]; rw [hζ_repr g, inner_mkJetFiber]
    have h1 :
        (((Real.sqrt ε)⁻¹ * lineDeriv ℝ (η : _ → ℝ) g v) • (CFC.sqrt (M g))⁻¹ a) ⬝ᵥ
          (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g)) = lineDeriv ℝ (η : _ → ℝ) g v * u_a g := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        row_sqrt_inv_dot_sqrt (hM_pos g) a (u g), ← mul_assoc,
        mul_comm ((Real.sqrt ε)⁻¹ * _), ← mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne', one_mul]
    have h2 :
        ∑ i : Fin n,
          (((η : _ → ℝ) g * v.ofLp i) • (CFC.sqrt (M g))⁻¹ a) ⬝ᵥ (CFC.sqrt (M g) *ᵥ du i g) =
          (η : _ → ℝ) g * innerSL ℝ (G_a g) v := by
      have h_inn : innerSL ℝ (G_a g) v = ∑ i : Fin n, v.ofLp i * du i g a := by
        simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, G_a]
      rw [h_inn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul, row_sqrt_inv_dot_sqrt (hM_pos g) a (du i g)]; ring
    rw [h1, h2]
  have hi1 : Integrable (fun g ↦ lineDeriv ℝ (η : _ → ℝ) g v * u_a g) volume := by
    simpa only [smul_eq_mul] using
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc1 η v
  have hi2 : Integrable (fun g ↦ (η : _ → ℝ) g * innerSL ℝ (G_a g) v) volume := by
    simpa only [smul_eq_mul] using η.integrable_smul hloc2
  rw [integral_congr_ae h_eq_z, integral_add hi1 hi2] at h_psi_zeta
  simp only [smul_eq_mul]
  change ∫ x, lineDeriv ℝ (η : _ → ℝ) x v * u_a x = -∫ x, (η : _ → ℝ) x * innerSL ℝ (G_a x) v
  linarith

private lemma exists_w1p_ball_of_resolvent {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef) {ε : ℝ} (hε : 0 < ε)
    {ζ : WeightedHilbert n d}
    (hζ_mem : ζ ∈ (testSubmodule ε hM_cont hM_pos).topologicalClosure)
    {u : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    {du : Fin n → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hζ_repr : ∀ g, ζ g = mkJetFiber (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g))
      (fun i ↦ CFC.sqrt (M g) *ᵥ du i g))
    (hu_meas : AEStronglyMeasurable u volume)
    (hdu_meas : ∀ i : Fin n, AEStronglyMeasurable (du i) volume) {R : ℝ} (a : Fin d) :
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∃ uComp : TauCeti.W1p volume Ω 2,
      (TauCeti.W1p.value uComp =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ u g a) ∧
      (TauCeti.W1p.gradient uComp =ᵐ[volume.restrict (Ω : Set _)]
        fun g ↦ WithLp.toLp 2 (fun i : Fin n ↦ du i g a)) := by
  intro Ω
  obtain ⟨Cinv, hCinv_nn, hCinv⟩ := exists_sqrt_inv_bound hM_cont hM_pos R
  let u_a : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ u g a
  let G_a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun g ↦ WithLp.toLp 2 (fun i : Fin n ↦ du i g a)
  have hu_from_zeta : ∀ g, u g = (Real.sqrt ε)⁻¹ • ((CFC.sqrt (M g))⁻¹ *ᵥ (ζ g).ofLp.1.ofLp) := by
    intro g
    have h1 : Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g) = (ζ g).ofLp.1.ofLp := by
      have h := congrArg (fun z : JetFiber n d ↦ z.ofLp.1.ofLp) (hζ_repr g)
      simpa [mkJetFiber] using h.symm
    have hinv := Matrix.nonsing_inv_mul _ (hM_pos g).isUnit_det_sqrt
    rw [← h1, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne',
      one_smul, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hu_a_mem : MemLp u_a 2 (volume.restrict (Ω : Set _)) := by
    refine (((Lp.memLp ζ).norm.restrict (Ω : Set _)).const_mul ((Real.sqrt ε)⁻¹ * Cinv)).mono
      (((continuous_apply a).comp_aestronglyMeasurable hu_meas).restrict) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with g hg
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hCinv_nn)
      (norm_nonneg _))]
    have h1 : WithLp.toLp 2 (u g) = (Real.sqrt ε)⁻¹ •
        ((EuclideanSpace.equiv (Fin d) ℝ).symm ((CFC.sqrt (M g))⁻¹ *ᵥ (ζ g).ofLp.1.ofLp)) := by
      ext b; simpa using congrFun (hu_from_zeta g) b
    refine (PiLp.norm_apply_le (WithLp.toLp 2 (u g)) a).trans ?_
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc _ ≤ (Real.sqrt ε)⁻¹ * (‖(CFC.sqrt (M g))⁻¹‖ * ‖(ζ g).ofLp.1‖) := by
            gcongr; exact (CFC.sqrt (M g))⁻¹.l2_opNorm_mulVec (ζ g).ofLp.1
      _ ≤ (Real.sqrt ε)⁻¹ * (Cinv * ‖ζ g‖) := by
          gcongr
          · exact hCinv g hg
          · exact WithLp.norm_fst_le (Vec d) (ζ g)
      _ = _ := by ring
  have hG_a_mem : MemLp G_a 2 (volume.restrict (Ω : Set _)) := by
    refine (((Lp.memLp ζ).norm.restrict (Ω : Set _)).const_mul Cinv).mono
      ((PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp_aestronglyMeasurable
        (aestronglyMeasurable_fin_fun fun i ↦ ((continuous_apply a).comp_aestronglyMeasurable
          (hdu_meas i)).restrict)) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with g hg
    rw [Real.norm_of_nonneg (mul_nonneg hCinv_nn (norm_nonneg _))]
    have hsq : ‖G_a g‖ ^ 2 ≤ (Cinv * ‖ζ g‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin n, (G_a g).ofLp i ^ 2
          ≤ ∑ i : Fin n, ‖WithLp.toLp 2 (du i g)‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              have hle := PiLp.norm_apply_le (WithLp.toLp 2 (du i g)) a
              dsimp only [WithLp.ofLp_toLp] at hle; rw [Real.norm_eq_abs] at hle
              calc (du i g a) ^ 2 = |du i g a| ^ 2 := (sq_abs _).symm
                _ ≤ ‖WithLp.toLp 2 (du i g)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ ≤ ∑ i : Fin n, (Cinv * ‖(ζ g).ofLp.2.ofLp i‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
              (du_norm_bound_component hM_pos hζ_repr g (hCinv g hg) i) 2
        _ = Cinv ^ 2 * ‖(ζ g).ofLp.2‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
        _ ≤ Cinv ^ 2 * ‖ζ g‖ ^ 2 := by gcongr; exact WithLp.norm_snd_le (Vec d) (ζ g)
        _ = (Cinv * ‖ζ g‖) ^ 2 := by ring
    rw [← Real.sqrt_sq (norm_nonneg (G_a g))]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hCinv_nn (norm_nonneg _)))
  have hweak_u : TauCeti.HasWeakFDerivOn volume Ω u_a (fun g ↦ innerSL ℝ (G_a g)) :=
    TauCeti.hasWeakFDerivOn_iff.2 fun v ↦
      weakLineDeriv_of_resolvent hM_cont hM_pos hε hζ_mem hζ_repr a hu_a_mem hG_a_mem v
  let uComp : TauCeti.W1p volume Ω 2 :=
    TauCeti.W1p.mk (hu_a_mem.toLp u_a) (hG_a_mem.toLp G_a)
      ((hweak_u.congr_ae hu_a_mem.coeFn_toLp.symm).congr_ae_deriv (by
        filter_upwards [hG_a_mem.coeFn_toLp] with g hg; rw [hg]))
  refine ⟨uComp, ?_, ?_⟩
  · rw [TauCeti.W1p.value_mk]; exact hu_a_mem.coeFn_toLp
  · rw [TauCeti.W1p.gradient_mk]; exact hG_a_mem.coeFn_toLp

private lemma memLp_resolvent_forcing_corrs {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_diff : ContDiff ℝ ∞ M) (hM_pos : ∀ g, (M g).PosDef)
    {ε : ℝ} {ζ : WeightedHilbert n d}
    {u : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    {du : Fin n → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hζ_repr : ∀ g, ζ g = mkJetFiber (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g))
      (fun i ↦ CFC.sqrt (M g) *ᵥ du i g))
    (hdu_meas : ∀ i : Fin n, AEStronglyMeasurable (du i) volume) {R : ℝ} (a : Fin d) :
    ∀ i : Fin n, MemLp
      (fun g ↦ du i g ⬝ᵥ (partialDerivMatrix M i g *ᵥ ((M g)⁻¹ *ᵥ Pi.single a 1)))
      2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) := by
  intro i
  have hMinv_diff := contDiff_matrix_inv hM_diff fun g ↦ (hM_pos g).det_pos.ne'
  obtain ⟨Cinv, hCinv_nn, hCinv⟩ := exists_sqrt_inv_bound hM_diff.continuous hM_pos R
  let q_i : EuclideanSpace ℝ (Fin n) → Fin d → ℝ :=
    fun g ↦ partialDerivMatrix M i g *ᵥ ((M g)⁻¹ *ᵥ Pi.single a 1)
  have hq_cont : Continuous q_i :=
    ((hM_diff.continuous_fderiv (by simp)).clm_apply continuous_const).matrix_mulVec
      (hMinv_diff.continuous.matrix_mulVec continuous_const)
  obtain ⟨Cq₀, hCq₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    R).exists_bound_of_continuousOn
      ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp hq_cont).continuousOn
  let Cq : ℝ := max Cq₀ 0
  have hCq_nn : 0 ≤ Cq := le_max_right Cq₀ 0
  refine (((Lp.memLp ζ).norm.restrict (Metric.ball 0 R)).const_mul (Cq * Cinv)).mono ?_ ?_
  · simp_rw [dotProduct]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
      (((continuous_apply b).comp_aestronglyMeasurable (hdu_meas i)).restrict).mul
        ((continuous_apply b).comp hq_cont).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet)] with g hg
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hCq_nn hCinv_nn) (norm_nonneg _)),
      Real.norm_eq_abs]
    have h_inn := abs_real_inner_le_norm (WithLp.toLp 2 (du i g)) (WithLp.toLp 2 (q_i g))
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h_inn
    rw [dotProduct_comm] at h_inn
    have hdu_b := du_norm_bound hM_pos hζ_repr hCinv_nn g (hCinv g hg) i
    have hq_b : ‖WithLp.toLp 2 (q_i g)‖ ≤ Cq :=
      (hCq₀ g (Metric.ball_subset_closedBall hg)).trans (le_max_left _ _)
    calc |du i g ⬝ᵥ q_i g|
        ≤ (Cinv * ‖ζ g‖) * Cq :=
          h_inn.trans (mul_le_mul hdu_b hq_b (norm_nonneg _) (mul_nonneg hCinv_nn (norm_nonneg _)))
      _ = Cq * Cinv * ‖ζ g‖ := by ring

private lemma testFunction_energyForm_eq_resolvent_rhs {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_diff : ContDiff ℝ ∞ M) (hM_pos : ∀ g, (M g).PosDef)
    {ε : ℝ} {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} (hf_diff : ContDiff ℝ ∞ f)
    {ftilde : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hftilde_eq : ftilde = fun g ↦ f g - matrixWeightedMean M Set.univ f)
    {ζ : WeightedHilbert n d} {u : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    {du : Fin n → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hζ_repr : ∀ g, ζ g = mkJetFiber (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g))
      (fun i ↦ CFC.sqrt (M g) *ᵥ du i g))
    (hdu_meas : ∀ i : Fin n, AEStronglyMeasurable (du i) volume)
    (h_weak_pde : ∀ φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ g, ∑ i : Fin n,
        du i g ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (EuclideanSpace.single i 1))) +
        ε * ∫ g, u g ⬝ᵥ (M g *ᵥ φ g) =
        ∫ g, ftilde g ⬝ᵥ (M g *ᵥ φ g))
    {R : ℝ} (a : Fin d)
    (uComp : TauCeti.W1p volume ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ 2)
    (huComp_grad : TauCeti.W1p.gradient uComp =ᵐ[volume.restrict (Metric.ball 0 (2 * R))]
      fun g ↦ WithLp.toLp 2 (fun i : Fin n ↦ du i g a))
    (h_ua_mem : MemLp (fun g ↦ u g a) 2 (volume.restrict (Metric.ball 0 (2 * R))))
    (h_corr_mem : ∀ i : Fin n, MemLp
      (fun g ↦ du i g ⬝ᵥ (partialDerivMatrix M i g *ᵥ ((M g)⁻¹ *ᵥ Pi.single a 1)))
      2 (volume.restrict (Metric.ball 0 (2 * R))))
    (hF_mem : MemLp (fun g ↦ ftilde g a - ε * u g a +
      ∑ i : Fin n, du i g ⬝ᵥ (partialDerivMatrix M i g *ᵥ ((M g)⁻¹ *ᵥ Pi.single a 1))) 2
      (volume.restrict (Metric.ball 0 (2 * R))))
    (η : 𝓓(⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩, ℝ)) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 uComp
        (TauCeti.W1p.ofTestFunctionₗ volume ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ 2 η) =
      ∫ g in Metric.ball 0 (2 * R), (hF_mem.toLp _) g * (η : _ → ℝ) g := by
  let Ω₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
  have hMinv_diff : ContDiff ℝ ∞ (fun g ↦ (M g)⁻¹) :=
    contDiff_matrix_inv hM_diff fun g ↦ (hM_pos g).det_pos.ne'
  obtain ⟨Cinv, hCinv_nn, hCinv⟩ := exists_sqrt_inv_bound hM_diff.continuous hM_pos (2 * R)
  let wInv : EuclideanSpace ℝ (Fin n) → Fin d → ℝ := fun y ↦ (M y)⁻¹ *ᵥ Pi.single a (1 : ℝ)
  have hwInv_diff : ContDiff ℝ ∞ wInv := by
    rw [contDiff_pi]; intro b; simp_rw [wInv, Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun c _ ↦ ((matEntryCLM d b c).contDiff.comp hMinv_diff).mul contDiff_const
  let φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ := fun g ↦ (η : _ → ℝ) g • wInv g
  have h_pde_φ := h_weak_pde φ (η.contDiff.smul hwInv_diff) η.hasCompactSupport.smul_right
  have h_fderiv_φ : ∀ g (i : Fin n),
      M g *ᵥ fderiv ℝ φ g (EuclideanSpace.single i 1) =
        fderiv ℝ (η : _ → ℝ) g (EuclideanSpace.single i 1) • Pi.single a (1 : ℝ) -
          (η : _ → ℝ) g • (partialDerivMatrix M i g *ᵥ wInv g) := by
    intro g i
    let e_i := EuclideanSpace.single i (1 : ℝ)
    have h_prod : fderiv ℝ φ g e_i =
        fderiv ℝ (η : _ → ℝ) g e_i • wInv g + (η : _ → ℝ) g • fderiv ℝ wInv g e_i := by
      have hs := (η.contDiff.differentiable (by simp) g).hasFDerivAt.smul
        ((hwInv_diff.differentiable (by simp)) g).hasFDerivAt
      rw [show φ = (η : _ → ℝ) • wInv from rfl, hs.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]
    have h_fd_winv : fderiv ℝ wInv g e_i =
        fderiv ℝ (fun y ↦ (M y)⁻¹) g e_i *ᵥ Pi.single a (1 : ℝ) := by
      have hc := (mulVecRightCLM d (Pi.single a (1 : ℝ))).hasFDerivAt.comp g
        ((hMinv_diff.differentiable (by simp)) g).hasFDerivAt
      rw [show wInv = (mulVecRightCLM d (Pi.single a (1 : ℝ))) ∘ (fun y ↦ (M y)⁻¹) from rfl,
        hc.fderiv]; rfl
    have h_m_winv : M g *ᵥ wInv g = Pi.single a (1 : ℝ) := by
      simp only [wInv, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (Ne.isUnit (hM_pos g).det_pos.ne'), Matrix.one_mulVec]
    have h_m_fd : M g *ᵥ fderiv ℝ wInv g e_i = - (partialDerivMatrix M i g *ᵥ wInv g) := by
      rw [h_fd_winv, Matrix.mulVec_mulVec, mul_fderiv_inv_eq hM_diff hM_pos g e_i,
        Matrix.neg_mulVec, Matrix.mulVec_mulVec, partialDerivMatrix_def]
    rw [h_prod, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      h_m_winv, h_m_fd, smul_neg, ← sub_eq_add_neg]
  have h_m_phi : ∀ g, M g *ᵥ φ g = (η : _ → ℝ) g • Pi.single a (1 : ℝ) := fun g ↦ by
    simp only [φ, wInv, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (Ne.isUnit (hM_pos g).det_pos.ne'), Matrix.one_mulVec]
  have h_energy_lhs :
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 uComp
          (TauCeti.W1p.ofTestFunctionₗ volume Ω₂ 2 η) =
        ∫ g, ∑ i : Fin n, du i g a * fderiv ℝ (η : _ → ℝ) g (EuclideanSpace.single i 1) := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    have h_ae :
        (fun g ↦ TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin n) (Fin n) ℝ)
            (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω₂ 2 η) g)
            (TauCeti.W1p.gradient uComp g)) =ᵐ[volume.restrict (Ω₂ : Set _)]
          fun g ↦ ∑ i : Fin n, du i g a * fderiv ℝ (η : _ → ℝ) g (EuclideanSpace.single i 1) := by
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 η,
        huComp_grad] with g hg1 hg2
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hg1, hg2, TauCeti.PDE.matrixBilinearForm_apply,
        Matrix.one_mulVec]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ⟪_root_.gradient (η : _ → ℝ) g, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
          (_root_.gradient (η : _ → ℝ) g).ofLp i := by
        rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      have h2 := congrArg (fun L ↦ L (EuclideanSpace.single i (1 : ℝ)))
        (toDual_gradient (f := (η : _ → ℝ)) (x := g))
      simp only [InnerProductSpace.toDual_apply_apply] at h2
      rw [← h2.symm.trans h1, mul_comm]
    rw [integral_congr_ae h_ae]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ ?_
    have hev : (η : _ → ℝ) =ᶠ[𝓝 g] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hg (η.tsupport_subset hm)
    have hfd0 : fderiv ℝ (η : _ → ℝ) g = 0 := by rw [hev.fderiv_eq, fderiv_zero]; rfl
    simp [hfd0]
  have h_int_u : Integrable (fun g ↦ (η : _ → ℝ) g * u g a) volume :=
    η.integrable_smul (MeasureTheory.locallyIntegrableOn_of_locallyIntegrable_restrict
      (h_ua_mem.locallyIntegrable (by norm_num)))
  have h_int_f : Integrable (fun g ↦ (η : _ → ℝ) g * ftilde g a) volume :=
    η.integrable_smul (by
      rw [hftilde_eq]
      exact ((continuous_apply a).comp
        (hf_diff.continuous.sub continuous_const)).locallyIntegrable.locallyIntegrableOn _)
  have h_int_corr : Integrable (fun g ↦ (η : _ → ℝ) g * ∑ i : Fin n,
      du i g ⬝ᵥ (partialDerivMatrix M i g *ᵥ wInv g)) volume :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      η.integrable_smul (MeasureTheory.locallyIntegrableOn_of_locallyIntegrable_restrict
        ((h_corr_mem i).locallyIntegrable (by norm_num)))).congr
      (Filter.Eventually.of_forall fun g ↦ by simp only [Finset.mul_sum, smul_eq_mul, wInv])
  have h_int_d : Integrable (fun g ↦ ∑ i : Fin n, du i g a *
      fderiv ℝ (η : _ → ℝ) g (EuclideanSpace.single i 1)) volume := by
    refine MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have h_mem : MemLp (fun g ↦ du i g a) 2 (volume.restrict (Ω₂ : Set _)) := by
      refine (((Lp.memLp ζ).norm.restrict (Ω₂ : Set _)).const_mul Cinv).mono
        (((continuous_apply a).comp_aestronglyMeasurable (hdu_meas i)).restrict) ?_
      filter_upwards [ae_restrict_mem Ω₂.isOpen.measurableSet] with g hg
      rw [Real.norm_of_nonneg (mul_nonneg hCinv_nn (norm_nonneg _))]
      exact (PiLp.norm_apply_le (WithLp.toLp 2 (du i g)) a).trans
        (du_norm_bound hM_pos hζ_repr hCinv_nn g (hCinv g hg) i)
    simpa [smul_eq_mul, mul_comm] using TauCeti.integrable_fderiv_smul_of_locallyIntegrableOn
      (MeasureTheory.locallyIntegrableOn_of_locallyIntegrable_restrict
        (h_mem.locallyIntegrable (by norm_num))) η (EuclideanSpace.single i 1)
  have h_ex1 :
      (fun g ↦ ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (EuclideanSpace.single i 1))) =
        fun g ↦ (∑ i : Fin n, du i g a * fderiv ℝ (η : _ → ℝ) g (EuclideanSpace.single i 1)) -
          (η : _ → ℝ) g * ∑ i : Fin n, du i g ⬝ᵥ (partialDerivMatrix M i g *ᵥ wInv g) := by
    ext g; simp only [h_fderiv_φ, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_single, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h_ex2 : (fun g ↦ u g ⬝ᵥ (M g *ᵥ φ g)) = fun g ↦ (η : _ → ℝ) g * u g a := by
    ext g; simp [h_m_phi, dotProduct_smul, dotProduct_single]
  have h_ex3 : (fun g ↦ ftilde g ⬝ᵥ (M g *ᵥ φ g)) = fun g ↦ (η : _ → ℝ) g * ftilde g a := by
    ext g; simp [h_m_phi, dotProduct_smul, dotProduct_single]
  rw [h_ex1, h_ex2, h_ex3, integral_sub h_int_d h_int_corr] at h_pde_φ
  have h_rhs_eq : ∫ g in Metric.ball 0 (2 * R), (hF_mem.toLp _) g * (η : _ → ℝ) g =
      (∫ g, (η : _ → ℝ) g * ftilde g a) - ε * (∫ g, (η : _ → ℝ) g * u g a) +
        ∫ g, (η : _ → ℝ) g * ∑ i : Fin n, du i g ⬝ᵥ (partialDerivMatrix M i g *ᵥ wInv g) := by
    have h_ae_F : (fun g ↦ (hF_mem.toLp _) g * (η : _ → ℝ) g) =ᵐ[
        volume.restrict (Metric.ball 0 (2 * R))]
        fun g ↦ (ftilde g a - ε * u g a +
          ∑ i : Fin n, du i g ⬝ᵥ (partialDerivMatrix M i g *ᵥ wInv g)) * (η : _ → ℝ) g := by
      filter_upwards [hF_mem.coeFn_toLp] with g hg; rw [hg]
    rw [integral_congr_ae h_ae_F, setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hg (η.tsupport_subset hm)]]
    have h_sub : Integrable (fun g ↦ (η : _ → ℝ) g * ftilde g a - ε * ((η : _ → ℝ) g * u g a))
        volume := h_int_f.sub (h_int_u.const_mul ε)
    rw [show (fun g ↦ (ftilde g a - ε * u g a +
        ∑ i : Fin n, du i g ⬝ᵥ (partialDerivMatrix M i g *ᵥ wInv g)) * (η : _ → ℝ) g) =
        fun g ↦ ((η : _ → ℝ) g * ftilde g a - ε * ((η : _ → ℝ) g * u g a)) +
          (η : _ → ℝ) g * ∑ i : Fin n, du i g ⬝ᵥ (partialDerivMatrix M i g *ᵥ wInv g) from by
        ext g; ring, integral_add h_sub h_int_corr, integral_sub h_int_f (h_int_u.const_mul ε),
      integral_const_mul]
  rw [h_energy_lhs, h_rhs_eq]; linarith

private lemma elliptic_poisson_wkp_two_of_testFunction {n : ℕ} {R : ℝ} (hR : 0 < R)
    (uComp : TauCeti.W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
      Metric.isOpen_ball⟩ 2)
    (F_lp : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R))))
    (h_test_eq : ∀ η : 𝓓(⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
        Metric.isOpen_ball⟩, ℝ),
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 uComp
          (TauCeti.W1p.ofTestFunctionₗ volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
            Metric.isOpen_ball⟩ 2 η) =
        ∫ g in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), F_lp g * (η : _ → ℝ) g) :
    ∃ U : TauCeti.Wkp volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        Metric.isOpen_ball⟩ 2 2,
      (TauCeti.Wkp.value 2 U =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)]
        TauCeti.W1p.value uComp) ∧
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 U) =ᵐ[
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)]
        TauCeti.W1p.gradient uComp) := by
  have hΩ₁_clos : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) := fun g hg ↦ by
    have hg' := Metric.closure_ball_subset_closedBall hg; rw [Metric.mem_closedBall] at hg'
    rw [Metric.mem_ball]; linarith
  have hΩ₁_compact : IsCompact (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) :=
    (isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have h_w1p0 : ∀ v : TauCeti.W1p0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
      Metric.isOpen_ball⟩ 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 uComp
          (v : TauCeti.W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
            Metric.isOpen_ball⟩ 2) =
        ∫ g in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
          F_lp g * TauCeti.W1p.value (v : TauCeti.W1p volume
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), Metric.isOpen_ball⟩ 2) g :=
    (TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
      (TauCeti.PDE.memLp_energyIntegrand_const_zero_zero (1 : Matrix (Fin n) (Fin n) ℝ))
      F_lp uComp).2 h_test_eq
  have h_ell : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (1 : ℝ) * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ ξ.ofLp) := fun ξ ↦ by
    rw [one_mul, Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]; exact le_rfl
  obtain ⟨U, hU_eq⟩ := TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL
    (Omega := ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), Metric.isOpen_ball⟩)
    (V := ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, Metric.isOpen_ball⟩)
    (A := (1 : Matrix (Fin n) (Fin n) ℝ)) (lam := 1) zero_lt_one h_ell
    (b := 0) (c := 0) (f := F_lp) (u := uComp) MemLp.zero MemLp.zero
    h_w1p0 hΩ₁_compact hΩ₁_clos
  refine ⟨U, ?_, ?_⟩
  · rw [← TauCeti.Wkp.value_lowerOrder_one U, hU_eq]; exact TauCeti.W1p.value_restrictL_ae _ uComp
  · rw [TauCeti.Wkp.iteratedGradient_zero, hU_eq]; exact TauCeti.W1p.gradient_restrictL_ae _ uComp

private lemma resolvent_elliptic_wkp_two_ball {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_diff : ContDiff ℝ ∞ M) (hM_pos : ∀ g, (M g).PosDef) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} (hf_diff : ContDiff ℝ ∞ f)
    {ftilde : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hftilde_eq : ftilde = fun g ↦ f g - matrixWeightedMean M Set.univ f)
    {ζ : WeightedHilbert n d}
    (hζ_mem : ζ ∈ (testSubmodule ε hM_diff.continuous hM_pos).topologicalClosure)
    {u : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    {du : Fin n → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hζ_repr : ∀ g, ζ g = mkJetFiber (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g))
      (fun i ↦ CFC.sqrt (M g) *ᵥ du i g))
    (hu_meas : AEStronglyMeasurable u volume)
    (hdu_meas : ∀ i : Fin n, AEStronglyMeasurable (du i) volume)
    (h_weak_pde : ∀ φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ g, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (EuclideanSpace.single i 1))) +
        ε * ∫ g, u g ⬝ᵥ (M g *ᵥ φ g) = ∫ g, ftilde g ⬝ᵥ (M g *ᵥ φ g))
    {R : ℝ} (hR : 0 < R) (a : Fin d) :
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∃ U : TauCeti.Wkp volume Ω 2 2,
      (TauCeti.Wkp.value 2 U =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ u g a) ∧
      ∀ i : Fin n,
        (fun g ↦ ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 U) g,
          EuclideanSpace.single i 1⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ du i g a := by
  intro Ω₁
  have hΩ₁Ω₂ : Ω₁ ≤ ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩ := fun g hg ↦ by
    change g ∈ Metric.ball 0 R at hg; change g ∈ Metric.ball 0 (2 * R)
    rw [Metric.mem_ball] at hg ⊢; linarith
  obtain ⟨uComp, huComp_val, huComp_grad⟩ := exists_w1p_ball_of_resolvent
    hM_diff.continuous hM_pos hε hζ_mem hζ_repr hu_meas hdu_meas (R := 2 * R) a
  have h_ua_mem : MemLp (fun g ↦ u g a) 2 (volume.restrict (Metric.ball 0 (2 * R))) :=
    MeasureTheory.MemLp.ae_eq huComp_val (Lp.memLp (TauCeti.W1p.value uComp))
  have h_corr_mem := memLp_resolvent_forcing_corrs hM_diff hM_pos hζ_repr hdu_meas (R := 2 * R) a
  have hF_mem : MemLp (fun g ↦ ftilde g a - ε * u g a +
      ∑ i : Fin n, du i g ⬝ᵥ (partialDerivMatrix M i g *ᵥ ((M g)⁻¹ *ᵥ Pi.single a 1))) 2
      (volume.restrict (Metric.ball 0 (2 * R))) := by
    have h1 : MemLp (fun g ↦ ftilde g a) 2 (volume.restrict (Metric.ball 0 (2 * R))) := by
      have hc : Continuous (fun g ↦ ftilde g a) := by
        rw [hftilde_eq]; exact (continuous_apply a).comp (hf_diff.continuous.sub continuous_const)
      exact hc.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 (2 * R))
        Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall 2
    exact (h1.sub (h_ua_mem.const_mul ε)).add
      (MeasureTheory.memLp_finsetSum Finset.univ fun i _ ↦ h_corr_mem i)
  obtain ⟨U, hU_val, hU_grad⟩ := elliptic_poisson_wkp_two_of_testFunction hR uComp (hF_mem.toLp _)
    fun η ↦ testFunction_energyForm_eq_resolvent_rhs hM_diff hM_pos hf_diff hftilde_eq hζ_repr
      hdu_meas h_weak_pde a uComp huComp_grad h_ua_mem h_corr_mem hF_mem η
  refine ⟨U, hU_val.trans (ae_restrict_of_ae_restrict_of_subset hΩ₁Ω₂ huComp_val), fun i ↦ ?_⟩
  filter_upwards [hU_grad, ae_restrict_of_ae_restrict_of_subset hΩ₁Ω₂ huComp_grad] with g hg1 hg2
  rw [hg1, hg2, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]

private lemma resolvent_forcing_w1p_ball {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {ε : ℝ} {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} (hf_diff : ContDiff ℝ ∞ f)
    {ftilde : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hftilde_eq : ftilde = fun g ↦ f g - matrixWeightedMean M Set.univ f)
    {u : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} {R : ℝ} (a : Fin d)
    (U : TauCeti.Wkp volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, Metric.isOpen_ball⟩ 2 2)
    (hU_val : TauCeti.Wkp.value 2 U =ᵐ[volume.restrict (Metric.ball 0 R)] fun g ↦ u g a) :
    ∃ H : TauCeti.W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        Metric.isOpen_ball⟩ 2,
      TauCeti.W1p.value H =ᵐ[volume.restrict (Metric.ball 0 R)]
        fun g ↦ ftilde g a - ε * u g a := by
  let Ω₁ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  obtain ⟨F_sob, hF_sob_val, -⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω₁) (p := 2) (u := fun g ↦ ftilde g a) isOpen_univ
      (by rw [hftilde_eq]; exact (((contDiff_pi.1 (hf_diff.sub contDiff_const)) a).of_le
        (by simp)).contDiffOn)
      (isCompact_closedBall 0 R) Metric.ball_subset_closedBall (Set.subset_univ _)
  let U₁ : TauCeti.W1p volume Ω₁ 2 := TauCeti.Wkp.lowerOrder 1 U
  refine ⟨F_sob - ε • U₁, ?_⟩
  rw [map_sub, map_smul]
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value F_sob) (ε • TauCeti.W1p.value U₁),
    Lp.coeFn_smul ε (TauCeti.W1p.value U₁), hF_sob_val, hU_val] with g hg1 hg2 hg3 hg4
  rw [hg1, Pi.sub_apply, hg2, Pi.smul_apply, smul_eq_mul, hg3,
    show TauCeti.W1p.value U₁ g = TauCeti.Wkp.value 2 U g from by
      simp [U₁, TauCeti.Wkp.value_lowerOrder_one], hg4]

end ResolventHelpers

/-! ### 4. Main Weighted Resolvent Existence and Regularity Theorem -/

/-- Existence, weak PDE, constant orthogonality, energy identities, and local $W^{2,2}$ and
$W^{1,2}$ regularity for the shifted weighted elliptic resolvent
$(-L + \varepsilon I) u_\varepsilon = f - \bar{f}_M$ on $\mathbb{R}^n$. -/
theorem exists_weightedResolvent_wkp_two
    {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_diff : ContDiff ℝ ∞ M) (hM_pos : ∀ g, (M g).PosDef) (hM_int : Integrable M volume)
    {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hf_diff : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    let ftilde : EuclideanSpace ℝ (Fin n) → Fin d → ℝ :=
      fun g ↦ f g - matrixWeightedMean M Set.univ f
    ∃ (u : EuclideanSpace ℝ (Fin n) → Fin d → ℝ)
      (du : Fin n → EuclideanSpace ℝ (Fin n) → Fin d → ℝ),
      Integrable (fun g ↦ u g ⬝ᵥ (M g *ᵥ u g)) volume ∧
      Integrable (fun g ↦ ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ du i g)) volume ∧
      (∀ c : Fin d → ℝ, ∫ g, u g ⬝ᵥ (M g *ᵥ c) = 0) ∧
      (∀ φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ,
        ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ g, ∑ i : Fin n,
          du i g ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (EuclideanSpace.single i 1))) +
          ε * ∫ g, u g ⬝ᵥ (M g *ᵥ φ g) =
          ∫ g, ftilde g ⬝ᵥ (M g *ᵥ φ g)) ∧
      ((∫ g, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ du i g)) +
          ε * ∫ g, u g ⬝ᵥ (M g *ᵥ u g) =
          ∫ g, ftilde g ⬝ᵥ (M g *ᵥ u g)) ∧
      ((∫ g, ∑ i : Fin n,
          du i g ⬝ᵥ (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) +
          ε * ∫ g, u g ⬝ᵥ (M g *ᵥ ftilde g) =
          ∫ g, ftilde g ⬝ᵥ (M g *ᵥ ftilde g)) ∧
      (∀ R : ℝ, 0 < R →
        let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
          ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
        ∀ a : Fin d,
          (∃ U : TauCeti.Wkp volume Ω 2 2,
            (TauCeti.Wkp.value 2 U =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ u g a) ∧
            ∀ i : Fin n,
              (fun g ↦ ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 U) g,
                EuclideanSpace.single i 1⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)]
                fun g ↦ du i g a) ∧
          (∃ H : TauCeti.W1p volume Ω 2,
            TauCeti.W1p.value H =ᵐ[volume.restrict (Ω : Set _)]
              fun g ↦ ftilde g a - ε * u g a)) := by
  intro ftilde
  have hM_cont : Continuous M := hM_diff.continuous
  have hS_cont : Continuous (fun g ↦ CFC.sqrt (M g)) := continuous_cfc_sqrt_comp hM_cont hM_pos
  have hS_inv_cont : Continuous (fun g ↦ (CFC.sqrt (M g))⁻¹) :=
    continuous_cfc_sqrt_inv_comp hM_cont hM_pos
  set V := (testSubmodule ε hM_cont hM_pos).topologicalClosure
  set c₀ : Fin d → ℝ := matrixWeightedMean M Set.univ f
  let rhsRaw : EuclideanSpace ℝ (Fin n) → JetFiber n d :=
    fun g ↦ mkJetFiber ((Real.sqrt ε)⁻¹ • (CFC.sqrt (M g) *ᵥ ftilde g)) 0
  have hrhs_memLp : MemLp rhsRaw 2 volume := by
    let fRaw : EuclideanSpace ℝ (Fin n) → JetFiber n d :=
      fun g ↦ mkJetFiber ((Real.sqrt ε)⁻¹ • (CFC.sqrt (M g) *ᵥ f g)) 0
    have hfRaw_cont : Continuous fRaw := continuous_mkJetFiber
      ((hS_cont.matrix_mulVec hf_diff.continuous).const_smul (Real.sqrt ε)⁻¹) continuous_const
    have hfRaw_supp : HasCompactSupport fRaw :=
      HasCompactSupport.of_support_subset_isCompact hf_supp fun g hg ↦ by
        by_contra hnot
        have h0 : f g = 0 := image_eq_zero_of_notMem_tsupport hnot
        apply hg; apply (WithLp.equiv 2 _).injective; ext <;> simp [fRaw, h0, mkJetFiber]
    have h_eq : rhsRaw = fRaw - ε⁻¹ • constRaw ε M c₀ := by
      have h_coeff : ε⁻¹ * Real.sqrt ε = (Real.sqrt ε)⁻¹ := by
        calc ε⁻¹ * Real.sqrt ε
            = (Real.sqrt ε * Real.sqrt ε)⁻¹ * Real.sqrt ε := by rw [Real.mul_self_sqrt hε.le]
          _ = (Real.sqrt ε)⁻¹ := by
              rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne', mul_one]
      ext g; dsimp only [rhsRaw, fRaw, constRaw, Pi.sub_apply, Pi.smul_apply]
      rw [mkJetFiber_smul, mkJetFiber_sub]
      simp only [ftilde, c₀, Matrix.mulVec_sub, smul_sub, smul_smul, h_coeff]; congr 1; simp
    rw [h_eq]
    exact (hfRaw_cont.memLp_of_hasCompactSupport hfRaw_supp).sub
      ((memLp_constRaw hε hM_cont hM_pos hM_int c₀).const_smul ε⁻¹)
  let rhsHilb : WeightedHilbert n d := hrhs_memLp.toLp rhsRaw
  let ζ : WeightedHilbert n d := (V.orthogonalProjectionOnto rhsHilb : WeightedHilbert n d)
  have hζ_mem : ζ ∈ V := SetLike.coe_mem _
  have hζ_ortho : ∀ w ∈ V, ⟪ζ, w⟫_ℝ = ⟪rhsHilb, w⟫_ℝ := fun w hw ↦
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨w, hw⟩ rhsHilb
  let u : EuclideanSpace ℝ (Fin n) → Fin d → ℝ :=
    fun g ↦ (Real.sqrt ε)⁻¹ • ((CFC.sqrt (M g))⁻¹ *ᵥ (ζ g).ofLp.1.ofLp)
  let du : Fin n → EuclideanSpace ℝ (Fin n) → Fin d → ℝ :=
    fun i g ↦ (CFC.sqrt (M g))⁻¹ *ᵥ ((ζ g).ofLp.2.ofLp i).ofLp
  have hζ_repr : ∀ g, ζ g = mkJetFiber (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g))
      (fun i ↦ CFC.sqrt (M g) *ᵥ du i g) := fun g ↦ by
    have hmul := Matrix.mul_nonsing_inv _ (hM_pos g).isUnit_det_sqrt
    have h1 : Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g) = (ζ g).ofLp.1.ofLp := by
      simp only [u, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne',
        one_smul, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    have h2 : (fun i ↦ CFC.sqrt (M g) *ᵥ du i g) = fun i ↦ ((ζ g).ofLp.2.ofLp i).ofLp := by
      ext i b; simp only [du, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rw [h1, h2]; rfl
  have h_zeta_norm_sq : ∀ g,
      ‖ζ g‖ ^ 2 = ε * (u g ⬝ᵥ (M g *ᵥ u g)) + ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ du i g) := fun g ↦ by
    rw [hζ_repr g, norm_sq_mkJetFiber]
    have hS_u : (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g)) ⬝ᵥ
        (Real.sqrt ε • (CFC.sqrt (M g) *ᵥ u g)) = ε * (u g ⬝ᵥ (M g *ᵥ u g)) := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.mul_self_sqrt hε.le, sqrt_mulVec_dotProduct (hM_pos g).posSemidef]
    simp_rw [hS_u, sqrt_mulVec_dotProduct (hM_pos g).posSemidef]
  have h_aem_mulVec : ∀ (F : EuclideanSpace ℝ (Fin n) → Fin d → ℝ),
      AEStronglyMeasurable F volume →
        AEStronglyMeasurable (fun g ↦ (CFC.sqrt (M g))⁻¹ *ᵥ F g) volume :=
    fun F hF ↦ aestronglyMeasurable_fin_fun fun a ↦ by
      simp_rw [Matrix.mulVec, dotProduct]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
        ((continuous_apply b).comp ((continuous_apply a).comp hS_inv_cont)).aestronglyMeasurable.mul
          ((continuous_apply b).comp_aestronglyMeasurable hF)
  have hu_meas : AEStronglyMeasurable u volume :=
    (h_aem_mulVec _ ((PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ).comp_aestronglyMeasurable
      (continuous_jetFst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ζ)))).const_smul
        (Real.sqrt ε)⁻¹
  have hdu_meas : ∀ i : Fin n, AEStronglyMeasurable (du i) volume := fun i ↦
    h_aem_mulVec _ ((PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ).comp_aestronglyMeasurable
      (((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ Vec d)).comp_aestronglyMeasurable
          (continuous_jetSnd.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ζ))))
  have h_quad_meas : ∀ (F : EuclideanSpace ℝ (Fin n) → Fin d → ℝ),
      AEStronglyMeasurable F volume →
      AEStronglyMeasurable (fun g ↦ F g ⬝ᵥ (M g *ᵥ F g)) volume := fun F hF ↦ by
    simp_rw [dotProduct, Matrix.mulVec]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ ↦
      ((continuous_apply a).comp_aestronglyMeasurable hF).mul <|
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
          ((continuous_apply b).comp ((continuous_apply a).comp hM_cont)).aestronglyMeasurable.mul
            ((continuous_apply b).comp_aestronglyMeasurable hF)
  have hu_quad_int : Integrable (fun g ↦ u g ⬝ᵥ (M g *ᵥ u g)) volume := by
    refine (((Lp.memLp ζ).norm.integrable_sq).const_mul ε⁻¹).mono (h_quad_meas _ hu_meas)
      (Filter.Eventually.of_forall fun g ↦ ?_)
    have hnn : 0 ≤ u g ⬝ᵥ (M g *ᵥ u g) := by
      simpa [star_trivial] using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (u g)
    have hdu_nn : 0 ≤ ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ du i g) := Finset.sum_nonneg fun i _ ↦ by
      simpa [star_trivial] using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (du i g)
    rw [Real.norm_of_nonneg hnn,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _))]
    exact (le_inv_mul_iff₀ hε).2 (by rw [h_zeta_norm_sq g]; linarith)
  have hdu_quad_int : Integrable (fun g ↦ ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ du i g)) volume := by
    refine ((Lp.memLp ζ).norm.integrable_sq).mono
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ h_quad_meas _ (hdu_meas i))
      (Filter.Eventually.of_forall fun g ↦ ?_)
    have hdu_nn : 0 ≤ ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ du i g) := Finset.sum_nonneg fun i _ ↦ by
      simpa [star_trivial] using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (du i g)
    have hu_nn : 0 ≤ u g ⬝ᵥ (M g *ᵥ u g) := by
      simpa [star_trivial] using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (u g)
    rw [Real.norm_of_nonneg hdu_nn, Real.norm_of_nonneg (sq_nonneg _)]
    rw [h_zeta_norm_sq g]; linarith [mul_nonneg hε.le hu_nn]
  have h_weak_pde : ∀ φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ g, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (EuclideanSpace.single i 1))) +
        ε * ∫ g, u g ⬝ᵥ (M g *ᵥ φ g) = ∫ g, ftilde g ⬝ᵥ (M g *ᵥ φ g) := fun φ hφ_diff hφ_supp ↦
    jet_pairing_eq hM_pos hε hrhs_memLp.coeFn_toLp hζ_repr
      (hζ_ortho _ (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨φ, hφ_diff, hφ_supp, rfl⟩)))
      (embedTest_ae ε hM_cont hM_pos hφ_diff hφ_supp)
  have h_const_ortho : ∀ c : Fin d → ℝ, ∫ g, u g ⬝ᵥ (M g *ᵥ c) = 0 := fun c ↦ by
    have h_peq := jet_pairing_eq hM_pos hε hrhs_memLp.coeFn_toLp hζ_repr
      (hζ_ortho _ (constHilb_mem_closure hε hM_cont hM_pos hM_int c))
      (ψ := fun _ ↦ c) (dψ := fun _ _ ↦ 0)
      (by
        filter_upwards [constHilb_ae hε hM_cont hM_pos hM_int c] with g hg
        rw [hg, constRaw]; apply (WithLp.equiv 2 _).injective; ext <;> simp [mkJetFiber])
    simp only [Matrix.mulVec_zero, dotProduct_zero, Finset.sum_const_zero, integral_zero,
      zero_add] at h_peq
    rw [integral_ftilde_mulVec_const_eq_zero hM_cont hM_pos hM_int hf_diff.continuous hf_supp c]
      at h_peq
    exact (mul_eq_zero.mp h_peq).resolve_left hε.ne'
  have h_energy_u : (∫ g, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ du i g)) +
      ε * ∫ g, u g ⬝ᵥ (M g *ᵥ u g) = ∫ g, ftilde g ⬝ᵥ (M g *ᵥ u g) :=
    jet_pairing_eq hM_pos hε hrhs_memLp.coeFn_toLp hζ_repr (hζ_ortho ζ hζ_mem)
      (Filter.Eventually.of_forall hζ_repr)
  have h_energy_f : (∫ g, ∑ i : Fin n,
      du i g ⬝ᵥ (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) +
      ε * ∫ g, u g ⬝ᵥ (M g *ᵥ ftilde g) = ∫ g, ftilde g ⬝ᵥ (M g *ᵥ ftilde g) := by
    let w := embedTest ε hM_cont hM_pos hf_diff hf_supp - constHilb hε hM_cont hM_pos hM_int c₀
    have hw_mem : w ∈ V := V.sub_mem
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hf_diff, hf_supp, rfl⟩))
      (constHilb_mem_closure hε hM_cont hM_pos hM_int c₀)
    refine jet_pairing_eq hM_pos hε hrhs_memLp.coeFn_toLp hζ_repr (hζ_ortho w hw_mem) ?_
    filter_upwards [Lp.coeFn_sub (embedTest ε hM_cont hM_pos hf_diff hf_supp)
        (constHilb hε hM_cont hM_pos hM_int c₀),
      embedTest_ae ε hM_cont hM_pos hf_diff hf_supp,
      constHilb_ae hε hM_cont hM_pos hM_int c₀] with g hsub h1 h2
    dsimp only [Pi.sub_apply] at hsub
    rw [hsub, h1, h2, embedRaw, constRaw, mkJetFiber_sub]
    simp [ftilde, c₀, Matrix.mulVec_sub, smul_sub]
  refine ⟨u, du, hu_quad_int, hdu_quad_int, h_const_ortho, h_weak_pde, h_energy_u, h_energy_f,
    fun R hR a ↦ ?_⟩
  obtain ⟨U, hU_val, hU_grad⟩ := resolvent_elliptic_wkp_two_ball hM_diff hM_pos hε hf_diff rfl
    hζ_mem hζ_repr hu_meas hdu_meas h_weak_pde hR a
  exact ⟨⟨U, hU_val, hU_grad⟩, resolvent_forcing_w1p_ball hf_diff rfl a U hU_val⟩

end PaperLib.ProbabilityTheory
