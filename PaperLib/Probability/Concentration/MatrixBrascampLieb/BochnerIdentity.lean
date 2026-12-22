module

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# Localized Cutoff Bochner--Bakry--Émery Identity

This module proves the localized matrix-weighted Bochner--Bakry--Émery $L^2$ identity on an open
Euclidean ball $B(0, 3R) \subset \mathbb{R}^n$ for $W^{2,2}_{\mathrm{loc}}$ weak solutions of
$-\sum_{i=1}^n M(g)^{-1} \partial_i(M(g)\, du_i(g)) = h(g)$ with $h \in W^{1,2}_{\mathrm{loc}}$
and smooth compactly supported cutoffs $\eta \in C_c^\infty(B(0, 3R))$.

## Main results

- `PaperLib.ProbabilityTheory.cutoff_bochner_identity`: the four-term localized
  Bochner--Bakry--Émery identity on `Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 * R)` relating
  the $\eta^2$-weighted $h$-energy to the boundary cutoff cross-terms, the weighted Hessian energy,
  and the matrix Bakry--Émery curvature tensor `ProbabilityTheory.matrixCurvatureBlock`.

## References

* D. Cordero-Erausquin, *On matrix-valued log-concavity and related Prékopa and Brascamp--Lieb
  inequalities* (2019), Advances in Mathematics 351, 96--116, Section 2,
  doi:10.1016/j.aim.2019.04.046.
* L. C. Evans, *Partial Differential Equations* (2010), Graduate Studies in Mathematics 19, Sections
  5.2--5.3 and 6.3, doi:10.1090/gsm/019, ISBN 978-0-8218-4974-3.
* Nikhil Bansal, Yunbum Kook, *A simpler proof of the Matrix Spencer Theorem*, arXiv:2609.16100
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter LineDeriv MeasureTheory Matrix Metric ProbabilityTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace
  Matrix.Norms.L2Operator MatrixOrder Topology

namespace PaperLib.ProbabilityTheory

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev eVec {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i (1 : ℝ)

/-! ### 1. Matrix Quadratic-Form Symmetry and Smooth Matrix Derivative Helpers -/

private lemma dotProduct_mulVec_comm_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (u v : Fin d → ℝ) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  simpa using hA.isHermitian.star_dotProduct_mulVec_comm u v

private lemma linear_rearrange {a b h inv d2m : ℝ} (eq : (-h - inv) + 2 * b = -a - d2m) :
    a + 2 * b - h = inv - d2m := by linarith

private noncomputable def entryCLM (d : ℕ) (a b : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by change ‖A a b‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A a b

@[simp]
private lemma entryCLM_apply (d : ℕ) (a b : Fin d) (A : Matrix (Fin d) (Fin d) ℝ) :
    entryCLM d a b A = A a b := rfl

private lemma contDiff_matrix_entry {n d : ℕ} {M : E n → Matrix (Fin d) (Fin d) ℝ}
    (hM : ContDiff ℝ ∞ M) (a b : Fin d) : ContDiff ℝ ∞ (fun g ↦ M g a b) :=
  (entryCLM d a b).contDiff.comp hM

private lemma fderiv_matrix_entry_single {n d : ℕ} {M : E n → Matrix (Fin d) (Fin d) ℝ}
    (hM : ContDiff ℝ ∞ M) (i : Fin n) (g : E n) (a b : Fin d) :
    fderiv ℝ (fun y ↦ M y a b) g (eVec i) = partialDerivMatrix M i g a b := by
  have hcomp : HasFDerivAt (fun y ↦ M y a b) ((entryCLM d a b).comp (fderiv ℝ M g)) g :=
    (entryCLM d a b).hasFDerivAt.comp g ((hM.differentiable (by simp)) g).hasFDerivAt
  simpa [partialDerivMatrix_def] using congrArg (fun L ↦ L (eVec i)) hcomp.fderiv

private lemma contDiff_partialDerivMatrix_entry {n d : ℕ} {M : E n → Matrix (Fin d) (Fin d) ℝ}
    (hM : ContDiff ℝ ∞ M) (j : Fin n) (a b : Fin d) :
    ContDiff ℝ ∞ (fun g ↦ partialDerivMatrix M j g a b) :=
  (entryCLM d a b).contDiff.comp <| (ContinuousLinearMap.apply ℝ (Matrix (Fin d) (Fin d) ℝ)
    (eVec j)).contDiff.comp (hM.fderiv_right (by simp))

private lemma continuous_partialDerivMatrix {n d : ℕ} {M : E n → Matrix (Fin d) (Fin d) ℝ}
    (hM : ContDiff ℝ ∞ M) (i : Fin n) : Continuous (partialDerivMatrix M i) :=
  (ContinuousLinearMap.apply ℝ (Matrix (Fin d) (Fin d) ℝ)
    (eVec i)).continuous.comp (hM.continuous_fderiv (by simp))

private lemma continuous_secondPartialDerivMatrix {n d : ℕ} {M : E n → Matrix (Fin d) (Fin d) ℝ}
    (hM : ContDiff ℝ ∞ M) (i j : Fin n) : Continuous (secondPartialDerivMatrix M i j) :=
  (ContinuousLinearMap.apply ℝ (Matrix (Fin d) (Fin d) ℝ) (eVec j)).continuous.comp <|
    (ContinuousLinearMap.apply ℝ (E n →L[ℝ] Matrix (Fin d) (Fin d) ℝ) (eVec i)).continuous.comp
      ((hM.fderiv_right (m := 1) (by simp)).continuous_fderiv one_ne_zero)

private lemma fderiv_partialDerivMatrix_entry_single {n d : ℕ}
    {M : E n → Matrix (Fin d) (Fin d) ℝ} (hM : ContDiff ℝ ∞ M) (i j : Fin n) (g : E n)
    (a b : Fin d) :
    fderiv ℝ (fun y ↦ partialDerivMatrix M j y a b) g (eVec i) =
      secondPartialDerivMatrix M i j g a b := by
  have hMd := (hM.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero g
  let L₁ : (E n →L[ℝ] Matrix (Fin d) (Fin d) ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    ContinuousLinearMap.apply ℝ (Matrix (Fin d) (Fin d) ℝ) (eVec j)
  have hcomp := (((entryCLM d a b).comp L₁).hasFDerivAt.comp g hMd.hasFDerivAt).fderiv
  simpa [Function.comp_def, L₁, partialDerivMatrix_def, secondPartialDerivMatrix_def] using
    congrArg (fun L ↦ L (eVec i)) hcomp

private lemma isHermitian_partialDerivMatrix {n d : ℕ} {M : E n → Matrix (Fin d) (Fin d) ℝ}
    (hM : ContDiff ℝ ∞ M) (hM_pos : ∀ g, (M g).PosDef) (i : Fin n) (g : E n) :
    (partialDerivMatrix M i g).IsHermitian := by
  ext a b; rw [Matrix.conjTranspose_apply, star_trivial, ← fderiv_matrix_entry_single hM i g b a,
    ← fderiv_matrix_entry_single hM i g a b]
  rw [show (fun y ↦ M y b a) = fun y ↦ M y a b from funext fun y ↦ by
    simpa [Matrix.conjTranspose_apply] using congr_fun₂ (hM_pos y).isHermitian a b]

private lemma partialDerivMatrix_dotProduct_mulVec_comm {n d : ℕ}
    {M : E n → Matrix (Fin d) (Fin d) ℝ} (hM : ContDiff ℝ ∞ M) (hM_pos : ∀ g, (M g).PosDef)
    (i : Fin n) (g : E n) (u v : Fin d → ℝ) :
    u ⬝ᵥ (partialDerivMatrix M i g *ᵥ v) = v ⬝ᵥ (partialDerivMatrix M i g *ᵥ u) := by
  simpa using (isHermitian_partialDerivMatrix hM hM_pos i g).star_dotProduct_mulVec_comm u v

private lemma dotProduct_mulVec_mulVec_inv {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hC : C.IsHermitian) (u v : Fin d → ℝ) :
    (C *ᵥ (A *ᵥ u)) ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ ((A * C * B) *ᵥ v) := by
  have h1 : (C *ᵥ (A *ᵥ u)) ⬝ᵥ (B *ᵥ v) = (B *ᵥ v) ⬝ᵥ (C *ᵥ (A *ᵥ u)) := dotProduct_comm _ _
  have h2 : (B *ᵥ v) ⬝ᵥ (C *ᵥ (A *ᵥ u)) = (A *ᵥ u) ⬝ᵥ (C *ᵥ (B *ᵥ v)) := by
    simpa using hC.star_dotProduct_mulVec_comm (B *ᵥ v) (A *ᵥ u)
  have h3 : (A *ᵥ u) ⬝ᵥ (C *ᵥ (B *ᵥ v)) = u ⬝ᵥ (A *ᵥ (C *ᵥ (B *ᵥ v))) := by
    rw [dotProduct_comm]
    simpa [dotProduct_comm] using (hA.star_dotProduct_mulVec_comm u (C *ᵥ (B *ᵥ v))).symm
  rw [h1, h2, h3]; simp only [← mulVec_mulVec, Matrix.mul_assoc]

private lemma continuous_matrix_inv_of_posDef {n d : ℕ} {M : E n → Matrix (Fin d) (Fin d) ℝ}
    (hM : Continuous M) (hM_pos : ∀ g, (M g).PosDef) : Continuous (fun g ↦ (M g)⁻¹) := by
  rw [show (fun g ↦ (M g)⁻¹) = fun g ↦ (M g).det⁻¹ • (M g).adjugate from
    funext fun g ↦ by simp [Matrix.inv_def]]
  exact (hM.matrix_det.inv₀ fun g ↦ (hM_pos g).det_pos.ne').smul hM.matrix_adjugate

/-! ### 2. Sobolev `W1p0` Integration by Parts, Bounded Cutoffs, and `L²` Helpers -/

private abbrev ballSet (n : ℕ) (R : ℝ) : Set (E n) := Metric.ball (0 : E n) (3 * R)

private abbrev ballMeas (n : ℕ) (R : ℝ) : Measure (E n) := volume.restrict (ballSet n R)

private abbrev ballOpens (n : ℕ) (R : ℝ) : TopologicalSpace.Opens (E n) :=
  ⟨ballSet n R, Metric.isOpen_ball⟩

private theorem w1p0_setIntegral_inner_gradient_mul_value {n : ℕ}
    {Ω : TopologicalSpace.Opens (E n)} (v : TauCeti.W1p0 volume Ω 2)
    (w : TauCeti.W1p volume Ω 2) (e : E n) :
    ∫ g in (Ω : Set (E n)),
        ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) g, e⟫_ℝ * TauCeti.W1p.value w g =
      -∫ g in (Ω : Set (E n)),
        TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) g * ⟪TauCeti.W1p.gradient w g, e⟫_ℝ := by
  let proj := (innerSL ℝ e).compLpL 2 (volume.restrict (Ω : Set (E n)))
  let Φ : TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ (TauCeti.W1p.value w)).comp (proj.comp TauCeti.W1p.gradient) +
      (innerSL ℝ (proj (TauCeti.W1p.gradient w))).comp TauCeti.W1p.value
  have hΦ : ∀ u : TauCeti.W1p volume Ω 2, Φ u = (∫ g in (Ω : Set (E n)),
        ⟪TauCeti.W1p.gradient u g, e⟫_ℝ * TauCeti.W1p.value w g) +
      ∫ g in (Ω : Set (E n)), TauCeti.W1p.value u g * ⟪TauCeti.W1p.gradient w g, e⟫_ℝ := fun u ↦ by
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
      L2.inner_def, L2.inner_def]
    congr 1 <;> refine integral_congr_ae ?_
    · filter_upwards [(innerSL ℝ e).coeFn_compLpL (μ := volume.restrict (Ω : Set (E n))) (p := 2)
        (TauCeti.W1p.gradient u)] with g hg
      have hp : proj (TauCeti.W1p.gradient u) g = ⟪TauCeti.W1p.gradient u g, e⟫_ℝ := by
        dsimp only [proj]; rw [hg, innerSL_apply_apply, real_inner_comm]
      rw [RCLike.inner_apply, conj_trivial, hp]
    · filter_upwards [(innerSL ℝ e).coeFn_compLpL (μ := volume.restrict (Ω : Set (E n))) (p := 2)
        (TauCeti.W1p.gradient w)] with g hg
      have hgw : proj (TauCeti.W1p.gradient w) g = ⟪TauCeti.W1p.gradient w g, e⟫_ℝ := by
        dsimp only [proj]; rw [hg, innerSL_apply_apply, real_inner_comm]
      rw [RCLike.inner_apply, conj_trivial, hgw]
  have hker : (TauCeti.w1p0Submodule volume Ω 2 : Set (TauCeti.W1p volume Ω 2)) ⊆
      Φ ⁻¹' ({0} : Set ℝ) := by
    refine TauCeti.w1p0Submodule_subset_of_isClosed
      (isClosed_singleton.preimage Φ.continuous) fun φ ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff, hΦ]
    have hibp := ((TauCeti.W1p.hasWeakFDerivOn w).hasWeakLineDerivOn
      e).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have h1 : (∫ g in (Ω : Set (E n)), ⟪TauCeti.W1p.gradient
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) g, e⟫_ℝ * TauCeti.W1p.value w g) =
        ∫ g, lineDeriv ℝ (φ : _ → ℝ) g e • TauCeti.W1p.value w g := by
      have hout : ∀ g ∉ (Ω : Set (E n)),
          lineDeriv ℝ (φ : _ → ℝ) g e • TauCeti.W1p.value w g = 0 := fun g hg ↦ by
        rw [(φ.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv,
          fderiv_of_notMem_tsupport ℝ (fun hm ↦ hg (φ.tsupport_subset hm)), zero_apply, zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]; refine integral_congr_ae ?_
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ]
        with g hg
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hg, inner_gradient_left,
        (φ.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv, smul_eq_mul]
    have h2 : (∫ g in (Ω : Set (E n)), TauCeti.W1p.value
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) g * ⟪TauCeti.W1p.gradient w g, e⟫_ℝ) =
        ∫ g, (φ : _ → ℝ) g • ⟪TauCeti.W1p.gradient w g, e⟫_ℝ := by
      have hout : ∀ g ∉ (Ω : Set (E n)),
          (φ : _ → ℝ) g • ⟪TauCeti.W1p.gradient w g, e⟫_ℝ = 0 := fun g hg ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hg (φ.tsupport_subset hm)), zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]; refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ]
        with g hg; rw [hg, smul_eq_mul]
    rw [h1, h2, hibp]; simp [innerSL_apply_apply, real_inner_comm]
  have h0 : Φ (v : TauCeti.W1p volume Ω 2) = 0 := hker v.property; rw [hΦ] at h0; linarith

private theorem w1p0_weakEq_of_testFunction {n : ℕ} {Ω : TopologicalSpace.Opens (E n)}
    {A : Fin n → E n → ℝ} {B : E n → ℝ}
    (hA : ∀ i, MemLp (A i) 2 (volume.restrict (Ω : Set (E n))))
    (hB : MemLp B 2 (volume.restrict (Ω : Set (E n))))
    (h_eq : ∀ φ : 𝓓(Ω, ℝ), ∫ g in (Ω : Set (E n)), ∑ i : Fin n,
          lineDeriv ℝ (φ : _ → ℝ) g (eVec i) * A i g =
        ∫ g in (Ω : Set (E n)), (φ : _ → ℝ) g * B g)
    (v : TauCeti.W1p0 volume Ω 2) :
    ∫ g in (Ω : Set (E n)), ∑ i : Fin n,
        ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) g, eVec i⟫_ℝ * A i g =
      ∫ g in (Ω : Set (E n)), TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) g * B g := by
  let gradProj (i : Fin n) :=
    ((innerSL ℝ (eVec i)).compLpL 2 (volume.restrict (Ω : Set (E n)))).comp TauCeti.W1p.gradient
  let termL (i : Fin n) := (innerSL ℝ ((hA i).toLp (A i))).comp (gradProj i)
  let Φ : TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
    (∑ i : Fin n, termL i) - (innerSL ℝ (hB.toLp B)).comp TauCeti.W1p.value
  have hterm : ∀ i (u : TauCeti.W1p volume Ω 2), termL i u =
      ∫ g in (Ω : Set (E n)), ⟪TauCeti.W1p.gradient u g, eVec i⟫_ℝ * A i g := fun i u ↦ by
    dsimp only [termL, gradProj]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(innerSL ℝ (eVec i)).coeFn_compLpL (μ := volume.restrict (Ω : Set (E n)))
      (p := 2) (TauCeti.W1p.gradient u), (hA i).coeFn_toLp] with g hg hAg
    rw [RCLike.inner_apply, conj_trivial, hg, hAg, innerSL_apply_apply, real_inner_comm]
  have hΦ : ∀ u : TauCeti.W1p volume Ω 2, Φ u = (∫ g in (Ω : Set (E n)), ∑ i : Fin n,
        ⟪TauCeti.W1p.gradient u g, eVec i⟫_ℝ * A i g) -
      ∫ g in (Ω : Set (E n)), TauCeti.W1p.value u g * B g := fun u ↦ by
    have hsum_int : (∑ i : Fin n, ∫ g in (Ω : Set (E n)),
          ⟪TauCeti.W1p.gradient u g, eVec i⟫_ℝ * A i g) =
        ∫ g in (Ω : Set (E n)), ∑ i : Fin n, ⟪TauCeti.W1p.gradient u g, eVec i⟫_ℝ * A i g :=
      (integral_finsetSum _ fun i _ ↦
        ((Lp.memLp (TauCeti.W1p.gradient u)).inner_const (eVec i)).integrable_mul (hA i)).symm
    have hrhs : ((innerSL ℝ (hB.toLp B)).comp TauCeti.W1p.value) u =
        ∫ g in (Ω : Set (E n)), TauCeti.W1p.value u g * B g := by
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hB.coeFn_toLp] with g hBg; rw [RCLike.inner_apply, conj_trivial, hBg]
    dsimp only [Φ]; rw [sub_apply, sum_apply, hrhs]; simp_rw [hterm]; rw [hsum_int]
  have hker : (TauCeti.w1p0Submodule volume Ω 2 : Set (TauCeti.W1p volume Ω 2)) ⊆
      Φ ⁻¹' ({0} : Set ℝ) := by
    refine TauCeti.w1p0Submodule_subset_of_isClosed
      (isClosed_singleton.preimage Φ.continuous) fun φ ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff, hΦ]
    have h1 : (∫ g in (Ω : Set (E n)), ∑ i : Fin n,
          ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) g, eVec i⟫_ℝ * A i g) =
        ∫ g in (Ω : Set (E n)), ∑ i : Fin n, lineDeriv ℝ (φ : _ → ℝ) g (eVec i) * A i g := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ]
        with g hg
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hg, inner_gradient_left,
        (φ.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv]
    have h2 : (∫ g in (Ω : Set (E n)),
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) g * B g) =
        ∫ g in (Ω : Set (E n)), (φ : _ → ℝ) g * B g := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ]
        with g hg; rw [hg]
    rw [h1, h2, h_eq φ, sub_self]
  have h0 : Φ (v : TauCeti.W1p volume Ω 2) = 0 := hker v.property; rw [hΦ] at h0; linarith

private lemma w1p_setIntegral_lineDeriv_testFunction {n : ℕ} {R : ℝ}
    (w : TauCeti.W1p volume (ballOpens n R) 2) {u du_e : E n → ℝ} (e : E n)
    (φ : 𝓓(ballOpens n R, ℝ)) (hu : TauCeti.W1p.value w =ᵐ[ballMeas n R] u)
    (hdu : (fun g ↦ ⟪TauCeti.W1p.gradient w g, e⟫_ℝ) =ᵐ[ballMeas n R] du_e) :
    ∫ g in ballSet n R, lineDeriv ℝ (φ : _ → ℝ) g e * u g =
      -∫ g in ballSet n R, (φ : _ → ℝ) g * du_e g := by
  have hout1 : ∀ g ∉ ballSet n R,
      lineDeriv ℝ (φ : _ → ℝ) g e • TauCeti.W1p.value w g = 0 := fun g hg ↦ by
    rw [(φ.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv,
      fderiv_of_notMem_tsupport ℝ (fun hm ↦ hg (φ.tsupport_subset hm)), zero_apply, zero_smul]
  have hout2 : ∀ g ∉ ballSet n R, (φ : _ → ℝ) g • ⟪TauCeti.W1p.gradient w g, e⟫_ℝ = 0 :=
    fun g hg ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hg (φ.tsupport_subset hm)), zero_smul]
  have h1 : (∫ g in ballSet n R, lineDeriv ℝ (φ : _ → ℝ) g e * u g) =
      ∫ g, lineDeriv ℝ (φ : _ → ℝ) g e • TauCeti.W1p.value w g := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout1]
    refine integral_congr_ae ?_; filter_upwards [hu] with g hg; rw [hg, smul_eq_mul]
  have h2 := ((TauCeti.W1p.hasWeakFDerivOn w).hasWeakLineDerivOn
    e).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have h3 : (∫ g, (φ : _ → ℝ) g • ⟪TauCeti.W1p.gradient w g, e⟫_ℝ) =
      ∫ g in ballSet n R, (φ : _ → ℝ) g * du_e g := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout2]
    refine integral_congr_ae ?_; filter_upwards [hdu] with g hg; rw [hg, smul_eq_mul]
  rw [h1, h2]; simpa [innerSL_apply_apply, real_inner_comm] using congrArg Neg.neg h3

private lemma exists_bound_and_grad_bound_on_ball {n : ℕ} {R : ℝ} {ψ : E n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ g ∈ ballSet n R, |ψ g| ≤ K) ∧ (∀ g ∈ ballSet n R, ‖∇ ψ g‖ ≤ K) := by
  obtain ⟨K₁, hK₁⟩ := (isCompact_closedBall (0 : E n) (3 * R)).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  obtain ⟨K₂, hK₂⟩ := (isCompact_closedBall (0 : E n) (3 * R)).exists_bound_of_continuousOn
    ((hψ.continuous_gradient (by simp)).continuousOn)
  refine ⟨max 0 (max K₁ K₂), le_max_left _ _, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · exact (hK₁ g (Metric.ball_subset_closedBall hg)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hK₂ g (Metric.ball_subset_closedBall hg)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

private noncomputable def smulBallW1p {n : ℕ} {R : ℝ} (ψ : E n → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (w : TauCeti.W1p volume (ballOpens n R) 2) : TauCeti.W1p volume (ballOpens n R) 2 :=
  let h := exists_bound_and_grad_bound_on_ball (R := R) hψ
  TauCeti.W1p.contDiffSMul ψ hψ h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2 w

private lemma value_smulBallW1p_ae {n : ℕ} {R : ℝ} (ψ : E n → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (w : TauCeti.W1p volume (ballOpens n R) 2) :
    TauCeti.W1p.value (smulBallW1p ψ hψ w) =ᵐ[ballMeas n R]
      fun g ↦ ψ g * TauCeti.W1p.value w g := by
  rw [smulBallW1p]
  filter_upwards [TauCeti.W1p.value_contDiffSMul_ae (psi := ψ) hψ _ _ _ w] with g hg
  simpa [smul_eq_mul] using hg

private lemma inner_gradient_smulBallW1p_ae {n : ℕ} {R : ℝ} (ψ : E n → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (w : TauCeti.W1p volume (ballOpens n R) 2) (e : E n) :
    (fun g ↦ ⟪TauCeti.W1p.gradient (smulBallW1p ψ hψ w) g, e⟫_ℝ) =ᵐ[ballMeas n R]
      fun g ↦ ψ g * ⟪TauCeti.W1p.gradient w g, e⟫_ℝ + TauCeti.W1p.value w g * fderiv ℝ ψ g e := by
  rw [smulBallW1p]
  filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae (psi := ψ) hψ _ _ _ w] with g hg
  rw [hg, inner_add_left, inner_smul_left, inner_smul_left, inner_gradient_left]; simp

private noncomputable def smulBallW1p0 {n : ℕ} {R : ℝ} (ψ : E n → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ ballSet n R)
    (w : TauCeti.W1p volume (ballOpens n R) 2) : TauCeti.W1p0 volume (ballOpens n R) 2 :=
  let h := exists_bound_and_grad_bound_on_ball (R := R) hψ
  ⟨smulBallW1p ψ hψ w, TauCeti.W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport
    (p := 2) (by simp) hψ h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2 hψc hψs w⟩

@[simp]
private lemma coe_smulBallW1p0 {n : ℕ} {R : ℝ} (ψ : E n → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ ballSet n R)
    (w : TauCeti.W1p volume (ballOpens n R) 2) :
    (smulBallW1p0 ψ hψ hψc hψs w : TauCeti.W1p volume (ballOpens n R) 2) = smulBallW1p ψ hψ w := rfl

private lemma memLp_two_mul_of_continuous {n : ℕ} {R : ℝ} {f u : E n → ℝ} (hf : Continuous f)
    (hu : MemLp u 2 (ballMeas n R)) : MemLp (fun g ↦ f g * u g) 2 (ballMeas n R) := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E n) (3 * R)).exists_bound_of_continuousOn
    hf.continuousOn
  refine MemLp.of_le (hu.const_mul (max K 0))
    (hf.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with g hg
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_max_right K 0)]
  exact mul_le_mul_of_nonneg_right
    ((hK g (Metric.ball_subset_closedBall hg)).trans (le_max_left K 0)) (abs_nonneg _)

private lemma integrable_mul_of_continuous {n : ℕ} {R : ℝ} {f u v : E n → ℝ} (hf : Continuous f)
    (hu : MemLp u 2 (ballMeas n R)) (hv : MemLp v 2 (ballMeas n R)) :
    Integrable (fun g ↦ f g * u g * v g) (ballMeas n R) :=
  (memLp_two_mul_of_continuous hf hu).integrable_mul hv

private lemma memLp_vec_mulVec_coord {n d : ℕ} {R : ℝ} {B : E n → Matrix (Fin d) (Fin d) ℝ}
    (hB : Continuous B) {w : E n → Fin d → ℝ} (hw : ∀ b, MemLp (fun g ↦ w g b) 2 (ballMeas n R))
    (a : Fin d) : MemLp (fun g ↦ (B g *ᵥ w g) a) 2 (ballMeas n R) := by
  rw [show (fun g ↦ (B g *ᵥ w g) a) = fun g ↦ ∑ b : Fin d, B g a b * w g b from
    funext fun g ↦ by simp [Matrix.mulVec, dotProduct]]
  exact memLp_finsetSum Finset.univ fun b _ ↦
    memLp_two_mul_of_continuous ((entryCLM d a b).continuous.comp hB) (hw b)

private lemma sum_setIntegral_smul_mul_eq {n d : ℕ} {R : ℝ} {f : E n → ℝ} (hf : Continuous f)
    {v w : E n → Fin d → ℝ} (hv : ∀ a, MemLp (fun g ↦ v g a) 2 (ballMeas n R))
    (hw : ∀ a, MemLp (fun g ↦ w g a) 2 (ballMeas n R)) :
    (∑ a : Fin d, ∫ g in ballSet n R, f g * v g a * w g a) =
      ∫ g in ballSet n R, f g * (v g ⬝ᵥ w g) := by
  rw [← integral_finsetSum _ fun a _ ↦ integrable_mul_of_continuous hf (hv a) (hw a)]
  refine setIntegral_congr_fun measurableSet_ball fun g _ ↦ ?_
  simp only [dotProduct, Finset.mul_sum, mul_assoc]

private lemma sum_comm_setIntegral_mul_vec {n d : ℕ} {R : ℝ} {f : E n → ℝ} (hf : Continuous f)
    {v w : Fin n → E n → Fin d → ℝ}
    (hv : ∀ i a, MemLp (fun g ↦ v i g a) 2 (ballMeas n R))
    (hw : ∀ i a, MemLp (fun g ↦ w i g a) 2 (ballMeas n R)) :
    (∑ a : Fin d, ∑ i : Fin n, ∫ g in ballSet n R, f g * v i g a * w i g a) =
      ∑ i : Fin n, ∫ g in ballSet n R, f g * (v i g ⬝ᵥ w i g) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ sum_setIntegral_smul_mul_eq hf (hv i) (hw i)

private lemma integrable_ball_pair {n d : ℕ} {R : ℝ} {B : E n → Matrix (Fin d) (Fin d) ℝ}
    (hB : Continuous B) {f : E n → ℝ} (hf : Continuous f) {v w : E n → Fin d → ℝ}
    (hv : ∀ a, MemLp (fun g ↦ v g a) 2 (ballMeas n R))
    (hw : ∀ b, MemLp (fun g ↦ w g b) 2 (ballMeas n R)) :
    Integrable (fun g ↦ f g * (v g ⬝ᵥ (B g *ᵥ w g))) (ballMeas n R) := by
  rw [show (fun g ↦ f g * (v g ⬝ᵥ (B g *ᵥ w g))) =
      fun g ↦ ∑ a : Fin d, ∑ b : Fin d, (f g * B g a b) * v g a * w g b from by
    funext g; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_mul_of_continuous (hf.mul ((entryCLM d a b).continuous.comp hB)) (hv a) (hw b)

private lemma setIntegral_sum_add_mul {n : ℕ} {R : ℝ} {A B C : Fin n → E n → ℝ}
    (hAC : ∀ i, Integrable (fun g ↦ A i g * C i g) (ballMeas n R))
    (hBC : ∀ i, Integrable (fun g ↦ B i g * C i g) (ballMeas n R)) :
    (∫ g in ballSet n R, ∑ i : Fin n, (A i g + 2 * B i g) * C i g) =
      2 * (∑ i : Fin n, ∫ g in ballSet n R, B i g * C i g) +
        ∑ i : Fin n, ∫ g in ballSet n R, A i g * C i g := by
  have hI : ∀ i, Integrable (fun g ↦ A i g * C i g + 2 * (B i g * C i g)) (ballMeas n R) :=
    fun i ↦ (hAC i).add ((hBC i).const_mul 2)
  have hadd : ∀ i, (∫ g in ballSet n R, A i g * C i g + 2 * (B i g * C i g)) =
      (∫ g in ballSet n R, A i g * C i g) + 2 * ∫ g in ballSet n R, B i g * C i g := fun i ↦ by
    rw [integral_add (hAC i) ((hBC i).const_mul 2), integral_const_mul]
  rw [show (fun g ↦ ∑ i : Fin n, (A i g + 2 * B i g) * C i g) = fun g ↦ ∑ i : Fin n,
      (A i g * C i g + 2 * (B i g * C i g)) from funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦
        by ring, integral_finsetSum _ fun i _ ↦ hI i]
  simp_rw [hadd, Finset.sum_add_distrib]; rw [← Finset.mul_sum]; ring

private lemma setIntegral_sum_add_mul_add {n : ℕ} {R : ℝ} {A B C D : Fin n → E n → ℝ}
    (hAC : ∀ i, Integrable (fun g ↦ A i g * C i g) (ballMeas n R))
    (hBC : ∀ i, Integrable (fun g ↦ B i g * C i g) (ballMeas n R))
    (hAD : ∀ i, Integrable (fun g ↦ A i g * D i g) (ballMeas n R))
    (hBD : ∀ i, Integrable (fun g ↦ B i g * D i g) (ballMeas n R)) :
    (∫ g in ballSet n R, ∑ i : Fin n, (A i g + 2 * B i g) * (C i g + D i g)) =
      (∑ i : Fin n, ∫ g in ballSet n R, A i g * C i g) +
        2 * (∑ i : Fin n, ∫ g in ballSet n R, B i g * C i g) +
        (∑ i : Fin n, ∫ g in ballSet n R, A i g * D i g) +
        2 * (∑ i : Fin n, ∫ g in ballSet n R, B i g * D i g) := by
  have hI12 : ∀ i, Integrable (fun g ↦ A i g * C i g + 2 * (B i g * C i g)) (ballMeas n R) :=
    fun i ↦ (hAC i).add ((hBC i).const_mul 2)
  have hI34 : ∀ i, Integrable (fun g ↦ A i g * D i g + 2 * (B i g * D i g)) (ballMeas n R) :=
    fun i ↦ (hAD i).add ((hBD i).const_mul 2)
  have hI : ∀ i, Integrable (fun g ↦ (A i g * C i g + 2 * (B i g * C i g)) +
      (A i g * D i g + 2 * (B i g * D i g))) (ballMeas n R) := fun i ↦ (hI12 i).add (hI34 i)
  have hadd : ∀ i, (∫ g in ballSet n R,
      (A i g * C i g + 2 * (B i g * C i g)) + (A i g * D i g + 2 * (B i g * D i g))) =
      ((∫ g in ballSet n R, A i g * C i g) + 2 * ∫ g in ballSet n R, B i g * C i g) +
        ((∫ g in ballSet n R, A i g * D i g) + 2 * ∫ g in ballSet n R, B i g * D i g) :=
    fun i ↦ by
      rw [integral_add (hI12 i) (hI34 i), integral_add (hAC i) ((hBC i).const_mul 2),
        integral_add (hAD i) ((hBD i).const_mul 2), integral_const_mul, integral_const_mul]
  rw [show (fun g ↦ ∑ i : Fin n, (A i g + 2 * B i g) * (C i g + D i g)) = fun g ↦ ∑ i : Fin n,
      ((A i g * C i g + 2 * (B i g * C i g)) + (A i g * D i g + 2 * (B i g * D i g))) from
      funext fun g ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum _ fun i _ ↦ hI i]
  simp_rw [hadd, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma eta_sq_props {n : ℕ} {R : ℝ} {η : E n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ ballSet n R) :
    ContDiff ℝ ∞ (fun g ↦ η g ^ 2) ∧ HasCompactSupport (fun g ↦ η g ^ 2) ∧
      tsupport (fun g ↦ η g ^ 2) ⊆ ballSet n R ∧
      ∀ g v, fderiv ℝ (fun y ↦ η y ^ 2) g v = 2 * η g * fderiv ℝ η g v := by
  have hsq : (fun g ↦ η g ^ 2) = η * η := funext fun g ↦ sq (η g)
  refine ⟨hη.pow 2, ?_, ?_, fun g v ↦ ?_⟩
  · rw [hsq]; exact hηc.mul_left
  · rw [hsq]; exact tsupport_mul_subset_left.trans hηs
  · have hd : HasFDerivAt (fun y ↦ η y ^ 2) ((2 * η g) • fderiv ℝ η g) g := by
      simpa [sq] using ((hη.differentiable (by simp) g).hasFDerivAt.pow 2)
    rw [hd.fderiv]; simp [mul_assoc]

/-! ### 3. Local Second-Order Setup, Strong PDE, and Cutoff Sub-Identities -/

private noncomputable def d2uVec {n d : ℕ} {R : ℝ}
    (dU : Fin n → Fin d → TauCeti.W1p volume (ballOpens n R) 2)
    (i j : Fin n) (g : E n) (a : Fin d) : ℝ := ⟪TauCeti.W1p.gradient (dU j a) g, eVec i⟫_ℝ

private noncomputable def dhVec {n d : ℕ} {R : ℝ}
    (H : Fin d → TauCeti.W1p volume (ballOpens n R) 2) (i : Fin n) (g : E n) (a : Fin d) : ℝ :=
  ⟪TauCeti.W1p.gradient (H a) g, eVec i⟫_ℝ

private lemma memLp_d2uVec_coord {n d : ℕ} {R : ℝ}
    (dU : Fin n → Fin d → TauCeti.W1p volume (ballOpens n R) 2) (i j : Fin n) (a : Fin d) :
    MemLp (fun g ↦ d2uVec dU i j g a) 2 (ballMeas n R) :=
  (Lp.memLp (TauCeti.W1p.gradient (dU j a))).inner_const (eVec i)

private lemma memLp_dhVec_coord {n d : ℕ} {R : ℝ}
    (H : Fin d → TauCeti.W1p volume (ballOpens n R) 2) (i : Fin n) (a : Fin d) :
    MemLp (fun g ↦ dhVec H i g a) 2 (ballMeas n R) :=
  (Lp.memLp (TauCeti.W1p.gradient (H a))).inner_const (eVec i)

private noncomputable def mulMatrixColW1p {n d : ℕ} {R : ℝ} (B : E n → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ a b, ContDiff ℝ ∞ (fun g ↦ B g a b)) (W : Fin d → TauCeti.W1p volume (ballOpens n R) 2)
    (a : Fin d) : TauCeti.W1p volume (ballOpens n R) 2 :=
  ∑ b : Fin d, smulBallW1p (fun g ↦ B g a b) (hB a b) (W b)

private lemma value_mulMatrixColW1p_ae {n d : ℕ} {R : ℝ} (B : E n → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ a b, ContDiff ℝ ∞ (fun g ↦ B g a b)) (W : Fin d → TauCeti.W1p volume (ballOpens n R) 2)
    {w : E n → Fin d → ℝ} (hW : ∀ b, TauCeti.W1p.value (W b) =ᵐ[ballMeas n R] fun g ↦ w g b)
    (a : Fin d) :
    TauCeti.W1p.value (mulMatrixColW1p B hB W a) =ᵐ[ballMeas n R] fun g ↦ (B g *ᵥ w g) a := by
  dsimp only [mulMatrixColW1p]
  have hsum := TauCeti.W1p.value_finsetSum_ae (mu := volume) (Omega := ballOpens n R)
    (p := 2) Finset.univ fun b ↦ smulBallW1p (fun g ↦ B g a b) (hB a b) (W b)
  have hterm : ∀ b : Fin d,
      TauCeti.W1p.value (smulBallW1p (fun g ↦ B g a b) (hB a b) (W b)) =ᵐ[ballMeas n R]
        fun g ↦ B g a b * w g b := fun b ↦ by
    filter_upwards [value_smulBallW1p_ae (fun g ↦ B g a b) (hB a b) (W b), hW b] with g hg hb
    rw [hg, hb]
  filter_upwards [hsum, ae_all_iff.2 hterm] with g hsg htg
  rw [hsg]; simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun b _ ↦ htg b

private lemma inner_gradient_mulMatrixColW1p_ae {n d : ℕ} {R : ℝ}
    (B dB : E n → Matrix (Fin d) (Fin d) ℝ) (hB : ∀ a b, ContDiff ℝ ∞ (fun g ↦ B g a b))
    (W : Fin d → TauCeti.W1p volume (ballOpens n R) 2) {w : E n → Fin d → ℝ}
    (hW : ∀ b, TauCeti.W1p.value (W b) =ᵐ[ballMeas n R] fun g ↦ w g b) (e : E n)
    (hdB : ∀ g a b, fderiv ℝ (fun y ↦ B y a b) g e = dB g a b) (a : Fin d) :
    (fun g ↦ ⟪TauCeti.W1p.gradient (mulMatrixColW1p B hB W a) g, e⟫_ℝ) =ᵐ[ballMeas n R]
      fun g ↦ (B g *ᵥ (fun b ↦ ⟪TauCeti.W1p.gradient (W b) g, e⟫_ℝ)) a + (dB g *ᵥ w g) a := by
  dsimp only [mulMatrixColW1p]
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ
    (fun b ↦ TauCeti.W1p.gradient (smulBallW1p (fun g ↦ B g a b) (hB a b) (W b)))
  have hterm : ∀ b : Fin d,
      (fun g ↦ ⟪TauCeti.W1p.gradient (smulBallW1p (fun g ↦ B g a b) (hB a b) (W b)) g, e⟫_ℝ) =ᵐ[
          ballMeas n R] fun g ↦ B g a b * ⟪TauCeti.W1p.gradient (W b) g, e⟫_ℝ + w g b * dB g a b :=
    fun b ↦ by
      filter_upwards [inner_gradient_smulBallW1p_ae (fun g ↦ B g a b) (hB a b) (W b) e,
        hW b] with g hg hb; rw [hg, hb, hdB g a b]
  filter_upwards [hsum, ae_all_iff.2 hterm] with g hsg htg
  rw [map_sum, hsg, sum_inner]; simp_rw [htg, Finset.sum_add_distrib]
  simp only [Matrix.mulVec, dotProduct]; congr 1; exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

private lemma weak_eq_testFunction_single {n d : ℕ} {R : ℝ}
    {M : E n → Matrix (Fin d) (Fin d) ℝ} (hM_pos : ∀ g, (M g).PosDef)
    {h : E n → Fin d → ℝ} {du : Fin n → E n → Fin d → ℝ}
    (h_weak : ∀ φ : E n → Fin d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ g, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (eVec i)) = ∫ g, h g ⬝ᵥ (M g *ᵥ φ g))
    (ψ : 𝓓(ballOpens n R, ℝ)) (a : Fin d) :
    ∫ g in ballSet n R, ∑ i : Fin n, lineDeriv ℝ (ψ : _ → ℝ) g (eVec i) * (M g *ᵥ du i g) a =
      ∫ g in ballSet n R, (ψ : _ → ℝ) g * (M g *ᵥ h g) a := by
  let φ : E n → Fin d → ℝ := fun g ↦ (ψ : _ → ℝ) g • Pi.single a (1 : ℝ)
  have hw := h_weak φ (ψ.contDiff.smul contDiff_const) ψ.hasCompactSupport.smul_right
  have hout1 : ∀ g ∉ ballSet n R, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (eVec i)) = 0 :=
    fun g hg ↦ Finset.sum_eq_zero fun i _ ↦ by
      have hfd : fderiv ℝ φ g = 0 := fderiv_of_notMem_tsupport ℝ fun hm ↦ hg <|
        ψ.tsupport_subset (tsupport_smul_subset_left _ _ hm)
      simp [hfd]
  have hout2 : ∀ g ∉ ballSet n R, h g ⬝ᵥ (M g *ᵥ φ g) = 0 := fun g hg ↦ by
    simp [φ, image_eq_zero_of_notMem_tsupport fun hm ↦ hg (ψ.tsupport_subset hm)]
  have hL : (∫ g in ballSet n R,
          ∑ i : Fin n, lineDeriv ℝ (ψ : _ → ℝ) g (eVec i) * (M g *ᵥ du i g) a) =
        ∫ g, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (eVec i)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout1]
    refine setIntegral_congr_fun measurableSet_ball fun g _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hfd : fderiv ℝ φ g (eVec i) = fderiv ℝ (ψ : _ → ℝ) g (eVec i) • Pi.single a (1 : ℝ) := by
      simp only [φ, fderiv_smul_const ((ψ.contDiff.differentiable (by simp)) g),
        ContinuousLinearMap.smulRight_apply]
    rw [hfd, mulVec_smul, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_comm_of_posDef (hM_pos g),
      (ψ.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv]; simp [dotProduct,
        Pi.single_apply]
  have hR : (∫ g in ballSet n R, (ψ : _ → ℝ) g * (M g *ᵥ h g) a) =
      ∫ g, h g ⬝ᵥ (M g *ᵥ φ g) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout2]
    refine setIntegral_congr_fun measurableSet_ball fun g _ ↦ ?_
    simp only [φ, mulVec_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec_comm_of_posDef (hM_pos g)]; simp [dotProduct, Pi.single_apply]
  rw [hL, hR, hw]

private structure CutoffCtx (n d : ℕ) (R : ℝ) where
  M : E n → Matrix (Fin d) (Fin d) ℝ
  hM_diff : ContDiff ℝ ∞ M
  hM_pos : ∀ g, (M g).PosDef
  h : E n → Fin d → ℝ
  du : Fin n → E n → Fin d → ℝ
  h_weak : ∀ φ : E n → Fin d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ g, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (eVec i)) = ∫ g, h g ⬝ᵥ (M g *ᵥ φ g)
  dU : Fin n → Fin d → TauCeti.W1p volume (ballOpens n R) 2
  hdU_val : ∀ j a, TauCeti.W1p.value (dU j a) =ᵐ[ballMeas n R] fun g ↦ du j g a
  hd2u_symm : ∀ i j a, (fun g ↦ d2uVec dU i j g a) =ᵐ[ballMeas n R] fun g ↦ d2uVec dU j i g a
  H : Fin d → TauCeti.W1p volume (ballOpens n R) 2
  hH_val : ∀ a, TauCeti.W1p.value (H a) =ᵐ[ballMeas n R] fun g ↦ h g a
  η : E n → ℝ
  hη : ContDiff ℝ ∞ η
  hηc : HasCompactSupport η
  hηs : tsupport η ⊆ ballSet n R

private lemma CutoffCtx.du_lp {n d : ℕ} {R : ℝ} (c : CutoffCtx n d R) (i : Fin n) (b : Fin d) :
    MemLp (fun g ↦ c.du i g b) 2 (ballMeas n R) :=
  (Lp.memLp (TauCeti.W1p.value (c.dU i b))).ae_eq (c.hdU_val i b)

private lemma CutoffCtx.h_lp {n d : ℕ} {R : ℝ} (c : CutoffCtx n d R) (b : Fin d) :
    MemLp (fun g ↦ c.h g b) 2 (ballMeas n R) :=
  (Lp.memLp (TauCeti.W1p.value (c.H b))).ae_eq (c.hH_val b)

private lemma CutoffCtx.eta2_cont {n d : ℕ} {R : ℝ} (c : CutoffCtx n d R) :
    Continuous (fun g ↦ c.η g ^ 2) := (c.hη.pow 2).continuous

private lemma CutoffCtx.fd_cont {n d : ℕ} {R : ℝ} (c : CutoffCtx n d R) (i : Fin n) :
    Continuous (fun g ↦ c.η g * fderiv ℝ c.η g (eVec i)) :=
  c.hη.continuous.mul ((c.hη.continuous_fderiv (by simp)).clm_apply continuous_const)

private lemma strong_pde_ae {n d : ℕ} {R : ℝ} (c : CutoffCtx n d R) :
    ∀ᵐ g ∂(ballMeas n R), c.h g = -∑ i : Fin n,
      (d2uVec c.dU i i g + (c.M g)⁻¹ *ᵥ (partialDerivMatrix c.M i g *ᵥ c.du i g)) := by
  have : IsFiniteMeasure (ballMeas n R) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hcomp : ∀ a : Fin d, ∀ᵐ g ∂(ballMeas n R), (c.M g *ᵥ c.h g) a + ∑ i : Fin n,
      ((c.M g *ᵥ d2uVec c.dU i i g) a + (partialDerivMatrix c.M i g *ᵥ c.du i g) a) = 0 := by
    intro a
    let F : E n → ℝ := fun g ↦ (c.M g *ᵥ c.h g) a + ∑ i : Fin n,
      ((c.M g *ᵥ d2uVec c.dU i i g) a + (partialDerivMatrix c.M i g *ᵥ c.du i g) a)
    have hF_lp : MemLp F 2 (ballMeas n R) :=
      (memLp_vec_mulVec_coord c.hM_diff.continuous c.h_lp a).add
        (memLp_finsetSum Finset.univ fun i _ ↦
          (memLp_vec_mulVec_coord c.hM_diff.continuous (memLp_d2uVec_coord c.dU i i) a).add
            (memLp_vec_mulVec_coord (continuous_partialDerivMatrix c.hM_diff i) (c.du_lp i) a))
    rw [ae_restrict_iff' measurableSet_ball]
    refine Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (IntegrableOn.locallyIntegrableOn (hF_lp.integrable one_le_two)) fun ψ hψ hψc hψs ↦ ?_
    let φ : 𝓓(ballOpens n R, ℝ) := ⟨ψ, hψ, hψc, hψs⟩
    have hibp : ∀ i : Fin n, (∫ g in ballSet n R,
      lineDeriv ℝ ψ g (eVec i) * (c.M g *ᵥ c.du i g) a) =
        -∫ g in ballSet n R, ψ g * ((c.M g *ᵥ d2uVec c.dU i i g) a +
          (partialDerivMatrix c.M i g *ᵥ c.du i g) a) := fun i ↦
      w1p_setIntegral_lineDeriv_testFunction
        (mulMatrixColW1p c.M (contDiff_matrix_entry c.hM_diff) (c.dU i) a) (eVec i) φ
        (value_mulMatrixColW1p_ae c.M (contDiff_matrix_entry c.hM_diff) (c.dU i) (c.hdU_val i) a)
        (inner_gradient_mulMatrixColW1p_ae c.M (partialDerivMatrix c.M i)
          (contDiff_matrix_entry c.hM_diff) (c.dU i) (c.hdU_val i) (eVec i)
          (fun g c' b ↦ fderiv_matrix_entry_single c.hM_diff i g c' b) a)
    have hsum_lhs : (∫ g in ballSet n R, ∑ i : Fin n,
          lineDeriv ℝ ψ g (eVec i) * (c.M g *ᵥ c.du i g) a) =
        ∑ i : Fin n, ∫ g in ballSet n R, lineDeriv ℝ ψ g (eVec i) * (c.M g *ᵥ c.du i g) a := by
      refine integral_finsetSum _ fun i _ ↦ ?_
      have hlin : Continuous (fun g ↦ lineDeriv ℝ ψ g (eVec i)) := by
        rw [show (fun g ↦ lineDeriv ℝ ψ g (eVec i)) = fun g ↦ fderiv ℝ ψ g (eVec i) from
          funext fun g ↦ (hψ.differentiable (by simp) g).lineDeriv_eq_fderiv]
        exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (memLp_two_mul_of_continuous hlin
        (memLp_vec_mulVec_coord c.hM_diff.continuous (c.du_lp i) a)).integrable one_le_two
    have hsum_rhs : (∑ i : Fin n, ∫ g in ballSet n R, ψ g * ((c.M g *ᵥ d2uVec c.dU i i g) a +
          (partialDerivMatrix c.M i g *ᵥ c.du i g) a)) =
        ∫ g in ballSet n R, ψ g * ∑ i : Fin n, ((c.M g *ᵥ d2uVec c.dU i i g) a +
          (partialDerivMatrix c.M i g *ᵥ c.du i g) a) := by
      simp_rw [Finset.mul_sum]; refine (integral_finsetSum _ fun i _ ↦ ?_).symm
      exact (memLp_two_mul_of_continuous hψ.continuous
        ((memLp_vec_mulVec_coord c.hM_diff.continuous (memLp_d2uVec_coord c.dU i i) a).add
          (memLp_vec_mulVec_coord (continuous_partialDerivMatrix c.hM_diff i)
            (c.du_lp i) a))).integrable one_le_two
    have houtF : ∀ g ∉ ballSet n R, ψ g • F g = 0 := fun g hg ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hg (hψs hm)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houtF]
    have hI1 : Integrable (fun g ↦ ψ g * (c.M g *ᵥ c.h g) a) (ballMeas n R) :=
      (memLp_two_mul_of_continuous hψ.continuous
        (memLp_vec_mulVec_coord c.hM_diff.continuous c.h_lp a)).integrable one_le_two
    have hI2 : Integrable (fun g ↦ ψ g * ∑ i : Fin n, ((c.M g *ᵥ d2uVec c.dU i i g) a +
        (partialDerivMatrix c.M i g *ᵥ c.du i g) a)) (ballMeas n R) :=
      (memLp_two_mul_of_continuous hψ.continuous (memLp_finsetSum Finset.univ fun i _ ↦
        (memLp_vec_mulVec_coord c.hM_diff.continuous (memLp_d2uVec_coord c.dU i i) a).add
          (memLp_vec_mulVec_coord (continuous_partialDerivMatrix c.hM_diff i)
            (c.du_lp i) a))).integrable one_le_two
    have hsplit : (∫ g in ballSet n R, ψ g • F g) =
        (∫ g in ballSet n R, ψ g * (c.M g *ᵥ c.h g) a) + ∫ g in ballSet n R, ψ g * ∑ i : Fin n,
          ((c.M g *ᵥ d2uVec c.dU i i g) a + (partialDerivMatrix c.M i g *ᵥ c.du i g) a) := by
      rw [← integral_add hI1 hI2]
      exact setIntegral_congr_fun measurableSet_ball fun g _ ↦ by simp only [F, smul_eq_mul]; ring
    have hweak' : (∫ g in ballSet n R, ψ g * (c.M g *ᵥ c.h g) a) =
        ∑ i : Fin n, ∫ g in ballSet n R, lineDeriv ℝ ψ g (eVec i) * (c.M g *ᵥ c.du i g) a := by
      simpa [φ, hsum_lhs] using (weak_eq_testFunction_single c.hM_pos c.h_weak φ a).symm
    rw [hsplit, hweak', ← hsum_rhs]; simp_rw [hibp, Finset.sum_neg_distrib, neg_add_cancel]
  filter_upwards [ae_all_iff.2 hcomp] with g hg
  have hvec : c.M g *ᵥ c.h g =
      -∑ i : Fin n, (c.M g *ᵥ d2uVec c.dU i i g + partialDerivMatrix c.M i g *ᵥ c.du i g) := by
    ext a; have hga := hg a; simp only [Pi.neg_apply, Finset.sum_apply, Pi.add_apply]; linarith
  have hinv := congrArg (fun v ↦ (c.M g)⁻¹ *ᵥ v) hvec
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit (c.hM_pos g).det_pos.ne'),
    one_mulVec, mulVec_neg, mulVec_sum] at hinv
  rw [hinv]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_add, mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit (c.hM_pos g).det_pos.ne'),
    one_mulVec]

private lemma cutoff_energy_lhs_eq {n d : ℕ} {R : ℝ} (c : CutoffCtx n d R) :
    ∫ g in ballSet n R, c.η g ^ 2 * (c.h g ⬝ᵥ (c.M g *ᵥ c.h g)) =
      2 * (∑ j : Fin n, ∫ g in ballSet n R,
          c.η g * fderiv ℝ c.η g (eVec j) * (c.du j g ⬝ᵥ (c.M g *ᵥ c.h g))) +
        ∑ j : Fin n, ∫ g in ballSet n R, c.η g ^ 2 * (c.du j g ⬝ᵥ (c.M g *ᵥ dhVec c.H j g)) := by
  obtain ⟨hη2, hη2c, hη2s, hη2d⟩ := eta_sq_props c.hη c.hηc c.hηs
  have hcoord : ∀ a : Fin d, (∫ g in ballSet n R, ∑ i : Fin n, (c.η g ^ 2 * dhVec c.H i g a +
        2 * c.η g * fderiv ℝ c.η g (eVec i) * c.h g a) * (c.M g *ᵥ c.du i g) a) =
      ∫ g in ballSet n R, c.η g ^ 2 * c.h g a * (c.M g *ᵥ c.h g) a := fun a ↦ by
    let v := smulBallW1p0 (fun g ↦ c.η g ^ 2) hη2 hη2c hη2s (c.H a)
    have hw := w1p0_weakEq_of_testFunction (Ω := ballOpens n R)
      (A := fun i g ↦ (c.M g *ᵥ c.du i g) a) (B := fun g ↦ (c.M g *ᵥ c.h g) a)
      (fun i ↦ memLp_vec_mulVec_coord c.hM_diff.continuous (c.du_lp i) a)
      (memLp_vec_mulVec_coord c.hM_diff.continuous c.h_lp a)
      (fun φ ↦ weak_eq_testFunction_single c.hM_pos c.h_weak φ a) v
    have hL : (∫ g in ballSet n R, ∑ i : Fin n,
          ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume (ballOpens n R) 2) g, eVec i⟫_ℝ *
            (c.M g *ᵥ c.du i g) a) =
        ∫ g in ballSet n R, ∑ i : Fin n, (c.η g ^ 2 * dhVec c.H i g a +
          2 * c.η g * fderiv ℝ c.η g (eVec i) * c.h g a) * (c.M g *ᵥ c.du i g) a := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 fun i ↦ inner_gradient_smulBallW1p_ae (fun g ↦ c.η g ^ 2)
        hη2 (c.H a) (eVec i), c.hH_val a] with g hg hga
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [coe_smulBallW1p0, hg i, hga, hη2d]; dsimp only [dhVec]; ring
    have hR : (∫ g in ballSet n R, TauCeti.W1p.value (v : TauCeti.W1p volume (ballOpens n R) 2) g *
          (c.M g *ᵥ c.h g) a) =
        ∫ g in ballSet n R, c.η g ^ 2 * c.h g a * (c.M g *ᵥ c.h g) a := by
      refine integral_congr_ae ?_
      filter_upwards [value_smulBallW1p_ae (fun g ↦ c.η g ^ 2) hη2 (c.H a), c.hH_val a]
        with g hg hga; rw [coe_smulBallW1p0, hg, hga]
    rw [← hL, ← hR]; exact hw
  have hsplit : ∀ a : Fin d, (∫ g in ballSet n R, ∑ i : Fin n, (c.η g ^ 2 * dhVec c.H i g a +
          2 * c.η g * fderiv ℝ c.η g (eVec i) * c.h g a) * (c.M g *ᵥ c.du i g) a) =
        2 * (∑ j : Fin n, ∫ g in ballSet n R,
            c.η g * fderiv ℝ c.η g (eVec j) * c.h g a * (c.M g *ᵥ c.du j g) a) +
          ∑ j : Fin n, ∫ g in ballSet n R,
            c.η g ^ 2 * dhVec c.H j g a * (c.M g *ᵥ c.du j g) a := fun a ↦ by
    rw [show (fun g ↦ ∑ i : Fin n, (c.η g ^ 2 * dhVec c.H i g a +
          2 * c.η g * fderiv ℝ c.η g (eVec i) * c.h g a) * (c.M g *ᵥ c.du i g) a) =
        fun g ↦ ∑ i : Fin n, (c.η g ^ 2 * dhVec c.H i g a +
          2 * (c.η g * fderiv ℝ c.η g (eVec i) * c.h g a)) * (c.M g *ᵥ c.du i g) a from
      funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact setIntegral_sum_add_mul
      (fun j ↦ integrable_mul_of_continuous c.eta2_cont (memLp_dhVec_coord c.H j a)
        (memLp_vec_mulVec_coord c.hM_diff.continuous (c.du_lp j) a))
      (fun j ↦ integrable_mul_of_continuous (c.fd_cont j) (c.h_lp a)
        (memLp_vec_mulVec_coord c.hM_diff.continuous (c.du_lp j) a))
  have hsum := congrArg (Finset.sum Finset.univ) (funext hcoord)
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hT1 : (∑ a : Fin d, ∑ j : Fin n, ∫ g in ballSet n R, c.η g *
        fderiv ℝ c.η g (eVec j) * c.h g a * (c.M g *ᵥ c.du j g) a) =
      ∑ j : Fin n, ∫ g in ballSet n R,
        c.η g * fderiv ℝ c.η g (eVec j) * (c.du j g ⬝ᵥ (c.M g *ᵥ c.h g)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_setIntegral_smul_mul_eq (c.fd_cont j) c.h_lp
      (fun a ↦ memLp_vec_mulVec_coord c.hM_diff.continuous (c.du_lp j) a)]
    exact setIntegral_congr_fun measurableSet_ball fun g _ ↦ by
      rw [dotProduct_mulVec_comm_of_posDef (c.hM_pos g)]
  have hT2 : (∑ a : Fin d, ∑ j : Fin n, ∫ g in ballSet n R,
        c.η g ^ 2 * dhVec c.H j g a * (c.M g *ᵥ c.du j g) a) =
      ∑ j : Fin n, ∫ g in ballSet n R, c.η g ^ 2 * (c.du j g ⬝ᵥ (c.M g *ᵥ dhVec c.H j g)) := by
    rw [sum_comm_setIntegral_mul_vec c.eta2_cont (fun j ↦ memLp_dhVec_coord c.H j)
      (fun j a ↦ memLp_vec_mulVec_coord c.hM_diff.continuous (c.du_lp j) a)]
    refine Finset.sum_congr rfl fun j _ ↦ setIntegral_congr_fun measurableSet_ball fun g _ ↦ ?_
    rw [dotProduct_mulVec_comm_of_posDef (c.hM_pos g)]
  rw [hT1, hT2, sum_setIntegral_smul_mul_eq c.eta2_cont c.h_lp
    (fun a ↦ memLp_vec_mulVec_coord c.hM_diff.continuous c.h_lp a)] at hsum
  exact hsum.symm

private lemma diff_weak_eq_testFunction {n d : ℕ} {R : ℝ} (c : CutoffCtx n d R)
    (j : Fin n) (a : Fin d) (φ : 𝓓(ballOpens n R, ℝ)) :
    ∫ g in ballSet n R, ∑ i : Fin n, lineDeriv ℝ (φ : _ → ℝ) g (eVec i) *
        ((c.M g *ᵥ d2uVec c.dU j i g) a + (partialDerivMatrix c.M j g *ᵥ c.du i g) a) =
      ∫ g in ballSet n R, (φ : _ → ℝ) g *
        ((c.M g *ᵥ dhVec c.H j g) a + (partialDerivMatrix c.M j g *ᵥ c.h g) a) := by
  have : IsFiniteMeasure (ballMeas n R) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let φj : 𝓓(ballOpens n R, ℝ) := ∂_{eVec j} φ
  have hw := weak_eq_testFunction_single c.hM_pos c.h_weak φj a
  have hibp_lhs : ∀ i : Fin n,
      (∫ g in ballSet n R, lineDeriv ℝ (φj : _ → ℝ) g (eVec i) * (c.M g *ᵥ c.du i g) a) =
        -∫ g in ballSet n R, lineDeriv ℝ (φ : _ → ℝ) g (eVec i) *
          ((c.M g *ᵥ d2uVec c.dU j i g) a + (partialDerivMatrix c.M j g *ᵥ c.du i g) a) :=
            fun i ↦ by
    let φi : 𝓓(ballOpens n R, ℝ) := ∂_{eVec i} φ
    have hcomm : (∫ g in ballSet n R, lineDeriv ℝ (φj : _ → ℝ) g (eVec i) *
          (c.M g *ᵥ c.du i g) a) =
        ∫ g in ballSet n R, lineDeriv ℝ (φi : _ → ℝ) g (eVec j) * (c.M g *ᵥ c.du i g) a :=
      setIntegral_congr_fun measurableSet_ball fun g _ ↦ congrArg (· * (c.M g *ᵥ c.du i g) a)
        (TestFunction.lineDeriv_lineDerivOp_comm φ (eVec j) (eVec i) g)
    have h1 := w1p_setIntegral_lineDeriv_testFunction
      (mulMatrixColW1p c.M (contDiff_matrix_entry c.hM_diff) (c.dU i) a) (eVec j) φi
      (value_mulMatrixColW1p_ae c.M (contDiff_matrix_entry c.hM_diff) (c.dU i) (c.hdU_val i) a)
      (inner_gradient_mulMatrixColW1p_ae c.M (partialDerivMatrix c.M j)
        (contDiff_matrix_entry c.hM_diff) (c.dU i) (c.hdU_val i) (eVec j)
        (fun g c' b ↦ fderiv_matrix_entry_single c.hM_diff j g c' b) a)
    simp_rw [show ∀ g, (φi : _ → ℝ) g = lineDeriv ℝ (φ : _ → ℝ) g (eVec i) from
      fun g ↦ TestFunction.lineDerivOp_apply φ (eVec i) g] at h1
    exact hcomm.trans h1
  have hibp_rhs : (∫ g in ballSet n R, (φj : _ → ℝ) g * (c.M g *ᵥ c.h g) a) =
      -∫ g in ballSet n R, (φ : _ → ℝ) g *
        ((c.M g *ᵥ dhVec c.H j g) a + (partialDerivMatrix c.M j g *ᵥ c.h g) a) := by
    have h1 := w1p_setIntegral_lineDeriv_testFunction
      (mulMatrixColW1p c.M (contDiff_matrix_entry c.hM_diff) c.H a) (eVec j) φ
      (value_mulMatrixColW1p_ae c.M (contDiff_matrix_entry c.hM_diff) c.H c.hH_val a)
      (inner_gradient_mulMatrixColW1p_ae c.M (partialDerivMatrix c.M j)
        (contDiff_matrix_entry c.hM_diff) c.H c.hH_val (eVec j)
        (fun g c' b ↦ fderiv_matrix_entry_single c.hM_diff j g c' b) a)
    simp_rw [show ∀ g, (φj : _ → ℝ) g = lineDeriv ℝ (φ : _ → ℝ) g (eVec j) from
      fun g ↦ TestFunction.lineDerivOp_apply φ (eVec j) g]
    exact h1
  have hcont_ld : ∀ (ψ : 𝓓(ballOpens n R, ℝ)) (i : Fin n),
      Continuous (fun g ↦ lineDeriv ℝ (ψ : _ → ℝ) g (eVec i)) := fun ψ i ↦ by
    rw [show (fun g ↦ lineDeriv ℝ (ψ : _ → ℝ) g (eVec i)) = fun g ↦ fderiv ℝ (ψ : _ → ℝ) g (eVec i)
      from funext fun g ↦ (ψ.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv]
    exact (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hswap1 : (∫ g in ballSet n R, ∑ i : Fin n,
          lineDeriv ℝ (φj : _ → ℝ) g (eVec i) * (c.M g *ᵥ c.du i g) a) =
        ∑ i : Fin n, ∫ g in ballSet n R, lineDeriv ℝ (φj : _ → ℝ) g (eVec i) *
          (c.M g *ᵥ c.du i g) a :=
    integral_finsetSum _ fun i _ ↦ (memLp_two_mul_of_continuous (hcont_ld φj i)
      (memLp_vec_mulVec_coord c.hM_diff.continuous (c.du_lp i) a)).integrable one_le_two
  have hswap2 : (∫ g in ballSet n R, ∑ i : Fin n, lineDeriv ℝ (φ : _ → ℝ) g (eVec i) *
          ((c.M g *ᵥ d2uVec c.dU j i g) a + (partialDerivMatrix c.M j g *ᵥ c.du i g) a)) =
        ∑ i : Fin n, ∫ g in ballSet n R, lineDeriv ℝ (φ : _ → ℝ) g (eVec i) *
          ((c.M g *ᵥ d2uVec c.dU j i g) a + (partialDerivMatrix c.M j g *ᵥ c.du i g) a) :=
    integral_finsetSum _ fun i _ ↦ (memLp_two_mul_of_continuous (hcont_ld φ i)
      ((memLp_vec_mulVec_coord c.hM_diff.continuous (memLp_d2uVec_coord c.dU j i) a).add
        (memLp_vec_mulVec_coord (continuous_partialDerivMatrix c.hM_diff j)
          (c.du_lp i) a))).integrable one_le_two
  rw [hswap1] at hw; simp_rw [hibp_lhs, Finset.sum_neg_distrib] at hw
  rw [hibp_rhs] at hw; rw [hswap2]; exact neg_injective hw

private lemma diff_weak_eq_coord {n d : ℕ} {R : ℝ} (c : CutoffCtx n d R) (j : Fin n) (a : Fin d) :
    ∫ g in ballSet n R, ∑ i : Fin n, (c.η g ^ 2 * d2uVec c.dU i j g a +
          2 * c.η g * fderiv ℝ c.η g (eVec i) * c.du j g a) *
          ((c.M g *ᵥ d2uVec c.dU i j g) a + (partialDerivMatrix c.M j g *ᵥ c.du i g) a) =
      ∫ g in ballSet n R, c.η g ^ 2 * c.du j g a *
        ((c.M g *ᵥ dhVec c.H j g) a + (partialDerivMatrix c.M j g *ᵥ c.h g) a) := by
  obtain ⟨hη2, hη2c, hη2s, hη2d⟩ := eta_sq_props c.hη c.hηc c.hηs
  let v := smulBallW1p0 (fun g ↦ c.η g ^ 2) hη2 hη2c hη2s (c.dU j a)
  have hw := w1p0_weakEq_of_testFunction (Ω := ballOpens n R)
    (A := fun i g ↦ (c.M g *ᵥ d2uVec c.dU j i g) a + (partialDerivMatrix c.M j g *ᵥ c.du i g) a)
    (B := fun g ↦ (c.M g *ᵥ dhVec c.H j g) a + (partialDerivMatrix c.M j g *ᵥ c.h g) a)
    (fun i ↦ (memLp_vec_mulVec_coord c.hM_diff.continuous (memLp_d2uVec_coord c.dU j i) a).add
      (memLp_vec_mulVec_coord (continuous_partialDerivMatrix c.hM_diff j) (c.du_lp i) a))
    ((memLp_vec_mulVec_coord c.hM_diff.continuous (memLp_dhVec_coord c.H j) a).add
      (memLp_vec_mulVec_coord (continuous_partialDerivMatrix c.hM_diff j) c.h_lp a))
    (diff_weak_eq_testFunction c j a) v
  have hgrad : ∀ᵐ g ∂(ballMeas n R), ∀ i,
      ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume (ballOpens n R) 2) g, eVec i⟫_ℝ =
        c.η g ^ 2 * d2uVec c.dU i j g a + 2 * c.η g * fderiv ℝ c.η g (eVec i) * c.du j g a := by
    filter_upwards [ae_all_iff.2 fun i ↦ inner_gradient_smulBallW1p_ae (fun g ↦ c.η g ^ 2)
      hη2 (c.dU j a) (eVec i), c.hdU_val j a] with g hg hdg i
    rw [coe_smulBallW1p0, hg i, hdg, hη2d]; dsimp only [d2uVec]; ring
  have hsymm_all : ∀ᵐ g ∂(ballMeas n R), ∀ i : Fin n, d2uVec c.dU j i g = d2uVec c.dU i j g := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun b ↦ c.hd2u_symm j i b] with g hg i
    exact funext fun b ↦ hg i b
  have hL : (∫ g in ballSet n R, ∑ i : Fin n,
        ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume (ballOpens n R) 2) g, eVec i⟫_ℝ *
          ((c.M g *ᵥ d2uVec c.dU j i g) a + (partialDerivMatrix c.M j g *ᵥ c.du i g) a)) =
      ∫ g in ballSet n R, ∑ i : Fin n, (c.η g ^ 2 * d2uVec c.dU i j g a +
          2 * c.η g * fderiv ℝ c.η g (eVec i) * c.du j g a) *
          ((c.M g *ᵥ d2uVec c.dU i j g) a + (partialDerivMatrix c.M j g *ᵥ c.du i g) a) := by
    refine integral_congr_ae ?_; filter_upwards [hgrad, hsymm_all] with g hg hs
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hg i, hs i]
  have hR : (∫ g in ballSet n R, TauCeti.W1p.value (v : TauCeti.W1p volume (ballOpens n R) 2) g *
        ((c.M g *ᵥ dhVec c.H j g) a + (partialDerivMatrix c.M j g *ᵥ c.h g) a)) =
      ∫ g in ballSet n R, c.η g ^ 2 * c.du j g a *
        ((c.M g *ᵥ dhVec c.H j g) a + (partialDerivMatrix c.M j g *ᵥ c.h g) a) := by
    refine integral_congr_ae ?_
    filter_upwards [value_smulBallW1p_ae (fun g ↦ c.η g ^ 2) hη2 (c.dU j a), c.hdU_val j a]
      with g hg hdg; rw [coe_smulBallW1p0, hg, hdg]
  rw [← hL, ← hR]; exact hw

private lemma diff_weak_eq_tested {n d : ℕ} {R : ℝ} (c : CutoffCtx n d R) :
    (∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R,
        c.η g ^ 2 * (d2uVec c.dU i j g ⬝ᵥ (c.M g *ᵥ d2uVec c.dU i j g))) +
      2 * (∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
        (d2uVec c.dU i j g ⬝ᵥ (c.M g *ᵥ c.du j g))) +
      (∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R,
        c.η g ^ 2 * (d2uVec c.dU i j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du i g))) +
      2 * (∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
        (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du i g))) =
      (∑ j : Fin n, ∫ g in ballSet n R, c.η g ^ 2 * (c.du j g ⬝ᵥ (c.M g *ᵥ dhVec c.H j g))) +
        ∑ j : Fin n, ∫ g in ballSet n R,
          c.η g ^ 2 * (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.h g)) := by
  have hvec_j : ∀ j : Fin n,
      (∑ i : Fin n, ∫ g in ballSet n R,
          c.η g ^ 2 * (d2uVec c.dU i j g ⬝ᵥ (c.M g *ᵥ d2uVec c.dU i j g))) +
        2 * (∑ i : Fin n, ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
          (d2uVec c.dU i j g ⬝ᵥ (c.M g *ᵥ c.du j g))) +
        (∑ i : Fin n, ∫ g in ballSet n R,
          c.η g ^ 2 * (d2uVec c.dU i j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du i g))) +
        2 * (∑ i : Fin n, ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
          (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du i g))) =
        (∫ g in ballSet n R, c.η g ^ 2 * (c.du j g ⬝ᵥ (c.M g *ᵥ dhVec c.H j g))) +
          ∫ g in ballSet n R, c.η g ^ 2 * (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.h g)) := by
    intro j; have hdM := continuous_partialDerivMatrix c.hM_diff j
    have hsplitL : ∀ a : Fin d, (∫ g in ballSet n R, ∑ i : Fin n, (c.η g ^ 2 * d2uVec c.dU i j g a +
          2 * c.η g * fderiv ℝ c.η g (eVec i) * c.du j g a) *
          ((c.M g *ᵥ d2uVec c.dU i j g) a + (partialDerivMatrix c.M j g *ᵥ c.du i g) a)) =
        (∑ i : Fin n, ∫ g in ballSet n R,
            c.η g ^ 2 * d2uVec c.dU i j g a * (c.M g *ᵥ d2uVec c.dU i j g) a) +
          2 * (∑ i : Fin n, ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
            c.du j g a * (c.M g *ᵥ d2uVec c.dU i j g) a) +
          (∑ i : Fin n, ∫ g in ballSet n R,
            c.η g ^ 2 * d2uVec c.dU i j g a * (partialDerivMatrix c.M j g *ᵥ c.du i g) a) +
          2 * (∑ i : Fin n, ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
            c.du j g a * (partialDerivMatrix c.M j g *ᵥ c.du i g) a) := fun a ↦ by
      rw [show (fun g ↦ ∑ i : Fin n, (c.η g ^ 2 * d2uVec c.dU i j g a +
            2 * c.η g * fderiv ℝ c.η g (eVec i) * c.du j g a) *
            ((c.M g *ᵥ d2uVec c.dU i j g) a + (partialDerivMatrix c.M j g *ᵥ c.du i g) a)) =
          fun g ↦ ∑ i : Fin n, (c.η g ^ 2 * d2uVec c.dU i j g a +
            2 * (c.η g * fderiv ℝ c.η g (eVec i) * c.du j g a)) *
            ((c.M g *ᵥ d2uVec c.dU i j g) a + (partialDerivMatrix c.M j g *ᵥ c.du i g) a) from
        funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact setIntegral_sum_add_mul_add
        (fun i ↦ integrable_mul_of_continuous c.eta2_cont (memLp_d2uVec_coord c.dU i j a)
          (memLp_vec_mulVec_coord c.hM_diff.continuous (memLp_d2uVec_coord c.dU i j) a))
        (fun i ↦ integrable_mul_of_continuous (c.fd_cont i) (c.du_lp j a)
          (memLp_vec_mulVec_coord c.hM_diff.continuous (memLp_d2uVec_coord c.dU i j) a))
        (fun i ↦ integrable_mul_of_continuous c.eta2_cont (memLp_d2uVec_coord c.dU i j a)
          (memLp_vec_mulVec_coord hdM (c.du_lp i) a))
        (fun i ↦ integrable_mul_of_continuous (c.fd_cont i) (c.du_lp j a)
          (memLp_vec_mulVec_coord hdM (c.du_lp i) a))
    have hsplitR : ∀ a : Fin d, (∫ g in ballSet n R, c.η g ^ 2 * c.du j g a *
          ((c.M g *ᵥ dhVec c.H j g) a + (partialDerivMatrix c.M j g *ᵥ c.h g) a)) =
        (∫ g in ballSet n R, c.η g ^ 2 * c.du j g a * (c.M g *ᵥ dhVec c.H j g) a) +
          ∫ g in ballSet n R, c.η g ^ 2 * c.du j g a * (partialDerivMatrix c.M j g *ᵥ c.h g) a :=
      fun a ↦ by
        rw [← integral_add (integrable_mul_of_continuous c.eta2_cont (c.du_lp j a)
            (memLp_vec_mulVec_coord c.hM_diff.continuous (memLp_dhVec_coord c.H j) a))
          (integrable_mul_of_continuous c.eta2_cont (c.du_lp j a)
            (memLp_vec_mulVec_coord hdM c.h_lp a))]
        exact setIntegral_congr_fun measurableSet_ball fun g _ ↦ by ring
    have hsum := congrArg (Finset.sum Finset.univ) (funext (diff_weak_eq_coord c j))
    simp_rw [hsplitL, hsplitR, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have C2 : (∑ a : Fin d, ∑ i : Fin n, ∫ g in ballSet n R,
          c.η g * fderiv ℝ c.η g (eVec i) * c.du j g a * (c.M g *ᵥ d2uVec c.dU i j g) a) =
        ∑ i : Fin n, ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
          (d2uVec c.dU i j g ⬝ᵥ (c.M g *ᵥ c.du j g)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_setIntegral_smul_mul_eq (c.fd_cont i) (c.du_lp j)
        (fun a ↦ memLp_vec_mulVec_coord c.hM_diff.continuous (memLp_d2uVec_coord c.dU i j) a)]
      exact setIntegral_congr_fun measurableSet_ball fun g _ ↦ by
        rw [dotProduct_mulVec_comm_of_posDef (c.hM_pos g)]
    rw [sum_comm_setIntegral_mul_vec c.eta2_cont (fun i ↦ memLp_d2uVec_coord c.dU i j)
        (fun i a ↦ memLp_vec_mulVec_coord c.hM_diff.continuous (memLp_d2uVec_coord c.dU i j) a),
      C2,
      sum_comm_setIntegral_mul_vec c.eta2_cont (fun i ↦ memLp_d2uVec_coord c.dU i j)
        (fun i a ↦ memLp_vec_mulVec_coord hdM (c.du_lp i) a),
      Finset.sum_comm (f := fun a i ↦ ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
        c.du j g a * (partialDerivMatrix c.M j g *ᵥ c.du i g) a),
      Finset.sum_congr rfl fun i _ ↦ sum_setIntegral_smul_mul_eq (c.fd_cont i) (c.du_lp j)
        (fun a ↦ memLp_vec_mulVec_coord hdM (c.du_lp i) a),
      sum_setIntegral_smul_mul_eq c.eta2_cont (c.du_lp j)
        (fun a ↦ memLp_vec_mulVec_coord c.hM_diff.continuous (memLp_dhVec_coord c.H j) a),
      sum_setIntegral_smul_mul_eq c.eta2_cont (c.du_lp j)
        (fun a ↦ memLp_vec_mulVec_coord hdM c.h_lp a)] at hsum
    exact hsum
  have hsum_j := congrArg (Finset.sum Finset.univ) (funext hvec_j)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_j
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i ↦
        ∫ g in ballSet n R, c.η g ^ 2 * (d2uVec c.dU i j g ⬝ᵥ (c.M g *ᵥ d2uVec c.dU i j g))),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i ↦
        ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
          (d2uVec c.dU i j g ⬝ᵥ (c.M g *ᵥ c.du j g))),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i ↦
        ∫ g in ballSet n R, c.η g ^ 2 *
          (d2uVec c.dU i j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du i g))),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i ↦
        ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
          (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du i g)))] at hsum_j
  exact hsum_j

private lemma divergence_cancellation_pair {n d : ℕ} {R : ℝ} (c : CutoffCtx n d R) (i j : Fin n) :
    (∫ g in ballSet n R,
        c.η g ^ 2 * (d2uVec c.dU i i g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du j g))) +
      2 * (∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
          (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du i g))) =
      -(∫ g in ballSet n R,
          c.η g ^ 2 * (d2uVec c.dU i j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du i g))) -
        ∫ g in ballSet n R,
          c.η g ^ 2 * (c.du i g ⬝ᵥ (secondPartialDerivMatrix c.M i j g *ᵥ c.du j g)) := by
  obtain ⟨hη2, hη2c, hη2s, hη2d⟩ := eta_sq_props c.hη c.hηc c.hηs
  have hdM := continuous_partialDerivMatrix c.hM_diff j
  have hddM := continuous_secondPartialDerivMatrix c.hM_diff i j
  have hcoord : ∀ r : Fin d,
      (∫ g in ballSet n R, c.η g ^ 2 * d2uVec c.dU i i g r *
          (partialDerivMatrix c.M j g *ᵥ c.du j g) r) +
        2 * (∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) * c.du i g r *
          (partialDerivMatrix c.M j g *ᵥ c.du j g) r) =
      -(∫ g in ballSet n R, c.η g ^ 2 * c.du i g r *
          (partialDerivMatrix c.M j g *ᵥ d2uVec c.dU i j g) r) -
        ∫ g in ballSet n R, c.η g ^ 2 * c.du i g r *
          (secondPartialDerivMatrix c.M i j g *ᵥ c.du j g) r := fun r ↦ by
    let v := smulBallW1p0 (fun g ↦ c.η g ^ 2) hη2 hη2c hη2s (c.dU i r)
    let w := mulMatrixColW1p (partialDerivMatrix c.M j)
      (contDiff_partialDerivMatrix_entry c.hM_diff j) (c.dU j) r
    have hibp := w1p0_setIntegral_inner_gradient_mul_value v w (eVec i)
    have hL1 := integrable_mul_of_continuous c.eta2_cont (memLp_d2uVec_coord c.dU i i r)
      (memLp_vec_mulVec_coord hdM (c.du_lp j) r)
    have hL2 := (integrable_mul_of_continuous (c.fd_cont i) (c.du_lp i r)
      (memLp_vec_mulVec_coord hdM (c.du_lp j) r)).const_mul 2
    have hR1 := integrable_mul_of_continuous c.eta2_cont (c.du_lp i r)
      (memLp_vec_mulVec_coord hdM (memLp_d2uVec_coord c.dU i j) r)
    have hR2 := integrable_mul_of_continuous c.eta2_cont (c.du_lp i r)
      (memLp_vec_mulVec_coord hddM (c.du_lp j) r)
    have hL : (∫ g in (ballOpens n R : Set (E n)),
          ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume (ballOpens n R) 2) g, eVec i⟫_ℝ *
            TauCeti.W1p.value w g) =
        (∫ g in ballSet n R, c.η g ^ 2 * d2uVec c.dU i i g r *
            (partialDerivMatrix c.M j g *ᵥ c.du j g) r) +
          2 * (∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
            c.du i g r * (partialDerivMatrix c.M j g *ᵥ c.du j g) r) := by
      change (∫ g in ballSet n R, _) = _
      rw [← integral_const_mul, ← integral_add hL1 hL2]; refine integral_congr_ae ?_
      filter_upwards [inner_gradient_smulBallW1p_ae (fun g ↦ c.η g ^ 2) hη2 (c.dU i r) (eVec i),
        c.hdU_val i r, value_mulMatrixColW1p_ae (partialDerivMatrix c.M j)
          (contDiff_partialDerivMatrix_entry c.hM_diff j) (c.dU j) (c.hdU_val j) r]
        with g hv hdu hw
      rw [coe_smulBallW1p0, hv, hdu, hη2d, hw]; dsimp only [d2uVec]; ring
    have hR : (∫ g in (ballOpens n R : Set (E n)),
          TauCeti.W1p.value (v : TauCeti.W1p volume (ballOpens n R) 2) g *
            ⟪TauCeti.W1p.gradient w g, eVec i⟫_ℝ) =
        (∫ g in ballSet n R, c.η g ^ 2 * c.du i g r *
            (partialDerivMatrix c.M j g *ᵥ d2uVec c.dU i j g) r) +
          ∫ g in ballSet n R, c.η g ^ 2 * c.du i g r *
            (secondPartialDerivMatrix c.M i j g *ᵥ c.du j g) r := by
      change (∫ g in ballSet n R, _) = _
      rw [← integral_add hR1 hR2]; refine integral_congr_ae ?_
      filter_upwards [value_smulBallW1p_ae (fun g ↦ c.η g ^ 2) hη2 (c.dU i r), c.hdU_val i r,
        inner_gradient_mulMatrixColW1p_ae (partialDerivMatrix c.M j)
          (secondPartialDerivMatrix c.M i j) (contDiff_partialDerivMatrix_entry c.hM_diff j)
          (c.dU j) (c.hdU_val j) (eVec i)
          (fun g c' b ↦ fderiv_partialDerivMatrix_entry_single c.hM_diff i j g c' b) r]
        with g hv hdu hw
      rw [coe_smulBallW1p0, hv, hdu, hw, show (fun b ↦ ⟪TauCeti.W1p.gradient (c.dU j b) g,
        eVec i⟫_ℝ) = d2uVec c.dU i j g from rfl]; ring
    rw [hL, hR] at hibp; linarith
  have hsum := congrArg (Finset.sum Finset.univ) (funext hcoord)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib] at hsum
  have L2 : (∑ r : Fin d, ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
        c.du i g r * (partialDerivMatrix c.M j g *ᵥ c.du j g) r) =
      ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
        (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du i g)) := by
    rw [sum_setIntegral_smul_mul_eq (c.fd_cont i) (c.du_lp i)
      (fun r ↦ memLp_vec_mulVec_coord hdM (c.du_lp j) r)]
    exact setIntegral_congr_fun measurableSet_ball fun g _ ↦ by
      rw [partialDerivMatrix_dotProduct_mulVec_comm c.hM_diff c.hM_pos j g (c.du j g) (c.du i g)]
  have R1 : (∑ r : Fin d, ∫ g in ballSet n R,
        c.η g ^ 2 * c.du i g r * (partialDerivMatrix c.M j g *ᵥ d2uVec c.dU i j g) r) =
      ∫ g in ballSet n R,
        c.η g ^ 2 * (d2uVec c.dU i j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du i g)) := by
    rw [sum_setIntegral_smul_mul_eq c.eta2_cont (c.du_lp i)
      (fun r ↦ memLp_vec_mulVec_coord hdM (memLp_d2uVec_coord c.dU i j) r)]
    exact setIntegral_congr_fun measurableSet_ball fun g _ ↦ by
      rw [partialDerivMatrix_dotProduct_mulVec_comm c.hM_diff c.hM_pos j g
        (d2uVec c.dU i j g) (c.du i g)]
  rw [sum_setIntegral_smul_mul_eq c.eta2_cont (memLp_d2uVec_coord c.dU i i)
      (fun r ↦ memLp_vec_mulVec_coord hdM (c.du_lp j) r), L2, R1,
    sum_setIntegral_smul_mul_eq c.eta2_cont (c.du_lp i)
      (fun r ↦ memLp_vec_mulVec_coord hddM (c.du_lp j) r)] at hsum
  exact hsum

private lemma divergence_cancellation {n d : ℕ} {R : ℝ} (c : CutoffCtx n d R)
    (h_pde_ae : ∀ᵐ g ∂(ballMeas n R), c.h g = -∑ i : Fin n,
      (d2uVec c.dU i i g + (c.M g)⁻¹ *ᵥ (partialDerivMatrix c.M i g *ᵥ c.du i g))) :
    (∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R,
        c.η g ^ 2 * (d2uVec c.dU i j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du i g))) +
      2 * (∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R, c.η g * fderiv ℝ c.η g (eVec i) *
        (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du i g))) -
      (∑ j : Fin n, ∫ g in ballSet n R,
        c.η g ^ 2 * (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.h g))) =
      ∫ g in ballSet n R, c.η g ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        c.du i g ⬝ᵥ (matrixCurvatureBlock c.M g i j *ᵥ c.du j g) := by
  have hMinv := continuous_matrix_inv_of_posDef c.hM_diff.continuous c.hM_pos
  have hsum_ij := congrArg (Finset.sum Finset.univ)
    (funext fun i ↦ congrArg (Finset.sum Finset.univ) (funext (divergence_cancellation_pair c i)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib] at hsum_ij
  have hpde_h : ∀ a, MemLp (fun g ↦ c.h g a) 2 (ballMeas n R) := fun a ↦ by
    have hrew : (fun g ↦ c.h g a) =ᵐ[ballMeas n R] fun g ↦ -∑ i : Fin n,
        (d2uVec c.dU i i g a + ((c.M g)⁻¹ *ᵥ (partialDerivMatrix c.M i g *ᵥ c.du i g)) a) := by
      filter_upwards [h_pde_ae] with g hg; simp [hg]
    refine (MemLp.neg (memLp_finsetSum Finset.univ fun i _ ↦ ?_)).ae_eq hrew.symm
    exact (memLp_d2uVec_coord c.dU i i a).add (memLp_vec_mulVec_coord hMinv
      (fun b ↦ memLp_vec_mulVec_coord (continuous_partialDerivMatrix c.hM_diff i) (c.du_lp i) b) a)
  have hI_d2u : ∀ i j, Integrable (fun g ↦ c.η g ^ 2 *
      (d2uVec c.dU i i g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du j g))) (ballMeas n R) :=
    fun i j ↦ integrable_ball_pair (continuous_partialDerivMatrix c.hM_diff j) c.eta2_cont
      (memLp_d2uVec_coord c.dU i i) (c.du_lp j)
  have hI_h : ∀ j, Integrable (fun g ↦ c.η g ^ 2 *
      (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.h g))) (ballMeas n R) :=
    fun j ↦ integrable_ball_pair (continuous_partialDerivMatrix c.hM_diff j) c.eta2_cont
      (c.du_lp j) hpde_h
  have hI_inv : ∀ i j, Integrable (fun g ↦ c.η g ^ 2 * (c.du i g ⬝ᵥ ((partialDerivMatrix c.M i g *
      (c.M g)⁻¹ * partialDerivMatrix c.M j g) *ᵥ c.du j g))) (ballMeas n R) := fun i j ↦
    integrable_ball_pair (((continuous_partialDerivMatrix c.hM_diff i).matrix_mul hMinv).matrix_mul
      (continuous_partialDerivMatrix c.hM_diff j)) c.eta2_cont (c.du_lp i) (c.du_lp j)
  have hI_d2M : ∀ i j, Integrable (fun g ↦ c.η g ^ 2 *
      (c.du i g ⬝ᵥ (secondPartialDerivMatrix c.M i j g *ᵥ c.du j g))) (ballMeas n R) :=
    fun i j ↦ integrable_ball_pair (continuous_secondPartialDerivMatrix c.hM_diff i j) c.eta2_cont
      (c.du_lp i) (c.du_lp j)
  have hpde_sub : (∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R,
        c.η g ^ 2 * (d2uVec c.dU i i g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du j g))) =
      -(∑ j : Fin n, ∫ g in ballSet n R,
          c.η g ^ 2 * (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.h g))) -
        ∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R, c.η g ^ 2 * (c.du i g ⬝ᵥ
          ((partialDerivMatrix c.M i g * (c.M g)⁻¹ * partialDerivMatrix c.M j g) *ᵥ c.du j g)) := by
    have hneg : -(∑ j : Fin n, ∫ g in ballSet n R,
          c.η g ^ 2 * (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.h g))) =
        ∫ g in ballSet n R, -∑ j : Fin n,
          c.η g ^ 2 * (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.h g)) := by
      rw [← integral_finsetSum _ fun j _ ↦ hI_h j, ← integral_neg]
    have hsub := integral_sub (integrable_finsetSum Finset.univ fun j _ ↦ hI_h j).neg
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hI_inv i j)
    dsimp only [Pi.sub_apply, Pi.neg_apply] at hsub
    rw [Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hI_d2u i j).symm,
      ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI_d2u i j, hneg,
      Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hI_inv i j).symm,
      ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI_inv i j, ← hsub]
    refine integral_congr_ae ?_; filter_upwards [h_pde_ae] with g hg
    have hsum_d2u : ∑ i : Fin n, d2uVec c.dU i i g =
        -c.h g - ∑ i : Fin n, (c.M g)⁻¹ *ᵥ (partialDerivMatrix c.M i g *ᵥ c.du i g) := by
      rw [hg, Finset.sum_add_distrib, neg_add]; abel
    calc ∑ i : Fin n, ∑ j : Fin n,
          c.η g ^ 2 * (d2uVec c.dU i i g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.du j g))
        = c.η g ^ 2 * ((∑ i : Fin n, d2uVec c.dU i i g) ⬝ᵥ
            ∑ j : Fin n, partialDerivMatrix c.M j g *ᵥ c.du j g) := by
          simp only [sum_dotProduct, dotProduct_sum, Finset.mul_sum]; rw [Finset.sum_comm]
      _ = c.η g ^ 2 * ((-c.h g - ∑ i : Fin n,
            (c.M g)⁻¹ *ᵥ (partialDerivMatrix c.M i g *ᵥ c.du i g)) ⬝ᵥ
            ∑ j : Fin n, partialDerivMatrix c.M j g *ᵥ c.du j g) := by rw [hsum_d2u]
      _ = (-∑ j : Fin n, c.η g ^ 2 * (c.du j g ⬝ᵥ (partialDerivMatrix c.M j g *ᵥ c.h g))) -
            ∑ i : Fin n, ∑ j : Fin n, c.η g ^ 2 * (c.du i g ⬝ᵥ ((partialDerivMatrix c.M i g *
              (c.M g)⁻¹ * partialDerivMatrix c.M j g) *ᵥ c.du j g)) := by
          simp only [sub_dotProduct, neg_dotProduct, sum_dotProduct, dotProduct_sum, mul_sub,
            mul_neg, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
          congr 1
          · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [partialDerivMatrix_dotProduct_mulVec_comm c.hM_diff c.hM_pos j g (c.h g) (c.du j g)]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [dotProduct_mulVec_mulVec_inv (isHermitian_partialDerivMatrix c.hM_diff c.hM_pos i g)
              (c.hM_pos g).inv.isHermitian (c.du i g) (c.du j g)]
  have hcurv_combine :
      (∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R, c.η g ^ 2 * (c.du i g ⬝ᵥ
          ((partialDerivMatrix c.M i g * (c.M g)⁻¹ * partialDerivMatrix c.M j g) *ᵥ c.du j g))) -
        ∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R,
          c.η g ^ 2 * (c.du i g ⬝ᵥ (secondPartialDerivMatrix c.M i j g *ᵥ c.du j g)) =
        ∫ g in ballSet n R, c.η g ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          c.du i g ⬝ᵥ (matrixCurvatureBlock c.M g i j *ᵥ c.du j g) := by
    rw [Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hI_inv i j).symm,
      ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI_inv i j,
      Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hI_d2M i j).symm,
      ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI_d2M i j,
      ← integral_sub (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI_inv i j)
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI_d2M i j)]
    refine setIntegral_congr_fun measurableSet_ball fun g _ ↦ ?_
    simp only [matrixCurvatureBlock_def, sub_mulVec, dotProduct_sub]
    rw [← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
  rw [hpde_sub] at hsum_ij; rw [← hcurv_combine]; exact linear_rearrange hsum_ij

/-! ### 4. Localized Cutoff Bochner Identity -/

private lemma bochner_assemble {lhs t1 t2 hess c1 c2 c3 dh m1 : ℝ}
    (h2 : lhs = t1 + dh) (h3 : hess + t2 + c1 + c2 = dh + m1) (h4 : c1 + c2 - m1 = c3) :
    lhs = t1 + t2 + hess + c3 := by
  linarith

private lemma cutoff_bochner_identity_ctx {n d : ℕ} {R : ℝ} (c : CutoffCtx n d R) :
    ∫ g in ballSet n R, c.η g ^ 2 * (c.h g ⬝ᵥ (c.M g *ᵥ c.h g)) =
      2 * (∑ j : Fin n, ∫ g in ballSet n R,
          c.η g * fderiv ℝ c.η g (eVec j) * (c.du j g ⬝ᵥ (c.M g *ᵥ c.h g))) +
        2 * (∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R,
          c.η g * fderiv ℝ c.η g (eVec i) * (d2uVec c.dU i j g ⬝ᵥ (c.M g *ᵥ c.du j g))) +
        (∑ i : Fin n, ∑ j : Fin n, ∫ g in ballSet n R,
          c.η g ^ 2 * (d2uVec c.dU i j g ⬝ᵥ (c.M g *ᵥ d2uVec c.dU i j g))) +
        ∫ g in ballSet n R, c.η g ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          c.du i g ⬝ᵥ (matrixCurvatureBlock c.M g i j *ᵥ c.du j g) := by
  have h1 := strong_pde_ae c
  have h2 := cutoff_energy_lhs_eq c
  have h3 := diff_weak_eq_tested c
  have h4 := divergence_cancellation c h1
  exact bochner_assemble h2 h3 h4

/-- Localized four-term Bochner--Bakry--Émery identity on the open ball `Metric.ball 0 (3 * R)`
for weak solutions of `- ∑ i, ∂_i (M ∂_i u) = M h` with `du_j ∈ W^{1,2}(B(0, 3R))` (symmetric
mixed second partials) and `h ∈ W^{1,2}(B(0, 3R))`, tested against a smooth compactly supported
cutoff `η` supported in `Metric.ball 0 (3 * R)`. -/
theorem cutoff_bochner_identity
    {n d : ℕ} {R : ℝ} {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_diff : ContDiff ℝ ∞ M) (hM_pos : ∀ g, (M g).PosDef)
    {h : EuclideanSpace ℝ (Fin n) → Fin d → ℝ} {du : Fin n → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (h_weak : ∀ φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ g, ∑ i : Fin n, du i g ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (EuclideanSpace.single i 1)) =
        ∫ g, h g ⬝ᵥ (M g *ᵥ φ g))
    (dU : Fin n → Fin d →
      TauCeti.W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 * R), Metric.isOpen_ball⟩ 2)
    (hdU_val : ∀ j a,
      TauCeti.W1p.value (dU j a) =ᵐ[volume.restrict (Metric.ball 0 (3 * R))] fun g ↦ du j g a)
    (hd2u_symm : ∀ i j a,
      (fun g ↦ ⟪TauCeti.W1p.gradient (dU j a) g, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =ᵐ[
        volume.restrict (Metric.ball 0 (3 * R))]
      fun g ↦ ⟪TauCeti.W1p.gradient (dU i a) g, EuclideanSpace.single j (1 : ℝ)⟫_ℝ)
    (H : Fin d →
      TauCeti.W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 * R), Metric.isOpen_ball⟩ 2)
    (hH_val : ∀ a,
      TauCeti.W1p.value (H a) =ᵐ[volume.restrict (Metric.ball 0 (3 * R))] fun g ↦ h g a)
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 * R)) :
    ∫ g in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 * R),
        η g ^ 2 * (h g ⬝ᵥ (M g *ᵥ h g)) =
      2 * (∑ j : Fin n, ∫ g in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 * R),
          η g * fderiv ℝ η g (EuclideanSpace.single j (1 : ℝ)) * (du j g ⬝ᵥ (M g *ᵥ h g))) +
        2 * (∑ i : Fin n, ∑ j : Fin n,
          ∫ g in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 * R),
            η g * fderiv ℝ η g (EuclideanSpace.single i (1 : ℝ)) *
              ((fun a ↦ ⟪TauCeti.W1p.gradient (dU j a) g,
                EuclideanSpace.single i (1 : ℝ)⟫_ℝ) ⬝ᵥ (M g *ᵥ du j g))) +
        (∑ i : Fin n, ∑ j : Fin n,
          ∫ g in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 * R),
            η g ^ 2 * ((fun a ↦ ⟪TauCeti.W1p.gradient (dU j a) g,
                EuclideanSpace.single i (1 : ℝ)⟫_ℝ) ⬝ᵥ
              (M g *ᵥ fun a ↦ ⟪TauCeti.W1p.gradient (dU j a) g,
                EuclideanSpace.single i (1 : ℝ)⟫_ℝ))) +
        ∫ g in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 * R),
          η g ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            du i g ⬝ᵥ (matrixCurvatureBlock M g i j *ᵥ du j g) := by
  let c : CutoffCtx n d R :=
    ⟨M, hM_diff, hM_pos, h, du, h_weak, dU, hdU_val, hd2u_symm, H, hH_val, η, hη, hηc, hηs⟩
  exact cutoff_bochner_identity_ctx c

end PaperLib.ProbabilityTheory
