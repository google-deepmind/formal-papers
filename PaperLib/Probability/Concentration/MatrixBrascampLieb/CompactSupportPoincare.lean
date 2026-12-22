module

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Support

import PaperLib.Probability.Concentration.MatrixBrascampLieb.BochnerCurvature
import PaperLib.Probability.Concentration.MatrixBrascampLieb.WeightedResolvent
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Distribution.DerivNotation
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Instances.Matrix

/-!
# Euclidean Matrix-Weighted Poincaré Inequality for Smooth Compactly Supported Maps

This module proves Cordero-Erausquin's matrix-weighted Poincaré inequality on $\mathbb{R}^n$ for
all smooth ($C^\infty$) compactly supported test vector fields
$\varphi : \mathbb{R}^n \to \mathbb{R}^d$, by combining the shifted weighted elliptic resolvent of
`PaperLib.ProbabilityTheory.exists_weightedResolvent_wkp_two` with the global matrix-weighted
Bochner--Bakry--Émery curvature inequality of
`PaperLib.ProbabilityTheory.matrixDirichlet_le_of_weakDiv_wkpTwo`, weak sequential compactness in
$L^2(\mathbb{R}^n; \mathbb{R}^d)$, and the distributional constancy theorem.

## Main results

- `PaperLib.ProbabilityTheory.matrixWeightedVar_le_of_contDiff_hasCompactSupport_curvature`:
  for a smooth ($C^\infty$) positive-definite integrable matrix weight
  `M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ` with uniform Bakry--Émery curvature
  bound `κ • matrixBlockMetric M g ≤ matrixCurvature M g` (`κ > 0`), every $C^\infty$ compactly
  supported map `φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ` satisfies
  `matrixWeightedVar M Set.univ φ ≤ (1 / κ) * ∫ g, ∑ i, ∂_i φ g ⬝ᵥ (M g *ᵥ ∂_i φ g)`.

## References

* D. Cordero-Erausquin, *On matrix-valued log-concavity and related Prékopa and Brascamp--Lieb
  inequalities* (2019), Advances in Mathematics 351, 96--116, Section 2 and Theorem 4,
  doi:10.1016/j.aim.2019.04.046.
* L. C. Evans, *Partial Differential Equations* (2010), Graduate Studies in Mathematics 19,
  Chapters 5 and 6, doi:10.1090/gsm/019, ISBN 978-0-8218-4974-3.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I* (2003), Classics in
  Mathematics, Section 3.1, doi:10.1007/978-3-642-61497-2, ISBN 978-3-540-00662-6.
* Nikhil Bansal, Yunbum Kook, *A simpler proof of the Matrix Spencer Theorem*, arXiv:2609.16100
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Real
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv Matrix.Norms.L2Operator
  MatrixOrder NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Matrix Square-Root, Cauchy--Schwarz, Weak Compactness, and Constancy Helpers -/

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev eVec {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i (1 : ℝ)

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
    {M : E n → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef) :
    Continuous (fun g ↦ CFC.sqrt (M g)) := by
  rw [show (fun g ↦ CFC.sqrt (M g)) = fun g ↦ cfc Real.sqrt (M g) from
    funext fun g ↦ sqrt_eq_cfc_real (hM_pos g).posSemidef]
  exact (TauCeti.continuousOn_matrix_cfc Real.continuous_sqrt).comp_continuous hM_cont
    fun g ↦ (hM_pos g).isHermitian

private lemma continuous_cfc_sqrt_inv_comp {n d : ℕ}
    {M : E n → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M) (hM_pos : ∀ g, (M g).PosDef) :
    Continuous (fun g ↦ (CFC.sqrt (M g))⁻¹) :=
  continuous_iff_continuousAt.2 fun g ↦
    (continuous_cfc_sqrt_comp hM_cont hM_pos).continuousAt.matrix_inv
      (hM_pos g).isUnit_det_sqrt.ne_zero

private lemma aestronglyMeasurable_fin_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} {F : α → Fin d → ℝ} (hF : ∀ a, AEStronglyMeasurable (fun x ↦ F x a) μ) :
    AEStronglyMeasurable F μ := by
  have h_eq : F = fun x ↦ ∑ a : Fin d, F x a • Pi.single a (1 : ℝ) := by
    ext x b
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h_eq]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ ↦
    (hF a).smul_const (Pi.single a (1 : ℝ))

private lemma aestronglyMeasurable_quad_form {n d : ℕ}
    {M : E n → Matrix (Fin d) (Fin d) ℝ} (hM_cont : Continuous M)
    {u v : E n → Fin d → ℝ}
    (hu : AEStronglyMeasurable u volume) (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (fun g ↦ u g ⬝ᵥ (M g *ᵥ v g)) volume := by
  simp_rw [dotProduct, Matrix.mulVec]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ ↦
    ((continuous_apply a).comp_aestronglyMeasurable hu).mul ?_
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
    ((continuous_apply b).comp ((continuous_apply a).comp hM_cont)).aestronglyMeasurable.mul
      ((continuous_apply b).comp_aestronglyMeasurable hv)

private lemma norm_dotProduct_mulVec_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    ‖u ⬝ᵥ (A *ᵥ v)‖ ≤ (d : ℝ) ^ 2 * ‖A‖ * ‖u‖ * ‖v‖ := by
  rw [Real.norm_eq_abs]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc |∑ a : Fin d, ∑ b : Fin d, u a * (A a b * v b)|
      ≤ ∑ a : Fin d, |∑ b : Fin d, u a * (A a b * v b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin d, ∑ b : Fin d, |u a * (A a b * v b)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin d, ∑ _b : Fin d, ‖u‖ * (‖A‖ * ‖v‖) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (norm_le_pi_norm u a)
          (mul_le_mul (Matrix.norm_apply_le_l2_opNorm A a b) (norm_le_pi_norm v b)
            (abs_nonneg _) (norm_nonneg _))
          (by positivity) (norm_nonneg _)
    _ = (d : ℝ) ^ 2 * ‖A‖ * ‖u‖ * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma abs_dotProduct_mulVec_le_half_sum {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (u v : Fin d → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ (u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (A *ᵥ v)) / 2 := by
  have hcomm : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
    simpa using hA.isHermitian.star_dotProduct_mulVec_comm v u
  have hsub : 0 ≤ (u - v) ⬝ᵥ (A *ᵥ (u - v)) := by
    simpa using hA.dotProduct_mulVec_nonneg (u - v)
  have hadd : 0 ≤ (u + v) ⬝ᵥ (A *ᵥ (u + v)) := by
    simpa using hA.dotProduct_mulVec_nonneg (u + v)
  simp only [mulVec_sub, mulVec_add, sub_dotProduct, add_dotProduct, dotProduct_sub,
    dotProduct_add, hcomm] at hsub hadd
  rw [abs_le]
  constructor <;> linarith

private lemma integrable_quad_pair {n d : ℕ}
    {M : E n → Matrix (Fin d) (Fin d) ℝ} (hM_cont : Continuous M)
    (hM_pos : ∀ g, (M g).PosDef) {u v : E n → Fin d → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hv_meas : AEStronglyMeasurable v volume)
    (hu_int : Integrable (fun g ↦ u g ⬝ᵥ (M g *ᵥ u g)) volume)
    (hv_int : Integrable (fun g ↦ v g ⬝ᵥ (M g *ᵥ v g)) volume) :
    Integrable (fun g ↦ u g ⬝ᵥ (M g *ᵥ v g)) volume := by
  refine ((hu_int.add hv_int).div_const 2).mono
    (aestronglyMeasurable_quad_form hM_cont hu_meas hv_meas) (ae_of_all _ fun g ↦ ?_)
  have hnn : 0 ≤ (u g ⬝ᵥ (M g *ᵥ u g) + v g ⬝ᵥ (M g *ᵥ v g)) / 2 := by
    have h1 : 0 ≤ u g ⬝ᵥ (M g *ᵥ u g) := by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (u g)
    have h2 : 0 ≤ v g ⬝ᵥ (M g *ᵥ v g) := by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (v g)
    linarith
  change |u g ⬝ᵥ (M g *ᵥ v g)| ≤ ‖(u g ⬝ᵥ (M g *ᵥ u g) + v g ⬝ᵥ (M g *ᵥ v g)) / 2‖
  rw [Real.norm_of_nonneg hnn]
  exact abs_dotProduct_mulVec_le_half_sum (hM_pos g).posSemidef (u g) (v g)

private lemma integrable_quad_sub_smul {n d : ℕ}
    {M : E n → Matrix (Fin d) (Fin d) ℝ} (hM_cont : Continuous M)
    (hM_pos : ∀ g, (M g).PosDef) {u v : E n → Fin d → ℝ} (c : ℝ)
    (hu_meas : AEStronglyMeasurable u volume) (hv_meas : AEStronglyMeasurable v volume)
    (hu_int : Integrable (fun g ↦ u g ⬝ᵥ (M g *ᵥ u g)) volume)
    (hv_int : Integrable (fun g ↦ v g ⬝ᵥ (M g *ᵥ v g)) volume) :
    Integrable (fun g ↦ (u g - c • v g) ⬝ᵥ (M g *ᵥ (u g - c • v g))) volume := by
  have huv_int := integrable_quad_pair hM_cont hM_pos hu_meas hv_meas hu_int hv_int
  have h_eq : (fun g ↦ (u g - c • v g) ⬝ᵥ (M g *ᵥ (u g - c • v g))) =
      fun g ↦ u g ⬝ᵥ (M g *ᵥ u g) - 2 * c * (u g ⬝ᵥ (M g *ᵥ v g)) +
        c ^ 2 * (v g ⬝ᵥ (M g *ᵥ v g)) := by
    ext g
    have hcomm : v g ⬝ᵥ (M g *ᵥ u g) = u g ⬝ᵥ (M g *ᵥ v g) := by
      simpa using (hM_pos g).isHermitian.star_dotProduct_mulVec_comm (v g) (u g)
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hcomm]
    ring
  rw [h_eq]
  exact (hu_int.sub (huv_int.const_mul _)).add (hv_int.const_mul _)

private lemma integral_sum_dotProduct_mulVec_le_sqrt {n d : ℕ}
    {M : E n → Matrix (Fin d) (Fin d) ℝ} (hM_cont : Continuous M)
    (hM_pos : ∀ g, (M g).PosDef) {u v : Fin n → E n → Fin d → ℝ}
    (hu_meas : ∀ i, AEStronglyMeasurable (u i) volume)
    (hv_meas : ∀ i, AEStronglyMeasurable (v i) volume)
    (hu_int : Integrable (fun g ↦ ∑ i : Fin n, u i g ⬝ᵥ (M g *ᵥ u i g)) volume)
    (hv_int : Integrable (fun g ↦ ∑ i : Fin n, v i g ⬝ᵥ (M g *ᵥ v i g)) volume) :
    ∫ g, ∑ i : Fin n, u i g ⬝ᵥ (M g *ᵥ v i g) ≤
      Real.sqrt (∫ g, ∑ i : Fin n, u i g ⬝ᵥ (M g *ᵥ u i g)) *
        Real.sqrt (∫ g, ∑ i : Fin n, v i g ⬝ᵥ (M g *ᵥ v i g)) := by
  have hu_i : ∀ i, Integrable (fun g ↦ u i g ⬝ᵥ (M g *ᵥ u i g)) volume := fun i ↦ by
    refine hu_int.mono (aestronglyMeasurable_quad_form hM_cont (hu_meas i) (hu_meas i))
      (ae_of_all _ fun g ↦ ?_)
    have hnn : 0 ≤ u i g ⬝ᵥ (M g *ᵥ u i g) := by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (u i g)
    have hsum_nn : 0 ≤ ∑ j : Fin n, u j g ⬝ᵥ (M g *ᵥ u j g) := Finset.sum_nonneg fun j _ ↦ by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (u j g)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hsum_nn]
    exact Finset.single_le_sum (f := fun j ↦ u j g ⬝ᵥ (M g *ᵥ u j g))
      (fun j _ ↦ by simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (u j g))
      (Finset.mem_univ i)
  have hv_i : ∀ i, Integrable (fun g ↦ v i g ⬝ᵥ (M g *ᵥ v i g)) volume := fun i ↦ by
    refine hv_int.mono (aestronglyMeasurable_quad_form hM_cont (hv_meas i) (hv_meas i))
      (ae_of_all _ fun g ↦ ?_)
    have hnn : 0 ≤ v i g ⬝ᵥ (M g *ᵥ v i g) := by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (v i g)
    have hsum_nn : 0 ≤ ∑ j : Fin n, v j g ⬝ᵥ (M g *ᵥ v j g) := Finset.sum_nonneg fun j _ ↦ by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (v j g)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hsum_nn]
    exact Finset.single_le_sum (f := fun j ↦ v j g ⬝ᵥ (M g *ᵥ v j g))
      (fun j _ ↦ by simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (v j g))
      (Finset.mem_univ i)
  have huv_i : ∀ i, Integrable (fun g ↦ u i g ⬝ᵥ (M g *ᵥ v i g)) volume := fun i ↦
    integrable_quad_pair hM_cont hM_pos (hu_meas i) (hv_meas i) (hu_i i) (hv_i i)
  have huv_int : Integrable (fun g ↦ ∑ i : Fin n, u i g ⬝ᵥ (M g *ᵥ v i g)) volume :=
    integrable_finsetSum _ fun i _ ↦ huv_i i
  set P : ℝ := ∫ g, ∑ i : Fin n, u i g ⬝ᵥ (M g *ᵥ u i g)
  set Q : ℝ := ∫ g, ∑ i : Fin n, v i g ⬝ᵥ (M g *ᵥ v i g)
  set R : ℝ := ∫ g, ∑ i : Fin n, u i g ⬝ᵥ (M g *ᵥ v i g)
  have hP_nn : 0 ≤ P := integral_nonneg fun g ↦ Finset.sum_nonneg fun i _ ↦ by
    simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (u i g)
  have hQ_nn : 0 ≤ Q := integral_nonneg fun g ↦ Finset.sum_nonneg fun i _ ↦ by
    simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (v i g)
  have hpoly : ∀ t : ℝ, 0 ≤ t ^ 2 * P + 2 * t * R + Q := fun t ↦ by
    have h_eq : (fun g ↦ ∑ i : Fin n, (t • u i g + v i g) ⬝ᵥ (M g *ᵥ (t • u i g + v i g))) =
        fun g ↦ t ^ 2 * (∑ i : Fin n, u i g ⬝ᵥ (M g *ᵥ u i g)) +
          2 * t * (∑ i : Fin n, u i g ⬝ᵥ (M g *ᵥ v i g)) +
          (∑ i : Fin n, v i g ⬝ᵥ (M g *ᵥ v i g)) := by
      ext g
      have hterm : ∀ i : Fin n, (t • u i g + v i g) ⬝ᵥ (M g *ᵥ (t • u i g + v i g)) =
          t ^ 2 * (u i g ⬝ᵥ (M g *ᵥ u i g)) + 2 * t * (u i g ⬝ᵥ (M g *ᵥ v i g)) +
            v i g ⬝ᵥ (M g *ᵥ v i g) := fun i ↦ by
        have hcomm : v i g ⬝ᵥ (M g *ᵥ u i g) = u i g ⬝ᵥ (M g *ᵥ v i g) := by
          simpa using (hM_pos g).isHermitian.star_dotProduct_mulVec_comm (v i g) (u i g)
        simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hcomm]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h_int_nonneg :
        0 ≤ ∫ g, ∑ i : Fin n, (t • u i g + v i g) ⬝ᵥ (M g *ᵥ (t • u i g + v i g)) :=
      integral_nonneg fun g ↦ Finset.sum_nonneg fun i _ ↦ by
        simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (t • u i g + v i g)
    have h12 : Integrable
        (fun g ↦ t ^ 2 * (∑ i : Fin n, u i g ⬝ᵥ (M g *ᵥ u i g)) +
          2 * t * (∑ i : Fin n, u i g ⬝ᵥ (M g *ᵥ v i g))) volume :=
      (hu_int.const_mul (t ^ 2)).add (huv_int.const_mul (2 * t))
    rw [h_eq, integral_add h12 hv_int,
      integral_add (hu_int.const_mul (t ^ 2)) (huv_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h_int_nonneg
    exact h_int_nonneg
  have hR_sq : R ^ 2 ≤ P * Q := by
    by_cases hP : P = 0
    · by_cases hR : R = 0
      · rw [hP, hR]; norm_num
      · have hbad := hpoly (-(Q + 1) / (2 * R))
        rw [hP, mul_zero, zero_add] at hbad
        have hs : 2 * (-(Q + 1) / (2 * R)) * R = -(Q + 1) := by field_simp
        linarith
    · have hP_pos : 0 < P := lt_of_le_of_ne hP_nn (Ne.symm hP)
      have hbad := hpoly (-R / P)
      have hs : (-R / P) ^ 2 * P + 2 * (-R / P) * R + Q = (P * Q - R ^ 2) / P := by
        field_simp; ring
      rw [hs, div_nonneg_iff] at hbad
      rcases hbad with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  calc R ≤ |R| := le_abs_self R
    _ = Real.sqrt (R ^ 2) := (Real.sqrt_sq_eq_abs R).symm
    _ ≤ Real.sqrt (P * Q) := Real.sqrt_le_sqrt hR_sq
    _ = Real.sqrt P * Real.sqrt Q := Real.sqrt_mul hP_nn Q

private lemma weak_subseq_of_bounded_L2 {n d : ℕ}
    (w : ℕ → Lp (Vec d) 2 (volume : Measure (E n))) {B : ℝ} (hB : ∀ k, ‖w k‖ ≤ B) :
    ∃ (w₀ : Lp (Vec d) 2 (volume : Measure (E n))) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ y : Lp (Vec d) 2 (volume : Measure (E n)),
        Tendsto (fun k ↦ ⟪y, w (σ k)⟫_ℝ) atTop (𝓝 ⟪y, w₀⟫_ℝ) := by
  let H := Lp (Vec d) 2 (volume : Measure (E n))
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : UniformConvexSpace H := MeasureTheory.Lp.uniformConvexSpace (by norm_num) (by simp)
  have hK : IsSeqCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) B) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall
        (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := H)) 0 B)
  obtain ⟨-, ⟨w₀, _, rfl⟩, σ, hσ, hlim⟩ := hK
    (x := fun k ↦ toWeakSpace ℝ H (w k))
    (fun k ↦ Set.mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hB k)))
  refine ⟨w₀, σ, hσ, fun y ↦ ?_⟩
  have hcont : Continuous (fun z : WeakSpace ℝ H ↦ (InnerProductSpace.toDual ℝ H y)
      ((toWeakSpace ℝ H).symm z)) :=
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ H) (InnerProductSpace.toDual ℝ H y)
  have ht := (hcont.continuousAt.tendsto.comp hlim)
  exact ht.congr fun k ↦ by simp [InnerProductSpace.toDual_apply_apply]

private lemma wkp_ball_ibp_testFunction {n d : ℕ} {u : E n → Fin d → ℝ}
    {du : Fin n → E n → Fin d → ℝ}
    (h_wkp : ∀ R : ℝ, 0 < R →
      let Ω : TopologicalSpace.Opens (E n) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      ∀ a : Fin d, ∃ U : TauCeti.Wkp volume Ω 2 2,
        (TauCeti.Wkp.value 2 U =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ u g a) ∧
        ∀ i : Fin n,
          (fun g ↦ ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 U) g, eVec i⟫_ℝ) =ᵐ[
            volume.restrict (Ω : Set _)] fun g ↦ du i g a)
    {R : ℝ} (hR : 0 < R) (a : Fin d) (i : Fin n)
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (E n)), ℝ))
    (hψ_supp : tsupport (ψ : E n → ℝ) ⊆ Metric.ball (0 : E n) R) :
    ∫ g, lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) * u g a =
      -∫ g in Metric.ball (0 : E n) R, (ψ : E n → ℝ) g * du i g a := by
  let Ω : TopologicalSpace.Opens (E n) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  obtain ⟨U, hU_val, hU_grad⟩ := h_wkp R hR a
  let U₁ := TauCeti.Wkp.lowerOrder 1 U
  have hU₁_val : TauCeti.Wkp.value 1 U₁ =ᵐ[volume.restrict (Ω : Set _)] fun g ↦ u g a := by
    simpa only [U₁, TauCeti.Wkp.value_succ 1 U] using hU_val
  let ψΩ : 𝓓(Ω, ℝ) := ⟨(ψ : E n → ℝ), ψ.contDiff, ψ.hasCompactSupport, hψ_supp⟩
  have hibp := ((TauCeti.Wkp.hasWeakFDerivOn_value U₁).hasWeakLineDerivOn
    (eVec i)).integral_lineDeriv_smul_eq_neg_integral_smul ψΩ
  have h1 : (∫ g, lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) * u g a) =
      ∫ g, lineDeriv ℝ (ψΩ : E n → ℝ) g (eVec i) • TauCeti.Wkp.value 1 U₁ g := by
    have hout1 : ∀ g ∉ (Ω : Set (E n)), lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) * u g a = 0 :=
      fun g hg ↦ by
        rw [(ψ.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv,
          fderiv_of_notMem_tsupport ℝ (fun hm ↦ hg (hψ_supp hm)),
          zero_apply, zero_mul]
    have hout2 : ∀ g ∉ (Ω : Set (E n)),
        lineDeriv ℝ (ψΩ : E n → ℝ) g (eVec i) • TauCeti.Wkp.value 1 U₁ g = 0 := fun g hg ↦ by
      rw [(ψΩ.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv,
        fderiv_of_notMem_tsupport ℝ (fun hm ↦ hg (ψΩ.tsupport_subset hm)),
        zero_apply, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout1,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hout2]
    refine integral_congr_ae ?_
    filter_upwards [hU₁_val] with g hg
    change lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) * u g a =
      lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) * TauCeti.Wkp.value 1 U₁ g
    rw [hg]
  have h2 : (∫ g in Metric.ball (0 : E n) R, (ψ : E n → ℝ) g * du i g a) =
      ∫ g, (ψΩ : E n → ℝ) g • ⟪TauCeti.Wkp.iteratedGradient 0 U₁ g, eVec i⟫_ℝ := by
    have hout2 : ∀ g ∉ (Ω : Set (E n)),
        (ψΩ : E n → ℝ) g • ⟪TauCeti.Wkp.iteratedGradient 0 U₁ g, eVec i⟫_ℝ = 0 := fun g hg ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hg (ψΩ.tsupport_subset hm)), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout2]
    refine integral_congr_ae ?_
    filter_upwards [hU_grad i] with g hg
    change (ψ : E n → ℝ) g * du i g a =
      (ψ : E n → ℝ) g * ⟪TauCeti.Wkp.iteratedGradient 0 U₁ g, eVec i⟫_ℝ
    rw [hg]
  rw [h1, h2]
  exact hibp

private lemma ae_eq_const_of_integral_lineDeriv_eq_zero {n d : ℕ}
    {v : E n → Fin d → ℝ}
    (hv_loc : LocallyIntegrable v volume)
    (hv_zero : ∀ (a : Fin d) (i : Fin n) (ψ : 𝓓((⊤ : TopologicalSpace.Opens (E n)), ℝ)),
      ∫ g, lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) * v g a = 0) :
    ∃ c₀ : Fin d → ℝ, v =ᵐ[volume] fun _ ↦ c₀ := by
  have hv_a : ∀ a : Fin d, ∃ c : ℝ, (fun g ↦ v g a) =ᵐ[volume] fun _ ↦ c := by
    intro a
    have hloc_a : LocallyIntegrable (fun g ↦ v g a) volume := by
      rw [locallyIntegrable_iff]
      intro K hK
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a).integrable_comp
        (hv_loc.integrableOn_isCompact hK)
    let T : 𝓓'((⊤ : TopologicalSpace.Opens (E n)), ℝ) :=
      Distribution.ofFun (⊤ : TopologicalSpace.Opens (E n)) (fun g ↦ v g a) volume ⊤
    have hT : ∀ ξ : E n, ∂_{ξ} T = 0 := fun ξ ↦ by
      ext ψ
      have hξ_eq : ξ = ∑ i : Fin n, ξ i • eVec i := by
        ext j
        simp [eVec, Pi.single_apply, Finset.sum_apply]
      simp only [Distribution.lineDerivOp_apply_apply, map_neg, zero_apply, neg_eq_zero]
      dsimp only [T]
      rw [Distribution.ofFun_apply (hloc_a.locallyIntegrableOn _)]
      have h_lin : ∀ g : E n, lineDeriv ℝ (ψ : E n → ℝ) g ξ =
          ∑ i : Fin n, ξ i * lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) := fun g ↦ by
        have hd : DifferentiableAt ℝ (ψ : E n → ℝ) g := ψ.contDiff.differentiable (by simp) g
        conv_lhs => rw [hd.lineDeriv_eq_fderiv, hξ_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, hd.lineDeriv_eq_fderiv]
      have h_mul : (fun g ↦ ((∂_{ξ} ψ : 𝓓((⊤ : TopologicalSpace.Opens (E n)), ℝ)) : E n → ℝ) g •
            v g a) =
          fun g ↦ ∑ i : Fin n, ξ i • (lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) * v g a) := by
        ext g
        rw [TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ),
          TestFunction.lineDerivCLM_apply_of_le le_top, smul_eq_mul]
        rw [h_lin g, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [smul_eq_mul]; ring
      have h_int : ∀ i : Fin n,
          Integrable (fun g ↦ ξ i • (lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) * v g a)) volume :=
        fun i ↦ by
          have h_cont : Continuous (fun g ↦ lineDeriv ℝ (ψ : E n → ℝ) g (eVec i)) :=
            ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun g ↦
              ((ψ.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv).symm
          have h_cpt : HasCompactSupport (fun g ↦ lineDeriv ℝ (ψ : E n → ℝ) g (eVec i)) := by
            rw [show (fun g ↦ lineDeriv ℝ (ψ : E n → ℝ) g (eVec i)) =
                fun g ↦ fderiv ℝ (ψ : E n → ℝ) g (eVec i) from
              funext fun g ↦ (ψ.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv]
            exact (ψ.hasCompactSupport.fderiv ℝ).comp_left
              (g := fun L : E n →L[ℝ] ℝ ↦ L (eVec i)) (by simp)
          exact ((hloc_a.integrable_smul_left_of_hasCompactSupport h_cont h_cpt).smul (ξ i))
      rw [h_mul, integral_finsetSum _ fun i _ ↦ h_int i]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_smul, hv_zero a i ψ, smul_zero]
    obtain ⟨c, hc, -⟩ :=
      Distribution.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero T volume
        isConnected_univ hT
    have hloc_top : LocallyIntegrableOn (fun g ↦ v g a)
        ((⊤ : TopologicalSpace.Opens (E n)) : Set (E n)) volume :=
      hloc_a.locallyIntegrableOn _
    have hinj := Distribution.ofFun_injective hloc_top (locallyIntegrableOn_const c) hc
    refine ⟨c, ?_⟩
    simpa using hinj
  choose c₀ hc₀ using hv_a
  refine ⟨c₀, ?_⟩
  have h_all : ∀ᵐ g ∂volume, ∀ a : Fin d, v g a = c₀ a := ae_all_iff.mpr hc₀
  filter_upwards [h_all] with g hg
  exact funext hg

/-! ### 2. Euclidean Matrix-Weighted Poincaré Inequality for Smooth Compactly Supported Maps -/

/-- Matrix-weighted Poincaré inequality on `EuclideanSpace ℝ (Fin n)` for smooth ($C^\infty$)
compactly supported vector fields `φ` under a uniform matrix Bakry--Émery curvature lower bound
`κ • matrixBlockMetric M g ≤ matrixCurvature M g` (`κ > 0`). -/
theorem matrixWeightedVar_le_of_contDiff_hasCompactSupport_curvature
    {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_diff : ContDiff ℝ ∞ M)
    (hM_pos : ∀ g, (M g).PosDef)
    (hM_int : Integrable M volume)
    {κ : ℝ} (hκ : 0 < κ)
    (hcurv : ∀ g, κ • matrixBlockMetric M g ≤ matrixCurvature M g)
    {φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hφ_diff : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ) :
    matrixWeightedVar M Set.univ φ ≤
      (1 / κ) * ∫ g, ∑ i : Fin n,
        fderiv ℝ φ g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ φ g (EuclideanSpace.single i 1)) := by
  have hM_cont : Continuous M := hM_diff.continuous
  have hS_cont : Continuous (fun g ↦ CFC.sqrt (M g)) := continuous_cfc_sqrt_comp hM_cont hM_pos
  have hS_inv_cont : Continuous (fun g ↦ (CFC.sqrt (M g))⁻¹) :=
    continuous_cfc_sqrt_inv_comp hM_cont hM_pos
  let ftilde : E n → Fin d → ℝ := fun g ↦ φ g - matrixWeightedMean M Set.univ φ
  set V : ℝ := matrixWeightedVar M Set.univ φ
  set Eφ : ℝ := ∫ g, ∑ i : Fin n, fderiv ℝ φ g (eVec i) ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (eVec i))
  have h_quad_cpt : ∀ (ψ : E n → Fin d → ℝ), Continuous ψ → HasCompactSupport ψ →
      Integrable (fun g ↦ ψ g ⬝ᵥ (M g *ᵥ ψ g)) volume := fun ψ hψ_c hψ_s ↦ by
    obtain ⟨K, hK⟩ := hψ_s.isCompact.exists_bound_of_continuousOn hψ_c.continuousOn
    let B : ℝ := max K 0
    refine (hM_int.norm.const_mul ((d : ℝ) ^ 2 * B ^ 2)).mono
      (aestronglyMeasurable_quad_form hM_cont hψ_c.aestronglyMeasurable hψ_c.aestronglyMeasurable)
      (ae_of_all _ fun g ↦ ?_)
    have hbd : ‖ψ g‖ ≤ B := by
      by_cases hg : g ∈ tsupport ψ
      · exact (hK g hg).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hg, norm_zero]; exact le_max_right _ _
    calc ‖ψ g ⬝ᵥ (M g *ᵥ ψ g)‖ ≤ (d : ℝ) ^ 2 * ‖M g‖ * ‖ψ g‖ * ‖ψ g‖ :=
          norm_dotProduct_mulVec_le (M g) (ψ g) (ψ g)
      _ ≤ (d : ℝ) ^ 2 * ‖M g‖ * B * B := by gcongr
      _ = ‖((d : ℝ) ^ 2 * B ^ 2) * ‖M g‖‖ := by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]; ring
  have hφ_quad_int : Integrable (fun g ↦ φ g ⬝ᵥ (M g *ᵥ φ g)) volume :=
    h_quad_cpt φ hφ_diff.continuous hφ_supp
  have hftilde_int : Integrable (fun g ↦ ftilde g ⬝ᵥ (M g *ᵥ ftilde g)) volume := by
    let lm : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A ↦ matrixWeightedMean M Set.univ φ ⬝ᵥ
          (A *ᵥ matrixWeightedMean M Set.univ φ)
        map_add' := fun A B ↦ by rw [add_mulVec, dotProduct_add]
        map_smul' := fun r A ↦ by simp [smul_mulVec, dotProduct_smul] }
    have hconst_int : Integrable
        (fun g ↦ matrixWeightedMean M Set.univ φ ⬝ᵥ (M g *ᵥ matrixWeightedMean M Set.univ φ))
        volume :=
      (⟨lm, lm.continuous_of_finiteDimensional⟩ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ).integrable_comp
        hM_int
    simpa [ftilde, one_smul] using integrable_quad_sub_smul hM_cont hM_pos 1
      hφ_diff.continuous.aestronglyMeasurable aestronglyMeasurable_const hφ_quad_int hconst_int
  have hV_eq : V = ∫ g, ftilde g ⬝ᵥ (M g *ᵥ ftilde g) := by
    simp only [V, matrixWeightedVar_def, setIntegral_univ, ftilde]
  have hdφ_meas : ∀ i : Fin n, AEStronglyMeasurable (fun g ↦ fderiv ℝ φ g (eVec i)) volume :=
    fun i ↦ ((hφ_diff.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hdφ_int : Integrable (fun g ↦ ∑ i : Fin n,
      fderiv ℝ φ g (eVec i) ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (eVec i))) volume := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hc : Continuous (fun g ↦ fderiv ℝ φ g (eVec i) ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (eVec i))) :=
      ((hφ_diff.continuous_fderiv (by simp)).clm_apply continuous_const).dotProduct
        (hM_cont.matrix_mulVec ((hφ_diff.continuous_fderiv (by simp)).clm_apply continuous_const))
    have hfd_cpt : HasCompactSupport (fun g ↦ fderiv ℝ φ g (eVec i)) :=
      (hφ_supp.fderiv ℝ).comp_left (g := fun L : E n →L[ℝ] (Fin d → ℝ) ↦ L (eVec i)) (by simp)
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hfd_cpt.isCompact fun g hg ↦ ?_)
    by_contra hn
    have h0 : fderiv ℝ φ g (eVec i) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun g ↦ fderiv ℝ φ g (eVec i)) hn
    simp [h0] at hg
  -- Step 1: Resolvent sequence for `ε_k = ((k : ℝ) + 1)⁻¹`
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ inv_pos.mpr (by positivity)
  choose u du hu_int hdu_int h_const h_weak h_e1 h_e2 h_wkp using
    fun k ↦ exists_weightedResolvent_wkp_two hM_diff hM_pos hM_int (hε_pos k) hφ_diff hφ_supp
  let hfn : ℕ → E n → Fin d → ℝ := fun k g ↦ ftilde g - ε k • u k g
  let U_k : ℕ → ℝ := fun k ↦ ∫ g, u k g ⬝ᵥ (M g *ᵥ u k g)
  let D_k : ℕ → ℝ := fun k ↦ ∫ g, ∑ i : Fin n, du k i g ⬝ᵥ (M g *ᵥ du k i g)
  let I_k : ℕ → ℝ := fun k ↦ ∫ g, ∑ i : Fin n, du k i g ⬝ᵥ (M g *ᵥ fderiv ℝ φ g (eVec i))
  have h_ball_univ : (⋃ m : ℕ, Metric.ball (0 : E n) ((m : ℝ) + 1)) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right, Set.mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖g‖
    exact ⟨m, by linarith⟩
  have hu_meas : ∀ k, AEStronglyMeasurable (u k) volume := fun k ↦ by
    refine aestronglyMeasurable_fin_fun fun a ↦ ?_
    rw [← Measure.restrict_univ (μ := volume), ← h_ball_univ, aestronglyMeasurable_iUnion_iff]
    intro m
    obtain ⟨U, hU_val, _⟩ := (h_wkp k ((m : ℝ) + 1) (by positivity) a).1
    exact (Lp.aestronglyMeasurable (TauCeti.Wkp.value 2 U)).congr hU_val
  have hdu_meas : ∀ k i, AEStronglyMeasurable (du k i) volume := fun k i ↦ by
    refine aestronglyMeasurable_fin_fun fun a ↦ ?_
    rw [← Measure.restrict_univ (μ := volume), ← h_ball_univ, aestronglyMeasurable_iUnion_iff]
    intro m
    obtain ⟨U, _, hU_grad⟩ := (h_wkp k ((m : ℝ) + 1) (by positivity) a).1
    have hm : AEStronglyMeasurable
        (fun g ↦ ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 U) g, eVec i⟫_ℝ)
        (volume.restrict (Metric.ball (0 : E n) ((m : ℝ) + 1))) :=
      (continuous_id.inner continuous_const).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _)
    exact hm.congr (hU_grad i)
  -- Step 2: Apply Bochner curvature inequality to `(u k, du k, hfn k)` and derive energy bounds
  have hftilde_meas : AEStronglyMeasurable ftilde volume :=
    (hφ_diff.continuous.sub continuous_const).aestronglyMeasurable
  have hh_int : ∀ k, Integrable (fun g ↦ hfn k g ⬝ᵥ (M g *ᵥ hfn k g)) volume := fun k ↦
    integrable_quad_sub_smul hM_cont hM_pos (ε k) hftilde_meas (hu_meas k) hftilde_int (hu_int k)
  have hh_exp : ∀ k, ∫ g, hfn k g ⬝ᵥ (M g *ᵥ hfn k g) =
      V - 2 * ε k * (D_k k + ε k * U_k k) + (ε k) ^ 2 * U_k k := fun k ↦ by
    have h_ft_u := integrable_quad_pair hM_cont hM_pos hftilde_meas (hu_meas k)
      hftilde_int (hu_int k)
    have hexp : (fun g ↦ hfn k g ⬝ᵥ (M g *ᵥ hfn k g)) =
        fun g ↦ ftilde g ⬝ᵥ (M g *ᵥ ftilde g) - 2 * ε k * (ftilde g ⬝ᵥ (M g *ᵥ u k g)) +
          (ε k) ^ 2 * (u k g ⬝ᵥ (M g *ᵥ u k g)) := by
      ext g
      have hc : u k g ⬝ᵥ (M g *ᵥ ftilde g) = ftilde g ⬝ᵥ (M g *ᵥ u k g) := by
        simpa using (hM_pos g).isHermitian.star_dotProduct_mulVec_comm (u k g) (ftilde g)
      simp only [hfn, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hc]
      ring
    have h_lhs : Integrable
        (fun g ↦ ftilde g ⬝ᵥ (M g *ᵥ ftilde g) - 2 * ε k * (ftilde g ⬝ᵥ (M g *ᵥ u k g)))
        volume := hftilde_int.sub (h_ft_u.const_mul (2 * ε k))
    rw [hexp, integral_add h_lhs ((hu_int k).const_mul ((ε k) ^ 2)),
      integral_sub hftilde_int (h_ft_u.const_mul (2 * ε k)), integral_const_mul,
      integral_const_mul, ← hV_eq]
    dsimp only [ftilde, D_k, U_k]
    rw [h_e1 k]
  have hD_le : ∀ k, D_k k ≤ Eφ / κ ^ 2 := fun k ↦ by
    have h_weak_div : ∀ ψ : E n → Fin d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ g, ∑ i : Fin n, du k i g ⬝ᵥ (M g *ᵥ fderiv ℝ ψ g (eVec i)) =
          ∫ g, hfn k g ⬝ᵥ (M g *ᵥ ψ g) := fun ψ hψ_diff hψ_supp ↦ by
      have hψ_quad := h_quad_cpt ψ hψ_diff.continuous hψ_supp
      have h1 := integrable_quad_pair hM_cont hM_pos hftilde_meas
        hψ_diff.continuous.aestronglyMeasurable hftilde_int hψ_quad
      have h2 := integrable_quad_pair hM_cont hM_pos (hu_meas k)
        hψ_diff.continuous.aestronglyMeasurable (hu_int k) hψ_quad
      have h_eq : (fun g ↦ hfn k g ⬝ᵥ (M g *ᵥ ψ g)) =
          fun g ↦ ftilde g ⬝ᵥ (M g *ᵥ ψ g) - ε k * (u k g ⬝ᵥ (M g *ᵥ ψ g)) := by
        ext g; simp [hfn, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [h_eq, integral_sub h1 (h2.const_mul _), integral_const_mul]
      linarith [h_weak k ψ hψ_diff hψ_supp]
    have h_boch := matrixDirichlet_le_of_weakDiv_wkpTwo hM_diff hM_pos hκ hcurv
      (hdu_int k) (hh_int k) h_weak_div (fun R hR a ↦ (h_wkp k R hR a).1)
      (fun R hR a ↦ (h_wkp k R hR a).2)
    have h_sym : ∫ g, ftilde g ⬝ᵥ (M g *ᵥ u k g) = ∫ g, u k g ⬝ᵥ (M g *ᵥ ftilde g) := by
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
      simpa using (hM_pos g).isHermitian.star_dotProduct_mulVec_comm (ftilde g) (u k g)
    have h_e1' : D_k k + ε k * U_k k = ∫ g, ftilde g ⬝ᵥ (M g *ᵥ u k g) := h_e1 k
    have h_e2'' : I_k k + ε k * ∫ g, u k g ⬝ᵥ (M g *ᵥ ftilde g) = V := by
      simpa [V, I_k, matrixWeightedVar_def, setIntegral_univ, ftilde] using h_e2 k
    have h_e2' : V = I_k k + ε k * (D_k k + ε k * U_k k) := by
      rw [← h_e2'', ← h_sym, h_e1']
    have h_hfn_I : ∫ g, hfn k g ⬝ᵥ (M g *ᵥ hfn k g) = I_k k - ε k * D_k k := by
      linarith [hh_exp k]
    have h_cs : I_k k ≤ Real.sqrt (D_k k) * Real.sqrt Eφ :=
      integral_sum_dotProduct_mulVec_le_sqrt hM_cont hM_pos (hdu_meas k) hdφ_meas
        (hdu_int k) hdφ_int
    have hD_nn : 0 ≤ D_k k := integral_nonneg fun g ↦ Finset.sum_nonneg fun i _ ↦ by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (du k i g)
    have hE_nn : 0 ≤ Eφ := integral_nonneg fun g ↦ Finset.sum_nonneg fun i _ ↦ by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (fderiv ℝ φ g (eVec i))
    have hκe_pos : 0 < κ + ε k := add_pos hκ (hε_pos k)
    have h_main : (κ + ε k) * D_k k ≤ Real.sqrt (D_k k) * Real.sqrt Eφ := by linarith
    by_cases hD0 : D_k k = 0
    · rw [hD0]; positivity
    · have hD_pos : 0 < D_k k := lt_of_le_of_ne hD_nn (Ne.symm hD0)
      have h_sq : ((κ + ε k) * D_k k) ^ 2 ≤ (Real.sqrt (D_k k) * Real.sqrt Eφ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hκe_pos.le hD_nn) h_main 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hD_nn, Real.sq_sqrt hE_nn] at h_sq
      have h_div : (κ + ε k) ^ 2 * D_k k ≤ Eφ := by nlinarith
      calc D_k k ≤ Eφ / (κ + ε k) ^ 2 := (le_div_iff₀ (pow_pos hκe_pos 2)).mpr (by linarith)
        _ ≤ Eφ / κ ^ 2 :=
            div_le_div_of_nonneg_left hE_nn (pow_pos hκ 2)
              (pow_le_pow_left₀ hκ.le (by linarith [hε_pos k]) 2)
  have hI_le : ∀ k, I_k k ≤ Eφ / κ := fun k ↦ by
    have hE_nn : 0 ≤ Eφ := integral_nonneg fun g ↦ Finset.sum_nonneg fun i _ ↦ by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (fderiv ℝ φ g (eVec i))
    have h_cs := integral_sum_dotProduct_mulVec_le_sqrt hM_cont hM_pos (hdu_meas k) hdφ_meas
      (hdu_int k) hdφ_int
    calc I_k k ≤ Real.sqrt (D_k k) * Real.sqrt Eφ := h_cs
      _ ≤ Real.sqrt (Eφ / κ ^ 2) * Real.sqrt Eφ := by gcongr; exact hD_le k
      _ = (Real.sqrt Eφ / κ) * Real.sqrt Eφ := by
          rw [Real.sqrt_div hE_nn, Real.sqrt_sq hκ.le]
      _ = Eφ / κ := by
          rw [div_mul_eq_mul_div, Real.mul_self_sqrt hE_nn]
  have hU_bound : ∀ k, (ε k) ^ 2 * U_k k ≤ V := fun k ↦ by
    have hh_nn : 0 ≤ ∫ g, hfn k g ⬝ᵥ (M g *ᵥ hfn k g) :=
      integral_nonneg fun g ↦ by simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg _
    have hD_nn : 0 ≤ D_k k := integral_nonneg fun g ↦ Finset.sum_nonneg fun i _ ↦ by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (du k i g)
    nlinarith [hh_exp k, hε_pos k]
  -- Step 3: Weak compactness in `H₀ := Lp (Vec d) 2 volume`
  let w_raw : ℕ → E n → Vec d := fun k g ↦ WithLp.toLp 2 (ε k • (CFC.sqrt (M g) *ᵥ u k g))
  have hw_meas : ∀ k, AEStronglyMeasurable (w_raw k) volume := fun k ↦ by
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_aestronglyMeasurable ?_)
    refine (aestronglyMeasurable_fin_fun fun a ↦ ?_).const_smul (ε k)
    simp_rw [Matrix.mulVec, dotProduct]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
      ((continuous_apply b).comp ((continuous_apply a).comp hS_cont)).aestronglyMeasurable.mul
        ((continuous_apply b).comp_aestronglyMeasurable (hu_meas k))
  have hw_norm_sq : ∀ k g, ‖w_raw k g‖ ^ 2 = (ε k) ^ 2 * (u k g ⬝ᵥ (M g *ᵥ u k g)) := fun k g ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ a : Fin d, (w_raw k g).ofLp a ^ 2
        = (ε k) ^ 2 * ((CFC.sqrt (M g) *ᵥ u k g) ⬝ᵥ (CFC.sqrt (M g) *ᵥ u k g)) := by
          simp only [w_raw, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          change (ε k * (CFC.sqrt (M g) *ᵥ u k g) a) ^ 2 = _
          ring
      _ = (ε k) ^ 2 * (u k g ⬝ᵥ (M g *ᵥ u k g)) := by
          rw [sqrt_mulVec_dotProduct (hM_pos g).posSemidef]
  have hw_memLp : ∀ k, MemLp (w_raw k) 2 volume := fun k ↦
    (memLp_two_iff_integrable_sq_norm (hw_meas k)).mpr <| by
      simp_rw [hw_norm_sq k]
      exact (hu_int k).const_mul _
  let w : ℕ → Lp (Vec d) 2 (volume : Measure (E n)) := fun k ↦ (hw_memLp k).toLp (w_raw k)
  have hw_bound : ∀ k, ‖w k‖ ≤ Real.sqrt V := fun k ↦ by
    have h_sq : ‖w k‖ ^ 2 = (ε k) ^ 2 * U_k k := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      calc ∫ g, ⟪w k g, w k g⟫_ℝ
          = ∫ g, ‖w_raw k g‖ ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [(hw_memLp k).coeFn_toLp] with g hg
            rw [hg, real_inner_self_eq_norm_sq]
        _ = ∫ g, (ε k) ^ 2 * (u k g ⬝ᵥ (M g *ᵥ u k g)) := by simp_rw [hw_norm_sq k]
        _ = (ε k) ^ 2 * U_k k := integral_const_mul _ _
    exact Real.le_sqrt_of_sq_le (h_sq.trans_le (hU_bound k))
  obtain ⟨w₀, σ, hσ, hw_tendsto⟩ := weak_subseq_of_bounded_L2 w hw_bound
  -- Step 4: Identify the weak limit `w₀ = 0` via distributional constancy and `Z_M > 0`
  let v : E n → Fin d → ℝ := fun g ↦ (CFC.sqrt (M g))⁻¹ *ᵥ (w₀ g).ofLp
  have hv_loc : LocallyIntegrable v volume := by
    have hw₀_ofLp : MemLp (fun g ↦ (w₀ g).ofLp) 2 volume := by
      have hmeas : AEStronglyMeasurable (fun g ↦ (w₀ g).ofLp) volume :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable w₀)
      refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
      refine ((Lp.memLp w₀).norm.integrable_sq).mono' (hmeas.norm.pow 2) (ae_of_all _ fun g ↦ ?_)
      have hle : ‖(w₀ g).ofLp‖ ≤ ‖w₀ g‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a ↦ PiLp.norm_apply_le (w₀ g) a
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [locallyIntegrable_iff]
    intro K hK_cpt
    obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn hS_inv_cont.continuousOn
    have hv_meas : AEStronglyMeasurable v volume := aestronglyMeasurable_fin_fun fun a ↦ by
      simp_rw [v, Matrix.mulVec, dotProduct]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
        ((continuous_apply b).comp ((continuous_apply a).comp hS_inv_cont)).aestronglyMeasurable.mul
          ((continuous_apply b).comp_aestronglyMeasurable hw₀_ofLp.aestronglyMeasurable)
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK_cpt.measure_lt_top]⟩
    refine (((hw₀_ofLp.restrict K).integrable one_le_two).norm.const_mul
      ((d : ℝ) * max B 0)).mono hv_meas.restrict ?_
    filter_upwards [ae_restrict_mem hK_cpt.measurableSet] with g hg
    have hnorm : ‖v g‖ ≤ (d : ℝ) * max B 0 * ‖(w₀ g).ofLp‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a ↦ ?_
      calc ‖v g a‖ = |∑ b : Fin d, (CFC.sqrt (M g))⁻¹ a b * (w₀ g).ofLp b| := rfl
        _ ≤ ∑ b : Fin d, |(CFC.sqrt (M g))⁻¹ a b * (w₀ g).ofLp b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b : Fin d, max B 0 * ‖(w₀ g).ofLp‖ := Finset.sum_le_sum fun b _ ↦ by
            rw [abs_mul, ← Real.norm_eq_abs ((w₀ g).ofLp b)]
            exact mul_le_mul ((Matrix.norm_apply_le_l2_opNorm _ a b).trans
              ((hB g hg).trans (le_max_left _ _))) (norm_le_pi_norm (w₀ g).ofLp b)
              (abs_nonneg _) (by positivity)
        _ = (d : ℝ) * max B 0 * ‖(w₀ g).ofLp‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    simpa [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)),
      abs_of_nonneg (le_max_right B 0)] using hnorm
  have hS_inv_herm : ∀ g, ((CFC.sqrt (M g))⁻¹).IsHermitian := fun g ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv,
      (sqrt_isHermitian (hM_pos g).posSemidef).eq]
  have hv_zero : ∀ (a : Fin d) (i : Fin n) (ψ : 𝓓((⊤ : TopologicalSpace.Opens (E n)), ℝ)),
      ∫ g, lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) * v g a = 0 := fun a i ψ ↦ by
    obtain ⟨R, hR_pos, hψ_supp⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_ball_lt 0 0
    let y_raw : E n → Vec d := fun g ↦
      WithLp.toLp 2 (lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) •
        ((CFC.sqrt (M g))⁻¹ *ᵥ Pi.single a (1 : ℝ)))
    have hy_cont : Continuous y_raw := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp ?_
      have hld : Continuous (fun g ↦ lineDeriv ℝ (ψ : E n → ℝ) g (eVec i)) :=
        ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun g ↦
          ((ψ.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv).symm
      exact hld.smul (hS_inv_cont.matrix_mulVec continuous_const)
    have hy_supp : HasCompactSupport y_raw :=
      HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact fun g hg ↦ by
        by_contra hn
        have hfd : fderiv ℝ (ψ : E n → ℝ) g = 0 := fderiv_of_notMem_tsupport ℝ hn
        have h0 : lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) = 0 := by
          rw [(ψ.contDiff.differentiable (by simp) g).lineDeriv_eq_fderiv, hfd, zero_apply]
        simp [y_raw, h0] at hg
    let y_ψ : Lp (Vec d) 2 (volume : Measure (E n)) :=
      (hy_cont.memLp_of_hasCompactSupport hy_supp).toLp y_raw
    have hy_w₀ : ⟪y_ψ, w₀⟫_ℝ = ∫ g, lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) * v g a := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hy_cont.memLp_of_hasCompactSupport hy_supp).coeFn_toLp] with g hg
      rw [hg, PiLp.inner_apply]
      calc ∑ b : Fin d, (w₀ g).ofLp b * (y_raw g).ofLp b
          = (w₀ g).ofLp ⬝ᵥ (y_raw g).ofLp := rfl
        _ = lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) *
              ((w₀ g).ofLp ⬝ᵥ ((CFC.sqrt (M g))⁻¹ *ᵥ Pi.single a (1 : ℝ))) := by
            simp [y_raw, dotProduct_smul, smul_eq_mul]
        _ = lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) * v g a := by
            congr 1
            have hcomm : (w₀ g).ofLp ⬝ᵥ ((CFC.sqrt (M g))⁻¹ *ᵥ Pi.single a (1 : ℝ)) =
                (Pi.single a (1 : ℝ)) ⬝ᵥ ((CFC.sqrt (M g))⁻¹ *ᵥ (w₀ g).ofLp) := by
              simpa using (hS_inv_herm g).star_dotProduct_mulVec_comm (w₀ g).ofLp
                (Pi.single a (1 : ℝ))
            rw [hcomm, dotProduct_comm]
            simp [v, dotProduct, Pi.single_apply]
    have hy_wk : ∀ k, ⟪y_ψ, w (σ k)⟫_ℝ =
        -ε (σ k) * ∫ g in Metric.ball (0 : E n) R, (ψ : E n → ℝ) g * du (σ k) i g a := fun k ↦ by
      have h_ibp := wkp_ball_ibp_testFunction (fun R hR a ↦ (h_wkp (σ k) R hR a).1)
        hR_pos a i ψ hψ_supp
      have h_inn : ⟪y_ψ, w (σ k)⟫_ℝ =
          ε (σ k) * ∫ g, lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) * u (σ k) g a := by
        rw [L2.inner_def, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [(hy_cont.memLp_of_hasCompactSupport hy_supp).coeFn_toLp,
          (hw_memLp (σ k)).coeFn_toLp] with g hg1 hg2
        rw [hg1, hg2, PiLp.inner_apply]
        calc ∑ b : Fin d, (w_raw (σ k) g).ofLp b * (y_raw g).ofLp b
            = (w_raw (σ k) g).ofLp ⬝ᵥ (y_raw g).ofLp := rfl
          _ = ε (σ k) * lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) *
                ((CFC.sqrt (M g) *ᵥ u (σ k) g) ⬝ᵥ ((CFC.sqrt (M g))⁻¹ *ᵥ Pi.single a (1 : ℝ))) := by
              simp [w_raw, y_raw, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
          _ = ε (σ k) * (lineDeriv ℝ (ψ : E n → ℝ) g (eVec i) * u (σ k) g a) := by
              have hc : (CFC.sqrt (M g) *ᵥ u (σ k) g) ⬝ᵥ
                    ((CFC.sqrt (M g))⁻¹ *ᵥ Pi.single a (1 : ℝ)) = u (σ k) g a := by
                have h1 : (CFC.sqrt (M g) *ᵥ u (σ k) g) ⬝ᵥ
                      ((CFC.sqrt (M g))⁻¹ *ᵥ Pi.single a (1 : ℝ)) =
                    ((CFC.sqrt (M g))⁻¹ *ᵥ Pi.single a (1 : ℝ)) ⬝ᵥ
                      (CFC.sqrt (M g) *ᵥ u (σ k) g) := dotProduct_comm _ _
                have h2 := (sqrt_isHermitian (hM_pos g).posSemidef).star_dotProduct_mulVec_comm
                  ((CFC.sqrt (M g))⁻¹ *ᵥ Pi.single a (1 : ℝ)) (u (σ k) g)
                simp only [star_trivial] at h2
                rw [h1, h2, mulVec_mulVec, Matrix.mul_nonsing_inv _ (hM_pos g).isUnit_det_sqrt,
                  one_mulVec, dotProduct_comm]
                simp
              rw [hc]; ring
      rw [h_inn, h_ibp]
      ring
    obtain ⟨Bψ0, hBψ0⟩ := ψ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      ψ.continuous.continuousOn
    let Bψ : ℝ := max Bψ0 0
    obtain ⟨BS0, hBS0⟩ := (isCompact_closedBall (0 : E n) R).exists_bound_of_continuousOn
      hS_inv_cont.continuousOn
    let BS : ℝ := max BS0 0
    let C_bd : ℝ := Bψ * (d : ℝ) * BS *
      Real.sqrt (volume.real (Metric.ball (0 : E n) R)) * Real.sqrt (Eφ / κ ^ 2)
    have h_abs_bd : ∀ k, |⟪y_ψ, w (σ k)⟫_ℝ| ≤ ε (σ k) * C_bd := fun k ↦ by
      rw [hy_wk k, abs_mul, abs_neg, abs_of_pos (hε_pos (σ k))]
      refine mul_le_mul_of_nonneg_left ?_ (hε_pos (σ k)).le
      have h_int_abs : |∫ g in Metric.ball (0 : E n) R, (ψ : E n → ℝ) g * du (σ k) i g a| ≤
          ∫ g in Metric.ball (0 : E n) R, |(ψ : E n → ℝ) g * du (σ k) i g a| :=
        abs_integral_le_integral_abs
      have h_pw : ∀ g ∈ Metric.ball (0 : E n) R,
          |(ψ : E n → ℝ) g * du (σ k) i g a| ≤
            (Bψ * (d : ℝ) * BS) *
              Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)) := fun g hg ↦ by
        have hψ_bd : |(ψ : E n → ℝ) g| ≤ Bψ := by
          by_cases hgt : g ∈ tsupport (ψ : E n → ℝ)
          · exact (hBψ0 g hgt).trans (le_max_left _ _)
          · rw [image_eq_zero_of_notMem_tsupport hgt, abs_zero]; exact le_max_right _ _
        have hS_bd : ‖(CFC.sqrt (M g))⁻¹‖ ≤ BS :=
          (hBS0 g (Metric.ball_subset_closedBall hg)).trans (le_max_left _ _)
        have hdu_bd : |du (σ k) i g a| ≤
            (d : ℝ) * BS * Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)) := by
          have hid : du (σ k) i g = (CFC.sqrt (M g))⁻¹ *ᵥ (CFC.sqrt (M g) *ᵥ du (σ k) i g) := by
            rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (hM_pos g).isUnit_det_sqrt, one_mulVec]
          have hnorm_S : ‖CFC.sqrt (M g) *ᵥ du (σ k) i g‖ ≤
              Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)) := by
            refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun b ↦ ?_
            rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
            refine Real.sqrt_le_sqrt ?_
            calc ((CFC.sqrt (M g) *ᵥ du (σ k) i g) b) ^ 2
                ≤ ∑ c : Fin d, ((CFC.sqrt (M g) *ᵥ du (σ k) i g) c) ^ 2 :=
                  Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
              _ = (CFC.sqrt (M g) *ᵥ du (σ k) i g) ⬝ᵥ (CFC.sqrt (M g) *ᵥ du (σ k) i g) := by
                  simp [dotProduct, pow_two]
              _ = du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g) :=
                  sqrt_mulVec_dotProduct (hM_pos g).posSemidef _ _
          have ha_le : |du (σ k) i g a| ≤
              (d : ℝ) * BS * ‖CFC.sqrt (M g) *ᵥ du (σ k) i g‖ := by
            conv_lhs => rw [hid]
            calc |∑ b : Fin d, (CFC.sqrt (M g))⁻¹ a b * (CFC.sqrt (M g) *ᵥ du (σ k) i g) b|
                ≤ ∑ b : Fin d, |(CFC.sqrt (M g))⁻¹ a b * (CFC.sqrt (M g) *ᵥ du (σ k) i g) b| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _b : Fin d, BS * ‖CFC.sqrt (M g) *ᵥ du (σ k) i g‖ :=
                  Finset.sum_le_sum fun b _ ↦ by
                    rw [abs_mul, ← Real.norm_eq_abs ((CFC.sqrt (M g) *ᵥ du (σ k) i g) b)]
                    exact mul_le_mul ((Matrix.norm_apply_le_l2_opNorm _ a b).trans hS_bd)
                      (norm_le_pi_norm (CFC.sqrt (M g) *ᵥ du (σ k) i g) b)
                      (abs_nonneg _) (by positivity)
              _ = (d : ℝ) * BS * ‖CFC.sqrt (M g) *ᵥ du (σ k) i g‖ := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  ring
          exact ha_le.trans (mul_le_mul_of_nonneg_left hnorm_S (by positivity))
        rw [abs_mul]
        calc |(ψ : E n → ℝ) g| * |du (σ k) i g a|
            ≤ Bψ * ((d : ℝ) * BS * Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g))) :=
              mul_le_mul hψ_bd hdu_bd (abs_nonneg _) (by positivity)
          _ = (Bψ * (d : ℝ) * BS) * Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)) := by ring
      have h_i_int : Integrable (fun g ↦ du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)) volume := by
        refine (hdu_int (σ k)).mono
          (aestronglyMeasurable_quad_form hM_cont (hdu_meas (σ k) i) (hdu_meas (σ k) i))
          (ae_of_all _ fun g ↦ ?_)
        have h1 : 0 ≤ du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g) := by
          simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg _
        have h2 : 0 ≤ ∑ j : Fin n, du (σ k) j g ⬝ᵥ (M g *ᵥ du (σ k) j g) :=
          Finset.sum_nonneg fun j _ ↦ by
            simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg _
        rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
        exact Finset.single_le_sum
          (f := fun j ↦ du (σ k) j g ⬝ᵥ (M g *ᵥ du (σ k) j g))
          (fun j _ ↦ by
            simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (du (σ k) j g))
          (Finset.mem_univ i)
      have h_memLp_sqrt : MemLp
          (fun g ↦ Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)))
          2 (volume.restrict (Metric.ball (0 : E n) R)) := by
        have hm : AEStronglyMeasurable
            (fun g ↦ Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)))
            (volume.restrict (Metric.ball (0 : E n) R)) :=
          (Real.continuous_sqrt.comp_aestronglyMeasurable h_i_int.aestronglyMeasurable).restrict
        refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
        have hsq_eq : (fun g ↦ ‖Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g))‖ ^ 2) =
            fun g ↦ du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g) := by
          ext g
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt
            (by simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg _)]
        rw [hsq_eq]
        exact h_i_int.integrableOn
      have h_fin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E n) R)) :=
        ⟨by simp [measure_ball_lt_top]⟩
      have h_one_memLp : MemLp (fun _ : E n ↦ (1 : ℝ)) 2
          (volume.restrict (Metric.ball (0 : E n) R)) := memLp_const 1
      let f₁ := h_one_memLp.toLp (fun _ : E n ↦ (1 : ℝ))
      let f₂ := h_memLp_sqrt.toLp (fun g ↦ Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)))
      have h_cs_ball :
          ∫ g in Metric.ball (0 : E n) R, Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)) ≤
            Real.sqrt (volume.real (Metric.ball (0 : E n) R)) * Real.sqrt (Eφ / κ ^ 2) := by
        have h_inn_eq : ⟪f₁, f₂⟫_ℝ =
            ∫ g in Metric.ball (0 : E n) R, Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)) := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [h_one_memLp.coeFn_toLp, h_memLp_sqrt.coeFn_toLp] with g hg1 hg2
          rw [hg1, hg2, RCLike.inner_apply, conj_trivial, mul_one]
        have hf1_norm : ‖f₁‖ = Real.sqrt (volume.real (Metric.ball (0 : E n) R)) := by
          rw [← Real.sqrt_sq (norm_nonneg f₁), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1
          calc ∫ g in Metric.ball (0 : E n) R, ⟪f₁ g, f₁ g⟫_ℝ
              = ∫ _g in Metric.ball (0 : E n) R, (1 : ℝ) := by
                refine integral_congr_ae ?_
                filter_upwards [h_one_memLp.coeFn_toLp] with g hg
                rw [hg, real_inner_self_eq_norm_sq]
                norm_num
            _ = volume.real (Metric.ball (0 : E n) R) := by simp
        have hf2_norm : ‖f₂‖ ≤ Real.sqrt (Eφ / κ ^ 2) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have h_sq_eq : ∫ g in Metric.ball (0 : E n) R, ⟪f₂ g, f₂ g⟫_ℝ =
              ∫ g in Metric.ball (0 : E n) R, du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g) := by
            refine integral_congr_ae ?_
            filter_upwards [h_memLp_sqrt.coeFn_toLp] with g hg
            rw [hg, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              Real.sq_sqrt (by simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg _)]
          rw [h_sq_eq]
          calc ∫ g in Metric.ball (0 : E n) R, du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)
              ≤ ∫ g, du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g) :=
                setIntegral_le_integral h_i_int (ae_of_all _ fun g ↦ by
                  simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg _)
            _ ≤ D_k (σ k) := integral_mono h_i_int (hdu_int (σ k)) fun g ↦
                Finset.single_le_sum
                  (f := fun j ↦ du (σ k) j g ⬝ᵥ (M g *ᵥ du (σ k) j g))
                  (fun j _ ↦ by
                    simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (du (σ k) j g))
                  (Finset.mem_univ i)
            _ ≤ Eφ / κ ^ 2 := hD_le (σ k)
        calc ∫ g in Metric.ball (0 : E n) R, Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g))
            = ⟪f₁, f₂⟫_ℝ := h_inn_eq.symm
          _ ≤ ‖f₁‖ * ‖f₂‖ := real_inner_le_norm f₁ f₂
          _ ≤ Real.sqrt (volume.real (Metric.ball (0 : E n) R)) * Real.sqrt (Eφ / κ ^ 2) := by
              rw [hf1_norm]
              exact mul_le_mul_of_nonneg_left hf2_norm (Real.sqrt_nonneg _)
      have h_int_pw : ∫ g in Metric.ball (0 : E n) R, |(ψ : E n → ℝ) g * du (σ k) i g a| ≤
          ∫ g in Metric.ball (0 : E n) R,
            (Bψ * (d : ℝ) * BS) * Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)) := by
        refine integral_mono_ae ?_ (h_memLp_sqrt.integrable one_le_two |>.const_mul _) ?_
        · have hm : AEStronglyMeasurable (fun g ↦ (ψ : E n → ℝ) g * du (σ k) i g a)
              (volume.restrict (Metric.ball (0 : E n) R)) :=
            (ψ.continuous.aestronglyMeasurable.mul
              ((continuous_apply a).comp_aestronglyMeasurable (hdu_meas (σ k) i))).restrict
          exact (h_memLp_sqrt.integrable one_le_two |>.const_mul (Bψ * (d : ℝ) * BS)).mono
            hm.norm (ae_restrict_of_forall_mem measurableSet_ball fun g hg ↦ by
              rw [Real.norm_of_nonneg (abs_nonneg _),
                Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
              exact h_pw g hg)
        · exact ae_restrict_of_forall_mem measurableSet_ball h_pw
      calc |∫ g in Metric.ball (0 : E n) R, (ψ : E n → ℝ) g * du (σ k) i g a|
          ≤ ∫ g in Metric.ball (0 : E n) R, |(ψ : E n → ℝ) g * du (σ k) i g a| := h_int_abs
        _ ≤ ∫ g in Metric.ball (0 : E n) R,
              (Bψ * (d : ℝ) * BS) * Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)) := h_int_pw
        _ = (Bψ * (d : ℝ) * BS) *
              ∫ g in Metric.ball (0 : E n) R,
                Real.sqrt (du (σ k) i g ⬝ᵥ (M g *ᵥ du (σ k) i g)) := integral_const_mul _ _
        _ ≤ (Bψ * (d : ℝ) * BS) *
              (Real.sqrt (volume.real (Metric.ball (0 : E n) R)) * Real.sqrt (Eφ / κ ^ 2)) :=
            mul_le_mul_of_nonneg_left h_cs_ball (by positivity)
        _ = C_bd := by dsimp [C_bd]; ring
    have hε_lim : Tendsto (fun k ↦ ε (σ k) * C_bd) atTop (𝓝 0) := by
      have ht : Tendsto (fun k ↦ ε (σ k)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hσ.tendsto_atTop).congr
          fun k ↦ by simp [ε, one_div]
      simpa using ht.mul_const C_bd
    have h_zero : Tendsto (fun k ↦ ⟪y_ψ, w (σ k)⟫_ℝ) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_lim
          (fun _ ↦ norm_nonneg _) h_abs_bd
    rw [← hy_w₀]
    exact tendsto_nhds_unique (hw_tendsto y_ψ) h_zero
  obtain ⟨c₀, hv_eq⟩ := ae_eq_const_of_integral_lineDeriv_eq_zero hv_loc hv_zero
  -- Test against `y_c₀ := M^{1/2} c₀` to deduce `c₀ = 0`, hence `v =ᵐ 0`
  have hc₀_zero : c₀ = 0 := by
    let yc_raw : E n → Vec d := fun g ↦ WithLp.toLp 2 (CFC.sqrt (M g) *ᵥ c₀)
    have hyc_meas : AEStronglyMeasurable yc_raw volume :=
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
        (hS_cont.matrix_mulVec continuous_const)).aestronglyMeasurable
    have hyc_sq : Integrable (fun g ↦ ‖yc_raw g‖ ^ 2) volume := by
      have h_eq : (fun g ↦ ‖yc_raw g‖ ^ 2) = fun g ↦ c₀ ⬝ᵥ (M g *ᵥ c₀) := by
        ext g
        rw [EuclideanSpace.real_norm_sq_eq]
        simp_rw [pow_two]
        exact sqrt_mulVec_dotProduct (hM_pos g).posSemidef c₀ c₀
      rw [h_eq]
      let lm : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun A ↦ c₀ ⬝ᵥ (A *ᵥ c₀)
          map_add' := fun A B ↦ by rw [add_mulVec, dotProduct_add]
          map_smul' := fun r A ↦ by simp [smul_mulVec, dotProduct_smul] }
      exact (⟨lm, lm.continuous_of_finiteDimensional⟩ :
        Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ).integrable_comp hM_int
    have hyc_mem : MemLp yc_raw 2 volume := (memLp_two_iff_integrable_sq_norm hyc_meas).mpr hyc_sq
    let yc := hyc_mem.toLp yc_raw
    have hyc_wk : ∀ k, ⟪yc, w (σ k)⟫_ℝ = 0 := fun k ↦ by
      rw [L2.inner_def]
      have h_eq : ∫ g, ⟪yc g, w (σ k) g⟫_ℝ = ε (σ k) * ∫ g, u (σ k) g ⬝ᵥ (M g *ᵥ c₀) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hyc_mem.coeFn_toLp, (hw_memLp (σ k)).coeFn_toLp] with g hg1 hg2
        rw [hg1, hg2, PiLp.inner_apply]
        calc ∑ a : Fin d, (w_raw (σ k) g).ofLp a * (yc_raw g).ofLp a
            = (ε (σ k) • (CFC.sqrt (M g) *ᵥ u (σ k) g)) ⬝ᵥ (CFC.sqrt (M g) *ᵥ c₀) := rfl
          _ = ε (σ k) * (u (σ k) g ⬝ᵥ (M g *ᵥ c₀)) := by
              rw [smul_dotProduct, smul_eq_mul, sqrt_mulVec_dotProduct (hM_pos g).posSemidef]
      rw [h_eq, h_const (σ k) c₀, mul_zero]
    have hyc_w₀ : ⟪yc, w₀⟫_ℝ = c₀ ⬝ᵥ (matrixWeightTotal M Set.univ *ᵥ c₀) := by
      rw [L2.inner_def]
      have h_int_eq : ∫ g, ⟪yc g, w₀ g⟫_ℝ = ∫ g, c₀ ⬝ᵥ (M g *ᵥ c₀) := by
        refine integral_congr_ae ?_
        filter_upwards [hyc_mem.coeFn_toLp, hv_eq] with g hg1 hg2
        rw [hg1, PiLp.inner_apply]
        have hw₀_eq : (w₀ g).ofLp = CFC.sqrt (M g) *ᵥ v g := by
          simp [v, mulVec_mulVec, Matrix.mul_nonsing_inv _ (hM_pos g).isUnit_det_sqrt]
        calc ∑ a : Fin d, (w₀ g).ofLp a * (yc_raw g).ofLp a
            = (CFC.sqrt (M g) *ᵥ v g) ⬝ᵥ (CFC.sqrt (M g) *ᵥ c₀) := by rw [hw₀_eq]; rfl
          _ = v g ⬝ᵥ (M g *ᵥ c₀) := sqrt_mulVec_dotProduct (hM_pos g).posSemidef _ _
          _ = c₀ ⬝ᵥ (M g *ᵥ c₀) := by rw [hg2]
      rw [h_int_eq]
      let lm : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun A ↦ c₀ ⬝ᵥ (A *ᵥ c₀)
          map_add' := fun A B ↦ by rw [add_mulVec, dotProduct_add]
          map_smul' := fun r A ↦ by simp [smul_mulVec, dotProduct_smul] }
      have hcomm := (⟨lm, lm.continuous_of_finiteDimensional⟩ :
        Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ).integral_comp_comm hM_int
      simpa [lm, matrixWeightTotal_def, setIntegral_univ] using hcomm
    have h_zero : ⟪yc, w₀⟫_ℝ = 0 :=
      tendsto_nhds_unique (hw_tendsto yc) (by simp_rw [hyc_wk]; exact tendsto_const_nhds)
    rw [hyc_w₀] at h_zero
    have hZ_pos : (matrixWeightTotal M Set.univ).PosDef :=
      posDef_matrixWeightTotal M Set.univ ⟨0, Set.mem_univ 0⟩ isOpen_univ
        hM_cont.continuousOn hM_int.integrableOn (fun g _ ↦ hM_pos g)
    by_contra hne
    have hpos := hZ_pos.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hpos
    linarith
  have hv_zero_ae : v =ᵐ[volume] 0 := by
    filter_upwards [hv_eq] with g hg
    rw [hg, hc₀_zero]; rfl
  -- Step 5: Test weak convergence against `M^{1/2} ftilde` and pass to the limit
  let yf_raw : E n → Vec d := fun g ↦ WithLp.toLp 2 (CFC.sqrt (M g) *ᵥ ftilde g)
  have hyf_meas : AEStronglyMeasurable yf_raw volume := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_aestronglyMeasurable ?_
    exact aestronglyMeasurable_fin_fun fun a ↦ by
      simp_rw [Matrix.mulVec, dotProduct]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
        ((continuous_apply b).comp ((continuous_apply a).comp hS_cont)).aestronglyMeasurable.mul
          ((continuous_apply b).comp_aestronglyMeasurable hftilde_meas)
  have hyf_sq : Integrable (fun g ↦ ‖yf_raw g‖ ^ 2) volume := by
    have h_eq : (fun g ↦ ‖yf_raw g‖ ^ 2) = fun g ↦ ftilde g ⬝ᵥ (M g *ᵥ ftilde g) := by
      ext g
      rw [EuclideanSpace.real_norm_sq_eq]
      simp_rw [pow_two]
      exact sqrt_mulVec_dotProduct (hM_pos g).posSemidef _ _
    rw [h_eq]; exact hftilde_int
  have hyf_mem : MemLp yf_raw 2 volume := (memLp_two_iff_integrable_sq_norm hyf_meas).mpr hyf_sq
  let yf := hyf_mem.toLp yf_raw
  have hyf_w₀ : ⟪yf, w₀⟫_ℝ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hyf_mem.coeFn_toLp, hv_zero_ae] with g hg1 hg2
    rw [hg1, PiLp.inner_apply]
    have hw₀_eq : (w₀ g).ofLp = CFC.sqrt (M g) *ᵥ v g := by
      simp [v, mulVec_mulVec, Matrix.mul_nonsing_inv _ (hM_pos g).isUnit_det_sqrt]
    calc ∑ a : Fin d, (w₀ g).ofLp a * (yf_raw g).ofLp a
        = (CFC.sqrt (M g) *ᵥ v g) ⬝ᵥ (CFC.sqrt (M g) *ᵥ ftilde g) := by rw [hw₀_eq]; rfl
      _ = v g ⬝ᵥ (M g *ᵥ ftilde g) := sqrt_mulVec_dotProduct (hM_pos g).posSemidef _ _
      _ = 0 := by simp [hg2]
  have hyf_wk : ∀ k, ⟪yf, w (σ k)⟫_ℝ = ε (σ k) * ∫ g, u (σ k) g ⬝ᵥ (M g *ᵥ ftilde g) := fun k ↦ by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hyf_mem.coeFn_toLp, (hw_memLp (σ k)).coeFn_toLp] with g hg1 hg2
    rw [hg1, hg2, PiLp.inner_apply]
    calc ∑ a : Fin d, (w_raw (σ k) g).ofLp a * (yf_raw g).ofLp a
        = (ε (σ k) • (CFC.sqrt (M g) *ᵥ u (σ k) g)) ⬝ᵥ (CFC.sqrt (M g) *ᵥ ftilde g) := rfl
      _ = ε (σ k) * (u (σ k) g ⬝ᵥ (M g *ᵥ ftilde g)) := by
          rw [smul_dotProduct, smul_eq_mul, sqrt_mulVec_dotProduct (hM_pos g).posSemidef]
  have h_cross_lim :
      Tendsto (fun k ↦ ε (σ k) * ∫ g, u (σ k) g ⬝ᵥ (M g *ᵥ ftilde g)) atTop (𝓝 0) := by
    simpa [hyf_wk, hyf_w₀] using hw_tendsto yf
  have h_rhs_lim : Tendsto (fun k ↦ Eφ / κ + ε (σ k) * ∫ g, u (σ k) g ⬝ᵥ (M g *ᵥ ftilde g))
      atTop (𝓝 (Eφ / κ)) := by
    simpa using tendsto_const_nhds.add h_cross_lim
  have h_le_k : ∀ k, V ≤ Eφ / κ + ε (σ k) * ∫ g, u (σ k) g ⬝ᵥ (M g *ᵥ ftilde g) := fun k ↦ by
    have hk := h_e2 (σ k)
    rw [← hV_eq] at hk
    linarith [hI_le (σ k)]
  have h_final : V ≤ Eφ / κ := ge_of_tendsto h_rhs_lim (Eventually.of_forall h_le_k)
  simpa [V, Eφ, div_eq_inv_mul] using h_final

end PaperLib.ProbabilityTheory
