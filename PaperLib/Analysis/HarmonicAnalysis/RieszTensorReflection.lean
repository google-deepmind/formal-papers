/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.RieszTransformLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Analysis.Interpolation.HilbertRieszThorinLp
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Riesz Tensor Operator and Riesz Reflection on $L^p$ Spaces

For $d \ge 2$ and $1 < p < \infty$, let $R_k$ ($k \in \mathrm{Fin}\, d$) denote the $k$-th
coordinate Riesz transform on $\mathbb{R}^d$. This module constructs and analyzes the vector-valued
and matrix-valued **Riesz tensor operators** $\mathcal{R} \otimes \mathcal{R}$ and the **Riesz
reflection operator** $\mathbf{T} = \mathbf{I} + 2(\mathcal{R} \otimes \mathcal{R})$ on
$L^p(\mathbb{R}^d)$:

* `MeasureTheory.rieszTensorVectorLp` and `MeasureTheory.rieszTensorVectorComplexLp`, acting
  coordinatewise by $((\mathcal{R} \otimes \mathcal{R}) F)_i = \sum_j R_i R_j F_j$ on
  $L^p(\mathbb{R}^d, \mathbb{R}^d)$ and $L^p(\mathbb{R}^d, \mathbb{C}^d)$;
* `MeasureTheory.rieszTensorMatrixLp`, acting entrywise by
  $((\mathcal{R} \otimes \mathcal{R})_{M_d} F)_{i, l} = \sum_j R_i R_j F_{j, l}$ on
  $L^p(\mathbb{R}^d, \mathbb{R}^{d \times d})$ equipped with the Frobenius norm;
* `MeasureTheory.rieszReflectionLp` and `MeasureTheory.rieszReflectionComplexLp`, the real and
  complex Riesz reflections $\mathbf{T} = \mathbf{I} + 2(\mathcal{R} \otimes \mathcal{R})$.

We prove under standard Lean axioms that:
* $(\mathcal{R} \otimes \mathcal{R})^2 = -(\mathcal{R} \otimes \mathcal{R})$ and
  $\mathbf{T}^2 = \mathbf{I}$ for every $1 < p < \infty$;
* $\mathbf{T}$ is an $L^2$-isometry with operator norm $1$ on both real and complex $L^2$;
* $\|\mathbf{T}\|_{L^p(\mathbb{R}^d, \mathbb{R}^d)} \le
  \|\mathbf{T}_{\mathbb{C}}\|_{L^p(\mathbb{R}^d, \mathbb{C}^d)}$;
* $\mathcal{R} \otimes \mathcal{R}$ and $\mathbf{T}$ are $L^p$--$L^{p'}$ symmetric, and
  $\|\mathbf{T}\|_{L^p \to L^p} = \|\mathbf{T}\|_{L^{p'} \to L^{p'}}$ for Hölder conjugate
  $p, p' \in (1, \infty)$;
* $\|\mathbf{T}_{\mathbb{C}}\|_{L^p}$ satisfies Riesz--Thorin log-convexity in $1 / p$.

We also state the sharp matrix Riesz tensor bound predicate
`MeasureTheory.RieszTensorMatrixSharpBound` and the Iwaniec--Sbordone conjecture
`MeasureTheory.IwaniecSbordoneConjecture91` as canonical `Prop` definitions.

## References

* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace

namespace MeasureTheory

/-! ### Private coordinate helpers -/

private theorem neZero_of_two_le {d : ℕ} (hd : 2 ≤ d) : NeZero d :=
  ⟨by omega⟩

private theorem nontrivial_euclideanSpace {d : ℕ} (hd : 2 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  have : NeZero d := neZero_of_two_le hd
  infer_instance

private theorem euclideanSpace_single_apply {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    [DecidableEq ι] (i j : ι) (c : 𝕜) :
    EuclideanSpace.single i c j = if j = i then c else 0 := by
  simp [EuclideanSpace.single]

private theorem euclideanSpace_sum_apply {𝕜 : Type*} [RCLike 𝕜] {ι α : Type*}
    (s : Finset α) (f : α → EuclideanSpace 𝕜 ι) (j : ι) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, (f a) j := by
  change (∑ a ∈ s, f a).ofLp j = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

/-- Continuous linear injection of the $i$-th coordinate into `EuclideanSpace 𝕜 ι`. -/
private def singleCLM (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    𝕜 →L[𝕜] EuclideanSpace 𝕜 ι :=
  (ContinuousLinearMap.id 𝕜 𝕜).smulRight (EuclideanSpace.single i (1 : 𝕜))

private theorem singleCLM_apply (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (c : 𝕜) :
    singleCLM 𝕜 i c = EuclideanSpace.single i c := by
  ext j
  change (c • EuclideanSpace.single i (1 : 𝕜)) j = EuclideanSpace.single i c j
  simp

private theorem proj_comp_singleCLM (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i j : ι) :
    (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).comp (singleCLM 𝕜 j) =
      if i = j then ContinuousLinearMap.id 𝕜 𝕜 else 0 := by
  ext
  rw [ContinuousLinearMap.comp_apply, singleCLM_apply]
  change EuclideanSpace.single j (1 : 𝕜) i = _
  rw [euclideanSpace_single_apply]
  split_ifs <;> simp

private theorem coeFn_compLpL {α E₁ E₂ 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E₁ →L[𝕜] E₂) (f : Lp E₁ p μ) :
    (T.compLpL p μ f : α → E₂) =ᵐ[μ] fun x ↦ T (f x) :=
  T.coeFn_compLp f

private theorem coeFn_compLpL_proj {α 𝕜 ι : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (i : ι) (F : Lp (EuclideanSpace 𝕜 ι) p μ) :
    ((EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).compLpL p μ F : α → 𝕜) =ᵐ[μ]
      fun x ↦ F x i :=
  coeFn_compLpL p (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜) F

/-- Real-to-complex isometric embedding on $\mathbb{R}^d \to \mathbb{C}^d$. -/
private def ofRealVecCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  ∑ i : Fin d,
    ((singleCLM ℂ i).restrictScalars ℝ).comp
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))

private theorem ofRealVecCLM_apply (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ofRealVecCLM d v i = (v i : ℂ) := by
  rw [ofRealVecCLM, sum_apply, euclideanSpace_sum_apply]
  rw [Finset.sum_eq_single i]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Complex.ofRealCLM_apply]
    change (singleCLM ℂ i (v i : ℂ)) i = (v i : ℂ)
    rw [singleCLM_apply, euclideanSpace_single_apply]
    simp
  · intro j _ hji
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Complex.ofRealCLM_apply]
    change (singleCLM ℂ j (v j : ℂ)) i = 0
    rw [singleCLM_apply, euclideanSpace_single_apply]
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem norm_ofRealVecCLM (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖ofRealVecCLM d v‖ = ‖v‖ := by
  have hsq : ‖ofRealVecCLM d v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofRealVecCLM_apply, Complex.norm_real]
  nlinarith [norm_nonneg (ofRealVecCLM d v), norm_nonneg v]

private theorem norm_compLpL_ofRealVecCLM (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖(ofRealVecCLM d).compLpL p volume F‖ = ‖F‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine (eLpNorm_congr_ae (coeFn_compLpL p (ofRealVecCLM d) F)).trans ?_
  exact eLpNorm_congr_norm_ae
    ((ofRealVecCLM d).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F))
    (Lp.aestronglyMeasurable F)
    (ae_of_all volume fun x ↦ norm_ofRealVecCLM d (F x))

private theorem compLpL_ofRealVecCLM_injective (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective
      ((ofRealVecCLM d).compLpL p (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  intro F G hFG
  apply Lp.ext
  have h1 := coeFn_compLpL p (ofRealVecCLM d) F
  have h2 := coeFn_compLpL p (ofRealVecCLM d) G
  have h3 : ((ofRealVecCLM d).compLpL p volume F :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) =ᵐ[volume]
      (ofRealVecCLM d).compLpL p volume G :=
    Filter.EventuallyEq.of_eq (congrArg (fun u : Lp _ p volume ↦ (u : _ → _)) hFG)
  filter_upwards [h1, h2, h3] with x hx₁ hx₂ hx₃
  ext i
  have hi := congrArg (fun w : EuclideanSpace ℂ (Fin d) ↦ w i) (hx₁.symm.trans (hx₃.trans hx₂))
  rw [ofRealVecCLM_apply, ofRealVecCLM_apply] at hi
  exact Complex.ofReal_injective hi

private theorem proj_compLpL_ofRealVecCLM (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) :
    (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume
      ((ofRealVecCLM d).compLpL p volume F) =
      Complex.ofRealCLM.compLpL p volume
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL p volume F) := by
  apply Lp.ext
  filter_upwards [coeFn_compLpL_proj p i ((ofRealVecCLM d).compLpL p volume F),
    coeFn_compLpL p (ofRealVecCLM d) F,
    coeFn_compLpL p Complex.ofRealCLM
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL p volume F),
    coeFn_compLpL_proj p i F] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, Complex.ofRealCLM_apply, ofRealVecCLM_apply]

private theorem compLpL_comp {α E₁ E₂ E₃ 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E₂ →L[𝕜] E₃) (S : E₁ →L[𝕜] E₂) :
    (T.compLpL p μ).comp (S.compLpL p μ) = (T.comp S).compLpL p μ := by
  ext1 f
  apply Lp.ext
  filter_upwards [coeFn_compLpL p T (S.compLpL p μ f), coeFn_compLpL p S f,
    coeFn_compLpL p (T.comp S) f] with x h₁ h₂ h₃
  rw [ContinuousLinearMap.comp_apply, h₁, h₂, h₃, ContinuousLinearMap.comp_apply]

private theorem compLpL_id {α E 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ContinuousLinearMap.id 𝕜 E).compLpL p μ = ContinuousLinearMap.id 𝕜 (Lp E p μ) := by
  ext1 f
  apply Lp.ext
  exact coeFn_compLpL p (ContinuousLinearMap.id 𝕜 E) f

private theorem compLpL_zero {α E₁ E₂ 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (0 : E₁ →L[𝕜] E₂).compLpL p μ = 0 := by
  ext1 f
  apply Lp.ext
  filter_upwards [coeFn_compLpL p (0 : E₁ →L[𝕜] E₂) f, Lp.coeFn_zero E₂ p μ] with x h₁ h₂
  rw [h₁, zero_apply, zero_apply, h₂, Pi.zero_apply]

private theorem compLpL_proj_toLp {α 𝕜 ι : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (F : Lp (EuclideanSpace 𝕜 ι) 2 μ) (hF : MemLp (F : α → EuclideanSpace 𝕜 ι) p μ) (i : ι) :
    (((EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).comp_memLp' hF).ae_eq
      (coeFn_compLpL 2 (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜) F).symm).toLp
      ((EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).compLpL 2 μ F) =
      (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).compLpL p μ (hF.toLp F) := by
  apply Lp.ext
  have hmem : MemLp (((EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).compLpL 2 μ F :
      α → 𝕜)) p μ :=
    ((EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).comp_memLp' hF).ae_eq
      (coeFn_compLpL 2 (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜) F).symm
  filter_upwards [hmem.coeFn_toLp, coeFn_compLpL_proj 2 i F,
    coeFn_compLpL_proj p i (hF.toLp F), hF.coeFn_toLp] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

/-! ### Vector and matrix Riesz tensor operators -/

/-- The real vector **Riesz tensor operator** $\mathcal{R} \otimes \mathcal{R}$ on
$L^p(\mathbb{R}^d, \mathbb{R}^d)$ for $d \ge 2$ and $1 < p < \infty$, acting coordinatewise by
$((\mathcal{R} \otimes \mathcal{R}) F)_i = \sum_{j = 1}^d R_i R_j F_j$. -/
def rieszTensorVectorLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  ∑ i : Fin d, ∑ j : Fin d,
    ((singleCLM ℝ i).compLpL p volume).comp
      ((rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) p hp hp_top).comp
        ((rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) p hp hp_top).comp
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL p volume)))

/-- Coordinatewise almost-everywhere representation of `rieszTensorVectorLp`. -/
theorem rieszTensorVectorLp_coord_ae (d : ℕ) [NeZero d] (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) :
    (fun x ↦ (rieszTensorVectorLp d hd p hp hp_top F x) i) =ᵐ[volume]
      fun x ↦ ∑ j : Fin d,
        rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
          (rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
            ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL p volume F)) x := by
  let g : Fin d → Fin d →
      Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun a b ↦ (singleCLM ℝ a).compLpL p volume
      (rieszTransformRealLp (EuclideanSpace.single a (1 : ℝ)) p hp hp_top
        (rieszTransformRealLp (EuclideanSpace.single b (1 : ℝ)) p hp hp_top
          ((EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL p volume F)))
  have hdef : rieszTensorVectorLp d hd p hp hp_top F = ∑ a : Fin d, ∑ b : Fin d, g a b := by
    simp only [rieszTensorVectorLp, sum_apply, ContinuousLinearMap.comp_apply, g]
  have hsum1 : ((∑ a : Fin d, ∑ b : Fin d, g a b :
      Lp (EuclideanSpace ℝ (Fin d)) p volume) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      fun x ↦ ∑ a : Fin d, (∑ b : Fin d, g a b : Lp _ p volume) x :=
    Lp.coeFn_fun_finsetSum Finset.univ fun a ↦ ∑ b : Fin d, g a b
  have hsum2 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ a : Fin d, ((∑ b : Fin d, g a b : Lp _ p volume) x) = ∑ b : Fin d, (g a b) x :=
    ae_all_iff.2 fun a ↦ Lp.coeFn_fun_finsetSum Finset.univ fun b ↦ g a b
  have hsingle : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ a b : Fin d, (g a b) x = EuclideanSpace.single a
        (rieszTransformRealLp (EuclideanSpace.single a (1 : ℝ)) p hp hp_top
          (rieszTransformRealLp (EuclideanSpace.single b (1 : ℝ)) p hp hp_top
            ((EuclideanSpace.proj b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL p volume F)) x) :=
    ae_all_iff.2 fun a ↦ ae_all_iff.2 fun b ↦ by
      filter_upwards [coeFn_compLpL p (singleCLM ℝ a) _] with x hx
      rw [hx, singleCLM_apply]
  rw [hdef]
  filter_upwards [hsum1, hsum2, hsingle] with x h₁ h₂ h₃
  rw [h₁, euclideanSpace_sum_apply]
  simp_rw [h₂, euclideanSpace_sum_apply, h₃, euclideanSpace_single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hai
    simp [Ne.symm hai]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The complex vector **Riesz tensor operator** $(\mathcal{R} \otimes \mathcal{R})_{\mathbb{C}}$
on $L^p(\mathbb{R}^d, \mathbb{C}^d)$ for $d \ge 2$ and $1 < p < \infty$, acting coordinatewise by
$((\mathcal{R} \otimes \mathcal{R})_{\mathbb{C}} F)_i = \sum_{j = 1}^d R_i R_j F_j$. -/
def rieszTensorVectorComplexLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  ∑ i : Fin d, ∑ j : Fin d,
    ((singleCLM ℂ i).compLpL p volume).comp
      ((rieszTransformLp ℂ (EuclideanSpace.single i (1 : ℝ)) p hp hp_top).comp
        ((rieszTransformLp ℂ (EuclideanSpace.single j (1 : ℝ)) p hp hp_top).comp
          ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume)))

/-- Coordinatewise almost-everywhere representation of `rieszTensorVectorComplexLp`. -/
theorem rieszTensorVectorComplexLp_coord_ae (d : ℕ) [NeZero d] (hd : 2 ≤ d) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (F : Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) :
    (fun x ↦ (rieszTensorVectorComplexLp d hd p hp hp_top F x) i) =ᵐ[volume]
      fun x ↦ ∑ j : Fin d,
        rieszTransformLp ℂ (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
          (rieszTransformLp ℂ (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
            ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume F)) x := by
  let g : Fin d → Fin d →
      Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun a b ↦ (singleCLM ℂ a).compLpL p volume
      (rieszTransformLp ℂ (EuclideanSpace.single a (1 : ℝ)) p hp hp_top
        (rieszTransformLp ℂ (EuclideanSpace.single b (1 : ℝ)) p hp hp_top
          ((EuclideanSpace.proj b : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume F)))
  have hdef : rieszTensorVectorComplexLp d hd p hp hp_top F = ∑ a : Fin d, ∑ b : Fin d, g a b := by
    simp only [rieszTensorVectorComplexLp, sum_apply, ContinuousLinearMap.comp_apply, g]
  have hsum1 : ((∑ a : Fin d, ∑ b : Fin d, g a b :
      Lp (EuclideanSpace ℂ (Fin d)) p volume) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) =ᵐ[volume]
      fun x ↦ ∑ a : Fin d, (∑ b : Fin d, g a b : Lp _ p volume) x :=
    Lp.coeFn_fun_finsetSum Finset.univ fun a ↦ ∑ b : Fin d, g a b
  have hsum2 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ a : Fin d, ((∑ b : Fin d, g a b : Lp _ p volume) x) = ∑ b : Fin d, (g a b) x :=
    ae_all_iff.2 fun a ↦ Lp.coeFn_fun_finsetSum Finset.univ fun b ↦ g a b
  have hsingle : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ a b : Fin d, (g a b) x = EuclideanSpace.single a
        (rieszTransformLp ℂ (EuclideanSpace.single a (1 : ℝ)) p hp hp_top
          (rieszTransformLp ℂ (EuclideanSpace.single b (1 : ℝ)) p hp hp_top
            ((EuclideanSpace.proj b : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume F)) x) :=
    ae_all_iff.2 fun a ↦ ae_all_iff.2 fun b ↦ by
      filter_upwards [coeFn_compLpL p (singleCLM ℂ a) _] with x hx
      rw [hx, singleCLM_apply]
  rw [hdef]
  filter_upwards [hsum1, hsum2, hsingle] with x h₁ h₂ h₃
  rw [h₁, euclideanSpace_sum_apply]
  simp_rw [h₂, euclideanSpace_sum_apply, h₃, euclideanSpace_single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hai
    simp [Ne.symm hai]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The real-to-complex vector embedding intertwines `rieszTensorVectorLp` and
`rieszTensorVectorComplexLp`. -/
private theorem compLpL_ofRealVecCLM_rieszTensorVectorLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (ofRealVecCLM d).compLpL p volume (rieszTensorVectorLp d hd p hp hp_top F) =
      rieszTensorVectorComplexLp d hd p hp hp_top ((ofRealVecCLM d).compLpL p volume F) := by
  have : NeZero d := neZero_of_two_le hd
  apply Lp.ext
  have hcoord : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d,
        ((ofRealVecCLM d).compLpL p volume (rieszTensorVectorLp d hd p hp hp_top F) x) i =
        (rieszTensorVectorComplexLp d hd p hp hp_top ((ofRealVecCLM d).compLpL p volume F) x) i :=
    ae_all_iff.2 fun i ↦ by
      have hterm : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
          ∀ j : Fin d,
            ((rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
              (rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
                ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL p volume F))
              x : ℝ) : ℂ) =
            rieszTransformLp ℂ (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
              (rieszTransformLp ℂ (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
                ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume
                  ((ofRealVecCLM d).compLpL p volume F))) x :=
        ae_all_iff.2 fun j ↦ by
          have h1 := ofReal_rieszTransformRealLp_ae (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
            (rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
              ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL p volume F))
          rw [compLpL_ofReal_rieszTransformRealLp, ← proj_compLpL_ofRealVecCLM] at h1
          exact h1
      filter_upwards [coeFn_compLpL p (ofRealVecCLM d) (rieszTensorVectorLp d hd p hp hp_top F),
        rieszTensorVectorLp_coord_ae d hd p hp hp_top F i,
        rieszTensorVectorComplexLp_coord_ae d hd p hp hp_top
          ((ofRealVecCLM d).compLpL p volume F) i,
        hterm] with x h₁ h₂ h₃ h₄
      rw [h₁, ofRealVecCLM_apply, h₂, Complex.ofReal_sum, h₃]
      exact Finset.sum_congr rfl fun j _ ↦ h₄ j
  filter_upwards [hcoord] with x hx
  ext i
  exact hx i

/-- On $L^2 \cap L^p$, `rieszTensorVectorComplexLp` agrees almost everywhere with the $L^2$
complex vector Riesz tensor operator. -/
theorem rieszTensorVectorComplexLp_apply_of_memLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (F : Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hF : MemLp F p volume) :
    (rieszTensorVectorComplexLp d hd p hp hp_top (hF.toLp F) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) =ᵐ[volume]
      rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F := by
  have : NeZero d := neZero_of_two_le hd
  have hcoord : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d,
        (rieszTensorVectorComplexLp d hd p hp hp_top (hF.toLp F) x) i =
        (rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F x) i :=
    ae_all_iff.2 fun i ↦ by
      have hterm : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
          ∀ j : Fin d,
            rieszTransformLp ℂ (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
              (rieszTransformLp ℂ (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
                ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume
                  (hF.toLp F))) x =
            rieszTransformLp ℂ (EuclideanSpace.single i (1 : ℝ)) 2 (by norm_num)
              ENNReal.ofNat_ne_top
              (rieszTransformLp ℂ (EuclideanSpace.single j (1 : ℝ)) 2 (by norm_num)
                ENNReal.ofNat_ne_top
                ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL 2 volume F))
              x :=
        ae_all_iff.2 fun j ↦ by
          set Fj2 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
            (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL 2 volume F
          have hFj : MemLp (Fj2 : EuclideanSpace ℝ (Fin d) → ℂ) p volume :=
            ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).comp_memLp' hF).ae_eq
              (coeFn_compLpL 2 (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ) F).symm
          have hRj : (rieszTransformLp ℂ (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
              (hFj.toLp Fj2) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
              TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) Fj2 :=
            rieszTransformLp_apply_of_memLp (EuclideanSpace.single j (1 : ℝ)) p hp hp_top Fj2 hFj
          have hRj_mem : MemLp (TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) Fj2 :
              EuclideanSpace ℝ (Fin d) → ℂ) p volume :=
            (Lp.memLp _).ae_eq hRj
          have hRj_eq : hRj_mem.toLp
              (TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) Fj2) =
              rieszTransformLp ℂ (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
                ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL p volume
                  (hF.toLp F)) := by
            rw [← compLpL_proj_toLp F hF j]
            exact Lp.ext (hRj_mem.coeFn_toLp.trans hRj.symm)
          have hRi := rieszTransformLp_apply_of_memLp (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
            (TauCeti.rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) Fj2) hRj_mem
          rw [hRj_eq] at hRi
          simp only [rieszTransformLp_two]
          exact hRi
      filter_upwards [rieszTensorVectorComplexLp_coord_ae d hd p hp hp_top (hF.toLp F) i,
        rieszTensorVectorComplexLp_coord_ae d hd 2 (by norm_num) ENNReal.ofNat_ne_top F i,
        hterm] with x h₁ h₂ h₃
      rw [h₁, h₂]
      exact Finset.sum_congr rfl fun j _ ↦ h₃ j
  filter_upwards [hcoord] with x hx
  ext i
  exact hx i

/-- On $L^2 \cap L^p$, `rieszTensorVectorLp` agrees almost everywhere with the $L^2$ real vector
Riesz tensor operator. -/
theorem rieszTensorVectorLp_apply_of_memLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hF : MemLp F p volume) :
    (rieszTensorVectorLp d hd p hp hp_top (hF.toLp F) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      rieszTensorVectorLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F := by
  set Fc2 : Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (ofRealVecCLM d).compLpL 2 volume F
  have hFc : MemLp (Fc2 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) p volume :=
    ((ofRealVecCLM d).comp_memLp' hF).ae_eq (coeFn_compLpL 2 (ofRealVecCLM d) F).symm
  have hFc_eq : hFc.toLp Fc2 = (ofRealVecCLM d).compLpL p volume (hF.toLp F) := by
    apply Lp.ext
    filter_upwards [hFc.coeFn_toLp, coeFn_compLpL 2 (ofRealVecCLM d) F, hF.coeFn_toLp,
      coeFn_compLpL p (ofRealVecCLM d) (hF.toLp F)] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, ← h₃, h₄]
  have hC := rieszTensorVectorComplexLp_apply_of_memLp d hd p hp hp_top Fc2 hFc
  rw [hFc_eq, ← compLpL_ofRealVecCLM_rieszTensorVectorLp,
    ← compLpL_ofRealVecCLM_rieszTensorVectorLp] at hC
  filter_upwards [coeFn_compLpL p (ofRealVecCLM d)
      (rieszTensorVectorLp d hd p hp hp_top (hF.toLp F)),
    coeFn_compLpL 2 (ofRealVecCLM d)
      (rieszTensorVectorLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F), hC]
    with x h₁ h₂ h₃
  ext i
  have hi := congrArg (fun w : EuclideanSpace ℂ (Fin d) ↦ w i) (h₁.symm.trans (h₃.trans h₂))
  rw [ofRealVecCLM_apply, ofRealVecCLM_apply] at hi
  exact Complex.ofReal_injective hi

/-- The matrix **Riesz tensor operator** $(\mathcal{R} \otimes \mathcal{R})_{M_d}$ on
$L^p(\mathbb{R}^d, \mathbb{R}^{d \times d})$ (with the Frobenius norm on `Fin d × Fin d`), acting
entrywise by $((\mathcal{R} \otimes \mathcal{R})_{M_d} F)_{i, l} = \sum_{j = 1}^d R_i R_j F_{j, l}$.
-/
def rieszTensorMatrixLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    Lp (EuclideanSpace ℝ (Fin d × Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d × Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d,
    ((singleCLM ℝ (i, l)).compLpL p volume).comp
      ((rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) p hp hp_top).comp
        ((rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) p hp hp_top).comp
          ((EuclideanSpace.proj (j, l) :
            EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume)))

/-- Entrywise almost-everywhere representation of `rieszTensorMatrixLp`. -/
theorem rieszTensorMatrixLp_coord_ae (d : ℕ) [NeZero d] (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (F : Lp (EuclideanSpace ℝ (Fin d × Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (i l : Fin d) :
    (fun x ↦ (rieszTensorMatrixLp d hd p hp hp_top F x) (i, l)) =ᵐ[volume]
      fun x ↦ ∑ j : Fin d,
        rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
          (rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
            ((EuclideanSpace.proj (j, l) :
              EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume F)) x := by
  let g : Fin d → Fin d → Fin d →
      Lp (EuclideanSpace ℝ (Fin d × Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun c a b ↦ (singleCLM ℝ (a, c)).compLpL p volume
      (rieszTransformRealLp (EuclideanSpace.single a (1 : ℝ)) p hp hp_top
        (rieszTransformRealLp (EuclideanSpace.single b (1 : ℝ)) p hp hp_top
          ((EuclideanSpace.proj (b, c) :
            EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume F)))
  have hdef : rieszTensorMatrixLp d hd p hp hp_top F =
      ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d, g c a b := by
    simp only [rieszTensorMatrixLp, sum_apply, ContinuousLinearMap.comp_apply, g]
  have hsum1 : ((∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d, g c a b :
      Lp (EuclideanSpace ℝ (Fin d × Fin d)) p volume) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) =ᵐ[volume]
      fun x ↦ ∑ c : Fin d, (∑ a : Fin d, ∑ b : Fin d, g c a b : Lp _ p volume) x :=
    Lp.coeFn_fun_finsetSum Finset.univ fun c ↦ ∑ a : Fin d, ∑ b : Fin d, g c a b
  have hsum2 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ c : Fin d, ((∑ a : Fin d, ∑ b : Fin d, g c a b : Lp _ p volume) x) =
        ∑ a : Fin d, (∑ b : Fin d, g c a b : Lp _ p volume) x :=
    ae_all_iff.2 fun c ↦ Lp.coeFn_fun_finsetSum Finset.univ fun a ↦ ∑ b : Fin d, g c a b
  have hsum3 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ c a : Fin d, ((∑ b : Fin d, g c a b : Lp _ p volume) x) = ∑ b : Fin d, (g c a b) x :=
    ae_all_iff.2 fun c ↦ ae_all_iff.2 fun a ↦ Lp.coeFn_fun_finsetSum Finset.univ fun b ↦ g c a b
  have hsingle : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ c a b : Fin d, (g c a b) x = EuclideanSpace.single (a, c)
        (rieszTransformRealLp (EuclideanSpace.single a (1 : ℝ)) p hp hp_top
          (rieszTransformRealLp (EuclideanSpace.single b (1 : ℝ)) p hp hp_top
            ((EuclideanSpace.proj (b, c) :
              EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume F)) x) :=
    ae_all_iff.2 fun c ↦ ae_all_iff.2 fun a ↦ ae_all_iff.2 fun b ↦ by
      filter_upwards [coeFn_compLpL p (singleCLM ℝ (a, c)) _] with x hx
      rw [hx, singleCLM_apply]
  rw [hdef]
  filter_upwards [hsum1, hsum2, hsum3, hsingle] with x h₁ h₂ h₃ h₄
  rw [h₁, euclideanSpace_sum_apply]
  simp_rw [h₂, euclideanSpace_sum_apply, h₃, euclideanSpace_sum_apply, h₄,
    euclideanSpace_single_apply]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai
      simp [Ne.symm hai]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro c _ hcl
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Ne.symm hcl]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-! ### The Riesz reflection operators -/

/-- The real **Riesz reflection operator** $\mathbf{T} = \mathbf{I} + 2(\mathcal{R} \otimes
\mathcal{R})$ on $L^p(\mathbb{R}^d, \mathbb{R}^d)$ for $d \ge 2$ and $1 < p < \infty$. -/
def rieszReflectionLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ContinuousLinearMap.id ℝ _ + (2 : ℝ) • rieszTensorVectorLp d hd p hp hp_top

/-- Definitional expansion of `rieszReflectionLp`. -/
theorem rieszReflectionLp_def (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    rieszReflectionLp d hd p hp hp_top =
      ContinuousLinearMap.id ℝ _ + (2 : ℝ) • rieszTensorVectorLp d hd p hp hp_top := by
  rfl

/-- The complex **Riesz reflection operator** $\mathbf{T}_{\mathbb{C}} = \mathbf{I} + 2(\mathcal{R}
\otimes \mathcal{R})_{\mathbb{C}}$ on $L^p(\mathbb{R}^d, \mathbb{C}^d)$ for $d \ge 2$ and
$1 < p < \infty$. -/
def rieszReflectionComplexLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ContinuousLinearMap.id ℂ _ + (2 : ℂ) • rieszTensorVectorComplexLp d hd p hp hp_top

/-- Definitional expansion of `rieszReflectionComplexLp`. -/
theorem rieszReflectionComplexLp_def (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    rieszReflectionComplexLp d hd p hp hp_top =
      ContinuousLinearMap.id ℂ _ + (2 : ℂ) • rieszTensorVectorComplexLp d hd p hp hp_top := by
  rfl

/-- The real-to-complex vector embedding intertwines `rieszReflectionLp` and
`rieszReflectionComplexLp`. -/
private theorem compLpL_ofRealVecCLM_rieszReflectionLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (ofRealVecCLM d).compLpL p volume (rieszReflectionLp d hd p hp hp_top F) =
      rieszReflectionComplexLp d hd p hp hp_top ((ofRealVecCLM d).compLpL p volume F) := by
  rw [rieszReflectionLp_def, rieszReflectionComplexLp_def]
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply, map_add, map_smul,
    compLpL_ofRealVecCLM_rieszTensorVectorLp]
  rw [two_smul ℝ, two_smul ℂ]

/-- On $L^2 \cap L^p$, `rieszReflectionComplexLp` agrees almost everywhere with the $L^2$ complex
Riesz reflection operator. -/
theorem rieszReflectionComplexLp_apply_of_memLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (F : Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hF : MemLp F p volume) :
    (rieszReflectionComplexLp d hd p hp hp_top (hF.toLp F) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) =ᵐ[volume]
      rieszReflectionComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F := by
  rw [rieszReflectionComplexLp_def, rieszReflectionComplexLp_def]
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply]
  filter_upwards [Lp.coeFn_add (hF.toLp F)
      ((2 : ℂ) • rieszTensorVectorComplexLp d hd p hp hp_top (hF.toLp F)),
    Lp.coeFn_add F
      ((2 : ℂ) • rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F),
    Lp.coeFn_smul (2 : ℂ) (rieszTensorVectorComplexLp d hd p hp hp_top (hF.toLp F)),
    Lp.coeFn_smul (2 : ℂ)
      (rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F),
    hF.coeFn_toLp, rieszTensorVectorComplexLp_apply_of_memLp d hd p hp hp_top F hF]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, Pi.add_apply, Pi.add_apply, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₅, h₆]

/-- On $L^2 \cap L^p$, `rieszReflectionLp` agrees almost everywhere with the $L^2$ real Riesz
reflection operator. -/
theorem rieszReflectionLp_apply_of_memLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hF : MemLp F p volume) :
    (rieszReflectionLp d hd p hp hp_top (hF.toLp F) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      rieszReflectionLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F := by
  rw [rieszReflectionLp_def, rieszReflectionLp_def]
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply]
  filter_upwards [Lp.coeFn_add (hF.toLp F)
      ((2 : ℝ) • rieszTensorVectorLp d hd p hp hp_top (hF.toLp F)),
    Lp.coeFn_add F ((2 : ℝ) • rieszTensorVectorLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F),
    Lp.coeFn_smul (2 : ℝ) (rieszTensorVectorLp d hd p hp hp_top (hF.toLp F)),
    Lp.coeFn_smul (2 : ℝ) (rieszTensorVectorLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F),
    hF.coeFn_toLp, rieszTensorVectorLp_apply_of_memLp d hd p hp hp_top F hF]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, Pi.add_apply, Pi.add_apply, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₅, h₆]

/-! ### Algebraic identities and $L^2$ isometry -/

private theorem tensor_sum_comp_self {𝕜 V W ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (S : ι → V →L[𝕜] W) (P : ι → W →L[𝕜] V) (R : ι → V →L[𝕜] V)
    (hPS : ∀ k l, (P k).comp (S l) = if k = l then ContinuousLinearMap.id 𝕜 V else 0)
    (hsumR : ∑ k : ι, (R k).comp (R k) = -ContinuousLinearMap.id 𝕜 V) :
    (∑ i : ι, ∑ j : ι, (S i).comp ((R i).comp ((R j).comp (P j)))).comp
      (∑ i : ι, ∑ j : ι, (S i).comp ((R i).comp ((R j).comp (P j)))) =
      -∑ i : ι, ∑ j : ι, (S i).comp ((R i).comp ((R j).comp (P j))) := by
  ext1 x
  simp only [ContinuousLinearMap.comp_apply, sum_apply, neg_apply]
  have hinner : ∀ i k : ι,
      P k (∑ l : ι, ∑ j : ι, S l (R l (R j (P j x)))) = ∑ j : ι, R k (R j (P j x)) := by
    intro i k
    simp only [map_sum]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := congrArg (fun T ↦ T (R k (R j (P j x)))) (hPS k k)
      simpa using h
    · intro l _ hlk
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h := congrArg (fun T ↦ T (R l (R j (P j x)))) (hPS k l)
      simpa [Ne.symm hlk] using h
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  calc
    ∑ i : ι, ∑ k : ι, S i (R i (R k (P k (∑ l : ι, ∑ j : ι, S l (R l (R j (P j x)))))))
        = ∑ i : ι, ∑ k : ι, ∑ j : ι, S i (R i (R k (R k (R j (P j x))))) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hinner i k, map_sum, map_sum, map_sum]
    _ = ∑ i : ι, ∑ j : ι, S i (R i ((∑ k : ι, (R k).comp (R k)) (R j (P j x)))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [sum_apply, ContinuousLinearMap.comp_apply, map_sum]
    _ = -∑ i : ι, ∑ j : ι, S i (R i (R j (P j x))) := by
          rw [hsumR]
          simp [Finset.sum_neg_distrib]

private theorem rieszTensorVectorComplexLp_two_comp_self (d : ℕ) (hd : 2 ≤ d) :
    (rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top).comp
        (rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top) =
      -rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top := by
  have : NeZero d := neZero_of_two_le hd
  let S : Fin d →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ (singleCLM ℂ i).compLpL 2 volume
  let P : Fin d →
      Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL 2 volume
  let R : Fin d →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ TauCeti.rieszTransform ℂ (EuclideanSpace.single i (1 : ℝ))
  have hPS : ∀ k l : Fin d, (P k).comp (S l) = if k = l then ContinuousLinearMap.id ℂ _ else 0 := by
    intro k l
    change ((EuclideanSpace.proj k).compLpL 2 volume).comp ((singleCLM ℂ l).compLpL 2 volume) = _
    rw [compLpL_comp, proj_comp_singleCLM]
    split_ifs
    · exact compLpL_id 2
    · exact compLpL_zero 2
  have hsumR : ∑ k : Fin d, (R k).comp (R k) = -ContinuousLinearMap.id ℂ _ := by
    have h := TauCeti.sum_rieszTransform_compL_rieszTransform (F := ℂ)
      (EuclideanSpace.basisFun (Fin d) ℝ)
    simpa [R, EuclideanSpace.basisFun_apply] using h
  have hA : rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top =
      ∑ i : Fin d, ∑ j : Fin d, (S i).comp ((R i).comp ((R j).comp (P j))) := by
    simp only [rieszTensorVectorComplexLp, rieszTransformLp_two, S, P, R]
  rw [hA]
  exact tensor_sum_comp_self S P R hPS hsumR

/-- The complex vector Riesz tensor operator satisfies
$(\mathcal{R} \otimes \mathcal{R})_{\mathbb{C}}^2 = -(\mathcal{R} \otimes
\mathcal{R})_{\mathbb{C}}$ on $L^p(\mathbb{R}^d, \mathbb{C}^d)$ for all $1 < p < \infty$. -/
@[simp]
theorem rieszTensorVectorComplexLp_comp_self (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    (rieszTensorVectorComplexLp d hd p hp hp_top).comp
        (rieszTensorVectorComplexLp d hd p hp hp_top) =
      -rieszTensorVectorComplexLp d hd p hp hp_top := by
  let lhs := (rieszTensorVectorComplexLp d hd p hp hp_top).comp
    (rieszTensorVectorComplexLp d hd p hp hp_top)
  let rhs := -rieszTensorVectorComplexLp d hd p hp hp_top
  change lhs = rhs
  apply DFunLike.coe_injective
  have hdense : DenseRange (memLpSubmodule ℂ (E := EuclideanSpace ℂ (Fin d)) (p := p)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) 2).subtype := by
    refine denseRange_subtypeVal.2 ?_
    simpa only [mem_memLpSubmodule] using
      Lp.dense_setOf_memLp (E := EuclideanSpace ℂ (Fin d)) (p := p)
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hp_top 2
  refine hdense.equalizer lhs.continuous rhs.continuous (funext fun g ↦ ?_)
  dsimp only [Function.comp_apply, Submodule.coe_subtype]
  set g₂ : Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    memLpSubmodule.toLp g
  have hg₂p : MemLp (g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) p volume :=
    memLpSubmodule.memLp_toLp g
  have hgeq : hg₂p.toLp g₂ = g.val := Lp.ext (hg₂p.coeFn_toLp.trans (memLpSubmodule.toLp_ae g))
  have h1 : (rieszTensorVectorComplexLp d hd p hp hp_top g.val :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) =ᵐ[volume]
      rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top g₂ := by
    simpa only [hgeq] using rieszTensorVectorComplexLp_apply_of_memLp d hd p hp hp_top g₂ hg₂p
  set Ag₂ := rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top g₂
  have hAg₂p : MemLp (Ag₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) p volume :=
    (Lp.memLp _).ae_eq h1
  have hAgeq : hAg₂p.toLp Ag₂ = rieszTensorVectorComplexLp d hd p hp hp_top g.val :=
    Lp.ext (hAg₂p.coeFn_toLp.trans h1.symm)
  have h2 : (lhs g.val : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) =ᵐ[volume]
      rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top Ag₂ := by
    have h := rieszTensorVectorComplexLp_apply_of_memLp d hd p hp hp_top Ag₂ hAg₂p
    simpa only [hAgeq, lhs, ContinuousLinearMap.comp_apply] using h
  have h2eq : rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top Ag₂ = -Ag₂ := by
    have h := congrArg (fun T ↦ T g₂) (rieszTensorVectorComplexLp_two_comp_self d hd)
    simpa [Ag₂] using h
  apply Lp.ext
  filter_upwards [h2, h1, Lp.coeFn_neg Ag₂,
    Lp.coeFn_neg (rieszTensorVectorComplexLp d hd p hp hp_top g.val)] with x hx₁ hx₂ hx₃ hx₄
  have hr : (rhs g.val : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) x =
      -(rieszTensorVectorComplexLp d hd p hp hp_top g.val :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) x := by
    simpa [rhs] using hx₄
  rw [hr, hx₁, h2eq, hx₃, Pi.neg_apply, hx₂]

/-- The real vector Riesz tensor operator satisfies
$(\mathcal{R} \otimes \mathcal{R})^2 = -(\mathcal{R} \otimes \mathcal{R})$ on
$L^p(\mathbb{R}^d, \mathbb{R}^d)$ for all $1 < p < \infty$. -/
@[simp]
theorem rieszTensorVectorLp_comp_self (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    (rieszTensorVectorLp d hd p hp hp_top).comp (rieszTensorVectorLp d hd p hp hp_top) =
      -rieszTensorVectorLp d hd p hp hp_top := by
  ext1 F
  apply compLpL_ofRealVecCLM_injective d p
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg,
    compLpL_ofRealVecCLM_rieszTensorVectorLp]
  have h := congrArg (fun T ↦ T ((ofRealVecCLM d).compLpL p volume F))
    (rieszTensorVectorComplexLp_comp_self d hd p hp hp_top)
  simpa only [ContinuousLinearMap.comp_apply, neg_apply] using h

/-- The complex Riesz reflection operator is an involution: $\mathbf{T}_{\mathbb{C}}^2 = \mathbf{I}$
on $L^p(\mathbb{R}^d, \mathbb{C}^d)$ for all $1 < p < \infty$. -/
@[simp]
theorem rieszReflectionComplexLp_comp_self (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    (rieszReflectionComplexLp d hd p hp hp_top).comp (rieszReflectionComplexLp d hd p hp hp_top) =
      ContinuousLinearMap.id ℂ _ := by
  rw [rieszReflectionComplexLp_def]
  set A := rieszTensorVectorComplexLp d hd p hp hp_top
  have hA : A.comp A = -A := rieszTensorVectorComplexLp_comp_self d hd p hp hp_top
  ext1 F
  have hAF : A (A F) = -A F := by
    simpa using congrArg (fun T ↦ T F) hA
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply, smul_apply,
    map_add, map_smul, hAF, smul_neg]
  module

/-- The real Riesz reflection operator is an involution: $\mathbf{T}^2 = \mathbf{I}$ on
$L^p(\mathbb{R}^d, \mathbb{R}^d)$ for all $1 < p < \infty$. -/
@[simp]
theorem rieszReflectionLp_comp_self (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    (rieszReflectionLp d hd p hp hp_top).comp (rieszReflectionLp d hd p hp hp_top) =
      ContinuousLinearMap.id ℝ _ := by
  rw [rieszReflectionLp_def]
  set A := rieszTensorVectorLp d hd p hp hp_top
  have hA : A.comp A = -A := rieszTensorVectorLp_comp_self d hd p hp hp_top
  ext1 F
  have hAF : A (A F) = -A F := by
    simpa using congrArg (fun T ↦ T F) hA
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply, smul_apply,
    map_add, map_smul, hAF, smul_neg]
  module

private theorem inner_rieszTensorVectorComplexLp_two (d : ℕ) (hd : 2 ≤ d)
    (F G : Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F, G⟫_ℂ =
      ⟪F, rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top G⟫_ℂ := by
  have : NeZero d := neZero_of_two_le hd
  let R : Fin d →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ TauCeti.rieszTransform ℂ (EuclideanSpace.single i (1 : ℝ))
  let F_ : Fin d → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL 2 volume F
  let G_ : Fin d → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).compLpL 2 volume G
  have hint : ∀ (u v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      Integrable (fun x ↦ ⟪u x, v x⟫_ℂ) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro u v
    rw [← memLp_one_iff_integrable]
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (f := (u : _ → ℂ)) (g := (v : _ → ℂ))
      (p := 2) (q := 2) (fun a b : ℂ ↦ ⟪a, b⟫_ℂ) 1 continuous_inner
      (ae_of_all _ fun x ↦ by simpa using norm_inner_le_norm (𝕜 := ℂ) (u x) (v x)) zero_lt_one
    simp only [ENNReal.coe_one, one_mul] at h
    exact (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
      (h.trans_lt (ENNReal.mul_lt_top (Lp.memLp u).eLpNorm_lt_top (Lp.memLp v).eLpNorm_lt_top))
  have hL : ⟪rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F, G⟫_ℂ =
      ∑ i : Fin d, ∑ j : Fin d, ⟪R i (R j (F_ j)), G_ i⟫_ℂ := by
    rw [L2.inner_def]
    have h1 : (fun x ↦ ⟪rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F x,
        G x⟫_ℂ) =ᵐ[volume] fun x ↦ ∑ i : Fin d, ∑ j : Fin d, ⟪R i (R j (F_ j)) x, G_ i x⟫_ℂ := by
      filter_upwards [ae_all_iff.2 fun i ↦
          rieszTensorVectorComplexLp_coord_ae d hd 2 (by norm_num) ENNReal.ofNat_ne_top F i,
        ae_all_iff.2 fun i ↦ coeFn_compLpL_proj 2 i G] with x h₁ h₂
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h₁ i, ← h₂ i, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [R, F_, G_, rieszTransformLp_two]
    rw [integral_congr_ae h1, integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hint _ _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint _ _]
    refine Finset.sum_congr rfl fun j _ ↦ (L2.inner_def _ _).symm
  have hR : ⟪F, rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top G⟫_ℂ =
      ∑ j : Fin d, ∑ i : Fin d, ⟪F_ j, R j (R i (G_ i))⟫_ℂ := by
    rw [L2.inner_def]
    have h1 : (fun x ↦ ⟪F x,
        rieszTensorVectorComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top G x⟫_ℂ) =ᵐ[volume]
        fun x ↦ ∑ j : Fin d, ∑ i : Fin d, ⟪F_ j x, R j (R i (G_ i)) x⟫_ℂ := by
      filter_upwards [ae_all_iff.2 fun j ↦
          rieszTensorVectorComplexLp_coord_ae d hd 2 (by norm_num) ENNReal.ofNat_ne_top G j,
        ae_all_iff.2 fun j ↦ coeFn_compLpL_proj 2 j F] with x h₁ h₂
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h₁ j, ← h₂ j, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [R, F_, G_, rieszTransformLp_two]
    rw [integral_congr_ae h1, integral_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun i _ ↦ hint _ _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦ hint _ _]
    refine Finset.sum_congr rfl fun i _ ↦ (L2.inner_def _ _).symm
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_right, TauCeti.adjoint_rieszTransform, neg_apply,
    inner_neg_right, ← ContinuousLinearMap.adjoint_inner_right, TauCeti.adjoint_rieszTransform,
    neg_apply, inner_neg_right, neg_neg]

/-- The complex Riesz reflection is an isometry on $L^2(\mathbb{R}^d, \mathbb{C}^d)$. -/
@[simp]
theorem norm_rieszReflectionComplexLp_two_apply (d : ℕ) (hd : 2 ≤ d)
    (hp : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞)
    (F : Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖rieszReflectionComplexLp d hd 2 hp hp_top F‖ = ‖F‖ := by
  set T := rieszReflectionComplexLp d hd 2 hp hp_top
  have hsymm : ∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ := fun u v ↦ by
    simp only [T, rieszReflectionComplexLp_def, add_apply, ContinuousLinearMap.id_apply, smul_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_ofNat]
    rw [inner_rieszTensorVectorComplexLp_two]
  have hinv : T (T F) = F := by
    have h := congrArg (fun S ↦ S F) (rieszReflectionComplexLp_comp_self d hd 2 hp hp_top)
    simpa only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
  have hsq : ‖T F‖ ^ 2 = ‖F‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, hsymm, hinv, ← @norm_sq_eq_re_inner ℂ]
  nlinarith [norm_nonneg (T F), norm_nonneg F]

/-- The real Riesz reflection is an isometry on $L^2(\mathbb{R}^d, \mathbb{R}^d)$. -/
@[simp]
theorem norm_rieszReflectionLp_two_apply (d : ℕ) (hd : 2 ≤ d)
    (hp : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖rieszReflectionLp d hd 2 hp hp_top F‖ = ‖F‖ := by
  calc
    ‖rieszReflectionLp d hd 2 hp hp_top F‖
        = ‖(ofRealVecCLM d).compLpL 2 volume (rieszReflectionLp d hd 2 hp hp_top F)‖ :=
          (norm_compLpL_ofRealVecCLM d 2 _).symm
    _ = ‖rieszReflectionComplexLp d hd 2 hp hp_top ((ofRealVecCLM d).compLpL 2 volume F)‖ := by
          rw [compLpL_ofRealVecCLM_rieszReflectionLp]
    _ = ‖(ofRealVecCLM d).compLpL 2 volume F‖ :=
          norm_rieszReflectionComplexLp_two_apply d hd hp hp_top _
    _ = ‖F‖ := norm_compLpL_ofRealVecCLM d 2 F

private theorem exists_nonzero_L2_vec (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (hd : 2 ≤ d) :
    ∃ F : Lp (EuclideanSpace 𝕜 (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      0 < ‖F‖ := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  have hs_meas : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hs_pos : 0 < volume s := Metric.measure_ball_pos volume 0 zero_lt_one
  have hs_lt_top : volume s < ∞ := measure_ball_lt_top
  let v : EuclideanSpace 𝕜 (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : 𝕜)
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun w : EuclideanSpace 𝕜 (Fin d) ↦ w ⟨0, by omega⟩) h
    simp [v] at h0
  refine ⟨indicatorConstLp 2 hs_meas hs_lt_top.ne v, ?_⟩
  rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
  have hvol_pos : 0 < volume.real s := ENNReal.toReal_pos hs_pos.ne' hs_lt_top.ne
  exact mul_pos (norm_pos_iff.2 hv) (Real.rpow_pos_of_pos hvol_pos _)

/-- The complex Riesz reflection has operator norm $1$ on $L^2(\mathbb{R}^d, \mathbb{C}^d)$. -/
@[simp]
theorem opNorm_rieszReflectionComplexLp_two (d : ℕ) (hd : 2 ≤ d)
    (hp : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞) :
    ‖rieszReflectionComplexLp d hd 2 hp hp_top‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F ↦ ?_
    rw [one_mul, norm_rieszReflectionComplexLp_two_apply]
  · obtain ⟨F, hF⟩ := exists_nonzero_L2_vec ℂ d hd
    have h := ContinuousLinearMap.le_opNorm (rieszReflectionComplexLp d hd 2 hp hp_top) F
    rw [norm_rieszReflectionComplexLp_two_apply] at h
    exact le_of_mul_le_mul_right (by simpa using h) hF

/-- The real Riesz reflection has operator norm $1$ on $L^2(\mathbb{R}^d, \mathbb{R}^d)$. -/
@[simp]
theorem opNorm_rieszReflectionLp_two (d : ℕ) (hd : 2 ≤ d)
    (hp : (1 : ℝ≥0∞) < 2) (hp_top : (2 : ℝ≥0∞) ≠ ∞) :
    ‖rieszReflectionLp d hd 2 hp hp_top‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F ↦ ?_
    rw [one_mul, norm_rieszReflectionLp_two_apply]
  · obtain ⟨F, hF⟩ := exists_nonzero_L2_vec ℝ d hd
    have h := ContinuousLinearMap.le_opNorm (rieszReflectionLp d hd 2 hp hp_top) F
    rw [norm_rieszReflectionLp_two_apply] at h
    exact le_of_mul_le_mul_right (by simpa using h) hF

/-- The real $L^p$ operator norm of the Riesz reflection is bounded by its complex $L^p$ operator
norm. -/
theorem opNorm_rieszReflectionLp_le_complex (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ‖rieszReflectionLp d hd p hp hp_top‖ ≤ ‖rieszReflectionComplexLp d hd p hp hp_top‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F ↦ ?_
  calc
    ‖rieszReflectionLp d hd p hp hp_top F‖
        = ‖(ofRealVecCLM d).compLpL p volume (rieszReflectionLp d hd p hp hp_top F)‖ :=
          (norm_compLpL_ofRealVecCLM d p _).symm
    _ = ‖rieszReflectionComplexLp d hd p hp hp_top ((ofRealVecCLM d).compLpL p volume F)‖ := by
          rw [compLpL_ofRealVecCLM_rieszReflectionLp]
    _ ≤ ‖rieszReflectionComplexLp d hd p hp hp_top‖ * ‖(ofRealVecCLM d).compLpL p volume F‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ = ‖rieszReflectionComplexLp d hd p hp hp_top‖ * ‖F‖ := by
          rw [norm_compLpL_ofRealVecCLM]

/-! ### $L^p$--$L^{p'}$ symmetry, duality, and Riesz--Thorin interpolation -/

private theorem integrable_mul_of_holder_real {d : ℕ} {p q : ℝ≥0∞} [p.HolderConjugate q]
    (f : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (g : Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable (fun x ↦ f x * g x) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [← memLp_one_iff_integrable]
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (f := (f : _ → ℝ)) (g := (g : _ → ℝ))
    (p := p) (q := q) (fun a b : ℝ ↦ a * b) 1 continuous_mul
    (ae_of_all _ fun x ↦ by simp [norm_mul]) zero_lt_one
  simp only [ENNReal.coe_one, one_mul] at h
  exact (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
    (h.trans_lt (ENNReal.mul_lt_top (Lp.memLp f).eLpNorm_lt_top (Lp.memLp g).eLpNorm_lt_top))

private theorem integrable_inner_of_holder_real {d : ℕ} {p q : ℝ≥0∞} [p.HolderConjugate q]
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (G : Lp (EuclideanSpace ℝ (Fin d)) q (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable (fun x ↦ ⟪F x, G x⟫_ℝ) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [← memLp_one_iff_integrable]
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (f := (F : _ → _)) (g := (G : _ → _))
    (p := p) (q := q) (fun a b : EuclideanSpace ℝ (Fin d) ↦ ⟪a, b⟫_ℝ) 1 continuous_inner
    (ae_of_all _ fun x ↦ by simpa using norm_inner_le_norm (𝕜 := ℝ) (F x) (G x)) zero_lt_one
  simp only [ENNReal.coe_one, one_mul] at h
  exact (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
    (h.trans_lt (ENNReal.mul_lt_top (Lp.memLp F).eLpNorm_lt_top (Lp.memLp G).eLpNorm_lt_top))

/-- $L^p$--$L^{p'}$ symmetry of the real vector Riesz tensor operator. -/
theorem integral_inner_rieszTensorVectorLp (d : ℕ) (hd : 2 ≤ d) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (G : Lp (EuclideanSpace ℝ (Fin d)) q (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∫ x, ⟪rieszTensorVectorLp d hd p hp hp_top F x, G x⟫_ℝ =
      ∫ x, ⟪F x, rieszTensorVectorLp d hd q hq hq_top G x⟫_ℝ := by
  have : NeZero d := neZero_of_two_le hd
  let Rp : Fin d → Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
  let Rq : Fin d → Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) q hq hq_top
  let F_ : Fin d → Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL p volume F
  let G_ : Fin d → Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL q volume G
  have hL : ∫ x, ⟪rieszTensorVectorLp d hd p hp hp_top F x, G x⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x, Rp i (Rp j (F_ j)) x * G_ i x := by
    have h1 : (fun x ↦ ⟪rieszTensorVectorLp d hd p hp hp_top F x, G x⟫_ℝ) =ᵐ[volume]
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d, Rp i (Rp j (F_ j)) x * G_ i x := by
      filter_upwards [ae_all_iff.2 fun i ↦ rieszTensorVectorLp_coord_ae d hd p hp hp_top F i,
        ae_all_iff.2 fun i ↦ coeFn_compLpL_proj q i G] with x h₁ h₂
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, h₁ i, ← h₂ i, mul_comm, Finset.sum_mul]
    rw [integral_congr_ae h1, integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ integrable_mul_of_holder_real _ _]
    refine Finset.sum_congr rfl fun i _ ↦
      integral_finsetSum _ fun j _ ↦ integrable_mul_of_holder_real _ _
  have hR : ∫ x, ⟪F x, rieszTensorVectorLp d hd q hq hq_top G x⟫_ℝ =
      ∑ j : Fin d, ∑ i : Fin d, ∫ x, F_ j x * Rq j (Rq i (G_ i)) x := by
    have h1 : (fun x ↦ ⟪F x, rieszTensorVectorLp d hd q hq hq_top G x⟫_ℝ) =ᵐ[volume]
        fun x ↦ ∑ j : Fin d, ∑ i : Fin d, F_ j x * Rq j (Rq i (G_ i)) x := by
      filter_upwards [ae_all_iff.2 fun j ↦ rieszTensorVectorLp_coord_ae d hd q hq hq_top G j,
        ae_all_iff.2 fun j ↦ coeFn_compLpL_proj p j F] with x h₁ h₂
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, h₁ j, ← h₂ j, mul_comm, Finset.mul_sum]
    rw [integral_congr_ae h1, integral_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun i _ ↦ integrable_mul_of_holder_real _ _]
    refine Finset.sum_congr rfl fun j _ ↦
      integral_finsetSum _ fun i _ ↦ integrable_mul_of_holder_real _ _
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_mul_rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) hp hp_top hq hq_top
      (Rp j (F_ j)) (G_ i),
    integral_mul_rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) hp hp_top hq hq_top
      (F_ j) (Rq i (G_ i)),
    neg_neg]

/-- $L^p$--$L^{p'}$ self-adjointness of the real Riesz reflection operator. -/
theorem integral_inner_rieszReflectionLp (d : ℕ) (hd : 2 ≤ d) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (G : Lp (EuclideanSpace ℝ (Fin d)) q (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∫ x, ⟪rieszReflectionLp d hd p hp hp_top F x, G x⟫_ℝ =
      ∫ x, ⟪F x, rieszReflectionLp d hd q hq hq_top G x⟫_ℝ := by
  have hL : ∫ x, ⟪rieszReflectionLp d hd p hp hp_top F x, G x⟫_ℝ =
      (∫ x, ⟪F x, G x⟫_ℝ) + 2 * ∫ x, ⟪rieszTensorVectorLp d hd p hp hp_top F x, G x⟫_ℝ := by
    have hae : (fun x ↦ ⟪rieszReflectionLp d hd p hp hp_top F x, G x⟫_ℝ) =ᵐ[volume]
        fun x ↦ ⟪F x, G x⟫_ℝ + 2 * ⟪rieszTensorVectorLp d hd p hp hp_top F x, G x⟫_ℝ := by
      rw [rieszReflectionLp_def]
      simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply]
      filter_upwards [Lp.coeFn_add F ((2 : ℝ) • rieszTensorVectorLp d hd p hp hp_top F),
        Lp.coeFn_smul (2 : ℝ) (rieszTensorVectorLp d hd p hp hp_top F)] with x h₁ h₂
      rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, inner_add_left, real_inner_smul_left]
    rw [integral_congr_ae hae,
      integral_add (integrable_inner_of_holder_real F G)
        ((integrable_inner_of_holder_real _ G).const_mul 2),
      integral_const_mul]
  have hR : ∫ x, ⟪F x, rieszReflectionLp d hd q hq hq_top G x⟫_ℝ =
      (∫ x, ⟪F x, G x⟫_ℝ) + 2 * ∫ x, ⟪F x, rieszTensorVectorLp d hd q hq hq_top G x⟫_ℝ := by
    have hae : (fun x ↦ ⟪F x, rieszReflectionLp d hd q hq hq_top G x⟫_ℝ) =ᵐ[volume]
        fun x ↦ ⟪F x, G x⟫_ℝ + 2 * ⟪F x, rieszTensorVectorLp d hd q hq hq_top G x⟫_ℝ := by
      rw [rieszReflectionLp_def]
      simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply]
      filter_upwards [Lp.coeFn_add G ((2 : ℝ) • rieszTensorVectorLp d hd q hq hq_top G),
        Lp.coeFn_smul (2 : ℝ) (rieszTensorVectorLp d hd q hq hq_top G)] with x h₁ h₂
      rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, inner_add_right, real_inner_smul_right]
    rw [integral_congr_ae hae,
      integral_add (integrable_inner_of_holder_real F G)
        ((integrable_inner_of_holder_real F _).const_mul 2),
      integral_const_mul]
  rw [hL, hR, integral_inner_rieszTensorVectorLp d hd hp hp_top hq hq_top F G]

private theorem memLp_of_support_subset_ne_top {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {q : ℝ≥0∞} {g : α → E} {s : Set α}
    (hs : μ s ≠ ∞) (hsupp : ∀ x, x ∉ s → g x = 0) (hg : MemLp g ∞ μ) :
    MemLp g q μ := by
  let s' := toMeasurable μ s
  have hs'_meas : MeasurableSet s' := measurableSet_toMeasurable μ s
  have hs'_top : μ s' < ∞ := by
    rw [measure_toMeasurable]
    exact hs.lt_top
  have hEq : g = s'.indicator g := by
    ext x
    by_cases hx : x ∈ s'
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact hsupp x fun hxs ↦ hx (subset_toMeasurable μ s hxs)
  rcases eq_or_ne q 0 with rfl | hq0
  · refine memLp_zero_iff.2 ⟨hg.aestronglyMeasurable, (measure_mono ?_).trans_lt hs.lt_top⟩
    intro x hx
    by_contra hxs
    exact hx (by simp [hsupp x hxs])
  refine (memLp_iff_eLpNorm_of_ne_zero hq0).2 ?_
  rw [hEq, eLpNorm_indicator_eq_eLpNorm_restrict hs'_meas.nullMeasurableSet]
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s') (p := q) (q := ∞)
    le_top (hg.aestronglyMeasurable.restrict (s := s'))
  have hrest : eLpNorm g ∞ (μ.restrict s') ≤ eLpNorm g ∞ μ :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hlt : eLpNorm g ∞ μ * μ s' ^ (1 / q.toReal - 1 / (∞ : ℝ≥0∞).toReal) < ∞ := by
    refine ENNReal.mul_lt_top hg.eLpNorm_lt_top ?_
    simp only [ENNReal.toReal_top, div_zero, sub_zero, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hs'_top.ne
  rw [Measure.restrict_apply_univ] at hle
  calc
    eLpNorm g q (μ.restrict s')
        ≤ eLpNorm g ∞ (μ.restrict s') * μ s' ^ (1 / q.toReal - 1 / (∞ : ℝ≥0∞).toReal) := hle
    _ ≤ eLpNorm g ∞ μ * μ s' ^ (1 / q.toReal - 1 / (∞ : ℝ≥0∞).toReal) := by gcongr
    _ < ∞ := hlt

private theorem opNorm_rieszReflectionLp_le_conj (d : ℕ) (hd : 2 ≤ d) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) :
    ‖rieszReflectionLp d hd p hp hp_top‖ ≤ ‖rieszReflectionLp d hd q hq hq_top‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F ↦ ?_
  have hC : eLpNorm (rieszReflectionLp d hd p hp hp_top F) p volume ≤
      ‖rieszReflectionLp d hd q hq hq_top‖ₑ * eLpNorm F p volume := by
    refine (Lp.aestronglyMeasurable _).eLpNorm_le_of_forall_enorm_integral_inner_le
      (𝕜 := ℝ) (q := p) (q' := q) fun g s hs hsupp hg_top ↦ ?_
    have hgq : MemLp g q volume := memLp_of_support_subset_ne_top hs hsupp hg_top
    set G : Lp (EuclideanSpace ℝ (Fin d)) q (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      hgq.toLp g
    have hint_eq : ∫ x, ⟪rieszReflectionLp d hd p hp hp_top F x, g x⟫_ℝ =
        ∫ x, ⟪F x, rieszReflectionLp d hd q hq hq_top G x⟫_ℝ := by
      rw [← integral_inner_rieszReflectionLp d hd hp hp_top hq hq_top F G]
      refine integral_congr_ae ?_
      filter_upwards [hgq.coeFn_toLp] with x hx
      rw [hx]
    have hTq : eLpNorm (rieszReflectionLp d hd q hq hq_top G) q volume ≤
        ‖rieszReflectionLp d hd q hq hq_top‖ₑ * eLpNorm G q volume := by
      rw [eNorm_eq_nnNorm]
      exact ContinuousLinearMap.eLpNorm_apply_le_of_norm_le
        (rieszReflectionLp d hd q hq hq_top) (M := ‖rieszReflectionLp d hd q hq hq_top‖₊)
        le_rfl G
    calc
      ‖∫ x, ⟪rieszReflectionLp d hd p hp hp_top F x, g x⟫_ℝ‖ₑ
          = ‖∫ x, ⟪F x, rieszReflectionLp d hd q hq hq_top G x⟫_ℝ‖ₑ := by rw [hint_eq]
      _ ≤ eLpNorm F p volume * eLpNorm (rieszReflectionLp d hd q hq hq_top G) q volume :=
          TauCeti.enorm_integral_inner_le
      _ ≤ eLpNorm F p volume * (‖rieszReflectionLp d hd q hq hq_top‖ₑ * eLpNorm G q volume) := by
          gcongr
      _ = ‖rieszReflectionLp d hd q hq hq_top‖ₑ * eLpNorm F p volume * eLpNorm g q volume := by
          rw [eLpNorm_congr_ae hgq.coeFn_toLp]
          ring
  have hfin : ‖rieszReflectionLp d hd q hq hq_top‖ₑ * eLpNorm F p volume ≠ ∞ :=
    ENNReal.mul_ne_top eNorm_ne_top (Lp.eLpNorm_ne_top F)
  have hreal := ENNReal.toReal_mono hfin hC
  rw [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def, ← Lp.norm_def] at hreal
  exact hreal

/-- For Hölder conjugate exponents $p, q \in (1, \infty)$, the real Riesz reflection has the same
operator norm on $L^p$ and on $L^q$. -/
theorem opNorm_rieszReflectionLp_eq_conj (d : ℕ) (hd : 2 ≤ d) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) :
    ‖rieszReflectionLp d hd p hp hp_top‖ = ‖rieszReflectionLp d hd q hq hq_top‖ :=
  have : q.HolderConjugate p := hpq.symm
  le_antisymm
    (opNorm_rieszReflectionLp_le_conj d hd hp hp_top hq hq_top)
    (opNorm_rieszReflectionLp_le_conj d hd hq hq_top hp hp_top)

/-- Riesz--Thorin log-convexity of the complex Riesz reflection operator norm in $1 / p$. -/
theorem opNorm_rieszReflectionComplexLp_le_rpow_mul_rpow (d : ℕ) (hd : 2 ≤ d)
    {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
    (hp₀ : 1 < p₀) (hp₀_top : p₀ ≠ ∞) (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ ∞)
    (hp : 1 < p) (hp_top : p ≠ ∞) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp_interp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    ‖rieszReflectionComplexLp d hd p hp hp_top‖ ≤
      ‖rieszReflectionComplexLp d hd p₀ hp₀ hp₀_top‖ ^ (1 - θ) *
        ‖rieszReflectionComplexLp d hd p₁ hp₁ hp₁_top‖ ^ θ := by
  let T₂ := rieszReflectionComplexLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top
  have hbound : ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ∞)
      (f : Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      MemLp f r volume →
        eLpNorm (T₂ f) r volume ≤
          ‖rieszReflectionComplexLp d hd r hr hr_top‖₊ * eLpNorm f r volume :=
    fun r _ hr hr_top f hf ↦ by
      have hae := rieszReflectionComplexLp_apply_of_memLp d hd r hr hr_top f hf
      calc
        eLpNorm (T₂ f) r volume
            = eLpNorm (rieszReflectionComplexLp d hd r hr hr_top (hf.toLp f)) r volume :=
              eLpNorm_congr_ae hae.symm
        _ ≤ ‖rieszReflectionComplexLp d hd r hr hr_top‖₊ * eLpNorm (hf.toLp f) r volume :=
              ContinuousLinearMap.eLpNorm_apply_le_of_norm_le _ le_rfl (hf.toLp f)
        _ = ‖rieszReflectionComplexLp d hd r hr hr_top‖₊ * eLpNorm f r volume := by
              rw [eLpNorm_congr_ae hf.coeFn_toLp]
  simpa using opNorm_le_rpow_mul_rpow_of_L2_hilbert T₂ hp_top hp₀.le hp₁.le hθ hp_interp
    (M₀ := ‖rieszReflectionComplexLp d hd p₀ hp₀ hp₀_top‖₊)
    (M₁ := ‖rieszReflectionComplexLp d hd p₁ hp₁ hp₁_top‖₊)
    (hbound p₀ hp₀ hp₀_top) (hbound p₁ hp₁ hp₁_top)
    (rieszReflectionComplexLp d hd p hp hp_top)
    (rieszReflectionComplexLp_apply_of_memLp d hd p hp hp_top)

/-! ### Canonical sharp-bound and conjecture predicates -/

/-- The sharp matrix Riesz tensor $L^p$ operator-norm bound
$\|(\mathcal{R} \otimes \mathcal{R})_{M_d}\|_{L^p \to L^p} \le p^* - 1$ for all $1 < p < \infty$,
where $p^* = \max(p, p / (p - 1))$. -/
def RieszTensorMatrixSharpBound (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞),
    ‖rieszTensorMatrixLp d hd p hp hp_top‖ ≤ conjugateMax p.toReal - 1

/-- Definitional expansion of `RieszTensorMatrixSharpBound`. -/
theorem RieszTensorMatrixSharpBound_def (d : ℕ) (hd : 2 ≤ d) :
    RieszTensorMatrixSharpBound d hd ↔
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞),
        ‖rieszTensorMatrixLp d hd p hp hp_top‖ ≤ conjugateMax p.toReal - 1 := by
  rfl

/-- The **Iwaniec--Sbordone conjecture** on the $L^p$ operator norm of the Riesz reflection
operator: for every dimension $d \ge 2$ and every exponent $1 < p < \infty$,
$\|\mathbf{I} + 2(\mathcal{R} \otimes \mathcal{R})\|_{L^p(\mathbb{R}^d, \mathbb{R}^d)} = p^* - 1$.
-/
def IwaniecSbordoneConjecture91 : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞),
    ‖rieszReflectionLp d hd p hp hp_top‖ = conjugateMax p.toReal - 1

/-- Definitional expansion of `IwaniecSbordoneConjecture91`. -/
theorem IwaniecSbordoneConjecture91_def :
    IwaniecSbordoneConjecture91 ↔
      ∀ (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞),
        ‖rieszReflectionLp d hd p hp hp_top‖ = conjugateMax p.toReal - 1 := by
  rfl

end MeasureTheory
