module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces
public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sobolev Bridges, Smooth Radial Cutoffs, and Uniform $L^6$ Embedding

This module develops weak-derivative bridges, smooth radial cutoffs, $W^{1,q}_0$ approximation
characterizations, Poincaré bounds, and the domain-uniform $L^6$ Sobolev embedding on bounded open
subsets of $\mathbb{R}^3$:

1. **Weak derivative and $W^{1,p}$ bridges**: equivalence between `HasMultiIndexWeakDeriv` /
   `HasWeakSpatialGradVec` / `HasZeroDirichletTraceOn` and `TauCeti.HasWeakLineDerivOn` /
   `TauCeti.HasWeakFDerivOn` / `TauCeti.W1p` / `TauCeti.W1p0` on open and bounded open sets in
   $\mathbb{R}^3$.
2. **Smooth radial cutoffs and trace stability**: explicit radial $C_c^\infty$ cutoffs via
   `Real.smoothTransition`, exponent monotonicity, and stability under smooth cutoffs on bounded
   open sets.
3. **Uniform $L^6$ Sobolev embedding and Poincaré bound**: an absolute constant
   `uniformSobolevConst > 0`, independent of the bounded open set $D \subset \mathbb{R}^3$,
   such that every zero-trace pair `(w, Dw)` with `HasZeroDirichletTraceOn D 2 w Dw` satisfies
   `MemLp w (ENNReal.ofReal 6) (volume.restrict D)` and
   `lpNorm w (ENNReal.ofReal 6) (volume.restrict D) ≤ uniformSobolevConst * lpNorm Dw 2 _`,
   together with the $12 R$ Poincaré inequality for `HasZeroDirichletTraceOn D q`.

## Main declarations

* `TauCeti.PDE.hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn`
* `TauCeti.PDE.hasWeakFDerivOn_of_hasMultiIndexWeakDeriv₁`,
  `TauCeti.PDE.hasWeakFDerivOn_iff_hasMultiIndexWeakDeriv`
* `TauCeti.PDE.exists_w1p_of_hasMultiIndexWeakDeriv_lp`,
  `TauCeti.PDE.exists_w1p_of_hasMultiIndexWeakDeriv`, `TauCeti.PDE.hasMultiIndexWeakDeriv_of_w1p`
* `TauCeti.PDE.exists_radial_smooth_cutoff`
* `TauCeti.PDE.hasZeroDirichletTraceOn_approx_on_bounded`,
  `TauCeti.PDE.exists_smoothCompact_approx_of_hasZeroDirichletTraceOn`
* `TauCeti.PDE.hasZeroDirichletTraceOn_of_approx`,
  `TauCeti.PDE.hasZeroDirichletTraceOn_of_smoothCompact_approx`
* `TauCeti.PDE.exists_w1p0_of_hasZeroDirichletTraceOn_lp`,
  `TauCeti.PDE.exists_w1p0_of_hasZeroDirichletTraceOn`,
  `TauCeti.PDE.hasWeakSpatialGradVec_of_hasZeroDirichletTraceOn`
* `TauCeti.PDE.hasZeroDirichletTraceOn_of_w1p0`,
  `TauCeti.PDE.hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball`
* `TauCeti.PDE.uniformSobolevConst`, `TauCeti.PDE.uniformSobolevConst_pos`
* `TauCeti.PDE.memLp_six_and_lpNorm_le_of_w1p0`,
  `TauCeti.PDE.memLp_six_and_lpNorm_le_of_hasZeroDirichletTraceOn`
* `TauCeti.PDE.poincare_zero_trace_of_subset_ball`,
  `TauCeti.PDE.lpNorm_le_mul_lpNorm_grad_of_hasZeroDirichletTraceOn`
* `TauCeti.PDE.hasZeroDirichletTraceOn_mono_exponent_of_subset_ball`,
  `TauCeti.PDE.hasZeroDirichletTraceOn_smul_smooth_of_subset_ball`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Part 0: Private $L^p$ and Component Norm Helpers -/

section LpHelpers

private lemma fact_one_le_ofReal {q : ℝ} (hq : 1 ≤ q) : Fact (1 ≤ ENNReal.ofReal q) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq⟩

private lemma lpNorm_congr_ae {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} {f g : Euclid3 → E} (h : f =ᵐ[μ] g) :
    lpNorm f p μ = lpNorm g p μ := by
  rw [lpNorm, lpNorm, eLpNorm_congr_ae h]

private lemma lpNorm_norm_eq {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} {f : Euclid3 → E} (hf : AEStronglyMeasurable f μ) :
    lpNorm (fun x ↦ ‖f x‖) p μ = lpNorm f p μ := by
  rw [lpNorm, lpNorm, eLpNorm_norm f hf]

private lemma lpNorm_add_le_of_memLp {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Euclid3 → E} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpNorm (f + g) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)

private lemma lpNorm_const_smul_eq {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {μ : Measure Euclid3} {p : ℝ≥0∞} (c : 𝕜) (f : Euclid3 → E) :
    lpNorm (fun x ↦ c • f x) p μ = ‖c‖ * lpNorm f p μ := by
  rw [lpNorm, lpNorm, show (fun x ↦ c • f x) = c • f from rfl, eLpNorm_const_smul,
    ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]

private lemma lpNorm_mono_of_ae_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → E} {g : Euclid3 → F}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    lpNorm f p μ ≤ lpNorm g p μ :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf h)

private lemma piLp_norm_le_sum {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    (v : EuclideanSpace 𝕜 ι) : ‖v‖ ≤ ∑ i : ι, ‖v i‖ := by
  have hsq : ∀ s : Finset ι, ∑ i ∈ s, ‖v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖) ^ 2 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_sq]
      have hcross : 0 ≤ 2 * ‖v a‖ * ∑ i ∈ s, ‖v i‖ :=
        mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    EuclideanSpace.norm_sq_eq]
  exact hsq Finset.univ

private lemma piLp_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [RCLike 𝕜]
    (v : EuclideanSpace 𝕜 ι) : v = ∑ i : ι, v i • EuclideanSpace.single i (1 : 𝕜) := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma aestronglyMeasurable_piLp {ι : Type*} [Finite ι] {𝕜 : Type*}
    [RCLike 𝕜] {μ : Measure Euclid3} {f : Euclid3 → EuclideanSpace 𝕜 ι}
    (h : ∀ i : ι, AEStronglyMeasurable (fun x ↦ f x i) μ) :
    AEStronglyMeasurable f μ := by
  classical
  let _ := Fintype.ofFinite ι
  have heq : f = ∑ i : ι, fun x ↦ f x i • EuclideanSpace.single i (1 : 𝕜) := by
    ext x j
    simpa [Finset.sum_apply] using congrArg (fun w : EuclideanSpace 𝕜 ι ↦ w j)
      (piLp_eq_sum_single (f x))
  rw [heq]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ (h i).smul aestronglyMeasurable_const

private lemma memLp_re_im_iff {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → ℂ} :
    MemLp f p μ ↔ MemLp (fun x ↦ (f x).re) p μ ∧ MemLp (fun x ↦ (f x).im) p μ := by
  constructor
  · intro hf; exact ⟨Complex.reCLM.comp_memLp' hf, Complex.imCLM.comp_memLp' hf⟩
  · rintro ⟨hr, hi⟩
    have heq : f = fun x ↦ ((f x).re : ℂ) + Complex.I • ((f x).im : ℂ) := by
      ext x; rw [smul_eq_mul, mul_comm]; exact (Complex.re_add_im (f x)).symm
    rw [heq]
    exact (Complex.ofRealCLM.comp_memLp' hr).add
      ((Complex.ofRealCLM.comp_memLp' hi).const_smul Complex.I)

private lemma lpNorm_complex_le_re_add_im {μ : Measure Euclid3} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Euclid3 → ℂ} (hf : MemLp f p μ) :
    lpNorm f p μ ≤ lpNorm (fun x ↦ (f x).re) p μ + lpNorm (fun x ↦ (f x).im) p μ := by
  have ⟨hr, hi⟩ := memLp_re_im_iff.mp hf
  have hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖‖(f x).re‖ + ‖(f x).im‖‖ := Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖f x‖ = ‖((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)‖ := by
          rw [mul_comm, Complex.re_add_im]
      _ ≤ ‖((f x).re : ℂ)‖ + ‖Complex.I * ((f x).im : ℂ)‖ := norm_add_le _ _
      _ = ‖(f x).re‖ + ‖(f x).im‖ := by simp
  refine (lpNorm_mono_of_ae_le hf.aestronglyMeasurable (hr.norm.add hi.norm) hle).trans ?_
  refine (lpNorm_add_le_of_memLp hp hr.norm hi.norm).trans_eq ?_
  rw [lpNorm_norm_eq hr.aestronglyMeasurable, lpNorm_norm_eq hi.aestronglyMeasurable]

private lemma memLp_piLp_apply {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → EuclideanSpace 𝕜 ι}
    (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ f x i) p μ :=
  hf.continuousLinearMap_comp
    ((EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).restrictScalars ℝ)

private lemma memLp_piLp_iff {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → EuclideanSpace 𝕜 ι} :
    MemLp f p μ ↔ ∀ i : ι, MemLp (fun x ↦ f x i) p μ := by
  classical
  constructor
  · exact memLp_piLp_apply
  · intro h
    have heq : f = fun x ↦ ∑ i : ι, f x i • EuclideanSpace.single i (1 : 𝕜) :=
      funext fun x ↦ piLp_eq_sum_single (f x)
    rw [heq]
    exact memLp_finsetSum Finset.univ fun i _ ↦ (h i).continuousLinearMap_comp
      ((ContinuousLinearMap.toSpanSingleton 𝕜
        (EuclideanSpace.single i (1 : 𝕜))).restrictScalars ℝ)

private lemma lpNorm_piLp_le_sum {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure Euclid3} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Euclid3 → EuclideanSpace 𝕜 ι}
    (hf : MemLp f p μ) :
    lpNorm f p μ ≤ ∑ i : ι, lpNorm (fun x ↦ f x i) p μ := by
  have hcomp := memLp_piLp_iff.mp hf
  have hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖∑ i : ι, ‖f x i‖‖ := Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact piLp_norm_le_sum (f x)
  have hsum_mem : MemLp (fun x ↦ ∑ i : ι, ‖f x i‖) p μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hcomp i).norm
  refine (lpNorm_mono_of_ae_le hf.aestronglyMeasurable hsum_mem hle).trans ?_
  rw [lpNorm, show (fun x ↦ ∑ i : ι, ‖f x i‖) = ∑ i : ι, fun x ↦ ‖f x i‖ by ext; simp]
  have hfin : ∑ i : ι, eLpNorm (fun x ↦ ‖f x i‖) p μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (hcomp i).norm.eLpNorm_ne_top
  refine (ENNReal.toReal_mono hfin (eLpNorm_sum_le (μ := μ) hp)).trans_eq ?_
  rw [ENNReal.toReal_sum fun i _ ↦ (hcomp i).norm.eLpNorm_ne_top]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [lpNorm, eLpNorm_norm _ (hcomp i).aestronglyMeasurable]

private lemma lpNorm_piLp_apply_le {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → EuclideanSpace 𝕜 ι}
    (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ :=
  lpNorm_mono_of_ae_le (memLp_piLp_apply hf i).aestronglyMeasurable hf
    (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i)

end LpHelpers

/-! ### Part 1: Smooth Radial Cutoffs and Weak Derivative Bridges -/

section WeakDerivBridge

private lemma lineDeriv_eq_partialDerivReal (k : Fin 3) {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : Euclid3) :
    lineDeriv ℝ φ x (EuclideanSpace.single k 1) = partialDerivReal k φ x := by
  rw [partialDerivReal_apply, (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv]

private lemma setIntegral_mul_eq_integral_of_tsupport_subset {D : Set Euclid3} {u φ : Euclid3 → ℝ}
    (hφ : tsupport φ ⊆ D) :
    (∫ x in D, u x * φ x) = ∫ x, φ x * u x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ hm)]]
  congr 1; ext x; ring

/-- On an open set $D \subseteq \mathbb{R}^3$, first-order `HasMultiIndexWeakDeriv` in coordinate
$k$ coincides with `TauCeti.HasWeakLineDerivOn` along the $k$-th standard basis vector. -/
theorem hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn {D : Opens Euclid3} {k : Fin 3}
    {u w : Euclid3 → ℝ} :
    HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k) u w ↔
      TauCeti.HasWeakLineDerivOn volume D u w (EuclideanSpace.single k 1) := by
  rw [hasMultiIndexWeakDeriv_iff]
  have hpair_eq (φ : Euclid3 → ℝ) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_sub : tsupport φ ⊆ D) :
      ((∫ x in (D : Set Euclid3), u x * multiIndexPartialDeriv (unitMultiIndex k) φ x) =
        (-1 : ℝ) ^ multiIndexAbs (unitMultiIndex k) * ∫ x in (D : Set Euclid3), w x * φ x) ↔
      (∫ x, lineDeriv ℝ φ x (EuclideanSpace.single k 1) • u x) =
        -∫ x, φ x • w x := by
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
      setIntegral_mul_eq_integral_of_tsupport_subset
        ((tsupport_partialDerivReal_subset k φ).trans hφ_sub),
      setIntegral_mul_eq_integral_of_tsupport_subset hφ_sub]
    have hc : (fun x ↦ partialDerivReal k φ x * u x) =
        fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single k 1) • u x := by
      ext x; rw [smul_eq_mul, lineDeriv_eq_partialDerivReal k hφ_cd x]
    simp only [hc, smul_eq_mul, neg_one_mul]
  constructor
  · rintro ⟨hu, hw, hpair⟩
    exact (TauCeti.hasWeakLineDerivOn_iff hu hw).mpr fun φ hφ_cd hφ_cs hφ_sub ↦
      (hpair_eq φ hφ_cd hφ_sub).mp (hpair φ ⟨hφ_cs, hφ_cd, hφ_sub⟩)
  · intro h
    refine ⟨h.locallyIntegrableOn, h.locallyIntegrableOn_deriv,
      fun φ hφ ↦ (hpair_eq φ hφ.2.1 hφ.2.2).mpr ?_⟩
    exact (TauCeti.hasWeakLineDerivOn_iff h.locallyIntegrableOn
      h.locallyIntegrableOn_deriv).mp h φ hφ.2.1 hφ.1 hφ.2.2

/-- If a real function $u$ on an open set $D \subseteq \mathbb{R}^3$ has coordinate weak partial
derivatives $g_k$ for all $k \in \mathrm{Fin}\,3$, then `innerSL ℝ ∘ g` is its weak Fréchet
derivative on $D$. -/
theorem hasWeakFDerivOn_of_hasMultiIndexWeakDeriv₁ {D : Opens Euclid3} {u : Euclid3 → ℝ}
    {g : Euclid3 → Euclid3}
    (h : ∀ k : Fin 3,
      HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k) u (fun x ↦ g x k)) :
    TauCeti.HasWeakFDerivOn volume D u (fun x ↦ innerSL ℝ (g x)) := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) +
      v 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have ht (k : Fin 3) : TauCeti.HasWeakLineDerivOn volume D u (fun x ↦ v k • g x k)
      (v k • EuclideanSpace.single k (1 : ℝ)) :=
    (hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn.mp (h k)).smul_direction (v k)
  have hsum := ((ht 0).add_direction (ht 1)).add_direction (ht 2)
  rw [← hv] at hsum
  have hinner : ((fun x ↦ v 0 • g x 0) + (fun x ↦ v 1 • g x 1) + fun x ↦ v 2 • g x 2) =
      fun x ↦ innerSL ℝ (g x) v := by
    ext x
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
    simp [smul_eq_mul]
  rwa [hinner] at hsum

/-- Equivalence between entrywise `HasMultiIndexWeakDeriv` and `TauCeti.HasWeakFDerivOn` on an
open subset $U \subseteq \mathbb{R}^3$. -/
theorem hasWeakFDerivOn_iff_hasMultiIndexWeakDeriv (U : Opens Euclid3)
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3} :
    (∀ k : Fin 3, HasMultiIndexWeakDeriv (U : Set Euclid3) (unitMultiIndex k) u (fun x ↦ g x k)) ↔
      TauCeti.HasWeakFDerivOn volume U u (fun x ↦ innerSL ℝ (g x)) := by
  constructor
  · exact hasWeakFDerivOn_of_hasMultiIndexWeakDeriv₁
  · intro h k
    rw [hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn]
    have hline := h.hasWeakLineDerivOn (EuclideanSpace.single k 1)
    have heq : (fun x ↦ innerSL ℝ (g x) (EuclideanSpace.single k 1)) = fun x ↦ g x k := by
      ext x; simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    rwa [heq] at hline

/-- Construct an element of `TauCeti.W1p volume D p` for any $1 \le p$ from a real function and its
entrywise weak gradient in $L^p(D)$. -/
theorem exists_w1p_of_hasMultiIndexWeakDeriv_lp (D : Opens Euclid3) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3} (hu : MemLp u p (volume.restrict (D : Set Euclid3)))
    (hg : MemLp g p (volume.restrict (D : Set Euclid3)))
    (h : ∀ k : Fin 3,
      HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k) u (fun x ↦ g x k)) :
    ∃ U : TauCeti.W1p volume D p,
      TauCeti.W1p.value U =ᵐ[volume.restrict (D : Set Euclid3)] u ∧
      TauCeti.W1p.gradient U =ᵐ[volume.restrict (D : Set Euclid3)] g := by
  have hwf := hasWeakFDerivOn_of_hasMultiIndexWeakDeriv₁ h
  have hwf' : TauCeti.HasWeakFDerivOn volume D (hu.toLp u)
      (fun x ↦ innerSL ℝ (hg.toLp g x)) :=
    (hwf.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv
      (hg.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  exact ⟨TauCeti.W1p.mk (hu.toLp u) (hg.toLp g) hwf',
    by rw [TauCeti.W1p.value_mk]; exact hu.coeFn_toLp,
    by rw [TauCeti.W1p.gradient_mk]; exact hg.coeFn_toLp⟩

/-- Assemble a `TauCeti.W1p volume D 2` element from $L^2(D)$ membership and coordinate weak
partial derivatives. -/
theorem exists_w1p_of_hasMultiIndexWeakDeriv {D : Opens Euclid3} {u : Euclid3 → ℝ}
    {g : Euclid3 → Euclid3} (hu : MemLp u 2 (volume.restrict (D : Set Euclid3)))
    (hg : MemLp g 2 (volume.restrict (D : Set Euclid3)))
    (h : ∀ k : Fin 3,
      HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k) u (fun x ↦ g x k)) :
    ∃ U : TauCeti.W1p volume D 2,
      TauCeti.W1p.value U =ᵐ[volume.restrict (D : Set Euclid3)] u ∧
      TauCeti.W1p.gradient U =ᵐ[volume.restrict (D : Set Euclid3)] g :=
  exists_w1p_of_hasMultiIndexWeakDeriv_lp D hu hg h

/-- Extract coordinate weak partial derivatives from an element of `TauCeti.W1p volume D 2`. -/
theorem hasMultiIndexWeakDeriv_of_w1p {D : Opens Euclid3} (U : TauCeti.W1p volume D 2) (k : Fin 3) :
    HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k)
      (TauCeti.W1p.value U) (fun x ↦ TauCeti.W1p.gradient U x k) := by
  rw [hasMultiIndexWeakDeriv_unit_iff_hasWeakLineDerivOn]
  have hline := (TauCeti.W1p.hasWeakFDerivOn U).hasWeakLineDerivOn (EuclideanSpace.single k 1)
  have heq : (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient U x) (EuclideanSpace.single k 1)) =
      fun x ↦ TauCeti.W1p.gradient U x k := by
    ext x
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  rwa [heq] at hline

private lemma gradient_eq_classical_real {φ : Euclid3 → ℝ} (_hφ : ContDiff ℝ ∞ φ) (x : Euclid3) :
    ∇ φ x = WithLp.toLp 2 (fun k : Fin 3 ↦ partialDerivReal k φ x) := by
  ext k
  have h1 : (∇ φ x) k = ⟪∇ φ x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [h1, inner_gradient_left, ← partialDerivReal_apply]

/-- Smooth radial cutoff $\chi \in C_c^\infty(\mathbb{R}^3)$ with $0 \le \chi \le 1$,
$\chi \equiv 1$ on $\overline{B}(0, r_1)$, $\chi \equiv 0$ outside $B(0, r_2)$, and radial
invariance. -/
theorem exists_radial_smooth_cutoff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ∃ χ : Euclid3 → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ ball 0 r₂ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ r₁ → χ x = 1) ∧
      (∀ x, r₂ ≤ ‖x‖ → χ x = 0) ∧
      (∀ x y : Euclid3, ‖x‖ = ‖y‖ → χ x = χ y) := by
  let r₃ : ℝ := (r₁ + r₂) / 2
  have hr₁₃ : r₁ < r₃ := by dsimp [r₃]; linarith
  have hr₃₂ : r₃ < r₂ := by dsimp [r₃]; linarith
  have hden : 0 < r₃ ^ 2 - r₁ ^ 2 := by nlinarith
  let χ : Euclid3 → ℝ := fun x ↦ Real.smoothTransition ((r₃ ^ 2 - ‖x‖ ^ 2) / (r₃ ^ 2 - r₁ ^ 2))
  have hcd : ContDiff ℝ ∞ χ := by
    refine Real.smoothTransition.contDiff.comp ?_
    exact (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _
  have hzero_ge : ∀ x : Euclid3, r₃ ≤ ‖x‖ → χ x = 0 := fun x hx ↦ by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le
  have htsupp : tsupport χ ⊆ closedBall 0 r₃ := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [Function.mem_support] at hx
    rw [mem_closedBall_zero_iff]
    by_contra hnot
    exact hx (hzero_ge x (lt_of_not_ge hnot).le)
  refine ⟨χ, hcd, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r₃)
      ((subset_tsupport χ).trans htsupp),
    htsupp.trans (closedBall_subset_ball hr₃₂),
    fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x hx ↦ Real.smoothTransition.one_of_one_le
      ((one_le_div hden).mpr (by nlinarith [norm_nonneg x])),
    fun x hx ↦ hzero_ge x (hr₃₂.le.trans hx),
    fun x y hxy ↦ by simp only [χ, hxy]⟩

end WeakDerivBridge

/-! ### Part 2: Zero Dirichlet Trace Approximation and `TauCeti.W1p0` Bridges -/

section ZeroTraceBridge

/-- On a bounded open set $D \subseteq B(0, R)$, `HasZeroDirichletTraceOn D q u Du` yields a
sequence of test fields $\Phi_n \in C_c^\infty(D; \mathbb{C}^3)$ converging to $(u, Du)$ in
$W^{1,q}(D)$. -/
theorem hasZeroDirichletTraceOn_approx_on_bounded {D : Set Euclid3} {R q : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (htrace : HasZeroDirichletTraceOn D q u Du) :
    MemLp u (ENNReal.ofReal q) (volume.restrict D) ∧
    MemLp Du (ENNReal.ofReal q) (volume.restrict D) ∧
    ∃ Φseq : ℕ → Euclid3 → Vec3C,
      (∀ n : ℕ, IsSmoothCompactVec3TestOn D (Φseq n)) ∧
      Tendsto (fun n : ℕ ↦ sobolevW1qNormOn q D
        (fun x ↦ u x - Φseq n x)
        (fun x ↦ Du x - classicalGradVec3C (Φseq n) x)) atTop (𝓝 0) := by
  have hR1 : 0 < R + 1 := by linarith
  have htrunc : truncatedDomain D (R + 1) = D := by
    rw [truncatedDomain_def, inter_eq_left]
    exact hD_sub.trans (ball_subset_ball (by linarith))
  obtain ⟨hu_m, hDu_m, happrox⟩ := htrace (R + 1) hR1
  rw [htrunc] at hu_m hDu_m
  obtain ⟨ψ, hψ_cd, hψ_cs, hψ_sub, _, hψ_one, _, _⟩ :=
    exists_radial_smooth_cutoff hR (by linarith : R < R + 1)
  obtain ⟨Φseq, hΦ, htend⟩ := happrox ψ ⟨hψ_cs, hψ_cd, hψ_sub⟩
  rw [htrunc] at hΦ htend
  refine ⟨hu_m, hDu_m, Φseq, hΦ, htend.congr fun n ↦ ?_⟩
  have hψ_eq : ∀ x ∈ D, ψ x = 1 := fun x hx ↦ hψ_one x (mem_ball_zero_iff.mp (hD_sub hx)).le
  have hdψ_eq : ∀ x ∈ D, ∀ k : Fin 3, partialDerivReal k ψ x = 0 := by
    intro x hx k
    have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (hD_sub hx)] with y hy
      exact hψ_one y (mem_ball_zero_iff.mp hy).le
    rw [partialDerivReal_apply, hev.fderiv_eq, fderiv_const_apply]
    rfl
  have h1 : (fun x ↦ (ψ x : ℂ) • u x - Φseq n x) =ᵐ[volume.restrict D]
      fun x ↦ u x - Φseq n x :=
    (ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by simp [hψ_eq x hx])
  have h2 : (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
        u x p.1 * (partialDerivReal p.2 ψ x : ℂ) + (ψ x : ℂ) * Du x p -
          classicalGradVec3C (Φseq n) x p)) =ᵐ[volume.restrict D]
      fun x ↦ Du x - classicalGradVec3C (Φseq n) x :=
    (ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
      ext ⟨j, k⟩
      simp only [PiLp.sub_apply, hψ_eq x hx, hdψ_eq x hx k]
      simp)
  rw [sobolevW1qNormOn_def, sobolevW1qNormOn_def, lpNorm_congr_ae h1, lpNorm_congr_ae h2]

/-- On a bounded open set $D \subseteq B(0, R)$, `HasZeroDirichletTraceOn D 2 v Dv` yields a global
sequence $\Phi_n \in C_c^\infty(D; \mathbb{C}^3)$ converging to $(v, Dv)$ in $H^1(D)$. -/
theorem exists_smoothCompact_approx_of_hasZeroDirichletTraceOn {D : Set Euclid3} {R : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hDR : D ⊆ ball 0 R) {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn D 2 v Dv) :
    MemLp v 2 (volume.restrict D) ∧ MemLp Dv 2 (volume.restrict D) ∧
    ∃ Φseq : ℕ → Euclid3 → Vec3C,
      (∀ n, IsSmoothCompactVec3TestOn D (Φseq n)) ∧
      Tendsto (fun n ↦ sobolevW1qNormOn 2 D (v - Φseq n) (Dv - classicalGradVec3C (Φseq n)))
        atTop (𝓝 0) := by
  obtain ⟨hv, hDv, Φseq, hΦ, htend⟩ := hasZeroDirichletTraceOn_approx_on_bounded hD hR hDR htr
  rw [ENNReal.ofReal_ofNat] at hv hDv
  exact ⟨hv, hDv, Φseq, hΦ, htend⟩

private lemma contDiff_partialDerivReal {χ : Euclid3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (k : Fin 3) :
    ContDiff ℝ ∞ (partialDerivReal k χ) := by
  have hfd : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ χ x (EuclideanSpace.single k 1)) :=
    (hχ.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const
  rwa [show (fun x ↦ fderiv ℝ χ x (EuclideanSpace.single k 1)) = partialDerivReal k χ from
    funext fun x ↦ (partialDerivReal_apply k χ x).symm] at hfd

private lemma exists_bound_contDiff_and_partialDerivReal_on_compact {K : Set Euclid3}
    (hK : IsCompact K) {χ : Euclid3 → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ∃ M : ℝ, 0 < M ∧ (∀ x ∈ K, |χ x| ≤ M) ∧
      (∀ k : Fin 3, ∀ x ∈ K, |partialDerivReal k χ x| ≤ M) := by
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hχ.continuous.continuousOn
  choose M1 hM1 using fun k : Fin 3 ↦
    hK.exists_bound_of_continuousOn (contDiff_partialDerivReal hχ k).continuous.continuousOn
  let M : ℝ := max (max M₀ 0) (∑ k : Fin 3, max (M1 k) 0) + 1
  refine ⟨M, by positivity, fun x hx ↦ ?_, fun k x hx ↦ ?_⟩
  · have h0 := hM₀ x hx; rw [Real.norm_eq_abs] at h0
    linarith [le_max_left M₀ 0, le_max_left (max M₀ 0) (∑ k : Fin 3, max (M1 k) 0)]
  · have h0 := hM1 k x hx; rw [Real.norm_eq_abs] at h0
    have h2 : max (M1 k) 0 ≤ ∑ l : Fin 3, max (M1 l) 0 :=
      Finset.single_le_sum (fun l _ ↦ le_max_right (M1 l) 0) (Finset.mem_univ k)
    linarith [le_max_left (M1 k) 0, le_max_right (max M₀ 0) (∑ l : Fin 3, max (M1 l) 0)]

private lemma tendsto_sobolevW1qNormOn_smul_smooth {D D' : Set Euclid3} {q M : ℝ}
    (hq : 1 ≤ q) (hsub : D' ⊆ D) (hM : 0 < M)
    {χ : Euclid3 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_bd : ∀ᵐ x ∂volume.restrict D', |χ x| ≤ M)
    (hdχ_bd : ∀ k : Fin 3, ∀ᵐ x ∂volume.restrict D', |partialDerivReal k χ x| ≤ M)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict D))
    {Φseq : ℕ → Euclid3 → Vec3C} (hΦ : ∀ n : ℕ, IsSmoothCompactVec3TestOn D (Φseq n))
    (htend : Tendsto (fun n : ℕ ↦ sobolevW1qNormOn q D
      (fun x ↦ u x - Φseq n x)
      (fun x ↦ Du x - classicalGradVec3C (Φseq n) x)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ sobolevW1qNormOn q D'
      (fun x ↦ (χ x : ℂ) • u x - (χ x : ℂ) • Φseq n x)
      (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
        u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
          classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p))) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (fact_one_le_ofReal hq).out
  have hres : volume.restrict D' ≤ volume.restrict D := Measure.restrict_mono hsub le_rfl
  have hcd_pd := contDiff_partialDerivReal hχ_cd
  have hle : ∀ n : ℕ, sobolevW1qNormOn q D'
      (fun x ↦ (χ x : ℂ) • u x - (χ x : ℂ) • Φseq n x)
      (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
        u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
          classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p)) ≤
      (10 * M) * sobolevW1qNormOn q D
        (fun x ↦ u x - Φseq n x) (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) := by
    intro n
    obtain ⟨hΦ_m, hdΦ_m, _⟩ := memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) (ENNReal.ofReal q)
      (U := D)
    have hdiff_u : MemLp (fun x ↦ u x - Φseq n x) (ENNReal.ofReal q) (volume.restrict D) :=
      hu.sub hΦ_m
    have hdiff_Du : MemLp (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) (ENNReal.ofReal q)
        (volume.restrict D) := hDu.sub hdΦ_m
    have hprod_grad (x : Euclid3) (p : Fin 3 × Fin 3) :
        classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p =
          Φseq n x p.1 * (partialDerivReal p.2 χ x : ℂ) +
            (χ x : ℂ) * classicalGradVec3C (Φseq n) x p := by
      have hd (g : Euclid3 → ℝ) (hg : ContDiff ℝ ∞ g) :
          partialDerivReal p.2 (fun y ↦ χ y * g y) x =
            g x * partialDerivReal p.2 χ x + χ x * partialDerivReal p.2 g x := by
        rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply,
          fderiv_fun_mul (hχ_cd.differentiable (by simp) x) (hg.differentiable (by simp) x)]
        simp; ring
      simp only [classicalGradVec3C_apply,
        show (fun y ↦ (((χ y : ℂ) • Φseq n y) p.1).re) =
            fun y ↦ χ y * (Φseq n y p.1).re by ext; simp,
        show (fun y ↦ (((χ y : ℂ) • Φseq n y) p.1).im) =
            fun y ↦ χ y * (Φseq n y p.1).im by ext; simp,
        hd _ (hΦ n p.1).1.2.1, hd _ (hΦ n p.1).2.2.1]
      rw [← Complex.re_add_im (Φseq n x p.1)]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      push_cast; ring
    have hu_bd_mem : MemLp (fun x ↦ M • ‖u x - Φseq n x‖) (ENNReal.ofReal q)
        (volume.restrict D) := hdiff_u.norm.const_smul M
    have hsum_mem : MemLp (fun x ↦ (9 * M) • (‖u x - Φseq n x‖ +
        ‖Du x - classicalGradVec3C (Φseq n) x‖)) (ENNReal.ofReal q) (volume.restrict D) :=
      (hdiff_u.norm.add hdiff_Du.norm).const_smul (9 * M)
    have hχc_sm : AEStronglyMeasurable (fun x ↦ (χ x : ℂ)) (volume.restrict D') :=
      (Complex.continuous_ofReal.comp hχ_cd.continuous).aestronglyMeasurable
    have hn1 : lpNorm (fun x ↦ (χ x : ℂ) • u x - (χ x : ℂ) • Φseq n x) (ENNReal.ofReal q)
        (volume.restrict D') ≤
        M * lpNorm (fun x ↦ u x - Φseq n x) (ENNReal.ofReal q) (volume.restrict D) := by
      have hsm1 : AEStronglyMeasurable (fun x ↦ (χ x : ℂ) • u x - (χ x : ℂ) • Φseq n x)
          (volume.restrict D') :=
        (hχc_sm.smul (hu.mono_measure hres).aestronglyMeasurable).sub
          (hχc_sm.smul (hΦ_m.mono_measure hres).aestronglyMeasurable)
      have hmono := lpNorm_mono_of_ae_le hsm1 (hu_bd_mem.mono_measure hres)
        (hχ_bd.mono fun x hx ↦ by
          rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hM.le (norm_nonneg _)), ← smul_sub,
            norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      refine hmono.trans ?_
      change _ ≤ M * lpNorm (fun x ↦ u x - Φseq n x) (ENNReal.ofReal q) (volume.restrict D)
      refine (ENNReal.toReal_mono hu_bd_mem.eLpNorm_ne_top
        (eLpNorm_mono_measure _ hres)).trans ?_
      change lpNorm (fun x ↦ M • ‖u x - Φseq n x‖) (ENNReal.ofReal q) (volume.restrict D) ≤ _
      rw [lpNorm_const_smul_eq, Real.norm_of_nonneg hM.le,
        lpNorm_norm_eq hdiff_u.aestronglyMeasurable]
    have hn2 : lpNorm (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
            classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p)) (ENNReal.ofReal q)
          (volume.restrict D') ≤
        (9 * M) * (lpNorm (fun x ↦ u x - Φseq n x) (ENNReal.ofReal q) (volume.restrict D) +
          lpNorm (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) (ENNReal.ofReal q)
            (volume.restrict D)) := by
      have hdiff_p (x : Euclid3) (p : Fin 3 × Fin 3) :
          u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
              classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p =
            (u x - Φseq n x) p.1 * (partialDerivReal p.2 χ x : ℂ) +
              (χ x : ℂ) * (Du x - classicalGradVec3C (Φseq n) x) p := by
        rw [hprod_grad x p]; simp only [PiLp.sub_apply]; ring
      have hsm2 : AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
            classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p)) (volume.restrict D') := by
        refine aestronglyMeasurable_piLp fun p ↦ ?_
        change AEStronglyMeasurable (fun x ↦ u x p.1 * (partialDerivReal p.2 χ x : ℂ) +
          (χ x : ℂ) * Du x p - classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p) _
        simp_rw [hdiff_p]
        exact ((memLp_piLp_apply (hdiff_u.mono_measure hres) p.1).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp (hcd_pd p.2).continuous).aestronglyMeasurable).add
          (hχc_sm.mul (memLp_piLp_apply (hdiff_Du.mono_measure hres) p).aestronglyMeasurable)
      have hae_all : ∀ᵐ x ∂volume.restrict D',
          |χ x| ≤ M ∧ ∀ k : Fin 3, |partialDerivReal k χ x| ≤ M :=
        hχ_bd.and (ae_all_iff.mpr hdχ_bd)
      have hmono := lpNorm_mono_of_ae_le hsm2 (hsum_mem.mono_measure hres)
        (hae_all.mono fun x ⟨hx, hdx⟩ ↦ by
          rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (by positivity)
            (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
          refine (piLp_norm_le_sum _).trans ?_
          have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3 × Fin 3))) fun p _ ↦
            by
              change ‖u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p -
                  classicalGradVec3C (fun y ↦ (χ y : ℂ) • Φseq n y) x p‖ ≤
                M * (‖u x - Φseq n x‖ + ‖Du x - classicalGradVec3C (Φseq n) x‖)
              rw [hdiff_p]
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs]
              have ha := mul_le_mul (hdx p.2) (PiLp.norm_apply_le (u x - Φseq n x) p.1)
                (norm_nonneg ((u x - Φseq n x) p.1)) hM.le
              have hb := mul_le_mul hx
                (PiLp.norm_apply_le (Du x - classicalGradVec3C (Φseq n) x) p)
                (norm_nonneg ((Du x - classicalGradVec3C (Φseq n) x) p)) hM.le
              linarith
          simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hsum)
      refine (hmono.trans (ENNReal.toReal_mono hsum_mem.eLpNorm_ne_top
        (eLpNorm_mono_measure _ hres))).trans ?_
      change lpNorm (fun x ↦ (9 * M) • (‖u x - Φseq n x‖ +
        ‖Du x - classicalGradVec3C (Φseq n) x‖)) (ENNReal.ofReal q) (volume.restrict D) ≤ _
      rw [lpNorm_const_smul_eq, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htri := lpNorm_add_le_of_memLp hp1 hdiff_u.norm hdiff_Du.norm
      rwa [lpNorm_norm_eq hdiff_u.aestronglyMeasurable,
        lpNorm_norm_eq hdiff_Du.aestronglyMeasurable] at htri
    rw [sobolevW1qNormOn_def, sobolevW1qNormOn_def]
    have hnn1 : 0 ≤ lpNorm (fun x ↦ u x - Φseq n x) (ENNReal.ofReal q) (volume.restrict D) :=
      ENNReal.toReal_nonneg
    have hnn2 : 0 ≤ lpNorm (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) (ENNReal.ofReal q)
        (volume.restrict D) := ENNReal.toReal_nonneg
    nlinarith
  refine squeeze_zero (fun n ↦ sobolevW1qNormOn_nonneg _ _ _ _) hle ?_
  simpa using htend.const_mul (10 * M)

/-- Conversely, approximation by $C_c^\infty(D; \mathbb{C}^3)$ in $W^{1,q}(D)$ implies
`HasZeroDirichletTraceOn D q u Du` for any $1 \le q$ and open $D \subseteq \mathbb{R}^3$. -/
theorem hasZeroDirichletTraceOn_of_approx {D : Set Euclid3} {q : ℝ}
    (hq : 1 ≤ q) {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict D))
    (Φseq : ℕ → Euclid3 → Vec3C)
    (hΦ : ∀ n : ℕ, IsSmoothCompactVec3TestOn D (Φseq n))
    (htend : Tendsto (fun n : ℕ ↦ sobolevW1qNormOn q D
      (fun x ↦ u x - Φseq n x)
      (fun x ↦ Du x - classicalGradVec3C (Φseq n) x)) atTop (𝓝 0)) :
    HasZeroDirichletTraceOn D q u Du := by
  intro R _
  have hsub : truncatedDomain D R ⊆ D := truncatedDomain_subset D R
  have hres : volume.restrict (truncatedDomain D R) ≤ volume.restrict D :=
    Measure.restrict_mono hsub le_rfl
  refine ⟨hu.mono_measure hres, hDu.mono_measure hres, fun ψ hψ ↦ ?_⟩
  refine ⟨fun n x ↦ (ψ x : ℂ) • Φseq n x, fun n j ↦ ?_, ?_⟩
  · rw [isSmoothCompactComplexTestOn_iff,
      show (fun x ↦ (((ψ x : ℂ) • Φseq n x) j).re) = fun x ↦ ψ x * (Φseq n x j).re by
        ext; simp,
      show (fun x ↦ (((ψ x : ℂ) • Φseq n x) j).im) = fun x ↦ ψ x * (Φseq n x j).im by
        ext; simp]
    refine ⟨⟨hψ.1.mul_right, hψ.2.1.mul (hΦ n j).1.2.1, ?_⟩,
      ⟨hψ.1.mul_right, hψ.2.1.mul (hΦ n j).2.2.1, ?_⟩⟩ <;> rw [truncatedDomain_def]
    · exact subset_inter (tsupport_mul_subset_right.trans (hΦ n j).1.2.2)
        (tsupport_mul_subset_left.trans hψ.2.2)
    · exact subset_inter (tsupport_mul_subset_right.trans (hΦ n j).2.2.2)
        (tsupport_mul_subset_left.trans hψ.2.2)
  · obtain ⟨M, hM, hψ_K, hdψ_K⟩ :=
      exists_bound_contDiff_and_partialDerivReal_on_compact hψ.1.isCompact hψ.2.1
    have hψ_bd (x : Euclid3) : |ψ x| ≤ M := by
      by_cases hx : x ∈ tsupport ψ
      · exact hψ_K x hx
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact hM.le
    have hdψ_bd (k : Fin 3) (x : Euclid3) : |partialDerivReal k ψ x| ≤ M := by
      by_cases hx : x ∈ tsupport (partialDerivReal k ψ)
      · exact hdψ_K k x (tsupport_partialDerivReal_subset k ψ hx)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact hM.le
    exact tendsto_sobolevW1qNormOn_smul_smooth hq hsub hM hψ.2.1
      (Eventually.of_forall hψ_bd) (fun k ↦ Eventually.of_forall (hdψ_bd k)) hu hDu hΦ htend

/-- Conversely, if $(v, Dv) \in L^2(D)$ is the $H^1(D)$-limit of a sequence in
$C_c^\infty(D; \mathbb{C}^3)$, then `HasZeroDirichletTraceOn D 2 v Dv` holds. -/
theorem hasZeroDirichletTraceOn_of_smoothCompact_approx {D : Set Euclid3}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : MemLp v 2 (volume.restrict D)) (hDv : MemLp Dv 2 (volume.restrict D))
    {Φseq : ℕ → Euclid3 → Vec3C} (hΦ : ∀ n, IsSmoothCompactVec3TestOn D (Φseq n))
    (htend : Tendsto (fun n ↦ sobolevW1qNormOn 2 D (v - Φseq n) (Dv - classicalGradVec3C (Φseq n)))
      atTop (𝓝 0)) :
    HasZeroDirichletTraceOn D 2 v Dv := by
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  exact hasZeroDirichletTraceOn_of_approx (by norm_num) (h2eq ▸ hv) (h2eq ▸ hDv) Φseq hΦ htend

private lemma exists_w1p0_of_seq_tendsto {Ωo : Opens Euclid3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Euclid3 → ℝ} {g : Euclid3 → Euclid3} {fseq : ℕ → Euclid3 → ℝ}
    (hf : MemLp f p (volume.restrict (Ωo : Set Euclid3)))
    (hg : MemLp g p (volume.restrict (Ωo : Set Euclid3)))
    (hfseq : ∀ n, IsSmoothCompactSupportedOn (Ωo : Set Euclid3) (fseq n))
    (htf : Tendsto (fun n ↦ eLpNorm (f - fseq n) p (volume.restrict (Ωo : Set Euclid3)))
      atTop (𝓝 0))
    (htg : Tendsto
      (fun n ↦ eLpNorm (g - fun x ↦ WithLp.toLp 2 fun k ↦ partialDerivReal k (fseq n) x)
        p (volume.restrict (Ωo : Set Euclid3))) atTop (𝓝 0)) :
    ∃ U : TauCeti.W1p0 volume Ωo p,
      TauCeti.W1p.value (U : TauCeti.W1p volume Ωo p) =ᵐ[volume.restrict (Ωo : Set Euclid3)] f ∧
      TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo p) =ᵐ[volume.restrict (Ωo : Set Euclid3)]
        g := by
  let φ : ℕ → 𝓓(Ωo, ℝ) := fun n ↦ ⟨fseq n, (hfseq n).2.1, (hfseq n).1, (hfseq n).2.2⟩
  let Un : ℕ → TauCeti.W1p volume Ωo p := fun n ↦ TauCeti.W1p.ofTestFunctionₗ volume Ωo p (φ n)
  have hval_tend : Tendsto (fun n ↦ TauCeti.W1p.value (Un n)) atTop (𝓝 (hf.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hf]
    have heq : ∀ n, eLpNorm (⇑(TauCeti.W1p.value (Un n)) - f) p
        (volume.restrict (Ωo : Set Euclid3)) =
        eLpNorm (f - fseq n) p (volume.restrict (Ωo : Set Euclid3)) := fun n ↦ by
      rw [← eLpNorm_neg]
      refine eLpNorm_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ωo) (p := p)
        (φ n)] with x hx
      change -(TauCeti.W1p.value (Un n) x - f x) = f x - fseq n x
      rw [hx]
      change -(fseq n x - f x) = f x - fseq n x
      ring
    simpa only [heq] using htf
  have hgrad_tend : Tendsto (fun n ↦ TauCeti.W1p.gradient (Un n)) atTop (𝓝 (hg.toLp g)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hg]
    have heq : ∀ n, eLpNorm (⇑(TauCeti.W1p.gradient (Un n)) - g) p
        (volume.restrict (Ωo : Set Euclid3)) =
        eLpNorm (g - fun x ↦ WithLp.toLp 2 fun k ↦ partialDerivReal k (fseq n) x) p
          (volume.restrict (Ωo : Set Euclid3)) := fun n ↦ by
      rw [← eLpNorm_neg]
      refine eLpNorm_congr_ae ?_
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ωo) p
        (φ n)] with x hx
      change -(TauCeti.W1p.gradient (Un n) x - g x) =
        g x - WithLp.toLp 2 fun k ↦ partialDerivReal k (fseq n) x
      rw [show TauCeti.W1p.gradient (Un n) = TauCeti.gradientTestFunctionLp p (φ n) from
        TauCeti.W1p.gradient_ofTestFunctionₗ (φ n), hx]
      change -(∇ (fseq n) x - g x) = g x - WithLp.toLp 2 fun k ↦ partialDerivReal k (fseq n) x
      rw [gradient_eq_classical_real (hfseq n).2.1 x]
      abel
    simpa only [heq] using htg
  have hcauchy_val : CauchySeq (fun n ↦ TauCeti.W1p.value (Un n)) := hval_tend.cauchySeq
  have hcauchy_grad : CauchySeq (fun n ↦ TauCeti.W1p.gradient (Un n)) := hgrad_tend.cauchySeq
  have hcauchy : CauchySeq Un := by
    rw [Metric.cauchySeq_iff] at hcauchy_val hcauchy_grad ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hcauchy_val (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hcauchy_grad (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have h1 := hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have h2 := hN₂ m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    rw [dist_eq_norm] at h1 h2 ⊢
    have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (Un m - Un n)
    rw [map_sub, map_sub] at hle
    linarith
  obtain ⟨U, hU_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hU_mem : U ∈ TauCeti.w1p0Submodule volume Ωo p :=
    (TauCeti.w1p0Submodule volume Ωo p).isClosed.mem_of_tendsto hU_tend
      (Eventually.of_forall fun n ↦ TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ n))
  have hU_val_t : Tendsto (fun n ↦ TauCeti.W1p.value (Un n)) atTop (𝓝 (TauCeti.W1p.value U)) :=
    ((TauCeti.W1p.value (mu := volume) (Omega := Ωo) (p := p)).continuous.tendsto U).comp hU_tend
  have hU_grad_t : Tendsto (fun n ↦ TauCeti.W1p.gradient (Un n)) atTop
      (𝓝 (TauCeti.W1p.gradient U)) :=
    ((TauCeti.W1p.gradient (mu := volume) (Omega := Ωo) (p := p)).continuous.tendsto U).comp
      hU_tend
  have hU_val : TauCeti.W1p.value U = hf.toLp f := tendsto_nhds_unique hU_val_t hval_tend
  have hU_grad : TauCeti.W1p.gradient U = hg.toLp g := tendsto_nhds_unique hU_grad_t hgrad_tend
  exact ⟨⟨U, hU_mem⟩, by rw [hU_val]; exact hf.coeFn_toLp, by rw [hU_grad]; exact hg.coeFn_toLp⟩

private lemma exists_w1p0_proj_of_seq {Ωo : Opens Euclid3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {Φseq : ℕ → Euclid3 → Vec3C}
    (hv_mem : MemLp v p (volume.restrict (Ωo : Set Euclid3)))
    (hDv_mem : MemLp Dv p (volume.restrict (Ωo : Set Euclid3)))
    (ht_v : Tendsto (fun n ↦ eLpNorm (v - Φseq n) p (volume.restrict (Ωo : Set Euclid3)))
      atTop (𝓝 0))
    (ht_Dv : Tendsto
      (fun n ↦ eLpNorm (Dv - classicalGradVec3C (Φseq n)) p (volume.restrict (Ωo : Set Euclid3)))
      atTop (𝓝 0))
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖)
    (hL_test : ∀ n j, IsSmoothCompactSupportedOn (Ωo : Set Euclid3) (fun x ↦ L (Φseq n x j)))
    (hL_grad : ∀ n x j k,
      L (classicalGradVec3C (Φseq n) x (j, k)) = partialDerivReal k (fun y ↦ L (Φseq n y j)) x)
    (j : Fin 3) :
    ∃ U : TauCeti.W1p0 volume Ωo p,
      TauCeti.W1p.value (U : TauCeti.W1p volume Ωo p) =ᵐ[volume.restrict (Ωo : Set Euclid3)]
        (fun x ↦ L (v x j)) ∧
      TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo p) =ᵐ[volume.restrict (Ωo : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ L (Dv x (j, k))) := by
  let μD := volume.restrict (Ωo : Set Euclid3)
  have hmem_f : MemLp (fun x ↦ L (v x j)) p μD :=
    L.comp_memLp' (memLp_piLp_apply hv_mem j)
  have hmem_g : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ L (Dv x (j, k))) p μD :=
    memLp_piLp_iff.mpr fun k ↦ L.comp_memLp' (memLp_piLp_apply hDv_mem (j, k))
  refine exists_w1p0_of_seq_tendsto (Ωo := Ωo) hmem_f hmem_g (fun n ↦ hL_test n j) ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_v (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_mono (hmem_f.aestronglyMeasurable.sub
        (hL_test n j).2.1.continuous.aestronglyMeasurable) fun x ↦ ?_
    change ‖L (v x j) - L (Φseq n x j)‖ ≤ ‖(v - Φseq n) x‖
    rw [← map_sub, Real.norm_eq_abs]
    exact (hL ((v - Φseq n) x j)).trans (PiLp.norm_apply_le _ j)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_Dv (fun _ ↦ zero_le)
      fun n ↦ ?_
    have hmeas_dφ : AEStronglyMeasurable
        (fun x ↦ (WithLp.toLp 2 fun k : Fin 3 ↦ partialDerivReal k (fun y ↦ L (Φseq n y j)) x :
          Euclid3)) μD :=
      aestronglyMeasurable_piLp fun k ↦
        ((hL_test n j).partialDerivReal k).2.1.continuous.aestronglyMeasurable
    refine eLpNorm_mono (hmem_g.aestronglyMeasurable.sub hmeas_dφ) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
      (Finset.single_le_sum
        (f := fun i : Fin 3 ↦ ∑ k : Fin 3, ‖(Dv - classicalGradVec3C (Φseq n)) x (i, k)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    have hdiff : L (Dv x (j, k)) - partialDerivReal k (fun y ↦ L (Φseq n y j)) x =
        L ((Dv - classicalGradVec3C (Φseq n)) x (j, k)) := by
      rw [← hL_grad n x j k, ← map_sub]; rfl
    simpa only [Pi.sub_apply, PiLp.sub_apply, PiLp.toLp_apply, hdiff, Real.norm_eq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
        (hL ((Dv - classicalGradVec3C (Φseq n)) x (j, k)))

private lemma exists_w1p0_of_hasZeroDirichletTraceOn_aux {D : Set Euclid3} (hD : IsOpen D)
    (hbdd : Bornology.IsBounded D) {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ}
    (hpq : ENNReal.ofReal q = p) {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn D q v Dv) :
    MemLp v p (volume.restrict D) ∧ MemLp Dv p (volume.restrict D) ∧
    ∃ (uRe uIm : Fin 3 → TauCeti.W1p0 volume ⟨D, hD⟩ p),
      ∀ j : Fin 3,
        (TauCeti.W1p.value (uRe j : TauCeti.W1p volume ⟨D, hD⟩ p) =ᵐ[volume.restrict D]
          fun x ↦ (v x j).re) ∧
        (TauCeti.W1p.value (uIm j : TauCeti.W1p volume ⟨D, hD⟩ p) =ᵐ[volume.restrict D]
          fun x ↦ (v x j).im) ∧
        (TauCeti.W1p.gradient (uRe j : TauCeti.W1p volume ⟨D, hD⟩ p) =ᵐ[volume.restrict D]
          fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).re) ∧
        (TauCeti.W1p.gradient (uIm j : TauCeti.W1p volume ⟨D, hD⟩ p) =ᵐ[volume.restrict D]
          fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).im) := by
  let Ωo : Opens Euclid3 := ⟨D, hD⟩
  let μD := volume.restrict (Ωo : Set Euclid3)
  obtain ⟨R, hDR⟩ := hbdd.subset_ball 0
  have hR : 0 < max R 1 := by positivity
  have hDR' : D ⊆ ball 0 (max R 1) := hDR.trans (ball_subset_ball (le_max_left _ _))
  obtain ⟨hv_mem, hDv_mem, Φseq, hΦ, htend⟩ :=
    hasZeroDirichletTraceOn_approx_on_bounded hD hR hDR' htr
  rw [hpq] at hv_mem hDv_mem
  have ht_v : Tendsto (fun n ↦ eLpNorm (fun x ↦ v x - Φseq n x) p μD) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ lpNorm (fun x ↦ v x - Φseq n x) p μD) atTop (𝓝 0) := by
      rw [← hpq]
      exact squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ by
        rw [sobolevW1qNormOn_def]; exact le_add_of_nonneg_right lpNorm_nonneg) htend
    have hfin : ∀ n, eLpNorm (fun x ↦ v x - Φseq n x) p μD ≠ ⊤ := fun n ↦
      (hv_mem.sub (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) _).1).eLpNorm_ne_top
    exact (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).mp (by simpa [lpNorm] using h1)
  have ht_Dv : Tendsto (fun n ↦ eLpNorm (fun x ↦ Dv x - classicalGradVec3C (Φseq n) x) p μD)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ lpNorm (fun x ↦ Dv x - classicalGradVec3C (Φseq n) x) p μD)
        atTop (𝓝 0) := by
      rw [← hpq]
      exact squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ by
        rw [sobolevW1qNormOn_def]; exact le_add_of_nonneg_left lpNorm_nonneg) htend
    have hfin : ∀ n, eLpNorm (fun x ↦ Dv x - classicalGradVec3C (Φseq n) x) p μD ≠ ⊤ := fun n ↦
      (hDv_mem.sub (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) _).2.1).eLpNorm_ne_top
    exact (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).mp (by simpa [lpNorm] using h1)
  have hre_ex := fun j ↦ exists_w1p0_proj_of_seq (Ωo := Ωo) hv_mem hDv_mem ht_v ht_Dv
    Complex.reCLM Complex.abs_re_le_norm (fun n k ↦ (hΦ n k).1)
    (fun n x i k ↦ by simp [classicalGradVec3C_apply]) j
  have him_ex := fun j ↦ exists_w1p0_proj_of_seq (Ωo := Ωo) hv_mem hDv_mem ht_v ht_Dv
    Complex.imCLM Complex.abs_im_le_norm (fun n k ↦ (hΦ n k).2)
    (fun n x i k ↦ by simp [classicalGradVec3C_apply]) j
  choose uRe huRe using hre_ex
  choose uIm huIm using him_ex
  exact ⟨hv_mem, hDv_mem, uRe, uIm, fun j ↦ ⟨(huRe j).1, (huIm j).1, (huRe j).2, (huIm j).2⟩⟩

/-- Bridge from `HasZeroDirichletTraceOn D q v Dv` ($1 \le q$) on a bounded open set $D$ to
$L^q(D)$ membership and real/imaginary coordinate elements in `TauCeti.W1p0 volume ⟨D, hD⟩`. -/
theorem exists_w1p0_of_hasZeroDirichletTraceOn_lp {D : Set Euclid3} (hD : IsOpen D)
    (hbdd : Bornology.IsBounded D) {q : ℝ} (hq : 1 ≤ q)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn D q v Dv) :
    have : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq⟩
    MemLp v (ENNReal.ofReal q) (volume.restrict D) ∧
    MemLp Dv (ENNReal.ofReal q) (volume.restrict D) ∧
    ∃ (uRe uIm : Fin 3 → TauCeti.W1p0 volume ⟨D, hD⟩ (ENNReal.ofReal q)),
      ∀ j : Fin 3,
        (TauCeti.W1p.value (uRe j : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal q)) =ᵐ[
            volume.restrict D]
          fun x ↦ (v x j).re) ∧
        (TauCeti.W1p.value (uIm j : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal q)) =ᵐ[
            volume.restrict D]
          fun x ↦ (v x j).im) ∧
        (TauCeti.W1p.gradient (uRe j : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal q)) =ᵐ[
            volume.restrict D]
          fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).re) ∧
        (TauCeti.W1p.gradient (uIm j : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal q)) =ᵐ[
            volume.restrict D]
          fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).im) :=
  letI : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq
  exists_w1p0_of_hasZeroDirichletTraceOn_aux hD hbdd rfl htr

/-- Bridge from `HasZeroDirichletTraceOn D 2 v Dv` on a bounded open set $D$ to real/imaginary
coordinate elements in `TauCeti.W1p0 volume ⟨D, hD⟩ 2`. -/
theorem exists_w1p0_of_hasZeroDirichletTraceOn {D : Set Euclid3} (hD : IsOpen D)
    (hbdd : Bornology.IsBounded D) {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn D 2 v Dv) :
    ∃ (uRe uIm : Fin 3 → TauCeti.W1p0 volume ⟨D, hD⟩ 2),
      ∀ j : Fin 3,
        (TauCeti.W1p.value (uRe j : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[volume.restrict D]
          fun x ↦ (v x j).re) ∧
        (TauCeti.W1p.value (uIm j : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[volume.restrict D]
          fun x ↦ (v x j).im) ∧
        (TauCeti.W1p.gradient (uRe j : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[volume.restrict D]
          fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).re) ∧
        (TauCeti.W1p.gradient (uIm j : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[volume.restrict D]
          fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).im) :=
  (exists_w1p0_of_hasZeroDirichletTraceOn_aux hD hbdd (by norm_num) htr).2.2

/-- Every zero-Dirichlet-trace pair `(v, Dv)` on a bounded open set $D$ has
`HasWeakSpatialGradVec D v Dv`. -/
theorem hasWeakSpatialGradVec_of_hasZeroDirichletTraceOn {D : Set Euclid3} (hD : IsOpen D)
    (hbdd : Bornology.IsBounded D) {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn D 2 v Dv) : HasWeakSpatialGradVec D v Dv := by
  obtain ⟨uRe, uIm, hu⟩ := exists_w1p0_of_hasZeroDirichletTraceOn hD hbdd htr
  intro j k
  obtain ⟨hvRe, hvIm, hDvRe, hDvIm⟩ := hu j
  refine ⟨(hasMultiIndexWeakDeriv_of_w1p (uRe j : TauCeti.W1p volume ⟨D, hD⟩ 2) k).congr_ae hvRe
      (hDvRe.mono fun x hx ↦ congrArg (fun w : Euclid3 ↦ w k) hx),
    (hasMultiIndexWeakDeriv_of_w1p (uIm j : TauCeti.W1p volume ⟨D, hD⟩ 2) k).congr_ae hvIm
      (hDvIm.mono fun x hx ↦ congrArg (fun w : Euclid3 ↦ w k) hx)⟩

private lemma hasZeroDirichletTraceOn_of_w1p0_aux {D : Set Euclid3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {q : ℝ} (hD : IsOpen D) (hq : 1 ≤ q) (hpq : ENNReal.ofReal q = p)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hu : MemLp u p (volume.restrict D)) (hDu : MemLp Du p (volume.restrict D))
    (hw : ∀ j : Fin 3,
      (∃ w : TauCeti.W1p volume ⟨D, hD⟩ p,
        w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ p ∧
        TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ (u x j).re) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Du x (j, k)).re)) ∧
      (∃ w : TauCeti.W1p volume ⟨D, hD⟩ p,
        w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ p ∧
        TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ (u x j).im) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Du x (j, k)).im))) :
    HasZeroDirichletTraceOn D q u Du := by
  let U : Opens Euclid3 := ⟨D, hD⟩
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  choose w_re hw_re_mem hw_re_v hw_re_g using fun j ↦ (hw j).1
  choose w_im hw_im_mem hw_im_v hw_im_g using fun j ↦ (hw j).2
  have hseq (w : TauCeti.W1p volume U p) (hm : w ∈ TauCeti.w1p0Submodule volume U p) (n : ℕ) :
      ∃ φ : 𝓓(U, ℝ), ‖w - TauCeti.W1p.ofTestFunctionₗ volume U p φ‖ < 1 / ((n : ℝ) + 1) := by
    rw [← SetLike.mem_coe, TauCeti.coe_w1p0Submodule, Metric.mem_closure_iff] at hm
    obtain ⟨_, ⟨φ, rfl⟩, hlt⟩ := hm (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, by rwa [← dist_eq_norm]⟩
  choose φ_re hφ_re using fun j n ↦ hseq (w_re j) (hw_re_mem j) n
  choose φ_im hφ_im using fun j n ↦ hseq (w_im j) (hw_im_mem j) n
  let Φseq : ℕ → Euclid3 → Vec3C := fun n x ↦
    WithLp.toLp 2 fun j : Fin 3 ↦ ((φ_re j n : Euclid3 → ℝ) x : ℂ) +
      Complex.I * ((φ_im j n : Euclid3 → ℝ) x : ℂ)
  have hΦ_re (n : ℕ) (j : Fin 3) (x : Euclid3) :
      (Φseq n x j).re = (φ_re j n : Euclid3 → ℝ) x := by simp [Φseq]
  have hΦ_im (n : ℕ) (j : Fin 3) (x : Euclid3) :
      (Φseq n x j).im = (φ_im j n : Euclid3 → ℝ) x := by simp [Φseq]
  have hΦ (n : ℕ) : IsSmoothCompactVec3TestOn D (Φseq n) := fun j ↦ by
    rw [isSmoothCompactComplexTestOn_iff,
      show (fun x ↦ (Φseq n x j).re) = (φ_re j n : Euclid3 → ℝ) from funext (hΦ_re n j),
      show (fun x ↦ (Φseq n x j).im) = (φ_im j n : Euclid3 → ℝ) from funext (hΦ_im n j)]
    exact ⟨⟨(φ_re j n).hasCompactSupport, (φ_re j n).contDiff, (φ_re j n).tsupport_subset⟩,
      ⟨(φ_im j n).hasCompactSupport, (φ_im j n).contDiff, (φ_im j n).tsupport_subset⟩⟩
  refine hasZeroDirichletTraceOn_of_approx hq (hpq ▸ hu) (hpq ▸ hDu) Φseq hΦ ?_
  have hv_norm (z : TauCeti.W1p volume U p) :
      lpNorm (TauCeti.W1p.value z) p (volume.restrict D) = ‖TauCeti.W1p.value z‖ := by
    rw [Lp.norm_def, lpNorm]; dsimp only [U, Opens.coe_mk]
  have hg_norm (z : TauCeti.W1p volume U p) :
      lpNorm (TauCeti.W1p.gradient z) p (volume.restrict D) = ‖TauCeti.W1p.gradient z‖ := by
    rw [Lp.norm_def, lpNorm]; dsimp only [U, Opens.coe_mk]
  have hg_mem (z : TauCeti.W1p volume U p) :
      MemLp (TauCeti.W1p.gradient z) p (volume.restrict D) := by
    simpa only [U, Opens.coe_mk] using Lp.memLp (TauCeti.W1p.gradient z)
  have hval_proj (n : ℕ) (j : Fin 3) (L : ℂ →L[ℝ] ℝ) (w : TauCeti.W1p volume U p)
      (φ : 𝓓(U, ℝ)) (hw_v : TauCeti.W1p.value w =ᵐ[volume.restrict D] fun x ↦ L (u x j))
      (hΦL : ∀ x, L (Φseq n x j) = (φ : Euclid3 → ℝ) x)
      (hφ : ‖w - TauCeti.W1p.ofTestFunctionₗ volume U p φ‖ < 1 / ((n : ℝ) + 1)) :
      lpNorm (fun x ↦ L ((u x - Φseq n x) j)) p (volume.restrict D) ≤ 1 / ((n : ℝ) + 1) := by
    have hae : (fun x ↦ L ((u x - Φseq n x) j)) =ᵐ[volume.restrict D]
        (TauCeti.W1p.value (w - TauCeti.W1p.ofTestFunctionₗ volume U p φ) : Euclid3 → ℝ) := by
      filter_upwards [hw_v, TauCeti.W1p.value_ofTestFunctionₗ_ae (p := p) φ,
        TauCeti.W1p.value_sub_ae w (TauCeti.W1p.ofTestFunctionₗ volume U p φ)]
        with x hv hφv hsub
      rw [hsub, Pi.sub_apply, hv, hφv, PiLp.sub_apply, map_sub, hΦL x]
    rw [lpNorm_congr_ae hae, hv_norm]
    exact (TauCeti.W1p.norm_value_le _).trans hφ.le
  have hgrad_proj (n : ℕ) (idx : Fin 3 × Fin 3) (L : ℂ →L[ℝ] ℝ) (w : TauCeti.W1p volume U p)
      (φ : 𝓓(U, ℝ))
      (hw_g : TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
        fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ L (Du x (idx.1, k)))
      (hΦL : ∀ x, L (classicalGradVec3C (Φseq n) x idx) =
        partialDerivReal idx.2 (φ : Euclid3 → ℝ) x)
      (hφ : ‖w - TauCeti.W1p.ofTestFunctionₗ volume U p φ‖ < 1 / ((n : ℝ) + 1)) :
      lpNorm (fun x ↦ L ((Du x - classicalGradVec3C (Φseq n) x) idx)) p (volume.restrict D) ≤
        1 / ((n : ℝ) + 1) := by
    have hae : (fun x ↦ L ((Du x - classicalGradVec3C (Φseq n) x) idx)) =ᵐ[volume.restrict D]
        fun x ↦ (TauCeti.W1p.gradient (w - TauCeti.W1p.ofTestFunctionₗ volume U p φ) x)
          idx.2 := by
      filter_upwards [hw_g, TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) p φ,
        Lp.coeFn_sub (TauCeti.W1p.gradient w)
          (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U p φ))]
        with x hg hφg hsub
      rw [map_sub, hsub, Pi.sub_apply, hg,
        TauCeti.W1p.gradient_ofTestFunctionₗ, hφg, PiLp.sub_apply, PiLp.sub_apply,
        gradient_eq_classical_real φ.contDiff x, PiLp.toLp_apply, PiLp.toLp_apply, map_sub,
        hΦL x]
    rw [lpNorm_congr_ae hae]
    exact (lpNorm_piLp_apply_le (hg_mem _) idx.2).trans
      (by rw [hg_norm]; exact (TauCeti.W1p.norm_gradient_le _).trans hφ.le)
  have hle : ∀ n : ℕ, sobolevW1qNormOn q D (fun x ↦ u x - Φseq n x)
      (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) ≤ 24 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨hΦ_m, hdΦ_m, _⟩ := memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) p (U := D)
    have h1 : lpNorm (fun x ↦ u x - Φseq n x) p (volume.restrict D) ≤ 6 / ((n : ℝ) + 1) := by
      refine (lpNorm_piLp_le_sum hp1 (hu.sub hΦ_m)).trans ?_
      have hterm (j : Fin 3) :
          lpNorm (fun x ↦ (u x - Φseq n x) j) p (volume.restrict D) ≤ 2 / ((n : ℝ) + 1) := by
        refine (lpNorm_complex_le_re_add_im hp1 (memLp_piLp_apply (hu.sub hΦ_m) j)).trans ?_
        have ha := hval_proj n j Complex.reCLM (w_re j) (φ_re j n) (hw_re_v j)
          (hΦ_re n j) (hφ_re j n)
        have hb := hval_proj n j Complex.imCLM (w_im j) (φ_im j n) (hw_im_v j)
          (hΦ_im n j) (hφ_im j n)
        exact (add_le_add ha hb).trans_eq (by ring)
      calc ∑ j : Fin 3, lpNorm (fun x ↦ (u x - Φseq n x) j) p (volume.restrict D)
          ≤ ∑ _j : Fin 3, (2 / ((n : ℝ) + 1)) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = 6 / ((n : ℝ) + 1) := by simp; ring
    have h2 : lpNorm (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) p (volume.restrict D) ≤
        18 / ((n : ℝ) + 1) := by
      refine (lpNorm_piLp_le_sum hp1 (hDu.sub hdΦ_m)).trans ?_
      have hterm (idx : Fin 3 × Fin 3) :
          lpNorm (fun x ↦ (Du x - classicalGradVec3C (Φseq n) x) idx) p (volume.restrict D) ≤
            2 / ((n : ℝ) + 1) := by
        refine (lpNorm_complex_le_re_add_im hp1 (memLp_piLp_apply (hDu.sub hdΦ_m) idx)).trans ?_
        have ha := hgrad_proj n idx Complex.reCLM (w_re idx.1) (φ_re idx.1 n) (hw_re_g idx.1)
          (fun x ↦ by
            simp only [Complex.reCLM_apply, classicalGradVec3C_apply, Complex.add_re,
              Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
            congr 1; exact funext (hΦ_re n idx.1))
          (hφ_re idx.1 n)
        have hb := hgrad_proj n idx Complex.imCLM (w_im idx.1) (φ_im idx.1 n) (hw_im_g idx.1)
          (fun x ↦ by
            simp only [Complex.imCLM_apply, classicalGradVec3C_apply, Complex.add_im,
              Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, zero_mul, one_mul, zero_add]
            congr 1; exact funext (hΦ_im n idx.1))
          (hφ_im idx.1 n)
        exact (add_le_add ha hb).trans_eq (by ring)
      calc ∑ idx : Fin 3 × Fin 3,
            lpNorm (fun x ↦ (Du x - classicalGradVec3C (Φseq n) x) idx) p (volume.restrict D)
          ≤ ∑ _idx : Fin 3 × Fin 3, (2 / ((n : ℝ) + 1)) := Finset.sum_le_sum fun idx _ ↦ hterm idx
        _ = 18 / ((n : ℝ) + 1) := by simp; ring
    rw [sobolevW1qNormOn_def, hpq]
    exact (add_le_add h1 h2).trans_eq (by ring)
  refine squeeze_zero (fun n ↦ sobolevW1qNormOn_nonneg _ _ _ _) hle ?_
  simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (24 : ℝ)

/-- Conversely, real and imaginary `W1p0` components assemble into
`HasZeroDirichletTraceOn D 2 v Dv`. -/
theorem hasZeroDirichletTraceOn_of_w1p0 {D : Set Euclid3} (hD : IsOpen D)
    (uRe uIm : Fin 3 → TauCeti.W1p0 volume ⟨D, hD⟩ 2)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : ∀ j : Fin 3,
      (fun x ↦ (v x j).re) =ᵐ[volume.restrict D]
        TauCeti.W1p.value (uRe j : TauCeti.W1p volume ⟨D, hD⟩ 2) ∧
      (fun x ↦ (v x j).im) =ᵐ[volume.restrict D]
        TauCeti.W1p.value (uIm j : TauCeti.W1p volume ⟨D, hD⟩ 2))
    (hDv : ∀ j : Fin 3,
      (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).re) =ᵐ[volume.restrict D]
        TauCeti.W1p.gradient (uRe j : TauCeti.W1p volume ⟨D, hD⟩ 2) ∧
      (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).im) =ᵐ[volume.restrict D]
        TauCeti.W1p.gradient (uIm j : TauCeti.W1p volume ⟨D, hD⟩ 2)) :
    HasZeroDirichletTraceOn D 2 v Dv := by
  let μD := volume.restrict D
  have hv_mem : MemLp v 2 μD := memLp_piLp_iff.mpr fun j ↦ memLp_re_im_iff.mpr
    ⟨(Lp.memLp (TauCeti.W1p.value (uRe j : TauCeti.W1p volume ⟨D, hD⟩ 2))).ae_eq (hv j).1.symm,
     (Lp.memLp (TauCeti.W1p.value (uIm j : TauCeti.W1p volume ⟨D, hD⟩ 2))).ae_eq (hv j).2.symm⟩
  have hDv_mem : MemLp Dv 2 μD := memLp_piLp_iff.mpr fun ⟨j, k⟩ ↦ memLp_re_im_iff.mpr
    ⟨by simpa only [PiLp.toLp_apply] using memLp_piLp_apply
          ((Lp.memLp (TauCeti.W1p.gradient (uRe j : TauCeti.W1p volume ⟨D, hD⟩ 2))).ae_eq
            (hDv j).1.symm) k,
     by simpa only [PiLp.toLp_apply] using memLp_piLp_apply
          ((Lp.memLp (TauCeti.W1p.gradient (uIm j : TauCeti.W1p volume ⟨D, hD⟩ 2))).ae_eq
            (hDv j).2.symm) k⟩
  exact hasZeroDirichletTraceOn_of_w1p0_aux hD (by norm_num) (by norm_num) hv_mem hDv_mem fun j ↦
    ⟨⟨(uRe j : TauCeti.W1p volume ⟨D, hD⟩ 2), (uRe j).property, (hv j).1.symm, (hDv j).1.symm⟩,
     ⟨(uIm j : TauCeti.W1p volume ⟨D, hD⟩ 2), (uIm j).property, (hv j).2.symm, (hDv j).2.symm⟩⟩

/-- Equivalence between `HasZeroDirichletTraceOn` and membership of all 6 real/imaginary scalar
components in `TauCeti.w1p0Submodule` on any bounded open set $D \subseteq B(0, R)$. -/
theorem hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball {D : Set Euclid3} {R q : ℝ}
    (hD : IsOpen D) (_hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq : 1 ≤ q)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (_hgrad : HasWeakSpatialGradVec D u Du) :
    have : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq⟩
    HasZeroDirichletTraceOn D q u Du ↔
      MemLp u (ENNReal.ofReal q) (volume.restrict D) ∧
      MemLp Du (ENNReal.ofReal q) (volume.restrict D) ∧
      ∀ j : Fin 3,
        (∃ w : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal q),
          w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal q) ∧
          TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ (u x j).re) ∧
          TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
            (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Du x (j, k)).re)) ∧
        (∃ w : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal q),
          w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal q) ∧
          TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ (u x j).im) ∧
          TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
            (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Du x (j, k)).im)) := by
  constructor
  · intro htr
    have hbdd : Bornology.IsBounded D := isBounded_ball.subset hD_sub
    obtain ⟨hu, hDu, uRe, uIm, hu_eq⟩ :=
      exists_w1p0_of_hasZeroDirichletTraceOn_lp hD hbdd hq htr
    exact ⟨hu, hDu, fun j ↦
      ⟨⟨uRe j, (uRe j).property, (hu_eq j).1, (hu_eq j).2.2.1⟩,
       ⟨uIm j, (uIm j).property, (hu_eq j).2.1, (hu_eq j).2.2.2⟩⟩⟩
  · rintro ⟨hu, hDu, hw⟩
    have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq
    exact hasZeroDirichletTraceOn_of_w1p0_aux hD hq rfl hu hDu hw

end ZeroTraceBridge

/-! ### Part 3: Uniform $L^6$ Sobolev Embedding, Poincaré Bound, and Trace Stability -/

section UniformSobolevEmbedding

private instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Domain-independent Sobolev embedding constant $C_{\mathrm{Sob}} > 0$ for
$H_0^1(D; \mathbb{C}^3) \hookrightarrow L^6(D; \mathbb{C}^3)$ on bounded open sets
$D \subset \mathbb{R}^3$. -/
def uniformSobolevConst : ℝ :=
  6 * (max ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euclid3) 2 : ℝ≥0) : ℝ) 0 + 1)

/-- Strict positivity of `uniformSobolevConst`. -/
theorem uniformSobolevConst_pos : 0 < uniformSobolevConst := by
  unfold uniformSobolevConst
  positivity

private lemma hexp_two_six_euclid3 :
    (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ Euclid3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  have hdim : Module.finrank ℝ Euclid3 = 3 := by simp [Euclid3]
  rw [hdim, ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
    ENNReal.toReal_add (by simp) (by simp)]
  norm_num

private lemma exists_testSeq_tendsto_w1p0 {Ωo : Opens Euclid3} (U : TauCeti.W1p0 volume Ωo 2) :
    ∃ φ : ℕ → 𝓓(Ωo, ℝ),
      Tendsto (fun n ↦ TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ n)) atTop
        (𝓝 (U : TauCeti.W1p volume Ωo 2)) := by
  have hmem : (U : TauCeti.W1p volume Ωo 2) ∈
      closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact U.property
  rw [Metric.mem_closure_range_iff] at hmem
  choose φ hφ using fun n : ℕ ↦ hmem (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨φ, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (hφ n).le.trans_eq' (dist_comm _ _)) ?_)⟩
  simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma tendsto_eLpNorm_sub_zero_of_tendsto_Lp {Ωo : Opens Euclid3} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f : ℕ → Lp ℝ p (volume.restrict (Ωo : Set Euclid3))}
    {g : Lp ℝ p (volume.restrict (Ωo : Set Euclid3))}
    (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ eLpNorm (⇑(f n) - ⇑g) p (volume.restrict (Ωo : Set Euclid3))) atTop (𝓝 0) := by
  have hd := tendsto_iff_dist_tendsto_zero.mp h
  have hfin : ∀ n, eLpNorm (⇑(f n) - ⇑g) p (volume.restrict (Ωo : Set Euclid3)) ≠ ⊤ :=
    fun n ↦ ((Lp.memLp (f n)).sub (Lp.memLp g)).eLpNorm_ne_top
  refine (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).mp ?_
  refine hd.congr fun n ↦ ?_
  rw [dist_eq_norm, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)

private lemma ae_eq_of_tendsto_eLpNorm_sub_zero {μ : Measure Euclid3} {f e : Euclid3 → ℝ}
    {φ : ℕ → Euclid3 → ℝ}
    (hf : Tendsto (fun n ↦ eLpNorm (φ n - f) 2 μ) atTop (𝓝 0))
    (he : Tendsto (fun n ↦ eLpNorm (φ n - e) 2 μ) atTop (𝓝 0)) :
    f =ᵐ[μ] e := by
  have htri (n : ℕ) : eLpNorm (f - e) 2 μ ≤ eLpNorm (φ n - f) 2 μ + eLpNorm (φ n - e) 2 μ := by
    rw [show f - e = -(φ n - f) + (φ n - e) by ext x; simp]
    exact (eLpNorm_add_le one_le_two).trans (by rw [eLpNorm_neg])
  have hdiff0 : eLpNorm (f - e) 2 μ = 0 :=
    le_antisymm (ge_of_tendsto (by simpa using hf.add he) (Eventually.of_forall htri)) zero_le
  exact ((eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hdiff0).mono
    fun x hx ↦ sub_eq_zero.mp hx

/-- Scalar domain-uniform $L^6$ Sobolev embedding for any `U : TauCeti.W1p0 volume ⟨D, hD⟩ 2` on a
bounded open set $D \subset \mathbb{R}^3$. -/
theorem memLp_six_and_lpNorm_le_of_w1p0 {D : Set Euclid3} (hD : IsOpen D)
    (hbdd : Bornology.IsBounded D) (U : TauCeti.W1p0 volume ⟨D, hD⟩ 2) :
    MemLp (TauCeti.W1p.value (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 6 (volume.restrict D) ∧
    lpNorm (TauCeti.W1p.value (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 6 (volume.restrict D) ≤
      ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euclid3) 2 : ℝ≥0) : ℝ) *
        lpNorm (TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 2 (volume.restrict D) := by
  let Ωo : Opens Euclid3 := ⟨D, hD⟩
  let μD := volume.restrict (Ωo : Set Euclid3)
  obtain ⟨φ, hφ_tend⟩ := exists_testSeq_tendsto_w1p0 (Ωo := Ωo) U
  have hval_tend : Tendsto (fun n ↦ TauCeti.testFunctionLp (mu := volume) (Omega := Ωo) 2 (φ n))
      atTop (𝓝 (TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2))) := by
    simpa only [Function.comp_def, TauCeti.W1p.value_ofTestFunctionₗ]
      using ((TauCeti.W1p.value (mu := volume) (Omega := Ωo) (p := 2)).continuous.tendsto
        (U : TauCeti.W1p volume Ωo 2)).comp hφ_tend
  have hgrad_tend : Tendsto
      (fun n ↦ TauCeti.gradientTestFunctionLp (mu := volume) (Omega := Ωo) 2 (φ n))
      atTop (𝓝 (TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2))) := by
    simpa only [Function.comp_def, TauCeti.W1p.gradient_ofTestFunctionₗ] using
      ((TauCeti.W1p.gradient (mu := volume) (Omega := Ωo) (p := 2)).continuous.tendsto
        (U : TauCeti.W1p volume Ωo 2)).comp hφ_tend
  have huD_mem : TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2) ∈
      (TauCeti.d1p0Submodule volume Ωo 2 : Set _) := by
    rw [TauCeti.coe_d1p0Submodule]
    exact isClosed_closure.mem_of_tendsto hgrad_tend
      (Eventually.of_forall fun n ↦ subset_closure ⟨φ n, rfl⟩)
  let uD : TauCeti.D1p0 volume Ωo 2 := ⟨TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2), huD_mem⟩
  have huD_tend : Tendsto (fun n ↦ TauCeti.D1p0.ofTestFunctionₗ volume Ωo 2 (φ n))
      atTop (𝓝 uD) :=
    tendsto_subtype_rng.mpr (by simpa only [TauCeti.D1p0.coe_ofTestFunctionₗ] using hgrad_tend)
  let emb := TauCeti.D1p0.sobolevEmbeddingL (mu := volume) (Omega := Ωo) (p := 2) (pstar := 6)
    hexp_two_six_euclid3 uD
  have hemb_tend6 : Tendsto (fun n ↦ TauCeti.testFunctionLp (mu := volume) (Omega := Ωo) 6 (φ n))
      atTop (𝓝 emb) :=
    (((TauCeti.D1p0.sobolevEmbeddingL (mu := volume) (Omega := Ωo) (p := 2) (pstar := 6)
        hexp_two_six_euclid3).continuous.tendsto uD).comp huD_tend).congr fun n ↦
      TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ (by norm_num : (6 : ℝ≥0∞) ≠ ⊤)
        hexp_two_six_euclid3 (φ n)
  have hfin_D : μD Set.univ < ⊤ := by
    dsimp only [μD]; rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top
  have hemb_tend2 : Tendsto
      (fun n ↦ eLpNorm ((φ n : Euclid3 → ℝ) - (emb : Euclid3 → ℝ)) 2 μD) atTop (𝓝 0) := by
    have ht6 : Tendsto (fun n ↦ eLpNorm ((φ n : Euclid3 → ℝ) - (emb : Euclid3 → ℝ)) 6 μD)
        atTop (𝓝 0) :=
      (tendsto_eLpNorm_sub_zero_of_tendsto_Lp hemb_tend6).congr fun n ↦ eLpNorm_congr_ae <| by
        filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 6 (φ n)]
          with x hx
        simp [hx, emb]
    have hle (n : ℕ) : eLpNorm ((φ n : Euclid3 → ℝ) - (emb : Euclid3 → ℝ)) 2 μD ≤
        eLpNorm ((φ n : Euclid3 → ℝ) - (emb : Euclid3 → ℝ)) 6 μD *
          (μD Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2 : ℝ≥0∞) ≤ 6)
        ((φ n).contDiff.continuous.aestronglyMeasurable.sub (Lp.memLp emb).aestronglyMeasurable)
    have hrpow_ne : (μD Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin_D.ne
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const ht6 (Or.inr hrpow_ne)) (fun _ ↦ zero_le) hle
  have hval_tend2 : Tendsto
      (fun n ↦ eLpNorm ((φ n : Euclid3 → ℝ) -
        (TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2) : Euclid3 → ℝ)) 2 μD) atTop (𝓝 0) :=
    (tendsto_eLpNorm_sub_zero_of_tendsto_Lp hval_tend).congr fun n ↦ eLpNorm_congr_ae <| by
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 2 (φ n)]
        with x hx
      simp [hx]
  have hae : (TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2) : Euclid3 → ℝ) =ᵐ[μD]
      (emb : Euclid3 → ℝ) :=
    ae_eq_of_tendsto_eLpNorm_sub_zero hval_tend2 hemb_tend2
  have hnorm_le := TauCeti.D1p0.norm_sobolevEmbeddingL_le (mu := volume) (Omega := Ωo)
    (p := 2) (pstar := 6) (by norm_num) hexp_two_six_euclid3 uD
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hnorm_le
  refine ⟨(Lp.memLp emb).ae_eq hae.symm, ?_⟩
  change (eLpNorm (TauCeti.W1p.value (U : TauCeti.W1p volume Ωo 2)) 6 μD).toReal ≤
    ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euclid3) 2 : ℝ≥0) : ℝ) *
      (eLpNorm (TauCeti.W1p.gradient (U : TauCeti.W1p volume Ωo 2)) 2 μD).toReal
  rw [eLpNorm_congr_ae hae]
  dsimp only [μD]
  rw [← Lp.norm_def, ← Lp.norm_def]
  exact hnorm_le

private lemma norm_mat3C_proj_le (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖)
    (A : Mat3C) (j : Fin 3) :
    ‖(WithLp.toLp 2 fun k : Fin 3 ↦ L (A (j, k)) : Euclid3)‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
    (Finset.single_le_sum (f := fun i : Fin 3 ↦ ∑ k : Fin 3, ‖A (i, k)‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  simpa [Real.norm_eq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hL (A (j, k)))

/-- **Domain-uniform $L^6$ Sobolev embedding**: on any bounded open set $D \subset \mathbb{R}^3$,
every zero-Dirichlet-trace pair `(w, Dw)` with `HasZeroDirichletTraceOn D 2 w Dw` satisfies
`MemLp w (ENNReal.ofReal 6) (volume.restrict D)` and
`lpNorm w (ENNReal.ofReal 6) (volume.restrict D) ≤ uniformSobolevConst * lpNorm Dw 2 _`. -/
theorem memLp_six_and_lpNorm_le_of_hasZeroDirichletTraceOn {D : Set Euclid3} (hD : IsOpen D)
    (hbdd : Bornology.IsBounded D) {w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn D 2 w Dw) (hDw : MemLp Dw 2 (volume.restrict D)) :
    MemLp w (ENNReal.ofReal 6) (volume.restrict D) ∧
    lpNorm w (ENNReal.ofReal 6) (volume.restrict D) ≤
      uniformSobolevConst * lpNorm Dw 2 (volume.restrict D) := by
  set μD := volume.restrict D
  have h6eq : ENNReal.ofReal 6 = (6 : ℝ≥0∞) := by norm_num
  rw [h6eq]
  obtain ⟨uRe, uIm, hu⟩ := exists_w1p0_of_hasZeroDirichletTraceOn hD hbdd htr
  set C₀ : ℝ := ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure Euclid3) 2 : ℝ≥0) : ℝ)
  have hC₁_ge : C₀ ≤ max C₀ 0 + 1 := by linarith [le_max_left C₀ 0]
  have hC₁_pos : 0 < max C₀ 0 + 1 := by positivity
  have hone : ∀ (U : TauCeti.W1p0 volume ⟨D, hD⟩ 2) (f : Euclid3 → ℝ) (g : Euclid3 → Euclid3),
      TauCeti.W1p.value (U : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[μD] f →
      TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2) =ᵐ[μD] g →
      (∀ x, ‖g x‖ ≤ ‖Dw x‖) →
      MemLp f 6 μD ∧ lpNorm f 6 μD ≤ (max C₀ 0 + 1) * lpNorm Dw 2 μD := by
    intro U f g hf hg hgle
    obtain ⟨hmem, hle⟩ := memLp_six_and_lpNorm_le_of_w1p0 hD hbdd U
    refine ⟨hmem.ae_eq hf, ?_⟩
    rw [lpNorm, eLpNorm_congr_ae hf.symm]
    have hg_meas : AEStronglyMeasurable g μD :=
      (Lp.memLp
        (TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2))).aestronglyMeasurable.congr hg
    have hg_le : lpNorm (TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 2 μD ≤
        lpNorm Dw 2 μD := by
      rw [lpNorm, lpNorm, eLpNorm_congr_ae hg]
      exact ENNReal.toReal_mono hDw.eLpNorm_ne_top (eLpNorm_mono hg_meas hgle)
    calc lpNorm (TauCeti.W1p.value (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 6 μD
        ≤ C₀ * lpNorm (TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 2 μD := hle
      _ ≤ (max C₀ 0 + 1) *
            lpNorm (TauCeti.W1p.gradient (U : TauCeti.W1p volume ⟨D, hD⟩ 2)) 2 μD :=
          mul_le_mul_of_nonneg_right hC₁_ge lpNorm_nonneg
      _ ≤ (max C₀ 0 + 1) * lpNorm Dw 2 μD := mul_le_mul_of_nonneg_left hg_le hC₁_pos.le
  have hre : ∀ j : Fin 3, MemLp (fun x ↦ (w x j).re) 6 μD ∧
      lpNorm (fun x ↦ (w x j).re) 6 μD ≤ (max C₀ 0 + 1) * lpNorm Dw 2 μD := fun j ↦
    hone (uRe j) _ _ (hu j).1 (hu j).2.2.1 fun x ↦
      norm_mat3C_proj_le Complex.reCLM Complex.abs_re_le_norm (Dw x) j
  have him : ∀ j : Fin 3, MemLp (fun x ↦ (w x j).im) 6 μD ∧
      lpNorm (fun x ↦ (w x j).im) 6 μD ≤ (max C₀ 0 + 1) * lpNorm Dw 2 μD := fun j ↦
    hone (uIm j) _ _ (hu j).2.1 (hu j).2.2.2 fun x ↦
      norm_mat3C_proj_le Complex.imCLM Complex.abs_im_le_norm (Dw x) j
  have hw_mem6 : MemLp w 6 μD :=
    memLp_piLp_iff.mpr fun j ↦ memLp_re_im_iff.mpr ⟨(hre j).1, (him j).1⟩
  refine ⟨hw_mem6, ?_⟩
  calc lpNorm w 6 μD
      ≤ ∑ j : Fin 3, lpNorm (fun x ↦ w x j) 6 μD := lpNorm_piLp_le_sum (by norm_num) hw_mem6
    _ ≤ ∑ j : Fin 3, (lpNorm (fun x ↦ (w x j).re) 6 μD + lpNorm (fun x ↦ (w x j).im) 6 μD) :=
        Finset.sum_le_sum fun j _ ↦
          lpNorm_complex_le_re_add_im (by norm_num) (memLp_piLp_apply hw_mem6 j)
    _ ≤ ∑ _j : Fin 3, ((max C₀ 0 + 1) * lpNorm Dw 2 μD + (max C₀ 0 + 1) * lpNorm Dw 2 μD) :=
        Finset.sum_le_sum fun j _ ↦ add_le_add (hre j).2 (him j).2
    _ = uniformSobolevConst * lpNorm Dw 2 μD := by
        unfold uniformSobolevConst
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C₀]
        ring

/-- Poincaré inequality on bounded open domains $D \subseteq B(0, R)$ for vector fields with zero
Dirichlet trace (`HasZeroDirichletTraceOn`). -/
theorem poincare_zero_trace_of_subset_ball {D : Set Euclid3} {R q : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq : 1 ≤ q)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hgrad : HasWeakSpatialGradVec D u Du) (htrace : HasZeroDirichletTraceOn D q u Du) :
    lpNorm u (ENNReal.ofReal q) (volume.restrict D) ≤
      12 * R * lpNorm Du (ENNReal.ofReal q) (volume.restrict D) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := this.out
  obtain ⟨hu, hDu, hw⟩ := (hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball hD hR hD_sub hq hgrad).mp
    htrace
  refine (lpNorm_piLp_le_sum hp1 hu).trans ?_
  have hcomp_le (j : Fin 3) (w : TauCeti.W1p volume ⟨D, hD⟩ (ENNReal.ofReal q))
      (f : Euclid3 → ℝ) (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖)
      (hm : w ∈ TauCeti.w1p0Submodule volume ⟨D, hD⟩ (ENNReal.ofReal q))
      (hv : TauCeti.W1p.value w =ᵐ[volume.restrict D] f)
      (hg : TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
        fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ L (Du x (j, k))) :
      lpNorm f (ENNReal.ofReal q) (volume.restrict D) ≤
        2 * R * lpNorm Du (ENNReal.ofReal q) (volume.restrict D) := by
    have hpoin := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (Omega := ⟨D, hD⟩) hD_sub hm
    rw [← lpNorm_congr_ae hv, show lpNorm (TauCeti.W1p.value w) _ (volume.restrict D) =
        ‖TauCeti.W1p.value w‖ from by rw [Lp.norm_def, lpNorm]; rfl]
    refine hpoin.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Lp.norm_def, ← lpNorm]
    dsimp only [Opens.coe_mk]
    rw [lpNorm_congr_ae hg]
    exact lpNorm_mono_of_ae_le (aestronglyMeasurable_piLp fun k ↦
        (L.comp_memLp' (memLp_piLp_apply hDu (j, k))).aestronglyMeasurable) hDu
      (Eventually.of_forall fun x ↦ norm_mat3C_proj_le L hL (Du x) j)
  have hterm (j : Fin 3) : lpNorm (fun x ↦ u x j) (ENNReal.ofReal q) (volume.restrict D) ≤
      4 * R * lpNorm Du (ENNReal.ofReal q) (volume.restrict D) := by
    obtain ⟨⟨w_re, hre_m, hre_v, hre_g⟩, ⟨w_im, him_m, him_v, him_g⟩⟩ := hw j
    have hre := hcomp_le j w_re _ Complex.reCLM Complex.abs_re_le_norm hre_m hre_v hre_g
    have him := hcomp_le j w_im _ Complex.imCLM Complex.abs_im_le_norm him_m him_v him_g
    linarith [lpNorm_complex_le_re_add_im hp1 (memLp_piLp_apply hu j)]
  calc ∑ j : Fin 3, lpNorm (fun x ↦ u x j) (ENNReal.ofReal q) (volume.restrict D)
      ≤ ∑ _j : Fin 3, (4 * R * lpNorm Du (ENNReal.ofReal q) (volume.restrict D)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 12 * R * lpNorm Du (ENNReal.ofReal q) (volume.restrict D) := by simp; ring

/-- Poincaré inequality on any bounded open set $D \subseteq B(0, R)$ for zero-Dirichlet-trace
vector fields `(w, Dw)` in $H_0^1(D; \mathbb{C}^3)$. -/
theorem lpNorm_le_mul_lpNorm_grad_of_hasZeroDirichletTraceOn {D : Set Euclid3} {R : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hDR : D ⊆ ball 0 R)
    {w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn D 2 w Dw) (_hDw : MemLp Dw 2 (volume.restrict D)) :
    lpNorm w 2 (volume.restrict D) ≤ 12 * R * lpNorm Dw 2 (volume.restrict D) := by
  have hgrad := hasWeakSpatialGradVec_of_hasZeroDirichletTraceOn hD (isBounded_ball.subset hDR) htr
  have hp := poincare_zero_trace_of_subset_ball hD hR hDR (by norm_num : (1 : ℝ) ≤ 2) hgrad htr
  rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hp

/-- Exponent monotonicity of `HasZeroDirichletTraceOn` on bounded open sets $D \subseteq B(0, R)$:
zero Dirichlet trace in $W^{1,q_2}(D)$ implies zero Dirichlet trace in $W^{1,q_1}(D)$ for
$1 \le q_1 \le q_2$. -/
theorem hasZeroDirichletTraceOn_mono_exponent_of_subset_ball {D : Set Euclid3} {R q₁ q₂ : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ ≤ q₂)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (htrace : HasZeroDirichletTraceOn D q₂ u Du) :
    HasZeroDirichletTraceOn D q₁ u Du := by
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hD_sub).trans_lt measure_ball_lt_top).ne
  have hle_p : ENNReal.ofReal q₁ ≤ ENNReal.ofReal q₂ := ENNReal.ofReal_le_ofReal hq₁₂
  obtain ⟨hu2, hDu2, Φseq, hΦ, htend2⟩ :=
    hasZeroDirichletTraceOn_approx_on_bounded hD hR hD_sub htrace
  refine hasZeroDirichletTraceOn_of_approx hq₁ (hu2.mono_exponent hle_p)
    (hDu2.mono_exponent hle_p) Φseq hΦ ?_
  let C : ℝ := ((volume D) ^
    (1 / (ENNReal.ofReal q₁).toReal - 1 / (ENNReal.ofReal q₂).toReal)).toReal
  have hpow_ne : (volume D) ^
      (1 / (ENNReal.ofReal q₁).toReal - 1 / (ENNReal.ofReal q₂).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      rw [sub_nonneg, one_div, one_div, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal (by linarith)]
      exact inv_anti₀ (by linarith) hq₁₂) ((measure_mono hD_sub).trans_lt measure_ball_lt_top).ne
  have hstep {E : Type} [NormedAddCommGroup E] {f : Euclid3 → E}
      (hf : MemLp f (ENNReal.ofReal q₂) (volume.restrict D)) :
      lpNorm f (ENNReal.ofReal q₁) (volume.restrict D) ≤
        C * lpNorm f (ENNReal.ofReal q₂) (volume.restrict D) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle_p hf.aestronglyMeasurable
    simp only [Measure.restrict_apply_univ] at h
    rw [lpNorm, lpNorm, mul_comm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hpow_ne) h
  refine squeeze_zero (fun n ↦ sobolevW1qNormOn_nonneg _ _ _ _) (fun n ↦ ?_)
    (by simpa using htend2.const_mul C)
  obtain ⟨hΦ_m, hdΦ_m, _⟩ :=
    memLp_of_isSmoothCompactVec3TestOn_lp (hΦ n) (ENNReal.ofReal q₂) (U := D)
  rw [sobolevW1qNormOn_def, sobolevW1qNormOn_def, mul_add]
  exact add_le_add (hstep (hu2.sub hΦ_m)) (hstep (hDu2.sub hdΦ_m))

/-- Multiplying a zero-trace vector field on a bounded open set $D \subseteq B(0, R)$ by a smooth
real cutoff function $\chi \in C^\infty(\mathbb{R}^3)$ preserves `HasZeroDirichletTraceOn D q`. -/
theorem hasZeroDirichletTraceOn_smul_smooth_of_subset_ball {D : Set Euclid3} {R q : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq : 1 ≤ q)
    {χ : Euclid3 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (htrace : HasZeroDirichletTraceOn D q u Du) :
    HasZeroDirichletTraceOn D q (fun x ↦ (χ x : ℂ) • u x)
      (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
        u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p) := by
  obtain ⟨hu, hDu, Φseq, hΦ, htend⟩ :=
    hasZeroDirichletTraceOn_approx_on_bounded hD hR hD_sub htrace
  obtain ⟨M, hM_pos, hχ_K, hdχ_K⟩ :=
    exists_bound_contDiff_and_partialDerivReal_on_compact (isCompact_closedBall 0 R) hχ
  have hχ_ae : ∀ᵐ x ∂volume.restrict D, |χ x| ≤ M :=
    (ae_restrict_iff' hD.measurableSet).mpr
      (Eventually.of_forall fun x hx ↦ hχ_K x (ball_subset_closedBall (hD_sub hx)))
  have hdχ_ae (k : Fin 3) : ∀ᵐ x ∂volume.restrict D, |partialDerivReal k χ x| ≤ M :=
    (ae_restrict_iff' hD.measurableSet).mpr
      (Eventually.of_forall fun x hx ↦ hdχ_K k x (ball_subset_closedBall (hD_sub hx)))
  have hsmul_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : Euclid3 → E}
      (hf : MemLp f (ENNReal.ofReal q) (volume.restrict D)) {ψ : Euclid3 → ℝ}
      (hψ : ContDiff ℝ ∞ ψ) (hψ_ae : ∀ᵐ x ∂volume.restrict D, |ψ x| ≤ M) :
      MemLp (fun x ↦ (ψ x : ℂ) • f x) (ENNReal.ofReal q) (volume.restrict D) :=
    (hf.norm.const_smul M).mono'
      ((Complex.continuous_ofReal.comp hψ.continuous).aestronglyMeasurable.smul
        hf.aestronglyMeasurable)
      (hψ_ae.mono fun x hx ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hχu_m := hsmul_mem hu hχ hχ_ae
  have hDχu_m : MemLp (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
      u x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Du x p)
      (ENNReal.ofReal q) (volume.restrict D) := memLp_piLp_iff.mpr fun p ↦ by
    have ht1 : MemLp (fun x ↦ u x p.1 * (partialDerivReal p.2 χ x : ℂ))
        (ENNReal.ofReal q) (volume.restrict D) := by
      simpa only [smul_eq_mul, mul_comm] using
        hsmul_mem (memLp_piLp_apply hu p.1) (contDiff_partialDerivReal hχ p.2) (hdχ_ae p.2)
    have ht2 : MemLp (fun x ↦ (χ x : ℂ) * Du x p) (ENNReal.ofReal q) (volume.restrict D) :=
      hsmul_mem (memLp_piLp_apply hDu p) hχ hχ_ae
    exact ht1.add ht2
  have hΦχ (n : ℕ) : IsSmoothCompactVec3TestOn D (fun x ↦ (χ x : ℂ) • Φseq n x) := fun j ↦ by
    rw [isSmoothCompactComplexTestOn_iff,
      show (fun x ↦ (((χ x : ℂ) • Φseq n x) j).re) = fun x ↦ χ x * (Φseq n x j).re by ext; simp,
      show (fun x ↦ (((χ x : ℂ) • Φseq n x) j).im) = fun x ↦ χ x * (Φseq n x j).im by ext; simp]
    exact ⟨⟨(hΦ n j).1.1.mul_left, hχ.mul (hΦ n j).1.2.1,
        tsupport_mul_subset_right.trans (hΦ n j).1.2.2⟩,
      ⟨(hΦ n j).2.1.mul_left, hχ.mul (hΦ n j).2.2.1,
        tsupport_mul_subset_right.trans (hΦ n j).2.2.2⟩⟩
  exact hasZeroDirichletTraceOn_of_approx hq hχu_m hDχu_m (fun n x ↦ (χ x : ℂ) • Φseq n x) hΦχ
    (tendsto_sobolevW1qNormOn_smul_smooth hq subset_rfl hM_pos hχ hχ_ae hdχ_ae hu hDu hΦ htend)

end UniformSobolevEmbedding

end TauCeti.PDE

end
