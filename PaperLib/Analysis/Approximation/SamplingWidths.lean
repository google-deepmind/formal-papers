module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import PaperLib.Analysis.Approximation.GelfandLinearWidth
public import TauCeti.Analysis.Normed.Operator.SNumbers.Gelfand
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Polish
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality

/-!
# Linear Sampling Numbers, Gelfand Widths, and the Christoffel Function

This module develops core approximation-theoretic widths in $L_p(\mu)$ and on normed spaces,
together with the Christoffel (spectral) function of finite-dimensional function subspaces, under
standard Lean axioms.

## Main definitions

* `PaperLib.Approximation.lpSamplingError`, `PaperLib.Approximation.eLpLinearSamplingNumber`:
  canonical worst-case $L_p(\mu)$ error and extended-real $n$-th linear sampling number
  $g_n^{\mathrm{lin}}(F, L_p(\mu))$ of a function class $F \subseteq (D \to \mathbb{K})$ over any
  normed ring $\mathbb{K}$.
* `PaperLib.Approximation.samplingOperatorError`, `PaperLib.Approximation.eLinearSamplingNumber`,
  `PaperLib.Approximation.linearSamplingNumber`: complex-valued specializations of the $L_p(\mu)$
  linear sampling error and sampling number.
* `PaperLib.Approximation.normedELinearSamplingNumber`,
  `PaperLib.Approximation.normedLinearSamplingNumber`: linear sampling number of the closed unit
  ball of a seminormed space $H$ realized as functions on $D$.
* `PaperLib.Approximation.eOperatorGelfandWidth`: canonical extended-real $n$-th Gelfand (optimal
  linear-information recovery) width of a continuous linear operator $\iota : F \to_L E$ over
  $\mathbb{R}$ or $\mathbb{C}$.
* `PaperLib.Approximation.normedEGelfandWidth`, `PaperLib.Approximation.normedGelfandWidth`:
  the $n$-th Gelfand width $c_n(H, L_p(\mu)) = \inf_{\mathrm{codim}\, M \le n} \sup_{B_H \cap M}
  \|J f\|_{L_p(\mu)}$ over closed subspaces $M \subseteq H$ of codimension at most $n$.
* `PaperLib.Approximation.normedLinearWidth`: the $n$-th linear width (approximation number)
  $a_n(H, L_p(\mu))$ of a continuous linear embedding $H \to L_p(\mu)$, reusing
  `ContinuousLinearMap.singularValue`.
* `PaperLib.Approximation.eChristoffel`, `PaperLib.Approximation.christoffel`: the inverse
  Christoffel (spectral) constant $\Lambda(V) = \sup_{f \in V \setminus \{0\}} \|f\|_\infty /
  \|f\|_2$ of a subspace $V \subseteq (D \to \mathbb{C})$, together with the strong supremum
  variant `PaperLib.Approximation.eSupChristoffel`.

## Main results

* `PaperLib.Approximation.eOperatorGelfandWidth_eq_iInf_strongDual`,
  `PaperLib.Approximation.eOperatorGelfandWidth_toReal_eq_sInf`,
  `PaperLib.Approximation.gelfandNumber_le_eOperatorGelfandWidth`,
  `PaperLib.Approximation.eOperatorGelfandWidth_le_singularValue`,
  `PaperLib.Approximation.eOperatorGelfandWidth_eq_singularValue`: characterizations, $s$-number
  bounds, and Hilbert-domain collapse for operator Gelfand recovery widths.
* `PaperLib.Approximation.normedEGelfandWidth_eq_gelfandNumber`,
  `PaperLib.Approximation.normedGelfandWidth_eq_gelfandNumber`,
  `PaperLib.Approximation.normedGelfandWidth_le_setGelfandWidth_image_closedBall`,
  `PaperLib.Approximation.normedGelfandWidth_eq_setGelfandWidth_image_closedBall`: bridges
  unifying `normedEGelfandWidth` with `ContinuousLinearMap.gelfandNumber` and
  `Metric.setGelfandWidth`.
* `PaperLib.Approximation.normedEGelfandWidth_eq_iInf_ker_continuousLinearMap`: equivalence of
  the closed-subspace and continuous linear information kernel formulations of $c_n(H, L_p)$.
* `PaperLib.Approximation.normedEGelfandWidth_le_iSup_sub_comp`: Gelfand width is bounded by the
  worst-case error of any (possibly nonlinear) recovery algorithm from $n$ continuous linear
  functionals.
* `PaperLib.Approximation.normedEGelfandWidth_le_singularValue`,
  `PaperLib.Approximation.normedGelfandWidth_le_normedLinearWidth`: $c_n(H, L_p) \le a_n(H, L_p)$.
* `PaperLib.Approximation.singularValue_le_normedELinearSamplingNumber`,
  `PaperLib.Approximation.normedLinearWidth_le_normedLinearSamplingNumber`:
  $a_n(H, L_p) \le g_n^{\mathrm{lin}}(H, L_p)$ whenever point evaluations are continuous on $H$.
* `PaperLib.Approximation.ae_sum_norm_sq_le_of_linear_eLpNorm_top_le`: countable-sphere duality
  bounding $\sum_{k=1}^m |u_k(x)|^2$ $\mu$-almost everywhere from uniform $L_\infty(\mu)$ bounds
  on unit $\ell_2$ combinations.
* `PaperLib.Approximation.eLpNorm_top_le_eChristoffel_mul_eLpNorm_two`: fundamental
  $L_2$-to-$L_\infty$ bound $\|f\|_\infty \le \Lambda(V) \|f\|_2$ on $V$.
* `PaperLib.Approximation.eChristoffel_sq_eq_eLpNorm_sum_norm_sq`: for any $L_2(\mu)$-orthonormal
  tuple $b_1, \dots, b_n$, $\Lambda(\mathrm{span}\{b_k\})^2 = \|\sum_{k=1}^n
  |b_k|^2\|_{L_\infty(\mu)}$.
* `PaperLib.Approximation.natCast_le_meas_mul_eChristoffel_sq`: finite-measure lower bound
  $n \le \mu(D) \Lambda(\mathrm{span}\{b_1, \dots, b_n\})^2$.

## References

* E. Novak and H. Woźniakowski, *Tractability of Multivariate Problems. Volume I: Linear
  Information*, EMS Tracts in Mathematics, Vol. 6, European Mathematical Society, Zürich, 2008,
  ISBN 978-3-03719-063-0.
* E. Novak and H. Woźniakowski, *Tractability of Multivariate Problems. Volume III: Standard
  Information for Operators*, EMS Tracts in Mathematics, Vol. 18, European Mathematical Society,
  Zürich, 2012, ISBN 978-3-03719-116-3.
* A. Pietsch, *s-Numbers of operators in Banach spaces*, Studia Math. **51** (1974), 201–223,
  `doi:10.4064/sm-51-3-201-223`.
* David Krieg, Kateryna Pozharska, Mario Ullrich, Tino Ullrich, *Sampling recovery in $L_2$ and
  other norms*, arXiv:2305.07539 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace Cardinal

namespace PaperLib.Approximation

private lemma orthonormal_norm_sum_smul_sq {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E}
    (hv : Orthonormal ℂ v) (c : ι → ℂ) :
    ‖∑ i : ι, c i • v i‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 := by
  have h := congrArg RCLike.re (hv.inner_sum c c Finset.univ)
  rw [inner_self_eq_norm_sq, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [RCLike.conj_mul, ← Complex.ofReal_pow]

private lemma ofReal_eq_eNorm_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ENNReal.ofReal r = ‖r‖ₑ := by
  rw [← ofReal_norm r, Real.norm_of_nonneg hr]

private lemma biSup_eNorm_closedBall_eq_eNorm {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A : E →L[𝕜] F) :
    (⨆ f ∈ Metric.closedBall (0 : E) 1, ‖A f‖ₑ) = ‖A‖ₑ := by
  have hle : (⨆ f ∈ Metric.closedBall (0 : E) 1, ‖A f‖ₑ) ≤ ‖A‖ₑ := by
    refine iSup₂_le fun f hf ↦ ?_
    have hf1 : ‖f‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by simpa [Metric.mem_closedBall, dist_zero_right] using hf)
    exact (A.le_opENorm f).trans (mul_le_of_le_one_right' hf1)
  refine le_antisymm hle ?_
  set S : ℝ≥0∞ := ⨆ f ∈ Metric.closedBall (0 : E) 1, ‖A f‖ₑ
  have hfin : S ≠ ⊤ := (hle.trans_lt eNorm_lt_top).ne
  set c : ℝ≥0 := S.toNNReal
  have hc : (c : ℝ≥0∞) = S := ENNReal.coe_toNNReal hfin
  rw [← hc, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
  refine A.opNorm_le_bound c.val_nonneg fun f ↦ ?_
  rcases eq_or_lt_of_le (norm_nonneg f) with h0 | hpos
  · have hAf0 : ‖A f‖ ≤ 0 := by simpa [← h0] using A.le_opNorm f
    exact hAf0.trans (by simp [← h0])
  · let g : E := ((‖f‖⁻¹ : ℝ) : 𝕜) • f
    have hg_norm : ‖g‖ ≤ 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hfg : ((‖f‖ : ℝ) : 𝕜) • g = f := by
      rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hpos.ne', RCLike.ofReal_one, one_smul]
    have hg_le : ‖A g‖ₑ ≤ (c : ℝ≥0∞) :=
      hc ▸ le_biSup (fun x : E ↦ ‖A x‖ₑ)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hg_norm)
    have hg_real : ‖A g‖ ≤ c := by
      rwa [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm] at hg_le
    have hAf : A f = ((‖f‖ : ℝ) : 𝕜) • A g := by rw [← map_smul, hfg]
    rw [hAf, norm_smul, RCLike.norm_ofReal, abs_of_pos hpos, mul_comm]
    exact mul_le_mul_of_nonneg_right hg_real hpos.le

/-! ### 1. Linear sampling numbers, Gelfand widths, and linear widths -/

section Widths

variable {D : Type*} [MeasurableSpace D]

/-- Canonical worst-case $L_p(\mu)$ error over `F : Set (D → 𝕜)` of the $n$-point linear sampling
operator $f \mapsto \sum_{i=1}^n f(x_i) \varphi_i$ with nodes `x` and reconstruction elements
`φ`. -/
@[expose]
def lpSamplingError {𝕜 : Type*} [NormedRing 𝕜] {n : ℕ} (F : Set (D → 𝕜)) (p : ℝ≥0∞)
    (μ : Measure D) (x : Fin n → D) (φ : Fin n → Lp 𝕜 p μ) : ℝ≥0∞ :=
  ⨆ f ∈ F, eLpNorm (fun t ↦ f t - ∑ i : Fin n, f (x i) * (φ i : D → 𝕜) t) p μ

/-- Canonical extended-real $n$-th linear sampling number $g_n^{\mathrm{lin}}(F, L_p(\mu))$ of a
function class `F : Set (D → 𝕜)` over a normed ring `𝕜`. -/
@[expose]
def eLpLinearSamplingNumber {𝕜 : Type*} [NormedRing 𝕜] (n : ℕ) (F : Set (D → 𝕜))
    (p : ℝ≥0∞) (μ : Measure D) : ℝ≥0∞ :=
  ⨅ (x : Fin n → D) (φ : Fin n → Lp 𝕜 p μ), lpSamplingError F p μ x φ

/-- Worst-case $L_p(\mu)$ error over $F \subseteq (D \to \mathbb{C})$ of the linear sampling
operator $f \mapsto \sum_{i=1}^n f(x_i) \varphi_i$ with nodes `x` and reconstruction functions
`φ`. -/
@[expose]
def samplingOperatorError {n : ℕ} (F : Set (D → ℂ)) (p : ℝ≥0∞) (μ : Measure D)
    (x : Fin n → D) (φ : Fin n → Lp ℂ p μ) : ℝ≥0∞ :=
  lpSamplingError F p μ x φ

/-- Extended-real $n$-th linear sampling number $g_n^{\mathrm{lin}}(F, L_p(\mu))$ of a class
$F \subseteq (D \to \mathbb{C})$. -/
@[expose]
def eLinearSamplingNumber (n : ℕ) (F : Set (D → ℂ)) (p : ℝ≥0∞) (μ : Measure D) : ℝ≥0∞ :=
  eLpLinearSamplingNumber n F p μ

/-- Real-valued $n$-th linear sampling number $g_n^{\mathrm{lin}}(F, L_p(\mu))$. -/
@[expose]
def linearSamplingNumber (n : ℕ) (F : Set (D → ℂ)) (p : ℝ≥0∞) (μ : Measure D) : ℝ :=
  (eLinearSamplingNumber n F p μ).toReal

/-- Extended-real $n$-th linear sampling number of the closed unit ball of a seminormed space `H`
equipped with a realization `ι : H → (D → ℂ)`. -/
@[expose]
def normedELinearSamplingNumber {H : Type*} [SeminormedAddCommGroup H]
    (n : ℕ) (ι : H → (D → ℂ)) (p : ℝ≥0∞) (μ : Measure D) : ℝ≥0∞ :=
  eLinearSamplingNumber n (ι '' Metric.closedBall (0 : H) 1) p μ

/-- Real-valued $n$-th linear sampling number of the closed unit ball of `H`. -/
@[expose]
def normedLinearSamplingNumber {H : Type*} [SeminormedAddCommGroup H]
    (n : ℕ) (ι : H → (D → ℂ)) (p : ℝ≥0∞) (μ : Measure D) : ℝ :=
  (normedELinearSamplingNumber n ι p μ).toReal

/-- Canonical extended-real $n$-th Gelfand (optimal linear-information recovery) width of a
continuous linear operator `ι : F →L[𝕜] E`: the infimum over continuous linear information maps
`N : F →L[𝕜] (Fin n → 𝕜)` and arbitrary recovery maps `φ : (Fin n → 𝕜) → E` of the worst-case
error on `Metric.closedBall (0 : F) 1`. -/
@[expose]
def eOperatorGelfandWidth {𝕜 F E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : F →L[𝕜] E) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E),
    ⨆ f ∈ Metric.closedBall (0 : F) 1, ‖ι f - φ (N f)‖ₑ

/-- Extended-real $n$-th Gelfand width $c_n(H, L_p(\mu))$ of the closed unit ball of `H` under
an embedding `J : H → Lp ℂ p μ`, defined as the infimum of
$\sup_{f \in B_H \cap M} \|J f\|_{L_p(\mu)}$ over all closed subspaces $M \subseteq H$ of
codimension $\mathrm{rank}_{\mathbb{C}}(H / M) \le n$. -/
@[expose]
def normedEGelfandWidth {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    (n : ℕ) {p : ℝ≥0∞} {μ : Measure D} (J : H → Lp ℂ p μ) : ℝ≥0∞ :=
  ⨅ (M : Submodule ℂ H) (_ : IsClosed (M : Set H)) (_ : Module.rank ℂ (H ⧸ M) ≤ n),
    ⨆ f ∈ Metric.closedBall (0 : H) 1 ∩ (M : Set H), ‖J f‖ₑ

/-- Real-valued $n$-th Gelfand width $c_n(H, L_p(\mu))$ of the closed unit ball of `H`. -/
@[expose]
def normedGelfandWidth {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    (n : ℕ) {p : ℝ≥0∞} {μ : Measure D} (J : H → Lp ℂ p μ) : ℝ :=
  (normedEGelfandWidth n J).toReal

/-- Real-valued $n$-th linear width (approximation number) $a_n(H, L_p(\mu))$ of a continuous
linear embedding `J : H →L[ℂ] Lp ℂ p μ`, defined via `ContinuousLinearMap.singularValue`. -/
@[expose]
def normedLinearWidth {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    {p : ℝ≥0∞} {μ : Measure D} [Fact (1 ≤ p)] (n : ℕ) (J : H →L[ℂ] Lp ℂ p μ) : ℝ :=
  (J.singularValue n : ℝ)

/-! #### General-scalar $L_p(\mu)$ linear sampling number calculus -/

@[simp, grind =]
theorem lpSamplingError_empty {𝕜 : Type*} [NormedRing 𝕜] {n : ℕ} (p : ℝ≥0∞)
    (μ : Measure D) (x : Fin n → D) (φ : Fin n → Lp 𝕜 p μ) :
    lpSamplingError (∅ : Set (D → 𝕜)) p μ x φ = 0 := by
  simp [lpSamplingError]

/-- Monotonicity of `lpSamplingError` in the function class `F`. -/
@[gcongr]
theorem lpSamplingError_mono_set {𝕜 : Type*} [NormedRing 𝕜] {n : ℕ}
    {F₁ F₂ : Set (D → 𝕜)} (hF : F₁ ⊆ F₂) (p : ℝ≥0∞) (μ : Measure D)
    (x : Fin n → D) (φ : Fin n → Lp 𝕜 p μ) :
    lpSamplingError F₁ p μ x φ ≤ lpSamplingError F₂ p μ x φ :=
  biSup_mono hF

/-- Pointwise-sum form of `lpSamplingError` equals the `Lp` finite-sum form
`∑ i, f (x i) • φ i`. -/
theorem lpSamplingError_eq_iSup_sub_sum_smul {𝕜 : Type*} [NormedRing 𝕜] {n : ℕ}
    (F : Set (D → 𝕜)) (p : ℝ≥0∞) (μ : Measure D) (x : Fin n → D) (φ : Fin n → Lp 𝕜 p μ) :
    lpSamplingError F p μ x φ =
      ⨆ f ∈ F, eLpNorm (fun t ↦ f t - ((∑ i : Fin n, f (x i) • φ i : Lp 𝕜 p μ) : D → 𝕜) t) p μ := by
  refine iSup_congr fun f ↦ iSup_congr fun _ ↦ eLpNorm_congr_ae ?_
  have h1 : ⇑(∑ i : Fin n, f (x i) • φ i) =ᵐ[μ] fun t ↦ ∑ i : Fin n, (f (x i) • φ i) t :=
    Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ f (x i) • φ i
  have h2 : ∀ᵐ t ∂μ, ∀ i : Fin n, (f (x i) • φ i) t = f (x i) * (φ i : D → 𝕜) t :=
    eventually_all.mpr fun i ↦ by
      filter_upwards [Lp.coeFn_smul (f (x i)) (φ i)] with t ht
      simpa [smul_eq_mul] using ht
  filter_upwards [h1, h2] with t ht1 ht2
  rw [ht1]
  congr 1
  exact (Finset.sum_congr rfl fun i _ ↦ ht2 i).symm

/-- When every `f ∈ F` lies in `MemLp f p μ`, `lpSamplingError` equals the supremum of extended
`Lp` distances `edist ((hf f hfF).toLp f) (∑ i, f (x i) • φ i)`. -/
theorem lpSamplingError_eq_iSup_edist {𝕜 : Type*} [NormedRing 𝕜] {n : ℕ}
    {F : Set (D → 𝕜)} {p : ℝ≥0∞} {μ : Measure D}
    (hf : ∀ f ∈ F, MemLp f p μ) (x : Fin n → D) (φ : Fin n → Lp 𝕜 p μ) :
    lpSamplingError F p μ x φ =
      ⨆ f : F, edist ((hf f.val f.property).toLp f.val) (∑ i : Fin n, f.val (x i) • φ i) := by
  rw [lpSamplingError_eq_iSup_sub_sum_smul, iSup_subtype']
  refine iSup_congr fun f ↦ ?_
  rw [Lp.edist_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [(hf f.val f.property).coeFn_toLp] with t ht
  simp [ht]

/-- Every particular choice of nodes `x` and functions `φ` upper-bounds
`eLpLinearSamplingNumber`. -/
theorem eLpLinearSamplingNumber_le_lpSamplingError {𝕜 : Type*} [NormedRing 𝕜] {n : ℕ}
    {F : Set (D → 𝕜)} {p : ℝ≥0∞} {μ : Measure D} (x : Fin n → D) (φ : Fin n → Lp 𝕜 p μ) :
    eLpLinearSamplingNumber n F p μ ≤ lpSamplingError F p μ x φ :=
  iInf_le_of_le x (iInf_le _ φ)

/-- Lower-bound characterization of `eLpLinearSamplingNumber`. -/
theorem le_eLpLinearSamplingNumber_iff {𝕜 : Type*} [NormedRing 𝕜] (n : ℕ)
    (F : Set (D → 𝕜)) (p : ℝ≥0∞) (μ : Measure D) {r : ℝ≥0∞} :
    r ≤ eLpLinearSamplingNumber n F p μ ↔
      ∀ (x : Fin n → D) (φ : Fin n → Lp 𝕜 p μ), r ≤ lpSamplingError F p μ x φ := by
  simp only [eLpLinearSamplingNumber, le_iInf_iff]

/-- Monotonicity of `eLpLinearSamplingNumber` in the function class `F`. -/
@[gcongr]
theorem eLpLinearSamplingNumber_mono_set {𝕜 : Type*} [NormedRing 𝕜] {n : ℕ}
    {F₁ F₂ : Set (D → 𝕜)} (hF : F₁ ⊆ F₂) (p : ℝ≥0∞) (μ : Measure D) :
    eLpLinearSamplingNumber n F₁ p μ ≤ eLpLinearSamplingNumber n F₂ p μ :=
  iInf₂_mono fun _ _ ↦ lpSamplingError_mono_set hF p μ _ _

/-- Increasing the sampling budget from `m` to `n` (`m ≤ n`) does not increase
`eLpLinearSamplingNumber` on a nonempty domain `D`. -/
theorem eLpLinearSamplingNumber_anti {𝕜 : Type*} [NormedRing 𝕜] {m n : ℕ} (hmn : m ≤ n)
    [Nonempty D] (F : Set (D → 𝕜)) (p : ℝ≥0∞) (μ : Measure D) :
    eLpLinearSamplingNumber n F p μ ≤ eLpLinearSamplingNumber m F p μ := by
  refine le_iInf₂ fun x φ ↦ ?_
  let x₀ : D := Classical.arbitrary D
  let x' : Fin n → D := fun i ↦ if h : i.val < m then x ⟨i.val, h⟩ else x₀
  let φ' : Fin n → Lp 𝕜 p μ := fun i ↦ if h : i.val < m then φ ⟨i.val, h⟩ else 0
  refine (eLpLinearSamplingNumber_le_lpSamplingError x' φ').trans ?_
  refine iSup₂_mono fun f _ ↦ (eLpNorm_congr_ae ?_).le
  have hzero : ∀ i : Fin n, ¬ i.val < m → (φ' i : D → 𝕜) =ᵐ[μ] 0 := by
    intro i hi
    simp only [φ', hi, ↓reduceDIte]
    exact Lp.coeFn_zero 𝕜 p μ
  have hall : ∀ᵐ t ∂μ, ∀ i : Fin n, ¬ i.val < m → (φ' i : D → 𝕜) t = 0 :=
    eventually_all.mpr fun i ↦ eventually_imp_distrib_left.mpr fun hi ↦ hzero i hi
  filter_upwards [hall] with t ht
  congr 1
  have hsplit : ∑ i : Fin n, f (x' i) * (φ' i : D → 𝕜) t =
      ∑ i : Fin n, if h : i.val < m then f (x ⟨i.val, h⟩) * (φ ⟨i.val, h⟩ : D → 𝕜) t else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i.val < m
    · simp [x', φ', h]
    · simp [h, ht i h]
  rw [hsplit]
  have hfilter : ∑ i : Fin n,
      (if h : i.val < m then f (x ⟨i.val, h⟩) * (φ ⟨i.val, h⟩ : D → 𝕜) t else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m),
        (if h : i.val < m then f (x ⟨i.val, h⟩) * (φ ⟨i.val, h⟩ : D → 𝕜) t else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hnot : ¬ i.val < m := fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    simp [hnot]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun (j : Fin m) _ ↦ (⟨j.val, lt_of_lt_of_le j.isLt hmn⟩ : Fin n))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ by simp [j.isLt])

/-- Zero-operator bound: on a nonempty domain `D`, `eLpLinearSamplingNumber n F p μ` is bounded by
the supremum of `eLpNorm f p μ` over `f ∈ F`. -/
theorem eLpLinearSamplingNumber_le_iSup_eLpNorm {𝕜 : Type*} [NormedRing 𝕜] [Nonempty D]
    (n : ℕ) (F : Set (D → 𝕜)) (p : ℝ≥0∞) (μ : Measure D) :
    eLpLinearSamplingNumber n F p μ ≤ ⨆ f ∈ F, eLpNorm f p μ := by
  let x : Fin n → D := fun _ ↦ Classical.arbitrary D
  let φ : Fin n → Lp 𝕜 p μ := fun _ ↦ 0
  refine (eLpLinearSamplingNumber_le_lpSamplingError x φ).trans ?_
  refine iSup₂_mono fun f _ ↦ (eLpNorm_congr_ae ?_).le
  have hz : ∀ᵐ t ∂μ, ∀ i : Fin n, (φ i : D → 𝕜) t = 0 :=
    eventually_all.mpr fun _ ↦ Lp.coeFn_zero 𝕜 p μ
  filter_upwards [hz] with t ht
  simp [ht]

@[simp, grind =]
theorem eLpLinearSamplingNumber_empty {𝕜 : Type*} [NormedRing 𝕜] [Nonempty D]
    (n : ℕ) (p : ℝ≥0∞) (μ : Measure D) :
    eLpLinearSamplingNumber (𝕜 := 𝕜) n (∅ : Set (D → 𝕜)) p μ = 0 :=
  eq_bot_iff.mpr ((eLpLinearSamplingNumber_le_lpSamplingError
    (fun _ : Fin n ↦ Classical.arbitrary D) (fun _ ↦ (0 : Lp 𝕜 p μ))).trans_eq (by simp))

/-- The $0$-th extended linear sampling number equals `⨆ f ∈ F, eLpNorm f p μ`. -/
theorem eLpLinearSamplingNumber_zero {𝕜 : Type*} [NormedRing 𝕜]
    (F : Set (D → 𝕜)) (p : ℝ≥0∞) (μ : Measure D) :
    eLpLinearSamplingNumber 0 F p μ = ⨆ f ∈ F, eLpNorm f p μ := by
  have h0 (x : Fin 0 → D) (φ : Fin 0 → Lp 𝕜 p μ) :
      lpSamplingError F p μ x φ = ⨆ f ∈ F, eLpNorm f p μ := by
    simp [lpSamplingError]
  refine le_antisymm ?_ (le_iInf₂ fun x φ ↦ (h0 x φ).ge)
  exact (eLpLinearSamplingNumber_le_lpSamplingError Fin.elim0 Fin.elim0).trans_eq
    (h0 Fin.elim0 Fin.elim0)

/-- Every particular choice of nodes `x` and functions `φ` upper-bounds
`eLinearSamplingNumber`. -/
theorem eLinearSamplingNumber_le_samplingOperatorError {n : ℕ} {F : Set (D → ℂ)}
    {p : ℝ≥0∞} {μ : Measure D} (x : Fin n → D) (φ : Fin n → Lp ℂ p μ) :
    eLinearSamplingNumber n F p μ ≤ samplingOperatorError F p μ x φ :=
  eLpLinearSamplingNumber_le_lpSamplingError x φ

/-- Monotonicity of `eLinearSamplingNumber` in the function class `F`. -/
@[gcongr]
theorem eLinearSamplingNumber_mono_set {n : ℕ} {F₁ F₂ : Set (D → ℂ)} (hF : F₁ ⊆ F₂)
    (p : ℝ≥0∞) (μ : Measure D) :
    eLinearSamplingNumber n F₁ p μ ≤ eLinearSamplingNumber n F₂ p μ :=
  eLpLinearSamplingNumber_mono_set hF p μ

/-- Increasing the sampling budget from `m` to `n` (`m ≤ n`) does not increase
`eLinearSamplingNumber` on a nonempty domain `D`. -/
theorem eLinearSamplingNumber_anti {m n : ℕ} (hmn : m ≤ n) [Nonempty D]
    (F : Set (D → ℂ)) (p : ℝ≥0∞) (μ : Measure D) :
    eLinearSamplingNumber n F p μ ≤ eLinearSamplingNumber m F p μ :=
  eLpLinearSamplingNumber_anti hmn F p μ

/-- Zero-operator bound: on a nonempty domain `D`, `eLinearSamplingNumber n F p μ` is bounded by
the supremum of `eLpNorm f p μ` over `f ∈ F`. -/
theorem eLinearSamplingNumber_le_iSup_eLpNorm [Nonempty D] (n : ℕ) (F : Set (D → ℂ))
    (p : ℝ≥0∞) (μ : Measure D) :
    eLinearSamplingNumber n F p μ ≤ ⨆ f ∈ F, eLpNorm f p μ :=
  eLpLinearSamplingNumber_le_iSup_eLpNorm n F p μ

/-! #### Operator Gelfand recovery widths (`eOperatorGelfandWidth`) -/

section OperatorGelfand

variable {𝕜 F E : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Any pair `(N, φ)` of continuous linear information `N : F →L[𝕜] (Fin n → 𝕜)` and recovery map
`φ : (Fin n → 𝕜) → E` upper-bounds `eOperatorGelfandWidth ι n`. -/
theorem eOperatorGelfandWidth_le (ι : F →L[𝕜] E) {n : ℕ}
    (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E) :
    eOperatorGelfandWidth ι n ≤ ⨆ f ∈ Metric.closedBall (0 : F) 1, ‖ι f - φ (N f)‖ₑ :=
  iInf_le_of_le N (iInf_le _ φ)

/-- Operator-norm upper bound on `eOperatorGelfandWidth`. -/
theorem eOperatorGelfandWidth_le_eNorm (ι : F →L[𝕜] E) (n : ℕ) :
    eOperatorGelfandWidth ι n ≤ ‖ι‖ₑ := by
  refine (eOperatorGelfandWidth_le ι (0 : F →L[𝕜] (Fin n → 𝕜)) 0).trans ?_
  simpa using (biSup_eNorm_closedBall_eq_eNorm ι).le

/-- Every extended operator Gelfand width is finite (`≠ ⊤`). -/
theorem eOperatorGelfandWidth_ne_top (ι : F →L[𝕜] E) (n : ℕ) :
    eOperatorGelfandWidth ι n ≠ ⊤ :=
  ((eOperatorGelfandWidth_le_eNorm ι n).trans_lt eNorm_lt_top).ne

/-- Operator Gelfand width is antitone (nonincreasing) in the information budget `n`. -/
theorem eOperatorGelfandWidth_antitone (ι : F →L[𝕜] E) :
    Antitone (eOperatorGelfandWidth ι) := by
  intro m n hmn
  refine le_iInf₂ fun N φ ↦ ?_
  let pad : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y j ↦ if hj : j.val < m then y ⟨j.val, hj⟩ else 0
        map_add' := fun _ _ ↦ by ext j; by_cases hj : j.val < m <;> simp [hj]
        map_smul' := fun _ _ ↦ by ext j; by_cases hj : j.val < m <;> simp [hj] }
  let φ' : (Fin n → 𝕜) → E := fun y ↦ φ (fun i ↦ y (Fin.castLE hmn i))
  have hcomp : ∀ f : F, φ' ((pad ∘L N) f) = φ (N f) := fun f ↦ by
    dsimp [φ', pad]; congr 1; ext i; simp [i.isLt]
  refine (eOperatorGelfandWidth_le ι (pad ∘L N) φ').trans_eq ?_
  simp only [hcomp]

/-- Equivalent formulation of `eOperatorGelfandWidth` over tuples `N : Fin n → StrongDual 𝕜 F`. -/
theorem eOperatorGelfandWidth_eq_iInf_strongDual (ι : F →L[𝕜] E) (n : ℕ) :
    eOperatorGelfandWidth ι n =
      ⨅ (N : Fin n → StrongDual 𝕜 F) (φ : (Fin n → 𝕜) → E),
        sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ N i f)‖ₑ) '' Metric.closedBall (0 : F) 1) := by
  simp_rw [sSup_image]
  refine le_antisymm (le_iInf₂ fun N φ ↦ ?_) (le_iInf₂ fun N φ ↦ ?_)
  · refine (eOperatorGelfandWidth_le ι (ContinuousLinearMap.pi N) φ).trans_eq ?_
    rfl
  · refine iInf_le_of_le (fun i ↦ ContinuousLinearMap.proj i ∘L N) (iInf_le_of_le φ ?_)
    have hproj : ∀ f : F, (fun i ↦ (ContinuousLinearMap.proj i ∘L N) f) = N f := fun _ ↦ rfl
    simp_rw [hproj]
    exact le_rfl

/-- Real projection of `eOperatorGelfandWidth ι n` agrees with the `Real.sInf` formulation over
bounded-error recovery pairs `(N, φ)`. -/
theorem eOperatorGelfandWidth_toReal_eq_sInf (ι : F →L[𝕜] E) (n : ℕ) :
    (eOperatorGelfandWidth ι n).toReal =
      sInf { r : ℝ | ∃ (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E),
        BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' Metric.closedBall 0 1) ∧
        sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' Metric.closedBall 0 1) = r } := by
  let S : Set ℝ :=
    { r : ℝ | ∃ (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E),
      BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' Metric.closedBall 0 1) = r }
  have hS_ne : S.Nonempty := by
    have hbdd0 : BddAbove
        ((fun f : F ↦ ‖ι f - (0 : (Fin n → 𝕜) → E) ((0 : F →L[𝕜] (Fin n → 𝕜)) f)‖) ''
          Metric.closedBall 0 1) := by
      refine ⟨‖ι‖, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      have hf1 : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
      simpa using (ι.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg ι) hf1)
    exact ⟨_, 0, 0, hbdd0, rfl⟩
  have hS_nn : ∀ r ∈ S, 0 ≤ r := by
    rintro _ ⟨_, _, -, rfl⟩
    exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _
  have hS_bdd : BddBelow S := ⟨0, hS_nn⟩
  have hsup_eq (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E)
      (hbdd : BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' Metric.closedBall 0 1)) :
      (⨆ f ∈ Metric.closedBall (0 : F) 1, ‖ι f - φ (N f)‖ₑ) =
        ENNReal.ofReal (sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' Metric.closedBall 0 1)) := by
    set r := sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' Metric.closedBall 0 1)
    have hle : (⨆ f ∈ Metric.closedBall (0 : F) 1, ‖ι f - φ (N f)‖ₑ) ≤ ENNReal.ofReal r := by
      refine iSup₂_le fun f hf ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨f, hf, rfl⟩)
    refine le_antisymm hle ?_
    have hfin : (⨆ f ∈ Metric.closedBall (0 : F) 1, ‖ι f - φ (N f)‖ₑ) ≠ ⊤ :=
      (hle.trans_lt ENNReal.ofReal_lt_top).ne
    rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    refine Real.sSup_le ?_ ENNReal.toReal_nonneg
    rintro _ ⟨f, hf, rfl⟩
    dsimp only
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hfin (le_biSup (fun x : F ↦ ‖ι x - φ (N x)‖ₑ) hf)
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨N, φ, hbdd, rfl⟩
    have hle : eOperatorGelfandWidth ι n ≤
        ENNReal.ofReal (sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' Metric.closedBall 0 1)) :=
      (eOperatorGelfandWidth_le ι N φ).trans_eq (hsup_eq N φ hbdd)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (Real.sSup_nonneg <| by
      rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _)] at htr
  · rw [← ENNReal.ofReal_le_iff_le_toReal (eOperatorGelfandWidth_ne_top ι n)]
    refine le_iInf₂ fun N φ ↦ ?_
    set E_enn := ⨆ f ∈ Metric.closedBall (0 : F) 1, ‖ι f - φ (N f)‖ₑ
    rcases eq_or_ne E_enn ⊤ with htop | hfin
    · simp [htop]
    have hbdd : BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' Metric.closedBall 0 1) := by
      refine ⟨E_enn.toReal, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      dsimp only
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono hfin (le_biSup (fun x : F ↦ ‖ι x - φ (N x)‖ₑ) hf)
    have hr_mem : sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' Metric.closedBall 0 1) ∈ S :=
      ⟨N, φ, hbdd, rfl⟩
    calc ENNReal.ofReal (sInf S)
        ≤ ENNReal.ofReal (sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' Metric.closedBall 0 1)) :=
          ENNReal.ofReal_le_ofReal (csInf_le hS_bdd hr_mem)
      _ = E_enn := (hsup_eq N φ hbdd).symm

/-- **General symmetric-fooling lower bound**: the operator Gelfand number
`(ι.gelfandNumber n : ℝ≥0∞)` is bounded above by `eOperatorGelfandWidth ι n`. -/
theorem gelfandNumber_le_eOperatorGelfandWidth (ι : F →L[𝕜] E) (n : ℕ) :
    (ι.gelfandNumber n : ℝ≥0∞) ≤ eOperatorGelfandWidth ι n := by
  refine le_iInf₂ fun N φ ↦ ?_
  let M : Submodule 𝕜 F := LinearMap.ker (N : F →ₗ[𝕜] (Fin n → 𝕜))
  have hM : Module.rank 𝕜 (F ⧸ M) ≤ n := by
    have hfn : Module.rank 𝕜 (Fin n → 𝕜) = n := by simp
    have hle := (N : F →ₗ[𝕜] (Fin n → 𝕜)).quotKerEquivRange.lift_rank_eq.le.trans
      (Cardinal.lift_le.mpr ((Submodule.rank_le _).trans_eq hfn))
    rwa [Cardinal.lift_natCast, Cardinal.lift_le_natCast_iff] at hle
  have hgn : (ι.gelfandNumber n : ℝ≥0∞) ≤ ‖ι ∘L M.subtypeL‖ₑ := by
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact ι.gelfandNumber_le hM
  refine hgn.trans ?_
  rw [← biSup_eNorm_closedBall_eq_eNorm (ι ∘L M.subtypeL)]
  refine iSup₂_le fun m hm ↦ ?_
  set f : F := m.val
  have hf_ball : f ∈ Metric.closedBall (0 : F) 1 := by
    simpa [f, Metric.mem_closedBall, dist_zero_right] using hm
  have hneg_ball : -f ∈ Metric.closedBall (0 : F) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hf_ball
  have hNf : N f = 0 := m.property
  have hNneg : N (-f) = 0 := by simp [hNf]
  set S := ⨆ g ∈ Metric.closedBall (0 : F) 1, ‖ι g - φ (N g)‖ₑ
  have h1 : ‖ι f - φ 0‖ₑ ≤ S := by
    simpa only [hNf] using le_biSup (fun g ↦ ‖ι g - φ (N g)‖ₑ) hf_ball
  have h2 : ‖ι (-f) - φ 0‖ₑ ≤ S := by
    simpa only [hNneg] using le_biSup (fun g ↦ ‖ι g - φ (N g)‖ₑ) hneg_ball
  have hsplit : (2 : 𝕜) • ι f = (ι f - φ 0) - (ι (-f) - φ 0) := by
    rw [map_neg, two_smul]; abel
  have hnorm2 : ‖(2 : 𝕜)‖ₑ = 2 := by
    rw [← ofReal_norm, RCLike.norm_ofNat]
    simp
  have htwo : 2 * ‖ι f‖ₑ ≤ 2 * S := by
    calc 2 * ‖ι f‖ₑ = ‖(2 : 𝕜) • ι f‖ₑ := by rw [eNorm_smul, hnorm2]
      _ = ‖(ι f - φ 0) - (ι (-f) - φ 0)‖ₑ := by rw [hsplit]
      _ ≤ ‖ι f - φ 0‖ₑ + ‖ι (-f) - φ 0‖ₑ := eNorm_sub_le
      _ ≤ S + S := add_le_add h1 h2
      _ = 2 * S := (two_mul S).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp htwo

/-- The $0$-th extended operator Gelfand width equals `‖ι‖ₑ`. -/
theorem eOperatorGelfandWidth_zero (ι : F →L[𝕜] E) :
    eOperatorGelfandWidth ι 0 = ‖ι‖ₑ := by
  refine le_antisymm (eOperatorGelfandWidth_le_eNorm ι 0) ?_
  simpa [eNorm_eq_nnNorm] using gelfandNumber_le_eOperatorGelfandWidth ι 0

/-- Operator Gelfand width never exceeds the $n$-th approximation number (singular value). -/
theorem eOperatorGelfandWidth_le_singularValue {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (ι : F →L[𝕜] E) (n : ℕ) :
    eOperatorGelfandWidth ι n ≤ (ι.singularValue n : ℝ≥0∞) := by
  have : Nonempty { T : F →L[𝕜] E // T.rank ≤ n } := ⟨⟨0, by simp⟩⟩
  rw [ContinuousLinearMap.singularValue_def, ENNReal.coe_iInf]
  refine le_iInf fun T ↦ ?_
  let R : Submodule 𝕜 E := LinearMap.range (T.val : F →ₗ[𝕜] E)
  have hfd : FiniteDimensional 𝕜 R :=
    Module.rank_lt_aleph0_iff.mp (T.property.trans_lt Cardinal.natCast_lt_aleph0)
  let k : ℕ := Module.finrank 𝕜 R
  have hkn : k ≤ n := by
    have hr : (k : Cardinal) = Module.rank 𝕜 R := Module.finrank_eq_rank 𝕜 R
    exact_mod_cast hr.trans_le T.property
  let b : Module.Basis (Fin k) 𝕜 R := Module.finBasis 𝕜 R
  let coordL : Fin k → (R →L[𝕜] 𝕜) := fun j ↦
    LinearMap.toContinuousLinearMap (b.coord j)
  let N : F →L[𝕜] (Fin n → 𝕜) := ContinuousLinearMap.pi fun i : Fin n ↦
    if hi : i.val < k then (coordL ⟨i.val, hi⟩).comp (T.val.codRestrict R fun f ↦ ⟨f, rfl⟩) else 0
  let φ : (Fin n → 𝕜) → E := fun y ↦ ∑ j : Fin k, y (Fin.castLE hkn j) • (b j : E)
  have hcomp : ∀ f : F, φ (N f) = T.val f := fun f ↦ by
    have hrepr : ∑ j : Fin k, b.repr ⟨T.val f, ⟨f, rfl⟩⟩ j • (b j : E) = T.val f := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congr_arg Subtype.val (b.sum_repr ⟨T.val f, ⟨f, rfl⟩⟩)
    rw [← hrepr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [N, coordL, j.isLt]
    rfl
  refine (eOperatorGelfandWidth_le ι N φ).trans ?_
  have hsub : ∀ f : F, ‖ι f - φ (N f)‖ₑ = ‖(ι - T.val) f‖ₑ := fun f ↦ by
    rw [hcomp, sub_apply]
  simp_rw [hsub, biSup_eNorm_closedBall_eq_eNorm, eNorm_eq_nnNorm]
  exact le_rfl

/-- **Hilbert-domain collapse**: when `F` is a complete inner product space over `ℝ` or `ℂ`,
`eOperatorGelfandWidth ι n = (ι.singularValue n : ℝ≥0∞)`. -/
theorem eOperatorGelfandWidth_eq_singularValue {F E : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [CompleteSpace F] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : F →L[𝕜] E) (n : ℕ) :
    eOperatorGelfandWidth ι n = (ι.singularValue n : ℝ≥0∞) := by
  refine le_antisymm (eOperatorGelfandWidth_le_singularValue ι n) ?_
  rw [← ι.gelfandNumber_eq_singularValue n]
  exact gelfandNumber_le_eOperatorGelfandWidth ι n

end OperatorGelfand

/-! #### Normed-space Gelfand widths and hierarchy inequalities -/

/-- Increasing the codimension budget from `m` to `n` (`m ≤ n`) does not increase the Gelfand
width `normedEGelfandWidth`. -/
theorem normedEGelfandWidth_anti {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    {m n : ℕ} (hmn : m ≤ n) {p : ℝ≥0∞} {μ : Measure D} (J : H → Lp ℂ p μ) :
    normedEGelfandWidth n J ≤ normedEGelfandWidth m J := by
  refine le_iInf fun M ↦ le_iInf fun hM_closed ↦ le_iInf fun hM_codim ↦ ?_
  exact iInf_le_of_le M (iInf_le_of_le hM_closed
    (iInf_le_of_le (hM_codim.trans (Nat.cast_le.mpr hmn)) le_rfl))

/-- The zeroth Gelfand width equals the supremum of `‖J f‖ₑ` over the closed unit ball of `H`. -/
theorem normedEGelfandWidth_zero {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    {p : ℝ≥0∞} {μ : Measure D} (J : H → Lp ℂ p μ) :
    normedEGelfandWidth 0 J = ⨆ f ∈ Metric.closedBall (0 : H) 1, ‖J f‖ₑ := by
  apply le_antisymm
  · refine iInf_le_of_le (⊤ : Submodule ℂ H) (iInf_le_of_le isClosed_univ (iInf_le_of_le ?_ ?_))
    · have : Subsingleton (H ⧸ (⊤ : Submodule ℂ H)) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      simp
    · simp
  · refine le_iInf fun M ↦ le_iInf fun _ ↦ le_iInf fun hM_codim ↦ ?_
    have h0 : Module.rank ℂ (H ⧸ M) = 0 := le_antisymm (by simpa using hM_codim) bot_le
    have : Subsingleton (H ⧸ M) := rank_zero_iff.mp h0
    have htop : M = ⊤ := Submodule.Quotient.subsingleton_iff.mp inferInstance
    simp [htop]

/-- Injectivity of Gelfand width: if two maps `J₁` and `J₂` have the same extended norms on every
vector (for instance, upon composing with an isometry), they have the same Gelfand widths. -/
theorem normedEGelfandWidth_congr_eNorm {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    {D₁ D₂ : Type*} [MeasurableSpace D₁] [MeasurableSpace D₂]
    {p₁ p₂ : ℝ≥0∞} {μ₁ : Measure D₁} {μ₂ : Measure D₂}
    (n : ℕ) (J₁ : H → Lp ℂ p₁ μ₁) (J₂ : H → Lp ℂ p₂ μ₂)
    (h : ∀ f : H, ‖J₁ f‖ₑ = ‖J₂ f‖ₑ) :
    normedEGelfandWidth n J₁ = normedEGelfandWidth n J₂ := by
  simp only [normedEGelfandWidth, h]

/-- Unification with operator Gelfand numbers: for any continuous linear embedding
`J : H →L[ℂ] Lp ℂ p μ`, `normedEGelfandWidth n J` coincides with `(J.gelfandNumber n : ℝ≥0∞)`. -/
theorem normedEGelfandWidth_eq_gelfandNumber {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} {μ : Measure D} [Fact (1 ≤ p)]
    (n : ℕ) (J : H →L[ℂ] Lp ℂ p μ) :
    normedEGelfandWidth n J = (J.gelfandNumber n : ℝ≥0∞) := by
  have hne : Nonempty { M : Submodule ℂ H // IsClosed (M : Set H) ∧ Module.rank ℂ (H ⧸ M) ≤ n } :=
    ⟨⟨⊤, isClosed_univ, by
      have : Subsingleton (H ⧸ (⊤ : Submodule ℂ H)) := Submodule.Quotient.subsingleton_iff.mpr rfl
      simp⟩⟩
  rw [ContinuousLinearMap.gelfandNumber_def, ENNReal.coe_iInf]
  have hsec (M : Submodule ℂ H) :
      (⨆ f ∈ Metric.closedBall (0 : H) 1 ∩ (M : Set H), ‖J f‖ₑ) =
        (‖J ∘L M.subtypeL‖₊ : ℝ≥0∞) := by
    rw [← eNorm_eq_nnNorm, ← biSup_eNorm_closedBall_eq_eNorm (J ∘L M.subtypeL)]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun f hf ↦ ?_
      exact le_biSup (fun m : M ↦ ‖(J ∘L M.subtypeL) m‖ₑ) (i := ⟨f, hf.2⟩)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hf.1)
    · refine iSup₂_le fun m hm ↦ ?_
      exact le_biSup (fun f : H ↦ ‖J f‖ₑ)
        ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hm, m.property⟩
  refine le_antisymm ?_ ?_
  · refine le_iInf fun M ↦ ?_
    exact iInf_le_of_le M.val (iInf_le_of_le M.property.1 (iInf_le_of_le M.property.2
        (hsec M.val).le))
  · refine le_iInf fun M ↦ le_iInf fun hMc ↦ le_iInf fun hMr ↦ ?_
    exact iInf_le_of_le ⟨M, hMc, hMr⟩ (hsec M).ge

/-- Real-valued unification with operator Gelfand numbers: `normedGelfandWidth n J` equals
`(J.gelfandNumber n : ℝ)`. -/
theorem normedGelfandWidth_eq_gelfandNumber {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} {μ : Measure D} [Fact (1 ≤ p)]
    (n : ℕ) (J : H →L[ℂ] Lp ℂ p μ) :
    normedGelfandWidth n J = (J.gelfandNumber n : ℝ) := by
  rw [normedGelfandWidth, normedEGelfandWidth_eq_gelfandNumber, ENNReal.coe_toReal]

/-- Bridge to `Metric.setGelfandWidth`: `normedGelfandWidth n J` is bounded above by the set
Gelfand width `Metric.setGelfandWidth ℂ (J '' Metric.closedBall 0 1) n`. -/
theorem normedGelfandWidth_le_setGelfandWidth_image_closedBall {H : Type*}
    [SeminormedAddCommGroup H] [NormedSpace ℂ H] {p : ℝ≥0∞} {μ : Measure D} [Fact (1 ≤ p)]
    (n : ℕ) (J : H →L[ℂ] Lp ℂ p μ) :
    normedGelfandWidth n J ≤ Metric.setGelfandWidth ℂ (J '' Metric.closedBall (0 : H) 1) n := by
  rw [normedGelfandWidth_eq_gelfandNumber]
  exact Metric.gelfandNumber_le_setGelfandWidth_image_closedBall J n

/-- When the dual precomposition `ContinuousLinearMap.precomp ℂ J` has dense range,
`normedGelfandWidth n J` coincides with `Metric.setGelfandWidth ℂ (J '' closedBall 0 1) n`. -/
theorem normedGelfandWidth_eq_setGelfandWidth_image_closedBall {H : Type*}
    [SeminormedAddCommGroup H] [NormedSpace ℂ H] {p : ℝ≥0∞} {μ : Measure D} [Fact (1 ≤ p)]
    (n : ℕ) {J : H →L[ℂ] Lp ℂ p μ}
    (hJ : DenseRange (ContinuousLinearMap.precomp ℂ J :
      StrongDual ℂ (Lp ℂ p μ) →L[ℂ] StrongDual ℂ H)) :
    normedGelfandWidth n J = Metric.setGelfandWidth ℂ (J '' Metric.closedBall (0 : H) 1) n := by
  rw [normedGelfandWidth_eq_gelfandNumber,
    Metric.setGelfandWidth_image_closedBall_eq_gelfandNumber hJ n]

/-- Kernel characterization of Gelfand width: `normedEGelfandWidth n J` equals the infimum of
$\sup_{f \in B_H \cap \ker N} \|J f\|_{L_p(\mu)}$ over all continuous linear information maps
`N : H →L[ℂ] (Fin n → ℂ)`. -/
theorem normedEGelfandWidth_eq_iInf_ker_continuousLinearMap {H : Type*}
    [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    (n : ℕ) {p : ℝ≥0∞} {μ : Measure D} (J : H → Lp ℂ p μ) :
    normedEGelfandWidth n J =
      ⨅ (N : H →L[ℂ] (Fin n → ℂ)),
        ⨆ f ∈ Metric.closedBall (0 : H) 1 ∩ (LinearMap.ker N.toLinearMap : Set H), ‖J f‖ₑ := by
  apply le_antisymm
  · refine le_iInf fun N ↦ ?_
    let φ : Fin n → StrongDual ℂ H := fun i ↦ ContinuousLinearMap.proj i ∘L N
    have hker : LinearMap.ker N.toLinearMap =
        ⨅ i : Fin n, LinearMap.ker (φ i : H →ₗ[ℂ] ℂ) := by
      ext x; simp [φ, Submodule.mem_iInf, funext_iff]
    rw [hker]
    exact iInf_le_of_le _ (iInf_le_of_le (Metric.isClosed_iInf_ker φ)
      (iInf_le_of_le (Metric.rank_quotient_iInf_ker_le φ) le_rfl))
  · refine le_iInf fun M ↦ le_iInf fun hM_closed ↦ le_iInf fun hM_codim ↦ ?_
    obtain ⟨φ, rfl⟩ := Metric.exists_strongDual_fin_iInf_ker_eq hM_closed hM_codim
    let N : H →L[ℂ] (Fin n → ℂ) := ContinuousLinearMap.pi φ
    have hker : LinearMap.ker N.toLinearMap =
        ⨅ i : Fin n, LinearMap.ker (φ i : H →ₗ[ℂ] ℂ) := by
      ext x; simp [N, Submodule.mem_iInf, funext_iff]
    refine iInf_le_of_le N ?_
    rw [hker]

/-- Symmetry kernel lemma: if `N f = 0` for a vector `f` in the closed unit ball of `H`, then
`‖J f‖ₑ ≤ sup_{g ∈ B_H} ‖J g - ψ (N g)‖ₑ` for every reconstruction map `ψ`. -/
theorem eNorm_le_gelfand_sup_of_mem_ker {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    {p : ℝ≥0∞} {μ : Measure D} [Fact (1 ≤ p)] (J : H →ₗ[ℂ] Lp ℂ p μ)
    {n : ℕ} (N : H →ₗ[ℂ] (Fin n → ℂ)) (ψ : (Fin n → ℂ) → Lp ℂ p μ)
    {f : H} (hf : ‖f‖ ≤ 1) (hker : N f = 0) :
    ‖J f‖ₑ ≤ ⨆ g ∈ Metric.closedBall (0 : H) 1, ‖J g - ψ (N g)‖ₑ := by
  have hf_mem : f ∈ Metric.closedBall (0 : H) 1 := by simpa using hf
  have hneg_mem : -f ∈ Metric.closedBall (0 : H) 1 := by simpa using hf
  have h1 : ‖J f - ψ 0‖ₑ ≤ ⨆ g ∈ Metric.closedBall (0 : H) 1, ‖J g - ψ (N g)‖ₑ := by
    simpa [hker] using le_biSup (fun g ↦ ‖J g - ψ (N g)‖ₑ) hf_mem
  have h2 : ‖J (-f) - ψ 0‖ₑ ≤ ⨆ g ∈ Metric.closedBall (0 : H) 1, ‖J g - ψ (N g)‖ₑ := by
    have hker_neg : N (-f) = 0 := by simp [hker]
    simpa [hker_neg] using le_biSup (fun g ↦ ‖J g - ψ (N g)‖ₑ) hneg_mem
  set S := ⨆ g ∈ Metric.closedBall (0 : H) 1, ‖J g - ψ (N g)‖ₑ
  have htwo : ‖(2 : ℂ) • J f‖ₑ ≤ S + S := by
    have hsplit : (2 : ℂ) • J f = (J f - ψ 0) - (J (-f) - ψ 0) := by
      rw [map_neg, two_smul]
      abel
    rw [hsplit]
    exact eNorm_sub_le.trans (add_le_add h1 h2)
  have hnorm2 : ‖(2 : ℂ) • J f‖ₑ = 2 * ‖J f‖ₑ := by
    rw [eNorm_smul, ← ofReal_norm]
    norm_num
  rw [hnorm2, ← two_mul] at htwo
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp htwo

/-- Gelfand width is bounded above by the worst-case error of any (possibly nonlinear) recovery
algorithm `ψ ∘ N` using continuous linear information `N : H →L[ℂ] (Fin n → ℂ)`. -/
theorem normedEGelfandWidth_le_iSup_sub_comp {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} {μ : Measure D} [Fact (1 ≤ p)] (J : H →ₗ[ℂ] Lp ℂ p μ)
    {n : ℕ} (N : H →L[ℂ] (Fin n → ℂ)) (ψ : (Fin n → ℂ) → Lp ℂ p μ) :
    normedEGelfandWidth n J ≤ ⨆ g ∈ Metric.closedBall (0 : H) 1, ‖J g - ψ (N g)‖ₑ := by
  rw [normedEGelfandWidth_eq_iInf_ker_continuousLinearMap]
  refine iInf_le_of_le N (iSup₂_le fun f hf ↦ ?_)
  have hf1 : ‖f‖ ≤ 1 := by simpa using hf.1
  have hker : N.toLinearMap f = 0 := hf.2
  exact eNorm_le_gelfand_sup_of_mem_ker J N.toLinearMap ψ hf1 hker

/-- The closed-subspace Gelfand width `normedEGelfandWidth` never exceeds the operator recovery
Gelfand width `eOperatorGelfandWidth`. -/
theorem normedEGelfandWidth_le_eOperatorGelfandWidth {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} {μ : Measure D} [Fact (1 ≤ p)]
    (n : ℕ) (J : H →L[ℂ] Lp ℂ p μ) :
    normedEGelfandWidth n J ≤ eOperatorGelfandWidth J n := by
  rw [normedEGelfandWidth_eq_gelfandNumber]
  exact gelfandNumber_le_eOperatorGelfandWidth J n

/-- Zero-operator bound on Gelfand width: `normedEGelfandWidth n J ≤ ‖J‖ₑ`. -/
theorem normedEGelfandWidth_le_eNorm {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    {p : ℝ≥0∞} {μ : Measure D} [Fact (1 ≤ p)] (n : ℕ) (J : H →L[ℂ] Lp ℂ p μ) :
    normedEGelfandWidth n J ≤ ‖J‖ₑ := by
  rw [normedEGelfandWidth_eq_gelfandNumber, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
  exact J.gelfandNumber_le_nnnorm n

/-- The Gelfand width `normedEGelfandWidth` never exceeds the extended-real approximation number
`(J.singularValue n : ℝ≥0∞)`. -/
theorem normedEGelfandWidth_le_singularValue {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} {μ : Measure D} [Fact (1 ≤ p)]
    (n : ℕ) (J : H →L[ℂ] Lp ℂ p μ) :
    normedEGelfandWidth n J ≤ (J.singularValue n : ℝ≥0∞) := by
  rw [normedEGelfandWidth_eq_gelfandNumber, ENNReal.coe_le_coe]
  exact J.gelfandNumber_le_singularValue n

/-- Real-valued hierarchy inequality $c_n(H, L_p(\mu)) \le a_n(H, L_p(\mu))$. -/
theorem normedGelfandWidth_le_normedLinearWidth {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} {μ : Measure D} [Fact (1 ≤ p)]
    (n : ℕ) (J : H →L[ℂ] Lp ℂ p μ) :
    normedGelfandWidth n J ≤ normedLinearWidth n J := by
  exact ENNReal.toReal_mono ENNReal.coe_ne_top (normedEGelfandWidth_le_singularValue n J)

/-- Lower bound criterion for `normedGelfandWidth`: if `0 ≤ r`, `normedEGelfandWidth n J ≠ ⊤`, and
`ENNReal.ofReal r ≤ normedEGelfandWidth n J`, then `r ≤ normedGelfandWidth n J`. -/
theorem le_normedGelfandWidth_of_ofReal_le {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℂ H] {n : ℕ} {p : ℝ≥0∞} {μ : Measure D} {J : H → Lp ℂ p μ} {r : ℝ}
    (hr : 0 ≤ r) (hfin : normedEGelfandWidth n J ≠ ⊤)
    (hle : ENNReal.ofReal r ≤ normedEGelfandWidth n J) :
    r ≤ normedGelfandWidth n J := by
  have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr hle
  rwa [ENNReal.toReal_ofReal hr] at htr

/-- When `J : H →L[ℂ] Lp ℂ p μ` agrees $\mu$-a.e. with a realization `ι : H → (D → ℂ)` whose point
evaluations are continuous linear functionals on `H`, the approximation number is bounded by the
linear sampling number: $a_n(H, L_p(\mu)) \le g_n^{\mathrm{lin}}(H, L_p(\mu))$. -/
theorem singularValue_le_normedELinearSamplingNumber {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} {μ : Measure D} [Fact (1 ≤ p)]
    (n : ℕ) (J : H →L[ℂ] Lp ℂ p μ) (evalCLM : D → (H →L[ℂ] ℂ))
    (hae : ∀ f : H, (J f : D → ℂ) =ᵐ[μ] fun t ↦ evalCLM t f) :
    (J.singularValue n : ℝ≥0∞) ≤
      normedELinearSamplingNumber n (fun f t ↦ evalCLM t f) p μ := by
  refine le_iInf₂ fun x φ ↦ ?_
  let R : H →L[ℂ] Lp ℂ p μ := ∑ i : Fin n, (evalCLM (x i)).smulRight (φ i)
  have hrank : R.rank ≤ n := by
    let S : Submodule ℂ (Lp ℂ p μ) := Submodule.span ℂ (Set.range φ)
    have hsub : LinearMap.range R.toLinearMap ≤ S := by
      rintro _ ⟨f, rfl⟩
      have hRf : R.toLinearMap f = ∑ i : Fin n, evalCLM (x i) f • φ i := by simp [R]
      rw [hRf]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    calc
      LinearMap.rank R.toLinearMap ≤ Module.rank ℂ S := Submodule.rank_mono hsub
      _ ≤ #(Set.range φ) := rank_span_le _
      _ ≤ n := by simpa using Cardinal.mk_range_le_lift (f := φ)
  have hR_le : (J.singularValue n : ℝ≥0∞) ≤ ‖J - R‖ₑ := by
    rw [eNorm_eq_nnNorm]
    exact ENNReal.coe_le_coe.mpr (J.singularValue_le_nnnorm_sub hrank)
  refine hR_le.trans ?_
  rw [← biSup_eNorm_closedBall_eq_eNorm (J - R)]
  refine iSup₂_le fun g hg_ball ↦ ?_
  have hJg : ‖(J - R) g‖ₑ =
      eLpNorm (fun t ↦ evalCLM t g - ∑ i : Fin n, evalCLM (x i) g * (φ i : D → ℂ) t) p μ := by
    rw [Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    have hsum_ae : ((∑ i : Fin n, evalCLM (x i) g • φ i : Lp ℂ p μ) : D → ℂ) =ᵐ[μ]
        fun t ↦ ∑ i : Fin n, evalCLM (x i) g * (φ i : D → ℂ) t := by
      have h1 := Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin n ↦ evalCLM (x i) g • φ i)
      have hsmul : ∀ᵐ t ∂μ, ∀ i : Fin n,
          ((evalCLM (x i) g • φ i : Lp ℂ p μ) : D → ℂ) t =
            evalCLM (x i) g * (φ i : D → ℂ) t :=
        eventually_all.mpr fun i ↦ Lp.coeFn_smul (evalCLM (x i) g) (φ i)
      filter_upwards [h1, hsmul] with t ht1 ht2
      rw [ht1]
      exact Finset.sum_congr rfl fun i _ ↦ ht2 i
    have hRg : R g = ∑ i : Fin n, evalCLM (x i) g • φ i := by simp [R]
    filter_upwards [Lp.coeFn_sub (J g) (R g), hae g, hRg ▸ hsum_ae] with t hsub_t hJ_t hR_t
    simp only [sub_apply]
    rw [hsub_t, Pi.sub_apply, hJ_t, hR_t]
  rw [hJg]
  exact le_biSup (fun h : D → ℂ ↦
    eLpNorm (fun t ↦ h t - ∑ i : Fin n, h (x i) * (φ i : D → ℂ) t) p μ) ⟨g, hg_ball, rfl⟩

/-- Real-valued hierarchy inequality $a_n(H, L_p(\mu)) \le g_n^{\mathrm{lin}}(H, L_p(\mu))$ when
`normedELinearSamplingNumber` is finite. -/
theorem normedLinearWidth_le_normedLinearSamplingNumber {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℂ H] {p : ℝ≥0∞} {μ : Measure D} [Fact (1 ≤ p)]
    (n : ℕ) (J : H →L[ℂ] Lp ℂ p μ) (evalCLM : D → (H →L[ℂ] ℂ))
    (hae : ∀ f : H, (J f : D → ℂ) =ᵐ[μ] fun t ↦ evalCLM t f)
    (hfin : normedELinearSamplingNumber n (fun f t ↦ evalCLM t f) p μ ≠ ⊤) :
    normedLinearWidth n J ≤ normedLinearSamplingNumber n (fun f t ↦ evalCLM t f) p μ := by
  exact (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hfin).mpr
    (singularValue_le_normedELinearSamplingNumber n J evalCLM hae)

end Widths

/-! ### 2. Countable-sphere duality and the Christoffel (spectral) function -/

section Christoffel

variable {D : Type*} [MeasurableSpace D]

/-- **Countable-sphere $L_\infty(\mu)$ duality**: if `u : Fin m → D → ℂ` satisfies
`eLpNorm (fun x ↦ ∑ j, c j * u j x) ⊤ μ ≤ B` for every vector `c` in the closed unit ball of
`EuclideanSpace ℂ (Fin m)`, then `∑ j, ‖u j x‖ ^ 2 ≤ B.toReal ^ 2` holds $\mu$-almost everywhere
whenever `B ≠ ⊤`. -/
theorem ae_sum_norm_sq_le_of_linear_eLpNorm_top_le {m : ℕ} {u : Fin m → D → ℂ} {μ : Measure D}
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hub : ∀ c : EuclideanSpace ℂ (Fin m), ‖c‖ ≤ 1 →
      eLpNorm (fun x ↦ ∑ j : Fin m, c.ofLp j * u j x) ⊤ μ ≤ B) :
    ∀ᵐ x ∂μ, ∑ j : Fin m, ‖u j x‖ ^ 2 ≤ B.toReal ^ 2 := by
  let S : Set (EuclideanSpace ℂ (Fin m)) := Metric.closedBall 0 1
  obtain ⟨Q, hQ_cnt, hQ_sub, hQ_dense⟩ := TopologicalSpace.exists_countable_dense_subset S
  have hQ_ae : ∀ c ∈ Q, ∀ᵐ x ∂μ, ‖∑ j : Fin m, c.ofLp j * u j x‖ ≤ B.toReal := by
    intro c hc
    have hc1 : ‖c‖ ≤ 1 := by simpa [S] using hQ_sub hc
    have hle : eLpNormEssSup (fun x ↦ ∑ j : Fin m, c.ofLp j * u j x) μ ≤ B :=
      eLpNormEssSup_le_eLpNorm_top.trans (hub c hc1)
    have hae := eNorm_ae_le_eLpNormEssSup (fun x ↦ ∑ j : Fin m, c.ofLp j * u j x) μ
    filter_upwards [hae] with x hx
    have hx' : (‖∑ j : Fin m, c.ofLp j * u j x‖ₑ : ℝ≥0∞) ≤ B := hx.trans hle
    exact (ENNReal.ofReal_le_iff_le_toReal hB).mp ((ofReal_norm _).trans_le hx')
  have hall : ∀ᵐ x ∂μ, ∀ c ∈ Q, ‖∑ j : Fin m, c.ofLp j * u j x‖ ≤ B.toReal :=
    (eventually_countable_ball hQ_cnt).mpr hQ_ae
  filter_upwards [hall] with x hx
  have hS : ∀ c ∈ S, ‖∑ j : Fin m, c.ofLp j * u j x‖ ≤ B.toReal := by
    have hcont : Continuous (fun c : EuclideanSpace ℂ (Fin m) ↦
        ‖∑ j : Fin m, c.ofLp j * u j x‖) := by
      fun_prop
    intro c hc
    have hmem : c ∈ closure Q := hQ_dense hc
    exact isClosed_le hcont continuous_const |>.closure_subset_iff.mpr hx hmem
  set s : ℝ := Real.sqrt (∑ j : Fin m, ‖u j x‖ ^ 2)
  rcases eq_or_ne s 0 with hs0 | hsnz
  · have hsum0 : ∑ j : Fin m, ‖u j x‖ ^ 2 = 0 :=
      (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hs0
    rw [hsum0]
    positivity
  · have hspos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsnz)
    let c : EuclideanSpace ℂ (Fin m) :=
      WithLp.toLp 2 fun j : Fin m ↦ conj (u j x) / (s : ℂ)
    have hc_norm : ‖c‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ j : Fin m, ‖c.ofLp j‖ ^ 2 = 1 := by
        have hterm : ∀ j : Fin m, ‖c.ofLp j‖ ^ 2 = ‖u j x‖ ^ 2 / s ^ 2 := by
          intro j
          simp only [c, norm_div, RCLike.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg hspos.le, div_pow]
        simp_rw [hterm, ← Finset.sum_div]
        have hs2 : s ^ 2 = ∑ j : Fin m, ‖u j x‖ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [← hs2, div_self (pow_ne_zero 2 hsnz)]
      rw [hsq, Real.sqrt_one]
    have hc_S : c ∈ S := by simpa [S] using hc_norm
    have hval := hS c hc_S
    have heval : ∑ j : Fin m, c.ofLp j * u j x = (s : ℂ) := by
      have hterm : ∀ j : Fin m, c.ofLp j * u j x = ((‖u j x‖ ^ 2 : ℝ) : ℂ) / (s : ℂ) := by
        intro j
        simp [c, div_mul_eq_mul_div, RCLike.conj_mul]
      simp_rw [hterm, ← Finset.sum_div]
      rw [← Complex.ofReal_sum]
      have hs2 : ∑ j : Fin m, ‖u j x‖ ^ 2 = s ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
      rw [hs2, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hsnz)]
    rw [heval, Complex.norm_real, Real.norm_of_nonneg hspos.le] at hval
    have hsq_le : s ^ 2 ≤ B.toReal ^ 2 := pow_le_pow_left₀ hspos.le hval 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq_le

/-- Extended-real Christoffel (spectral) constant
$\Lambda(V) = \sup_{f \in V, \, \|f\|_2 \neq 0} \|f\|_\infty / \|f\|_2$ of a subspace
$V \subseteq (D \to \mathbb{C})$ with respect to `μ`. -/
@[expose]
def eChristoffel (V : Submodule ℂ (D → ℂ)) (μ : Measure D) : ℝ≥0∞ :=
  ⨆ f ∈ V, if eLpNorm f 2 μ = 0 then 0 else eLpNorm f ⊤ μ / eLpNorm f 2 μ

/-- Real-valued Christoffel (spectral) constant $\Lambda(V)$ of `V` with respect to `μ`. -/
@[expose]
def christoffel (V : Submodule ℂ (D → ℂ)) (μ : Measure D) : ℝ :=
  (eChristoffel V μ).toReal

/-- Strong pointwise-supremum Christoffel constant
$\Lambda_{\sup}(V) = \sup_{f \in V, \, \|f\|_2 \neq 0} (\sup_{x \in D} |f(x)|) / \|f\|_2$. -/
@[expose]
def eSupChristoffel (V : Submodule ℂ (D → ℂ)) (μ : Measure D) : ℝ≥0∞ :=
  ⨆ f ∈ V, if eLpNorm f 2 μ = 0 then 0 else (⨆ x : D, ‖f x‖ₑ) / eLpNorm f 2 μ

/-- The Christoffel constant of the zero subspace `⊥` vanishes. -/
@[simp]
theorem eChristoffel_bot (μ : Measure D) :
    eChristoffel (⊥ : Submodule ℂ (D → ℂ)) μ = 0 := by
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun f hf ↦ ?_)
  rw [(Submodule.mem_bot ℂ).mp hf]
  simp

/-- Monotonicity of `eChristoffel` with respect to subspace inclusion. -/
@[gcongr]
theorem eChristoffel_mono {V₁ V₂ : Submodule ℂ (D → ℂ)} (hV : V₁ ≤ V₂) (μ : Measure D) :
    eChristoffel V₁ μ ≤ eChristoffel V₂ μ :=
  biSup_mono hV

/-- Monotonicity of `eSupChristoffel` with respect to subspace inclusion. -/
@[gcongr]
theorem eSupChristoffel_mono {V₁ V₂ : Submodule ℂ (D → ℂ)} (hV : V₁ ≤ V₂) (μ : Measure D) :
    eSupChristoffel V₁ μ ≤ eSupChristoffel V₂ μ :=
  biSup_mono hV

/-- Ratio bound by `eSupChristoffel`: for every $f \in V$ with `eLpNorm f 2 μ ≠ 0`,
`(⨆ x : D, ‖f x‖ₑ) / eLpNorm f 2 μ ≤ eSupChristoffel V μ`. -/
theorem div_eLpNorm_two_le_eSupChristoffel {V : Submodule ℂ (D → ℂ)} {μ : Measure D}
    {f : D → ℂ} (hf : f ∈ V) (hnz : eLpNorm f 2 μ ≠ 0) :
    (⨆ x : D, ‖f x‖ₑ) / eLpNorm f 2 μ ≤ eSupChristoffel V μ := by
  rw [eSupChristoffel]
  exact le_iSup₂_of_le f hf (by simp [hnz])

/-- Fundamental $L_2$-to-$L_\infty$ Christoffel inequality: for every $f \in V$ with
`eLpNorm f 2 μ ≠ ⊤`, `eLpNorm f ⊤ μ ≤ eChristoffel V μ * eLpNorm f 2 μ`. -/
theorem eLpNorm_top_le_eChristoffel_mul_eLpNorm_two {V : Submodule ℂ (D → ℂ)} {μ : Measure D}
    {f : D → ℂ} (hf : f ∈ V) (hf2 : eLpNorm f 2 μ ≠ ⊤) :
    eLpNorm f ⊤ μ ≤ eChristoffel V μ * eLpNorm f 2 μ := by
  rcases eq_or_ne (eLpNorm f 2 μ) 0 with h0 | hnz
  · have hae0 : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (by norm_num)).mp h0
    have htop0 : eLpNorm f ⊤ μ = 0 := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mpr hae0
    rw [htop0, h0, mul_zero]
  · have hle : eLpNorm f ⊤ μ / eLpNorm f 2 μ ≤ eChristoffel V μ := by
      rw [eChristoffel]
      exact le_iSup₂_of_le f hf (by simp [hnz])
    calc
      eLpNorm f ⊤ μ = (eLpNorm f ⊤ μ / eLpNorm f 2 μ) * eLpNorm f 2 μ :=
        (ENNReal.div_mul_cancel hnz hf2).symm
      _ ≤ eChristoffel V μ * eLpNorm f 2 μ := by gcongr

/-- Orthonormal basis characterization of the Christoffel constant: for any $L_2(\mu)$-orthonormal
tuple `b : Fin n → D → ℂ`, the squared Christoffel constant of `span ℂ (range b)` equals the
$L_\infty(\mu)$ norm of $\sum_{k=1}^n |b_k|^2$. -/
theorem eChristoffel_sq_eq_eLpNorm_sum_norm_sq {n : ℕ} {b : Fin n → D → ℂ} {μ : Measure D}
    (hb_mem : ∀ k : Fin n, MemLp (b k) 2 μ)
    (hb_orth : Orthonormal ℂ (fun k : Fin n ↦ (hb_mem k).toLp (b k))) :
    eChristoffel (Submodule.span ℂ (Set.range b)) μ ^ 2 =
      eLpNorm (fun x ↦ ∑ k : Fin n, ‖b k x‖ ^ 2) ⊤ μ := by
  set V := Submodule.span ℂ (Set.range b)
  set S := eLpNorm (fun x ↦ ∑ k : Fin n, ‖b k x‖ ^ 2) ⊤ μ
  have hsum_meas : AEStronglyMeasurable (fun x ↦ ∑ k : Fin n, ‖b k x‖ ^ 2) μ := by
    have heq : (fun x ↦ ∑ k : Fin n, ‖b k x‖ ^ 2) = ∑ k : Fin n, fun x ↦ ‖b k x‖ ^ 2 := by
      ext x; simp
    rw [heq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦
      (hb_mem k).aestronglyMeasurable.norm.pow 2
  apply le_antisymm
  · -- Upper bound: `Λ(V)^2 ≤ S` via pointwise Cauchy-Schwarz
    have hle_sqrt : eChristoffel V μ ≤ S ^ (1 / 2 : ℝ) := by
      refine iSup₂_le fun f hf ↦ ?_
      split_ifs with hf0
      · positivity
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hf
      obtain ⟨c, rfl⟩ := hf
      have hf_eq : (c.sum fun k a ↦ a • b k) = fun x ↦ ∑ k : Fin n, c k * b k x :=
        (Finsupp.sum_fintype c (fun k a ↦ a • b k) (fun _ ↦ zero_smul _ _)).trans
          (by ext x; simp [Finset.sum_apply])
      rw [hf_eq] at hf0 ⊢
      have hlp_eq : MemLp (fun x ↦ ∑ k : Fin n, c k * b k x) 2 μ := by
        refine memLp_finsetSum Finset.univ fun k _ ↦ (hb_mem k).const_mul (c k)
      have htoLp : hlp_eq.toLp (fun x ↦ ∑ k : Fin n, c k * b k x) =
          ∑ k : Fin n, c k • (hb_mem k).toLp (b k) := by
        apply Lp.ext
        have h1 := hlp_eq.coeFn_toLp
        have h2 := Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin n ↦ c k • (hb_mem k).toLp (b k))
        have h3 : ∀ᵐ x ∂μ, ∀ k : Fin n,
            ((c k • (hb_mem k).toLp (b k) : Lp ℂ 2 μ) : D → ℂ) x = c k * b k x :=
          eventually_all.mpr fun k ↦ by
            filter_upwards [Lp.coeFn_smul (c k) ((hb_mem k).toLp (b k)),
              (hb_mem k).coeFn_toLp] with x hx1 hx2
            rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        rw [hx1, hx2]
        exact Finset.sum_congr rfl fun k _ ↦ (hx3 k).symm
      have hnorm2_sq : ‖hlp_eq.toLp (fun x ↦ ∑ k : Fin n, c k * b k x)‖ ^ 2 =
          ∑ k : Fin n, ‖c k‖ ^ 2 := by
        rw [htoLp, orthonormal_norm_sum_smul_sq hb_orth]
      have heLp2 : eLpNorm (fun x ↦ ∑ k : Fin n, c k * b k x) 2 μ =
          ENNReal.ofReal (Real.sqrt (∑ k : Fin n, ‖c k‖ ^ 2)) := by
        rw [← Lp.eNorm_toLp hlp_eq, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
          ← Real.sqrt_sq (norm_nonneg _), hnorm2_sq]
      have hcs : ∀ x : D, ‖∑ k : Fin n, c k * b k x‖ₑ ≤
          ENNReal.ofReal (Real.sqrt (∑ k : Fin n, ‖c k‖ ^ 2)) *
            (‖∑ k : Fin n, ‖b k x‖ ^ 2‖ₑ ^ (1 / 2 : ℝ)) := by
        intro x
        have hreal_cs : ‖∑ k : Fin n, c k * b k x‖ ^ 2 ≤
            (∑ k : Fin n, ‖c k‖ ^ 2) * (∑ k : Fin n, ‖b k x‖ ^ 2) := by
          calc
            ‖∑ k : Fin n, c k * b k x‖ ^ 2
                ≤ (∑ k : Fin n, ‖c k * b k x‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ = (∑ k : Fin n, ‖c k‖ * ‖b k x‖) ^ 2 := by simp_rw [norm_mul]
            _ ≤ (∑ k : Fin n, ‖c k‖ ^ 2) * (∑ k : Fin n, ‖b k x‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖c k‖) (fun k ↦ ‖b k x‖)
        have hsqrt_cs : ‖∑ k : Fin n, c k * b k x‖ ≤
            Real.sqrt (∑ k : Fin n, ‖c k‖ ^ 2) * Real.sqrt (∑ k : Fin n, ‖b k x‖ ^ 2) := by
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact Real.le_sqrt_of_sq_le hreal_cs
        calc
          ‖∑ k : Fin n, c k * b k x‖ₑ = ENNReal.ofReal ‖∑ k : Fin n, c k * b k x‖ :=
            (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal (Real.sqrt (∑ k : Fin n, ‖c k‖ ^ 2) *
                Real.sqrt (∑ k : Fin n, ‖b k x‖ ^ 2)) := ENNReal.ofReal_le_ofReal hsqrt_cs
          _ = ENNReal.ofReal (Real.sqrt (∑ k : Fin n, ‖c k‖ ^ 2)) *
                ENNReal.ofReal (Real.sqrt (∑ k : Fin n, ‖b k x‖ ^ 2)) :=
            ENNReal.ofReal_mul (Real.sqrt_nonneg _)
          _ = ENNReal.ofReal (Real.sqrt (∑ k : Fin n, ‖c k‖ ^ 2)) *
                (‖∑ k : Fin n, ‖b k x‖ ^ 2‖ₑ ^ (1 / 2 : ℝ)) := by
            congr 1
            have hnn : 0 ≤ ∑ k : Fin n, ‖b k x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
              ofReal_eq_eNorm_of_nonneg hnn]
      have htop_le : eLpNorm (fun x ↦ ∑ k : Fin n, c k * b k x) ⊤ μ ≤
          eLpNorm (fun x ↦ ∑ k : Fin n, c k * b k x) 2 μ * S ^ (1 / 2 : ℝ) := by
        rw [heLp2, eLpNorm_exponent_top hlp_eq.aestronglyMeasurable, eLpNormEssSup]
        refine essSup_le_of_ae_le _ ?_
        have haeS := eNorm_ae_le_eLpNormEssSup (fun x ↦ ∑ k : Fin n, ‖b k x‖ ^ 2) μ
        filter_upwards [haeS] with x hx
        refine (hcs x).trans ?_
        gcongr
        dsimp only [S]
        rwa [eLpNorm_exponent_top hsum_meas]
      exact ENNReal.div_le_of_le_mul' htop_le
    calc
      eChristoffel V μ ^ 2 ≤ (S ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left hle_sqrt 2
      _ = S := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
  · -- Lower bound: `S ≤ Λ(V)^2` via countable-sphere duality
    by_cases htop : eChristoffel V μ = ⊤
    · rw [htop]
      simp
    have hub : ∀ c : EuclideanSpace ℂ (Fin n), ‖c‖ ≤ 1 →
        eLpNorm (fun x ↦ ∑ k : Fin n, c.ofLp k * b k x) ⊤ μ ≤ eChristoffel V μ := by
      intro c hc
      let f : D → ℂ := fun x ↦ ∑ k : Fin n, c.ofLp k * b k x
      have hfV : f ∈ V := by
        have hf_eq : f = ∑ k : Fin n, c.ofLp k • b k := by
          ext x; simp [f, Finset.sum_apply]
        rw [hf_eq]
        exact Submodule.sum_mem V fun k _ ↦ Submodule.smul_mem V _
          (Submodule.subset_span ⟨k, rfl⟩)
      have hlp_f : MemLp f 2 μ := memLp_finsetSum Finset.univ fun k _ ↦
        (hb_mem k).const_mul (c.ofLp k)
      have htoLp : hlp_f.toLp f = ∑ k : Fin n, c.ofLp k • (hb_mem k).toLp (b k) := by
        apply Lp.ext
        have h1 := hlp_f.coeFn_toLp
        have h2 := Lp.coeFn_fun_finsetSum Finset.univ
          (fun k : Fin n ↦ c.ofLp k • (hb_mem k).toLp (b k))
        have h3 : ∀ᵐ x ∂μ, ∀ k : Fin n,
            ((c.ofLp k • (hb_mem k).toLp (b k) : Lp ℂ 2 μ) : D → ℂ) x = c.ofLp k * b k x :=
          eventually_all.mpr fun k ↦ by
            filter_upwards [Lp.coeFn_smul (c.ofLp k) ((hb_mem k).toLp (b k)),
              (hb_mem k).coeFn_toLp] with x hx1 hx2
            rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        rw [hx1, hx2]
        exact Finset.sum_congr rfl fun k _ ↦ (hx3 k).symm
      have hf2_le : eLpNorm f 2 μ ≤ 1 := by
        have hsq : ‖hlp_f.toLp f‖ ^ 2 ≤ 1 := by
          rw [htoLp, orthonormal_norm_sum_smul_sq hb_orth]
          have hc_sq : ∑ k : Fin n, ‖c.ofLp k‖ ^ 2 = ‖c‖ ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          rw [hc_sq]
          nlinarith [norm_nonneg c]
        have hle1 : ‖hlp_f.toLp f‖ ≤ 1 := by nlinarith [norm_nonneg (hlp_f.toLp f)]
        rw [← Lp.eNorm_toLp hlp_f, ← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hle1
      calc
        eLpNorm f ⊤ μ ≤ eChristoffel V μ * eLpNorm f 2 μ :=
          eLpNorm_top_le_eChristoffel_mul_eLpNorm_two hfV hlp_f.eLpNorm_lt_top.ne
        _ ≤ eChristoffel V μ * 1 := by gcongr
        _ = eChristoffel V μ := mul_one _
    have hae := ae_sum_norm_sq_le_of_linear_eLpNorm_top_le htop hub
    rw [show S = eLpNormEssSup (fun x ↦ ∑ k : Fin n, ‖b k x‖ ^ 2) μ from
      eLpNorm_exponent_top hsum_meas, eLpNormEssSup]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hae] with x hx
    have hnn : 0 ≤ ∑ k : Fin n, ‖b k x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc
      ‖∑ k : Fin n, ‖b k x‖ ^ 2‖ₑ = ENNReal.ofReal (∑ k : Fin n, ‖b k x‖ ^ 2) :=
        (ofReal_norm (∑ k : Fin n, ‖b k x‖ ^ 2)).symm.trans (by rw [Real.norm_of_nonneg hnn])
      _ ≤ ENNReal.ofReal ((eChristoffel V μ).toReal ^ 2) := ENNReal.ofReal_le_ofReal hx
      _ = eChristoffel V μ ^ 2 := by
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]

/-- Finite-measure lower bound on the Christoffel constant: for any $L_2(\mu)$-orthonormal tuple
`b : Fin n → D → ℂ` on a finite measure space, `(n : ℝ≥0∞) ≤ μ Set.univ * Λ(span b)^2`. -/
theorem natCast_le_meas_mul_eChristoffel_sq {n : ℕ} {b : Fin n → D → ℂ} {μ : Measure D}
    (hb_mem : ∀ k : Fin n, MemLp (b k) 2 μ)
    (hb_orth : Orthonormal ℂ (fun k : Fin n ↦ (hb_mem k).toLp (b k))) :
    (n : ℝ≥0∞) ≤ μ Set.univ * eChristoffel (Submodule.span ℂ (Set.range b)) μ ^ 2 := by
  rw [eChristoffel_sq_eq_eLpNorm_sum_norm_sq hb_mem hb_orth]
  have hsum_meas : AEStronglyMeasurable (fun x ↦ ∑ k : Fin n, ‖b k x‖ ^ 2) μ := by
    have heq : (fun x ↦ ∑ k : Fin n, ‖b k x‖ ^ 2) = ∑ k : Fin n, fun x ↦ ‖b k x‖ ^ 2 := by
      ext x; simp
    rw [heq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦
      (hb_mem k).aestronglyMeasurable.norm.pow 2
  have hnorm : ∀ k : Fin n, ∫⁻ x, ‖b k x‖ₑ ^ (2 : ℝ) ∂μ = 1 := by
    intro k
    have hk1 : ‖(hb_mem k).toLp (b k)‖ = 1 := hb_orth.1 k
    have he1 : eLpNorm (b k) 2 μ = 1 := by
      rw [← Lp.eNorm_toLp (hb_mem k), ← ofReal_norm, hk1, ENNReal.ofReal_one]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hb_mem k).aestronglyMeasurable] at he1
    have hpow := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) he1
    simp only [ENNReal.toReal_ofNat, one_div] at hpow
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
      ENNReal.one_rpow] at hpow
  have hsum_int : ∫⁻ x, (∑ k : Fin n, ‖b k x‖ₑ ^ (2 : ℝ)) ∂μ = n := by
    rw [lintegral_finsetSum' _ (fun k _ ↦
      (hb_mem k).aestronglyMeasurable.eNorm.pow_const (2 : ℝ))]
    simp_rw [hnorm]
    simp
  rw [← hsum_int, eLpNorm_exponent_top hsum_meas]
  set M := eLpNormEssSup (fun x ↦ ∑ k : Fin n, ‖b k x‖ ^ 2) μ
  have hae : ∀ᵐ x ∂μ, (∑ k : Fin n, ‖b k x‖ₑ ^ (2 : ℝ)) ≤ M := by
    have h := eNorm_ae_le_eLpNormEssSup (fun x ↦ ∑ k : Fin n, ‖b k x‖ ^ 2) μ
    filter_upwards [h] with x hx
    refine le_trans ?_ hx
    have hnn : 0 ≤ ∑ k : Fin n, ‖b k x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hterm : ∀ k : Fin n, ‖b k x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖b k x‖ ^ 2) := by
      intro k
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
        Real.rpow_two]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), ofReal_eq_eNorm_of_nonneg hnn]
  calc
    ∫⁻ x, (∑ k : Fin n, ‖b k x‖ₑ ^ (2 : ℝ)) ∂μ ≤ ∫⁻ _ : D, M ∂μ := lintegral_mono_ae hae
    _ = M * μ Set.univ := lintegral_const M
    _ = μ Set.univ * M := mul_comm _ _

end Christoffel

end PaperLib.Approximation
