/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Directional Hilbert Multipliers and Gaussian Rotation Identities

Let $E$ be a finite-dimensional real inner product space equipped with Lebesgue measure (`volume`).
This file defines the directional Hilbert symbol
$\xi \mapsto -i\,\mathrm{sgn}\langle \xi, y \rangle$ and its $L^2(E, F)$ Fourier multiplier $H_y$
(`TauCeti.dirHilbertTransform`), establishes its homogeneity, Plancherel contraction,
skew-adjointness, and directional $L^2$ continuity off the origin, and proves the
Duoandikoetxea–Rubio de Francia Gaussian rotation identity expressing every directional Riesz
symbol $m_v$ as a standard Gaussian average of directional Hilbert symbols, along with
dimension-free $L^q$ moment bounds for real and complex linear forms on standard Gaussian spaces.

## Main declarations

* `TauCeti.dirHilbertSymbol`, `TauCeti.dirHilbertSymbolLp`: the directional Hilbert symbol
  $\xi \mapsto -i\,\mathrm{sgn}\langle \xi, y \rangle$ on $E$ and its class in $L^\infty(E)$.
* `TauCeti.dirHilbertTransform`: the directional Hilbert transform $H_y$ on $L^2(E, F)$.
* `TauCeti.eLpNorm_inner_stdGaussian_eq`, `TauCeti.eLpNorm_complexInner_stdGaussian_le`:
  dimension-free $L^q(\gamma_E)$ moment identities and bounds for real and complex linear forms
  under the standard Gaussian measure $\gamma_E = \mathrm{stdGaussian}\,E$.
* `TauCeti.integral_sign_inner_smul_stdGaussian`: Gaussian rotation identity
  $\int_E \mathrm{sgn}\langle v, y \rangle\,y\,d\gamma_E(y) =
  \sqrt{2 / \pi}\,(v / \lVert v \rVert)$.
* `TauCeti.rieszSymbol_eq_sqrt_pi_div_two_mul_integral_stdGaussian`: exact representation
  $m_v(\xi) = \sqrt{\pi / 2} \int_E \langle y, v \rangle m^{\mathrm{dir}}_y(\xi)\,d\gamma_E(y)$.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory ProbabilityTheory Real Set Topology
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal Real

namespace TauCeti

section DirectionalSymbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **directional Hilbert symbol** $\xi \mapsto -i\,\mathrm{sgn}\langle \xi, y \rangle$ in
direction $y \in E$, taking the value $0$ on the hyperplane $\langle \xi, y \rangle = 0$. -/
def dirHilbertSymbol (y ξ : E) : ℂ :=
  -Complex.I * ((Real.sign ⟪ξ, y⟫_ℝ : ℝ) : ℂ)

/-- Unfolded definition of `dirHilbertSymbol`. -/
theorem dirHilbertSymbol_def (y ξ : E) :
    dirHilbertSymbol y ξ = -Complex.I * ((Real.sign ⟪ξ, y⟫_ℝ : ℝ) : ℂ) :=
  (rfl)

@[simp, grind =]
theorem dirHilbertSymbol_zero_left (ξ : E) : dirHilbertSymbol (0 : E) ξ = 0 := by
  simp [dirHilbertSymbol]

@[simp, grind =]
theorem dirHilbertSymbol_zero_right (y : E) : dirHilbertSymbol y (0 : E) = 0 := by
  simp [dirHilbertSymbol]

@[simp, grind =]
theorem dirHilbertSymbol_neg_left (y ξ : E) :
    dirHilbertSymbol (-y) ξ = -dirHilbertSymbol y ξ := by
  simp [dirHilbertSymbol, Real.sign_neg]

@[simp, grind =]
theorem dirHilbertSymbol_neg_right (y ξ : E) :
    dirHilbertSymbol y (-ξ) = -dirHilbertSymbol y ξ := by
  simp [dirHilbertSymbol, Real.sign_neg]

/-- Positive homogeneity of degree $0$ in the direction vector $y$. -/
@[simp, grind =]
theorem dirHilbertSymbol_smul_left_pos {c : ℝ} (hc : 0 < c) (y ξ : E) :
    dirHilbertSymbol (c • y) ξ = dirHilbertSymbol y ξ := by
  have hsign : Real.sign (c * ⟪ξ, y⟫_ℝ) = Real.sign ⟪ξ, y⟫_ℝ := by
    obtain hn | h0 | hp := lt_trichotomy ⟪ξ, y⟫_ℝ 0
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hn), Real.sign_of_neg hn]
    · rw [h0, mul_zero, Real.sign_zero]
    · rw [Real.sign_of_pos (mul_pos hc hp), Real.sign_of_pos hp]
  simp [dirHilbertSymbol, real_inner_smul_right, hsign]

/-- Positive homogeneity of degree $0$ in the frequency variable $\xi$. -/
@[simp, grind =]
theorem dirHilbertSymbol_smul_right_pos {c : ℝ} (hc : 0 < c) (y ξ : E) :
    dirHilbertSymbol y (c • ξ) = dirHilbertSymbol y ξ := by
  rw [dirHilbertSymbol, real_inner_smul_left, ← real_inner_smul_right]
  exact dirHilbertSymbol_smul_left_pos hc y ξ

@[simp, grind =]
theorem star_dirHilbertSymbol (y ξ : E) :
    star (dirHilbertSymbol y ξ) = -dirHilbertSymbol y ξ := by
  simp [dirHilbertSymbol]

/-- Pointwise bound $\lVert m^{\mathrm{dir}}_y(\xi) \rVert \le 1$. -/
theorem norm_dirHilbertSymbol_le_one (y ξ : E) : ‖dirHilbertSymbol y ξ‖ ≤ 1 := by
  rw [dirHilbertSymbol, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  rcases Real.sign_apply_eq ⟪ξ, y⟫_ℝ with h | h | h <;> simp [h]

/-- On $\mathbb{R}$ in direction $1$, `dirHilbertSymbol` coincides identically with
`rieszSymbol (1 : ℝ)`. -/
theorem dirHilbertSymbol_real_one (ξ : ℝ) :
    dirHilbertSymbol (1 : ℝ) ξ = rieszSymbol (1 : ℝ) ξ := by
  rw [dirHilbertSymbol, rieszSymbol_apply]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]
  obtain hn | rfl | hp := lt_trichotomy ξ 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn, div_neg_self hn.ne]
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, div_self hp.ne']

private theorem measurable_realSign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

@[fun_prop]
theorem measurable_dirHilbertSymbol [MeasurableSpace E] [OpensMeasurableSpace E] (y : E) :
    Measurable (dirHilbertSymbol y) := by
  unfold dirHilbertSymbol
  exact measurable_const.mul (Complex.measurable_ofReal.comp
    (measurable_realSign.comp (continuous_id.inner continuous_const).measurable))

/-- Joint measurability of $(y, \xi) \mapsto m^{\mathrm{dir}}_y(\xi)$. -/
theorem measurable_uncurry_dirHilbertSymbol [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    Measurable (fun p : E × E ↦ dirHilbertSymbol p.1 p.2) := by
  unfold dirHilbertSymbol
  exact measurable_const.mul (Complex.measurable_ofReal.comp
    (measurable_realSign.comp (continuous_snd.inner continuous_fst).measurable))

/-- Essential boundedness of `dirHilbertSymbol y` for every measure. -/
theorem memLp_dirHilbertSymbol [MeasurableSpace E] [OpensMeasurableSpace E] (y : E)
    (μ : Measure E) : MemLp (dirHilbertSymbol y) ∞ μ :=
  memLp_top_of_bound (measurable_dirHilbertSymbol y).aestronglyMeasurable 1
    (.of_forall (norm_dirHilbertSymbol_le_one y))

end DirectionalSymbol

section DirectionalMultiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The directional Hilbert symbol in direction $y \in E$ as an element of $L^\infty(E)$. -/
def dirHilbertSymbolLp (y : E) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_dirHilbertSymbol y volume).toLp _

/-- Unfolded definition of `dirHilbertSymbolLp`. -/
theorem dirHilbertSymbolLp_def (y : E) :
    dirHilbertSymbolLp y = (memLp_dirHilbertSymbol y volume).toLp _ :=
  (rfl)

theorem coeFn_dirHilbertSymbolLp (y : E) :
    dirHilbertSymbolLp y =ᵐ[volume] dirHilbertSymbol y :=
  (memLp_dirHilbertSymbol y volume).coeFn_toLp

@[simp, grind =]
theorem dirHilbertSymbolLp_zero : dirHilbertSymbolLp (0 : E) = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_dirHilbertSymbolLp (0 : E),
    Lp.coeFn_zero ℂ ∞ (volume : Measure E)] with ξ h₁ h₂
  rw [h₁, h₂, dirHilbertSymbol_zero_left, Pi.zero_apply]

@[simp, grind =]
theorem dirHilbertSymbolLp_neg (y : E) : dirHilbertSymbolLp (-y) = -dirHilbertSymbolLp y := by
  apply Lp.ext
  filter_upwards [coeFn_dirHilbertSymbolLp (-y), coeFn_dirHilbertSymbolLp y,
    Lp.coeFn_neg (dirHilbertSymbolLp y)] with ξ h₁ h₂ h₃
  rw [h₁, h₃, Pi.neg_apply, h₂, dirHilbertSymbol_neg_left]

@[simp, grind =]
theorem dirHilbertSymbolLp_smul_pos {c : ℝ} (hc : 0 < c) (y : E) :
    dirHilbertSymbolLp (c • y) = dirHilbertSymbolLp y := by
  apply Lp.ext
  filter_upwards [coeFn_dirHilbertSymbolLp (c • y), coeFn_dirHilbertSymbolLp y] with ξ h₁ h₂
  rw [h₁, h₂, dirHilbertSymbol_smul_left_pos hc]

@[simp, grind =]
theorem star_dirHilbertSymbolLp (y : E) : star (dirHilbertSymbolLp y) = -dirHilbertSymbolLp y := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (dirHilbertSymbolLp y), Lp.coeFn_neg (dirHilbertSymbolLp y),
    coeFn_dirHilbertSymbolLp y] with ξ h₁ h₂ h₃
  rw [h₁, h₂, Pi.star_apply, Pi.neg_apply, h₃, star_dirHilbertSymbol]

/-- The $L^\infty$ norm of `dirHilbertSymbolLp y` is at most $1$. -/
theorem norm_dirHilbertSymbolLp_le_one (y : E) : ‖dirHilbertSymbolLp y‖ ≤ 1 := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [coeFn_dirHilbertSymbolLp y] with ξ hξ
  rw [hξ]
  exact norm_dirHilbertSymbol_le_one y ξ

/-- On $\mathbb{R}$, `dirHilbertSymbolLp 1` equals `rieszSymbolLp 1`. -/
theorem dirHilbertSymbolLp_real_one :
    dirHilbertSymbolLp (1 : ℝ) = rieszSymbolLp (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [coeFn_dirHilbertSymbolLp (1 : ℝ), coeFn_rieszSymbolLp (1 : ℝ)] with ξ h₁ h₂
  rw [h₁, h₂, dirHilbertSymbol_real_one]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (F) in
/-- The **directional Hilbert transform** $H_y$ in direction $y \in E$: the $L^2(E, F)$ Fourier
multiplier with symbol $\xi \mapsto -i\,\mathrm{sgn}\langle \xi, y \rangle$. -/
def dirHilbertTransform (y : E) : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  Lp.fourierMultiplierCLM F (dirHilbertSymbolLp y)

/-- Unfolded definition of `dirHilbertTransform`. -/
theorem dirHilbertTransform_def (y : E) :
    dirHilbertTransform F y = Lp.fourierMultiplierCLM F (dirHilbertSymbolLp y) :=
  (rfl)

@[simp, grind =]
theorem fourier_dirHilbertTransform (y : E) (f : Lp F 2 (volume : Measure E)) :
    𝓕 (dirHilbertTransform F y f) = (dirHilbertSymbolLp y • 𝓕 f : Lp F 2 (volume : Measure E)) :=
  Lp.fourier_fourierMultiplierCLM _ f

@[simp, grind =]
theorem dirHilbertTransform_zero : dirHilbertTransform F (0 : E) = 0 := by
  rw [dirHilbertTransform, dirHilbertSymbolLp_zero, Lp.fourierMultiplierCLM_zero]

@[simp, grind =]
theorem dirHilbertTransform_neg (y : E) :
    dirHilbertTransform F (-y) = -dirHilbertTransform F y := by
  rw [dirHilbertTransform, dirHilbertSymbolLp_neg, ← neg_one_smul ℂ (dirHilbertSymbolLp y),
    Lp.fourierMultiplierCLM_smul, neg_one_smul]
  rfl

/-- Scale invariance of the directional Hilbert transform along positive rays: $H_{c y} = H_y$
for all $c > 0$. -/
@[simp, grind =]
theorem dirHilbertTransform_smul_pos {c : ℝ} (hc : 0 < c) (y : E) :
    dirHilbertTransform F (c • y) = dirHilbertTransform F y := by
  rw [dirHilbertTransform, dirHilbertSymbolLp_smul_pos hc]
  rfl

/-- Plancherel contraction bound $\lVert H_y \rVert \le 1$ on $L^2(E, F)$. -/
theorem norm_dirHilbertTransform_le_one (y : E) : ‖dirHilbertTransform (E := E) F y‖ ≤ 1 :=
  (Lp.norm_fourierMultiplierCLM_le _).trans (norm_dirHilbertSymbolLp_le_one y)

/-- Skew-adjointness $H_y^\dagger = -H_y$ on $L^2(E, F)$. -/
theorem adjoint_dirHilbertTransform (y : E) :
    ContinuousLinearMap.adjoint (dirHilbertTransform (E := E) F y) = -dirHilbertTransform F y := by
  rw [dirHilbertTransform, Lp.adjoint_fourierMultiplierCLM, star_dirHilbertSymbolLp,
    ← neg_one_smul ℂ, Lp.fourierMultiplierCLM_smul]
  exact neg_one_smul ℂ _

/-- On $\mathbb{R}$ in direction $1$, `dirHilbertTransform` equals `rieszTransform F (1 : ℝ)`. -/
theorem dirHilbertTransform_real_one :
    dirHilbertTransform F (1 : ℝ) = rieszTransform F (1 : ℝ) := by
  rw [dirHilbertTransform_def, dirHilbertSymbolLp_real_one, rieszTransform_def]

/-- Strong $L^2$ continuity of $y \mapsto H_y f$ away from $y = 0$. -/
theorem tendsto_dirHilbertTransform_apply {y₀ : E} (hy₀ : y₀ ≠ 0)
    (f : Lp F 2 (volume : Measure E)) :
    Tendsto (fun y : E ↦ dirHilbertTransform F y f) (𝓝 y₀)
      (𝓝 (dirHilbertTransform F y₀ f)) := by
  refine tendsto_iff_seq_tendsto.mpr fun s hs ↦ ?_
  refine Lp.tendsto_fourierMultiplierCLM_apply (l := atTop)
    (m := fun n : ℕ ↦ dirHilbertSymbolLp (s n)) (m₀ := dirHilbertSymbolLp y₀) (C := 1)
    (Eventually.of_forall fun n ↦ norm_dirHilbertSymbolLp_le_one (s n)) ?_ f
  have hnull : (volume : Measure E) {ξ : E | ⟪ξ, y₀⟫_ℝ = 0} = 0 :=
    Measure.addHaar_setOf_inner_eq volume hy₀ 0
  have hae_off : ∀ᵐ ξ ∂(volume : Measure E), ⟪ξ, y₀⟫_ℝ ≠ 0 := by
    rw [ae_iff]
    simpa [Classical.not_not] using hnull
  filter_upwards [hae_off, coeFn_dirHilbertSymbolLp y₀,
    ae_all_iff.mpr fun n : ℕ ↦ coeFn_dirHilbertSymbolLp (s n)] with ξ hξ h₀ hn
  rw [h₀]
  have hinner : Tendsto (fun n : ℕ ↦ ⟪ξ, s n⟫_ℝ) atTop (𝓝 ⟪ξ, y₀⟫_ℝ) :=
    ((continuous_const.inner continuous_id).tendsto y₀).comp hs
  have hsign : Tendsto (fun n : ℕ ↦ Real.sign ⟪ξ, s n⟫_ℝ) atTop (𝓝 (Real.sign ⟪ξ, y₀⟫_ℝ)) := by
    rcases lt_or_gt_of_ne hξ with hneg | hpos
    · have hev : ∀ᶠ n : ℕ in atTop, ⟪ξ, s n⟫_ℝ < 0 := hinner.eventually (Iio_mem_nhds hneg)
      rw [Real.sign_of_neg hneg]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn_lt ↦ (Real.sign_of_neg hn_lt).symm)
    · have hev : ∀ᶠ n : ℕ in atTop, 0 < ⟪ξ, s n⟫_ℝ := hinner.eventually (Ioi_mem_nhds hpos)
      rw [Real.sign_of_pos hpos]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn_gt ↦ (Real.sign_of_pos hn_gt).symm)
  have hsym : Tendsto (fun n : ℕ ↦ dirHilbertSymbol (s n) ξ) atTop (𝓝 (dirHilbertSymbol y₀ ξ)) :=
    (Complex.continuous_ofReal.tendsto _ |>.comp hsign).const_mul (-Complex.I)
  exact hsym.congr' (Eventually.of_forall fun n ↦ (hn n).symm)

end DirectionalMultiplier

section GaussianRotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Under the standard Gaussian measure $\gamma_E = \mathrm{stdGaussian}\,E$, every real inner
product functional $y \mapsto \langle y, w \rangle_{\mathbb{R}}$ has $L^q(\gamma_E)$ norm equal to
$\lVert w \rVert$ times the $1$-dimensional standard Gaussian $L^q$ norm. -/
theorem eLpNorm_inner_stdGaussian_eq (w : E) (q : ℝ≥0∞) :
    eLpNorm (fun y : E ↦ ⟪y, w⟫_ℝ) q (stdGaussian E) =
      ‖w‖ₑ * eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  let u : E := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let L : StrongDual ℝ E := innerSL ℝ u
  have hL_norm : ‖L‖ = 1 := by rw [innerSL_apply_norm, hu]
  have hmap : (stdGaussian E).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, hL_norm, one_pow, Real.toNNReal_one]
  have heq : (fun y : E ↦ ⟪y, w⟫_ℝ) = ‖w‖ • (fun y : E ↦ id (L y)) := by
    ext y
    simp only [Pi.smul_apply, L, u, id_eq, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_smul_left, real_inner_comm w y, ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_mul]
  rw [heq, eLpNorm_const_smul, eNorm_norm]
  congr 1
  rw [← hmap, eLpNorm_map_measure aestronglyMeasurable_id L.continuous.aemeasurable]
  rfl

/-- Complex Gaussian linear-form bound: for every complex coordinate vector
$v \in \ell^2_d(\mathbb{C})$ and every $1 \le q \le \infty$, the complex inner pairing
$y \mapsto \sum_j \overline{v_j} y_j$ on $\mathbb{R}^d$ has $L^q(\gamma_d)$ norm bounded by
$2 m_q \lVert v \rVert_{\ell^2_d}$, with $m_q = \lVert \mathrm{id} \rVert_{L^q(\mathcal{N}(0, 1))}$
completely independent of the dimension $d$. -/
theorem eLpNorm_complexInner_stdGaussian_le {d : ℕ}
    (v : PiLp 2 (fun _ : Fin d ↦ ℂ)) {q : ℝ≥0∞} (hq1 : 1 ≤ q) :
    eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, star (v j) * (y j : ℂ))
        q (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      2 * eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) * ‖v‖ₑ := by
  let w₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ (v j).re
  let w₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ (v j).im
  have hw₁ : ‖w₁‖ ≤ ‖v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg (v j).im]
  have hw₂ : ‖w₂‖ ≤ ‖v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg (v j).re]
  have hdecomp : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, star (v j) * (y j : ℂ)) =
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ((⟪y, w₁⟫_ℝ : ℂ) + (-Complex.I) * (⟪y, w₂⟫_ℝ : ℂ))) := by
    ext y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, w₁, w₂, star_trivial,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    apply Complex.ext <;> simp [mul_comm]
  rw [hdecomp]
  have hm₁ : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (⟪y, w₁⟫_ℝ : ℂ)) (stdGaussian _) :=
    (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
  have hm₁_r : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, w₁⟫_ℝ) (stdGaussian _) :=
    (continuous_id.inner continuous_const).aestronglyMeasurable
  have hm₂_c : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (⟪y, w₂⟫_ℝ : ℂ)) (stdGaussian _) :=
    (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
  have hm₂_r : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, w₂⟫_ℝ) (stdGaussian _) :=
    (continuous_id.inner continuous_const).aestronglyMeasurable
  have he₁ : eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦ (⟪y, w₁⟫_ℝ : ℂ)) q (stdGaussian _) =
      eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, w₁⟫_ℝ) q (stdGaussian _) := by
    rw [← eLpNorm_norm _ hm₁, ← eLpNorm_norm _ hm₁_r]
    congr 1; ext y; exact Complex.norm_real _
  have he₂ : eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦ (-Complex.I) * (⟪y, w₂⟫_ℝ : ℂ))
        q (stdGaussian _) =
      eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, w₂⟫_ℝ) q (stdGaussian _) := by
    have hsmul : (fun y : EuclideanSpace ℝ (Fin d) ↦ (-Complex.I) * (⟪y, w₂⟫_ℝ : ℂ)) =
        (-Complex.I) • (fun y : EuclideanSpace ℝ (Fin d) ↦ (⟪y, w₂⟫_ℝ : ℂ)) := rfl
    rw [hsmul, eLpNorm_const_smul, eNorm_neg, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one,
      one_mul, ← eLpNorm_norm _ hm₂_c, ← eLpNorm_norm _ hm₂_r]
    congr 1; ext y; exact Complex.norm_real _
  calc eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦
          (⟪y, w₁⟫_ℝ : ℂ) + (-Complex.I) * (⟪y, w₂⟫_ℝ : ℂ)) q (stdGaussian _)
      ≤ eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦ (⟪y, w₁⟫_ℝ : ℂ)) q (stdGaussian _) +
          eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦ (-Complex.I) * (⟪y, w₂⟫_ℝ : ℂ))
            q (stdGaussian _) :=
        eLpNorm_add_le hq1
    _ = ‖w₁‖ₑ * eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) +
          ‖w₂‖ₑ * eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) := by
        rw [he₁, he₂, eLpNorm_inner_stdGaussian_eq, eLpNorm_inner_stdGaussian_eq]
    _ ≤ ‖v‖ₑ * eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) +
          ‖v‖ₑ * eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) := by
        have hw₁e : ‖w₁‖ₑ ≤ ‖v‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hw₁
        have hw₂e : ‖w₂‖ₑ ≤ ‖v‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hw₂
        gcongr
    _ = 2 * eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) * ‖v‖ₑ := by ring

/-- **Gaussian method of rotations identity**: for every vector $v \in E$, integrating
$y \mapsto \mathrm{sgn}\langle v, y \rangle\,y$ against the standard Gaussian measure $\gamma_E$
yields $\sqrt{2 / \pi}\,(v / \lVert v \rVert)$ (and $0$ when $v = 0$). -/
theorem integral_sign_inner_smul_stdGaussian (v : E) :
    ∫ y : E, Real.sign ⟪v, y⟫_ℝ • y ∂(stdGaussian E) =
      (√(2 / π) / ‖v‖) • v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  set n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos_iff.mpr ⟨⟨v, 0, hv⟩⟩
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hortho : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ : Fin n ↦ u) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.val = i₀ := a.property
    have hb : b.val = i₀ := b.property
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    simp [hu_norm]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin n).symm
  have hb₀ : b i₀ = u := hb i₀ (mem_singleton i₀)
  have hv_eq : v = ‖v‖ • b i₀ := by
    rw [hb₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hsign_v : ∀ y : E, Real.sign ⟪v, y⟫_ℝ = Real.sign ⟪b i₀, y⟫_ℝ := fun y ↦ by
    rw [hv_eq, real_inner_smul_left]
    have hp := norm_pos_iff.mpr hv
    obtain hn' | h0' | hp' := lt_trichotomy ⟪b i₀, y⟫_ℝ 0
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hp hn'), Real.sign_of_neg hn']
    · rw [h0', mul_zero, Real.sign_zero]
    · rw [Real.sign_of_pos (mul_pos hp hp'), Real.sign_of_pos hp']
  simp_rw [hsign_v]
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hmeas_sum : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i • b i) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul_const (b i)
  have hmeas_int : Measurable (fun y : E ↦ Real.sign ⟪b i₀, y⟫_ℝ • y) :=
    (measurable_realSign.comp (continuous_const.inner continuous_id).measurable).smul measurable_id
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    integral_map hmeas_sum.aemeasurable hmeas_int.aestronglyMeasurable]
  have hinner_b : ∀ x : Fin n → ℝ, ⟪b i₀, ∑ i : Fin n, x i • b i⟫_ℝ = x i₀ := fun x ↦ by
    rw [inner_sum]
    have hterm : ∀ i : Fin n, ⟪b i₀, x i • b i⟫_ℝ = if i = i₀ then x i₀ else 0 := fun i ↦ by
      rw [real_inner_smul_right]
      by_cases hi : i = i₀
      · subst hi; simp [b.orthonormal.1 i₀]
      · simp [b.orthonormal.2 (Ne.symm hi), hi]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner_b, Finset.smul_sum, smul_smul]
  have hint_i : ∀ i : Fin n,
      Integrable (fun x : Fin n → ℝ ↦ (Real.sign (x i₀) * x i) • b i) ν := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
    have hxi : Integrable (fun x : Fin n → ℝ ↦ x i) ν :=
      hmp.integrable_comp_of_integrable IsGaussian.integrable_id
    have hsm : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ Real.sign (x i₀) * x i) ν :=
      ((measurable_realSign.comp (measurable_pi_apply i₀)).mul
        (measurable_pi_apply i)).aestronglyMeasurable
    have hdom : Integrable (fun x : Fin n → ℝ ↦ Real.sign (x i₀) * x i) ν :=
      hxi.norm.mono' hsm (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        rcases Real.sign_apply_eq (x i₀) with h | h | h <;> simp [h])
    exact hdom.smul_const (b i)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hterm_int : ∀ i : Fin n,
      (∫ x : Fin n → ℝ, (Real.sign (x i₀) * x i) • b i ∂ν) =
        if i = i₀ then √(2 / π) • b i₀ else 0 := fun i ↦ by
    rw [integral_smul_const]
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl]
      have hsign_self : ∀ r : ℝ, Real.sign r * r = |r| := fun r ↦ by
        obtain hn' | rfl | hp' := lt_trichotomy r 0
        · rw [Real.sign_of_neg hn', abs_of_neg hn']; ring
        · simp
        · rw [Real.sign_of_pos hp', abs_of_pos hp', one_mul]
      simp_rw [hsign_self]
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i₀
      have heval : (∫ x : Fin n → ℝ, |x i₀| ∂ν) = ∫ r : ℝ, |r| ∂gaussianReal 0 1 := by
        rw [← hmp.map_eq, integral_map (φ := fun x : Fin n → ℝ ↦ x i₀) (f := fun r : ℝ ↦ |r|)
          (measurable_pi_apply i₀).aemeasurable continuous_abs.aestronglyMeasurable]
      rw [heval, TauCeti.Probability.integral_abs_gaussianReal 1, NNReal.coe_one, mul_one]
    · rw [ite_eq_right hi]
      classical
      let f_prod : ∀ j : Fin n, ℝ → ℝ := fun j ↦
        if j = i₀ then Real.sign else if j = i then id else fun _ ↦ 1
      have hprod_eq : ∀ x : Fin n → ℝ, Real.sign (x i₀) * x i = ∏ j : Fin n, f_prod j (x j) := by
        intro x
        have hmem_i₀ : i₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i₀
        rw [← Finset.mul_prod_erase Finset.univ _ hmem_i₀]
        have hmem_i : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hmem_i]
        have herase : ∏ j ∈ (Finset.univ.erase i₀).erase i, f_prod j (x j) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            have hj₁ : j ≠ i := (Finset.mem_erase.mp hj).1
            have hj₀ : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [f_prod, hj₀, hj₁]
        rw [herase, mul_one]
        dsimp only [f_prod]
        rw [ite_eq_left rfl, ite_eq_right hi, ite_eq_left rfl, id_eq]
      have hprod_fun : (fun x : Fin n → ℝ ↦ Real.sign (x i₀) * x i) =
          fun x : Fin n → ℝ ↦ ∏ j : Fin n, f_prod j (x j) := funext hprod_eq
      rw [hprod_fun, integral_fintype_prod_eq_prod]
      have hzero : ∫ r : ℝ, f_prod i r ∂gaussianReal 0 1 = 0 := by
        have hfi : f_prod i = id := by
          dsimp only [f_prod]; rw [ite_eq_right hi, ite_eq_left rfl]
        rw [hfi]
        simpa only [id_eq] using integral_id_gaussianReal
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zero_smul]
  simp_rw [hterm_int, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hb₀, u, smul_smul,
    div_eq_mul_inv]

/-- **Gaussian representation of the Riesz symbol**: for every direction $v \in E$ and every
frequency $\xi \in E$,
$$m_v(\xi) = \sqrt{\frac{\pi}{2}} \int_E \langle y, v \rangle_{\mathbb{R}}\,
  m^{\mathrm{dir}}_y(\xi)\,d\gamma_E(y).$$ -/
theorem rieszSymbol_eq_sqrt_pi_div_two_mul_integral_stdGaussian (v ξ : E) :
    rieszSymbol v ξ =
      (√(π / 2) : ℂ) * ∫ y : E, (⟪y, v⟫_ℝ : ℂ) * dirHilbertSymbol y ξ ∂(stdGaussian E) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hint_vec : Integrable (fun y : E ↦ Real.sign ⟪ξ, y⟫_ℝ • y) (stdGaussian E) := by
    have hid : Integrable (id : E → E) (stdGaussian E) := IsGaussian.integrable_id
    have hsm : AEStronglyMeasurable (fun y : E ↦ Real.sign ⟪ξ, y⟫_ℝ • y) (stdGaussian E) :=
      ((measurable_realSign.comp (continuous_const.inner continuous_id).measurable).smul
        measurable_id).aestronglyMeasurable
    exact hid.norm.mono' hsm (.of_forall fun y ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      rcases Real.sign_apply_eq ⟪ξ, y⟫_ℝ with h | h | h <;> simp [h])
  have hpair := (innerSL ℝ v).integral_comp_comm hint_vec
  rw [integral_sign_inner_smul_stdGaussian ξ] at hpair
  simp only [map_smul, innerSL_apply_apply, smul_eq_mul] at hpair
  have hpair' : (∫ y : E, Real.sign ⟪ξ, y⟫_ℝ * ⟪y, v⟫_ℝ ∂(stdGaussian E)) =
      (√(2 / π) / ‖ξ‖) * ⟪ξ, v⟫_ℝ := by
    rw [real_inner_comm v ξ, ← hpair]
    congr 1; ext y; rw [real_inner_comm y v]
  have hrew : (fun y : E ↦ (⟪y, v⟫_ℝ : ℂ) * dirHilbertSymbol y ξ) =
      fun y : E ↦ (-Complex.I) * ((Real.sign ⟪ξ, y⟫_ℝ * ⟪y, v⟫_ℝ : ℝ) : ℂ) := by
    ext y
    rw [dirHilbertSymbol_def]
    push_cast
    ring
  rw [hrew, integral_const_mul, integral_complex_ofReal, hpair', rieszSymbol_apply]
  have hsqrt : √(π / 2) * √(2 / π) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : π / 2 * (2 / π) = 1 := by field_simp [Real.pi_pos.ne']
    rw [hmul, Real.sqrt_one]
  have hreal : √(π / 2) * (√(2 / π) / ‖ξ‖ * ⟪ξ, v⟫_ℝ) = ⟪ξ, v⟫_ℝ / ‖ξ‖ := by
    calc √(π / 2) * (√(2 / π) / ‖ξ‖ * ⟪ξ, v⟫_ℝ)
        = (√(π / 2) * √(2 / π)) * (⟪ξ, v⟫_ℝ / ‖ξ‖) := by ring
      _ = ⟪ξ, v⟫_ℝ / ‖ξ‖ := by rw [hsqrt, one_mul]
  calc -Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ)
      = -Complex.I * ((√(π / 2) * (√(2 / π) / ‖ξ‖ * ⟪ξ, v⟫_ℝ) : ℝ) : ℂ) := by rw [hreal]
    _ = (√(π / 2) : ℂ) * (-Complex.I * ((√(2 / π) / ‖ξ‖ * ⟪ξ, v⟫_ℝ : ℝ) : ℂ)) := by
        push_cast; ring

end GaussianRotation

end TauCeti

end
