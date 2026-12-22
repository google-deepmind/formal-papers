module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.Resummation
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Complex.HalfPlaneIdentity
import TauCeti.Analysis.LaplaceTransform.Truncated
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Complex Borel Summation Calculus and Classical Borel Summability

This module develops complex strip-domain Borel transforms (`borelStrip`, `borelTransformℂ`),
complex Borel--Laplace integrals on reciprocal half-planes (`borelLaplaceSumℂ`,
`laplaceHalfPlane`), holomorphy, half-plane identity extension, real Gevrey-$1$ asymptotic
resummation bridges, and classical improper and absolute Borel summability (`HasBorelSum`,
`HasAbsBorelSum`) in real normed and Banach spaces.

## Main declarations

- `Asymptotics.borelStrip`, `Asymptotics.borelTransformℂ`, `Asymptotics.borelLaplaceSumℂ`,
  `Asymptotics.laplaceHalfPlane`: complex Borel strip, complex Borel transform, Borel--Laplace
  integral on the reciprocal half-plane, holomorphy (`differentiableOn_borelLaplaceSumℂ`),
  half-plane identity extension (`eqOn_laplaceHalfPlane_of_eqOn_gt`), linearity
  (`borelLaplaceSumℂ_const`, `borelLaplaceSumℂ_add`, `borelLaplaceSumℂ_const_mul`,
  `borelLaplaceSumℂ_neg`, `borelLaplaceSumℂ_sub`), and Gevrey-$1$ asymptotic expansion along
  $(0, (2\sigma + 1)^{-1})$.
- `Asymptotics.IsStripBorelRep`: strip-holomorphic Borel representation on `borelStrip δ` with
  exponential bound $M e^{\sigma \|w\|}$, together with monotonicity, uniqueness, Gevrey-$1$
  coefficient and resummation bounds, and algebraic closure (`const`, `zero`, `X`, `add`,
  `const_mul`, `neg`, `sub`).
- `Asymptotics.HasBorelSum`, `Asymptotics.HasAbsBorelSum`: classical improper and Lebesgue Borel
  summability with real-analytic continuation along $[0, \infty)$, zero, linearity, subtraction,
  term-shift closure (`HasBorelSum.tail`, `HasAbsBorelSum.tail`), and uniqueness
  (`HasBorelSum.unique`, `HasBorelSum.unique_of_eqOn`, `HasBorelSum.unique_sum`,
  `HasAbsBorelSum.unique`, `HasAbsBorelSum.unique_sum`).
- `Asymptotics.hasBorelSum_of_summable`, `Asymptotics.hasAbsBorelSum_of_summable_norm`:
  unconditional consistency of Borel summation for all convergent and absolutely convergent
  Banach-space series.
- `Asymptotics.hasAbsBorelSum_eulerSeries_real`, `Asymptotics.hasBorelSum_eulerSeries_real`,
  `Asymptotics.not_hasBorelSum_factorial`, `Asymptotics.not_hasAbsBorelSum_factorial`,
  `Asymptotics.not_hasBorelSum_factorial_sq`, `Asymptotics.not_hasAbsBorelSum_factorial_sq`,
  `Asymptotics.exists_not_hasBorelSum`: positive Borel-summability witness for Euler's divergent
  alternating factorial series and negative failure witnesses for factorial and squared-factorial
  series.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators

namespace Asymptotics

/-! ### Complex Borel Strip, Transform, and Laplace Sum -/

section ComplexBorelDefs

/-- The horizontal Borel strip $\{w \in \mathbb{C} \mid -\delta < \mathrm{Re}\, w \text{ and }
|\mathrm{Im}\, w| < \delta\}$ around $[0, \infty)$. -/
def borelStrip (δ : ℝ) : Set ℂ :=
  {w : ℂ | -δ < w.re ∧ |w.im| < δ}

/-- Definitional unfolding of `borelStrip` as a subset of $\mathbb{C}$. -/
lemma borelStrip_def :
    borelStrip = fun δ : ℝ ↦ {w : ℂ | -δ < w.re ∧ |w.im| < δ} := rfl

/-- Membership characterization for `borelStrip δ`. -/
@[simp, grind =]
lemma mem_borelStrip_iff {δ : ℝ} {w : ℂ} :
    w ∈ borelStrip δ ↔ -δ < w.re ∧ |w.im| < δ := Iff.rfl

/-- `borelStrip δ` is open in $\mathbb{C}$. -/
theorem isOpen_borelStrip (δ : ℝ) : IsOpen (borelStrip δ) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

/-- `borelStrip δ` is real-convex as an intersection of three open half-spaces. -/
theorem convex_borelStrip (δ : ℝ) : Convex ℝ (borelStrip δ) := by
  have heq : borelStrip δ =
      {w : ℂ | -δ < w.re} ∩ ({w : ℂ | -δ < w.im} ∩ {w : ℂ | w.im < δ}) := by
    ext w
    simp [mem_borelStrip_iff, abs_lt]
  rw [heq]
  exact (convex_halfSpace_re_gt (-δ)).inter
    ((convex_halfSpace_im_gt (-δ)).inter (convex_halfSpace_im_lt δ))

/-- `borelStrip δ` is preconnected. -/
theorem isPreconnected_borelStrip (δ : ℝ) : IsPreconnected (borelStrip δ) :=
  (convex_borelStrip δ).isPreconnected

/-- When $\delta > 0$, the origin belongs to `borelStrip δ`. -/
lemma zero_mem_borelStrip {δ : ℝ} (hδ : 0 < δ) : (0 : ℂ) ∈ borelStrip δ := by
  simp [hδ]

/-- The open disk $B(0, \delta)$ is contained in `borelStrip δ`. -/
lemma ball_subset_borelStrip (δ : ℝ) : Metric.ball (0 : ℂ) δ ⊆ borelStrip δ := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  refine ⟨?_, (Complex.abs_im_le_norm w).trans_lt hw⟩
  linarith [neg_le_abs w.re, Complex.abs_re_le_norm w]

/-- Every shrunken strip point $w \in \mathrm{borelStrip}\,\delta'$ ($\delta' < \delta$) has
`Metric.closedBall w ((δ - δ') / 2) ⊆ borelStrip δ`. -/
lemma closedBall_subset_borelStrip_of_mem {δ' δ : ℝ} (hδ' : δ' < δ) {w : ℂ}
    (hw : w ∈ borelStrip δ') : Metric.closedBall w ((δ - δ') / 2) ⊆ borelStrip δ := by
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm] at hu
  have hre : |u.re - w.re| ≤ (δ - δ') / 2 := (Complex.abs_re_le_norm (u - w)).trans hu
  have him : |u.im - w.im| ≤ (δ - δ') / 2 := (Complex.abs_im_le_norm (u - w)).trans hu
  rw [abs_sub_le_iff] at hre him
  rw [mem_borelStrip_iff] at hw ⊢
  rw [abs_lt] at hw ⊢
  constructor <;> [linarith; constructor <;> linarith]

/-- Monotonicity of `borelStrip` in $\delta$. -/
lemma borelStrip_mono {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) : borelStrip δ₁ ⊆ borelStrip δ₂ :=
  fun _ hw ↦ ⟨by linarith [hw.1], hw.2.trans_le h⟩

/-- Every nonnegative real $\xi \ge 0$ lies in `borelStrip δ` whenever $\delta > 0$. -/
lemma ofReal_mem_borelStrip {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 ≤ ξ) : (ξ : ℂ) ∈ borelStrip δ :=
  ⟨by simpa using by linarith, by simpa using hδ⟩

/-- The complex formal Borel transform $\mathcal{B}c(w) = \sum_{k=0}^\infty \frac{w^k}{k!} c_k$. -/
noncomputable def borelTransformℂ (c : ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, (w ^ k / (k.factorial : ℂ)) * c k

/-- Definitional unfolding of `borelTransformℂ`. -/
lemma borelTransformℂ_def :
    borelTransformℂ = fun c w ↦ ∑' k : ℕ, (w ^ k / (k.factorial : ℂ)) * c k := rfl

/-- Evaluation formula for `borelTransformℂ c w`. -/
@[simp, grind =]
lemma borelTransformℂ_apply (c : ℕ → ℂ) (w : ℂ) :
    borelTransformℂ c w = ∑' k : ℕ, (w ^ k / (k.factorial : ℂ)) * c k := rfl

/-- Compatibility of `borelTransform` and `borelTransformℂ` on real data. -/
theorem borelTransformℂ_ofReal (c : ℕ → ℝ) (ξ : ℝ) :
    ((borelTransform c ξ : ℝ) : ℂ) = borelTransformℂ (fun k ↦ (c k : ℂ)) (ξ : ℂ) := by
  rw [borelTransform_apply, Complex.ofReal_tsum, borelTransformℂ_apply]
  congr 1 with k
  simp

/-- At $w = 0$, the complex Borel transform evaluates to $c_0$. -/
lemma borelTransformℂ_zero_right (c : ℕ → ℂ) : borelTransformℂ c 0 = c 0 := by
  rw [borelTransformℂ_apply, tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]; simp

/-- The complex Borel--Laplace integral
$(\mathcal{S} B)(z) = z^{-1} \int_0^\infty \mathrm{e}^{-\xi / z} B(\xi)\,d\xi$. -/
noncomputable def borelLaplaceSumℂ (B : ℂ → ℂ) (z : ℂ) : ℂ :=
  z⁻¹ * ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * B (ξ : ℂ)

/-- Definitional unfolding of `borelLaplaceSumℂ`. -/
lemma borelLaplaceSumℂ_def :
    borelLaplaceSumℂ = fun B z ↦
      z⁻¹ * ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * B (ξ : ℂ) := rfl

/-- Evaluation formula for `borelLaplaceSumℂ B z`. -/
@[simp, grind =]
lemma borelLaplaceSumℂ_apply (B : ℂ → ℂ) (z : ℂ) :
    borelLaplaceSumℂ B z =
      z⁻¹ * ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * B (ξ : ℂ) := rfl

/-- Compatibility of real `borelLaplaceSum` and complex `borelLaplaceSumℂ` for real-valued
transforms. -/
theorem borelLaplaceSumℂ_ofReal (B : ℝ → ℝ) (x : ℝ) :
    ((borelLaplaceSum B x : ℝ) : ℂ) = borelLaplaceSumℂ (fun w ↦ (B w.re : ℂ)) (x : ℂ) := by
  rw [borelLaplaceSum_apply, smul_eq_mul, Complex.ofReal_mul, borelLaplaceSumℂ_apply,
    Complex.ofReal_inv]
  congr 1
  trans ∫ ξ in Ioi (0 : ℝ), ((Real.exp (-ξ / x) • B ξ : ℝ) : ℂ)
  · exact (integral_ofReal (𝕜 := ℂ) (f := fun ξ : ℝ ↦ Real.exp (-ξ / x) • B ξ)
      (μ := volume.restrict (Ioi 0))).symm
  · refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_re, neg_div]

/-- Compatibility of Banach-space `borelLaplaceSum` on $\mathbb{C}$ with `borelLaplaceSumℂ`. -/
lemma borelLaplaceSum_eq_borelLaplaceSumℂ (B : ℂ → ℂ) (x : ℝ) :
    borelLaplaceSum (fun ξ : ℝ ↦ B (ξ : ℂ)) x = borelLaplaceSumℂ B (x : ℂ) := by
  rw [borelLaplaceSum_apply, Complex.real_smul, borelLaplaceSumℂ_apply, Complex.ofReal_inv]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
  rw [Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, neg_div]

/-- The reciprocal right half-plane $\{z \in \mathbb{C} \mid z \ne 0 \text{ and }
\sigma < \mathrm{Re}(z^{-1})\}$ (the disk $\{|z - (2\sigma)^{-1}| < (2\sigma)^{-1}\}$ when
$\sigma > 0$, or $\{\mathrm{Re}\, z > 0\}$ when $\sigma = 0$). -/
def laplaceHalfPlane (σ : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ σ < (z⁻¹).re}

/-- Definitional unfolding of `laplaceHalfPlane`. -/
lemma laplaceHalfPlane_def :
    laplaceHalfPlane = fun σ : ℝ ↦ {z : ℂ | z ≠ 0 ∧ σ < (z⁻¹).re} := rfl

/-- Membership characterization for `laplaceHalfPlane σ`. -/
@[simp, grind =]
lemma mem_laplaceHalfPlane_iff {σ : ℝ} {z : ℂ} :
    z ∈ laplaceHalfPlane σ ↔ z ≠ 0 ∧ σ < (z⁻¹).re := Iff.rfl

/-- Contravariant monotonicity of `laplaceHalfPlane` in $\sigma$. -/
lemma laplaceHalfPlane_mono {σ₁ σ₂ : ℝ} (h : σ₁ ≤ σ₂) :
    laplaceHalfPlane σ₂ ⊆ laplaceHalfPlane σ₁ :=
  fun _ hz ↦ ⟨hz.1, h.trans_lt hz.2⟩

/-- Every $x \in (0, (2\sigma + 1)^{-1})$ ($\sigma \ge 0$) embeds into `laplaceHalfPlane σ`. -/
lemma ofReal_mem_laplaceHalfPlane {σ x : ℝ} (hσ : 0 ≤ σ) (hx : x ∈ Ioo 0 (2 * σ + 1)⁻¹) :
    (x : ℂ) ∈ laplaceHalfPlane σ := by
  have hx0 : 0 < x := hx.1
  have h2σ1 : 0 < 2 * σ + 1 := by linarith
  refine ⟨Complex.ofReal_ne_zero.mpr hx0.ne', ?_⟩
  rw [← Complex.ofReal_inv, Complex.ofReal_re]
  have hlt : 2 * σ + 1 < x⁻¹ := (lt_inv_comm₀ hx0 h2σ1).mp hx.2
  linarith

/-- `laplaceHalfPlane σ` is open in $\mathbb{C}$. -/
theorem isOpen_laplaceHalfPlane (σ : ℝ) : IsOpen (laplaceHalfPlane σ) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ (z⁻¹).re) ({0}ᶜ) :=
    Complex.continuous_re.comp_continuousOn continuousOn_inv₀
  convert hcont.isOpen_inter_preimage isOpen_ne (isOpen_Ioi (a := σ)) using 1
  ext z
  simp

/-- `laplaceHalfPlane σ` is preconnected. -/
theorem isPreconnected_laplaceHalfPlane (σ : ℝ) : IsPreconnected (laplaceHalfPlane σ) := by
  let S : Set ℂ := {w : ℂ | σ < w.re} \ {0}
  have himg : Inv.inv '' S = laplaceHalfPlane σ := by
    ext z
    simp only [Set.mem_image, S, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      mem_laplaceHalfPlane_iff]
    constructor
    · rintro ⟨w, ⟨hwσ, hw0⟩, rfl⟩
      exact ⟨inv_ne_zero hw0, by simpa using hwσ⟩
    · rintro ⟨hz0, hzσ⟩
      exact ⟨z⁻¹, ⟨hzσ, inv_ne_zero hz0⟩, inv_inv z⟩
  have hS : IsPreconnected S := by
    by_cases hσ : 0 ≤ σ
    · have hEq : S = {w : ℂ | σ < w.re} := by
        ext w
        simp only [S, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          and_iff_left_iff_imp]
        intro hw h0; rw [h0, Complex.zero_re] at hw; linarith
      rw [hEq]
      exact (convex_halfSpace_re_gt σ).isPreconnected
    · have hσ_neg : σ < 0 := not_le.mp hσ
      let A₁ : Set ℂ := {w : ℂ | 0 < w.re}
      let A₂ : Set ℂ := {w : ℂ | σ < w.re} ∩ {w : ℂ | 0 < w.im}
      let A₃ : Set ℂ := {w : ℂ | σ < w.re} ∩ {w : ℂ | w.im < 0}
      let A₄ : Set ℂ := {w : ℂ | σ < w.re} ∩ {w : ℂ | w.re < 0}
      have h1 : IsPreconnected A₁ := (convex_halfSpace_re_gt 0).isPreconnected
      have h2 : IsPreconnected A₂ :=
        ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_im_gt 0)).isPreconnected
      have h3 : IsPreconnected A₃ :=
        ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_im_lt 0)).isPreconnected
      have h4 : IsPreconnected A₄ :=
        ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_re_lt 0)).isPreconnected
      have h12 : IsPreconnected (A₁ ∪ A₂) :=
        h1.union (1 + Complex.I) (by simp [A₁]) (by simp [A₂]; linarith) h2
      have h123 : IsPreconnected ((A₁ ∪ A₂) ∪ A₃) :=
        h12.union (1 - Complex.I) (Or.inl (by simp [A₁])) (by simp [A₃]; linarith) h3
      have h1234 : IsPreconnected (((A₁ ∪ A₂) ∪ A₃) ∪ A₄) :=
        h123.union ((σ / 2 : ℝ) + Complex.I)
          (Or.inl (Or.inr ⟨by simp; linarith, by simp⟩))
          (by simp [A₄]; constructor <;> linarith) h4
      have hcov : (((A₁ ∪ A₂) ∪ A₃) ∪ A₄) = S := by
        ext w
        simp only [S, A₁, A₂, A₃, A₄, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
          Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro (((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
          · exact ⟨hσ_neg.trans h, fun h0 ↦ by simp [h0] at h⟩
          · exact ⟨h1, fun h0 ↦ by simp [h0] at h2⟩
          · exact ⟨h1, fun h0 ↦ by simp [h0] at h2⟩
          · exact ⟨h1, fun h0 ↦ by simp [h0] at h2⟩
        · rintro ⟨hwσ, hw0⟩
          rcases lt_trichotomy w.re 0 with hre | hre | hre
          · exact Or.inr ⟨hwσ, hre⟩
          · have him : w.im ≠ 0 := fun h ↦ hw0 (Complex.ext hre h)
            rcases him.lt_or_gt with him_lt | him_gt
            · exact Or.inl (Or.inr ⟨hwσ, him_lt⟩)
            · exact Or.inl (Or.inl (Or.inr ⟨hwσ, him_gt⟩))
          · exact Or.inl (Or.inl (Or.inl hre))
      rwa [← hcov]
  rw [← himg]
  exact hS.image _ fun _ hw ↦ (continuousAt_inv₀ hw.2).continuousWithinAt

/-- Exponential Laplace integrability of a complex transform on `laplaceHalfPlane σ`. -/
theorem integrableOn_cexp_neg_div_mul_of_exp_bound {B : ℂ → ℂ} {M σ : ℝ} {z : ℂ}
    (hB_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ B (ξ : ℂ)) (volume.restrict (Ioi 0)))
    (hB_exp : ∀ ξ > (0 : ℝ), ‖B (ξ : ℂ)‖ ≤ M * Real.exp (σ * ξ))
    (hz : z ∈ laplaceHalfPlane σ) :
    IntegrableOn (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * B (ξ : ℂ)) (Ioi 0) := by
  have hrate : 0 < (z⁻¹).re - σ := sub_pos.mpr hz.2
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * B (ξ : ℂ)) (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hB_meas
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hrate) 0).const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
  have hre : (-((ξ : ℂ) / z)).re = -(z⁻¹).re * ξ := by
    rw [div_eq_mul_inv, neg_mul, Complex.neg_re, mul_comm (ξ : ℂ), Complex.re_mul_ofReal]
  calc ‖Complex.exp (-((ξ : ℂ) / z)) * B (ξ : ℂ)‖
      = Real.exp (-(z⁻¹).re * ξ) * ‖B (ξ : ℂ)‖ := by rw [norm_mul, Complex.norm_exp, hre]
    _ ≤ Real.exp (-(z⁻¹).re * ξ) * (M * Real.exp (σ * ξ)) :=
        mul_le_mul_of_nonneg_left (hB_exp ξ hξ) (Real.exp_pos _).le
    _ = M * Real.exp (-((z⁻¹).re - σ) * ξ) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- **Holomorphy of the complex Borel--Laplace integral** on `laplaceHalfPlane σ`. -/
theorem differentiableOn_borelLaplaceSumℂ {B : ℂ → ℂ} {M σ : ℝ}
    (hB_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ B (ξ : ℂ)) (volume.restrict (Ioi 0)))
    (hB_exp : ∀ ξ > (0 : ℝ), ‖B (ξ : ℂ)‖ ≤ M * Real.exp (σ * ξ)) :
    DifferentiableOn ℂ (borelLaplaceSumℂ B) (laplaceHalfPlane σ) := by
  let f : ℝ → ℂ := fun ξ ↦ if 0 < ξ then Complex.exp (-(σ : ℂ) * ξ) * B (ξ : ℂ) else 0
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ici 0)) := by
    have h1 : AEStronglyMeasurable
        (fun ξ : ℝ ↦ Complex.exp (-(σ : ℂ) * ξ) * B (ξ : ℂ)) (volume.restrict (Ioi 0)) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hB_meas
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ ↦ by
      simp [f, Set.mem_Ioi.mp hξ])
  have hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ max M 0 := by
    intro t _
    by_cases ht : 0 < t
    · simp only [f, ht, ↓reduceIte, norm_mul, Complex.norm_exp]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      calc Real.exp (-σ * t) * ‖B (t : ℂ)‖
          ≤ Real.exp (-σ * t) * (M * Real.exp (σ * t)) :=
            mul_le_mul_of_nonneg_left (hB_exp t ht) (Real.exp_pos _).le
        _ = M := by
            rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ max M 0 := le_max_left _ _
    · simp [f, ht]
  have hlap : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∫ t in Ici (0 : ℝ), f t * Complex.exp (-w * t)) {w : ℂ | 0 < w.re} := by
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop)
      (F := fun (n : ℕ) (w : ℂ) ↦ ∫ t in (0 : ℝ)..n, f t * Complex.exp (-w * t)) ?_
      (.of_forall fun _ ↦
        TauCeti.differentiable_intervalIntegral_mul_cexp_neg_mul.differentiableOn) hopen
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε w₀ hw₀
    have hc : 0 < w₀.re / 2 := half_pos hw₀
    refine ⟨{w | w₀.re / 2 < w.re}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hw₀)), ?_⟩
    have hlim : Tendsto
        (fun n : ℕ ↦ max M 0 * Real.exp (-(w₀.re / 2) * n) / (w₀.re / 2)) atTop (𝓝 0) := by
      have := ((Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (neg_lt_zero.mpr hc))).const_mul (max M 0)).div_const (w₀.re / 2)
      simpa using this
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn w hw
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ hn
    calc ‖(∫ t in Ici (0 : ℝ), f t * Complex.exp (-w * t)) -
            ∫ t in (0 : ℝ)..n, f t * Complex.exp (-w * t)‖
        ≤ max M 0 * Real.exp (-w.re * n) / w.re :=
          TauCeti.norm_integral_sub_intervalIntegral_mul_cexp_neg_mul_le hf_meas hbound
            (hc.trans hw) n.cast_nonneg
      _ ≤ max M 0 * Real.exp (-(w₀.re / 2) * n) / (w₀.re / 2) := by gcongr
  have hmap : MapsTo (fun z : ℂ ↦ z⁻¹ - (σ : ℂ)) (laplaceHalfPlane σ) {w : ℂ | 0 < w.re} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Complex.sub_re, Complex.ofReal_re]
    exact sub_pos.mpr hz.2
  have hinv_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹ - (σ : ℂ)) (laplaceHalfPlane σ) :=
    fun _ hz ↦ ((differentiableAt_inv hz.1).sub_const _).differentiableWithinAt
  have hinv0 : DifferentiableOn ℂ Inv.inv (laplaceHalfPlane σ) :=
    fun _ hz ↦ (differentiableAt_inv hz.1).differentiableWithinAt
  have hcomp : DifferentiableOn ℂ
      (fun z : ℂ ↦ z⁻¹ * ∫ t in Ici (0 : ℝ), f t * Complex.exp (-(z⁻¹ - σ) * t))
      (laplaceHalfPlane σ) :=
    hinv0.mul (hlap.comp hinv_diff hmap)
  refine hcomp.congr fun z hz ↦ ?_
  rw [borelLaplaceSumℂ_apply, integral_Ici_eq_integral_Ioi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  simp only [f, ht, ↓reduceIte]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2
  rw [div_eq_mul_inv]
  ring

/-- **Half-plane identity theorem** on `laplaceHalfPlane σ`: two holomorphic functions on
`laplaceHalfPlane σ` that agree on some narrower half-plane `laplaceHalfPlane σ'` agree on the
entire `laplaceHalfPlane σ`. -/
theorem eqOn_laplaceHalfPlane_of_eqOn_gt {f g : ℂ → ℂ} {σ σ' : ℝ}
    (hf : DifferentiableOn ℂ f (laplaceHalfPlane σ))
    (hg : DifferentiableOn ℂ g (laplaceHalfPlane σ))
    (hfg : EqOn f g (laplaceHalfPlane σ')) :
    EqOn f g (laplaceHalfPlane σ) := by
  let b : ℝ := max (max σ σ') 0
  have hb0 : 0 ≤ b := le_max_right _ 0
  have hσ_le : σ ≤ b := (le_max_left σ σ').trans (le_max_left _ 0)
  have hσ'_le : σ' ≤ b := (le_max_right σ σ').trans (le_max_left _ 0)
  have h_re : EqOn (fun w : ℂ ↦ f w⁻¹) (fun w : ℂ ↦ g w⁻¹) {w : ℂ | b < w.re} := by
    intro w (hw : b < w.re)
    have hw0 : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hw; linarith
    exact hfg ⟨inv_ne_zero hw0, by simpa using hσ'_le.trans_lt hw⟩
  have h_re0 : DifferentiableOn ℂ (fun w : ℂ ↦ f w⁻¹) {w : ℂ | b < w.re} := by
    refine hf.comp (fun w (hw : b < w.re) ↦ ?_) (fun w (hw : b < w.re) ↦ ?_)
    · have hw0 : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hw; linarith
      exact (differentiableAt_inv hw0).differentiableWithinAt
    · have hw0 : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hw; linarith
      exact ⟨inv_ne_zero hw0, by simpa using hσ_le.trans_lt hw⟩
  have h_re0g : DifferentiableOn ℂ (fun w : ℂ ↦ g w⁻¹) {w : ℂ | b < w.re} := by
    refine hg.comp (fun w (hw : b < w.re) ↦ ?_) (fun w (hw : b < w.re) ↦ ?_)
    · have hw0 : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hw; linarith
      exact (differentiableAt_inv hw0).differentiableWithinAt
    · have hw0 : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hw; linarith
      exact ⟨inv_ne_zero hw0, by simpa using hσ_le.trans_lt hw⟩
  have h_eq_b : EqOn (fun w : ℂ ↦ f w⁻¹) (fun w : ℂ ↦ g w⁻¹) {w : ℂ | b < w.re} :=
    h_re0.eqOn_of_eqOn_re_gt h_re0g h_re
  let z₀ : ℂ := ((b + 1 : ℝ) : ℂ)⁻¹
  have hz₀_mem_b : z₀ ∈ laplaceHalfPlane b := by
    have hb1 : (b + 1 : ℝ) ≠ 0 := by linarith
    refine ⟨inv_ne_zero (Complex.ofReal_ne_zero.mpr hb1), ?_⟩
    simp [z₀]
  have hz₀_mem_σ : z₀ ∈ laplaceHalfPlane σ := laplaceHalfPlane_mono hσ_le hz₀_mem_b
  have hev : f =ᶠ[𝓝 z₀] g := by
    refine Eventually.mono ((isOpen_laplaceHalfPlane b).mem_nhds hz₀_mem_b) fun z hz ↦ ?_
    simpa [inv_inv] using h_eq_b hz.2
  exact (hf.analyticOnNhd (isOpen_laplaceHalfPlane σ)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (isOpen_laplaceHalfPlane σ)) (isPreconnected_laplaceHalfPlane σ)
    hz₀_mem_σ hev

/-- Real Gevrey-$1$ asymptotic expansion bridge for `borelLaplaceSumℂ` on
$(0, (2\sigma + 1)^{-1})$. -/
theorem hasGevreyExpansionOn_borelLaplaceSumℂ_ofReal {c : ℕ → ℂ} {B : ℂ → ℂ}
    {C A R M σ : ℝ} (hA : 0 < A) (hc : ∀ k : ℕ, ‖c k‖ ≤ C * A ^ k * (k.factorial : ℝ))
    (hR0 : 0 < R) (hRA : R ≤ A⁻¹) (hσ : 0 ≤ σ)
    (hB_meas : AEStronglyMeasurable (fun ξ : ℝ ↦ B (ξ : ℂ)) (volume.restrict (Ioi 0)))
    (hB_eq : ∀ ξ ∈ Ioo (0 : ℝ) R, B (ξ : ℂ) = borelTransformℂ c (ξ : ℂ))
    (hB_exp : ∀ ξ > (0 : ℝ), ‖B (ξ : ℂ)‖ ≤ M * Real.exp (σ * ξ)) :
    HasGevreyExpansionOn 1 (Ioo 0 (2 * σ + 1)⁻¹)
      (fun x : ℝ ↦ borelLaplaceSumℂ B (x : ℂ)) c := by
  have hreal := hasGevreyExpansionOn_borelLaplaceSum (E := ℂ) hA hc hR0 hRA hσ hB_meas
    (fun ξ hξ ↦ by
      rw [hB_eq ξ hξ, borelTransform_apply, borelTransformℂ_apply]
      congr 1 with k
      rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast])
    hB_exp
  simpa [borelLaplaceSum_eq_borelLaplaceSumℂ, neg_div] using hreal

/-- Borel--Laplace sum of a constant transform $B \equiv a$ on `laplaceHalfPlane 0`. -/
theorem borelLaplaceSumℂ_const (a : ℂ) {z : ℂ} (hz : z ∈ laplaceHalfPlane 0) :
    borelLaplaceSumℂ (fun _ ↦ a) z = a := by
  have ha : (-z⁻¹).re < 0 := by simpa using hz.2
  rw [borelLaplaceSumℂ_apply, integral_mul_const]
  have heq : (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z))) =
      fun ξ : ℝ ↦ Complex.exp ((-z⁻¹) * ξ) := by
    ext ξ; simp [div_eq_mul_inv, mul_comm]
  rw [heq, integral_exp_mul_complex_Ioi ha 0]
  simp [hz.1]

/-- Additivity of `borelLaplaceSumℂ` on `laplaceHalfPlane σ`. -/
theorem borelLaplaceSumℂ_add {B₁ B₂ : ℂ → ℂ} {M₁ M₂ σ : ℝ} {z : ℂ}
    (h1_m : AEStronglyMeasurable (fun ξ : ℝ ↦ B₁ (ξ : ℂ)) (volume.restrict (Ioi 0)))
    (h1_e : ∀ ξ > (0 : ℝ), ‖B₁ (ξ : ℂ)‖ ≤ M₁ * Real.exp (σ * ξ))
    (h2_m : AEStronglyMeasurable (fun ξ : ℝ ↦ B₂ (ξ : ℂ)) (volume.restrict (Ioi 0)))
    (h2_e : ∀ ξ > (0 : ℝ), ‖B₂ (ξ : ℂ)‖ ≤ M₂ * Real.exp (σ * ξ))
    (hz : z ∈ laplaceHalfPlane σ) :
    borelLaplaceSumℂ (B₁ + B₂) z = borelLaplaceSumℂ B₁ z + borelLaplaceSumℂ B₂ z := by
  have hi1 := integrableOn_cexp_neg_div_mul_of_exp_bound h1_m h1_e hz
  have hi2 := integrableOn_cexp_neg_div_mul_of_exp_bound h2_m h2_e hz
  simp only [borelLaplaceSumℂ_apply, Pi.add_apply, mul_add]
  rw [integral_add hi1 hi2, mul_add]

/-- Constant-multiple linearity of `borelLaplaceSumℂ`. -/
theorem borelLaplaceSumℂ_const_mul (a : ℂ) (B : ℂ → ℂ) (z : ℂ) :
    borelLaplaceSumℂ (fun w ↦ a * B w) z = a * borelLaplaceSumℂ B z := by
  simp only [borelLaplaceSumℂ_apply]
  have hmul : (fun ξ : ℝ ↦ Complex.exp (-((ξ : ℂ) / z)) * (a * B (ξ : ℂ))) =
      fun ξ : ℝ ↦ a * (Complex.exp (-((ξ : ℂ) / z)) * B (ξ : ℂ)) := by ext ξ; ring
  rw [hmul, integral_const_mul]
  ring

/-- Negation of `borelLaplaceSumℂ`. -/
theorem borelLaplaceSumℂ_neg (B : ℂ → ℂ) (z : ℂ) :
    borelLaplaceSumℂ (-B) z = -borelLaplaceSumℂ B z := by
  simpa using borelLaplaceSumℂ_const_mul (-1) B z

/-- Subtraction of `borelLaplaceSumℂ` on `laplaceHalfPlane σ`. -/
theorem borelLaplaceSumℂ_sub {B₁ B₂ : ℂ → ℂ} {M₁ M₂ σ : ℝ} {z : ℂ}
    (h1_m : AEStronglyMeasurable (fun ξ : ℝ ↦ B₁ (ξ : ℂ)) (volume.restrict (Ioi 0)))
    (h1_e : ∀ ξ > (0 : ℝ), ‖B₁ (ξ : ℂ)‖ ≤ M₁ * Real.exp (σ * ξ))
    (h2_m : AEStronglyMeasurable (fun ξ : ℝ ↦ B₂ (ξ : ℂ)) (volume.restrict (Ioi 0)))
    (h2_e : ∀ ξ > (0 : ℝ), ‖B₂ (ξ : ℂ)‖ ≤ M₂ * Real.exp (σ * ξ))
    (hz : z ∈ laplaceHalfPlane σ) :
    borelLaplaceSumℂ (B₁ - B₂) z = borelLaplaceSumℂ B₁ z - borelLaplaceSumℂ B₂ z := by
  rw [sub_eq_add_neg, borelLaplaceSumℂ_add h1_m h1_e h2_m.neg
    (fun ξ hξ ↦ by simpa using h2_e ξ hξ) hz, borelLaplaceSumℂ_neg, sub_eq_add_neg]

/-- A complex function $B : \mathbb{C} \to \mathbb{C}$ is a **strip-holomorphic Borel
representation** of the formal series $\sum_{k=0}^\infty c_k z^k$ on `borelStrip δ` with
exponential bound $M e^{\sigma \|w\|}$ if $\delta > 0$, $M \ge 0$, $\sigma \ge 0$, $B$ is
holomorphic on `borelStrip δ`, $\sum_{k=0}^\infty \frac{w^k}{k!} c_k = B(w)$ for $|w| < \delta$,
and $\|B(w)\| \le M e^{\sigma \|w\|}$ on `borelStrip δ`. -/
def IsStripBorelRep (c : ℕ → ℂ) (B : ℂ → ℂ) (δ M σ : ℝ) : Prop :=
  0 < δ ∧ 0 ≤ M ∧ 0 ≤ σ ∧ DifferentiableOn ℂ B (borelStrip δ) ∧
  (∀ w ∈ Metric.ball (0 : ℂ) δ,
    HasSum (fun k : ℕ ↦ (w ^ k / (k.factorial : ℂ)) * c k) (B w)) ∧
  (∀ w ∈ borelStrip δ, ‖B w‖ ≤ M * Real.exp (σ * ‖w‖))

/-- Definitional unfolding of `IsStripBorelRep`. -/
lemma isStripBorelRep_def :
    IsStripBorelRep = fun c B δ M σ ↦
      0 < δ ∧ 0 ≤ M ∧ 0 ≤ σ ∧ DifferentiableOn ℂ B (borelStrip δ) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) δ,
        HasSum (fun k : ℕ ↦ (w ^ k / (k.factorial : ℂ)) * c k) (B w)) ∧
      (∀ w ∈ borelStrip δ, ‖B w‖ ≤ M * Real.exp (σ * ‖w‖)) := rfl

/-- Characterization of `IsStripBorelRep c B δ M σ`. -/
@[simp, grind =]
lemma isStripBorelRep_iff {c : ℕ → ℂ} {B : ℂ → ℂ} {δ M σ : ℝ} :
    IsStripBorelRep c B δ M σ ↔
      0 < δ ∧ 0 ≤ M ∧ 0 ≤ σ ∧ DifferentiableOn ℂ B (borelStrip δ) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) δ,
        HasSum (fun k : ℕ ↦ (w ^ k / (k.factorial : ℂ)) * c k) (B w)) ∧
      (∀ w ∈ borelStrip δ, ‖B w‖ ≤ M * Real.exp (σ * ‖w‖)) := Iff.rfl

/-- Continuity of the restriction $\xi \mapsto B(\xi)$ on $[0, \infty)$ for any
`IsStripBorelRep`. -/
lemma IsStripBorelRep.continuousOn_ofReal {c : ℕ → ℂ} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) : ContinuousOn (fun ξ : ℝ ↦ B (ξ : ℂ)) (Ici 0) :=
  h.2.2.2.1.continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ hξ ↦
    ofReal_mem_borelStrip h.1 hξ

/-- Strong measurability of $\xi \mapsto B(\xi)$ on $(0, \infty)$ for any `IsStripBorelRep`. -/
lemma IsStripBorelRep.aestronglyMeasurable_ofReal {c : ℕ → ℂ} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) :
    AEStronglyMeasurable (fun ξ : ℝ ↦ B (ξ : ℂ)) (volume.restrict (Ioi 0)) :=
  (h.continuousOn_ofReal.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi

/-- Exponential growth bound $\|B(\xi)\| \le M e^{\sigma \xi}$ on $[0, \infty)$ for any
`IsStripBorelRep`. -/
lemma IsStripBorelRep.norm_ofReal_le {c : ℕ → ℂ} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ‖B (ξ : ℂ)‖ ≤ M * Real.exp (σ * ξ) := by
  simpa [Complex.norm_real, Real.norm_of_nonneg hξ] using
    h.2.2.2.2.2 (ξ : ℂ) (ofReal_mem_borelStrip h.1 hξ)

/-- Monotonicity of `IsStripBorelRep` under shrinking the strip width `δ' ≤ δ`. -/
lemma IsStripBorelRep.mono_strip {c : ℕ → ℂ} {B : ℂ → ℂ} {δ δ' M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) (hδ' : 0 < δ') (hδ'δ : δ' ≤ δ) :
    IsStripBorelRep c B δ' M σ :=
  ⟨hδ', h.2.1, h.2.2.1, h.2.2.2.1.mono (borelStrip_mono hδ'δ),
    fun w hw ↦ h.2.2.2.2.1 w (Metric.ball_subset_ball hδ'δ hw),
    fun w hw ↦ h.2.2.2.2.2 w (borelStrip_mono hδ'δ hw)⟩

/-- Monotonicity of `IsStripBorelRep` under relaxing growth bounds `M ≤ M'`, `σ ≤ σ'`. -/
lemma IsStripBorelRep.mono_bound {c : ℕ → ℂ} {B : ℂ → ℂ} {δ M M' σ σ' : ℝ}
    (h : IsStripBorelRep c B δ M σ) (hMM' : M ≤ M') (hσσ' : σ ≤ σ') :
    IsStripBorelRep c B δ M' σ' :=
  ⟨h.1, h.2.1.trans hMM', h.2.2.1.trans hσσ', h.2.2.2.1, h.2.2.2.2.1, fun w hw ↦
    (h.2.2.2.2.2 w hw).trans (mul_le_mul hMM' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      hσσ' (norm_nonneg w))) (Real.exp_pos _).le (h.2.1.trans hMM'))⟩

/-- Holomorphy of `borelLaplaceSumℂ B` on `laplaceHalfPlane σ` from `IsStripBorelRep`. -/
theorem IsStripBorelRep.differentiableOn_borelLaplaceSumℂ {c : ℕ → ℂ} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) :
    DifferentiableOn ℂ (borelLaplaceSumℂ B) (laplaceHalfPlane σ) :=
  Asymptotics.differentiableOn_borelLaplaceSumℂ h.aestronglyMeasurable_ofReal
    fun _ hξ ↦ h.norm_ofReal_le hξ.le

/-- Gevrey-$1$ coefficient bound `‖c k‖ ≤ C * (2 / δ)^k * k!` for any `IsStripBorelRep`. -/
theorem IsStripBorelRep.coeff_bound {c : ℕ → ℂ} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) :
    ∃ C ≥ 0, ∀ k : ℕ, ‖c k‖ ≤ C * (2 / δ) ^ k * (k.factorial : ℝ) := by
  have h2 : ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (half_pos h.1).le]
    linarith [h.1]
  obtain ⟨C, hC0, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _
      (h.2.2.2.2.1 (δ / 2 : ℝ) h2).summable.tendsto_atTop_zero).subset_closedBall_lt 0 0
  have hδ : 0 < δ := h.1
  refine ⟨C, hC0.le, fun k ↦ ?_⟩
  have hterm : ‖(((δ / 2 : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) * c k‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨k, rfl⟩
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (half_pos hδ).le] at hterm
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  calc ‖c k‖
      = ((2 / δ) ^ k * (k.factorial : ℝ)) *
          (((δ / 2) ^ k / (k.factorial : ℝ)) * ‖c k‖) := by
        rw [div_pow, div_pow]; field_simp [hδ.ne', hfac]
    _ ≤ ((2 / δ) ^ k * (k.factorial : ℝ)) * C := mul_le_mul_of_nonneg_left hterm (by positivity)
    _ = C * (2 / δ) ^ k * (k.factorial : ℝ) := by ring

/-- Every strip-holomorphic Borel sum has a Gevrey-$1$ asymptotic expansion on
$(0, (2\sigma + 1)^{-1})$. -/
theorem IsStripBorelRep.hasGevreyExpansionOn_ofReal {c : ℕ → ℂ} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) :
    HasGevreyExpansionOn 1 (Ioo 0 (2 * σ + 1)⁻¹)
      (fun x : ℝ ↦ borelLaplaceSumℂ B (x : ℂ)) c := by
  obtain ⟨C, _, hc⟩ := h.coeff_bound
  exact hasGevreyExpansionOn_borelLaplaceSumℂ_ofReal (div_pos two_pos h.1) hc (half_pos h.1)
    (by rw [inv_div]) h.2.2.1 h.aestronglyMeasurable_ofReal
    (fun ξ hξ ↦ by
      have hmem : (ξ : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hξ.1.le]
        exact hξ.2.trans (half_lt_self h.1)
      rw [borelTransformℂ_apply, (h.2.2.2.2.1 (ξ : ℂ) hmem).tsum_eq])
    (fun _ hξ ↦ h.norm_ofReal_le hξ.le)

/-- Uniqueness on `borelStrip δ`: if all series coefficients vanish, then `B = 0` on
`borelStrip δ`. -/
theorem IsStripBorelRep.eqOn_zero_of_coeff_eq_zero {c : ℕ → ℂ} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) (hc : ∀ k : ℕ, c k = 0) :
    EqOn B 0 (borelStrip δ) := by
  have hev : B =ᶠ[𝓝 0] (0 : ℂ → ℂ) := by
    refine Eventually.mono (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self h.1)) fun w hw ↦ ?_
    have hz : HasSum (fun k : ℕ ↦ (w ^ k / (k.factorial : ℂ)) * c k) 0 := by
      convert hasSum_zero using 2 with k; simp [hc k]
    exact (h.2.2.2.2.1 w hw).unique hz
  exact (h.2.2.2.1.analyticOnNhd (isOpen_borelStrip δ)).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (isPreconnected_borelStrip δ) (zero_mem_borelStrip h.1) hev

/-- Uniqueness on `borelStrip δ`: two strip representations of the same series agree on
`borelStrip δ`. -/
theorem IsStripBorelRep.eqOn_of_coeff_eq {c : ℕ → ℂ} {B₁ B₂ : ℂ → ℂ} {δ M₁ σ₁ M₂ σ₂ : ℝ}
    (h₁ : IsStripBorelRep c B₁ δ M₁ σ₁) (h₂ : IsStripBorelRep c B₂ δ M₂ σ₂) :
    EqOn B₁ B₂ (borelStrip δ) := by
  have hev : B₁ =ᶠ[𝓝 0] B₂ :=
    Eventually.mono (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self h₁.1)) fun w hw ↦
      (h₁.2.2.2.2.1 w hw).unique (h₂.2.2.2.2.1 w hw)
  exact (h₁.2.2.2.1.analyticOnNhd (isOpen_borelStrip δ)).eqOn_of_preconnected_of_eventuallyEq
    (h₂.2.2.2.1.analyticOnNhd (isOpen_borelStrip δ)) (isPreconnected_borelStrip δ)
    (zero_mem_borelStrip h₁.1) hev

/-- Constant series representation in `IsStripBorelRep`. -/
lemma isStripBorelRep_const (a : ℂ) :
    IsStripBorelRep (fun k ↦ if k = 0 then a else 0) (fun _ ↦ a) 1 ‖a‖ 0 := by
  refine ⟨zero_lt_one, norm_nonneg a, le_rfl, differentiableOn_const a, fun w _ ↦ ?_,
    fun _ _ ↦ by simp⟩
  convert hasSum_ite_eq (0 : ℕ) a using 1
  ext k; cases k <;> simp

/-- Zero series representation in `IsStripBorelRep`. -/
lemma isStripBorelRep_zero : IsStripBorelRep 0 0 1 0 0 := by
  simp [Pi.zero_def]

/-- Representation of the formal variable $X$ in `IsStripBorelRep`. -/
lemma isStripBorelRep_X :
    IsStripBorelRep (fun k ↦ if k = 1 then (1 : ℂ) else 0) id 1 1 1 := by
  refine ⟨zero_lt_one, zero_le_one, zero_le_one, differentiableOn_id, fun w _ ↦ ?_,
    fun w _ ↦ by simpa using (by linarith [Real.add_one_le_exp ‖w‖] : ‖w‖ ≤ Real.exp ‖w‖)⟩
  dsimp only [id_eq]
  convert hasSum_ite_eq (1 : ℕ) w using 1
  ext k; rcases k with _ | _ | k <;> simp

/-- Addition closure of `IsStripBorelRep`. -/
theorem IsStripBorelRep.add {c₁ c₂ : ℕ → ℂ} {B₁ B₂ : ℂ → ℂ} {δ M₁ σ₁ M₂ σ₂ : ℝ}
    (h₁ : IsStripBorelRep c₁ B₁ δ M₁ σ₁) (h₂ : IsStripBorelRep c₂ B₂ δ M₂ σ₂) :
    IsStripBorelRep (c₁ + c₂) (B₁ + B₂) δ (M₁ + M₂) (max σ₁ σ₂) := by
  have hM₁ : 0 ≤ M₁ := h₁.2.1
  have hM₂ : 0 ≤ M₂ := h₂.2.1
  refine ⟨h₁.1, add_nonneg hM₁ hM₂, le_max_of_le_left h₁.2.2.1,
    h₁.2.2.2.1.add h₂.2.2.2.1, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · exact ((h₁.2.2.2.2.1 w hw).add (h₂.2.2.2.2.1 w hw)).congr_fun fun k ↦ by
      simp [Pi.add_apply, mul_add]
  · calc ‖(B₁ + B₂) w‖ ≤ ‖B₁ w‖ + ‖B₂ w‖ := norm_add_le _ _
      _ ≤ M₁ * Real.exp (σ₁ * ‖w‖) + M₂ * Real.exp (σ₂ * ‖w‖) :=
          add_le_add (h₁.2.2.2.2.2 w hw) (h₂.2.2.2.2.2 w hw)
      _ ≤ M₁ * Real.exp (max σ₁ σ₂ * ‖w‖) + M₂ * Real.exp (max σ₁ σ₂ * ‖w‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w)))
              hM₁)
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w)))
              hM₂)
      _ = (M₁ + M₂) * Real.exp (max σ₁ σ₂ * ‖w‖) := by ring

/-- Scalar-multiple closure of `IsStripBorelRep`. -/
theorem IsStripBorelRep.const_mul (a : ℂ) {c : ℕ → ℂ} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) :
    IsStripBorelRep (fun k ↦ a * c k) (fun w ↦ a * B w) δ (‖a‖ * M) σ := by
  refine ⟨h.1, mul_nonneg (norm_nonneg a) h.2.1, h.2.2.1, h.2.2.2.1.const_mul a,
    fun w hw ↦ ((h.2.2.2.2.1 w hw).mul_left a).congr_fun fun _ ↦ by ring,
    fun w hw ↦ by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.2.2.2.2.2 w hw) (norm_nonneg a)⟩

/-- Negation closure of `IsStripBorelRep`. -/
theorem IsStripBorelRep.neg {c : ℕ → ℂ} {B : ℂ → ℂ} {δ M σ : ℝ}
    (h : IsStripBorelRep c B δ M σ) : IsStripBorelRep (-c) (-B) δ M σ := by
  simpa [Pi.neg_def] using h.const_mul (-1)

/-- Subtraction closure of `IsStripBorelRep`. -/
theorem IsStripBorelRep.sub {c₁ c₂ : ℕ → ℂ} {B₁ B₂ : ℂ → ℂ} {δ M₁ σ₁ M₂ σ₂ : ℝ}
    (h₁ : IsStripBorelRep c₁ B₁ δ M₁ σ₁) (h₂ : IsStripBorelRep c₂ B₂ δ M₂ σ₂) :
    IsStripBorelRep (c₁ - c₂) (B₁ - B₂) δ (M₁ + M₂) (max σ₁ σ₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

end ComplexBorelDefs

/-! ### Classical Improper and Absolute Borel Summability -/

section ClassicalBorelSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Classical (improper) Borel summability of $\sum_{n=0}^\infty a_n$ with Borel transform $B$ and
sum $S$: $\sum_{k=0}^\infty \frac{\xi^k}{k!} a_k = B(\xi)$ on $(-\rho, \rho)$ for some $\rho > 0$,
$B$ admits a real-analytic continuation along $[0, \infty)$ (`AnalyticOnNhd ℝ B (Ici 0)`),
$\xi \mapsto e^{-\xi} B(\xi)$ is locally integrable on $[0, \infty)$, and
$\lim_{R \to \infty} \int_0^R e^{-\xi} B(\xi)\,d\xi = S$. -/
def HasBorelSum (a : ℕ → E) (B : ℝ → E) (S : E) : Prop :=
  (∃ ρ > 0, ∀ ξ : ℝ, |ξ| < ρ →
    HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℝ)) • a k) (B ξ)) ∧
  AnalyticOnNhd ℝ B (Ici 0) ∧
  (∀ R ≥ 0, IntervalIntegrable (fun ξ : ℝ ↦ Real.exp (-ξ) • B ξ) volume 0 R) ∧
  Tendsto (fun R : ℝ ↦ ∫ ξ in (0 : ℝ)..R, Real.exp (-ξ) • B ξ) atTop (𝓝 S)

/-- Definitional unfolding of `HasBorelSum`. -/
lemma hasBorelSum_def :
    HasBorelSum (E := E) = fun a B S ↦
      (∃ ρ > 0, ∀ ξ : ℝ, |ξ| < ρ →
        HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℝ)) • a k) (B ξ)) ∧
      AnalyticOnNhd ℝ B (Ici 0) ∧
      (∀ R ≥ 0, IntervalIntegrable (fun ξ : ℝ ↦ Real.exp (-ξ) • B ξ) volume 0 R) ∧
      Tendsto (fun R : ℝ ↦ ∫ ξ in (0 : ℝ)..R, Real.exp (-ξ) • B ξ) atTop (𝓝 S) := rfl

/-- Characterization of `HasBorelSum a B S`. -/
@[simp, grind =]
lemma hasBorelSum_iff {a : ℕ → E} {B : ℝ → E} {S : E} :
    HasBorelSum a B S ↔
      (∃ ρ > 0, ∀ ξ : ℝ, |ξ| < ρ →
        HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℝ)) • a k) (B ξ)) ∧
      AnalyticOnNhd ℝ B (Ici 0) ∧
      (∀ R ≥ 0, IntervalIntegrable (fun ξ : ℝ ↦ Real.exp (-ξ) • B ξ) volume 0 R) ∧
      Tendsto (fun R : ℝ ↦ ∫ ξ in (0 : ℝ)..R, Real.exp (-ξ) • B ξ) atTop (𝓝 S) := Iff.rfl

/-- Absolute Borel summability of $\sum_{n=0}^\infty a_n$ with Borel transform $B$ and sum $S$:
$\sum_{k=0}^\infty \frac{\xi^k}{k!} a_k = B(\xi)$ on $(-\rho, \rho)$ ($\rho > 0$), $B$ is
real-analytic along $[0, \infty)$ (`AnalyticOnNhd ℝ B (Ici 0)`), and
$\xi \mapsto e^{-\xi} B(\xi)$ is Bochner integrable on $(0, \infty)$ with integral $S$. -/
def HasAbsBorelSum (a : ℕ → E) (B : ℝ → E) (S : E) : Prop :=
  (∃ ρ > 0, ∀ ξ : ℝ, |ξ| < ρ →
    HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℝ)) • a k) (B ξ)) ∧
  AnalyticOnNhd ℝ B (Ici 0) ∧
  IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ξ) • B ξ) (Ioi 0) ∧
  (∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ) • B ξ) = S

/-- Definitional unfolding of `HasAbsBorelSum`. -/
lemma hasAbsBorelSum_def :
    HasAbsBorelSum (E := E) = fun a B S ↦
      (∃ ρ > 0, ∀ ξ : ℝ, |ξ| < ρ →
        HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℝ)) • a k) (B ξ)) ∧
      AnalyticOnNhd ℝ B (Ici 0) ∧
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ξ) • B ξ) (Ioi 0) ∧
      (∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ) • B ξ) = S := rfl

/-- Characterization of `HasAbsBorelSum a B S`. -/
@[simp, grind =]
lemma hasAbsBorelSum_iff {a : ℕ → E} {B : ℝ → E} {S : E} :
    HasAbsBorelSum a B S ↔
      (∃ ρ > 0, ∀ ξ : ℝ, |ξ| < ρ →
        HasSum (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℝ)) • a k) (B ξ)) ∧
      AnalyticOnNhd ℝ B (Ici 0) ∧
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ξ) • B ξ) (Ioi 0) ∧
      (∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ) • B ξ) = S := Iff.rfl

/-- Every absolutely Borel-summable series is Borel-summable with the same sum. -/
theorem HasAbsBorelSum.hasBorelSum {a : ℕ → E} {B : ℝ → E} {S : E} (h : HasAbsBorelSum a B S) :
    HasBorelSum a B S := by
  refine ⟨h.1, h.2.1, fun R hR ↦ ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    exact h.2.2.1.mono_set Ioc_subset_Ioi_self
  · rw [← h.2.2.2]
    exact intervalIntegral_tendsto_integral_Ioi 0 h.2.2.1 tendsto_id

/-- The zero series is Borel-summable with Borel transform $0$ and sum $0$. -/
theorem HasBorelSum.zero : HasBorelSum (0 : ℕ → E) (0 : ℝ → E) (0 : E) := by
  refine ⟨⟨1, zero_lt_one, fun _ _ ↦ by simp⟩, analyticOnNhd_const, fun _ _ ↦ by simp, ?_⟩
  simp

/-- The zero series is absolutely Borel-summable with Borel transform $0$ and sum $0$. -/
theorem HasAbsBorelSum.zero : HasAbsBorelSum (0 : ℕ → E) (0 : ℝ → E) (0 : E) :=
  ⟨⟨1, zero_lt_one, fun _ _ ↦ by simp⟩, analyticOnNhd_const, by simp, by simp⟩

/-- Linearity (addition) for `HasBorelSum`. -/
theorem HasBorelSum.add {a b : ℕ → E} {B₁ B₂ : ℝ → E} {S₁ S₂ : E}
    (h₁ : HasBorelSum a B₁ S₁) (h₂ : HasBorelSum b B₂ S₂) :
    HasBorelSum (a + b) (B₁ + B₂) (S₁ + S₂) := by
  obtain ⟨ρ₁, hρ₁, hs₁⟩ := h₁.1
  obtain ⟨ρ₂, hρ₂, hs₂⟩ := h₂.1
  refine ⟨⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ξ hξ ↦ ?_⟩, h₁.2.1.add h₂.2.1, fun R hR ↦ ?_, ?_⟩
  · exact ((hs₁ ξ (hξ.trans_le (min_le_left _ _))).add
      (hs₂ ξ (hξ.trans_le (min_le_right _ _)))).congr_fun fun k ↦ by
        simp [smul_add]
  · convert (h₁.2.2.1 R hR).add (h₂.2.2.1 R hR) using 1
    ext ξ; simp [smul_add]
  · have hlim : Tendsto
        (fun R : ℝ ↦ (∫ ξ in (0 : ℝ)..R, Real.exp (-ξ) • B₁ ξ) +
          ∫ ξ in (0 : ℝ)..R, Real.exp (-ξ) • B₂ ξ) atTop (𝓝 (S₁ + S₂)) :=
      h₁.2.2.2.add h₂.2.2.2
    refine hlim.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦ ?_)
    simp only [Pi.add_apply, smul_add]
    rw [intervalIntegral.integral_add (h₁.2.2.1 R hR) (h₂.2.2.1 R hR)]

/-- Linearity (constant scalar multiplication) for `HasBorelSum`. -/
theorem HasBorelSum.const_smul {a : ℕ → E} {B : ℝ → E} {S : E} (c : ℝ)
    (h : HasBorelSum a B S) : HasBorelSum (fun k ↦ c • a k) (fun ξ ↦ c • B ξ) (c • S) := by
  obtain ⟨ρ, hρ, hs⟩ := h.1
  refine ⟨⟨ρ, hρ, fun ξ hξ ↦ ?_⟩, analyticOnNhd_const.smul h.2.1, fun R hR ↦ ?_, ?_⟩
  · exact ((hs ξ hξ).const_smul c).congr_fun fun k ↦ smul_comm _ _ _
  · convert (h.2.2.1 R hR).smul c using 1
    ext ξ; exact smul_comm _ _ _
  · refine (h.2.2.2.const_smul c).congr fun R ↦ ?_
    simp_rw [smul_comm _ c, intervalIntegral.integral_smul]

/-- Negation of a Borel-summable series. -/
theorem HasBorelSum.neg {a : ℕ → E} {B : ℝ → E} {S : E} (h : HasBorelSum a B S) :
    HasBorelSum (-a) (-B) (-S) := by
  simpa [neg_one_smul, Pi.neg_def] using h.const_smul (-1 : ℝ)

/-- Subtraction of Borel-summable series. -/
theorem HasBorelSum.sub {a b : ℕ → E} {B₁ B₂ : ℝ → E} {S₁ S₂ : E}
    (h₁ : HasBorelSum a B₁ S₁) (h₂ : HasBorelSum b B₂ S₂) :
    HasBorelSum (a - b) (B₁ - B₂) (S₁ - S₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Linearity (addition) for `HasAbsBorelSum`. -/
theorem HasAbsBorelSum.add {a b : ℕ → E} {B₁ B₂ : ℝ → E} {S₁ S₂ : E}
    (h₁ : HasAbsBorelSum a B₁ S₁) (h₂ : HasAbsBorelSum b B₂ S₂) :
    HasAbsBorelSum (a + b) (B₁ + B₂) (S₁ + S₂) := by
  obtain ⟨ρ₁, hρ₁, hs₁⟩ := h₁.1
  obtain ⟨ρ₂, hρ₂, hs₂⟩ := h₂.1
  refine ⟨⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ξ hξ ↦ ?_⟩, h₁.2.1.add h₂.2.1, ?_, ?_⟩
  · exact ((hs₁ ξ (hξ.trans_le (min_le_left _ _))).add
      (hs₂ ξ (hξ.trans_le (min_le_right _ _)))).congr_fun fun k ↦ by
        simp [smul_add]
  · convert h₁.2.2.1.add h₂.2.2.1 using 1
    ext ξ; simp [smul_add]
  · simp_rw [Pi.add_apply, smul_add]
    rw [integral_add h₁.2.2.1 h₂.2.2.1, h₁.2.2.2, h₂.2.2.2]

/-- Linearity (constant scalar multiplication) for `HasAbsBorelSum`. -/
theorem HasAbsBorelSum.const_smul {a : ℕ → E} {B : ℝ → E} {S : E} (c : ℝ)
    (h : HasAbsBorelSum a B S) : HasAbsBorelSum (fun k ↦ c • a k) (fun ξ ↦ c • B ξ) (c • S) := by
  obtain ⟨ρ, hρ, hs⟩ := h.1
  refine ⟨⟨ρ, hρ, fun ξ hξ ↦ ?_⟩, analyticOnNhd_const.smul h.2.1, ?_, ?_⟩
  · exact ((hs ξ hξ).const_smul c).congr_fun fun k ↦ smul_comm _ _ _
  · exact IntegrableOn.congr_fun (h.2.2.1.smul c) (fun _ _ ↦ smul_comm _ _ _) measurableSet_Ioi
  · simp_rw [smul_comm _ c, integral_smul, h.2.2.2]

/-- Negation of an absolutely Borel-summable series. -/
theorem HasAbsBorelSum.neg {a : ℕ → E} {B : ℝ → E} {S : E} (h : HasAbsBorelSum a B S) :
    HasAbsBorelSum (-a) (-B) (-S) := by
  simpa [neg_one_smul, Pi.neg_def] using h.const_smul (-1 : ℝ)

/-- Subtraction of absolutely Borel-summable series. -/
theorem HasAbsBorelSum.sub {a b : ℕ → E} {B₁ B₂ : ℝ → E} {S₁ S₂ : E}
    (h₁ : HasAbsBorelSum a B₁ S₁) (h₂ : HasAbsBorelSum b B₂ S₂) :
    HasAbsBorelSum (a - b) (B₁ - B₂) (S₁ - S₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Uniqueness of the Borel sum for a fixed Borel transform $B$. -/
theorem HasBorelSum.unique {a : ℕ → E} {B : ℝ → E} {S₁ S₂ : E}
    (h₁ : HasBorelSum a B S₁) (h₂ : HasBorelSum a B S₂) : S₁ = S₂ :=
  tendsto_nhds_unique h₁.2.2.2 h₂.2.2.2

/-- Uniqueness of the Borel sum whenever two Borel transforms agree on $(0, \infty)$. -/
theorem HasBorelSum.unique_of_eqOn {a : ℕ → E} {B₁ B₂ : ℝ → E} {S₁ S₂ : E}
    (h₁ : HasBorelSum a B₁ S₁) (h₂ : HasBorelSum a B₂ S₂) (hB : EqOn B₁ B₂ (Ioi 0)) :
    S₁ = S₂ := by
  have hev : ∀ᶠ R : ℝ in atTop,
      (∫ ξ in (0 : ℝ)..R, Real.exp (-ξ) • B₁ ξ) =
        ∫ ξ in (0 : ℝ)..R, Real.exp (-ξ) • B₂ ξ :=
    (eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦
      intervalIntegral.integral_congr_ae (ae_of_all _ fun ξ hξ ↦ by
        rw [uIoc_of_le hR] at hξ
        exact congrArg (Real.exp (-ξ) • ·) (hB hξ.1))
  exact tendsto_nhds_unique (h₁.2.2.2.congr' hev) h₂.2.2.2

/-- Unconditional uniqueness of the Borel sum of a given series across any two Borel transforms
$B_1, B_2$ (by real-analytic continuation along $[0, \infty)$). -/
theorem HasBorelSum.unique_sum {a : ℕ → E} {B₁ B₂ : ℝ → E} {S₁ S₂ : E}
    (h₁ : HasBorelSum a B₁ S₁) (h₂ : HasBorelSum a B₂ S₂) :
    S₁ = S₂ := by
  obtain ⟨ρ₁, hρ₁, hs₁⟩ := h₁.1
  obtain ⟨ρ₂, hρ₂, hs₂⟩ := h₂.1
  have hev : B₁ =ᶠ[𝓝 (0 : ℝ)] B₂ := by
    refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℝ) (lt_min hρ₁ hρ₂))
      fun ξ hξ ↦ ?_
    have hξ' : |ξ| < min ρ₁ ρ₂ := by simpa [Real.dist_eq] using hξ
    exact (hs₁ ξ (hξ'.trans_le (min_le_left _ _))).unique
      (hs₂ ξ (hξ'.trans_le (min_le_right _ _)))
  have heq : EqOn B₁ B₂ (Ici 0) :=
    h₁.2.1.eqOn_of_preconnected_of_eventuallyEq h₂.2.1 isPreconnected_Ici Set.self_mem_Ici hev
  exact h₁.unique_of_eqOn h₂ (heq.mono Ioi_subset_Ici_self)

/-- Uniqueness of the absolute Borel sum for a fixed Borel transform $B$. -/
theorem HasAbsBorelSum.unique {a : ℕ → E} {B : ℝ → E} {S₁ S₂ : E}
    (h₁ : HasAbsBorelSum a B S₁) (h₂ : HasAbsBorelSum a B S₂) : S₁ = S₂ :=
  h₁.hasBorelSum.unique h₂.hasBorelSum

/-- Unconditional uniqueness of the absolute Borel sum of a given series across any two Borel
transforms $B_1, B_2$. -/
theorem HasAbsBorelSum.unique_sum {a : ℕ → E} {B₁ B₂ : ℝ → E} {S₁ S₂ : E}
    (h₁ : HasAbsBorelSum a B₁ S₁) (h₂ : HasAbsBorelSum a B₂ S₂) : S₁ = S₂ :=
  h₁.hasBorelSum.unique_sum h₂.hasBorelSum

/-- Term-shift closure for `HasBorelSum`: removing the $n = 0$ term yields Borel sum $S - a_0$. -/
theorem HasBorelSum.tail [CompleteSpace E] {a : ℕ → E} {B : ℝ → E} {S : E}
    (h : HasBorelSum a B S) :
    HasBorelSum (fun k ↦ if k = 0 then 0 else a k) (fun ξ ↦ B ξ - a 0) (S - a 0) := by
  obtain ⟨ρ, hρ, hs⟩ := h.1
  have hconst : ∀ R : ℝ, IntervalIntegrable (fun ξ : ℝ ↦ Real.exp (-ξ) • a 0) volume 0 R :=
    fun _ ↦ (Continuous.smul (by fun_prop) continuous_const).intervalIntegrable _ _
  refine ⟨⟨ρ, hρ, fun ξ hξ ↦ ?_⟩, h.2.1.sub analyticOnNhd_const, fun R hR ↦ ?_, ?_⟩
  · have hsingle : HasSum (fun k : ℕ ↦ if k = 0 then a 0 else 0) (a 0) := hasSum_ite_eq 0 (a 0)
    have hdiff := (hs ξ hξ).sub hsingle
    refine hdiff.congr_fun fun k ↦ ?_
    cases k <;> simp
  · convert (h.2.2.1 R hR).sub (hconst R) using 1
    ext ξ; exact smul_sub _ _ _
  · have hlim_c : Tendsto (fun R : ℝ ↦ (1 - Real.exp (-R)) • a 0) atTop (𝓝 (a 0)) := by
      have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).smul_const (a 0)
    have hlim := h.2.2.2.sub hlim_c
    refine hlim.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦ ?_)
    have hint_c : (∫ ξ in (0 : ℝ)..R, Real.exp (-ξ) • a 0) = (1 - Real.exp (-R)) • a 0 := by
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_comp_neg, integral_exp,
        Real.exp_neg, Real.exp_zero, inv_one]
    simp only [smul_sub]
    rw [intervalIntegral.integral_sub (h.2.2.1 R hR) (hconst R), hint_c]

/-- Term-shift closure for `HasAbsBorelSum`: removing the $n = 0$ term yields absolute Borel sum
$S - a_0$. -/
theorem HasAbsBorelSum.tail [CompleteSpace E] {a : ℕ → E} {B : ℝ → E} {S : E}
    (h : HasAbsBorelSum a B S) :
    HasAbsBorelSum (fun k ↦ if k = 0 then 0 else a k) (fun ξ ↦ B ξ - a 0) (S - a 0) := by
  obtain ⟨ρ, hρ, hs⟩ := h.1
  have hconst_int : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ξ) • a 0) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 zero_lt_one).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi |>.smul_const (a 0)
  have hint_c : (∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ) • a 0) = a 0 := by
    rw [integral_smul_const]
    have hexp1 : (∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ)) = 1 := by
      simpa [neg_mul, one_mul, Real.exp_zero] using
        integral_exp_mul_Ioi (a := -1) (by norm_num) 0
    rw [hexp1, one_smul]
  refine ⟨⟨ρ, hρ, fun ξ hξ ↦ ?_⟩, h.2.1.sub analyticOnNhd_const, ?_, ?_⟩
  · have hdiff := (hs ξ hξ).sub (hasSum_ite_eq 0 (a 0))
    refine hdiff.congr_fun fun k ↦ ?_
    cases k <;> simp
  · exact (h.2.2.1.sub hconst_int).congr_fun (fun _ _ ↦ (smul_sub _ _ _).symm) measurableSet_Ioi
  · simp_rw [smul_sub]
    rw [integral_sub h.2.2.1 hconst_int, h.2.2.2, hint_c]

private lemma borelSeries_continuous_and_hasDerivAt [CompleteSpace E] {u : ℕ → E} {K : ℝ}
    (hu : ∀ n : ℕ, ‖u n‖ ≤ K) :
    (∀ ξ : ℝ, Summable (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℝ)) • u n)) ∧
    Continuous (fun ξ : ℝ ↦ ∑' n : ℕ, (ξ ^ n / (n.factorial : ℝ)) • u n) ∧
    ∀ ξ : ℝ, HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) • u n)
      (∑' n : ℕ, (ξ ^ n / (n.factorial : ℝ)) • u (n + 1)) ξ := by
  have hsumm : ∀ ξ : ℝ, Summable (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℝ)) • u n) := by
    intro ξ
    refine .of_norm_bounded ((Real.summable_pow_div_factorial |ξ|).mul_left K) fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    calc (|ξ| ^ n / (n.factorial : ℝ)) * ‖u n‖
        ≤ (|ξ| ^ n / (n.factorial : ℝ)) * K :=
          mul_le_mul_of_nonneg_left (hu n) (by positivity)
      _ = K * (|ξ| ^ n / (n.factorial : ℝ)) := mul_comm _ _
  have hderiv : ∀ ξ : ℝ, HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) • u n)
      (∑' n : ℕ, (ξ ^ n / (n.factorial : ℝ)) • u (n + 1)) ξ := by
    intro ξ
    let R : ℝ := |ξ| + 1
    have hR : 0 < R := by positivity
    let g : ℕ → ℝ → E := fun n t ↦ (t ^ n / (n.factorial : ℝ)) • u n
    let g' : ℕ → ℝ → E := fun n t ↦
      if n = 0 then 0 else (t ^ (n - 1) / ((n - 1).factorial : ℝ)) • u n
    let bound : ℕ → ℝ := fun n ↦
      if n = 0 then 0 else K * (R ^ (n - 1) / ((n - 1).factorial : ℝ))
    have hbound_sum : Summable bound := by
      rw [← summable_nat_add_iff 1]
      simpa [bound] using (Real.summable_pow_div_factorial R).mul_left K
    have hg : ∀ n y, y ∈ Ioo (-R) R → HasDerivAt (g n) (g' n y) y := by
      intro n y _
      cases n with
      | zero => simpa [g, g'] using hasDerivAt_const y (u 0)
      | succ m =>
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        have hd := (((hasDerivAt_pow (m + 1) y).div_const
          ((m + 1).factorial : ℝ)).smul_const (u (m + 1)))
        convert hd using 1
        simp only [g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
        congr 1
        field_simp [hm1, hmfac]
    have hg' : ∀ n y, y ∈ Ioo (-R) R → ‖g' n y‖ ≤ bound n := by
      intro n y hy
      cases n with
      | zero => simp [g', bound]
      | succ m =>
        simp only [g', bound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
        have hy_abs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        calc (|y| ^ m / (m.factorial : ℝ)) * ‖u (m + 1)‖
            ≤ (R ^ m / (m.factorial : ℝ)) * K := by gcongr; exact hu (m + 1)
          _ = K * (R ^ m / (m.factorial : ℝ)) := mul_comm _ _
    have hy0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
    have hξ_mem : ξ ∈ Ioo (-R) R := ⟨by linarith [neg_le_abs ξ], by linarith [le_abs_self ξ]⟩
    have htsum := hasDerivAt_tsum_of_isPreconnected hbound_sum isOpen_Ioo
      (convex_Ioo (-R) R).isPreconnected hg hg' hy0 (hsumm 0) hξ_mem
    have hs_g' : Summable (fun n : ℕ ↦ g' n ξ) :=
      .of_norm_bounded hbound_sum fun n ↦ hg' n ξ hξ_mem
    convert htsum using 1
    rw [hs_g'.tsum_eq_zero_add]
    simp [g']
  exact ⟨hsumm, continuous_iff_continuousAt.mpr fun ξ ↦ (hderiv ξ).continuousAt, hderiv⟩

/-- **Consistency of Borel summation (unconditional for all convergent series)**: in any real
Banach space $E$, every convergent series $\sum_{n=0}^\infty a_n$ is Borel-summable with entire
real-analytic Borel transform $\mathcal{B}a$ and Borel sum $\sum_{n=0}^\infty a_n$ (even if
$\sum a_n$ converges only conditionally). -/
theorem hasBorelSum_of_summable [CompleteSpace E] {a : ℕ → E} (ha : Summable a) :
    HasBorelSum a (borelTransform a) (∑' n : ℕ, a n) := by
  let S : E := ∑' n : ℕ, a n
  let s : ℕ → E := fun n ↦ ∑ k ∈ range n, a k
  obtain ⟨Ca, _, ha_ball⟩ :=
    (Metric.isBounded_range_of_tendsto a ha.tendsto_atTop_zero).subset_closedBall_lt 0 0
  have ha_bound : ∀ n : ℕ, ‖a n‖ ≤ Ca := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using ha_ball ⟨n, rfl⟩
  obtain ⟨Cs, _, hs_ball⟩ :=
    (Metric.isBounded_range_of_tendsto s ha.hasSum.tendsto_sum_nat).subset_closedBall_lt 0 0
  have hs_bound : ∀ n : ℕ, ‖s n‖ ≤ Cs := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hs_ball ⟨n, rfl⟩
  obtain ⟨ha_sum, ha_cont, _⟩ := borelSeries_continuous_and_hasDerivAt ha_bound
  obtain ⟨hs_sum, _, hs_deriv⟩ := borelSeries_continuous_and_hasDerivAt hs_bound
  have ha_analytic : AnalyticOnNhd ℝ (borelTransform a) (Ici 0) := by
    let p : FormalMultilinearSeries ℝ ℝ E :=
      fun k ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin k) ((k.factorial : ℝ)⁻¹ • a k)
    have hrad : p.radius = ⊤ := p.radius_eq_top_of_summable_norm fun r ↦ by
      refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((Real.summable_pow_div_factorial (r : ℝ)).mul_left Ca)
      dsimp only [p]
      rw [ContinuousMultilinearMap.norm_mkPiRing, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (k.factorial : ℝ)⁻¹ * ‖a k‖ * (r : ℝ) ^ k
          ≤ (k.factorial : ℝ)⁻¹ * Ca * (r : ℝ) ^ k := by gcongr; exact ha_bound k
        _ = Ca * ((r : ℝ) ^ k / (k.factorial : ℝ)) := by ring
    have hsum_eq : p.sum = borelTransform a := by
      ext ξ
      rw [FormalMultilinearSeries.sum, borelTransform_apply]
      refine tsum_congr fun k ↦ ?_
      simp [p, ContinuousMultilinearMap.mkPiRing_apply, smul_smul, div_eq_mul_inv]
    rw [← hsum_eq]
    exact p.analyticOnNhd.mono fun ξ _ ↦ by simp [hrad]
  have hint : ∀ R ≥ (0 : ℝ),
      IntervalIntegrable (fun ξ : ℝ ↦ Real.exp (-ξ) • borelTransform a ξ) volume 0 R :=
    fun _ _ ↦ ((Real.continuous_exp.comp continuous_neg).smul ha_cont).intervalIntegrable _ _
  refine ⟨⟨1, zero_lt_one, fun ξ _ ↦ (ha_sum ξ).hasSum⟩, ha_analytic, hint, ?_⟩
  let F : ℝ → E := fun ξ ↦ ∑' n : ℕ, (ξ ^ n / (n.factorial : ℝ)) • s n
  have hF0 : F 0 = 0 := by
    dsimp [F]
    rw [tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]
    simp [s]
  have hFTC : ∀ R : ℝ,
      (∫ ξ in (0 : ℝ)..R, Real.exp (-ξ) • borelTransform a ξ) = Real.exp (-R) • F R := by
    intro R
    have hderiv_expF : ∀ ξ ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun t : ℝ ↦ Real.exp (-t) • F t) (Real.exp (-ξ) • borelTransform a ξ) ξ := by
      intro ξ _
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-ξ)) ξ := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-ξ)).comp ξ (hasDerivAt_neg ξ)
      convert hexp.smul (hs_deriv ξ) using 1
      have hs1 : Summable (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℝ)) • s (n + 1)) := by
        refine .of_norm_bounded ((Real.summable_pow_div_factorial |ξ|).mul_left Cs) fun n ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
        exact (mul_le_mul_of_nonneg_left (hs_bound (n + 1)) (by positivity)).trans_eq (mul_comm _ _)
      have hsub : (∑' n : ℕ, (ξ ^ n / (n.factorial : ℝ)) • s (n + 1)) - F ξ =
          borelTransform a ξ := by
        rw [borelTransform_apply, ← hs1.tsum_sub (hs_sum ξ)]
        refine tsum_congr fun n ↦ ?_
        dsimp [s]
        rw [← smul_sub, sum_range_succ, add_sub_cancel_left]
      rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, hsub]
    have hint_all :=
      ((Real.continuous_exp.comp continuous_neg).smul ha_cont).intervalIntegrable 0 R (μ := volume)
    simpa [hF0] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_expF hint_all
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, _, hMs_ball⟩ :=
    (Metric.isBounded_range_of_tendsto (fun n ↦ s n - S)
      (ha.hasSum.tendsto_sum_nat.sub_const S)).subset_closedBall_lt 0 0
  have hMs : ∀ n : ℕ, ‖s n - S‖ ≤ M₁ := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hMs_ball ⟨n, rfl⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha.hasSum.tendsto_sum_nat (ε / 2) (half_pos hε)
  have hhead_lim : Tendsto
      (fun R : ℝ ↦ Real.exp (-R) * ∑ n ∈ range N, (R ^ n / (n.factorial : ℝ)) * M₁)
      atTop (𝓝 0) := by
    have hsum_lim : ∀ K : ℕ, Tendsto
        (fun R : ℝ ↦ ∑ n ∈ range K, Real.exp (-R) * ((R ^ n / (n.factorial : ℝ)) * M₁))
        atTop (𝓝 0) := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
        simp_rw [sum_range_succ]
        have hk : Tendsto (fun R : ℝ ↦ Real.exp (-R) * ((R ^ k / (k.factorial : ℝ)) * M₁))
            atTop (𝓝 0) := by
          have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
          simpa [mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using
            hpow.const_mul (M₁ / (k.factorial : ℝ))
        simpa using ih.add hk
    simpa [mul_sum] using hsum_lim N
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hhead_lim (ε / 2) (half_pos hε)
  refine ⟨max R₀ 0, fun R hR ↦ ?_⟩
  have hR_nonneg : 0 ≤ R := (le_max_right R₀ 0).trans hR
  have hR_ge : R₀ ≤ R := (le_max_left R₀ 0).trans hR
  rw [hFTC R, dist_eq_norm]
  have hsum_exp : HasSum (fun n : ℕ ↦ Real.exp (-R) * (R ^ n / (n.factorial : ℝ))) 1 := by
    have hpow : HasSum (fun n : ℕ ↦ R ^ n / (n.factorial : ℝ)) (Real.exp R) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial R).hasSum
    simpa [← Real.exp_add] using hpow.mul_left (Real.exp (-R))
  let w : ℕ → ℝ := fun n ↦ Real.exp (-R) * (R ^ n / (n.factorial : ℝ))
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by dsimp [w]; positivity
  have hwS : (∑' n : ℕ, w n • (s n - S)) = Real.exp (-R) • F R - S := by
    have hsmul1 : Summable (fun n : ℕ ↦ w n • s n) := by
      simpa [w, smul_smul] using (hs_sum R).const_smul (Real.exp (-R))
    have hsmul2 : Summable (fun n : ℕ ↦ w n • S) := hsum_exp.summable.smul_const S
    simp_rw [smul_sub]
    rw [hsmul1.tsum_sub hsmul2, (hsum_exp.smul_const S).tsum_eq, one_smul]
    congr 1
    dsimp [F, w, s]
    simp_rw [← smul_smul]
    rw [(hs_sum R).tsum_const_smul (Real.exp (-R))]
  have hsumm_w : Summable (fun n : ℕ ↦ w n • (s n - S)) :=
    .of_norm_bounded (hsum_exp.summable.mul_right M₁) fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw_nonneg n)]
      exact mul_le_mul_of_nonneg_left (hMs n) (hw_nonneg n)
  rw [← hwS, ← hsumm_w.sum_add_tsum_nat_add N]
  have hhead_norm : ‖∑ n ∈ range N, w n • (s n - S)‖ < ε / 2 := by
    have hdist : ‖Real.exp (-R) * ∑ n ∈ range N, (R ^ n / (n.factorial : ℝ)) * M₁‖ < ε / 2 := by
      simpa [dist_zero_right] using hR₀ R hR_ge
    calc ‖∑ n ∈ range N, w n • (s n - S)‖
        ≤ ∑ n ∈ range N, w n * M₁ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (hw_nonneg n)]
          exact mul_le_mul_of_nonneg_left (hMs n) (hw_nonneg n)
      _ = Real.exp (-R) * ∑ n ∈ range N, (R ^ n / (n.factorial : ℝ)) * M₁ := by
          simp only [w, mul_assoc, mul_sum]
      _ ≤ ‖Real.exp (-R) * ∑ n ∈ range N, (R ^ n / (n.factorial : ℝ)) * M₁‖ := le_abs_self _
      _ < ε / 2 := hdist
  have htail_norm : ‖∑' m : ℕ, w (m + N) • (s (m + N) - S)‖ ≤ ε / 2 := by
    have htail_dom : Summable (fun m : ℕ ↦ w (m + N) * (ε / 2)) :=
      (hsum_exp.summable.comp_injective (add_left_injective N)).mul_right (ε / 2)
    have htail_summ : Summable (fun m : ℕ ↦ ‖w (m + N) • (s (m + N) - S)‖) := by
      refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) htail_dom
      rw [norm_smul, Real.norm_of_nonneg (hw_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (by simpa [dist_eq_norm] using (hN _ (Nat.le_add_left N m)).le) (hw_nonneg _)
    have htail_le_w : (∑' m : ℕ, w (m + N)) ≤ ∑' n : ℕ, w n := by
      calc ∑' m : ℕ, w (m + N)
          ≤ ∑ k ∈ range N, w k + ∑' m : ℕ, w (m + N) :=
            le_add_of_nonneg_left (sum_nonneg fun k _ ↦ hw_nonneg k)
        _ = ∑' n : ℕ, w n := hsum_exp.summable.sum_add_tsum_nat_add N
    calc ‖∑' m : ℕ, w (m + N) • (s (m + N) - S)‖
        ≤ ∑' m : ℕ, ‖w (m + N) • (s (m + N) - S)‖ := norm_tsum_le_tsum_norm htail_summ
      _ ≤ ∑' m : ℕ, w (m + N) * (ε / 2) := by
          refine htail_summ.tsum_le_tsum (fun m ↦ ?_) htail_dom
          rw [norm_smul, Real.norm_of_nonneg (hw_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [dist_eq_norm] using (hN _ (Nat.le_add_left N m)).le) (hw_nonneg _)
      _ = (∑' m : ℕ, w (m + N)) * (ε / 2) := tsum_mul_right
      _ ≤ (∑' n : ℕ, w n) * (ε / 2) := mul_le_mul_of_nonneg_right htail_le_w (by positivity)
      _ = ε / 2 := by rw [hsum_exp.tsum_eq, one_mul]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hhead_norm htail_norm |>.trans_eq
    (add_halves ε))

/-- **Consistency of absolute Borel summation**: in any real Banach space $E$, every absolutely
convergent series $\sum_{n=0}^\infty \|a_n\| < \infty$ is absolutely Borel-summable with entire
real-analytic Borel transform $\mathcal{B}a$ and Bochner integral
$\int_0^\infty e^{-\xi} \mathcal{B}a(\xi)\,d\xi = \sum_{n=0}^\infty a_n$. -/
theorem hasAbsBorelSum_of_summable_norm [CompleteSpace E] {a : ℕ → E}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖)) :
    HasAbsBorelSum a (borelTransform a) (∑' n : ℕ, a n) := by
  have hborel := hasBorelSum_of_summable ha.of_norm
  obtain ⟨C, _, ha_ball⟩ :=
    (Metric.isBounded_range_of_tendsto a ha.of_norm.tendsto_atTop_zero).subset_closedBall_lt 0 0
  have ha_bound : ∀ n : ℕ, ‖a n‖ ≤ C := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using ha_ball ⟨n, rfl⟩
  obtain ⟨_, ha_cont, _⟩ := borelSeries_continuous_and_hasDerivAt ha_bound
  have haes : AEStronglyMeasurable
      (fun ξ : ℝ ↦ Real.exp (-ξ) • borelTransform a ξ) (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp continuous_neg).smul ha_cont).aestronglyMeasurable
  have hfin : HasFiniteIntegral
      (fun ξ : ℝ ↦ Real.exp (-ξ) • borelTransform a ξ) (volume.restrict (Ioi 0)) := by
    rw [HasFiniteIntegral]
    have hpt : ∀ ξ ∈ Ioi (0 : ℝ),
        ‖Real.exp (-ξ) • borelTransform a ξ‖ₑ ≤
          ∑' k : ℕ, ENNReal.ofReal (Real.exp (-ξ) * (ξ ^ k / (k.factorial : ℝ)) * ‖a k‖) := by
      intro ξ (hξ : 0 < ξ)
      have hns : Summable (fun k : ℕ ↦ ‖(ξ ^ k / (k.factorial : ℝ)) • a k‖) := by
        refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          ((Real.summable_pow_div_factorial ξ).mul_left C)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (ha_bound k) (by positivity)).trans_eq (mul_comm _ _)
      have hsumm_k :
          Summable (fun k : ℕ ↦ Real.exp (-ξ) * (ξ ^ k / (k.factorial : ℝ)) * ‖a k‖) := by
        have hns' : Summable (fun k : ℕ ↦ (ξ ^ k / (k.factorial : ℝ)) * ‖a k‖) :=
          hns.congr fun k ↦ by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        simpa [mul_assoc] using hns'.mul_left (Real.exp (-ξ))
      have hle : ‖Real.exp (-ξ) • borelTransform a ξ‖ ≤
          ∑' k : ℕ, Real.exp (-ξ) * (ξ ^ k / (k.factorial : ℝ)) * ‖a k‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, borelTransform_apply]
        calc Real.exp (-ξ) * ‖∑' k : ℕ, (ξ ^ k / (k.factorial : ℝ)) • a k‖
            ≤ Real.exp (-ξ) * ∑' k : ℕ, ‖(ξ ^ k / (k.factorial : ℝ)) • a k‖ :=
              mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hns) (Real.exp_pos _).le
          _ = ∑' k : ℕ, Real.exp (-ξ) * (ξ ^ k / (k.factorial : ℝ)) * ‖a k‖ := by
              rw [← tsum_mul_left]
              refine tsum_congr fun k ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
      rw [← ofReal_norm, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm_k]
      exact ENNReal.ofReal_le_ofReal hle
    have hmeas_k : ∀ k : ℕ,
        AEMeasurable (fun ξ : ℝ ↦ ENNReal.ofReal
          (Real.exp (-ξ) * (ξ ^ k / (k.factorial : ℝ)) * ‖a k‖)) (volume.restrict (Ioi 0)) :=
      fun _ ↦ (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable.aemeasurable
    have hint_k : ∀ k : ℕ,
        (∫⁻ ξ in Ioi (0 : ℝ), ENNReal.ofReal
          (Real.exp (-ξ) * (ξ ^ k / (k.factorial : ℝ)) * ‖a k‖)) = ENNReal.ofReal ‖a k‖ := by
      intro k
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hcongr : EqOn (fun ξ : ℝ ↦ (ξ ^ ((k : ℝ) + 1 - 1) * Real.exp (-(1 * ξ))) /
            (k.factorial : ℝ) * ‖a k‖)
          (fun ξ : ℝ ↦ Real.exp (-ξ) * (ξ ^ k / (k.factorial : ℝ)) * ‖a k‖) (Ioi 0) :=
        fun ξ _ ↦ by
          dsimp only
          rw [add_sub_cancel_right, Real.rpow_natCast, one_mul]
          ring
      have hint0 : IntegrableOn (fun ξ : ℝ ↦ (ξ ^ ((k : ℝ) + 1 - 1) * Real.exp (-(1 * ξ))) /
            (k.factorial : ℝ) * ‖a k‖) (Ioi 0) :=
        ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hk1 zero_lt_one).div_const
          (k.factorial : ℝ)).mul_const ‖a k‖
      have hint_term : IntegrableOn
          (fun ξ : ℝ ↦ Real.exp (-ξ) * (ξ ^ k / (k.factorial : ℝ)) * ‖a k‖) (Ioi 0) :=
        hint0.congr_fun hcongr measurableSet_Ioi
      have hval : (∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ) * (ξ ^ k / (k.factorial : ℝ)) * ‖a k‖) =
          ‖a k‖ := by
        rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const, integral_div,
          Real.integral_rpow_mul_exp_neg_mul_Ioi hk1 zero_lt_one, Real.Gamma_nat_eq_factorial]
        simp [hfac]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_term
        (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ by positivity), hval]
    calc (∫⁻ ξ in Ioi (0 : ℝ), ‖Real.exp (-ξ) • borelTransform a ξ‖ₑ)
        ≤ ∫⁻ ξ in Ioi (0 : ℝ),
            ∑' k : ℕ, ENNReal.ofReal (Real.exp (-ξ) * (ξ ^ k / (k.factorial : ℝ)) * ‖a k‖) :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)
      _ = ∑' k : ℕ, ∫⁻ ξ in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-ξ) * (ξ ^ k / (k.factorial : ℝ)) * ‖a k‖) :=
          lintegral_tsum hmeas_k
      _ = ∑' k : ℕ, ENNReal.ofReal ‖a k‖ := by simp_rw [hint_k]
      _ = ENNReal.ofReal (∑' k : ℕ, ‖a k‖) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ha).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hint : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ξ) • borelTransform a ξ) (Ioi 0) :=
    ⟨haes, hfin⟩
  refine ⟨hborel.1, hborel.2.1, hint, ?_⟩
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id) hborel.2.2.2

/-- Positive non-vacuity witness for `HasAbsBorelSum`: Euler's divergent alternating factorial
series $a_k = (-1)^k k!$ is absolutely Borel-summable with Borel transform
$\xi \mapsto (1 + \xi)^{-1}$ and Borel sum $\int_0^\infty e^{-\xi} (1 + \xi)^{-1}\,d\xi$. -/
theorem hasAbsBorelSum_eulerSeries_real :
    HasAbsBorelSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ))
      (fun ξ : ℝ ↦ (1 + ξ)⁻¹)
      (∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ) * (1 + ξ)⁻¹) := by
  refine ⟨⟨1, zero_lt_one, fun ξ hξ ↦ ?_⟩, ?_, ?_, rfl⟩
  · have hgeom : HasSum (fun k : ℕ ↦ (-ξ) ^ k) (1 - (-ξ))⁻¹ :=
      hasSum_geometric_of_norm_lt_one (by simpa using hξ)
    rw [sub_neg_eq_add] at hgeom
    refine hgeom.congr_fun fun k ↦ ?_
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [smul_eq_mul]; field_simp [hfac]; rw [← mul_pow]; ring
  · exact (analyticOnNhd_const.add analyticOnNhd_id).inv fun ξ hξ ↦ by
      dsimp only [Pi.add_apply]
      linarith [Set.mem_Ici.mp hξ]
  · refine (exp_neg_integrableOn_Ioi 0 zero_lt_one).mono'
      (((Real.continuous_exp.comp continuous_neg).measurable.mul
        ((measurable_const.add measurable_id).inv)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (inv_pos.mpr (by linarith : 0 < 1 + ξ))]
    have h1 : (1 + ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    simpa [one_mul] using mul_le_of_le_one_right (Real.exp_pos _).le h1

/-- Positive non-vacuity witness for `HasBorelSum`: Euler's divergent alternating factorial series
is Borel-summable. -/
theorem hasBorelSum_eulerSeries_real :
    HasBorelSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ))
      (fun ξ : ℝ ↦ (1 + ξ)⁻¹)
      (∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ) * (1 + ξ)⁻¹) :=
  hasAbsBorelSum_eulerSeries_real.hasBorelSum

/-- Negative witness (pole on the positive real axis): the unsigned factorial series
$\sum_{k=0}^\infty k!$ is not Borel-summable for any Borel transform $B$ and sum $S$. -/
theorem not_hasBorelSum_factorial (B : ℝ → ℝ) (S : ℝ) :
    ¬ HasBorelSum (fun k : ℕ ↦ (k.factorial : ℝ)) B S := by
  rintro ⟨⟨ρ, hρ, hs⟩, hB, -, -⟩
  let r : ℝ := min ρ 1
  have hr : 0 < r := lt_min hρ zero_lt_one
  have hev : B =ᶠ[𝓝 (0 : ℝ)] fun ξ : ℝ ↦ (1 - ξ)⁻¹ := by
    refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr) fun ξ hξ ↦ ?_
    have hξ' : |ξ| < r := by simpa [Real.dist_eq] using hξ
    have hgeom : HasSum (fun k : ℕ ↦ ξ ^ k) (1 - ξ)⁻¹ :=
      hasSum_geometric_of_abs_lt_one (hξ'.trans_le (min_le_right _ _))
    have hBξ : HasSum (fun k : ℕ ↦ ξ ^ k) (B ξ) := by
      refine (hs ξ (hξ'.trans_le (min_le_left _ _))).congr_fun fun k ↦ ?_
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rw [smul_eq_mul, div_mul_cancel₀ _ hfac]
    exact hBξ.unique hgeom
  have hinv_Ico : AnalyticOnNhd ℝ (fun ξ : ℝ ↦ (1 - ξ)⁻¹) (Ico 0 1) :=
    (analyticOnNhd_const.sub analyticOnNhd_id).inv fun ξ hξ ↦ sub_ne_zero.mpr hξ.2.ne'
  have heq : EqOn B (fun ξ : ℝ ↦ (1 - ξ)⁻¹) (Ico 0 1) :=
    (hB.mono Ico_subset_Ici_self).eqOn_of_preconnected_of_eventuallyEq hinv_Ico
      isPreconnected_Ico ⟨le_rfl, zero_lt_one⟩ hev
  obtain ⟨δ, hδ, hδB⟩ := Metric.continuousAt_iff.mp (hB 1 zero_le_one).continuousAt 1
    zero_lt_one
  let t : ℝ := max (1 / 2) (1 - min (δ / 2) ((|B 1| + 3)⁻¹))
  have ht_ge : (1 / 2 : ℝ) ≤ t := le_max_left _ _
  have ht_lt : t < 1 :=
    max_lt (by norm_num) (by linarith [lt_min (half_pos hδ) (by positivity : 0 < (|B 1| + 3)⁻¹)])
  have ht_dist : dist t 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt), neg_sub]
    linarith [le_max_right (1 / 2 : ℝ) (1 - min (δ / 2) ((|B 1| + 3)⁻¹)),
      min_le_left (δ / 2) ((|B 1| + 3)⁻¹)]
  have hinv_gt : |B 1| + 3 ≤ (1 - t)⁻¹ := by
    rw [← inv_inv (|B 1| + 3)]
    refine inv_anti₀ (sub_pos.mpr ht_lt) ?_
    linarith [le_max_right (1 / 2 : ℝ) (1 - min (δ / 2) ((|B 1| + 3)⁻¹)),
      min_le_right (δ / 2) ((|B 1| + 3)⁻¹)]
  have hbound : |B t| ≤ |B 1| + 1 := by
    have h1 : |B t - B 1| < 1 := by simpa [Real.dist_eq] using hδB ht_dist
    calc |B t| = |(B t - B 1) + B 1| := by ring_nf
      _ ≤ |B t - B 1| + |B 1| := abs_add_le _ _
      _ ≤ |B 1| + 1 := by linarith
  rw [heq ⟨by linarith, ht_lt⟩, abs_of_pos (inv_pos.mpr (sub_pos.mpr ht_lt))] at hbound
  linarith

/-- Negative witness (pole on the positive real axis): the unsigned factorial series
$\sum_{k=0}^\infty k!$ is not absolutely Borel-summable. -/
theorem not_hasAbsBorelSum_factorial (B : ℝ → ℝ) (S : ℝ) :
    ¬ HasAbsBorelSum (fun k : ℕ ↦ (k.factorial : ℝ)) B S :=
  fun h ↦ not_hasBorelSum_factorial B S h.hasBorelSum

/-- Negative non-tautology witness for `HasBorelSum`: the super-Gevrey series
$a_k = (k!)^2$ has zero radius of convergence for its Borel transform and therefore is not
Borel-summable for any $B$ and $S$. -/
theorem not_hasBorelSum_factorial_sq (B : ℝ → ℝ) (S : ℝ) :
    ¬ HasBorelSum (fun k : ℕ ↦ ((k.factorial : ℝ) ^ 2)) B S := by
  rintro ⟨⟨ρ, hρ, hs⟩, -, -, -⟩
  have hsumm : Summable (fun k : ℕ ↦ (k.factorial : ℝ) * (ρ / 2) ^ k) := by
    refine (hs (ρ / 2) (by rw [abs_of_pos (half_pos hρ)]; linarith)).summable.congr fun k ↦ ?_
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    dsimp only
    rw [smul_eq_mul, sq]; field_simp [hfac]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hsumm.tendsto_atTop_zero (1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (Real.summable_pow_div_factorial (ρ / 2)⁻¹).tendsto_atTop_zero (1 / 2) (by norm_num)
  let k := max N₁ N₂
  have hk1 : (k.factorial : ℝ) * (ρ / 2) ^ k < 1 / 2 := by
    have h1 := hN₁ k (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (Nat.cast_pos.mpr k.factorial_pos)
      (pow_pos (half_pos hρ) k))] at h1
    exact h1
  have hk2 : ((ρ / 2)⁻¹) ^ k / (k.factorial : ℝ) < 1 / 2 := by
    have h2 := hN₂ k (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (pow_pos (inv_pos.mpr (half_pos hρ)) k)
      (Nat.cast_pos.mpr k.factorial_pos))] at h2
    exact h2
  have hprod : ((k.factorial : ℝ) * (ρ / 2) ^ k) * (((ρ / 2)⁻¹) ^ k / (k.factorial : ℝ)) = 1 := by
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hρ2 : ρ / 2 ≠ 0 := (half_pos hρ).ne'
    rw [inv_pow]; field_simp [hfac, hρ2]
  have ha0 : 0 ≤ (k.factorial : ℝ) * (ρ / 2) ^ k := by positivity
  have hb0 : 0 ≤ ((ρ / 2)⁻¹) ^ k / (k.factorial : ℝ) := by positivity
  nlinarith

/-- Negative non-tautology witness for `HasAbsBorelSum`: `a_k = (k!)^2` is not absolutely
Borel-summable. -/
theorem not_hasAbsBorelSum_factorial_sq (B : ℝ → ℝ) (S : ℝ) :
    ¬ HasAbsBorelSum (fun k : ℕ ↦ ((k.factorial : ℝ) ^ 2)) B S :=
  fun h ↦ not_hasBorelSum_factorial_sq B S h.hasBorelSum

/-- Existential non-tautology witness on $\mathbb{R}$: there exists a real series admitting no
Borel sum. -/
theorem exists_not_hasBorelSum : ∃ a : ℕ → ℝ, ∀ B S, ¬ HasBorelSum a B S :=
  ⟨fun k ↦ ((k.factorial : ℝ) ^ 2), not_hasBorelSum_factorial_sq⟩

end ClassicalBorelSum

end Asymptotics
