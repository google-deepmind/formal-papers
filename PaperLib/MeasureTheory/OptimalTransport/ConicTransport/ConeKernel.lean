module

public import PaperLib.MeasureTheory.OptimalTransport.WassersteinFisherRao.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cone Attenuation Kernels and Generalized Metric Cones

Develops general cone attenuation kernels $\Omega : \mathbb{R} \to [0, 1]$ and quotient-free metric
cones $\mathcal{C}_\delta[X]$ over pseudometric and metric spaces $(X, d_X)$:

1. **Cone attenuation kernels (`MeasureTheory.IsConeKernel`)**:
   nonnegative kernels $\Omega : \mathbb{R} \to \mathbb{R}$ equal to $1$ on $(-\infty, 0]$, strictly
   below $1$ on $(0, \infty)$, and submultiplicative on $[0, \infty)$. Every cone kernel is
   automatically antitone and Borel measurable on $\mathbb{R}$. Canonical instances include the
   Wasserstein–Fisher–Rao truncated cosine kernel `MeasureTheory.truncCosKernel` and the Gaussian
    Hellinger kernel `MeasureTheory.gaussianConeKernel` (along with its $\sqrt{2}$-rescaled variant
    `MeasureTheory.scaledGaussianConeKernel`), together with global quadratic lower bounds and
    local/global quartic upper bounds.
2. **Quotient-free generalized metric cones (`MeasureTheory.GenMetricCone`)**:
   the carrier $\{o\} \sqcup (X \times (0, \infty))$ equipped with the rescaled cone distance
   `MeasureTheory.genConeDist` of parameter $\delta > 0$, exact dilation and same-fiber identities,
   and the metric predicate `MeasureTheory.IsMetricConeKernel`, closed under positive argument
   rescaling (`MeasureTheory.IsMetricConeKernel.comp_div`) and verified unconditionally for
   `truncCosKernel` (via `MeasureTheory.wfrConeDist_triangle`), `gaussianConeKernel` (via the
   explicit $\ell^2(\mathbb{N})$ Hermite feature map), and `scaledGaussianConeKernel`.

## Main declarations

- `MeasureTheory.IsConeKernel`, `MeasureTheory.IsConeKernel.antitone`,
  `MeasureTheory.IsConeKernel.measurable`, `MeasureTheory.IsConeKernel.eq_one_iff`,
  `MeasureTheory.IsConeKernel.comp_div`.
- `MeasureTheory.truncCosKernel`, `MeasureTheory.gaussianConeKernel`,
  `MeasureTheory.scaledGaussianConeKernel`, `MeasureTheory.isConeKernel_truncCos`,
  `MeasureTheory.isConeKernel_gaussianConeKernel`,
  `MeasureTheory.isConeKernel_scaledGaussianConeKernel`,
  `MeasureTheory.continuousOn_truncCosKernel`, `MeasureTheory.continuousOn_gaussianConeKernel`,
  `MeasureTheory.continuousOn_scaledGaussianConeKernel`.
- `MeasureTheory.GenMetricCone`, `MeasureTheory.genConeDist`, `MeasureTheory.genConeDist_smul_sq`,
  `MeasureTheory.genConeDist_same_fiber`, `MeasureTheory.genConeDist_comp_div`.
- `MeasureTheory.IsMetricConeKernel`, `MeasureTheory.IsMetricConeKernel.comp_div`,
  `MeasureTheory.isMetricConeKernel_comp_div`, `MeasureTheory.isMetricConeKernel_truncCos`,
  `MeasureTheory.isMetricConeKernel_gaussianConeKernel`,
  `MeasureTheory.isMetricConeKernel_scaledGaussianConeKernel`.

## References

* Mary Chriselda Antony Oliver, Emmanuel Hartman, Tom Needham, *Conic Formulations of Transport
  Metrics for Unbalanced Measure Networks and Hypernetworks*, arXiv:2508.10888 (2026) (source
  licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Cone Attenuation Kernels -/

section ConeKernel

/-- A **cone attenuation kernel** $\Omega : \mathbb{R} \to [0, 1]$: equal to $1$ on $(-\infty, 0]$,
strictly less than $1$ on $(0, \infty)$, and submultiplicative
$\Omega(a + b) \le \Omega(a)\Omega(b)$ for all $a, b \ge 0$. -/
structure IsConeKernel (Ω : ℝ → ℝ) : Prop where
  /-- Nonnegativity of `Ω`. -/
  nonneg : ∀ z, 0 ≤ Ω z
  /-- Upper bound `Ω z ≤ 1`. -/
  le_one : ∀ z, Ω z ≤ 1
  /-- Normalization `Ω z = 1` for `z ≤ 0`. -/
  zero_eq : ∀ z ≤ 0, Ω z = 1
  /-- Strict decay `Ω z < 1` for `0 < z`. -/
  lt_one_of_pos : ∀ {z}, 0 < z → Ω z < 1
  /-- Submultiplicativity on `[0, ∞)`. -/
  submultiplicative : ∀ {a b}, 0 ≤ a → 0 ≤ b → Ω (a + b) ≤ Ω a * Ω b

namespace IsConeKernel

variable {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)

include hΩ

/-- At `0`, every cone kernel equals `1`. -/
theorem apply_zero : Ω 0 = 1 :=
  hΩ.zero_eq 0 le_rfl

/-- Submultiplicativity automatically implies `Ω` is antitone on all of `ℝ`. -/
theorem antitone : Antitone Ω := by
  intro x y hxy
  rcases le_or_gt y 0 with hy0 | hypos
  · rw [hΩ.zero_eq x (hxy.trans hy0), hΩ.zero_eq y hy0]
  · rcases le_or_gt x 0 with hx0 | hxpos
    · rw [hΩ.zero_eq x hx0]
      exact hΩ.le_one y
    · have hdiff : 0 ≤ y - x := sub_nonneg.mpr hxy
      calc Ω y = Ω (x + (y - x)) := by ring_nf
        _ ≤ Ω x * Ω (y - x) := hΩ.submultiplicative hxpos.le hdiff
        _ ≤ Ω x * 1 := mul_le_mul_of_nonneg_left (hΩ.le_one _) (hΩ.nonneg x)
        _ = Ω x := mul_one _

/-- Every cone kernel is Borel measurable on `ℝ`. -/
theorem measurable : Measurable Ω :=
  hΩ.antitone.measurable

/-- A cone kernel equals `1` at `z` if and only if `z ≤ 0`. -/
theorem eq_one_iff {z : ℝ} : Ω z = 1 ↔ z ≤ 0 := by
  constructor
  · intro hz
    by_contra! hpos
    exact (hΩ.lt_one_of_pos hpos).ne hz
  · exact hΩ.zero_eq z

/-- For nonnegative `r, s` and any `z`, `0 ≤ r ^ 2 + s ^ 2 - 2 * r * s * Ω z`. -/
theorem coneQuad_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (z : ℝ) :
    0 ≤ r ^ 2 + s ^ 2 - 2 * r * s * Ω z := by
  have hle := hΩ.le_one z
  have hmul : 0 ≤ 2 * r * s := by positivity
  nlinarith [sq_nonneg (r - s)]

/-- For `r, s ≥ 0` and `z : ℝ`, `r ^ 2 + s ^ 2 - 2 * r * s * Ω z = 0` iff `r = s` and
either `r = 0` or `z ≤ 0`. -/
theorem coneQuad_eq_zero_iff {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (z : ℝ) :
    r ^ 2 + s ^ 2 - 2 * r * s * Ω z = 0 ↔ r = s ∧ (r = 0 ∨ z ≤ 0) := by
  constructor
  · intro h
    have hle := hΩ.le_one z
    have hmul : 0 ≤ 2 * r * s := by positivity
    have hsq : (r - s) ^ 2 ≤ 0 := by nlinarith
    have hrs : r = s := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    subst hrs
    refine ⟨rfl, ?_⟩
    rcases hr.eq_or_lt with rfl | hrpos
    · exact Or.inl rfl
    · refine Or.inr ((hΩ.eq_one_iff).mp ?_)
      have hfac : 2 * r ^ 2 * (1 - Ω z) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact False.elim (by nlinarith [sq_pos_of_pos hrpos])
      · exact (sub_eq_zero.mp h1).symm
  · rintro ⟨rfl, rfl | hz⟩
    · simp
    · rw [hΩ.zero_eq z hz]
      ring

/-- Positive argument rescaling preserves cone attenuation kernels: if `Ω` is a cone kernel and
`0 < c`, then `z ↦ Ω (z / c)` is also a cone kernel. -/
theorem comp_div {c : ℝ} (hc : 0 < c) : IsConeKernel (fun z ↦ Ω (z / c)) where
  nonneg z := hΩ.nonneg (z / c)
  le_one z := hΩ.le_one (z / c)
  zero_eq z hz := hΩ.zero_eq (z / c) (div_nonpos_of_nonpos_of_nonneg hz hc.le)
  lt_one_of_pos {_z} hz := hΩ.lt_one_of_pos (div_pos hz hc)
  submultiplicative {a b} ha hb := by
    rw [add_div]
    exact hΩ.submultiplicative (div_nonneg ha hc.le) (div_nonneg hb hc.le)

end IsConeKernel

/-- The truncated cosine cone kernel $\Omega_{\mathrm{HK}}(z) = \cos(\min(\max(z, 0), \pi/2))$
associated with the Wasserstein–Fisher–Rao / Hellinger–Kantorovich metric. -/
def truncCosKernel (z : ℝ) : ℝ :=
  Real.cos (min (max z 0) (Real.pi / 2))

/-- Definitional unfolding of `MeasureTheory.truncCosKernel`. -/
theorem truncCosKernel_def (z : ℝ) :
    truncCosKernel z = Real.cos (min (max z 0) (Real.pi / 2)) :=
  rfl

/-- `MeasureTheory.truncCosKernel` is continuous on `ℝ`. -/
theorem continuous_truncCosKernel : Continuous truncCosKernel :=
  Real.continuous_cos.comp ((continuous_id.max continuous_const).min continuous_const)

/-- `MeasureTheory.truncCosKernel` is continuous on `[0, ∞)`. -/
theorem continuousOn_truncCosKernel : ContinuousOn truncCosKernel (Ici 0) :=
  continuous_truncCosKernel.continuousOn

private lemma truncCosKernel_eq_cos_of_nonneg_le {z : ℝ} (hz0 : 0 ≤ z) (hzpi : z ≤ Real.pi / 2) :
    truncCosKernel z = Real.cos z := by
  rw [truncCosKernel_def, max_eq_left hz0, min_eq_left hzpi]

private lemma truncCosKernel_eq_zero_of_pi_div_two_le {z : ℝ} (hz : Real.pi / 2 ≤ z) :
    truncCosKernel z = 0 := by
  rw [truncCosKernel_def, max_eq_left (Real.pi_div_two_pos.le.trans hz), min_eq_right hz,
    Real.cos_pi_div_two]

/-- `MeasureTheory.truncCosKernel` is a cone attenuation kernel. -/
theorem isConeKernel_truncCos : IsConeKernel truncCosKernel where
  nonneg z := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, le_min (le_max_right z 0) Real.pi_div_two_pos.le],
     min_le_right _ _⟩
  le_one z := Real.cos_le_one _
  zero_eq z hz := by
    rw [truncCosKernel_def, max_eq_right hz, min_eq_left Real.pi_div_two_pos.le, Real.cos_zero]
  lt_one_of_pos {z} hz := by
    rw [truncCosKernel_def]
    have hpos : 0 < min (max z 0) (Real.pi / 2) := lt_min (lt_max_of_lt_left hz) Real.pi_div_two_pos
    have hle : min (max z 0) (Real.pi / 2) ≤ Real.pi :=
      (min_le_right _ _).trans (half_le_self Real.pi_pos.le)
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle⟩ hpos |>.trans_eq
      Real.cos_zero
  submultiplicative {a b} ha hb := by
    rcases le_or_gt (Real.pi / 2) a with ha_pi | ha_lt
    · have hab : Real.pi / 2 ≤ a + b := by linarith
      rw [truncCosKernel_eq_zero_of_pi_div_two_le hab,
        truncCosKernel_eq_zero_of_pi_div_two_le ha_pi, zero_mul]
    rcases le_or_gt (Real.pi / 2) b with hb_pi | hb_lt
    · have hab : Real.pi / 2 ≤ a + b := by linarith
      rw [truncCosKernel_eq_zero_of_pi_div_two_le hab,
        truncCosKernel_eq_zero_of_pi_div_two_le hb_pi, mul_zero]
    rcases le_or_gt (Real.pi / 2) (a + b) with hab_pi | hab_lt
    · rw [truncCosKernel_eq_zero_of_pi_div_two_le hab_pi,
        truncCosKernel_eq_cos_of_nonneg_le ha ha_lt.le,
        truncCosKernel_eq_cos_of_nonneg_le hb hb_lt.le]
      exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha_lt.le⟩)
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb_lt.le⟩)
    · rw [truncCosKernel_eq_cos_of_nonneg_le (add_nonneg ha hb) hab_lt.le,
        truncCosKernel_eq_cos_of_nonneg_le ha ha_lt.le,
        truncCosKernel_eq_cos_of_nonneg_le hb hb_lt.le, Real.cos_add]
      have hsin : 0 ≤ Real.sin a * Real.sin b :=
        mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]))
          (Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith [Real.pi_pos]))
      linarith

/-- Global quadratic lower bound `1 - z ^ 2 / 2 ≤ truncCosKernel z` for all `z ≥ 0`. -/
theorem one_sub_sq_div_two_le_truncCosKernel {z : ℝ} (hz : 0 ≤ z) :
    1 - z ^ 2 / 2 ≤ truncCosKernel z := by
  set θ := min z (Real.pi / 2)
  have hθ0 : 0 ≤ θ := le_min hz Real.pi_div_two_pos.le
  have hθle : θ ≤ z := min_le_left _ _
  have hcos : truncCosKernel z = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    rw [truncCosKernel_def, max_eq_left hz]
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have hs := Real.sin_le (by positivity : 0 ≤ θ / 2)
    have hnn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        ((div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans
          (by linarith [Real.pi_pos]))
    nlinarith
  have hsq : θ ^ 2 ≤ z ^ 2 := by nlinarith
  rw [hcos]
  linarith

/-- Local Taylor quartic upper bound `truncCosKernel z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24` on
`0 ≤ z ≤ π / 2`. -/
theorem truncCosKernel_le_one_sub_sq_add_quartic {z : ℝ} (hz : 0 ≤ z) (hzpi : z ≤ Real.pi / 2) :
    truncCosKernel z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 := by
  rw [truncCosKernel_eq_cos_of_nonneg_le hz hzpi]
  have hcos : Real.cos z = 1 - 2 * Real.sin (z / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (z / 2)
    rw [show 2 * (z / 2) = z by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (z / 2)]
  rw [hcos]
  rcases hz.eq_or_lt with rfl | hzpos
  · norm_num
  · have hsin_gt := Real.sin_gt_sub_cube (by positivity : 0 < z / 2)
    have hzpi' : z / 2 < 1 := by linarith [Real.pi_lt_d2]
    have hsub_nn : 0 ≤ z / 2 - (z / 2) ^ 3 / 6 := by
      have : (z / 2) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hsq : (z / 2 - (z / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (z / 2) ^ 2 := by nlinarith
    have hexp : 1 - 2 * (z / 2 - (z / 2) ^ 3 / 6) ^ 2 =
        1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 1152 := by ring
    have h6 : 0 ≤ z ^ 6 / 1152 := by positivity
    linarith

/-- Global quartic upper bound `truncCosKernel z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 8` for all `z ≥ 0`. -/
theorem truncCosKernel_le_one_sub_sq_add_oct_quartic {z : ℝ} (hz : 0 ≤ z) :
    truncCosKernel z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 8 := by
  rcases le_or_gt z (Real.pi / 2) with hzpi | hzgt
  · have h4 : 0 ≤ z ^ 4 := pow_nonneg hz 4
    linarith [truncCosKernel_le_one_sub_sq_add_quartic hz hzpi]
  · rw [truncCosKernel_eq_zero_of_pi_div_two_le hzgt.le]
    have h1 : 0 ≤ 3 * (z ^ 2 - 2) ^ 2 + 12 := by positivity
    linarith [show 3 * (z ^ 2 - 2) ^ 2 + 12 = 24 * (1 - z ^ 2 / 2 + z ^ 4 / 8) by ring]

/-- The Gaussian Hellinger cone kernel $\Omega_{\mathrm{GH}}(z) = \exp(-\max(z, 0)^2)$. -/
def gaussianConeKernel (z : ℝ) : ℝ :=
  Real.exp (-(max z 0) ^ 2)

/-- Definitional unfolding of `MeasureTheory.gaussianConeKernel`. -/
theorem gaussianConeKernel_def (z : ℝ) :
    gaussianConeKernel z = Real.exp (-(max z 0) ^ 2) :=
  rfl

/-- `MeasureTheory.gaussianConeKernel` is continuous on `ℝ`. -/
theorem continuous_gaussianConeKernel : Continuous gaussianConeKernel :=
  Real.continuous_exp.comp ((continuous_id.max continuous_const).pow 2).neg

/-- `MeasureTheory.gaussianConeKernel` is continuous on `[0, ∞)`. -/
theorem continuousOn_gaussianConeKernel : ContinuousOn gaussianConeKernel (Ici 0) :=
  continuous_gaussianConeKernel.continuousOn

/-- `MeasureTheory.gaussianConeKernel` is a cone attenuation kernel. -/
theorem isConeKernel_gaussianConeKernel : IsConeKernel gaussianConeKernel where
  nonneg z := (Real.exp_pos _).le
  le_one z := by
    rw [gaussianConeKernel_def, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (sq_nonneg _)
  zero_eq z hz := by
    rw [gaussianConeKernel_def, max_eq_right hz]
    simp
  lt_one_of_pos {z} hz := by
    rw [gaussianConeKernel_def, max_eq_left hz.le, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (sq_pos_of_pos hz)
  submultiplicative {a b} ha hb := by
    rw [gaussianConeKernel_def, gaussianConeKernel_def, gaussianConeKernel_def,
      max_eq_left (add_nonneg ha hb), max_eq_left ha, max_eq_left hb, ← Real.exp_add,
      Real.exp_le_exp]
    nlinarith [mul_nonneg ha hb]

/-- Global quadratic lower bound `1 - z ^ 2 ≤ gaussianConeKernel z` for all `z : ℝ`. -/
theorem one_sub_sq_le_gaussianConeKernel (z : ℝ) :
    1 - z ^ 2 ≤ gaussianConeKernel z := by
  rw [gaussianConeKernel_def]
  have h1 := Real.add_one_le_exp (-(max z 0) ^ 2)
  have hsq : (max z 0) ^ 2 ≤ z ^ 2 := by
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz]; norm_num; exact sq_nonneg z
    · rw [max_eq_left hz]
  linarith

/-- Global quartic upper bound `gaussianConeKernel z ≤ 1 - z ^ 2 + z ^ 4 / 2` for all `z ≥ 0`. -/
theorem gaussianConeKernel_le_one_sub_sq_add_quartic {z : ℝ} (hz : 0 ≤ z) :
    gaussianConeKernel z ≤ 1 - z ^ 2 + z ^ 4 / 2 := by
  rw [gaussianConeKernel_def, max_eq_left hz]
  set x := z ^ 2
  have hx : 0 ≤ x := sq_nonneg z
  have hsum : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at h
    linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hpoly : 1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by
    have : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) = 1 + x ^ 4 / 4 := by ring
    linarith [show 0 ≤ x ^ 4 / 4 by positivity]
  have hexp_neg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have h1 : (Real.exp x)⁻¹ ≤ (1 + x + x ^ 2 / 2)⁻¹ :=
    inv_anti₀ (by positivity) hsum
  have h2 : (1 + x + x ^ 2 / 2)⁻¹ ≤ 1 - x + x ^ 2 / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    exact hpoly
  calc Real.exp (-z ^ 2) = (Real.exp x)⁻¹ := by simp [x, hexp_neg]
    _ ≤ 1 - x + x ^ 2 / 2 := h1.trans h2
    _ = 1 - z ^ 2 + z ^ 4 / 2 := by dsimp [x]; ring

/-- The scaled Gaussian cone kernel $\Omega_{\mathrm{SG}}(z) = \Omega_{\mathrm{GH}}(z / \sqrt{2})
= \exp(-\max(z, 0)^2 / 2)$. -/
def scaledGaussianConeKernel (z : ℝ) : ℝ :=
  gaussianConeKernel (z / Real.sqrt 2)

/-- Definitional unfolding of `MeasureTheory.scaledGaussianConeKernel`. -/
theorem scaledGaussianConeKernel_def (z : ℝ) :
    scaledGaussianConeKernel z = gaussianConeKernel (z / Real.sqrt 2) :=
  rfl

/-- Explicit exponential formula `scaledGaussianConeKernel z = exp(-max(z, 0)^2 / 2)`. -/
theorem scaledGaussianConeKernel_eq_exp (z : ℝ) :
    scaledGaussianConeKernel z = Real.exp (-(max z 0) ^ 2 / 2) := by
  rw [scaledGaussianConeKernel_def, gaussianConeKernel_def]
  congr 1
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hmax : max (z / Real.sqrt 2) 0 = max z 0 / Real.sqrt 2 := by
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hz h2.le), max_eq_right hz, zero_div]
    · rw [max_eq_left (div_nonneg hz h2.le), max_eq_left hz]
  rw [hmax, div_pow, Real.sq_sqrt zero_le_two, neg_div]

/-- `MeasureTheory.scaledGaussianConeKernel` is continuous on `ℝ`. -/
theorem continuous_scaledGaussianConeKernel : Continuous scaledGaussianConeKernel :=
  continuous_gaussianConeKernel.comp (continuous_id.div_const (Real.sqrt 2))

/-- `MeasureTheory.scaledGaussianConeKernel` is continuous on `[0, ∞)`. -/
theorem continuousOn_scaledGaussianConeKernel :
    ContinuousOn scaledGaussianConeKernel (Ici 0) :=
  continuous_scaledGaussianConeKernel.continuousOn

/-- `MeasureTheory.scaledGaussianConeKernel` is a cone attenuation kernel. -/
theorem isConeKernel_scaledGaussianConeKernel : IsConeKernel scaledGaussianConeKernel :=
  isConeKernel_gaussianConeKernel.comp_div (Real.sqrt_pos.2 zero_lt_two)

end ConeKernel

/-! ### 2. Generalized Metric Cones -/

/-- Quotient-free generalized cone over `X` with vertex `vertex` and positive-radius rays
`ray dir rad hpos`. -/
inductive GenMetricCone (X : Type*) : Type _
  /-- Distinguished cone vertex at radius `0`. -/
  | vertex : GenMetricCone X
  /-- Positive-radius cone ray over base point `dir` at radius `rad > 0`. -/
  | ray (dir : X) (rad : ℝ) (hpos : 0 < rad) : GenMetricCone X

namespace GenMetricCone

variable {X : Type*}

/-- Injectivity of `GenMetricCone.ray`. -/
lemma ray_inj {x y : X} {r s : ℝ} {hr : 0 < r} {hs : 0 < s} :
    ray x r hr = ray y s hs ↔ x = y ∧ r = s := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `GenMetricCone.vertex` is distinct from `GenMetricCone.ray`. -/
@[simp]
lemma vertex_ne_ray (x : X) (r : ℝ) (hr : 0 < r) :
    (vertex : GenMetricCone X) ≠ ray x r hr := by
  intro h; cases h

/-- `GenMetricCone.ray` is distinct from `GenMetricCone.vertex`. -/
@[simp]
lemma ray_ne_vertex (x : X) (r : ℝ) (hr : 0 < r) :
    ray x r hr ≠ (vertex : GenMetricCone X) :=
  (vertex_ne_ray x r hr).symm

/-- `GenMetricCone X` is inhabited by `vertex`. -/
instance instNonempty : Nonempty (GenMetricCone X) := ⟨vertex⟩

/-- Radial coordinate on `GenMetricCone X` (`0` at `vertex`, `r` at `ray x r hr`). -/
def rad : GenMetricCone X → ℝ
  | vertex => 0
  | ray _ r _ => r

@[simp, grind =]
lemma rad_vertex : (vertex : GenMetricCone X).rad = 0 := rfl

@[simp, grind =]
lemma rad_ray (x : X) (r : ℝ) (hr : 0 < r) : (ray x r hr).rad = r := rfl

/-- Nonnegativity of `GenMetricCone.rad`. -/
lemma rad_nonneg (p : GenMetricCone X) : 0 ≤ p.rad := by
  cases p with
  | vertex => exact le_rfl
  | ray _ r hr => exact hr.le

@[simp, grind =]
lemma rad_eq_zero_iff {p : GenMetricCone X} : p.rad = 0 ↔ p = vertex := by
  cases p with
  | vertex => simp
  | ray _ r hr => simp [hr.ne']

/-- Lift `(x, r) : X × ℝ` into `GenMetricCone X`, sending `r ≤ 0` to `vertex`. -/
def mkPoint (x : X) (r : ℝ) : GenMetricCone X :=
  if h : 0 < r then ray x r h else vertex

/-- Definitional unfolding of `GenMetricCone.mkPoint`. -/
theorem mkPoint_def (x : X) (r : ℝ) :
    mkPoint x r = if h : 0 < r then ray x r h else vertex :=
  rfl

@[simp, grind =]
lemma mkPoint_zero (x : X) : mkPoint x 0 = vertex := by
  simp [mkPoint_def]

@[simp, grind =]
lemma rad_mkPoint {x : X} {r : ℝ} (hr : 0 ≤ r) : (mkPoint x r).rad = r := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · simp [mkPoint_def, hpos]

end GenMetricCone

/-- Generalized cone distance of scale `δ` and attenuation kernel `Ω` on `GenMetricCone X`:
`d([x, r], [y, s]) = 2 * δ * √(r^2 + s^2 - 2 r s Ω(dist x y / (2 * δ)))`. -/
def genConeDist {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (Ω : ℝ → ℝ) :
    GenMetricCone X → GenMetricCone X → ℝ
  | .vertex, .vertex => 0
  | .vertex, .ray _ s _ => 2 * δ * s
  | .ray _ r _, .vertex => 2 * δ * r
  | .ray x r _, .ray y s _ =>
      2 * δ * Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Ω (dist x y / (2 * δ)))

section GenConeDistProps

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {Ω : ℝ → ℝ}

@[simp]
theorem genConeDist_vertex_self : genConeDist δ Ω (.vertex : GenMetricCone X) .vertex = 0 :=
  rfl

@[simp]
theorem genConeDist_vertex_ray (y : X) (s : ℝ) (hs : 0 < s) :
    genConeDist δ Ω .vertex (.ray y s hs) = 2 * δ * s :=
  rfl

@[simp]
theorem genConeDist_ray_vertex (x : X) (r : ℝ) (hr : 0 < r) :
    genConeDist δ Ω (.ray x r hr) .vertex = 2 * δ * r :=
  rfl

/-- Formula for `genConeDist` between two positive-radius rays. -/
theorem genConeDist_ray_ray (x y : X) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    genConeDist δ Ω (.ray x r hr) (.ray y s hs) =
      2 * δ * Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Ω (dist x y / (2 * δ))) :=
  rfl

/-- Squared cone distance formula for arbitrary nonnegative radii `r, s ≥ 0`. -/
theorem genConeDist_mkPoint_sq (hΩ : IsConeKernel Ω) (δ : ℝ) (x y : X)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    genConeDist δ Ω (GenMetricCone.mkPoint x r) (GenMetricCone.mkPoint y s) ^ 2 =
      4 * δ ^ 2 * (r ^ 2 + s ^ 2 - 2 * r * s * Ω (dist x y / (2 * δ))) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · rcases hs.eq_or_lt with rfl | hspos
    · simp
    · simp only [GenMetricCone.mkPoint_def, lt_irrefl, ↓reduceDIte, hspos,
        genConeDist_vertex_ray, mul_pow]
      ring
  · rcases hs.eq_or_lt with rfl | hspos
    · simp only [GenMetricCone.mkPoint_def, lt_irrefl, ↓reduceDIte, hrpos,
        genConeDist_ray_vertex, mul_pow]
      ring
    · simp only [GenMetricCone.mkPoint_def, hrpos, hspos, ↓reduceDIte, genConeDist_ray_ray]
      rw [mul_pow, Real.sq_sqrt (hΩ.coneQuad_nonneg hrpos.le hspos.le _)]
      ring

/-- Nonnegativity of `genConeDist` for `0 ≤ δ`. -/
theorem genConeDist_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (p q : GenMetricCone X) :
    0 ≤ genConeDist δ Ω p q := by
  cases p with
  | vertex =>
    cases q with
    | vertex => exact le_rfl
    | ray _ s hs => exact mul_nonneg (by positivity) hs.le
  | ray _ r hr =>
    cases q with
    | vertex => exact mul_nonneg (by positivity) hr.le
    | ray _ _ _ => exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- Symmetry of `genConeDist`. -/
theorem genConeDist_comm (p q : GenMetricCone X) :
    genConeDist δ Ω p q = genConeDist δ Ω q p := by
  cases p with
  | vertex => cases q <;> rfl
  | ray x r hr =>
    cases q with
    | vertex => rfl
    | ray y s hs =>
      simp only [genConeDist_ray_ray, dist_comm x y, add_comm (r ^ 2)]
      ring_nf

/-- Diagonal vanishing of `genConeDist`. -/
@[simp]
theorem genConeDist_self (hΩ : IsConeKernel Ω) (p : GenMetricCone X) :
    genConeDist δ Ω p p = 0 := by
  cases p with
  | vertex => rfl
  | ray x r hr =>
    rw [genConeDist_ray_ray, dist_self, zero_div, hΩ.apply_zero,
      show r ^ 2 + r ^ 2 - 2 * r * r * 1 = 0 by ring, Real.sqrt_zero, mul_zero]

/-- Exact radial-dilation identity on `GenMetricCone X` (with the `4 * δ ^ 2` scale factor):
$d([x, t t'], [y, s s'])^2 = t' s' d([x, t], [y, s])^2 +
4\delta^2((t'^2 - t' s')t^2 + (s'^2 - t' s')s^2)$. -/
theorem genConeDist_smul_sq (hΩ : IsConeKernel Ω) (δ : ℝ) (x y : X)
    {t t' s s' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    genConeDist δ Ω (GenMetricCone.mkPoint x (t * t')) (GenMetricCone.mkPoint y (s * s')) ^ 2 =
      t' * s' * genConeDist δ Ω (GenMetricCone.mkPoint x t) (GenMetricCone.mkPoint y s) ^ 2 +
        4 * δ ^ 2 * ((t' ^ 2 - t' * s') * t ^ 2 + (s' ^ 2 - t' * s') * s ^ 2) := by
  rw [genConeDist_mkPoint_sq hΩ δ x y (mul_nonneg ht ht') (mul_nonneg hs hs'),
    genConeDist_mkPoint_sq hΩ δ x y ht hs]
  ring

/-- Homogeneous radial scaling of `genConeDist`. -/
theorem genConeDist_mul_right (hΩ : IsConeKernel Ω) {δ : ℝ} (hδ : 0 ≤ δ) (x y : X)
    {t s r : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    genConeDist δ Ω (GenMetricCone.mkPoint x (t * r)) (GenMetricCone.mkPoint y (s * r)) =
      r * genConeDist δ Ω (GenMetricCone.mkPoint x t) (GenMetricCone.mkPoint y s) := by
  have h1 : 0 ≤ genConeDist δ Ω (GenMetricCone.mkPoint x (t * r))
      (GenMetricCone.mkPoint y (s * r)) := genConeDist_nonneg hδ _ _
  have h2 : 0 ≤ r * genConeDist δ Ω (GenMetricCone.mkPoint x t) (GenMetricCone.mkPoint y s) :=
    mul_nonneg hr (genConeDist_nonneg hδ _ _)
  rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2, mul_pow, genConeDist_smul_sq hΩ δ x y ht hr hs hr]
  congr 1
  ring

/-- Same-fiber radial distance identity: `d([x, t'], [x, s']) = 2 * δ * |t' - s'|`. -/
theorem genConeDist_same_fiber (hΩ : IsConeKernel Ω) {δ : ℝ} (hδ : 0 ≤ δ) (x : X)
    {t' s' : ℝ} (ht' : 0 ≤ t') (hs' : 0 ≤ s') :
    genConeDist δ Ω (GenMetricCone.mkPoint x t') (GenMetricCone.mkPoint x s') =
      2 * δ * |t' - s'| := by
  have h1 : 0 ≤ genConeDist δ Ω (GenMetricCone.mkPoint x t') (GenMetricCone.mkPoint x s') :=
    genConeDist_nonneg hδ _ _
  have h2 : 0 ≤ 2 * δ * |t' - s'| := mul_nonneg (by positivity) (abs_nonneg _)
  rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2,
    genConeDist_mkPoint_sq hΩ δ x x ht' hs', dist_self, zero_div, hΩ.apply_zero]
  congr 1
  rw [mul_pow, sq_abs]
  ring

/-- Argument rescaling of `genConeDist`: dividing the kernel argument by `c ≠ 0` rescales the
cone distance with parameter `c * δ` by `1 / c`. -/
theorem genConeDist_comp_div (δ : ℝ) (Ω : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0)
    (p q : GenMetricCone X) :
    genConeDist δ (fun z ↦ Ω (z / c)) p q = (1 / c) * genConeDist (c * δ) Ω p q := by
  cases p with
  | vertex =>
    cases q with
    | vertex => simp
    | ray y s hs =>
      simp only [genConeDist_vertex_ray]
      field_simp [hc]
  | ray x r hr =>
    cases q with
    | vertex =>
      simp only [genConeDist_ray_vertex]
      field_simp [hc]
    | ray y s hs =>
      simp only [genConeDist_ray_ray, div_div, show 2 * δ * c = 2 * (c * δ) by ring]
      field_simp [hc]

end GenConeDistProps

/-! ### 3. Cone Metric Predicate and Canonical Instances -/

/-- A pair `(δ, Ω)` is a **metric cone kernel** if `IsConeKernel Ω`, `0 < δ`, and `genConeDist δ Ω`
satisfies the triangle inequality on `GenMetricCone ℝ`. Because `Ω` is antitone, this automatically
implies the triangle inequality on `GenMetricCone X` for every pseudometric space `X`. -/
structure IsMetricConeKernel (δ : ℝ) (Ω : ℝ → ℝ) : Prop where
  /-- Positive cone scale parameter `δ`. -/
  delta_pos : 0 < δ
  /-- Underlying cone attenuation kernel axioms. -/
  isConeKernel : IsConeKernel Ω
  /-- Triangle inequality on `GenMetricCone ℝ`. -/
  triangle_real : ∀ p q r : GenMetricCone ℝ,
    genConeDist δ Ω p r ≤ genConeDist δ Ω p q + genConeDist δ Ω q r

/-- Triangle inequality on `GenMetricCone X` for any pseudometric space `X` whenever
`IsMetricConeKernel δ Ω` holds. -/
theorem IsMetricConeKernel.triangle {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {Ω : ℝ → ℝ}
    (h : IsMetricConeKernel δ Ω) (p q r : GenMetricCone X) :
    genConeDist δ Ω p r ≤ genConeDist δ Ω p q + genConeDist δ Ω q r := by
  have hδ : 0 ≤ δ := h.delta_pos.le
  cases p with
  | vertex =>
    cases q with
    | vertex => simp
    | ray y s hs =>
      cases r with
      | vertex =>
        simp only [genConeDist_vertex_self, genConeDist_vertex_ray, genConeDist_ray_vertex]
        positivity
      | ray z t ht =>
        have htri := h.triangle_real .vertex (.ray (0 : ℝ) s hs) (.ray (dist y z) t ht)
        have hd : dist (0 : ℝ) (dist y z) = dist y z := by
          rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
        simpa [genConeDist, hd] using htri
  | ray x u hu =>
    cases q with
    | vertex =>
      cases r with
      | vertex => simp
      | ray z t ht =>
        rw [genConeDist_ray_vertex, genConeDist_vertex_ray, genConeDist_ray_ray]
        have hle : u ^ 2 + t ^ 2 - 2 * u * t * Ω (dist x z / (2 * δ)) ≤ (u + t) ^ 2 := by
          have := h.isConeKernel.nonneg (dist x z / (2 * δ))
          have hmul : 0 ≤ 2 * u * t := by positivity
          nlinarith
        calc 2 * δ * Real.sqrt (u ^ 2 + t ^ 2 - 2 * u * t * Ω (dist x z / (2 * δ)))
            ≤ 2 * δ * Real.sqrt ((u + t) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by positivity)
          _ = 2 * δ * u + 2 * δ * t := by
              rw [Real.sqrt_sq (by positivity)]; ring
    | ray y s hs =>
      cases r with
      | vertex =>
        have htri := h.triangle_real (.ray (0 : ℝ) u hu) (.ray (dist x y) s hs) .vertex
        have hd : dist (0 : ℝ) (dist x y) = dist x y := by
          rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
        simpa [genConeDist, hd] using htri
      | ray z t ht =>
        have htri := h.triangle_real (.ray (0 : ℝ) u hu) (.ray (dist x y) s hs)
          (.ray (dist x y + dist y z) t ht)
        have hd01 : dist (0 : ℝ) (dist x y) = dist x y := by
          rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
        have hd12 : dist (dist x y) (dist x y + dist y z) = dist y z := by
          rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_nonneg dist_nonneg]
        have hd02 : dist (0 : ℝ) (dist x y + dist y z) = dist x y + dist y z := by
          rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
        have hanti : Ω ((dist x y + dist y z) / (2 * δ)) ≤ Ω (dist x z / (2 * δ)) :=
          h.isConeKernel.antitone (div_le_div_of_nonneg_right (dist_triangle x y z) (by positivity))
        have hleft : genConeDist δ Ω (.ray x u hu) (.ray z t ht) ≤
            genConeDist δ Ω (.ray (0 : ℝ) u hu) (.ray (dist x y + dist y z) t ht) := by
          rw [genConeDist_ray_ray, genConeDist_ray_ray, hd02]
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
          have hmul : 0 ≤ 2 * u * t := by positivity
          nlinarith
        simp_rw [genConeDist_ray_ray] at htri hleft ⊢
        rw [hd01, hd12, hd02] at htri
        rw [hd02] at hleft
        exact hleft.trans htri

/-- Positive argument rescaling of metric cone kernels: if `(c * δ, Ω)` is a metric cone kernel
with `0 < c`, then `(δ, z ↦ Ω (z / c))` is a metric cone kernel. -/
theorem IsMetricConeKernel.comp_div {δ c : ℝ} {Ω : ℝ → ℝ} (h : IsMetricConeKernel (c * δ) Ω)
    (hc : 0 < c) :
    IsMetricConeKernel δ (fun z ↦ Ω (z / c)) where
  delta_pos := pos_of_mul_pos_right h.delta_pos hc.le
  isConeKernel := h.isConeKernel.comp_div hc
  triangle_real p q r := by
    rw [genConeDist_comp_div δ Ω hc.ne' p r, genConeDist_comp_div δ Ω hc.ne' p q,
      genConeDist_comp_div δ Ω hc.ne' q r, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h.triangle_real p q r) (by positivity)

/-- If `Ω` satisfies `IsMetricConeKernel δ' Ω` for every `δ' > 0`, then `z ↦ Ω (z / c)` satisfies
`IsMetricConeKernel δ (fun z ↦ Ω (z / c))` for all `δ > 0` and `c > 0`. -/
theorem isMetricConeKernel_comp_div {Ω : ℝ → ℝ}
    (h : ∀ {δ' : ℝ}, 0 < δ' → IsMetricConeKernel δ' Ω)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    IsMetricConeKernel δ (fun z ↦ Ω (z / c)) :=
  (h (mul_pos hc hδ)).comp_div hc

private structure ClampedPseudoMetric (X : Type*) where
  val : X

@[instance_reducible]
private def clampedPseudoMetric {X : Type*} [PseudoMetricSpace X] (c : ℝ) (hc : 0 ≤ c) :
    PseudoMetricSpace (ClampedPseudoMetric X) where
  dist x y := min (dist x.val y.val) c
  dist_self x := by simp [hc]
  dist_comm x y := by simp [dist_comm]
  dist_triangle x y z := by
    have hxy0 : 0 ≤ min (dist x.val y.val) c := le_min dist_nonneg hc
    have hyz0 : 0 ≤ min (dist y.val z.val) c := le_min dist_nonneg hc
    rcases le_total c (dist x.val y.val) with h1 | h1
    · exact (min_le_right _ _).trans (by linarith [min_eq_right h1])
    · rcases le_total c (dist y.val z.val) with h2 | h2
      · exact (min_le_right _ _).trans (by linarith [min_eq_right h2])
      · rw [min_eq_left h1, min_eq_left h2]
        exact (min_le_left _ _).trans (dist_triangle x.val y.val z.val)

/-- `truncCosKernel` satisfies `IsMetricConeKernel δ truncCosKernel` for every `δ > 0`. -/
theorem isMetricConeKernel_truncCos {δ : ℝ} (hδ : 0 < δ) :
    IsMetricConeKernel δ truncCosKernel where
  delta_pos := hδ
  isConeKernel := isConeKernel_truncCos
  triangle_real p q r := by
    let _ : PseudoMetricSpace (ClampedPseudoMetric ℝ) :=
      clampedPseudoMetric (δ * Real.pi) (by positivity [Real.pi_pos])
    let base : GenMetricCone ℝ → ClampedPseudoMetric ℝ
      | .vertex => ⟨0⟩
      | .ray x _ _ => ⟨x⟩
    have hker (u v : ℝ) :
        truncCosKernel (dist u v / (2 * δ)) =
          wfrKernel δ (⟨u⟩ : ClampedPseudoMetric ℝ) ⟨v⟩ := by
      rw [truncCosKernel_def, wfrKernel_def, max_eq_left (div_nonneg dist_nonneg (by positivity))]
      congr 1
      have hdiv : min (dist u v) (δ * Real.pi) / (2 * δ) =
          min (dist u v / (2 * δ)) (Real.pi / 2) := by
        rw [← min_div_div_right (by positivity : (0 : ℝ) ≤ 2 * δ)]
        congr 1
        field_simp [hδ.ne']
      exact (min_assoc (dist u v / (2 * δ)) (Real.pi / 2) Real.pi |>.trans
        (by rw [min_eq_left (half_le_self Real.pi_pos.le)])).symm.trans
        (congrArg (min · Real.pi) hdiv.symm)
    have hdist (w₁ w₂ : GenMetricCone ℝ) :
        genConeDist δ truncCosKernel w₁ w₂ =
          2 * δ * Real.sqrt (w₁.rad ^ 2 + w₂.rad ^ 2 -
            2 * w₁.rad * w₂.rad * wfrKernel δ (base w₁) (base w₂)) := by
      cases w₁ with
      | vertex =>
        cases w₂ with
        | vertex => simp [genConeDist]
        | ray y s hs => simp [base, genConeDist, Real.sqrt_sq hs.le]
      | ray x r hr =>
        cases w₂ with
        | vertex => simp [base, genConeDist, Real.sqrt_sq hr.le]
        | ray y s hs => simp [base, genConeDist, hker]
    rw [hdist p r, hdist p q, hdist q r, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (wfrConeDist_triangle hδ p.rad_nonneg q.rad_nonneg r.rad_nonneg
        (base p) (base q) (base r)) (by positivity)

private def hermiteSeq (x : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-x ^ 2) * (Real.sqrt 2 * x) ^ n / Real.sqrt (Nat.factorial n : ℝ)

private lemma hermiteSeq_sq (x : ℝ) (n : ℕ) :
    hermiteSeq x n ^ 2 = Real.exp (-2 * x ^ 2) * ((2 * x ^ 2) ^ n / (Nat.factorial n : ℝ)) := by
  rw [hermiteSeq, div_pow, mul_pow, ← Real.exp_natCast_mul,
    show (↑(2 : ℕ) : ℝ) * -x ^ 2 = -2 * x ^ 2 by norm_num,
    Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm n 2, pow_mul, mul_pow,
    Real.sq_sqrt zero_le_two]
  ring

private lemma summable_hermiteSeq_sq (x : ℝ) :
    Summable fun n ↦ hermiteSeq x n ^ 2 := by
  simp_rw [hermiteSeq_sq]
  exact (Real.summable_pow_div_factorial (2 * x ^ 2)).mul_left _

private noncomputable def hermiteVec (x : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ hermiteSeq x n, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
    (by simpa [Real.norm_eq_abs, sq_abs] using summable_hermiteSeq_sq x)⟩

private lemma hermiteVec_apply (x : ℝ) (n : ℕ) : hermiteVec x n = hermiteSeq x n :=
  rfl

private lemma inner_hermiteVec (x y : ℝ) :
    ⟪hermiteVec x, hermiteVec y⟫ = Real.exp (-(x - y) ^ 2) := by
  rw [lp.inner_eq_tsum]
  have hterm : ∀ n : ℕ, ⟪hermiteVec x n, hermiteVec y n⟫ =
      Real.exp (-x ^ 2 - y ^ 2) * ((2 * x * y) ^ n / (Nat.factorial n : ℝ)) := fun n ↦ by
    rw [RCLike.inner_apply, conj_trivial, hermiteVec_apply, hermiteVec_apply,
      hermiteSeq, hermiteSeq]
    rw [div_mul_div_comm, ← Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_mul_self (Nat.cast_nonneg _)]
    have hnum :
        (Real.exp (-y ^ 2) * (Real.sqrt 2 * y) ^ n) *
          (Real.exp (-x ^ 2) * (Real.sqrt 2 * x) ^ n) =
          Real.exp (-x ^ 2 - y ^ 2) * (2 * x * y) ^ n := by
      calc (Real.exp (-y ^ 2) * (Real.sqrt 2 * y) ^ n) *
            (Real.exp (-x ^ 2) * (Real.sqrt 2 * x) ^ n)
          = (Real.exp (-x ^ 2) * Real.exp (-y ^ 2)) *
              ((Real.sqrt 2 * x) * (Real.sqrt 2 * y)) ^ n := by
            rw [mul_pow]; ring
        _ = Real.exp (-x ^ 2 - y ^ 2) * (2 * x * y) ^ n := by
            rw [← Real.exp_add, sub_eq_add_neg]
            congr 2
            calc (Real.sqrt 2 * x) * (Real.sqrt 2 * y)
                = (Real.sqrt 2 * Real.sqrt 2) * (x * y) := by ring
              _ = 2 * x * y := by rw [Real.mul_self_sqrt zero_le_two, mul_assoc]
    rw [hnum, mul_div_assoc]
  simp_rw [hterm]
  have hexp_sum (z : ℝ) : ∑' n : ℕ, z ^ n / (Nat.factorial n : ℝ) = Real.exp z := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) z).symm
  rw [tsum_mul_left, hexp_sum, ← Real.exp_add]
  congr 1
  ring

private lemma norm_hermiteVec (x : ℝ) : ‖hermiteVec x‖ = 1 := by
  have hsq : ‖hermiteVec x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_hermiteVec]
    simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- `gaussianConeKernel` satisfies `IsMetricConeKernel δ gaussianConeKernel` for every `δ > 0`. -/
theorem isMetricConeKernel_gaussianConeKernel {δ : ℝ} (hδ : 0 < δ) :
    IsMetricConeKernel δ gaussianConeKernel where
  delta_pos := hδ
  isConeKernel := isConeKernel_gaussianConeKernel
  triangle_real p q r := by
    let φ : GenMetricCone ℝ → lp (fun _ : ℕ ↦ ℝ) 2
      | .vertex => 0
      | .ray x u _ => u • hermiteVec (x / (2 * δ))
    have hdist (w₁ w₂ : GenMetricCone ℝ) :
        genConeDist δ gaussianConeKernel w₁ w₂ = 2 * δ * ‖φ w₁ - φ w₂‖ := by
      have h1 : 0 ≤ genConeDist δ gaussianConeKernel w₁ w₂ := genConeDist_nonneg hδ.le w₁ w₂
      have h2 : 0 ≤ 2 * δ * ‖φ w₁ - φ w₂‖ := mul_nonneg (by positivity) (norm_nonneg _)
      rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2, mul_pow]
      congr 1
      cases w₁ with
      | vertex =>
        cases w₂ with
        | vertex => simp [φ]
        | ray y s hs =>
          simp only [φ, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hs.le,
            norm_hermiteVec, mul_one, genConeDist_vertex_ray]
          ring
      | ray x u hu =>
        cases w₂ with
        | vertex =>
          simp only [φ, sub_zero, norm_smul, Real.norm_of_nonneg hu.le, norm_hermiteVec, mul_one,
            genConeDist_ray_vertex]
          ring
        | ray y s hs =>
          rw [genConeDist_ray_ray, mul_pow,
            Real.sq_sqrt (isConeKernel_gaussianConeKernel.coneQuad_nonneg hu.le hs.le _),
            gaussianConeKernel_def, max_eq_left (div_nonneg dist_nonneg (by positivity))]
          dsimp [φ]
          rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hu.le,
            Real.norm_of_nonneg hs.le, norm_hermiteVec, norm_hermiteVec,
            real_inner_smul_left, real_inner_smul_right, inner_hermiteVec]
          have hexp : -(x / (2 * δ) - y / (2 * δ)) ^ 2 = -(dist x y / (2 * δ)) ^ 2 := by
            rw [Real.dist_eq, div_pow, sq_abs]
            ring
          rw [hexp]
          ring
    rw [hdist p r, hdist p q, hdist q r, ← mul_add]
    simp_rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (dist_triangle (φ p) (φ q) (φ r)) (by positivity)

/-- `scaledGaussianConeKernel` satisfies `IsMetricConeKernel δ scaledGaussianConeKernel` for every
`δ > 0`. -/
theorem isMetricConeKernel_scaledGaussianConeKernel {δ : ℝ} (hδ : 0 < δ) :
    IsMetricConeKernel δ scaledGaussianConeKernel :=
  isMetricConeKernel_comp_div isMetricConeKernel_gaussianConeKernel hδ (Real.sqrt_pos.2 zero_lt_two)

end MeasureTheory
