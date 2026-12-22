module

public import PaperLib.Analysis.Calculus.SymmetricDeriv.Basic

import PaperLib.Topology.Baire.BaireClassOne
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Schwarz Convexity, Affine Rigidity, $C^2$ Regularity, and Separating Witnesses

This module proves the interior maximum principles for `Real.upperSchwarzDeriv`, Schwarz's
equivalences characterizing convexity of continuous scalar functions on `[a, b]` by nonnegativity
of the upper or lower Schwarz derivative on `(a, b)`, Schwarz's affine rigidity theorem,
one-sided and two-sided quantitative quadratic interior comparison bounds, the
Riemann–Cantor–Schwarz $C^2$ regularity upgrade on open sets, and canonical separating witnesses
on `ℝ` (`abs`, `Real.signedSq`, and the singleton indicator at `0`).

## Main declarations

* `le_max_of_upperSchwarzDeriv_pos`, `lt_max_of_upperSchwarzDeriv_pos`:
  weak and strict interior maximum principles for `Real.upperSchwarzDeriv`.
* `convexOn_Icc_iff_lowerSchwarzDeriv_nonneg`, `convexOn_Icc_iff_upperSchwarzDeriv_nonneg`,
  `convexOn_Icc_of_hasSchwarzDerivAt_nonneg`:
  Schwarz's convexity characterizations on `[a, b]`.
* `eqOn_affine_Icc_of_lowerSchwarzDeriv_nonpos_of_upperSchwarzDeriv_nonneg`,
  `eqOn_affine_Icc_iff_hasSchwarzDerivAt_zero`:
  Schwarz's affine rigidity theorem.
* `convexOn_Icc_sub_half_mul_sq_of_le_upperSchwarzDeriv`,
  `convexOn_Icc_half_mul_sq_sub_of_lowerSchwarzDeriv_le`,
  `abs_le_mul_sub_mul_sub_of_lowerSchwarzDeriv_le_of_upperSchwarzDeriv_ge`,
  `abs_le_mul_sub_mul_sub_of_hasSchwarzDerivAt`:
  one-sided quadratic convexity bounds and the sharp zero-boundary quadratic error bound
  `M / 2 * (x - a) * (b - x) ≤ M / 8 * (b - a) ^ 2`.
* `contDiffOn_two_of_continuousOn_hasSchwarzDerivAt`:
  the Riemann–Cantor–Schwarz $C^2$ regularity upgrade on open sets.
* `Real.signedSq`, `Real.contDiff_one_signedSq`, `hasSymmDerivAt_abs_zero`,
  `Real.lowerSchwarzDeriv_abs_zero`, `hasSchwarzDerivAt_signedSq_zero`,
  `not_differentiableAt_deriv_signedSq_zero`, `not_contDiffAt_two_signedSq_zero`,
  `not_contDiff_two_signedSq`, `hasSymmDerivAt_indicator_singleton_zero`,
  `hasSymmDerivAt_and_not_continuousAt_indicator_singleton_zero`:
  canonical separating witnesses on `ℝ`.

## References

* A. Dutta, A. K. Das, *Solution of oligopoly market equilibrium problem using modified newton
  method*, arXiv:2209.07966 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace PaperLib

/-! ### 4. Schwarz's Convexity, Affine Rigidity, Quadratic Error Bound, and $C^2$ Regularity -/

section SchwarzConvexity

/-- **Interior Maximum Principle for the Upper Schwarz Derivative**: if `g : ℝ → ℝ` is continuous on
`[a, b]` (`a < b`) and satisfies `0 < Real.upperSchwarzDeriv g x` at every interior point
`x ∈ (a, b)`, then `g` attains its maximum on `[a, b]` at an endpoint:
`g x ≤ max (g a) (g b)` for all `x ∈ [a, b]`. -/
theorem le_max_of_upperSchwarzDeriv_pos {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b))
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < Real.upperSchwarzDeriv g x) :
    ∀ x ∈ Set.Icc a b, g x ≤ max (g a) (g b) := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hg
  intro x hx
  have hle : g x ≤ g x₀ := isMaxOn_iff.mp hmax x hx
  rcases eq_or_lt_of_le hx₀.1 with rfl | hax₀
  · exact hle.trans (le_max_left _ _)
  rcases eq_or_lt_of_le hx₀.2 with rfl | hx₀b
  · exact hle.trans (le_max_right _ _)
  have hloc : IsLocalMax g x₀ := hmax.isLocalMax (Icc_mem_nhds hax₀ hx₀b)
  exact False.elim ((not_lt_of_ge hloc.upperSchwarzDeriv_nonpos) (hpos x₀ ⟨hax₀, hx₀b⟩))

/-- **Strict Interior Maximum Principle for the Upper Schwarz Derivative**: if `g : ℝ → ℝ` is
continuous on `[a, b]` (`a < b`) and satisfies `0 < Real.upperSchwarzDeriv g x` at every interior
point `x ∈ (a, b)`, then `g x < max (g a) (g b)` for all `x ∈ (a, b)`. -/
theorem lt_max_of_upperSchwarzDeriv_pos {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b))
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < Real.upperSchwarzDeriv g x) :
    ∀ x ∈ Set.Ioo a b, g x < max (g a) (g b) := by
  intro x hx
  refine lt_of_not_ge fun hge ↦ ?_
  have hmax : IsMaxOn g (Set.Icc a b) x :=
    isMaxOn_iff.mpr fun y hy ↦ (le_max_of_upperSchwarzDeriv_pos hab hg hpos y hy).trans hge
  have hloc : IsLocalMax g x := hmax.isLocalMax (Icc_mem_nhds hx.1 hx.2)
  exact (not_lt_of_ge hloc.upperSchwarzDeriv_nonpos) (hpos x hx)

private lemma le_chord_of_upperSchwarzDeriv_nonneg {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b))
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ Real.upperSchwarzDeriv g x)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    g x ≤ g a + (g b - g a) / (b - a) * (x - a) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  set m : ℝ := -(g b - g a) / (b - a)
  set d : ℝ := -g a - m * a
  suffices hε : ∀ ε : ℝ, 0 < ε →
      g x + (m * x + d) + ε * x ^ 2 ≤ max (ε * a ^ 2) (ε * b ^ 2) by
    have hlim : Filter.Tendsto
        (fun ε : ℝ ↦ max (ε * a ^ 2) (ε * b ^ 2) - ε * x ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun ε : ℝ ↦ max (ε * a ^ 2) (ε * b ^ 2) - ε * x ^ 2 :=
        ((continuous_id.mul continuous_const).max (continuous_id.mul continuous_const)).sub
          (continuous_id.mul continuous_const)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hle0 : g x + (m * x + d) ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
      linarith [hε ε hε0]
    have hlin : m * x + d = -(g a + (g b - g a) / (b - a) * (x - a)) := by
      dsimp [m, d]; field_simp [hba]; ring
    linarith
  intro ε hε
  let φ : ℝ → ℝ := fun t ↦ g t + (m * t + d) + ε * t ^ 2
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    (hg.add ((continuousOn_const.mul continuousOn_id).add continuousOn_const)).add
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have hφ_pos : ∀ y ∈ Set.Ioo a b, 0 < Real.upperSchwarzDeriv φ y := by
    intro y hy
    change 0 < Real.upperSchwarzDeriv (fun t ↦ (g t + (m * t + d)) + ε * t ^ 2) y
    rw [Real.upperSchwarzDeriv_add_mul_sq, Real.upperSchwarzDeriv_add_affine]
    have h2ε : (0 : EReal) < ((2 * ε : ℝ) : EReal) := EReal.coe_pos.mpr (by linarith)
    have hle_sum : ((2 * ε : ℝ) : EReal) ≤
        Real.upperSchwarzDeriv g y + ((2 * ε : ℝ) : EReal) := by
      simpa using add_le_add_left (hnonneg y hy) ((2 * ε : ℝ) : EReal)
    exact lt_of_lt_of_le h2ε hle_sum
  have hmax := le_max_of_upperSchwarzDeriv_pos hab hφ_cont hφ_pos x hx
  have hφa : φ a = ε * a ^ 2 := by dsimp [φ, m, d]; field_simp [hba]; ring
  have hφb : φ b = ε * b ^ 2 := by dsimp [φ, m, d]; field_simp [hba]; ring
  rwa [hφa, hφb] at hmax

private lemma schwarzDiffQuot_nonneg_of_convexOn {g : ℝ → ℝ} {s : Set ℝ}
    (hconv : ConvexOn ℝ s g) {x h : ℝ} (hxm : x - h ∈ s) (hxp : x + h ∈ s) :
    0 ≤ schwarzDiffQuot g x h := by
  have hmid := hconv.2 hxp hxm (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num)
    (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num)
  have hpt : (2 : ℝ)⁻¹ • (x + h) + (2 : ℝ)⁻¹ • (x - h) = x := by
    simp only [smul_eq_mul]; ring
  rw [hpt, smul_eq_mul, smul_eq_mul] at hmid
  rw [schwarzDiffQuot_apply, smul_eq_mul, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg h)) (by linarith)

private lemma convexOn_Icc_of_upperSchwarzDeriv_nonneg {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hup : ∀ x ∈ Set.Ioo a b, 0 ≤ Real.upperSchwarzDeriv g x) :
    ConvexOn ℝ (Set.Icc a b) g := by
  refine ⟨convex_Icc a b, fun u hu v hv p q hp hq hpq ↦ ?_⟩
  wlog huv : u ≤ v generalizing u v p q
  · rw [add_comm (p • u), add_comm (p • g u)]
    exact this v hv u hu q p hq hp (by linarith) (le_of_not_ge huv)
  rcases eq_or_lt_of_le huv with rfl | huv'
  · rw [← add_smul, ← add_smul, hpq, one_smul, one_smul]
  have hmem : p • u + q • v ∈ Set.Icc u v :=
    convex_Icc u v (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) hp hq hpq
  have hchord := le_chord_of_upperSchwarzDeriv_nonneg huv' (hg.mono (Icc_subset_Icc hu.1 hv.2))
    (fun x hx ↦ hup x (Ioo_subset_Ioo hu.1 hv.2 hx)) hmem
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv'.ne'
  have hdiff : p * u + q * v - u = q * (v - u) := by linear_combination u * hpq
  have hrhs : g u + (g v - g u) / (v - u) * (p • u + q • v - u) = p • g u + q • g v := by
    simp only [smul_eq_mul, hdiff]
    rw [mul_left_comm, div_mul_cancel₀ _ hvu]
    linear_combination -g u * hpq
  rwa [hrhs] at hchord

/-- **Schwarz's Convexity Theorem (Lower Schwarz Form)**: for `g : ℝ → ℝ` continuous on `[a, b]`,
`g` is convex on `[a, b]` if and only if `0 ≤ Real.lowerSchwarzDeriv g x` for every interior point
`x ∈ (a, b)`. -/
theorem convexOn_Icc_iff_lowerSchwarzDeriv_nonneg {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    ConvexOn ℝ (Set.Icc a b) g ↔ ∀ x ∈ Set.Ioo a b, 0 ≤ Real.lowerSchwarzDeriv g x := by
  refine ⟨fun hconv x hx ↦ ?_, fun hlow ↦ ?_⟩
  · rw [Real.lowerSchwarzDeriv_def]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    set δ : ℝ := min (x - a) (b - x)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    filter_upwards [Ioo_mem_nhdsGT hδ] with h ⟨hh0, hhδ⟩
    have hle1 : h ≤ x - a := le_trans hhδ.le (min_le_left _ _)
    have hle2 : h ≤ b - x := le_trans hhδ.le (min_le_right _ _)
    exact EReal.coe_nonneg.mpr <| schwarzDiffQuot_nonneg_of_convexOn hconv
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  · exact convexOn_Icc_of_upperSchwarzDeriv_nonneg hg fun x hx ↦
      (hlow x hx).trans (Real.lowerSchwarzDeriv_le_upperSchwarzDeriv g x)

/-- **Schwarz's Convexity Theorem (Upper Schwarz Form)**: for `g : ℝ → ℝ` continuous on `[a, b]`,
`g` is convex on `[a, b]` if and only if `0 ≤ Real.upperSchwarzDeriv g x` for every interior point
`x ∈ (a, b)`. -/
theorem convexOn_Icc_iff_upperSchwarzDeriv_nonneg {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    ConvexOn ℝ (Set.Icc a b) g ↔ ∀ x ∈ Set.Ioo a b, 0 ≤ Real.upperSchwarzDeriv g x :=
  ⟨fun hconv x hx ↦
    ((convexOn_Icc_iff_lowerSchwarzDeriv_nonneg hg).mp hconv x hx).trans
      (Real.lowerSchwarzDeriv_le_upperSchwarzDeriv g x),
    convexOn_Icc_of_upperSchwarzDeriv_nonneg hg⟩

/-- If `g : ℝ → ℝ` is continuous on `[a, b]` and has a nonnegative Schwarz second derivative on
`(a, b)`, then `g` is convex on `[a, b]`. -/
theorem convexOn_Icc_of_hasSchwarzDerivAt_nonneg {g w : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasSchwarzDerivAt g (w x) x)
    (hw : ∀ x ∈ Set.Ioo a b, 0 ≤ w x) : ConvexOn ℝ (Set.Icc a b) g := by
  rw [convexOn_Icc_iff_upperSchwarzDeriv_nonneg hg]
  intro x hx
  rw [(hd x hx).upperSchwarzDeriv_eq]
  exact EReal.coe_nonneg.mpr (hw x hx)

/-- **Sufficient Condition for Schwarz's Affine Rigidity**: if `g : ℝ → ℝ` is continuous on
`[a, b]` (`a < b`) and satisfies `Real.lowerSchwarzDeriv g x ≤ 0` and
`0 ≤ Real.upperSchwarzDeriv g x` on `(a, b)`, then `g` coincides on `[a, b]` with the affine chord
through `(a, g a)` and `(b, g b)`. -/
theorem eqOn_affine_Icc_of_lowerSchwarzDeriv_nonpos_of_upperSchwarzDeriv_nonneg
    {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg : ContinuousOn g (Set.Icc a b))
    (hlow : ∀ x ∈ Set.Ioo a b, Real.lowerSchwarzDeriv g x ≤ 0)
    (hup : ∀ x ∈ Set.Ioo a b, 0 ≤ Real.upperSchwarzDeriv g x) :
    Set.EqOn g (fun x ↦ g a + (g b - g a) / (b - a) * (x - a)) (Set.Icc a b) := by
  intro x hx
  have hle1 := le_chord_of_upperSchwarzDeriv_nonneg hab hg hup hx
  have hneg_up : ∀ y ∈ Set.Ioo a b, 0 ≤ Real.upperSchwarzDeriv (fun t ↦ -g t) y := by
    intro y hy
    rw [Real.upperSchwarzDeriv_neg]
    exact EReal.neg_nonneg.mpr (hlow y hy)
  have hle2 := le_chord_of_upperSchwarzDeriv_nonneg hab hg.neg hneg_up hx
  change -g x ≤ -g a + (-g b - -g a) / (b - a) * (x - a) at hle2
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hrhs : -g a + (-g b - -g a) / (b - a) * (x - a) =
      -(g a + (g b - g a) / (b - a) * (x - a)) := by
    field_simp [hba]; ring
  change g x = g a + (g b - g a) / (b - a) * (x - a)
  linarith

/-- **Schwarz's Affine Rigidity Theorem**: for `a < b` and `g : ℝ → ℝ` continuous on `[a, b]`, `g`
agrees on `[a, b]` with its secant affine line `x ↦ g a + (g b - g a) / (b - a) * (x - a)` if and
only if `HasSchwarzDerivAt g 0 x` holds at every interior point `x ∈ (a, b)`. -/
theorem eqOn_affine_Icc_iff_hasSchwarzDerivAt_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    Set.EqOn g (fun x ↦ g a + (g b - g a) / (b - a) * (x - a)) (Set.Icc a b) ↔
      ∀ x ∈ Set.Ioo a b, HasSchwarzDerivAt g 0 x := by
  refine ⟨fun heq x hx ↦ ?_, fun hz ↦ ?_⟩
  · rw [hasSchwarzDerivAt_iff_tendsto_nhdsGT]
    set δ : ℝ := min (x - a) (b - x)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with h ⟨hh0, hhδ⟩
    have hle1 : h ≤ x - a := le_trans hhδ.le (min_le_left _ _)
    have hle2 : h ≤ b - x := le_trans hhδ.le (min_le_right _ _)
    have hxp : x + h ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have hxm : x - h ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have hx_mem : x ∈ Set.Icc a b := Ioo_subset_Icc_self hx
    rw [schwarzDiffQuot_apply, heq hxp, heq hxm, heq hx_mem, smul_eq_mul, smul_eq_mul]
    ring
  · refine eqOn_affine_Icc_of_lowerSchwarzDeriv_nonpos_of_upperSchwarzDeriv_nonneg hab hg
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [(hz x hx).lowerSchwarzDeriv_eq]; rfl
    · rw [(hz x hx).upperSchwarzDeriv_eq]; rfl

/-- If `g : ℝ → ℝ` is continuous on `[a, b]` and satisfies
`(m : EReal) ≤ Real.upperSchwarzDeriv g x` at every interior point `x ∈ (a, b)`, then
`x ↦ g x - (m / 2) * x ^ 2` is convex on `[a, b]`. -/
theorem convexOn_Icc_sub_half_mul_sq_of_le_upperSchwarzDeriv {g : ℝ → ℝ} {a b m : ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hup : ∀ x ∈ Set.Ioo a b, (m : EReal) ≤ Real.upperSchwarzDeriv g x) :
    ConvexOn ℝ (Set.Icc a b) fun x ↦ g x - (m / 2) * x ^ 2 := by
  have hcont : ContinuousOn (fun x ↦ g x - (m / 2) * x ^ 2) (Set.Icc a b) :=
    hg.sub (continuousOn_const.mul (continuousOn_id.pow 2))
  rw [convexOn_Icc_iff_upperSchwarzDeriv_nonneg hcont]
  intro x hx
  have heq : (fun t ↦ g t - (m / 2) * t ^ 2) = fun t ↦ g t + (-m / 2) * t ^ 2 := by
    ext t; ring
  rw [heq, Real.upperSchwarzDeriv_add_mul_sq]
  have hmul : 2 * (-m / 2) = -m := by ring
  rw [hmul]
  have hle := add_le_add_left (hup x hx) ((-m : ℝ) : EReal)
  rwa [← EReal.coe_add, add_neg_cancel, EReal.coe_zero] at hle

/-- If `g : ℝ → ℝ` is continuous on `[a, b]` and satisfies
`Real.lowerSchwarzDeriv g x ≤ (M : EReal)` at every interior point `x ∈ (a, b)`, then
`x ↦ (M / 2) * x ^ 2 - g x` is convex on `[a, b]`. -/
theorem convexOn_Icc_half_mul_sq_sub_of_lowerSchwarzDeriv_le {g : ℝ → ℝ} {a b M : ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hlo : ∀ x ∈ Set.Ioo a b, Real.lowerSchwarzDeriv g x ≤ (M : EReal)) :
    ConvexOn ℝ (Set.Icc a b) fun x ↦ (M / 2) * x ^ 2 - g x := by
  have hup : ∀ x ∈ Set.Ioo a b, ((-M : ℝ) : EReal) ≤ Real.upperSchwarzDeriv (-g) x := by
    intro x hx
    change ((-M : ℝ) : EReal) ≤ Real.upperSchwarzDeriv (fun t ↦ -g t) x
    rw [Real.upperSchwarzDeriv_neg, EReal.coe_neg]
    exact EReal.neg_le_neg_iff.mpr (hlo x hx)
  have hconv := convexOn_Icc_sub_half_mul_sq_of_le_upperSchwarzDeriv hg.neg hup
  have heq : (fun x ↦ (-g) x - (-M / 2) * x ^ 2) = fun x ↦ (M / 2) * x ^ 2 - g x := by
    ext x; simp only [Pi.neg_apply]; ring
  rwa [heq] at hconv

/-- **Sharp One-Sided Quantitative Zero-Boundary Comparison Bound**: if `g : ℝ → ℝ` is continuous on
`[a, b]` (`a ≤ b`), vanishes at both endpoints `g a = 0` and `g b = 0`, and satisfies
`Real.lowerSchwarzDeriv g x ≤ (M : EReal)` and `((-M : ℝ) : EReal) ≤ Real.upperSchwarzDeriv g x`
for every `x ∈ (a, b)` with `0 ≤ M`, then
`|g x| ≤ M / 2 * (x - a) * (b - x) ≤ M / 8 * (b - a) ^ 2` for all `x ∈ [a, b]`. -/
theorem abs_le_mul_sub_mul_sub_of_lowerSchwarzDeriv_le_of_upperSchwarzDeriv_ge
    {g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b))
    (ha : g a = 0) (hb : g b = 0) (hM : 0 ≤ M)
    (hlo : ∀ x ∈ Set.Ioo a b, Real.lowerSchwarzDeriv g x ≤ (M : EReal))
    (hup : ∀ x ∈ Set.Ioo a b, ((-M : ℝ) : EReal) ≤ Real.upperSchwarzDeriv g x) :
    ∀ x ∈ Set.Icc a b,
      |g x| ≤ M / 2 * (x - a) * (b - x) ∧ M / 2 * (x - a) * (b - x) ≤ M / 8 * (b - a) ^ 2 := by
  intro x hx
  have hquad : M / 2 * (x - a) * (b - x) ≤ M / 8 * (b - a) ^ 2 := by
    nlinarith [sq_nonneg ((x - a) - (b - x))]
  refine ⟨?_, hquad⟩
  rcases eq_or_lt_of_le hab with rfl | hab'
  · have hxa : x = a := le_antisymm hx.2 hx.1
    subst hxa
    simp [ha]
  have hconv_lo := convexOn_Icc_sub_half_mul_sq_of_le_upperSchwarzDeriv hg hup
  have hconv_hi := convexOn_Icc_half_mul_sq_sub_of_lowerSchwarzDeriv_le hg hlo
  have hba : 0 < b - a := sub_pos.mpr hab'
  set s : ℝ := (b - x) / (b - a)
  set t : ℝ := (x - a) / (b - a)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have hst : s + t = 1 := by dsimp [s, t]; field_simp [hba.ne']; ring
  have hcomb : s • a + t • b = x := by
    simp only [smul_eq_mul, s, t]; field_simp [hba.ne']; ring
  have hsq : s * a ^ 2 + t * b ^ 2 - x ^ 2 = (x - a) * (b - x) := by
    dsimp [s, t]; field_simp [hba.ne']; ring
  have h1 := hconv_lo.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hs ht hst
  have h2 := hconv_hi.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hs ht hst
  rw [hcomb] at h1 h2
  simp only [smul_eq_mul, ha, hb] at h1 h2
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hbound : s * (M / 2 * a ^ 2 - 0) + t * (M / 2 * b ^ 2 - 0) - M / 2 * x ^ 2 =
        M / 2 * (x - a) * (b - x) := by linear_combination M / 2 * hsq
    linarith
  · have hbound : s * (0 - -M / 2 * a ^ 2) + t * (0 - -M / 2 * b ^ 2) + -M / 2 * x ^ 2 =
        M / 2 * (x - a) * (b - x) := by linear_combination M / 2 * hsq
    linarith

/-- **Quantitative Zero-Boundary Quadratic Error Bound**: if `g : ℝ → ℝ` is continuous on `[a, b]`
(`a < b`), vanishes at both endpoints `g a = 0` and `g b = 0`, and has Schwarz second derivative
`w x` satisfying `|w x| ≤ M` on `(a, b)`, then `|g x| ≤ M / 2 * ((x - a) * (b - x))` for all
`x ∈ [a, b]`. -/
theorem abs_le_mul_sub_mul_sub_of_hasSchwarzDerivAt {g w : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b)) (hga : g a = 0) (hgb : g b = 0)
    (hd : ∀ x ∈ Set.Ioo a b, HasSchwarzDerivAt g (w x) x)
    (hw : ∀ x ∈ Set.Ioo a b, |w x| ≤ M) :
    ∀ x ∈ Set.Icc a b, |g x| ≤ M / 2 * ((x - a) * (b - x)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hw ((a + b) / 2) ⟨by linarith, by linarith⟩)
  have h := abs_le_mul_sub_mul_sub_of_lowerSchwarzDeriv_le_of_upperSchwarzDeriv_ge hab.le hg hga hgb
    hM (fun x hx ↦ by
      rw [(hd x hx).lowerSchwarzDeriv_eq]
      exact EReal.coe_le_coe_iff.mpr (abs_le.mp (hw x hx)).2)
    (fun x hx ↦ by
      rw [(hd x hx).upperSchwarzDeriv_eq]
      exact EReal.coe_le_coe_iff.mpr (abs_le.mp (hw x hx)).1)
  exact fun x hx ↦ by simpa only [mul_assoc] using (h x hx).1

/-- **Riemann–Cantor–Schwarz $C^2$ Regularity Upgrade**: if `U : Set ℝ` is open, `g : ℝ → ℝ` and
`h : ℝ → ℝ` are continuous on `U`, and `HasSchwarzDerivAt g (h x) x` holds at every `x ∈ U`, then
`g` is $C^2$ on `U` (`ContDiffOn ℝ 2 g U`) and `iteratedDeriv 2 g x = h x` for all `x ∈ U`. -/
theorem contDiffOn_two_of_continuousOn_hasSchwarzDerivAt {g h : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (hd : ∀ x ∈ U, HasSchwarzDerivAt g (h x) x) :
    ContDiffOn ℝ 2 g U ∧ ∀ x ∈ U, iteratedDeriv 2 g x = h x := by
  have hloc : ∀ x₀ ∈ U, ContDiffAt ℝ 2 g x₀ := by
    intro x₀ hx₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    let I0 : Set ℝ := Set.Ioo (x₀ - δ) (x₀ + δ)
    have hI0_sub : I0 ⊆ U := by
      intro y hy
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    set a := x₀ - δ / 2
    set b := x₀ + δ / 2
    have hab : a < b := by dsimp [a, b]; linarith
    have hx₀_oo : x₀ ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hIcc_I0 : Set.Icc a b ⊆ I0 :=
      Icc_subset_Ioo (by dsimp [a]; linarith) (by dsimp [b]; linarith)
    have hIcc_sub : Set.Icc a b ⊆ U := hIcc_I0.trans hI0_sub
    have hh_I0 : ContinuousOn h I0 := hh.mono hI0_sub
    have hx₀_I0 : x₀ ∈ I0 := hIcc_I0 (Ioo_subset_Icc_self hx₀_oo)
    have hftc : ∀ {u : ℝ → ℝ}, ContinuousOn u I0 →
        ∀ x ∈ I0, HasDerivAt (fun z ↦ ∫ t in x₀..z, u t) (u x) x := fun hu x hx ↦
      intervalIntegral.integral_hasDerivAt_right
        (hu.mono (Icc_subset_Ioo (lt_min hx₀_I0.1 hx.1) (max_lt hx₀_I0.2 hx.2))).intervalIntegrable
        (hu.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hu.continuousAt (isOpen_Ioo.mem_nhds hx))
    let h₁ : ℝ → ℝ := fun x ↦ ∫ t in x₀..x, h t
    let F : ℝ → ℝ := fun y ↦ ∫ x in x₀..y, h₁ x
    have hh₁_deriv : ∀ x ∈ I0, HasDerivAt h₁ (h x) x := hftc hh_I0
    have hh₁_cont : ContinuousOn h₁ I0 :=
      fun x hx ↦ (hh₁_deriv x hx).continuousAt.continuousWithinAt
    have hF_deriv : ∀ y ∈ I0, HasDerivAt F (h₁ y) y := hftc hh₁_cont
    have hF_cont : ContinuousOn F (Set.Icc a b) :=
      fun y hy ↦ (hF_deriv y (hIcc_I0 hy)).continuousAt.continuousWithinAt
    have hF_schwarz : ∀ y ∈ Set.Ioo a b, HasSchwarzDerivAt F (h y) y := by
      intro y hy
      refine HasSchwarzDerivAt.of_hasDerivAt_deriv ?_
        (hh₁_deriv y (hIcc_I0 (Ioo_subset_Icc_self hy)))
      filter_upwards [isOpen_Ioo.mem_nhds (hIcc_I0 (Ioo_subset_Icc_self hy))] with z hz
      exact hF_deriv z hz
    have hdiff_zero : ∀ y ∈ Set.Ioo a b, HasSchwarzDerivAt (fun t ↦ g t - F t) 0 y := by
      intro y hy
      simpa using (hd y (hIcc_sub (Ioo_subset_Icc_self hy))).sub (hF_schwarz y hy)
    have haff := (eqOn_affine_Icc_iff_hasSchwarzDerivAt_zero hab
      ((hg.mono hIcc_sub).sub hF_cont)).mpr hdiff_zero
    have hF_c1 : ContDiffOn ℝ 1 h₁ I0 := by
      rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun x hx ↦ (hh₁_deriv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact hh_I0.congr fun x hx ↦ (hh₁_deriv x hx).deriv
    have hF_c2 : ContDiffOn ℝ 2 F I0 := by
      rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun y hy ↦ (hF_deriv y hy).differentiableAt.differentiableWithinAt, by simp,
        hF_c1.congr fun y hy ↦ (hF_deriv y hy).deriv⟩
    let L : ℝ → ℝ := fun x ↦ F x + ((g a - F a) +
      ((g b - F b) - (g a - F a)) / (b - a) * (x - a))
    have hL_c2 : ContDiffAt ℝ 2 L x₀ := by
      refine (hF_c2.contDiffAt (isOpen_Ioo.mem_nhds (hIcc_I0 (Ioo_subset_Icc_self hx₀_oo)))).add ?_
      exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
    refine hL_c2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx₀_oo] with y hy
    have hy_eq := haff (Ioo_subset_Icc_self hy)
    change g y - F y = g a - F a + (g b - F b - (g a - F a)) / (b - a) * (y - a) at hy_eq
    dsimp [L]
    linarith
  have hc2 : ContDiffOn ℝ 2 g U := hU.contDiffOn_iff.mpr hloc
  refine ⟨hc2, fun x hx ↦ ?_⟩
  exact ((hloc x hx).hasSchwarzDerivAt).unique (hd x hx)

end SchwarzConvexity

/-! ### 5. Separating Witnesses on `ℝ` -/

namespace Real

/-- The signed square `x ↦ x * |x|`, a $C^1$ odd function whose Schwarz second derivative at `0`
vanishes even though `deriv signedSq = fun x ↦ 2 * |x|` is not differentiable at `0`. -/
@[expose] def signedSq (x : ℝ) : ℝ := x * |x|

/-- `Real.signedSq` vanishes at `0`. -/
@[simp high]
theorem signedSq_zero : signedSq 0 = 0 := by simp [signedSq]

/-- Pointwise formula for `Real.signedSq`. -/
@[simp, grind =]
theorem signedSq_apply (x : ℝ) : signedSq x = x * |x| := rfl

/-- `Real.signedSq` is an odd function on `ℝ`. -/
theorem signedSq_neg (x : ℝ) : signedSq (-x) = -signedSq x := by
  simp

private lemma hasDerivAt_signedSq (x : ℝ) : HasDerivAt signedSq (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * x)) x := by
      simpa [Pi.neg_def, Nat.cast_ofNat] using (hasDerivAt_pow 2 x).neg
    have hval : -(2 * x) = 2 * |x| := by rw [abs_of_neg hx]; ring
    rw [hval] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with t (ht : t < 0)
    rw [signedSq_apply, abs_of_neg ht]; ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have htend : Filter.Tendsto (fun t : ℝ ↦ |t|) (𝓝 0) (𝓝 0) := by
      simpa using continuous_abs.tendsto (0 : ℝ)
    refine (htend.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [zero_add, signedSq_zero, sub_zero, signedSq_apply, smul_eq_mul, inv_mul_cancel_left₀ ht]
  · have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 x
    have hval : 2 * x = 2 * |x| := by rw [abs_of_pos hx]
    rw [hval] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
    rw [signedSq_apply, abs_of_pos ht]; ring

/-- The classical derivative of `Real.signedSq` is `x ↦ 2 * |x|` everywhere on `ℝ`. -/
@[simp]
theorem deriv_signedSq (x : ℝ) : deriv signedSq x = 2 * |x| :=
  (hasDerivAt_signedSq x).deriv

/-- `Real.signedSq` is globally $C^1$ on `ℝ`. -/
theorem contDiff_one_signedSq : ContDiff ℝ 1 signedSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_signedSq x).differentiableAt, ?_⟩
  have hderiv : deriv signedSq = fun x ↦ 2 * |x| := funext deriv_signedSq
  rw [hderiv]
  exact continuous_const.mul continuous_abs

/-- At `0`, the lower Schwarz derivative of `abs : ℝ → ℝ` equals `⊤`. -/
@[simp]
theorem lowerSchwarzDeriv_abs_zero : _root_.Real.lowerSchwarzDeriv (abs : ℝ → ℝ) 0 = ⊤ := by
  rw [_root_.Real.lowerSchwarzDeriv_def]
  have htend : Filter.Tendsto (schwarzDiffQuot (abs : ℝ → ℝ) 0) (𝓝[>] 0) atTop := by
    refine (tendsto_inv_nhdsGT_zero.const_mul_atTop two_pos).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [schwarzDiffQuot_apply]
    simp only [zero_add, zero_sub, abs_neg, abs_zero, smul_eq_mul, mul_zero, sub_zero,
      abs_of_pos hh]
    field_simp [hh.ne']
    ring
  exact (EReal.tendsto_coe_nhds_top_iff.mpr htend).liminf_eq

/-- At `0`, the upper Schwarz derivative of `abs : ℝ → ℝ` equals `⊤`. -/
@[simp]
theorem upperSchwarzDeriv_abs_zero : _root_.Real.upperSchwarzDeriv (abs : ℝ → ℝ) 0 = ⊤ :=
  eq_top_iff.mpr <|
    lowerSchwarzDeriv_abs_zero ▸ _root_.Real.lowerSchwarzDeriv_le_upperSchwarzDeriv abs 0

end Real

section Witnesses

/-- `abs : ℝ → ℝ` has symmetric derivative `0` at `0`, even though `abs` is not classically
differentiable at `0`. -/
theorem hasSymmDerivAt_abs_zero : HasSymmDerivAt (abs : ℝ → ℝ) 0 0 :=
  HasSymmDerivAt.of_eventually_even <| Filter.Eventually.of_forall fun h ↦ by simp

/-- Combined separation witness for `abs` at `0`: `abs` has symmetric derivative `0` at `0`, yet is
not classically differentiable at `0`. -/
theorem hasSymmDerivAt_and_not_differentiableAt_abs_zero :
    HasSymmDerivAt (abs : ℝ → ℝ) 0 0 ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  ⟨hasSymmDerivAt_abs_zero, not_differentiableAt_abs_zero⟩

/-- `abs : ℝ → ℝ` is not Schwarz second-differentiable at `0`. -/
theorem not_schwarzDifferentiableAt_abs_zero : ¬ SchwarzDifferentiableAt (abs : ℝ → ℝ) 0 := by
  rw [schwarzDifferentiableAt_iff]
  rintro ⟨w, hw⟩
  have h := hw.lowerSchwarzDeriv_eq
  rw [Real.lowerSchwarzDeriv_abs_zero] at h
  exact EReal.coe_ne_top w h.symm

/-- No real number `w` is a Schwarz second derivative of `abs : ℝ → ℝ` at `0` (negative witness for
`HasSchwarzDerivAt`). -/
theorem not_hasSchwarzDerivAt_abs_zero (w : ℝ) : ¬ HasSchwarzDerivAt (abs : ℝ → ℝ) w 0 :=
  fun hw ↦ not_schwarzDifferentiableAt_abs_zero ⟨w, hw⟩

/-- `Real.signedSq` has Schwarz second derivative `0` at `0` by oddness. -/
theorem hasSchwarzDerivAt_signedSq_zero : HasSchwarzDerivAt Real.signedSq 0 0 :=
  HasSchwarzDerivAt.of_eventually_odd <| Filter.Eventually.of_forall fun h ↦ by
    simp

/-- `deriv Real.signedSq` is not classically differentiable at `0`. -/
theorem not_differentiableAt_deriv_signedSq_zero :
    ¬ DifferentiableAt ℝ (deriv Real.signedSq) 0 := by
  intro hd
  have hderiv : deriv Real.signedSq = fun x ↦ 2 * |x| := funext Real.deriv_signedSq
  rw [hderiv] at hd
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    simpa [Function.comp_def] using hd.const_mul (2 : ℝ)⁻¹
  exact not_differentiableAt_abs_zero habs

/-- `Real.signedSq` is not $C^2$ at `0`, despite being $C^1$ on `ℝ` and having Schwarz second
derivative `0` at `0`. -/
theorem not_contDiffAt_two_signedSq_zero : ¬ ContDiffAt ℝ 2 Real.signedSq 0 := by
  intro hc2
  exact not_differentiableAt_deriv_signedSq_zero
    ((hc2.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))

/-- `Real.signedSq` (`x ↦ x * |x|`) is not globally $C^2$ on `ℝ`, despite being globally $C^1$. -/
theorem not_contDiff_two_signedSq : ¬ ContDiff ℝ 2 Real.signedSq :=
  fun hc2 ↦ not_contDiffAt_two_signedSq_zero hc2.contDiffAt

/-- The singleton indicator `(Set.singleton (0 : ℝ)).indicator (1 : ℝ → ℝ)` has symmetric derivative
`0` at `0`. -/
theorem hasSymmDerivAt_indicator_singleton_zero :
    HasSymmDerivAt ((Set.singleton (0 : ℝ)).indicator (1 : ℝ → ℝ)) 0 0 := by
  refine HasSymmDerivAt.of_eventually_even <| Filter.Eventually.of_forall fun h ↦ ?_
  rw [zero_add, zero_sub]
  by_cases hh : h = 0
  · simp [hh]
  · have h1 : h ∉ Set.singleton (0 : ℝ) := hh
    have h2 : -h ∉ Set.singleton (0 : ℝ) := neg_ne_zero.mpr hh
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- Combined separation witness for the `{0}`-indicator at `0`: `(Set.singleton (0 : ℝ)).indicator
(1 : ℝ → ℝ)` has symmetric derivative `0` at `0`, yet is not continuous at `0`. -/
theorem hasSymmDerivAt_and_not_continuousAt_indicator_singleton_zero :
    HasSymmDerivAt ((Set.singleton (0 : ℝ)).indicator (1 : ℝ → ℝ)) 0 0 ∧
      ¬ ContinuousAt ((Set.singleton (0 : ℝ)).indicator (1 : ℝ → ℝ)) 0 :=
  ⟨hasSymmDerivAt_indicator_singleton_zero, not_continuousAt_indicator_singleton_zero⟩

/-- Positive witness for `SymmDifferentiableAt` with nonzero derivative: `id : ℝ → ℝ` has symmetric
derivative `1` at every `x : ℝ`. -/
theorem symmDifferentiableAt_id (x : ℝ) : SymmDifferentiableAt (id : ℝ → ℝ) x :=
  (hasDerivAt_id x).hasSymmDerivAt.symmDifferentiableAt

/-- Negative witness for `SymmDifferentiableAt`: the Heaviside step indicator
`(Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)` is not symmetrically differentiable at `0`. -/
theorem not_symmDifferentiableAt_indicator_Ici_zero :
    ¬ SymmDifferentiableAt ((Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) 0 := by
  rintro ⟨v, hv⟩
  rw [hasSymmDerivAt_iff_tendsto_nhdsGT] at hv
  have htend : Filter.Tendsto
      (symmDiffQuot ((Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) 0) (𝓝[>] 0) atTop := by
    refine (tendsto_inv_nhdsGT_zero.const_mul_atTop (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)).congr'
      ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [symmDiffQuot_apply, zero_add, zero_sub, Set.indicator_of_mem (Set.mem_Ici.mpr hh.le),
      Set.indicator_of_notMem (Set.notMem_Ici.mpr (neg_lt_zero.mpr hh)), Pi.one_apply, sub_zero,
      smul_eq_mul, mul_one, mul_inv]
  exact not_tendsto_nhds_of_tendsto_atTop htend v hv

/-- Negative witness for `HasSymmDerivAt`: no real number `v` is a symmetric derivative of the
Heaviside step indicator `(Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)` at `0`. -/
theorem not_hasSymmDerivAt_indicator_Ici_zero (v : ℝ) :
    ¬ HasSymmDerivAt ((Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) v 0 :=
  fun hv ↦ not_symmDifferentiableAt_indicator_Ici_zero ⟨v, hv⟩

/-- Non-zero positive witness: `fun x : ℝ ↦ x ^ 2` has Schwarz second derivative `2` at every
`x : ℝ`. -/
theorem hasSchwarzDerivAt_sq (x : ℝ) : HasSchwarzDerivAt (fun t : ℝ ↦ t ^ 2) 2 x := by
  rw [hasSchwarzDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  rw [schwarzDiffQuot_apply, smul_eq_mul, smul_eq_mul]
  field_simp [hh2]
  ring

/-- Positive witness for `SchwarzDifferentiableAt`: `fun t : ℝ ↦ t ^ 2` is Schwarz
second-differentiable at every `x : ℝ`. -/
theorem schwarzDifferentiableAt_sq (x : ℝ) : SchwarzDifferentiableAt (fun t : ℝ ↦ t ^ 2) x :=
  (hasSchwarzDerivAt_sq x).schwarzDifferentiableAt

/-- At every `x : ℝ`, the Schwarz second derivative of `fun t : ℝ ↦ t ^ 2` equals `2`. -/
@[simp]
theorem schwarzDeriv_sq (x : ℝ) : schwarzDeriv (fun t : ℝ ↦ t ^ 2) x = 2 :=
  (hasSchwarzDerivAt_sq x).schwarzDeriv

/-- Non-degeneracy witness: `schwarzDeriv (fun t : ℝ ↦ t ^ 2) 0 ≠ 0`. -/
theorem schwarzDeriv_sq_zero_ne_zero : schwarzDeriv (fun t : ℝ ↦ t ^ 2) 0 ≠ 0 := by
  rw [schwarzDeriv_sq]; norm_num

end Witnesses

end PaperLib
