module

public import PaperLib.Analysis.Complex.PeriodicCauchy.Basic
public import Mathlib.Order.Filter.ZeroAndBoundedAtFilter

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.Removability.Basic

/-!
# Painlevé Gluing, Periodic Liouville Rigidity, Maximum Modulus, and Contour Deformation

Riemann--Hilbert, Liouville, maximum modulus, trigonometric-polynomial growth, and contour
deformation API built on `PaperLib.Analysis.Complex.PeriodicCauchy.Basic`:

1. **Painlevé gluing and periodic Liouville rigidity**: straight-line Morera gluing across
   `{z.im = y₀}`, boundedness/constancy of `2 * π`-periodic entire maps bounded at `±∞ i`, and
   uniqueness for the homogeneous periodic line Riemann--Hilbert problem.
2. **Periodic half-plane maximum modulus principle**: upper and lower closed half-plane bounds.
3. **Growth-controlled periodic entire theorem**: characterization as degree-`≤ n` trigonometric
   polynomials and `a n ± I * b n` asymptotics.
4. **Horizontal contour deformation, analytic jump, and strip bounds**: horizontal invariance,
   strip Cauchy formula, analytic continuation of `Complex.periodicCauchyTransform`, outward/inward
   strip deformation, analytic Sokhotski--Plemelj jump for `Complex.stripBoundaryCauchy`, and
   uniform off-contour bounds.
5. **Evaluation and sharpness witnesses**.

## Main declarations

* `Complex.differentiableOn_periodic_of_continuousOn_im_ne`,
  `Complex.bounded_of_differentiable_periodic_boundedAtFilter`,
  `Complex.eq_const_of_differentiable_periodic_bounded`,
  `Complex.eq_const_of_differentiable_periodic_tendsto_im_atTop`,
  `Complex.eq_const_of_differentiable_periodic_tendsto_im_atBot`,
  `Complex.eq_zero_of_periodicLineRHP_homog`.
* `Complex.norm_le_of_differentiableOn_periodic_im_ge`,
  `Complex.norm_le_of_differentiableOn_periodic_im_le`.
* `Complex.exists_trigSum_of_differentiable_periodic_div_cos_bounded`,
  `Complex.trigSum_div_cos_tendsto_im_atTop`, `Complex.trigSum_div_cos_tendsto_im_atBot`,
  `Complex.trigSum_div_cos_tendsto`, `Complex.eq_coeff_of_trigSum_div_cos_tendsto`.
* `Complex.integral_horizontal_eq_of_differentiableOn`,
  `Complex.periodicLineCauchyTransform_sub_eq_of_differentiableOn`,
  `Complex.stripBoundaryCauchy_eq_of_differentiableOn`,
  `Complex.periodicCauchyTransform_analytic_extension`,
  `Complex.stripBoundaryCauchy_eq_of_analytic_outward`,
  `Complex.stripBoundaryCauchy_eq_of_analytic_inward`,
  `Complex.stripBoundaryCauchy_analytic_jump`, `Complex.norm_stripBoundaryCauchy_le`.

## References

* Huili Han, Hua Liu, Yufeng Wang, *The Strong Asymptotic Analysis of the first kind Orthogonal
  Trigonometric Polynomial*, arXiv:2103.03601 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Real Interval

namespace Complex

/-! ### Part 1: Painlevé Gluing and Periodic Liouville Rigidity -/

section PainleveLiouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private lemma exists_periodic_shift_re_mem_Icc {f : ℂ → E}
    (hper : Function.Periodic f (2 * Real.pi)) (z : ℂ) :
    ∃ w : ℂ, w.re ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ w.im = z.im ∧ f w = f z := by
  let k : ℤ := ⌊z.re / (2 * Real.pi)⌋
  have hlo := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (z.re / (2 * Real.pi)))
  have hhi := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (z.re / (2 * Real.pi)))
  refine ⟨z - (k : ℂ) * (2 * Real.pi), ⟨?_, ?_⟩, by simp, ?_⟩
  · simp [sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im]; linarith
  · simp [sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im]; linarith
  · rw [show z - (k : ℂ) * (2 * Real.pi) = z + ((-k : ℤ) : ℂ) * (2 * Real.pi) by push_cast; ring]
    simpa [zsmul_eq_mul] using hper.int_mul (-k) z

omit [NormedSpace ℂ E] in
private lemma boundedAtFilter_im_forall_norm_le {f : ℂ → E}
    (htop : BoundedAtFilter (Filter.comap Complex.im Filter.atTop) f)
    (hbot : BoundedAtFilter (Filter.comap Complex.im Filter.atBot) f) :
    (∃ C₁ R₁ : ℝ, ∀ z : ℂ, R₁ ≤ z.im → ‖f z‖ ≤ C₁) ∧
      (∃ C₂ R₂ : ℝ, ∀ z : ℂ, z.im ≤ R₂ → ‖f z‖ ≤ C₂) := by
  obtain ⟨C₁, hC₁⟩ := htop.bound; obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (eventually_comap.mp hC₁)
  obtain ⟨C₂, hC₂⟩ := hbot.bound; obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (eventually_comap.mp hC₂)
  exact ⟨⟨C₁, R₁, fun z hz ↦ by simpa using hR₁ z.im hz z rfl⟩,
    ⟨C₂, R₂, fun z hz ↦ by simpa using hR₂ z.im hz z rfl⟩⟩

omit [NormedSpace ℂ E] in
private lemma bounded_on_im_ge_of_continuousOn_periodic {r : ℝ} {f : ℂ → E}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : ContinuousOn f {z : ℂ | r ≤ z.im})
    (htop : BoundedAtFilter (Filter.comap Complex.im Filter.atTop) f) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, r ≤ z.im → ‖f z‖ ≤ B := by
  obtain ⟨C₁, hC₁⟩ := htop.bound; obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (eventually_comap.mp hC₁)
  let R₁ : ℝ := max R₀ r
  let K : Set ℂ := Set.Icc (0 : ℝ) (2 * Real.pi) ×ℂ Set.Icc r R₁
  have hK_ne : K.Nonempty := ⟨(r : ℂ) * Complex.I,
    Complex.mem_reProdIm.mpr ⟨⟨by simp, by simp [Real.two_pi_pos.le]⟩, ⟨by simp, by simp [R₁]⟩⟩⟩
  obtain ⟨w₀, _, hw₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn hK_ne
    (hcont.mono fun w (hw : w ∈ K) ↦ hw.2.1).norm
  refine ⟨max 1 (max C₁ ‖f w₀‖), by positivity, fun z hz ↦ ?_⟩
  obtain ⟨w, hwre, hwim, hfw⟩ := exists_periodic_shift_re_mem_Icc hper z
  rw [← hfw]
  rcases le_total w.im R₁ with hwle | hwge
  · exact (hw₀ ⟨hwre, hwim ▸ hz, hwle⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hb := hR₀ w.im ((le_max_left R₀ r).trans hwge) w rfl
    simp only [Pi.one_apply, norm_one, mul_one] at hb
    exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- **Painlevé gluing across a horizontal line**: if `f : ℂ → E` is continuous on an
open set `Ω` and complex differentiable on `Ω ∩ {z | z.im ≠ y₀}`, then `f` is complex
differentiable on all of `Ω`. -/
theorem differentiableOn_periodic_of_continuousOn_im_ne [CompleteSpace E]
    {Ω : Set ℂ} {y₀ : ℝ} {f : ℂ → E} (hΩ : IsOpen Ω) (hcont : ContinuousOn f Ω)
    (hdiff : DifferentiableOn ℂ f (Ω ∩ {z : ℂ | z.im ≠ y₀})) : DifferentiableOn ℂ f Ω :=
  TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_im_eq hΩ hcont
    (by rwa [Set.sdiff_eq])

/-- An entire `2 * π`-periodic function bounded along both `comap im atTop` and `comap im atBot`
is bounded on all of `ℂ`. -/
theorem bounded_of_differentiable_periodic_boundedAtFilter {f : ℂ → E}
    (hf : Differentiable ℂ f) (hper : Function.Periodic f (2 * Real.pi))
    (htop : BoundedAtFilter (Filter.comap Complex.im Filter.atTop) f)
    (hbot : BoundedAtFilter (Filter.comap Complex.im Filter.atBot) f) :
    Bornology.IsBounded (Set.range f) := by
  obtain ⟨⟨C₁, R₁, hR₁⟩, ⟨C₂, R₂, hR₂⟩⟩ := boundedAtFilter_im_forall_norm_le htop hbot
  let lo : ℝ := min R₂ R₁; let hi : ℝ := max R₂ R₁
  let K : Set ℂ := Set.Icc (0 : ℝ) (2 * Real.pi) ×ℂ Set.Icc lo hi
  have hK_ne : K.Nonempty := ⟨(lo : ℂ) * Complex.I, Complex.mem_reProdIm.mpr
    ⟨⟨by simp, by simp [Real.two_pi_pos.le]⟩, ⟨by simp, by simp [lo, hi]⟩⟩⟩
  obtain ⟨w₀, _, hw₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn hK_ne
    hf.continuous.continuousOn.norm
  refine isBounded_iff_forall_norm_le.mpr ⟨max C₁ (max C₂ ‖f w₀‖), ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨w, hwre, _, hfw⟩ := exists_periodic_shift_re_mem_Icc hper z
  rw [← hfw]
  rcases le_total w.im lo with hwlo | hwloh
  · exact (hR₂ w (hwlo.trans (min_le_left _ _))).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rcases le_total w.im hi with hwhi | hwhih
    · exact (hw₀ ⟨hwre, hwloh, hwhi⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hR₁ w ((le_max_right R₂ R₁).trans hwhih)).trans (le_max_left _ _)

/-- **Periodic Liouville theorem**: an entire `2 * π`-periodic function bounded along both
`comap im atTop` and `comap im atBot` is constant. -/
theorem eq_const_of_differentiable_periodic_bounded {f : ℂ → E}
    (hf : Differentiable ℂ f) (hper : Function.Periodic f (2 * Real.pi))
    (htop : BoundedAtFilter (Filter.comap Complex.im Filter.atTop) f)
    (hbot : BoundedAtFilter (Filter.comap Complex.im Filter.atBot) f) :
    ∃ c : E, ∀ z : ℂ, f z = c :=
  hf.exists_const_forall_eq_of_bounded
    (bounded_of_differentiable_periodic_boundedAtFilter hf hper htop hbot)

private lemma neBot_comap_im_atTop : Filter.NeBot (Filter.comap Complex.im Filter.atTop) :=
  Filter.comap_neBot fun _ hs ↦ let ⟨r, hr⟩ := Filter.mem_atTop_sets.mp hs
    ⟨(r : ℂ) * Complex.I, by simpa using hr r le_rfl⟩

private lemma neBot_comap_im_atBot : Filter.NeBot (Filter.comap Complex.im Filter.atBot) :=
  Filter.comap_neBot fun _ hs ↦ let ⟨r, hr⟩ := Filter.mem_atBot_sets.mp hs
    ⟨(r : ℂ) * Complex.I, by simpa using hr r le_rfl⟩

omit [NormedSpace ℂ E] in
private lemma tendsto_boundedAtFilter {l : Filter ℂ} {f : ℂ → E} {c : E}
    (hlim : Tendsto f l (𝓝 c)) : BoundedAtFilter l f := by
  rw [BoundedAtFilter, Asymptotics.isBigO_iff]; refine ⟨‖c‖ + 1, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp hlim) 1 one_pos] with z hz
  have h1 : ‖f z‖ ≤ ‖f z - c‖ + ‖c‖ := by simpa using norm_add_le (f z - c) c
  have h2 : ‖f z - c‖ < 1 := by simpa [dist_eq_norm] using hz
  simpa using by linarith

/-- **Periodic Liouville theorem with upper vertical limit**: an entire `2 * π`-periodic map
converging to `c` along `comap im atTop` and bounded along `comap im atBot` equals `c`
everywhere. -/
theorem eq_const_of_differentiable_periodic_tendsto_im_atTop {f : ℂ → E} {c : E}
    (hf : Differentiable ℂ f) (hper : Function.Periodic f (2 * Real.pi))
    (htop : Tendsto f (Filter.comap Complex.im Filter.atTop) (𝓝 c))
    (hbot : BoundedAtFilter (Filter.comap Complex.im Filter.atBot) f) (z : ℂ) : f z = c := by
  obtain ⟨c', hc'⟩ := eq_const_of_differentiable_periodic_bounded hf hper
    (tendsto_boundedAtFilter htop) hbot
  have : Filter.NeBot (Filter.comap Complex.im Filter.atTop) := neBot_comap_im_atTop
  rw [hc' z, tendsto_nhds_unique (tendsto_const_nhds.congr (fun w ↦ (hc' w).symm)) htop]

/-- **Periodic Liouville theorem with lower vertical limit**: an entire `2 * π`-periodic map
bounded along `comap im atTop` and converging to `c` along `comap im atBot` equals `c`
everywhere. -/
theorem eq_const_of_differentiable_periodic_tendsto_im_atBot {f : ℂ → E} {c : E}
    (hf : Differentiable ℂ f) (hper : Function.Periodic f (2 * Real.pi))
    (htop : BoundedAtFilter (Filter.comap Complex.im Filter.atTop) f)
    (hbot : Tendsto f (Filter.comap Complex.im Filter.atBot) (𝓝 c)) (z : ℂ) : f z = c := by
  obtain ⟨c', hc'⟩ := eq_const_of_differentiable_periodic_bounded hf hper
    htop (tendsto_boundedAtFilter hbot)
  have : Filter.NeBot (Filter.comap Complex.im Filter.atBot) := neBot_comap_im_atBot
  rw [hc' z, tendsto_nhds_unique (tendsto_const_nhds.congr (fun w ↦ (hc' w).symm)) hbot]

omit [NormedSpace ℂ E] in
private lemma periodic_upper_limit_of_periodic {y₀ : ℝ} {f : ℂ → E} {fPlus : ℝ → E}
    (hper : Function.Periodic f (2 * Real.pi))
    (hfPlus_lim : ∀ x : ℝ, Tendsto f (𝓝[{z : ℂ | y₀ < z.im}] ((x : ℂ) + (y₀ : ℂ) * Complex.I))
      (𝓝 (fPlus x))) : Function.Periodic fPlus (2 * Real.pi) := fun x ↦ by
  let p : ℂ := ((x + 2 * Real.pi : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I
  have hshift : Tendsto (fun w : ℂ ↦ w - (2 * Real.pi : ℝ))
      (𝓝[{z : ℂ | y₀ < z.im}] p) (𝓝[{z : ℂ | y₀ < z.im}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw; simpa⟩
    rw [show ((x : ℂ) + (y₀ : ℂ) * Complex.I) = p - (2 * Real.pi : ℝ) by dsimp [p]; push_cast; ring]
    exact (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto f (𝓝[{z : ℂ | y₀ < z.im}] p) (𝓝 (fPlus x)) :=
    ((hfPlus_lim x).comp hshift).congr fun w ↦ by
      dsimp only [Function.comp_def]
      conv_rhs => rw [show w = (w - (2 * Real.pi : ℝ)) + 2 * Real.pi by push_cast; ring, hper]
  have hne : Filter.NeBot (𝓝[{z : ℂ | y₀ < z.im}] p) :=
    mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun ε hε ↦
      ⟨((x + 2 * Real.pi : ℝ) : ℂ) + ((y₀ + ε / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hε], by
        rw [dist_eq_norm, show p - (((x + 2 * Real.pi : ℝ) : ℂ) +
            ((y₀ + ε / 2 : ℝ) : ℂ) * Complex.I) = -((ε / 2 : ℝ) : ℂ) * Complex.I by
              dsimp [p]; push_cast; ring,
          norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (half_pos hε).le]; linarith⟩
  exact tendsto_nhds_unique (hfPlus_lim (x + 2 * Real.pi)) hlim2

/-- **Homogeneous periodic line Riemann--Hilbert uniqueness theorem**: if `f : ℂ → E` is
`2 * π`-periodic, complex differentiable off `{z | z.im = y₀}`, has continuous matching upper and
lower boundary limits `fPlus x = fMinus x` along `x + y₀ * I`, and tends to `0` along both
`comap im atTop` and `comap im atBot`, then `f z = 0` for all `z` with `z.im ≠ y₀`. -/
theorem eq_zero_of_periodicLineRHP_homog [CompleteSpace E] {y₀ : ℝ} {f : ℂ → E}
    {fPlus fMinus : ℝ → E} (hper : Function.Periodic f (2 * Real.pi))
    (hdiff : DifferentiableOn ℂ f {z : ℂ | z.im ≠ y₀}) (hfPlus_cont : Continuous fPlus)
    (hfPlus_lim : ∀ x : ℝ, Tendsto f (𝓝[{z : ℂ | y₀ < z.im}] ((x : ℂ) + (y₀ : ℂ) * Complex.I))
      (𝓝 (fPlus x)))
    (hfMinus_lim : ∀ x : ℝ, Tendsto f (𝓝[{z : ℂ | z.im < y₀}] ((x : ℂ) + (y₀ : ℂ) * Complex.I))
      (𝓝 (fMinus x)))
    (hjump : ∀ x : ℝ, fPlus x = fMinus x)
    (htop : Tendsto f (Filter.comap Complex.im Filter.atTop) (𝓝 0))
    (hbot : Tendsto f (Filter.comap Complex.im Filter.atBot) (𝓝 0))
    {z : ℂ} (hz : z.im ≠ y₀) : f z = 0 := by
  let g : ℂ → E := fun w ↦ if w.im = y₀ then fPlus w.re else f w
  have hg_off : ∀ w : ℂ, w.im ≠ y₀ → g w = f w := fun w hw ↦ ite_eq_right hw
  have hfPlus_per := periodic_upper_limit_of_periodic hper hfPlus_lim
  have hg_per : Function.Periodic g (2 * Real.pi) := fun w ↦ by
    by_cases hw : w.im = y₀
    · have hw' : (w + 2 * Real.pi).im = y₀ := by simpa using hw
      simp only [g, hw', ↓reduceIte, hw, add_re]; simpa using hfPlus_per w.re
    · have hw' : (w + 2 * Real.pi).im ≠ y₀ := by simpa using hw
      simp only [g, hw', ↓reduceIte, hw]; exact hper w
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun z₀ ↦ by
    by_cases hz₀ : z₀.im = y₀
    · rw [Metric.continuousAt_iff]; intro ε hε
      have hz₀_eq : (z₀.re : ℂ) + (y₀ : ℂ) * Complex.I = z₀ := by apply Complex.ext <;> simp [hz₀]
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hfPlus_cont.continuousAt ε hε
      have hp := (Metric.tendsto_nhdsWithin_nhds.mp (hfPlus_lim z₀.re)) ε hε
      rw [hz₀_eq] at hp; obtain ⟨δ₂, hδ₂, h2⟩ := hp
      have hm := (Metric.tendsto_nhdsWithin_nhds.mp (hfMinus_lim z₀.re)) ε hε
      rw [hz₀_eq, ← hjump z₀.re] at hm; obtain ⟨δ₃, hδ₃, h3⟩ := hm
      refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun w hw ↦ ?_⟩
      rw [show g z₀ = fPlus z₀.re from ite_eq_left hz₀]
      rcases lt_trichotomy w.im y₀ with hwlt | hweq | hwgt
      · exact hg_off w hwlt.ne ▸ h3 hwlt (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      · simp only [g, hweq, ↓reduceIte]
        have hlt : ‖w - z₀‖ < δ₁ :=
          (by simpa [dist_eq_norm] using hw : ‖w - z₀‖ < min δ₁ (min δ₂ δ₃)).trans_le
            (min_le_left _ _)
        exact h1 (by simpa [Real.dist_eq] using (Complex.abs_re_le_norm (w - z₀)).trans_lt hlt)
      · exact hg_off w hwgt.ne' ▸ h2 hwgt (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    · have hopen : IsOpen {w : ℂ | w.im ≠ y₀} := isOpen_ne.preimage Complex.continuous_im
      exact (hdiff.continuousOn.continuousAt (hopen.mem_nhds hz₀)).congr
        (Eventually.mono (hopen.mem_nhds hz₀) fun w hw ↦ (hg_off w hw).symm)
  have hg_diff : Differentiable ℂ g := differentiableOn_univ.mp <|
    differentiableOn_periodic_of_continuousOn_im_ne isOpen_univ hg_cont.continuousOn
      ((hdiff.congr fun w (hw : w.im ≠ y₀) ↦ hg_off w hw).mono fun _ hw ↦ hw.2)
  rw [← hg_off z hz]
  exact eq_const_of_differentiable_periodic_tendsto_im_atTop hg_diff hg_per
    (htop.congr' (Eventually.mono (preimage_mem_comap (Ioi_mem_atTop y₀)) fun w hw ↦
      (hg_off w (ne_of_gt hw)).symm))
    (tendsto_boundedAtFilter (hbot.congr' (Eventually.mono
      (preimage_mem_comap (Iio_mem_atBot y₀)) fun w hw ↦ (hg_off w (ne_of_lt hw)).symm))) z

end PainleveLiouville

/-! ### Part 2: Periodic Half-Plane Maximum Modulus Principle -/

section HalfPlaneMaxModulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma norm_exp_I_mul_ofReal_smul {r ε : ℝ} {f : ℂ → E} (z : ℂ) :
    ‖Complex.exp (Complex.I * (ε : ℂ) * (z - (r : ℂ) * Complex.I)) • f z‖ =
      Real.exp (-(ε * (z.im - r))) * ‖f z‖ := by
  rw [norm_smul, Complex.norm_exp]; congr 1; simp [Complex.mul_re]

/-- **Periodic upper half-plane maximum modulus principle**: if `f : ℂ → E` is `2 * π`-periodic,
continuous on `{z | r ≤ z.im}`, complex differentiable on `{z | r < z.im}`, bounded along
`comap im atTop`, and bounded in norm by `M` along `{x + r * I | x ∈ [0, 2 * π]}`, then
`‖f z‖ ≤ M` on the entire closed upper half-plane `{z | r ≤ z.im}`. -/
theorem norm_le_of_differentiableOn_periodic_im_ge {r M : ℝ} {f : ℂ → E}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : ContinuousOn f {z : ℂ | r ≤ z.im})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | r < z.im})
    (htop : BoundedAtFilter (Filter.comap Complex.im Filter.atTop) f)
    (hbdy : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖f ((x : ℂ) + (r : ℂ) * Complex.I)‖ ≤ M)
    {z : ℂ} (hz : r ≤ z.im) : ‖f z‖ ≤ M := by
  have hbdy_all (x : ℝ) : ‖f ((x : ℂ) + (r : ℂ) * Complex.I)‖ ≤ M := by
    obtain ⟨w, hwre, hwim, hfw⟩ :=
      exists_periodic_shift_re_mem_Icc hper ((x : ℂ) + (r : ℂ) * Complex.I)
    exact hfw ▸ (by apply Complex.ext <;> simp [hwim] :
      w = (w.re : ℂ) + (r : ℂ) * Complex.I) ▸ hbdy w.re hwre
  rcases hz.eq_or_lt with hzeq | hzlt
  · exact (by apply Complex.ext <;> simp [hzeq] : z = (z.re : ℂ) + (r : ℂ) * Complex.I) ▸
      hbdy_all z.re
  obtain ⟨B, hBpos, hB⟩ := bounded_on_im_ge_of_continuousOn_periodic hper hcont htop
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let M' : ℝ := M + δ / 2
  have hM'pos : 0 < M' := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hbdy_all 0); dsimp [M']; linarith
  have hlt_eps (ε : ℝ) (hε : 0 < ε) : ‖f z‖ ≤ Real.exp (ε * (z.im - r)) * M' := by
    let g : ℂ → E := fun w ↦ Complex.exp (Complex.I * (ε : ℂ) * (w - (r : ℂ) * Complex.I)) • f w
    let R : ℝ := max (z.im + 1) (r - Real.log (M' / B) / ε + 1)
    have hRz : z.im < R := lt_of_lt_of_le (lt_add_one z.im) (le_max_left _ _)
    have hrR : r < R := hzlt.trans hRz
    have hR_bound : Real.exp (-(ε * (R - r))) * B ≤ M' := by
      have hexp : Real.exp (-(ε * (R - r))) ≤ M' / B := by
        rw [← Real.exp_log (div_pos hM'pos hBpos), Real.exp_le_exp]
        have hRge : r - Real.log (M' / B) / ε ≤ R :=
          le_trans (le_add_of_nonneg_right (zero_le_one (α := ℝ))) (le_max_right _ _)
        have hmul := mul_le_mul_of_nonneg_left
          (by linarith : -(Real.log (M' / B) / ε) ≤ R - r) hε.le
        rw [mul_neg, mul_div_cancel₀ _ hε.ne'] at hmul; linarith
      calc Real.exp (-(ε * (R - r))) * B ≤ (M' / B) * B := mul_le_mul_of_nonneg_right hexp hBpos.le
        _ = M' := div_mul_cancel₀ M' hBpos.ne'
    let K : Set ℂ := Set.Icc (0 : ℝ) (2 * Real.pi) ×ℂ Set.Icc r R
    have hg_cont : ContinuousOn g {w : ℂ | r ≤ w.im} :=
      (Complex.continuous_exp.comp (by fun_prop)).continuousOn.smul hcont
    obtain ⟨w₀, hw₀K, hw₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn
      (⟨(r : ℂ) * Complex.I, Complex.mem_reProdIm.mpr
        ⟨⟨by simp, by simp [Real.two_pi_pos.le]⟩, ⟨by simp, by simp [hrR.le]⟩⟩⟩ : K.Nonempty)
      (hg_cont.mono fun w (hw : w ∈ K) ↦ hw.2.1).norm
    have hgz_le : ‖g z‖ ≤ ‖g w₀‖ := by
      obtain ⟨w, hwre, hwim, hfw⟩ := exists_periodic_shift_re_mem_Icc hper z
      have hgw : ‖g w‖ = ‖g z‖ := by simp only [g, norm_exp_I_mul_ofReal_smul]; rw [hwim, hfw]
      exact hgw ▸ hw₀ ⟨hwre, hwim ▸ hz, hwim ▸ hRz.le⟩
    have hw₀_le : ‖g w₀‖ ≤ M' := by
      rcases eq_or_lt_of_le hw₀K.2.1 with hw₀r | hw₀gt
      · rw [norm_exp_I_mul_ofReal_smul, ← hw₀r, sub_self, mul_zero, neg_zero, Real.exp_zero,
          one_mul]
        exact (by apply Complex.ext <;> simp [hw₀r] : w₀ = (w₀.re : ℂ) + (r : ℂ) * Complex.I) ▸
          (hbdy_all w₀.re).trans (by dsimp [M']; linarith)
      · rcases eq_or_lt_of_le hw₀K.2.2 with hw₀R | hw₀lt
        · rw [norm_exp_I_mul_ofReal_smul, hw₀R]
          exact (mul_le_mul_of_nonneg_left (hB w₀ hw₀K.2.1) (Real.exp_pos _).le).trans hR_bound
        · let U : Set ℂ := {w : ℂ | r < w.im ∧ w.im < R}
          have hw₀_max : IsMaxOn (norm ∘ g) U w₀ := fun u hu ↦ by
            obtain ⟨u', hu're, hu'im, hfu'⟩ := exists_periodic_shift_re_mem_Icc hper u
            have hgu : ‖g u‖ = ‖g u'‖ := by
              simp only [g, norm_exp_I_mul_ofReal_smul]; rw [hu'im, hfu']
            calc ‖g u‖ = ‖g u'‖ := hgu
              _ ≤ ‖g w₀‖ := hw₀ ⟨hu're, hu'im ▸ hu.1.le, hu'im ▸ hu.2.le⟩
          have hrI_mem : (r : ℂ) * Complex.I ∈ closure U :=
            Metric.mem_closure_iff.mpr fun η hη ↦ by
              let t : ℝ := min ((R - r) / 2) (η / 2)
              have ht : 0 < t := lt_min (half_pos (sub_pos.mpr hrR)) (half_pos hη)
              refine ⟨((r + t : ℝ) : ℂ) * Complex.I,
                ⟨by simp [ht], by simp; linarith [min_le_left ((R - r) / 2) (η / 2)]⟩, ?_⟩
              rw [dist_eq_norm, show (r : ℂ) * Complex.I - ((r + t : ℝ) : ℂ) * Complex.I =
                  -((t : ℂ) * Complex.I) by push_cast; ring,
                norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_of_nonneg ht.le]
              exact (min_le_right _ _).trans_lt (half_lt_self hη)
          have hcl_sub : closure U ⊆ {w : ℂ | r ≤ w.im} :=
            (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.mpr
              fun _ hw ↦ hw.1.le
          have heq := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
            ((convex_halfSpace_im_gt r).inter (convex_halfSpace_im_lt R)).isPreconnected
            ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const))
            ⟨(Differentiable.comp Complex.differentiable_exp (by fun_prop)).differentiableOn.smul
              (hdiff.mono fun _ hw ↦ hw.1), hg_cont.mono hcl_sub⟩
            ⟨hw₀gt, hw₀lt⟩ hw₀_max hrI_mem
          change ‖g ((r : ℂ) * Complex.I)‖ = ‖g w₀‖ at heq
          rw [← heq, show (r : ℂ) * Complex.I = ((0 : ℝ) : ℂ) + (r : ℂ) * Complex.I by simp,
            norm_exp_I_mul_ofReal_smul]
          simpa using (hbdy_all 0).trans (by dsimp [M']; linarith)
    have hgz_M' : Real.exp (-(ε * (z.im - r))) * ‖f z‖ ≤ M' := by
      simpa [g, norm_exp_I_mul_ofReal_smul] using hgz_le.trans hw₀_le
    calc ‖f z‖ = Real.exp (ε * (z.im - r)) * (Real.exp (-(ε * (z.im - r))) * ‖f z‖) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (ε * (z.im - r)) * M' := mul_le_mul_of_nonneg_left hgz_M' (Real.exp_pos _).le
  have htend : Tendsto (fun ε : ℝ ↦ Real.exp (ε * (z.im - r)) * M') (𝓝[>] 0) (𝓝 M') := by
    simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
      Real.exp (ε * (z.im - r)) * M').continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  exact (ge_of_tendsto htend (eventually_nhdsWithin_of_forall hlt_eps)).trans_lt
    (by dsimp [M']; linarith)

/-- **Periodic lower half-plane maximum modulus principle**: if `f : ℂ → E` is `2 * π`-periodic,
continuous on `{z | z.im ≤ r}`, complex differentiable on `{z | z.im < r}`, bounded along
`comap im atBot`, and bounded in norm by `M` along `{x + r * I | x ∈ [0, 2 * π]}`, then
`‖f z‖ ≤ M` on the entire closed lower half-plane `{z | z.im ≤ r}`. -/
theorem norm_le_of_differentiableOn_periodic_im_le {r M : ℝ} {f : ℂ → E}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : ContinuousOn f {z : ℂ | z.im ≤ r})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | z.im < r})
    (hbot : BoundedAtFilter (Filter.comap Complex.im Filter.atBot) f)
    (hbdy : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖f ((x : ℂ) + (r : ℂ) * Complex.I)‖ ≤ M)
    {z : ℂ} (hz : z.im ≤ r) : ‖f z‖ ≤ M := by
  let f₁ : ℂ → E := fun w ↦ f (-w)
  have hper₁ : Function.Periodic f₁ (2 * Real.pi) := fun w ↦ by
    dsimp [f₁]; rw [neg_add, ← sub_eq_add_neg, hper.sub_eq]
  have hneg : Tendsto (fun w : ℂ ↦ -w) (Filter.comap Complex.im Filter.atTop)
      (Filter.comap Complex.im Filter.atBot) := tendsto_comap_iff.mpr
    (by simpa only [Function.comp_def, Complex.neg_im] using
      (tendsto_neg_atTop_atBot (G := ℝ)).comp tendsto_comap)
  have hbdy₁ : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖f₁ ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)‖ ≤ M := fun x hx ↦ by
    dsimp [f₁]
    rw [← hper _, show -((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) + 2 * (Real.pi : ℂ) =
        (((2 * Real.pi - x : ℝ) : ℂ) + (r : ℂ) * Complex.I) by push_cast; ring]
    exact hbdy (2 * Real.pi - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa [f₁] using norm_le_of_differentiableOn_periodic_im_ge hper₁
    (hcont.comp continuous_neg.continuousOn fun w (hw : -r ≤ w.im) ↦ by
      change (-w).im ≤ r; simpa using neg_le.mp hw)
    (hdiff.comp differentiable_neg.differentiableOn fun w (hw : -r < w.im) ↦ by
      change (-w).im < r; simpa using neg_lt.mp hw)
    (hbot.comp_tendsto hneg) hbdy₁ (z := -z) (by simp; linarith)

end HalfPlaneMaxModulus

/-! ### Part 3: Growth-Controlled Periodic Entire Theorem -/

section TrigPolynomialGrowth

private lemma cos_nat_mul_ne_zero_of_im_ne_zero {n : ℕ} {z : ℂ} (hz : z.im ≠ 0) :
    Complex.cos ((n : ℂ) * z) ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  intro h0; rw [Complex.cos_eq_zero_iff] at h0; obtain ⟨k, hk⟩ := h0
  have him : ((n : ℂ) * z).im = 0 := by rw [hk]; simp
  simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero] at him
  exact hz ((mul_eq_zero.mp him).resolve_left (Nat.cast_ne_zero.mpr hn))

private lemma tendsto_invQParam_two_pi_cobounded :
    Tendsto (Function.Periodic.invQParam (2 * Real.pi)) (Bornology.cobounded ℂ)
      (Filter.comap Complex.im Filter.atBot) := by
  rw [tendsto_comap_iff]
  simp_rw [Function.comp_def, Function.Periodic.im_invQParam,
    show -(2 * Real.pi) / (2 * Real.pi) = -1 by field_simp [Real.two_pi_pos.ne'], neg_one_mul]
  exact tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop)

private lemma boundedAtFilter_inv_mul_exp_I_mul_cos {n : ℕ} :
    BoundedAtFilter (Filter.comap Complex.im Filter.atTop)
      (fun z : ℂ ↦ Complex.exp (Complex.I * (n : ℂ) * z) * Complex.cos ((n : ℂ) * z)) := by
  rw [BoundedAtFilter, Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
  have hid : Complex.exp (Complex.I * (n : ℂ) * z) * Complex.cos ((n : ℂ) * z) =
      (Complex.exp (2 * Complex.I * (n : ℂ) * z) + 1) / 2 := by
    rw [Complex.cos, mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add,
      show Complex.I * (n : ℂ) * z + (n : ℂ) * z * Complex.I = 2 * Complex.I * (n : ℂ) * z by ring,
      show Complex.I * (n : ℂ) * z + -((n : ℂ) * z) * Complex.I = 0 by ring, Complex.exp_zero]
  have hnorm : ‖Complex.exp (2 * Complex.I * (n : ℂ) * z)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff,
      show (2 * Complex.I * (n : ℂ) * z).re = -(2 * (n : ℝ) * z.im) by simp [Complex.mul_re] ]
    exact neg_nonpos.mpr (by positivity)
  rw [hid, norm_div, (by norm_num : ‖(2 : ℂ)‖ = 2)]
  have hadd : (‖Complex.exp (2 * Complex.I * (n : ℂ) * z)‖ + 1) / 2 ≤ 1 := by linarith
  simpa using (div_le_div_of_nonneg_right
    (norm_add_le (Complex.exp (2 * Complex.I * (n : ℂ) * z)) 1) zero_le_two).trans
    (by simpa [norm_one] using hadd)

private lemma boundedAtFilter_neg_exp_I_mul_cos {n : ℕ} :
    BoundedAtFilter (Filter.comap Complex.im Filter.atBot)
      (fun z : ℂ ↦ Complex.exp (-Complex.I * (n : ℂ) * z) * Complex.cos ((n : ℂ) * z)) := by
  have hneg : Tendsto (fun z : ℂ ↦ -z) (Filter.comap Complex.im Filter.atBot)
      (Filter.comap Complex.im Filter.atTop) := tendsto_comap_iff.mpr
    (by simpa [Function.comp_def] using (tendsto_neg_atBot_atTop (G := ℝ)).comp tendsto_comap)
  refine ((boundedAtFilter_inv_mul_exp_I_mul_cos (n := n)).comp_tendsto hneg).congr'
    (Eventually.of_forall fun z ↦ by
      dsimp only [Function.comp_def]; simp only [mul_neg, Complex.cos_neg]; ring_nf)
    (Eventually.of_forall fun _ ↦ rfl)

private lemma exists_poly_cusp_of_div_cos_bounded {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hper : Function.Periodic f (2 * Real.pi))
    (htop : BoundedAtFilter (Filter.comap Complex.im Filter.atTop)
      (fun z ↦ f z / Complex.cos ((n : ℂ) * z)))
    (hbot : BoundedAtFilter (Filter.comap Complex.im Filter.atBot)
      (fun z ↦ f z / Complex.cos ((n : ℂ) * z))) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ 2 * n ∧ ∀ z : ℂ,
      Complex.exp (Complex.I * (n : ℂ) * z) * f z = p.eval (Complex.exp (Complex.I * z)) := by
  have hper' : Function.Periodic f ((2 * Real.pi : ℝ) : ℂ) := by simpa using hper
  let invQ := Function.Periodic.invQParam (2 * Real.pi)
  let H : ℂ → ℂ := fun q ↦ q ^ n * Function.Periodic.cuspFunction (2 * Real.pi) f q
  let G : ℂ → ℂ := Function.update H 0 (limUnder (𝓝[≠] 0) H)
  have hqParam_eq (z : ℂ) :
      Function.Periodic.qParam (2 * Real.pi) z = Complex.exp (Complex.I * z) := by
    rw [Function.Periodic.qParam]; congr 1
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; field_simp [h2pi]
  have hH_diff (q : ℂ) (hq : q ≠ 0) : DifferentiableAt ℂ H q :=
    (differentiableAt_pow n).mul <| by
      rw [← Function.Periodic.qParam_right_inv Real.two_pi_pos.ne' hq]
      exact Function.Periodic.differentiableAt_cuspFunction Real.two_pi_pos.ne' hper' (hf _)
  have hH_eq (q : ℂ) (hq : q ≠ 0) :
      H q = Complex.exp (Complex.I * (n : ℂ) * invQ q) * f (invQ q) := by
    dsimp [H]; rw [Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq]
    change q ^ n * f (invQ q) = _
    have hq_exp : q = Complex.exp (Complex.I * invQ q) := by
      rw [← hqParam_eq, Function.Periodic.qParam_right_inv Real.two_pi_pos.ne' hq]
    conv_lhs => arg 1; rw [hq_exp, ← exp_natCast_mul]
    congr 2; ring
  have hH_bd : BoundedAtFilter (𝓝[≠] 0) H := by
    refine (((boundedAtFilter_inv_mul_exp_I_mul_cos (n := n)).mul htop).comp_tendsto
      (Function.Periodic.invQParam_tendsto Real.two_pi_pos)).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin,
      (Function.Periodic.invQParam_tendsto Real.two_pi_pos).eventually
        (preimage_mem_comap (Ioi_mem_atTop 0))] with q hq hqim
    rw [hH_eq q hq]; dsimp only [Function.comp_def, Pi.mul_apply]
    rw [mul_assoc, mul_div_cancel₀ _ (cos_nat_mul_ne_zero_of_im_ne_zero hqim.ne')]
  have hG_entire : Differentiable ℂ G := fun q ↦ by
    rcases eq_or_ne q 0 with rfl | hq
    · obtain ⟨C, hC⟩ := hH_bd.bound; obtain ⟨s, hs_open, hs0, hs_bd⟩ := mem_nhdsWithin.mp hC
      exact (Complex.differentiableOn_update_limUnder_of_bddAbove (hs_open.mem_nhds hs0)
        (fun w hw ↦ (hH_diff w hw.2).differentiableWithinAt)
        ⟨C, by rintro _ ⟨w, hw, rfl⟩; simpa using hs_bd ⟨hw.1, hw.2⟩⟩).differentiableAt
          (hs_open.mem_nhds hs0)
    · exact (hH_diff q hq).congr_of_eventuallyEq
        (Eventually.mono (eventually_ne_nhds hq) fun w hw ↦ Function.update_of_ne hw _ _)
  have hG_bigO : G =O[Bornology.cobounded ℂ] (· ^ (2 * n)) := by
    have hprod :
        (fun q ↦ (Complex.exp (-Complex.I * (n : ℂ) * invQ q) * Complex.cos ((n : ℂ) * invQ q)) *
          (f (invQ q) / Complex.cos ((n : ℂ) * invQ q))) =O[Bornology.cobounded ℂ]
          (fun _ : ℂ ↦ (1 : ℂ)) :=
      (((boundedAtFilter_neg_exp_I_mul_cos (n := n)).mul hbot).comp_tendsto
        tendsto_invQParam_two_pi_cobounded).trans (Asymptotics.isBigO_of_le _ fun _ ↦ by simp)
    have hmul := (Asymptotics.isBigO_refl (fun q : ℂ ↦ q ^ (2 * n))
      (Bornology.cobounded ℂ)).mul hprod
    refine hmul.congr' ?_ (Eventually.of_forall fun q ↦ by simp)
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1),
      tendsto_invQParam_two_pi_cobounded.eventually (preimage_mem_comap (Iio_mem_atBot 0))]
      with q hqnorm hqim
    have hq0 : q ≠ 0 := norm_pos_iff.mp (by linarith)
    have hq_exp : q = Complex.exp (Complex.I * invQ q) := by
      rw [← hqParam_eq, Function.Periodic.qParam_right_inv Real.two_pi_pos.ne' hq0]
    have hq_pow : q ^ (2 * n) * Complex.exp (-Complex.I * (n : ℂ) * invQ q) =
        Complex.exp (Complex.I * (n : ℂ) * invQ q) := by
      conv_lhs => arg 1; arg 1; rw [hq_exp]
      rw [← exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    dsimp [G, Pi.mul_apply]
    rw [Function.update_of_ne hq0, hH_eq q hq0, ← hq_pow, mul_assoc, mul_assoc,
      mul_div_cancel₀ _ (cos_nat_mul_ne_zero_of_im_ne_zero hqim.ne)]; ring
  obtain ⟨p, hp, hGp⟩ := hG_entire.exists_eq_polynomial_eval_of_isBigO_pow hG_bigO
  refine ⟨p, hp, fun z ↦ ?_⟩
  have hGz : G (Complex.exp (Complex.I * z)) = p.eval (Complex.exp (Complex.I * z)) :=
    congrFun hGp _
  rw [← hGz]; dsimp [G, H]
  rw [Function.update_of_ne (Complex.exp_ne_zero _), ← hqParam_eq z,
    Function.Periodic.eq_cuspFunction Real.two_pi_pos.ne' hper' z, hqParam_eq z,
    ← exp_natCast_mul]
  congr 2; ring

/-- **Growth-controlled periodic entire theorem**: if `f : ℂ → ℂ` is entire, `2 * π`-periodic,
and `z ↦ f z / cos (n * z)` is bounded along both `comap im atTop` and `comap im atBot`, then `f`
is a trigonometric polynomial `∑ k ≤ n, (a k * cos (k * z) + b k * sin (k * z))` with `b 0 = 0`. -/
theorem exists_trigSum_of_differentiable_periodic_div_cos_bounded {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hper : Function.Periodic f (2 * Real.pi))
    (htop : BoundedAtFilter (Filter.comap Complex.im Filter.atTop)
      (fun z ↦ f z / Complex.cos ((n : ℂ) * z)))
    (hbot : BoundedAtFilter (Filter.comap Complex.im Filter.atBot)
      (fun z ↦ f z / Complex.cos ((n : ℂ) * z))) :
    ∃ a b : ℕ → ℂ, b 0 = 0 ∧ ∀ z : ℂ,
      f z = ∑ k ∈ Finset.range (n + 1),
        (a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z)) := by
  obtain ⟨p, hp, hpeq⟩ := exists_poly_cusp_of_div_cos_bounded hf hper htop hbot
  let c : ℕ → ℂ := p.coeff
  let a : ℕ → ℂ := fun k ↦ if k = 0 then c n else if k ≤ n then c (n + k) + c (n - k) else 0
  let b : ℕ → ℂ := fun k ↦
    if k = 0 then 0 else if k ≤ n then Complex.I * (c (n + k) - c (n - k)) else 0
  refine ⟨a, b, rfl, fun z ↦ ?_⟩
  have hfz_eq : f z = ∑ m ∈ Finset.range (2 * n + 1),
      c m * Complex.exp (Complex.I * ((m : ℂ) - n) * z) := by
    have hmul : Complex.exp (-Complex.I * (n : ℂ) * z) *
        (Complex.exp (Complex.I * (n : ℂ) * z) * f z) = f z := by
      rw [← mul_assoc, ← Complex.exp_add]; simp [mul_comm]
    rw [← hmul, hpeq z, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← exp_natCast_mul, ← mul_assoc, mul_comm (Complex.exp _) (c m), mul_assoc,
      ← Complex.exp_add]
    congr 2; ring
  rw [hfz_eq, show 2 * n + 1 = n + (n + 1) by omega, Finset.sum_range_add]
  have hlower : ∑ m ∈ Finset.range n, c m * Complex.exp (Complex.I * ((m : ℂ) - n) * z) =
      ∑ k ∈ Finset.range n,
        c (n - (k + 1)) * Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * z) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [show n - 1 - k = n - (k + 1) by omega]
    have hcast : ((n - (k + 1) : ℕ) : ℂ) + ((k + 1 : ℕ) : ℂ) = (n : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel hk'
    congr 2
    rw [show ((n - (k + 1) : ℕ) : ℂ) - n = -((k + 1 : ℕ) : ℂ) by linear_combination hcast]; ring
  have hpair : ∑ k ∈ Finset.range n,
      (c (n - (k + 1)) * Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * z) +
        c (n + (k + 1)) * Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * z)) =
      ∑ k ∈ Finset.range n,
        (a (k + 1) * Complex.cos (((k + 1 : ℕ) : ℂ) * z) +
          b (k + 1) * Complex.sin (((k + 1 : ℕ) : ℂ) * z)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    simp only [a, b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hk1]
    set w : ℂ := ((k + 1 : ℕ) : ℂ) * z
    rw [show Complex.I * ((k + 1 : ℕ) : ℂ) * z = w * Complex.I by dsimp [w]; ring,
      show -Complex.I * ((k + 1 : ℕ) : ℂ) * z = (-w) * Complex.I by dsimp [w]; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  rw [hlower, Finset.sum_range_succ' (f := fun m ↦
      c (n + m) * Complex.exp (Complex.I * ((↑(n + m) : ℂ) - n) * z)) n,
    Finset.sum_range_succ' (f := fun k ↦
      a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z)) n,
    show ∑ x ∈ Finset.range n, c (n + (x + 1)) *
        Complex.exp (Complex.I * ((↑(n + (x + 1)) : ℂ) - n) * z) =
      ∑ k ∈ Finset.range n, c (n + (k + 1)) * Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * z) from
      Finset.sum_congr rfl fun k _ ↦ by congr 2; push_cast; ring,
    ← add_assoc, ← Finset.sum_add_distrib, hpair]
  simp [a, b]

private lemma tendsto_exp_pos_mul_im_atTop {m : ℕ} (hm : 0 < m) :
    Tendsto (fun z : ℂ ↦ Complex.exp (Complex.I * (m : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr hm))).comp
      tendsto_comap)).congr fun z ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rw [Complex.norm_exp, show (Complex.I * (m : ℂ) * z).re = -(m : ℝ) * z.im by
    simp [Complex.mul_re] ]

private lemma exp_two_mul_cos_eq {n k : ℕ} (hk : k ≤ n) (z : ℂ) :
    2 * Complex.exp (Complex.I * (n : ℂ) * z) * Complex.cos ((k : ℂ) * z) =
      Complex.exp (Complex.I * ((n + k : ℕ) : ℂ) * z) +
        Complex.exp (Complex.I * ((n - k : ℕ) : ℂ) * z) := by
  rw [Complex.cos, Nat.cast_sub hk]; push_cast
  calc 2 * Complex.exp (Complex.I * (n : ℂ) * z) *
        ((Complex.exp ((k : ℂ) * z * Complex.I) + Complex.exp (-((k : ℂ) * z) * Complex.I)) / 2)
      = Complex.exp (Complex.I * (n : ℂ) * z) * Complex.exp ((k : ℂ) * z * Complex.I) +
          Complex.exp (Complex.I * (n : ℂ) * z) * Complex.exp (-((k : ℂ) * z) * Complex.I) := by
          ring
    _ = Complex.exp (Complex.I * ((n : ℂ) + k) * z) +
          Complex.exp (Complex.I * ((n : ℂ) - k) * z) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> ring

private lemma exp_two_mul_sin_eq {n k : ℕ} (hk : k ≤ n) (z : ℂ) :
    2 * Complex.exp (Complex.I * (n : ℂ) * z) * Complex.sin ((k : ℂ) * z) =
      (Complex.exp (Complex.I * ((n - k : ℕ) : ℂ) * z) -
        Complex.exp (Complex.I * ((n + k : ℕ) : ℂ) * z)) * Complex.I := by
  rw [Complex.sin, Nat.cast_sub hk]; push_cast
  calc 2 * Complex.exp (Complex.I * (n : ℂ) * z) *
        ((Complex.exp (-((k : ℂ) * z) * Complex.I) -
          Complex.exp ((k : ℂ) * z * Complex.I)) * Complex.I / 2)
      = (Complex.exp (Complex.I * (n : ℂ) * z) * Complex.exp (-((k : ℂ) * z) * Complex.I) -
          Complex.exp (Complex.I * (n : ℂ) * z) * Complex.exp ((k : ℂ) * z * Complex.I)) *
          Complex.I := by ring
    _ = (Complex.exp (Complex.I * ((n : ℂ) - k) * z) -
          Complex.exp (Complex.I * ((n : ℂ) + k) * z)) * Complex.I := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> [congr 1; congr 1] <;> ring

/-- Upper vertical limit of a degree-`n` trigonometric polynomial divided by `cos (n * z)` for
`1 ≤ n`: as `z.im → +∞`, the ratio tends to `a n + I * b n`. -/
theorem trigSum_div_cos_tendsto_im_atTop {n : ℕ} (hn : 1 ≤ n) (a b : ℕ → ℂ) :
    Tendsto (fun z : ℂ ↦
        (∑ k ∈ Finset.range (n + 1),
          (a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z))) /
          Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 (a n + Complex.I * b n)) := by
  have hden : Tendsto (fun z : ℂ ↦ Complex.exp (Complex.I * ((2 * n : ℕ) : ℂ) * z) + 1)
      (Filter.comap Complex.im Filter.atTop) (𝓝 1) := by
    simpa using (tendsto_exp_pos_mul_im_atTop (Nat.mul_pos two_pos hn)).add
      (tendsto_const_nhds (x := (1 : ℂ)))
  have hdiv_eq {z : ℂ} (hz : 0 < z.im) (f : ℂ → ℂ) :
      f z / Complex.cos ((n : ℂ) * z) =
        (2 * Complex.exp (Complex.I * (n : ℂ) * z) * f z) /
          (Complex.exp (Complex.I * ((2 * n : ℕ) : ℂ) * z) + 1) := by
    have hden_eq := exp_two_mul_cos_eq (n := n) (k := n) le_rfl z
    rw [show n + n = 2 * n by omega, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero] at hden_eq
    rw [← hden_eq]; field_simp [Complex.exp_ne_zero _, cos_nat_mul_ne_zero_of_im_ne_zero hz.ne']
  have hcos_lt (k : ℕ) (hk : k < n) :
      Tendsto (fun z : ℂ ↦ Complex.cos ((k : ℂ) * z) / Complex.cos ((n : ℂ) * z))
        (Filter.comap Complex.im Filter.atTop) (𝓝 0) := by
    have hnum := (tendsto_exp_pos_mul_im_atTop (Nat.add_pos_left hn k)).add
      (tendsto_exp_pos_mul_im_atTop (Nat.sub_pos_of_lt hk))
    refine (by simpa using hnum.div hden one_ne_zero : Tendsto _ _ (𝓝 (0 : ℂ))).congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
    dsimp only [Pi.div_apply]
    rw [hdiv_eq hz (fun w ↦ Complex.cos ((k : ℂ) * w)), exp_two_mul_cos_eq hk.le]; push_cast; rfl
  have hsin_lt (k : ℕ) (hk : k < n) :
      Tendsto (fun z : ℂ ↦ Complex.sin ((k : ℂ) * z) / Complex.cos ((n : ℂ) * z))
        (Filter.comap Complex.im Filter.atTop) (𝓝 0) := by
    have hnum := ((tendsto_exp_pos_mul_im_atTop (Nat.sub_pos_of_lt hk)).sub
      (tendsto_exp_pos_mul_im_atTop (Nat.add_pos_left hn k))).mul
        (tendsto_const_nhds (x := Complex.I))
    refine (by simpa using hnum.div hden one_ne_zero : Tendsto _ _ (𝓝 (0 : ℂ))).congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
    dsimp only [Pi.div_apply, Pi.mul_apply]
    rw [hdiv_eq hz (fun w ↦ Complex.sin ((k : ℂ) * w)), exp_two_mul_sin_eq hk.le]; push_cast; rfl
  have hcos_n : Tendsto (fun z : ℂ ↦ Complex.cos ((n : ℂ) * z) / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
      exact (div_self (cos_nat_mul_ne_zero_of_im_ne_zero hz.ne')).symm)
  have hsin_n : Tendsto (fun z : ℂ ↦ Complex.sin ((n : ℂ) * z) / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 Complex.I) := by
    have hnum := ((tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_exp_pos_mul_im_atTop
      (Nat.mul_pos two_pos hn))).mul (tendsto_const_nhds (x := Complex.I))
    refine (by simpa using hnum.div hden one_ne_zero : Tendsto _ _ (𝓝 Complex.I)).congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
    dsimp only [Pi.div_apply, Pi.mul_apply]
    rw [hdiv_eq hz (fun w ↦ Complex.sin ((n : ℂ) * w)), exp_two_mul_sin_eq le_rfl]
    simp [show n + n = 2 * n by omega]
  have hlow : Tendsto (fun z : ℂ ↦ ∑ k ∈ Finset.range n,
      (a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z)) /
        Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 0) := by
    have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
        Tendsto (fun z : ℂ ↦ a k * (Complex.cos ((k : ℂ) * z) / Complex.cos ((n : ℂ) * z)) +
          b k * (Complex.sin ((k : ℂ) * z) / Complex.cos ((n : ℂ) * z)))
          (Filter.comap Complex.im Filter.atTop) (𝓝 0) := by
      have hk' := Finset.mem_range.mp hk
      simpa using ((tendsto_const_nhds (x := a k)).mul (hcos_lt k hk')).add
        ((tendsto_const_nhds (x := b k)).mul (hsin_lt k hk'))
    simpa using (tendsto_finsetSum (Finset.range n) hterm).congr fun z ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have htop_term : Tendsto (fun z : ℂ ↦
      (a n * Complex.cos ((n : ℂ) * z) + b n * Complex.sin ((n : ℂ) * z)) /
        Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 (a n + Complex.I * b n)) := by
    have hsum := ((tendsto_const_nhds (x := a n)).mul hcos_n).add
      ((tendsto_const_nhds (x := b n)).mul hsin_n)
    rw [show a n * 1 + b n * Complex.I = a n + Complex.I * b n by ring] at hsum
    exact hsum.congr fun z ↦ by ring
  have hcomb := hlow.add htop_term; rw [zero_add] at hcomb
  exact hcomb.congr fun z ↦ by
    rw [Finset.sum_range_succ]; simp only [Finset.sum_div, add_div, mul_div_assoc]

/-- Lower vertical limit of a degree-`n` trigonometric polynomial divided by `cos (n * z)` for
`1 ≤ n`: as `z.im → -∞`, the ratio tends to `a n - I * b n`. -/
theorem trigSum_div_cos_tendsto_im_atBot {n : ℕ} (hn : 1 ≤ n) (a b : ℕ → ℂ) :
    Tendsto (fun z : ℂ ↦
        (∑ k ∈ Finset.range (n + 1),
          (a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z))) /
          Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atBot) (𝓝 (a n - Complex.I * b n)) := by
  have hneg : Tendsto (fun z : ℂ ↦ -z) (Filter.comap Complex.im Filter.atBot)
      (Filter.comap Complex.im Filter.atTop) := tendsto_comap_iff.mpr
    (by simpa [Function.comp_def] using (tendsto_neg_atBot_atTop (G := ℝ)).comp tendsto_comap)
  have hcomp := (trigSum_div_cos_tendsto_im_atTop hn a (-b)).comp hneg
  rw [show a n + Complex.I * (-b) n = a n - Complex.I * b n by simp [sub_eq_add_neg] ] at hcomp
  exact hcomp.congr fun z ↦ by simp [mul_neg]

/-- Combined upper and lower vertical limits `a n ± I * b n` for a degree-`n` trigonometric
polynomial divided by `cos (n * z)` (`1 ≤ n`). -/
theorem trigSum_div_cos_tendsto {n : ℕ} (hn : 1 ≤ n) (a b : ℕ → ℂ) :
    Tendsto (fun z : ℂ ↦
        (∑ k ∈ Finset.range (n + 1),
          (a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z))) /
          Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 (a n + Complex.I * b n)) ∧
    Tendsto (fun z : ℂ ↦
        (∑ k ∈ Finset.range (n + 1),
          (a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z))) /
          Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atBot) (𝓝 (a n - Complex.I * b n)) :=
  ⟨trigSum_div_cos_tendsto_im_atTop hn a b, trigSum_div_cos_tendsto_im_atBot hn a b⟩

/-- Uniqueness of the top trigonometric coefficients `a n, b n` from the vertical limits
`LPlus` (as `z.im → +∞`) and `LMinus` (as `z.im → -∞`). -/
theorem eq_coeff_of_trigSum_div_cos_tendsto {n : ℕ} (hn : 1 ≤ n) (a b : ℕ → ℂ) {LPlus LMinus : ℂ}
    (htop : Tendsto (fun z : ℂ ↦
        (∑ k ∈ Finset.range (n + 1),
          (a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z))) /
          Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 LPlus))
    (hbot : Tendsto (fun z : ℂ ↦
        (∑ k ∈ Finset.range (n + 1),
          (a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z))) /
          Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atBot) (𝓝 LMinus)) :
    a n = (LPlus + LMinus) / 2 ∧ b n = (LPlus - LMinus) / (2 * Complex.I) := by
  have : Filter.NeBot (Filter.comap Complex.im Filter.atTop) := neBot_comap_im_atTop
  have : Filter.NeBot (Filter.comap Complex.im Filter.atBot) := neBot_comap_im_atBot
  have h1 := tendsto_nhds_unique (trigSum_div_cos_tendsto_im_atTop hn a b) htop
  have h2 := tendsto_nhds_unique (trigSum_div_cos_tendsto_im_atBot hn a b) hbot
  refine ⟨by linear_combination (h1 + h2) / 2, ?_⟩
  have hb : 2 * Complex.I * b n = LPlus - LMinus := by linear_combination h1 - h2
  rw [← hb]; field_simp [Complex.I_ne_zero]

end TrigPolynomialGrowth

/-! ### Part 4: Horizontal Contour Deformation, Analytic Jump, and Strip Bounds -/

section ContourDeformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Horizontal contour shift invariance**: if `F : ℂ → E` is `2 * π`-periodic and complex
differentiable on `{z | a < z.im ∧ z.im < b}`, then for any `y₁, y₂ ∈ (a, b)` the period
integrals along height `y₁` and height `y₂` are equal. -/
theorem integral_horizontal_eq_of_differentiableOn {a b y₁ y₂ : ℝ} {F : ℂ → E}
    (hper : Function.Periodic F (2 * Real.pi))
    (hF : DifferentiableOn ℂ F {z : ℂ | a < z.im ∧ z.im < b})
    (hy₁a : a < y₁) (hy₁b : y₁ < b) (hy₂a : a < y₂) (hy₂b : y₂ < b) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), F ((x : ℂ) + (y₁ : ℂ) * Complex.I) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), F ((x : ℂ) + (y₂ : ℂ) * Complex.I) := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ((0 : ℝ) + (y₁ : ℂ) * Complex.I) ((2 * Real.pi : ℝ) + (y₂ : ℂ) * Complex.I)
    (hF.mono fun u hu ↦ by
      rcases Set.mem_uIcc.mp (by simpa using hu.2) with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact ⟨hy₁a.trans_le hlo, hhi.trans_lt hy₂b⟩
      · exact ⟨hy₂a.trans_le hlo, hhi.trans_lt hy₁b⟩)
  have hvert : (∫ y in y₁..y₂, F (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y in y₁..y₂, F (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [show ((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I =
          (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2 * Real.pi by push_cast; ring, hper]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_self,
    add_zero, add_im, mul_im, mul_one, zero_add] at hrect
  rw [hvert] at hrect; exact sub_eq_zero.mp (by linear_combination (norm := module) hrect)

private noncomputable def cotSubInv (w : ℂ) : ℂ :=
  dslope (dslope (fun u : ℂ ↦ u * Complex.cos u - Complex.sin u) 0) 0 w /
    dslope Complex.sin 0 w

private lemma sin_ne_zero_of_abs_re_lt_pi {w : ℂ} (hw0 : w ≠ 0) (hw : |w.re| < Real.pi) :
    Complex.sin w ≠ 0 := by
  intro hsin; rw [Complex.sin_eq_zero_iff] at hsin; obtain ⟨k, hk⟩ := hsin
  have hk0 : k ≠ 0 := by rintro rfl; simp only [Int.cast_zero, zero_mul] at hk; exact hw0 hk
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have hre : |w.re| = |(k : ℝ)| * Real.pi := by rw [hk]; simp [abs_mul, abs_of_pos Real.pi_pos]
  linarith [mul_le_mul_of_nonneg_right hk1 Real.pi_pos.le]

private lemma differentiableOn_cotSubInv :
    DifferentiableOn ℂ cotSubInv {w : ℂ | |w.re| < Real.pi} := by
  let f₁ : ℂ → ℂ := fun u ↦ u * Complex.cos u - Complex.sin u
  have hf₂ : Differentiable ℂ (dslope f₁ 0) := fun u ↦
    (((by fun_prop : Differentiable ℂ f₁).analyticAt u).dslope 0).differentiableAt
  have hf₃ : Differentiable ℂ (dslope (dslope f₁ 0) 0) := fun u ↦
    ((hf₂.analyticAt u).dslope 0).differentiableAt
  have hs₁ : Differentiable ℂ (dslope Complex.sin 0) := fun u ↦
    ((Complex.differentiable_sin.analyticAt u).dslope 0).differentiableAt
  refine hf₃.differentiableOn.div hs₁.differentiableOn fun w hw ↦ ?_
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [dslope_same]
  · rw [dslope_of_ne _ hw0, slope_def_field, Complex.sin_zero, sub_zero, sub_zero]
    exact div_ne_zero (sin_ne_zero_of_abs_re_lt_pi hw0 hw) hw0

private lemma cotSubInv_eq_cot_sub_inv {w : ℂ} (hw0 : w ≠ 0) (hwre : |w.re| < Real.pi) :
    cotSubInv w = Complex.cot w - w⁻¹ := by
  let f₁ : ℂ → ℂ := fun u ↦ u * Complex.cos u - Complex.sin u
  have hf₂_zero : dslope f₁ 0 0 = 0 := by
    rw [dslope_same]
    have hd : HasDerivAt f₁ (1 * Complex.cos 0 + 0 * (-Complex.sin 0) - Complex.cos 0) 0 :=
      ((hasDerivAt_id (0 : ℂ)).mul (Complex.hasDerivAt_cos 0)).sub (Complex.hasDerivAt_sin 0)
    simpa using hd.deriv
  dsimp [cotSubInv]
  rw [dslope_of_ne _ hw0, slope_def_field, hf₂_zero, dslope_of_ne _ hw0, slope_def_field,
    dslope_of_ne _ hw0, slope_def_field]
  simp only [sub_zero, zero_mul, Complex.sin_zero, Complex.cot]
  field_simp [hw0, sin_ne_zero_of_abs_re_lt_pi hw0 hwre]

/-- **Periodic strip Cauchy integral formula**: if `F : ℂ → E` is `2 * π`-periodic and complex
differentiable on `{w | y₀ < w.im ∧ w.im < y₁}`, and `y₀ < a < z.im < b < y₁`, then the
oriented difference of the horizontal Cauchy transforms at heights `a` and `b` equals `F z`. -/
theorem periodicLineCauchyTransform_sub_eq_of_differentiableOn [CompleteSpace E]
    {y₀ y₁ a b : ℝ} {F : ℂ → E} (hper : Function.Periodic F (2 * Real.pi))
    (hF : DifferentiableOn ℂ F {w : ℂ | y₀ < w.im ∧ w.im < y₁})
    (hy₀ : y₀ < a) (hy₁ : b < y₁) {z : ℂ} (haz : a < z.im) (hzb : z.im < b) :
    periodicLineCauchyTransform a (fun x : ℝ ↦ F (x + a * Complex.I)) z -
      periodicLineCauchyTransform b (fun x : ℝ ↦ F (x + b * Complex.I)) z = F z := by
  let x₀ : ℝ := z.re - Real.pi
  let rect : Set ℂ := [[x₀, x₀ + 2 * Real.pi]] ×ℂ [[a, b]]
  have hab : a < b := haz.trans hzb
  have hrect_sub : rect ⊆ {w : ℂ | y₀ < w.im ∧ w.im < y₁} := fun w hw ↦ by
    have hwim := hw.2; rw [uIcc_of_le hab.le] at hwim
    exact ⟨hy₀.trans_le hwim.1, hwim.2.trans_lt hy₁⟩
  have hrect_half_re : ∀ w ∈ rect, |((w - z) / 2).re| < Real.pi := fun w hw ↦ by
    have hwre := hw.1; rw [uIcc_of_le (by linarith [Real.pi_pos])] at hwre
    rw [show ((w - z) / 2).re = (w.re - z.re) / 2 by simp, abs_div,
      abs_of_pos (zero_lt_two (α := ℝ)), div_lt_iff₀ (zero_lt_two (α := ℝ)), abs_lt]
    dsimp [x₀] at hwre; constructor <;> linarith [Real.pi_pos, hwre.1, hwre.2]
  let G : ℂ → E := fun τ ↦ cotSubInv ((τ - z) / 2) • (F τ - F z) + (2 : ℂ) • dslope F z τ
  have hz_open : IsOpen {w : ℂ | y₀ < w.im ∧ w.im < y₁} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hFz_diff := hF.differentiableAt (hz_open.mem_nhds ⟨hy₀.trans haz, hzb.trans hy₁⟩)
  have hG_cont : ContinuousOn G rect :=
    ((differentiableOn_cotSubInv.continuousOn.comp (by fun_prop) hrect_half_re).smul
      ((hF.continuousOn.mono hrect_sub).sub continuousOn_const)).add
      (continuousOn_const.smul fun τ hτ ↦ by
        by_cases hτz : τ = z
        · subst hτz; exact (continuousAt_dslope_same.mpr hFz_diff).continuousWithinAt
        · have hFτ := hF.differentiableAt (hz_open.mem_nhds (hrect_sub hτ))
          exact ((continuousAt_dslope_of_ne hτz).mpr hFτ.continuousAt).continuousWithinAt)
  have hG_diff : ∀ τ ∈ (Ioo (min x₀ (x₀ + 2 * Real.pi)) (max x₀ (x₀ + 2 * Real.pi)) ×ℂ
      Ioo (min a b) (max a b)) \ {z}, DifferentiableAt ℂ G τ := by
    rintro τ ⟨hτ_int, hτz⟩
    have hτ_rect : τ ∈ rect := ⟨Ioo_subset_Icc_self (by simpa [Real.two_pi_pos.le] using hτ_int.1),
      Ioo_subset_Icc_self (by simpa [hab.le] using hτ_int.2)⟩
    have hq_diff : DifferentiableAt ℂ (fun w : ℂ ↦ cotSubInv ((w - z) / 2)) τ :=
      DifferentiableAt.comp τ (differentiableOn_cotSubInv.differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).mem_nhds
          (hrect_half_re τ hτ_rect))) (((hasDerivAt_id τ).sub_const z).div_const 2).differentiableAt
    have hFτ_diff := hF.differentiableAt (hz_open.mem_nhds (hrect_sub hτ_rect))
    exact (hq_diff.smul (hFτ_diff.sub_const _)).add
      (((differentiableAt_dslope_of_ne (by simpa using hτz)).mpr hFτ_diff).const_smul 2)
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    G ((x₀ : ℂ) + (a : ℂ) * Complex.I) ((x₀ + 2 * Real.pi : ℝ) + (b : ℂ) * Complex.I)
    {z} (countable_singleton z) (by simpa [rect] using hG_cont) (by simpa using hG_diff)
  have hG_bdy (τ : ℂ) (hτ : τ ∈ rect) (hτz : τ ≠ z) : G τ = cotHalfKernel τ z • (F τ - F z) := by
    have hq_eq := cotSubInv_eq_cot_sub_inv (div_ne_zero (sub_ne_zero.mpr hτz) two_ne_zero)
      (hrect_half_re τ hτ)
    have hinv : ((τ - z) / 2)⁻¹ = 2 * (τ - z)⁻¹ := by field_simp [sub_ne_zero.mpr hτz]
    dsimp [G]
    rw [hq_eq, hinv, dslope_of_ne _ hτz, slope_def_module, ← cotHalfKernel_def, sub_smul, smul_smul]
    abel
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_self,
    add_zero, add_im, mul_im, mul_one, zero_add] at hrect
  have hc_h (y_l : ℝ) (hy_mem : y_l ∈ [[a, b]]) (hy_ne : y_l ≠ z.im) :
      (∫ x in x₀..(x₀ + 2 * Real.pi), G ((x : ℂ) + (y_l : ℂ) * Complex.I)) =
        ∫ x in x₀..(x₀ + 2 * Real.pi), cotHalfKernel ((x : ℂ) + (y_l : ℂ) * Complex.I) z •
          (F ((x : ℂ) + (y_l : ℂ) * Complex.I) - F z) :=
    intervalIntegral.integral_congr fun x hx ↦ hG_bdy _
      (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simpa using hy_mem⟩)
      (fun h ↦ hy_ne (by simpa using congrArg Complex.im h))
  have hc_v (x_l : ℝ) (hx_mem : x_l ∈ [[x₀, x₀ + 2 * Real.pi]]) (hx_ne : x_l ≠ z.re) :
      (∫ y in a..b, G ((x_l : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y in a..b, cotHalfKernel ((x_l : ℂ) + (y : ℂ) * Complex.I) z •
          (F ((x_l : ℂ) + (y : ℂ) * Complex.I) - F z) :=
    intervalIntegral.integral_congr fun y hy ↦ hG_bdy _
      (Complex.mem_reProdIm.mpr ⟨by simpa using hx_mem, by simpa using hy⟩)
      (fun h ↦ hx_ne (by simpa using congrArg Complex.re h))
  have hvert_cancel : (∫ y in a..b,
      cotHalfKernel (((x₀ + 2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) z •
        (F (((x₀ + 2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) - F z)) =
      ∫ y in a..b, cotHalfKernel ((x₀ : ℂ) + (y : ℂ) * Complex.I) z •
        (F ((x₀ : ℂ) + (y : ℂ) * Complex.I) - F z) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [show (((x₀ + 2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
          ((x₀ : ℂ) + (y : ℂ) * Complex.I) + 2 * Real.pi by push_cast; ring,
        cotHalfKernel_add_two_pi_left, hper]
  rw [hc_h a left_mem_uIcc haz.ne, hc_h b right_mem_uIcc hzb.ne',
    hc_v (x₀ + 2 * Real.pi) right_mem_uIcc (by dsimp [x₀]; linarith [Real.pi_pos]),
    hc_v x₀ left_mem_uIcc (by dsimp [x₀]; linarith [Real.pi_pos]), hvert_cancel] at hrect
  have hbot_eq_top : (∫ x in x₀..(x₀ + 2 * Real.pi),
      cotHalfKernel ((x : ℂ) + (a : ℂ) * Complex.I) z •
        (F ((x : ℂ) + (a : ℂ) * Complex.I) - F z)) =
      ∫ x in x₀..(x₀ + 2 * Real.pi), cotHalfKernel ((x : ℂ) + (b : ℂ) * Complex.I) z •
        (F ((x : ℂ) + (b : ℂ) * Complex.I) - F z) :=
    sub_eq_zero.mp (by linear_combination (norm := module) hrect)
  have hper_h (y_l : ℝ) : Function.Periodic (fun x : ℝ ↦
      cotHalfKernel ((x : ℂ) + (y_l : ℂ) * Complex.I) z •
        (F ((x : ℂ) + (y_l : ℂ) * Complex.I) - F z)) (2 * Real.pi) := fun x ↦ by
    dsimp only
    rw [show (((x + 2 * Real.pi : ℝ) : ℂ) + (y_l : ℂ) * Complex.I) =
        ((x : ℂ) + (y_l : ℂ) * Complex.I) + 2 * Real.pi by push_cast; ring,
      cotHalfKernel_add_two_pi_left, hper]
  have h0a := (hper_h a).intervalIntegral_add_eq x₀ 0
  have h0b := (hper_h b).intervalIntegral_add_eq x₀ 0
  rw [zero_add] at h0a h0b; rw [h0a, h0b] at hbot_eq_top
  have hdiff_zero :
      periodicLineCauchyTransform a (fun x : ℝ ↦ F ((x : ℂ) + (a : ℂ) * Complex.I) - F z) z -
        periodicLineCauchyTransform b (fun x : ℝ ↦ F ((x : ℂ) + (b : ℂ) * Complex.I) - F z) z =
        0 := by
    rw [periodicLineCauchyTransform_def, periodicLineCauchyTransform_def, ← smul_sub]
    simp_rw [← cotHalfKernel_def]; rw [hbot_eq_top, sub_self, smul_zero]
  have hsplit (y_l : ℝ) (hy_l : y₀ < y_l ∧ y_l < y₁) (hy_ne : z.im ≠ y_l) :
      periodicLineCauchyTransform y_l (fun x : ℝ ↦ F ((x : ℂ) + (y_l : ℂ) * Complex.I) - F z) z =
        periodicLineCauchyTransform y_l (fun x : ℝ ↦ F ((x : ℂ) + (y_l : ℂ) * Complex.I)) z -
          periodicLineCauchyTransform y_l (fun _ : ℝ ↦ F z) z := by
    have hint : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (y_l : ℂ) * Complex.I))
        volume 0 (2 * Real.pi) :=
      (hF.continuousOn.comp (by fun_prop) fun x _ ↦ by
        simp [hy_l.1, hy_l.2]).intervalIntegrable
    rw [periodicLineCauchyTransform_eq_periodicCauchyTransform,
      periodicLineCauchyTransform_eq_periodicCauchyTransform,
      periodicLineCauchyTransform_eq_periodicCauchyTransform]
    exact periodicCauchyTransform_sub hint intervalIntegrable_const
      (by simpa [sub_ne_zero] using hy_ne)
  have hca : periodicLineCauchyTransform a (fun _ : ℝ ↦ F z) z = ((2 : ℂ)⁻¹) • F z := by
    rw [periodicLineCauchyTransform_eq_periodicCauchyTransform]
    exact periodicCauchyTransform_const_of_im_pos (F z) (by simpa using haz)
  have hcb : periodicLineCauchyTransform b (fun _ : ℝ ↦ F z) z = (-(2 : ℂ)⁻¹) • F z := by
    rw [periodicLineCauchyTransform_eq_periodicCauchyTransform]
    exact periodicCauchyTransform_const_of_im_neg (F z) (by simpa using hzb)
  rw [hsplit a ⟨hy₀, hab.trans hy₁⟩ haz.ne', hsplit b ⟨hy₀.trans hab, hy₁⟩ hzb.ne,
    hca, hcb] at hdiff_zero
  have hsum_Fz : ((2 : ℂ)⁻¹) • F z - (-(2 : ℂ)⁻¹) • F z = F z := by
    rw [neg_smul, sub_neg_eq_add, ← add_smul]; norm_num
  linear_combination (norm := module) hdiff_zero + hsum_Fz

/-- **Periodic strip Cauchy reproducing formula**: if `g : ℂ → E` is `2 * π`-periodic and complex
differentiable on `{w | |w.im| < ρ}` (`r < ρ`), then `stripBoundaryCauchy r g z = g z` for
all `z` with `|z.im| < r`. -/
theorem stripBoundaryCauchy_eq_of_differentiableOn [CompleteSpace E] {ρ r : ℝ} {g : ℂ → E}
    (hrρ : r < ρ) (hper : Function.Periodic g (2 * Real.pi))
    (hg : DifferentiableOn ℂ g {w : ℂ | |w.im| < ρ}) {z : ℂ} (hz : |z.im| < r) :
    stripBoundaryCauchy r g z = g z := by
  rw [abs_lt] at hz; rw [stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform]
  have h := periodicLineCauchyTransform_sub_eq_of_differentiableOn hper
    (hg.mono fun w hw ↦ abs_lt.mpr hw) (y₀ := -ρ) (y₁ := ρ) (a := -r) (b := r)
    (by linarith) hrρ hz.1 hz.2
  simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using h

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private lemma neg_height_fun_eq (r : ℝ) (F : ℂ → E) :
    (fun x : ℝ ↦ F ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) =
      fun x : ℝ ↦ F ((x : ℂ) - (r : ℂ) * Complex.I) :=
  funext fun x ↦ by rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]

private lemma periodicLineCauchyTransform_eq_of_band {a b y₁ y₂ : ℝ} {F : ℂ → E} {z : ℂ}
    (hper : Function.Periodic F (2 * Real.pi))
    (hF : DifferentiableOn ℂ F {w : ℂ | a < w.im ∧ w.im < b})
    (hy₁a : a < y₁) (hy₁b : y₁ < b) (hy₂a : a < y₂) (hy₂b : y₂ < b)
    (hz : z.im ≤ a ∨ b ≤ z.im) :
    periodicLineCauchyTransform y₁ (fun x : ℝ ↦ F ((x : ℂ) + (y₁ : ℂ) * Complex.I)) z =
      periodicLineCauchyTransform y₂ (fun x : ℝ ↦ F ((x : ℂ) + (y₂ : ℂ) * Complex.I)) z := by
  have hFz_per : Function.Periodic (fun τ ↦ cotHalfKernel τ z • F τ) (2 * Real.pi) := fun τ ↦ by
    dsimp only; rw [cotHalfKernel_add_two_pi_left, hper]
  have hFz_diff : DifferentiableOn ℂ (fun τ ↦ cotHalfKernel τ z • F τ)
      {τ : ℂ | a < τ.im ∧ τ.im < b} := fun τ hτ ↦ by
    have hne : z.im ≠ τ.im := by rcases hz with hza | hzb <;> linarith [hτ.1, hτ.2]
    have hker : DifferentiableAt ℂ (fun w ↦ cotHalfKernel w z) τ := by
      have heq : (fun w ↦ cotHalfKernel w z) = fun w ↦ -cotHalfKernel z w :=
        funext fun w ↦ cotHalfKernel_swap z w
      rw [heq]; exact (hasDerivAt_cotHalfKernel_right hne).differentiableAt.neg
    exact hker.differentiableWithinAt.smul (hF τ hτ)
  have hint := integral_horizontal_eq_of_differentiableOn hFz_per hFz_diff hy₁a hy₁b hy₂a hy₂b
  rw [periodicLineCauchyTransform_def, periodicLineCauchyTransform_def]
  simp_rw [cotHalfKernel_def] at hint
  exact congrArg ((4 * Real.pi * Complex.I)⁻¹ • ·) hint

/-- **Analytic extension of the periodic Cauchy transform across `ℝ`**: if `g : ℂ → E` is
`2 * π`-periodic and complex differentiable on `{w | |w.im| < ρ}` (`0 < r < ρ`), then
`periodicCauchyTransform (fun x : ℝ ↦ g x)` extends analytically across `ℝ` from `{0 < z.im}` to
`{-r < z.im}` via `periodicLineCauchyTransform (-r) (fun x ↦ g (x - r * I))` and from `{z.im < 0}`
to `{z.im < r}` via `periodicLineCauchyTransform r (fun x ↦ g (x + r * I))`, with jump `g z` on
`{|z.im| < r}`. -/
theorem periodicCauchyTransform_analytic_extension [CompleteSpace E] {ρ r : ℝ} {g : ℂ → E}
    (hr : 0 < r) (hrρ : r < ρ) (hper : Function.Periodic g (2 * Real.pi))
    (hg : DifferentiableOn ℂ g {w : ℂ | |w.im| < ρ}) :
    AnalyticOnNhd ℂ (periodicLineCauchyTransform (-r) (fun x : ℝ ↦ g ((x : ℂ) - r * Complex.I)))
        {z : ℂ | -r < z.im} ∧
      AnalyticOnNhd ℂ (periodicLineCauchyTransform r (fun x : ℝ ↦ g ((x : ℂ) + r * Complex.I)))
        {z : ℂ | z.im < r} ∧
      (∀ z : ℂ, 0 < z.im →
        periodicCauchyTransform (fun x : ℝ ↦ g (x : ℂ)) z =
          periodicLineCauchyTransform (-r) (fun x : ℝ ↦ g ((x : ℂ) - r * Complex.I)) z) ∧
      (∀ z : ℂ, z.im < 0 →
        periodicCauchyTransform (fun x : ℝ ↦ g (x : ℂ)) z =
          periodicLineCauchyTransform r (fun x : ℝ ↦ g ((x : ℂ) + r * Complex.I)) z) ∧
      (∀ z : ℂ, |z.im| < r →
        periodicLineCauchyTransform (-r) (fun x : ℝ ↦ g ((x : ℂ) - r * Complex.I)) z -
          periodicLineCauchyTransform r (fun x : ℝ ↦ g ((x : ℂ) + r * Complex.I)) z = g z) := by
  have hρ : 0 < ρ := hr.trans hrρ
  have hbot_int : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) - r * Complex.I))
      volume 0 (2 * Real.pi) :=
    (hg.continuousOn.comp (by fun_prop) fun x _ ↦ by simp [abs_of_pos hr, hrρ]).intervalIntegrable
  have htop_int : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + r * Complex.I))
      volume 0 (2 * Real.pi) :=
    (hg.continuousOn.comp (by fun_prop) fun x _ ↦ by simp [abs_of_pos hr, hrρ]).intervalIntegrable
  have hg' : DifferentiableOn ℂ g {w : ℂ | -ρ < w.im ∧ w.im < ρ} :=
    hg.mono fun w hw ↦ abs_lt.mpr hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (analyticOnNhd_iff_differentiableOn
        (isOpen_lt continuous_const Complex.continuous_im)).mpr
      ((differentiableOn_periodicLineCauchyTransform hbot_int).mono fun _ hz ↦ ne_of_gt hz)
  · exact (analyticOnNhd_iff_differentiableOn
        (isOpen_lt Complex.continuous_im continuous_const)).mpr
      ((differentiableOn_periodicLineCauchyTransform htop_int).mono fun _ hz ↦ ne_of_lt hz)
  · intro z hz
    have hband := periodicLineCauchyTransform_eq_of_band hper
      (hg'.mono fun w hw ↦ ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩)
      (a := -ρ) (b := min ρ z.im) (y₁ := 0) (y₂ := -r)
      (by linarith) (lt_min hρ hz) (by linarith) (by linarith [lt_min hρ hz])
      (Or.inr (min_le_right _ _))
    rw [← periodicLineCauchyTransform_zero_height, ← neg_height_fun_eq]
    convert hband using 2; ext x; simp
  · intro z hz
    have hband := periodicLineCauchyTransform_eq_of_band hper
      (hg'.mono fun w hw ↦ ⟨(le_max_left (-ρ) z.im).trans_lt hw.1, hw.2⟩)
      (a := max (-ρ) z.im) (b := ρ) (y₁ := 0) (y₂ := r)
      (max_lt (neg_lt_zero.mpr hρ) hz) hρ ((max_lt (neg_lt_zero.mpr hρ) hz).trans hr) hrρ
      (Or.inl (le_max_right _ _))
    rw [← periodicLineCauchyTransform_zero_height]
    convert hband using 2; ext x; simp
  · intro z hz
    rw [← stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform]
    exact stripBoundaryCauchy_eq_of_differentiableOn hrρ hper hg hz

private lemma differentiableOn_upper_band {r₀ r₁ : ℝ} {F : ℂ → E}
    (hF : DifferentiableOn ℂ F {w : ℂ | r₀ < |w.im| ∧ |w.im| < r₁}) (a : ℝ) (ha : max r₀ 0 ≤ a) :
    DifferentiableOn ℂ F {w : ℂ | a < w.im ∧ w.im < r₁} :=
  hF.mono fun w hw ↦ by
    have hwpos : 0 < w.im := lt_of_le_of_lt ((le_max_right r₀ 0).trans ha) hw.1
    exact ⟨by rw [abs_of_pos hwpos]; exact lt_of_le_of_lt ((le_max_left r₀ 0).trans ha) hw.1,
      by rw [abs_of_pos hwpos]; exact hw.2⟩

private lemma differentiableOn_lower_band {r₀ r₁ : ℝ} {F : ℂ → E}
    (hF : DifferentiableOn ℂ F {w : ℂ | r₀ < |w.im| ∧ |w.im| < r₁}) (b : ℝ) (hb : b ≤ -max r₀ 0) :
    DifferentiableOn ℂ F {w : ℂ | -r₁ < w.im ∧ w.im < b} :=
  hF.mono fun w hw ↦ by
    have hwneg : w.im < 0 := lt_of_lt_of_le hw.2 (hb.trans (neg_nonpos.mpr (le_max_right r₀ 0)))
    have hle : w.im < -r₀ := lt_of_lt_of_le hw.2 (hb.trans (neg_le_neg (le_max_left r₀ 0)))
    exact ⟨by rw [abs_of_neg hwneg]; linarith, by rw [abs_of_neg hwneg]; linarith [hw.1]⟩

/-- **Outward strip contour deformation**: for `2 * π`-periodic `F` holomorphic on
`{w | r₀ < |w.im| ∧ |w.im| < r₁}` and `r₀ < r < r' < r₁`, `stripBoundaryCauchy r F z` equals
`stripBoundaryCauchy r' F z` throughout `{z | |z.im| < r}`. -/
theorem stripBoundaryCauchy_eq_of_analytic_outward {r₀ r r' r₁ : ℝ} {F : ℂ → E} {z : ℂ}
    (hr₀ : r₀ < r) (hr' : r < r') (hr₁ : r' < r₁)
    (hper : Function.Periodic F (2 * Real.pi))
    (hF : DifferentiableOn ℂ F {w : ℂ | r₀ < |w.im| ∧ |w.im| < r₁})
    (hz : |z.im| < r) :
    stripBoundaryCauchy r F z = stripBoundaryCauchy r' F z := by
  have hrpos : 0 < r := (abs_nonneg z.im).trans_lt hz
  rw [abs_lt] at hz
  rw [stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform,
    stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform, ← neg_height_fun_eq r,
    ← neg_height_fun_eq r']
  have haTop : max (max r₀ 0) z.im < r := max_lt (max_lt hr₀ hrpos) hz.2
  have hbBot : -r < min (-max r₀ 0) z.im := lt_min (by linarith [max_lt hr₀ hrpos]) hz.1
  rw [periodicLineCauchyTransform_eq_of_band hper
      (differentiableOn_upper_band hF _ (le_max_left _ _)) (y₁ := r) (y₂ := r')
      haTop (hr'.trans hr₁) (haTop.trans hr') hr₁ (Or.inl (le_max_right _ _)),
    periodicLineCauchyTransform_eq_of_band hper
      (differentiableOn_lower_band hF _ (min_le_left _ _)) (y₁ := -r) (y₂ := -r')
      (by linarith) hbBot (by linarith) (by linarith) (Or.inr (min_le_right _ _))]

/-- **Inward strip contour deformation**: for `2 * π`-periodic `F` holomorphic on
`{w | r₀ < |w.im| ∧ |w.im| < r₁}` and `r₀ < r'' < r < r₁` with `0 ≤ r''`,
`stripBoundaryCauchy r F z` equals `stripBoundaryCauchy r'' F z` throughout `{z | r < |z.im|}`. -/
theorem stripBoundaryCauchy_eq_of_analytic_inward {r₀ r'' r r₁ : ℝ} {F : ℂ → E} {z : ℂ}
    (hr₀ : r₀ < r'') (hr''0 : 0 ≤ r'') (hr'' : r'' < r) (hr₁ : r < r₁)
    (hper : Function.Periodic F (2 * Real.pi))
    (hF : DifferentiableOn ℂ F {w : ℂ | r₀ < |w.im| ∧ |w.im| < r₁})
    (hz : r < |z.im|) :
    stripBoundaryCauchy r F z = stripBoundaryCauchy r'' F z := by
  have hz_ne : z.im ≠ 0 := by intro h0; rw [h0, abs_zero] at hz; linarith
  rcases hr''0.eq_or_lt with rfl | hr''pos
  · rw [stripBoundaryCauchy_zero_height, stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform,
      ← neg_height_fun_eq r]
    have hF_full : DifferentiableOn ℂ F {w : ℂ | -r₁ < w.im ∧ w.im < r₁} :=
      hF.mono fun w hw ↦ ⟨hr₀.trans_le (abs_nonneg _), abs_lt.mpr hw⟩
    rcases lt_or_gt_of_ne hz_ne with hzneg | hzpos
    · have hzr : z.im < -r := by rw [abs_of_neg hzneg] at hz; linarith
      have ha : max (-r₁) z.im < -r := max_lt (by linarith) hzr
      rw [periodicLineCauchyTransform_eq_of_band hper
        (hF_full.mono fun w hw ↦ ⟨(le_max_left (-r₁) z.im).trans_lt hw.1, hw.2⟩)
        (y₁ := -r) (y₂ := r) ha (by linarith) (ha.trans (by linarith)) hr₁
        (Or.inl (le_max_right _ _)), sub_self]
    · have hrz : r < z.im := by rw [abs_of_pos hzpos] at hz; exact hz
      rw [periodicLineCauchyTransform_eq_of_band hper
        (hF_full.mono fun w hw ↦ ⟨hw.1, hw.2.trans_le (min_le_left r₁ z.im)⟩)
        (y₁ := -r) (y₂ := r) (by linarith) (lt_min (by linarith) (by linarith))
        (by linarith) (lt_min hr₁ hrz) (Or.inr (min_le_right _ _)), sub_self]
  · rw [stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform,
      stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform,
      ← neg_height_fun_eq r, ← neg_height_fun_eq r'']
    have ha_r'' : max r₀ 0 < r'' := max_lt hr₀ hr''pos
    rcases lt_or_gt_of_ne hz_ne with hzneg | hzpos
    · have hzr : z.im < -r := by rw [abs_of_neg hzneg] at hz; linarith
      have hb : max (-r₁) z.im < -r := max_lt (by linarith) hzr
      rw [periodicLineCauchyTransform_eq_of_band hper
          (differentiableOn_upper_band hF (max r₀ 0) le_rfl) (y₁ := r) (y₂ := r'')
          (ha_r''.trans hr'') hr₁ ha_r'' (hr''.trans hr₁)
          (Or.inl (hzneg.le.trans (le_max_right _ _))),
        periodicLineCauchyTransform_eq_of_band hper
          ((differentiableOn_lower_band hF (-max r₀ 0) le_rfl).mono
            fun w (hw : max (-r₁) z.im < w.im ∧ w.im < -max r₀ 0) ↦
              ⟨(le_max_left (-r₁) z.im).trans_lt hw.1, hw.2⟩)
          (y₁ := -r) (y₂ := -r'') hb (by linarith) (hb.trans (by linarith)) (by linarith)
          (Or.inl (le_max_right _ _))]
    · have hrz : r < z.im := by rw [abs_of_pos hzpos] at hz; exact hz
      have hr_b : r < min r₁ z.im := lt_min hr₁ hrz
      rw [periodicLineCauchyTransform_eq_of_band hper
          ((differentiableOn_upper_band hF (max r₀ 0) le_rfl).mono
            fun w (hw : max r₀ 0 < w.im ∧ w.im < min r₁ z.im) ↦
              ⟨hw.1, hw.2.trans_le (min_le_left r₁ z.im)⟩)
          (y₁ := r) (y₂ := r'') (ha_r''.trans hr'') hr_b ha_r'' (hr''.trans hr_b)
          (Or.inr (min_le_right _ _)),
        periodicLineCauchyTransform_eq_of_band hper
          (differentiableOn_lower_band hF (-max r₀ 0) le_rfl) (y₁ := -r) (y₂ := -r'')
          (by linarith) (by linarith) (by linarith) (by linarith)
          (Or.inr ((neg_nonpos.mpr (le_max_right r₀ 0)).trans hzpos.le))]

private lemma stripBoundaryCauchy_sub_eq_of_band [CompleteSpace E] {r₀ r_in r_out r₁ : ℝ}
    {F : ℂ → E} {z : ℂ} (hr₀ : r₀ < r_in) (hr_nonneg : 0 ≤ r_in) (hr_lt : r_in < r_out)
    (hr₁ : r_out < r₁) (hper : Function.Periodic F (2 * Real.pi))
    (hF : DifferentiableOn ℂ F {w : ℂ | r₀ < |w.im| ∧ |w.im| < r₁})
    (hz_lo : r_in < |z.im|) (hz_hi : |z.im| < r_out) :
    stripBoundaryCauchy r_out F z - stripBoundaryCauchy r_in F z = F z := by
  rcases hr_nonneg.eq_or_lt with rfl | hr_in_pos
  · rw [stripBoundaryCauchy_zero_height, sub_zero]
    exact stripBoundaryCauchy_eq_of_differentiableOn hr₁ hper
      (hF.mono fun w hw ↦ ⟨hr₀.trans_le (abs_nonneg _), hw⟩) hz_hi
  · have hz_ne : z.im ≠ 0 := abs_pos.mp (hr_in_pos.trans hz_lo)
    have ha_lt : max r₀ 0 < r_in := max_lt hr₀ hr_in_pos
    rw [stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform,
      stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform,
      ← neg_height_fun_eq r_out, ← neg_height_fun_eq r_in]
    rcases lt_or_gt_of_ne hz_ne with hzneg | hzpos
    · rw [periodicLineCauchyTransform_eq_of_band hper
        (differentiableOn_upper_band hF (max r₀ 0) le_rfl) (y₁ := r_out) (y₂ := r_in)
        (ha_lt.trans hr_lt) hr₁ ha_lt (hr_lt.trans hr₁)
        (Or.inl (hzneg.le.trans (le_max_right _ _)))]
      have hsub := periodicLineCauchyTransform_sub_eq_of_differentiableOn hper
        (differentiableOn_lower_band hF (-max r₀ 0) le_rfl) (y₀ := -r₁) (y₁ := -max r₀ 0)
        (a := -r_out) (b := -r_in) (by linarith) (by linarith)
        (by rw [abs_of_neg hzneg] at hz_hi; linarith)
        (by rw [abs_of_neg hzneg] at hz_lo; linarith)
      linear_combination (norm := module) hsub
    · rw [periodicLineCauchyTransform_eq_of_band hper
        (differentiableOn_lower_band hF (-max r₀ 0) le_rfl) (y₁ := -r_out) (y₂ := -r_in)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (Or.inr ((neg_nonpos.mpr (le_max_right r₀ 0)).trans hzpos.le))]
      have hsub := periodicLineCauchyTransform_sub_eq_of_differentiableOn hper
        (differentiableOn_upper_band hF (max r₀ 0) le_rfl) (y₀ := max r₀ 0) (y₁ := r₁)
        (a := r_in) (b := r_out) ha_lt hr₁ (by rw [abs_of_pos hzpos] at hz_lo; exact hz_lo)
        (by rw [abs_of_pos hzpos] at hz_hi; exact hz_hi)
      linear_combination (norm := module) hsub

private lemma tendsto_stripBoundaryCauchy_nhdsWithin {r : ℝ} {F S : ℂ → E} {w₀ : ℂ}
    {P : ℂ → Prop} (hS : ContinuousAt S w₀)
    (heq : ∀ᶠ w in 𝓝[{w : ℂ | P w}] w₀, S w = stripBoundaryCauchy r F w) :
    Tendsto (stripBoundaryCauchy r F) (𝓝[{w : ℂ | P w}] w₀) (𝓝 (S w₀)) :=
  (hS.tendsto.mono_left nhdsWithin_le_nhds).congr' heq

/-- **Analytic continuation and Sokhotski--Plemelj jump for `Complex.stripBoundaryCauchy`**:
if `F : ℂ → E` is `2 * π`-periodic and complex differentiable on `{w | r₀ < |w.im| ∧ |w.im| < r₁}`
with `r₀ < r < r₁` and `0 < r`, then `stripBoundaryCauchy r F` admits `2 * π`-periodic analytic
extensions `S_in` (on `{z | |z.im| < r₁}`) and `S_out` (on `{z | r₀ < |z.im|}`) agreeing with
`stripBoundaryCauchy r F` inside and outside `{|z.im| = r}` respectively, satisfying
`S_in z - S_out z = F z` throughout `{z | r₀ < |z.im| ∧ |z.im| < r₁}`, and giving the one-sided
boundary limits at `x ± r * I`. -/
theorem stripBoundaryCauchy_analytic_jump [CompleteSpace E] {r₀ r r₁ : ℝ} {F : ℂ → E}
    (hr₀ : r₀ < r) (hr : 0 < r) (hr₁ : r < r₁)
    (hper : Function.Periodic F (2 * Real.pi))
    (hF : DifferentiableOn ℂ F {w : ℂ | r₀ < |w.im| ∧ |w.im| < r₁}) :
    ∃ S_in S_out : ℂ → E,
      AnalyticOnNhd ℂ S_in {z : ℂ | |z.im| < r₁} ∧
      AnalyticOnNhd ℂ S_out {z : ℂ | r₀ < |z.im|} ∧
      Function.Periodic S_in (2 * Real.pi) ∧ Function.Periodic S_out (2 * Real.pi) ∧
      (∀ z : ℂ, |z.im| < r → S_in z = stripBoundaryCauchy r F z) ∧
      (∀ z : ℂ, r < |z.im| → S_out z = stripBoundaryCauchy r F z) ∧
      (∀ z : ℂ, r₀ < |z.im| → |z.im| < r₁ → S_in z - S_out z = F z) ∧
      (∀ x : ℝ,
        Tendsto (stripBoundaryCauchy r F)
          (𝓝[{z : ℂ | z.im < r}] ((x : ℂ) + (r : ℂ) * Complex.I))
          (𝓝 (S_in ((x : ℂ) + (r : ℂ) * Complex.I))) ∧
        Tendsto (stripBoundaryCauchy r F)
          (𝓝[{z : ℂ | r < z.im}] ((x : ℂ) + (r : ℂ) * Complex.I))
          (𝓝 (S_out ((x : ℂ) + (r : ℂ) * Complex.I))) ∧
        Tendsto (stripBoundaryCauchy r F)
          (𝓝[{z : ℂ | -r < z.im}] ((x : ℂ) - (r : ℂ) * Complex.I))
          (𝓝 (S_in ((x : ℂ) - (r : ℂ) * Complex.I))) ∧
        Tendsto (stripBoundaryCauchy r F)
          (𝓝[{z : ℂ | z.im < -r}] ((x : ℂ) - (r : ℂ) * Complex.I))
          (𝓝 (S_out ((x : ℂ) - (r : ℂ) * Complex.I)))) := by
  let r_in : ℝ := if r₀ < 0 then 0 else (r₀ + r) / 2
  let r_out : ℝ := (r + r₁) / 2
  have hr_in_gt : r₀ < r_in := by dsimp [r_in]; split_ifs <;> linarith
  have hr_in_nonneg : 0 ≤ r_in := by dsimp [r_in]; split_ifs <;> linarith
  have hr_in_lt : r_in < r := by dsimp [r_in]; split_ifs <;> linarith
  have hr_out_gt : r < r_out := by dsimp [r_out]; linarith
  have hr_out_lt : r_out < r₁ := by dsimp [r_out]; linarith
  have hdiff_in_out (z : ℂ) (hz_lo : r_in < |z.im|) (hz_hi : |z.im| < r_out) :
      stripBoundaryCauchy r_out F z - stripBoundaryCauchy r_in F z = F z :=
    stripBoundaryCauchy_sub_eq_of_band hr_in_gt hr_in_nonneg (hr_in_lt.trans hr_out_gt)
      hr_out_lt hper hF hz_lo hz_hi
  let S_in : ℂ → E := fun z ↦
    if |z.im| ≤ r then stripBoundaryCauchy r_out F z else stripBoundaryCauchy r F z + F z
  let S_out : ℂ → E := fun z ↦
    if r < |z.im| then stripBoundaryCauchy r F z
    else if r_in < |z.im| then stripBoundaryCauchy r_in F z
    else stripBoundaryCauchy r F z - F z
  have hSin_eq_out (z : ℂ) (hz : |z.im| < r_out) : S_in z = stripBoundaryCauchy r_out F z := by
    dsimp [S_in]; split_ifs with hle
    · rfl
    · rw [stripBoundaryCauchy_eq_of_analytic_inward hr_in_gt hr_in_nonneg hr_in_lt hr₁ hper hF
        (lt_of_not_ge hle), ← hdiff_in_out z (hr_in_lt.trans (lt_of_not_ge hle)) hz]; abel
  have hSout_eq_in (z : ℂ) (hz : r_in < |z.im|) : S_out z = stripBoundaryCauchy r_in F z := by
    dsimp [S_out]; split_ifs with hgt
    · exact stripBoundaryCauchy_eq_of_analytic_inward hr_in_gt hr_in_nonneg hr_in_lt hr₁ hper hF hgt
    · rfl
  have hSout_eq_sub (z : ℂ) (_ : r₀ < |z.im|) (hzr : |z.im| < r) :
      S_out z = stripBoundaryCauchy r F z - F z := by
    dsimp [S_out]; rw [ite_eq_right (not_lt_of_gt hzr)]; split_ifs with hgt
    · rw [stripBoundaryCauchy_eq_of_analytic_outward hr₀ hr_out_gt hr_out_lt hper hF hzr,
        ← hdiff_in_out z hgt (hzr.trans hr_out_gt)]; abel
    · rfl
  have hopen_abs (a b : ℝ) : IsOpen {w : ℂ | a < |w.im| ∧ |w.im| < b} :=
    (isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_im)).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hanS_ne (s : ℝ) (hs_nn : 0 ≤ s) (hs0 : r₀ < s) (hs1 : s < r₁)
      (z : ℂ) (hz : |z.im| ≠ s) : AnalyticAt ℂ (stripBoundaryCauchy s F) z := by
    have hs_abs : r₀ < |s| ∧ |s| < r₁ := by rw [abs_of_nonneg hs_nn]; exact ⟨hs0, hs1⟩
    exact (analyticOnNhd_stripBoundaryCauchy
      ((hF.continuousOn.comp (by fun_prop) fun x _ ↦ by
        simpa [abs_neg] using hs_abs).intervalIntegrable)
      ((hF.continuousOn.comp (by fun_prop) fun x _ ↦ by
        simpa using hs_abs).intervalIntegrable)) z
      (by rintro (h | h) <;> exact hz (by simp [h, abs_of_nonneg hs_nn]))
  have hSin_an : AnalyticOnNhd ℂ S_in {z : ℂ | |z.im| < r₁} := fun z hz ↦ by
    rcases lt_or_ge |z.im| r_out with hlt | hge
    · exact (hanS_ne r_out (hr.le.trans hr_out_gt.le) (hr₀.trans hr_out_gt) hr_out_lt z
        hlt.ne).congr (Eventually.mono ((isOpen_lt (continuous_abs.comp Complex.continuous_im)
          (continuous_const (y := r_out))).mem_nhds hlt) fun w hw ↦ (hSin_eq_out w hw).symm)
    · have hgt : r < |z.im| := hr_out_gt.trans_le hge
      exact ((hanS_ne r hr.le hr₀ hr₁ z hgt.ne').add
        (hF.analyticAt ((hopen_abs r₀ r₁).mem_nhds ⟨hr₀.trans hgt, hz⟩))).congr
        (Eventually.mono ((hopen_abs r r₁).mem_nhds ⟨hgt, hz⟩) fun w hw ↦ by
          dsimp [S_in]; rw [ite_eq_right (not_le_of_gt hw.1)])
  have hSout_an : AnalyticOnNhd ℂ S_out {z : ℂ | r₀ < |z.im|} := fun z hz ↦ by
    rcases lt_or_ge r_in |z.im| with hlt | hge
    · exact (hanS_ne r_in hr_in_nonneg hr_in_gt (hr_in_lt.trans hr₁) z hlt.ne').congr
        (Eventually.mono ((isOpen_lt (continuous_const (y := r_in))
          (continuous_abs.comp Complex.continuous_im)).mem_nhds hlt)
          fun w hw ↦ (hSout_eq_in w hw).symm)
    · have hzr : |z.im| < r := hge.trans_lt hr_in_lt
      exact ((hanS_ne r hr.le hr₀ hr₁ z hzr.ne).sub
        (hF.analyticAt ((hopen_abs r₀ r₁).mem_nhds ⟨hz, hzr.trans hr₁⟩))).congr
        (Eventually.mono ((hopen_abs r₀ r).mem_nhds ⟨hz, hzr⟩)
          fun w hw ↦ (hSout_eq_sub w hw.1 hw.2).symm)
  have hSin_in (z : ℂ) (hz : |z.im| < r) : S_in z = stripBoundaryCauchy r F z := by
    rw [hSin_eq_out z (hz.trans hr_out_gt)]
    exact (stripBoundaryCauchy_eq_of_analytic_outward hr₀ hr_out_gt hr_out_lt hper hF hz).symm
  have hSout_out (z : ℂ) (hz : r < |z.im|) : S_out z = stripBoundaryCauchy r F z := by
    dsimp [S_out]; exact ite_eq_left hz
  refine ⟨S_in, S_out, hSin_an, hSout_an, ?_, ?_, hSin_in, hSout_out, ?_, fun x ↦ ?_⟩
  · intro z; dsimp [S_in]; simp [stripBoundaryCauchy_add_two_pi, hper z]
  · intro z; dsimp [S_out]; simp [stripBoundaryCauchy_add_two_pi, hper z]
  · intro z hz0 hz1
    rcases lt_trichotomy |z.im| r with hlt | heq | hgt
    · rw [hSin_in z hlt, hSout_eq_sub z hz0 hlt]; abel
    · rw [hSin_eq_out z (heq ▸ hr_out_gt), hSout_eq_in z (heq ▸ hr_in_lt)]
      exact hdiff_in_out z (heq ▸ hr_in_lt) (heq ▸ hr_out_gt)
    · dsimp [S_in]; rw [ite_eq_right (not_le_of_gt hgt), hSout_out z hgt]; abel
  · have hm_pos : ∀ᶠ w in 𝓝[{z : ℂ | z.im < r}] ((x : ℂ) + (r : ℂ) * Complex.I), -r < w.im :=
      nhdsWithin_le_nhds ((isOpen_lt (continuous_const (y := -r))
        Complex.continuous_im).mem_nhds (by simp; linarith))
    have hm_neg : ∀ᶠ w in 𝓝[{z : ℂ | -r < z.im}] ((x : ℂ) - (r : ℂ) * Complex.I), w.im < r :=
      nhdsWithin_le_nhds ((isOpen_lt Complex.continuous_im
        (continuous_const (y := r))).mem_nhds (by simp; linarith))
    exact ⟨tendsto_stripBoundaryCauchy_nhdsWithin
        (hSin_an _ (by simp [abs_of_pos hr, hr₁])).continuousAt
        (by filter_upwards [self_mem_nhdsWithin, hm_pos] with w hw1 hw2
            exact hSin_in w (abs_lt.mpr ⟨hw2, hw1⟩)),
      tendsto_stripBoundaryCauchy_nhdsWithin
        (hSout_an _ (by simp [abs_of_pos hr, hr₀])).continuousAt
        (Eventually.mono self_mem_nhdsWithin
          fun w hw ↦ hSout_out w (lt_of_lt_of_le hw (le_abs_self w.im))),
      tendsto_stripBoundaryCauchy_nhdsWithin
        (hSin_an _ (by simp [abs_of_pos hr, hr₁])).continuousAt
        (by filter_upwards [self_mem_nhdsWithin, hm_neg] with w hw1 hw2
            exact hSin_in w (abs_lt.mpr ⟨hw1, hw2⟩)),
      tendsto_stripBoundaryCauchy_nhdsWithin
        (hSout_an _ (by simp [abs_of_pos hr, hr₀])).continuousAt
        (Eventually.mono self_mem_nhdsWithin
          fun w hw ↦ hSout_out w (lt_of_lt_of_le (by linarith) (neg_le_abs w.im)))⟩

private lemma norm_periodicLineCauchyTransform_le {y₀ δ M : ℝ} {g : ℝ → E} {z : ℂ}
    (hδ : 0 < δ) (hdist : δ ≤ |y₀ - z.im|)
    (hg_int : IntervalIntegrable g volume 0 (2 * Real.pi))
    (hg_bd : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖g x‖ ≤ M) :
    ‖periodicLineCauchyTransform y₀ g z‖ ≤
      ((1 + Real.exp (-δ / 2)) / (1 - Real.exp (-δ / 2))) * M / 2 := by
  let K : ℝ := (1 + Real.exp (-δ / 2)) / (1 - Real.exp (-δ / 2))
  have hK : 0 ≤ K := div_nonneg (by positivity)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le
  have hz_ne : z.im ≠ y₀ := fun h ↦ by rw [h, sub_self, abs_zero] at hdist; linarith
  have hcont : Continuous fun x : ℝ ↦ cotHalfKernel ((x : ℂ) + (y₀ : ℂ) * Complex.I) z := by
    have heq : (fun x : ℝ ↦ cotHalfKernel ((x : ℂ) + (y₀ : ℂ) * Complex.I) z) =
        fun x : ℝ ↦ cotHalfKernel x (z - (y₀ : ℂ) * Complex.I) := funext fun x ↦ by
      rw [cotHalfKernel_def, cotHalfKernel_def]; congr 2; ring
    rw [heq]; exact continuous_cotHalfKernel_left (by simpa [sub_ne_zero] using hz_ne)
  have hint_le :
      ‖∫ x in (0 : ℝ)..(2 * Real.pi), cotHalfKernel ((x : ℂ) + (y₀ : ℂ) * Complex.I) z • g x‖ ≤
        K * M * (2 * Real.pi) :=
    (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans <|
      (intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (hg_int.continuousOn_smul hcont.continuousOn).norm intervalIntegrable_const fun x hx ↦ by
          rw [norm_smul]
          exact mul_le_mul (norm_cotHalfKernel_le hδ (by simpa using hdist)) (hg_bd x hx)
            (norm_nonneg _) hK).trans_eq
        (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring)
  have hnorm_c : ‖(4 * Real.pi * Complex.I : ℂ)⁻¹‖ = (4 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_mul, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]; norm_num
  rw [periodicLineCauchyTransform_def]; simp_rw [← cotHalfKernel_def]; rw [norm_smul, hnorm_c]
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
    (by dsimp [K]; field_simp [Real.pi_ne_zero]; ring)

/-- **Uniform off-contour norm bound for `Complex.stripBoundaryCauchy`**: when `0 < δ`,
`δ ≤ |(-r') - z.im|`, `δ ≤ |r' - z.im|`, and `‖F (x ∓ r' * I)‖ ≤ M` on `[0, 2 * π]`,
`‖stripBoundaryCauchy r' F z‖ ≤ ((1 + exp (-δ / 2)) / (1 - exp (-δ / 2))) * M`. -/
theorem norm_stripBoundaryCauchy_le {r' δ M : ℝ} {F : ℂ → E} {z : ℂ}
    (hδ : 0 < δ) (hbot_dist : δ ≤ |(-r') - z.im|) (htop_dist : δ ≤ |r' - z.im|)
    (hbot_int : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) - (r' : ℂ) * Complex.I))
      volume 0 (2 * Real.pi))
    (htop_int : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (r' : ℂ) * Complex.I))
      volume 0 (2 * Real.pi))
    (hbot : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖F ((x : ℂ) - (r' : ℂ) * Complex.I)‖ ≤ M)
    (htop : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖F ((x : ℂ) + (r' : ℂ) * Complex.I)‖ ≤ M) :
    ‖stripBoundaryCauchy r' F z‖ ≤
      ((1 + Real.exp (-δ / 2)) / (1 - Real.exp (-δ / 2))) * M := by
  rw [stripBoundaryCauchy_eq_sub_periodicLineCauchyTransform]
  have hb := norm_periodicLineCauchyTransform_le (y₀ := -r') hδ hbot_dist hbot_int hbot
  have ht := norm_periodicLineCauchyTransform_le (y₀ := r') hδ htop_dist htop_int htop
  exact (norm_sub_le _ _).trans ((add_le_add hb ht).trans_eq (by ring))

end ContourDeformation

/-! ### Part 5: Evaluation and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for `Complex.periodicCauchyTransform_analytic_extension`: for
`g w = exp (I * w)`, the upper and lower analytic extensions across `ℝ` have difference
`exp (I * z)` on `{z | |z.im| < 1}`. -/
theorem periodicCauchyTransform_analytic_extension_exp_I_witness {z : ℂ} (hz : |z.im| < 1) :
    periodicLineCauchyTransform (-1)
        (fun x : ℝ ↦ Complex.exp (Complex.I * ((x : ℂ) - 1 * Complex.I))) z -
      periodicLineCauchyTransform 1
        (fun x : ℝ ↦ Complex.exp (Complex.I * ((x : ℂ) + 1 * Complex.I))) z =
      Complex.exp (Complex.I * z) := by
  have hper : Function.Periodic (fun w : ℂ ↦ Complex.exp (Complex.I * w)) (2 * Real.pi) :=
    fun w ↦ by
      dsimp only; rw [mul_add, Complex.exp_add,
        show Complex.I * (2 * (Real.pi : ℂ)) = (1 : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact (periodicCauchyTransform_analytic_extension (ρ := 2) (r := 1) one_pos one_lt_two hper
    (Complex.differentiable_exp.comp (by fun_prop)).differentiableOn).2.2.2.2 z hz

/-- Non-vacuity witness for `Complex.trigSum_div_cos_tendsto`: `z ↦ (cos z + 2 * sin z) / cos z`
tends to `1 + 2 * I` as `z.im → +∞` and to `1 - 2 * I` as `z.im → -∞`. -/
theorem trigSum_div_cos_tendsto_witness :
    Tendsto (fun z : ℂ ↦ (Complex.cos z + 2 * Complex.sin z) / Complex.cos z)
        (Filter.comap Complex.im Filter.atTop) (𝓝 (1 + 2 * Complex.I)) ∧
      Tendsto (fun z : ℂ ↦ (Complex.cos z + 2 * Complex.sin z) / Complex.cos z)
        (Filter.comap Complex.im Filter.atBot) (𝓝 (1 - 2 * Complex.I)) := by
  let a : ℕ → ℂ := fun k ↦ if k = 1 then 1 else 0
  let b : ℕ → ℂ := fun k ↦ if k = 1 then 2 else 0
  have h := trigSum_div_cos_tendsto (n := 1) le_rfl a b
  have heq : (fun z : ℂ ↦ (∑ k ∈ Finset.range (1 + 1),
      (a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z))) /
        Complex.cos (((1 : ℕ) : ℂ) * z)) =
      fun z : ℂ ↦ (Complex.cos z + 2 * Complex.sin z) / Complex.cos z := by
    ext z; simp [Finset.sum_range_succ, a, b]
  rw [heq] at h; simpa [a, b, mul_comm Complex.I 2] using h

/-- Sharpness witness for `Complex.eq_const_of_differentiable_periodic_bounded`: `z ↦ exp (I * z)`
is `2 * π`-periodic, entire, and bounded along `comap im atTop`, yet not constant (demonstrating
the necessity of boundedness along `comap im atBot`). -/
theorem exp_I_mul_not_const_periodic_witness :
    Differentiable ℂ (fun z : ℂ ↦ Complex.exp (Complex.I * z)) ∧
      Function.Periodic (fun z : ℂ ↦ Complex.exp (Complex.I * z)) (2 * Real.pi) ∧
      BoundedAtFilter (Filter.comap Complex.im Filter.atTop)
        (fun z : ℂ ↦ Complex.exp (Complex.I * z)) ∧
      ¬ ∃ c : ℂ, ∀ z : ℂ, Complex.exp (Complex.I * z) = c := by
  refine ⟨Complex.differentiable_exp.comp (by fun_prop), fun z ↦ ?_, ?_, ?_⟩
  · dsimp only; rw [mul_add, Complex.exp_add,
      show Complex.I * (2 * (Real.pi : ℂ)) = (1 : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [BoundedAtFilter, Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
    rw [Complex.norm_exp, show (Complex.I * z).re = -z.im by simp [Complex.mul_re] ]
    have hle := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz.le)
    simpa only [Pi.one_apply, norm_one, mul_one] using hle
  · rintro ⟨c, hc⟩
    have h0 := hc 0; have h1 := hc Complex.I
    simp only [mul_zero, Complex.exp_zero] at h0; rw [Complex.I_mul_I, ← h0] at h1
    have hnorm := congrArg norm h1
    rw [Complex.norm_exp, (by norm_num : (-1 : ℂ).re = -1), norm_one] at hnorm
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

end Witnesses
end Complex
