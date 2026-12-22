module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Typically Real Holomorphic Functions and Semidisc-to-Right-Half-Plane Mappings

Theory of typically real holomorphic functions (`Complex.IsTypicallyReal`) on the open unit disc
`Metric.ball (0 : ℂ) 1`, Schwarz conjugate-reflection symmetry and real Taylor/polynomial
coefficients, univalent real-symmetric membership, the equivalence between odd holomorphic maps
from the right unit semidisc `{z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re}` to the open right half-plane
`{w : ℂ | 0 < w.re}` and typically real rotations, closed-semicircle boundary nonnegativity, and
positive/negative witnesses.

## Main declarations

* `Complex.IsTypicallyReal`, `Complex.isTypicallyReal_def`, `Complex.isTypicallyReal_iff`:
  definition and characterizing equivalence for typically real functions on `Metric.ball (0 : ℂ) 1`.
* `Complex.IsTypicallyReal.differentiableOn`, `Complex.IsTypicallyReal.im_eq_zero_of_mem_Ioo`,
  `Complex.IsTypicallyReal.im_mul_im_pos`, `Complex.IsTypicallyReal.im_pos_of_im_pos`,
  `Complex.IsTypicallyReal.im_neg_of_im_neg`, `Complex.IsTypicallyReal.congr`,
  `Complex.IsTypicallyReal.add`, `Complex.IsTypicallyReal.smul_of_pos`,
  `Complex.isTypicallyReal_iff_differentiableOn_im_mul_im_pos`: projections, invariance under
  agreement on `Metric.ball (0 : ℂ) 1`, positive cone closure, and automatic real-axis reality via
  continuity.
* `Complex.conj_map_of_differentiableOn_of_mem_Ioo_im_eq_zero`,
  `Complex.iteratedDeriv_zero_im_eq_zero_of_conj_map`, `Complex.IsTypicallyReal.conj_map`,
  `Complex.IsTypicallyReal.iteratedDeriv_zero_im`,
  `Complex.coeff_im_eq_zero_of_Ioo_eval_im_eq_zero`,
  `Complex.exists_real_poly_of_Ioo_eval_im_eq_zero`,
  `Complex.IsTypicallyReal.exists_real_poly`: Schwarz reflection on `Metric.ball (0 : ℂ) 1` and
  real-coefficient rigidity for power series and polynomials.
* `Complex.IsTypicallyReal.of_injOn_of_conj`, `Complex.IsSchlicht.isTypicallyReal_of_conj`,
  `Complex.IsSchlicht.isTypicallyReal_of_Ioo`, `Complex.IsTypicallyReal.of_polynomial_injOn`:
  real-symmetric univalent functions and real injective polynomials are typically real.
* `Complex.mapsTo_semidisc_rhp_iff_isTypicallyReal`,
  `Complex.re_exp_mul_I_nonneg_of_continuousOn_of_mapsTo_semidisc_rhp`,
  `Complex.im_exp_mul_I_nonneg_of_continuousOn_of_isTypicallyReal`: odd semidisc-to-RHP
  equivalence and closed semicircle boundary nonnegativity.
* `Complex.isTypicallyReal_id`, `Complex.exists_isTypicallyReal`,
  `Complex.isTypicallyReal_add_cube`, `Complex.not_isTypicallyReal_neg_id`,
  `Complex.not_isTypicallyReal_const`, `Complex.mapsTo_semidisc_rhp_id`,
  `Complex.not_mapsTo_semidisc_rhp_neg_id`: positive, non-univalent, and negative witnesses.

## References

* Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, Iryna Tarasenko, *An extremal problem for
  odd univalent polynomials*, arXiv:2208.02054 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Polynomial Topology

namespace Complex

private lemma ofReal_mem_ball_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact hx

private lemma conj_mem_ball_zero_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
  simpa [mem_ball_zero_iff, norm_conj] using hz

private lemma mul_I_mem_ball_zero_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.I * z ∈ Metric.ball (0 : ℂ) 1 := by
  simpa [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul] using hz

private lemma neg_I_mul_mem_ball_zero_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    -Complex.I * z ∈ Metric.ball (0 : ℂ) 1 := by
  simpa [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I, one_mul] using hz

/-! ### Typically real functions: definition, closure, and continuity criterion -/

/-- A function `f : ℂ → ℂ` is *typically real* on the open unit disc `Metric.ball (0 : ℂ) 1` if it
is complex differentiable on `Metric.ball 0 1`, real-valued on `(-1, 1)`, and satisfies
`0 < (f z).im * z.im` for all `z ∈ Metric.ball 0 1` with `z.im ≠ 0`. -/
def IsTypicallyReal (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, (f (x : ℂ)).im = 0) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z.im ≠ 0 → 0 < (f z).im * z.im)

/-- Definitional unfolding of `Complex.IsTypicallyReal`. -/
theorem isTypicallyReal_def (f : ℂ → ℂ) :
    IsTypicallyReal f = (DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, (f (x : ℂ)).im = 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z.im ≠ 0 → 0 < (f z).im * z.im)) := by
  rw [IsTypicallyReal]

/-- Definitional equivalence for `Complex.IsTypicallyReal`. -/
@[simp, grind =]
theorem isTypicallyReal_iff {f : ℂ → ℂ} :
    IsTypicallyReal f ↔ DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, (f (x : ℂ)).im = 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z.im ≠ 0 → 0 < (f z).im * z.im) := by
  rw [IsTypicallyReal]

/-- Every typically real function is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsTypicallyReal.differentiableOn {f : ℂ → ℂ} (hf : IsTypicallyReal f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) :=
  hf.1

/-- Every typically real function takes real values along `(-1, 1)`. -/
theorem IsTypicallyReal.im_eq_zero_of_mem_Ioo {f : ℂ → ℂ} (hf : IsTypicallyReal f) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : (f (x : ℂ)).im = 0 :=
  hf.2.1 x hx

/-- For a typically real function `f`, `(f z).im * z.im > 0` for all non-real `z` in
`Metric.ball (0 : ℂ) 1`. -/
theorem IsTypicallyReal.im_mul_im_pos {f : ℂ → ℂ} (hf : IsTypicallyReal f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (him : z.im ≠ 0) : 0 < (f z).im * z.im :=
  hf.2.2 z hz him

/-- A typically real function maps the upper open semidisc into the open upper half-plane. -/
theorem IsTypicallyReal.im_pos_of_im_pos {f : ℂ → ℂ} (hf : IsTypicallyReal f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (him : 0 < z.im) : 0 < (f z).im :=
  pos_of_mul_pos_left (hf.im_mul_im_pos hz him.ne') him.le

/-- A typically real function maps the lower open semidisc into the open lower half-plane. -/
theorem IsTypicallyReal.im_neg_of_im_neg {f : ℂ → ℂ} (hf : IsTypicallyReal f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (him : z.im < 0) : (f z).im < 0 :=
  neg_of_mul_pos_left (hf.im_mul_im_pos hz him.ne) him.le

/-- Membership in `Complex.IsTypicallyReal` depends only on the values on `Metric.ball (0 : ℂ) 1`.
-/
theorem IsTypicallyReal.congr {f₁ f₂ : ℂ → ℂ} (hf : IsTypicallyReal f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsTypicallyReal f₂ := by
  refine ⟨hf.differentiableOn.congr heq.symm, fun x hx ↦ ?_, fun z hz him ↦ ?_⟩
  · rw [← heq (ofReal_mem_ball_of_mem_Ioo hx)]
    exact hf.im_eq_zero_of_mem_Ioo hx
  · rw [← heq hz]
    exact hf.im_mul_im_pos hz him

/-- The class `Complex.IsTypicallyReal` is closed under pointwise addition. -/
theorem IsTypicallyReal.add {f g : ℂ → ℂ} (hf : IsTypicallyReal f) (hg : IsTypicallyReal g) :
    IsTypicallyReal (f + g) := by
  refine ⟨hf.differentiableOn.add hg.differentiableOn, fun x hx ↦ ?_, fun z hz him ↦ ?_⟩
  · simp [hf.im_eq_zero_of_mem_Ioo hx, hg.im_eq_zero_of_mem_Ioo hx]
  · simp only [Pi.add_apply, add_im, add_mul]
    exact add_pos (hf.im_mul_im_pos hz him) (hg.im_mul_im_pos hz him)

/-- The class `Complex.IsTypicallyReal` is closed under strictly positive real scalar
multiplication. -/
theorem IsTypicallyReal.smul_of_pos {f : ℂ → ℂ} (hf : IsTypicallyReal f) {c : ℝ} (hc : 0 < c) :
    IsTypicallyReal (c • f) := by
  refine ⟨(hf.differentiableOn.const_smul (c : ℂ)).congr fun _ _ ↦ by simp [Complex.real_smul],
    fun x hx ↦ ?_, fun z hz him ↦ ?_⟩
  · simp [Complex.real_smul, hf.im_eq_zero_of_mem_Ioo hx]
  · simp only [Pi.smul_apply, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    rw [mul_assoc]
    exact mul_pos hc (hf.im_mul_im_pos hz him)

/-- For a function complex differentiable on `Metric.ball (0 : ℂ) 1`, reality on `(-1, 1)` follows
automatically from `0 < (f z).im * z.im` off the real axis. -/
theorem isTypicallyReal_iff_differentiableOn_im_mul_im_pos {f : ℂ → ℂ} :
    IsTypicallyReal f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z.im ≠ 0 → 0 < (f z).im * z.im := by
  refine ⟨fun hf ↦ ⟨hf.1, hf.2.2⟩, fun ⟨hd, hpos⟩ ↦ ⟨hd, fun x hx ↦ ?_, hpos⟩⟩
  have hxball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := ofReal_mem_ball_of_mem_Ioo hx
  have hcont : ContinuousAt f (x : ℂ) := hd.continuousOn.continuousAt (isOpen_ball.mem_nhds hxball)
  set r : ℝ := (1 - |x|) / 2
  have hr_pos : 0 < r := by
    dsimp [r]
    linarith [abs_lt.mpr hx]
  have hlim_pos : Tendsto (fun ε : ℝ ↦ (f ((x : ℂ) + (ε : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (f (x : ℂ)).im) := by
    have hmap : Tendsto (fun ε : ℝ ↦ (x : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have hc : Continuous (fun ε : ℝ ↦ (x : ℂ) + (ε : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (Complex.continuous_im.tendsto _).comp (hcont.tendsto.comp hmap)
  have hlim_neg : Tendsto (fun ε : ℝ ↦ (f ((x : ℂ) - (ε : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (f (x : ℂ)).im) := by
    have hmap : Tendsto (fun ε : ℝ ↦ (x : ℂ) - (ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have hc : Continuous (fun ε : ℝ ↦ (x : ℂ) - (ε : ℂ) * Complex.I) :=
        continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (Complex.continuous_im.tendsto _).comp (hcont.tendsto.comp hmap)
  have hge : 0 ≤ (f (x : ℂ)).im := by
    refine ge_of_tendsto hlim_pos ?_
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
    have hz : (x : ℂ) + (ε : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      calc ‖(x : ℂ) + (ε : ℂ) * Complex.I‖
          ≤ ‖(x : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |x| + ε := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1]
        _ < |x| + r := by linarith [hε.2]
        _ < 1 := by dsimp [r]; linarith [abs_lt.mpr hx]
    have him : 0 < ((x : ℂ) + (ε : ℂ) * Complex.I).im := by simp [hε.1]
    exact (pos_of_mul_pos_left (hpos _ hz him.ne') him.le).le
  have hle : (f (x : ℂ)).im ≤ 0 := by
    refine le_of_tendsto hlim_neg ?_
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
    have hz : (x : ℂ) - (ε : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      calc ‖(x : ℂ) - (ε : ℂ) * Complex.I‖
          ≤ ‖(x : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ = |x| + ε := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1]
        _ < |x| + r := by linarith [hε.2]
        _ < 1 := by dsimp [r]; linarith [abs_lt.mpr hx]
    have him : ((x : ℂ) - (ε : ℂ) * Complex.I).im < 0 := by simp [hε.1]
    exact (neg_of_mul_pos_left (hpos _ hz him.ne) him.le).le
  exact le_antisymm hle hge

/-! ### Schwarz reflection and real-coefficient symmetry -/

/-- **Schwarz reflection on the unit disc:** any function holomorphic on `Metric.ball (0 : ℂ) 1` and
real-valued on `(-1, 1)` satisfies `f (starRingEnd ℂ z) = starRingEnd ℂ (f z)` throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem conj_map_of_differentiableOn_of_mem_Ioo_im_eq_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hreal : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (f (x : ℂ)).im = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z) := by
  let g : ℂ → ℂ := starRingEnd ℂ ∘ f ∘ starRingEnd ℂ
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) := fun z hz ↦
    (differentiableAt_conj_conj_iff.mpr (hf.differentiableAt
      (isOpen_ball.mem_nhds (conj_mem_ball_zero_one hz)))).differentiableWithinAt
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 1) := hf.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) := hg.analyticOnNhd isOpen_ball
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = f w := by
    rw [Filter.frequently_iff]
    intro U hU
    rcases mem_nhdsWithin_iff.mp hU with ⟨δ, hδ_pos, hδ_sub⟩
    let x : ℝ := min (1 / 2) (δ / 2)
    have hx_pos : 0 < x := lt_min (by norm_num) (half_pos hδ_pos)
    have hx_ioo : x ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith, (min_le_left _ _).trans_lt (by norm_num)⟩
    have hx_mem : (x : ℂ) ∈ Metric.ball (0 : ℂ) δ ∩ ({0} : Set ℂ)ᶜ := by
      refine ⟨?_, Complex.ofReal_ne_zero.mpr hx_pos.ne'⟩
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    refine ⟨(x : ℂ), hδ_sub hx_mem, ?_⟩
    simp only [g, Function.comp_apply, Complex.conj_ofReal]
    exact Complex.conj_eq_iff_im.mpr (hreal x hx_ioo)
  have heq : Set.EqOn g f (Metric.ball 0 1) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hg_an hf_an
      (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos) hfreq
  intro z hz
  have hgz := heq (conj_mem_ball_zero_one hz)
  simpa [g] using hgz.symm

private lemma iteratedDeriv_conj_conj (f : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) =
      starRingEnd ℂ ∘ iteratedDeriv n f ∘ starRingEnd ℂ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratedDeriv_succ, ih, deriv_conj_conj, ← iteratedDeriv_succ]

/-- Any function satisfying `f (starRingEnd ℂ z) = starRingEnd ℂ (f z)` on `Metric.ball (0 : ℂ) 1`
has real iterated derivatives at the origin. -/
theorem iteratedDeriv_zero_im_eq_zero_of_conj_map {f : ℂ → ℂ}
    (hconj : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) (n : ℕ) :
    (iteratedDeriv n f 0).im = 0 := by
  have hev : starRingEnd ℂ ∘ f ∘ starRingEnd ℂ =ᶠ[𝓝 (0 : ℂ)] f := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun z hz ↦ ?_
    simp only [Function.comp_apply]
    rw [hconj z hz, RingHomCompTriple.comp_apply]
    simp
  have hEq := hev.iteratedDeriv_eq n
  rw [iteratedDeriv_conj_conj] at hEq
  simp only [Function.comp_apply, map_zero] at hEq
  exact Complex.conj_eq_iff_im.mp hEq

/-- Every typically real function commutes with complex conjugation on `Metric.ball (0 : ℂ) 1`. -/
theorem IsTypicallyReal.conj_map {f : ℂ → ℂ} (hf : IsTypicallyReal f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : f (starRingEnd ℂ z) = starRingEnd ℂ (f z) :=
  conj_map_of_differentiableOn_of_mem_Ioo_im_eq_zero hf.differentiableOn
    (fun _ hx ↦ hf.im_eq_zero_of_mem_Ioo hx) z hz

/-- Every typically real function has real Taylor derivatives `(iteratedDeriv n f 0).im = 0` at
the origin. -/
theorem IsTypicallyReal.iteratedDeriv_zero_im {f : ℂ → ℂ} (hf : IsTypicallyReal f) (n : ℕ) :
    (iteratedDeriv n f 0).im = 0 :=
  iteratedDeriv_zero_im_eq_zero_of_conj_map (fun _ hz ↦ hf.conj_map hz) n

/-- Every complex polynomial taking real values on `(-1, 1)` has purely real coefficients. -/
theorem coeff_im_eq_zero_of_Ioo_eval_im_eq_zero {P : ℂ[X]}
    (hreal : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (P.eval (x : ℂ)).im = 0) (n : ℕ) :
    (P.coeff n).im = 0 := by
  have heq : P.map (starRingEnd ℂ) = P := by
    refine Polynomial.eq_of_infinite_eval_eq (P.map (starRingEnd ℂ)) P ?_
    have hinf : ((fun x : ℝ ↦ (x : ℂ)) '' Set.Ioo (-1 : ℝ) 1).Infinite :=
      (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).image Complex.ofReal_injective.injOn
    refine hinf.mono fun z hz ↦ ?_
    rcases hz with ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rw [← Complex.conj_ofReal x, Polynomial.eval_map_apply, Complex.conj_ofReal]
    exact Complex.conj_eq_iff_im.mpr (hreal x hx)
  have hcoeff := congrArg (fun R : ℂ[X] ↦ R.coeff n) heq
  rw [Polynomial.coeff_map] at hcoeff
  exact Complex.conj_eq_iff_im.mp hcoeff

private lemma exists_real_poly_of_forall_coeff_im_eq_zero {P : ℂ[X]}
    (him : ∀ n : ℕ, (P.coeff n).im = 0) : ∃ Q : ℝ[X], P = Q.map (algebraMap ℝ ℂ) := by
  refine ⟨∑ n ∈ P.support, Polynomial.C (P.coeff n).re * Polynomial.X ^ n, ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Polynomial.mem_support_iff]
  by_cases hn : P.coeff n = 0
  · simp [hn]
  · simp only [hn, ne_eq, not_false_eq_true, ↓reduceIte]
    exact Complex.ext rfl (by simp [him n])

/-- Every complex polynomial taking real values on `(-1, 1)` is the base change of a real
polynomial. -/
theorem exists_real_poly_of_Ioo_eval_im_eq_zero {P : ℂ[X]}
    (hreal : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (P.eval (x : ℂ)).im = 0) :
    ∃ Q : ℝ[X], P = Q.map (algebraMap ℝ ℂ) :=
  exists_real_poly_of_forall_coeff_im_eq_zero (coeff_im_eq_zero_of_Ioo_eval_im_eq_zero hreal)

/-- Any polynomial whose evaluation is typically real on `Metric.ball (0 : ℂ) 1` comes from a real
polynomial. -/
theorem IsTypicallyReal.exists_real_poly {P : ℂ[X]}
    (hP : IsTypicallyReal (fun z ↦ P.eval z)) :
    ∃ Q : ℝ[X], P = Q.map (algebraMap ℝ ℂ) :=
  exists_real_poly_of_Ioo_eval_im_eq_zero fun _ hx ↦ hP.im_eq_zero_of_mem_Ioo hx

/-! ### Real-symmetric univalent functions are typically real -/

/-- Any holomorphic injective map on `Metric.ball (0 : ℂ) 1` satisfying `0 < (deriv f 0).re`,
`(deriv f 0).im = 0`, and conjugate symmetry `f (starRingEnd ℂ z) = starRingEnd ℂ (f z)` is
typically real. -/
theorem IsTypicallyReal.of_injOn_of_conj {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hd_re : 0 < (deriv f 0).re) (hd_im : (deriv f 0).im = 0)
    (hconj : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) :
    IsTypicallyReal f := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf0_im : (f 0).im = 0 := by
    have h := hconj 0 h0
    rw [map_zero] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  have hreal : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (f (x : ℂ)).im = 0 := fun x hx ↦ by
    have h := hconj (x : ℂ) (ofReal_mem_ball_of_mem_Ioo hx)
    rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z.im ≠ 0 → (f z).im ≠ 0 := fun z hz him hfim ↦ by
    have hfc : f (starRingEnd ℂ z) = f z := by
      rw [hconj z hz, Complex.conj_eq_iff_im.mpr hfim]
    have hzc : starRingEnd ℂ z = z := hinj (conj_mem_ball_zero_one hz) hz hfc
    exact him (Complex.conj_eq_iff_im.mp hzc)
  have hd0 : HasDerivAt f ((deriv f 0).re : ℂ) 0 := by
    have hd := (hf.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    rwa [show deriv f 0 = ((deriv f 0).re : ℂ) from Complex.ext rfl hd_im] at hd
  have hslope : Tendsto (fun y : ℝ ↦ (f ((y : ℂ) * Complex.I)).im / y)
      (𝓝[>] 0) (𝓝 (deriv f 0).re) := by
    have hy : Tendsto (fun y : ℝ ↦ (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun y : ℝ ↦ (y : ℂ) * Complex.I) :=
          Complex.continuous_ofReal.mul continuous_const
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
    have hlim := ((Complex.continuous_re.tendsto _).comp
      (hd0.tendsto_slope_zero.comp hy))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    simp only [Function.comp_apply, zero_add, smul_eq_mul]
    have hy0 : y ≠ 0 := hy.ne'
    simp [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hf0_im]
    field_simp [hy0]
  obtain ⟨y₀, hy₀_pos, hy₀_Ioo⟩ :=
    ((hslope.eventually (lt_mem_nhds hd_re)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  let z₀ : ℂ := (y₀ : ℂ) * Complex.I
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hy₀_Ioo.1]
    exact hy₀_Ioo.2
  have hz₀_im : 0 < z₀.im := by simpa [z₀] using hy₀_Ioo.1
  have hfz₀_pos : 0 < (f z₀).im := by
    have hmul := mul_pos hy₀_pos hy₀_Ioo.1
    rwa [div_mul_cancel₀ _ hy₀_Ioo.1.ne'] at hmul
  have hupper : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < z.im → 0 < (f z).im := by
    intro z hz him
    by_contra hle
    push Not at hle
    let γ : ℝ → ℂ := fun t ↦ (1 - t) • z₀ + t • z
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦
      (convex_ball (0 : ℂ) 1) hz₀_ball hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hγ_im : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).im := fun t ht ↦ by
      simp only [γ, add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using hz₀_im
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hz₀_im.le)
          (mul_pos ht_pos him)
    have hcont_γ : ContinuousOn (fun t ↦ (f (γ t)).im) (Set.Icc 0 1) := by
      refine Complex.continuous_im.comp_continuousOn (hf.continuousOn.comp ?_ hγ_mem)
      exact ((continuous_const.sub continuous_id).smul continuous_const).continuousOn.add
        (continuous_id.smul continuous_const).continuousOn
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hcont_γ
      ⟨by simpa [γ] using hle, by simpa [γ] using hfz₀_pos.le⟩
    exact hne (γ t) (hγ_mem t ht) (hγ_im t ht).ne' hft
  refine ⟨hf, hreal, fun z hz him ↦ ?_⟩
  rcases lt_or_gt_of_ne him with hlt | hgt
  · have hpos := hupper (starRingEnd ℂ z) (conj_mem_ball_zero_one hz) (by simpa using hlt)
    rw [hconj z hz, conj_im, neg_pos] at hpos
    exact mul_pos_of_neg_of_neg hpos hlt
  · exact mul_pos (hupper z hz hgt) hgt

/-- Every normalized schlicht function `f ∈ 𝒮` that commutes with complex conjugation on
`Metric.ball (0 : ℂ) 1` is typically real. -/
theorem IsSchlicht.isTypicallyReal_of_conj {f : ℂ → ℂ} (hf : IsSchlicht f)
    (hconj : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) :
    IsTypicallyReal f :=
  IsTypicallyReal.of_injOn_of_conj hf.differentiableOn hf.injOn
    (by rw [hf.deriv_zero]; norm_num) (by rw [hf.deriv_zero]; simp) hconj

/-- Every normalized schlicht function `f ∈ 𝒮` that is real-valued on `(-1, 1)` is typically
real. -/
theorem IsSchlicht.isTypicallyReal_of_Ioo {f : ℂ → ℂ} (hf : IsSchlicht f)
    (hreal : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (f (x : ℂ)).im = 0) : IsTypicallyReal f :=
  hf.isTypicallyReal_of_conj
    (conj_map_of_differentiableOn_of_mem_Ioo_im_eq_zero hf.differentiableOn hreal)

/-- Every real polynomial `P : ℝ[X]` with `0 < P.derivative.eval 0` that is injective on
`Metric.ball (0 : ℂ) 1` defines a typically real function on `Metric.ball (0 : ℂ) 1`. -/
theorem IsTypicallyReal.of_polynomial_injOn {P : ℝ[X]} (hderiv : 0 < P.derivative.eval 0)
    (hinj : Set.InjOn (fun z : ℂ ↦ (P.map (algebraMap ℝ ℂ)).eval z) (Metric.ball 0 1)) :
    IsTypicallyReal (fun z : ℂ ↦ (P.map (algebraMap ℝ ℂ)).eval z) := by
  have hderiv_eq :
      deriv (fun z : ℂ ↦ (P.map (algebraMap ℝ ℂ)).eval z) 0 = ((P.derivative.eval 0 : ℝ) : ℂ) := by
    rw [Polynomial.deriv, Polynomial.derivative_map,
      show (0 : ℂ) = algebraMap ℝ ℂ 0 from (map_zero _).symm, Polynomial.eval_map_apply]
    rfl
  refine IsTypicallyReal.of_injOn_of_conj (P.map (algebraMap ℝ ℂ)).differentiableOn hinj ?_ ?_
    fun z _ ↦ ?_
  · rw [hderiv_eq]
    simpa using hderiv
  · rw [hderiv_eq]
    simp
  · have hev : (P.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = P.map (algebraMap ℝ ℂ) := by
      ext n
      simp
    conv_lhs => rw [← hev]
    exact (P.map (algebraMap ℝ ℂ)).eval_map_apply (starRingEnd ℂ) z

/-! ### Odd semidisc-to-right-half-plane equivalence and boundary nonnegativity -/

/-- **Odd semidisc-to-RHP equivalence:** an odd holomorphic function `F` on `Metric.ball (0 : ℂ) 1`
maps the open right unit semidisc `{z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re}` into the open right
half-plane `{w : ℂ | 0 < w.re}` if and only if `z ↦ Complex.I * F (-Complex.I * z)` is typically
real on `Metric.ball (0 : ℂ) 1`. -/
theorem mapsTo_semidisc_rhp_iff_isTypicallyReal {F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, F (-z) = -F z) :
    Set.MapsTo F {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} {w : ℂ | 0 < w.re} ↔
      IsTypicallyReal (fun z ↦ Complex.I * F (-Complex.I * z)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.I * F (-Complex.I * z)
  have hdf : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    have hlin : DifferentiableOn ℂ (fun z : ℂ ↦ -Complex.I * z) (Metric.ball 0 1) :=
      (differentiableOn_const (-Complex.I)).mul differentiableOn_id
    exact (differentiableOn_const Complex.I).mul
      (hf.comp hlin fun _ hz ↦ neg_I_mul_mem_ball_zero_one hz)
  refine ⟨fun hmaps ↦ isTypicallyReal_iff_differentiableOn_im_mul_im_pos.mpr ⟨hdf, ?_⟩,
    fun hf_tr w hw ↦ ?_⟩
  · intro z hz him
    rcases lt_or_gt_of_ne him with hlt | hgt
    · have hw_ball : Complex.I * z ∈ Metric.ball (0 : ℂ) 1 := mul_I_mem_ball_zero_one hz
      have hw_re : 0 < (Complex.I * z).re := by simpa using hlt
      have hFr : 0 < (F (Complex.I * z)).re := hmaps ⟨hw_ball, hw_re⟩
      have hneg : F (Complex.I * z) = -F (-Complex.I * z) := by
        simpa [neg_mul] using hodd (-Complex.I * z) (neg_I_mul_mem_ball_zero_one hz)
      have hfim : (f z).im < 0 := by
        have hre_neg : (F (-Complex.I * z)).re < 0 := by
          rw [hneg, neg_re] at hFr
          linarith
        simpa [f] using hre_neg
      exact mul_pos_of_neg_of_neg hfim hlt
    · have hw_ball : -Complex.I * z ∈ Metric.ball (0 : ℂ) 1 := neg_I_mul_mem_ball_zero_one hz
      have hw_re : 0 < (-Complex.I * z).re := by simpa using hgt
      have hFr : 0 < (F (-Complex.I * z)).re := hmaps ⟨hw_ball, hw_re⟩
      have hfim : 0 < (f z).im := by simpa [f] using hFr
      exact mul_pos hfim hgt
  · have hz_ball : Complex.I * w ∈ Metric.ball (0 : ℂ) 1 := mul_I_mem_ball_zero_one hw.1
    have hz_im : 0 < (Complex.I * w).im := by simpa using hw.2
    have hpos := hf_tr.im_pos_of_im_pos hz_ball hz_im
    have hid : -Complex.I * (Complex.I * w) = w := by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    simpa [f, hid] using hpos

/-- Any function continuous on `Metric.closedBall (0 : ℂ) 1` that maps the open right unit
semidisc `{z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re}` into `{w : ℂ | 0 < w.re}` has nonnegative real
part along the closed right unit semicircle `exp (t * Complex.I)` for `t ∈ [-π / 2, π / 2]`. -/
theorem re_exp_mul_I_nonneg_of_continuousOn_of_mapsTo_semidisc_rhp {F : ℂ → ℂ}
    (hc : ContinuousOn F (Metric.closedBall 0 1))
    (hmaps : Set.MapsTo F {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} {w : ℂ | 0 < w.re}) :
    ∀ t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      0 ≤ (F (Complex.exp ((t : ℂ) * Complex.I))).re := by
  intro t ht
  let ζ : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hζ_mem : ζ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, hζ_norm]
  have hcos : 0 ≤ Real.cos t := by
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring] at ht
    exact Real.cos_nonneg_of_mem_Icc ht
  let γ : ℝ → ℂ := fun ε ↦ ((1 - 2 * ε : ℝ) : ℂ) * ζ + (ε : ℂ)
  have hγ_ball : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), γ ε ∈ Metric.ball (0 : ℂ) 1 := fun ε hε ↦ by
    have h12 : 0 < 1 - 2 * ε := by linarith [hε.2]
    rw [mem_ball_zero_iff]
    calc ‖γ ε‖
        ≤ ‖((1 - 2 * ε : ℝ) : ℂ) * ζ‖ + ‖(ε : ℂ)‖ := norm_add_le _ _
      _ = (1 - 2 * ε) * 1 + ε := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h12, hζ_norm,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1]
      _ < 1 := by linarith [hε.1]
  have hγ_tendsto : Tendsto γ (𝓝[>] 0) (𝓝[Metric.closedBall 0 1] ζ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous γ :=
        ((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_const.mul continuous_id))).mul
          continuous_const).add Complex.continuous_ofReal
      have h0 : γ 0 = ζ := by simp [γ]
      simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
      exact ball_subset_closedBall (hγ_ball ε hε)
  have hF_tendsto : Tendsto (fun ε : ℝ ↦ (F (γ ε)).re) (𝓝[>] 0) (𝓝 (F ζ).re) :=
    (Complex.continuous_re.tendsto _).comp
      ((hc.continuousWithinAt hζ_mem).tendsto.comp hγ_tendsto)
  refine ge_of_tendsto hF_tendsto ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
  have h12 : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hre : 0 < (γ ε).re := by
    have hζ_re : ζ.re = Real.cos t := by simp [ζ]
    simp only [γ, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hζ_re]
    linarith [mul_nonneg h12.le hcos, hε.1]
  exact (hmaps ⟨hγ_ball ε hε, hre⟩).le

/-- Any function continuous on `Metric.closedBall (0 : ℂ) 1` and typically real on
`Metric.ball (0 : ℂ) 1` has nonnegative imaginary part on the upper closed semicircle
`exp (t * Complex.I)` for `t ∈ [0, π]`. -/
theorem im_exp_mul_I_nonneg_of_continuousOn_of_isTypicallyReal {f : ℂ → ℂ}
    (hc : ContinuousOn f (Metric.closedBall 0 1)) (hf : IsTypicallyReal f) :
    ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ (f (Complex.exp ((t : ℂ) * Complex.I))).im := by
  intro t ht
  let F : ℂ → ℂ := fun z ↦ -Complex.I * f (Complex.I * z)
  have hF_maps : Set.MapsTo F {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} {w : ℂ | 0 < w.re} :=
    fun z hz ↦ by
      have him := hf.im_pos_of_im_pos (mul_I_mem_ball_zero_one hz.1) (by simpa using hz.2)
      simpa [F] using him
  have hF_cont : ContinuousOn F (Metric.closedBall 0 1) := by
    refine continuousOn_const.mul (hc.comp (continuousOn_const.mul continuousOn_id) fun z hz ↦ ?_)
    simpa [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, one_mul] using hz
  have hnonneg := re_exp_mul_I_nonneg_of_continuousOn_of_mapsTo_semidisc_rhp hF_cont hF_maps
    (t - Real.pi / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hexp : Complex.I * Complex.exp (((t - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    nth_rw 1 [← Complex.exp_pi_div_two_mul_I]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hexp]
  simpa [F] using hnonneg

/-! ### Positive, non-univalent, and negative witnesses -/

/-- The identity map is typically real on `Metric.ball (0 : ℂ) 1`. -/
theorem isTypicallyReal_id : IsTypicallyReal id :=
  ⟨differentiableOn_id, fun _ _ ↦ rfl, fun _ _ him ↦ mul_self_pos.mpr him⟩

/-- Positive non-vacuity witness for `Complex.IsTypicallyReal`. -/
theorem exists_isTypicallyReal : ∃ f : ℂ → ℂ, IsTypicallyReal f :=
  ⟨id, isTypicallyReal_id⟩

/-- The non-univalent cubic `z ↦ z + z ^ 3` is typically real on `Metric.ball (0 : ℂ) 1`. -/
theorem isTypicallyReal_add_cube : IsTypicallyReal (fun z : ℂ ↦ z + z ^ 3) := by
  refine ⟨differentiableOn_id.add (differentiableOn_id.pow 3), fun x _ ↦ ?_,
    fun z hz him ↦ ?_⟩
  · simp [← Complex.ofReal_pow, ← Complex.ofReal_add]
  · have hnorm : z.re ^ 2 + z.im ^ 2 < 1 := by
      have h := mem_ball_zero_iff.mp hz
      rw [← sq_lt_sq₀ (norm_nonneg z) zero_le_one, one_pow, Complex.sq_norm,
        Complex.normSq_apply, ← sq, ← sq] at h
      exact h
    have hfactor : (z + z ^ 3).im * z.im = z.im ^ 2 * (1 + 3 * z.re ^ 2 - z.im ^ 2) := by
      rw [pow_three]
      simp only [add_im, mul_im, mul_re]
      ring
    rw [hfactor]
    exact mul_pos (sq_pos_of_ne_zero him) (by nlinarith [sq_nonneg z.re])

/-- Negative witness for `Complex.IsTypicallyReal`: `z ↦ -z` reverses the sign of imaginary parts
on the semidiscs. -/
theorem not_isTypicallyReal_neg_id : ¬ IsTypicallyReal (fun z : ℂ ↦ -z) := by
  intro hf
  have hz : (1 / 2 : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have h := hf.im_mul_im_pos hz (by simp)
  norm_num at h

/-- Negative witness for `Complex.IsTypicallyReal`: no constant function is typically real. -/
theorem not_isTypicallyReal_const (c : ℂ) : ¬ IsTypicallyReal (fun _ : ℂ ↦ c) := by
  intro hf
  have h0 : c.im = 0 := hf.im_eq_zero_of_mem_Ioo (x := 0) ⟨by norm_num, by norm_num⟩
  have hz : (1 / 2 : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have h := hf.im_mul_im_pos hz (by simp)
  simp [h0] at h

/-- The identity map sends the open right unit semidisc into the open right half-plane. -/
theorem mapsTo_semidisc_rhp_id :
    Set.MapsTo id {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} {w : ℂ | 0 < w.re} :=
  fun _ hz ↦ hz.2

/-- Negative witness: `z ↦ -z` does not map the open right unit semidisc into the open right
half-plane. -/
theorem not_mapsTo_semidisc_rhp_neg_id :
    ¬ Set.MapsTo (fun z : ℂ ↦ -z)
      {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} {w : ℂ | 0 < w.re} := by
  intro hmaps
  have hz : (1 / 2 : ℂ) ∈ {z ∈ Metric.ball (0 : ℂ) 1 | 0 < z.re} := by
    refine ⟨?_, by norm_num⟩
    rw [mem_ball_zero_iff]
    norm_num
  have h := hmaps hz
  norm_num at h

end Complex
