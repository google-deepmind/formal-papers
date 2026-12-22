module

public import PaperLib.Analysis.Fourier.JordanTest.Basic
public import PaperLib.Analysis.Fourier.Summability.Convergence

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Symmetric Dirichlet Kernel Representation and Dirichlet–Jordan Convergence on `AddCircle T`

This module develops the symmetric Dirichlet integral representation, regularized cosecant
remainder estimates, and Camille Jordan's pointwise and uniform convergence theorems for symmetric
Fourier partial sums on `AddCircle T` (`[Fact (0 < T)]`):
1. the symmetric Dirichlet integral formula expressing `circlePartialSum N f (x₀ : AddCircle T) - S`
   as a half-period integral over `[0, T / 2]` against `circleDirichletKernel N`;
2. continuity and linear vanishing of the regularized cosecant remainder
   `r_T(u) = 1 / (T * sin (π u / T)) - 1 / (π u)` on `[0, T / 2]`, and the Riemann–Lebesgue
   oscillatory sine limit;
3. the **Dirichlet–Jordan pointwise convergence test**
   (`AddCircle.tendsto_circlePartialSum_of_boundedVariationOn`), proving convergence of
   `circlePartialSum N f (x₀ : AddCircle T)` to `(2 : ℂ)⁻¹ * (rightLim f x₀ + leftLim f x₀)`
   under local bounded variation around `x₀` (for both `ℂ`-valued and `ℝ`-valued functions),
   together with convergence to `f x₀` at points of continuity;
4. the **Dirichlet–Jordan uniform convergence theorem**
   (`AddCircle.tendstoUniformly_circlePartialSum_of_boundedVariationOn`), proving uniform
   convergence `circlePartialSum N f → f` on `AddCircle T` whenever `f` is continuous and has
   bounded variation over a period interval `[a, a + T]`.

## Main declarations

* `AddCircle.circlePartialSum_sub_eq_symmetric_integral`,
  `AddCircle.cosecantRemainder`, `AddCircle.cosecantRemainder_def`,
  `AddCircle.cosecantRemainder_zero`, `AddCircle.cosecantRemainder_of_ne_zero`,
  `AddCircle.cosecantRemainder_nonneg`, `AddCircle.cosecantRemainder_le`,
  `AddCircle.continuousOn_cosecantRemainder`: symmetric Dirichlet integral representation and
  regularized cosecant remainder on `[0, T / 2]`.
* `AddCircle.tendsto_symmetric_dirichlet_integral_of_boundedVariationOn`,
  `AddCircle.tendsto_circlePartialSum_of_boundedVariationOn`,
  `AddCircle.tendsto_circlePartialSum_of_boundedVariationOn_of_continuousAt`,
  `AddCircle.tendsto_re_circlePartialSum_of_boundedVariationOn`: Dirichlet–Jordan pointwise
  convergence test (`ℂ`- and `ℝ`-valued).
* `AddCircle.tendstoUniformly_circlePartialSum_of_boundedVariationOn`,
  `AddCircle.tendstoUniformly_re_circlePartialSum_of_boundedVariationOn`: Dirichlet–Jordan uniform
  convergence theorem (`ℂ`- and `ℝ`-valued).

## References

* Rodrigo López Pouso, *Fourier series for nonperiodic functions*, arXiv:2307.12611 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Finset FourierTransform NNReal Real Topology

namespace AddCircle

/-! ### 1. Symmetric Dirichlet Integral Representation and Regularized Cosecant Remainder -/

private lemma haarAddCircle_eq_intervalIntegral {T : ℝ} [hT : Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (g : AddCircle T → E) :
    ∫ y : AddCircle T, g y ∂haarAddCircle = (1 / T) • ∫ t in a..(a + T), g (t : AddCircle T) := by
  have hv := AddCircle.intervalIntegral_preimage T a g
  rw [volume_eq_smul_haarAddCircle, integral_smul_measure, ENNReal.toReal_ofReal hT.out.le] at hv
  rw [hv, smul_smul, one_div_mul_cancel hT.out.ne', one_smul]

private lemma integrableOn_lift_of_integrable_haarAddCircle {T : ℝ} [hT : Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] (f : AddCircle T → E)
    (hf : Integrable f haarAddCircle) (a : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ f (t : AddCircle T)) volume a (a + T) := by
  have hv : Integrable f (volume : Measure (AddCircle T)) := by
    rw [volume_eq_smul_haarAddCircle]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hcomp := (AddCircle.measurePreserving_mk T a).integrable_comp_of_integrable hv
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hT.out])).mpr hcomp

/-- **Symmetric Dirichlet integral representation**: for any complex Banach space `E`,
Haar-integrable `f : AddCircle T → E`, `x₀ : ℝ`, target `S : E`, and `N : ℕ`,
`circlePartialSum N f (x₀ : AddCircle T) - S` equals `(1 / T)` times the integral over `0..(T / 2)`
of `circleDirichletKernel N u • (f (x₀ + u) + f (x₀ - u) - 2 • S)`. -/
theorem circlePartialSum_sub_eq_symmetric_integral {T : ℝ} [hT : Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : AddCircle T → E} (hf : Integrable f haarAddCircle) (N : ℕ) (x₀ : ℝ) (S : E) :
    circlePartialSum N f (x₀ : AddCircle T) - S =
      (1 / T : ℝ) • ∫ u in (0 : ℝ)..(T / 2),
        circleDirichletKernel N (u : AddCircle T) •
          (f ((x₀ + u : ℝ) : AddCircle T) + f ((x₀ - u : ℝ) : AddCircle T) - (2 : ℕ) • S) := by
  have hT_pos : 0 < T := hT.out
  have hconv : circlePartialSum N f (x₀ : AddCircle T) - S =
      ∫ y : AddCircle T, circleDirichletKernel N y • (f ((x₀ : AddCircle T) - y) - S)
        ∂haarAddCircle := by
    have hconst : circleConv (circleDirichletKernel (T := T) N) (fun _ ↦ S) (x₀ : AddCircle T) =
        S := by
      rw [circleConv_const, integral_circleDirichletKernel, one_smul]
    rw [circlePartialSum_eq_circleConv N hf]
    have hsub := congr_fun (circleConv_sub_right_of_continuous_left
      (continuous_circleDirichletKernel N) hf (integrable_const S)) (x₀ : AddCircle T)
    rw [Pi.sub_apply] at hsub
    rw [← hconst, ← hsub, circleConv_apply]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Pi.sub_apply, hconst]
  rw [hconv, haarAddCircle_eq_intervalIntegral (-(T / 2)), show -(T / 2) + T = T / 2 by ring]
  set G : ℝ → E := fun u ↦ circleDirichletKernel N (u : AddCircle T) •
    (f ((x₀ - u : ℝ) : AddCircle T) - S)
  have hG_eq (u : ℝ) :
      circleDirichletKernel N (u : AddCircle T) •
          (f ((x₀ : AddCircle T) - (u : AddCircle T)) - S) = G u := rfl
  simp_rw [hG_eq]
  have hslice_int : Integrable (fun y : AddCircle T ↦
      circleDirichletKernel N y • (f ((x₀ : AddCircle T) - y) - S)) haarAddCircle :=
    ((integrable_circleConv_slice_of_continuous_left (continuous_circleDirichletKernel N) hf
      (x₀ : AddCircle T)).sub
      (((continuous_circleDirichletKernel N).integrable_of_hasCompactSupport
        (.of_compactSpace _)).smul_const S)).congr
      (Eventually.of_forall fun y ↦ by simp [smul_sub])
  have hG_int_full : IntervalIntegrable G volume (-(T / 2)) (T / 2) := by
    have hi := integrableOn_lift_of_integrable_haarAddCircle _ hslice_int (-(T / 2))
    rw [show -(T / 2) + T = T / 2 by ring] at hi
    exact hi.congr fun u _ ↦ hG_eq u
  have hG_int_neg : IntervalIntegrable G volume (-(T / 2)) 0 :=
    hG_int_full.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact fun _ hu ↦ ⟨hu.1, by linarith [hu.2]⟩)
  have hG_int_pos : IntervalIntegrable G volume 0 (T / 2) :=
    hG_int_full.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact fun _ hu ↦ ⟨by linarith [hu.1], hu.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals hG_int_neg hG_int_pos]
  have hneg_subst : ∫ u in -(T / 2)..0, G u = ∫ u in (0 : ℝ)..(T / 2), G (-u) := by
    have hc := intervalIntegral.integral_comp_neg G (a := 0) (b := T / 2)
    simpa only [neg_zero] using hc.symm
  have hG_neg_int : IntervalIntegrable (fun u ↦ G (-u)) volume 0 (T / 2) := by
    have hcomp := (hG_int_neg.symm).comp_sub_left (0 : ℝ)
    convert hcomp using 1 <;> simp
  rw [hneg_subst, add_comm, ← intervalIntegral.integral_add hG_int_pos hG_neg_int]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [G]
  have hkern : circleDirichletKernel N ((-u : ℝ) : AddCircle T) =
      circleDirichletKernel N (u : AddCircle T) := by
    rw [AddCircle.coe_neg, circleDirichletKernel_neg]
  rw [hkern, show x₀ - -u = x₀ + u by ring, ← smul_add]
  congr 1
  rw [two_nsmul]
  abel

/-- The regularized cosecant remainder `r_T(u) = 1 / (T * sin (π u / T)) - 1 / (π u)` for `u ≠ 0`,
extended continuously by `r_T(0) = 0`. -/
def cosecantRemainder (T u : ℝ) : ℝ :=
  if u = 0 then 0 else 1 / (T * Real.sin (Real.pi * u / T)) - 1 / (Real.pi * u)

/-- Function-level definitional formula for `AddCircle.cosecantRemainder`. -/
theorem cosecantRemainder_def (T : ℝ) :
    cosecantRemainder T =
      fun u ↦ if u = 0 then 0 else 1 / (T * Real.sin (Real.pi * u / T)) - 1 / (Real.pi * u) :=
  rfl

@[simp, grind =]
theorem cosecantRemainder_zero (T : ℝ) : cosecantRemainder T 0 = 0 := by
  simp [cosecantRemainder]

theorem cosecantRemainder_of_ne_zero {T u : ℝ} (hu : u ≠ 0) :
    cosecantRemainder T u = 1 / (T * Real.sin (Real.pi * u / T)) - 1 / (Real.pi * u) := by
  simp [cosecantRemainder, hu]

private lemma sin_pi_mul_div_pos {T u : ℝ} (hT : 0 < T) (hu0 : 0 < u) (huT : u ≤ T / 2) :
    0 < Real.sin (Real.pi * u / T) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by
      calc
        Real.pi * u / T ≤ Real.pi * (T / 2) / T := by gcongr
        _ = Real.pi / 2 := by field_simp [hT.ne']
        _ < Real.pi := half_lt_self Real.pi_pos)

/-- On `[0, T / 2]` (`0 < T`), `AddCircle.cosecantRemainder T` is nonnegative. -/
theorem cosecantRemainder_nonneg {T u : ℝ} (hT : 0 < T) (hu : u ∈ Icc 0 (T / 2)) :
    0 ≤ cosecantRemainder T u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp
  · rw [cosecantRemainder_of_ne_zero hu_pos.ne']
    set θ : ℝ := Real.pi * u / T
    have hθ_pos : 0 < θ := by positivity
    have hsin_pos : 0 < Real.sin θ := sin_pi_mul_div_pos hT hu_pos hu.2
    have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ_pos.le
    have hrew : 1 / (T * Real.sin θ) - 1 / (Real.pi * u) =
        (θ - Real.sin θ) / (T * u * Real.sin θ * Real.pi / T) := by
      have hpu : Real.pi * u = T * θ := by dsimp [θ]; field_simp [hT.ne']
      rw [hpu]
      have hT_ne : T ≠ 0 := hT.ne'
      have hθ_ne : θ ≠ 0 := hθ_pos.ne'
      have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
      calc
        1 / (T * Real.sin θ) - 1 / (T * θ)
            = (θ - Real.sin θ) / (T * (θ * Real.sin θ)) := by
                field_simp [hT_ne, hθ_ne, hsin_ne]
        _ = (θ - Real.sin θ) / (T * u * Real.sin θ * Real.pi / T) := by
                dsimp [θ]
                field_simp [hT_ne, Real.pi_ne_zero]
    rw [hrew]
    exact div_nonneg (sub_nonneg.mpr hsin_le) (by positivity)

/-- Linear upper bound `cosecantRemainder T u ≤ (π ^ 2 / (12 * T ^ 2)) * u` on `[0, T / 2]`. -/
theorem cosecantRemainder_le {T u : ℝ} (hT : 0 < T) (hu : u ∈ Icc 0 (T / 2)) :
    cosecantRemainder T u ≤ (Real.pi ^ 2 / (12 * T ^ 2)) * u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp
  · rw [cosecantRemainder_of_ne_zero hu_pos.ne']
    set θ : ℝ := Real.pi * u / T
    have hθ_pos : 0 < θ := by positivity
    have hθ_le : θ ≤ Real.pi / 2 := by
      dsimp [θ]
      calc
        Real.pi * u / T ≤ Real.pi * (T / 2) / T := by gcongr; exact hu.2
        _ = Real.pi / 2 := by field_simp [hT.ne']
    have hsin_pos : 0 < Real.sin θ := sin_pi_mul_div_pos hT hu_pos hu.2
    have hjordan : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ_pos.le hθ_le
    have hcube : θ - Real.sin θ ≤ θ ^ 3 / 6 := by linarith [Real.sin_ge_sub_cube hθ_pos.le]
    have hT_ne : T ≠ 0 := hT.ne'
    have hθ_ne : θ ≠ 0 := hθ_pos.ne'
    have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
    have hrew : 1 / (T * Real.sin θ) - 1 / (Real.pi * u) =
        (θ - Real.sin θ) / (T * (θ * Real.sin θ)) := by
      have hpu : Real.pi * u = T * θ := by dsimp [θ]; field_simp [hT_ne]
      rw [hpu]
      field_simp [hT_ne, hθ_ne, hsin_ne]
    rw [hrew]
    have hden_le : T * (θ * (2 / Real.pi * θ)) ≤ T * (θ * Real.sin θ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjordan hθ_pos.le) hT.le
    calc
      (θ - Real.sin θ) / (T * (θ * Real.sin θ))
          ≤ (θ ^ 3 / 6) / (T * (θ * (2 / Real.pi * θ))) :=
            div_le_div₀ (by positivity) hcube (by positivity) hden_le
      _ = (Real.pi ^ 2 / (12 * T ^ 2)) * u := by
            dsimp [θ]
            field_simp [hT_ne, Real.pi_ne_zero, hu_pos.ne']
            norm_num

/-- `AddCircle.cosecantRemainder T` is continuous on `[0, T / 2]` (`0 < T`). -/
theorem continuousOn_cosecantRemainder {T : ℝ} (hT : 0 < T) :
    ContinuousOn (cosecantRemainder T) (Icc 0 (T / 2)) := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [ContinuousWithinAt, cosecantRemainder_zero]
    refine squeeze_zero' (f := cosecantRemainder T)
        (g := fun y : ℝ ↦ (Real.pi ^ 2 / (12 * T ^ 2)) * y) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact cosecantRemainder_nonneg hT hy
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact cosecantRemainder_le hT hy
    · have hlin : Continuous (fun y : ℝ ↦ (Real.pi ^ 2 / (12 * T ^ 2)) * y) :=
        continuous_const.mul continuous_id
      have ht : Tendsto (fun y : ℝ ↦ (Real.pi ^ 2 / (12 * T ^ 2)) * y)
          (𝓝[Icc 0 (T / 2)] (0 : ℝ)) (𝓝 ((Real.pi ^ 2 / (12 * T ^ 2)) * 0)) :=
        (hlin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      rwa [mul_zero] at ht
  · have hsin_ne : T * Real.sin (Real.pi * u / T) ≠ 0 :=
      mul_ne_zero hT.ne' (sin_pi_mul_div_pos hT hu_pos hu.2).ne'
    have hpu_ne : Real.pi * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu_pos.ne'
    have hcont_at : ContinuousAt
        (fun y : ℝ ↦ 1 / (T * Real.sin (Real.pi * y / T)) - 1 / (Real.pi * y)) u := by
      refine ContinuousAt.sub ?_ ?_
      · exact continuousAt_const.div
          (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp
            ((continuousAt_const.mul continuousAt_id).div_const T))) hsin_ne
      · exact continuousAt_const.div (continuousAt_const.mul continuousAt_id) hpu_ne
    refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_
      (cosecantRemainder_of_ne_zero hu_pos.ne')
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu_pos)] with y (hy : 0 < y)
    exact cosecantRemainder_of_ne_zero hy.ne'

private lemma tendsto_integral_mul_sin_atTop {ψ : ℝ → ℂ} (hψ : Integrable ψ volume)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ u : ℝ, ψ u * (Real.sin ((a * (N : ℝ) + b) * u) : ℂ)) atTop (𝓝 0) := by
  have hrl := Real.zero_at_infty_fourier ψ
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hrl
  have hfreq_pos : Tendsto (fun N : ℕ ↦ (a * (N : ℝ) + b) / (2 * Real.pi)) atTop atTop :=
    Tendsto.atTop_div_const (by positivity)
      ((tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_add tendsto_const_nhds)
  have hfreq_neg : Tendsto (fun N : ℕ ↦ -(a * (N : ℝ) + b) / (2 * Real.pi)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp hfreq_pos).congr fun _ ↦ by dsimp [Function.comp]; ring
  have hid (N : ℕ) :
      (∫ u : ℝ, ψ u * (Real.sin ((a * (N : ℝ) + b) * u) : ℂ)) =
        (1 / (2 * Complex.I)) *
          (𝓕 ψ (-(a * (N : ℝ) + b) / (2 * Real.pi)) -
            𝓕 ψ ((a * (N : ℝ) + b) / (2 * Real.pi))) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    simp_rw [smul_eq_mul]
    have hint_exp (w : ℝ) :
        Integrable (fun u : ℝ ↦ Complex.exp (((-2 * Real.pi * u * w : ℝ) : ℂ) * Complex.I) * ψ u)
          volume :=
      hψ.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hψ.1)
        (Eventually.of_forall fun u ↦ by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [← integral_sub (hint_exp _) (hint_exp _), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    set θ : ℝ := (a * (N : ℝ) + b) * u
    have he1 : (-2 * Real.pi * u * (-(a * (N : ℝ) + b) / (2 * Real.pi)) : ℝ) = θ := by
      dsimp [θ]; field_simp [Real.pi_ne_zero]
    have he2 : (-2 * Real.pi * u * ((a * (N : ℝ) + b) / (2 * Real.pi)) : ℝ) = -θ := by
      dsimp [θ]; field_simp [Real.pi_ne_zero]
    rw [he1, he2, ← sub_mul, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    field_simp [Complex.I_ne_zero]; ring
  simp_rw [hid]
  have hlim := ((hrl.1.comp hfreq_neg).sub (hrl.2.comp hfreq_pos)).const_mul (1 / (2 * Complex.I))
  simpa using hlim

/-! ### 2. Dirichlet–Jordan Pointwise Convergence Test on `ℝ` and `AddCircle T` -/

private lemma dirichlet_split_identity {T : ℝ} (hT : 0 < T) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ T / 2) {φ : ℝ → ℂ} (hbv : BoundedVariationOn φ (Icc 0 η))
    (hint_tail : IntervalIntegrable φ volume η (T / 2)) (N : ℕ) :
    ((1 / T : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..(T / 2),
          φ u * ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u / T) /
            Real.sin (Real.pi * u / T) : ℝ) : ℂ)) =
      ((1 / Real.pi : ℝ) : ℂ) *
          (∫ u in (0 : ℝ)..η, (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) / u) • φ u) +
        ((∫ u in (0 : ℝ)..η,
            φ u * (cosecantRemainder T u : ℂ) *
              (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) : ℂ)) +
          ∫ u in η..(T / 2),
            (φ u / ((T * Real.sin (Real.pi * u / T) : ℝ) : ℂ)) *
              (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) : ℂ)) := by
  set ω : ℝ := (2 * (N : ℝ) + 1) * Real.pi / T
  have hω_arg (u : ℝ) : (2 * (N : ℝ) + 1) * Real.pi * u / T = ω * u := by dsimp [ω]; ring
  simp_rw [hω_arg]
  have hint_bonnet_real :
      IntervalIntegrable (fun u : ℝ ↦ (Real.sin (ω * u) / u) • φ u) volume 0 η :=
    MeasureTheory.intervalIntegrable_sin_mul_div_smul_of_boundedVariationOn hη_pos hbv ω
  have hint_bonnet :
      IntervalIntegrable
        (fun u : ℝ ↦ ((1 / Real.pi : ℝ) : ℂ) * ((Real.sin (ω * u) / u) • φ u)) volume 0 η :=
    hint_bonnet_real.const_mul ((1 / Real.pi : ℝ) : ℂ)
  have hφ_int_0η : IntervalIntegrable φ volume 0 η :=
    hbv.intervalIntegrable (by rw [uIcc_of_le hη_pos.le])
  have hr_cont : ContinuousOn (fun u : ℝ ↦ (cosecantRemainder T u : ℂ) * (Real.sin (ω * u) : ℂ))
      (uIcc 0 η) := by
    rw [uIcc_of_le hη_pos.le]
    exact (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_cosecantRemainder hT).mono (Icc_subset_Icc_right hη_le))).mul
      (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).continuousOn
  have hint_rem : IntervalIntegrable
      (fun u : ℝ ↦ φ u * (cosecantRemainder T u : ℂ) * (Real.sin (ω * u) : ℂ)) volume 0 η := by
    simpa only [mul_assoc] using hφ_int_0η.mul_continuousOn hr_cont
  have hhead_int : IntervalIntegrable
      (fun u : ℝ ↦ ((1 / T : ℝ) : ℂ) *
        (φ u * ((Real.sin (ω * u) / Real.sin (Real.pi * u / T) : ℝ) : ℂ))) volume 0 η := by
    refine (hint_bonnet.add hint_rem).congr fun u hu ↦ ?_
    rw [uIoc_of_le hη_pos.le] at hu
    have hu_ne : u ≠ 0 := hu.1.ne'
    have hsin_ne : Real.sin (Real.pi * u / T) ≠ 0 :=
      (sin_pi_mul_div_pos hT hu.1 (hu.2.trans hη_le)).ne'
    rw [cosecantRemainder_of_ne_zero hu_ne, Complex.real_smul]
    push_cast
    have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_ne
    have hsinC : (Real.sin (Real.pi * u / T) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
    field_simp [hTC, hpiC, huC, hsinC]
    ring
  have hhead_eq :
      (∫ u in (0 : ℝ)..η, ((1 / T : ℝ) : ℂ) *
        (φ u * ((Real.sin (ω * u) / Real.sin (Real.pi * u / T) : ℝ) : ℂ))) =
      ((1 / Real.pi : ℝ) : ℂ) * (∫ u in (0 : ℝ)..η, (Real.sin (ω * u) / u) • φ u) +
        ∫ u in (0 : ℝ)..η, φ u * (cosecantRemainder T u : ℂ) * (Real.sin (ω * u) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hint_bonnet hint_rem]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le hη_pos.le] at hu
    have hu_ne : u ≠ 0 := hu.1.ne'
    have hsin_ne : Real.sin (Real.pi * u / T) ≠ 0 :=
      (sin_pi_mul_div_pos hT hu.1 (hu.2.trans hη_le)).ne'
    rw [cosecantRemainder_of_ne_zero hu_ne, Complex.real_smul]
    push_cast
    have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_ne
    have hsinC : (Real.sin (Real.pi * u / T) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
    field_simp [hTC, hpiC, huC, hsinC]
    ring
  have htail_cont : ContinuousOn
      (fun u : ℝ ↦ (((T * Real.sin (Real.pi * u / T))⁻¹ : ℝ) : ℂ) * (Real.sin (ω * u) : ℂ))
      (uIcc η (T / 2)) := by
    rw [uIcc_of_le hη_le]
    refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul
      (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).continuousOn
    refine ContinuousOn.inv₀
      (continuousOn_const.mul (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const T)).continuousOn) fun u hu ↦ ?_
    exact mul_ne_zero hT.ne' (sin_pi_mul_div_pos hT (hη_pos.trans_le hu.1) hu.2).ne'
  have hint_tail_prod : IntervalIntegrable
      (fun u : ℝ ↦ (φ u / ((T * Real.sin (Real.pi * u / T) : ℝ) : ℂ)) * (Real.sin (ω * u) : ℂ))
      volume η (T / 2) := by
    refine (hint_tail.mul_continuousOn htail_cont).congr fun u _ ↦ ?_
    rw [div_eq_mul_inv, Complex.ofReal_inv]; ring
  have htail_int : IntervalIntegrable
      (fun u : ℝ ↦ ((1 / T : ℝ) : ℂ) *
        (φ u * ((Real.sin (ω * u) / Real.sin (Real.pi * u / T) : ℝ) : ℂ))) volume η (T / 2) := by
    refine hint_tail_prod.congr fun u hu ↦ ?_
    rw [uIoc_of_le hη_le] at hu
    have hsin_ne : Real.sin (Real.pi * u / T) ≠ 0 :=
      (sin_pi_mul_div_pos hT (hη_pos.trans hu.1) hu.2).ne'
    push_cast
    have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hsinC : (Real.sin (Real.pi * u / T) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
    field_simp [hTC, hsinC]
  have htail_eq :
      (∫ u in η..(T / 2), ((1 / T : ℝ) : ℂ) *
        (φ u * ((Real.sin (ω * u) / Real.sin (Real.pi * u / T) : ℝ) : ℂ))) =
      ∫ u in η..(T / 2),
        (φ u / ((T * Real.sin (Real.pi * u / T) : ℝ) : ℂ)) * (Real.sin (ω * u) : ℂ) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le hη_le] at hu
    have hsin_ne : Real.sin (Real.pi * u / T) ≠ 0 :=
      (sin_pi_mul_div_pos hT (hη_pos.trans hu.1) hu.2).ne'
    push_cast
    have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hsinC : (Real.sin (Real.pi * u / T) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
    field_simp [hTC, hsinC]
  have hhead_int' : IntervalIntegrable
      (fun u : ℝ ↦ φ u * ((Real.sin (ω * u) / Real.sin (Real.pi * u / T) : ℝ) : ℂ))
      volume 0 η := by
    have h := hhead_int.const_mul (T : ℂ)
    refine h.congr fun u _ ↦ ?_
    push_cast
    have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    field_simp [hTC]
  have htail_int' : IntervalIntegrable
      (fun u : ℝ ↦ φ u * ((Real.sin (ω * u) / Real.sin (Real.pi * u / T) : ℝ) : ℂ))
      volume η (T / 2) := by
    have h := htail_int.const_mul (T : ℂ)
    refine h.congr fun u _ ↦ ?_
    push_cast
    have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    field_simp [hTC]
  rw [← intervalIntegral.integral_add_adjacent_intervals hhead_int' htail_int', mul_add,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    hhead_eq, htail_eq, add_assoc]

private lemma tendsto_remainder_integral_zero {T η : ℝ} (hT : 0 < T) (hη_pos : 0 < η)
    (hη_le : η ≤ T / 2) {φ : ℝ → ℂ} (hφ_0η : IntervalIntegrable φ volume 0 η)
    (hφ_tail : IntervalIntegrable φ volume η (T / 2)) :
    Tendsto (fun N : ℕ ↦
      (∫ u in (0 : ℝ)..η,
          φ u * (cosecantRemainder T u : ℂ) *
            (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) : ℂ)) +
        ∫ u in η..(T / 2),
          (φ u / ((T * Real.sin (Real.pi * u / T) : ℝ) : ℂ)) *
            (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) : ℂ)) atTop (𝓝 0) := by
  set ψ₁ : ℝ → ℂ := Set.indicator (Ioc 0 η) (fun u ↦ φ u * (cosecantRemainder T u : ℂ))
  set ψ₂ : ℝ → ℂ := Set.indicator (Ioc η (T / 2))
    (fun u ↦ φ u / ((T * Real.sin (Real.pi * u / T) : ℝ) : ℂ))
  have hψ₁_int : Integrable ψ₁ volume := by
    rw [integrable_indicator_iff measurableSet_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le hη_pos.le]
    refine hφ_0η.mul_continuousOn ?_
    rw [uIcc_of_le hη_pos.le]
    exact Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_cosecantRemainder hT).mono (Icc_subset_Icc_right hη_le))
  have hψ₂_int : Integrable ψ₂ volume := by
    rw [integrable_indicator_iff measurableSet_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le hη_le]
    have hinv_cont : ContinuousOn (fun u : ℝ ↦ (((T * Real.sin (Real.pi * u / T))⁻¹ : ℝ) : ℂ))
        (uIcc η (T / 2)) := by
      rw [uIcc_of_le hη_le]
      refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.inv₀
        (continuousOn_const.mul (Real.continuous_sin.comp
          ((continuous_const.mul continuous_id).div_const T)).continuousOn) fun u hu ↦ ?_)
      exact mul_ne_zero hT.ne' (sin_pi_mul_div_pos hT (hη_pos.trans_le hu.1) hu.2).ne'
    refine (hφ_tail.mul_continuousOn hinv_cont).congr fun u _ ↦ ?_
    rw [Complex.ofReal_inv, div_eq_mul_inv]
    rfl
  refine (tendsto_integral_mul_sin_atTop (hψ₁_int.add hψ₂_int)
    (show 0 < 2 * Real.pi / T by positivity) (Real.pi / T)).congr fun N ↦ ?_
  have harg (u : ℝ) : ((2 * Real.pi / T) * (N : ℝ) + Real.pi / T) * u =
      ((2 * (N : ℝ) + 1) * Real.pi / T) * u := by ring
  set sN : ℝ → ℂ := fun u ↦ (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) : ℂ)
  have hsN_meas : AEStronglyMeasurable sN volume := Continuous.aestronglyMeasurable (by fun_prop)
  have h1_int : Integrable (fun u ↦ ψ₁ u * sN u) volume :=
    hψ₁_int.norm.mono' (hψ₁_int.1.mul hsN_meas) (Eventually.of_forall fun u ↦ by
      dsimp [sN]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _))
  have h2_int : Integrable (fun u ↦ ψ₂ u * sN u) volume :=
    hψ₂_int.norm.mono' (hψ₂_int.1.mul hsN_meas) (Eventually.of_forall fun u ↦ by
      dsimp [sN]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _))
  have hsum_fn : (fun u : ℝ ↦ (ψ₁ + ψ₂) u * (Real.sin (((2 * Real.pi / T) * (N : ℝ) +
      Real.pi / T) * u) : ℂ)) = fun u : ℝ ↦ ψ₁ u * sN u + ψ₂ u * sN u := by
    ext u
    simp only [sN, harg u, Pi.add_apply, add_mul]
  rw [hsum_fn, integral_add h1_int h2_int, intervalIntegral.integral_of_le hη_pos.le,
    intervalIntegral.integral_of_le hη_le,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Ioc 0 η <;> simp [ψ₁, sN, hu]
  · refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Ioc η (T / 2) <;> simp [ψ₂, sN, hu]

private lemma eVariationOn_add_le {α E : Type*} [LinearOrder α]
    [NormedAddCommGroup E] (f g : α → E) (s : Set α) :
    eVariationOn (fun x ↦ f x + g x) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le ?_
  rintro ⟨n, u, hu, hus⟩
  calc
    ∑ i ∈ Finset.range n, edist (f (u (i + 1)) + g (u (i + 1))) (f (u i) + g (u i))
        ≤ ∑ i ∈ Finset.range n,
            (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [edist_dist, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, dist_eq_norm,
            ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show f (u (i + 1)) + g (u (i + 1)) - (f (u i) + g (u i)) =
              (f (u (i + 1)) - f (u i)) + (g (u (i + 1)) - g (u i)) by abel]
          exact norm_add_le _ _
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
          add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

private lemma eVariationOn_sub_le {α E : Type*} [LinearOrder α]
    [NormedAddCommGroup E] (f g : α → E) (s : Set α) :
    eVariationOn (fun x ↦ f x - g x) s ≤ eVariationOn f s + eVariationOn g s := by
  have hneg : eVariationOn (fun x ↦ -g x) s = eVariationOn g s := by
    simp only [eVariationOn, edist_neg]
    congr! 4 with p i
    rw [neg_neg]
  simpa only [sub_eq_add_neg, hneg] using eVariationOn_add_le f (fun x ↦ -g x) s

private lemma boundedVariationOn_const' {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E]
    (c : E) (s : Set α) : BoundedVariationOn (fun _ ↦ c) s := by
  rw [BoundedVariationOn, eVariationOn.constant_on (f := fun _ ↦ c) (s := s)]
  · exact ENNReal.zero_ne_top
  · intro y hy z hz
    rcases hy with ⟨_, _, rfl⟩
    rcases hz with ⟨_, _, rfl⟩
    rfl

/-- **Real-line symmetric Dirichlet–Jordan integral limit**: if `T > 0`, `g : ℝ → ℂ` is integrable
on `[x₀ - T / 2, x₀ + T / 2]` and has bounded variation on `[x₀ - δ, x₀ + δ]` (`0 < δ`), then the
symmetric Dirichlet integral of `g(x₀ + u) + g(x₀ - u) - (rightLim g x₀ + leftLim g x₀)` over
`[0, T / 2]` converges to `0` as `N → ∞`. -/
theorem tendsto_symmetric_dirichlet_integral_of_boundedVariationOn {T : ℝ} (hT : 0 < T)
    {g : ℝ → ℂ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hg_int : IntervalIntegrable g volume (x₀ - T / 2) (x₀ + T / 2))
    (hg_bv : BoundedVariationOn g (Icc (x₀ - δ) (x₀ + δ))) :
    Tendsto (fun N : ℕ ↦ ((1 / T : ℝ) : ℂ) * ∫ u in (0 : ℝ)..(T / 2),
      (g (x₀ + u) + g (x₀ - u) - (Function.rightLim g x₀ + Function.leftLim g x₀)) *
        ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u / T) /
          Real.sin (Real.pi * u / T) : ℝ) : ℂ)) atTop (𝓝 0) := by
  set Lavg : ℂ := Function.rightLim g x₀ + Function.leftLim g x₀
  set φ₀ : ℝ → ℂ := fun u ↦ g (x₀ + u) + g (x₀ - u) - Lavg
  set φ : ℝ → ℂ := fun u ↦ if u = 0 then 0 else φ₀ u
  have hbv_pos : BoundedVariationOn (fun u : ℝ ↦ g (x₀ + u)) (Icc 0 δ) := by
    have hm : MonotoneOn (fun u : ℝ ↦ x₀ + u) (Icc 0 δ) := fun _ _ _ _ hab ↦ by linarith
    have hmaps : MapsTo (fun u : ℝ ↦ x₀ + u) (Icc 0 δ) (Icc (x₀ - δ) (x₀ + δ)) :=
      fun _ hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ne_top_of_le_ne_top hg_bv (eVariationOn.comp_le_of_monotoneOn g _ hm hmaps)
  have hbv_neg : BoundedVariationOn (fun u : ℝ ↦ g (x₀ - u)) (Icc 0 δ) := by
    have hm : AntitoneOn (fun u : ℝ ↦ x₀ - u) (Icc 0 δ) := fun _ _ _ _ hab ↦ by linarith
    have hmaps : MapsTo (fun u : ℝ ↦ x₀ - u) (Icc 0 δ) (Icc (x₀ - δ) (x₀ + δ)) :=
      fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact ne_top_of_le_ne_top hg_bv (eVariationOn.comp_le_of_antitoneOn g _ hm hmaps)
  have hbv_φ₀ : BoundedVariationOn φ₀ (Icc 0 δ) := by
    have hadd : BoundedVariationOn (fun u : ℝ ↦ g (x₀ + u) + g (x₀ - u)) (Icc 0 δ) :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hbv_pos, hbv_neg⟩)
        (eVariationOn_add_le _ _ _)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hadd, boundedVariationOn_const' Lavg _⟩)
      (eVariationOn_sub_le _ _ _)
  have hbv_φ : BoundedVariationOn φ (Icc 0 δ) :=
    BoundedVariationOn.of_eqOn_compl_singleton 0 hbv_φ₀ fun _ _ hu ↦ by simp [φ, hu]
  have hφ_right_cont : ContinuousWithinAt φ (Ici 0) 0 := by
    rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ], ← nhdsGT_sup_nhdsWithin_singleton,
      nhdsWithin_singleton, tendsto_sup]
    refine ⟨?_, ?_⟩
    · have ht_pos : Tendsto (fun u : ℝ ↦ g (x₀ + u)) (𝓝[>] 0) (𝓝 (Function.rightLim g x₀)) := by
        have hmap : Tendsto (fun u : ℝ ↦ x₀ + u) (𝓝[>] (0 : ℝ)) (𝓝[>] x₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : Continuous (fun u : ℝ ↦ x₀ + u) := continuous_const.add continuous_id
            have ht : Tendsto (fun u : ℝ ↦ x₀ + u) (𝓝[>] (0 : ℝ)) (𝓝 (x₀ + 0)) :=
              (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
            rwa [add_zero] at ht
          · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
            change x₀ < x₀ + u; linarith
        exact (hg_bv.tendsto_rightLim_of_Icc hδ).comp hmap
      have ht_neg : Tendsto (fun u : ℝ ↦ g (x₀ - u)) (𝓝[>] 0) (𝓝 (Function.leftLim g x₀)) := by
        have hmap : Tendsto (fun u : ℝ ↦ x₀ - u) (𝓝[>] (0 : ℝ)) (𝓝[<] x₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : Continuous (fun u : ℝ ↦ x₀ - u) := continuous_const.sub continuous_id
            have ht : Tendsto (fun u : ℝ ↦ x₀ - u) (𝓝[>] (0 : ℝ)) (𝓝 (x₀ - 0)) :=
              (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
            rwa [sub_zero] at ht
          · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
            change x₀ - u < x₀; linarith
        exact (hg_bv.tendsto_leftLim_of_Icc hδ).comp hmap
      have ht_φ₀ : Tendsto φ₀ (𝓝[>] 0) (𝓝 0) := by
        simpa [φ₀, Lavg] using (ht_pos.add ht_neg).sub (tendsto_const_nhds (x := Lavg))
      refine ht_φ₀.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      simp [φ, hu.ne']
    · simpa [φ] using tendsto_pure_nhds φ (0 : ℝ)
  have hvar_zero : Tendsto (fun η : ℝ ↦ (eVariationOn φ (Icc 0 η)).toReal) (𝓝[>] 0) (𝓝 0) := by
    have hbv_shift : BoundedVariationOn φ (Icc 0 (0 + δ)) := by rwa [zero_add]
    have hlim := hbv_shift.tendsto_toReal_eVariationOn_Icc_zero_right hδ hφ_right_cont
    simpa only [zero_add] using hlim
  have hφ_int_half : IntervalIntegrable φ volume 0 (T / 2) := by
    have hg_pos : IntervalIntegrable (fun u : ℝ ↦ g (x₀ + u)) volume 0 (T / 2) := by
      have hsub : uIcc x₀ (x₀ + T / 2) ⊆ uIcc (x₀ - T / 2) (x₀ + T / 2) := by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
      simpa [add_comm x₀] using (hg_int.mono_set hsub).comp_add_left x₀
    have hg_neg : IntervalIntegrable (fun u : ℝ ↦ g (x₀ - u)) volume 0 (T / 2) := by
      have hsub : uIcc (x₀ - T / 2) x₀ ⊆ uIcc (x₀ - T / 2) (x₀ + T / 2) := by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
      have hi1 := (hg_int.mono_set hsub).comp_sub_left x₀
      simpa [sub_self, show x₀ - (x₀ - T / 2) = T / 2 by ring] using hi1.symm
    have hφ₀_int : IntervalIntegrable φ₀ volume 0 (T / 2) :=
      (hg_pos.add hg_neg).sub (intervalIntegrable_const (c := Lavg))
    refine hφ₀_int.congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
    have hu' : u ≠ 0 := by simpa using hu
    simp [φ, hu']
  have hint_eq (N : ℕ) :
      (∫ u in (0 : ℝ)..(T / 2),
        φ₀ u * ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u / T) /
          Real.sin (Real.pi * u / T) : ℝ) : ℂ)) =
      ∫ u in (0 : ℝ)..(T / 2),
        φ u * ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u / T) /
          Real.sin (Real.pi * u / T) : ℝ) : ℂ) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
      rw [uIoc_of_le (by positivity)] at hu
      simp [φ, hu.1.ne'])
  have hcongr : (fun N : ℕ ↦ ((1 / T : ℝ) : ℂ) * ∫ u in (0 : ℝ)..(T / 2),
      (g (x₀ + u) + g (x₀ - u) - (Function.rightLim g x₀ + Function.leftLim g x₀)) *
        ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u / T) /
          Real.sin (Real.pi * u / T) : ℝ) : ℂ)) =
      fun N : ℕ ↦ ((1 / T : ℝ) : ℂ) * ∫ u in (0 : ℝ)..(T / 2),
        φ u * ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u / T) /
          Real.sin (Real.pi * u / T) : ℝ) : ℂ) :=
    funext fun N ↦ congrArg _ (hint_eq N)
  rw [hcongr, Metric.tendsto_atTop]
  intro ε hε
  have hε_var : 0 < ε * Real.pi / (2 * (Real.pi + 4)) := by positivity
  obtain ⟨η, hη_var, hη_pos, hη_lt⟩ := ((hvar_zero.eventually (Iio_mem_nhds hε_var)).and
    (Ioo_mem_nhdsGT (lt_min hδ (half_pos hT)))).exists
  have hη_le_δ : η ≤ δ := hη_lt.le.trans (min_le_left _ _)
  have hη_le_half : η ≤ T / 2 := hη_lt.le.trans (min_le_right _ _)
  have hbv_φ_η : BoundedVariationOn φ (Icc 0 η) := hbv_φ.mono (Icc_subset_Icc_right hη_le_δ)
  have hφ_0η : IntervalIntegrable φ volume 0 η :=
    hbv_φ_η.intervalIntegrable (by rw [uIcc_of_le hη_pos.le])
  have hφ_tail : IntervalIntegrable φ volume η (T / 2) :=
    hφ_int_half.mono_set (by
      rw [uIcc_of_le hη_le_half, uIcc_of_le (half_pos hT).le]
      exact fun _ hu ↦ ⟨hη_pos.le.trans hu.1, hu.2⟩)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp
    (tendsto_remainder_integral_zero hT hη_pos hη_le_half hφ_0η hφ_tail)) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_zero_right, dirichlet_split_identity hT hη_pos hη_le_half hbv_φ_η hφ_tail N]
  have hbonnet : ‖((1 / Real.pi : ℝ) : ℂ) *
      (∫ u in (0 : ℝ)..η, (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) / u) • φ u)‖ <
      ε / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hb := MeasureTheory.norm_integral_sin_mul_div_smul_le_of_boundedVariationOn_of_zero
      hη_pos hbv_φ_η (by simp [φ]) ((2 * (N : ℝ) + 1) * Real.pi / T)
    calc
      (1 / Real.pi) * ‖∫ u in (0 : ℝ)..η,
          (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) / u) • φ u‖
          ≤ (1 / Real.pi) * ((Real.pi + 4) * (eVariationOn φ (Icc 0 η)).toReal) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
      _ < (1 / Real.pi) * ((Real.pi + 4) * (ε * Real.pi / (2 * (Real.pi + 4)))) := by gcongr
      _ = ε / 2 := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hp4 : Real.pi + 4 ≠ 0 := by positivity
            field_simp [hpi, hp4]
  have hrem_lt := hN₀ N hN
  rw [dist_zero_right] at hrem_lt
  exact (norm_add_le _ _).trans_lt ((add_lt_add hbonnet hrem_lt).trans_eq (add_halves ε))

section PointwiseCircle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- **Dirichlet–Jordan Pointwise Convergence Test on `AddCircle T`**: if `f : AddCircle T → ℂ` is
Haar-integrable and its real-line lift `t ↦ f (t : AddCircle T)` has bounded variation on
`[x₀ - δ, x₀ + δ]` for some `δ > 0`, then `circlePartialSum N f (x₀ : AddCircle T)` converges as
`N → ∞` to `(2 : ℂ)⁻¹ * (rightLim (fun t : ℝ ↦ f t) x₀ + leftLim (fun t : ℝ ↦ f t) x₀)`. -/
theorem tendsto_circlePartialSum_of_boundedVariationOn {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) {x₀ : ℝ}
    (hbv : ∃ δ > 0, BoundedVariationOn (fun t : ℝ ↦ f (t : AddCircle T))
      (Icc (x₀ - δ) (x₀ + δ))) :
    Tendsto (fun N : ℕ ↦ circlePartialSum N f (x₀ : AddCircle T)) atTop
      (𝓝 ((2 : ℂ)⁻¹ *
        (Function.rightLim (fun t : ℝ ↦ f (t : AddCircle T)) x₀ +
          Function.leftLim (fun t : ℝ ↦ f (t : AddCircle T)) x₀))) := by
  obtain ⟨δ, hδ, hbv_δ⟩ := hbv
  set g : ℝ → ℂ := fun t ↦ f (t : AddCircle T)
  set S : ℂ := (2 : ℂ)⁻¹ * (Function.rightLim g x₀ + Function.leftLim g x₀)
  have hg_int : IntervalIntegrable g volume (x₀ - T / 2) (x₀ + T / 2) := by
    have hi := integrableOn_lift_of_integrable_haarAddCircle f hf (x₀ - T / 2)
    rwa [show x₀ - T / 2 + T = x₀ + T / 2 by ring] at hi
  have hsub_zero : Tendsto (fun N : ℕ ↦ circlePartialSum N f (x₀ : AddCircle T) - S) atTop
      (𝓝 0) := by
    refine (tendsto_symmetric_dirichlet_integral_of_boundedVariationOn hT.out hδ hg_int
      hbv_δ).congr fun N ↦ ?_
    rw [circlePartialSum_sub_eq_symmetric_integral hf N x₀ S, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (T / 2))] with u hu_ne hu
    rw [uIoc_of_le (by linarith [hT.out])] at hu
    have hu_lt : u < T / 2 := lt_of_le_of_ne hu.2 (by simpa using hu_ne)
    have hT_pos : 0 < T := hT.out
    have hkern_pos : 0 < Real.pi * u / T := mul_pos (mul_pos Real.pi_pos hu.1) (inv_pos.mpr hT_pos)
    have hsin_ne : Real.sin (Real.pi * u / T) ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi hkern_pos ?_).ne'
      calc
        Real.pi * u / T < Real.pi * (T / 2) / T := by gcongr
        _ = Real.pi / 2 := by field_simp [hT_pos.ne']
        _ < Real.pi := half_lt_self Real.pi_pos
    rw [circleDirichletKernel_coe_of_sin_ne_zero N hsin_ne]
    have h2S : (2 : ℕ) • S = Function.rightLim g x₀ + Function.leftLim g x₀ := by
      dsimp [S]; rw [two_nsmul]; ring
    rw [h2S, smul_eq_mul, mul_comm]
  simpa using hsub_zero.add (tendsto_const_nhds (x := S))

/-- Pointwise Dirichlet–Jordan convergence at a continuity point: if `f : AddCircle T → ℂ` is
Haar-integrable, continuous at `(x₀ : AddCircle T)`, and locally of bounded variation around `x₀`,
then `circlePartialSum N f (x₀ : AddCircle T) → f (x₀ : AddCircle T)`. -/
theorem tendsto_circlePartialSum_of_boundedVariationOn_of_continuousAt {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) {x₀ : ℝ} (hcont : ContinuousAt f (x₀ : AddCircle T))
    (hbv : ∃ δ > 0, BoundedVariationOn (fun t : ℝ ↦ f (t : AddCircle T))
      (Icc (x₀ - δ) (x₀ + δ))) :
    Tendsto (fun N : ℕ ↦ circlePartialSum N f (x₀ : AddCircle T)) atTop
      (𝓝 (f (x₀ : AddCircle T))) := by
  have hcont_lift : ContinuousAt (fun t : ℝ ↦ f (t : AddCircle T)) x₀ :=
    hcont.comp (AddCircle.continuous_mk' T).continuousAt
  have hr : Function.rightLim (fun t : ℝ ↦ f (t : AddCircle T)) x₀ = f (x₀ : AddCircle T) :=
    hcont_lift.continuousWithinAt.rightLim_eq
  have hl : Function.leftLim (fun t : ℝ ↦ f (t : AddCircle T)) x₀ = f (x₀ : AddCircle T) :=
    hcont_lift.continuousWithinAt.leftLim_eq
  have ht := tendsto_circlePartialSum_of_boundedVariationOn hf hbv
  rw [hr, hl, show (2 : ℂ)⁻¹ * (f (x₀ : AddCircle T) + f (x₀ : AddCircle T)) =
    f (x₀ : AddCircle T) by ring] at ht
  exact ht

private lemma circlePartialSum_ofReal_im (N : ℕ) {h : AddCircle T → ℝ}
    (hh : Integrable h haarAddCircle) (x : AddCircle T) :
    (circlePartialSum N (fun y : AddCircle T ↦ (h y : ℂ)) x).im = 0 := by
  have hhC : Integrable (fun y : AddCircle T ↦ (h y : ℂ)) haarAddCircle := hh.ofReal
  rw [circlePartialSum_eq_circleConv N hhC, circleConv_apply]
  have hslice : Integrable (fun y : AddCircle T ↦
      circleDirichletKernel N y • (h (x - y) : ℂ)) haarAddCircle :=
    integrable_circleConv_slice_of_continuous_left (continuous_circleDirichletKernel N) hhC x
  have him_comm : (∫ y : AddCircle T, circleDirichletKernel N y • (h (x - y) : ℂ)
      ∂haarAddCircle).im =
      ∫ y : AddCircle T, (circleDirichletKernel N y • (h (x - y) : ℂ)).im ∂haarAddCircle := by
    simpa using (Complex.imCLM.integral_comp_comm hslice).symm
  rw [him_comm]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, Complex.mul_im, circleDirichletKernel_im, Complex.ofReal_im, mul_zero,
    zero_mul, add_zero]
  rfl

/-- **Dirichlet–Jordan Pointwise Convergence Test on `AddCircle T`** (real-valued form): for a
Haar-integrable `h : AddCircle T → ℝ` whose lift `t ↦ h (t : AddCircle T)` has bounded variation
on `[x₀ - δ, x₀ + δ]` (`δ > 0`), `(circlePartialSum N (fun y ↦ (h y : ℂ)) x₀).re` converges to
`(Function.rightLim (fun t : ℝ ↦ h t) x₀ + Function.leftLim (fun t : ℝ ↦ h t) x₀) / 2`. -/
theorem tendsto_re_circlePartialSum_of_boundedVariationOn {h : AddCircle T → ℝ}
    (hh : Integrable h haarAddCircle) {x₀ : ℝ}
    (hbv : ∃ δ > 0, BoundedVariationOn (fun t : ℝ ↦ h (t : AddCircle T))
      (Icc (x₀ - δ) (x₀ + δ))) :
    Tendsto (fun N : ℕ ↦ (circlePartialSum N (fun y : AddCircle T ↦ (h y : ℂ))
      (x₀ : AddCircle T)).re) atTop
      (𝓝 ((Function.rightLim (fun t : ℝ ↦ h (t : AddCircle T)) x₀ +
        Function.leftLim (fun t : ℝ ↦ h (t : AddCircle T)) x₀) / 2)) := by
  obtain ⟨δ, hδ, hbv_δ⟩ := hbv
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_circlePartialSum_of_boundedVariationOn hh.ofReal ⟨δ, hδ, hbv_δ.ofReal_comp⟩)
  change Tendsto (fun N : ℕ ↦
      (circlePartialSum N (fun y : AddCircle T ↦ (h y : ℂ)) (x₀ : AddCircle T)).re) atTop
      (𝓝 ((2 : ℂ)⁻¹ *
        (Function.rightLim (fun t : ℝ ↦ ((h (t : AddCircle T) : ℝ) : ℂ)) x₀ +
          Function.leftLim (fun t : ℝ ↦ ((h (t : AddCircle T) : ℝ) : ℂ)) x₀)).re) at ht
  rw [BoundedVariationOn.rightLim_ofReal_of_Icc hδ hbv_δ,
    BoundedVariationOn.leftLim_ofReal_of_Icc hδ hbv_δ] at ht
  convert ht using 2
  simp only [← Complex.ofReal_add, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

end PointwiseCircle

/-! ### 3. Dirichlet–Jordan Uniform Convergence Theorem on `AddCircle T` -/

section UniformCircle

variable {T : ℝ} [hT : Fact (0 < T)]

private lemma boundedVariationOn_three_periods {M : Type*} [PseudoEMetricSpace M] (a : ℝ)
    {f : AddCircle T → M}
    (hbv : BoundedVariationOn (fun t : ℝ ↦ f (t : AddCircle T)) (Icc a (a + T))) :
    BoundedVariationOn (fun t : ℝ ↦ f (t : AddCircle T)) (Icc (a - T) (a + 2 * T)) := by
  have hT_pos : 0 < T := hT.out
  set g : ℝ → M := fun t ↦ f (t : AddCircle T)
  have hshift (c : ℝ) (hc : BoundedVariationOn g (Icc a (a + T)))
      (heq : ∀ t : ℝ, g (t + c) = g t) :
      BoundedVariationOn g (Icc (a - c) (a + T - c)) := by
    have hm : MonotoneOn (fun t : ℝ ↦ t + c) (Icc (a - c) (a + T - c)) :=
      fun _ _ _ _ hxy ↦ by linarith
    have hmaps : MapsTo (fun t : ℝ ↦ t + c) (Icc (a - c) (a + T - c)) (Icc a (a + T)) :=
      fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcomp : BoundedVariationOn (g ∘ fun t : ℝ ↦ t + c) (Icc (a - c) (a + T - c)) :=
      ne_top_of_le_ne_top hc (eVariationOn.comp_le_of_monotoneOn g _ hm hmaps)
    exact ne_top_of_le_ne_top hcomp (le_of_eq (eVariationOn.congr fun t _ ↦ (heq t).symm))
  have hper_pos (t : ℝ) : g (t + T) = g t := by
    change f ((t + T : ℝ) : AddCircle T) = f (t : AddCircle T)
    rw [AddCircle.coe_add_period]
  have hper_neg (t : ℝ) : g (t + -T) = g t := by
    change f ((t + -T : ℝ) : AddCircle T) = f (t : AddCircle T)
    have hp := (AddCircle.coe_add_period T (t + -T)).symm
    rw [neg_add_cancel_right] at hp
    exact hp ▸ rfl
  have h1 : BoundedVariationOn g (Icc (a - T) a) := by
    convert hshift T hbv hper_pos using 2
    ring
  have h3 : BoundedVariationOn g (Icc (a + T) (a + 2 * T)) := by
    convert hshift (-T) hbv hper_neg using 2 <;> ring
  have hadd12 := eVariationOn.Icc_add_Icc g (s := univ) (a := a - T) (b := a) (c := a + T)
    (by linarith) (by linarith) (mem_univ a)
  simp only [univ_inter] at hadd12
  have h12 : BoundedVariationOn g (Icc (a - T) (a + T)) := by
    rw [BoundedVariationOn, ← hadd12]
    exact ENNReal.add_ne_top.mpr ⟨h1, hbv⟩
  have hadd13 := eVariationOn.Icc_add_Icc g (s := univ) (a := a - T) (b := a + T) (c := a + 2 * T)
    (by linarith) (by linarith) (mem_univ (a + T))
  simp only [univ_inter] at hadd13
  rw [BoundedVariationOn, ← hadd13]
  exact ENNReal.add_ne_top.mpr ⟨h12, h3⟩

/-- **Dirichlet–Jordan Uniform Convergence Theorem on `AddCircle T`**: if `f : AddCircle T → ℂ` is
continuous and its lift `t ↦ f (t : AddCircle T)` has bounded variation on `[a, a + T]` for some
`a : ℝ`, then `circlePartialSum N f` converges uniformly to `f` on `AddCircle T` as `N → ∞`. -/
theorem tendstoUniformly_circlePartialSum_of_boundedVariationOn (a : ℝ) {f : AddCircle T → ℂ}
    (hf_cont : Continuous f)
    (hbv : BoundedVariationOn (fun t : ℝ ↦ f (t : AddCircle T)) (Icc a (a + T))) :
    TendstoUniformly (fun N : ℕ ↦ circlePartialSum N f) f atTop := by
  have hT_pos : 0 < T := hT.out
  have hf_int : Integrable f haarAddCircle :=
    hf_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  set g : ℝ → ℂ := fun t ↦ f (t : AddCircle T)
  have hg_cont : Continuous g := hf_cont.comp (AddCircle.continuous_mk' T)
  have hg_unif : UniformContinuousOn g (Icc (a - T) (a + 2 * T)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  have hbv3 : BoundedVariationOn g (Icc (a - T) (a + 2 * T)) :=
    boundedVariationOn_three_periods a hbv
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hε_var : 0 < ε * Real.pi / (6 * (Real.pi + 4)) := by positivity
  obtain ⟨δ_var, hδ_var_pos, hδ_var⟩ := hbv3.exists_delta_toReal_eVariationOn_Icc_lt
    hg_cont.continuousOn hε_var
  set η : ℝ := min (T / 4) (δ_var / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (half_pos hδ_var_pos)
  have hη_le_half : η ≤ T / 2 := (min_le_left _ _).trans (by linarith)
  have hη_lt_δvar : η < δ_var := (min_le_right _ _).trans_lt (half_lt_self hδ_var_pos)
  set φ : ℝ → ℝ → ℂ := fun x u ↦ g (x + u) + g (x - u) - 2 * g x
  have hφ_bv (x : ℝ) (hx : x ∈ Icc a (a + T)) :
      BoundedVariationOn (φ x) (Icc 0 η) ∧
        (eVariationOn (φ x) (Icc 0 η)).toReal < ε * Real.pi / (3 * (Real.pi + 4)) := by
    have hsub1 : Icc x (x + η) ⊆ Icc (a - T) (a + 2 * T) :=
      fun _ ht ↦ ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
    have hsub2 : Icc (x - η) x ⊆ Icc (a - T) (a + 2 * T) :=
      fun _ ht ↦ ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
    have hv1_lt : (eVariationOn g (Icc x (x + η))).toReal < ε * Real.pi / (6 * (Real.pi + 4)) :=
      hδ_var (hsub1 ⟨le_rfl, by linarith⟩) (hsub1 ⟨by linarith, le_rfl⟩)
        (by linarith) (by linarith)
    have hv2_lt : (eVariationOn g (Icc (x - η) x)).toReal < ε * Real.pi / (6 * (Real.pi + 4)) :=
      hδ_var (hsub2 ⟨le_rfl, by linarith⟩) (hsub2 ⟨by linarith, le_rfl⟩)
        (by linarith) (by linarith)
    have hm1 : MonotoneOn (fun u : ℝ ↦ x + u) (Icc 0 η) := fun _ _ _ _ h12 ↦ by linarith
    have hm2 : AntitoneOn (fun u : ℝ ↦ x - u) (Icc 0 η) := fun _ _ _ _ h12 ↦ by linarith
    have hle1 : eVariationOn (fun u : ℝ ↦ g (x + u)) (Icc 0 η) ≤
        eVariationOn g (Icc x (x + η)) :=
      eVariationOn.comp_le_of_monotoneOn g _ hm1 fun _ hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hle2 : eVariationOn (fun u : ℝ ↦ g (x - u)) (Icc 0 η) ≤
        eVariationOn g (Icc (x - η) x) :=
      eVariationOn.comp_le_of_antitoneOn g _ hm2 fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hfin1 : BoundedVariationOn g (Icc x (x + η)) := hbv3.mono hsub1
    have hfin2 : BoundedVariationOn g (Icc (x - η) x) := hbv3.mono hsub2
    have hle_sum : eVariationOn (φ x) (Icc 0 η) ≤
        eVariationOn g (Icc x (x + η)) + eVariationOn g (Icc (x - η) x) := by
      have hadd_le : eVariationOn (fun u : ℝ ↦ g (x + u) + g (x - u)) (Icc 0 η) ≤
          eVariationOn (fun u : ℝ ↦ g (x + u)) (Icc 0 η) +
            eVariationOn (fun u : ℝ ↦ g (x - u)) (Icc 0 η) :=
        eVariationOn_add_le _ _ _
      have hconst_eq : eVariationOn (φ x) (Icc 0 η) =
          eVariationOn (fun u : ℝ ↦ g (x + u) + g (x - u)) (Icc 0 η) := by
        simp only [eVariationOn, φ, edist_dist, dist_eq_norm]
        congr! 4 with p i
        ring_nf
      exact (hconst_eq ▸ hadd_le).trans (add_le_add hle1 hle2)
    have hbv_φx : BoundedVariationOn (φ x) (Icc 0 η) :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hle_sum
    refine ⟨hbv_φx, ?_⟩
    have htoReal_le := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hle_sum
    rw [ENNReal.toReal_add hfin1 hfin2] at htoReal_le
    have h2 : ε * Real.pi / (6 * (Real.pi + 4)) + ε * Real.pi / (6 * (Real.pi + 4)) =
        ε * Real.pi / (3 * (Real.pi + 4)) := by
      field_simp; ring
    linarith
  set J₂ : ℝ → ℕ → ℂ := fun x N ↦
    (∫ u in (0 : ℝ)..η,
        φ x u * (cosecantRemainder T u : ℂ) *
          (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) : ℂ)) +
      ∫ u in η..(T / 2),
        (φ x u / ((T * Real.sin (Real.pi * u / T) : ℝ) : ℂ)) *
          (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) : ℂ)
  have hr_int : IntervalIntegrable (fun u : ℝ ↦ |cosecantRemainder T u|) volume 0 η := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hη_pos.le]
    exact continuous_abs.comp_continuousOn
      ((continuousOn_cosecantRemainder hT_pos).mono (Icc_subset_Icc_right hη_le_half))
  have hcsc_cont : ContinuousOn (fun u : ℝ ↦ (T * Real.sin (Real.pi * u / T))⁻¹)
      (Icc η (T / 2)) := by
    refine ContinuousOn.inv₀
      (continuousOn_const.mul (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const T)).continuousOn) fun u hu ↦ ?_
    exact mul_ne_zero hT_pos.ne' (sin_pi_mul_div_pos hT_pos (hη_pos.trans_le hu.1) hu.2).ne'
  have hcsc_int : IntervalIntegrable (fun u : ℝ ↦ |(T * Real.sin (Real.pi * u / T))⁻¹|)
      volume η (T / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hη_le_half]
    exact continuous_abs.comp_continuousOn hcsc_cont
  set K : ℝ := (∫ u in (0 : ℝ)..η, |cosecantRemainder T u|) +
    ∫ u in η..(T / 2), |(T * Real.sin (Real.pi * u / T))⁻¹|
  have hK_nonneg : 0 ≤ K :=
    add_nonneg (intervalIntegral.integral_nonneg hη_pos.le fun _ _ ↦ abs_nonneg _)
      (intervalIntegral.integral_nonneg hη_le_half fun _ _ ↦ abs_nonneg _)
  obtain ⟨δ_x, hδ_x_pos, hδ_x⟩ := (Metric.uniformContinuousOn_iff.mp hg_unif)
    (ε / (12 * (K + 1))) (by positivity)
  have hJ₂_lip {x y : ℝ} (hx : x ∈ Icc a (a + T)) (hy : y ∈ Icc a (a + T))
      (hxy : dist x y < δ_x) (N : ℕ) : ‖J₂ x N - J₂ y N‖ < ε / 3 := by
    have hφ_diff {u : ℝ} (hu : u ∈ Icc 0 (T / 2)) : ‖φ x u - φ y u‖ ≤ ε / (3 * (K + 1)) := by
      have hx_mem : x ∈ Icc (a - T) (a + 2 * T) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hy_mem : y ∈ Icc (a - T) (a + 2 * T) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hxp_mem : x + u ∈ Icc (a - T) (a + 2 * T) :=
        ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩
      have hyp_mem : y + u ∈ Icc (a - T) (a + 2 * T) :=
        ⟨by linarith [hy.1, hu.1], by linarith [hy.2, hu.2]⟩
      have hxm_mem : x - u ∈ Icc (a - T) (a + 2 * T) :=
        ⟨by linarith [hx.1, hu.2], by linarith [hx.2, hu.1]⟩
      have hym_mem : y - u ∈ Icc (a - T) (a + 2 * T) :=
        ⟨by linarith [hy.1, hu.2], by linarith [hy.2, hu.1]⟩
      have hd1 : ‖g (x + u) - g (y + u)‖ < ε / (12 * (K + 1)) := by
        rw [← dist_eq_norm]; exact hδ_x _ hxp_mem _ hyp_mem (by simpa [Real.dist_eq] using hxy)
      have hd2 : ‖g (x - u) - g (y - u)‖ < ε / (12 * (K + 1)) := by
        rw [← dist_eq_norm]; exact hδ_x _ hxm_mem _ hym_mem (by simpa [Real.dist_eq] using hxy)
      have hd3 : ‖g x - g y‖ < ε / (12 * (K + 1)) := by
        rw [← dist_eq_norm]; exact hδ_x _ hx_mem _ hy_mem hxy
      have hrew : φ x u - φ y u = (g (x + u) - g (y + u)) + (g (x - u) - g (y - u)) -
          2 * (g x - g y) := by dsimp [φ]; ring
      rw [hrew]
      have htri1 := norm_sub_le ((g (x + u) - g (y + u)) + (g (x - u) - g (y - u)))
        (2 * (g x - g y))
      have htri2 := norm_add_le (g (x + u) - g (y + u)) (g (x - u) - g (y - u))
      rw [norm_mul, Complex.norm_ofNat] at htri1
      have h4 : 4 * (ε / (12 * (K + 1))) = ε / (3 * (K + 1)) := by
        field_simp; ring
      linarith
    set ω : ℝ := (2 * (N : ℝ) + 1) * Real.pi / T
    have h1_int (z : ℝ) : IntervalIntegrable
        (fun u : ℝ ↦ φ z u * (cosecantRemainder T u : ℂ) * (Real.sin (ω * u) : ℂ))
        volume 0 η := by
      have hc : ContinuousOn (φ z) (uIcc 0 η) := Continuous.continuousOn (by fun_prop)
      have hr : ContinuousOn (fun u : ℝ ↦ (cosecantRemainder T u : ℂ) * (Real.sin (ω * u) : ℂ))
          (uIcc 0 η) := by
        rw [uIcc_of_le hη_pos.le]
        exact (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_cosecantRemainder hT_pos).mono (Icc_subset_Icc_right hη_le_half))).mul
          (Continuous.continuousOn (by fun_prop))
      exact (hc.mul hr).intervalIntegrable.congr fun u _ ↦ by
        rw [Pi.mul_apply, mul_assoc]
    have h2_int (z : ℝ) : IntervalIntegrable
        (fun u : ℝ ↦ (φ z u / ((T * Real.sin (Real.pi * u / T) : ℝ) : ℂ)) *
          (Real.sin (ω * u) : ℂ)) volume η (T / 2) := by
      have hc : ContinuousOn (φ z) (uIcc η (T / 2)) := Continuous.continuousOn (by fun_prop)
      have hr : ContinuousOn
          (fun u : ℝ ↦ (((T * Real.sin (Real.pi * u / T))⁻¹ : ℝ) : ℂ) * (Real.sin (ω * u) : ℂ))
          (uIcc η (T / 2)) := by
        rw [uIcc_of_le hη_le_half]
        exact (Complex.continuous_ofReal.comp_continuousOn hcsc_cont).mul
          (Continuous.continuousOn (by fun_prop))
      exact (hc.mul hr).intervalIntegrable.congr fun u _ ↦ by
        simp only [Pi.mul_apply, Complex.ofReal_inv, div_eq_mul_inv, mul_assoc]
    have hsub_J₂ : J₂ x N - J₂ y N =
        (∫ u in (0 : ℝ)..η,
            (φ x u - φ y u) * (cosecantRemainder T u : ℂ) * (Real.sin (ω * u) : ℂ)) +
          ∫ u in η..(T / 2),
            ((φ x u - φ y u) / ((T * Real.sin (Real.pi * u / T) : ℝ) : ℂ)) *
              (Real.sin (ω * u) : ℂ) := by
      dsimp only [J₂, ω]
      rw [add_sub_add_comm, ← intervalIntegral.integral_sub (h1_int x) (h1_int y),
        ← intervalIntegral.integral_sub (h2_int x) (h2_int y)]
      congr 1
      · refine intervalIntegral.integral_congr fun _ _ ↦ ?_; ring
      · refine intervalIntegral.integral_congr fun _ _ ↦ ?_; ring
    rw [hsub_J₂]
    set Mφ : ℝ := ε / (3 * (K + 1))
    have hbd1 : ‖∫ u in (0 : ℝ)..η,
        (φ x u - φ y u) * (cosecantRemainder T u : ℂ) * (Real.sin (ω * u) : ℂ)‖ ≤
        Mφ * ∫ u in (0 : ℝ)..η, |cosecantRemainder T u| := by
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.norm_integral_le_integral_norm hη_pos.le).trans
        (intervalIntegral.integral_mono_on hη_pos.le (((h1_int x).sub (h1_int y)).congr
          fun _ _ ↦ by ring).norm (hr_int.const_mul Mφ) fun u hu ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs]
      calc
        ‖φ x u - φ y u‖ * |cosecantRemainder T u| * |Real.sin (ω * u)|
            ≤ (Mφ * |cosecantRemainder T u|) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (hφ_diff ⟨hu.1, hu.2.trans hη_le_half⟩) (abs_nonneg _))
                (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ = Mφ * |cosecantRemainder T u| := mul_one _
    have hbd2 : ‖∫ u in η..(T / 2),
        ((φ x u - φ y u) / ((T * Real.sin (Real.pi * u / T) : ℝ) : ℂ)) *
          (Real.sin (ω * u) : ℂ)‖ ≤
        Mφ * ∫ u in η..(T / 2), |(T * Real.sin (Real.pi * u / T))⁻¹| := by
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.norm_integral_le_integral_norm hη_le_half).trans
        (intervalIntegral.integral_mono_on hη_le_half (((h2_int x).sub (h2_int y)).congr
          fun _ _ ↦ by ring).norm (hcsc_int.const_mul Mφ) fun u hu ↦ ?_)
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs, abs_inv]
      have hleft : ‖φ x u - φ y u‖ / |T * Real.sin (Real.pi * u / T)| ≤
          Mφ * |T * Real.sin (Real.pi * u / T)|⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hφ_diff ⟨hη_pos.le.trans hu.1, hu.2⟩)
          (inv_nonneg.mpr (abs_nonneg _))
      have hprod : ‖φ x u - φ y u‖ / |T * Real.sin (Real.pi * u / T)| * |Real.sin (ω * u)| ≤
          (Mφ * |T * Real.sin (Real.pi * u / T)|⁻¹) * 1 :=
        mul_le_mul hleft (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      simpa only [mul_one] using hprod
    have hdiv_lt : K / (K + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc
      ‖(∫ u in (0 : ℝ)..η,
            (φ x u - φ y u) * (cosecantRemainder T u : ℂ) * (Real.sin (ω * u) : ℂ)) +
          ∫ u in η..(T / 2),
            ((φ x u - φ y u) / ((T * Real.sin (Real.pi * u / T) : ℝ) : ℂ)) *
              (Real.sin (ω * u) : ℂ)‖
          ≤ ‖∫ u in (0 : ℝ)..η,
                (φ x u - φ y u) * (cosecantRemainder T u : ℂ) * (Real.sin (ω * u) : ℂ)‖ +
              ‖∫ u in η..(T / 2),
                ((φ x u - φ y u) / ((T * Real.sin (Real.pi * u / T) : ℝ) : ℂ)) *
                  (Real.sin (ω * u) : ℂ)‖ := norm_add_le _ _
      _ ≤ Mφ * (∫ u in (0 : ℝ)..η, |cosecantRemainder T u|) +
              Mφ * ∫ u in η..(T / 2), |(T * Real.sin (Real.pi * u / T))⁻¹| :=
            add_le_add hbd1 hbd2
      _ = (ε / 3) * (K / (K + 1)) := by
            dsimp [Mφ, K]
            have hK1 : K + 1 ≠ 0 := by positivity
            field_simp [hK1]
      _ < (ε / 3) * 1 := mul_lt_mul_of_pos_left hdiv_lt (by positivity)
      _ = ε / 3 := mul_one _
  have hJ₂_tendsto (y : ℝ) : Tendsto (J₂ y) atTop (𝓝 0) :=
    tendsto_remainder_integral_zero hT_pos hη_pos hη_le_half
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hcover_open : (Icc a (a + T)) ⊆ ⋃ y ∈ Icc a (a + T), ball y δ_x :=
    fun y hy ↦ mem_iUnion₂.mpr ⟨y, hy, mem_ball_self hδ_x_pos⟩
  obtain ⟨pts, hpts_sub, hcover⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun y _ ↦ isOpen_ball) hcover_open
  have hev_pts : ∀ᶠ N : ℕ in atTop, ∀ y ∈ pts, ‖J₂ y N‖ < ε / 3 := by
    have hfinset : ∀ᶠ N : ℕ in atTop, ∀ y ∈ hcover.1.toFinset, ‖J₂ y N‖ < ε / 3 := by
      rw [Filter.eventually_all_finset]
      intro y _
      simpa [dist_zero_right] using (Metric.tendsto_nhds.mp (hJ₂_tendsto y)) (ε / 3) (by positivity)
    exact hfinset.mono fun N hN y hy ↦ hN y ((hcover.1.mem_toFinset).mpr hy)
  filter_upwards [hev_pts] with N hN_pts z
  let x_sub := AddCircle.equivIoc T a z
  have hx_coe : ((x_sub : ℝ) : AddCircle T) = z := AddCircle.coe_equivIoc
  have hx_mem : (x_sub : ℝ) ∈ Icc a (a + T) := Ioc_subset_Icc_self x_sub.property
  set x : ℝ := (x_sub : ℝ)
  rw [← hx_coe, dist_comm, dist_eq_norm]
  obtain ⟨y, hy_pts, hx_ball⟩ := mem_iUnion₂.mp (hcover.2 hx_mem)
  have hxy_dist : dist x y < δ_x := mem_ball.mp hx_ball
  obtain ⟨hbv_φx, hvar_φx⟩ := hφ_bv x hx_mem
  have hφx_tail : IntervalIntegrable (φ x) volume η (T / 2) :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hdecomp : circlePartialSum N f (x : AddCircle T) - f (x : AddCircle T) =
      ((1 / Real.pi : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..η, (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) / u) • φ x u) +
        J₂ x N := by
    rw [circlePartialSum_sub_eq_symmetric_integral hf_int N x (f (x : AddCircle T)),
      Complex.real_smul, ← dirichlet_split_identity hT_pos hη_pos hη_le_half hbv_φx hφx_tail N]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (T / 2))] with u hu_ne hu
    rw [uIoc_of_le (by linarith)] at hu
    have hu_lt : u < T / 2 := lt_of_le_of_ne hu.2 (by simpa using hu_ne)
    have hkern_pos : 0 < Real.pi * u / T := mul_pos (mul_pos Real.pi_pos hu.1) (inv_pos.mpr hT_pos)
    have hsin_ne : Real.sin (Real.pi * u / T) ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi hkern_pos ?_).ne'
      calc
        Real.pi * u / T < Real.pi * (T / 2) / T := by gcongr
        _ = Real.pi / 2 := by field_simp [hT_pos.ne']
        _ < Real.pi := half_lt_self Real.pi_pos
    rw [circleDirichletKernel_coe_of_sin_ne_zero N hsin_ne, smul_eq_mul, mul_comm]
    dsimp [φ, g]
    rw [two_nsmul]
    congr 2
    rw [← two_mul]
  rw [hdecomp]
  have hbonnet : ‖((1 / Real.pi : ℝ) : ℂ) *
      (∫ u in (0 : ℝ)..η, (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) / u) • φ x u)‖ <
      ε / 3 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hφx0 : φ x 0 = 0 := by
      dsimp [φ]
      rw [add_zero, sub_zero, ← two_mul, sub_self]
    have hb := MeasureTheory.norm_integral_sin_mul_div_smul_le_of_boundedVariationOn_of_zero
      hη_pos hbv_φx hφx0 ((2 * (N : ℝ) + 1) * Real.pi / T)
    calc
      (1 / Real.pi) * ‖∫ u in (0 : ℝ)..η,
          (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) / u) • φ x u‖
          ≤ (1 / Real.pi) * ((Real.pi + 4) * (eVariationOn (φ x) (Icc 0 η)).toReal) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
      _ < (1 / Real.pi) * ((Real.pi + 4) * (ε * Real.pi / (3 * (Real.pi + 4)))) := by gcongr
      _ = ε / 3 := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hp4 : Real.pi + 4 ≠ 0 := by positivity
            field_simp [hpi, hp4]
  have hJ₂_x : ‖J₂ x N‖ < 2 * ε / 3 := by
    calc
      ‖J₂ x N‖ = ‖(J₂ x N - J₂ y N) + J₂ y N‖ := by rw [sub_add_cancel]
      _ ≤ ‖J₂ x N - J₂ y N‖ + ‖J₂ y N‖ := norm_add_le _ _
      _ < ε / 3 + ε / 3 := add_lt_add (hJ₂_lip hx_mem (hpts_sub hy_pts) hxy_dist N)
          (hN_pts y hy_pts)
      _ = 2 * ε / 3 := by ring
  calc
    ‖((1 / Real.pi : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..η, (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) / u) • φ x u) +
        J₂ x N‖
        ≤ ‖((1 / Real.pi : ℝ) : ℂ) *
            (∫ u in (0 : ℝ)..η,
              (Real.sin (((2 * (N : ℝ) + 1) * Real.pi / T) * u) / u) • φ x u)‖ +
          ‖J₂ x N‖ := norm_add_le _ _
    _ < ε / 3 + 2 * ε / 3 := add_lt_add hbonnet hJ₂_x
    _ = ε := by ring

/-- **Dirichlet–Jordan Uniform Convergence Theorem on `AddCircle T`** (real-valued form): if
`h : AddCircle T → ℝ` is continuous and `t ↦ h (t : AddCircle T)` has bounded variation on
`[a, a + T]` for some `a : ℝ`, then `x ↦ (circlePartialSum N (fun y ↦ (h y : ℂ)) x).re` converges
uniformly to `h` on `AddCircle T` as `N → ∞`. -/
theorem tendstoUniformly_re_circlePartialSum_of_boundedVariationOn (a : ℝ) {h : AddCircle T → ℝ}
    (hh_cont : Continuous h)
    (hbv : BoundedVariationOn (fun t : ℝ ↦ h (t : AddCircle T)) (Icc a (a + T))) :
    TendstoUniformly
      (fun N : ℕ ↦ fun x : AddCircle T ↦ (circlePartialSum N (fun y ↦ (h y : ℂ)) x).re)
      h atTop :=
  Complex.reCLM.uniformContinuous.comp_tendstoUniformly
    (tendstoUniformly_circlePartialSum_of_boundedVariationOn a
      (Complex.continuous_ofReal.comp hh_cont) hbv.ofReal_comp)

end UniformCircle

end AddCircle
