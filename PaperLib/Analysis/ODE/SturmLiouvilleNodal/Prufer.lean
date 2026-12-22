/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Carathéodory Prüfer Phase-Amplitude Theory, Nodal Zero Set, and Constant-Potential Closed Forms

Global Carathéodory Prüfer polar coordinates, nodal crossing theory, $L^1 \times \mathbb{R}$
continuity, and constant-potential closed forms for `-y'' + q(x) y = λ y` with `q ∈ L¹([a, b])`:

1. **Carathéodory Prüfer phase-amplitude theory (`ODE.slPruferPhase`, `ODE.slPruferAmp`)**:
   global $L^1$-Lipschitz Prüfer phase `θ` and exponential amplitude `r`, potential-spectral shift
   invariance, uniqueness via the Prüfer integral equation
   (`ODE.eqOn_slPruferPhase_of_eq_intervalIntegral`), quantitative $L^1 \times \mathbb{R}$ Grönwall
   perturbation bound (`ODE.abs_slPruferPhase_sub_le`), continuity in `λ`
   (`ODE.continuous_slPruferPhase`), and polar reconstruction `(S, S') = (r sin θ, r cos θ)`.
2. **Nodal transversality, crossing uniqueness, and zero-set cardinality**:
   pointwise directional derivative `HasDerivWithinAt θ 1 (Icc a b) x₀` at every zero of `sin ∘ θ`,
   strict upward crossing and positivity `0 < θ` on `(a, b]`, unique interior crossing equivalence,
   interior zero-set characterization, finiteness, and exact cardinality `ncard = m - 1` when
   `θ(b) = m * π`.
3. **Constant-potential closed forms and `[Nontrivial]` witnesses**:
   closed-form evaluations of `S`, `S'`, `C`, `C'`, and `slPruferPhase` for `q = 0` and constant
   potentials `q = fun _ ↦ c`.

## Main declarations

* `ODE.slPruferPhase`, `ODE.slPruferAmp`, `ODE.slPruferAmp_def`, `ODE.slPruferAmp_apply`,
  `ODE.slPruferPhase_add_const`, `ODE.slPruferAmp_add_const`,
  `ODE.eqOn_slPruferPhase_of_eq_intervalIntegral`, `ODE.abs_slPruferPhase_sub_le`,
  `ODE.continuous_slPruferPhase`,
  `ODE.slFundamentalS_eq_mul_sin_slPruferPhase`, `ODE.slFundamentalSDeriv_eq_mul_cos_slPruferPhase`.
* `ODE.hasDerivWithinAt_slPruferPhase_of_eq_int_mul_pi`,
  `ODE.hasDerivWithinAt_slPruferPhase_of_sin_eq_zero`, `ODE.slPruferPhase_pos_of_mem_Ioc`,
  `ODE.existsUnique_mem_Ioo_slPruferPhase_eq_nat_mul_pi_iff`,
  `ODE.slFundamentalS_eq_zero_iff_exists_nat_mul_pi`,
  `ODE.setOf_mem_Ioo_slFundamentalS_eq_zero`, `ODE.finite_setOf_mem_Ioo_slFundamentalS_eq_zero`,
  `ODE.ncard_setOf_mem_Ioo_slFundamentalS_eq_zero`.
* `ODE.slFundamentalS_zero_eq_sin_div_sqrt`, `ODE.slFundamentalC_zero_eq_cos_sqrt`,
  `ODE.slFundamentalS_const_eq_sin_div`, `ODE.slFundamentalC_const_eq_cos`,
  `ODE.slPruferPhase_zero_one_eq_sub`, `ODE.slPruferPhase_const_add_one_eq_sub`,
  `ODE.slFundamentalS_zero_one_pi_div_two_ne_zero`.

## References

* Yuchao He, Mengda Wu, Yonghui Xia, Meirong Zhang, *A novel and application-oriented inverse
  nodal problem for Sturm-Liouville operators*, arXiv:2505.19129 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

section Helpers

private lemma integrableOn_mul_continuousOn_Icc' {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_add_const_iff_Icc' {q : ℝ → ℝ} {a b : ℝ} (c : ℝ) :
    IntegrableOn (fun x ↦ q x + c) (Icc a b) ↔ IntegrableOn q (Icc a b) := by
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  exact ⟨fun h ↦ (h.sub hc_int).congr_fun (fun x _ ↦ add_sub_cancel_right (q x) c)
    measurableSet_Icc, fun h ↦ h.add hc_int⟩

private lemma abs_sin_sq_sub_sin_sq_le (x y : ℝ) :
    |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ |x - y| := by
  have hcx : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hcy : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
  have htrig : Real.sin x ^ 2 - Real.sin y ^ 2 = Real.sin (x + y) * Real.sin (x - y) := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination Real.sin y ^ 2 * hcx - Real.sin x ^ 2 * hcy
  rw [htrig, abs_mul]
  exact (mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

end Helpers

/-! ### 1. Carathéodory Prüfer Phase-Amplitude Theory and Nodal Crossings -/

section PruferTheory

private noncomputable def slPruferField (q : ℝ → ℝ) (lam t θ : ℝ) : ℝ :=
  Real.cos θ ^ 2 + (lam - q t) * Real.sin θ ^ 2

private lemma isCaratheodoryLipschitzOn_slPruferField {q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (lam : ℝ) :
    IsCaratheodoryLipschitzOn (slPruferField q lam) a b (fun t ↦ 1 + |lam - q t|) := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hsub : IntegrableOn (fun t ↦ lam - q t) (Icc a b) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub hq
  refine ⟨hab, h1.add hsub.norm, Eventually.of_forall fun t ↦ by positivity,
    fun θ ↦ aestronglyMeasurable_const.add (hsub.aestronglyMeasurable.mul_const _),
    by simpa only [slPruferField, Real.cos_zero, one_pow, Real.sin_zero, zero_pow two_ne_zero,
      mul_zero, add_zero] using h1,
    Eventually.of_forall fun t θ₁ θ₂ ↦ ?_⟩
  simp only [slPruferField, Real.norm_eq_abs]
  have hcos_diff : Real.cos θ₁ ^ 2 - Real.cos θ₂ ^ 2 = -(Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2) := by
    linarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]
  have hsin_le := abs_sin_sq_sub_sin_sq_le θ₁ θ₂
  calc |(Real.cos θ₁ ^ 2 + (lam - q t) * Real.sin θ₁ ^ 2) -
        (Real.cos θ₂ ^ 2 + (lam - q t) * Real.sin θ₂ ^ 2)|
      = |(Real.cos θ₁ ^ 2 - Real.cos θ₂ ^ 2) +
          (lam - q t) * (Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2)| := by ring_nf
    _ ≤ |Real.cos θ₁ ^ 2 - Real.cos θ₂ ^ 2| +
          |(lam - q t) * (Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2)| := abs_add_le _ _
    _ = |Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2| +
          |lam - q t| * |Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2| := by
        rw [hcos_diff, abs_neg, abs_mul]
    _ ≤ |θ₁ - θ₂| + |lam - q t| * |θ₁ - θ₂| :=
        add_le_add hsin_le (mul_le_mul_of_nonneg_left hsin_le (abs_nonneg _))
    _ = (1 + |lam - q t|) * |θ₁ - θ₂| := by ring

private lemma forwardSol_congr_scalar {a b : ℝ} {f₁ f₂ : ℝ → ℝ → ℝ} {k₁ k₂ : ℝ → ℝ}
    (hf : f₁ = f₂) (hk : k₁ = k₂)
    (h₁ : IsCaratheodoryLipschitzOn f₁ a b k₁) (h₂ : IsCaratheodoryLipschitzOn f₂ a b k₂) :
    h₁.forwardSol 0 = h₂.forwardSol 0 := by subst hf; subst hk; rfl

/-- Carathéodory Prüfer phase `θ` on `[a, b]` solving
`θ'(t) = cos(θ t)^2 + (lam - q t) * sin(θ t)^2` a.e. with initial phase `θ(a) = 0`
(defaulting to `0` when `¬ (a ≤ b ∧ IntegrableOn q (Icc a b))`). -/
noncomputable def slPruferPhase (q : ℝ → ℝ) (lam a b : ℝ) : ℝ → ℝ := by
  classical
  exact if h : a ≤ b ∧ IntegrableOn q (Icc a b) then
    (isCaratheodoryLipschitzOn_slPruferField h.1 h.2 lam).forwardSol 0
  else 0

private lemma slPruferPhase_eq_forwardSol {q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (lam : ℝ) :
    slPruferPhase q lam a b =
      (isCaratheodoryLipschitzOn_slPruferField hab hq lam).forwardSol 0 := by
  classical simp only [slPruferPhase]; split_ifs with h <;> [rfl; exact absurd ⟨hab, hq⟩ h]

@[simp, grind =]
theorem slPruferPhase_initial (q : ℝ → ℝ) (lam a b : ℝ) : slPruferPhase q lam a b a = 0 := by
  classical simp only [slPruferPhase]; split_ifs with h
  · exact (isCaratheodoryLipschitzOn_slPruferField h.1 h.2 lam).forwardSol_initial 0
  · rfl

/-- Potential-spectral shift invariance of `ODE.slPruferPhase`. -/
@[simp] theorem slPruferPhase_add_const (q : ℝ → ℝ) (lam c a b : ℝ) :
    slPruferPhase (fun x ↦ q x + c) (lam + c) a b = slPruferPhase q lam a b := by
  classical
  have hfield : slPruferField (fun x ↦ q x + c) (lam + c) = slPruferField q lam := by
    ext t θ; simp [slPruferField, add_sub_add_right_eq_sub]
  have hbnd : (fun t ↦ 1 + |(lam + c) - (q t + c)|) = fun t ↦ 1 + |lam - q t| := by
    ext t; simp [add_sub_add_right_eq_sub]
  simp only [slPruferPhase]; split_ifs with h₁ h₂ h₂
  · exact forwardSol_congr_scalar hfield hbnd _ _
  · exact absurd ⟨h₁.1, (integrableOn_add_const_iff_Icc' c).mp h₁.2⟩ h₂
  · exact absurd ⟨h₂.1, (integrableOn_add_const_iff_Icc' c).mpr h₂.2⟩ h₁
  · rfl

/-- Continuity of `ODE.slPruferPhase` on `Icc a b`. -/
theorem continuousOn_slPruferPhase {q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (lam : ℝ) :
    ContinuousOn (slPruferPhase q lam a b) (Icc a b) := by
  rw [slPruferPhase_eq_forwardSol hab hq lam]
  exact (isCaratheodoryLipschitzOn_slPruferField hab hq lam).continuousOn_forwardSol 0

/-- Volterra integral equation satisfied by `ODE.slPruferPhase` on `Icc a b`. -/
theorem slPruferPhase_eq_intervalIntegral {q : ℝ → ℝ} {lam a b x : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (hx : x ∈ Icc a b) :
    slPruferPhase q lam a b x =
      ∫ t in a..x, (Real.cos (slPruferPhase q lam a b t) ^ 2 +
        (lam - q t) * Real.sin (slPruferPhase q lam a b t) ^ 2) := by
  let hf := isCaratheodoryLipschitzOn_slPruferField hab hq lam
  have hdef : slPruferPhase q lam a b = hf.forwardSol 0 := slPruferPhase_eq_forwardSol hab hq lam
  simpa only [hdef, zero_add, slPruferField] using hf.forwardSol_eq_add_intervalIntegral 0 x hx

/-- Uniqueness of `ODE.slPruferPhase` via its Volterra integral equation on `Icc a b`. -/
theorem eqOn_slPruferPhase_of_eq_intervalIntegral {q ψ : ℝ → ℝ} {lam a b : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (hψ : ContinuousOn ψ (Icc a b))
    (heq : ∀ x ∈ Icc a b, ψ x =
      ∫ t in a..x, (Real.cos (ψ t) ^ 2 + (lam - q t) * Real.sin (ψ t) ^ 2)) :
    EqOn ψ (slPruferPhase q lam a b) (Icc a b) := by
  rw [slPruferPhase_eq_forwardSol hab hq lam]
  exact (isCaratheodoryLipschitzOn_slPruferField hab hq lam
    ).eqOn_forwardSol_of_eq_add_intervalIntegral hψ fun x hx ↦ by
      simpa only [zero_add, slPruferField] using heq x hx

/-- Absolute continuity of `ODE.slPruferPhase` on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_slPruferPhase {q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (lam : ℝ) :
    AbsolutelyContinuousOnInterval (slPruferPhase q lam a b) a b := by
  rw [slPruferPhase_eq_forwardSol hab hq lam]
  exact (isCaratheodoryLipschitzOn_slPruferField hab hq lam
    ).absolutelyContinuousOnInterval_forwardSol 0

/-- Almost-everywhere Prüfer phase ODE satisfied by `ODE.slPruferPhase` on `[a, b]`. -/
theorem ae_hasDerivAt_slPruferPhase {q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (lam : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (slPruferPhase q lam a b)
        (Real.cos (slPruferPhase q lam a b t) ^ 2 +
          (lam - q t) * Real.sin (slPruferPhase q lam a b t) ^ 2) t := by
  rw [slPruferPhase_eq_forwardSol hab hq lam]
  exact (isCaratheodoryLipschitzOn_slPruferField hab hq lam).ae_hasDerivAt_forwardSol 0

/-- **Quantitative $L^1 \times \mathbb{R}$ Grönwall perturbation bound for `ODE.slPruferPhase`**. -/
theorem abs_slPruferPhase_sub_le {q₁ q₂ : ℝ → ℝ} {lam₁ lam₂ a b x : ℝ}
    (hq₁ : IntegrableOn q₁ (Icc a b)) (hq₂ : IntegrableOn q₂ (Icc a b)) (hx : x ∈ Icc a b) :
    |slPruferPhase q₁ lam₁ a b x - slPruferPhase q₂ lam₂ a b x| ≤
      ((b - a) * |lam₁ - lam₂| + ∫ t in Icc a b, |q₁ t - q₂ t|) *
        Real.exp (∫ t in Icc a b, (1 + |lam₁ - q₁ t|)) := by
  have hab : a ≤ b := hx.1.trans hx.2
  let hf₁ := isCaratheodoryLipschitzOn_slPruferField hab hq₁ lam₁
  let hf₂ := isCaratheodoryLipschitzOn_slPruferField hab hq₂ lam₂
  let θ₁ := slPruferPhase q₁ lam₁ a b
  let θ₂ := slPruferPhase q₂ lam₂ a b
  have hθ₁_cont := continuousOn_slPruferPhase hab hq₁ lam₁
  have hθ₂_cont := continuousOn_slPruferPhase hab hq₂ lam₂
  have hgr := norm_sub_le_of_eq_add_intervalIntegral hf₁ hθ₁_cont hθ₂_cont
    (hf₂.integrableOn_comp hθ₂_cont)
    (fun t ht ↦ by simp [slPruferPhase_initial, slPruferField,
      slPruferPhase_eq_intervalIntegral hab hq₁ ht])
    (fun t ht ↦ by simp [slPruferPhase_initial, slPruferField,
      slPruferPhase_eq_intervalIntegral hab hq₂ ht]) x hx
  simp only [slPruferPhase_initial, sub_self, norm_zero, zero_add, Real.norm_eq_abs] at hgr
  have hq_diff_abs : IntegrableOn (fun s ↦ |q₁ s - q₂ s|) (Icc a b) :=
    (hq₁.sub hq₂).norm.congr (Eventually.of_forall fun s ↦ Real.norm_eq_abs (q₁ s - q₂ s))
  have hrem_dom : IntegrableOn (fun s ↦ |lam₁ - lam₂| + |q₁ s - q₂ s|) (Icc a b) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hq_diff_abs
  have hrem_iv : IntervalIntegrable (fun s ↦ |lam₁ - lam₂| + |q₁ s - q₂ s|) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hrem_dom
  have hdiff_dom : IntegrableOn
      (fun s ↦ |slPruferField q₁ lam₁ s (θ₂ s) - slPruferField q₂ lam₂ s (θ₂ s)|) (Icc a b) :=
    ((hf₁.integrableOn_comp hθ₂_cont).sub (hf₂.integrableOn_comp hθ₂_cont)).norm.congr
      (Eventually.of_forall fun s ↦ Real.norm_eq_abs _)
  have hdiff_iv : IntervalIntegrable
      (fun s ↦ |slPruferField q₁ lam₁ s (θ₂ s) - slPruferField q₂ lam₂ s (θ₂ s)|) volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      (hdiff_dom.mono_set (Icc_subset_Icc_right hx.2))
  have hpt : ∀ s, |slPruferField q₁ lam₁ s (θ₂ s) - slPruferField q₂ lam₂ s (θ₂ s)| ≤
      |lam₁ - lam₂| + |q₁ s - q₂ s| := fun s ↦ by
    have hrew : slPruferField q₁ lam₁ s (θ₂ s) - slPruferField q₂ lam₂ s (θ₂ s) =
        ((lam₁ - lam₂) - (q₁ s - q₂ s)) * Real.sin (θ₂ s) ^ 2 := by
      dsimp only [slPruferField]; ring
    rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin (θ₂ s)))]
    exact ((mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (abs_nonneg _)).trans_eq
      (mul_one _)).trans (abs_sub _ _)
  have hint_rem : (∫ s in a..x, |slPruferField q₁ lam₁ s (θ₂ s) - slPruferField q₂ lam₂ s (θ₂ s)|) ≤
      (b - a) * |lam₁ - lam₂| + ∫ t in Icc a b, |q₁ t - q₂ t| := by
    have h1 := intervalIntegral.integral_mono_on hx.1 hdiff_iv
      (hrem_iv.mono_set (uIcc_of_le hx.1 ▸ uIcc_of_le hab ▸ Icc_subset_Icc_right hx.2))
      fun s _ ↦ hpt s
    have h2 := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun s ↦ by positivity) hrem_iv
    have h3 : (∫ s in a..b, (|lam₁ - lam₂| + |q₁ s - q₂ s|)) =
        (b - a) * |lam₁ - lam₂| + ∫ t in Icc a b, |q₁ t - q₂ t| := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hq_diff_abs),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a),
        intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact (h1.trans h2).trans_eq h3
  have hint_k : (∫ s in a..x, (1 + |lam₁ - q₁ s|)) ≤ ∫ t in Icc a b, (1 + |lam₁ - q₁ t|) := by
    have hk_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf₁.integrableOn_bound
    exact (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun s ↦ by positivity) hk_iv).trans_eq
      (by rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc])
  have hnn : 0 ≤ ∫ s in a..x, |slPruferField q₁ lam₁ s (θ₂ s) - slPruferField q₂ lam₂ s (θ₂ s)| :=
    intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ abs_nonneg _
  exact hgr.trans (mul_le_mul hint_rem (Real.exp_le_exp.mpr hint_k) (Real.exp_nonneg _)
    (hnn.trans hint_rem))

/-- **Continuity of `ODE.slPruferPhase` in the spectral parameter `lam`** on `Icc a b`. -/
theorem continuous_slPruferPhase {q : ℝ → ℝ} {a b x : ℝ}
    (hq : IntegrableOn q (Icc a b)) (hx : x ∈ Icc a b) :
    Continuous (fun lam ↦ slPruferPhase q lam a b x) := by
  have hab : a ≤ b := hx.1.trans hx.2
  rw [continuous_iff_continuousAt]
  intro lam₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let E : ℝ := Real.exp (∫ t in Icc a b, (1 + |lam₀ - q t|))
  let L : ℝ := (b - a) * E + 1
  have hL_pos : 0 < L := by
    have hnn : 0 ≤ (b - a) * E := mul_nonneg (sub_nonneg.mpr hab) (Real.exp_nonneg _)
    dsimp [L]; positivity
  refine ⟨ε / L, div_pos hε hL_pos, fun {lam} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hbnd := abs_slPruferPhase_sub_le (lam₁ := lam₀) (lam₂ := lam) hq hq hx
  simp only [sub_self, abs_zero, integral_zero, add_zero] at hbnd
  rw [abs_sub_comm, abs_sub_comm lam₀ lam] at hbnd
  have hle1 : (b - a) * |lam - lam₀| * E ≤ L * |lam - lam₀| := by
    dsimp [L]; nlinarith [abs_nonneg (lam - lam₀)]
  have hlt : L * |lam - lam₀| < ε := by
    simpa only [mul_div_cancel₀ ε hL_pos.ne'] using mul_lt_mul_of_pos_left hdist hL_pos
  exact (hbnd.trans hle1).trans_lt hlt

/-- Carathéodory Prüfer amplitude `r` on `[a, b]` associated with `ODE.slPruferPhase`, given by
`r(x) = exp (∫ t in a..x, (1 - (lam - q t)) * sin(θ t) * cos(θ t))`. -/
@[expose] noncomputable def slPruferAmp (q : ℝ → ℝ) (lam a b x : ℝ) : ℝ :=
  Real.exp (∫ t in a..x,
    (1 - (lam - q t)) * Real.sin (slPruferPhase q lam a b t) *
      Real.cos (slPruferPhase q lam a b t))

/-- Function-level unfolding of `ODE.slPruferAmp`. -/
theorem slPruferAmp_def (q : ℝ → ℝ) (lam a b : ℝ) :
    slPruferAmp q lam a b = fun x ↦ Real.exp (∫ t in a..x,
      (1 - (lam - q t)) * Real.sin (slPruferPhase q lam a b t) *
        Real.cos (slPruferPhase q lam a b t)) := rfl

/-- Pointwise evaluation formula for `ODE.slPruferAmp`. -/
theorem slPruferAmp_apply (q : ℝ → ℝ) (lam a b x : ℝ) :
    slPruferAmp q lam a b x = Real.exp (∫ t in a..x,
      (1 - (lam - q t)) * Real.sin (slPruferPhase q lam a b t) *
        Real.cos (slPruferPhase q lam a b t)) := rfl

@[simp, grind =]
theorem slPruferAmp_initial (q : ℝ → ℝ) (lam a b : ℝ) : slPruferAmp q lam a b a = 1 := by
  simp [slPruferAmp_apply]

/-- Potential-spectral shift invariance of `ODE.slPruferAmp`. -/
@[simp] theorem slPruferAmp_add_const (q : ℝ → ℝ) (lam c a b : ℝ) :
    slPruferAmp (fun x ↦ q x + c) (lam + c) a b = slPruferAmp q lam a b := by
  ext x; simp [slPruferAmp_apply, add_sub_add_right_eq_sub]

/-- Strict positivity `0 < slPruferAmp q lam a b x` for all `x : ℝ`. -/
theorem slPruferAmp_pos (q : ℝ → ℝ) (lam a b x : ℝ) : 0 < slPruferAmp q lam a b x :=
  Real.exp_pos _

/-- Nonvanishing `slPruferAmp q lam a b x ≠ 0` for all `x : ℝ`. -/
theorem slPruferAmp_ne_zero (q : ℝ → ℝ) (lam a b x : ℝ) : slPruferAmp q lam a b x ≠ 0 :=
  (slPruferAmp_pos q lam a b x).ne'

private lemma isCaratheodorySLSolOn_pruferPolar {q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (lam : ℝ) :
    IsCaratheodorySLSolOn q lam a b
      (fun x ↦ slPruferAmp q lam a b x * Real.sin (slPruferPhase q lam a b x))
      (fun x ↦ slPruferAmp q lam a b x * Real.cos (slPruferPhase q lam a b x)) := by
  let θ := slPruferPhase q lam a b
  let r := slPruferAmp q lam a b
  let g : ℝ → ℝ := fun t ↦ (1 - (lam - q t)) * (Real.sin (θ t) * Real.cos (θ t))
  have hθ_ac := absolutelyContinuousOnInterval_slPruferPhase hab hq lam
  have hθ_cont := continuousOn_slPruferPhase hab hq lam
  have hg_int : IntegrableOn g (Icc a b) :=
    integrableOn_mul_continuousOn_Icc'
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub hq))
      ((Real.continuous_sin.comp_continuousOn hθ_cont).mul
        (Real.continuous_cos.comp_continuousOn hθ_cont))
  have hg_iv : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg_int
  let K : ℝ → ℝ := fun x ↦ ∫ t in a..x, g t
  have hr_eq : r = fun x ↦ Real.exp (K x) := by
    ext x; simp only [r, slPruferAmp_apply, K, g]; congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [θ]; ring
  have hr_ac : AbsolutelyContinuousOnInterval r a b := by
    rw [hr_eq]
    exact (hg_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  let u : ℝ → ℝ := fun x ↦ r x * Real.sin (θ x)
  let v : ℝ → ℝ := fun x ↦ r x * Real.cos (θ x)
  have hu_ac : AbsolutelyContinuousOnInterval u a b :=
    hr_ac.mul (hθ_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_sin.contDiffAt)
  have hv_ac : AbsolutelyContinuousOnInterval v a b :=
    hr_ac.mul (hθ_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_cos.contDiffAt)
  have hu_cont : ContinuousOn u (Icc a b) := uIcc_of_le hab ▸ hu_ac.continuousOn
  have hv_cont : ContinuousOn v (Icc a b) := uIcc_of_le hab ▸ hv_ac.continuousOn
  have hae_θ := (ae_restrict_iff' measurableSet_Icc).mp (ae_hasDerivAt_slPruferPhase hab hq lam)
  have hae_K := hg_iv.ae_hasDerivAt_integral
  have hae_uv : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt u (v t) t ∧ HasDerivAt v ((q t - lam) * u t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae_θ, hae_K] with t hθt hKt ht
    have hdθ : HasDerivAt θ (Real.cos (θ t) ^ 2 + (lam - q t) * Real.sin (θ t) ^ 2) t := hθt ht
    have hdK := hKt (uIcc_of_le hab ▸ ht) a left_mem_uIcc
    have hdr : HasDerivAt r (Real.exp (K t) * g t) t := by rw [hr_eq]; exact hdK.exp
    have hrt : Real.exp (K t) = r t := congrFun hr_eq.symm t
    have htrig : Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ t)
    refine ⟨(hdr.mul hdθ.sin).congr_deriv ?_, (hdr.mul hdθ.cos).congr_deriv ?_⟩
    · dsimp only [v, g, Function.comp_apply]
      rw [hrt]; linear_combination r t * Real.cos (θ t) * htrig
    · dsimp only [u, g, Function.comp_apply]
      rw [hrt]; linear_combination (q t - lam) * r t * Real.sin (θ t) * htrig
  rw [isCaratheodorySLSolOn_iff]
  exact ⟨hab, hq, hu_cont, hv_cont,
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      hv_cont.integrableOn_Icc).mp ⟨hu_ac, hae_uv.mono fun _ h ↦ h.1⟩,
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      (integrableOn_mul_continuousOn_Icc'
        (hq.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))) hu_cont)).mp
      ⟨hv_ac, hae_uv.mono fun _ h ↦ h.2⟩⟩

/-- **Prüfer polar identity for `S`**: `S x = r x * sin (θ x)` for every `x ∈ Icc a b`. -/
theorem slFundamentalS_eq_mul_sin_slPruferPhase {q : ℝ → ℝ} {lam a b x : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (hx : x ∈ Icc a b) :
    slFundamentalS q lam a b x =
      slPruferAmp q lam a b x * Real.sin (slPruferPhase q lam a b x) :=
  (eqOn_of_isCaratheodorySLSolOn
    (isCaratheodorySLSolOn_slFundamentalS hab hq lam)
    (isCaratheodorySLSolOn_pruferPolar hab hq lam)
    (left_mem_Icc.mpr hab) (by simp) (by simp)).1 hx

/-- **Prüfer polar identity for `S'`**: `S' x = r x * cos (θ x)` for every `x ∈ Icc a b`. -/
theorem slFundamentalSDeriv_eq_mul_cos_slPruferPhase {q : ℝ → ℝ} {lam a b x : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (hx : x ∈ Icc a b) :
    slFundamentalSDeriv q lam a b x =
      slPruferAmp q lam a b x * Real.cos (slPruferPhase q lam a b x) :=
  (eqOn_of_isCaratheodorySLSolOn
    (isCaratheodorySLSolOn_slFundamentalS hab hq lam)
    (isCaratheodorySLSolOn_pruferPolar hab hq lam)
    (left_mem_Icc.mpr hab) (by simp) (by simp)).2 hx

/-- Restriction invariance of `ODE.slPruferPhase` and `ODE.slPruferAmp` in the right endpoint. -/
theorem slPruferPhase_and_amp_eq_of_le {q : ℝ → ℝ} {lam a b₁ b₂ : ℝ}
    (hab₁ : a ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hq : IntegrableOn q (Icc a b₂)) :
    EqOn (slPruferPhase q lam a b₁) (slPruferPhase q lam a b₂) (Icc a b₁) ∧
      EqOn (slPruferAmp q lam a b₁) (slPruferAmp q lam a b₂) (Icc a b₁) := by
  have hθ_eq : EqOn (slPruferPhase q lam a b₂) (slPruferPhase q lam a b₁) (Icc a b₁) :=
    eqOn_slPruferPhase_of_eq_intervalIntegral hab₁ (hq.mono_set (Icc_subset_Icc_right hb₁₂))
      ((continuousOn_slPruferPhase (hab₁.trans hb₁₂) hq lam).mono (Icc_subset_Icc_right hb₁₂))
      fun t ht ↦ slPruferPhase_eq_intervalIntegral (hab₁.trans hb₁₂) hq
        (Icc_subset_Icc_right hb₁₂ ht)
  refine ⟨hθ_eq.symm, fun x hx ↦ ?_⟩
  simp only [slPruferAmp_apply]; congr 1
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [hθ_eq ⟨(uIcc_of_le hx.1 ▸ ht).1, (uIcc_of_le hx.1 ▸ ht).2.trans hx.2⟩]

/-- **Pointwise zero transversality for arbitrary `q ∈ L¹([a, b])`**: whenever `x₀ ∈ Icc a b` and
`k : ℤ` satisfy `slPruferPhase q lam a b x₀ = k * π`, `slPruferPhase q lam a b` has directional
derivative `1` within `Icc a b` at `x₀`. -/
theorem hasDerivWithinAt_slPruferPhase_of_eq_int_mul_pi {q : ℝ → ℝ} {lam a b x₀ : ℝ} {k : ℤ}
    (hq : IntegrableOn q (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (hθ₀ : slPruferPhase q lam a b x₀ = (k : ℝ) * Real.pi) :
    HasDerivWithinAt (slPruferPhase q lam a b) 1 (Icc a b) x₀ := by
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  let S := slFundamentalS q lam a b
  let S' := slFundamentalSDeriv q lam a b
  let θ := slPruferPhase q lam a b
  let r := slPruferAmp q lam a b
  have hS_sol := isCaratheodorySLSolOn_slFundamentalS hab hq lam
  have hSx₀ : S x₀ = 0 := by
    rw [show S x₀ = slFundamentalS q lam a b x₀ from rfl,
      slFundamentalS_eq_mul_sin_slPruferPhase hab hq hx₀, hθ₀, Real.sin_int_mul_pi, mul_zero]
  have hsign_ne : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero k (by norm_num)
  have hS'x₀_ne : S' x₀ ≠ 0 := by
    rw [show S' x₀ = slFundamentalSDeriv q lam a b x₀ from rfl,
      slFundamentalSDeriv_eq_mul_cos_slPruferPhase hab hq hx₀, hθ₀, Real.cos_int_mul_pi]
    exact mul_ne_zero (slPruferAmp_ne_zero q lam a b x₀) hsign_ne
  have hquot_deriv : HasDerivWithinAt (fun x ↦ S x / S' x) 1 (Icc a b) x₀ := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdiv := (hasDerivWithinAt_iff_tendsto_slope.mp (hS_sol.hasDerivWithinAt_left hx₀)).div
      (((hS_sol.continuousOn_right x₀ hx₀).mono sdiff_subset).tendsto) hS'x₀_ne
    rw [div_self hS'x₀_ne] at hdiv
    refine hdiv.congr fun x ↦ ?_
    simp only [Pi.div_apply, slope_def_field, div_div]
    change (S x - S x₀) / ((x - x₀) * S' x) = (S x / S' x - S x₀ / S' x₀) / (x - x₀)
    rw [hSx₀, sub_zero, zero_div, sub_zero, div_div, mul_comm (x - x₀) (S' x)]
  have hcomp : HasDerivWithinAt (fun x ↦ (k : ℝ) * Real.pi + Real.arctan (S x / S' x)) 1
      (Icc a b) x₀ := by
    have harctan : HasDerivAt Real.arctan 1 (S x₀ / S' x₀) := by
      simpa only [hSx₀, zero_div, zero_pow two_ne_zero, add_zero, div_one] using
        Real.hasDerivAt_arctan (S x₀ / S' x₀)
    exact ((harctan.comp_hasDerivWithinAt x₀ hquot_deriv).const_add
      ((k : ℝ) * Real.pi)).congr_deriv (mul_one 1)
  have hθ_cont : ContinuousWithinAt θ (Icc a b) x₀ :=
    continuousOn_slPruferPhase hab hq lam x₀ hx₀
  have hnear : ∀ᶠ x in 𝓝[Icc a b] x₀,
      x ∈ Icc a b ∧ θ x - (k : ℝ) * Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hmem_ioo : Ioo ((k : ℝ) * Real.pi - Real.pi / 2) ((k : ℝ) * Real.pi + Real.pi / 2) ∈
        𝓝 (θ x₀) := by
      change Ioo ((k : ℝ) * Real.pi - Real.pi / 2) ((k : ℝ) * Real.pi + Real.pi / 2) ∈
        𝓝 (slPruferPhase q lam a b x₀)
      rw [hθ₀]; exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    filter_upwards [eventually_mem_nhdsWithin, hθ_cont.eventually hmem_ioo] with x hx hθx
    exact ⟨hx, ⟨by linarith [hθx.1], by linarith [hθx.2]⟩⟩
  refine hcomp.congr_of_eventuallyEq (hnear.mono fun x ⟨hx, hδ⟩ ↦ ?_) (by simp [S, hSx₀, hθ₀])
  set δ := θ x - (k : ℝ) * Real.pi
  have hθ_split : θ x = δ + (k : ℝ) * Real.pi := by dsimp [δ]; ring
  have hcos_ne : Real.cos δ ≠ 0 := (Real.cos_pos_of_mem_Ioo hδ).ne'
  have hr_ne : r x ≠ 0 := slPruferAmp_ne_zero q lam a b x
  have htan : S x / S' x = Real.tan δ := by
    change slFundamentalS q lam a b x / slFundamentalSDeriv q lam a b x = Real.tan δ
    rw [slFundamentalS_eq_mul_sin_slPruferPhase hab hq hx,
      slFundamentalSDeriv_eq_mul_cos_slPruferPhase hab hq hx]
    change (r x * Real.sin (θ x)) / (r x * Real.cos (θ x)) = Real.tan δ
    rw [hθ_split, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi, Real.tan_eq_sin_div_cos]
    field_simp [hr_ne, hsign_ne, hcos_ne]
  dsimp only; rw [htan, Real.arctan_tan hδ.1 hδ.2]; dsimp [δ]; ring

/-- **Pointwise zero transversality whenever `sin(θ x₀) = 0`** on `Icc a b`. -/
theorem hasDerivWithinAt_slPruferPhase_of_sin_eq_zero {q : ℝ → ℝ} {lam a b x₀ : ℝ}
    (hq : IntegrableOn q (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (hsin : Real.sin (slPruferPhase q lam a b x₀) = 0) :
    HasDerivWithinAt (slPruferPhase q lam a b) 1 (Icc a b) x₀ := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  exact hasDerivWithinAt_slPruferPhase_of_eq_int_mul_pi hq hx₀ hk.symm

/-- **Strict upward crossing to the right of any `k * π` crossing (`k : ℤ`)**. -/
theorem slPruferPhase_gt_of_eq_int_mul_pi {q : ℝ → ℝ} {lam a b x₀ x : ℝ} {k : ℤ}
    (hq : IntegrableOn q (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (hθ₀ : slPruferPhase q lam a b x₀ = (k : ℝ) * Real.pi) (hx : x ∈ Ioc x₀ b) :
    (k : ℝ) * Real.pi < slPruferPhase q lam a b x := by
  by_contra! hle
  have hab : a ≤ b := hx₀.1.trans (hx.1.le.trans hx.2)
  let θ := slPruferPhase q lam a b
  have hθ_cont := continuousOn_slPruferPhase hab hq lam
  have hd₀ := hasDerivWithinAt_slPruferPhase_of_eq_int_mul_pi hq hx₀ hθ₀
  have : (𝓝[Ioo x₀ x] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
    rw [closure_Ioo hx.1.ne]; exact left_mem_Icc.mpr hx.1.le
  have hslope₀ : Tendsto (slope θ x₀) (𝓝[Ioo x₀ x] x₀) (𝓝 1) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd₀).mono_left
      (nhdsWithin_mono x₀ fun s hs ↦ ⟨⟨hx₀.1.trans hs.1.le, hs.2.le.trans hx.2⟩, hs.1.ne'⟩)
  obtain ⟨x₂, hx₂_mem, hx₂_slope⟩ :=
    ((eventually_mem_nhdsWithin (a := x₀) (s := Ioo x₀ x)).and
      (hslope₀.eventually (Ioi_mem_nhds zero_lt_one))).exists
  have hθ_x₂ : (k : ℝ) * Real.pi < θ x₂ := by
    rw [slope_def_field, show θ x₀ = (k : ℝ) * Real.pi from hθ₀] at hx₂_slope
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hx₂_mem.1)).mp hx₂_slope)
  let S_bad : Set ℝ := Icc x₂ x ∩ θ ⁻¹' Iic ((k : ℝ) * Real.pi)
  have hsub₂ : Icc x₂ x ⊆ Icc a b := Icc_subset_Icc (hx₀.1.trans hx₂_mem.1.le) hx.2
  have hclosed : IsClosed S_bad :=
    (hθ_cont.mono hsub₂).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbdd_bad : BddBelow S_bad := ⟨x₂, fun s hs ↦ hs.1.1⟩
  let xs : ℝ := sInf S_bad
  have hxs_mem : xs ∈ S_bad := hclosed.csInf_mem ⟨x, ⟨hx₂_mem.2.le, le_rfl⟩, hle⟩ hbdd_bad
  have hx₂_lt_xs : x₂ < xs := hxs_mem.1.1.lt_of_ne fun heq ↦ by
    linarith [show θ x₂ ≤ (k : ℝ) * Real.pi from heq ▸ hxs_mem.2]
  have hxs_ab : xs ∈ Icc a b := hsub₂ hxs_mem.1
  have hgt_left : ∀ s ∈ Ioo x₂ xs, (k : ℝ) * Real.pi < θ s := fun s hs ↦ by
    by_contra! hs_le
    exact hs.2.not_ge (csInf_le hbdd_bad ⟨⟨hs.1.le, hs.2.le.trans hxs_mem.1.2⟩, hs_le⟩)
  have : (𝓝[Ioo x₂ xs] xs).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
    rw [closure_Ioo hx₂_lt_xs.ne]; exact right_mem_Icc.mpr hx₂_lt_xs.le
  have hsub_xs : Ioo x₂ xs ⊆ Icc a b := fun s hs ↦ hsub₂ ⟨hs.1.le, hs.2.le.trans hxs_mem.1.2⟩
  have hθ_xs : θ xs = (k : ℝ) * Real.pi := le_antisymm hxs_mem.2
    (ge_of_tendsto (((hθ_cont xs hxs_ab).mono hsub_xs).tendsto)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt_left s hs).le))
  have hd_xs := hasDerivWithinAt_slPruferPhase_of_eq_int_mul_pi hq hxs_ab hθ_xs
  have hslope_xs : Tendsto (slope θ xs) (𝓝[Ioo x₂ xs] xs) (𝓝 1) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd_xs).mono_left
      (nhdsWithin_mono xs fun s hs ↦ ⟨hsub_xs hs, hs.2.ne⟩)
  have h1_le_0 : (1 : ℝ) ≤ 0 := le_of_tendsto hslope_xs
    (eventually_nhdsWithin_of_forall fun s hs ↦ by
      rw [slope_def_field, hθ_xs]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hgt_left s hs).le)
        (sub_nonpos.mpr hs.2.le))
  linarith

/-- **Strict separation to the left of any `k * π` crossing (`k : ℤ`)**. -/
theorem slPruferPhase_lt_of_eq_int_mul_pi {q : ℝ → ℝ} {lam a b x₀ x : ℝ} {k : ℤ}
    (hq : IntegrableOn q (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (hθ₀ : slPruferPhase q lam a b x₀ = (k : ℝ) * Real.pi) (hx : x ∈ Ico a x₀) :
    slPruferPhase q lam a b x < (k : ℝ) * Real.pi := by
  by_contra! hge
  rcases hge.eq_or_lt with heq | hlt
  · linarith [slPruferPhase_gt_of_eq_int_mul_pi hq ⟨hx.1, hx.2.le.trans hx₀.2⟩ heq.symm
      ⟨hx.2, hx₀.2⟩]
  · have hab : a ≤ b := hx₀.1.trans hx₀.2
    let θ := slPruferPhase q lam a b
    have hθ_cont := continuousOn_slPruferPhase hab hq lam
    have hd₀ := hasDerivWithinAt_slPruferPhase_of_eq_int_mul_pi hq hx₀ hθ₀
    have : (𝓝[Ioo x x₀] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
      rw [closure_Ioo hx.2.ne]; exact right_mem_Icc.mpr hx.2.le
    have hslope₀ : Tendsto (slope θ x₀) (𝓝[Ioo x x₀] x₀) (𝓝 1) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hd₀).mono_left
        (nhdsWithin_mono x₀ fun s hs ↦ ⟨⟨hx.1.trans hs.1.le, hs.2.le.trans hx₀.2⟩, hs.2.ne⟩)
    obtain ⟨x₂, hx₂_mem, hx₂_slope⟩ :=
      ((eventually_mem_nhdsWithin (a := x₀) (s := Ioo x x₀)).and
        (hslope₀.eventually (Ioi_mem_nhds zero_lt_one))).exists
    have hθ_x₂ : θ x₂ < (k : ℝ) * Real.pi := by
      by_contra! hnn
      have hnonpos : slope θ x₀ x₂ ≤ 0 := by
        rw [slope_def_field, show θ x₀ = (k : ℝ) * Real.pi from hθ₀]
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hnn) (sub_nonpos.mpr hx₂_mem.2.le)
      linarith [hx₂_slope]
    have hsub_iv : Icc x x₂ ⊆ Icc a b := Icc_subset_Icc hx.1 (hx₂_mem.2.le.trans hx₀.2)
    obtain ⟨c, hc_mem, hθc⟩ := intermediate_value_Icc' hx₂_mem.1.le (hθ_cont.mono hsub_iv)
      ⟨hθ_x₂.le, hlt.le⟩
    linarith [slPruferPhase_gt_of_eq_int_mul_pi hq (hsub_iv hc_mem) hθc
      ⟨hc_mem.2.trans_lt hx₂_mem.2, hx₀.2⟩]

/-- **Strict positivity of the Prüfer phase on `(a, b]`**. -/
theorem slPruferPhase_pos_of_mem_Ioc {q : ℝ → ℝ} {lam a b x : ℝ}
    (hq : IntegrableOn q (Icc a b)) (hx : x ∈ Ioc a b) :
    0 < slPruferPhase q lam a b x := by
  simpa using slPruferPhase_gt_of_eq_int_mul_pi (k := 0) hq
    (left_mem_Icc.mpr (hx.1.le.trans hx.2)) (by simp) hx

/-- Nonnegativity of `ODE.slPruferPhase` throughout `Icc a b`. -/
theorem slPruferPhase_nonneg {q : ℝ → ℝ} {lam a b x : ℝ}
    (hq : IntegrableOn q (Icc a b)) (hx : x ∈ Icc a b) :
    0 ≤ slPruferPhase q lam a b x := by
  rcases hx.1.eq_or_lt with rfl | hlt
  · simp
  · exact (slPruferPhase_pos_of_mem_Ioc hq ⟨hlt, hx.2⟩).le

/-- Specialization of `ODE.slPruferPhase_gt_of_eq_int_mul_pi` to `k : ℕ`. -/
theorem slPruferPhase_gt_of_eq_nat_mul_pi {q : ℝ → ℝ} {lam a b x₀ x : ℝ} {k : ℕ}
    (hq : IntegrableOn q (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (hθ₀ : slPruferPhase q lam a b x₀ = (k : ℝ) * Real.pi) (hx : x ∈ Ioc x₀ b) :
    (k : ℝ) * Real.pi < slPruferPhase q lam a b x := by
  simpa using slPruferPhase_gt_of_eq_int_mul_pi (k := (k : ℤ)) hq hx₀ (by simpa using hθ₀) hx

/-- Specialization of `ODE.slPruferPhase_lt_of_eq_int_mul_pi` to `k : ℕ`. -/
theorem slPruferPhase_lt_of_eq_nat_mul_pi {q : ℝ → ℝ} {lam a b x₀ x : ℝ} {k : ℕ}
    (hq : IntegrableOn q (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (hθ₀ : slPruferPhase q lam a b x₀ = (k : ℝ) * Real.pi) (hx : x ∈ Ico a x₀) :
    slPruferPhase q lam a b x < (k : ℝ) * Real.pi := by
  simpa using slPruferPhase_lt_of_eq_int_mul_pi (k := (k : ℤ)) hq hx₀ (by simpa using hθ₀) hx

/-- **Unique interior crossing characterization**: for `a < b`, `IntegrableOn q (Icc a b)`, and
`1 ≤ k`, `(∃! x ∈ Ioo a b, θ x = k * π) ↔ k * π < θ b`. -/
theorem existsUnique_mem_Ioo_slPruferPhase_eq_nat_mul_pi_iff {q : ℝ → ℝ} {lam a b : ℝ} {k : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hk : 1 ≤ k) :
    (∃! x ∈ Ioo a b, slPruferPhase q lam a b x = (k : ℝ) * Real.pi) ↔
      (k : ℝ) * Real.pi < slPruferPhase q lam a b b := by
  refine ⟨fun ⟨x₀, ⟨hx₀, hθ₀⟩, _⟩ ↦
    slPruferPhase_gt_of_eq_nat_mul_pi hq (Ioo_subset_Icc_self hx₀) hθ₀ ⟨hx₀.2, le_rfl⟩,
    fun hlt_b ↦ ?_⟩
  have hk_pos : 0 < (k : ℝ) * Real.pi :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) Real.pi_pos
  obtain ⟨x₀, hx₀, hθ₀⟩ := intermediate_value_Ioo hab.le
    (continuousOn_slPruferPhase hab.le hq lam)
    ⟨by simpa only [slPruferPhase_initial] using hk_pos, hlt_b⟩
  refine ⟨x₀, ⟨hx₀, hθ₀⟩, fun x₁ ⟨hx₁, hθ₁⟩ ↦ ?_⟩
  rcases lt_trichotomy x₁ x₀ with hlt | rfl | hgt
  · linarith [slPruferPhase_lt_of_eq_nat_mul_pi hq (Ioo_subset_Icc_self hx₀) hθ₀ ⟨hx₁.1.le, hlt⟩]
  · rfl
  · linarith [slPruferPhase_gt_of_eq_nat_mul_pi hq (Ioo_subset_Icc_self hx₀) hθ₀ ⟨hgt, hx₁.2.le⟩]

/-- **Zero characterization of `S` on `(a, b]`**. -/
theorem slFundamentalS_eq_zero_iff_exists_nat_mul_pi {q : ℝ → ℝ} {lam a b x : ℝ}
    (hq : IntegrableOn q (Icc a b)) (hx : x ∈ Ioc a b) :
    slFundamentalS q lam a b x = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ slPruferPhase q lam a b x = (k : ℝ) * Real.pi := by
  have hab : a ≤ b := hx.1.le.trans hx.2
  rw [slFundamentalS_eq_mul_sin_slPruferPhase hab hq (Ioc_subset_Icc_self hx),
    mul_eq_zero_iff_left (slPruferAmp_ne_zero q lam a b x), Real.sin_eq_zero_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨k, by simpa using hk.symm⟩⟩
  have hθ_pos : 0 < slPruferPhase q lam a b x := slPruferPhase_pos_of_mem_Ioc hq hx
  have hm_pos : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_left (hm.symm ▸ hθ_pos) Real.pi_pos.le
  have hm_ge1 : 1 ≤ m := Int.add_one_le_iff.mpr (Int.cast_pos.mp hm_pos)
  refine ⟨m.toNat, by omega, ?_⟩
  rw [← hm]; congr 1
  exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ m)).symm

/-- **Interior nodal zero-set identity for `ODE.slFundamentalS`**. -/
theorem setOf_mem_Ioo_slFundamentalS_eq_zero {q : ℝ → ℝ} {lam a b : ℝ}
    (hq : IntegrableOn q (Icc a b)) :
    {x ∈ Ioo a b | slFundamentalS q lam a b x = 0} =
      {x ∈ Ioo a b | ∃ k : ℕ, 1 ≤ k ∧ slPruferPhase q lam a b x = (k : ℝ) * Real.pi} := by
  ext x; exact and_congr_right fun hx ↦
    slFundamentalS_eq_zero_iff_exists_nat_mul_pi hq (Ioo_subset_Ioc_self hx)

/-- **Finiteness of the interior zero set of `ODE.slFundamentalS`** for every `lam : ℝ` and
`q ∈ L¹([a, b])`. -/
theorem finite_setOf_mem_Ioo_slFundamentalS_eq_zero {q : ℝ → ℝ} {lam a b : ℝ}
    (hq : IntegrableOn q (Icc a b)) :
    {x ∈ Ioo a b | slFundamentalS q lam a b x = 0}.Finite := by
  rcases lt_or_ge a b with hab | hba
  · let θ := slPruferPhase q lam a b
    refine (finite_Iic ⌊θ b / Real.pi⌋₊).of_injOn (f := fun x ↦ ⌊θ x / Real.pi⌋₊) (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ hfl ↦ ?_)
    · obtain ⟨k, _, hθx⟩ :=
        (slFundamentalS_eq_zero_iff_exists_nat_mul_pi hq (Ioo_subset_Ioc_self hx.1)).mp hx.2
      have hlt_b : θ x < θ b := by
        change slPruferPhase q lam a b x < slPruferPhase q lam a b b
        rw [hθx]
        exact slPruferPhase_gt_of_eq_nat_mul_pi hq (Ioo_subset_Icc_self hx.1) hθx ⟨hx.1.2, le_rfl⟩
      exact Nat.floor_mono (div_le_div_of_nonneg_right hlt_b.le Real.pi_pos.le)
    · obtain ⟨k₁, hk₁, hθ₁⟩ :=
        (slFundamentalS_eq_zero_iff_exists_nat_mul_pi hq (Ioo_subset_Ioc_self hx₁.1)).mp hx₁.2
      obtain ⟨k₂, _, hθ₂⟩ :=
        (slFundamentalS_eq_zero_iff_exists_nat_mul_pi hq (Ioo_subset_Ioc_self hx₂.1)).mp hx₂.2
      have hf₁ : ⌊θ x₁ / Real.pi⌋₊ = k₁ := by
        change ⌊slPruferPhase q lam a b x₁ / Real.pi⌋₊ = k₁
        rw [hθ₁, mul_div_cancel_right₀ _ Real.pi_pos.ne', Nat.floor_natCast]
      have hf₂ : ⌊θ x₂ / Real.pi⌋₊ = k₂ := by
        change ⌊slPruferPhase q lam a b x₂ / Real.pi⌋₊ = k₂
        rw [hθ₂, mul_div_cancel_right₀ _ Real.pi_pos.ne', Nat.floor_natCast]
      have hk_eq : k₁ = k₂ := hf₁.symm.trans (hfl.trans hf₂)
      have hexu := (existsUnique_mem_Ioo_slPruferPhase_eq_nat_mul_pi_iff hab hq hk₁).mpr
        (slPruferPhase_gt_of_eq_nat_mul_pi hq (Ioo_subset_Icc_self hx₁.1) hθ₁ ⟨hx₁.1.2, le_rfl⟩)
      exact hexu.unique ⟨hx₁.1, hθ₁⟩ ⟨hx₂.1, hk_eq ▸ hθ₂⟩
  · have hemp : {x ∈ Ioo a b | slFundamentalS q lam a b x = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by linarith [hx.1.1, hx.1.2, hba]
    exact hemp ▸ finite_empty

/-- **Exact interior nodal count of `ODE.slFundamentalS` when `θ(b) = m * π` (`1 ≤ m`)**:
`{x ∈ Ioo a b | slFundamentalS q lam a b x = 0}.ncard = m - 1`. -/
theorem ncard_setOf_mem_Ioo_slFundamentalS_eq_zero {q : ℝ → ℝ} {lam a b : ℝ} {m : ℕ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) (hm : 1 ≤ m)
    (hθb : slPruferPhase q lam a b b = (m : ℝ) * Real.pi) :
    {x ∈ Ioo a b | slFundamentalS q lam a b x = 0}.ncard = m - 1 := by
  have hex : ∀ (i : ℕ), i < m - 1 →
      ∃! x ∈ Ioo a b, slPruferPhase q lam a b x = ((i + 1 : ℕ) : ℝ) * Real.pi := fun i hi ↦
    (existsUnique_mem_Ioo_slPruferPhase_eq_nat_mul_pi_iff hab hq (Nat.succ_pos i)).mpr <| by
      rw [hθb]; exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : i + 1 < m)) Real.pi_pos
  let f (i : ℕ) (hi : i < m - 1) : ℝ := (hex i hi).choose
  refine Set.ncard_eq_of_bijective f (fun x hx ↦ ?_) (fun i hi ↦ ?_) (fun i j hi hj heq ↦ ?_)
  · obtain ⟨k, hk, hθx⟩ :=
      (slFundamentalS_eq_zero_iff_exists_nat_mul_pi hq (Ioo_subset_Ioc_self hx.1)).mp hx.2
    have hlt : (k : ℝ) * Real.pi < (m : ℝ) * Real.pi := hθb ▸
      slPruferPhase_gt_of_eq_nat_mul_pi hq (Ioo_subset_Icc_self hx.1) hθx ⟨hx.1.2, le_rfl⟩
    have hkm : k < m := by exact_mod_cast lt_of_mul_lt_mul_right hlt Real.pi_pos.le
    have hi : k - 1 < m - 1 := by omega
    have hk_eq : k - 1 + 1 = k := by omega
    refine ⟨k - 1, hi, ?_⟩
    exact ((hex (k - 1) hi).choose_spec.2 x ⟨hx.1, by simpa only [hk_eq] using hθx⟩).symm
  · obtain ⟨hmem, hθi⟩ := (hex i hi).choose_spec.1
    exact ⟨hmem, (slFundamentalS_eq_zero_iff_exists_nat_mul_pi hq (Ioo_subset_Ioc_self hmem)).mpr
      ⟨i + 1, Nat.succ_pos i, hθi⟩⟩
  · have hθi := (hex i hi).choose_spec.1.2
    have hθj := (hex j hj).choose_spec.1.2
    have hmul : ((i + 1 : ℕ) : ℝ) * Real.pi = ((j + 1 : ℕ) : ℝ) * Real.pi :=
      hθi.symm.trans ((congrArg (slPruferPhase q lam a b) heq).trans hθj)
    have hcast : (i + 1 : ℕ) = j + 1 := by
      exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne' hmul
    omega

end PruferTheory

/-! ### 2. Constant-Potential Closed Forms and `[Nontrivial]` Witnesses -/

section ClosedForms

private lemma isCaratheodorySLSolOn_zero_sin_cos {lam a b : ℝ} (hab : a ≤ b) (hlam : 0 < lam) :
    IsCaratheodorySLSolOn 0 lam a b
      (fun x ↦ Real.sin (Real.sqrt lam * (x - a)) / Real.sqrt lam)
      (fun x ↦ Real.cos (Real.sqrt lam * (x - a))) := by
  let ω := Real.sqrt lam
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hω_sq : ω ^ 2 = lam := Real.sq_sqrt hlam.le
  let u : ℝ → ℝ := fun x ↦ Real.sin (ω * (x - a)) / ω
  let v : ℝ → ℝ := fun x ↦ Real.cos (ω * (x - a))
  have hlin : ∀ t : ℝ, HasDerivAt (fun s ↦ ω * (s - a)) ω t := fun t ↦ by
    simpa only [sub_zero, mul_one] using ((hasDerivAt_id' t).sub_const a).const_mul ω
  have hdu : ∀ t : ℝ, HasDerivAt u (v t) t := fun t ↦
    ((hlin t).sin.div_const ω).congr_deriv (by dsimp [v]; field_simp [hω_ne])
  have hdv : ∀ t : ℝ, HasDerivAt v (((0 : ℝ) - lam) * u t) t := fun t ↦
    (hlin t).cos.congr_deriv (by dsimp [u]; rw [← hω_sq]; field_simp [hω_ne]; ring)
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hdu t).continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun t ↦ (hdv t).continuousAt
  rw [isCaratheodorySLSolOn_iff]
  refine ⟨hab, integrableOn_zero, hu_cont.continuousOn, hv_cont.continuousOn,
    fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdu t)
      (hv_cont.intervalIntegrable a x)
    dsimp only [u, v] at hftc ⊢; simp only [sub_self, mul_zero, Real.sin_zero, zero_div] at hftc ⊢
    linarith
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdv t)
      ((continuous_const.mul hu_cont).intervalIntegrable a x)
    dsimp only [u, v, Pi.zero_apply] at hftc ⊢
    simp only [sub_self, mul_zero, Real.cos_zero] at hftc ⊢; linarith

private lemma isCaratheodorySLSolOn_zero_cos_sin {lam a b : ℝ} (hab : a ≤ b) (hlam : 0 < lam) :
    IsCaratheodorySLSolOn 0 lam a b
      (fun x ↦ Real.cos (Real.sqrt lam * (x - a)))
      (fun x ↦ -Real.sqrt lam * Real.sin (Real.sqrt lam * (x - a))) := by
  let ω := Real.sqrt lam
  have hω_sq : ω ^ 2 = lam := Real.sq_sqrt hlam.le
  let u : ℝ → ℝ := fun x ↦ Real.cos (ω * (x - a))
  let v : ℝ → ℝ := fun x ↦ -ω * Real.sin (ω * (x - a))
  have hlin : ∀ t : ℝ, HasDerivAt (fun s ↦ ω * (s - a)) ω t := fun t ↦ by
    simpa only [sub_zero, mul_one] using ((hasDerivAt_id' t).sub_const a).const_mul ω
  have hdu : ∀ t : ℝ, HasDerivAt u (v t) t := fun t ↦
    (hlin t).cos.congr_deriv (by dsimp [v]; ring)
  have hdv : ∀ t : ℝ, HasDerivAt v (((0 : ℝ) - lam) * u t) t := fun t ↦
    ((hlin t).sin.const_mul (-ω)).congr_deriv (by dsimp [u]; rw [← hω_sq]; ring)
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hdu t).continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun t ↦ (hdv t).continuousAt
  rw [isCaratheodorySLSolOn_iff]
  refine ⟨hab, integrableOn_zero, hu_cont.continuousOn, hv_cont.continuousOn,
    fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdu t)
      (hv_cont.intervalIntegrable a x)
    dsimp only [u, v] at hftc ⊢; simp only [sub_self, mul_zero, Real.cos_zero] at hftc ⊢
    linarith
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdv t)
      ((continuous_const.mul hu_cont).intervalIntegrable a x)
    dsimp only [u, v, Pi.zero_apply] at hftc ⊢
    simp only [sub_self, mul_zero, Real.sin_zero] at hftc ⊢; linarith

/-- **Closed-form evaluation of `ODE.slFundamentalS` for `q = 0` and `lam > 0`**. -/
theorem slFundamentalS_zero_eq_sin_div_sqrt {lam a b x : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hx : x ∈ Icc a b) :
    slFundamentalS 0 lam a b x = Real.sin (Real.sqrt lam * (x - a)) / Real.sqrt lam :=
  (eqOn_of_isCaratheodorySLSolOn
    (isCaratheodorySLSolOn_slFundamentalS hab integrableOn_zero lam)
    (isCaratheodorySLSolOn_zero_sin_cos hab hlam)
    (left_mem_Icc.mpr hab) (by simp) (by simp)).1 hx

/-- **Closed-form evaluation of `ODE.slFundamentalSDeriv` for `q = 0` and `lam > 0`**. -/
theorem slFundamentalSDeriv_zero_eq_cos_sqrt {lam a b x : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hx : x ∈ Icc a b) :
    slFundamentalSDeriv 0 lam a b x = Real.cos (Real.sqrt lam * (x - a)) :=
  (eqOn_of_isCaratheodorySLSolOn
    (isCaratheodorySLSolOn_slFundamentalS hab integrableOn_zero lam)
    (isCaratheodorySLSolOn_zero_sin_cos hab hlam)
    (left_mem_Icc.mpr hab) (by simp) (by simp)).2 hx

/-- **Closed-form evaluation of `ODE.slFundamentalC` for `q = 0` and `lam > 0`**. -/
theorem slFundamentalC_zero_eq_cos_sqrt {lam a b x : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hx : x ∈ Icc a b) :
    slFundamentalC 0 lam a b x = Real.cos (Real.sqrt lam * (x - a)) :=
  (eqOn_of_isCaratheodorySLSolOn
    (isCaratheodorySLSolOn_slFundamentalC hab integrableOn_zero lam)
    (isCaratheodorySLSolOn_zero_cos_sin hab hlam)
    (left_mem_Icc.mpr hab) (by simp) (by simp)).1 hx

/-- **Closed-form evaluation of `ODE.slFundamentalCDeriv` for `q = 0` and `lam > 0`**. -/
theorem slFundamentalCDeriv_zero_eq_neg_sqrt_mul_sin {lam a b x : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hx : x ∈ Icc a b) :
    slFundamentalCDeriv 0 lam a b x = -Real.sqrt lam * Real.sin (Real.sqrt lam * (x - a)) :=
  (eqOn_of_isCaratheodorySLSolOn
    (isCaratheodorySLSolOn_slFundamentalC hab integrableOn_zero lam)
    (isCaratheodorySLSolOn_zero_cos_sin hab hlam)
    (left_mem_Icc.mpr hab) (by simp) (by simp)).2 hx

/-- **Closed-form evaluation of `ODE.slFundamentalS` for `q = c` and `lam = c + ω^2` (`ω > 0`)**. -/
theorem slFundamentalS_const_eq_sin_div {c ω a b x : ℝ}
    (hab : a ≤ b) (hω : 0 < ω) (hx : x ∈ Icc a b) :
    slFundamentalS (fun _ ↦ c) (c + ω ^ 2) a b x = Real.sin (ω * (x - a)) / ω := by
  have hshift : slFundamentalS (fun _ ↦ c) (c + ω ^ 2) a b = slFundamentalS 0 (ω ^ 2) a b := by
    simpa [add_comm c (ω ^ 2)] using slFundamentalS_add_const 0 (ω ^ 2) c a b
  rw [hshift, slFundamentalS_zero_eq_sin_div_sqrt hab (pow_pos hω 2) hx, Real.sqrt_sq hω.le]

/-- **Closed-form evaluation of `ODE.slFundamentalSDeriv` for `q = c` and `lam = c + ω^2`
(`ω > 0`)**. -/
theorem slFundamentalSDeriv_const_eq_cos {c ω a b x : ℝ}
    (hab : a ≤ b) (hω : 0 < ω) (hx : x ∈ Icc a b) :
    slFundamentalSDeriv (fun _ ↦ c) (c + ω ^ 2) a b x = Real.cos (ω * (x - a)) := by
  have hshift : slFundamentalSDeriv (fun _ ↦ c) (c + ω ^ 2) a b =
      slFundamentalSDeriv 0 (ω ^ 2) a b := by
    simpa [add_comm c (ω ^ 2)] using slFundamentalSDeriv_add_const 0 (ω ^ 2) c a b
  rw [hshift, slFundamentalSDeriv_zero_eq_cos_sqrt hab (pow_pos hω 2) hx, Real.sqrt_sq hω.le]

/-- **Closed-form evaluation of `ODE.slFundamentalC` for `q = c` and `lam = c + ω^2` (`ω > 0`)**. -/
theorem slFundamentalC_const_eq_cos {c ω a b x : ℝ}
    (hab : a ≤ b) (hω : 0 < ω) (hx : x ∈ Icc a b) :
    slFundamentalC (fun _ ↦ c) (c + ω ^ 2) a b x = Real.cos (ω * (x - a)) := by
  have hshift : slFundamentalC (fun _ ↦ c) (c + ω ^ 2) a b = slFundamentalC 0 (ω ^ 2) a b := by
    simpa [add_comm c (ω ^ 2)] using slFundamentalC_add_const 0 (ω ^ 2) c a b
  rw [hshift, slFundamentalC_zero_eq_cos_sqrt hab (pow_pos hω 2) hx, Real.sqrt_sq hω.le]

/-- **Closed-form evaluation of `ODE.slFundamentalCDeriv` for `q = c` and `lam = c + ω^2`
(`ω > 0`)**. -/
theorem slFundamentalCDeriv_const_eq_neg_mul_sin {c ω a b x : ℝ}
    (hab : a ≤ b) (hω : 0 < ω) (hx : x ∈ Icc a b) :
    slFundamentalCDeriv (fun _ ↦ c) (c + ω ^ 2) a b x = -ω * Real.sin (ω * (x - a)) := by
  have hshift : slFundamentalCDeriv (fun _ ↦ c) (c + ω ^ 2) a b =
      slFundamentalCDeriv 0 (ω ^ 2) a b := by
    simpa [add_comm c (ω ^ 2)] using slFundamentalCDeriv_add_const 0 (ω ^ 2) c a b
  rw [hshift, slFundamentalCDeriv_zero_eq_neg_sqrt_mul_sin hab (pow_pos hω 2) hx,
    Real.sqrt_sq hω.le]

/-- **Closed-form evaluation of `ODE.slPruferPhase` for `q = 0` and `lam = 1`**. -/
theorem slPruferPhase_zero_one_eq_sub {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Icc a b) :
    slPruferPhase 0 1 a b x = x - a := by
  refine (eqOn_slPruferPhase_of_eq_intervalIntegral (ψ := fun s ↦ s - a) hab integrableOn_zero
    (continuous_id'.sub continuous_const).continuousOn (fun t _ ↦ ?_) hx).symm
  have h1 : (∫ s in a..t, (Real.cos (s - a) ^ 2 + (1 - (0 : ℝ → ℝ) s) * Real.sin (s - a) ^ 2)) =
      ∫ _ in a..t, (1 : ℝ) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      simp only [Pi.zero_apply, sub_zero, one_mul]; linarith [Real.sin_sq_add_cos_sq (s - a)]
  simp only [Pi.zero_apply] at h1 ⊢
  rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- **Closed-form evaluation of `ODE.slPruferPhase` for `q = c` and `lam = c + 1`**. -/
theorem slPruferPhase_const_add_one_eq_sub {c a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Icc a b) :
    slPruferPhase (fun _ ↦ c) (c + 1) a b x = x - a := by
  have hshift : slPruferPhase (fun _ ↦ c) (c + 1) a b = slPruferPhase 0 1 a b := by
    simpa [add_comm c 1] using slPruferPhase_add_const 0 1 c a b
  rw [hshift, slPruferPhase_zero_one_eq_sub hab hx]

/-- **Negative nodal witness**: at `x = π / 2 ∈ (0, π)`, `slFundamentalS 0 1 0 π (π / 2) = 1 ≠ 0`
(witnessing non-membership in the interior nodal zero set). -/
theorem slFundamentalS_zero_one_pi_div_two_ne_zero :
    slFundamentalS 0 1 0 Real.pi (Real.pi / 2) ≠ 0 := by
  rw [slFundamentalS_zero_eq_sin_div_sqrt Real.pi_pos.le zero_lt_one
    ⟨by positivity, by linarith [Real.pi_pos]⟩]
  simp

end ClosedForms

end ODE
