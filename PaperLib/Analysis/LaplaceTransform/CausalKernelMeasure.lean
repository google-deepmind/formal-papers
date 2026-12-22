module

public import PaperLib.Analysis.ODE.SquareRootGronwall

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Causal Convolution Bounds and Atomic-Plus-Density Radon Kernels

Develops finite-horizon causal Volterra convolution bounds and the algebra of causal
atomic-plus-density kernels on $[0, \infty)$ for fractional diffusion and Volterra renewal
analysis:

1. **Causal convolution companions (`MeasureTheory`)**: extends `TauCeti.causalConv` with $L^1$
   integrability (`MeasureTheory.integrableOn_causalConv`), $L^\infty \times L^1$ bounds
   (`MeasureTheory.abs_causalConv_le_mul_integral_abs`,
   `MeasureTheory.abs_causalConv_le_sSup_mul_integral_abs`), associativity
   (`MeasureTheory.causalConv_assoc`), and small-parameter Laplace control for nonnegative kernels
   (`MeasureTheory.integral_abs_le_lim_laplace_of_nonneg`).
2. **Dirac-plus-density causal kernels (`MeasureTheory.CausalKernelMeasure`)**: represents causal
   kernels $c\,\delta_0 + f(\tau)\,d\tau$ on $[0, \infty)$ with algebraic operations (`zero`,
   `dirac`, `ofDensity`, `add`, `neg`, `sub`, `smul`, `mul`), convolution action (`conv`), total
   variation norm (`tvNorm`), unilateral Laplace transform (`laplace`), submultiplicativity,
   Laplace control for nonnegative kernels, and concrete separation witnesses.

## Main declarations

* `MeasureTheory.integrableOn_causalConv`, `MeasureTheory.abs_causalConv_le_mul_integral_abs`,
  `MeasureTheory.abs_causalConv_le_sSup_mul_integral_abs`, `MeasureTheory.causalConv_assoc`,
  `MeasureTheory.integral_abs_le_lim_laplace_of_nonneg`
* `MeasureTheory.CausalKernelMeasure`, `MeasureTheory.CausalKernelMeasure.mul_comm`,
  `MeasureTheory.CausalKernelMeasure.conv`, `MeasureTheory.CausalKernelMeasure.conv_mul`,
  `MeasureTheory.CausalKernelMeasure.tvNorm`, `MeasureTheory.CausalKernelMeasure.tvNorm_mul_le`,
  `MeasureTheory.CausalKernelMeasure.abs_conv_le`, `MeasureTheory.CausalKernelMeasure.laplace`,
  `MeasureTheory.CausalKernelMeasure.laplace_mul`,
  `MeasureTheory.CausalKernelMeasure.tvNorm_le_of_nonneg`,
  `MeasureTheory.CausalKernelMeasure.dirac_ofDensity_witness`

## References

* Soura Sana, Bankim C. Mandal, *Dirichlet-Neumann Waveform Relaxation Algorithm for Time
  Fractional Diffusion Equation in Heterogeneous Media*, arXiv:2301.12909 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 1: Causal Convolution Companions -/

namespace MeasureTheory

private lemma integral_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (F : ℝ → ℝ)
    (hsupp : ∀ x : ℝ, x ∉ Icc a b → F x = 0) :
    (∫ x : ℝ, F x) = ∫ x in a..b, F x := by
  have heq : F = (Icc a b).indicator F := by
    ext x
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hsupp x hx]
  conv_lhs => rw [heq]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

private lemma integrable_causal_triangle {a b : ℝ → ℝ} {t : ℝ}
    (ha : IntegrableOn a (Icc 0 t) volume) (hb : IntegrableOn b (Icc 0 t) volume) :
    Integrable (Function.uncurry fun s u : ℝ ↦
      ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator
        (fun p ↦ (Icc 0 t).indicator a (p.1 - p.2) * (Icc 0 t).indicator b p.2) (s, u))
      ((volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t))) := by
  rw [Measure.prod_restrict]
  exact (((measurePreserving_sub_prod (volume : Measure ℝ) volume).integrable_comp_of_integrable
    (((integrable_indicator_iff measurableSet_Icc).mpr ha).mul_prod
      ((integrable_indicator_iff measurableSet_Icc).mpr hb))).indicator
    (isClosed_le continuous_snd continuous_fst).measurableSet).integrableOn

/-- Causal convolution of two `L¹([0, t])` kernels is again integrable on `[0, t]`. -/
theorem integrableOn_causalConv {a b : ℝ → ℝ} {t : ℝ}
    (ha : IntegrableOn a (Icc 0 t) volume) (hb : IntegrableOn b (Icc 0 t) volume) :
    IntegrableOn (fun τ ↦ TauCeti.causalConv a b τ) (Icc 0 t) volume := by
  let A := (Icc 0 t).indicator a
  let B := (Icc 0 t).indicator b
  let F : ℝ → ℝ → ℝ := fun s u ↦
    ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (fun p ↦ A (p.1 - p.2) * B p.2) (s, u)
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t))) :=
    integrable_causal_triangle ha hb
  refine IntegrableOn.congr_fun hF_int.integral_prod_left (fun τ hτ ↦ ?_) measurableSet_Icc
  rw [TauCeti.causalConv_def, intervalIntegral.integral_of_le hτ.1, ← integral_Icc_eq_integral_Ioc,
    ← inter_eq_right.mpr (Icc_subset_Icc_right hτ.2), ← setIntegral_indicator measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
  by_cases huτ : u ≤ τ
  · have hτu : τ - u ∈ Icc 0 t := ⟨by linarith, by linarith [hτ.2, hu.1]⟩
    have hu_sub : u ∈ Icc 0 τ := ⟨hu.1, huτ⟩
    simp [F, A, B, huτ, hτu, hu, hu_sub, smul_eq_mul]
  · have hu_sub : u ∉ Icc 0 τ := fun h ↦ huτ h.2
    simp [F, huτ, hu_sub]

/-- **$L^\infty \times L^1$ pointwise causal convolution bound.**
If `0 ≤ t`, `|g τ| ≤ M` on `[0, t]`, and `w ∈ L¹([0, t])`, then
`|TauCeti.causalConv g w t| ≤ M * ∫ s in (0 : ℝ)..t, |w s|`. -/
theorem abs_causalConv_le_mul_integral_abs {g w : ℝ → ℝ} {t M : ℝ}
    (ht : 0 ≤ t) (hgM : ∀ τ ∈ Icc 0 t, |g τ| ≤ M)
    (hw : IntegrableOn w (Icc 0 t) volume) :
    |TauCeti.causalConv g w t| ≤ M * ∫ s in (0 : ℝ)..t, |w s| := by
  have hM : 0 ≤ M := (abs_nonneg (g 0)).trans (hgM 0 ⟨le_rfl, ht⟩)
  have hw_int : IntervalIntegrable (fun s ↦ |w s|) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hw.abs
  by_cases hint : IntervalIntegrable (fun s ↦ g (t - s) * w s) volume 0 t
  · have h1 : |TauCeti.causalConv g w t| ≤ ∫ s in (0 : ℝ)..t, |g (t - s) * w s| := by
      simpa only [TauCeti.causalConv_def, smul_eq_mul] using
        intervalIntegral.abs_integral_le_integral_abs ht
    have h2 : (∫ s in (0 : ℝ)..t, |g (t - s) * w s|) ≤ ∫ s in (0 : ℝ)..t, M * |w s| := by
      refine intervalIntegral.integral_mono_on ht hint.abs (hw_int.const_mul M) fun s hs ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hgM (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        (abs_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h2
    exact h1.trans h2
  · have hzero : TauCeti.causalConv g w t = 0 := by
      simpa only [TauCeti.causalConv_def, smul_eq_mul] using intervalIntegral.integral_undef hint
    rw [hzero, abs_zero]
    exact mul_nonneg hM (intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _)

/-- **Supremum-norm form of the $L^\infty \times L^1$ causal convolution bound.** -/
theorem abs_causalConv_le_sSup_mul_integral_abs {g w : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hg_bdd : BddAbove ((fun τ ↦ |g τ|) '' Icc 0 t))
    (hw : IntegrableOn w (Icc 0 t) volume) :
    |TauCeti.causalConv g w t| ≤
      sSup ((fun τ ↦ |g τ|) '' Icc 0 t) * ∫ s in (0 : ℝ)..t, |w s| :=
  abs_causalConv_le_mul_integral_abs ht (fun _ hτ ↦ le_csSup hg_bdd ⟨_, hτ, rfl⟩) hw

private lemma measurePreserving_causal_simplex (t : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (t - p.1, t - p.1 - p.2))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  have hm1 : MeasurePreserving (fun p : ℝ × ℝ ↦ (t - p.1, p.2))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).prod (MeasurePreserving.id _)
  have hm3 : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    measurePreserving_sub_prod (volume : Measure ℝ) volume
  have hm4 : MeasurePreserving (fun p : ℝ × ℝ ↦ (-p.1, p.2))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id _)
  have hcomp := Measure.measurePreserving_swap.comp
    (hm4.comp (hm3.comp (Measure.measurePreserving_swap.comp hm1)))
  have heq : (Prod.swap ∘ (fun p : ℝ × ℝ ↦ (-p.1, p.2)) ∘ (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2)) ∘
      Prod.swap ∘ fun p : ℝ × ℝ ↦ (t - p.1, p.2)) =
      fun p : ℝ × ℝ ↦ (t - p.1, t - p.1 - p.2) := by
    ext ⟨r, w⟩ <;> simp [neg_sub]
  rwa [heq] at hcomp

/-- **Associativity of scalar causal Volterra convolution** at `t ≥ 0` when `f, g ∈ L¹([0, t])`
and `v` is strongly measurable and bounded on `[0, t]`. -/
theorem causalConv_assoc {f g v : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hf : IntegrableOn f (Icc 0 t) volume) (hg : IntegrableOn g (Icc 0 t) volume)
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Icc 0 t)))
    (hvM : ∀ τ ∈ Icc 0 t, |v τ| ≤ M) :
    TauCeti.causalConv (fun r ↦ TauCeti.causalConv f g r) v t =
      TauCeti.causalConv f (fun s ↦ TauCeti.causalConv g v s) t := by
  let A : ℝ → ℝ := (Icc 0 t).indicator f
  let B : ℝ → ℝ := (Icc 0 t).indicator g
  let V : ℝ → ℝ := (Icc 0 t).indicator v
  let H : ℝ → ℝ → ℝ := fun s u ↦
    ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (fun p ↦ A (t - p.1) * B (p.1 - p.2) * V p.2) (s, u)
  have hM : 0 ≤ M := (abs_nonneg (v 0)).trans (hvM 0 ⟨le_rfl, ht⟩)
  have hA : Integrable A volume := (integrable_indicator_iff measurableSet_Icc).mpr hf
  have hB : Integrable B volume := (integrable_indicator_iff measurableSet_Icc).mpr hg
  have hv_int : IntegrableOn v (Icc 0 t) volume :=
    (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono' hv_meas <| by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      simpa [Real.norm_eq_abs] using hvM τ hτ
  have hV : Integrable V volume := (integrable_indicator_iff measurableSet_Icc).mpr hv_int
  have hV_le : ∀ x : ℝ, |V x| ≤ M := fun x ↦ by
    by_cases hx : x ∈ Icc 0 t <;> simp [V, hx, hvM, hM]
  have hA_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ A (t - p.1))
      ((volume : Measure ℝ).prod volume) :=
    hA.aestronglyMeasurable.comp_fst.comp_quasiMeasurePreserving
      ((Measure.measurePreserving_sub_left (volume : Measure ℝ) t).prod
        (MeasurePreserving.id _)).quasiMeasurePreserving
  have hB_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ B (p.1 - p.2))
      ((volume : Measure ℝ).prod volume) :=
    hB.aestronglyMeasurable.comp_fst.comp_quasiMeasurePreserving
      (measurePreserving_sub_prod (volume : Measure ℝ) volume).quasiMeasurePreserving
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) ((volume : Measure ℝ).prod volume) :=
    ((hA_meas.mul hB_meas).mul hV.aestronglyMeasurable.comp_snd).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have h_comp_int : Integrable
      ((Function.uncurry H) ∘ (fun p : ℝ × ℝ ↦ (t - p.1, t - p.1 - p.2)))
      ((volume : Measure ℝ).prod volume) := by
    refine ((hA.abs.mul_prod hB.abs).const_mul M).mono'
      (hH_meas.comp_quasiMeasurePreserving
        (measurePreserving_causal_simplex t).quasiMeasurePreserving) ?_
    filter_upwards with ⟨r, w⟩
    simp only [Function.comp_apply, Function.uncurry_def, H, Real.norm_eq_abs]
    by_cases hw : t - r - w ≤ t - r
    · rw [indicator_of_mem (show (t - r, t - r - w) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hw)]
      simp only [sub_sub_cancel, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hV_le _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · rw [indicator_of_notMem (show (t - r, t - r - w) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from hw),
        abs_zero]
      exact mul_nonneg hM (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p ↦ (t - p.1, t - p.1 - p.2)
      invFun := fun q ↦ (t - q.1, q.1 - q.2)
      left_inv := fun ⟨r, w⟩ ↦ by ext <;> dsimp <;> ring
      right_inv := fun ⟨s, u⟩ ↦ by ext <;> dsimp <;> ring
      measurable_toFun := (measurable_const.sub measurable_fst).prodMk
        ((measurable_const.sub measurable_fst).sub measurable_snd)
      measurable_invFun := (measurable_const.sub measurable_fst).prodMk
        (measurable_fst.sub measurable_snd) }
  have hH_int : Integrable (Function.uncurry H) ((volume : Measure ℝ).prod volume) :=
    ((measurePreserving_causal_simplex t).integrable_comp_emb e.measurableEmbedding).mp h_comp_int
  have h_lhs : (∫ u : ℝ, ∫ s : ℝ, H s u) =
      TauCeti.causalConv (fun r ↦ TauCeti.causalConv f g r) v t := by
    have h_row : ∀ u : ℝ, (∫ s : ℝ, H s u) =
        (Icc 0 t).indicator (fun u ↦ TauCeti.causalConv f g (t - u) * v u) u := fun u ↦ by
      by_cases hu : u ∈ Icc 0 t
      · rw [indicator_of_mem hu, integral_Icc_eq_intervalIntegral hu.2]
        · have hcongr : ∀ s ∈ uIcc u t, H s u = f (t - s) * g (s - u) * v u := fun s hs ↦ by
            rw [uIcc_of_le hu.2] at hs
            have hts : t - s ∈ Icc 0 t := ⟨by linarith [hs.2], by linarith [hu.1, hs.1]⟩
            have hsu : s - u ∈ Icc 0 t := ⟨by linarith [hs.1], by linarith [hs.2, hu.1]⟩
            simp [H, hs.1, A, B, V, hts, hsu, hu]
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const]
          congr 1
          have hsub := intervalIntegral.integral_comp_add_right
            (fun s ↦ f (t - s) * g (s - u)) u (a := 0) (b := t - u)
          simp only [zero_add, sub_add_cancel] at hsub
          rw [← hsub, TauCeti.causalConv_def]
          exact intervalIntegral.integral_congr fun r _ ↦ by
            simp only [smul_eq_mul, add_sub_cancel_right, show t - (r + u) = t - u - r by ring]
        · intro s hs
          by_cases hus : u ≤ s
          · have hts : t - s ∉ Icc 0 t := fun h ↦ hs ⟨hus, by linarith [h.1]⟩
            simp [H, hus, A, hts]
          · simp [H, hus]
      · rw [indicator_of_notMem hu]
        have hzero : ∀ s : ℝ, H s u = 0 := fun s ↦ by simp [H, V, hu]
        simp_rw [hzero, integral_zero]
    simp_rw [h_row]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht, TauCeti.causalConv_def]
    exact intervalIntegral.integral_congr fun u _ ↦ by simp [smul_eq_mul]
  have h_rhs : (∫ s : ℝ, ∫ u : ℝ, H s u) =
      TauCeti.causalConv f (fun s ↦ TauCeti.causalConv g v s) t := by
    have h_col : ∀ s : ℝ, (∫ u : ℝ, H s u) =
        (Icc 0 t).indicator (fun s ↦ f (t - s) * TauCeti.causalConv g v s) s := fun s ↦ by
      by_cases hs : s ∈ Icc 0 t
      · rw [indicator_of_mem hs, integral_Icc_eq_intervalIntegral hs.1]
        · have hcongr : ∀ u ∈ uIcc 0 s, H s u = f (t - s) * (g (s - u) * v u) := fun u hu ↦ by
            rw [uIcc_of_le hs.1] at hu
            have hts : t - s ∈ Icc 0 t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
            have hsu : s - u ∈ Icc 0 t := ⟨by linarith [hu.2], by linarith [hs.2, hu.1]⟩
            have hut : u ∈ Icc 0 t := ⟨hu.1, hu.2.trans hs.2⟩
            simp [H, hu.2, A, B, V, hts, hsu, hut, mul_assoc]
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
            TauCeti.causalConv_def]
          simp [smul_eq_mul]
        · intro u hu
          by_cases hus : u ≤ s
          · have hut : u ∉ Icc 0 t := fun h ↦ hu ⟨h.1, hus⟩
            simp [H, hus, V, hut]
          · simp [H, hus]
      · rw [indicator_of_notMem hs]
        have hzero : ∀ u : ℝ, H s u = 0 := fun u ↦ by
          have hts : t - s ∉ Icc 0 t := fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩
          simp [H, A, hts]
        simp_rw [hzero, integral_zero]
    simp_rw [h_col]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht, TauCeti.causalConv_def]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [smul_eq_mul]
  rw [← h_lhs, ← h_rhs]
  exact (integral_integral_swap hH_int).symm

/-- **Small-parameter Laplace limit bound for nonnegative kernels.**
If `0 ≤ t`, `w ≥ 0` on `(0, ∞)`, `w ∈ L¹([0, t])`, `exp (-s * ·) * w` is integrable on `(0, ∞)`
for every `s > 0`, and `∫ τ in Ioi 0, exp (-s * τ) * w τ → L` as `s → 0⁺`, then
`∫ τ in (0 : ℝ)..t, |w τ| ≤ L`. -/
theorem integral_abs_le_lim_laplace_of_nonneg {w : ℝ → ℝ} {t L : ℝ} (ht : 0 ≤ t)
    (hw₀ : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ w τ) (hw_loc : IntegrableOn w (Icc 0 t) volume)
    (hw_lap : ∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-s * τ) * w τ) (Ioi 0) volume)
    (htend : Tendsto (fun s : ℝ ↦ ∫ τ in Ioi (0 : ℝ), Real.exp (-s * τ) * w τ)
      (𝓝[>] 0) (𝓝 L)) :
    (∫ τ in (0 : ℝ)..t, |w τ|) ≤ L := by
  have hIoc_eq : (∫ τ in (0 : ℝ)..t, |w τ|) = ∫ τ in Ioc 0 t, w τ := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ abs_of_nonneg (hw₀ τ hτ.1)
  have hle_s : ∀ s > 0, Real.exp (-s * t) * ∫ τ in (0 : ℝ)..t, |w τ| ≤
      ∫ τ in Ioi (0 : ℝ), Real.exp (-s * τ) * w τ := fun s hs ↦ by
    rw [hIoc_eq, ← integral_const_mul]
    have hint_Ioc : IntegrableOn (fun τ ↦ Real.exp (-s * τ) * w τ) (Ioc 0 t) volume :=
      (hw_lap s hs).mono_set Ioc_subset_Ioi_self
    have h1 : (∫ τ in Ioc 0 t, Real.exp (-s * t) * w τ) ≤
        ∫ τ in Ioc 0 t, Real.exp (-s * τ) * w τ := by
      refine setIntegral_mono_on (hw_loc.mono_set Ioc_subset_Icc_self |>.const_mul _)
        hint_Ioc measurableSet_Ioc fun τ hτ ↦ ?_
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hτ.2])) (hw₀ τ hτ.1)
    have h2 : (∫ τ in Ioc 0 t, Real.exp (-s * τ) * w τ) ≤
        ∫ τ in Ioi (0 : ℝ), Real.exp (-s * τ) * w τ := by
      refine setIntegral_mono_set (hw_lap s hs) ?_ Ioc_subset_Ioi_self.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      exact mul_nonneg (Real.exp_pos _).le (hw₀ τ hτ)
    exact h1.trans h2
  have hlhs : Tendsto (fun s : ℝ ↦ Real.exp (-s * t) * ∫ τ in (0 : ℝ)..t, |w τ|)
      (𝓝[>] 0) (𝓝 (∫ τ in (0 : ℝ)..t, |w τ|)) := by
    have hc : Continuous fun s : ℝ ↦ Real.exp (-s * t) * ∫ τ in (0 : ℝ)..t, |w τ| := by fun_prop
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using
      (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  exact le_of_tendsto_of_tendsto hlhs htend (eventually_mem_nhdsWithin.mono fun s hs ↦ hle_s s hs)

/-! ### Section 2: Dirac-Plus-Density Causal Radon Kernels -/

/-- Causal atomic-plus-density kernel `c • δ₀ + f(τ) dτ` on `[0, ∞)`, represented by its
Dirac point mass `atom : ℝ` at `0` and its regular Lebesgue density `density : ℝ → ℝ` on
`(0, ∞)`. -/
@[ext]
structure CausalKernelMeasure where
  /-- Point mass at `0`. -/
  atom : ℝ
  /-- Regular Lebesgue density on `(0, ∞)`. -/
  density : ℝ → ℝ

namespace CausalKernelMeasure

/-- Zero causal kernel `0 • δ₀ + 0 dτ`. -/
def zero : CausalKernelMeasure := ⟨0, fun _ ↦ 0⟩

/-- Pure Dirac point mass `c • δ₀` at `0`. -/
def dirac (c : ℝ) : CausalKernelMeasure := ⟨c, fun _ ↦ 0⟩

/-- Purely regular causal kernel `f(τ) dτ` with zero atomic mass. -/
def ofDensity (f : ℝ → ℝ) : CausalKernelMeasure := ⟨0, f⟩

/-- Sum of two causal kernels. -/
def add (K₁ K₂ : CausalKernelMeasure) : CausalKernelMeasure :=
  ⟨K₁.atom + K₂.atom, fun t ↦ K₁.density t + K₂.density t⟩

/-- Negation of a causal kernel. -/
def neg (K : CausalKernelMeasure) : CausalKernelMeasure :=
  ⟨-K.atom, fun t ↦ -K.density t⟩

/-- Difference of two causal kernels. -/
def sub (K₁ K₂ : CausalKernelMeasure) : CausalKernelMeasure :=
  ⟨K₁.atom - K₂.atom, fun t ↦ K₁.density t - K₂.density t⟩

/-- Scalar multiple of a causal kernel. -/
def smul (c : ℝ) (K : CausalKernelMeasure) : CausalKernelMeasure :=
  ⟨c * K.atom, fun t ↦ c * K.density t⟩

/-- Causal convolution product `(c₁ δ₀ + f₁) * (c₂ δ₀ + f₂)`. -/
def mul (K₁ K₂ : CausalKernelMeasure) : CausalKernelMeasure :=
  ⟨K₁.atom * K₂.atom,
    fun t ↦ K₁.atom * K₂.density t + K₂.atom * K₁.density t +
      TauCeti.causalConv K₁.density K₂.density t⟩

@[simp] theorem atom_zero : zero.atom = 0 := rfl

@[simp] theorem density_zero (t : ℝ) : zero.density t = 0 := rfl

@[simp] theorem atom_dirac (c : ℝ) : (dirac c).atom = c := rfl

@[simp] theorem density_dirac (c t : ℝ) : (dirac c).density t = 0 := rfl

@[simp] theorem atom_ofDensity (f : ℝ → ℝ) : (ofDensity f).atom = 0 := rfl

@[simp] theorem density_ofDensity (f : ℝ → ℝ) (t : ℝ) : (ofDensity f).density t = f t := rfl

@[simp] theorem atom_add (K₁ K₂ : CausalKernelMeasure) :
    (K₁.add K₂).atom = K₁.atom + K₂.atom := rfl

@[simp] theorem density_add (K₁ K₂ : CausalKernelMeasure) (t : ℝ) :
    (K₁.add K₂).density t = K₁.density t + K₂.density t := rfl

@[simp] theorem atom_neg (K : CausalKernelMeasure) : K.neg.atom = -K.atom := rfl

@[simp] theorem density_neg (K : CausalKernelMeasure) (t : ℝ) :
    K.neg.density t = -K.density t := rfl

@[simp] theorem atom_sub (K₁ K₂ : CausalKernelMeasure) :
    (K₁.sub K₂).atom = K₁.atom - K₂.atom := rfl

@[simp] theorem density_sub (K₁ K₂ : CausalKernelMeasure) (t : ℝ) :
    (K₁.sub K₂).density t = K₁.density t - K₂.density t := rfl

@[simp] theorem atom_smul (c : ℝ) (K : CausalKernelMeasure) : (smul c K).atom = c * K.atom := rfl

@[simp] theorem density_smul (c : ℝ) (K : CausalKernelMeasure) (t : ℝ) :
    (smul c K).density t = c * K.density t := rfl

@[simp] theorem atom_mul (K₁ K₂ : CausalKernelMeasure) :
    (K₁.mul K₂).atom = K₁.atom * K₂.atom := rfl

@[simp] theorem density_mul (K₁ K₂ : CausalKernelMeasure) (t : ℝ) :
    (K₁.mul K₂).density t = K₁.atom * K₂.density t + K₂.atom * K₁.density t +
      TauCeti.causalConv K₁.density K₂.density t := rfl

/-- Commutativity of causal kernel multiplication. -/
theorem mul_comm (K₁ K₂ : CausalKernelMeasure) : K₁.mul K₂ = K₂.mul K₁ := by
  ext t
  · simp [_root_.mul_comm]
  · simp only [density_mul, TauCeti.causalConv_comm_real K₁.density K₂.density t]
    ring

/-- Right identity `K * δ₀ = K` for causal kernel multiplication. -/
@[simp]
theorem mul_dirac_one (K : CausalKernelMeasure) : K.mul (dirac 1) = K := by
  ext t <;> simp [TauCeti.causalConv_def]

/-- Left identity `δ₀ * K = K` for causal kernel multiplication. -/
@[simp]
theorem dirac_one_mul (K : CausalKernelMeasure) : (dirac 1).mul K = K := by
  rw [mul_comm, mul_dirac_one]

/-- Action of a causal kernel `c δ₀ + f` on a scalar trajectory `v : ℝ → ℝ` by causal
convolution: `(K * v)(t) = c v(t) + ∫ s in 0..t, f(t - s) v(s)`. -/
def conv (K : CausalKernelMeasure) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  K.atom * v t + TauCeti.causalConv K.density v t

/-- Defining formula for `CausalKernelMeasure.conv`. -/
theorem conv_def (K : CausalKernelMeasure) (v : ℝ → ℝ) (t : ℝ) :
    K.conv v t = K.atom * v t + TauCeti.causalConv K.density v t := rfl

@[simp] theorem conv_zero (v : ℝ → ℝ) (t : ℝ) : zero.conv v t = 0 := by
  simp [conv_def, TauCeti.causalConv_def]

@[simp] theorem conv_at_zero (K : CausalKernelMeasure) (v : ℝ → ℝ) :
    K.conv v 0 = K.atom * v 0 := by simp [conv_def]

@[simp] theorem conv_dirac (c : ℝ) (v : ℝ → ℝ) (t : ℝ) : (dirac c).conv v t = c * v t := by
  simp [conv_def, TauCeti.causalConv_def]

@[simp] theorem conv_ofDensity (f v : ℝ → ℝ) (t : ℝ) :
    (ofDensity f).conv v t = TauCeti.causalConv f v t := by
  have hd : (ofDensity f).density = f := rfl
  simp [conv_def, hd]

@[simp] theorem conv_smul (c : ℝ) (K : CausalKernelMeasure) (v : ℝ → ℝ) (t : ℝ) :
    (smul c K).conv v t = c * K.conv v t := by
  rw [conv_def, atom_smul, show (smul c K).density = fun s ↦ c * K.density s from rfl,
    TauCeti.causalConv_smul_left, smul_eq_mul, conv_def]
  ring

@[simp] theorem conv_neg (K : CausalKernelMeasure) (v : ℝ → ℝ) (t : ℝ) :
    K.neg.conv v t = -K.conv v t := by
  rw [conv_def, atom_neg, show K.neg.density = fun s ↦ (-1 : ℝ) * K.density s from
    funext fun s ↦ by simp, TauCeti.causalConv_smul_left, smul_eq_mul, conv_def]
  ring

/-- Additivity of causal kernel convolution action. -/
theorem conv_add (K₁ K₂ : CausalKernelMeasure) {v : ℝ → ℝ} {t : ℝ}
    (h₁ : IntervalIntegrable (fun s ↦ K₁.density (t - s) * v s) volume 0 t)
    (h₂ : IntervalIntegrable (fun s ↦ K₂.density (t - s) * v s) volume 0 t) :
    (K₁.add K₂).conv v t = K₁.conv v t + K₂.conv v t := by
  have h1' : IntervalIntegrable (fun s ↦ K₁.density (t - s) • v s) volume 0 t := by
    simpa only [smul_eq_mul] using h₁
  have h2' : IntervalIntegrable (fun s ↦ K₂.density (t - s) • v s) volume 0 t := by
    simpa only [smul_eq_mul] using h₂
  rw [conv_def, atom_add, show (K₁.add K₂).density = fun s ↦ K₁.density s + K₂.density s from rfl,
    TauCeti.causalConv_add_left h1' h2', conv_def, conv_def]
  ring

/-- Subtraction compatibility of causal kernel convolution action. -/
theorem conv_sub (K₁ K₂ : CausalKernelMeasure) {v : ℝ → ℝ} {t : ℝ}
    (h₁ : IntervalIntegrable (fun s ↦ K₁.density (t - s) * v s) volume 0 t)
    (h₂ : IntervalIntegrable (fun s ↦ K₂.density (t - s) * v s) volume 0 t) :
    (K₁.sub K₂).conv v t = K₁.conv v t - K₂.conv v t := by
  have hsub : K₁.sub K₂ = K₁.add K₂.neg := by ext t <;> simp [sub_eq_add_neg]
  have h₂' : IntervalIntegrable (fun s ↦ K₂.neg.density (t - s) * v s) volume 0 t :=
    h₂.neg.congr fun _ _ ↦ by simp [neg_mul]
  rw [hsub, conv_add K₁ K₂.neg h₁ h₂', conv_neg]
  ring

private lemma intervalIntegrable_causalConv_integrand {a b : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (ha : IntegrableOn a (Icc 0 t) volume)
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Icc 0 t)))
    (hbM : ∀ τ ∈ Icc 0 t, |b τ| ≤ M) :
    IntervalIntegrable (fun s ↦ a (t - s) * b s) volume 0 t := by
  have hpre : (fun s ↦ t - s) ⁻¹' Icc 0 t = Icc 0 t := by
    ext s; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving (fun s ↦ t - s)
      (volume.restrict (Icc 0 t)) (volume.restrict (Icc 0 t)) := by
    have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
      (s := Icc 0 t) measurableSet_Icc
    rwa [hpre] at h
  have ha_rev := hmp.integrable_comp_of_integrable ha
  have hM : 0 ≤ M := (abs_nonneg (b 0)).trans (hbM 0 ⟨le_rfl, ht⟩)
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    ((ha_rev.norm.mul_const M).mono' (ha_rev.aestronglyMeasurable.mul hb_meas) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simpa [Function.comp_def, Real.norm_eq_abs, abs_mul] using
    mul_le_mul_of_nonneg_left (hbM s hs) (abs_nonneg (a (t - s)))

/-- Associativity of causal kernel action: `((K₁ * K₂) * v)(t) = (K₁ * (K₂ * v))(t)`. -/
theorem conv_mul (K₁ K₂ : CausalKernelMeasure) {v : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hK₁ : IntegrableOn K₁.density (Icc 0 t) volume)
    (hK₂ : IntegrableOn K₂.density (Icc 0 t) volume)
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Icc 0 t)))
    (hvM : ∀ τ ∈ Icc 0 t, |v τ| ≤ M) :
    (K₁.mul K₂).conv v t = K₁.conv (K₂.conv v) t := by
  have hM : 0 ≤ M := (abs_nonneg (v 0)).trans (hvM 0 ⟨le_rfl, ht⟩)
  have h_conv12 := integrableOn_causalConv hK₁ hK₂
  have hi2 := intervalIntegrable_causalConv_integrand ht hK₂ hv_meas hvM
  have hi1 := intervalIntegrable_causalConv_integrand ht hK₁ hv_meas hvM
  have hi12 := intervalIntegrable_causalConv_integrand ht h_conv12 hv_meas hvM
  have hv_int : IntegrableOn v (Icc 0 t) volume :=
    (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono' hv_meas <| by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      simpa [Real.norm_eq_abs] using hvM τ hτ
  have h_conv2v := integrableOn_causalConv hK₂ hv_int
  have h_conv2v_bdd : ∀ s ∈ Icc 0 t,
      |TauCeti.causalConv K₂.density v s| ≤ (∫ u in (0 : ℝ)..t, |K₂.density u|) * M := by
    intro s hs
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have h_norm := TauCeti.norm_causalConv_le_integral_abs_mul (E := ℝ) hs.1
      (hK₂.mono_set hsub) (hv_meas.mono_measure (Measure.restrict_mono hsub le_rfl))
      (ae_restrict_of_ae_restrict_of_subset hsub <| by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        simpa [Real.norm_eq_abs] using hvM u hu)
    rw [Real.norm_eq_abs] at h_norm
    have hint_le : (∫ u in (0 : ℝ)..s, |K₂.density u|) ≤ ∫ u in (0 : ℝ)..t, |K₂.density u| := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hK₂.mono_set hsub).abs)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
          (hK₂.mono_set (Icc_subset_Icc_left hs.1)).abs)
      have hnn : 0 ≤ ∫ u in s..t, |K₂.density u| :=
        intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ abs_nonneg _
      linarith
    exact h_norm.trans (mul_le_mul_of_nonneg_right hint_le hM)
  have hi_right := intervalIntegrable_causalConv_integrand ht hK₁ h_conv2v.aestronglyMeasurable
    h_conv2v_bdd
  have h12_lin : IntervalIntegrable
      (fun s ↦ (K₁.atom * K₂.density (t - s) + K₂.atom * K₁.density (t - s)) • v s)
      volume 0 t :=
    ((hi2.const_mul K₁.atom).add (hi1.const_mul K₂.atom)).congr fun _ _ ↦ by
      simp only [smul_eq_mul]; ring
  have hi2' : IntervalIntegrable (fun s ↦ (K₁.atom * K₂.density (t - s)) • v s) volume 0 t :=
    (hi2.const_mul K₁.atom).congr fun _ _ ↦ by simp only [smul_eq_mul]; ring
  have hi1' : IntervalIntegrable (fun s ↦ (K₂.atom * K₁.density (t - s)) • v s) volume 0 t :=
    (hi1.const_mul K₂.atom).congr fun _ _ ↦ by simp only [smul_eq_mul]; ring
  have hi1'' : IntervalIntegrable (fun s ↦ K₁.density (t - s) • (K₂.atom * v s)) volume 0 t :=
    (hi1.mul_const K₂.atom).congr fun _ _ ↦ by simp only [smul_eq_mul]; ring
  have h_lhs_conv : TauCeti.causalConv (K₁.mul K₂).density v t =
      K₁.atom * TauCeti.causalConv K₂.density v t +
      K₂.atom * TauCeti.causalConv K₁.density v t +
      TauCeti.causalConv (TauCeti.causalConv K₁.density K₂.density) v t := by
    rw [show (K₁.mul K₂).density = fun s ↦ (K₁.atom * K₂.density s + K₂.atom * K₁.density s) +
        TauCeti.causalConv K₁.density K₂.density s from rfl,
      TauCeti.causalConv_add_left h12_lin hi12, TauCeti.causalConv_add_left hi2' hi1',
      TauCeti.causalConv_smul_left, TauCeti.causalConv_smul_left, smul_eq_mul, smul_eq_mul]
  have h_rhs_conv : TauCeti.causalConv K₁.density (K₂.conv v) t =
      K₂.atom * TauCeti.causalConv K₁.density v t +
      TauCeti.causalConv K₁.density (TauCeti.causalConv K₂.density v) t := by
    rw [show K₂.conv v = fun s ↦ K₂.atom * v s + TauCeti.causalConv K₂.density v s from
        funext (conv_def K₂ v),
      TauCeti.causalConv_add_right hi1'' hi_right]
    simpa only [smul_eq_mul] using
      congrArg (· + TauCeti.causalConv K₁.density (TauCeti.causalConv K₂.density v) t)
        (TauCeti.causalConv_smul_right K₁.density K₂.atom v t)
  rw [conv_def, atom_mul, h_lhs_conv, conv_def, conv_def, h_rhs_conv,
    causalConv_assoc ht hK₁ hK₂ hv_meas hvM]
  ring

/-- Finite-horizon total variation norm `|c| + ∫ τ in (0 : ℝ)..t, |f τ|` of a causal kernel. -/
def tvNorm (K : CausalKernelMeasure) (t : ℝ) : ℝ :=
  |K.atom| + ∫ τ in (0 : ℝ)..t, |K.density τ|

/-- Defining formula for `CausalKernelMeasure.tvNorm`. -/
theorem tvNorm_def (K : CausalKernelMeasure) (t : ℝ) :
    K.tvNorm t = |K.atom| + ∫ τ in (0 : ℝ)..t, |K.density τ| := rfl

/-- Nonnegativity of `CausalKernelMeasure.tvNorm` for `0 ≤ t`. -/
theorem tvNorm_nonneg (K : CausalKernelMeasure) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ K.tvNorm t :=
  add_nonneg (abs_nonneg K.atom) (intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _)

@[simp] theorem tvNorm_zero (t : ℝ) : zero.tvNorm t = 0 := by simp [tvNorm_def]

@[simp] theorem tvNorm_dirac (c t : ℝ) : (dirac c).tvNorm t = |c| := by simp [tvNorm_def]

@[simp] theorem tvNorm_ofDensity (f : ℝ → ℝ) (t : ℝ) :
    (ofDensity f).tvNorm t = ∫ τ in (0 : ℝ)..t, |f τ| := by simp [tvNorm_def]

@[simp] theorem tvNorm_smul (c : ℝ) (K : CausalKernelMeasure) (t : ℝ) :
    (smul c K).tvNorm t = |c| * K.tvNorm t := by
  rw [tvNorm_def, atom_smul, abs_mul, tvNorm_def, mul_add]
  congr 1
  simp_rw [density_smul, abs_mul]
  exact intervalIntegral.integral_const_mul |c| _

@[simp] theorem tvNorm_neg (K : CausalKernelMeasure) (t : ℝ) : K.neg.tvNorm t = K.tvNorm t := by
  simp [tvNorm_def, abs_neg]

/-- Subadditivity of `CausalKernelMeasure.tvNorm` on `[0, t]`. -/
theorem tvNorm_add_le (K₁ K₂ : CausalKernelMeasure) {t : ℝ} (ht : 0 ≤ t)
    (h₁ : IntegrableOn K₁.density (Icc 0 t) volume)
    (h₂ : IntegrableOn K₂.density (Icc 0 t) volume) :
    (K₁.add K₂).tvNorm t ≤ K₁.tvNorm t + K₂.tvNorm t := by
  have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr h₁.abs
  have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr h₂.abs
  have hint_le : (∫ τ in (0 : ℝ)..t, |(K₁.add K₂).density τ|) ≤
      (∫ τ in (0 : ℝ)..t, |K₁.density τ|) + ∫ τ in (0 : ℝ)..t, |K₂.density τ| := by
    rw [← intervalIntegral.integral_add hi₁ hi₂]
    refine intervalIntegral.integral_mono_on ht
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (h₁.add h₂).abs) (hi₁.add hi₂)
      fun τ _ ↦ ?_
    simpa only [density_add] using abs_add_le (K₁.density τ) (K₂.density τ)
  rw [tvNorm_def, atom_add, tvNorm_def, tvNorm_def]
  linarith [abs_add_le K₁.atom K₂.atom]

/-- Submultiplicativity of `CausalKernelMeasure.tvNorm` under convolution multiplication. -/
theorem tvNorm_mul_le (K₁ K₂ : CausalKernelMeasure) {t : ℝ} (ht : 0 ≤ t)
    (h₁ : IntegrableOn K₁.density (Icc 0 t) volume)
    (h₂ : IntegrableOn K₂.density (Icc 0 t) volume) :
    (K₁.mul K₂).tvNorm t ≤ K₁.tvNorm t * K₂.tvNorm t := by
  have h12 := integrableOn_causalConv h₁ h₂
  have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr h₁.abs
  have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr h₂.abs
  have hi12 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr h12.abs
  have hi_mul : IntervalIntegrable (fun τ ↦ |(K₁.mul K₂).density τ|) volume 0 t := by
    rw [show (K₁.mul K₂).density = fun τ ↦
        K₁.atom * K₂.density τ + K₂.atom * K₁.density τ +
          TauCeti.causalConv K₁.density K₂.density τ from rfl]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (((h₂.const_mul K₁.atom).add (h₁.const_mul K₂.atom)).add h12).abs
  have h_pt : (∫ τ in (0 : ℝ)..t, |(K₁.mul K₂).density τ|) ≤
      |K₁.atom| * (∫ τ in (0 : ℝ)..t, |K₂.density τ|) +
      |K₂.atom| * (∫ τ in (0 : ℝ)..t, |K₁.density τ|) +
      ∫ τ in (0 : ℝ)..t, |TauCeti.causalConv K₁.density K₂.density τ| := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi₂.const_mul |K₁.atom|) (hi₁.const_mul |K₂.atom|),
      ← intervalIntegral.integral_add ((hi₂.const_mul |K₁.atom|).add (hi₁.const_mul |K₂.atom|))
        hi12]
    refine intervalIntegral.integral_mono_on ht hi_mul
      (((hi₂.const_mul _).add (hi₁.const_mul _)).add hi12) fun τ _ ↦ ?_
    rw [density_mul]
    calc |K₁.atom * K₂.density τ + K₂.atom * K₁.density τ +
            TauCeti.causalConv K₁.density K₂.density τ|
        ≤ |K₁.atom * K₂.density τ + K₂.atom * K₁.density τ| +
            |TauCeti.causalConv K₁.density K₂.density τ| := abs_add_le _ _
      _ ≤ |K₁.atom| * |K₂.density τ| + |K₂.atom| * |K₁.density τ| +
            |TauCeti.causalConv K₁.density K₂.density τ| := by
          gcongr
          simpa [abs_mul] using abs_add_le (K₁.atom * K₂.density τ) (K₂.atom * K₁.density τ)
  have hyoung : (∫ τ in (0 : ℝ)..t, |TauCeti.causalConv K₁.density K₂.density τ|) ≤
      (∫ τ in (0 : ℝ)..t, |K₁.density τ|) * ∫ τ in (0 : ℝ)..t, |K₂.density τ| := by
    simpa only [Real.norm_eq_abs] using TauCeti.integral_norm_causalConv_le ht h₁ h₂
  rw [tvNorm_def, atom_mul, abs_mul, tvNorm_def, tvNorm_def]
  nlinarith

/-- Total-variation action bound `|(K * v)(t)| ≤ K.tvNorm t * M` whenever `|v| ≤ M` on `[0, t]`. -/
theorem abs_conv_le (K : CausalKernelMeasure) {v : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hK : IntegrableOn K.density (Icc 0 t) volume) (hvM : ∀ τ ∈ Icc 0 t, |v τ| ≤ M) :
    |K.conv v t| ≤ K.tvNorm t * M := by
  have h1 : |K.atom * v t| ≤ |K.atom| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hvM t ⟨ht, le_rfl⟩) (abs_nonneg _)
  have h2 : |TauCeti.causalConv K.density v t| ≤ M * ∫ τ in (0 : ℝ)..t, |K.density τ| := by
    rw [TauCeti.causalConv_comm_real]; exact abs_causalConv_le_mul_integral_abs ht hvM hK
  rw [conv_def, tvNorm_def]
  calc |K.atom * v t + TauCeti.causalConv K.density v t|
      ≤ |K.atom * v t| + |TauCeti.causalConv K.density v t| := abs_add_le _ _
    _ ≤ (|K.atom| + ∫ τ in (0 : ℝ)..t, |K.density τ|) * M := by linarith

/-- Unilateral Laplace transform `c + ∫ τ in Ioi 0, exp (-(s * τ)) * f τ` of a causal kernel. -/
def laplace (K : CausalKernelMeasure) (s : ℝ) : ℝ :=
  K.atom + ∫ τ in Ioi (0 : ℝ), Real.exp (-(s * τ)) * K.density τ

/-- Defining formula for `CausalKernelMeasure.laplace`. -/
theorem laplace_def (K : CausalKernelMeasure) (s : ℝ) :
    K.laplace s = K.atom + ∫ τ in Ioi (0 : ℝ), Real.exp (-(s * τ)) * K.density τ := rfl

@[simp] theorem laplace_zero (s : ℝ) : zero.laplace s = 0 := by simp [laplace_def]

@[simp] theorem laplace_dirac (c s : ℝ) : (dirac c).laplace s = c := by simp [laplace_def]

@[simp] theorem laplace_ofDensity (f : ℝ → ℝ) (s : ℝ) :
    (ofDensity f).laplace s = ∫ τ in Ioi (0 : ℝ), Real.exp (-(s * τ)) * f τ := by
  simp [laplace_def]

@[simp] theorem laplace_smul (c : ℝ) (K : CausalKernelMeasure) (s : ℝ) :
    (smul c K).laplace s = c * K.laplace s := by
  rw [laplace_def, atom_smul, laplace_def, mul_add]
  congr 1
  simp_rw [density_smul, show ∀ τ : ℝ, Real.exp (-(s * τ)) * (c * K.density τ) =
      c * (Real.exp (-(s * τ)) * K.density τ) from fun _ ↦ by ring]
  exact integral_const_mul c _

@[simp] theorem laplace_neg (K : CausalKernelMeasure) (s : ℝ) :
    K.neg.laplace s = -K.laplace s := by
  rw [laplace_def, atom_neg, laplace_def]
  simp_rw [density_neg, mul_neg, integral_neg]
  ring

/-- Additivity of the Laplace transform on causal kernels. -/
theorem laplace_add (K₁ K₂ : CausalKernelMeasure) {s : ℝ}
    (h₁ : IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * K₁.density τ) (Ioi 0) volume)
    (h₂ : IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * K₂.density τ) (Ioi 0) volume) :
    (K₁.add K₂).laplace s = K₁.laplace s + K₂.laplace s := by
  rw [laplace_def, atom_add, laplace_def, laplace_def,
    show (fun τ : ℝ ↦ Real.exp (-(s * τ)) * (K₁.add K₂).density τ) =
      fun τ ↦ Real.exp (-(s * τ)) * K₁.density τ + Real.exp (-(s * τ)) * K₂.density τ from
      funext fun τ ↦ by simp [mul_add],
    integral_add h₁ h₂]
  ring

/-- Subtraction compatibility of the Laplace transform on causal kernels. -/
theorem laplace_sub (K₁ K₂ : CausalKernelMeasure) {s : ℝ}
    (h₁ : IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * K₁.density τ) (Ioi 0) volume)
    (h₂ : IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * K₂.density τ) (Ioi 0) volume) :
    (K₁.sub K₂).laplace s = K₁.laplace s - K₂.laplace s := by
  have hsub : K₁.sub K₂ = K₁.add K₂.neg := by ext t <;> simp [sub_eq_add_neg]
  have h₂' : IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * K₂.neg.density τ) (Ioi 0) volume :=
    h₂.neg.congr_fun (fun τ _ ↦ by simp [mul_neg]) measurableSet_Ioi
  rw [hsub, laplace_add K₁ K₂.neg h₁ h₂', laplace_neg]
  ring

/-- Multiplicativity of the Laplace transform under causal kernel convolution. -/
theorem laplace_mul (K₁ K₂ : CausalKernelMeasure) {s : ℝ}
    (h₁ : IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * K₁.density τ) (Ioi 0) volume)
    (h₂ : IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * K₂.density τ) (Ioi 0) volume) :
    (K₁.mul K₂).laplace s = K₁.laplace s * K₂.laplace s := by
  let f : ℝ → ℝ := fun τ ↦ Real.exp (-(s * τ)) * K₁.density τ
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-(s * τ)) * K₂.density τ
  have hpos_int : IntegrableOn (posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume)
      (Ioi 0) volume :=
    (integrable_posConvolution h₁ h₂ (ContinuousLinearMap.mul ℝ ℝ)).integrableOn
  have hpos_eq : ∀ x ∈ Ioi (0 : ℝ),
      posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) volume x =
        Real.exp (-(s * x)) * TauCeti.causalConv K₁.density K₂.density x := fun x hx ↦ by
    rw [posConvolution, indicator_of_mem hx, TauCeti.causalConv_comm_real, TauCeti.causalConv_def,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [ContinuousLinearMap.mul_apply', smul_eq_mul, f, g]
    rw [show Real.exp (-(s * u)) * K₁.density u *
        (Real.exp (-(s * (x - u))) * K₂.density (x - u)) =
        (Real.exp (-(s * u)) * Real.exp (-(s * (x - u)))) * (K₂.density (x - u) * K₁.density u) by
      ring, ← Real.exp_add, show -(s * u) + -(s * (x - u)) = -(s * x) by ring]
  have hconv_int := hpos_int.congr_fun hpos_eq measurableSet_Ioi
  have hconv_val : (∫ τ in Ioi (0 : ℝ),
        Real.exp (-(s * τ)) * TauCeti.causalConv K₁.density K₂.density τ) =
      (∫ τ in Ioi (0 : ℝ), f τ) * ∫ τ in Ioi (0 : ℝ), g τ := by
    have hmul := integral_posConvolution h₁ h₂ (ContinuousLinearMap.mul ℝ ℝ)
    simp only [ContinuousLinearMap.mul_apply'] at hmul
    rw [← hmul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      simpa only [posConvolution, indicator_of_mem hx, ContinuousLinearMap.mul_apply'] using
        (hpos_eq x hx).symm
  have h_sum_eq : (fun τ ↦ Real.exp (-(s * τ)) * (K₁.mul K₂).density τ) =
      fun τ ↦ (K₁.atom * g τ + K₂.atom * f τ) +
        Real.exp (-(s * τ)) * TauCeti.causalConv K₁.density K₂.density τ := by
    ext τ; simp only [density_mul, f, g]; ring
  have hint_lin : IntegrableOn (fun τ ↦ K₁.atom * g τ + K₂.atom * f τ) (Ioi 0) volume :=
    (h₂.const_mul K₁.atom).add (h₁.const_mul K₂.atom)
  have hsplit1 : (∫ τ in Ioi (0 : ℝ),
        (K₁.atom * g τ + K₂.atom * f τ) +
          Real.exp (-(s * τ)) * TauCeti.causalConv K₁.density K₂.density τ) =
      (∫ τ in Ioi (0 : ℝ), K₁.atom * g τ + K₂.atom * f τ) +
        ∫ τ in Ioi (0 : ℝ), Real.exp (-(s * τ)) * TauCeti.causalConv K₁.density K₂.density τ :=
    integral_add hint_lin hconv_int
  have hsplit2 : (∫ τ in Ioi (0 : ℝ), K₁.atom * g τ + K₂.atom * f τ) =
      (∫ τ in Ioi (0 : ℝ), K₁.atom * g τ) + ∫ τ in Ioi (0 : ℝ), K₂.atom * f τ :=
    integral_add (h₂.const_mul K₁.atom) (h₁.const_mul K₂.atom)
  rw [laplace_def, atom_mul, h_sum_eq, hsplit1, hsplit2,
    integral_const_mul, integral_const_mul, hconv_val, laplace_def, laplace_def]
  dsimp only [f, g]; ring

/-- Small-parameter Laplace control of total variation for nonnegative causal kernels. -/
theorem tvNorm_le_of_nonneg (K : CausalKernelMeasure) {t L : ℝ} (ht : 0 ≤ t)
    (hatom : 0 ≤ K.atom) (hdens : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ K.density τ)
    (hK_loc : IntegrableOn K.density (Icc 0 t) volume)
    (hK_lap : ∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * K.density τ) (Ioi 0) volume)
    (htend : Tendsto K.laplace (𝓝[>] 0) (𝓝 L)) :
    K.tvNorm t ≤ L := by
  have h_lim : Tendsto (fun s : ℝ ↦ ∫ τ in Ioi (0 : ℝ), Real.exp (-s * τ) * K.density τ)
      (𝓝[>] 0) (𝓝 (L - K.atom)) := by
    refine (htend.sub_const K.atom).congr fun s ↦ ?_
    rw [laplace_def, add_sub_cancel_left]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by rw [neg_mul]
  have hw_lap : ∀ s > 0, IntegrableOn (fun τ ↦ Real.exp (-s * τ) * K.density τ) (Ioi 0) volume :=
    fun s hs ↦ (hK_lap s hs).congr_fun (fun τ _ ↦ by rw [neg_mul]) measurableSet_Ioi
  have h_int := integral_abs_le_lim_laplace_of_nonneg ht hdens hK_loc hw_lap h_lim
  rw [tvNorm_def, abs_of_nonneg hatom]
  linarith

/-- Non-vacuity and separation witness distinguishing the unit Dirac mass `δ₀` from the unit
Lebesgue density `1 dτ`. -/
theorem dirac_ofDensity_witness :
    dirac 1 ≠ ofDensity (fun _ ↦ 1) ∧
    (dirac 1).tvNorm 1 = 1 ∧ (ofDensity (fun _ ↦ 1)).tvNorm 1 = 1 ∧
    (dirac 1).tvNorm 2 = 1 ∧ (ofDensity (fun _ ↦ 1)).tvNorm 2 = 2 ∧
    (dirac 1).conv (fun _ ↦ 1) 1 = 1 ∧ (ofDensity (fun _ ↦ 1)).conv (fun _ ↦ 1) 1 = 1 ∧
    (dirac 1).laplace 2 = 1 ∧ (ofDensity (fun _ ↦ 1)).laplace 2 = 1 / 2 := by
  refine ⟨fun h ↦ by have ha := congrArg atom h; simp at ha,
    by simp, by simp [abs_one], by simp, by simp [abs_one],
    by simp, by simp [TauCeti.causalConv_def], by simp, ?_⟩
  simp only [laplace_ofDensity, mul_one]
  simpa [neg_mul, div_neg, neg_div] using
    integral_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) (0 : ℝ)

end CausalKernelMeasure

end MeasureTheory

end
