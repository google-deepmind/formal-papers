/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic

/-!
# Multiplicative Factorization of General Schrödinger Minimizers

Let `(X, Σ_X)` and `(Y, Σ_Y)` be measurable spaces, let `μ` on `X` and `ν` on `Y` be probability
measures, and let `R` be a finite reference measure on `X × Y` that is mutually absolutely
continuous with the product measure `μ.prod ν`. This module proves the general multiplicative
factorization theorem for the static Schrödinger minimizer (Rüschendorf–Thomsen 1993; Nutz 2021)
without any boundedness assumption on the log-density of `R` against `μ.prod ν`.

Whenever a coupling `π` of `μ` and `ν` attains a finite Schrödinger value
`klDiv π R = schroedingerValue R μ ν ≠ ∞`:
1. Every finite-entropy coupling `γ` of `μ` and `ν` vanishes on `{z | π.rnDeriv R z = 0}`
   (support dominance via one-sided mixture variations).
2. Four-corner cyclic perturbations on `(X × Y) × (X × Y)` force `0 < π.rnDeriv R` `R`-a.e.
   (hence `R ≪ π`).
3. A second four-corner variation on bounded density sublevel sets yields the `((μ.prod ν).prod
   (μ.prod ν))`-a.e. four-point additive identity `h(x₁, y₁) + h(x₂, y₂) = h(x₁, y₂) + h(x₂, y₁)`
   for `h = log (dπ/dR)`, and Fubini extracts measurable potentials `φ : X → ℝ` and `ψ : Y → ℝ`
   such that `π.rnDeriv R z = ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2))` `R`-a.e.
4. When `ν` is concentrated on a measurable set `S ⊆ Y` (`ν S = 1`) and `R.restrict (univ ×ˢ S)` is
   mutually absolutely continuous with `μ.prod ν`, reducing `klDiv · R` to `klDiv · (R.restrict
   (univ ×ˢ S)) + R (univ ×ˢ S)ᶜ` yields measurable factors `a : X → ℝ` (`0 < a`) and `b : Y → ℝ`
   (`0 ≤ b`) with `π.rnDeriv R z = ENNReal.ofReal (a z.1 * b z.2)` `R`-a.e.

## Main declarations

* `TauCeti.measure_rnDeriv_eq_zero_of_klDiv_eq_schroedingerValue`: every finite-entropy coupling
  vanishes on the zero set of the Schrödinger minimizer's density.
* `TauCeti.ae_pos_rnDeriv_of_klDiv_eq_schroedingerValue`: the Radon–Nikodym density of a
  finite-entropy Schrödinger minimizer is `R`-a.e. strictly positive when `R ~ μ.prod ν`.
* `TauCeti.absolutelyContinuous_of_klDiv_eq_schroedingerValue`: mutual absolute continuity
  `R ≪ π` of the reference measure and the Schrödinger minimizer when `R ~ μ.prod ν`.
* `TauCeti.exists_measurable_add_eq_ae_of_klDiv_eq_schroedingerValue`: additive splitting of
  `log (π.rnDeriv R)` into measurable potentials `φ(x) + ψ(y)` when `R ~ μ.prod ν`.
* `TauCeti.measure_univ_prod_pos_of_schroedingerValue_ne_top`: positivity of `R (univ ×ˢ S)`
  whenever `ν S = 1` and `schroedingerValue R μ ν ≠ ∞`.
* `TauCeti.exists_measurable_mul_eq_ae_of_restrict_equiv`: multiplicative factorization
  `a(x) * b(y)` with `0 < a` and `0 ≤ b` under restricted equivalence
  `R.restrict (univ ×ˢ S) ~ μ.prod ν` and `ν S = 1`.
* `TauCeti.exists_nontrivial_schroedingerFactorization_witness`,
  `TauCeti.exists_nontrivial_restrict_equiv_factorization_witness`,
  `TauCeti.exists_schroedingerFactorization_counterexample_without_prod_ac`: non-vacuity and
  sharpness witnesses on `Bool × Bool`.
-/

public section

noncomputable section

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Elementary `klFun` inequalities -/

section KLFunHelpers

private lemma klFun_convex_mixture_le {d g t : ℝ} (hd : 0 ≤ d) (hg : 0 ≤ g) (ht0 : 0 < t)
    (ht1 : t < 1) :
    klFun ((1 - t) * d + t * g) ≤
      (1 - t) * klFun d + t * klFun g + if d = 0 then t * g * Real.log t else 0 := by
  by_cases hd0 : d = 0
  · subst hd0; simp only [mul_zero, zero_add, klFun_zero, mul_one, ↓reduceIte]
    rcases hg.eq_or_lt with rfl | hgpos
    · simp [klFun_zero]
    · simp only [klFun, Real.log_mul ht0.ne' hgpos.ne']; linarith
  · simp only [hd0, ↓reduceIte, add_zero]
    simpa only [smul_eq_mul] using convexOn_klFun.2 hd hg (sub_nonneg.2 ht1.le) ht0.le (by ring)

private lemma klFun_two_mul {v : ℝ} (hv : 0 ≤ v) :
    klFun (2 * v) = 2 * klFun v + 2 * Real.log 2 * v - 1 := by
  rcases hv.eq_or_lt with rfl | hvpos
  · simp [klFun_zero]; norm_num
  · simp only [klFun, Real.log_mul two_ne_zero hvpos.ne']; ring

private lemma klFun_le_of_le_add {u v C : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (huvC : u ≤ v + C) :
    klFun u ≤ klFun v + Real.log 2 * v + 1 + 2⁻¹ * klFun (2 * C) := by
  have hvc : 0 ≤ v + C := add_nonneg hv hC
  have h1 : klFun u ≤ max (klFun 0) (klFun (v + C)) := by
    rcases hvc.eq_or_lt with h0 | hpos
    · simp [le_antisymm (huvC.trans h0.symm.le) hu]
    · set θ := u / (v + C)
      have hθ0 : 0 ≤ θ := div_nonneg hu hpos.le
      have hθ1 : θ ≤ 1 := (div_le_one hpos).2 huvC
      have hu_eq : u = (1 - θ) * 0 + θ * (v + C) := by
        simp only [mul_zero, zero_add, θ]; exact (div_mul_cancel₀ u hpos.ne').symm
      have hconv := convexOn_klFun.2 (le_refl (0 : ℝ)) hvc (sub_nonneg.2 hθ1) hθ0 (by ring)
      simp only [smul_eq_mul, ← hu_eq] at hconv
      linarith [mul_le_mul_of_nonneg_left (le_max_left (klFun 0) (klFun (v + C)))
        (sub_nonneg.2 hθ1), mul_le_mul_of_nonneg_left (le_max_right (klFun 0) (klFun (v + C))) hθ0]
  have h2 : klFun (v + C) ≤ klFun v + Real.log 2 * v - 2⁻¹ + 2⁻¹ * klFun (2 * C) := by
    have hconv := convexOn_klFun.2 (mul_nonneg zero_le_two hv) (mul_nonneg zero_le_two hC)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simp only [smul_eq_mul, show 2⁻¹ * (2 * v) + 2⁻¹ * (2 * C) = v + C by ring] at hconv
    rw [klFun_two_mul hv] at hconv; linarith
  have hmax : max (klFun 0) (klFun (v + C)) ≤ 1 + klFun (v + C) := by
    rw [klFun_zero]
    exact max_le (le_add_of_nonneg_right (klFun_nonneg hvc)) (le_add_of_nonneg_left zero_le_one)
  linarith

private lemma klFun_sub_klFun_le_quadratic {u v a : ℝ} (ha : 0 < a) (hau : a ≤ u) (hv : 0 < v) :
    klFun v - klFun u ≤ (v - u) * Real.log u + (v - u) ^ 2 / a := by
  have hu : 0 < u := ha.trans_le hau
  have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv hu)) hv.le
  rw [Real.log_div hv.ne' hu.ne'] at hmul
  have hid : v * (v / u - 1) - (v - u) = (v - u) ^ 2 / u := by have := hu.ne'; field_simp
  have hdiv : (v - u) ^ 2 / u ≤ (v - u) ^ 2 / a := div_le_div_of_nonneg_left (sq_nonneg _) ha hau
  simp only [klFun]; linarith

end KLFunHelpers

/-! ### Step 1a: Support dominance of the Schrödinger minimizer -/

section SupportDominance

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {R π γ : Measure (X × Y)}

/-- **Support dominance of the Schrödinger minimizer.** Let `μ` and `R` be finite measures and let
`π` be a coupling of `μ` and `ν` attaining a finite Schrödinger value `schroedingerValue R μ ν`.
Then every coupling `γ` of `μ` and `ν` with finite relative entropy `klDiv γ R ≠ ∞` assigns zero
measure to the set `{z | π.rnDeriv R z = 0}`. -/
theorem measure_rnDeriv_eq_zero_of_klDiv_eq_schroedingerValue [IsFiniteMeasure μ]
    [IsFiniteMeasure R] (hπ : IsCoupling π μ ν) (hval : klDiv π R = schroedingerValue R μ ν)
    (hfin : schroedingerValue R μ ν ≠ ∞) (hγ : IsCoupling γ μ ν) (hγfin : klDiv γ R ≠ ∞) :
    γ {z | π.rnDeriv R z = 0} = 0 := by
  have := hπ.isFiniteMeasure; have := hγ.isFiniteMeasure
  have hπfin : klDiv π R ≠ ∞ := hval ▸ hfin
  have ⟨hπR, hπllr⟩ := klDiv_ne_top_iff.1 hπfin
  have ⟨hγR, hγllr⟩ := klDiv_ne_top_iff.1 hγfin
  have hπkl := (integrable_klFun_rnDeriv_iff hπR).2 hπllr
  have hγkl := (integrable_klFun_rnDeriv_iff hγR).2 hγllr
  set N : Set (X × Y) := {z | π.rnDeriv R z = 0}
  have hN : MeasurableSet N := (Measure.measurable_rnDeriv π R) (measurableSet_singleton 0)
  have hbound : ∀ t : ℝ, 0 < t → t < 1 →
      0 ≤ (klDiv γ R).toReal - (klDiv π R).toReal + Real.log t * (γ N).toReal := by
    intro t ht0 ht1
    let a : ℝ≥0 := ⟨1 - t, sub_nonneg.2 ht1.le⟩; let b : ℝ≥0 := ⟨t, ht0.le⟩
    have hab : a + b = 1 := NNReal.eq (show (1 - t) + t = 1 by ring)
    set γt : Measure (X × Y) := a • π + b • γ
    have hγt_coup : IsCoupling γt μ ν := hπ.smul_add_smul hγ hab
    have hγt_ac : γt ≪ R := (hπR.smul_left a).add_left (hγR.smul_left b)
    have hγt_fin : klDiv γt R ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hπfin,
        ENNReal.mul_ne_top ENNReal.coe_ne_top hγfin⟩) (klDiv_smul_add_smul_le hab)
    have hγt_kl := (integrable_klFun_rnDeriv_iff hγt_ac).2 (klDiv_ne_top_iff.1 hγt_fin).2
    have hγt_rn : (fun z ↦ (γt.rnDeriv R z).toReal) =ᵐ[R]
        fun z ↦ (1 - t) * (π.rnDeriv R z).toReal + t * (γ.rnDeriv R z).toReal := by
      filter_upwards [Measure.rnDeriv_add' (a • π) (b • γ) R,
        Measure.rnDeriv_smul_left' π R a, Measure.rnDeriv_smul_left' γ R b,
        Measure.rnDeriv_lt_top π R, Measure.rnDeriv_lt_top γ R] with z hadd h1 h2 hπlt hγlt
      have hadd' : γt.rnDeriv R z = (a • π).rnDeriv R z + (b • γ).rnDeriv R z := hadd
      have h1' : (a • π).rnDeriv R z = (a : ℝ≥0∞) * π.rnDeriv R z := h1
      have h2' : (b • γ).rnDeriv R z = (b : ℝ≥0∞) * γ.rnDeriv R z := h2
      rw [hadd', h1', h2', ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hπlt.ne)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hγlt.ne), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.coe_toReal, ENNReal.coe_toReal]; rfl
    have hae_le : (fun z ↦ klFun (γt.rnDeriv R z).toReal) ≤ᵐ[R]
        fun z ↦ (1 - t) * klFun (π.rnDeriv R z).toReal + t * klFun (γ.rnDeriv R z).toReal +
          t * Real.log t * N.indicator (fun w ↦ (γ.rnDeriv R w).toReal) z := by
      filter_upwards [hγt_rn, Measure.rnDeriv_lt_top π R] with z hrz hπlt
      rw [hrz]
      refine (klFun_convex_mixture_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg ht0 ht1).trans_eq
        (congrArg _ ?_)
      by_cases hzN : z ∈ N
      · have h0 : (π.rnDeriv R z).toReal = 0 := by simp [N] at hzN; simp [hzN]
        simp only [h0, ↓reduceIte, indicator_of_mem hzN]; ring
      · have hne := (ENNReal.toReal_pos (by simpa [N] using hzN) hπlt.ne).ne'
        simp only [hne, ↓reduceIte, indicator_of_notMem hzN, mul_zero]
    have hf1 : Integrable (fun z ↦ (1 - t) * klFun (π.rnDeriv R z).toReal) R :=
      hπkl.const_mul (1 - t)
    have hf2 : Integrable (fun z ↦ t * klFun (γ.rnDeriv R z).toReal) R := hγkl.const_mul t
    have hf12 : Integrable
        (fun z ↦ (1 - t) * klFun (π.rnDeriv R z).toReal + t * klFun (γ.rnDeriv R z).toReal) R :=
      hf1.add hf2
    have hf3 : Integrable
        (fun z ↦ t * Real.log t * N.indicator (fun w ↦ (γ.rnDeriv R w).toReal) z) R :=
      ((Measure.integrable_toReal_rnDeriv (μ := γ) (ν := R)).indicator hN).const_mul
        (t * Real.log t)
    have hint_le := integral_mono_ae hγt_kl (hf12.add hf3) hae_le
    simp only [Pi.add_apply] at hint_le
    rw [← toReal_klDiv_eq_integral_klFun hγt_ac, integral_add hf12 hf3,
      integral_add hf1 hf2, integral_const_mul, integral_const_mul, integral_const_mul,
      ← toReal_klDiv_eq_integral_klFun hπR, ← toReal_klDiv_eq_integral_klFun hγR,
      integral_indicator hN, Measure.setIntegral_toReal_rnDeriv hγR N, measureReal_def] at hint_le
    have hopt := ENNReal.toReal_mono hγt_fin (hval.symm ▸ schroedingerValue_le_klDiv hγt_coup R)
    exact nonneg_of_mul_nonneg_right (by linarith) ht0
  by_contra hγN_ne
  have hγN_pos : 0 < (γ N).toReal := ENNReal.toReal_pos hγN_ne (measure_ne_top γ N)
  set D : ℝ := (klDiv γ R).toReal - (klDiv π R).toReal
  have hD : 0 ≤ D := sub_nonneg.2
    (ENNReal.toReal_mono hγfin (hval.symm ▸ schroedingerValue_le_klDiv hγ R))
  set t : ℝ := Real.exp (-(D / (γ N).toReal + 1))
  have hcontra := hbound t (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (by linarith [div_nonneg hD hγN_pos.le]))
  rw [Real.log_exp] at hcontra
  have hcalc : D + -(D / (γ N).toReal + 1) * (γ N).toReal = -(γ N).toReal := by
    have := hγN_pos.ne'; field_simp; ring
  linarith

end SupportDominance

/-! ### Four-corner cyclic perturbations on `(X × Y) × (X × Y)` -/

section FourCorner

/-- Coordinate exchange `((x₁, y₁), (x₂, y₂)) ↦ ((x₁, y₂), (x₂, y₁))`. -/
private def swapSecondFun {X Y : Type*} (w : (X × Y) × (X × Y)) : (X × Y) × (X × Y) :=
  ((w.1.1, w.2.2), (w.2.1, w.1.2))

private lemma swapSecondFun_involutive {X Y : Type*} :
    Function.Involutive (swapSecondFun (X := X) (Y := Y)) :=
  fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

private lemma measurable_swapSecondFun : Measurable (swapSecondFun (X := X) (Y := Y)) := by
  unfold swapSecondFun
  fun_prop

/-- Measurable involution on `(X × Y) × (X × Y)` exchanging the second coordinates. -/
private def swapSecond : (X × Y) × (X × Y) ≃ᵐ (X × Y) × (X × Y) where
  toFun := swapSecondFun
  invFun := swapSecondFun
  left_inv := swapSecondFun_involutive
  right_inv := swapSecondFun_involutive
  measurable_toFun := measurable_swapSecondFun
  measurable_invFun := measurable_swapSecondFun

private lemma measurePreserving_swapSecond [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (swapSecond (X := X) (Y := Y))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  refine ⟨swapSecond.measurable, Measure.ext_prod fun {s t} hs ht ↦ ?_⟩
  have h1 : ∀ {A₁ : Set X} {B₁ : Set Y}, MeasurableSet A₁ → MeasurableSet B₁ →
      ∀ {A₂ : Set X} {B₂ : Set Y}, MeasurableSet A₂ → MeasurableSet B₂ →
      (((μ.prod ν).prod (μ.prod ν)).map swapSecond) ((A₁ ×ˢ B₁) ×ˢ (A₂ ×ˢ B₂)) =
        ((μ.prod ν).prod (μ.prod ν)) ((A₁ ×ˢ B₁) ×ˢ (A₂ ×ˢ B₂)) := by
    intro A₁ B₁ hA₁ hB₁ A₂ B₂ hA₂ hB₂
    rw [Measure.map_apply swapSecond.measurable ((hA₁.prod hB₁).prod (hA₂.prod hB₂))]
    have hpre : swapSecond ⁻¹' ((A₁ ×ˢ B₁) ×ˢ (A₂ ×ˢ B₂)) = (A₁ ×ˢ B₂) ×ˢ (A₂ ×ˢ B₁) := by
      ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp only [mem_preimage, swapSecond, MeasurableEquiv.coe_mk, mem_prod]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, h4⟩, ⟨h3, h2⟩⟩,
        fun ⟨⟨h1, h4⟩, ⟨h3, h2⟩⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, Measure.prod_prod]; ring
  have hm_apply : ∀ (μ₀ : Measure ((X × Y) × (X × Y))) (w : Set (X × Y)) {u : Set (X × Y)},
      MeasurableSet u → (μ₀.restrict (w ×ˢ univ)).snd u = μ₀ (w ×ˢ u) := fun μ₀ w u hu ↦ by
    rw [Measure.snd_apply hu, Measure.restrict_apply (measurable_snd hu)]
    congr 1; ext ⟨_, _⟩; simp [and_comm]
  have h2 : ∀ {A₁ : Set X} {B₁ : Set Y}, MeasurableSet A₁ → MeasurableSet B₁ →
      (((μ.prod ν).prod (μ.prod ν)).map swapSecond) ((A₁ ×ˢ B₁) ×ˢ t) =
        ((μ.prod ν).prod (μ.prod ν)) ((A₁ ×ˢ B₁) ×ˢ t) := fun {A₁ B₁} hA₁ hB₁ ↦ by
    have hm_eq : ((((μ.prod ν).prod (μ.prod ν)).map swapSecond).restrict ((A₁ ×ˢ B₁) ×ˢ univ)).snd =
        (((μ.prod ν).prod (μ.prod ν)).restrict ((A₁ ×ˢ B₁) ×ˢ univ)).snd :=
      Measure.ext_prod fun {A₂ B₂} hA₂ hB₂ ↦ by
        simp only [hm_apply _ _ (hA₂.prod hB₂)]; exact h1 hA₁ hB₁ hA₂ hB₂
    simpa only [hm_apply _ _ ht] using congrArg (fun m ↦ m t) hm_eq
  have hn_apply : ∀ (μ₀ : Measure ((X × Y) × (X × Y))) {u : Set (X × Y)}, MeasurableSet u →
      (μ₀.restrict (univ ×ˢ t)).fst u = μ₀ (u ×ˢ t) := fun μ₀ u hu ↦ by
    rw [Measure.fst_apply hu, Measure.restrict_apply (measurable_fst hu)]
    congr 1; ext ⟨_, _⟩; simp
  have hn_eq : ((((μ.prod ν).prod (μ.prod ν)).map swapSecond).restrict (univ ×ˢ t)).fst =
      (((μ.prod ν).prod (μ.prod ν)).restrict (univ ×ˢ t)).fst :=
    Measure.ext_prod fun {A₁ B₁} hA₁ hB₁ ↦ by
      simp only [hn_apply _ (hA₁.prod hB₁)]; exact h2 hA₁ hB₁
  simpa only [hn_apply _ hs] using congrArg (fun m ↦ m s) hn_eq

private def proj₁₁ {X Y : Type*} (w : (X × Y) × (X × Y)) : X × Y := w.1

private def proj₂₂ {X Y : Type*} (w : (X × Y) × (X × Y)) : X × Y := w.2

private def proj₁₂ {X Y : Type*} (w : (X × Y) × (X × Y)) : X × Y := (w.1.1, w.2.2)

private def proj₂₁ {X Y : Type*} (w : (X × Y) × (X × Y)) : X × Y := (w.2.1, w.1.2)

private lemma measurable_proj₁₁ : Measurable (proj₁₁ (X := X) (Y := Y)) := measurable_fst

private lemma measurable_proj₂₂ : Measurable (proj₂₂ (X := X) (Y := Y)) := measurable_snd

private lemma measurable_proj₁₂ : Measurable (proj₁₂ (X := X) (Y := Y)) := by
  unfold proj₁₂; fun_prop

private lemma measurable_proj₂₁ : Measurable (proj₂₁ (X := X) (Y := Y)) := by
  unfold proj₂₁; fun_prop

/-- Each of the four corner pushforwards of a restriction of `(μ.prod ν).prod (μ.prod ν)` is
dominated by `μ.prod ν`. -/
private lemma corner_map_restrict_le_prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : Set ((X × Y) × (X × Y))) :
    (((μ.prod ν).prod (μ.prod ν)).restrict Q).map proj₁₁ ≤ μ.prod ν ∧
      (((μ.prod ν).prod (μ.prod ν)).restrict Q).map proj₂₂ ≤ μ.prod ν ∧
      (((μ.prod ν).prod (μ.prod ν)).restrict Q).map proj₁₂ ≤ μ.prod ν ∧
      (((μ.prod ν).prod (μ.prod ν)).restrict Q).map proj₂₁ ≤ μ.prod ν := by
  set Λ := (μ.prod ν).prod (μ.prod ν)
  have hle : Λ.restrict Q ≤ Λ := Measure.restrict_le_self
  have hswap := (measurePreserving_swapSecond (μ := μ) (ν := ν)).map_eq
  refine ⟨(Measure.map_mono hle measurable_proj₁₁).trans_eq (by change Λ.fst = _; simp [Λ]),
    (Measure.map_mono hle measurable_proj₂₂).trans_eq (by change Λ.snd = _; simp [Λ]), ?_, ?_⟩
  · refine (Measure.map_mono hle measurable_proj₁₂).trans_eq ?_
    change (Λ.map (proj₁₁ ∘ swapSecond)) = μ.prod ν
    rw [← Measure.map_map measurable_proj₁₁ swapSecond.measurable, hswap]
    change Λ.fst = μ.prod ν; simp [Λ]
  · refine (Measure.map_mono hle measurable_proj₂₁).trans_eq ?_
    change (Λ.map (proj₂₂ ∘ swapSecond)) = μ.prod ν
    rw [← Measure.map_map measurable_proj₂₂ swapSecond.measurable, hswap]
    change Λ.snd = μ.prod ν; simp [Λ]

/-- If `σ ≤ μ.prod ν` is supported on `S` (`σ Sᶜ = 0`) and `(R.rnDeriv (μ.prod ν) z).toReal ≥ c⁻¹`
on `S` for `c > 0`, then `(σ.rnDeriv R z).toReal` vanishes outside `S` and is bounded by `c`
`R`-almost everywhere. -/
private lemma rnDeriv_toReal_supported_and_le {R σ : Measure (X × Y)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure R]
    (hRμν : R ≪ μ.prod ν) (hμνR : μ.prod ν ≪ R) (hσ_le : σ ≤ μ.prod ν)
    {S : Set (X × Y)} (hS : MeasurableSet S) (hσS : σ Sᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hSc : ∀ z ∈ S, c⁻¹ ≤ (R.rnDeriv (μ.prod ν) z).toReal) :
    ∀ᵐ z ∂R, (z ∉ S → (σ.rnDeriv R z).toReal = 0) ∧ (σ.rnDeriv R z).toReal ≤ c := by
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le (μ.prod ν) hσ_le
  have hσR : σ ≪ R := (Measure.absolutelyContinuous_of_le hσ_le).trans hμνR
  have hzero_ae : ∀ᵐ z ∂R, z ∈ Sᶜ → σ.rnDeriv R z = 0 :=
    (setLIntegral_eq_zero_iff hS.compl (Measure.measurable_rnDeriv σ R)).1
      ((Measure.setLIntegral_rnDeriv hσR Sᶜ).trans hσS)
  filter_upwards [hzero_ae, hRμν.ae_le (Measure.rnDeriv_mul_rnDeriv hσR),
    hRμν.ae_le (Measure.rnDeriv_le_one_of_le hσ_le)] with z hz0 hcz h1z
  by_cases hzS : z ∈ S
  · refine ⟨fun hnot ↦ absurd hzS hnot, ?_⟩
    have hcz' : σ.rnDeriv R z * R.rnDeriv (μ.prod ν) z = σ.rnDeriv (μ.prod ν) z := hcz
    have hprod_le : (σ.rnDeriv R z).toReal * (R.rnDeriv (μ.prod ν) z).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (hcz'.trans_le h1z)
    have hmul_le : (σ.rnDeriv R z).toReal * c⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hSc z hzS) ENNReal.toReal_nonneg).trans hprod_le
    have := mul_le_mul_of_nonneg_right hmul_le hc.le
    rwa [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one, one_mul] at this
  · have h0 : (σ.rnDeriv R z).toReal = 0 := by rw [hz0 hzS, ENNReal.toReal_zero]
    exact ⟨fun _ ↦ h0, h0 ▸ hc.le⟩

/-- Four-corner signed perturbation coupling: if `g` equals `(π.rnDeriv R).toReal + t * δ` and
`0 ≤ g` `R`-a.e., then `R.withDensity (ENNReal.ofReal ∘ g)` is a coupling of `μ` and `ν`. -/
private lemma isCoupling_withDensity_fourCorner_perturbation
    {R π : Measure (X × Y)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure R]
    (hπ : IsCoupling π μ ν) (hπR : π ≪ R)
    {η : Measure ((X × Y) × (X × Y))} [IsFiniteMeasure η]
    (h11 : η.map proj₁₁ ≪ R) (h22 : η.map proj₂₂ ≪ R)
    (h12 : η.map proj₁₂ ≪ R) (h21 : η.map proj₂₁ ≪ R)
    {t : ℝ} {g : X × Y → ℝ}
    (hge : ∀ᵐ z ∂R, g z = (π.rnDeriv R z).toReal + t *
      (((η.map proj₁₂).rnDeriv R z).toReal + ((η.map proj₂₁).rnDeriv R z).toReal -
        ((η.map proj₁₁).rnDeriv R z).toReal - ((η.map proj₂₂).rnDeriv R z).toReal))
    (hg0 : ∀ᵐ z ∂R, 0 ≤ g z) :
    IsCoupling (R.withDensity fun z ↦ ENNReal.ofReal (g z)) μ ν := by
  have := hπ.isFiniteMeasure
  set σ₁₁ := η.map proj₁₁; set σ₂₂ := η.map proj₂₂
  set σ₁₂ := η.map proj₁₂; set σ₂₁ := η.map proj₂₁
  have hint_g : Integrable g R := ((Measure.integrable_toReal_rnDeriv (μ := π) (ν := R)).add <|
    ((((Measure.integrable_toReal_rnDeriv (μ := σ₁₂) (ν := R)).add
      (Measure.integrable_toReal_rnDeriv (μ := σ₂₁) (ν := R))).sub
      (Measure.integrable_toReal_rnDeriv (μ := σ₁₁) (ν := R))).sub
      (Measure.integrable_toReal_rnDeriv (μ := σ₂₂) (ν := R))).const_mul t).congr
        (hge.mono fun _ hz ↦ hz.symm)
  have hwd_eq : ∀ {C : Set (X × Y)}, MeasurableSet C →
      (R.withDensity fun z ↦ ENNReal.ofReal (g z)) C =
        ENNReal.ofReal (π.real C + t * (σ₁₂.real C + σ₂₁.real C - σ₁₁.real C - σ₂₂.real C)) := by
    intro C hC
    rw [withDensity_apply _ hC, ← ofReal_integral_eq_lintegral_ofReal hint_g.integrableOn
      (ae_restrict_of_ae hg0), setIntegral_congr_ae hC (hge.mono fun _ hz _ ↦ hz)]
    congr 1
    have iπ : IntegrableOn (fun z ↦ (π.rnDeriv R z).toReal) C R :=
      (Measure.integrable_toReal_rnDeriv (μ := π) (ν := R)).integrableOn
    have i12 : IntegrableOn (fun z ↦ (σ₁₂.rnDeriv R z).toReal) C R :=
      (Measure.integrable_toReal_rnDeriv (μ := σ₁₂) (ν := R)).integrableOn
    have i21 : IntegrableOn (fun z ↦ (σ₂₁.rnDeriv R z).toReal) C R :=
      (Measure.integrable_toReal_rnDeriv (μ := σ₂₁) (ν := R)).integrableOn
    have i11 : IntegrableOn (fun z ↦ (σ₁₁.rnDeriv R z).toReal) C R :=
      (Measure.integrable_toReal_rnDeriv (μ := σ₁₁) (ν := R)).integrableOn
    have i22 : IntegrableOn (fun z ↦ (σ₂₂.rnDeriv R z).toReal) C R :=
      (Measure.integrable_toReal_rnDeriv (μ := σ₂₂) (ν := R)).integrableOn
    have i1221 : IntegrableOn (fun z ↦ (σ₁₂.rnDeriv R z).toReal + (σ₂₁.rnDeriv R z).toReal) C R :=
      i12.add i21
    have i122111 : IntegrableOn (fun z ↦ (σ₁₂.rnDeriv R z).toReal + (σ₂₁.rnDeriv R z).toReal -
        (σ₁₁.rnDeriv R z).toReal) C R := i1221.sub i11
    have i_all : IntegrableOn (fun z ↦ (σ₁₂.rnDeriv R z).toReal + (σ₂₁.rnDeriv R z).toReal -
        (σ₁₁.rnDeriv R z).toReal - (σ₂₂.rnDeriv R z).toReal) C R := i122111.sub i22
    rw [integral_add iπ (i_all.const_mul t), integral_const_mul,
      integral_sub i122111 i22, integral_sub i1221 i11, integral_add i12 i21,
      Measure.setIntegral_toReal_rnDeriv hπR C, Measure.setIntegral_toReal_rnDeriv h12 C,
      Measure.setIntegral_toReal_rnDeriv h21 C, Measure.setIntegral_toReal_rnDeriv h11 C,
      Measure.setIntegral_toReal_rnDeriv h22 C]
  refine isCoupling_of_measure_prod_univ_of_measure_univ_prod (fun s hs ↦ ?_) (fun u hu ↦ ?_)
  · rw [hwd_eq (hs.prod MeasurableSet.univ)]
    have hc12 : σ₁₂ (s ×ˢ univ) = σ₁₁ (s ×ˢ univ) := by
      rw [Measure.map_apply measurable_proj₁₂ (hs.prod MeasurableSet.univ),
        Measure.map_apply measurable_proj₁₁ (hs.prod MeasurableSet.univ)]; rfl
    have hc21 : σ₂₁ (s ×ˢ univ) = σ₂₂ (s ×ˢ univ) := by
      rw [Measure.map_apply measurable_proj₂₁ (hs.prod MeasurableSet.univ),
        Measure.map_apply measurable_proj₂₂ (hs.prod MeasurableSet.univ)]; rfl
    simp only [measureReal_def, hc12, hc21, hπ.measure_prod_univ hs]
    rw [show (σ₁₁ (s ×ˢ univ)).toReal + (σ₂₂ (s ×ˢ univ)).toReal -
      (σ₁₁ (s ×ˢ univ)).toReal - (σ₂₂ (s ×ˢ univ)).toReal = 0 by ring,
      mul_zero, add_zero, ENNReal.ofReal_toReal (measure_ne_top μ s)]
  · rw [hwd_eq (MeasurableSet.univ.prod hu)]
    have hc12 : σ₁₂ (univ ×ˢ u) = σ₂₂ (univ ×ˢ u) := by
      rw [Measure.map_apply measurable_proj₁₂ (MeasurableSet.univ.prod hu),
        Measure.map_apply measurable_proj₂₂ (MeasurableSet.univ.prod hu)]; rfl
    have hc21 : σ₂₁ (univ ×ˢ u) = σ₁₁ (univ ×ˢ u) := by
      rw [Measure.map_apply measurable_proj₂₁ (MeasurableSet.univ.prod hu),
        Measure.map_apply measurable_proj₁₁ (MeasurableSet.univ.prod hu)]; rfl
    simp only [measureReal_def, hc12, hc21, hπ.measure_univ_prod hu]
    rw [show (σ₂₂ (univ ×ˢ u)).toReal + (σ₁₁ (univ ×ˢ u)).toReal -
      (σ₁₁ (univ ×ˢ u)).toReal - (σ₂₂ (univ ×ˢ u)).toReal = 0 by ring,
      mul_zero, add_zero, ENNReal.ofReal_toReal (measure_ne_top ν u)]

/-- For a coupling `π ≪ μ.prod ν` of probability measures `μ` and `ν`, almost every vertical and
horizontal fiber where `π.rnDeriv (μ.prod ν) > 0` has positive marginal measure. -/
private lemma ae_measure_fiber_rnDeriv_pos [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (X × Y)} (hπ : IsCoupling π μ ν) (hπ_ac : π ≪ μ.prod ν) :
    (∀ᵐ x ∂μ, 0 < ν {y | 0 < π.rnDeriv (μ.prod ν) (x, y)}) ∧
      (∀ᵐ y ∂ν, 0 < μ {x | 0 < π.rnDeriv (μ.prod ν) (x, y)}) := by
  have := hπ.isProbabilityMeasure
  set p := π.rnDeriv (μ.prod ν)
  have hp_meas : Measurable p := Measure.measurable_rnDeriv π (μ.prod ν)
  constructor
  · set S : Set X := {x | ν {y | 0 < p (x, y)} = 0}
    have hS : MeasurableSet S :=
      (measurable_measure_prodMk_left (measurableSet_lt measurable_const hp_meas))
        (measurableSet_singleton 0)
    suffices hμS : μ S = 0 by
      rw [eventually_iff_exists_mem]
      exact ⟨Sᶜ, mem_ae_iff.2 (by simpa using hμS), fun _ hx ↦ pos_iff_ne_zero.2 hx⟩
    rw [← hπ.measure_prod_univ hS, ← Measure.setLIntegral_rnDeriv hπ_ac (S ×ˢ univ),
      ← Measure.restrict_prod_eq_prod_univ S, lintegral_prod _ hp_meas.aemeasurable]
    refine (lintegral_eq_zero_iff (hp_meas.lintegral_prod_right')).2 ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    have hx' : ν {y | 0 < p (x, y)} = 0 := hx
    exact (lintegral_eq_zero_iff (f := fun y ↦ p (x, y)) (hp_meas.comp measurable_prodMk_left)).2
      (eventuallyEq_iff_exists_mem.2 ⟨{y | 0 < p (x, y)}ᶜ, mem_ae_iff.2 (by simpa using hx'),
        fun _ hy ↦ nonpos_iff_eq_zero.1 (not_lt.1 hy)⟩)
  · set T : Set Y := {y | μ {x | 0 < p (x, y)} = 0}
    have hT : MeasurableSet T :=
      (measurable_measure_prodMk_right (measurableSet_lt measurable_const hp_meas))
        (measurableSet_singleton 0)
    suffices hνT : ν T = 0 by
      rw [eventually_iff_exists_mem]
      exact ⟨Tᶜ, mem_ae_iff.2 (by simpa using hνT), fun _ hy ↦ pos_iff_ne_zero.2 hy⟩
    have hunivT : (μ.prod ν).restrict (univ ×ˢ T) = μ.prod (ν.restrict T) := by
      rw [← Measure.prod_restrict univ T, Measure.restrict_univ]
    rw [← hπ.measure_univ_prod hT, ← Measure.setLIntegral_rnDeriv hπ_ac (univ ×ˢ T), hunivT,
      lintegral_prod_symm _ hp_meas.aemeasurable]
    refine (lintegral_eq_zero_iff (hp_meas.lintegral_prod_left')).2 ?_
    filter_upwards [ae_restrict_mem hT] with y hy
    have hy' : μ {x | 0 < p (x, y)} = 0 := hy
    exact (lintegral_eq_zero_iff (f := fun x ↦ p (x, y)) (hp_meas.comp measurable_prodMk_right)).2
      (eventuallyEq_iff_exists_mem.2 ⟨{x | 0 < p (x, y)}ᶜ, mem_ae_iff.2 (by simpa using hy'),
        fun _ hx ↦ nonpos_iff_eq_zero.1 (not_lt.1 hx)⟩)

private def refBand (R : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) (r : ℕ) : Set (X × Y) :=
  {z | ((r : ℝ) + 1)⁻¹ ≤ (R.rnDeriv (μ.prod ν) z).toReal ∧
    (R.rnDeriv (μ.prod ν) z).toReal ≤ (r : ℝ) + 1}

private def jointBand (R π : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) (m : ℕ) :
    Set (X × Y) :=
  refBand R μ ν m ∩
    {z | ((m : ℝ) + 1)⁻¹ ≤ (π.rnDeriv R z).toReal ∧ (π.rnDeriv R z).toReal ≤ (m : ℝ) + 1}

private lemma measurableSet_refBand (R : Measure (X × Y)) (r : ℕ) :
    MeasurableSet (refBand R μ ν r) := by
  have hm := (Measure.measurable_rnDeriv R (μ.prod ν)).ennreal_toReal
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

private lemma measurableSet_jointBand (R π : Measure (X × Y)) (m : ℕ) :
    MeasurableSet (jointBand R π μ ν m) := by
  have hm := (Measure.measurable_rnDeriv π R).ennreal_toReal
  exact (measurableSet_refBand R m).inter
    ((measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const))

private lemma exists_nat_band_of_pos {u : ℝ} (hu : 0 < u) :
    ∃ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ u ∧ u ≤ (n : ℝ) + 1 := by
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge u
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge u⁻¹
  refine ⟨max n₁ n₂, ?_, ?_⟩
  · rw [inv_le_comm₀ (by positivity) hu]
    linarith [show (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) from Nat.cast_le.2 (le_max_right n₁ n₂)]
  · linarith [show (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) from Nat.cast_le.2 (le_max_left n₁ n₂)]

private lemma ae_mem_iUnion_refBand {R : Measure (X × Y)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsFiniteMeasure R] (hμνR : μ.prod ν ≪ R) :
    ∀ᵐ z ∂μ.prod ν, z ∈ ⋃ r : ℕ, refBand R μ ν r := by
  filter_upwards [Measure.rnDeriv_pos' hμνR, Measure.rnDeriv_lt_top R (μ.prod ν)] with z hpos hlt
  obtain ⟨r, hr1, hr2⟩ := exists_nat_band_of_pos (ENNReal.toReal_pos hpos.ne' hlt.ne)
  exact mem_iUnion.2 ⟨r, hr1, hr2⟩

private lemma ae_imp_mem_iUnion_jointBand {R π : Measure (X × Y)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsFiniteMeasure R] [IsFiniteMeasure π] (hμνR : μ.prod ν ≪ R) :
    ∀ᵐ z ∂μ.prod ν, 0 < π.rnDeriv R z → z ∈ ⋃ m : ℕ, jointBand R π μ ν m := by
  filter_upwards [Measure.rnDeriv_pos' hμνR, Measure.rnDeriv_lt_top R (μ.prod ν),
    hμνR.ae_le (Measure.rnDeriv_lt_top π R)] with z hkpos hklt hdlt hdpos
  obtain ⟨n₁, hk1, hk2⟩ := exists_nat_band_of_pos (ENNReal.toReal_pos hkpos.ne' hklt.ne)
  obtain ⟨n₂, hd1, hd2⟩ := exists_nat_band_of_pos (ENNReal.toReal_pos hdpos.ne' hdlt.ne)
  set m := max n₁ n₂
  have hm1 : (n₁ : ℝ) + 1 ≤ (m : ℝ) + 1 := by gcongr; exact Nat.cast_le.2 (le_max_left n₁ n₂)
  have hm2 : (n₂ : ℝ) + 1 ≤ (m : ℝ) + 1 := by gcongr; exact Nat.cast_le.2 (le_max_right n₁ n₂)
  exact mem_iUnion.2 ⟨m, ⟨(inv_anti₀ (by positivity) hm1).trans hk1, hk2.trans hm1⟩,
    ⟨(inv_anti₀ (by positivity) hm2).trans hd1, hd2.trans hm2⟩⟩

/-- If `(μ.prod ν) {z | π.rnDeriv R z = 0} ≠ 0` under `R ~ μ.prod ν`, there exist band indices
`n, m, r : ℕ` giving a four-corner set of nonzero `((μ.prod ν).prod (μ.prod ν))`-measure. -/
private lemma exists_fourCorner_pos_band {R π : Measure (X × Y)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure R]
    (hRμν : R ≪ μ.prod ν) (hμνR : μ.prod ν ≪ R) (hπ : IsCoupling π μ ν) (hπR : π ≪ R)
    (hμνN_ne : (μ.prod ν) {z | π.rnDeriv R z = 0} ≠ 0) :
    ∃ n m r : ℕ, ((μ.prod ν).prod (μ.prod ν))
      {w | proj₁₁ w ∈ jointBand R π μ ν m ∧ proj₂₂ w ∈ jointBand R π μ ν m ∧
        proj₁₂ w ∈ {z | π.rnDeriv R z = 0} ∩ refBand R μ ν n ∧
        proj₂₁ w ∈ refBand R μ ν r} ≠ 0 := by
  have := hπ.isProbabilityMeasure
  set N : Set (X × Y) := {z | π.rnDeriv R z = 0}
  have hN : MeasurableSet N := (Measure.measurable_rnDeriv π R) (measurableSet_singleton 0)
  have hN_union : (μ.prod ν) (⋃ n : ℕ, N ∩ refBand R μ ν n) ≠ 0 := fun h0 ↦ by
    have hsub : N ⊆ (⋃ n : ℕ, N ∩ refBand R μ ν n) ∪ (⋃ n : ℕ, refBand R μ ν n)ᶜ := fun z hz ↦ by
      by_cases hzm : z ∈ ⋃ n : ℕ, refBand R μ ν n
      · obtain ⟨n, hn⟩ := mem_iUnion.1 hzm; exact Or.inl (mem_iUnion.2 ⟨n, hz, hn⟩)
      · exact Or.inr hzm
    exact hμνN_ne <| measure_mono_null hsub
      (measure_union_null h0 (mem_ae_iff.1 (ae_mem_iUnion_refBand hμνR)))
  obtain ⟨n, hn_ne⟩ : ∃ n : ℕ, (μ.prod ν) (N ∩ refBand R μ ν n) ≠ 0 := by
    by_contra! hall; exact hN_union (measure_iUnion_null hall)
  set Nn : Set (X × Y) := N ∩ refBand R μ ν n
  have hNn : MeasurableSet Nn := hN.inter (measurableSet_refBand R n)
  set Λ := (μ.prod ν).prod (μ.prod ν)
  set P : Set (X × Y) := {z | 0 < π.rnDeriv R z}
  have hP : MeasurableSet P := measurableSet_lt measurable_const (Measure.measurable_rnDeriv π R)
  have hp_iff : ∀ᵐ z ∂μ.prod ν, 0 < π.rnDeriv (μ.prod ν) z → z ∈ P := by
    filter_upwards [Measure.rnDeriv_mul_rnDeriv hπR] with z hcz hpz
    have hcz' : π.rnDeriv R z * R.rnDeriv (μ.prod ν) z = π.rnDeriv (μ.prod ν) z := hcz
    exact pos_iff_ne_zero.2 (left_ne_zero_of_mul (hcz'.trans_gt hpz).ne')
  obtain ⟨hfiber_x, hfiber_y⟩ := ae_measure_fiber_rnDeriv_pos hπ (hπR.trans hRμν)
  have hPx : ∀ᵐ x ∂μ, 0 < ν {y | (x, y) ∈ P} := by
    filter_upwards [hfiber_x, Measure.ae_ae_of_ae_prod hp_iff] with x hx hxp
    have hdiff : ν ({y | 0 < π.rnDeriv (μ.prod ν) (x, y)} \ {y | (x, y) ∈ P}) = 0 := by
      have hae_not : ({y | 0 < π.rnDeriv (μ.prod ν) (x, y)} \ {y | (x, y) ∈ P})ᶜ ∈ ae ν :=
        hxp.mono fun _ hy ⟨h1, h2⟩ ↦ h2 (hy h1)
      simpa only [compl_compl] using mem_ae_iff.1 hae_not
    have hsub_x : {y | 0 < π.rnDeriv (μ.prod ν) (x, y)} ⊆
        {y | (x, y) ∈ P} ∪ ({y | 0 < π.rnDeriv (μ.prod ν) (x, y)} \ {y | (x, y) ∈ P}) :=
      fun y hy ↦ by by_cases h : (x, y) ∈ P; exacts [Or.inl h, Or.inr ⟨hy, h⟩]
    exact hx.trans_le ((measure_mono hsub_x).trans
      ((measure_union_le _ _).trans_eq (by rw [hdiff, add_zero])))
  have hPy : ∀ᵐ y ∂ν, 0 < μ {x | (x, y) ∈ P} := by
    have hp_swap : ∀ᵐ z ∂ν.prod μ, 0 < π.rnDeriv (μ.prod ν) z.swap → z.swap ∈ P :=
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hp_iff
    filter_upwards [hfiber_y, Measure.ae_ae_of_ae_prod hp_swap] with y hy hyp
    have hdiff : μ ({x | 0 < π.rnDeriv (μ.prod ν) (x, y)} \ {x | (x, y) ∈ P}) = 0 := by
      have hae_not : ({x | 0 < π.rnDeriv (μ.prod ν) (x, y)} \ {x | (x, y) ∈ P})ᶜ ∈ ae μ :=
        hyp.mono fun _ hx ⟨h1, h2⟩ ↦ h2 (hx h1)
      simpa only [compl_compl] using mem_ae_iff.1 hae_not
    have hsub_y : {x | 0 < π.rnDeriv (μ.prod ν) (x, y)} ⊆
        {x | (x, y) ∈ P} ∪ ({x | 0 < π.rnDeriv (μ.prod ν) (x, y)} \ {x | (x, y) ∈ P}) :=
      fun x hx ↦ by by_cases h : (x, y) ∈ P; exacts [Or.inl h, Or.inr ⟨hx, h⟩]
    exact hy.trans_le ((measure_mono hsub_y).trans
      ((measure_union_le _ _).trans_eq (by rw [hdiff, add_zero])))
  set Qinf : Set ((X × Y) × (X × Y)) := {w | proj₁₁ w ∈ P ∧ proj₂₂ w ∈ P ∧ proj₁₂ w ∈ Nn}
  have hQinf_meas : MeasurableSet Qinf :=
    (measurable_proj₁₁ hP).inter ((measurable_proj₂₂ hP).inter (measurable_proj₁₂ hNn))
  have hΛ_Qinf_ne : Λ Qinf ≠ 0 := by
    have hswap_mp := measurePreserving_swapSecond (μ := μ) (ν := ν)
    rw [← hswap_mp.measure_preimage hQinf_meas.nullMeasurableSet]
    have hpre_eq : swapSecond ⁻¹' Qinf =
        {w : (X × Y) × (X × Y) | w.1 ∈ Nn ∧ (w.1.1, w.2.2) ∈ P ∧ (w.2.1, w.1.2) ∈ P} := by
      ext ⟨⟨_, _⟩, ⟨_, _⟩⟩
      simp only [mem_preimage, Qinf, swapSecond, MeasurableEquiv.coe_mk,
        proj₁₁, proj₂₂, proj₁₂, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
    have hpre_meas : MeasurableSet
        {w : (X × Y) × (X × Y) | w.1 ∈ Nn ∧ (w.1.1, w.2.2) ∈ P ∧ (w.2.1, w.1.2) ∈ P} :=
      hpre_eq ▸ hswap_mp.measurable hQinf_meas
    rw [hpre_eq, Measure.prod_apply hpre_meas]
    intro h0
    rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left hpre_meas)] at h0
    have hae_prod_pos : ∀ᵐ z₁ ∂μ.prod ν,
        0 < (μ.prod ν) ({x₂ | (x₂, z₁.2) ∈ P} ×ˢ {y₁ | (z₁.1, y₁) ∈ P}) := by
      filter_upwards [ae_of_ae_fst (ν := ν) hPx, ae_of_ae_snd (μ := μ) hPy] with ⟨_, _⟩ hx₁ hy₂
      rw [Measure.prod_prod]; exact ENNReal.mul_pos hy₂.ne' hx₁.ne'
    have hNn_zero : Nnᶜ ∈ ae (μ.prod ν) := by
      filter_upwards [h0, hae_prod_pos] with ⟨x₁, y₂⟩ hz0 hpos hzNn
      have hsec : Prod.mk (x₁, y₂) ⁻¹'
          {w : (X × Y) × (X × Y) | w.1 ∈ Nn ∧ (w.1.1, w.2.2) ∈ P ∧ (w.2.1, w.1.2) ∈ P} =
          {x₂ | (x₂, y₂) ∈ P} ×ˢ {y₁ | (x₁, y₁) ∈ P} := by
        ext ⟨_, _⟩; simp only [mem_preimage, Set.mem_ofPred_eq, mem_prod, hzNn, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
      rw [Pi.zero_apply, hsec] at hz0; exact hpos.ne' hz0
    exact hn_ne (by simpa only [compl_compl] using mem_ae_iff.1 hNn_zero)
  set Q : ℕ × ℕ × ℕ → Set ((X × Y) × (X × Y)) := fun ⟨m₁, m₂, r⟩ ↦
    {w | proj₁₁ w ∈ jointBand R π μ ν m₁ ∧ proj₂₂ w ∈ jointBand R π μ ν m₂ ∧
      proj₁₂ w ∈ Nn ∧ proj₂₁ w ∈ refBand R μ ν r}
  have hΛ_union_ne : Λ (⋃ idx, Q idx) ≠ 0 := fun h0 ↦ by
    have hjb := ae_imp_mem_iUnion_jointBand (π := π) hμνR
    have h21_ae : ∀ᵐ w ∂Λ, proj₂₁ w ∈ ⋃ r : ℕ, refBand R μ ν r :=
      (Measure.quasiMeasurePreserving_snd.comp
        (measurePreserving_swapSecond (μ := μ) (ν := ν)).quasiMeasurePreserving).ae
        (ae_mem_iUnion_refBand hμνR)
    have h0_ae : (⋃ idx, Q idx)ᶜ ∈ ae Λ := mem_ae_iff.2 (by simpa only [compl_compl] using h0)
    have hae_not_Qinf : Qinfᶜ ∈ ae Λ := by
      filter_upwards [h0_ae, Measure.quasiMeasurePreserving_fst.ae hjb,
        Measure.quasiMeasurePreserving_snd.ae hjb, h21_ae]
        with w hw_not h11w h22w h21w ⟨hp1, hp2, hnn⟩
      obtain ⟨m₁, hm₁⟩ := mem_iUnion.1 (h11w hp1)
      obtain ⟨m₂, hm₂⟩ := mem_iUnion.1 (h22w hp2)
      obtain ⟨r, hr⟩ := mem_iUnion.1 h21w
      exact hw_not (mem_iUnion.2 ⟨⟨m₁, m₂, r⟩, hm₁, hm₂, hnn, hr⟩)
    exact hΛ_Qinf_ne (by simpa only [compl_compl] using mem_ae_iff.1 hae_not_Qinf)
  obtain ⟨⟨m₁, m₂, r⟩, hQpos⟩ : ∃ idx, Λ (Q idx) ≠ 0 := by
    by_contra! hall; exact hΛ_union_ne (measure_iUnion_null hall)
  refine ⟨n, max m₁ m₂, r, fun h0 ↦ hQpos (measure_mono_null ?_ h0)⟩
  have hjb_mono : ∀ {k l : ℕ}, k ≤ l → jointBand R π μ ν k ⊆ jointBand R π μ ν l := by
    intro k l hkl z ⟨⟨hk1, hk2⟩, ⟨hd1, hd2⟩⟩
    have hle : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by gcongr
    have hinv : ((l : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hle
    exact ⟨⟨hinv.trans hk1, hk2.trans hle⟩, ⟨hinv.trans hd1, hd2.trans hle⟩⟩
  exact fun _ ⟨h1, h2, h3, h4⟩ ↦
    ⟨hjb_mono (le_max_left m₁ m₂) h1, hjb_mono (le_max_right m₁ m₂) h2, h3, h4⟩

/-- Any nonnegative perturbation `g_raw` of `(π.rnDeriv R).toReal` by a coupling density difference
bounded above by `(π.rnDeriv R).toReal + C` yields a coupling `γ` with `klDiv γ R ≠ ∞`. -/
private lemma isCoupling_and_klDiv_ne_top_of_perturbation {R π : Measure (X × Y)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure R]
    (hπ : IsCoupling π μ ν) (hπR : π ≪ R)
    (hπkl : Integrable (fun z ↦ klFun (π.rnDeriv R z).toReal) R)
    {η : Measure ((X × Y) × (X × Y))} [IsFiniteMeasure η]
    (h11_ac : η.map proj₁₁ ≪ R) (h22_ac : η.map proj₂₂ ≪ R)
    (h12_ac : η.map proj₁₂ ≪ R) (h21_ac : η.map proj₂₁ ≪ R)
    {t C : ℝ} (hC : 0 ≤ C) {g_raw : X × Y → ℝ}
    (hg_meas : Measurable g_raw)
    (hg_def : ∀ z, g_raw z = (π.rnDeriv R z).toReal + t *
      (((η.map proj₁₂).rnDeriv R z).toReal + ((η.map proj₂₁).rnDeriv R z).toReal -
        ((η.map proj₁₁).rnDeriv R z).toReal - ((η.map proj₂₂).rnDeriv R z).toReal))
    (hg_bounds : ∀ᵐ z ∂R, 0 ≤ g_raw z ∧ g_raw z ≤ (π.rnDeriv R z).toReal + C) :
    let γ := R.withDensity fun z ↦ ENNReal.ofReal (max 0 (g_raw z))
    IsCoupling γ μ ν ∧ γ ≪ R ∧
      ((fun z ↦ (γ.rnDeriv R z).toReal) =ᵐ[R] g_raw) ∧
      Integrable (fun z ↦ klFun (γ.rnDeriv R z).toReal) R ∧
      klDiv γ R ≠ ∞ := by
  have := hπ.isFiniteMeasure
  intro γ
  have hg_max_meas : Measurable fun z ↦ max 0 (g_raw z) := measurable_const.max hg_meas
  have hg_eq : ∀ᵐ z ∂R, max 0 (g_raw z) = g_raw z := hg_bounds.mono fun _ hz ↦ max_eq_right hz.1
  have hγ_coup : IsCoupling γ μ ν :=
    isCoupling_withDensity_fourCorner_perturbation hπ hπR h11_ac h22_ac h12_ac h21_ac
      (hg_eq.mono fun z hz ↦ hz.trans (hg_def z)) (ae_of_all _ fun _ ↦ le_max_left 0 _)
  have := hγ_coup.isFiniteMeasure
  have hγR : γ ≪ R := withDensity_absolutelyContinuous _ _
  have hγ_rn : (fun z ↦ (γ.rnDeriv R z).toReal) =ᵐ[R] g_raw := by
    filter_upwards [Measure.rnDeriv_withDensity R hg_max_meas.ennreal_ofReal, hg_eq] with z hz hgz
    rw [hz, ENNReal.toReal_ofReal (le_max_left 0 _), hgz]
  have hγ_kl_int : Integrable (fun z ↦ klFun (γ.rnDeriv R z).toReal) R := by
    have hdom : Integrable (fun z ↦ klFun (π.rnDeriv R z).toReal +
        Real.log 2 * (π.rnDeriv R z).toReal + 1 + 2⁻¹ * klFun (2 * C)) R :=
      ((hπkl.add ((Measure.integrable_toReal_rnDeriv (μ := π) (ν := R)).const_mul _)).add
        (integrable_const 1)).add (integrable_const _)
    refine hdom.mono' ((measurable_klFun.comp
        (Measure.measurable_rnDeriv γ R).ennreal_toReal).aestronglyMeasurable) ?_
    filter_upwards [hγ_rn, hg_bounds] with z hrz hbz
    rw [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg), hrz]
    exact klFun_le_of_le_add hbz.1 ENNReal.toReal_nonneg hC hbz.2
  exact ⟨hγ_coup, hγR, hγ_rn, hγ_kl_int,
    klDiv_ne_top hγR ((integrable_klFun_rnDeriv_iff hγR).1 hγ_kl_int)⟩

private lemma map_restrict_compl_eq_zero {Λ : Measure ((X × Y) × (X × Y))}
    {Q : Set ((X × Y) × (X × Y))} {p : (X × Y) × (X × Y) → X × Y} (hp : Measurable p)
    {S : Set (X × Y)} (hS : MeasurableSet S) (hQ : ∀ w ∈ Q, p w ∈ S) :
    ((Λ.restrict Q).map p) Sᶜ = 0 := by
  rw [Measure.map_apply hp hS.compl, Measure.restrict_apply (hp hS.compl)]
  convert measure_empty (μ := Λ)
  ext w; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false,
    not_and]
  exact fun hnot hw ↦ hnot (hQ w hw)

/-- **Strict positivity of the Schrödinger minimizer's density.** Let `μ` and `ν` be probability
measures, let `R` be a finite reference measure on `X × Y` mutually absolutely continuous with
`μ.prod ν`, and let `π` be a coupling of `μ` and `ν` attaining a finite Schrödinger value
`klDiv π R = schroedingerValue R μ ν ≠ ∞`. Then `0 < π.rnDeriv R z` for `R`-almost every `z`. -/
theorem ae_pos_rnDeriv_of_klDiv_eq_schroedingerValue {R π : Measure (X × Y)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure R]
    (hRμν : R ≪ μ.prod ν) (hμνR : μ.prod ν ≪ R) (hπ : IsCoupling π μ ν)
    (hval : klDiv π R = schroedingerValue R μ ν) (hfin : schroedingerValue R μ ν ≠ ∞) :
    ∀ᵐ z ∂R, 0 < π.rnDeriv R z := by
  have := hπ.isProbabilityMeasure
  have ⟨hπR, hπllr⟩ := klDiv_ne_top_iff.1 (hval ▸ hfin)
  have hπkl := (integrable_klFun_rnDeriv_iff hπR).2 hπllr
  set N : Set (X × Y) := {z | π.rnDeriv R z = 0}
  have hN : MeasurableSet N := (Measure.measurable_rnDeriv π R) (measurableSet_singleton 0)
  suffices hRN : R N = 0 by
    rw [eventually_iff_exists_mem]
    exact ⟨Nᶜ, mem_ae_iff.2 (by simpa using hRN), fun _ hz ↦ pos_iff_ne_zero.2 hz⟩
  by_contra hRN_ne
  obtain ⟨n, m, r, hQ₀_ne⟩ := exists_fourCorner_pos_band hRμν hμνR hπ hπR
    (fun h0 ↦ hRN_ne (hRμν h0))
  set Λ := (μ.prod ν).prod (μ.prod ν)
  set Q₀ : Set ((X × Y) × (X × Y)) :=
    {w | proj₁₁ w ∈ jointBand R π μ ν m ∧ proj₂₂ w ∈ jointBand R π μ ν m ∧
      proj₁₂ w ∈ N ∩ refBand R μ ν n ∧ proj₂₁ w ∈ refBand R μ ν r}
  set η : Measure ((X × Y) × (X × Y)) := Λ.restrict Q₀
  obtain ⟨h11_le, h22_le, h12_le, h21_le⟩ := corner_map_restrict_le_prod (μ := μ) (ν := ν) Q₀
  set σ₁₁ := η.map proj₁₁; set σ₂₂ := η.map proj₂₂
  set σ₁₂ := η.map proj₁₂; set σ₂₁ := η.map proj₂₁
  have h11_ac : σ₁₁ ≪ R := (Measure.absolutelyContinuous_of_le h11_le).trans hμνR
  have h22_ac : σ₂₂ ≪ R := (Measure.absolutelyContinuous_of_le h22_le).trans hμνR
  have h12_ac : σ₁₂ ≪ R := (Measure.absolutelyContinuous_of_le h12_le).trans hμνR
  have h21_ac : σ₂₁ ≪ R := (Measure.absolutelyContinuous_of_le h21_le).trans hμνR
  set M : ℝ := (m : ℝ) + 1
  have hM : 0 < M := by positivity
  have hb11 := rnDeriv_toReal_supported_and_le hRμν hμνR h11_le (measurableSet_jointBand R π m)
    (map_restrict_compl_eq_zero measurable_proj₁₁ (measurableSet_jointBand R π m)
      fun _ ⟨h1, _, _, _⟩ ↦ h1) hM fun _ hz ↦ hz.1.1
  have hb22 := rnDeriv_toReal_supported_and_le hRμν hμνR h22_le (measurableSet_jointBand R π m)
    (map_restrict_compl_eq_zero measurable_proj₂₂ (measurableSet_jointBand R π m)
      fun _ ⟨_, h2, _, _⟩ ↦ h2) hM fun _ hz ↦ hz.1.1
  have hb12 := rnDeriv_toReal_supported_and_le hRμν hμνR h12_le (measurableSet_refBand R n)
    (map_restrict_compl_eq_zero measurable_proj₁₂ (measurableSet_refBand R n)
      fun _ ⟨_, _, ⟨_, h3⟩, _⟩ ↦ h3) (by positivity : (0 : ℝ) < (n : ℝ) + 1) fun _ hz ↦ hz.1
  have hb21 := rnDeriv_toReal_supported_and_le hRμν hμνR h21_le (measurableSet_refBand R r)
    (map_restrict_compl_eq_zero measurable_proj₂₁ (measurableSet_refBand R r)
      fun _ ⟨_, _, _, h4⟩ ↦ h4) (by positivity : (0 : ℝ) < (r : ℝ) + 1) fun _ hz ↦ hz.1
  set ε : ℝ := (2 * M ^ 2)⁻¹
  have hε : 0 < ε := by positivity
  set g_raw : X × Y → ℝ := fun z ↦ (π.rnDeriv R z).toReal + ε *
    ((σ₁₂.rnDeriv R z).toReal + (σ₂₁.rnDeriv R z).toReal -
      (σ₁₁.rnDeriv R z).toReal - (σ₂₂.rnDeriv R z).toReal)
  have hg_meas : Measurable g_raw := (Measure.measurable_rnDeriv π R).ennreal_toReal.add <|
    ((((Measure.measurable_rnDeriv σ₁₂ R).ennreal_toReal.add
      (Measure.measurable_rnDeriv σ₂₁ R).ennreal_toReal).sub
      (Measure.measurable_rnDeriv σ₁₁ R).ennreal_toReal).sub
      (Measure.measurable_rnDeriv σ₂₂ R).ennreal_toReal).const_mul ε
  have hg_ae : ∀ᵐ z ∂R, 0 ≤ g_raw z ∧ g_raw z ≤ (π.rnDeriv R z).toReal +
      ε * (((n : ℝ) + 1) + ((r : ℝ) + 1)) := by
    filter_upwards [hb11, hb22, hb12, hb21] with z h11z h22z h12z h21z
    have n12 : 0 ≤ (σ₁₂.rnDeriv R z).toReal := ENNReal.toReal_nonneg
    have n21 : 0 ≤ (σ₂₁.rnDeriv R z).toReal := ENNReal.toReal_nonneg
    refine ⟨?_, ?_⟩
    · by_cases hz : z ∈ jointBand R π μ ν m
      · have hsum : (σ₁₁.rnDeriv R z).toReal + (σ₂₂.rnDeriv R z).toReal ≤ 2 * M := by
          linarith [h11z.2, h22z.2]
        have hε_mul : ε * ((σ₁₁.rnDeriv R z).toReal + (σ₂₂.rnDeriv R z).toReal) ≤ M⁻¹ :=
          (mul_le_mul_of_nonneg_left hsum hε.le).trans_eq (by dsimp only [ε]; field_simp)
        dsimp only [g_raw]; linarith [hz.2.1, mul_nonneg hε.le (add_nonneg n12 n21)]
      · dsimp only [g_raw]; rw [h11z.1 hz, h22z.1 hz]
        nlinarith [ENNReal.toReal_nonneg (a := π.rnDeriv R z)]
    · dsimp only [g_raw]
      have hdiff : (σ₁₂.rnDeriv R z).toReal + (σ₂₁.rnDeriv R z).toReal -
          (σ₁₁.rnDeriv R z).toReal - (σ₂₂.rnDeriv R z).toReal ≤ ((n : ℝ) + 1) + ((r : ℝ) + 1) := by
        linarith [h12z.2, h21z.2, ENNReal.toReal_nonneg (a := σ₁₁.rnDeriv R z),
          ENNReal.toReal_nonneg (a := σ₂₂.rnDeriv R z)]
      linarith [mul_le_mul_of_nonneg_left hdiff hε.le]
  obtain ⟨hγ_coup, _, _, _, hγ_fin⟩ := isCoupling_and_klDiv_ne_top_of_perturbation hπ hπR hπkl
    h11_ac h22_ac h12_ac h21_ac (by positivity) hg_meas (fun _ ↦ rfl) hg_ae
  set γ := R.withDensity fun z ↦ ENNReal.ofReal (max 0 (g_raw z))
  have hγN_zero : γ N = 0 :=
    measure_rnDeriv_eq_zero_of_klDiv_eq_schroedingerValue hπ hval hfin hγ_coup hγ_fin
  have hσ12_N : σ₁₂ N = Λ Q₀ := by
    rw [Measure.map_apply measurable_proj₁₂ hN, Measure.restrict_apply (measurable_proj₁₂ hN)]
    congr 1; ext w
    simp only [mem_inter_iff, mem_preimage, Q₀, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun ⟨_, _, ⟨hNw, _⟩, _⟩ ↦ hNw
  have hγN_ge : ENNReal.ofReal ε * σ₁₂ N ≤ γ N := by
    rw [← Measure.setLIntegral_rnDeriv h12_ac N, ← lintegral_const_mul _
      (Measure.measurable_rnDeriv σ₁₂ R), withDensity_apply _ hN]
    refine setLIntegral_mono_ae (measurable_const.max hg_meas).ennreal_ofReal.aemeasurable ?_
    filter_upwards [hb11, hb22, Measure.rnDeriv_lt_top σ₁₂ R] with z h11z h22z h12fin hzN
    have hd0 : (π.rnDeriv R z).toReal = 0 := by simp [N] at hzN; simp [hzN]
    have hz_not_jb : z ∉ jointBand R π μ ν m := fun hjb ↦ by
      linarith [hjb.2.1, show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]
    have hle_raw : ε * (σ₁₂.rnDeriv R z).toReal ≤ g_raw z := by
      dsimp only [g_raw]; rw [hd0, h11z.1 hz_not_jb, h22z.1 hz_not_jb]
      nlinarith [ENNReal.toReal_nonneg (a := σ₂₁.rnDeriv R z)]
    rw [← ENNReal.ofReal_toReal h12fin.ne, ← ENNReal.ofReal_mul hε.le]
    exact ENNReal.ofReal_le_ofReal (hle_raw.trans (le_max_right 0 _))
  exact mul_ne_zero (ENNReal.ofReal_pos.2 hε).ne' (hσ12_N ▸ hQ₀_ne)
    (nonpos_iff_eq_zero.1 (hγN_ge.trans_eq hγN_zero))

/-- **Mutual absolute continuity of the Schrödinger minimizer.** Under `R ~ μ.prod ν`, a coupling
`π` attaining a finite Schrödinger value satisfies `R ≪ π` (so `π` and `R` are mutually absolutely
continuous). -/
theorem absolutelyContinuous_of_klDiv_eq_schroedingerValue {R π : Measure (X × Y)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure R]
    (hRμν : R ≪ μ.prod ν) (hμνR : μ.prod ν ≪ R) (hπ : IsCoupling π μ ν)
    (hval : klDiv π R = schroedingerValue R μ ν) (hfin : schroedingerValue R μ ν ≠ ∞) :
    R ≪ π := by
  have := hπ.isProbabilityMeasure
  have hπR : π ≪ R := (klDiv_ne_top_iff.1 (hval ▸ hfin)).1
  have hpos := ae_pos_rnDeriv_of_klDiv_eq_schroedingerValue hRμν hμνR hπ hval hfin
  rw [← Measure.withDensity_rnDeriv_eq π R hπR]
  exact withDensity_absolutelyContinuous' (Measure.measurable_rnDeriv π R).aemeasurable
    (hpos.mono fun _ hz ↦ hz.ne')

/-! ### Step 2 & Step 3: Four-point log-density identity and additive potential splitting -/

/-- Integrability and four-corner identity for the linear variation
`∫ z, δ z * Gm.indicator h z ∂R` against a bounded measurable function `h` on `Gm`. -/
private lemma integral_fourCorner_indicator_lt_zero {R : Measure (X × Y)} [IsFiniteMeasure R]
    {Q : Set ((X × Y) × (X × Y))} (hQ_meas : MeasurableSet Q)
    {η : Measure ((X × Y) × (X × Y))} [IsFiniteMeasure η]
    (hη : η = ((μ.prod ν).prod (μ.prod ν)).restrict Q)
    (hQ_ne : ((μ.prod ν).prod (μ.prod ν)) Q ≠ 0)
    {Gm : Set (X × Y)} (hGm : MeasurableSet Gm)
    (hQ_sub : ∀ w ∈ Q, proj₁₁ w ∈ Gm ∧ proj₂₂ w ∈ Gm ∧ proj₁₂ w ∈ Gm ∧ proj₂₁ w ∈ Gm)
    {h : X × Y → ℝ} (hh_meas : Measurable h) {B : ℝ} (hB : ∀ z, |Gm.indicator h z| ≤ B)
    (hQ_lt : ∀ w ∈ Q, h (proj₁₂ w) + h (proj₂₁ w) < h (proj₁₁ w) + h (proj₂₂ w))
    (h11_ac : η.map proj₁₁ ≪ R) (h22_ac : η.map proj₂₂ ≪ R)
    (h12_ac : η.map proj₁₂ ≪ R) (h21_ac : η.map proj₂₁ ≪ R) :
    Integrable (fun z ↦ (((η.map proj₁₂).rnDeriv R z).toReal +
        ((η.map proj₂₁).rnDeriv R z).toReal -
        ((η.map proj₁₁).rnDeriv R z).toReal -
        ((η.map proj₂₂).rnDeriv R z).toReal) * Gm.indicator h z) R ∧
      ∫ z, (((η.map proj₁₂).rnDeriv R z).toReal +
        ((η.map proj₂₁).rnDeriv R z).toReal -
        ((η.map proj₁₁).rnDeriv R z).toReal -
        ((η.map proj₂₂).rnDeriv R z).toReal) * Gm.indicator h z ∂R < 0 := by
  set h_tr : X × Y → ℝ := Gm.indicator h
  have h_tr_meas : Measurable h_tr := hh_meas.indicator hGm
  have hi_term : ∀ (σ : Measure (X × Y)) [IsFiniteMeasure σ], σ ≪ R →
      Integrable (fun z ↦ (σ.rnDeriv R z).toReal * h_tr z) R := fun σ _ _ ↦
    (Measure.integrable_toReal_rnDeriv (μ := σ) (ν := R)).mul_bdd h_tr_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by simpa only [Real.norm_eq_abs] using hB z)
  have hi12 := hi_term (η.map proj₁₂) h12_ac
  have hi21 := hi_term (η.map proj₂₁) h21_ac
  have hi11 := hi_term (η.map proj₁₁) h11_ac
  have hi22 := hi_term (η.map proj₂₂) h22_ac
  have hi1221 : Integrable (fun z ↦ ((η.map proj₁₂).rnDeriv R z).toReal * h_tr z +
      ((η.map proj₂₁).rnDeriv R z).toReal * h_tr z) R := hi12.add hi21
  have hi122111 : Integrable (fun z ↦ ((η.map proj₁₂).rnDeriv R z).toReal * h_tr z +
      ((η.map proj₂₁).rnDeriv R z).toReal * h_tr z -
      ((η.map proj₁₁).rnDeriv R z).toReal * h_tr z) R := hi1221.sub hi11
  have hsplit : (fun z ↦ (((η.map proj₁₂).rnDeriv R z).toReal +
      ((η.map proj₂₁).rnDeriv R z).toReal - ((η.map proj₁₁).rnDeriv R z).toReal -
      ((η.map proj₂₂).rnDeriv R z).toReal) * h_tr z) = fun z ↦
      ((η.map proj₁₂).rnDeriv R z).toReal * h_tr z +
        ((η.map proj₂₁).rnDeriv R z).toReal * h_tr z -
        ((η.map proj₁₁).rnDeriv R z).toReal * h_tr z -
        ((η.map proj₂₂).rnDeriv R z).toReal * h_tr z := by
    ext z; ring
  have hint_tot : Integrable (fun z ↦ (((η.map proj₁₂).rnDeriv R z).toReal +
      ((η.map proj₂₁).rnDeriv R z).toReal - ((η.map proj₁₁).rnDeriv R z).toReal -
      ((η.map proj₂₂).rnDeriv R z).toReal) * h_tr z) R := by
    rw [hsplit]; exact hi122111.sub hi22
  refine ⟨hint_tot, ?_⟩
  rw [hsplit, integral_sub hi122111 hi22, integral_sub hi1221 hi11, integral_add hi12 hi21,
    integral_toReal_rnDeriv_mul h12_ac,
    integral_toReal_rnDeriv_mul h21_ac,
    integral_toReal_rnDeriv_mul h11_ac,
    integral_toReal_rnDeriv_mul h22_ac,
    integral_map measurable_proj₁₂.aemeasurable h_tr_meas.aestronglyMeasurable,
    integral_map measurable_proj₂₁.aemeasurable h_tr_meas.aestronglyMeasurable,
    integral_map measurable_proj₁₁.aemeasurable h_tr_meas.aestronglyMeasurable,
    integral_map measurable_proj₂₂.aemeasurable h_tr_meas.aestronglyMeasurable]
  have hc_int : ∀ (p : (X × Y) × (X × Y) → X × Y), Measurable p →
      Integrable (fun w ↦ h_tr (p w)) η := fun p hp ↦
    Integrable.of_bound (h_tr_meas.comp hp).aestronglyMeasurable B
      (ae_of_all _ fun w ↦ by simpa only [Real.norm_eq_abs] using hB (p w))
  have jc12 := hc_int proj₁₂ measurable_proj₁₂
  have jc21 := hc_int proj₂₁ measurable_proj₂₁
  have jc11 := hc_int proj₁₁ measurable_proj₁₁
  have jc22 := hc_int proj₂₂ measurable_proj₂₂
  have jc1221 : Integrable (fun w ↦ h_tr (proj₁₂ w) + h_tr (proj₂₁ w)) η := jc12.add jc21
  have jc122111 : Integrable (fun w ↦ h_tr (proj₁₂ w) + h_tr (proj₂₁ w) - h_tr (proj₁₁ w)) η :=
    jc1221.sub jc11
  rw [← integral_add jc12 jc21, ← integral_sub jc1221 jc11, ← integral_sub jc122111 jc22]
  set F : (X × Y) × (X × Y) → ℝ := fun w ↦
    h_tr (proj₁₂ w) + h_tr (proj₂₁ w) - h_tr (proj₁₁ w) - h_tr (proj₂₂ w)
  have hF_int : Integrable F η := jc122111.sub jc22
  have hF_neg : ∀ᵐ w ∂η, F w < 0 := by
    rw [hη]
    filter_upwards [ae_restrict_mem hQ_meas] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hQ_sub w hw
    have hlt := hQ_lt w hw
    dsimp only [F, h_tr]
    rw [indicator_of_mem h3, indicator_of_mem h4, indicator_of_mem h1, indicator_of_mem h2]
    linarith
  have hneg_pos : 0 < ∫ w, -F w ∂η := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (hF_neg.mono fun _ hw ↦ neg_nonneg.2 hw.le) hF_int.neg]
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have hmem : (Function.support fun w ↦ -F w)ᶜ ∈ ae η :=
      mem_ae_iff.2 (by simpa only [compl_compl] using h0)
    have h_ae : (Function.support fun w ↦ -F w) ∈ ae η :=
      hF_neg.mono fun _ hw ↦ neg_ne_zero.2 hw.ne
    have hempty : (∅ : Set ((X × Y) × (X × Y))) ∈ ae η := by
      simpa only [inter_compl_self] using inter_mem h_ae hmem
    exact hQ_ne (by simpa [hη] using mem_ae_iff.1 hempty)
  have : ∫ w, -F w ∂η = -∫ w, F w ∂η := integral_neg F
  linarith

/-- No four-corner bounded subset of `(X × Y) × (X × Y)` of nonzero `((μ.prod ν).prod (μ.prod ν))`
measure can satisfy `h (proj₁₂ w) + h (proj₂₁ w) < h (proj₁₁ w) + h (proj₂₂ w)` everywhere for
`h z = Real.log (π.rnDeriv R z).toReal`. -/
private lemma measure_fourCorner_log_lt_eq_zero {R π : Measure (X × Y)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure R]
    (hRμν : R ≪ μ.prod ν) (hμνR : μ.prod ν ≪ R) (hπ : IsCoupling π μ ν)
    (hval : klDiv π R = schroedingerValue R μ ν) (hfin : schroedingerValue R μ ν ≠ ∞) (m : ℕ) :
    ((μ.prod ν).prod (μ.prod ν))
      {w | proj₁₁ w ∈ jointBand R π μ ν m ∧ proj₂₂ w ∈ jointBand R π μ ν m ∧
        proj₁₂ w ∈ jointBand R π μ ν m ∧ proj₂₁ w ∈ jointBand R π μ ν m ∧
        Real.log (π.rnDeriv R (proj₁₂ w)).toReal + Real.log (π.rnDeriv R (proj₂₁ w)).toReal <
          Real.log (π.rnDeriv R (proj₁₁ w)).toReal +
            Real.log (π.rnDeriv R (proj₂₂ w)).toReal} = 0 := by
  have := hπ.isProbabilityMeasure
  have ⟨hπR, hπllr⟩ := klDiv_ne_top_iff.1 (hval ▸ hfin)
  have hπkl := (integrable_klFun_rnDeriv_iff hπR).2 hπllr
  set h : X × Y → ℝ := fun z ↦ Real.log (π.rnDeriv R z).toReal
  have hh_meas : Measurable h := (Measure.measurable_rnDeriv π R).ennreal_toReal.log
  set Gm := jointBand R π μ ν m; have hGm : MeasurableSet Gm := measurableSet_jointBand R π m
  set Λ := (μ.prod ν).prod (μ.prod ν)
  set Q : Set ((X × Y) × (X × Y)) :=
    {w | proj₁₁ w ∈ Gm ∧ proj₂₂ w ∈ Gm ∧ proj₁₂ w ∈ Gm ∧ proj₂₁ w ∈ Gm ∧
      h (proj₁₂ w) + h (proj₂₁ w) < h (proj₁₁ w) + h (proj₂₂ w)}
  have hQ_meas : MeasurableSet Q :=
    (measurable_proj₁₁ hGm).inter <| (measurable_proj₂₂ hGm).inter <|
      (measurable_proj₁₂ hGm).inter <| (measurable_proj₂₁ hGm).inter <|
        measurableSet_lt ((hh_meas.comp measurable_proj₁₂).add (hh_meas.comp measurable_proj₂₁))
          ((hh_meas.comp measurable_proj₁₁).add (hh_meas.comp measurable_proj₂₂))
  by_contra hQ_ne
  set η : Measure ((X × Y) × (X × Y)) := Λ.restrict Q
  obtain ⟨h11_le, h22_le, h12_le, h21_le⟩ := corner_map_restrict_le_prod (μ := μ) (ν := ν) Q
  set σ₁₁ := η.map proj₁₁; set σ₂₂ := η.map proj₂₂
  set σ₁₂ := η.map proj₁₂; set σ₂₁ := η.map proj₂₁
  have h11_ac : σ₁₁ ≪ R := (Measure.absolutelyContinuous_of_le h11_le).trans hμνR
  have h22_ac : σ₂₂ ≪ R := (Measure.absolutelyContinuous_of_le h22_le).trans hμνR
  have h12_ac : σ₁₂ ≪ R := (Measure.absolutelyContinuous_of_le h12_le).trans hμνR
  have h21_ac : σ₂₁ ≪ R := (Measure.absolutelyContinuous_of_le h21_le).trans hμνR
  set M : ℝ := (m : ℝ) + 1; have hM : 0 < M := by positivity
  have hb11 := rnDeriv_toReal_supported_and_le hRμν hμνR h11_le hGm
    (map_restrict_compl_eq_zero measurable_proj₁₁ hGm fun _ ⟨h1, _, _, _, _⟩ ↦ h1) hM
    fun _ hz ↦ hz.1.1
  have hb22 := rnDeriv_toReal_supported_and_le hRμν hμνR h22_le hGm
    (map_restrict_compl_eq_zero measurable_proj₂₂ hGm fun _ ⟨_, h2, _, _, _⟩ ↦ h2) hM
    fun _ hz ↦ hz.1.1
  have hb12 := rnDeriv_toReal_supported_and_le hRμν hμνR h12_le hGm
    (map_restrict_compl_eq_zero measurable_proj₁₂ hGm fun _ ⟨_, _, h3, _, _⟩ ↦ h3) hM
    fun _ hz ↦ hz.1.1
  have hb21 := rnDeriv_toReal_supported_and_le hRμν hμνR h21_le hGm
    (map_restrict_compl_eq_zero measurable_proj₂₁ hGm fun _ ⟨_, _, _, h4, _⟩ ↦ h4) hM
    fun _ hz ↦ hz.1.1
  set δ : X × Y → ℝ := fun z ↦ (σ₁₂.rnDeriv R z).toReal + (σ₂₁.rnDeriv R z).toReal -
    (σ₁₁.rnDeriv R z).toReal - (σ₂₂.rnDeriv R z).toReal
  have hδ_meas : Measurable δ :=
    (((Measure.measurable_rnDeriv σ₁₂ R).ennreal_toReal.add
      (Measure.measurable_rnDeriv σ₂₁ R).ennreal_toReal).sub
      (Measure.measurable_rnDeriv σ₁₁ R).ennreal_toReal).sub
      (Measure.measurable_rnDeriv σ₂₂ R).ennreal_toReal
  have hδ_ae : ∀ᵐ z ∂R, (z ∉ Gm → δ z = 0) ∧ |δ z| ≤ 2 * M := by
    filter_upwards [hb11, hb22, hb12, hb21] with z h11z h22z h12z h21z
    refine ⟨fun hz ↦ by dsimp only [δ]; rw [h11z.1 hz, h22z.1 hz, h12z.1 hz, h21z.1 hz]; ring, ?_⟩
    rw [abs_le]; dsimp only [δ]
    exact ⟨by linarith [h11z.2, h22z.2, ENNReal.toReal_nonneg (a := σ₁₂.rnDeriv R z),
      ENNReal.toReal_nonneg (a := σ₂₁.rnDeriv R z)],
      by linarith [h12z.2, h21z.2, ENNReal.toReal_nonneg (a := σ₁₁.rnDeriv R z),
      ENNReal.toReal_nonneg (a := σ₂₂.rnDeriv R z)]⟩
  set h_tr : X × Y → ℝ := Gm.indicator h
  have h_tr_bound : ∀ z, |h_tr z| ≤ Real.log M := fun z ↦ by
    dsimp only [h_tr]; by_cases hz : z ∈ Gm
    · rw [indicator_of_mem hz, abs_le]
      exact ⟨by simpa only [Real.log_inv] using Real.log_le_log (inv_pos.2 hM) hz.2.1,
        Real.log_le_log ((inv_pos.2 hM).trans_le hz.2.1) hz.2.2⟩
    · rw [indicator_of_notMem hz, abs_zero]
      exact Real.log_nonneg (by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) m])
  obtain ⟨hδh_int, h_lin_neg⟩ := integral_fourCorner_indicator_lt_zero hQ_meas rfl hQ_ne hGm
    (fun _ ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩) hh_meas h_tr_bound
    (fun _ ⟨_, _, _, _, hlt⟩ ↦ hlt) h11_ac h22_ac h12_ac h21_ac
  set J : ℝ := ∫ z, δ z * h_tr z ∂R; set K_quad : ℝ := 8 * M ^ 3 * R.real univ
  set t₀ : ℝ := min ((4 * M ^ 2)⁻¹) ((-J) / (2 * (K_quad + 1)))
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) (div_pos (neg_pos.2 h_lin_neg) (by positivity))
  set g_raw : X × Y → ℝ := fun z ↦ (π.rnDeriv R z).toReal + t₀ * δ z
  have hg_ae : ∀ᵐ z ∂R, (0 ≤ g_raw z ∧ g_raw z ≤ (π.rnDeriv R z).toReal + t₀ * (2 * M)) ∧
      (z ∈ Gm → (2 * M)⁻¹ ≤ g_raw z) := by
    filter_upwards [hδ_ae] with z ⟨hδ0, hδb⟩
    have htδ_lo : -(2 * M)⁻¹ ≤ t₀ * δ z := by
      have h1 : t₀ * (-(2 * M)) ≤ t₀ * δ z := mul_le_mul_of_nonneg_left (abs_le.1 hδb).1 ht₀_pos.le
      have h2 := mul_le_mul_of_nonneg_right
        (min_le_left ((4 * M ^ 2)⁻¹) ((-J) / (2 * (K_quad + 1)))) (by positivity : 0 ≤ 2 * M)
      linarith [show (4 * M ^ 2)⁻¹ * (2 * M) = (2 * M)⁻¹ by field_simp; ring]
    have hhi : g_raw z ≤ (π.rnDeriv R z).toReal + t₀ * (2 * M) := by
      dsimp only [g_raw]; linarith [mul_le_mul_of_nonneg_left (abs_le.1 hδb).2 ht₀_pos.le]
    refine ⟨⟨?_, hhi⟩, fun hz ↦ ?_⟩
    · by_cases hz : z ∈ Gm
      · dsimp only [g_raw]; linarith [hz.2.1, show (2 * M)⁻¹ ≤ M⁻¹ from inv_anti₀ hM (by linarith)]
      · dsimp only [g_raw]; rw [hδ0 hz, mul_zero, add_zero]; exact ENNReal.toReal_nonneg
    · dsimp only [g_raw]; linarith [hz.2.1, show M⁻¹ - (2 * M)⁻¹ = (2 * M)⁻¹ by field_simp; ring]
  have hg_meas : Measurable g_raw :=
    (Measure.measurable_rnDeriv π R).ennreal_toReal.add (hδ_meas.const_mul t₀)
  obtain ⟨hγ_coup, hγR, hγ_rn, hγ_kl_int, hγ_fin⟩ :=
    isCoupling_and_klDiv_ne_top_of_perturbation hπ hπR hπkl h11_ac h22_ac h12_ac h21_ac
      (by positivity) hg_meas (fun _ ↦ rfl) (hg_ae.mono fun _ hz ↦ hz.1)
  have := hγ_coup.isFiniteMeasure
  set γ := R.withDensity fun z ↦ ENNReal.ofReal (max 0 (g_raw z))
  have hpt_quad : (fun z ↦ klFun (γ.rnDeriv R z).toReal) ≤ᵐ[R]
      fun z ↦ klFun (π.rnDeriv R z).toReal + t₀ * (δ z * h_tr z) + t₀ ^ 2 * (8 * M ^ 3) := by
    filter_upwards [hγ_rn, hg_ae, hδ_ae] with z hrz hbz ⟨hδ0, hδb⟩
    have hrz' : (γ.rnDeriv R z).toReal = g_raw z := hrz
    rw [hrz']; by_cases hz : z ∈ Gm
    · have ha : 0 < (2 * M)⁻¹ := by positivity
      have hau : (2 * M)⁻¹ ≤ (π.rnDeriv R z).toReal := (inv_anti₀ hM (by linarith)).trans hz.2.1
      have hq := klFun_sub_klFun_le_quadratic ha hau (ha.trans_le (hbz.2 hz))
      have hdiff : g_raw z - (π.rnDeriv R z).toReal = t₀ * δ z := by dsimp only [g_raw]; ring
      have htr_eq : Real.log (π.rnDeriv R z).toReal = h_tr z := (indicator_of_mem hz h).symm
      rw [hdiff, htr_eq] at hq
      have hsq_le : (t₀ * δ z) ^ 2 / (2 * M)⁻¹ ≤ t₀ ^ 2 * (8 * M ^ 3) := by
        have hδ_sq : δ z ^ 2 ≤ (2 * M) ^ 2 := sq_le_sq' (abs_le.1 hδb).1 (abs_le.1 hδb).2
        calc (t₀ * δ z) ^ 2 / (2 * M)⁻¹
          _ = t₀ ^ 2 * (δ z ^ 2 * (2 * M)) := by field_simp
          _ ≤ t₀ ^ 2 * ((2 * M) ^ 2 * (2 * M)) := by gcongr
          _ = t₀ ^ 2 * (8 * M ^ 3) := by ring
      linarith [show t₀ * δ z * h_tr z = t₀ * (δ z * h_tr z) by ring]
    · have h0 : δ z = 0 := hδ0 hz
      have hraw_eq : g_raw z = (π.rnDeriv R z).toReal := by
        dsimp only [g_raw]; rw [h0, mul_zero, add_zero]
      rw [hraw_eq, h0, zero_mul, mul_zero, add_zero]
      linarith [show (0 : ℝ) ≤ t₀ ^ 2 * (8 * M ^ 3) by positivity]
  have hi_lin : Integrable (fun z ↦ t₀ * (δ z * h_tr z)) R := hδh_int.const_mul t₀
  have hi_12 : Integrable (fun z ↦ klFun (π.rnDeriv R z).toReal + t₀ * (δ z * h_tr z)) R :=
    hπkl.add hi_lin
  have hi_3 : Integrable (fun _ : X × Y ↦ t₀ ^ 2 * (8 * M ^ 3)) R := integrable_const _
  have hint_le := integral_mono_ae hγ_kl_int (hi_12.add hi_3) hpt_quad
  simp only [Pi.add_apply] at hint_le
  rw [← toReal_klDiv_eq_integral_klFun hγR, integral_add hi_12 hi_3, integral_add hπkl hi_lin,
    ← toReal_klDiv_eq_integral_klFun hπR, integral_const_mul, integral_const, smul_eq_mul,
    show R.real univ * (t₀ ^ 2 * (8 * M ^ 3)) = t₀ ^ 2 * K_quad by dsimp only [K_quad]; ring]
    at hint_le
  have hopt : (klDiv π R).toReal ≤ (klDiv γ R).toReal :=
    ENNReal.toReal_mono hγ_fin (hval.symm ▸ schroedingerValue_le_klDiv hγ_coup R)
  have htK : t₀ * K_quad ≤ -J / 2 := by
    have hK1 : 0 < 2 * (K_quad + 1) := by positivity
    nlinarith [ht₀_pos,
      (le_div_iff₀ hK1).1 (min_le_right ((4 * M ^ 2)⁻¹) ((-J) / (2 * (K_quad + 1))))]
  nlinarith [mul_le_mul_of_nonneg_left htK ht₀_pos.le, ht₀_pos, h_lin_neg, hint_le, hopt]

/-- Almost everywhere on `(X × Y) × (X × Y)` under `(μ.prod ν).prod (μ.prod ν)`, the log-density
`h z = Real.log (π.rnDeriv R z).toReal` satisfies the four-point additive identity
`h (x₁, y₁) + h (x₂, y₂) = h (x₁, y₂) + h (x₂, y₁)`. -/
private lemma ae_fourCorner_log_eq {R π : Measure (X × Y)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure R]
    (hRμν : R ≪ μ.prod ν) (hμνR : μ.prod ν ≪ R) (hπ : IsCoupling π μ ν)
    (hval : klDiv π R = schroedingerValue R μ ν) (hfin : schroedingerValue R μ ν ≠ ∞) :
    ∀ᵐ w ∂(μ.prod ν).prod (μ.prod ν),
      Real.log (π.rnDeriv R w.1).toReal + Real.log (π.rnDeriv R w.2).toReal =
        Real.log (π.rnDeriv R (w.1.1, w.2.2)).toReal +
          Real.log (π.rnDeriv R (w.2.1, w.1.2)).toReal := by
  have := hπ.isProbabilityMeasure
  set h : X × Y → ℝ := fun z ↦ Real.log (π.rnDeriv R z).toReal
  set Λ := (μ.prod ν).prod (μ.prod ν)
  have hpos_μν : ∀ᵐ z ∂μ.prod ν, 0 < π.rnDeriv R z :=
    hμνR.ae_le (ae_pos_rnDeriv_of_klDiv_eq_schroedingerValue hRμν hμνR hπ hval hfin)
  have hjb_μν : ∀ᵐ z ∂μ.prod ν, z ∈ ⋃ m : ℕ, jointBand R π μ ν m :=
    (ae_imp_mem_iUnion_jointBand (π := π) hμνR).mp (hpos_μν.mono fun _ hp himp ↦ himp hp)
  have hswap_qmp := (measurePreserving_swapSecond (μ := μ) (ν := ν)).quasiMeasurePreserving
  have hjb_mono : ∀ {k l : ℕ}, k ≤ l → jointBand R π μ ν k ⊆ jointBand R π μ ν l := by
    intro k l hkl z ⟨⟨hk1, hk2⟩, ⟨hd1, hd2⟩⟩
    have hle : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by gcongr
    have hinv : ((l : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hle
    exact ⟨⟨hinv.trans hk1, hk2.trans hle⟩, ⟨hinv.trans hd1, hd2.trans hle⟩⟩
  have h_not_lt : ∀ᵐ w ∂Λ, ¬ (h (proj₁₂ w) + h (proj₂₁ w) < h (proj₁₁ w) + h (proj₂₂ w)) := by
    have hall_m : ∀ m : ℕ, {w' | proj₁₁ w' ∈ jointBand R π μ ν m ∧
        proj₂₂ w' ∈ jointBand R π μ ν m ∧ proj₁₂ w' ∈ jointBand R π μ ν m ∧
        proj₂₁ w' ∈ jointBand R π μ ν m ∧
        h (proj₁₂ w') + h (proj₂₁ w') < h (proj₁₁ w') + h (proj₂₂ w')}ᶜ ∈ ae Λ :=
      fun m ↦ mem_ae_iff.2 (by
        simpa only [compl_compl] using measure_fourCorner_log_lt_eq_zero hRμν hμνR hπ hval hfin m)
    filter_upwards [ae_all_iff.2 hall_m, Measure.quasiMeasurePreserving_fst.ae hjb_μν,
      Measure.quasiMeasurePreserving_snd.ae hjb_μν,
      (Measure.quasiMeasurePreserving_fst.comp hswap_qmp).ae hjb_μν,
      (Measure.quasiMeasurePreserving_snd.comp hswap_qmp).ae hjb_μν]
      with w hwm h11 h22 h12 h21 hlt
    obtain ⟨m₁, hm₁⟩ := mem_iUnion.1 h11; obtain ⟨m₂, hm₂⟩ := mem_iUnion.1 h22
    obtain ⟨m₃, hm₃⟩ := mem_iUnion.1 h12; obtain ⟨m₄, hm₄⟩ := mem_iUnion.1 h21
    exact hwm (max (max m₁ m₂) (max m₃ m₄))
      ⟨hjb_mono ((le_max_left m₁ m₂).trans (le_max_left _ _)) hm₁,
        hjb_mono ((le_max_right m₁ m₂).trans (le_max_left _ _)) hm₂,
        hjb_mono ((le_max_left m₃ m₄).trans (le_max_right _ _)) hm₃,
        hjb_mono ((le_max_right m₃ m₄).trans (le_max_right _ _)) hm₄, hlt⟩
  filter_upwards [h_not_lt, hswap_qmp.ae h_not_lt] with w h1 h2
  exact le_antisymm (not_lt.1 h1) (not_lt.1 h2)

/-- **Additive potential splitting of the general Schrödinger minimizer.** Let `μ` on `X` and `ν` on
`Y` be probability measures, let `R` be a finite reference measure on `X × Y` mutually absolutely
continuous with `μ.prod ν`, and let `π` be a coupling of `μ` and `ν` attaining a finite Schrödinger
value `klDiv π R = schroedingerValue R μ ν ≠ ∞`. Then there exist measurable potentials `φ : X → ℝ`
and `ψ : Y → ℝ` such that `π.rnDeriv R z = ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2))` for `R`-almost
every `z`, and hence `π = R.withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2))`. -/
theorem exists_measurable_add_eq_ae_of_klDiv_eq_schroedingerValue {R π : Measure (X × Y)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure R]
    (hRμν : R ≪ μ.prod ν) (hμνR : μ.prod ν ≪ R) (hπ : IsCoupling π μ ν)
    (hval : klDiv π R = schroedingerValue R μ ν) (hfin : schroedingerValue R μ ν ≠ ∞) :
    ∃ (φ : X → ℝ) (ψ : Y → ℝ), Measurable φ ∧ Measurable ψ ∧
      (∀ᵐ z ∂R, π.rnDeriv R z = ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2))) ∧
      π = R.withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2)) := by
  have := hπ.isProbabilityMeasure
  have hπR : π ≪ R := (klDiv_ne_top_iff.1 (hval ▸ hfin)).1
  set h : X × Y → ℝ := fun z ↦ Real.log (π.rnDeriv R z).toReal
  have hh_meas : Measurable h := (Measure.measurable_rnDeriv π R).ennreal_toReal.log
  obtain ⟨⟨x₀, y₀⟩, hz₀⟩ :=
    (Measure.ae_ae_of_ae_prod (ae_fourCorner_log_eq hRμν hμνR hπ hval hfin)).exists
  let φ : X → ℝ := fun x ↦ h (x, y₀) - h (x₀, y₀)
  let ψ : Y → ℝ := fun y ↦ h (x₀, y)
  have hae_sum : ∀ᵐ z ∂R, h z = φ z.1 + ψ z.2 := by
    filter_upwards [hRμν.ae_le hz₀] with ⟨x, y⟩ hxy
    dsimp only [φ, ψ, h] at hxy ⊢; linarith
  have hae_rn : ∀ᵐ z ∂R, π.rnDeriv R z = ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2)) := by
    filter_upwards [hae_sum, ae_pos_rnDeriv_of_klDiv_eq_schroedingerValue hRμν hμνR hπ hval hfin,
      Measure.rnDeriv_lt_top π R] with z hsum hpos hlt
    rw [← hsum, Real.exp_log (ENNReal.toReal_pos hpos.ne' hlt.ne), ENNReal.ofReal_toReal hlt.ne]
  exact ⟨φ, ψ, (hh_meas.comp measurable_prodMk_right).sub_const _,
    hh_meas.comp measurable_prodMk_left, hae_rn,
    (Measure.withDensity_rnDeriv_eq π R hπR).symm.trans (withDensity_congr_ae hae_rn)⟩

end FourCorner

/-! ### Step 4: Restricted-support multiplicative factorization -/

section RestrictedSupport

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- **Automatic positivity on a positive-marginal product cylinder.** Whenever `μ` is a finite
measure, `schroedingerValue R μ ν ≠ ∞`, and `S ⊆ Y` is a measurable set with `ν S ≠ 0`, the
reference measure satisfies `0 < R (Set.univ ×ˢ S)`. -/
theorem measure_univ_prod_pos_of_schroedingerValue_ne_top {R : Measure (X × Y)}
    [IsFiniteMeasure μ]
    (hfin : schroedingerValue R μ ν ≠ ∞) {S : Set Y} (hS : MeasurableSet S) (hνS : ν S ≠ 0) :
    0 < R (univ ×ˢ S) := by
  obtain ⟨γ, hγ, hγkl⟩ := schroedingerValue_lt_iff.1 (lt_top_iff_ne_top.2 hfin)
  have := hγ.isFiniteMeasure
  exact pos_iff_ne_zero.2 fun hR0 ↦ hνS <|
    (hγ.measure_univ_prod hS).symm.trans ((klDiv_ne_top_iff.1 hγkl.ne).1 hR0)

/-- When a finite measure `γ` vanishes on `Tᶜ`, its Radon–Nikodym derivative and relative entropy
against a finite measure `R` decompose cleanly into `R.restrict T` and `R Tᶜ`. -/
private lemma rnDeriv_and_klDiv_restrict_of_compl_eq_zero {α : Type*} [MeasurableSpace α]
    {γ R : Measure α} [IsFiniteMeasure γ] [IsFiniteMeasure R] {T : Set α} (hT : MeasurableSet T)
    (hγT : γ Tᶜ = 0) :
    ((γ ≪ R ↔ γ ≪ R.restrict T) ∧
      (γ ≪ R → (γ.rnDeriv R =ᵐ[R.restrict T] γ.rnDeriv (R.restrict T)) ∧
        (γ.rnDeriv R =ᵐ[R.restrict Tᶜ] 0)) ∧
      klDiv γ R = klDiv γ (R.restrict T) + R Tᶜ) := by
  set RT := R.restrict T; set RTc := R.restrict Tᶜ
  have hR_sum : R = RT + RTc := (R.restrict_add_restrict_compl hT).symm
  have hsing_R : RT ⟂ₘ RTc := ⟨Tᶜ, hT.compl, by simp [RT, hT], by simp [RTc, hT]⟩
  have hsing_γ : γ ⟂ₘ RTc := ⟨Tᶜ, hT.compl, hγT, by simp [RTc, hT]⟩
  have hac_iff : γ ≪ R ↔ γ ≪ RT := ⟨fun hγR A _ ↦ by
      have h1 : γ (A ∩ T) = 0 := hγR (by rwa [← Measure.restrict_apply' hT])
      have h2 : γ (A ∩ Tᶜ) = 0 := measure_mono_null inter_subset_right hγT
      rw [← inter_union_compl A T]; exact measure_union_null h1 h2,
    fun hγRT ↦ hγRT.trans Measure.restrict_le_self.absolutelyContinuous⟩
  have hrn : γ ≪ R → (γ.rnDeriv R =ᵐ[RT] γ.rnDeriv RT) ∧ (γ.rnDeriv R =ᵐ[RTc] 0) := fun hγR ↦ by
    have h1 := Measure.rnDeriv_add_right_of_absolutelyContinuous_of_mutuallySingular
      (hac_iff.1 hγR) hsing_R
    rw [← hR_sum] at h1
    exact ⟨h1, Measure.rnDeriv_eq_zero_of_mutuallySingular hsing_γ
      Measure.restrict_le_self.absolutelyContinuous⟩
  refine ⟨hac_iff, hrn, ?_⟩
  by_cases hγR : γ ≪ R
  · obtain ⟨hrn_T, hrn_Tc⟩ := hrn hγR
    rw [klDiv_eq_lintegral_klFun_of_ac hγR, klDiv_eq_lintegral_klFun_of_ac (hac_iff.1 hγR)]
    nth_rw 1 [hR_sum]; rw [lintegral_add_measure]; congr 1
    · exact lintegral_congr_ae (hrn_T.mono fun z hz ↦ by dsimp only; rw [hz])
    · have hc0 : ∫⁻ z, ENNReal.ofReal (klFun (γ.rnDeriv R z).toReal) ∂RTc =
          ∫⁻ _, (1 : ℝ≥0∞) ∂RTc := lintegral_congr_ae (hrn_Tc.mono fun z hz ↦ by
        dsimp only; have hz0 : γ.rnDeriv R z = 0 := hz; simp [hz0, klFun_zero])
      rw [hc0, lintegral_const, one_mul, Measure.restrict_apply_univ]
  · rw [klDiv_of_not_ac hγR, klDiv_of_not_ac (mt hac_iff.2 hγR), top_add]

/-- **Restricted-support multiplicative factorization of the Schrödinger minimizer.** Let `μ` on
`X` and `ν` on `Y` be probability measures, let `R` be a finite reference measure on `X × Y`, and
let `S ⊆ Y` be a measurable set of full `ν`-measure (`ν S = 1`) such that
`R.restrict (Set.univ ×ˢ S)` is mutually absolutely continuous with `μ.prod ν`. If `π` is a
coupling of `μ` and `ν` attaining a finite Schrödinger value
`klDiv π R = schroedingerValue R μ ν ≠ ∞`, then there exist measurable functions `a : X → ℝ` and
`b : Y → ℝ` with `0 < a x` everywhere and `0 ≤ b y` everywhere such that
`π.rnDeriv R z = ENNReal.ofReal (a z.1 * b z.2)` for `R`-almost every `z`, and
`π = R.withDensity fun z ↦ ENNReal.ofReal (a z.1 * b z.2)`. -/
theorem exists_measurable_mul_eq_ae_of_restrict_equiv {R π : Measure (X × Y)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure R]
    (hπ : IsCoupling π μ ν) (hval : klDiv π R = schroedingerValue R μ ν)
    (hfin : schroedingerValue R μ ν ≠ ∞) {S : Set Y} (hS : MeasurableSet S) (hνS : ν S = 1)
    (hR : R.restrict (univ ×ˢ S) ≪ μ.prod ν) (hμν : μ.prod ν ≪ R.restrict (univ ×ˢ S)) :
    ∃ (a : X → ℝ) (b : Y → ℝ), Measurable a ∧ Measurable b ∧
      (∀ x, 0 < a x) ∧ (∀ y, 0 ≤ b y) ∧
      (∀ᵐ z ∂R, π.rnDeriv R z = ENNReal.ofReal (a z.1 * b z.2)) ∧
      π = R.withDensity fun z ↦ ENNReal.ofReal (a z.1 * b z.2) := by
  have := hπ.isProbabilityMeasure
  set T : Set (X × Y) := univ ×ˢ S
  have hT : MeasurableSet T := MeasurableSet.univ.prod hS
  have hcoup_Tc : ∀ {γ : Measure (X × Y)}, IsCoupling γ μ ν → γ Tᶜ = 0 := fun hγ ↦ by
    rw [show Tᶜ = univ ×ˢ Sᶜ by ext ⟨_, _⟩; simp [T], hγ.measure_univ_prod hS.compl,
      (prob_compl_eq_zero_iff hS).2 hνS]
  set RS := R.restrict T
  have hkl_shift : ∀ {γ : Measure (X × Y)}, IsCoupling γ μ ν →
      klDiv γ R = klDiv γ RS + R Tᶜ := fun hγ ↦ by
    have := hγ.isProbabilityMeasure
    exact (rnDeriv_and_klDiv_restrict_of_compl_eq_zero hT (hcoup_Tc hγ)).2.2
  have hval_shift : schroedingerValue R μ ν = schroedingerValue RS μ ν + R Tᶜ := by
    simp only [schroedingerValue_def, ENNReal.iInf_add]
    refine iInf_congr fun γ ↦ ?_
    by_cases hγ : IsCoupling γ μ ν <;> simp [hγ, hkl_shift]
  have hRS_fin : schroedingerValue RS μ ν ≠ ∞ :=
    fun htop ↦ hfin (by rw [hval_shift, htop, top_add])
  have hπ_RS_val : klDiv π RS = schroedingerValue RS μ ν :=
    (ENNReal.add_left_inj (measure_ne_top R Tᶜ)).1 (by rw [← hkl_shift hπ, ← hval_shift, hval])
  obtain ⟨φ, ψ, hφ, hψ, hae_RS, _⟩ :=
    exists_measurable_add_eq_ae_of_klDiv_eq_schroedingerValue hR hμν hπ hπ_RS_val hRS_fin
  have hπR : π ≪ R := (klDiv_ne_top_iff.1 (hval ▸ hfin)).1
  obtain ⟨hrn_T, hrn_Tc⟩ :=
    (rnDeriv_and_klDiv_restrict_of_compl_eq_zero hT (hcoup_Tc hπ)).2.1 hπR
  let a : X → ℝ := fun x ↦ Real.exp (φ x)
  let b : Y → ℝ := S.indicator fun y ↦ Real.exp (ψ y)
  have hae_R : ∀ᵐ z ∂R, π.rnDeriv R z = ENNReal.ofReal (a z.1 * b z.2) := by
    refine ae_of_ae_restrict_of_ae_restrict_compl T ?_ ?_
    · filter_upwards [hrn_T, hae_RS, ae_restrict_mem hT] with ⟨x, y⟩ h1 h2 ⟨_, hyS⟩
      rw [h1, h2]; dsimp only [a, b]; rw [indicator_of_mem hyS, ← Real.exp_add]
    · filter_upwards [hrn_Tc, ae_restrict_mem hT.compl] with ⟨x, y⟩ h0 hzTc
      have hySc : y ∉ S := fun hyS ↦ hzTc ⟨trivial, hyS⟩
      have h0' : π.rnDeriv R (x, y) = 0 := h0
      dsimp only [a, b]; rw [h0', indicator_of_notMem hySc, mul_zero, ENNReal.ofReal_zero]
  exact ⟨a, b, hφ.exp, hψ.exp.indicator hS, fun x ↦ Real.exp_pos (φ x),
    fun y ↦ indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) y, hae_R,
    (Measure.withDensity_rnDeriv_eq π R hπR).symm.trans (withDensity_congr_ae hae_R)⟩

end RestrictedSupport

/-! ### Non-vacuity and sharpness witnesses on `Bool × Bool` -/

section Witnesses

/-- Uniform probability measure `(1/2) • δ_false + (1/2) • δ_true` on `Bool`. -/
private def boolUnif : Measure Bool :=
  (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true

private instance instIsProbabilityMeasureBoolUnif : IsProbabilityMeasure boolUnif := by
  constructor
  rw [boolUnif, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), Measure.dirac_apply_of_mem (mem_univ _),
    ENNReal.smul_def, smul_eq_mul, mul_one, ← ENNReal.coe_add]
  norm_num

private lemma boolUnif_singleton (b : Bool) : boolUnif {b} = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  cases b <;>
    simp [boolUnif, Measure.dirac_apply' _ (MeasurableSet.singleton _)]

/-- **Positive non-vacuity witness** on the `[Nontrivial]` carrier `Bool × Bool`: for uniform
marginals `μ = ν = boolUnif` and `R = π = μ.prod ν`, all hypotheses of
`exists_measurable_add_eq_ae_of_klDiv_eq_schroedingerValue` hold and yield measurable potentials
`φ, ψ : Bool → ℝ` factoring `π`. -/
theorem exists_nontrivial_schroedingerFactorization_witness :
    ∃ (μ ν : Measure Bool) (R π : Measure (Bool × Bool)),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsFiniteMeasure R ∧
      R ≪ μ.prod ν ∧ μ.prod ν ≪ R ∧ IsCoupling π μ ν ∧
      klDiv π R = schroedingerValue R μ ν ∧ schroedingerValue R μ ν ≠ ∞ ∧
      ∃ (φ ψ : Bool → ℝ), Measurable φ ∧ Measurable ψ ∧
        (∀ᵐ z ∂R, π.rnDeriv R z = ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2))) ∧
        π = R.withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2)) := by
  let μ := boolUnif; let R := μ.prod μ
  have hπ : IsCoupling R μ μ := isCoupling_prod μ μ
  have hval : klDiv R R = schroedingerValue R μ μ := by simp [R, klDiv_self, schroedingerValue_prod]
  have hfin : schroedingerValue R μ μ ≠ ∞ := by simp [R, schroedingerValue_prod]
  exact ⟨μ, μ, R, R, inferInstance, inferInstance, inferInstance, inferInstance,
    Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl, hπ, hval, hfin,
    exists_measurable_add_eq_ae_of_klDiv_eq_schroedingerValue
      Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl hπ hval hfin⟩

/-- **Positive restricted-support witness** on `Bool × Bool`: when `μ = boolUnif`,
`ν = Measure.dirac true` is concentrated on the proper measurable subset `S = {true} ⊂ Bool`
(`S ≠ univ`), and `R = μ.prod ν + Measure.dirac (false, false)` has positive mass outside
`univ ×ˢ S`, all hypotheses of `exists_measurable_mul_eq_ae_of_restrict_equiv` hold while `R` is
not mutually absolutely continuous with `μ.prod boolUnif` or `μ.prod ν`. -/
theorem exists_nontrivial_restrict_equiv_factorization_witness :
    ∃ (μ ν : Measure Bool) (R π : Measure (Bool × Bool)) (S : Set Bool),
      Nontrivial Bool ∧ S ≠ univ ∧ MeasurableSet S ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsFiniteMeasure R ∧
      ν S = 1 ∧ R (univ ×ˢ S)ᶜ ≠ 0 ∧
      R.restrict (univ ×ˢ S) ≪ μ.prod ν ∧ μ.prod ν ≪ R.restrict (univ ×ˢ S) ∧
      IsCoupling π μ ν ∧ klDiv π R = schroedingerValue R μ ν ∧ schroedingerValue R μ ν ≠ ∞ ∧
      ∃ (a b : Bool → ℝ), Measurable a ∧ Measurable b ∧ (∀ x, 0 < a x) ∧ (∀ y, 0 ≤ b y) ∧
        (∀ᵐ z ∂R, π.rnDeriv R z = ENNReal.ofReal (a z.1 * b z.2)) ∧
        π = R.withDensity fun z ↦ ENNReal.ofReal (a z.1 * b z.2) := by
  let μ := boolUnif; let ν : Measure Bool := Measure.dirac true
  let S : Set Bool := {true}; let π := μ.prod ν; let R := π + Measure.dirac (false, false)
  have hS : MeasurableSet S := MeasurableSet.singleton true
  have hS_ne : S ≠ univ := fun h ↦ by
    have hf : false ∈ S := h.symm ▸ mem_univ false
    simp [S] at hf
  have hνS : ν S = 1 := Measure.dirac_apply_of_mem (mem_singleton true)
  have hRc_ne : R (univ ×ˢ S)ᶜ ≠ 0 := by
    have hmem : (false, false) ∈ (univ ×ˢ S)ᶜ := by simp [S]
    rw [show R (univ ×ˢ S)ᶜ = π (univ ×ˢ S)ᶜ + (Measure.dirac (false, false)) (univ ×ˢ S)ᶜ from
      add_apply _ _ _, Measure.dirac_apply_of_mem hmem]
    simp
  have hR_rest : R.restrict (univ ×ˢ S) = π := by
    rw [Measure.restrict_add]
    have h1 : π.restrict (univ ×ˢ S) = π := Measure.restrict_eq_self_of_ae_mem <| by
      rw [ae_iff, show {z : Bool × Bool | z ∉ univ ×ˢ S} = univ ×ˢ Sᶜ by ext ⟨_, _⟩; simp,
        (isCoupling_prod μ ν).measure_univ_prod hS.compl, (prob_compl_eq_zero_iff hS).2 hνS]
    have h2 : (Measure.dirac (false, false)).restrict (univ ×ˢ S) = 0 := by
      ext A hA
      have hnot : (false, false) ∉ A ∩ (univ ×ˢ S) := fun ⟨_, _, h⟩ ↦ Bool.false_ne_true h
      rw [Measure.restrict_apply hA, Measure.dirac_apply, indicator_of_notMem hnot,
        FunLike.coe_zero, Pi.zero_apply]
    rw [h1, h2, add_zero]
  have hR_ac : R.restrict (univ ×ˢ S) ≪ μ.prod ν := hR_rest ▸ Measure.AbsolutelyContinuous.rfl
  have hμν_ac : μ.prod ν ≪ R.restrict (univ ×ˢ S) :=
    hR_rest.symm ▸ Measure.AbsolutelyContinuous.rfl
  have hπ_coup : IsCoupling π μ ν := isCoupling_prod μ ν
  have h_uniq_coup : ∀ γ, IsCoupling γ μ ν → γ = π := by
    intro γ hγ
    have := hγ.isProbabilityMeasure
    have hcol_f : γ (univ ×ˢ ({false} : Set Bool)) = 0 := by
      rw [hγ.measure_univ_prod (MeasurableSet.singleton false)]
      simp [ν]
    have hγ_f : ∀ x : Bool, γ {(x, false)} = 0 := fun x ↦ nonpos_iff_eq_zero.1 <|
      (measure_mono (t := univ ×ˢ ({false} : Set Bool))
        fun z hz ↦ by subst hz; exact ⟨trivial, rfl⟩).trans_eq hcol_f
    refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
    cases y
    · rw [hγ_f x, show ({(x, false)} : Set (Bool × Bool)) = {x} ×ˢ {false} by ext ⟨_, _⟩; simp,
        Measure.prod_prod]
      simp [ν]
    · have hrow : γ ({x} ×ˢ univ) = μ {x} := hγ.measure_prod_univ (MeasurableSet.singleton x)
      rw [show ({x} ×ˢ (univ : Set Bool)) = {(x, false)} ∪ {(x, true)} by
        ext ⟨_, b⟩; cases b <;> simp,
        measure_union (by simp) (MeasurableSet.singleton _), hγ_f x, zero_add] at hrow
      rw [hrow, show ({(x, true)} : Set (Bool × Bool)) = {x} ×ˢ {true} by ext ⟨_, _⟩; simp,
        Measure.prod_prod, Measure.dirac_apply_of_mem (mem_singleton true), mul_one]
  have hval : klDiv π R = schroedingerValue R μ ν :=
    le_antisymm (le_schroedingerValue fun γ hγ ↦ by rw [h_uniq_coup γ hγ])
      (schroedingerValue_le_klDiv hπ_coup R)
  have hfin : schroedingerValue R μ ν ≠ ∞ := by
    rw [← hval]
    have hTc : π (univ ×ˢ S)ᶜ = 0 := by
      rw [show (univ ×ˢ S)ᶜ = univ ×ˢ Sᶜ by ext ⟨_, _⟩; simp,
        hπ_coup.measure_univ_prod hS.compl, (prob_compl_eq_zero_iff hS).2 hνS]
    rw [(rnDeriv_and_klDiv_restrict_of_compl_eq_zero (MeasurableSet.univ.prod hS) hTc).2.2,
      hR_rest, klDiv_self, zero_add]
    exact measure_ne_top R _
  exact ⟨μ, ν, R, π, S, inferInstance, hS_ne, hS, inferInstance, inferInstance, inferInstance,
    hνS, hRc_ne, hR_ac, hμν_ac, hπ_coup, hval, hfin,
    exists_measurable_mul_eq_ae_of_restrict_equiv hπ_coup hval hfin hS hνS hR_ac hμν_ac⟩

/-- **Sharpness counterexample without `μ.prod ν ≪ R`** on `Bool × Bool`: for uniform marginals
`μ = ν = boolUnif`, reference measure `R = μ.diagonalCoupling + Measure.dirac (false, true)`
(`R ≪ μ.prod ν`, missing `(true, false)` so `¬ μ.prod ν ≪ R`), and `π = μ.diagonalCoupling`, `π` is
the unique finite-entropy coupling of `μ` and `ν`, hence attains `klDiv π R =
schroedingerValue R μ ν ≠ ∞`, yet `π.rnDeriv R` fails `R`-almost-everywhere positivity and `π`
admits no representation `R.withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2))`. -/
theorem exists_schroedingerFactorization_counterexample_without_prod_ac :
    ∃ (μ ν : Measure Bool) (R π : Measure (Bool × Bool)),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsFiniteMeasure R ∧
      R ≪ μ.prod ν ∧ ¬ (μ.prod ν ≪ R) ∧ IsCoupling π μ ν ∧
      klDiv π R = schroedingerValue R μ ν ∧ schroedingerValue R μ ν ≠ ∞ ∧
      ¬ (∀ᵐ z ∂R, 0 < π.rnDeriv R z) ∧ ¬ (R ≪ π) ∧
      ¬ ∃ (φ ψ : Bool → ℝ),
        π = R.withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2)) := by
  let μ := boolUnif; let π := μ.diagonalCoupling; let R := π + Measure.dirac (false, true)
  have hπ_coup : IsCoupling π μ μ := μ.isCoupling_diagonalCoupling
  have hπ_diag : ∀ x y : Bool, π {(x, y)} = if x = y then ((2⁻¹ : ℝ≥0) : ℝ≥0∞) else 0 := by
    intro x y
    rw [Measure.diagonalCoupling_apply μ (MeasurableSet.singleton (x, y))]
    split_ifs with hxy
    · subst hxy
      rw [show {z : Bool | (z, z) ∈ ({(x, x)} : Set (Bool × Bool))} = {x} by ext z; simp,
        boolUnif_singleton]
    · rw [show {z : Bool | (z, z) ∈ ({(x, y)} : Set (Bool × Bool))} = ∅ by
        ext z; simp only [mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq,
          mem_empty_iff_false, iff_false]; rintro ⟨rfl, rfl⟩; exact hxy rfl, measure_empty]
  have hprod_pos : ∀ z : Bool × Bool, (μ.prod μ) {z} = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rintro ⟨x, y⟩
    rw [show ({(x, y)} : Set (Bool × Bool)) = {x} ×ˢ {y} by ext ⟨_, _⟩; simp,
      Measure.prod_prod, boolUnif_singleton, boolUnif_singleton, ← ENNReal.coe_mul]
    norm_num
  have h4_ne : ((4⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  have hR_ac_prod : R ≪ μ.prod μ := fun A hA ↦ by
    have hA_empty : A = ∅ := eq_empty_iff_forall_notMem.2 fun z hz ↦
      h4_ne ((hprod_pos z).symm.trans (measure_mono_null (singleton_subset_iff.2 hz) hA))
    simp [hA_empty]
  have hR_tf : R {(true, false)} = 0 := by
    rw [show R {(true, false)} = π {(true, false)} + (Measure.dirac (false, true)) {(true, false)}
      from add_apply _ _ _, hπ_diag true false, Measure.dirac_apply]
    simp
  have hnot_prod_ac : ¬ (μ.prod μ ≪ R) := fun hac ↦
    h4_ne ((hprod_pos (true, false)).symm.trans (hac hR_tf))
  have hγ_eq_of_ac : ∀ {γ : Measure (Bool × Bool)}, IsCoupling γ μ μ → γ ≪ R → γ = π := by
    intro γ hγ hγR
    have := hγ.isProbabilityMeasure
    have htf : γ {(true, false)} = 0 := hγR hR_tf
    have hunion_r : ∀ b : Bool, ({b} ×ˢ (univ : Set Bool)) = {(b, false)} ∪ {(b, true)} :=
      fun b ↦ by ext ⟨_, v⟩; cases v <;> simp
    have hunion_c : ∀ b : Bool, ((univ : Set Bool) ×ˢ {b}) = {(false, b)} ∪ {(true, b)} :=
      fun b ↦ by ext ⟨u, _⟩; cases u <;> simp
    have hrow_t : γ ({true} ×ˢ univ) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) :=
      (hγ.measure_prod_univ (MeasurableSet.singleton true)).trans (boolUnif_singleton true)
    rw [hunion_r true, measure_union (by simp) (MeasurableSet.singleton _), htf, zero_add] at hrow_t
    have hcol_t : γ (univ ×ˢ {true}) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) :=
      (hγ.measure_univ_prod (MeasurableSet.singleton true)).trans (boolUnif_singleton true)
    rw [hunion_c true, measure_union (by simp) (MeasurableSet.singleton _), hrow_t] at hcol_t
    have hft : γ {(false, true)} = 0 :=
      (ENNReal.add_left_inj ENNReal.coe_ne_top).1 (hcol_t.trans (zero_add _).symm)
    have hrow_f : γ ({false} ×ˢ univ) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) :=
      (hγ.measure_prod_univ (MeasurableSet.singleton false)).trans (boolUnif_singleton false)
    rw [hunion_r false, measure_union (by simp) (MeasurableSet.singleton _), hft, add_zero]
      at hrow_f
    refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
    cases x <;> cases y <;> simp [hrow_f, hft, htf, hrow_t, hπ_diag]
  have hπ_fin : klDiv π R ≠ ∞ := by
    have hle : π ≤ R := Measure.le_add_right le_rfl
    have hπR_ac : π ≪ R := Measure.absolutelyContinuous_of_le hle
    refine klDiv_ne_top hπR_ac ((integrable_klFun_rnDeriv_iff hπR_ac).1 ?_)
    refine Integrable.of_bound (measurable_klFun.comp
      (Measure.measurable_rnDeriv π R).ennreal_toReal).aestronglyMeasurable
      (Real.log 2 + 1 + 2⁻¹) ?_
    filter_upwards [Measure.rnDeriv_le_one_of_le hle] with z hz
    have htr_le : (π.rnDeriv R z).toReal ≤ 1 + 0 := by
      have hle1 : (π.rnDeriv R z).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hz
      linarith
    have hkl_le := klFun_le_of_le_add (ENNReal.toReal_nonneg (a := π.rnDeriv R z)) zero_le_one
      (le_refl 0) htr_le
    rw [klFun_one, mul_zero, klFun_zero, mul_one, zero_add] at hkl_le
    rw [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (π.rnDeriv R z).toReal ≤ 1)
      (Real.log_nonneg one_le_two)]
  have hval : klDiv π R = schroedingerValue R μ μ := by
    refine le_antisymm (le_schroedingerValue fun γ hγ ↦ ?_) (schroedingerValue_le_klDiv hπ_coup R)
    by_cases hγR : γ ≪ R
    · rw [hγ_eq_of_ac hγ hγR]
    · rw [klDiv_of_not_ac hγR]; exact le_top
  have hfin : schroedingerValue R μ μ ≠ ∞ := hval ▸ hπ_fin
  have hR_ft_pos : R {(false, true)} ≠ 0 := by
    rw [show R {(false, true)} = π {(false, true)} + (Measure.dirac (false, true)) {(false, true)}
      from add_apply _ _ _, hπ_diag false true, Measure.dirac_apply_of_mem (mem_singleton _)]
    simp
  have hπ_ft_zero : π {(false, true)} = 0 := by simp [hπ_diag]
  have hnot_R_ac : ¬ (R ≪ π) := fun hac ↦ hR_ft_pos (hac hπ_ft_zero)
  have hnot_ae_pos : ¬ (∀ᵐ z ∂R, 0 < π.rnDeriv R z) := fun hpos ↦ hnot_R_ac <| by
    have hπR_ac : π ≪ R := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
    rw [← Measure.withDensity_rnDeriv_eq π R hπR_ac]
    exact withDensity_absolutelyContinuous' (Measure.measurable_rnDeriv π R).aemeasurable
      (hpos.mono fun _ hz ↦ hz.ne')
  have hnot_exp : ¬ ∃ (φ ψ : Bool → ℝ),
      π = R.withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2)) := by
    rintro ⟨φ, ψ, hπ_wd⟩
    have hft_wd : (R.withDensity fun z : Bool × Bool ↦
        ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2))) {(false, true)} ≠ 0 := by
      rw [withDensity_apply _ (MeasurableSet.singleton (false, true)),
        Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac' _ (by fun_prop)]
      exact mul_ne_zero hR_ft_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    exact hft_wd (hπ_wd ▸ hπ_ft_zero)
  exact ⟨μ, μ, R, π, inferInstance, inferInstance, inferInstance, inferInstance,
    hR_ac_prod, hnot_prod_ac, hπ_coup, hval, hfin, hnot_ae_pos, hnot_R_ac, hnot_exp⟩

end Witnesses

end TauCeti
