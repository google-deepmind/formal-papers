/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.PointProcess.CountingIntensity.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Watanabe's Martingale Characterization of Inhomogeneous Poisson Processes

Establishes the characteristic-function criterion for scalar Poisson laws and Watanabe's two-way
continuous-time martingale characterization of inhomogeneous Poisson counting processes with
deterministic non-negative locally integrable intensities, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `ProbabilityTheory.hasLaw_poissonMeasure_iff_charFun`: characteristic-function criterion for
  `HasLaw X (poissonMeasure r) P` of an `ℕ`-valued random variable.
* `ProbabilityTheory.indep_and_hasLaw_poissonMeasure_of_martingale`,
  `ProbabilityTheory.indepFun_and_hasLaw_poissonMeasure_of_martingale`: forward continuous-time
  Watanabe characterization yielding independent Poisson increments from the compensator martingale
  property and unit-jump right-continuous monotone sample paths.
* `ProbabilityTheory.isStochasticIntensity_of_indep_hasLaw_poissonMeasure`,
  `ProbabilityTheory.isStochasticIntensity_deterministic_iff`: converse and two-way equivalence
  between deterministic stochastic intensity and independent Poisson increments.

## References

* P. Brémaud, *Point Processes and Queues: Martingale Dynamics*, Springer, 1981,
  doi:10.1007/978-1-4684-9477-8.
* J. Jacod, *Multivariate point processes: predictable projection, Radon-Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie und Verw. Gebiete **31** (1975),
  235–253, doi:10.1007/bf00536010.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer, 2021, doi:10.1007/978-3-030-61871-1.
* S. Watanabe, *On discontinuous additive functionals and Lévy measures of a Markov process*,
  Japanese J. Math. **34** (1964), 53–70, doi:10.4099/jjm1924.34.0_53.
* Eduardo Abi Jaber, Elie Attal, Dimitri Sotnikov, *Efficient Simulation of Hawkes Processes
  using their Affine Volterra Structure*, arXiv:2511.13554 (2025) (source licensed under CC BY
  4.0).

## Tags

point process, counting process, Poisson process, Watanabe characterization, martingale,
stochastic intensity
-/

public section
noncomputable section
open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma martingale_of_nonpos_ae_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ m} {X : ℝ → Ω → ℝ} (hadap : StronglyAdapted ℱ X)
    (hzero : ∀ r ≤ 0, X r =ᵐ[P] 0)
    (hstep : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → P[X t | ℱ s] =ᵐ[P] X s) :
    Martingale X ℱ P := ⟨hadap, fun {s t} hst ↦ by
  rcases le_or_gt t 0 with ht | ht
  · exact (condExp_congr_ae (hzero t ht)).trans
      ((EventuallyEq.of_eq condExp_zero).trans (hzero s (hst.trans ht)).symm)
  · rcases le_or_gt 0 s with hs | hs; · exact hstep hs hst
    exact (condExp_condExp_of_le (ℱ.mono hs.le) (ℱ.le 0)).symm.trans <|
      (condExp_congr_ae (hstep le_rfl ht.le)).trans <| (condExp_congr_ae (hzero 0 le_rfl)).trans <|
      (EventuallyEq.of_eq condExp_zero).trans (hzero s hs.le).symm⟩

private lemma martingale_of_centered_indep_inc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {X : ℝ → Ω → ℝ} (hadap : StronglyAdapted ℱ X)
    (hint : ∀ t, Integrable (X t) P) (hzero : ∀ r ≤ 0, X r =ᵐ[P] 0)
    (hinc : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∃ (mY : MeasurableSpace Ω) (Y : Ω → ℝ), mY ≤ m ∧
      Indep mY (ℱ s) P ∧ StronglyMeasurable[mY] Y ∧ Integrable Y P ∧
      (∫ ω, Y ω ∂P = 0) ∧ X t =ᵐ[P] X s + Y) : Martingale X ℱ P :=
  martingale_of_nonpos_ae_zero hadap hzero fun s t hs hst ↦ by
    obtain ⟨mY, Y, hmY, hind, hY_sm, hY_int, hY_mean, hXY⟩ := hinc hs hst
    have hXs := condExp_of_stronglyMeasurable (ℱ.le s) (hadap s) (hint s)
    have hY_cond : P[Y | ℱ s] =ᵐ[P] 0 :=
      (condExp_indep_eq hmY (ℱ.le s) hY_sm hind).trans (by rw [hY_mean]; rfl)
    filter_upwards [(condExp_congr_ae hXY).trans (condExp_add (hint s) hY_int (ℱ s)),
      hY_cond] with ω h1 h2
    rw [h1, Pi.add_apply, hXs, h2, Pi.zero_apply, add_zero]

private lemma setIntegral_Ioc_sub {r₀ : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hint : IntegrableOn r₀ (Ioc 0 t)) :
    (∫ u in Ioc 0 t, r₀ u) - (∫ u in Ioc 0 s, r₀ u) = ∫ u in Ioc s t, r₀ u :=
  integratedIntensity_sub_eq_setIntegral_Ioc (r := fun u _ ↦ r₀ u) (ω := ()) hs hst hint

private lemma hasLaw_cast_memLp_and_mean {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {X : Ω → ℝ} {r : ℝ≥0} (hlaw : HasLaw X ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P₀)
    (p : ℝ≥0) : MemLp X p P₀ ∧ ∫ ω, X ω ∂P₀ = (r : ℝ) := by
  have hm := TauCeti.Probability.memLp_id_map_cast_poissonMeasure r p; rw [← hlaw.map_eq] at hm
  exact ⟨(memLp_map_measure_iff hm.aestronglyMeasurable hlaw.aemeasurable).mp hm,
    TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw⟩

namespace ProbabilityTheory

section WatanabeCharacterization

/-- Characteristic-function criterion for `HasLaw X (poissonMeasure r) P` of an `ℕ`-valued
`P`-a.e. measurable random variable `X` on a probability space. -/
theorem hasLaw_poissonMeasure_iff_charFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : AEMeasurable X P) (r : ℝ≥0) :
    HasLaw X (poissonMeasure r) P ↔
      ∀ u : ℝ, ∫ ω, cexp (I * (u : ℂ) * (X ω : ℂ)) ∂P = cexp (r * (cexp (I * u) - 1)) := by
  have h_eval (u : ℝ) : charFun ((P.map X).map (Nat.cast : ℕ → ℝ)) u =
      ∫ ω, cexp (I * (u : ℂ) * (X ω : ℂ)) ∂P := by
    rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
      integral_map hX (by fun_prop)]
    exact integral_congr_ae (ae_of_all P fun _ ↦ by simp only [Complex.ofReal_natCast]; ring_nf)
  refine ⟨fun h u ↦ by rw [← h_eval u, h.map_eq, charFun_map_cast_poissonMeasure, mul_comm I],
    fun h ↦ ⟨hX, (MeasurableEmbedding.natCast (α := ℝ)).map_injective (Measure.ext_of_charFun ?_)⟩⟩
  ext u; rw [h_eval u, h u, charFun_map_cast_poissonMeasure, mul_comm I (u : ℂ)]

private lemma integral_mul_ofReal_eq_zero_of_condExp_eq_zero {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ m₀) {W : Ω → ℂ} {D : Ω → ℝ}
    (hW : StronglyMeasurable[m] W) {C : ℝ} (hWb : ∀ ω, ‖W ω‖ ≤ C) (hD_int : Integrable D P)
    (hD_cond : P[D | m] =ᵐ[P] 0) : ∫ ω, W ω * (D ω : ℂ) ∂P = 0 := by
  let B : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := ((ContinuousLinearMap.mul ℝ ℂ).comp
    (ContinuousLinearMap.id ℝ ℂ)).flip.comp Complex.ofRealCLM |>.flip
  have h1 : P[fun ω ↦ B (W ω) (D ω) | m] =ᵐ[P] 0 :=
    (condExp_stronglyMeasurable_bilin_of_bound B hm hW hD_int C (ae_of_all P hWb)).trans
      (by filter_upwards [hD_cond] with ω hω; simp [B, hω])
  have hint : ∫ ω, P[fun ω ↦ B (W ω) (D ω) | m] ω ∂P = 0 := by
    rw [integral_congr_ae h1, Pi.zero_def, integral_zero]
  rw [integral_condExp hm] at hint; simpa [B, mul_comm] using hint

private lemma indep_and_hasLaw_of_setIntegral_cexp {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m₀} (s : ℝ) {Y : Ω → ℕ}
    (hY : Measurable[m₀] Y) (r : ℝ≥0)
    (hchar : ∀ (B : Set Ω), MeasurableSet[ℱ s] B → ∀ u : ℝ,
      ∫ ω in B, cexp (I * (u : ℂ) * (Y ω : ℂ)) ∂P = P.real B * cexp (r * (cexp (I * u) - 1))) :
    Indep (MeasurableSpace.comap Y inferInstance) (ℱ s) P ∧ HasLaw Y (poissonMeasure r) P := by
  have hLaw : HasLaw Y (poissonMeasure r) P := (hasLaw_poissonMeasure_iff_charFun hY.aemeasurable
    r).mpr fun u ↦ by simpa using hchar univ (@MeasurableSet.univ Ω (ℱ s)) u
  refine ⟨?_, hLaw⟩; rw [Indep_iff]; rintro _ B ⟨A, hA, rfl⟩ hB
  have : IsFiniteMeasure (P B • poissonMeasure r) :=
    (poissonMeasure r).smul_finite (measure_lt_top P B).ne
  have hmap_eq : ((P.restrict B).map Y).map (Nat.cast : ℕ → ℝ) =
      (P B • poissonMeasure r).map (Nat.cast : ℕ → ℝ) :=
      Measure.ext_of_charFun <| funext fun u ↦ by
    have hc : ∫ ω in B, cexp ((u : ℂ) * ((Y ω : ℝ) : ℂ) * I) ∂P =
        ∫ ω in B, cexp (I * (u : ℂ) * (Y ω : ℂ)) ∂P :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [Complex.ofReal_natCast]; ring_nf)
    rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
      integral_map hY.aemeasurable (by fun_prop), hc, hchar B hB u,
      Measure.map_smul (P B) Measurable.of_discrete.aemeasurable, charFun_apply_real,
      integral_smul_measure, ← charFun_apply_real, charFun_map_cast_poissonMeasure,
      mul_comm (u : ℂ) I, Complex.real_smul, measureReal_def]
  have he := congrArg (· A) ((MeasurableEmbedding.natCast (α := ℝ)).map_injective hmap_eq)
  simp only [Measure.map_apply hY hA, Measure.restrict_apply (hY hA), smul_apply, smul_eq_mul,
    ← hLaw.map_eq] at he; exact mul_comm (P B) _ ▸ he

private lemma uniform_unit_jump_on_Icc {f : ℝ → ℕ} {s t : ℝ} (hst : s ≤ t)
    (hmono : MonotoneOn f (Icc s t)) (hrc : ∀ x ∈ Icc s t, ContinuousWithinAt f (Ici x) x)
    (hjump : ∀ x ∈ Icc s t, ∃ ρ > 0, ∀ y ∈ Icc s t, x - ρ < y → y < x → f x - f y ≤ 1) :
    ∃ δ > 0, ∀ a b, s ≤ a → a ≤ b → b ≤ t → b - a < δ → f b - f a ≤ 1 := by
  have hlocal (x : ℝ) : ∃ r > 0, x ∈ Icc s t → ∀ a b,
      s ≤ a → a ≤ b → b ≤ t → |a - x| < r → |b - x| < r → f b - f a ≤ 1 := by
    by_cases hx : x ∈ Icc s t; swap; · exact ⟨1, zero_lt_one, fun h ↦ (hx h).elim⟩
    have hrc_x : ∀ᶠ z in 𝓝[≥] x, f z = f x := by
      simpa [ContinuousWithinAt, nhds_discrete, tendsto_pure] using hrc x hx
    obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hrc_x)
    obtain ⟨ρ, hρ_pos, hρ⟩ := hjump x hx
    refine ⟨min η ρ, lt_min hη_pos hρ_pos, fun _ a b ha hab hbt hax hbx ↦ ?_⟩
    have h1 := abs_lt.mp (hax.trans_le (min_le_right η ρ))
    have h2 := abs_lt.mp (hbx.trans_le (min_le_left η ρ))
    have hfb : f b ≤ f x := by
      rcases le_or_gt x b with hxb | hbx'
      · exact (hη (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith) hxb).le
      · exact hmono ⟨ha.trans hab, hbt⟩ hx hbx'.le
    have hfa : f x - f a ≤ 1 := by
      rcases lt_or_ge a x with hax' | hxa; · exact hρ a ⟨ha, hab.trans hbt⟩ (by linarith) hax'
      have := hmono hx ⟨ha, hab.trans hbt⟩ hxa; omega
    omega
  choose r hr_pos hr using hlocal
  obtain ⟨F, hF_sub, hF_cover⟩ := isCompact_Icc.elim_nhds_subcover
    (fun x ↦ Metric.ball x (r x / 2)) (fun x _ ↦ Metric.ball_mem_nhds x (half_pos (hr_pos x)))
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · exact False.elim (by simpa using hF_cover (left_mem_Icc.mpr hst))
  refine ⟨F.inf' hF_ne (fun x ↦ r x / 2), (Finset.lt_inf'_iff hF_ne).mpr fun x _ ↦
    half_pos (hr_pos x), fun a b ha hab hbt hba ↦ ?_⟩
  obtain ⟨x, hxF, hax⟩ := mem_iUnion₂.mp (hF_cover ⟨ha, hab.trans hbt⟩)
  rw [Metric.mem_ball, Real.dist_eq] at hax
  have hba_lt : |b - a| < r x / 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith [Finset.inf'_le (fun y ↦ r y / 2) hxF]
  exact hr x (hF_sub x hxF) a b ha hab hbt (by linarith [half_lt_self (hr_pos x)])
    ((by ring_nf : |b - x| = |(b - a) + (a - x)|) ▸
      (abs_add_le _ _).trans_lt (by linarith [add_halves (r x)]))

private abbrev dyadicPt (s t : ℝ) (k m : ℕ) : ℝ := s + (m : ℝ) * (2 : ℝ)⁻¹ ^ k * (t - s)

private lemma dyadicPt_mem_Icc {s t : ℝ} (hst : s ≤ t) (k : ℕ) {m : ℕ} (hm : m ≤ 2 ^ k) :
    dyadicPt s t k m ∈ Icc s t := by
  have hm_le : (m : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ 1 := by
    rw [inv_pow, mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), one_mul]
    exact_mod_cast hm
  have hnn : 0 ≤ (m : ℝ) * (2 : ℝ)⁻¹ ^ k * (t - s) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hst)
  have hup : (m : ℝ) * (2 : ℝ)⁻¹ ^ k * (t - s) ≤ t - s :=
    mul_le_of_le_one_left (sub_nonneg.mpr hst) hm_le
  exact ⟨by dsimp [dyadicPt]; linarith, by dsimp [dyadicPt]; linarith⟩

private lemma dyadicPt_mono {s t : ℝ} (hst : s ≤ t) (k m : ℕ) :
    dyadicPt s t k m ≤ dyadicPt s t k (m + 1) := by
  dsimp [dyadicPt]; have : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
  have : (0 : ℝ) ≤ t - s := sub_nonneg.mpr hst; gcongr

private lemma dyadicPt_sum_range_sub {α : Type*} [AddCommGroup α] (g : ℝ → α) (s t : ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (2 ^ k), (g (dyadicPt s t k (m + 1)) - g (dyadicPt s t k m)) =
      g t - g s := by
  rw [Finset.sum_range_sub (fun m ↦ g (dyadicPt s t k m)),
    show dyadicPt s t k 0 = s by simp [dyadicPt],
    show dyadicPt s t k (2 ^ k) = t by dsimp [dyadicPt]; rw [inv_pow, Nat.cast_pow,
      Nat.cast_ofNat, mul_inv_cancel₀ (pow_ne_zero k (two_ne_zero' ℝ)), one_mul, add_sub_cancel]]

private lemma norm_cexp_I_mul_sub_one_le (u : ℝ) : ‖cexp (I * u) - 1‖ ≤ 2 :=
  (norm_sub_le _ _).trans_eq (by rw [norm_one, mul_comm, norm_exp_ofReal_mul_I]; norm_num)

private lemma norm_cexp_I_mul_sub_nat {u : ℝ} (a b : ℕ) :
    ‖cexp (I * (u : ℂ) * ((a : ℂ) - (b : ℂ)))‖ = 1 := by
  rw [show I * (u : ℂ) * ((a : ℂ) - (b : ℂ)) = (((u * ((a : ℝ) - (b : ℝ))) : ℝ) : ℂ) * I by
    push_cast; ring, norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_sub_le {A : ℝ → ℝ} {s t x : ℝ} (hst : s ≤ t) (u : ℝ)
    (hmono : MonotoneOn A (Icc s t)) (hx : x ∈ Icc s t) :
    ‖cexp (-(cexp (I * u) - 1) * ((A x : ℂ) - (A s : ℂ)))‖ ≤ Real.exp (2 * (A t - A s)) := by
  rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
  have hAx : 0 ≤ A x - A s := sub_nonneg.mpr (hmono (left_mem_Icc.mpr hst) hx hx.1)
  have hAt : A x - A s ≤ A t - A s := sub_le_sub_right (hmono hx (right_mem_Icc.mpr hst) hx.2) _
  have hnorm :
      ‖-(cexp (I * u) - 1) * ((A x : ℂ) - (A s : ℂ))‖ = ‖cexp (I * u) - 1‖ * (A x - A s) := by
    rw [norm_mul, norm_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hAx]
  exact (Complex.re_le_norm _).trans
    (hnorm.le.trans (mul_le_mul (norm_cexp_I_mul_sub_one_le u) hAt hAx (by norm_num)))

private lemma dyadic_step_taylor_bound {c : ℂ} (hc : ‖c‖ ≤ 2) {Δf ΔA η : ℝ} (hΔf : 0 ≤ Δf)
    (hΔA : 0 ≤ ΔA) (hΔA_lt : ΔA < η) (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2) :
    ‖c * (Δf : ℂ) * (cexp (-c * (ΔA : ℂ)) - 1) +
        (cexp (-c * (ΔA : ℂ)) - 1 - (-c * (ΔA : ℂ)))‖ ≤ 8 * η * (Δf + ΔA) := by
  have hcΔA : ‖-c * (ΔA : ℂ)‖ ≤ 1 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔA]
    linarith [mul_le_mul hc (hΔA_lt.le.trans hη_half) hΔA (by norm_num)]
  have hb1 : ‖cexp (-c * (ΔA : ℂ)) - 1‖ ≤ 4 * η := by
    have h1 := Complex.norm_exp_sub_one_le hcΔA
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔA] at h1
    linarith [mul_le_mul hc hΔA_lt.le hΔA (by norm_num)]
  have hb2 : ‖cexp (-c * (ΔA : ℂ)) - 1 - (-c * (ΔA : ℂ))‖ ≤ 4 * η * ΔA := by
    have h1 := Complex.norm_exp_sub_one_sub_id_le hcΔA
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔA, mul_pow] at h1
    have hsq : ΔA ^ 2 ≤ η * ΔA := by rw [sq]; exact mul_le_mul_of_nonneg_right hΔA_lt.le hΔA
    linarith [mul_le_mul (pow_le_pow_left₀ (norm_nonneg c) hc 2) hsq (sq_nonneg ΔA) (by norm_num)]
  have htri := (norm_add_le (c * (Δf : ℂ) * (cexp (-c * (ΔA : ℂ)) - 1))
    (cexp (-c * (ΔA : ℂ)) - 1 - (-c * (ΔA : ℂ)))).trans_eq
    (by rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔf])
  have hp := mul_le_mul (mul_le_mul_of_nonneg_right hc hΔf) hb1 (norm_nonneg _) (by positivity)
  linarith [mul_nonneg hη_pos.le hΔA]

private abbrev dyadicFactor (u : ℝ) (f : ℝ → ℕ) (A : ℝ → ℝ) (s x : ℝ) : ℂ :=
  cexp (I * (u : ℂ) * ((f x : ℂ) - (f s : ℂ))) *
    cexp (-(cexp (I * u) - 1) * ((A x : ℂ) - (A s : ℂ)))

private abbrev dyadicStep (u : ℝ) (f : ℝ → ℕ) (A : ℝ → ℝ) (s t : ℝ) (k m : ℕ) : ℂ :=
  dyadicFactor u f A s (dyadicPt s t k m) * (cexp (I * u) - 1) *
    ((((f (dyadicPt s t k (m + 1)) : ℝ) - A (dyadicPt s t k (m + 1))) -
      ((f (dyadicPt s t k m) : ℝ) - A (dyadicPt s t k m)) : ℝ) : ℂ)

private lemma dyadicStep_sub_factor_norm_le {f : ℝ → ℕ} {A : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (u : ℝ) (hmono_f : MonotoneOn f (Icc s t)) (hmono_A : MonotoneOn A (Icc s t))
    {k m : ℕ} (hm1 : m + 1 ≤ 2 ^ k)
    (hdf_le1 : f (dyadicPt s t k (m + 1)) - f (dyadicPt s t k m) ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη_half : η ≤ 1 / 2)
    (hdA_lt : A (dyadicPt s t k (m + 1)) - A (dyadicPt s t k m) < η) :
    ‖dyadicStep u f A s t k m - (dyadicFactor u f A s (dyadicPt s t k (m + 1)) -
        dyadicFactor u f A s (dyadicPt s t k m))‖ ≤
      8 * Real.exp (2 * (A t - A s)) * η *
        (((f (dyadicPt s t k (m + 1)) : ℝ) - (f (dyadicPt s t k m) : ℝ)) +
          (A (dyadicPt s t k (m + 1)) - A (dyadicPt s t k m))) := by
  let c : ℂ := cexp (I * u) - 1
  have hc_norm : ‖c‖ ≤ 2 := norm_cexp_I_mul_sub_one_le u
  let xm := dyadicPt s t k m
  let xm1 := dyadicPt s t k (m + 1)
  have hvm0 : xm ∈ Icc s t := dyadicPt_mem_Icc hst k ((Nat.le_succ m).trans hm1)
  have hvm1 : xm1 ∈ Icc s t := dyadicPt_mem_Icc hst k hm1
  have hvm_le : xm ≤ xm1 := dyadicPt_mono hst k m
  have hdf_nat : f xm ≤ f xm1 := hmono_f hvm0 hvm1 hvm_le
  set Δf : ℝ := (f xm1 : ℝ) - (f xm : ℝ)
  set ΔA : ℝ := A xm1 - A xm
  have hΔf_nn : 0 ≤ Δf := sub_nonneg.mpr (Nat.cast_le.mpr hdf_nat)
  have hΔA_nn : 0 ≤ ΔA := sub_nonneg.mpr (hmono_A hvm0 hvm1 hvm_le)
  have hdf_le1' : f xm1 - f xm ≤ 1 := hdf_le1
  have hexp_f : cexp (I * (u : ℂ) * (Δf : ℂ)) = c * (Δf : ℂ) + 1 := by
    rcases (by omega : f xm1 = f xm ∨ f xm1 = f xm + 1) with h0 | h1
    · simp [Δf, h0]
    · simp [Δf, h1, c]
  have hZ_step : cexp (I * (u : ℂ) * ((f xm1 : ℂ) - (f s : ℂ))) =
      cexp (I * (u : ℂ) * ((f xm : ℂ) - (f s : ℂ))) * cexp (I * (u : ℂ) * (Δf : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp [Δf]; push_cast; ring
  have hW_step : cexp (-c * ((A xm1 : ℂ) - (A s : ℂ))) =
      cexp (-c * ((A xm : ℂ) - (A s : ℂ))) * cexp (-c * (ΔA : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp [ΔA]; push_cast; ring
  have halg : dyadicStep u f A s t k m - (dyadicFactor u f A s xm1 - dyadicFactor u f A s xm) =
      -(dyadicFactor u f A s xm * ((c * (Δf : ℂ)) * (cexp (-c * (ΔA : ℂ)) - 1) +
        (cexp (-c * (ΔA : ℂ)) - 1 - (-c * (ΔA : ℂ))))) := by
    dsimp only [dyadicStep]
    change dyadicFactor u f A s xm * c *
      (((f xm1 : ℝ) - A xm1 - ((f xm : ℝ) - A xm) : ℝ) : ℂ) -
        (dyadicFactor u f A s xm1 - dyadicFactor u f A s xm) = _
    rw [show (f xm1 : ℝ) - A xm1 - ((f xm : ℝ) - A xm) = Δf - ΔA by dsimp [Δf, ΔA]; ring,
      show dyadicFactor u f A s xm1 = dyadicFactor u f A s xm *
        (cexp (I * (u : ℂ) * (Δf : ℂ)) * cexp (-c * (ΔA : ℂ))) by
        dsimp only [dyadicFactor]; rw [hZ_step, hW_step, mul_mul_mul_comm], hexp_f]
    push_cast; ring
  have hF_norm : ‖dyadicFactor u f A s xm‖ ≤ Real.exp (2 * (A t - A s)) := by
    rw [dyadicFactor, norm_mul, norm_cexp_I_mul_sub_nat, one_mul]
    exact norm_cexp_neg_sub_le hst u hmono_A hvm0
  rw [halg, norm_neg, norm_mul]
  exact (mul_le_mul hF_norm
    (dyadic_step_taylor_bound hc_norm hΔf_nn hΔA_nn hdA_lt hη hη_half)
    (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)

private lemma dyadic_pathwise_convergence {f : ℝ → ℕ} {A : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (u : ℝ)
    (hmono_f : MonotoneOn f (Icc s t)) (hrc_f : ∀ x ∈ Icc s t, ContinuousWithinAt f (Ici x) x)
    (hjump_f : ∀ x ∈ Icc s t, ∃ ρ > 0, ∀ y ∈ Icc s t, x - ρ < y → y < x → f x - f y ≤ 1)
    (hmono_A : MonotoneOn A (Icc s t)) (hcont_A : ContinuousOn A (Icc s t)) :
    (∀ k, ‖∑ m ∈ Finset.range (2 ^ k), dyadicStep u f A s t k m‖ ≤
      2 * Real.exp (2 * (A t - A s)) * (((f t : ℝ) - (f s : ℝ)) + (A t - A s))) ∧
    Tendsto (fun k ↦ ∑ m ∈ Finset.range (2 ^ k), dyadicStep u f A s t k m)
      atTop (𝓝 (dyadicFactor u f A s t - 1)) := by
  let c : ℂ := cexp (I * u) - 1; have hc_norm : ‖c‖ ≤ 2 := norm_cexp_I_mul_sub_one_le u
  have hv_step (k m : ℕ) : dyadicPt s t k (m + 1) - dyadicPt s t k m = (2 : ℝ)⁻¹ ^ k * (t - s) := by
    dsimp [dyadicPt]; push_cast; ring
  have hsum_fA (k : ℕ) : ∑ m ∈ Finset.range (2 ^ k),
      (((f (dyadicPt s t k (m + 1)) : ℝ) - (f (dyadicPt s t k m) : ℝ)) +
        (A (dyadicPt s t k (m + 1)) - A (dyadicPt s t k m))) =
      ((f t : ℝ) - (f s : ℝ)) + (A t - A s) := by
    rw [Finset.sum_add_distrib, dyadicPt_sum_range_sub (fun x ↦ (f x : ℝ)) s t k,
      dyadicPt_sum_range_sub A s t k]
  constructor
  · -- Step 1: Uniform norm bound for the dyadic martingale-transform sums.
    intro k
    have hterm (m : ℕ) (hm : m ∈ Finset.range (2 ^ k)) : ‖dyadicStep u f A s t k m‖ ≤
        2 * Real.exp (2 * (A t - A s)) * (((f (dyadicPt s t k (m + 1)) : ℝ) -
          (f (dyadicPt s t k m) : ℝ)) + (A (dyadicPt s t k (m + 1)) - A (dyadicPt s t k m))) := by
      have hm1 : m + 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
      let xm := dyadicPt s t k m; let xm1 := dyadicPt s t k (m + 1)
      have hvm0 := dyadicPt_mem_Icc hst k ((Nat.le_succ m).trans hm1)
      have hvm1 := dyadicPt_mem_Icc hst k hm1
      have hle := dyadicPt_mono hst k m
      have hdf : 0 ≤ (f xm1 : ℝ) - (f xm : ℝ) :=
        sub_nonneg.mpr (Nat.cast_le.mpr (hmono_f hvm0 hvm1 hle))
      have hdA : 0 ≤ A xm1 - A xm := sub_nonneg.mpr (hmono_A hvm0 hvm1 hle)
      rw [dyadicStep, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |((f xm1 : ℝ) - A xm1) - ((f xm : ℝ) - A xm)| ≤
          ((f xm1 : ℝ) - (f xm : ℝ)) + (A xm1 - A xm) := by
        rw [show ((f xm1 : ℝ) - A xm1) - ((f xm : ℝ) - A xm) =
          ((f xm1 : ℝ) - (f xm : ℝ)) - (A xm1 - A xm) by ring]
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hdf, abs_of_nonneg hdA])
      have hF_norm : ‖dyadicFactor u f A s xm‖ ≤ Real.exp (2 * (A t - A s)) := by
        rw [dyadicFactor, norm_mul, norm_cexp_I_mul_sub_nat, one_mul]
        exact norm_cexp_neg_sub_le hst u hmono_A hvm0
      have hFc : ‖dyadicFactor u f A s xm‖ * ‖c‖ ≤ 2 * Real.exp (2 * (A t - A s)) := by
        linarith [mul_le_mul hF_norm hc_norm (norm_nonneg c) (Real.exp_nonneg _)]
      exact mul_le_mul hFc habs (abs_nonneg _) (mul_nonneg zero_le_two (Real.exp_nonneg _))
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans_eq
      (by rw [← Finset.mul_sum, hsum_fA k])
  · -- Step 2: Uniform unit-jump mesh and uniform continuity threshold on `[s, t]`.
    obtain ⟨δf, hδf_pos, hδf⟩ := uniform_unit_jump_on_Icc hst hmono_f hrc_f hjump_f
    have huc_A := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hcont_A)
    rw [Metric.tendsto_atTop]; intro ε hε
    let M : ℝ :=
      8 * Real.exp (2 * (A t - A s)) * (((f t : ℝ) - (f s : ℝ)) + (A t - A s)) + 1
    have hM_pos : 0 < M := by
      have := sub_nonneg.mpr (Nat.cast_le (α := ℝ).mpr
        (hmono_f (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst))
      have := sub_nonneg.mpr (hmono_A (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst)
      positivity
    let η : ℝ := min (1 / 2) (ε / M); have hη : 0 < η := lt_min (by norm_num) (div_pos hε hM_pos)
    obtain ⟨δA, hδA_pos, hδA⟩ := huc_A η hη
    have hstep_zero : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * (t - s)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const (t - s)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hstep_zero) (min δf δA) (lt_min hδf_pos hδA_pos)
    refine ⟨K, fun k hk ↦ ?_⟩; have hstep_lt : (2 : ℝ)⁻¹ ^ k * (t - s) < min δf δA := by
      have hk0 := hK k hk; rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hst))] at hk0
    -- Step 3: Telescope `dyadicFactor` and sum the per-step Taylor bounds.
    rw [dist_eq_norm, show dyadicFactor u f A s t - 1 = ∑ m ∈ Finset.range (2 ^ k),
      (dyadicFactor u f A s (dyadicPt s t k (m + 1)) - dyadicFactor u f A s (dyadicPt s t k m)) by
      rw [dyadicPt_sum_range_sub (dyadicFactor u f A s) s t k]; simp [dyadicFactor],
      ← Finset.sum_sub_distrib]
    have hterm_bound (m : ℕ) (hm : m ∈ Finset.range (2 ^ k)) :
        ‖dyadicStep u f A s t k m - (dyadicFactor u f A s (dyadicPt s t k (m + 1)) -
            dyadicFactor u f A s (dyadicPt s t k m))‖ ≤
          8 * Real.exp (2 * (A t - A s)) * η *
            (((f (dyadicPt s t k (m + 1)) : ℝ) - (f (dyadicPt s t k m) : ℝ)) +
              (A (dyadicPt s t k (m + 1)) - A (dyadicPt s t k m))) := by
      have hm1 : m + 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
      have hvm0 := dyadicPt_mem_Icc hst k ((Nat.le_succ m).trans hm1)
      have hvm1 := dyadicPt_mem_Icc hst k hm1
      have hvm_le := dyadicPt_mono hst k m
      have hdf_le1 : f (dyadicPt s t k (m + 1)) - f (dyadicPt s t k m) ≤ 1 :=
        hδf _ _ hvm0.1 hvm_le hvm1.2 ((hv_step k m).trans_lt (hstep_lt.trans_le (min_le_left _ _)))
      have hΔA_lt : A (dyadicPt s t k (m + 1)) - A (dyadicPt s t k m) < η := by
        have hd : dist (dyadicPt s t k (m + 1)) (dyadicPt s t k m) < δA := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hvm_le), hv_step k m]
          exact hstep_lt.trans_le (min_le_right _ _)
        have hdA := hδA _ hvm1 _ hvm0 hd
        rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono_A hvm0 hvm1 hvm_le))] at hdA
      exact dyadicStep_sub_factor_norm_le hst u hmono_f hmono_A hm1 hdf_le1 hη
        (min_le_left _ _) hΔA_lt
    have hsum_le : ‖∑ m ∈ Finset.range (2 ^ k), (dyadicStep u f A s t k m -
        (dyadicFactor u f A s (dyadicPt s t k (m + 1)) -
          dyadicFactor u f A s (dyadicPt s t k m)))‖ ≤ (M - 1) * η :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bound)).trans_eq
        (by rw [← Finset.mul_sum, hsum_fA k]; dsimp [M]; ring)
    exact hsum_le.trans_lt <| (mul_lt_mul_of_pos_right (by linarith) hη).trans_le <|
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq
        (mul_div_cancel₀ ε hM_pos.ne')

private lemma measurable_cexp_nat_sub {Ω : Type*} {n : MeasurableSpace Ω} (u : ℝ) {X Y : Ω → ℕ}
    (hX : Measurable[n] X) (hY : Measurable[n] Y) :
    Measurable[n] fun ω ↦ cexp (I * (u : ℂ) * ((X ω : ℂ) - (Y ω : ℂ))) :=
  Complex.continuous_exp.measurable.comp ((@measurable_const ℂ Ω _ n _).mul
    ((Complex.continuous_ofReal.measurable.comp (measurable_from_top.comp hX)).sub
      (Complex.continuous_ofReal.measurable.comp (measurable_from_top.comp hY))))

section ContinuousTimeWatanabe

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {r₀ : ℝ → ℝ} {N : ℝ → Ω → ℕ}

/-- Forward continuous-time Watanabe martingale characterization: if `N : ℝ → Ω → ℕ` is `ℱ`-adapted
with `P`-a.e. monotone, right-continuous, unit-jump paths on `[0, ∞)` and
`t ↦ (N t ω : ℝ) - ∫ s in Ioc 0 t, r₀ s` is an `(ℱ, P)`-martingale, then for `0 ≤ s ≤ t`,
`N t - N s` is `P`-independent of `ℱ s` with Poisson law of mean `∫ u in Ioc s t, r₀ u`. -/
theorem indep_and_hasLaw_poissonMeasure_of_martingale (hr_nonneg : ∀ s ≥ 0, 0 ≤ r₀ s)
    (hr_int : ∀ t ≥ 0, IntegrableOn r₀ (Ioc 0 t)) (hN_adap : Adapted ℱ N)
    (hpath : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ N t ω) (Ici 0) ∧
      (∀ t ≥ 0, ContinuousWithinAt (fun u ↦ N u ω) (Ici t) t) ∧
      (∀ x > 0, ∃ δ > 0, ∀ y, x - δ < y → y < x → N x ω - N y ω ≤ 1))
    (hmart : Martingale (fun t ω ↦ (N t ω : ℝ) - ∫ s in Ioc 0 t, r₀ s) ℱ P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ N t ω - N s ω) inferInstance) (ℱ s) P ∧
      HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure ⟨∫ u in Ioc s t, r₀ u,
        setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hr_nonneg u (hs.trans hu.1.le)⟩) P := by
  -- Step 1: Set up the integrated rate `A`, compensated martingale `Mproc`, and integrability.
  let rate : ℝ≥0 := ⟨∫ u in Ioc s t, r₀ u,
    setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hr_nonneg u (hs.trans hu.1.le)⟩
  let A (v : ℝ) : ℝ := ∫ u in Ioc 0 v, r₀ u; let Mproc (v : ℝ) (ω : Ω) : ℝ := (N v ω : ℝ) - A v
  have hM_mart : Martingale Mproc ℱ P := hmart
  have hA_sub : A t - A s = ∫ u in Ioc s t, r₀ u :=
    setIntegral_Ioc_sub hs hst (hr_int t (hs.trans hst))
  have hA_mono : MonotoneOn A (Icc s t) := fun a ha b hb hab ↦ by
    have hsub := setIntegral_Ioc_sub (hs.trans ha.1) hab (hr_int b (hs.trans hb.1))
    have hnn : 0 ≤ ∫ u in Ioc a b, r₀ u := setIntegral_nonneg measurableSet_Ioc
      fun u hu ↦ hr_nonneg u ((hs.trans ha.1).trans hu.1.le); change A a ≤ A b; linarith
  have hA_cont : ContinuousOn A (Icc s t) := (intervalIntegral.continuousOn_primitive
    (by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hr_int t (hs.trans hst))).mono
    (Icc_subset_Icc_left hs)
  have hN_int (v : ℝ) : Integrable (fun ω ↦ (N v ω : ℝ)) P :=
    (show (fun ω ↦ (N v ω : ℝ)) = Mproc v + fun _ ↦ A v by ext; simp [Mproc]) ▸
      (hM_mart.integrable v).add (integrable_const (A v))
  refine indep_and_hasLaw_of_setIntegral_cexp (Y := fun ω ↦ N t ω - N s ω) s
    ((hN_adap.measurable (i := t)).sub (hN_adap.measurable (i := s))) rate fun B hB u ↦ ?_
  -- Step 2: Define the dyadic martingale transforms `R k` and check adaptedness/bounds.
  let c : ℂ := cexp (I * u) - 1; have hc_norm : ‖c‖ ≤ 2 := norm_cexp_I_mul_sub_one_le u
  let Z (x : ℝ) (ω : Ω) : ℂ := cexp (I * (u : ℂ) * ((N x ω : ℂ) - (N s ω : ℂ)))
  let W (x : ℝ) : ℂ := cexp (-c * ((A x : ℂ) - (A s : ℂ)))
  let R (k : ℕ) (ω : Ω) : ℂ := ∑ j ∈ Finset.range (2 ^ k), dyadicStep u (N · ω) A s t k j
  have hZ_norm (x : ℝ) (ω : Ω) : ‖Z x ω‖ = 1 := norm_cexp_I_mul_sub_nat (N x ω) (N s ω)
  have hfactor_sm (k : ℕ) {j : ℕ} (hj0 : j ≤ 2 ^ k) : StronglyMeasurable[ℱ (dyadicPt s t k j)]
      (B.indicator fun ω' ↦ dyadicFactor u (N · ω') A s (dyadicPt s t k j) * c) := by
    have hvs : s ≤ dyadicPt s t k j := (dyadicPt_mem_Icc hst k hj0).1
    exact ((((measurable_cexp_nat_sub u (hN_adap _) (hN_adap.measurable_le hvs)).mul
      (@measurable_const ℂ Ω _ _ _)).mul
      (@measurable_const ℂ Ω _ _ _)).indicator (ℱ.mono hvs B hB)).stronglyMeasurable
  have hfactor_bound (k : ℕ) {j : ℕ} (hj0 : j ≤ 2 ^ k) (ω : Ω) :
      ‖B.indicator (fun ω' ↦ dyadicFactor u (N · ω') A s (dyadicPt s t k j) * c) ω‖ ≤
        2 * Real.exp (2 * (A t - A s)) := by
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [dyadicFactor, norm_mul, norm_mul, hZ_norm, one_mul]
    linarith [mul_le_mul (norm_cexp_neg_sub_le hst u hA_mono (dyadicPt_mem_Icc hst k hj0))
      hc_norm (norm_nonneg c) (Real.exp_nonneg _)]
  have h_term_int (k : ℕ) {j : ℕ} (hj : j ∈ Finset.range (2 ^ k)) : Integrable (fun ω ↦
      B.indicator (fun ω' ↦ dyadicFactor u (N · ω') A s (dyadicPt s t k j) * c) ω *
      ((Mproc (dyadicPt s t k (j + 1)) ω - Mproc (dyadicPt s t k j) ω : ℝ) : ℂ)) P := by
    have hj0 : j ≤ 2 ^ k := (Nat.le_succ j).trans (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    exact (Complex.ofRealCLM.integrable_comp ((hM_mart.integrable _).sub
      (hM_mart.integrable _))).bdd_mul (c := 2 * Real.exp (2 * (A t - A s)))
      ((hfactor_sm k hj0).mono (ℱ.le _)).aestronglyMeasurable (ae_of_all P (hfactor_bound k hj0))
  have hBR_eq (k : ℕ) : B.indicator (R k) = fun ω ↦ ∑ j ∈ Finset.range (2 ^ k),
      B.indicator (fun ω' ↦ dyadicFactor u (N · ω') A s (dyadicPt s t k j) * c) ω *
        ((Mproc (dyadicPt s t k (j + 1)) ω - Mproc (dyadicPt s t k j) ω : ℝ) : ℂ) := by
    ext ω; by_cases hω : ω ∈ B <;> simp [R, dyadicStep, Mproc, c, hω]
  have hRk_meas (k : ℕ) : Measurable[m] (R k) := Finset.measurable_sum _ fun j _ ↦
    (((measurable_cexp_nat_sub u (hN_adap.measurable (i := _)) (hN_adap.measurable (i := s))).mul
      measurable_const).mul measurable_const).mul (Complex.continuous_ofReal.measurable.comp
        (((hM_mart.stronglyMeasurable _).mono (ℱ.le _)).measurable.sub
          ((hM_mart.stronglyMeasurable _).mono (ℱ.le _)).measurable))
  -- Step 3: Show `∫ ω in B, R k ω ∂P = 0` via the martingale conditional-expectation property.
  have hRk_int_zero (k : ℕ) : ∫ ω in B, R k ω ∂P = 0 := by
    rw [← integral_indicator (ℱ.le s B hB), hBR_eq k,
      integral_finsetSum _ fun j hj ↦ h_term_int k hj]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : j ≤ 2 ^ k := (Nat.le_succ j).trans (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    let xj := dyadicPt s t k j
    have hD_cond : P[Mproc (dyadicPt s t k (j + 1)) - Mproc xj | ℱ xj] =ᵐ[P] 0 := by
      have hself := condExp_of_stronglyMeasurable (ℱ.le _) (hM_mart.stronglyMeasurable xj)
        (hM_mart.integrable xj)
      filter_upwards [condExp_sub (hM_mart.integrable (dyadicPt s t k (j + 1)))
        (hM_mart.integrable xj) (ℱ xj),
        hM_mart.condExp_ae_eq (dyadicPt_mono hst k j)] with ω h1 h2
      rw [h1, Pi.sub_apply, h2, hself, sub_self, Pi.zero_apply]
    exact integral_mul_ofReal_eq_zero_of_condExp_eq_zero (ℱ.le xj) (hfactor_sm k hj0)
      (hfactor_bound k hj0) ((hM_mart.integrable _).sub (hM_mart.integrable _)) hD_cond
  -- Step 4: Pass to the limit by dominated convergence using `dyadic_pathwise_convergence`.
  let bound (ω : Ω) : ℝ :=
    2 * Real.exp (2 * (A t - A s)) * (|(N t ω : ℝ) - (N s ω : ℝ)| + |A t - A s|)
  have hbound_int : Integrable bound P :=
    (((hN_int t).sub (hN_int s)).norm.add (integrable_const |A t - A s|)).const_mul _
  have hpath_conv : ∀ᵐ ω ∂(P.restrict B),
      (∀ k, ‖R k ω‖ ≤ bound ω) ∧ Tendsto (fun k ↦ R k ω) atTop (𝓝 (Z t ω * W t - 1)) := by
    filter_upwards [ae_restrict_of_ae hpath] with ω ⟨hmono, hrc, hjump⟩
    have hmono_Icc : MonotoneOn (fun x ↦ N x ω) (Icc s t) := hmono.mono fun x hx ↦ hs.trans hx.1
    have hd := dyadic_pathwise_convergence hst u hmono_Icc (fun x hx ↦ hrc x (hs.trans hx.1))
      (fun x hx ↦ by rcases eq_or_lt_of_le hx.1 with rfl | hsx
                     · exact ⟨1, zero_lt_one, fun y hy _ hys ↦ absurd hy.1 hys.not_ge⟩
                     · obtain ⟨ρ, hp, hρ⟩ := hjump x (hs.trans_lt hsx)
                       exact ⟨ρ, hp, fun y _ hy1 hy2 ↦ hρ y hy1 hy2⟩) hA_mono hA_cont
    have hdf_nn := sub_nonneg.mpr (Nat.cast_le (α := ℝ).mpr
      (hmono_Icc (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst))
    have hdA_nn := sub_nonneg.mpr (hA_mono (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst)
    exact ⟨fun k ↦ (hd.1 k).trans_eq (by simp [bound, abs_of_nonneg hdf_nn, abs_of_nonneg hdA_nn]),
      hd.2⟩
  have hlim_int := tendsto_integral_of_dominated_convergence bound
    (fun k ↦ (hRk_meas k).aestronglyMeasurable) hbound_int.integrableOn
    (fun k ↦ hpath_conv.mono fun _ hω ↦ hω.1 k) (hpath_conv.mono fun _ hω ↦ hω.2)
  have hlim_zero : ∫ ω in B, (Z t ω * W t - 1) ∂P = 0 :=
    tendsto_nhds_unique hlim_int (by simpa only [hRk_int_zero] using tendsto_const_nhds)
  -- Step 5: Rearrange the limiting identity into the restricted Poisson characteristic function.
  have hZt_int : IntegrableOn (Z t) B P := Integrable.integrableOn <|
    (integrable_const (1 : ℝ)).mono' (measurable_cexp_nat_sub u (hN_adap.measurable (i := t))
      (hN_adap.measurable (i := s))).aestronglyMeasurable (ae_of_all P fun ω ↦ (hZ_norm t ω).le)
  rw [integral_sub (hZt_int.mul_const (W t))
      (integrableOn_const (measure_lt_top P B).ne),
    integral_mul_const, setIntegral_const, Complex.real_smul, mul_one, sub_eq_zero] at hlim_zero
  have hZ_congr :
      ∫ ω in B, cexp (I * (u : ℂ) * ((N t ω - N s ω : ℕ) : ℂ)) ∂P = ∫ ω in B, Z t ω ∂P :=
    setIntegral_congr_ae (ℱ.le s B hB) (hpath.mono fun ω hω _ ↦ by
      dsimp only [Z]; rw [Nat.cast_sub (hω.1 hs (hs.trans hst) hst)])
  have hWt_inv : W t * cexp (((rate : ℝ) : ℂ) * c) = 1 := by
    dsimp only [W]; rw [show ((rate : ℝ) : ℂ) = (A t : ℂ) - (A s : ℂ) by
      rw [← Complex.ofReal_sub]; exact congrArg Complex.ofReal hA_sub.symm, ← Complex.exp_add,
      show -c * ((A t : ℂ) - (A s : ℂ)) + ((A t : ℂ) - (A s : ℂ)) * c = 0 by ring, Complex.exp_zero]
  rw [hZ_congr, show (∫ ω in B, Z t ω ∂P) =
    ((∫ ω in B, Z t ω ∂P) * W t) * cexp (((rate : ℝ) : ℂ) * c) by rw [mul_assoc, hWt_inv, mul_one],
    hlim_zero]

/-- Random-variable independence specialization of
`indep_and_hasLaw_poissonMeasure_of_martingale` for any `ℱ s`-measurable map `Z`. -/
theorem indepFun_and_hasLaw_poissonMeasure_of_martingale {β : Type*} [MeasurableSpace β]
    (hr_nonneg : ∀ s ≥ 0, 0 ≤ r₀ s) (hr_int : ∀ t ≥ 0, IntegrableOn r₀ (Ioc 0 t))
    (hN_adap : Adapted ℱ N) (hpath : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ N t ω) (Ici 0) ∧
      (∀ t ≥ 0, ContinuousWithinAt (fun u ↦ N u ω) (Ici t) t) ∧
      (∀ x > 0, ∃ δ > 0, ∀ y, x - δ < y → y < x → N x ω - N y ω ≤ 1))
    (hmart : Martingale (fun t ω ↦ (N t ω : ℝ) - ∫ s in Ioc 0 t, r₀ s) ℱ P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {Z : Ω → β} (hZ : Measurable[ℱ s] Z) :
    IndepFun (fun ω ↦ N t ω - N s ω) Z P ∧ HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure
      ⟨∫ u in Ioc s t, r₀ u, setIntegral_nonneg measurableSet_Ioc fun u hu ↦
        hr_nonneg u (hs.trans hu.1.le)⟩) P := by
  obtain ⟨hind, hlaw⟩ := indep_and_hasLaw_poissonMeasure_of_martingale
    hr_nonneg hr_int hN_adap hpath hmart hs hst
  exact ⟨indep_of_indep_of_le_right hind hZ.comap_le, hlaw⟩

/-- Converse continuous-time Watanabe characterization: if `N` is `ℱ`-adapted, vanishes `P`-a.e.
on `(-∞, 0]`, and has `P`-a.e. monotone increments `N t - N s` on `[0, ∞)` that are `P`-independent
of `ℱ s` with Poisson law of mean `∫ u in Ioc s t, r₀ u`, then `(s, _) ↦ r₀ s` is an
`(ℱ, P)`-stochastic intensity of `(N · · : ℝ)`. -/
theorem isStochasticIntensity_of_indep_hasLaw_poissonMeasure (hr_nonneg : ∀ s ≥ 0, 0 ≤ r₀ s)
    (hr_int : ∀ t ≥ 0, IntegrableOn r₀ (Ioc 0 t)) (hN_adap : Adapted ℱ N)
    (hN_nonpos : ∀ r ≤ 0, N r =ᵐ[P] 0) (hN_mono : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → N s ≤ᵐ[P] N t)
    (hindep : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ N t ω - N s ω) inferInstance) (ℱ s) P)
    (hlaw : ∀ ⦃s t : ℝ⦄ (hs : 0 ≤ s), s ≤ t → HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure
      ⟨∫ u in Ioc s t, r₀ u, setIntegral_nonneg measurableSet_Ioc fun u hu ↦
        hr_nonneg u (hs.trans hu.1.le)⟩) P) :
    IsStochasticIntensity ℱ P (fun t ω ↦ (N t ω : ℝ)) (fun s _ ↦ r₀ s) := by
  refine ⟨fun t ht _ ↦ hr_nonneg t ht, fun t ht _ ↦ hr_int t ht,
    fun t ↦ @measurable_const ℝ Ω _ (ℱ t) _, fun _ ↦ integrable_const _, ?_⟩
  have hinc_int_mean {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      Integrable (fun ω ↦ ((N t ω - N s ω : ℕ) : ℝ)) P ∧
        ∫ ω, ((N t ω - N s ω : ℕ) : ℝ) ∂P = ∫ u in Ioc s t, r₀ u := by
    let rate : ℝ≥0 := ⟨∫ u in Ioc s t, r₀ u,
      setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hr_nonneg u (hs.trans hu.1.le)⟩
    obtain ⟨hLp, hmean⟩ := hasLaw_cast_memLp_and_mean ((hasLaw_map (P := poissonMeasure rate)
      (X := (Nat.cast : ℕ → ℝ)) Measurable.of_discrete.aemeasurable).comp (hlaw hs hst)) 1
    exact ⟨hLp.integrable le_rfl, hmean⟩
  have hN_int (t : ℝ) : Integrable (fun ω ↦ (N t ω : ℝ)) P := by
    rcases le_or_gt t 0 with ht | ht
    · exact (integrable_zero Ω ℝ P).congr (by filter_upwards [hN_nonpos t ht] with ω hω; simp [hω])
    · exact (hinc_int_mean le_rfl ht.le).1.congr
        (by filter_upwards [hN_nonpos 0 le_rfl] with ω hω; simp [hω])
  refine martingale_of_centered_indep_inc
    ((Adapted.stronglyAdapted fun t ↦ measurable_from_top.comp (hN_adap t)).sub
      (stronglyAdapted_const' ℱ fun t ↦ ∫ s in Ioc 0 t, r₀ s))
    (fun t ↦ (hN_int t).sub (integrable_const _))
    (fun r hr ↦ by filter_upwards [hN_nonpos r hr] with ω hω
                   simp [compensatedCount_apply, Ioc_eq_empty (not_lt.mpr hr), hω])
    fun s t hs hst ↦ ?_
  obtain ⟨hinc_int, hinc_mean⟩ := hinc_int_mean hs hst
  have hA_sub := setIntegral_Ioc_sub hs hst (hr_int t (hs.trans hst))
  refine ⟨MeasurableSpace.comap (fun ω ↦ N t ω - N s ω) inferInstance,
    fun ω ↦ ((N t ω - N s ω : ℕ) : ℝ) - ∫ u in Ioc s t, r₀ u,
    ((hN_adap.measurable (i := t)).sub (hN_adap.measurable (i := s))).comap_le, hindep hs hst,
    ((measurable_from_top.comp (comap_measurable _)).sub
      (@measurable_const ℝ Ω _ _ _)).stronglyMeasurable, hinc_int.sub (integrable_const _), by
      rw [integral_sub hinc_int (integrable_const _), hinc_mean, integral_const, probReal_univ,
        one_smul, sub_self], ?_⟩
  filter_upwards [hN_mono hs hst] with ω hω
  simp only [compensatedCount_apply, integratedIntensity_apply, Pi.add_apply, Nat.cast_sub hω]
  linarith

/-- Two-way continuous-time Watanabe martingale characterization of inhomogeneous Poisson counting
processes under `P`-a.e. vanishing on `(-∞, 0]` and `P`-a.e. monotone right-continuous unit-jump
paths on `[0, ∞)`. -/
theorem isStochasticIntensity_deterministic_iff (hr_nonneg : ∀ s ≥ 0, 0 ≤ r₀ s)
    (hr_int : ∀ t ≥ 0, IntegrableOn r₀ (Ioc 0 t)) (hN_adap : Adapted ℱ N)
    (hN_nonpos : ∀ r ≤ 0, N r =ᵐ[P] 0) (hpath : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ N t ω) (Ici 0) ∧
      (∀ t ≥ 0, ContinuousWithinAt (fun u ↦ N u ω) (Ici t) t) ∧
      (∀ x > 0, ∃ δ > 0, ∀ y, x - δ < y → y < x → N x ω - N y ω ≤ 1)) :
    IsStochasticIntensity ℱ P (fun t ω ↦ (N t ω : ℝ)) (fun s _ ↦ r₀ s) ↔
      ∀ ⦃s t : ℝ⦄ (hs : 0 ≤ s), s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ N t ω - N s ω) inferInstance) (ℱ s) P ∧
        HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure ⟨∫ u in Ioc s t, r₀ u,
          setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hr_nonneg u (hs.trans hu.1.le)⟩) P :=
  ⟨fun h _ _ hs hst ↦
      indep_and_hasLaw_poissonMeasure_of_martingale hr_nonneg hr_int hN_adap hpath
        h.martingale_compensatedCount hs hst,
    fun h ↦ isStochasticIntensity_of_indep_hasLaw_poissonMeasure hr_nonneg hr_int hN_adap hN_nonpos
      (fun _ _ hs hst ↦ hpath.mono fun _ hω ↦ hω.1 hs (hs.trans hst) hst)
      (fun _ _ hs hst ↦ (h hs hst).1) (fun _ _ hs hst ↦ (h hs hst).2)⟩

end ContinuousTimeWatanabe

end WatanabeCharacterization

end ProbabilityTheory
