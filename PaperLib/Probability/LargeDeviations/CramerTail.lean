module

public import PaperLib.Probability.LargeDeviations.Cramer

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Exact Left-Tail Cramér Asymptotics and Moving-Threshold Limits

This module derives the exact one-sided left-tail Cramér limit theorem and its vanishing-threshold
corollary from `PaperLib.Probability.LargeDeviations.Cramer`:

1. **Exact left-tail Cramér theorem**: for i.i.d. real random variables `(Y_n)` with
   `0 ∈ interior (integrableExpSet (Y 0) P)` and any `x < P[Y 0]`,
   `((n + 1 : ℝ)⁻¹ : EReal) * ENNReal.log (P {ω | (n + 1 : ℝ)⁻¹ * ∑ k ∈ range (n + 1), Y k ω ≤ x})`
   converges to `-(cramerRate (Y 0) P x : EReal)` as `n → ∞`, covering interior points, atomic
   support endpoints, and points strictly below the essential infimum alike.
2. **Moving-threshold left-tail limit under finite rate domain**: for i.i.d. `L¹` real random
   variables `(Y_n)` with `0 < P[Y 0]` and `0 ∈ interior {x | cramerRate (Y 0) P x < ⊤}` (with no
   positive-tilt exponential moment assumption), the normalized log-probability of
   `{ω | (n + 1 : ℝ)⁻¹ * ∑ k ∈ range (n + 1), Y k ω ≤ ℓ / (n + 1)}` converges to
   `-(cramerRate (Y 0) P 0 : EReal)` for every `ℓ ≥ 0`.
3. **Nontrivial witness**: on the Bernoulli product space `ℕ → ℝ`, verifying the exact limit at
   `x = 1 / 4 < 1 / 2` and at the atomic support endpoint `x = 0`.

## Main declarations

* `ProbabilityTheory.tendsto_inv_mul_log_prob_empiricalMean_le_of_lt_integral`.
* `ProbabilityTheory.tendsto_inv_mul_log_prob_empiricalMean_le_div_of_cramerRate_finite`.
* `ProbabilityTheory.exists_nontrivial_cramerTail_witness`.

## References

* Patrick Forré, *Type-II Error Bounds for Test Supermartingales from Lower-Tail Hypotheses*,
  arXiv:2609.27766 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

section CramerTailLimits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma continuousOn_toReal_cramerRate_of_bdd {X : Ω → ℝ}
    {a b : ℝ} (hfin : ∀ y ∈ Set.Ioo a b, cramerRate X P y < ⊤) :
    ContinuousOn (fun y ↦ (cramerRate X P y).toReal) (Set.Ioo a b) := by
  have hconv : ConvexOn ℝ (Set.Ioo a b) (fun y ↦ (cramerRate X P y).toReal) := by
    refine ⟨convex_Ioo a b, fun x hx y hy c d hc hd hcd ↦ ?_⟩
    let c' : ℝ≥0 := ⟨c, hc⟩
    let d' : ℝ≥0 := ⟨d, hd⟩
    have hcd' : c' + d' = 1 := NNReal.eq hcd
    have hle := cramerRate_combo_le X P (x := x) (y := y) hcd'
    have hx_ne : cramerRate X P x ≠ ⊤ := (hfin x hx).ne
    have hy_ne : cramerRate X P y ≠ ⊤ := (hfin y hy).ne
    have hrhs_ne : (c' : ℝ≥0∞) * cramerRate X P x + (d' : ℝ≥0∞) * cramerRate X P y ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hx_ne,
        ENNReal.mul_ne_top ENNReal.coe_ne_top hy_ne⟩
    have hto := ENNReal.toReal_mono hrhs_ne hle
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hx_ne)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hy_ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at hto
    change (cramerRate X P (c * x + d * y)).toReal ≤
      c * (cramerRate X P x).toReal + d * (cramerRate X P y).toReal
    exact hto
  exact hconv.continuousOn isOpen_Ioo

private lemma sInf_cramerRate_Iic_eq [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    {x : ℝ} (hx : x ≤ P[X]) :
    sInf (cramerRate X P '' Set.Iic x) = cramerRate X P x := by
  refine le_antisymm (sInf_le ⟨x, Set.mem_Iic.mpr le_rfl, rfl⟩) (le_sInf ?_)
  rintro _ ⟨y, (hy : y ≤ x), rfl⟩
  exact antitoneOn_cramerRate_Iic hX (hy.trans hx) hx hy

private lemma cramerRate_ge_neg_log_atom_of_ae_ge [IsProbabilityMeasure P] {X : Ω → ℝ} {x : ℝ}
    (hX : AEMeasurable X P) (hge : ∀ᵐ ω ∂P, x ≤ X ω) :
    (-ENNReal.log (P {ω | X ω = x})).toENNReal ≤ cramerRate X P x := by
  have hint_neg (k : ℕ) : (-((k : ℝ) + 1)) ∈ integrableExpSet X P :=
    TauCeti.integrable_exp_mul_of_ge (-((k : ℝ) + 1)) x (by linarith) hX hge
  let F : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (-((k : ℝ) + 1) * (X ω - x))
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) P :=
    (((hX.sub_const x).const_mul _).exp).aestronglyMeasurable
  have hF_bound (k : ℕ) : ∀ᵐ ω ∂P, ‖F k ω‖ ≤ 1 := by
    filter_upwards [hge] with ω hω
    simpa [F, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff] using
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hω)
  have hF_lim : ∀ᵐ ω ∂P,
      Tendsto (fun k : ℕ ↦ F k ω) atTop (𝓝 ({ω' | X ω' = x}.indicator (fun _ ↦ (1 : ℝ)) ω)) := by
    filter_upwards [hge] with ω hω
    rcases hω.eq_or_lt with heq | hlt
    · have hmem : ω ∈ {ω' | X ω' = x} := heq.symm
      rw [Set.indicator_of_mem hmem]
      have hfn : (fun k : ℕ ↦ F k ω) = fun _ ↦ (1 : ℝ) := by
        ext k; dsimp [F]; rw [heq, sub_self, mul_zero, Real.exp_zero]
      rw [hfn]; exact tendsto_const_nhds
    · have hnot : ω ∉ {ω' | X ω' = x} := hlt.ne'
      rw [Set.indicator_of_notMem hnot]
      have hlin : Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1) * (X ω - x)) atTop atBot := by
        have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * (X ω - x)) atTop atTop :=
          h1.atTop_mul_const (sub_pos.mpr hlt)
        exact (tendsto_neg_atTop_atBot.comp h2).congr fun k ↦ by dsimp; ring
      exact Real.tendsto_exp_atBot.comp hlin
  have hint_tend : Tendsto (fun k : ℕ ↦ ∫ ω, F k ω ∂P) atTop (𝓝 (P.real {ω | X ω = x})) := by
    have h := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
      (integrable_const 1) hF_bound hF_lim
    let S : Ω → ℝ := hX.mk X
    have hS_meas : Measurable S := hX.measurable_mk
    have hS_ae : X =ᵐ[P] S := hX.ae_eq_mk
    have hset : ({ω | X ω = x} : Set Ω) =ᵐ[P] {ω | S ω = x} :=
      hS_ae.mono fun ω hω ↦ by simp [hω]
    have hind_ae : (fun ω ↦ {ω' | X ω' = x}.indicator (fun _ ↦ (1 : ℝ)) ω) =ᵐ[P]
        fun ω ↦ {ω' | S ω' = x}.indicator (fun _ ↦ (1 : ℝ)) ω :=
      hS_ae.mono fun ω hω ↦ by
        by_cases hsx : S ω = x <;> simp [hω, hsx]
    have hint_eq :
        ∫ ω, {ω' | X ω' = x}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real {ω | X ω = x} := by
      rw [integral_congr_ae hind_ae,
        show (fun ω ↦ {ω' | S ω' = x}.indicator (fun _ ↦ (1 : ℝ)) ω) =
          (S ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) from rfl,
        integral_indicator (hS_meas (measurableSet_singleton x)),
        setIntegral_const, smul_eq_mul, mul_one]
      exact measureReal_congr hset.symm
    rwa [hint_eq] at h
  have hFk_eq (k : ℕ) : ∫ ω, F k ω ∂P =
      Real.exp (cgf X P (-((k : ℝ) + 1)) - (-((k : ℝ) + 1)) * x) := by
    have hexp_cgf := exp_cgf (hint_neg k)
    rw [sub_eq_add_neg, Real.exp_add, hexp_cgf, mgf, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp [F]
    rw [← Real.exp_add]
    congr 1
    ring
  by_cases hp0 : P {ω | X ω = x} = 0
  · rw [hp0, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top, top_le_iff, eq_top_iff]
    refine le_of_forall_lt fun b hb ↦ ?_
    lift b to ℝ≥0 using hb.ne_top
    have hp_real : P.real {ω | X ω = x} = 0 := by simp [measureReal_def, hp0]
    rw [hp_real] at hint_tend
    obtain ⟨k, hk⟩ := (hint_tend.eventually (gt_mem_nhds (Real.exp_pos (-((b : ℝ) + 1))))).exists
    rw [hFk_eq k, Real.exp_lt_exp] at hk
    refine lt_of_lt_of_le ?_ (le_cramerRate_of_mem (hint_neg k) x)
    calc
      (b : ℝ≥0∞) = ENNReal.ofReal (b : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ < ENNReal.ofReal ((b : ℝ) + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      _ ≤ ENNReal.ofReal (-((k : ℝ) + 1) * x - cgf X P (-((k : ℝ) + 1))) :=
        ENNReal.ofReal_le_ofReal (by linarith)
  · have hp_pos : 0 < P.real {ω | X ω = x} :=
      ENNReal.toReal_pos hp0 (measure_ne_top P _)
    have hlog_eq : (-ENNReal.log (P {ω | X ω = x})).toENNReal =
        ENNReal.ofReal (-Real.log (P.real {ω | X ω = x})) := by
      rw [ENNReal.log_pos_real hp0 (measure_ne_top P _), ← EReal.coe_neg,
        EReal.real_coe_toENNReal]
      simp [measureReal_def]
    rw [hlog_eq]
    have hlog_tend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal
        ((-((k : ℝ) + 1)) * x - cgf X P (-((k : ℝ) + 1))))
        atTop (𝓝 (ENNReal.ofReal (-Real.log (P.real {ω | X ω = x})))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h1 := ((ContinuousAt.tendsto (Real.continuousAt_log hp_pos.ne')).comp hint_tend).neg
      refine h1.congr fun k ↦ ?_
      change -(Real.log (∫ ω, F k ω ∂P)) = (-((k : ℝ) + 1)) * x - cgf X P (-((k : ℝ) + 1))
      rw [hFk_eq k, Real.log_exp]
      ring
    exact le_of_tendsto hlog_tend (Eventually.of_forall fun k ↦
      le_cramerRate_of_mem (hint_neg k) x)

private lemma cramerRate_lt_top_of_left_pos [IsProbabilityMeasure P] {X : Ω → ℝ} {x : ℝ}
    (hX : Integrable X P) (hx : x ≤ P[X]) (hpos : 0 < P {ω | X ω < x}) :
    cramerRate X P x < ⊤ := by
  have hunion : {ω | X ω < x} = ⋃ m : ℕ, {ω | X ω ≤ x - 1 / ((m : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      have h1 : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  obtain ⟨m, hm_ne0⟩ : ∃ m : ℕ, P {ω | X ω ≤ x - 1 / ((m : ℝ) + 1)} ≠ 0 := by
    by_contra! hall
    exact hpos.ne' (hunion ▸ measure_iUnion_null hall)
  let δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let A : Set Ω := {ω | X ω ≤ x - δ}
  have hp_real : 0 < P.real A := ENNReal.toReal_pos hm_ne0 (measure_ne_top P A)
  rw [cramerRate_eq_cramerRateNeg_of_le hX hx]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := -Real.log (P.real A)))
  rw [cramerRateNeg_def]
  refine sSup_le ?_
  rintro _ ⟨t, ⟨ht, ht0⟩, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  let S : Ω → ℝ := hX.aemeasurable.mk X
  have hS_meas : Measurable S := hX.aemeasurable.measurable_mk
  have hS_ae : X =ᵐ[P] S := hX.aemeasurable.ae_eq_mk
  let A' : Set Ω := {ω | S ω ≤ x - δ}
  have hA'_meas : MeasurableSet A' := measurableSet_le hS_meas measurable_const
  have hA_ae : A =ᵐ[P] A' := hS_ae.mono fun ω hω ↦ by simp [A, A', hω]
  have hp_A' : P.real A' = P.real A := (measureReal_congr hA_ae).symm
  have hmgf_ge : P.real A * Real.exp (t * x) ≤ mgf X P t := by
    rw [mgf, ← hp_A']
    calc
      P.real A' * Real.exp (t * x) = ∫ _ in A', Real.exp (t * x) ∂P := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ω in A', Real.exp (t * X ω) ∂P := by
        refine setIntegral_mono_ae_restrict (integrableOn_const (by finiteness)) ht.integrableOn ?_
        filter_upwards [ae_restrict_of_ae hS_ae, ae_restrict_mem hA'_meas] with ω hω hmem
        refine Real.exp_le_exp.mpr ?_
        have hXle : X ω ≤ x - δ := hω.trans_le hmem
        have hXle_x : X ω ≤ x := by linarith
        exact mul_le_mul_of_nonpos_left hXle_x ht0
      _ ≤ ∫ ω, Real.exp (t * X ω) ∂P :=
        setIntegral_le_integral ht (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hlog := Real.log_le_log (mul_pos hp_real (Real.exp_pos _)) hmgf_ge
  rw [Real.log_mul hp_real.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  change t * x - Real.log (mgf X P t) ≤ -Real.log (P.real A)
  linarith

private lemma le_liminf_open_left_interior [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hY0_int : Integrable (Y 0) P) {x : ℝ} (hx : x < P[Y 0])
    (hleft_pos : 0 < P {ω | Y 0 ω < x}) (hx_fin : cramerRate (Y 0) P x < ⊤) :
    -(cramerRate (Y 0) P x : EReal) ≤
      liminf (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), Y k ω))
          (Set.Iio x))) atTop := by
  have hunion : {ω | Y 0 ω < x} = ⋃ m : ℕ, {ω | Y 0 ω < x - 1 / ((m : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      have h1 : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  obtain ⟨m, hm_ne0⟩ : ∃ m : ℕ, P {ω | Y 0 ω < x - 1 / ((m : ℝ) + 1)} ≠ 0 := by
    by_contra! hall
    exact hleft_pos.ne' (hunion ▸ measure_iUnion_null hall)
  let a : ℝ := x - 1 / ((m : ℝ) + 1)
  have hax : a < x := sub_lt_self x (by positivity)
  let b : ℝ := (x + P[Y 0]) / 2
  have hxb : x < b := by dsimp [b]; linarith
  have hbm : b < P[Y 0] := by dsimp [b]; linarith
  have hfin_Ioo : ∀ y ∈ Set.Ioo a b, cramerRate (Y 0) P y < ⊤ := fun y hy ↦ by
    have hay : cramerRate (Y 0) P y ≤ cramerRate (Y 0) P a :=
      antitoneOn_cramerRate_Iic hY0_int (hax.le.trans hx.le) (hy.2.le.trans hbm.le) hy.1.le
    exact hay.trans_lt (cramerRate_lt_top_of_left_pos hY0_int (hax.le.trans hx.le)
      (pos_iff_ne_zero.mpr hm_ne0))
  have hcont := continuousOn_toReal_cramerRate_of_bdd hfin_Ioo
  have hx_mem : x ∈ Set.Ioo a b := ⟨hax, hxb⟩
  have hcont_at : ContinuousAt (fun y ↦ (cramerRate (Y 0) P y).toReal) x :=
    hcont.continuousAt (isOpen_Ioo.mem_nhds hx_mem)
  have hopen := le_liminf_empiricalMean_isOpen hindep hident (isOpen_Iio (a := x))
  refine le_trans ?_ hopen
  rw [EReal.neg_le_neg_iff]
  have hinf_le : ∀ y ∈ Set.Ioo a x, sInf (cramerRate (Y 0) P '' Set.Iio x) ≤ cramerRate (Y 0) P y :=
    fun y hy ↦ sInf_le ⟨y, hy.2, rfl⟩
  have hseq : Tendsto (fun k : ℕ ↦ x - (x - a) / ((k : ℝ) + 2)) atTop (𝓝 x) := by
    have h0 : Tendsto (fun k : ℕ ↦ (x - a) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  have hmem_k (k : ℕ) : x - (x - a) / ((k : ℝ) + 2) ∈ Set.Ioo a x := by
    have hpos : 0 < (x - a) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hax) (by positivity)
    have hlt : (x - a) / ((k : ℝ) + 2) < x - a := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [sub_pos.mpr hax, Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by linarith, by linarith⟩
  have htend_val : Tendsto (fun k : ℕ ↦ ENNReal.ofReal
      (cramerRate (Y 0) P (x - (x - a) / ((k : ℝ) + 2))).toReal)
      atTop (𝓝 (ENNReal.ofReal (cramerRate (Y 0) P x).toReal)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hcont_at.tendsto.comp hseq)
  rw [ENNReal.ofReal_toReal hx_fin.ne] at htend_val
  have hle_k : ∀ k : ℕ, sInf (cramerRate (Y 0) P '' Set.Iio x) ≤
      ENNReal.ofReal (cramerRate (Y 0) P (x - (x - a) / ((k : ℝ) + 2))).toReal := fun k ↦ by
    have hm_k := hmem_k k
    rw [ENNReal.ofReal_toReal (hfin_Ioo _ ⟨hm_k.1, hm_k.2.trans hxb⟩).ne]
    exact hinf_le _ hm_k
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (ge_of_tendsto htend_val (Eventually.of_forall hle_k))

/-- **Exact one-sided left-tail Cramér limit**: for i.i.d. real random variables `(Y_n)` on a
probability space with `0 ∈ interior (integrableExpSet (Y 0) P)` and any `x < P[Y 0]`,
`((n + 1 : ℝ)⁻¹ : EReal) * ENNReal.log (P {ω | (n + 1 : ℝ)⁻¹ * ∑ k ∈ range (n + 1), Y k ω ≤ x})`
tends to `-(cramerRate (Y 0) P x : EReal)` as `n → ∞`. -/
theorem tendsto_inv_mul_log_prob_empiricalMean_le_of_lt_integral [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P) (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (h0 : 0 ∈ interior (integrableExpSet (Y 0) P)) {x : ℝ} (hx : x < P[Y 0]) :
    Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), Y k ω ≤ x}))
      atTop (𝓝 (-(cramerRate (Y 0) P x : EReal))) := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), Y k ω
  let u : ℕ → EReal := fun n ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | S n ω ≤ x})
  have hY0_int : Integrable (Y 0) P := integrable_of_mem_interior_integrableExpSet h0
  have hY0_meas : AEMeasurable (Y 0) P := (hident 0).aemeasurable_fst
  have hmap (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) : (P.map (S n)) A = P (S n ⁻¹' A) :=
    Measure.map_apply_of_aemeasurable
      ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hident k).aemeasurable_fst).const_mul _) hA
  have hlimsup : limsup u atTop ≤ -(cramerRate (Y 0) P x : EReal) := by
    have hcl := limsup_empiricalMean_isClosed_le hindep hident hY0_int (isClosed_Iic (a := x))
    rw [sInf_cramerRate_Iic_eq hY0_int hx.le] at hcl
    refine le_trans ?_ hcl
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    rw [hmap n measurableSet_Iic]
    rfl
  refine tendsto_of_le_liminf_of_limsup_le ?_ hlimsup
  by_cases hleft0 : P {ω | Y 0 ω < x} = 0
  · have hae_ge : ∀ᵐ ω ∂P, x ≤ Y 0 ω := by
      rw [ae_iff]; simpa only [not_le] using hleft0
    by_cases hatom0 : P {ω | Y 0 ω = x} = 0
    · have hrate_top : cramerRate (Y 0) P x = ⊤ :=
        top_le_iff.mp ((by simp [hatom0] : ⊤ ≤ (-ENNReal.log (P {ω | Y 0 ω = x})).toENNReal).trans
          (cramerRate_ge_neg_log_atom_of_ae_ge hY0_meas hae_ge))
      rw [hrate_top, EReal.coe_ennreal_top, EReal.neg_top]
      exact bot_le
    · let μ : Measure ℝ := P.map (Y 0)
      have : IsProbabilityMeasure μ :=
        (Measure.isProbabilityMeasure_map_iff hY0_meas).mpr inferInstance
      let T : Ω → ℝ := hY0_meas.mk (Y 0)
      have hT_meas : Measurable T := hY0_meas.measurable_mk
      have hT_ae : Y 0 =ᵐ[P] T := hY0_meas.ae_eq_mk
      have hp_eq : μ {x} = P {ω | Y 0 ω = x} := by
        dsimp [μ]
        rw [Measure.map_congr hT_ae, Measure.map_apply hT_meas (measurableSet_singleton x)]
        exact measure_congr (hT_ae.mono fun ω hω ↦ by simp [hω])
      have hp_ne0 : μ {x} ≠ 0 := hp_eq.symm ▸ hatom0
      have hp_ne_top : μ {x} ≠ ⊤ := measure_ne_top μ {x}
      have hprob_ge (n : ℕ) : (μ {x}) ^ (n + 1) ≤ P {ω | S n ω ≤ x} := by
        let avg : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ ((n + 1 : ℝ))⁻¹ * ∑ i, y i
        have havg_meas : Measurable avg := by fun_prop
        let tup : Ω → Fin (n + 1) → ℝ := fun ω i ↦ Y (i : ℕ) ω
        have htup_meas : ∀ i : Fin (n + 1), AEMeasurable (Y (i : ℕ)) P :=
          fun i ↦ (hident (i : ℕ)).aemeasurable_fst
        have hpi_eq : P.map tup = Measure.pi (fun _ : Fin (n + 1) ↦ μ) :=
          ((hindep.precomp Fin.val_injective).map_fun_eq_pi_map htup_meas).trans
            (congrArg Measure.pi (funext fun i ↦ (hident (i : ℕ)).map_eq))
        have hcomp : S n = avg ∘ tup := by
          ext ω; simp only [S, avg, tup, Function.comp_apply]
          rw [← Fin.sum_univ_eq_sum_range (fun k ↦ Y k ω) (n + 1)]
        have hlaw : P {ω | S n ω ≤ x} = Measure.pi (fun _ : Fin (n + 1) ↦ μ)
            {y : Fin (n + 1) → ℝ | avg y ≤ x} := by
          change P (S n ⁻¹' Set.Iic x) =
            (Measure.pi fun _ : Fin (n + 1) ↦ μ) (avg ⁻¹' Set.Iic x)
          rw [← hmap n measurableSet_Iic, hcomp,
            ← AEMeasurable.map_map_of_aemeasurable havg_meas.aemeasurable
              (AEMeasurable.of_eval htup_meas), hpi_eq,
            Measure.map_apply havg_meas measurableSet_Iic]
        rw [hlaw]
        have hsub : (Set.univ.pi fun _ : Fin (n + 1) ↦ ({x} : Set ℝ)) ⊆
            {y : Fin (n + 1) → ℝ | avg y ≤ x} := by
          intro y hy
          simp only [Set.mem_univ_pi, Set.mem_singleton_iff] at hy
          simp only [Set.mem_ofPred_eq, avg, hy, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          push_cast
          rw [inv_mul_cancel_left₀ hn_pos.ne']
        calc
          (μ {x}) ^ (n + 1) = ∏ _i : Fin (n + 1), μ {x} := by simp
          _ = Measure.pi (fun _ : Fin (n + 1) ↦ μ) (Set.univ.pi fun _ ↦ {x}) :=
            (Measure.pi_pi (fun _ ↦ μ) (fun _ ↦ {x})).symm
          _ ≤ Measure.pi (fun _ : Fin (n + 1) ↦ μ) {y | avg y ≤ x} := measure_mono hsub
      have hrate_ge := cramerRate_ge_neg_log_atom_of_ae_ge hY0_meas hae_ge
      have hlog_real : ENNReal.log (μ {x}) = (Real.log ((μ {x}).toReal) : EReal) :=
        ENNReal.log_pos_real hp_ne0 hp_ne_top
      have hconst_n (n : ℕ) : (Real.log ((μ {x}).toReal) : EReal) ≤ u n := by
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn_nn : (0 : EReal) ≤ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) :=
          EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le)
        have hmon := mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hprob_ge n)) hn_nn
        rw [ENNReal.log_pow, hlog_real] at hmon
        have hsimp : (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
            (((n + 1 : ℕ) : EReal) * (Real.log ((μ {x}).toReal) : EReal)) =
              (Real.log ((μ {x}).toReal) : EReal) := by
          have hcast : ((n + 1 : ℕ) : EReal) = (((n : ℝ) + 1 : ℝ) : EReal) := by push_cast; rfl
          rw [hcast, ← EReal.coe_mul, ← EReal.coe_mul]
          congr 1
          field_simp [hn_pos.ne']
        rwa [hsimp] at hmon
      have hrate_le : -(cramerRate (Y 0) P x : EReal) ≤ (Real.log ((μ {x}).toReal) : EReal) := by
        have h1 : ENNReal.ofReal (-Real.log ((μ {x}).toReal)) ≤ cramerRate (Y 0) P x := by
          rw [← hp_eq, hlog_real, ← EReal.coe_neg, EReal.real_coe_toENNReal] at hrate_ge
          exact hrate_ge
        have hnn : 0 ≤ -Real.log ((μ {x}).toReal) :=
          neg_nonneg.mpr (Real.log_nonpos (ENNReal.toReal_nonneg)
            (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)))
        have h2 :
            (((-Real.log ((μ {x}).toReal)) : ℝ) : EReal) ≤ (cramerRate (Y 0) P x : EReal) := by
          calc
            (((-Real.log ((μ {x}).toReal)) : ℝ) : EReal)
              = ((ENNReal.ofReal (-Real.log ((μ {x}).toReal)) : ℝ≥0∞) : EReal) := by
                  rw [EReal.coe_ennreal_ofReal, max_eq_left hnn]
            _ ≤ (cramerRate (Y 0) P x : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h1
        simpa [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr h2
      exact hrate_le.trans (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hconst_n))
  · have hleft_pos : 0 < P {ω | Y 0 ω < x} := pos_iff_ne_zero.mpr hleft0
    have hx_fin : cramerRate (Y 0) P x < ⊤ :=
      cramerRate_lt_top_of_left_pos hY0_int hx.le hleft_pos
    have hliminf_open := le_liminf_open_left_interior hindep hident hY0_int hx hleft_pos hx_fin
    refine hliminf_open.trans (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
    have hn_nn : (0 : EReal) ≤ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (inv_nonneg.mpr (by positivity))
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_) hn_nn
    rw [hmap n measurableSet_Iio]
    exact measure_mono fun ω (hω : S n ω < x) ↦ hω.le

/-- **Moving-threshold left-tail Cramér limit under finite rate domain**: for i.i.d. `L¹` real
random variables `(Y_n)` on a probability space with `0 < P[Y 0]`,
`0 ∈ interior {x : ℝ | cramerRate (Y 0) P x < ⊤}`, and any `ℓ ≥ 0`,
`((n + 1 : ℝ)⁻¹ : EReal) * ENNReal.log (P {ω | (n + 1 : ℝ)⁻¹ * ∑ k ∈ range (n + 1), Y k ω`
`≤ ℓ / (n + 1)})` tends to `-(cramerRate (Y 0) P 0 : EReal)` as `n → ∞`. -/
theorem tendsto_inv_mul_log_prob_empiricalMean_le_div_of_cramerRate_finite [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P) (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hY0_int : Integrable (Y 0) P) (hc_pos : 0 < P[Y 0])
    (h0_int : 0 ∈ interior {x : ℝ | cramerRate (Y 0) P x < ⊤}) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), Y k ω ≤
          ℓ / ((n : ℝ) + 1)}))
      atTop (𝓝 (-(cramerRate (Y 0) P 0 : EReal))) := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), Y k ω
  let v : ℕ → EReal := fun n ↦
    (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | S n ω ≤ ℓ / ((n : ℝ) + 1)})
  have hmap (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) : (P.map (S n)) A = P (S n ⁻¹' A) :=
    Measure.map_apply_of_aemeasurable
      ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hident k).aemeasurable_fst).const_mul _) hA
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0_int
  obtain ⟨r, hr_pos, hball⟩ := h0_int
  let δ : ℝ := min (r / 2) (P[Y 0] / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hc_pos)
  have hfin_Ioo : ∀ y ∈ Set.Ioo (-δ) δ, cramerRate (Y 0) P y < ⊤ := fun y hy ↦ by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hδr : δ ≤ r / 2 := min_le_left _ _
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
  have h0_fin : cramerRate (Y 0) P 0 < ⊤ := hfin_Ioo 0 h0_mem
  have hcont_at : ContinuousAt (fun y ↦ (cramerRate (Y 0) P y).toReal) 0 :=
    (continuousOn_toReal_cramerRate_of_bdd hfin_Ioo).continuousAt (isOpen_Ioo.mem_nhds h0_mem)
  have hleft_pos : 0 < P {ω | Y 0 ω < 0} := by
    by_contra hle
    have h0_prob : P {ω | Y 0 ω < 0} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hae_ge : ∀ᵐ ω ∂P, -δ / 2 ≤ Y 0 ω := by
      have hae0 : ∀ᵐ ω ∂P, 0 ≤ Y 0 ω := by rw [ae_iff]; simpa only [not_le] using h0_prob
      filter_upwards [hae0] with ω hω using by linarith
    have hatom_zero : P {ω | Y 0 ω = -δ / 2} = 0 := by
      refine measure_mono_null (fun ω (hω : Y 0 ω = -δ / 2) ↦ ?_) h0_prob
      simp only [Set.mem_ofPred_eq]
      linarith
    have htop : cramerRate (Y 0) P (-δ / 2) = ⊤ :=
      top_le_iff.mp
        ((by simp [hatom_zero] : ⊤ ≤ (-ENNReal.log (P {ω | Y 0 ω = -δ / 2})).toENNReal).trans
          (cramerRate_ge_neg_log_atom_of_ae_ge hY0_int.aemeasurable hae_ge))
    exact (hfin_Ioo (-δ / 2) ⟨by linarith, by linarith⟩).ne htop
  have hliminf : -(cramerRate (Y 0) P 0 : EReal) ≤ liminf v atTop := by
    have hopen := le_liminf_open_left_interior hindep hident hY0_int hc_pos hleft_pos h0_fin
    refine hopen.trans (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
    have hn_nn : (0 : EReal) ≤ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (inv_nonneg.mpr (by positivity))
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_) hn_nn
    rw [hmap n measurableSet_Iio]
    exact measure_mono fun ω (hω : S n ω < 0) ↦ hω.le.trans (div_nonneg hℓ (by positivity))
  have hlimsup : limsup v atTop ≤ -(cramerRate (Y 0) P 0 : EReal) := by
    have hfor_eps : ∀ k : ℕ,
        limsup v atTop ≤ -(cramerRate (Y 0) P (δ / ((k : ℝ) + 2)) : EReal) := fun k ↦ by
      let ε : ℝ := δ / ((k : ℝ) + 2)
      have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
      have hε_lt_δ : ε < δ := by
        dsimp [ε]
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hε_le_mean : ε ≤ P[Y 0] := hε_lt_δ.le.trans ((min_le_right _ _).trans (by linarith))
      have hev : ∀ᶠ n : ℕ in atTop, ℓ / ((n : ℝ) + 1) ≤ ε := by
        have htend0 : Tendsto (fun n : ℕ ↦ ℓ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact (htend0.eventually (gt_mem_nhds hε_pos)).mono fun _ h ↦ h.le
      have hcl := limsup_empiricalMean_isClosed_le hindep hident hY0_int (isClosed_Iic (a := ε))
      rw [sInf_cramerRate_Iic_eq hY0_int hε_le_mean] at hcl
      refine le_trans ?_ hcl
      refine limsup_le_limsup (hev.mono fun n hn ↦ ?_)
      have hn_nn : (0 : EReal) ≤ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) :=
        EReal.coe_nonneg.mpr (inv_nonneg.mpr (by positivity))
      refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_) hn_nn
      rw [hmap n measurableSet_Iic]
      exact measure_mono fun ω (hω : S n ω ≤ ℓ / ((n : ℝ) + 1)) ↦ hω.trans hn
    have hseq : Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend_ereal : Tendsto (fun k : ℕ ↦ -(cramerRate (Y 0) P (δ / ((k : ℝ) + 2)) : EReal))
        atTop (𝓝 (-(cramerRate (Y 0) P 0 : EReal))) := by
      have hreal_tend := (hcont_at.tendsto.comp hseq).neg
      have heq_k (k : ℕ) : -(cramerRate (Y 0) P (δ / ((k : ℝ) + 2)) : EReal) =
          ((-(cramerRate (Y 0) P (δ / ((k : ℝ) + 2))).toReal : ℝ) : EReal) := by
        have hlt : δ / ((k : ℝ) + 2) < δ := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hfin_k := hfin_Ioo (δ / ((k : ℝ) + 2))
          ⟨by linarith [div_pos hδ_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)], hlt⟩
        rw [← ENNReal.ofReal_toReal hfin_k.ne, EReal.coe_ennreal_ofReal,
          max_eq_left ENNReal.toReal_nonneg, EReal.coe_neg,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      have heq_0 : -(cramerRate (Y 0) P 0 : EReal) =
          ((-(cramerRate (Y 0) P 0).toReal : ℝ) : EReal) := by
        rw [← ENNReal.ofReal_toReal h0_fin.ne, EReal.coe_ennreal_ofReal,
          max_eq_left ENNReal.toReal_nonneg, EReal.coe_neg,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      rw [heq_0]
      exact ((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
        hreal_tend).congr fun k ↦ (heq_k k).symm
    exact ge_of_tendsto htend_ereal (Eventually.of_forall hfor_eps)
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup

/-- **Nontrivial witness for left-tail Cramér limits** on the infinite Bernoulli product space
`ℕ → ℝ`: for i.i.d. `{0, 1}`-valued fair-coin coordinates `(Y_k)` with mean `1 / 2`, both the
interior left-tail limit at `x = 1 / 4` and the atomic boundary left-tail limit at `x = 0` hold
with strictly positive finite Cramér rates. -/
theorem exists_nontrivial_cramerTail_witness :
    ∃ (P : Measure (ℕ → ℝ)) (Y : ℕ → (ℕ → ℝ) → ℝ),
      Nontrivial (ℕ → ℝ) ∧
      IsProbabilityMeasure P ∧
      iIndepFun Y P ∧
      (∀ k, IdentDistrib (Y k) (Y 0) P P) ∧
      0 ∈ interior (integrableExpSet (Y 0) P) ∧
      P[Y 0] = 1 / 2 ∧
      0 < cramerRate (Y 0) P (1 / 4) ∧
      cramerRate (Y 0) P (1 / 4) < ⊤ ∧
      Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), Y k ω ≤ 1 / 4}))
        atTop (𝓝 (-(cramerRate (Y 0) P (1 / 4) : EReal))) ∧
      Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), Y k ω ≤ 0}))
        atTop (𝓝 (-(cramerRate (Y 0) P 0 : EReal))) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 p
  let _ : IsProbabilityMeasure μ := inferInstance
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hmap_k (k : ℕ) : P.map (Y k) = μ := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) k
  have hindep : iIndepFun Y P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_apply k)]
    simp [P, Y, hmap_k]
  have hident (k : ℕ) : IdentDistrib (Y k) (Y 0) P P :=
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmap_k k).trans (hmap_k 0).symm⟩
  have hdom : integrableExpSet (Y 0) P = Set.univ := by
    have h1 : integrableExpSet id (P.map (Y 0)) = integrableExpSet (Y 0) P := by
      ext t
      exact integrable_map_measure ((measurable_const_mul t).exp.aestronglyMeasurable)
        (measurable_pi_apply 0).aemeasurable
    rw [← h1, hmap_k 0, integrableExpSet_id_bernoulliMeasure]
  have h0_int : 0 ∈ interior (integrableExpSet (Y 0) P) := by simp [hdom]
  have hmean : P[Y 0] = 1 / 2 := by
    have hm : ∫ ω, Y 0 ω ∂P = ∫ x : ℝ, id x ∂(P.map (Y 0)) :=
      (integral_map (φ := Y 0) (f := id)
        (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id).symm
    rw [hm, hmap_k 0, integral_bernoulliMeasure]
    change (1 / 2 : ℝ) • (1 : ℝ) + (1 - (1 / 2 : ℝ)) • (0 : ℝ) = 1 / 2
    norm_num
  have hrate_eq : cramerRate (Y 0) P = cramerRate id μ := by
    rw [← cramerRate_id_map (measurable_pi_apply 0).aemeasurable, hmap_k 0]
  have hpos_q : 0 < cramerRate (Y 0) P (1 / 4) :=
    cramerRate_pos_of_ne_integral h0_int (by rw [hmean]; norm_num)
  have hfin_q : cramerRate (Y 0) P (1 / 4) < ⊤ := by
    rw [hrate_eq, cramerRate_id_bernoulliMeasure_mem_Icc (by change (0 : ℝ) < 1 / 2; norm_num)
      (by change (1 / 2 : ℝ) < 1; norm_num) ⟨by norm_num, by norm_num⟩]
    have hν : ∀ b : Bool, bernoulliMeasure true false p {b} ≠ 0 := by
      rintro (_ | _)
      · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
        exact ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp (by
          change ((unitInterval.symm p : unitInterval) : ℝ) ≠ 0
          simp [unitInterval.coe_symm_eq, p]; norm_num))
      · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
        exact ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp (by
          change (p : ℝ) ≠ 0; simp [p]))
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν]
    exact ENNReal.ofReal_lt_top
  refine ⟨P, Y, inferInstance, hP_prob, hindep, hident, h0_int, hmean, hpos_q, hfin_q,
    tendsto_inv_mul_log_prob_empiricalMean_le_of_lt_integral hindep hident h0_int
      (by rw [hmean]; norm_num),
    tendsto_inv_mul_log_prob_empiricalMean_le_of_lt_integral hindep hident h0_int
      (by rw [hmean]; norm_num)⟩

end CramerTailLimits

end ProbabilityTheory
