module

public import PaperLib.Probability.LevyProcess.CanonicalScaleFunction
public import PaperLib.Probability.LevyProcess.TwoSidedExit

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Function.Floor

/-!
# Unconditional Existence of Scale Functions and Two-Sided Exit Formulas

This module establishes the unconditional existence, log-concavity, and full two-sided exit
identities for $r$-scale functions ($r > 0$) of any spectrally negative Lévy process whose
Laplace exponent diverges at $+\infty$, building on the canonical scale function construction
(`CanonicalScaleFunction.lean`) and the strong Markov framework (`TwoSidedExit.lean`).

## Main declarations

- `ProbabilityTheory.upper_exit_canonicalScaleFunction`: two-sided upper exit Laplace transform
  $\mathbb{E}_x[e^{-r \tau_u^+} \mathbf{1}\{\tau_u^+ < \tau_0^-\}] = W^{(r)}(x) / W^{(r)}(u)$.
- `ProbabilityTheory.logConcaveOn_canonicalScaleFunction`: concavity of $\log W^{(r)}$ on
  $(0, \infty)$.
- `ProbabilityTheory.isScaleFunction_canonicalScaleFunction`: unconditional proof that
  `canonicalScaleFunction P L ψ r` satisfies `IsScaleFunction ψ r` for every `r > 0`.
- `ProbabilityTheory.eq_canonicalScaleFunction_of_isScaleFunction`: uniqueness corollary
  identifying any $r$-scale function with `canonicalScaleFunction P L ψ r`.
- `ProbabilityTheory.integral_expNeg_firstDownCrossing_eq`: one-sided downward first-passage
  Laplace transform $\mathbb{E}_x[e^{-r \tau_0^-}] = K^{(r)}(x) - (r / \Phi(r)) W^{(r)}(x)$.
- `ProbabilityTheory.lower_exit_canonicalScaleFunction`: two-sided lower exit Laplace transform
  $\mathbb{E}_x[e^{-r \tau_0^-} \mathbf{1}\{\tau_0^- < \tau_u^+\}]
  = K^{(r)}(x) - (K^{(r)}(u) / W^{(r)}(u)) W^{(r)}(x)$.
- `ProbabilityTheory.hasTwoSidedExitFormulas_canonicalScaleFunction`,
  `ProbabilityTheory.hasTwoSidedExitFormulas_of_isScaleFunction`: unconditional
  `HasTwoSidedExitFormulas` for `r > 0`.
- `ProbabilityTheory.isScaleFunction_canonicalScaleFunction_linearDrift_witness`: concrete
  nontrivial witness on deterministic positive linear drift.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Section 1: Càdlàg Path, Exponential-Integral, and Rational-Skeleton Helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

private abbrev expNegReal (r : ℝ) (t : ℝ≥0∞) : ℝ :=
  ((ENNReal.expNeg (ENNReal.ofReal r * t) : ℝ≥0) : ℝ)

private lemma measurable_expNegReal (r : ℝ) : Measurable (expNegReal r) :=
  NNReal.continuous_coe.measurable.comp
    (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_id))

private lemma integrable_expNegReal_ind [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A)
    {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) (r : ℝ) :
    Integrable (A.indicator fun ω ↦ expNegReal r (τ ω)) P :=
  Integrable.of_bound (((measurable_expNegReal r).comp hτ).indicator hA).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ NNReal.coe_nonneg _) ω)]
      exact Set.indicator_le' (fun _ _ ↦ NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
        (fun _ _ ↦ zero_le_one) ω)

private lemma continuousWithinAt_Ici_of_cadlag {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Ici t) t := by
  let t₀ : ℝ≥0 := Real.toNNReal t
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ f s) (Ici t₀) t₀ :=
    (Ioi_union_left (a := t₀)) ▸ continuousWithinAt_union.mpr
      ⟨hf.isRightContinuous t₀, continuousWithinAt_singleton⟩
  simpa [ContinuousWithinAt, t₀, Real.coe_toNNReal t ht] using (hrc.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : t ≤ _) ↦ Real.toNNReal_le_toNNReal hs⟩)).congr'
    (eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ by
      simp [Real.coe_toNNReal s (ht.trans hs)])

private lemma bdd_image_Icc_of_cadlag {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) : BddAbove (f '' Icc 0 t) ∧ BddBelow (f '' Icc 0 t) := by
  have hbdd := isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨t, ht⟩))
  rw [show (fun s : ℝ≥0 ↦ f (s : ℝ)) '' Icc 0 ⟨t, ht⟩ = f '' Icc 0 t from by
    ext y; exact ⟨fun ⟨s, ⟨_, hst⟩, hy⟩ ↦ ⟨s, ⟨s.val_nonneg, hst⟩, hy⟩,
      fun ⟨s, ⟨hs0, hst⟩, hy⟩ ↦ ⟨⟨s, hs0⟩, ⟨bot_le, hst⟩, hy⟩⟩] at hbdd
  exact ⟨hbdd.bddAbove, hbdd.bddBelow⟩

private lemma isCadlag_shift_sub {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : IsCadlag (fun s : ℝ≥0 ↦ f (t₀ + (s : ℝ)) - f t₀) := by
  refine IsCadlag.sub ⟨fun a ↦ ((hf.isRightContinuous (⟨t₀, ht₀⟩ + a)).comp
    (continuous_const.add continuous_id).continuousWithinAt
    fun _ hb ↦ add_lt_add_right hb _).congr (fun _ _ ↦ rfl) rfl, fun a ↦ ?_⟩ IsCadlag.const
  obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (⟨t₀, ht₀⟩ + a)
  exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_const.add continuous_id).tendsto a).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hb ↦ add_lt_add_right hb _⟩)⟩

private lemma integrableOn_exp_neg_const {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t)) (Ioi 0) volume :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q

private lemma integral_exp_neg_const {q : ℝ} (hq : 0 < q) :
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) = 1 := by
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hq) 0]
  simp only [mul_zero, Real.exp_zero]; field_simp [hq.ne']

private lemma integrable_exp_prod_of_bound [IsProbabilityMeasure P] {r C : ℝ} (hr : 0 < r)
    {f : ℝ × Ω → ℝ} (hfm : Measurable f) (hfb : ∀ p, ‖f p‖ ≤ C) :
    Integrable (fun p : ℝ × Ω ↦ r * Real.exp (-r * p.1) * f p)
      ((volume.restrict (Ioi (0 : ℝ))).prod P) :=
  ((integrableOn_exp_neg_const hr).mul_prod (integrable_const C)).mono'
    (((by fun_prop : Measurable fun p : ℝ × Ω ↦ r * Real.exp (-r * p.1)).mul
      hfm).aestronglyMeasurable) (ae_of_all _ fun p ↦ by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hfb p) (by positivity))

private lemma integrable_scaleInner (h : IsLevyProcess P L) {Φ x t : ℝ} (hΦ : 0 ≤ Φ) (ht : 0 ≤ t) :
    Integrable (fun ω ↦ if -x ≤ sInf ((L · ω) '' Icc 0 t) then
      Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) P := by
  have hP := h.isProbabilityMeasure
  refine Integrable.of_bound (Measurable.ite
      (measurableSet_le measurable_const (h.measurable_sInf_Icc ht))
      (Real.continuous_exp.measurable.comp (measurable_const.mul (h.measurable_sInf_Icc ht)))
      measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  split_ifs
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hΦ (h.sInf_Icc_nonpos ht ω))
  · simp

private lemma integrableOn_scaleOuter (h : IsLevyProcess P L) {r Φ x : ℝ} (hr : 0 < r)
    (hΦ : 0 ≤ Φ) :
    IntegrableOn (fun t : ℝ ↦ r * Real.exp (-r * t) *
      ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t) then
        Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
  have hP := h.isProbabilityMeasure
  let I (p : ℝ × Ω) : ℝ := sInf ((L · p.2) '' Icc 0 (max p.1 0))
  have hIm : Measurable I := h.measurable_sInf_uncurry.comp measurable_swap
  have hprod := integrable_exp_prod_of_bound (P := P) hr (C := 1)
    (f := fun p ↦ if -x ≤ I p then Real.exp (Φ * I p) else 0)
    (Measurable.ite (measurableSet_le measurable_const hIm)
      (Real.continuous_exp.measurable.comp (measurable_const.mul hIm)) measurable_const)
    (fun p ↦ by
      split_ifs
      · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hΦ (h.sInf_Icc_nonpos (le_max_right p.1 0) p.2))
      · simp)
  exact IntegrableOn.congr_fun hprod.integral_prod_left
    (fun t ht ↦ by dsimp only; rw [integral_const_mul]; simp only [I, max_eq_left ht.out.le])
    measurableSet_Ioi

private lemma le_of_lt_firstUpCrossing {z : ℝ → ℝ} {u s : ℝ} (hs : 0 ≤ s)
    (hlt : ENNReal.ofReal s < firstUpCrossing z u) : z s ≤ u := by
  by_contra hgt; push Not at hgt; let s' : ℝ≥0 := ⟨s, hs⟩
  have hle : firstUpCrossing z u ≤ (s' : ℝ≥0∞) := firstUpCrossing_apply z u ▸ sInf_le ⟨s', hgt, rfl⟩
  exact not_lt_of_ge hle (by rwa [ENNReal.ofReal_eq_coe_nnreal hs] at hlt)

private lemma ge_of_lt_firstDownCrossing {z : ℝ → ℝ} {a s : ℝ} (hs : 0 ≤ s)
    (hlt : ENNReal.ofReal s < firstDownCrossing z a) : a ≤ z s := by
  linarith [le_of_lt_firstUpCrossing hs hlt]

private lemma firstUpCrossing_pos_of_lt {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {b : ℝ} (h0 : f 0 < b) : 0 < firstUpCrossing f b := by
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_Ici_of_cadlag hf le_rfl) (b - f 0) (sub_pos.mpr h0)
  refine (ENNReal.ofReal_pos.mpr hδ).trans_le ?_
  rw [firstUpCrossing_apply]; refine le_sInf fun _ ⟨s, hs, hrfl⟩ ↦ hrfl ▸ ?_
  simp only [mem_ofPred_eq] at hs; by_contra hlt; push Not at hlt
  have hs_lt : (s : ℝ) < δ := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hδ] at hlt; exact hlt
  have hd := hc (NNReal.coe_nonneg s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg s)]; exact hs_lt)
  rw [Real.dist_eq] at hd; exact not_lt_of_ge (by linarith [(abs_lt.mp hd).2]) hs

private lemma eval_firstUpCrossing_eq_of_isSpectrallyNegativePath {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) (hsn : IsSpectrallyNegativePath f)
    {b : ℝ} (h0 : f 0 < b) (hfin : firstUpCrossing f b ≠ ⊤) :
    f (firstUpCrossing f b).toReal = b := by
  refine le_antisymm ?_ (le_eval_firstUpCrossing_of_isCadlag hf hfin)
  set t₀ : ℝ := (firstUpCrossing f b).toReal
  have ht₀_pos : 0 < t₀ := ENNReal.toReal_pos (firstUpCrossing_pos_of_lt hf h0).ne' hfin
  have hof : ENNReal.ofReal t₀ = firstUpCrossing f b := ENNReal.ofReal_toReal hfin
  have hll : pathLeftLim f t₀ ≤ b := le_of_tendsto (tendsto_pathLeftLim hf ht₀_pos)
    (eventually_nhdsWithin_iff.mpr (Filter.eventually_of_mem (Ioi_mem_nhds ht₀_pos)
      fun s (hs0 : 0 < s) (hst : s < t₀) ↦ le_of_lt_firstUpCrossing hs0.le
        (hof ▸ (ENNReal.ofReal_lt_ofReal_iff ht₀_pos).mpr hst)))
  exact (hsn.2 ht₀_pos).trans hll

private lemma ae_firstUpCrossing_zero_eq_zero (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) : ∀ᵐ ω ∂P, firstUpCrossing (L · ω) 0 = 0 := by
  have hP := h.isProbabilityMeasure
  have hΦ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop zero_lt_one
  have hψΦ := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop zero_le_one
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ ω, expNegReal 1 (firstUpCrossing (L · ω) ε) ∂P)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω, expNegReal 1 (firstUpCrossing (L · ω) 0) ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun ε ↦ ((measurable_expNegReal 1).comp
        (h.isLevyProcess.measurable_firstUpCrossing ε)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
      (integrable_const 1) (ae_of_all _ fun ω ↦
        (NNReal.continuous_coe.tendsto _).comp ((ENNReal.continuous_expNeg.tendsto _).comp
          (ENNReal.Tendsto.const_mul
            ((tendsto_firstUpCrossing_nhdsGT (L · ω) 0).congr fun ε ↦ by rw [zero_add])
            (Or.inr ENNReal.ofReal_ne_top))))
  have hlim_exp : Tendsto (fun ε : ℝ ↦ Real.exp (-laplaceRightInverse ψ 1 * ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun ε : ℝ ↦ -laplaceRightInverse ψ 1 * ε) (𝓝[>] (0 : ℝ))
        (𝓝 (-laplaceRightInverse ψ 1 * 0)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) tendsto_id).const_mul _
    rw [mul_zero] at h1
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h1
  have hint_eq : ∫ ω, expNegReal 1 (firstUpCrossing (L · ω) 0) ∂P = 1 :=
    tendsto_nhds_unique hlim (hlim_exp.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
      (h.integral_exp_neg_firstUpCrossing_eq zero_lt_one hΦ hψΦ hε).symm))
  have hi : Integrable (fun ω ↦ expNegReal 1 (firstUpCrossing (L · ω) 0)) P := by
    simpa using integrable_expNegReal_ind (P := P) MeasurableSet.univ
      (h.isLevyProcess.measurable_firstUpCrossing 0) 1
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sub_nonneg.mpr
      (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))) ((integrable_const 1).sub hi)).mp (by
    rw [integral_sub (integrable_const 1) hi, integral_const, probReal_univ, one_smul, hint_eq,
      sub_self])
  filter_upwards [hae] with ω hω
  have h1 : expNegReal 1 (firstUpCrossing (L · ω) 0) = 1 := by
    change 1 - expNegReal 1 (firstUpCrossing (L · ω) 0) = 0 at hω; linarith
  by_contra hne
  rcases eq_or_ne (firstUpCrossing (L · ω) 0) ⊤ with htop' | hfin
  · rw [htop'] at h1; simp [expNegReal] at h1
  · have hpos : 0 < (firstUpCrossing (L · ω) 0).toReal := ENNReal.toReal_pos hne hfin
    rw [expNegReal, ← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_one, one_mul,
      ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg, ENNReal.expNeg_coe,
      Real.coe_toNNReal _ (Real.exp_nonneg _), NNReal.coe_mk] at h1
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)]

private def dyadQ (n : ℕ) (u : ℝ) : ℚ≥0 :=
  ⟨((⌊(2 : ℝ) ^ n * max u 0⌋₊ + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n, by positivity⟩

private def evalSkel (g : ℚ≥0 → ℝ) (u : ℝ) : ℝ :=
  (Filter.liminf (fun n : ℕ ↦ (g (dyadQ n u) : EReal)) atTop).toReal

private def infSkel (g : ℚ≥0 → ℝ) (u : ℝ) : ℝ :=
  (Filter.liminf (fun n : ℕ ↦
    (((Finset.range (⌊(2 : ℝ) ^ n * max u 0⌋₊ + 2)).inf' Finset.nonempty_range_add_one
      (fun k ↦ g ⟨(k : ℚ) / (2 : ℚ) ^ n, by positivity⟩) : ℝ) : EReal)) atTop).toReal

private lemma measurable_evalSkel : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ ↦ evalSkel p.1 p.2) := by
  refine measurable_ereal_toReal.comp (Measurable.liminf fun n ↦
    continuous_coe_real_ereal.measurable.comp ?_)
  let idx (u : ℝ) : ℕ := ⌊(2 : ℝ) ^ n * max u 0⌋₊
  have hidx : Measurable idx :=
    Nat.measurable_floor.comp (measurable_const.mul (measurable_id.max measurable_const))
  intro U hU
  rw [show (fun p : (ℚ≥0 → ℝ) × ℝ ↦ p.1 (dyadQ n p.2)) ⁻¹' U =
      ⋃ m : ℕ, ((fun g : ℚ≥0 → ℝ ↦ g ⟨((m + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n, by positivity⟩) ⁻¹' U) ×ˢ
        (idx ⁻¹' {m}) by
    ext ⟨g, u⟩; simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun hm ↦ ⟨idx u, hm, rfl⟩, fun ⟨m, hm, hme⟩ ↦ by simpa [dyadQ, idx, ← hme] using hm⟩]
  exact MeasurableSet.iUnion fun m ↦
    ((measurable_pi_apply (⟨((m + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n, by positivity⟩ : ℚ≥0)) hU).prod
      (hidx (measurableSet_singleton m))

private lemma measurable_infSkel : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ ↦ infSkel p.1 p.2) := by
  refine measurable_ereal_toReal.comp (Measurable.liminf fun n ↦
    continuous_coe_real_ereal.measurable.comp ?_)
  let idx (u : ℝ) : ℕ := ⌊(2 : ℝ) ^ n * max u 0⌋₊
  have hidx : Measurable idx :=
    Nat.measurable_floor.comp (measurable_const.mul (measurable_id.max measurable_const))
  intro U hU
  let qk (k : ℕ) : ℚ≥0 := ⟨(k : ℚ) / (2 : ℚ) ^ n, by positivity⟩
  let φ (m : ℕ) (g : ℚ≥0 → ℝ) : ℝ :=
    (Finset.range (m + 2)).inf' Finset.nonempty_range_add_one (fun k ↦ g (qk k))
  have hφm (m : ℕ) : Measurable (φ m) := by
    have hmin : ∀ {s : Finset ℕ} (hs : s.Nonempty),
        Measurable (fun g : ℚ≥0 → ℝ ↦ s.inf' hs fun k ↦ g (qk k)) := fun {s} hs ↦ by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton k =>
          simpa only [Finset.inf'_singleton] using
            (measurable_pi_apply (qk k) : Measurable fun g : ℚ≥0 → ℝ ↦ g (qk k))
      | cons k s hks hs' ih =>
          have hEq : (fun g : ℚ≥0 → ℝ ↦ (Finset.cons k s hks).inf' (Finset.cons_nonempty hks)
              fun j ↦ g (qk j)) = fun g ↦ min (g (qk k)) (s.inf' hs' fun j ↦ g (qk j)) :=
            funext fun g ↦ Finset.inf'_cons hs' _
          rw [hEq]
          exact (measurable_pi_apply (qk k) : Measurable fun g : ℚ≥0 → ℝ ↦ g (qk k)).min ih
    exact hmin Finset.nonempty_range_add_one
  rw [show (fun p : (ℚ≥0 → ℝ) × ℝ ↦
      (Finset.range (idx p.2 + 2)).inf' Finset.nonempty_range_add_one
        (fun k ↦ p.1 ⟨(k : ℚ) / (2 : ℚ) ^ n, by positivity⟩)) ⁻¹' U =
      ⋃ m : ℕ, (φ m ⁻¹' U) ×ˢ (idx ⁻¹' {m}) by
    ext ⟨g, u⟩; simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun hm ↦ ⟨idx u, hm, rfl⟩, fun ⟨m, hm, hme⟩ ↦ by simpa [φ, qk, idx, ← hme] using hm⟩]
  exact MeasurableSet.iUnion fun m ↦ (hφm m hU).prod (hidx (measurableSet_singleton m))

private lemma evalSkel_eq_of_isCadlag {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {u : ℝ} (hu : 0 ≤ u) : evalSkel (fun q ↦ f (q : ℝ)) u = f u := by
  have hd_val (n : ℕ) : ((dyadQ n u : ℚ≥0) : ℝ) = ((⌊(2 : ℝ) ^ n * u⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n := by
    simp [dyadQ, max_eq_left hu]
  have hd_ge (n : ℕ) : u ≤ ((dyadQ n u : ℚ≥0) : ℝ) := by
    rw [hd_val, le_div_iff₀ (by positivity), mul_comm]; exact (Nat.lt_floor_add_one _).le
  have hd_le (n : ℕ) : ((dyadQ n u : ℚ≥0) : ℝ) ≤ u + ((2 : ℝ) ^ n)⁻¹ := by
    rw [hd_val, add_div, one_div]
    have hfl : (⌊(2 : ℝ) ^ n * u⌋₊ : ℝ) / (2 : ℝ) ^ n ≤ u :=
      (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm u]; exact Nat.floor_le (by positivity))
    linarith
  have ht : Tendsto (fun n : ℕ ↦ f ((dyadQ n u : ℚ≥0) : ℝ)) atTop (𝓝 (f u)) :=
    (continuousWithinAt_Ici_of_cadlag hf hu).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add u) hd_ge hd_le,
       Eventually.of_forall hd_ge⟩)
  have htE : Tendsto (fun n : ℕ ↦ (f ((dyadQ n u : ℚ≥0) : ℝ) : EReal)) atTop (𝓝 (f u : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp ht
  rw [evalSkel, htE.liminf_eq, EReal.toReal_coe]

private lemma infSkel_eq_of_isCadlag {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {u : ℝ} (hu : 0 ≤ u) : infSkel (fun q ↦ f (q : ℝ)) u = sInf (f '' Icc 0 u) := by
  let a (n : ℕ) : ℝ := (Finset.range (⌊(2 : ℝ) ^ n * max u 0⌋₊ + 2)).inf'
    Finset.nonempty_range_add_one (fun k ↦ f (((⟨(k : ℚ) / (2 : ℚ) ^ n, by positivity⟩ : ℚ≥0) : ℝ)))
  have ha_lim : Tendsto a atTop (𝓝 (sInf (f '' Icc 0 u))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hbdd_u := (bdd_image_Icc_of_cadlag hf hu).2
    obtain ⟨δ₁, hδ₁, hc_u⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Ici_of_cadlag hf hu) (ε / 2) (half_pos hε)
    obtain ⟨_, ⟨s, ⟨hs0, hsu⟩, rfl⟩, hfs⟩ := exists_lt_of_csInf_lt
      (⟨f 0, ⟨0, ⟨le_rfl, hu⟩, rfl⟩⟩ : (f '' Icc 0 u).Nonempty)
      (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨δ₂, hδ₂, hc_s⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Ici_of_cadlag hf hs0) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min δ₁ δ₂); refine ⟨N, fun n hn ↦ ?_⟩
    have hinv : ((2 : ℝ) ^ n)⁻¹ < min δ₁ δ₂ := by
      rw [inv_lt_comm₀ (by positivity) (lt_min hδ₁ hδ₂), ← one_div]
      have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      linarith [Nat.cast_le (α := ℝ).mpr hn]
    have hlow : sInf (f '' Icc 0 u) - ε / 2 ≤ a n := Finset.le_inf' _ _ fun k hk ↦ by
      have hk_le : (k : ℝ) ≤ (⌊(2 : ℝ) ^ n * u⌋₊ : ℝ) + 1 := by
        rw [Finset.mem_range, max_eq_left hu] at hk; exact_mod_cast Nat.le_of_lt_succ hk
      rw [show ((⟨(k : ℚ) / (2 : ℚ) ^ n, by positivity⟩ : ℚ≥0) : ℝ) = (k : ℝ) / (2 : ℝ) ^ n by simp]
      have hkle : (k : ℝ) / (2 : ℝ) ^ n ≤ u + ((2 : ℝ) ^ n)⁻¹ := by
        rw [div_le_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity)]
        nlinarith [Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ n * u)]
      rcases le_total ((k : ℝ) / (2 : ℝ) ^ n) u with hku | huk
      · exact (sub_le_self _ (half_pos hε).le).trans
          (csInf_le hbdd_u ⟨_, ⟨by positivity, hku⟩, rfl⟩)
      · have hd := hc_u huk (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huk)]
          exact (sub_le_iff_le_add'.mpr hkle).trans_lt (hinv.trans_le (min_le_left _ _)))
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).1, csInf_le hbdd_u ⟨u, ⟨hu, le_rfl⟩, rfl⟩]
    have hhi : a n < sInf (f '' Icc 0 u) + ε := by
      let k0 : ℕ := ⌊(2 : ℝ) ^ n * s⌋₊ + 1
      have hk0_mem : k0 ∈ Finset.range (⌊(2 : ℝ) ^ n * max u 0⌋₊ + 2) := by
        rw [Finset.mem_range, max_eq_left hu]
        exact Nat.add_lt_add_right (Nat.lt_succ_of_le (Nat.floor_mono (by gcongr))) 1
      have hs_lt : s < (k0 : ℝ) / (2 : ℝ) ^ n := by
        dsimp [k0]; push_cast; rw [lt_div_iff₀ (by positivity), mul_comm]
        exact Nat.lt_floor_add_one _
      have hk0_le : (k0 : ℝ) / (2 : ℝ) ^ n ≤ s + ((2 : ℝ) ^ n)⁻¹ := by
        dsimp [k0]; push_cast; rw [add_div, one_div]
        have hfl : (⌊(2 : ℝ) ^ n * s⌋₊ : ℝ) / (2 : ℝ) ^ n ≤ s :=
          (div_le_iff₀ (by positivity)).mpr
            (by rw [mul_comm s]; exact Nat.floor_le (by positivity))
        linarith
      have hd := hc_s hs_lt.le (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_lt.le)]
        exact (sub_le_iff_le_add'.mpr hk0_le).trans_lt (hinv.trans_le (min_le_right _ _)))
      rw [Real.dist_eq] at hd
      have h1 : a n ≤ f ((k0 : ℝ) / (2 : ℝ) ^ n) := by
        convert Finset.inf'_le
          (fun k : ℕ ↦ f (((⟨(k : ℚ) / (2 : ℚ) ^ n, by positivity⟩ : ℚ≥0) : ℝ))) hk0_mem using 1
        simp
      linarith [(abs_lt.mp hd).2]
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have haE : Tendsto (fun n : ℕ ↦ (a n : EReal)) atTop
      (𝓝 ((sInf (f '' Icc 0 u) : ℝ) : EReal)) := (continuous_coe_real_ereal.tendsto _).comp ha_lim
  change (Filter.liminf (fun n : ℕ ↦ (a n : EReal)) atTop).toReal = sInf (f '' Icc 0 u)
  rw [haE.liminf_eq, EReal.toReal_coe]

private def downCrossingQ (a : ℝ) (g : ℚ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ q : ℚ≥0, if g q < a then ENNReal.ofReal (q : ℝ) else ⊤

private lemma measurable_downCrossingQ (a : ℝ) : Measurable (downCrossingQ a) :=
  Measurable.iInf fun q ↦ Measurable.ite
    (measurableSet_lt (measurable_pi_apply q) measurable_const) measurable_const measurable_const

private lemma downCrossingQ_eq_firstDownCrossing {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) (a : ℝ) :
    downCrossingQ a (fun q : ℚ≥0 ↦ f (q : ℝ)) = firstDownCrossing f a := by
  refine le_antisymm ?_ (le_iInf fun q ↦ ?_)
  · rw [firstDownCrossing_apply, firstUpCrossing_apply]
    refine le_sInf fun _ ⟨s, hs, hrfl⟩ ↦ hrfl ▸ ?_
    simp only [mem_ofPred_eq, neg_lt_neg_iff] at hs
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Ici_of_cadlag hf (NNReal.coe_nonneg s)) (a - f s) (sub_pos.mpr hs)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨q, hsq, hqlt⟩ := exists_rat_btwn (lt_add_of_pos_right (s : ℝ)
      (lt_min hδ (NNReal.coe_pos.mpr hε)))
    let q' : ℚ≥0 := ⟨q, by exact_mod_cast (NNReal.coe_nonneg s).trans hsq.le⟩
    have hq'_coe : (q' : ℝ) = (q : ℝ) := rfl
    have hfq : f (q' : ℝ) < a := by
      have hd := hc hsq.le (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsq.le)]
        linarith [min_le_left δ (ε : ℝ)])
      rw [Real.dist_eq] at hd; rw [hq'_coe]; linarith [(abs_lt.mp hd).2]
    refine (iInf_le _ q').trans ?_; rw [ite_eq_left hfq]
    calc ENNReal.ofReal (q' : ℝ)
        ≤ ENNReal.ofReal ((s : ℝ) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by rw [hq'_coe]; linarith [min_le_right δ (ε : ℝ)])
      _ = (s : ℝ≥0∞) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (NNReal.coe_nonneg s) (NNReal.coe_nonneg ε),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  · split_ifs with hq
    · rw [firstDownCrossing_apply, firstUpCrossing_apply,
        ENNReal.ofReal_eq_coe_nnreal (NNRat.cast_nonneg q)]
      exact sInf_le ⟨⟨(q : ℝ), NNRat.cast_nonneg q⟩, show -a < -f (q : ℝ) from by linarith, rfl⟩
    · exact le_top

private lemma integral_expNeg_eq_integral_prob_lt [IsProbabilityMeasure P] {τ : Ω → ℝ≥0∞}
    (hτ : Measurable τ) {r : ℝ} (hr : 0 < r) :
    ∫ ω, expNegReal r (τ ω) ∂P =
      ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) * P.real {ω | τ ω < ENNReal.ofReal t} := by
  let S : Set (Ω × ℝ) := {p | τ p.1 < ENNReal.ofReal p.2}
  let Φ (p : Ω × ℝ) : ℝ≥0∞ := S.indicator (fun p ↦ ENNReal.ofReal (r * Real.exp (-r * p.2))) p
  have hΦ_m : Measurable Φ := (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator
    (measurableSet_lt (hτ.comp measurable_fst) (ENNReal.measurable_ofReal.comp measurable_snd))
  have hinner_t (t : ℝ) : ∫⁻ ω, Φ (ω, t) ∂P =
      ENNReal.ofReal (r * Real.exp (-r * t) * P.real {ω | τ ω < ENNReal.ofReal t}) := by
    rw [show (fun ω ↦ Φ (ω, t)) = {ω | τ ω < ENNReal.ofReal t}.indicator
          (fun _ ↦ ENNReal.ofReal (r * Real.exp (-r * t))) by
        ext ω; dsimp only [Φ, S]; by_cases hω : τ ω < ENNReal.ofReal t <;> simp [hω],
      lintegral_indicator (measurableSet_lt hτ measurable_const), setLIntegral_const,
      ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_nonneg _)),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hinner_ω (ω : Ω) : ∫⁻ t in Ioi (0 : ℝ), Φ (ω, t) = ENNReal.ofReal (expNegReal r (τ ω)) := by
    rcases eq_or_ne (τ ω) ⊤ with htop | hfin
    · simp [Φ, S, expNegReal, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne']
    · set s := (τ ω).toReal; have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
      have hτs : ENNReal.ofReal s = τ ω := ENNReal.ofReal_toReal hfin
      have hset : {t : ℝ | τ ω < ENNReal.ofReal t} ∩ Ioi 0 = Ioi s := by
        ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, ← hτs]
        exact ⟨fun ⟨hlt, ht⟩ ↦ (ENNReal.ofReal_lt_ofReal_iff ht).mp hlt,
          fun hst ↦ ⟨(ENNReal.ofReal_lt_ofReal_iff (hs0.trans_lt hst)).mpr hst, hs0.trans_lt hst⟩⟩
      rw [show (fun t ↦ Φ (ω, t)) = {t : ℝ | τ ω < ENNReal.ofReal t}.indicator
            (fun t ↦ ENNReal.ofReal (r * Real.exp (-r * t))) by
          ext t; dsimp only [Φ, S]; by_cases ht : τ ω < ENNReal.ofReal t <;> simp [ht],
        setLIntegral_indicator (measurableSet_lt measurable_const ENNReal.measurable_ofReal), hset,
        ← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) s).const_mul r)
          (ae_of_all _ fun _ ↦ by positivity),
        integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) s]
      congr 1
      rw [expNegReal, ← hτs, ← ENNReal.ofReal_mul hr.le,
        ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hr.le hs0), ENNReal.expNeg_coe,
        Real.coe_toNNReal _ (Real.exp_nonneg _), NNReal.coe_mk, neg_mul]; field_simp [hr.ne']
  have hint_L : Integrable (fun ω ↦ expNegReal r (τ ω)) P := by
    simpa using integrable_expNegReal_ind (P := P) MeasurableSet.univ hτ r
  have hint_R : IntegrableOn (fun t : ℝ ↦ r * Real.exp (-r * t) *
      P.real {ω | τ ω < ENNReal.ofReal t}) (Ioi 0) volume :=
    (integrableOn_exp_neg_const hr).mono'
      (((hΦ_m.lintegral_prod_left' (μ := P)).ennreal_toReal).aestronglyMeasurable.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [hinner_t t, ENNReal.toReal_ofReal (mul_nonneg (by positivity) measureReal_nonneg)]))
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
        exact mul_le_of_le_one_right (by positivity) (by
          rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)))
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ NNReal.coe_nonneg _)
    (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      mul_nonneg (by positivity) measureReal_nonneg)).mp (by
    rw [ofReal_integral_eq_lintegral_ofReal hint_L (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_R
        (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) measureReal_nonneg)]
    simp_rw [← hinner_ω, ← hinner_t]
    exact lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun ω t ↦ Φ (ω, t)) hΦ_m.aemeasurable)

end Helpers

/-! ### Section 2: Two-Sided Upper Exit Identity -/

section UpperExit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

/-- **Two-sided upper exit identity** for `canonicalScaleFunction`: for `r > 0`, `0 ≤ x ≤ u`, and
`0 < u`, the discounted probability of exiting `[0, u]` upward from `x` equals
`canonicalScaleFunction P L ψ r x / canonicalScaleFunction P L ψ r u`. -/
theorem upper_exit_canonicalScaleFunction (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r x u : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hxu : x ≤ u)
    (hu : 0 < u) :
    ∫ ω, (if firstUpCrossing (fun t ↦ x + L t ω) u < firstDownCrossing (fun t ↦ x + L t ω) 0 then
        ((ENNReal.expNeg (ENNReal.ofReal r *
          firstUpCrossing (fun t ↦ x + L t ω) u) : ℝ≥0) : ℝ)
      else 0) ∂P =
      canonicalScaleFunction P L ψ r x / canonicalScaleFunction P L ψ r u := by
  have hP := h.isProbabilityMeasure
  have hWu_pos : 0 < canonicalScaleFunction P L ψ r u :=
    canonicalScaleFunction_pos_of_pos h htop hr hu
  rcases eq_or_lt_of_le hxu with rfl | hlt
  · rw [div_self hWu_pos.ne']
    rw [integral_congr_ae ((ae_firstUpCrossing_zero_eq_zero h htop).mono fun ω hω ↦ by
      have hup : firstUpCrossing (fun t ↦ x + L t ω) x = 0 := by
        rw [firstUpCrossing_add_const, sub_self, hω]
      have hdn : 0 < firstDownCrossing (fun t ↦ x + L t ω) 0 := by
        rw [firstDownCrossing_apply]
        exact firstUpCrossing_pos_of_lt (((h.isLevyProcess.isCadlag ω).continuous_comp
          (continuous_const.add continuous_id)).continuous_comp continuous_neg)
          (by simp [h.isLevyProcess.zero_apply ω, hu])
      change (if firstUpCrossing (fun t ↦ x + L t ω) x <
          firstDownCrossing (fun t ↦ x + L t ω) 0 then
        ((ENNReal.expNeg (ENNReal.ofReal r *
          firstUpCrossing (fun t ↦ x + L t ω) x) : ℝ≥0) : ℝ) else 0) = 1
      rw [hup, ite_eq_left hdn]; simp)]
    simp
  set b : ℝ := u - x; have hb : 0 < b := sub_pos.mpr hlt
  let τ (ω : Ω) : ℝ≥0∞ := firstUpCrossing (fun t ↦ x + L t ω) u
  let σ (ω : Ω) : ℝ≥0∞ := firstDownCrossing (fun t ↦ x + L t ω) 0
  have hτ_eq (ω : Ω) : τ ω = firstUpCrossing (L · ω) b := firstUpCrossing_add_const _ _ _
  have hσ_eq (ω : Ω) : σ ω = firstDownCrossing (L · ω) (-x) := by
    dsimp only [σ]; rw [firstDownCrossing_add_const, zero_sub]
  have hτ_st : IsRightStoppingTime L τ := h.isLevyProcess.isRightStoppingTime_firstUpCrossing x u
  have hσ_st : IsRightStoppingTime L σ := h.isLevyProcess.isRightStoppingTime_firstDownCrossing x 0
  have hτ_m : Measurable τ := hτ_st.measurable h.isLevyProcess
  have hσ_m : Measurable σ := hσ_st.measurable h.isLevyProcess
  let H (g : ℚ≥0 → ℝ) : ℝ :=
    (∫⁻ s in Ioi (0 : ℝ), {s : ℝ | 0 < evalSkel g s ∧ -u ≤ infSkel g s}.indicator
      (fun s ↦ ENNReal.ofReal (r * Real.exp (-r * s))) s).toReal
  have hH_m : Measurable H := by
    let S_g : Set ((ℚ≥0 → ℝ) × ℝ) := {p | 0 < evalSkel p.1 p.2 ∧ -u ≤ infSkel p.1 p.2}
    have hI_m : Measurable (S_g.indicator fun p : (ℚ≥0 → ℝ) × ℝ ↦
        ENNReal.ofReal (r * Real.exp (-r * p.2))) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator
        ((measurableSet_lt measurable_const measurable_evalSkel).inter
          (measurableSet_le measurable_const measurable_infSkel))
    have hEq : H = fun g ↦ (∫⁻ s in Ioi (0 : ℝ), S_g.indicator
        (fun p : (ℚ≥0 → ℝ) × ℝ ↦ ENNReal.ofReal (r * Real.exp (-r * p.2))) (g, s)).toReal :=
      funext fun g ↦ congrArg ENNReal.toReal (lintegral_congr fun s ↦ by
        by_cases hs : 0 < evalSkel g s ∧ -u ≤ infSkel g s <;> simp [S_g, hs])
    rw [hEq]; exact (hI_m.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).ennreal_toReal
  let A : Set Ω := {ω | τ ω < σ ω}
  let F (ω : Ω) : ℝ := A.indicator (fun ω ↦ expNegReal r (τ ω)) ω
  have hF_ad : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      Measurable[levyFiltration L t] (fun ω ↦ if τ ω < ENNReal.ofReal t then F ω else 0) :=
    fun t ht ↦ by
      have hτ_trunc : Measurable[levyFiltration L t] (fun ω ↦ min (τ ω) (ENNReal.ofReal t)) :=
        measurable_of_Iio fun c ↦ by
          change MeasurableSet[levyFiltration L t] {ω | min (τ ω) (ENNReal.ofReal t) < c}
          rcases le_or_gt c (ENNReal.ofReal t) with hct | htc
          · rw [show {ω | min (τ ω) (ENNReal.ofReal t) < c} = {ω | τ ω < c} by
              ext ω; simp only [mem_ofPred_eq, min_lt_iff]
              exact ⟨fun h1 ↦ h1.elim id fun h' ↦ absurd h' (not_lt_of_ge hct), Or.inl⟩,
              ← ENNReal.ofReal_toReal (hct.trans_lt ENNReal.ofReal_lt_top).ne]
            exact levyFiltration_mono L ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hct).trans_eq
              (ENNReal.toReal_ofReal ht)) _ (hτ_st ENNReal.toReal_nonneg)
          · rw [show {ω | min (τ ω) (ENNReal.ofReal t) < c} = univ by
              ext ω; simp [(min_le_right _ _).trans_lt htc]]; exact MeasurableSet.univ
      rw [show (fun ω ↦ if τ ω < ENNReal.ofReal t then F ω else 0) =
          (A ∩ {ω | τ ω < ENNReal.ofReal t}).indicator
            (fun ω ↦ expNegReal r (min (τ ω) (ENNReal.ofReal t))) by
        ext ω; by_cases hlt : τ ω < ENNReal.ofReal t <;> by_cases hAω : ω ∈ A <;>
          simp [F, hlt, hAω, le_of_lt]]
      exact ((measurable_expNegReal r).comp hτ_trunc).indicator
        ((hτ_st.isPreStoppingEvent_lt hσ_st) ht)
  have hsm := h.isLevyProcess.strongMarkov_integral_mul hτ_st
    (((measurable_expNegReal r).comp hτ_m).indicator (measurableSet_lt hτ_m hσ_m))
    (fun ω ↦ indicator_nonneg (fun _ _ ↦ NNReal.coe_nonneg _) ω)
    (fun ω ↦ by
      have hnn : 0 ≤ A.indicator (expNegReal r ∘ τ) ω :=
        indicator_nonneg (fun _ _ ↦ NNReal.coe_nonneg _) ω
      rw [Real.norm_of_nonneg hnn]
      exact indicator_le' (fun _ _ ↦ NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
        (fun _ _ ↦ zero_le_one) ω) hF_ad hH_m
  have hJ_tonelli (c d : ℝ) :
      ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
          P.real {ω | c < L t ω ∧ -d ≤ sInf ((L · ω) '' Icc 0 t)} =
        ∫ ω, (∫⁻ t in Ioi (0 : ℝ), {t : ℝ | c < L t ω ∧ -d ≤ sInf ((L · ω) '' Icc 0 t)}.indicator
          (fun t ↦ ENNReal.ofReal (r * Real.exp (-r * t))) t).toReal ∂P := by
    let E : Set (Ω × ℝ) :=
      {p | c < L (max p.2 0) p.1 ∧ -d ≤ sInf ((L · p.1) '' Icc 0 (max p.2 0))}
    let Φ (p : Ω × ℝ) : ℝ≥0∞ := E.indicator (fun p ↦ ENNReal.ofReal (r * Real.exp (-r * p.2))) p
    have hΦ_m : Measurable Φ := (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator
      ((measurableSet_lt measurable_const h.isLevyProcess.measurable_uncurry).inter
        (measurableSet_le measurable_const h.isLevyProcess.measurable_sInf_uncurry))
    have hinner_t (t : ℝ) (ht : 0 < t) : ∫⁻ ω, Φ (ω, t) ∂P =
        ENNReal.ofReal (r * Real.exp (-r * t) *
          P.real {ω | c < L t ω ∧ -d ≤ sInf ((L · ω) '' Icc 0 t)}) := by
      have hm : MeasurableSet {ω | c < L t ω ∧ -d ≤ sInf ((L · ω) '' Icc 0 t)} :=
        (measurableSet_lt measurable_const (h.isLevyProcess.measurable_eval ht.le)).inter
          (measurableSet_le measurable_const (h.isLevyProcess.measurable_sInf_Icc ht.le))
      rw [show (fun ω ↦ Φ (ω, t)) = {ω | c < L t ω ∧ -d ≤ sInf ((L · ω) '' Icc 0 t)}.indicator
            (fun _ ↦ ENNReal.ofReal (r * Real.exp (-r * t))) by
          ext ω; simp [Φ, E, max_eq_left ht.le, Set.indicator_apply],
        lintegral_indicator hm, setLIntegral_const,
        ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_nonneg _)),
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    have hinner_ω_le (ω : Ω) : ∫⁻ t in Ioi (0 : ℝ), Φ (ω, t) ≤ 1 :=
      (lintegral_mono fun _ ↦ indicator_le_self _ _ _).trans_eq (by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_const hr)
          (ae_of_all _ fun _ ↦ by positivity), integral_exp_neg_const hr, ENNReal.ofReal_one])
    have hint_t : IntegrableOn (fun t : ℝ ↦ r * Real.exp (-r * t) *
        P.real {ω | c < L t ω ∧ -d ≤ sInf ((L · ω) '' Icc 0 t)}) (Ioi 0) volume :=
      (integrableOn_exp_neg_const hr).mono'
        (((hΦ_m.lintegral_prod_left' (μ := P)).ennreal_toReal).aestronglyMeasurable.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [hinner_t t ht,
            ENNReal.toReal_ofReal (mul_nonneg (by positivity) measureReal_nonneg)]))
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
          exact mul_le_of_le_one_right (by positivity) (by
            rw [measureReal_def]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)))
    have hint_ω : Integrable (fun ω ↦ (∫⁻ t in Ioi (0 : ℝ), Φ (ω, t)).toReal) P :=
      Integrable.of_bound (hΦ_m.lintegral_prod_right'.ennreal_toReal).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hinner_ω_le ω))
    have hreal : (∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
          P.real {ω | c < L t ω ∧ -d ≤ sInf ((L · ω) '' Icc 0 t)}) =
        ∫ ω, (∫⁻ t in Ioi (0 : ℝ), Φ (ω, t)).toReal ∂P :=
      (ENNReal.ofReal_eq_ofReal_iff
        (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
          mul_nonneg (by positivity) measureReal_nonneg)
        (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)).mp (by
          rw [ofReal_integral_eq_lintegral_ofReal hint_t
              (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) measureReal_nonneg),
            ← setLIntegral_congr_fun measurableSet_Ioi hinner_t,
            ← lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Ioi (0 : ℝ)))
              (f := fun ω t ↦ Φ (ω, t)) hΦ_m.aemeasurable,
            ofReal_integral_eq_lintegral_ofReal hint_ω (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
          exact lintegral_congr fun ω ↦
            (ENNReal.ofReal_toReal ((hinner_ω_le ω).trans_lt ENNReal.one_lt_top).ne).symm)
    rw [hreal]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ congrArg ENNReal.toReal
      (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        simp [Φ, E, max_eq_left ht.out.le, Set.indicator_apply]))
  have hH_L (ω : Ω) : H (fun q : ℚ≥0 ↦ L (q : ℝ) ω) =
      (∫⁻ s in Ioi (0 : ℝ), {s : ℝ | 0 < L s ω ∧ -u ≤ sInf ((L · ω) '' Icc 0 s)}.indicator
        (fun s ↦ ENNReal.ofReal (r * Real.exp (-r * s))) s).toReal :=
    congrArg ENNReal.toReal (setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      simp only [Set.indicator_apply, mem_ofPred_eq,
        evalSkel_eq_of_isCadlag (f := (L · ω)) (h.isLevyProcess.isCadlag ω) hs.out.le,
        infSkel_eq_of_isCadlag (f := (L · ω)) (h.isLevyProcess.isCadlag ω) hs.out.le])
  have hLHS_pt (ω : Ω) :
      (∫⁻ t in Ioi (0 : ℝ), {t : ℝ | b < L t ω ∧ -x ≤ sInf ((L · ω) '' Icc 0 t)}.indicator
        (fun t ↦ ENNReal.ofReal (r * Real.exp (-r * t))) t).toReal =
      if τ ω ≠ ⊤ then F ω * H (postShiftQ L τ ω) else 0 := by
    by_cases hAω : τ ω < σ ω
    · have hfin : τ ω ≠ ⊤ := (lt_of_lt_of_le hAω le_top).ne
      rw [ite_eq_left hfin]
      set t₀ : ℝ := (τ ω).toReal; have ht₀_nn : 0 ≤ t₀ := ENNReal.toReal_nonneg
      have hof : ENNReal.ofReal t₀ = τ ω := ENNReal.ofReal_toReal hfin
      have hLt0 : L t₀ ω = b := by
        dsimp [t₀]; rw [hτ_eq] at hfin ⊢
        exact eval_firstUpCrossing_eq_of_isSpectrallyNegativePath (h.isLevyProcess.isCadlag ω)
          (h.isSpectrallyNegativeLevyProcess.2 ω)
          (by rw [h.isLevyProcess.zero_apply ω]; exact hb) hfin
      let L' (s : ℝ) : ℝ := L (t₀ + s) ω - L t₀ ω
      have hL'_cad : IsCadlag (fun s : ℝ≥0 ↦ L' (s : ℝ)) :=
        isCadlag_shift_sub (f := (L · ω)) (h.isLevyProcess.isCadlag ω) ht₀_nn
      have hpre_inf : ∀ s ∈ Icc 0 t₀, -x ≤ L s ω := fun s hs ↦
        (eq_or_lt_of_le hs.2).elim (fun hEq ↦ by rw [hEq, hLt0]; linarith) fun hlt' ↦
          ge_of_lt_firstDownCrossing hs.1 (hσ_eq ω ▸
            ((hof ▸ (ENNReal.ofReal_lt_ofReal_iff (hs.1.trans_lt hlt')).mpr hlt').trans hAω))
      have hcond_iff (t : ℝ) (ht : 0 < t) :
          (b < L t ω ∧ -x ≤ sInf ((L · ω) '' Icc 0 t)) ↔
            (t₀ < t ∧ 0 < L' (t - t₀) ∧ -u ≤ sInf (L' '' Icc 0 (t - t₀))) := by
        constructor
        · rintro ⟨hLt, hIt⟩
          have hτ_le : τ ω ≤ ENNReal.ofReal t := by
            rw [hτ_eq, firstUpCrossing_apply, ENNReal.ofReal_eq_coe_nnreal ht.le]
            exact sInf_le ⟨⟨t, ht.le⟩, hLt, rfl⟩
          have ht₀_lt : t₀ < t := lt_of_le_of_ne
            (by rw [← hof, ENNReal.ofReal_le_ofReal_iff ht.le] at hτ_le; exact hτ_le)
            (fun hEq ↦ by linarith [hEq ▸ hLt0])
          refine ⟨ht₀_lt, by dsimp [L']; rw [add_sub_cancel, hLt0]; linarith,
            le_csInf ⟨L' 0, ⟨0, ⟨le_rfl, sub_nonneg.mpr ht₀_lt.le⟩, rfl⟩⟩
              fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ ?_⟩
          have h1 := csInf_le (bdd_image_Icc_of_cadlag (f := (L · ω))
            (h.isLevyProcess.isCadlag ω) ht.le).2
            ⟨t₀ + s, ⟨add_nonneg ht₀_nn hs.1, by linarith [hs.2]⟩, rfl⟩
          dsimp [L']; rw [hLt0]; linarith
        · rintro ⟨ht₀_lt, hL'u, hI'u⟩
          refine ⟨by dsimp [L'] at hL'u; rw [add_sub_cancel, hLt0] at hL'u; linarith,
            le_csInf ⟨L 0 ω, ⟨0, ⟨le_rfl, ht.le⟩, rfl⟩⟩ fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ ?_⟩
          rcases le_total s t₀ with hst₀ | ht₀s
          · exact hpre_inf s ⟨hs.1, hst₀⟩
          · have h1 := csInf_le (bdd_image_Icc_of_cadlag hL'_cad (sub_nonneg.mpr ht₀_lt.le)).2
              ⟨s - t₀, ⟨sub_nonneg.mpr ht₀s, by linarith [hs.2]⟩, rfl⟩
            have h1' : L' (s - t₀) = L s ω - b := by dsimp [L']; rw [add_sub_cancel, hLt0]
            linarith
      have hshift :
          ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | b < L t ω ∧ -x ≤ sInf ((L · ω) '' Icc 0 t)}.indicator
              (fun t ↦ ENNReal.ofReal (r * Real.exp (-r * t))) t =
            ENNReal.ofReal (Real.exp (-r * t₀)) *
              ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | 0 < L' s ∧ -u ≤ sInf (L' '' Icc 0 s)}.indicator
                (fun s ↦ ENNReal.ofReal (r * Real.exp (-r * s))) s := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_add_left_eq_self _ t₀,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs : 0 < s
        · have ht_pos : 0 < t₀ + s := by linarith
          have hiff := hcond_iff (t₀ + s) ht_pos
          simp only [lt_add_iff_pos_right, hs, true_and, add_sub_cancel_left] at hiff
          simp only [Set.indicator_apply, mem_Ioi, ht_pos, hs, ↓reduceIte, mem_ofPred_eq]
          by_cases h1 : 0 < L' s ∧ -u ≤ sInf (L' '' Icc 0 s)
          · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
            congr 1; rw [show -r * (t₀ + s) = -r * t₀ + -r * s by ring, Real.exp_add]; ring
          · rw [ite_eq_right (mt hiff.mp h1), ite_eq_right h1, mul_zero]
        · simp only [Set.indicator_apply, mem_Ioi, hs, ↓reduceIte, mem_ofPred_eq]
          split_ifs with ht_pos hmem
          · exact absurd (by linarith [(hcond_iff (t₀ + s) ht_pos).mp hmem |>.1]) hs
          · rfl
          · rfl
      rw [hshift, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        show Real.exp (-r * t₀) = F ω by
          rw [show F ω = expNegReal r (τ ω) from Set.indicator_of_mem hAω _, expNegReal, ← hof,
            ← ENNReal.ofReal_mul hr.le, ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hr.le ht₀_nn),
            ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_nonneg _), NNReal.coe_mk, neg_mul]]
      congr 2; refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      simp only [show postShiftQ L τ ω = fun q : ℚ≥0 ↦ L' (q : ℝ) from rfl, Set.indicator_apply,
        mem_ofPred_eq, evalSkel_eq_of_isCadlag hL'_cad hs.out.le,
        infSkel_eq_of_isCadlag hL'_cad hs.out.le]
    · have hzero : ∫⁻ t in Ioi (0 : ℝ),
          {t : ℝ | b < L t ω ∧ -x ≤ sInf ((L · ω) '' Icc 0 t)}.indicator
            (fun t ↦ ENNReal.ofReal (r * Real.exp (-r * t))) t = 0 := by
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        refine Set.indicator_of_notMem
          (fun (hmem : b < L t ω ∧ -x ≤ sInf ((L · ω) '' Icc 0 t)) ↦ hAω ?_) _
        rcases hmem with ⟨hLt, hIt⟩
        have hτ_le : τ ω ≤ ENNReal.ofReal t := by
          rw [hτ_eq, firstUpCrossing_apply, ENNReal.ofReal_eq_coe_nnreal ht.out.le]
          exact sInf_le ⟨⟨t, ht.out.le⟩, hLt, rfl⟩
        have hτ_fin : τ ω ≠ ⊤ := (hτ_le.trans_lt ENNReal.ofReal_lt_top).ne
        have hLt0 : L (τ ω).toReal ω = b := by
          rw [hτ_eq] at hτ_fin ⊢
          exact eval_firstUpCrossing_eq_of_isSpectrallyNegativePath (h.isLevyProcess.isCadlag ω)
            (h.isSpectrallyNegativeLevyProcess.2 ω)
            (by rw [h.isLevyProcess.zero_apply ω]; exact hb) hτ_fin
        have hτ_lt : τ ω < ENNReal.ofReal t := lt_of_le_of_ne hτ_le fun heq ↦ by
          have : (τ ω).toReal = t := by rw [heq, ENNReal.toReal_ofReal ht.out.le]
          linarith [this ▸ hLt0]
        rcases lt_trichotomy (τ ω) (σ ω) with hlt' | heq' | hgt'
        · exact hlt'
        · exact absurd heq' (firstUpCrossing_ne_firstDownCrossing_of_lt
            ((h.isLevyProcess.isCadlag ω).continuous_comp (continuous_const.add continuous_id))
            hu hτ_fin)
        · obtain ⟨s, hs, hLs⟩ := (firstDownCrossing_lt_ofReal_iff (L · ω) (-x) ht.out.le).mp
            (hσ_eq ω ▸ hgt'.trans hτ_lt)
          linarith [csInf_le (bdd_image_Icc_of_cadlag (f := (L · ω))
            (h.isLevyProcess.isCadlag ω) ht.out.le).2 ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩]
      rw [hzero, ENNReal.toReal_zero, show F ω = 0 from Set.indicator_of_notMem hAω _]
      split_ifs <;> simp
  have hfin_m : MeasurableSet {ω | τ ω ≠ ⊤} :=
    (measurableSet_eq_fun hτ_m measurable_const).compl
  have hJ_fac :
      (∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
        P.real {ω | u - x < L t ω ∧ -x ≤ sInf ((L · ω) '' Icc 0 t)}) =
      (∫ ω, (if τ ω < σ ω then expNegReal r (τ ω) else 0) ∂P) *
      (∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
        P.real {ω | 0 < L t ω ∧ -u ≤ sInf ((L · ω) '' Icc 0 t)}) := by
    rw [hJ_tonelli b x, hJ_tonelli 0 u]; simp_rw [hLHS_pt, ← hH_L]
    change ∫ ω in {ω | τ ω ≠ ⊤}, F ω * H (postShiftQ L τ ω) ∂P =
      (∫ ω in {ω | τ ω ≠ ⊤}, F ω ∂P) * ∫ ω, H (fun q ↦ L (q : ℝ) ω) ∂P at hsm
    rw [show (∫ ω, (if τ ω ≠ ⊤ then F ω * H (postShiftQ L τ ω) else 0) ∂P) =
        ∫ ω in {ω | τ ω ≠ ⊤}, F ω * H (postShiftQ L τ ω) ∂P by
      rw [← integral_indicator hfin_m]; exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        by_cases h1 : τ ω ≠ ⊤ <;> simp [h1]), hsm]
    congr 1; rw [← integral_indicator hfin_m]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      by_cases hAω : τ ω < σ ω
      · simp [F, A, hAω, (lt_of_lt_of_le hAω le_top).ne]
      · simp [F, A, hAω])
  have hJ1 := prob_L_gt_and_sInf_ge_eq_canonicalScaleFunction h htop hr hx hxu
  have hJ2 := prob_L_gt_and_sInf_ge_eq_canonicalScaleFunction h htop hr hu.le le_rfl
  rw [sub_self] at hJ2; rw [hJ1, hJ2] at hJ_fac
  have hΦ_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hr
  rw [eq_div_iff hWu_pos.ne']
  exact mul_right_cancel₀ (mul_pos (div_pos hr hΦ_pos) (Real.exp_pos _)).ne'
    (by linarith [hJ_fac] : (∫ ω, (if τ ω < σ ω then expNegReal r (τ ω) else 0) ∂P) *
        canonicalScaleFunction P L ψ r u *
        ((r / laplaceRightInverse ψ r) * Real.exp (-laplaceRightInverse ψ r * u)) =
      canonicalScaleFunction P L ψ r x *
        ((r / laplaceRightInverse ψ r) * Real.exp (-laplaceRightInverse ψ r * u)))

end UpperExit

/-! ### Section 3: Log-Concavity and Unconditional `IsScaleFunction` (`r > 0`) -/

section ScaleFunctionExistence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

/-- **Log-concavity of `canonicalScaleFunction`**: for `r > 0`, `Real.log ∘ canonicalScaleFunction`
is concave on `(0, ∞)`. -/
theorem logConcaveOn_canonicalScaleFunction (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r : ℝ} (hr : 0 < r) :
    ConcaveOn ℝ (Ioi 0) (Real.log ∘ canonicalScaleFunction P L ψ r) := by
  have hP := h.isProbabilityMeasure
  set W := canonicalScaleFunction P L ψ r; let f : ℝ → ℝ := Real.log ∘ W
  have hW_pos : ∀ {x : ℝ}, 0 < x → 0 < W x :=
    fun hx ↦ canonicalScaleFunction_pos_of_pos h htop hr hx
  have hf_mono : MonotoneOn f (Ioi 0) := fun x hx y hy hxy ↦
    Real.log_le_log (hW_pos hx)
      (monotoneOn_canonicalScaleFunction h htop hr hx.out.le hy.out.le hxy)
  have hdiv {a b δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hδ : 0 ≤ δ) :
      W a / W (a + δ) ≤ W b / W (b + δ) := by
    rw [← upper_exit_canonicalScaleFunction h htop hr ha.le (by linarith) (by linarith),
      ← upper_exit_canonicalScaleFunction h htop hr (ha.trans_le hab).le
        (by linarith) (by linarith)]
    have hint {z u : ℝ} : Integrable (fun ω ↦ if firstUpCrossing (fun t ↦ z + L t ω) u <
        firstDownCrossing (fun t ↦ z + L t ω) 0 then
        expNegReal r (firstUpCrossing (fun t ↦ z + L t ω) u) else 0) P :=
      (integrable_expNegReal_ind (P := P) (measurableSet_lt
        ((h.isLevyProcess.isRightStoppingTime_firstUpCrossing z u).measurable h.isLevyProcess)
        ((h.isLevyProcess.isRightStoppingTime_firstDownCrossing z 0).measurable h.isLevyProcess))
        ((h.isLevyProcess.isRightStoppingTime_firstUpCrossing z u).measurable
          h.isLevyProcess) r).congr (ae_of_all _ fun _ ↦ Set.indicator_apply _ _ _)
    refine integral_mono hint hint fun ω ↦ ?_
    simp only [firstUpCrossing_add_const, firstDownCrossing_add_const,
      add_sub_cancel_left, zero_sub]
    have hdn := firstDownCrossing_anti_level (L · ω) (neg_le_neg hab)
    split_ifs with h1 h2 h2 <;> [exact le_rfl; exact absurd (lt_of_lt_of_le h1 hdn) h2;
      exact NNReal.coe_nonneg _; exact le_rfl]
  have hf_mid : ∀ ⦃u v : ℝ⦄, 0 < u → 0 < v → (f u + f v) / 2 ≤ f ((u + v) / 2) := by
    have hle : ∀ ⦃u v : ℝ⦄, 0 < u → u ≤ v → (f u + f v) / 2 ≤ f ((u + v) / 2) := fun u v hu huv ↦ by
      have hlog := Real.log_le_log (div_pos (hW_pos hu) (hW_pos (by linarith)))
        (hdiv hu (by linarith : u ≤ (u + v) / 2) (by linarith : 0 ≤ (v - u) / 2))
      rw [show u + (v - u) / 2 = (u + v) / 2 by ring, show (u + v) / 2 + (v - u) / 2 = v by ring,
        Real.log_div (hW_pos hu).ne' (hW_pos (by linarith)).ne',
        Real.log_div (hW_pos (by linarith)).ne' (hW_pos (by linarith)).ne'] at hlog
      dsimp only [f, Function.comp_apply]; linarith
    exact fun u v hu hv ↦ (le_total u v).elim (hle hu) fun h1 ↦ by
      rw [add_comm (f u), add_comm u]; exact hle hv h1
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  change a * f x + b * f y ≤ f (a * x + b * y)
  wlog hxy : x ≤ y generalizing x y a b
  · rw [add_comm (a * f x), add_comm (a * x)]
    exact this y hy x hx b a hb ha (by linarith) (le_of_not_ge hxy)
  let c (t : ℝ) := (1 - t) * x + t * y; let fc (t : ℝ) := (1 - t) * f x + t * f y
  have h2 (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < c t := by
    rcases eq_or_lt_of_le ht.1 with rfl | _ <;> nlinarith [ht.2, hx.out, hy.out]
  have hdyad (n : ℕ) : ∀ (k : ℕ), k ≤ 2 ^ n → fc ((k : ℝ) / 2 ^ n) ≤ f (c ((k : ℝ) / 2 ^ n)) := by
    induction n with
    | zero => intro k hk; interval_cases k <;> simp [c, fc]
    | succ n ih =>
      intro k hk; rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show (((m + m : ℕ) : ℝ) / 2 ^ (n + 1)) = (m : ℝ) / 2 ^ n by push_cast; ring]
        exact ih m (by omega)
      · let t0 := (m : ℝ) / 2 ^ n; let t1 := ((m + 1 : ℕ) : ℝ) / 2 ^ n
        let tm := ((2 * m + 1 : ℕ) : ℝ) / 2 ^ (n + 1)
        have htm : (t0 + t1) / 2 = tm := by dsimp [t0, t1, tm]; push_cast; ring
        have hmid := hf_mid (hpos t0 ⟨by positivity, (div_le_one (h2 n)).mpr (by
            exact_mod_cast (by omega : m ≤ 2 ^ n))⟩) (hpos t1 ⟨by positivity,
            (div_le_one (h2 n)).mpr (by exact_mod_cast (by omega : m + 1 ≤ 2 ^ n))⟩)
        rw [show (c t0 + c t1) / 2 = c tm by dsimp [c]; linear_combination (y - x) * htm] at hmid
        have hfc : fc tm = (fc t0 + fc t1) / 2 := by
          dsimp [fc]; linear_combination (f x - f y) * htm
        linarith [ih m (by omega), ih (m + 1) (by omega)]
  let q (n : ℕ) : ℝ := (⌊(2 : ℝ) ^ n * b⌋₊ : ℝ) / (2 : ℝ) ^ n
  have hq_le (n : ℕ) : q n ≤ b := by
    rw [div_le_iff₀ (h2 n), mul_comm]; exact Nat.floor_le (by positivity)
  have hq_lim : Tendsto q atTop (𝓝 b) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := b)).sub (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))) tendsto_const_nhds
    (fun n ↦ by rw [le_div_iff₀ (h2 n), sub_mul, inv_mul_cancel₀ (h2 n).ne']
                linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * b)]) hq_le
  have hcab : c b = a * x + b * y := by dsimp [c]; linear_combination -x * hab
  have hlim : Tendsto (fun n ↦ fc (q n)) atTop (𝓝 (a * f x + b * f y)) := by
    rw [show a * f x + b * f y = fc b by dsimp [fc]; linear_combination f x * hab]
    exact ((tendsto_const_nhds.sub hq_lim).mul_const (f x)).add (hq_lim.mul_const (f y))
  refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  exact (hdyad n ⌊(2 : ℝ) ^ n * b⌋₊ (Nat.floor_le_of_le (by push_cast; nlinarith [h2 n]))).trans
    (hf_mono (hpos (q n) ⟨by positivity, (hq_le n).trans (by linarith)⟩)
      (hcab ▸ hpos b ⟨hb, by linarith⟩) (by rw [← hcab]; dsimp [c]; nlinarith [hq_le n]))

/-- **Unconditional existence of $r$-scale functions (`r > 0`)**: `canonicalScaleFunction P L ψ r`
satisfies `IsScaleFunction ψ r`. -/
theorem isScaleFunction_canonicalScaleFunction (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r : ℝ} (hr : 0 < r) :
    IsScaleFunction ψ r (canonicalScaleFunction P L ψ r) := by
  have hP := h.isProbabilityMeasure; set Φ := laplaceRightInverse ψ r
  have hΦ_pos : 0 < Φ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hr
  have hcont_Ioi : ContinuousOn (canonicalScaleFunction P L ψ r) (Ioi 0) :=
    (Real.continuous_exp.comp_continuousOn
      ((logConcaveOn_canonicalScaleFunction h htop hr).continuousOn isOpen_Ioi)).congr fun x hx ↦
        (Real.exp_log (canonicalScaleFunction_pos_of_pos h htop hr hx)).symm
  have hcont_zero : ContinuousWithinAt (canonicalScaleFunction P L ψ r) (Ici 0) 0 := by
    rw [show Ici (0 : ℝ) = Ioi 0 ∪ {0} from Ioi_union_left.symm, continuousWithinAt_union]
    refine ⟨?_, continuousWithinAt_singleton⟩
    rw [ContinuousWithinAt, canonicalScaleFunction_def, ite_eq_right (not_lt.mpr le_rfl)]
    have hfac_lim : Tendsto (fun x : ℝ ↦ (Φ / r) * Real.exp (Φ * x)) (𝓝[>] (0 : ℝ))
        (𝓝 ((Φ / r) * Real.exp (Φ * 0))) :=
      tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul Φ))
    have hint_lim : Tendsto (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
        ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t) then
          Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
          ∫ ω, (if -(0 : ℝ) ≤ sInf ((L · ω) '' Icc 0 t) then
            Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ r * Real.exp (-r * t))
        (Eventually.of_forall fun _ ↦
          (integrableOn_scaleOuter h.isLevyProcess hr hΦ_pos.le).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
            (integral_nonneg fun _ ↦ by split_ifs <;> positivity))]
          refine mul_le_of_le_one_right (by positivity) ?_
          exact (integral_mono (integrable_scaleInner h.isLevyProcess hΦ_pos.le ht.out.le)
            (integrable_const 1) fun ω ↦ by
              split_ifs
              · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hΦ_pos.le
                  (h.isLevyProcess.sInf_Icc_nonpos ht.out.le ω))
              · exact zero_le_one).trans (by simp))
        (integrableOn_exp_neg_const hr) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (Eventually.of_forall fun _ ↦
          (integrable_scaleInner h.isLevyProcess hΦ_pos.le ht.out.le).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ ae_of_all _ fun ω ↦ by
          split_ifs
          · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hΦ_pos.le
              (h.isLevyProcess.sInf_Icc_nonpos ht.out.le ω))
          · simp)
        (integrable_const 1) (ae_of_all _ fun ω ↦ ?_))
      rcases eq_or_lt_of_le (h.isLevyProcess.sInf_Icc_nonpos ht.out.le ω) with h0 | hneg
      · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ by
          simp [h0, hx.le])
      · exact tendsto_const_nhds.congr' (Filter.eventually_of_mem
          (Ioo_mem_nhdsGT (neg_pos.mpr hneg)) fun x hx ↦ by
            dsimp only
            rw [ite_eq_right (by linarith : ¬ -(0 : ℝ) ≤ sInf ((L · ω) '' Icc 0 t)),
              ite_eq_right (by linarith [hx.2] : ¬ -x ≤ sInf ((L · ω) '' Icc 0 t))])
    exact (hfac_lim.mul hint_lim).congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ by
      rw [canonicalScaleFunction_def, ite_eq_right (not_lt.mpr hx.le)])
  exact ⟨hr.le, fun x hx ↦ canonicalScaleFunction_of_neg P L ψ r hx,
    fun x _ ↦ canonicalScaleFunction_nonneg h htop hr x, fun x hx ↦
      (eq_or_lt_of_le hx).elim (fun h0 ↦ h0 ▸ hcont_zero) fun hpos ↦
        (hcont_Ioi.continuousAt (Ioi_mem_nhds hpos)).continuousWithinAt,
    fun w hw ↦ integral_exp_mul_canonicalScaleFunction h htop hr hw⟩

/-- **Uniqueness corollary**: every `W` satisfying `IsScaleFunction ψ r W` (`r > 0`) equals
`canonicalScaleFunction P L ψ r`. -/
theorem eq_canonicalScaleFunction_of_isScaleFunction (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r : ℝ} (hr : 0 < r) {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ r W) : W = canonicalScaleFunction P L ψ r :=
  funext (hW.eq_of_isScaleFunction (isScaleFunction_canonicalScaleFunction h htop hr))

end ScaleFunctionExistence

/-! ### Section 4: One-Sided and Two-Sided Lower Exit Formulas (`r > 0`) -/

section LowerExit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

/-- **One-sided downward first-passage Laplace transform** (`r > 0`): for `x ≥ 0`,
$$\mathbb{E}_x\bigl[e^{-r \tau_0^-}\bigr] = K^{(r)}(x) - \frac{r}{\Phi(r)}\, W^{(r)}(x).$$ -/
theorem integral_expNeg_firstDownCrossing_eq (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r *
        firstDownCrossing (fun t ↦ x + L t ω) 0) : ℝ≥0) : ℝ) ∂P =
      scaleFunctionK r (canonicalScaleFunction P L ψ r) x -
        (r / laplaceRightInverse ψ r) * canonicalScaleFunction P L ψ r x := by
  have hP := h.isProbabilityMeasure; set Φ := laplaceRightInverse ψ r
  have hΦ_pos : 0 < Φ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hr
  set W := canonicalScaleFunction P L ψ r
  have hW_sf : IsScaleFunction ψ r W := isScaleFunction_canonicalScaleFunction h htop hr
  let μ : Measure (ℝ × Ω) := (volume.restrict (Ioi (0 : ℝ))).prod P
  let I (p : ℝ × Ω) : ℝ := sInf ((L · p.2) '' Icc 0 (max p.1 0))
  have hI_m : Measurable I := h.isLevyProcess.measurable_sInf_uncurry.comp measurable_swap
  let G (y : ℝ) (p : ℝ × Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (Φ * Real.exp (-r * p.1) *
      (if -y ≤ I p then Real.exp (Φ * (y + I p)) else 0))
  have hG_m : Measurable (Function.uncurry G) := ENNReal.measurable_ofReal.comp <|
    (by fun_prop : Measurable fun q : ℝ × ℝ × Ω ↦ Φ * Real.exp (-r * q.2.1)).mul
      (Measurable.ite (measurableSet_le measurable_fst.neg (hI_m.comp measurable_snd))
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_fst.add (hI_m.comp measurable_snd))))
        measurable_const)
  have hlhs_y (y : ℝ) (hy : 0 < y) : ∫⁻ p, G y p ∂μ = ENNReal.ofReal (W y) := by
    have hprod_int := integrable_exp_prod_of_bound (P := P) hr (C := 1)
      (f := fun p ↦ if -y ≤ I p then Real.exp (Φ * I p) else 0)
      (Measurable.ite (measurableSet_le measurable_const hI_m)
        (Real.continuous_exp.measurable.comp (measurable_const.mul hI_m)) measurable_const)
      (fun p ↦ by
        split_ifs
        · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hΦ_pos.le
            (h.isLevyProcess.sInf_Icc_nonpos (le_max_right p.1 0) p.2))
        · simp)
    have hpt (p : ℝ × Ω) : G y p = ENNReal.ofReal ((Φ / r) * Real.exp (Φ * y) *
        (r * Real.exp (-r * p.1) * (if -y ≤ I p then Real.exp (Φ * I p) else 0))) := by
      dsimp only [G]; congr 1; split_ifs
      · rw [mul_add, Real.exp_add]; field_simp [hr.ne']
      · simp
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal (hprod_int.const_mul _)
      (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (by split_ifs <;> positivity))), integral_const_mul, integral_prod _ hprod_int]
    congr 1; dsimp only [W]; rw [canonicalScaleFunction_def, ite_eq_right (not_lt.mpr hy.le)]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [integral_const_mul]; simp only [I, max_eq_left ht.out.le, Φ]
  have hrhs_p (p : ℝ × Ω) :
      ∫⁻ y in Ioc (0 : ℝ) x, G y p =
        ENNReal.ofReal (Real.exp (-r * p.1) *
          (if -x ≤ I p then Real.exp (Φ * (x + I p)) - 1 else 0)) := by
    have hIp : I p ≤ 0 := h.isLevyProcess.sInf_Icc_nonpos (le_max_right p.1 0) p.2
    by_cases hxi : -x ≤ I p
    · rw [ite_eq_left hxi]
      have hset : Ioc (0 : ℝ) x ∩ Ici (-I p) =ᵐ[volume] Ioc (-I p) x := by
        rw [show Ioc (0 : ℝ) x ∩ Ici (-I p) = Ioc (-I p) x ∪ ({-I p} ∩ Ioc (0 : ℝ) x) by
          ext y; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_union, mem_singleton_iff]
          exact ⟨fun ⟨⟨hy0, hyx⟩, hiy⟩ ↦ (eq_or_lt_of_le hiy).elim
              (fun hEq ↦ Or.inr ⟨hEq.symm, hy0, hyx⟩) (fun hlt ↦ Or.inl ⟨hlt, hyx⟩),
            fun h1 ↦ h1.elim (fun ⟨hlt, hyx⟩ ↦ ⟨⟨(neg_nonneg.mpr hIp).trans_lt hlt, hyx⟩, hlt.le⟩)
              (fun ⟨hEq, hy0, hyx⟩ ↦ ⟨⟨hy0, hyx⟩, hEq.symm.le⟩)⟩]
        exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr
          (measure_mono_null inter_subset_left Real.volume_singleton))
      have hint : IntegrableOn (fun y : ℝ ↦ Φ * Real.exp (Φ * (y + I p))) (Ioc (-I p) x) volume :=
        (by fun_prop : Continuous fun y : ℝ ↦
          Φ * Real.exp (Φ * (y + I p))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hG_ind (y : ℝ) : G y p = (Ici (-I p)).indicator
          (fun y ↦ ENNReal.ofReal (Real.exp (-r * p.1) * (Φ * Real.exp (Φ * (y + I p))))) y := by
        dsimp only [G]; by_cases hy : -I p ≤ y
        · rw [Set.indicator_of_mem hy, ite_eq_left (by linarith)]; congr 1; ring
        · rw [Set.indicator_of_notMem hy, ite_eq_right (by linarith)]; simp
      simp_rw [hG_ind]
      rw [setLIntegral_indicator measurableSet_Ici, inter_comm, Measure.restrict_congr_set hset,
        ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (ae_of_all _ fun _ ↦ by positivity),
        integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : -I p ≤ x),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ Real.exp (Φ * (y + I p)))
          (fun y _ ↦ ((((hasDerivAt_id y).add_const (I p)).const_mul Φ).exp).congr_deriv
            (by dsimp [id]; ring))
          ((by fun_prop : Continuous fun y : ℝ ↦
            Φ * Real.exp (Φ * (y + I p))).intervalIntegrable _ _)]
      congr 1; simp [neg_add_cancel]
    · rw [ite_eq_right hxi, mul_zero, ENNReal.ofReal_zero]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      dsimp only [G]; rw [ite_eq_right (by linarith [hy.2])]; simp
  have hprod_1 := integrable_exp_prod_of_bound (P := P) hr (C := Real.exp (Φ * x))
    (f := fun p ↦ if -x ≤ I p then Real.exp (Φ * (x + I p)) else 0)
    (Measurable.ite (measurableSet_le measurable_const hI_m)
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.add hI_m)))
      measurable_const)
    (fun p ↦ by
      rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
      split_ifs
      · exact Real.exp_le_exp.mpr
          (by nlinarith [h.isLevyProcess.sInf_Icc_nonpos (le_max_right p.1 0) p.2])
      · exact Real.exp_nonneg _)
  have hprod_2 := integrable_exp_prod_of_bound (P := P) hr (C := 1)
    (f := fun p ↦ if -x ≤ I p then (1 : ℝ) else 0)
    (Measurable.ite (measurableSet_le measurable_const hI_m) measurable_const measurable_const)
    (fun _ ↦ by split_ifs <;> simp)
  have hprod_eq : (fun p : ℝ × Ω ↦ r * Real.exp (-r * p.1) *
        (if -x ≤ I p then Real.exp (Φ * (x + I p)) - 1 else 0)) =
      fun p ↦ r * Real.exp (-r * p.1) * (if -x ≤ I p then Real.exp (Φ * (x + I p)) else 0) -
        r * Real.exp (-r * p.1) * (if -x ≤ I p then (1 : ℝ) else 0) := by
    ext p; split_ifs <;> ring
  have hbar_nn (p : ℝ × Ω) :
      0 ≤ r * Real.exp (-r * p.1) * (if -x ≤ I p then Real.exp (Φ * (x + I p)) - 1 else 0) :=
    mul_nonneg (by positivity) (by
      split_ifs with hxi
      · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hΦ_pos.le (by linarith)))
      · exact le_rfl)
  have hbar_eq : r * scaleFunctionBar W x =
      ∫ p, r * Real.exp (-r * p.1) *
        (if -x ≤ I p then Real.exp (Φ * (x + I p)) - 1 else 0) ∂μ :=
    (ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg hr.le (scaleFunctionBar_nonneg (fun _ _ ↦ hW_sf.nonneg _) hx))
      (integral_nonneg hbar_nn)).mp (by
      rw [scaleFunctionBar_def, intervalIntegral.integral_of_le hx, ENNReal.ofReal_mul hr.le,
        ofReal_integral_eq_lintegral_ofReal
          ((hW_sf.continuousOn.mono fun y (hy : y ∈ Icc 0 x) ↦ hy.1).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self) (ae_of_all _ fun y ↦ hW_sf.nonneg y),
        ← setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦ hlhs_y y hy.1,
        lintegral_lintegral_swap hG_m.aemeasurable]
      simp_rw [hrhs_p]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ofReal_integral_eq_lintegral_ofReal (hprod_eq ▸ hprod_1.sub hprod_2) (ae_of_all _ hbar_nn)]
      exact lintegral_congr fun p ↦ by rw [← ENNReal.ofReal_mul hr.le]; congr 1; ring)
  have hge_inner (t : ℝ) (ht : 0 < t) :
      ∫ ω, r * Real.exp (-r * t) * (if -x ≤ I (t, ω) then (1 : ℝ) else 0) ∂P =
        r * Real.exp (-r * t) * P.real {ω | -x ≤ sInf ((L · ω) '' Icc 0 t)} := by
    rw [integral_const_mul, show (fun ω ↦ if -x ≤ I (t, ω) then (1 : ℝ) else 0) =
          {ω | -x ≤ sInf ((L · ω) '' Icc 0 t)}.indicator (fun _ ↦ (1 : ℝ)) by
        ext ω; simp [I, max_eq_left ht.le, Set.indicator_apply],
      integral_indicator (measurableSet_le measurable_const
        (h.isLevyProcess.measurable_sInf_Icc ht.le)),
      setIntegral_const, smul_eq_mul, mul_one]
  have hsplit : r * scaleFunctionBar W x =
      (r / Φ) * W x - ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
        P.real {ω | -x ≤ sInf ((L · ω) '' Icc 0 t)} := by
    rw [hbar_eq, hprod_eq, integral_sub hprod_1 hprod_2, integral_prod _ hprod_1,
      integral_prod _ hprod_2]
    congr 1
    · dsimp only [W]; rw [canonicalScaleFunction_def, ite_eq_right (not_lt.mpr hx),
        show (r / Φ) * ((Φ / r) * Real.exp (Φ * x) *
          ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
            ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t) then
              Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) =
          ∫ t in Ioi (0 : ℝ), Real.exp (Φ * x) * (r * Real.exp (-r * t) *
            ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t) then
              Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) by
          rw [integral_const_mul]; field_simp [hr.ne', hΦ_pos.ne']]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [I, max_eq_left ht.out.le]
      split_ifs <;> [rw [mul_add, Real.exp_add]; simp]; ring
    · exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hge_inner t ht
  have hcompl : 1 - ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
        P.real {ω | -x ≤ sInf ((L · ω) '' Icc 0 t)} =
      ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
        P.real {ω | sInf ((L · ω) '' Icc 0 t) < -x} := by
    rw [← integral_exp_neg_const hr, ← integral_sub (integrableOn_exp_neg_const hr)
      (IntegrableOn.congr_fun hprod_2.integral_prod_left (fun t ht ↦ hge_inner t ht)
        measurableSet_Ioi)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [show {ω | sInf ((L · ω) '' Icc 0 t) < -x} = {ω | -x ≤ sInf ((L · ω) '' Icc 0 t)}ᶜ by
        ext ω; simp,
      probReal_compl_eq_one_sub (measurableSet_le measurable_const
        (h.isLevyProcess.measurable_sInf_Icc ht.out.le))]; ring
  have hprob_eq (t : ℝ) (ht : 0 < t) :
      P.real {ω | sInf ((L · ω) '' Icc 0 t) < -x} =
        P.real {ω | firstDownCrossing (fun s ↦ x + L s ω) 0 < ENNReal.ofReal t} := by
    rw [measureReal_def, measureReal_def]; congr 1; refine measure_congr ?_
    filter_upwards [h.isLevyProcess.ae_continuousAt ht] with ω hω
    rw [firstDownCrossing_add_const, zero_sub]
    exact sInf_lt_iff_firstDownCrossing_lt (h.isLevyProcess.isCadlag ω) ht hω (-x)
  rw [integral_expNeg_eq_integral_prob_lt
      ((h.isLevyProcess.isRightStoppingTime_firstDownCrossing x 0).measurable h.isLevyProcess) hr,
    ← setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg _ (hprob_eq t ht),
    ← hcompl, scaleFunctionK_def, hsplit]
  ring

/-- **Two-sided lower exit identity** for `canonicalScaleFunction` (`r > 0`): for `0 ≤ x ≤ u`
with `0 < u`, the discounted probability of exiting `[0, u]` downward from `x` equals
`K^{(r)}(x) - (K^{(r)}(u) / W^{(r)}(u)) * W^{(r)}(x)`. -/
theorem lower_exit_canonicalScaleFunction (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r x u : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hxu : x ≤ u)
    (hu : 0 < u) :
    ∫ ω, (if firstDownCrossing (fun t ↦ x + L t ω) 0 < firstUpCrossing (fun t ↦ x + L t ω) u then
        ((ENNReal.expNeg (ENNReal.ofReal r *
          firstDownCrossing (fun t ↦ x + L t ω) 0) : ℝ≥0) : ℝ)
      else 0) ∂P =
      scaleFunctionK r (canonicalScaleFunction P L ψ r) x -
        scaleFunctionK r (canonicalScaleFunction P L ψ r) u /
          canonicalScaleFunction P L ψ r u * canonicalScaleFunction P L ψ r x := by
  have hP := h.isProbabilityMeasure
  have hWu_pos : 0 < canonicalScaleFunction P L ψ r u :=
    canonicalScaleFunction_pos_of_pos h htop hr hu
  rcases eq_or_lt_of_le hxu with rfl | hlt
  · rw [div_mul_cancel₀ _ hWu_pos.ne', sub_self]
    rw [integral_congr_ae ((ae_firstUpCrossing_zero_eq_zero h htop).mono fun ω hω ↦ by
      have hup : firstUpCrossing (fun t ↦ x + L t ω) x = 0 := by
        rw [firstUpCrossing_add_const, sub_self, hω]
      change (if firstDownCrossing (fun t ↦ x + L t ω) 0 <
          firstUpCrossing (fun t ↦ x + L t ω) x then
        ((ENNReal.expNeg (ENNReal.ofReal r *
          firstDownCrossing (fun t ↦ x + L t ω) 0) : ℝ≥0) : ℝ) else 0) = 0
      rw [hup, ite_eq_right not_lt_zero])]
    simp
  let τ (ω : Ω) : ℝ≥0∞ := firstUpCrossing (fun t ↦ x + L t ω) u
  let σ (ω : Ω) : ℝ≥0∞ := firstDownCrossing (fun t ↦ x + L t ω) 0
  have hτ_st : IsRightStoppingTime L τ := h.isLevyProcess.isRightStoppingTime_firstUpCrossing x u
  have hσ_st : IsRightStoppingTime L σ := h.isLevyProcess.isRightStoppingTime_firstDownCrossing x 0
  have hτ_m : Measurable τ := hτ_st.measurable h.isLevyProcess
  have hσ_m : Measurable σ := hσ_st.measurable h.isLevyProcess
  let A : Set Ω := {ω | τ ω < σ ω}
  have hA_sub : A ∩ {ω | τ ω ≠ ⊤} = A := inter_eq_left.mpr fun ω (hω : τ ω < σ ω) ↦
    (lt_of_lt_of_le hω le_top).ne
  have hsm := h.isLevyProcess.integral_expNeg_add_of_strongMarkov hτ_st
    (hτ_st.isPreStoppingEvent_lt hσ_st) (measurable_downCrossingQ (-u)) r
  have hσ_decomp (ω : Ω) (hAω : τ ω < σ ω) :
      σ ω = τ ω + downCrossingQ (-u) (postShiftQ L τ ω) := by
    have hfin : τ ω ≠ ⊤ := (lt_of_lt_of_le hAω le_top).ne
    set t₀ : ℝ := (τ ω).toReal; have ht₀_nn : 0 ≤ t₀ := ENNReal.toReal_nonneg
    have hof : ENNReal.ofReal t₀ = τ ω := ENNReal.ofReal_toReal hfin
    have hLt0 : L t₀ ω = u - x := by
      have hτ_eq : τ ω = firstUpCrossing (L · ω) (u - x) := firstUpCrossing_add_const _ _ _
      dsimp [t₀]; rw [hτ_eq] at hfin ⊢
      exact eval_firstUpCrossing_eq_of_isSpectrallyNegativePath (h.isLevyProcess.isCadlag ω)
        (h.isSpectrallyNegativeLevyProcess.2 ω)
        (by rw [h.isLevyProcess.zero_apply ω]; exact sub_pos.mpr hlt) hfin
    let L' (s : ℝ) : ℝ := L (t₀ + s) ω - L t₀ ω
    have hL'_cad : IsCadlag (fun s : ℝ≥0 ↦ L' (s : ℝ)) :=
      isCadlag_shift_sub (f := (L · ω)) (h.isLevyProcess.isCadlag ω) ht₀_nn
    rw [show postShiftQ L τ ω = fun q : ℚ≥0 ↦ L' (q : ℝ) from rfl,
      downCrossingQ_eq_firstDownCrossing hL'_cad (-u)]
    have hpre : ∀ s ∈ Icc 0 t₀, 0 ≤ x + L s ω := fun s hs ↦
      (eq_or_lt_of_le hs.2).elim (fun hEq ↦ by rw [hEq, hLt0]; linarith) fun hlt' ↦ by
        have hs_lt : ENNReal.ofReal s < firstDownCrossing (fun t ↦ x + L t ω) 0 :=
          (hof ▸ (ENNReal.ofReal_lt_ofReal_iff (hs.1.trans_lt hlt')).mpr hlt').trans hAω
        exact ge_of_lt_firstDownCrossing (z := fun t ↦ x + L t ω) hs.1 hs_lt
    refine le_antisymm ?_ ?_
    · rcases eq_or_ne (firstDownCrossing L' (-u)) ⊤ with htop' | hfin'
      · rw [htop']; simp
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hlt_s : firstDownCrossing L' (-u) <
            ENNReal.ofReal ((firstDownCrossing L' (-u)).toReal + (ε : ℝ)) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hfin']
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
            (lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε))
        obtain ⟨s, ⟨hs0, hslt⟩, hLs⟩ :=
          (firstDownCrossing_lt_ofReal_iff L' (-u) (by positivity)).mp hlt_s
        have hneg : x + L (t₀ + s) ω < 0 := by dsimp [L'] at hLs; linarith
        have hle : σ ω ≤ ENNReal.ofReal (t₀ + s) := by
          rw [show σ ω = firstDownCrossing (fun t ↦ x + L t ω) 0 from rfl,
            firstDownCrossing_apply, firstUpCrossing_apply,
            ENNReal.ofReal_eq_coe_nnreal (add_nonneg ht₀_nn hs0)]
          exact sInf_le ⟨⟨t₀ + s, add_nonneg ht₀_nn hs0⟩,
            show -(0 : ℝ) < -(x + L (t₀ + s) ω) from by linarith, rfl⟩
        calc σ ω ≤ ENNReal.ofReal (t₀ + s) := hle
          _ ≤ ENNReal.ofReal (t₀ + ((firstDownCrossing L' (-u)).toReal + (ε : ℝ))) :=
              ENNReal.ofReal_le_ofReal (by linarith)
          _ = τ ω + firstDownCrossing L' (-u) + (ε : ℝ≥0∞) := by
              rw [ENNReal.ofReal_add ht₀_nn (by positivity),
                ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε),
                hof, ENNReal.ofReal_toReal hfin', ENNReal.ofReal_coe_nnreal, add_assoc]
    · rw [show σ ω = firstDownCrossing (fun t ↦ x + L t ω) 0 from rfl,
        firstDownCrossing_apply, firstUpCrossing_apply]
      refine le_sInf fun _ ⟨s, hs, hrfl⟩ ↦ hrfl ▸ ?_
      simp only [mem_ofPred_eq, neg_zero] at hs
      have ht₀_lt : t₀ < (s : ℝ) := lt_of_not_ge fun hst₀ ↦
        not_lt_of_ge (hpre s ⟨s.val_nonneg, hst₀⟩) (by linarith)
      let s' : ℝ≥0 := ⟨(s : ℝ) - t₀, sub_nonneg.mpr ht₀_lt.le⟩
      have hs'_coe : (s' : ℝ) = (s : ℝ) - t₀ := rfl
      have hLs' : L' s' < -u := by dsimp [L']; rw [hs'_coe, add_sub_cancel, hLt0]; linarith
      calc τ ω + firstDownCrossing L' (-u)
          ≤ ENNReal.ofReal t₀ + (s' : ℝ≥0∞) := add_le_add hof.symm.le (by
            rw [firstDownCrossing_apply, firstUpCrossing_apply]
            exact sInf_le ⟨s', show -(-u) < -L' (s' : ℝ) from by linarith, rfl⟩)
        _ = (s : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_coe_nnreal (p := s'),
              ← ENNReal.ofReal_add ht₀_nn (NNReal.coe_nonneg s'),
              hs'_coe, add_sub_cancel, ENNReal.ofReal_coe_nnreal]
  have hpt (ω : Ω) : expNegReal r (σ ω) =
      (if σ ω < τ ω then expNegReal r (σ ω) else 0) +
      (A ∩ {ω | τ ω ≠ ⊤}).indicator
        (fun ω ↦ expNegReal r (τ ω + downCrossingQ (-u) (postShiftQ L τ ω))) ω := by
    rw [hA_sub]
    rcases lt_trichotomy (σ ω) (τ ω) with h1 | h2 | h3
    · rw [ite_eq_left h1, Set.indicator_of_notMem (not_lt_of_gt h1 : ¬ τ ω < σ ω), add_zero]
    · have htop_τ : τ ω = ⊤ := by
        by_contra hfin
        exact firstUpCrossing_ne_firstDownCrossing_of_lt
          ((h.isLevyProcess.isCadlag ω).continuous_comp (continuous_const.add continuous_id))
          hu hfin h2.symm
      rw [Set.indicator_of_notMem (show ω ∉ A from by simp [A, h2, htop_τ]), add_zero, h2, htop_τ,
        ite_eq_right (lt_irrefl (⊤ : ℝ≥0∞)), expNegReal,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne', ENNReal.expNeg_top, NNReal.coe_zero]
    · rw [ite_eq_right (not_lt_of_gt h3), zero_add, Set.indicator_of_mem h3, hσ_decomp ω h3]
  have hsum : ∫ ω, expNegReal r (σ ω) ∂P =
      (∫ ω, (if σ ω < τ ω then expNegReal r (σ ω) else 0) ∂P) +
      (∫ ω, (if τ ω < σ ω then expNegReal r (τ ω) else 0) ∂P) *
      (∫ ω, expNegReal r (firstDownCrossing (fun t ↦ u + L t ω) 0) ∂P) := by
    have hi1 : Integrable (fun ω ↦ if σ ω < τ ω then expNegReal r (σ ω) else 0) P :=
      (integrable_expNegReal_ind (P := P) (measurableSet_lt hσ_m hτ_m) hσ_m r).congr
        (ae_of_all _ fun ω ↦ Set.indicator_apply {ω | σ ω < τ ω} _ ω)
    have hi2 : Integrable ((A ∩ {ω | τ ω ≠ ⊤}).indicator
        (fun ω ↦ expNegReal r (τ ω + downCrossingQ (-u) (postShiftQ L τ ω)))) P :=
      integrable_expNegReal_ind (P := P)
        ((measurableSet_lt hτ_m hσ_m).inter (measurableSet_eq_fun hτ_m measurable_const).compl)
        (hτ_m.add ((measurable_downCrossingQ (-u)).comp
          (h.isLevyProcess.measurable_postShiftQ hτ_m))) r
    change ∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator
        (fun ω ↦ expNegReal r (τ ω + downCrossingQ (-u) (postShiftQ L τ ω))) ω ∂P =
      (∫ ω, (A ∩ {ω | τ ω ≠ ⊤}).indicator (fun ω ↦ expNegReal r (τ ω)) ω ∂P) *
        ∫ ω, expNegReal r (downCrossingQ (-u) fun q ↦ L (q : ℝ) ω) ∂P at hsm
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add hi1 hi2, hsm]
    congr 1; congr 1
    · exact integral_congr_ae (ae_of_all _ fun ω ↦ by rw [hA_sub]; exact Set.indicator_apply A _ ω)
    · exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only
        rw [downCrossingQ_eq_firstDownCrossing (f := (L · ω)) (h.isLevyProcess.isCadlag ω) (-u),
          firstDownCrossing_add_const, zero_sub])
  have hdown_x := integral_expNeg_firstDownCrossing_eq h htop hr hx
  have hdown_u := integral_expNeg_firstDownCrossing_eq h htop hr hu.le
  have hup := upper_exit_canonicalScaleFunction h htop hr hx hxu hu
  change ∫ ω, expNegReal r (σ ω) ∂P = _ at hdown_x
  change ∫ ω, (if τ ω < σ ω then expNegReal r (τ ω) else 0) ∂P = _ at hup
  rw [hdown_x, hup, hdown_u] at hsum
  have hcancel : scaleFunctionK r (canonicalScaleFunction P L ψ r) x -
      (r / laplaceRightInverse ψ r) * canonicalScaleFunction P L ψ r x -
      (canonicalScaleFunction P L ψ r x / canonicalScaleFunction P L ψ r u) *
        (scaleFunctionK r (canonicalScaleFunction P L ψ r) u -
          (r / laplaceRightInverse ψ r) * canonicalScaleFunction P L ψ r u) =
      scaleFunctionK r (canonicalScaleFunction P L ψ r) x -
        scaleFunctionK r (canonicalScaleFunction P L ψ r) u /
          canonicalScaleFunction P L ψ r u * canonicalScaleFunction P L ψ r x := by
    field_simp [hWu_pos.ne']; ring
  linarith

end LowerExit

/-! ### Section 5: Unconditional `HasTwoSidedExitFormulas` (`r > 0`) and Witness -/

section UnconditionalTwoSidedExit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

/-- **Unconditional two-sided exit formulas** for `canonicalScaleFunction` (`r > 0`). -/
theorem hasTwoSidedExitFormulas_canonicalScaleFunction (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r : ℝ} (hr : 0 < r) :
    HasTwoSidedExitFormulas P L r (canonicalScaleFunction P L ψ r) :=
  ⟨hr.le, fun _ hu ↦ canonicalScaleFunction_pos_of_pos h htop hr hu,
    (isScaleFunction_canonicalScaleFunction h htop hr).continuousOn,
    fun _ _ hz hzu hu ↦ upper_exit_canonicalScaleFunction h htop hr hz hzu hu,
    fun _ _ hz hzu hu ↦ lower_exit_canonicalScaleFunction h htop hr hz hzu hu⟩

/-- Every `r`-scale function (`r > 0`) satisfies `HasTwoSidedExitFormulas`. -/
theorem hasTwoSidedExitFormulas_of_isScaleFunction (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r : ℝ} (hr : 0 < r) {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ r W) : HasTwoSidedExitFormulas P L r W := by
  rw [eq_canonicalScaleFunction_of_isScaleFunction h htop hr hW]
  exact hasTwoSidedExitFormulas_canonicalScaleFunction h htop hr

/-- Concrete nontrivial witness: on deterministic positive linear drift `L(t) = t * c` (`c > 0`)
on `(Bool, Measure.dirac true)` with Laplace exponent `ψ(u) = u * c`, `canonicalScaleFunction`
satisfies both `IsScaleFunction` and `HasTwoSidedExitFormulas` for every `r > 0`. -/
theorem isScaleFunction_canonicalScaleFunction_linearDrift_witness {c r : ℝ} (hc : 0 < c)
    (hr : 0 < r) :
    IsScaleFunction (fun u ↦ u * c) r
        (canonicalScaleFunction (Measure.dirac true) (fun (t : ℝ) (_ : Bool) ↦ t * c)
          (fun u ↦ u * c) r) ∧
      HasTwoSidedExitFormulas (Measure.dirac true) (fun (t : ℝ) (_ : Bool) ↦ t * c) r
        (canonicalScaleFunction (Measure.dirac true) (fun (t : ℝ) (_ : Bool) ↦ t * c)
          (fun u ↦ u * c) r) := by
  have hL : HasLaplaceExponent (Measure.dirac true) (fun (t : ℝ) (_ : Bool) ↦ t * c)
      (fun u ↦ u * c) := hasLaplaceExponent_linearDrift_witness
  have htop : Tendsto (fun u : ℝ ↦ u * c) atTop atTop := tendsto_id.atTop_mul_const hc
  exact ⟨isScaleFunction_canonicalScaleFunction hL htop hr,
    hasTwoSidedExitFormulas_canonicalScaleFunction hL htop hr⟩

end UnconditionalTwoSidedExit

end ProbabilityTheory
