module

public import PaperLib.Probability.LevyProcess.ScaleFunction
public import PaperLib.Probability.LevyProcess.SpectrallyOneSided

import PaperLib.Probability.LevyProcess.WienerHopf
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-!
# Canonical Scale Functions and Time-Reversal Wiener–Hopf Identity

This module bridges the Wiener–Hopf factorization (`WienerHopf.lean`) and the right inverse
`laplaceRightInverse` (`ScaleFunction.lean`) to construct the canonical $r$-scale function
$W^{(r)}$ unconditionally for any spectrally negative Lévy process whose Laplace exponent diverges
at $+\infty$, prove its monotonicity, strict positivity on $(0, \infty)$, and exact Laplace
transform $(\psi(w) - r)^{-1}$, and establish the time-reversal Wiener–Hopf identity for the joint
law of $(L_{e_r}, I_{e_r})$ at an independent exponential horizon.

## Main declarations

- `ProbabilityTheory.IsLevyProcess.sSup_Icc_nonneg`,
  `ProbabilityTheory.IsLevyProcess.sInf_Icc_nonpos`,
  `ProbabilityTheory.IsLevyProcess.measurable_sSup_uncurry`,
  `ProbabilityTheory.IsLevyProcess.measurable_sInf_uncurry`: sign bounds and joint space-time
  measurability of the running supremum and running infimum.
- `ProbabilityTheory.canonicalScaleFunction`, `ProbabilityTheory.canonicalScaleFunction_def`,
  `ProbabilityTheory.canonicalScaleFunction_of_neg`,
  `ProbabilityTheory.canonicalScaleFunction_nonneg`,
  `ProbabilityTheory.monotoneOn_canonicalScaleFunction`,
  `ProbabilityTheory.canonicalScaleFunction_pos_of_pos`,
  `ProbabilityTheory.integral_exp_mul_canonicalScaleFunction`: unconditional construction,
  monotonicity, strict positivity, and exact Laplace transform of the canonical $r$-scale function.
- `ProbabilityTheory.prob_L_gt_and_sInf_ge_eq_canonicalScaleFunction`: time-reversal Wiener–Hopf
  identity relating the exponential-horizon joint tail of $(L_t, I_t)$ to `canonicalScaleFunction`.
- `ProbabilityTheory.canonicalScaleFunction_linearDrift_witness`: concrete nontrivial witness
  evaluating `canonicalScaleFunction` on deterministic positive linear drift `L(t) = t * c`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Section 1: Running-Extrema Helpers, `canonicalScaleFunction`, and Laplace Transform -/

section CanonicalScaleFunction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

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

/-- The running supremum of a Lévy process on `[0, t]` (`t ≥ 0`) is nonnegative. -/
theorem IsLevyProcess.sSup_Icc_nonneg (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    0 ≤ sSup ((L · ω) '' Icc 0 t) :=
  (h.zero_apply ω).symm.trans_le
    (le_csSup (bdd_image_Icc_of_cadlag (f := (L · ω)) (h.isCadlag ω) ht).1
      ⟨0, ⟨le_rfl, ht⟩, rfl⟩)

/-- The running infimum of a Lévy process on `[0, t]` (`t ≥ 0`) is nonpositive. -/
theorem IsLevyProcess.sInf_Icc_nonpos (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    sInf ((L · ω) '' Icc 0 t) ≤ 0 :=
  (csInf_le (bdd_image_Icc_of_cadlag (f := (L · ω)) (h.isCadlag ω) ht).2
    ⟨0, ⟨le_rfl, ht⟩, rfl⟩).trans_eq (h.zero_apply ω)

open scoped Pointwise in
private lemma sInf_Icc_eq_neg_sSup (f : ℝ → ℝ) (t : ℝ) :
    sInf (f '' Icc 0 t) = -sSup ((fun s ↦ -f s) '' Icc 0 t) := by
  rw [show (fun s ↦ -f s) '' Icc 0 t = -(f '' Icc 0 t) by
    ext y; simp [mem_image, Set.mem_neg, neg_eq_iff_eq_neg], Real.sSup_neg, neg_neg]

/-- Joint space-time measurability of the running supremum `(ω, t) ↦ sup_{s ∈ [0, max t 0]} L_s(ω)`.
-/
theorem IsLevyProcess.measurable_sSup_uncurry (h : IsLevyProcess P L) :
    Measurable (fun p : Ω × ℝ ↦ sSup ((L · p.1) '' Icc 0 (max p.2 0))) := by
  let idx (k : ℕ) (s : ℝ) : ℕ := ⌊(2 : ℝ) ^ k * max s 0⌋₊
  let d (k : ℕ) (s : ℝ) : ℝ := ((idx k s : ℝ) + 1) / (2 : ℝ) ^ k
  refine measurable_of_tendsto_metrizable (f := fun k p ↦ sSup ((L · p.1) '' Icc 0 (d k p.2)))
    (fun k U hU ↦ ?_) (tendsto_pi_nhds.mpr fun ⟨ω, s⟩ ↦ ?_)
  · have hidx : Measurable (idx k) :=
      Nat.measurable_floor.comp (measurable_const.mul (measurable_id.max measurable_const))
    rw [show (fun p : Ω × ℝ ↦ sSup ((L · p.1) '' Icc 0 (d k p.2))) ⁻¹' U =
        ⋃ m : ℕ, ((fun ω ↦ sSup ((L · ω) '' Icc 0 (((m : ℝ) + 1) / (2 : ℝ) ^ k))) ⁻¹' U) ×ˢ
          (idx k ⁻¹' {m}) by
      ext ⟨ω, s⟩; simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun hm ↦ ⟨idx k s, hm, rfl⟩, fun ⟨m, hm, hme⟩ ↦ by simpa [d, ← hme] using hm⟩]
    exact MeasurableSet.iUnion fun m ↦
      (h.measurable_sSup_Icc (by positivity) hU).prod (hidx (measurableSet_singleton m))
  · set t := max s 0; have ht : 0 ≤ t := le_max_right s 0
    have hd_gt (k : ℕ) : t < d k s := by
      rw [lt_div_iff₀ (by positivity), mul_comm]; exact Nat.lt_floor_add_one _
    have hd_le (k : ℕ) : d k s ≤ t + ((2 : ℝ) ^ k)⁻¹ := by
      have hfl : (idx k s : ℝ) / (2 : ℝ) ^ k ≤ t :=
        (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity))
      simpa [d, add_div, one_div] using add_le_add_right hfl (((2 : ℝ) ^ k)⁻¹)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Ici_of_cadlag (f := fun r ↦ L r ω) (h.isCadlag ω) ht)
      (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ); refine ⟨N, fun k hk ↦ ?_⟩
    have hbdd_t := (bdd_image_Icc_of_cadlag (f := (L · ω)) (h.isCadlag ω) ht).1
    have hinv : ((2 : ℝ) ^ k)⁻¹ < δ := by
      rw [inv_lt_comm₀ (by positivity) hδ, ← one_div]
      have h1 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
      linarith [Nat.cast_le (α := ℝ).mpr hk]
    have hle_eps : sSup ((L · ω) '' Icc 0 (d k s)) ≤ sSup ((L · ω) '' Icc 0 t) + ε / 2 :=
      csSup_le ⟨L 0 ω, ⟨0, ⟨le_rfl, ht.trans (hd_gt k).le⟩, rfl⟩⟩ fun _ ⟨u, ⟨hu0, hud⟩, hu⟩ ↦ by
        rw [← hu]; rcases le_total u t with hut | htu
        · exact (le_csSup hbdd_t ⟨u, ⟨hu0, hut⟩, rfl⟩).trans (by linarith)
        · have hd := hc htu (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)]
                                linarith [hd_le k])
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).2, le_csSup hbdd_t ⟨t, ⟨ht, le_rfl⟩, rfl⟩]
    have hmono : sSup ((L · ω) '' Icc 0 t) ≤ sSup ((L · ω) '' Icc 0 (d k s)) :=
      csSup_le_csSup (bdd_image_Icc_of_cadlag (f := (L · ω)) (h.isCadlag ω)
          (ht.trans (hd_gt k).le)).1
        ⟨L 0 ω, ⟨0, ⟨le_rfl, ht⟩, rfl⟩⟩ (image_mono (Icc_subset_Icc_right (hd_gt k).le))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmono)]; linarith

/-- Joint space-time measurability of the running infimum `(ω, t) ↦ inf_{s ∈ [0, max t 0]} L_s(ω)`.
-/
theorem IsLevyProcess.measurable_sInf_uncurry (h : IsLevyProcess P L) :
    Measurable (fun p : Ω × ℝ ↦ sInf ((L · p.1) '' Icc 0 (max p.2 0))) := by
  convert ((isLevyProcess_neg h).measurable_sSup_uncurry).neg using 1
  exact funext fun p ↦ sInf_Icc_eq_neg_sSup (L · p.1) (max p.2 0)

private lemma integrableOn_exp_neg_const {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t)) (Ioi 0) volume :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q

private lemma integral_exp_neg_const {q : ℝ} (hq : 0 < q) :
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) = 1 := by
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hq) 0]
  simp only [mul_zero, Real.exp_zero]; field_simp [hq.ne']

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
  let F : Ω × ℝ → ℝ := fun p ↦
    if -x ≤ sInf ((L · p.1) '' Icc 0 (max p.2 0)) then
      Real.exp (Φ * sInf ((L · p.1) '' Icc 0 (max p.2 0))) else 0
  have hFm : Measurable F := Measurable.ite
    (measurableSet_le measurable_const h.measurable_sInf_uncurry)
    (Real.continuous_exp.measurable.comp (measurable_const.mul h.measurable_sInf_uncurry))
    measurable_const
  have hprod : Integrable (fun p : Ω × ℝ ↦ r * Real.exp (-r * p.2) * F p)
      (P.prod (volume.restrict (Ioi 0))) :=
    ((integrable_const (μ := P) (1 : ℝ)).mul_prod (integrableOn_exp_neg_const hr)).mono'
      (((by fun_prop : Measurable fun p : Ω × ℝ ↦ r * Real.exp (-r * p.2)).mul
        hFm).aestronglyMeasurable) (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (by dsimp [F]; split_ifs <;> positivity)), one_mul]
        refine mul_le_of_le_one_right (by positivity) ?_
        dsimp [F]; split_ifs
        · exact Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos hΦ (h.sInf_Icc_nonpos (le_max_right p.2 0) p.1))
        · exact zero_le_one)
  exact IntegrableOn.congr_fun hprod.integral_prod_right
    (fun t ht ↦ by simp only [integral_const_mul, F, max_eq_left ht.out.le]) measurableSet_Ioi

/-- **Canonical $r$-scale function** ($r > 0$) constructed directly from the running infimum of
`L` at an independent `Exp(r)` horizon:
$$W^{(r)}(x) = \mathbf{1}_{[0,\infty)}(x)\, \frac{\Phi(r)}{r}\, e^{\Phi(r) x}\,
  \mathbb{E}\bigl[\mathbf{1}_{\{I_{e_r} \ge -x\}}\, e^{\Phi(r) I_{e_r}}\bigr].$$ -/
def canonicalScaleFunction (P : Measure Ω) (L : ℝ → Ω → ℝ) (ψ : ℝ → ℝ) (r x : ℝ) : ℝ :=
  if x < 0 then 0 else
    (laplaceRightInverse ψ r / r) * Real.exp (laplaceRightInverse ψ r * x) *
      ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
        ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t) then
          Real.exp (laplaceRightInverse ψ r * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P

/-- Unfolding identity for `ProbabilityTheory.canonicalScaleFunction`. -/
theorem canonicalScaleFunction_def (P : Measure Ω) (L : ℝ → Ω → ℝ) (ψ : ℝ → ℝ) (r x : ℝ) :
    canonicalScaleFunction P L ψ r x =
      if x < 0 then 0 else
        (laplaceRightInverse ψ r / r) * Real.exp (laplaceRightInverse ψ r * x) *
          ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
            ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t) then
              Real.exp (laplaceRightInverse ψ r * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P :=
  rfl

/-- `canonicalScaleFunction` vanishes on `(-∞, 0)`. -/
@[simp, grind =]
theorem canonicalScaleFunction_of_neg (P : Measure Ω) (L : ℝ → Ω → ℝ) (ψ : ℝ → ℝ) (r : ℝ)
    {x : ℝ} (hx : x < 0) : canonicalScaleFunction P L ψ r x = 0 := by
  simp [canonicalScaleFunction_def, hx]

/-- `canonicalScaleFunction` is pointwise nonnegative for `r > 0`. -/
theorem canonicalScaleFunction_nonneg (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 ≤ canonicalScaleFunction P L ψ r x := by
  rw [canonicalScaleFunction_def]
  split_ifs with hx
  · exact le_rfl
  · have hΦ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hr
    refine mul_nonneg (mul_nonneg (div_nonneg hΦ.le hr.le) (Real.exp_nonneg _))
      (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ by split_ifs <;> positivity))

/-- `canonicalScaleFunction` is monotone on `[0, ∞)` for `r > 0`. -/
theorem monotoneOn_canonicalScaleFunction (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r : ℝ} (hr : 0 < r) :
    MonotoneOn (canonicalScaleFunction P L ψ r) (Ici 0) := by
  have hΦ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hr
  intro x hx y hy hxy
  rw [canonicalScaleFunction_def, canonicalScaleFunction_def,
    ite_eq_right (not_lt.mpr hx), ite_eq_right (not_lt.mpr hy)]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (div_nonneg hΦ.le hr.le))
    (setIntegral_mono_on (integrableOn_scaleOuter h.isLevyProcess hr hΦ.le)
      (integrableOn_scaleOuter h.isLevyProcess hr hΦ.le) measurableSet_Ioi fun t ht ↦
      mul_le_mul_of_nonneg_left (integral_mono
        (integrable_scaleInner h.isLevyProcess hΦ.le ht.out.le)
        (integrable_scaleInner h.isLevyProcess hΦ.le ht.out.le) fun ω ↦ by
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact absurd (by linarith) h2
          · exact Real.exp_nonneg _
          · exact le_rfl) (by positivity))
    (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by split_ifs <;> positivity))
    (mul_nonneg (div_nonneg hΦ.le hr.le) (Real.exp_nonneg _))

/-- `canonicalScaleFunction` is strictly positive on `(0, ∞)` for `r > 0`. -/
theorem canonicalScaleFunction_pos_of_pos (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    0 < canonicalScaleFunction P L ψ r x := by
  have hP := h.isProbabilityMeasure
  have hΦ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hr
  set Φ := laplaceRightInverse ψ r
  rw [canonicalScaleFunction_def, ite_eq_right (not_lt.mpr hx.le)]
  refine mul_pos (mul_pos (div_pos hΦ hr) (Real.exp_pos _)) ?_
  let f (t : ℝ) : ℝ := ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t) then
    Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P
  have hf_lim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂P := by simp
    rw [h1]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (eventually_nhdsWithin_of_forall fun t ht ↦
        (integrable_scaleInner h.isLevyProcess hΦ.le ht.out.le).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun t ht ↦ ae_of_all _ fun ω ↦ by
        split_ifs
        · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos hΦ.le (h.isLevyProcess.sInf_Icc_nonpos ht.out.le ω))
        · simp)
      (integrable_const 1) (ae_of_all _ fun ω ↦ ?_)
    have hinf_lim : Tendsto (fun t ↦ sInf ((L · ω) '' Icc 0 t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
        (continuousWithinAt_Ici_of_cadlag (f := fun s ↦ L s ω) (h.isLevyProcess.isCadlag ω) le_rfl)
        (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun t ht htd ↦ ?_⟩
      have hge : -(ε / 2) ≤ sInf ((L · ω) '' Icc 0 t) :=
        le_csInf ⟨L 0 ω, ⟨0, ⟨le_rfl, ht.out.le⟩, rfl⟩⟩ fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ by
          have hd := hc hs.1 (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
            rw [Real.dist_eq, sub_zero, abs_of_pos ht.out] at htd
            exact hs.2.trans_lt htd)
          rw [Real.dist_eq, h.isLevyProcess.zero_apply ω, sub_zero] at hd
          linarith [(abs_lt.mp hd).1]
      rw [Real.dist_eq, sub_zero, abs_of_nonpos (h.isLevyProcess.sInf_Icc_nonpos ht.out.le ω)]
      linarith
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), -x ≤ sInf ((L · ω) '' Icc 0 t) :=
      (hinf_lim.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hx))).mono fun _ ht ↦ le_of_lt ht
    have hexp :
        Tendsto (fun t ↦ Real.exp (Φ * sInf ((L · ω) '' Icc 0 t))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuous_exp.tendsto 0).comp (by simpa using hinf_lim.const_mul Φ)
    exact hexp.congr' (hev.mono fun t ht ↦ by simp [ht])
  obtain ⟨δ, hδ, hge⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf_lim (1 / 2) (by norm_num)
  have hsub : Ioo (0 : ℝ) δ ⊆ Ioi 0 := fun _ ht ↦ ht.1
  have hlow : (1 / 2 : ℝ) * ∫ t in Ioo (0 : ℝ) δ, r * Real.exp (-r * t) ≤
      ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) * f t := by
    calc (1 / 2 : ℝ) * ∫ t in Ioo (0 : ℝ) δ, r * Real.exp (-r * t)
        = ∫ t in Ioo (0 : ℝ) δ, r * Real.exp (-r * t) * (1 / 2) := by
          rw [integral_mul_const, mul_comm]
      _ ≤ ∫ t in Ioo (0 : ℝ) δ, r * Real.exp (-r * t) * f t := by
          refine setIntegral_mono_on ((integrableOn_exp_neg_const hr).mono_set hsub |>.mul_const _)
            ((integrableOn_scaleOuter h.isLevyProcess hr hΦ.le).mono_set hsub) measurableSet_Ioo
            fun t ht ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hd := hge ht.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2)
          rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
      _ ≤ ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) * f t :=
          setIntegral_mono_set (integrableOn_scaleOuter h.isLevyProcess hr hΦ.le)
            (ae_of_all _ fun t ↦ mul_nonneg (by positivity)
              (integral_nonneg fun _ ↦ by split_ifs <;> positivity))
            (Eventually.of_forall hsub)
  refine lt_of_lt_of_le (mul_pos (by norm_num) ?_) hlow
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ -Real.exp (-r * s))
      (fun t _ ↦ (((hasDerivAt_id t).const_mul (-r)).exp.neg).congr_deriv (by dsimp [id]; ring))
      ((by fun_prop : Continuous fun t : ℝ ↦ r * Real.exp (-r * t)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero, sub_neg_eq_add]
  linarith [Real.exp_lt_one_iff.mpr (show -r * δ < 0 by nlinarith)]

/-- **Exact Laplace transform of `canonicalScaleFunction`**: for `r > 0` and `w > Φ(r)`,
`y ↦ exp (-w * y) * canonicalScaleFunction P L ψ r y` is integrable on `(0, ∞)` with integral
`(ψ w - r)⁻¹`. -/
theorem integral_exp_mul_canonicalScaleFunction (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r w : ℝ} (hr : 0 < r) (hw : laplaceRightInverse ψ r < w) :
    IntegrableOn (fun y ↦ Real.exp (-w * y) * canonicalScaleFunction P L ψ r y) (Ioi 0) volume ∧
      ∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * canonicalScaleFunction P L ψ r y = (ψ w - r)⁻¹ := by
  have hP := h.isProbabilityMeasure
  set Φ := laplaceRightInverse ψ r
  have hΦ_pos : 0 < Φ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hr
  have hw_pos : 0 < w := hΦ_pos.trans hw
  have hψ_gt : r < ψ w := psi_gt_of_gt_laplaceRightInverse h.psi_zero htop hr.le hw
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μ : Measure (ℝ × Ω) := μt.prod P
  let I (p : ℝ × Ω) : ℝ := sInf ((L · p.2) '' Icc 0 (max p.1 0))
  have hI_m : Measurable I := h.isLevyProcess.measurable_sInf_uncurry.comp measurable_swap
  let G (y : ℝ) (p : ℝ × Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (Φ * Real.exp (-r * p.1) * Real.exp (Φ * I p) *
      (if -y ≤ I p then Real.exp (-(w - Φ) * y) else 0))
  have hG_m : Measurable (Function.uncurry G) := ENNReal.measurable_ofReal.comp <|
    (((by fun_prop : Measurable fun q : ℝ × ℝ × Ω ↦ Φ * Real.exp (-r * q.2.1)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul (hI_m.comp measurable_snd)))).mul
      (Measurable.ite (measurableSet_le measurable_fst.neg (hI_m.comp measurable_snd))
        (by fun_prop : Measurable fun q : ℝ × ℝ × Ω ↦ Real.exp (-(w - Φ) * q.1)) measurable_const))
  have hG_swap :
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ p, G y p ∂μ = ∫⁻ p, (∫⁻ y in Ioi (0 : ℝ), G y p) ∂μ :=
    lintegral_lintegral_swap hG_m.aemeasurable
  have hlhs (y : ℝ) (hy : 0 < y) :
      ∫⁻ p, G y p ∂μ = ENNReal.ofReal (Real.exp (-w * y) * canonicalScaleFunction P L ψ r y) := by
    have hprod_int : Integrable (fun p : ℝ × Ω ↦
        r * Real.exp (-r * p.1) * (if -y ≤ I p then Real.exp (Φ * I p) else 0)) μ :=
      ((integrableOn_exp_neg_const hr).mul_prod (integrable_const (1 : ℝ))).mono'
        (((by fun_prop : Measurable fun p : ℝ × Ω ↦ r * Real.exp (-r * p.1)).mul
          (Measurable.ite (measurableSet_le measurable_const hI_m)
            (Real.continuous_exp.measurable.comp (measurable_const.mul hI_m))
            measurable_const)).aestronglyMeasurable) (ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
            (by split_ifs <;> positivity)), mul_one]
          refine mul_le_of_le_one_right (by positivity) ?_
          split_ifs
          · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hΦ_pos.le
              (h.isLevyProcess.sInf_Icc_nonpos (le_max_right p.1 0) p.2))
          · exact zero_le_one)
    have hpt : ∀ p : ℝ × Ω, G y p = ENNReal.ofReal ((Φ / r) * Real.exp (-(w - Φ) * y) *
        (r * Real.exp (-r * p.1) * (if -y ≤ I p then Real.exp (Φ * I p) else 0))) := fun p ↦ by
      dsimp only [G]; congr 1; split_ifs <;> [field_simp [hr.ne']; simp]
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal (hprod_int.const_mul _)
      (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (by split_ifs <;> positivity))), integral_const_mul, integral_prod _ hprod_int]
    congr 1
    rw [canonicalScaleFunction_def, ite_eq_right (not_lt.mpr hy.le),
      show Real.exp (-w * y) * ((Φ / r) * Real.exp (Φ * y) *
          ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
            ∫ ω, (if -y ≤ sInf ((L · ω) '' Icc 0 t) then
              Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) =
        (Φ / r) * Real.exp (-(w - Φ) * y) *
          ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
            ∫ ω, (if -y ≤ sInf ((L · ω) '' Icc 0 t) then
              Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P by
        rw [show Real.exp (-(w - Φ) * y) = Real.exp (-w * y) * Real.exp (Φ * y) by
          rw [← Real.exp_add]; congr 1; ring]; ring]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp only [I, max_eq_left ht.out.le, integral_const_mul]
  have hrhs_y (p : ℝ × Ω) :
      ∫⁻ y in Ioi (0 : ℝ), G y p =
        ENNReal.ofReal ((Φ / (r * (w - Φ))) * (r * Real.exp (-r * p.1) * Real.exp (w * I p))) := by
    have hIp : I p ≤ 0 := h.isLevyProcess.sInf_Icc_nonpos (le_max_right p.1 0) p.2
    have hsub : -(w - Φ) < 0 := by linarith
    have hint : IntegrableOn (fun y : ℝ ↦ if -y ≤ I p then Real.exp (-(w - Φ) * y) else 0)
        (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi hsub 0).mono'
        (Measurable.ite (measurableSet_le measurable_id.neg measurable_const)
          (by fun_prop) measurable_const).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by split_ifs <;> simp [Real.exp_nonneg])
    have hcalc : ∫ y in Ioi (0 : ℝ), (if -y ≤ I p then Real.exp (-(w - Φ) * y) else 0) =
        Real.exp ((w - Φ) * I p) / (w - Φ) := by
      rw [show (fun y : ℝ ↦ if -y ≤ I p then Real.exp (-(w - Φ) * y) else 0) =
            (Ici (-I p)).indicator (fun y ↦ Real.exp (-(w - Φ) * y)) by
          ext y; simp [Set.indicator_apply, neg_le],
        setIntegral_indicator measurableSet_Ici,
        show Ioi (0 : ℝ) ∩ Ici (-I p) = Ioi (-I p) ∪ ({-I p} ∩ Ioi (0 : ℝ)) by
          ext y; simp only [mem_inter_iff, mem_Ici, mem_Ioi, mem_union, mem_singleton_iff]
          constructor
          · rintro ⟨h2, h1⟩; rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact Or.inr ⟨rfl, h2⟩
            · exact Or.inl hlt
          · rintro (hlt | ⟨rfl, h2⟩)
            · exact ⟨(neg_nonneg.mpr hIp).trans_lt hlt, hlt.le⟩
            · exact ⟨h2, le_rfl⟩,
        setIntegral_congr_set (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr
          (measure_mono_null inter_subset_left Real.volume_singleton))),
        integral_exp_mul_Ioi hsub (-I p),
        show -(w - Φ) * -I p = (w - Φ) * I p by ring, neg_div_neg_eq]
    have hG_eq : ∀ y, G y p = ENNReal.ofReal (Φ * Real.exp (-r * p.1) * Real.exp (Φ * I p) *
        (if -y ≤ I p then Real.exp (-(w - Φ) * y) else 0)) := fun _ ↦ rfl
    simp_rw [hG_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (by split_ifs <;> positivity)),
      integral_const_mul, hcalc]
    congr 1
    rw [show Real.exp (w * I p) = Real.exp (Φ * I p) * Real.exp ((w - Φ) * I p) by
      rw [← Real.exp_add]; congr 1; ring]
    field_simp [hr.ne', (sub_pos.mpr hw).ne']
  have hprod_w : Integrable (fun p : ℝ × Ω ↦ r * Real.exp (-r * p.1) * Real.exp (w * I p)) μ :=
    ((integrableOn_exp_neg_const hr).mul_prod (integrable_const (1 : ℝ))).mono'
      (((by fun_prop : Measurable fun p : ℝ × Ω ↦ r * Real.exp (-r * p.1)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hI_m))).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity), mul_one]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hw_pos.le
            (h.isLevyProcess.sInf_Icc_nonpos (le_max_right p.1 0) p.2))))
  have hlintegral_eq :
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-w * y) * canonicalScaleFunction P L ψ r y) =
        ENNReal.ofReal (ψ w - r)⁻¹ := by
    rw [← setLIntegral_congr_fun measurableSet_Ioi hlhs, hG_swap]
    simp_rw [hrhs_y]
    rw [← ofReal_integral_eq_lintegral_ofReal (hprod_w.const_mul _)
        (ae_of_all _ fun _ ↦ by positivity),
      integral_const_mul, integral_prod _ hprod_w]
    have hwh := h.laplace_sInf_exp_eq htop hr hw_pos hw.ne'
    have heq_wh : ∫ t in Ioi (0 : ℝ), ∫ ω, r * Real.exp (-r * t) * Real.exp (w * I (t, ω)) ∂P =
        (r / Φ) * ((w - Φ) / (ψ w - r)) := by
      rw [← hwh]; exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        simp only [I, max_eq_left ht.out.le, integral_const_mul]
    rw [heq_wh]; congr 1
    field_simp [hr.ne', hΦ_pos.ne', (sub_pos.mpr hw).ne', (sub_pos.mpr hψ_gt).ne']
  have hm_W : AEStronglyMeasurable (fun y ↦ Real.exp (-w * y) * canonicalScaleFunction P L ψ r y)
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hmono : Monotone (canonicalScaleFunction P L ψ r) := fun x y hxy ↦ by
      rcases lt_or_ge x 0 with hx | hx
      · rw [canonicalScaleFunction_of_neg _ _ _ _ hx]
        exact canonicalScaleFunction_nonneg h htop hr y
      · exact monotoneOn_canonicalScaleFunction h htop hr hx (hx.trans hxy) hxy
    exact ((by fun_prop : Measurable fun y : ℝ ↦ Real.exp (-w * y)).mul
      hmono.measurable).aestronglyMeasurable
  have hint_W : IntegrableOn (fun y ↦ Real.exp (-w * y) * canonicalScaleFunction P L ψ r y)
      (Ioi 0) volume := ⟨hm_W, by
    rw [HasFiniteIntegral]
    calc ∫⁻ y in Ioi (0 : ℝ), ‖Real.exp (-w * y) * canonicalScaleFunction P L ψ r y‖ₑ
        = ∫⁻ y in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-w * y) * canonicalScaleFunction P L ψ r y) :=
          lintegral_congr fun y ↦ Real.eNorm_eq_ofReal
            (mul_nonneg (Real.exp_nonneg _) (canonicalScaleFunction_nonneg h htop hr y))
      _ = ENNReal.ofReal (ψ w - r)⁻¹ := hlintegral_eq
      _ < ⊤ := ENNReal.ofReal_lt_top⟩
  refine ⟨hint_W, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint_W
    (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_nonneg _) (canonicalScaleFunction_nonneg h htop hr y))
  rw [hlintegral_eq] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun y _ ↦
    mul_nonneg (Real.exp_nonneg _) (canonicalScaleFunction_nonneg h htop hr y))
    (inv_nonneg.mpr (sub_pos.mpr hψ_gt).le)).mp hof

end CanonicalScaleFunction

/-! ### Section 2: Time-Reversal Wiener–Hopf Independence and Upper Exit Formula -/

section TimeReversalAndUpperExit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

private lemma fin_sum_sub_telescope' {N : ℕ} (a : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
      (a i.succ - a i.castSucc)) = a k - a 0 := by
  induction k using Fin.inductionOn with
  | zero => simp
  | succ k ih =>
    have hfilt : Finset.univ.filter (fun i : Fin N ↦ i.val < k.succ.val) =
        insert k (Finset.univ.filter (fun i : Fin N ↦ i.val < k.val)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.ext_iff]; omega
    simp only [Fin.val_castSucc] at ih
    rw [hfilt, Finset.sum_insert (by simp), ih]; ring

private lemma tendsto_dyadicSup_of_cadlag {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ)))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ ↦ Finset.univ.sup' Finset.univ_nonempty
        fun k : Fin (2 ^ m + 1) ↦ f ((k.val : ℝ) / (2 ^ m : ℝ) * t)) atTop
      (𝓝 (sSup (f '' Icc 0 t))) := by
  let g (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ := (k.val : ℝ) / (2 ^ m : ℝ) * t
  have hg_mem (m : ℕ) (k : Fin (2 ^ m + 1)) : g m k ∈ Icc 0 t := by
    refine ⟨by positivity, ?_⟩
    have h1 : (k.val : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have h2 : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    dsimp [g]; rw [div_mul_eq_mul_div, div_le_iff₀ h2]; nlinarith
  have hle (m : ℕ) : Finset.univ.sup' Finset.univ_nonempty (fun k ↦ f (g m k)) ≤
      sSup (f '' Icc 0 t) := Finset.sup'_le _ _ fun k _ ↦
    le_csSup (bdd_image_Icc_of_cadlag hf ht.le).1 ⟨g m k, hg_mem m k, rfl⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨s, ⟨hs0, hst⟩, rfl⟩, hfs⟩ := exists_lt_of_lt_csSup
    (⟨f 0, ⟨0, ⟨le_rfl, ht.le⟩, rfl⟩⟩ : (f '' Icc 0 t).Nonempty) (sub_lt_self _ (half_pos hε))
  rcases eq_or_lt_of_le hst with rfl | hslt
  · refine ⟨0, fun m _ ↦ ?_⟩
    have hge : f s ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ f (g m k)) := by
      have hlast : g m ⟨2 ^ m, Nat.lt_succ_self _⟩ = s := by simp [g]
      exact hlast ▸ Finset.le_sup' (fun k ↦ f (g m k)) (Finset.mem_univ _)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle m))]; linarith
  · obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Ici_of_cadlag hf hs0) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (t / min δ (t - s))
    refine ⟨N, fun m hm ↦ ?_⟩
    have hstep : t / (2 ^ m : ℝ) < min δ (t - s) := by
      rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' (lt_min hδ (sub_pos.mpr hslt))]
      have h1 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
      exact_mod_cast (by linarith [Nat.cast_le (α := ℝ).mpr hm] : t / min δ (t - s) < (2 : ℝ) ^ m)
    let k0 : ℕ := ⌊s * (2 ^ m : ℝ) / t⌋₊ + 1
    have h2m : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hs_lt : s < (k0 : ℝ) / (2 ^ m : ℝ) * t := by
      dsimp [k0]; push_cast
      have h1 := Nat.lt_floor_add_one (s * (2 ^ m : ℝ) / t)
      have h2 := mul_lt_mul_of_pos_right h1 (div_pos ht h2m)
      rw [div_mul_div_comm, mul_comm (s * _), mul_div_mul_comm, div_self ht.ne',
        mul_div_cancel_right₀ _ h2m.ne', one_mul] at h2
      simpa [div_mul_eq_mul_div, mul_div_assoc] using h2
    have hk_le_s : (k0 : ℝ) / (2 ^ m : ℝ) * t ≤ s + t / (2 ^ m : ℝ) := by
      dsimp [k0]; push_cast; rw [add_div, add_mul, one_div_mul_eq_div]
      have h1 := mul_le_mul_of_nonneg_right
        (Nat.floor_le (by positivity : 0 ≤ s * (2 ^ m : ℝ) / t)) (div_nonneg ht.le h2m.le)
      rw [div_mul_div_comm, mul_comm (s * _), mul_div_mul_comm, div_self ht.ne',
        mul_div_cancel_right₀ _ h2m.ne', one_mul] at h1
      simpa [div_mul_eq_mul_div, mul_div_assoc] using add_le_add_right h1 (t / (2 ^ m : ℝ))
    have hk0_le : k0 ≤ 2 ^ m := by
      have : (k0 : ℝ) / (2 ^ m : ℝ) * t ≤ t :=
        hk_le_s.trans (by linarith [min_le_right δ (t - s)])
      have h2 : (k0 : ℝ) ≤ (2 ^ m : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h2m] at this; nlinarith
      exact_mod_cast h2
    have hdist : dist (f (g m ⟨k0, Nat.lt_succ_of_le hk0_le⟩)) (f s) < ε / 2 := hc hs_lt.le (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_lt.le)]
      exact (sub_le_iff_le_add'.mpr hk_le_s).trans_lt (hstep.trans_le (min_le_left _ _)))
    rw [Real.dist_eq] at hdist
    have hge := Finset.le_sup' (fun k ↦ f (g m k)) (Finset.mem_univ ⟨k0, Nat.lt_succ_of_le hk0_le⟩)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle m))]; linarith [(abs_lt.mp hdist).1]

private lemma integral_timeReversal_joint (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ ω, f (L t ω - sInf ((L · ω) '' Icc 0 t)) * g (sInf ((L · ω) '' Icc 0 t)) ∂P =
      ∫ ω, f (sSup ((L · ω) '' Icc 0 t)) * g (L t ω - sSup ((L · ω) '' Icc 0 t)) ∂P := by
  have hP := h.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [h.zero_apply ω])
  obtain ⟨Cf, hCf⟩ := hfb; obtain ⟨Cg, hCg⟩ := hgb
  let grid (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ := (k.val : ℝ) / (2 ^ m : ℝ) * t
  let M_m (m : ℕ) (ω : Ω) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ L (grid m k) ω
  let I_m (m : ℕ) (ω : Ω) : ℝ := -Finset.univ.sup' Finset.univ_nonempty fun k ↦ -L (grid m k) ω
  have hstep (m : ℕ) :
      ∫ ω, f (L t ω - I_m m ω) * g (I_m m ω) ∂P = ∫ ω, f (M_m m ω) * g (L t ω - M_m m ω) ∂P := by
    let N := 2 ^ m; let τ : Fin (N + 1) → ℝ≥0 := fun k ↦ ⟨grid m k, by positivity⟩
    have hτ : Monotone τ := fun i j hij ↦ by
      change grid m i ≤ grid m j; have : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
      dsimp only [grid]; gcongr
    let Δ (ω : Ω) (i : Fin N) : ℝ := L (grid m i.succ) ω - L (grid m i.castSucc) ω
    have hind := h.hasIndepIncrements N τ hτ
    have hlaw (i : Fin N) : HasLaw (fun ω ↦ Δ ω i) (P.map (L (t / (N : ℝ)))) P := by
      have hid := h.identDistrib_sub (by positivity) (hτ (Fin.castSucc_le_succ i))
      rw [show grid m i.succ - grid m i.castSucc = t / (N : ℝ) by
        simp only [grid, N, Fin.val_succ, Fin.val_castSucc]; push_cast; field_simp; ring] at hid
      exact ⟨hid.aemeasurable_fst, hid.map_eq⟩
    have hΔid : IdentDistrib (fun ω i ↦ Δ ω (Fin.rev i)) Δ P P :=
      ((hind.precomp Fin.rev_injective).hasLaw_pi fun i ↦ hlaw (Fin.rev i)).identDistrib
        (hind.hasLaw_pi hlaw)
    let S (v : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val), v i
    let Φ (v : Fin N → ℝ) : ℝ :=
      let Mv := Finset.univ.sup' Finset.univ_nonempty (S v)
      f Mv * g (S v ⟨N, Nat.lt_succ_self N⟩ - Mv)
    have hSm (k : Fin (N + 1)) : Measurable (fun v : Fin N → ℝ ↦ S v k) :=
      Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
    have hMvm : Measurable (fun v : Fin N → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (S v)) := by
      convert Finset.measurable_sup' Finset.univ_nonempty (f := fun k v ↦ S v k)
        (fun k _ ↦ hSm k) using 1; ext v; simp
    have hΦm : Measurable Φ :=
      (hf.measurable.comp hMvm).mul (hg.measurable.comp ((hSm _).sub hMvm))
    have hΦΔ (ω : Ω) : Φ (Δ ω) = f (M_m m ω) * g (L t ω - M_m m ω) := by
      have hS_eq (k : Fin (N + 1)) : S (Δ ω) k = L (grid m k) ω := by
        simpa [S, Δ, grid, h.zero_apply ω] using fin_sum_sub_telescope' (fun j ↦ L (grid m j) ω) k
      have hSN : S (Δ ω) ⟨N, Nat.lt_succ_self N⟩ = L t ω := by
        rw [hS_eq]; simp [grid, N]
      have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (S (Δ ω)) = M_m m ω :=
        Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ hS_eq k
      simp only [Φ, hSN, hsup_eq]
    have hΦrev (ω : Ω) : Φ (fun i ↦ Δ ω (Fin.rev i)) = f (L t ω - I_m m ω) * g (I_m m ω) := by
      let a (j : Fin (N + 1)) : ℝ := -L (grid m (Fin.rev j)) ω
      have hsum (k : Fin (N + 1)) :
          S (fun i ↦ Δ ω (Fin.rev i)) k = L t ω - L (grid m (Fin.rev k)) ω := by
        have hinc (i : Fin N) : Δ ω (Fin.rev i) = a i.succ - a i.castSucc := by
          have h1 : Fin.rev i.succ = (Fin.rev i).castSucc := by ext; simp [Fin.val_rev]
          have h2 : Fin.rev i.castSucc = (Fin.rev i).succ := by ext; simp [Fin.val_rev]; omega
          simp only [Δ, a, h1, h2]; ring
        dsimp only [S]; simp_rw [hinc]; rw [fin_sum_sub_telescope' a k]
        simp [a, grid, N]; ring
      have hmax : Finset.univ.sup' Finset.univ_nonempty (S (fun i ↦ Δ ω (Fin.rev i))) =
          L t ω - I_m m ω := by
        refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
        · rw [hsum k, show L t ω - I_m m ω = L t ω + Finset.univ.sup' Finset.univ_nonempty
              (fun j ↦ -L (grid m j) ω) by simp [I_m, sub_neg_eq_add]]
          linarith [Finset.le_sup' (fun j ↦ -L (grid m j) ω) (Finset.mem_univ (Fin.rev k))]
        · rw [show L t ω - I_m m ω = L t ω + Finset.univ.sup' Finset.univ_nonempty
              (fun j ↦ -L (grid m j) ω) by simp [I_m, sub_neg_eq_add], ← le_sub_iff_add_le']
          refine Finset.sup'_le _ _ fun k _ ↦ ?_
          have hk := hsum (Fin.rev k); rw [Fin.rev_rev] at hk
          linarith [Finset.le_sup' (S (fun i ↦ Δ ω (Fin.rev i))) (Finset.mem_univ (Fin.rev k))]
      have hSN : S (fun i ↦ Δ ω (Fin.rev i)) ⟨N, Nat.lt_succ_self N⟩ = L t ω := by
        rw [hsum]; simp [grid, N, h.zero_apply ω]
      simp only [Φ, hmax, hSN, sub_sub_cancel]
    have heq := (hΔid.comp hΦm).integral_eq
    simp only [Function.comp_def, hΦrev, hΦΔ] at heq; exact heq
  have hMm_m (m : ℕ) : Measurable (M_m m) := by
    convert Finset.measurable_sup' Finset.univ_nonempty (f := fun k ω ↦ L (grid m k) ω)
      (fun k _ ↦ h.measurable_eval (by positivity)) using 1; ext ω; simp [M_m]
  have hIm_m (m : ℕ) : Measurable (I_m m) := by
    refine (?_ : Measurable fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      fun k ↦ -L (grid m k) ω).neg
    convert Finset.measurable_sup' Finset.univ_nonempty (f := fun k ω ↦ -L (grid m k) ω)
      (fun k _ ↦ (h.measurable_eval (by positivity)).neg) using 1; ext ω; simp
  have hbd (x y : ℝ) : ‖f x * g y‖ ≤ Cf * Cg := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCf x) (hCg y) (abs_nonneg _) ((abs_nonneg _).trans (hCf 0))
  have hlim_L : Tendsto (fun m ↦ ∫ ω, f (L t ω - I_m m ω) * g (I_m m ω) ∂P) atTop
      (𝓝 (∫ ω, f (L t ω - sInf ((L · ω) '' Icc 0 t)) * g (sInf ((L · ω) '' Icc 0 t)) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Cf * Cg)
      (fun m ↦ ((hf.measurable.comp ((h.measurable_eval hpos.le).sub (hIm_m m))).mul
        (hg.measurable.comp (hIm_m m))).aestronglyMeasurable) (integrable_const _)
      (fun _ ↦ ae_of_all _ fun _ ↦ hbd _ _) (ae_of_all _ fun ω ↦ by
        have hI : Tendsto (fun m ↦ I_m m ω) atTop (𝓝 (sInf ((L · ω) '' Icc 0 t))) := by
          rw [sInf_Icc_eq_neg_sSup]
          exact (tendsto_dyadicSup_of_cadlag ((h.isCadlag ω).continuous_comp continuous_neg)
            hpos).neg
        exact (hf.continuousAt.tendsto.comp (tendsto_const_nhds.sub hI)).mul
          (hg.continuousAt.tendsto.comp hI))
  have hlim_R : Tendsto (fun m ↦ ∫ ω, f (M_m m ω) * g (L t ω - M_m m ω) ∂P) atTop
      (𝓝 (∫ ω, f (sSup ((L · ω) '' Icc 0 t)) * g (L t ω - sSup ((L · ω) '' Icc 0 t)) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Cf * Cg)
      (fun m ↦ ((hf.measurable.comp (hMm_m m)).mul
        (hg.measurable.comp ((h.measurable_eval hpos.le).sub (hMm_m m)))).aestronglyMeasurable)
      (integrable_const _) (fun _ ↦ ae_of_all _ fun _ ↦ hbd _ _) (ae_of_all _ fun ω ↦ by
        have hM := tendsto_dyadicSup_of_cadlag (f := (L · ω)) (h.isCadlag ω) hpos
        exact (hf.continuousAt.tendsto.comp hM).mul
          (hg.continuousAt.tendsto.comp (tendsto_const_nhds.sub hM)))
  exact tendsto_nhds_unique hlim_L (hlim_R.congr fun m ↦ (hstep m).symm)

private lemma measure_prod_eq_of_integral_bcf {ν : Measure (ℝ × ℝ)} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hfac : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g →
      (∃ C, ∀ x, |f x| ≤ C) → (∃ C, ∀ x, |g x| ≤ C) →
      ∫ p, f p.1 * g p.2 ∂ν = (∫ x, f x ∂μ₁) * (∫ y, g y ∂μ₂)) :
    μ₁.prod μ₂ = ν := by
  let C : Set (Set ℝ) := Set.range Iic
  have hgen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace ℝ) :=
    (borel_eq_generateFrom_Iic (α := ℝ)).symm.trans BorelSpace.measurable_eq.symm
  have hpi : IsPiSystem C := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨min a b, Iic_inter_Iic.symm⟩
  have hspan (μ : Measure ℝ) [IsProbabilityMeasure μ] : μ.FiniteSpanningSetsIn C :=
    ⟨fun n ↦ Iic (n : ℝ), fun n ↦ ⟨(n : ℝ), rfl⟩, fun _ ↦ measure_lt_top _ _, by
      ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge x; exact ⟨n, hn⟩⟩
  refine Measure.prod_eq_generateFrom hgen hgen hpi hpi (hspan μ₁) (hspan μ₂) ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  let ramp (c : ℝ) (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (1 - ((n : ℝ) + 1) * (x - c)))
  have hr_cont (c : ℝ) (n : ℕ) : Continuous (ramp c n) := by dsimp [ramp]; fun_prop
  have hr_bd (c : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ ramp c n x ∧ ramp c n x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hr_lim (c : ℝ) (x : ℝ) :
      Tendsto (fun n : ℕ ↦ ramp c n x) atTop (𝓝 ((Iic c).indicator (fun _ ↦ (1 : ℝ)) x)) := by
    by_cases hx : x ≤ c
    · rw [Set.indicator_of_mem hx]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have : 1 ≤ 1 - ((n : ℝ) + 1) * (x - c) := by nlinarith
      simp [ramp, min_eq_left this]
    · rw [Set.indicator_of_notMem hx]
      have hpos : 0 < x - c := sub_pos.mpr (not_le.mp hx)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - c))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have h1 : 1 < ((n : ℝ) + 1) * (x - c) := by
        have hN' : 1 / (x - c) < (n : ℝ) + 1 := by linarith [Nat.cast_le (α := ℝ).mpr hn]
        rwa [div_lt_iff₀ hpos] at hN'
      have hle0 : 1 - ((n : ℝ) + 1) * (x - c) ≤ 0 := by linarith
      simp [ramp, min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  have h_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
      Tendsto (fun n : ℕ ↦ ∫ x, ramp c n x ∂μ) atTop (𝓝 (μ.real (Iic c))) := by
    rw [show μ.real (Iic c) = ∫ x, (Iic c).indicator (fun _ ↦ (1 : ℝ)) x ∂μ by
      rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hr_cont c n).measurable.aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hr_bd c n x).1]; exact (hr_bd c n x).2)
      (ae_of_all _ (hr_lim c))
  have h_prod : Tendsto (fun n : ℕ ↦ ∫ p, ramp a n p.1 * ramp b n p.2 ∂ν) atTop
      (𝓝 (ν.real (Iic a ×ˢ Iic b))) := by
    rw [show ν.real (Iic a ×ˢ Iic b) =
        ∫ p, (Iic a ×ˢ Iic b).indicator (fun _ ↦ (1 : ℝ)) p ∂ν by
      rw [integral_indicator (measurableSet_Iic.prod measurableSet_Iic), setIntegral_const,
        smul_eq_mul, mul_one]]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (((hr_cont a n).comp continuous_fst).mul
        ((hr_cont b n).comp continuous_snd)).measurable.aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hr_bd a n p.1).1 (hr_bd b n p.2).1)]
        nlinarith [(hr_bd a n p.1).1, (hr_bd a n p.1).2, (hr_bd b n p.2).1, (hr_bd b n p.2).2])
      (ae_of_all _ fun p ↦ by
        convert (hr_lim a p.1).mul (hr_lim b p.2) using 1
        by_cases h1 : p.1 ≤ a <;> by_cases h2 : p.2 ≤ b <;> simp [h1, h2, Prod.le_def])
  have hreal : ν.real (Iic a ×ˢ Iic b) = μ₁.real (Iic a) * μ₂.real (Iic b) :=
    tendsto_nhds_unique h_prod (((h_one μ₁ a).mul (h_one μ₂ b)).congr fun n ↦
      (hfac (ramp a n) (ramp b n) (hr_cont a n) (hr_cont b n)
        ⟨1, fun x ↦ by rw [abs_of_nonneg (hr_bd a n x).1]; exact (hr_bd a n x).2⟩
        ⟨1, fun x ↦ by rw [abs_of_nonneg (hr_bd b n x).1]; exact (hr_bd b n x).2⟩).symm)
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _),
    ← ENNReal.ofReal_toReal (measure_ne_top μ₁ _),
    ← ENNReal.ofReal_toReal (measure_ne_top μ₂ _),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact congrArg ENNReal.ofReal hreal

/-- **Time-reversal Wiener–Hopf identity for the joint law of `(L, I)` at an `Exp(r)` horizon**:
for `r > 0` and `0 ≤ x ≤ a`,
$$\int_0^\infty r e^{-rt} P\bigl(L_t > a - x,\; I_t \ge -x\bigr)\,\mathrm{d}t
  = \frac{r}{\Phi(r)}\, e^{-\Phi(r) a}\, W^{(r)}(x).$$ -/
theorem prob_L_gt_and_sInf_ge_eq_canonicalScaleFunction (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {r x a : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hxa : x ≤ a) :
    ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
        P.real {ω | a - x < L t ω ∧ -x ≤ sInf ((L · ω) '' Icc 0 t)} =
      (r / laplaceRightInverse ψ r) * Real.exp (-laplaceRightInverse ψ r * a) *
        canonicalScaleFunction P L ψ r x := by
  have hP := h.isProbabilityMeasure
  set Φ := laplaceRightInverse ψ r
  have hΦ_pos : 0 < Φ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hr
  have hψΦ : ψ Φ = r := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hr.le
  let μe : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun t ↦ ENNReal.ofReal (r * Real.exp (-r * t)))
  have hμe_prob : IsProbabilityMeasure μe := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_const hr)
        (ae_of_all _ fun _ ↦ by positivity), integral_exp_neg_const hr, ENNReal.ofReal_one]⟩
  let μ : Measure (ℝ × Ω) := μe.prod P
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let L_u (p : ℝ × Ω) : ℝ := L (max p.1 0) p.2
  let M_u (p : ℝ × Ω) : ℝ := sSup ((L · p.2) '' Icc 0 (max p.1 0))
  let I_u (p : ℝ × Ω) : ℝ := sInf ((L · p.2) '' Icc 0 (max p.1 0))
  have hL_m : Measurable L_u := h.isLevyProcess.measurable_uncurry.comp measurable_swap
  have hM_m : Measurable M_u := h.isLevyProcess.measurable_sSup_uncurry.comp measurable_swap
  have hI_m : Measurable I_u := h.isLevyProcess.measurable_sInf_uncurry.comp measurable_swap
  have hmap_m : Measurable (fun p : ℝ × Ω ↦ (L_u p - I_u p, I_u p)) :=
    (hL_m.sub hI_m).prodMk hI_m
  let ν : Measure (ℝ × ℝ) := μ.map (fun p ↦ (L_u p - I_u p, I_u p))
  let μM : Measure ℝ := μ.map M_u
  let μI : Measure ℝ := μ.map I_u
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hμM_prob : IsProbabilityMeasure μM := inferInstance
  have hμI_prob : IsProbabilityMeasure μI := inferInstance
  have hint_μ {F : ℝ × Ω → ℝ} (hFm : Measurable F) {C : ℝ} (hFbd : ∀ p, |F p| ≤ C) :
      ∫ p, F p ∂μ = ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) * ∫ ω, F (t, ω) ∂P := by
    have hF_int : Integrable F μ := Integrable.of_bound hFm.aestronglyMeasurable C
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hFbd p)
    have hdens : Measurable (fun t : ℝ ↦ ENNReal.ofReal (r * Real.exp (-r * t))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [integral_prod _ hF_int]
    dsimp only [μe]
    rw [integral_withDensity_eq_integral_toReal_smul hdens
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hprod_eq : μM.prod μI = ν := by
    refine measure_prod_eq_of_integral_bcf fun f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩ ↦ ?_
    have hmb (x y : ℝ) : |f x * g y| ≤ Cf * Cg := by
      rw [abs_mul]; exact mul_le_mul (hCf x) (hCg y) (abs_nonneg _) ((abs_nonneg _).trans (hCf 0))
    have hfg_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) ν :=
      ((hf.comp continuous_fst).mul (hg.comp continuous_snd)).aestronglyMeasurable
    have hF_m : Measurable (fun p : ℝ × Ω ↦ f (L_u p - I_u p) * g (I_u p)) :=
      (hf.measurable.comp (hL_m.sub hI_m)).mul (hg.measurable.comp hI_m)
    have hfM_m : Measurable (fun p : ℝ × Ω ↦ f (M_u p)) := hf.measurable.comp hM_m
    have hgI_m : Measurable (fun p : ℝ × Ω ↦ g (I_u p)) := hg.measurable.comp hI_m
    dsimp only [ν, μM, μI]
    rw [integral_map hmap_m.aemeasurable hfg_m,
      integral_map hM_m.aemeasurable hf.aestronglyMeasurable,
      integral_map hI_m.aemeasurable hg.aestronglyMeasurable]
    dsimp only
    rw [hint_μ hF_m (fun _ ↦ hmb _ _), hint_μ hfM_m (fun _ ↦ hCf _), hint_μ hgI_m (fun _ ↦ hCg _)]
    have heq_t : ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
        ∫ ω, f (L_u (t, ω) - I_u (t, ω)) * g (I_u (t, ω)) ∂P =
        ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
        ∫ ω, f (sSup ((L · ω) '' Icc 0 t)) * g (L t ω - sSup ((L · ω) '' Icc 0 t)) ∂P :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg _ (by
        simp only [L_u, I_u, max_eq_left ht.out.le]
        exact integral_timeReversal_joint h.isLevyProcess ht.out.le hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩)
    have heq_M : ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) * ∫ ω, f (M_u (t, ω)) ∂P =
        ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) * ∫ ω, f (sSup ((L · ω) '' Icc 0 t)) ∂P :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp only [M_u, max_eq_left ht.out.le]
    have heq_I : ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) * ∫ ω, g (I_u (t, ω)) ∂P =
        ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) * ∫ ω, g (sInf ((L · ω) '' Icc 0 t)) ∂P :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp only [I_u, max_eq_left ht.out.le]
    rw [heq_t, heq_M, heq_I]
    exact h.isLevyProcess.wienerHopf_bounded_factorization hr hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
  have hμM_tail : ∀ b ≥ (0 : ℝ), μM (Ioi b) = ENNReal.ofReal (Real.exp (-Φ * b)) := by
    have hpos_b : ∀ b > (0 : ℝ), μM (Ioi b) = ENNReal.ofReal (Real.exp (-Φ * b)) := fun b hb ↦ by
      rw [Measure.map_apply hM_m measurableSet_Ioi]
      have hS_m : MeasurableSet (M_u ⁻¹' Ioi b) := hM_m measurableSet_Ioi
      have hreal : μ.real (M_u ⁻¹' Ioi b) = Real.exp (-Φ * b) := by
        rw [show μ.real (M_u ⁻¹' Ioi b) = ∫ p, (M_u ⁻¹' Ioi b).indicator (fun _ ↦ (1 : ℝ)) p ∂μ by
          rw [integral_indicator hS_m, setIntegral_const, smul_eq_mul, mul_one]]
        rw [hint_μ (measurable_const.indicator hS_m) (C := 1) (fun p ↦ by
          by_cases hp : p ∈ M_u ⁻¹' Ioi b <;> simp [hp])]
        rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg _ (by
          rw [show (fun ω ↦ (M_u ⁻¹' Ioi b).indicator (fun _ ↦ (1 : ℝ)) (t, ω)) =
              {ω | b < sSup ((L · ω) '' Icc 0 t)}.indicator (fun _ ↦ (1 : ℝ)) by
            ext ω
            by_cases hω : b < sSup ((L · ω) '' Icc 0 t) <;>
              simp [M_u, max_eq_left ht.out.le, hω],
            integral_indicator (measurableSet_lt measurable_const
              (h.isLevyProcess.measurable_sSup_Icc ht.out.le)),
            setIntegral_const, smul_eq_mul, mul_one])]
        exact h.integral_exp_neg_prob_sSup_gt_eq hr hΦ_pos hψΦ hb
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, hreal]
    intro b hb
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioi (1 / ((n : ℝ) + 1)) := by
        ext y; simp only [mem_Ioi, mem_iUnion]
        refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ lt_trans (by positivity) hn⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / y)
        exact ⟨n, by rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hy] at hn; nlinarith⟩
      have hmono : Monotone (fun n : ℕ ↦ Ioi (1 / ((n : ℝ) + 1))) := fun m n hmn y hy ↦
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr)) hy
      have hlim := tendsto_measure_iUnion_atTop hmono (μ := μM)
      rw [← hunion] at hlim
      have hlim2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-Φ * (1 / ((n : ℝ) + 1)))))
          atTop (𝓝 (ENNReal.ofReal (Real.exp (-Φ * 0)))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
          (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-Φ)))
      exact tendsto_nhds_unique hlim (hlim2.congr fun n ↦ (hpos_b _ (by positivity)).symm)
    · exact hpos_b b hbpos
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | a - x < q.1 + q.2 ∧ -x ≤ q.2}
  have hS_m : MeasurableSet S := (measurableSet_lt measurable_const
    (measurable_fst.add measurable_snd)).inter (measurableSet_le measurable_const measurable_snd)
  have hνS : ν S = ENNReal.ofReal ((r / Φ) * Real.exp (-Φ * a) *
      canonicalScaleFunction P L ψ r x) := by
    rw [← hprod_eq, Measure.prod_apply_symm hS_m]
    have hsec (v : ℝ) (hv : v ≤ 0) :
        μM ((fun u ↦ (u, v)) ⁻¹' S) =
          if -x ≤ v then ENNReal.ofReal (Real.exp (-Φ * a) * Real.exp (Φ * x) * Real.exp (Φ * v))
          else 0 := by
      by_cases hxv : -x ≤ v
      · rw [ite_eq_left hxv, show ((fun u ↦ (u, v)) ⁻¹' S) = Ioi (a - x - v) by
            ext u
            simp only [S, mem_preimage, mem_ofPred_eq, mem_Ioi, hxv, and_true]
            constructor <;> intro h1 <;> linarith,
          hμM_tail (a - x - v) (by linarith)]
        congr 1; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      · rw [ite_eq_right hxv, show ((fun u ↦ (u, v)) ⁻¹' S) = ∅ by ext u; simp [S, hxv],
          measure_empty]
    have hμI_nonpos : ∀ᵐ v ∂μI, v ≤ 0 := by
      rw [ae_map_iff hI_m.aemeasurable measurableSet_Iic]
      exact ae_of_all _ fun p ↦ h.isLevyProcess.sInf_Icc_nonpos (le_max_right p.1 0) p.2
    have hsec_m : Measurable (fun v : ℝ ↦ if -x ≤ v then
        ENNReal.ofReal (Real.exp (-Φ * a) * Real.exp (Φ * x) * Real.exp (Φ * v)) else 0) :=
      Measurable.ite (measurableSet_le measurable_const measurable_id)
        (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const
    rw [lintegral_congr_ae (hμI_nonpos.mono fun v hv ↦ hsec v hv)]
    dsimp only [μI]
    rw [lintegral_map hsec_m hI_m]
    have hF_eq : ∀ p : ℝ × Ω,
        (if -x ≤ I_u p then
          ENNReal.ofReal (Real.exp (-Φ * a) * Real.exp (Φ * x) * Real.exp (Φ * I_u p))
          else 0) =
        ENNReal.ofReal (Real.exp (-Φ * a) * Real.exp (Φ * x) *
          (if -x ≤ I_u p then Real.exp (Φ * I_u p) else 0)) := fun p ↦ by
      split_ifs <;> simp
    simp_rw [hF_eq]
    have hInt_m : Measurable (fun p : ℝ × Ω ↦ Real.exp (-Φ * a) * Real.exp (Φ * x) *
        (if -x ≤ I_u p then Real.exp (Φ * I_u p) else 0)) :=
      (Measurable.ite (measurableSet_le measurable_const hI_m)
        (Real.continuous_exp.measurable.comp (measurable_const.mul hI_m))
        measurable_const).const_mul _
    have hInt : Integrable (fun p : ℝ × Ω ↦ Real.exp (-Φ * a) * Real.exp (Φ * x) *
        (if -x ≤ I_u p then Real.exp (Φ * I_u p) else 0)) μ :=
      Integrable.of_bound hInt_m.aestronglyMeasurable
        (Real.exp (-Φ * a) * Real.exp (Φ * x)) (ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by split_ifs <;> positivity))]
          refine mul_le_of_le_one_right (by positivity) ?_
          split_ifs
          · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hΦ_pos.le
              (h.isLevyProcess.sInf_Icc_nonpos (le_max_right p.1 0) p.2))
          · exact zero_le_one)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
        (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (by split_ifs <;> positivity)),
      hint_μ hInt_m (C := Real.exp (-Φ * a) * Real.exp (Φ * x)) (fun p ↦ by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (by split_ifs <;> positivity))]
        refine mul_le_of_le_one_right (by positivity) ?_
        split_ifs
        · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hΦ_pos.le
            (h.isLevyProcess.sInf_Icc_nonpos (le_max_right p.1 0) p.2))
        · exact zero_le_one)]
    congr 1
    rw [canonicalScaleFunction_def, ite_eq_right (not_lt.mpr hx)]
    have hcongr : ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
        ∫ ω, Real.exp (-Φ * a) * Real.exp (Φ * x) *
          (if -x ≤ I_u (t, ω) then Real.exp (Φ * I_u (t, ω)) else 0) ∂P =
        Real.exp (-Φ * a) * Real.exp (Φ * x) * ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
          ∫ ω, (if -x ≤ sInf ((L · ω) '' Icc 0 t) then
            Real.exp (Φ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [integral_const_mul]; simp only [I_u, max_eq_left ht.out.le]; ring
    rw [hcongr, show laplaceRightInverse ψ r = Φ from rfl]; field_simp [hr.ne', hΦ_pos.ne']
  have hνS_lhs : ν.real S = ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
      P.real {ω | a - x < L t ω ∧ -x ≤ sInf ((L · ω) '' Icc 0 t)} := by
    dsimp only [ν]
    rw [measureReal_def, Measure.map_apply hmap_m hS_m, ← measureReal_def]
    let A : Set (ℝ × Ω) := (fun p ↦ (L_u p - I_u p, I_u p)) ⁻¹' S
    have hA_m : MeasurableSet A := hmap_m hS_m
    rw [show μ.real A = ∫ p, A.indicator (fun _ ↦ (1 : ℝ)) p ∂μ by
        rw [integral_indicator hA_m, setIntegral_const, smul_eq_mul, mul_one],
      hint_μ (measurable_const.indicator hA_m) (C := 1) (fun p ↦ by
        by_cases hp : p ∈ A <;> simp [hp])]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg _ (by
      have hEvt_m : MeasurableSet {ω | a - x < L t ω ∧ -x ≤ sInf ((L · ω) '' Icc 0 t)} :=
        (measurableSet_lt measurable_const (h.isLevyProcess.measurable_eval ht.out.le)).inter
          (measurableSet_le measurable_const (h.isLevyProcess.measurable_sInf_Icc ht.out.le))
      rw [show (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (t, ω)) =
          {ω | a - x < L t ω ∧ -x ≤ sInf ((L · ω) '' Icc 0 t)}.indicator (fun _ ↦ (1 : ℝ)) by
            ext ω
            by_cases hω : a - x < L t ω ∧ -x ≤ sInf ((L · ω) '' Icc 0 t) <;>
              simp [A, S, L_u, I_u, max_eq_left ht.out.le, hω],
        integral_indicator hEvt_m, setIntegral_const, smul_eq_mul, mul_one])
  rw [← hνS_lhs, measureReal_def, hνS, ENNReal.toReal_ofReal (mul_nonneg (by positivity)
    (canonicalScaleFunction_nonneg h htop hr x))]

end TimeReversalAndUpperExit

/-! ### Section 3: Non-Vacuity Witness -/

section Witness

/-- Concrete nontrivial witness: on deterministic positive linear drift `L(t) = t * c` (`c > 0`)
on `(Bool, Measure.dirac true)` with Laplace exponent `ψ(u) = u * c`, the canonical `r`-scale
function (`r > 0`) equals `(1 / c) * exp (r / c * x)` for every `x ≥ 0`. -/
theorem canonicalScaleFunction_linearDrift_witness {c r x : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hx : 0 ≤ x) :
    canonicalScaleFunction (Measure.dirac true) (fun (t : ℝ) (_ : Bool) ↦ t * c)
      (fun u ↦ u * c) r x = (1 / c) * Real.exp (r / c * x) := by
  have hL : HasLaplaceExponent (Measure.dirac true) (fun (t : ℝ) (_ : Bool) ↦ t * c)
      (fun u ↦ u * c) := hasLaplaceExponent_linearDrift_witness
  have htop : Tendsto (fun u : ℝ ↦ u * c) atTop atTop := tendsto_id.atTop_mul_const hc
  have hΦ : laplaceRightInverse (fun u ↦ u * c) r = r / c :=
    eq_div_of_mul_eq hc.ne' (psi_laplaceRightInverse_eq hL.continuousOn_psi hL.psi_zero htop hr.le)
  have hinf (t : ℝ) (ht : 0 ≤ t) : sInf ((fun s : ℝ ↦ s * c) '' Icc 0 t) = 0 := by
    refine le_antisymm (hL.isLevyProcess.sInf_Icc_nonpos ht true)
      (le_csInf ⟨0, ⟨0, ⟨le_rfl, ht⟩, by ring⟩⟩ ?_)
    rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩
    exact mul_nonneg hs0 hc.le
  rw [canonicalScaleFunction_def, ite_eq_right (not_lt.mpr hx), hΦ]
  have hint : ∫ t in Ioi (0 : ℝ), r * Real.exp (-r * t) *
      ∫ _ : Bool, (if -x ≤ sInf ((fun s : ℝ ↦ s * c) '' Icc 0 t) then
        Real.exp (r / c * sInf ((fun s : ℝ ↦ s * c) '' Icc 0 t)) else 0) ∂(Measure.dirac true) =
      1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [hinf t ht.out.le, ite_eq_left (neg_nonpos.mpr hx), mul_zero, Real.exp_zero,
        integral_const, probReal_univ, one_smul, mul_one]]
    exact integral_exp_neg_const hr
  rw [hint, mul_one]
  field_simp [hc.ne', hr.ne']

end Witness

end ProbabilityTheory
