module

public import PaperLib.Probability.LevyProcess.WienerHopf

import PaperLib.Probability.LevyProcess.BallotSpitzer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-!
# Unconditional Spitzer Expectation Identities, Tonelli CDF Identities, and Resolvent Densities

Fluctuation-theoretic resolvent-density infrastructure for spectrally negative Lévy processes:

1. **Spitzer expectation identities & Tonelli CDF identities**: proves the unconditional
   continuous-time Spitzer integrability (`HasLaplaceExponent.integrableOn_spitzer_posPart`) and
   identity (`HasLaplaceExponent.spitzer_expectation_exp_eq_inv_laplaceRightInverse`) for every
   spectrally negative Lévy process with `ψ → +∞` via dyadic approximation, Fatou's lemma, and a
   difference-kernel dominated convergence argument (together with the power-law small-time bound
   corollaries and Tonelli CDF identities for `max 0 (t - Y)` on `(-∞, t]` and `[0, t]`).
2. **Resolvent (`q`-potential) density**: derives the explicit convolution representation of the
   `Exp(q)`-horizon law of a spectrally negative Lévy process via Wiener–Hopf factorization,
   proves differentiability and strict positivity of `deriv (laplaceRightInverse ψ) q`, proves the
   explicit positive half-line formula `u_q(x) = Φ'(q) * exp (-Φ(q) * x)`, proves the negative
   half-line cancellation identity linking `L`, `inf L`, and `u_q(-u)`, and provides a concrete
   deterministic positive-drift witness.

## Main declarations

- `ProbabilityTheory.HasLaplaceExponent.integrableOn_spitzer_posPart`,
  `ProbabilityTheory.HasLaplaceExponent.spitzer_expectation_exp_eq_inv_laplaceRightInverse`.
- `ProbabilityTheory.spitzer_expectation_exp_of_rpow_bound`,
  `ProbabilityTheory.spitzer_expectation_exp_eq_inv_laplaceRightInverse_of_rpow_bound`.
- `ProbabilityTheory.integral_Iic_prob_le_eq_integral_posPart`,
  `ProbabilityTheory.integral_Icc_zero_prob_le_eq_integral_posPart`.
- `ProbabilityTheory.resolventDensity`, `ProbabilityTheory.resolventDensity_def`,
  `ProbabilityTheory.resolventDensity_nonneg`.
- `ProbabilityTheory.HasLaplaceExponent.integral_exp_neg_prob_L_eq_convolution`,
  `ProbabilityTheory.HasLaplaceExponent.hasDerivAt_laplaceRightInverse`,
  `ProbabilityTheory.HasLaplaceExponent.deriv_laplaceRightInverse_pos`,
  `ProbabilityTheory.HasLaplaceExponent.resolventDensity_of_pos`,
  `ProbabilityTheory.HasLaplaceExponent.prob_L_exp_lt_neg_add_resolventDensity`.
- `ProbabilityTheory.resolventDensity_linearDrift_witness`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory PaperLib.Probability Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L X : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

/-! ### Section 1: Power-Law Spitzer Expectation Identity and Tonelli CDF Identities -/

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

private lemma bdd_image_Icc_of_cadlag (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    BddAbove ((L · ω) '' Icc 0 t) ∧ BddBelow ((L · ω) '' Icc 0 t) := by
  have hbdd := isBounded_image_of_isCadlag_of_isCompact (h.isCadlag ω)
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨t, ht⟩))
  rw [show (fun s : ℝ≥0 ↦ L (s : ℝ) ω) '' Icc 0 ⟨t, ht⟩ = (L · ω) '' Icc 0 t from by
    ext y; exact ⟨fun ⟨s, ⟨_, hst⟩, hy⟩ ↦ ⟨s, ⟨s.val_nonneg, hst⟩, hy⟩,
      fun ⟨s, ⟨hs0, hst⟩, hy⟩ ↦ ⟨⟨s, hs0⟩, ⟨bot_le, hst⟩, hy⟩⟩] at hbdd
  exact ⟨hbdd.bddAbove, hbdd.bddBelow⟩

private lemma sSup_Icc_nonneg (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    0 ≤ sSup ((L · ω) '' Icc 0 t) :=
  (h.zero_apply ω).symm.trans_le
    (le_csSup (bdd_image_Icc_of_cadlag h ht ω).1 ⟨0, ⟨le_rfl, ht⟩, rfl⟩)

private lemma sInf_Icc_nonpos (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    sInf ((L · ω) '' Icc 0 t) ≤ 0 :=
  (csInf_le (bdd_image_Icc_of_cadlag h ht ω).2 ⟨0, ⟨le_rfl, ht⟩, rfl⟩).trans_eq (h.zero_apply ω)

private lemma sSup_Icc_mono (h : IsLevyProcess P L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ω : Ω) :
    sSup ((L · ω) '' Icc 0 s) ≤ sSup ((L · ω) '' Icc 0 t) :=
  csSup_le_csSup (bdd_image_Icc_of_cadlag h (hs.trans hst) ω).1
    ⟨L 0 ω, ⟨0, ⟨le_rfl, hs⟩, rfl⟩⟩ (image_mono (Icc_subset_Icc_right hst))

open scoped Pointwise in
private lemma sInf_Icc_eq_neg_sSup (f : ℝ → ℝ) (t : ℝ) :
    sInf (f '' Icc 0 t) = -sSup ((fun s ↦ -f s) '' Icc 0 t) := by
  rw [show (fun s ↦ -f s) '' Icc 0 t = -(f '' Icc 0 t) by
    ext y; simp [mem_image, Set.mem_neg, neg_eq_iff_eq_neg], Real.sSup_neg, neg_neg]

private lemma probReal_le_one [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma integrableOn_exp_neg_const {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t)) (Ioi 0) volume :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q

private lemma measurable_integral_of_nonneg [IsProbabilityMeasure P] {F : Ω × ℝ → ℝ}
    (hFm : Measurable F) (hFnn : ∀ p, 0 ≤ F p) (hFint : ∀ t, Integrable (fun ω ↦ F (ω, t)) P) :
    Measurable (fun t : ℝ ↦ ∫ ω, F (ω, t) ∂P) := by
  convert ((ENNReal.measurable_ofReal.comp hFm).lintegral_prod_left' (μ := P)).ennreal_toReal
    using 1
  ext t; dsimp only [Function.comp_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (hFint t) (ae_of_all _ fun ω ↦ hFnn (ω, t)),
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ hFnn (ω, t))]

private lemma pow_two_inv_lt {η : ℝ} {N n : ℕ} (hη : 0 < η) (hN : 1 / η < (N : ℝ)) (hn : N ≤ n) :
    ((2 : ℝ) ^ n)⁻¹ < η := by
  rw [inv_lt_comm₀ (by positivity) hη, ← one_div]
  have : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  linarith [Nat.cast_le (α := ℝ).mpr hn]

private lemma dyadic_floor_bounds {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    t - ((2 : ℝ) ^ n)⁻¹ < (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) * ((2 : ℝ) ^ n)⁻¹ ∧
      (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤ t := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨?_, (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq
    (mul_inv_cancel_right₀ h2n.ne' t)⟩
  have h1 : (t * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n)⁻¹ <
      ((⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) + 1) * ((2 : ℝ) ^ n)⁻¹ := by gcongr; exact Nat.lt_floor_add_one _
  rw [mul_inv_cancel_right₀ h2n.ne', add_mul, one_mul] at h1; linarith

private lemma measurable_sSup_uncurry (h : IsLevyProcess P L) :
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
    have hbdd_t := (bdd_image_Icc_of_cadlag h ht ω).1
    have hle_eps : sSup ((L · ω) '' Icc 0 (d k s)) ≤ sSup ((L · ω) '' Icc 0 t) + ε / 2 :=
      csSup_le ⟨L 0 ω, ⟨0, ⟨le_rfl, ht.trans (hd_gt k).le⟩, rfl⟩⟩ fun _ ⟨u, ⟨hu0, hud⟩, hu⟩ ↦ by
        rw [← hu]; rcases le_total u t with hut | htu
        · exact (le_csSup hbdd_t ⟨u, ⟨hu0, hut⟩, rfl⟩).trans (by linarith)
        · have hd := hc htu (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)]
                                linarith [hd_le k, pow_two_inv_lt hδ hN hk])
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).2, le_csSup hbdd_t ⟨t, ⟨ht, le_rfl⟩, rfl⟩]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (sSup_Icc_mono h ht (hd_gt k).le ω))]; linarith

private lemma measurable_sInf_uncurry (h : IsLevyProcess P L) :
    Measurable (fun p : Ω × ℝ ↦ sInf ((L · p.1) '' Icc 0 (max p.2 0))) := by
  convert (measurable_sSup_uncurry (isLevyProcess_neg h)).neg using 1
  exact funext fun p ↦ sInf_Icc_eq_neg_sSup (L · p.1) (max p.2 0)

private def dyadicIncKM (L : ℝ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  L (((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹) ω - L ((k : ℝ) * ((2 : ℝ) ^ n)⁻¹) ω

private lemma walkSum_dyadicIncKM (h : IsLevyProcess P L) (n k : ℕ) (ω : Ω) :
    walkSum (dyadicIncKM L n) k ω = L ((k : ℝ) * ((2 : ℝ) ^ n)⁻¹) ω := by
  induction k with
  | zero => simp [h.zero_apply ω]
  | succ m ih => simp [walkSum_succ, ih, dyadicIncKM]

private lemma measurable_walkMax_dyadicIncKM (h : IsLevyProcess P L) (n k : ℕ) :
    Measurable (walkMax (dyadicIncKM L n) k) := by
  induction k with
  | zero => exact (show walkMax (dyadicIncKM L n) 0 = fun _ ↦ 0 by ext; simp) ▸ measurable_const
  | succ m ih =>
    exact (show walkMax (dyadicIncKM L n) (m + 1) =
        fun ω ↦ max (walkMax (dyadicIncKM L n) m ω) (walkSum (dyadicIncKM L n) (m + 1) ω) by
          ext; simp) ▸ ih.sup (Finset.measurable_sum _ fun _ _ ↦
            (h.measurable_eval (by positivity)).sub (h.measurable_eval (by positivity)))

private lemma identDistrib_dyadicIncKM (h : IsLevyProcess P L) (n k : ℕ) :
    IdentDistrib (dyadicIncKM L n k) (dyadicIncKM L n 0) P P := by
  let δ : ℝ := ((2 : ℝ) ^ n)⁻¹
  have h1 := h.identDistrib_sub (s := (k : ℝ) * δ) (t := ((k + 1 : ℕ) : ℝ) * δ)
    (by positivity) (by push_cast; linarith [show (0 : ℝ) ≤ δ by positivity])
  rw [show ((k + 1 : ℕ) : ℝ) * δ - (k : ℝ) * δ = δ by push_cast; ring] at h1
  rwa [show dyadicIncKM L n 0 = L δ by ext ω; simp [dyadicIncKM, δ, h.zero_apply ω]]

private lemma iIndepFun_dyadicIncKM (h : IsLevyProcess P L) (n : ℕ) :
    iIndepFun (dyadicIncKM L n) P := by
  have := h.isProbabilityMeasure; rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets; let M : ℕ := S.sup id + 1; let δ : ℝ := ((2 : ℝ) ^ n)⁻¹
  let τ : Fin (M + 1) → ℝ≥0 := fun j ↦ ⟨(j.val : ℝ) * δ, by positivity⟩
  let S' : Finset (Fin M) := S.attach.map
    ⟨fun x ↦ ⟨x.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) x.property)⟩,
      fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab)⟩
  have hS' := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (h.hasIndepIncrements M τ
    fun _ _ hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity))) S'
    (sets := fun i ↦ sets i.val) fun i hi ↦ by
      rcases Finset.mem_map.mp hi with ⟨x, _, rfl⟩; exact hsets x.val x.property
  have heq_inc : ∀ i : Fin M, (fun ω ↦ L (τ i.succ : ℝ) ω - L (τ i.castSucc : ℝ) ω) =
      dyadicIncKM L n i.val :=
    fun i ↦ by ext ω; simp [τ, dyadicIncKM, δ, Nat.cast_add]; rfl
  simp_rw [heq_inc] at hS'
  rw [show (⋂ i ∈ S, dyadicIncKM L n i ⁻¹' sets i) =
      ⋂ i ∈ S', dyadicIncKM L n i.val ⁻¹' sets i.val by
        ext ω; simp only [mem_iInter, mem_preimage, S', Finset.mem_map, Finset.mem_attach, true_and,
          Subtype.exists, forall_exists_index]
        exact ⟨fun h1 _ x hx hfx ↦ hfx ▸ h1 x hx, fun h1 x hx ↦ h1 _ x hx rfl⟩,
      show ∏ i ∈ S, P (dyadicIncKM L n i ⁻¹' sets i) =
          ∏ i ∈ S', P (dyadicIncKM L n i.val ⁻¹' sets i.val) by
        rw [Finset.prod_map]; exact (Finset.prod_attach S _).symm, hS']

private lemma walkMax_dyadicKM_le_sSup (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (ω : Ω) : walkMax (dyadicIncKM L n) ⌊t * (2 : ℝ) ^ n⌋₊ ω ≤ sSup ((L · ω) '' Icc 0 t) :=
  Finset.sup'_le _ _ fun j hj ↦ by
    rw [walkSum_dyadicIncKM h n j ω]
    exact le_csSup (bdd_image_Icc_of_cadlag h ht ω).1 ⟨_, ⟨by positivity,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (by positivity)).trans (dyadic_floor_bounds ht n).2⟩, rfl⟩

private lemma tendsto_walkMax_dyadicKM (h : IsLevyProcess P L) {t : ℝ} (ht : 0 < t) {ω : Ω}
    (hcont : ContinuousAt (L · ω) t) :
    Tendsto (fun n : ℕ ↦ walkMax (dyadicIncKM L n) ⌊t * (2 : ℝ) ^ n⌋₊ ω) atTop
      (𝓝 (sSup ((L · ω) '' Icc 0 t))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨s, ⟨hs0, hst⟩, rfl⟩, hy⟩ := exists_lt_of_lt_csSup
    (s := (L · ω) '' Icc 0 t) ⟨L 0 ω, ⟨0, ⟨le_rfl, ht.le⟩, rfl⟩⟩ (sub_lt_self _ (half_pos hε))
  have hfin (n j : ℕ) (hj : j ≤ ⌊t * (2 : ℝ) ^ n⌋₊)
      (hL : dist (L ((j : ℝ) * ((2 : ℝ) ^ n)⁻¹) ω) (L s ω) < ε / 2) :
      dist (walkMax (dyadicIncKM L n) ⌊t * (2 : ℝ) ^ n⌋₊ ω) (sSup ((L · ω) '' Icc 0 t)) < ε := by
    rw [Real.dist_eq] at hL
    have hge := (walkSum_dyadicIncKM h n j ω).symm.trans_le (walkSum_le_walkMax _ hj ω)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (walkMax_dyadicKM_le_sSup h ht.le n ω))]
    linarith [(abs_lt.mp hL).1]
  rcases eq_or_lt_of_le hst with rfl | hslt
  · obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    exact ⟨N, fun n hn ↦ hfin n _ le_rfl (hc (by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (dyadic_floor_bounds ht.le n).2)]
      linarith [(dyadic_floor_bounds ht.le n).1, pow_two_inv_lt hδ hN hn]))⟩
  · obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Ici_of_cadlag (f := fun r ↦ L r ω) (h.isCadlag ω) hs0) (ε / 2)
      (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min δ (t - s)); refine ⟨N, fun n hn ↦ ?_⟩
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hstep := pow_two_inv_lt (lt_min hδ (sub_pos.mpr hslt)) hN hn
    have hbd := dyadic_floor_bounds hs0 n; set j : ℕ := ⌊s * (2 : ℝ) ^ n⌋₊ + 1
    have hs_lt : s < (j : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by simp [j, add_mul]; linarith [hbd.1]
    have hj_le : (j : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤ s + ((2 : ℝ) ^ n)⁻¹ := by
      simp [j, add_mul]; linarith [hbd.2]
    refine hfin n j (Nat.le_floor ?_) (hc hs_lt.le (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_lt.le)]
      linarith [min_le_left δ (t - s)]))
    have h1 : (j : ℝ) * ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n ≤ t * (2 : ℝ) ^ n := by
      gcongr; linarith [min_le_right δ (t - s)]
    rwa [inv_mul_cancel_right₀ h2n.ne'] at h1

private lemma pairwise_disjoint_dyadicKM {δ : ℝ} (hδ : 0 < δ) :
    Pairwise (Disjoint on fun k : ℕ ↦ Ico ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ)) ∧
      Pairwise (Disjoint on fun k : ℕ ↦ Ioc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ)) := by
  have haux {i j : ℕ} (hij : i < j) : (((i + 1 : ℕ) : ℝ) * δ) ≤ (j : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij) hδ.le
  have hdisj {I : ℕ → Set ℝ} (hsep : ∀ {i j x}, i < j → x ∈ I i → x ∈ I j → False) :
      Pairwise (Disjoint on I) := fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦
    hij.lt_or_gt.elim (fun h ↦ hsep h hi hj) (fun h ↦ hsep h hj hi)
  exact ⟨hdisj fun h hi hj ↦ by linarith [hi.2, hj.1, haux h],
    hdisj fun h hi hj ↦ by linarith [hi.2, hj.1, haux h]⟩

private lemma integral_exp_step_eq_tsumKM {q δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (hint : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) * a ⌊t / δ⌋₊) (Ioi 0) volume) :
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * a ⌊t / δ⌋₊ =
      (1 - Real.exp (-q * δ)) * ∑' k : ℕ, Real.exp (-q * δ) ^ k * a k := by
  have hpart : Ici (0 : ℝ) = ⋃ k : ℕ, Ico ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ) := by
    ext t; simp only [mem_Ici, mem_iUnion, mem_Ico]
    exact ⟨fun ht ↦ ⟨⌊t / δ⌋₊, (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
        hδ.le).trans_eq (div_mul_cancel₀ t hδ.ne'), (div_mul_cancel₀ t hδ.ne').symm.trans_lt
        (mul_lt_mul_of_pos_right (by push_cast; exact Nat.lt_floor_add_one _) hδ)⟩,
      fun ⟨_, hk, _⟩ ↦ le_trans (by positivity) hk⟩
  rw [setIntegral_congr_set Ioi_ae_eq_Ici, hpart, integral_iUnion (fun _ ↦ measurableSet_Ico)
    (pairwise_disjoint_dyadicKM hδ).1 (hpart ▸ (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp hint),
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [setIntegral_congr_fun (g := fun t ↦ q * Real.exp (-q * t) * a k) measurableSet_Ico
      (fun t ht ↦ by
        congr 2; rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) ht.1) hδ.le)]
        exact ⟨(le_div_iff₀ hδ).mpr ht.1, (div_lt_iff₀ hδ).mpr (by push_cast at ht; exact ht.2)⟩),
    integral_mul_const, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by push_cast; nlinarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ -Real.exp (-q * s))
      (fun t _ ↦ (((hasDerivAt_id t).const_mul (-q)).exp.neg).congr_deriv (by dsimp [id]; ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    show Real.exp (-q * (((k + 1 : ℕ) : ℝ) * δ)) = Real.exp (-q * δ) ^ k * Real.exp (-q * δ) by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring,
    show Real.exp (-q * ((k : ℝ) * δ)) = Real.exp (-q * δ) ^ k by
      rw [← Real.exp_natCast_mul]; congr 1; ring]
  ring

private lemma integral_right_riemann_eq_tsumKM {q δ : ℝ} (hδ : 0 < δ) {b : ℕ → ℝ}
    (hint : IntegrableOn (fun s : ℝ ↦ (Real.exp (-q * ((⌈s / δ⌉₊ : ℝ) * δ)) /
      ((⌈s / δ⌉₊ : ℝ) * δ)) * b ⌈s / δ⌉₊) (Ioi 0) volume) :
    ∫ s in Ioi (0 : ℝ), (Real.exp (-q * ((⌈s / δ⌉₊ : ℝ) * δ)) /
        ((⌈s / δ⌉₊ : ℝ) * δ)) * b ⌈s / δ⌉₊ =
      ∑' k : ℕ, (Real.exp (-q * δ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * b (k + 1) := by
  have hpart : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ) := by
    ext s; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun hs ↦ ?_, fun ⟨_, hk, _⟩ ↦ lt_of_le_of_lt (by positivity) hk⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (div_pos hs hδ)).ne'
    have h1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mp hk
    exact ⟨k, (mul_lt_mul_of_pos_right (by simpa using h1.1) hδ).trans_eq
        (div_mul_cancel₀ s hδ.ne'),
      (div_mul_cancel₀ s hδ.ne').symm.trans_le (mul_le_mul_of_nonneg_right h1.2 hδ.le)⟩
  rw [hpart, integral_iUnion (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_dyadicKM hδ).2
    (hpart ▸ hint)]
  refine tsum_congr fun k ↦ ?_
  rw [setIntegral_congr_fun measurableSet_Ioc (fun _ hs ↦ by
        rw [(Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
          ⟨by simpa using (lt_div_iff₀ hδ).mpr hs.1, (div_le_iff₀ hδ).mpr hs.2⟩]),
    setIntegral_const, Measure.real_def, Real.volume_Ioc,
    show (((k + 1 : ℕ) : ℝ) * δ) - (k : ℝ) * δ = δ by push_cast; ring,
    ENNReal.toReal_ofReal hδ.le, smul_eq_mul, ← Real.exp_natCast_mul,
    show Real.exp (-q * (((k + 1 : ℕ) : ℝ) * δ)) = Real.exp (((k + 1 : ℕ) : ℝ) * (-q * δ)) by
      congr 1; ring]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hδ.ne', hk]

private lemma integral_posPart_le_rpow_add_linear (h : IsLevyProcess P L)
    (hint : ∀ t ≥ 0, Integrable (fun ω ↦ max 0 (L t ω)) P)
    {C β : ℝ} (hβ0 : 0 < β) (hC : ∀ s ∈ Ioc (0 : ℝ) 1, ∫ ω, max 0 (L s ω) ∂P ≤ C * s ^ β)
    {s : ℝ} (hs : 0 < s) : ∫ ω, max 0 (L s ω) ∂P ≤ C * (s ^ β + 2 * s) := by
  have hC_nn : 0 ≤ C := by
    have h1 := hC 1 ⟨zero_lt_one, le_rfl⟩; rw [Real.one_rpow, mul_one] at h1
    exact (integral_nonneg fun _ ↦ le_max_left _ _).trans h1
  rcases le_or_gt s 1 with hs1 | hs1
  · exact (hC s ⟨hs, hs1⟩).trans (mul_le_mul_of_nonneg_left (by linarith) hC_nn)
  · let N : ℕ := ⌈s⌉₊; have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr hs)
    let u : ℝ := s / (N : ℝ); have hu : 0 < u := div_pos hs hN
    let Δ (j : ℕ) (ω : Ω) := L (((j + 1 : ℕ) : ℝ) * u) ω - L ((j : ℝ) * u) ω
    have hid (j : ℕ) : IdentDistrib (Δ j) (L u) P P := by
      have h1 := h.identDistrib_sub (s := (j : ℝ) * u) (t := ((j + 1 : ℕ) : ℝ) * u)
        (by positivity) (by push_cast; linarith)
      rwa [show ((j + 1 : ℕ) : ℝ) * u - (j : ℝ) * u = u by push_cast; ring] at h1
    have hm : Measurable (fun x : ℝ ↦ max (0 : ℝ) x) := measurable_const.sup measurable_id
    have hi (j : ℕ) : Integrable (fun ω ↦ max 0 (Δ j ω)) P := by
      simpa [Function.comp_def] using ((hid j).comp hm).integrable_iff.mpr (hint u hu.le)
    calc ∫ ω, max 0 (L s ω) ∂P
        ≤ ∫ ω, ∑ j ∈ Finset.range N, max 0 (Δ j ω) ∂P :=
          integral_mono (hint s hs.le) (integrable_finsetSum _ fun j _ ↦ hi j) fun ω ↦ by
            rw [show L s ω = ∑ j ∈ Finset.range N, Δ j ω by
              rw [Finset.sum_range_sub (fun k ↦ L ((k : ℝ) * u) ω) N]
              simp [u, mul_div_cancel₀ s hN.ne', h.zero_apply ω]]
            exact max_le (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
              (Finset.sum_le_sum fun _ _ ↦ le_max_right _ _)
      _ = (N : ℝ) * ∫ ω, max 0 (L u ω) ∂P := by
          rw [integral_finsetSum _ fun j _ ↦ hi j, Finset.sum_congr rfl fun j _ ↦ by
              simpa [Function.comp_def] using ((hid j).comp hm).integral_eq,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (C * u ^ β) :=
          mul_le_mul_of_nonneg_left (hC u ⟨hu, (div_le_one hN).mpr (Nat.le_ceil s)⟩) hN.le
      _ ≤ (2 * s) * (C * 1) := by
          have hN_le : (N : ℝ) ≤ 2 * s := by linarith [Nat.ceil_lt_add_one hs.le]
          have hu_rpow : u ^ β ≤ 1 := Real.rpow_le_one hu.le ((div_le_one hN).mpr (Nat.le_ceil s))
            hβ0.le
          gcongr
      _ ≤ C * (s ^ β + 2 * s) := by nlinarith [Real.rpow_nonneg hs.le β]

private lemma integrableOn_exp_neg_rpow_add_const {q C β : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    IntegrableOn (fun s : ℝ ↦ C * Real.exp (-q * s) * (s ^ (β - 1) + 2)) (Ioi 0) volume := by
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    integrableOn_union]
  refine ⟨(((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := β - 1)
      (by linarith)).1.add
      (integrableOn_const (C := (2 : ℝ)) (hs := by simp))).const_mul C).mono' (by fun_prop) ?_,
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 1).const_mul (3 * C)).mono' (by fun_prop) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hnn : 0 ≤ s ^ (β - 1) + 2 := add_nonneg (Real.rpow_nonneg hs.1.le _) zero_le_two
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC (Real.exp_nonneg _)) hnn)]
    have hexp : Real.exp (-q * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    dsimp only [Pi.add_apply]; nlinarith [mul_nonneg hC hnn]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hpow : s ^ (β - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs.le (by linarith)
    have hnn : 0 ≤ s ^ (β - 1) + 2 :=
      add_nonneg (Real.rpow_nonneg (by linarith [hs.le]) _) zero_le_two
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC (Real.exp_nonneg _)) hnn)]
    nlinarith [mul_nonneg hC (Real.exp_nonneg (-q * s))]

private lemma integrableOn_exp_neg_sSup (h : HasLaplaceExponent P L ψ) {q θ : ℝ}
    (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) * ∫ ω, sSup ((L · ω) '' Icc 0 t) ∂P)
      (Ioi 0) volume := by
  have := h.isProbabilityMeasure
  have hM_int (t : ℝ) (ht : 0 ≤ t) := h.integrable_sSup_Icc hq hθ hψθ ht
  refine ⟨((by fun_prop : Measurable fun t : ℝ ↦ q * Real.exp (-q * t)).mul
    (measurable_integral_of_nonneg (measurable_sSup_uncurry h.isLevyProcess)
      (fun p ↦ sSup_Icc_nonneg h.isLevyProcess (le_max_right p.2 0) p.1)
      (fun t ↦ hM_int _ (le_max_right t 0)))).aestronglyMeasurable.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Pi.mul_apply, max_eq_left ht.le]), ?_⟩
  rw [HasFiniteIntegral]
  refine (setLIntegral_mono_ae' (g := fun t : ℝ ↦ ENNReal.ofReal (2 / θ) *
      (ENNReal.ofReal (q * Real.exp (-q * t)) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * sSup ((L · ω) '' Icc 0 t))) ∂P))
    measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)).trans_lt ?_
  · have hm : Measurable fun ω ↦
        ENNReal.ofReal (Real.exp ((θ / 2) * sSup ((L · ω) '' Icc 0 t))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (h.isLevyProcess.measurable_sSup_Icc ht.le)))
    rw [Real.eNorm_eq_ofReal (mul_nonneg (by positivity)
      (integral_nonneg fun ω ↦ sSup_Icc_nonneg h.isLevyProcess ht.le ω)),
      ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal (hM_int t ht.le)
        (ae_of_all _ fun ω ↦ sSup_Icc_nonneg h.isLevyProcess ht.le ω), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [← lintegral_const_mul _ hm]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / θ)]
    exact ENNReal.ofReal_le_ofReal ((show sSup ((L · ω) '' Icc 0 t) =
        (2 / θ) * (θ / 2 * sSup ((L · ω) '' Icc 0 t)) by field_simp [hθ.ne']).trans_le
        (mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (θ / 2 * sSup ((L · ω) '' Icc 0 t))]) (by positivity)))
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      h.lintegral_exp_neg_exp_mul_sSup_eq hq hθ hψθ (w := θ / 2) (by positivity) (by linarith)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma integrableOn_exp_neg_sSup_add_one (h : HasLaplaceExponent P L ψ) {q θ : ℝ}
    (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-q * s) * ∫ ω, sSup ((L · ω) '' Icc 0 (s + 1)) ∂P)
      (Ioi 0) volume := by
  have hsh := ((measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding (s := Ioi (1 : ℝ))).mpr
    ((integrableOn_exp_neg_sSup h hq hθ hψθ).mono_set (Ioi_subset_Ioi zero_le_one))
  rw [show (fun s : ℝ ↦ s + 1) ⁻¹' Ioi (1 : ℝ) = Ioi 0 by ext s; simp] at hsh
  refine (hsh.const_mul (Real.exp q / q)).congr (ae_of_all _ fun s ↦ ?_)
  dsimp only [Function.comp_apply]
  have h1 : Real.exp q / q * (q * Real.exp (-q * (s + 1))) = Real.exp (-q * s) := by
    rw [show Real.exp q / q * (q * Real.exp (-q * (s + 1))) =
        (Real.exp q * Real.exp (-q * (s + 1))) * (q / q) by ring,
      ← Real.exp_add, div_self hq.ne', mul_one]; congr 1; ring
  rw [← mul_assoc, h1]

private def dyadicGrid (n : ℕ) (s : ℝ) : ℝ := (⌈s / ((2 : ℝ) ^ n)⁻¹⌉₊ : ℝ) * ((2 : ℝ) ^ n)⁻¹

private lemma dyadicGrid_bounds (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s ≤ dyadicGrid n s ∧ dyadicGrid n s ≤ s + ((2 : ℝ) ^ n)⁻¹ ∧ dyadicGrid n s ≤ s + 1 := by
  have hle : dyadicGrid n s ≤ s + ((2 : ℝ) ^ n)⁻¹ :=
    (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (by positivity)).trans_eq
      (by rw [add_mul, one_mul, div_mul_cancel₀ s (by positivity)])
  have h1 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  exact ⟨(div_mul_cancel₀ s (by positivity)).symm.trans_le
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)), hle, by linarith⟩

private def dyadicSpitzer (P : Measure Ω) (L : ℝ → Ω → ℝ) (q : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (Real.exp (-q * dyadicGrid n s) / dyadicGrid n s) * ∫ ω, max 0 (L (dyadicGrid n s) ω) ∂P

private lemma dyadicSpitzer_measurable (P : Measure Ω) (L : ℝ → Ω → ℝ) (q : ℝ) (n : ℕ) :
    Measurable (dyadicSpitzer P L q n) :=
  (Measurable.of_discrete (f := fun k : ℕ ↦ (Real.exp (-q * ((k : ℝ) * ((2 : ℝ) ^ n)⁻¹)) /
    ((k : ℝ) * ((2 : ℝ) ^ n)⁻¹)) * ∫ ω, max 0 (L ((k : ℝ) * ((2 : ℝ) ^ n)⁻¹) ω) ∂P)).comp
    (Nat.measurable_ceil.comp (measurable_id.div_const _))

private lemma dyadicSpitzer_nonneg (q : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    0 ≤ dyadicSpitzer P L q n s :=
  mul_nonneg (div_nonneg (Real.exp_nonneg _) (hs.le.trans (dyadicGrid_bounds n hs.le).1))
    (integral_nonneg fun _ ↦ le_max_left _ _)

private lemma integral_posPart_dyadicGrid_le (h : HasLaplaceExponent P L ψ) {q θ : ℝ}
    (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, max 0 (L (dyadicGrid n s) ω) ∂P ≤ ∫ ω, sSup ((L · ω) '' Icc 0 (s + 1)) ∂P :=
  have hb := dyadicGrid_bounds n hs
  integral_mono (h.integrable_posPart (hs.trans hb.1))
    (h.integrable_sSup_Icc hq hθ hψθ (by linarith)) fun ω ↦
      max_le (sSup_Icc_nonneg h.isLevyProcess (by linarith) ω)
        (le_csSup (bdd_image_Icc_of_cadlag h.isLevyProcess (by linarith) ω).1
          ⟨_, ⟨hs.trans hb.1, hb.2.2⟩, rfl⟩)

private lemma integrableOn_dyadicSpitzer (h : HasLaplaceExponent P L ψ) {q θ : ℝ}
    (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) (n : ℕ) :
    IntegrableOn (dyadicSpitzer P L q n) (Ioi 0) volume := by
  refine ((integrableOn_exp_neg_sSup_add_one h hq hθ hψθ).const_mul ((2 : ℝ) ^ n)).mono'
    (dyadicSpitzer_measurable P L q n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hδp : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  have hr_ge : ((2 : ℝ) ^ n)⁻¹ ≤ dyadicGrid n s := by
    simpa [dyadicGrid] using mul_le_mul_of_nonneg_right
      (Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (div_pos hs hδp))) hδp.le
  rw [Real.norm_of_nonneg (dyadicSpitzer_nonneg q n hs), dyadicSpitzer, div_eq_mul_inv]
  have h1 := mul_le_mul
    (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [(dyadicGrid_bounds n hs.le).1] :
        -q * dyadicGrid n s ≤ -q * s))
      (by simpa using inv_anti₀ hδp hr_ge)
      (inv_nonneg.mpr (hδp.le.trans hr_ge)) (Real.exp_nonneg _))
    (integral_posPart_dyadicGrid_le h hq hθ hψθ n hs.le)
    (integral_nonneg fun _ ↦ le_max_left (0 : ℝ) _) (by positivity)
  linarith

private lemma tendsto_dyadicSpitzer_ptwise (h : HasLaplaceExponent P L ψ) {q θ : ℝ}
    (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n ↦ dyadicSpitzer P L q n s) atTop
      (𝓝 ((Real.exp (-q * s) / s) * ∫ ω, max 0 (L s ω) ∂P)) := by
  have hL := h.isLevyProcess
  have hr_lim : Tendsto (fun n ↦ dyadicGrid n s) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).const_add s)
      (fun n ↦ (dyadicGrid_bounds n hs.le).1) (fun n ↦ (dyadicGrid_bounds n hs.le).2.1)
  refine ((Real.continuous_exp.continuousAt.tendsto.comp (hr_lim.const_mul (-q))).div hr_lim
    hs.ne').mul (tendsto_integral_of_dominated_convergence (fun ω ↦ sSup ((L · ω) '' Icc 0 (s + 1)))
      (fun n ↦ (measurable_const.sup
        (hL.measurable_eval (hs.le.trans (dyadicGrid_bounds n hs.le).1))).aestronglyMeasurable)
      (h.integrable_sSup_Icc hq hθ hψθ (by linarith)) (fun n ↦ ae_of_all _ fun ω ↦ by
        have hb := dyadicGrid_bounds n hs.le; rw [Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le (sSup_Icc_nonneg hL (by linarith) ω) (le_csSup
          (bdd_image_Icc_of_cadlag hL (by linarith) ω).1 ⟨_, ⟨hs.le.trans hb.1, hb.2.2⟩, rfl⟩))
      (ae_of_all _ fun ω ↦ tendsto_const_nhds.max
        ((continuousWithinAt_Ici_of_cadlag (f := fun u ↦ L u ω) (hL.isCadlag ω)
          hs.le).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
            (Eventually.of_forall fun n ↦ (dyadicGrid_bounds n hs.le).1)))))

private lemma tendsto_integral_dyadicSpitzer (h : HasLaplaceExponent P L ψ) {q θ : ℝ}
    (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) :
    Tendsto (fun n ↦ ∫ s in Ioi (0 : ℝ), dyadicSpitzer P L q n s) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, sSup ((L · ω) '' Icc 0 t) ∂P)) := by
  have := h.isProbabilityMeasure; have hL := h.isLevyProcess
  have hM_int (t : ℝ) (ht : 0 ≤ t) := h.integrable_sSup_Icc hq hθ hψθ ht
  have hM_exp := integrableOn_exp_neg_sSup h hq hθ hψθ
  let δ (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹; let W (n k : ℕ) (ω : Ω) := walkMax (dyadicIncKM L n) k ω
  have hm_l (n : ℕ) : Measurable (fun t : ℝ ↦ q * Real.exp (-q * t) * ∫ ω, W n ⌊t / δ n⌋₊ ω ∂P) :=
    (by fun_prop : Measurable fun t : ℝ ↦ q * Real.exp (-q * t)).mul
      ((Measurable.of_discrete (f := fun k : ℕ ↦ ∫ ω, W n k ω ∂P)).comp
        (Nat.measurable_floor.comp (measurable_id.div_const _)))
  have hl_le (n : ℕ) : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖q * Real.exp (-q * t) * ∫ ω, W n ⌊t / δ n⌋₊ ω ∂P‖ ≤
        q * Real.exp (-q * t) * ∫ ω, sSup ((L · ω) '' Icc 0 t) ∂P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [show t / δ n = t * (2 : ℝ) ^ n from div_inv_eq_mul _ _, Real.norm_of_nonneg
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ walkMax_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_left (integral_mono ((hM_int t ht.le).mono'
      (measurable_walkMax_dyadicIncKM hL n _).aestronglyMeasurable (ae_of_all _ fun ω ↦
        (Real.norm_of_nonneg (walkMax_nonneg _ _ _)).trans_le
          (walkMax_dyadicKM_le_sSup hL ht.le n ω)))
      (hM_int t ht.le) fun ω ↦ walkMax_dyadicKM_le_sSup hL ht.le n ω) (by positivity)
  have hlim_l : Tendsto (fun n ↦ ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, W n ⌊t / δ n⌋₊ ω ∂P) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, sSup ((L · ω) '' Icc 0 t) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ (hm_l n).aestronglyMeasurable)
      hM_exp hl_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine Tendsto.const_mul _ ?_; simp_rw [δ, div_inv_eq_mul]
    exact tendsto_integral_of_dominated_convergence (fun ω ↦ sSup ((L · ω) '' Icc 0 t))
      (fun n ↦ (measurable_walkMax_dyadicIncKM hL n _).aestronglyMeasurable) (hM_int t ht.le)
      (fun n ↦ ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (walkMax_nonneg _ _ _)).trans_le
        (walkMax_dyadicKM_le_sSup hL ht.le n ω))
      ((hL.ae_continuousAt ht).mono fun ω hω ↦ tendsto_walkMax_dyadicKM hL ht hω)
  refine hlim_l.congr fun n ↦ ?_
  have hδ : 0 < δ n := by positivity
  simp_rw [dyadicSpitzer, dyadicGrid]
  rw [integral_exp_step_eq_tsumKM (q := q) hδ (a := fun k ↦ ∫ ω, W n k ω ∂P)
        (hM_exp.mono' (hm_l n).aestronglyMeasurable (hl_le n)),
    integral_right_riemann_eq_tsumKM (q := q) hδ (b := fun k ↦ ∫ ω, max 0 (L ((k : ℝ) * δ n) ω) ∂P)
        (integrableOn_dyadicSpitzer h hq hθ hψθ n),
    spitzer_expectation_geom ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
      (iIndepFun_dyadicIncKM hL n) (identDistrib_dyadicIncKM hL n)
      (by rw [show dyadicIncKM L n 0 = L (δ n) by ext ω; simp [dyadicIncKM, δ, hL.zero_apply ω]]
          exact h.integrable_posPart hδ.le)]
  exact tsum_congr fun k ↦ congrArg _ (integral_congr_ae (ae_of_all _ fun ω ↦ by
    dsimp only; rw [walkSum_dyadicIncKM hL n (k + 1) ω]))

/-- **Unconditional Spitzer integrability**: for any spectrally negative Lévy process `L` with
Laplace exponent `ψ` diverging at `+∞` and any `q > 0`, the Spitzer integrand
`s ↦ (e^{-q s} / s) * 𝔼[max 0 (L s)]` is integrable on `(0, ∞)`. -/
theorem HasLaplaceExponent.integrableOn_spitzer_posPart (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun s : ℝ ↦ (Real.exp (-q * s) / s) * ∫ ω, max 0 (L s ω) ∂P) (Ioi 0) volume := by
  have hΦ_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hψΦ := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hq.le
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (dyadicSpitzer_measurable P L q n).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      tendsto_dyadicSpitzer_ptwise h hq hΦ_pos hψΦ hs), ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ s in Ioi (0 : ℝ),
        ‖(Real.exp (-q * s) / s) * ∫ ω, max 0 (L s ω) ∂P‖ₑ) =
      ∫⁻ s in Ioi (0 : ℝ), liminf (fun n ↦ ENNReal.ofReal (dyadicSpitzer P L q n s)) atTop from
    setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (div_nonneg (Real.exp_nonneg _) hs.le)
        (integral_nonneg fun _ ↦ le_max_left (0 : ℝ) _))]
      exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_dyadicSpitzer_ptwise h hq hΦ_pos hψΦ hs)).liminf_eq).symm]
  refine (lintegral_liminf_le (u := atTop) (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun n s ↦ ENNReal.ofReal (dyadicSpitzer P L q n s))
    (fun n ↦ ENNReal.measurable_ofReal.comp (dyadicSpitzer_measurable P L q n))).trans_lt ?_
  have hlim := ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_integral_dyadicSpitzer h hq hΦ_pos hψΦ)).congr fun n ↦
      ofReal_integral_eq_lintegral_ofReal (integrableOn_dyadicSpitzer h hq hΦ_pos hψΦ n)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hs ↦ dyadicSpitzer_nonneg q n hs))
  rw [hlim.liminf_eq]; exact ENNReal.ofReal_lt_top

/-- **Unconditional continuous-time Spitzer expectation identity**: for any spectrally negative
Lévy process `L` with Laplace exponent `ψ` diverging at `+∞` and any `q > 0`,
`∫_0^∞ (e^{-q s} / s) * 𝔼[max 0 (L s)] ds = (laplaceRightInverse ψ q)⁻¹`. -/
theorem HasLaplaceExponent.spitzer_expectation_exp_eq_inv_laplaceRightInverse
    (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) :
    ∫ s in Ioi (0 : ℝ), (Real.exp (-q * s) / s) * ∫ ω, max 0 (L s ω) ∂P =
      (laplaceRightInverse ψ q)⁻¹ := by
  have hΦ_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hψΦ := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hq.le
  have hdiff {q' : ℝ} (hqq' : q < q') :
      (∫ s in Ioi (0 : ℝ), (Real.exp (-q * s) / s) * ∫ ω, max 0 (L s ω) ∂P) -
        (∫ s in Ioi (0 : ℝ), (Real.exp (-q' * s) / s) * ∫ ω, max 0 (L s ω) ∂P) =
        (laplaceRightInverse ψ q)⁻¹ - (laplaceRightInverse ψ q')⁻¹ := by
    have hq' : 0 < q' := hq.trans hqq'
    have hΦ'_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq'
    have hψΦ' := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hq'.le
    rw [← integral_sub (h.integrableOn_spitzer_posPart htop hq)
      (h.integrableOn_spitzer_posPart htop hq')]
    have hlim_sub : Tendsto (fun n ↦ ∫ s in Ioi (0 : ℝ),
        (dyadicSpitzer P L q n s - dyadicSpitzer P L q' n s)) atTop
        (𝓝 ((laplaceRightInverse ψ q)⁻¹ - (laplaceRightInverse ψ q')⁻¹)) := by
      have h1 := (tendsto_integral_dyadicSpitzer h hq hΦ_pos hψΦ).sub
        (tendsto_integral_dyadicSpitzer h hq' hΦ'_pos hψΦ')
      rw [h.integral_exp_neg_sSup_eq hq hΦ_pos hψΦ, h.integral_exp_neg_sSup_eq hq' hΦ'_pos hψΦ',
        one_div, one_div] at h1
      exact h1.congr fun n ↦ (integral_sub (integrableOn_dyadicSpitzer h hq hΦ_pos hψΦ n)
        (integrableOn_dyadicSpitzer h hq' hΦ'_pos hψΦ' n)).symm
    refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
      (fun s ↦ (q' - q) * (Real.exp (-q * s) * ∫ ω, sSup ((L · ω) '' Icc 0 (s + 1)) ∂P))
      (fun n ↦ ((dyadicSpitzer_measurable P L q n).sub
        (dyadicSpitzer_measurable P L q' n)).aestronglyMeasurable)
      ((integrableOn_exp_neg_sSup_add_one h hq hΦ_pos hψΦ).const_mul (q' - q)) (fun n ↦ ?_) ?_)
      hlim_sub
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      set r := dyadicGrid n s
      have hsr : s ≤ r := (dyadicGrid_bounds n hs.le).1; have hrp : 0 < r := hs.trans_le hsr
      have hnn : 0 ≤ ∫ ω, max 0 (L r ω) ∂P := integral_nonneg fun _ ↦ le_max_left (0 : ℝ) _
      dsimp only [Pi.sub_apply]
      rw [show dyadicSpitzer P L q n s - dyadicSpitzer P L q' n s =
          ((Real.exp (-q * r) - Real.exp (-q' * r)) / r) * ∫ ω, max 0 (L r ω) ∂P by
            simp only [dyadicSpitzer, r]; ring,
        Real.norm_of_nonneg (mul_nonneg (div_nonneg
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) hrp.le) hnn)]
      have hker : (Real.exp (-q * r) - Real.exp (-q' * r)) / r ≤ (q' - q) * Real.exp (-q * s) :=
        ((div_le_iff₀ hrp).mpr (by
          have h1 : Real.exp (-q * r) - Real.exp (-q' * r) =
              Real.exp (-q * r) * (1 - Real.exp (-((q' - q) * r))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
          rw [h1]; nlinarith [Real.exp_pos (-q * r), Real.add_one_le_exp (-((q' - q) * r))])).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by linarith))
      linarith [mul_le_mul hker (integral_posPart_dyadicGrid_le h hq hΦ_pos hψΦ n hs.le) hnn
        (mul_nonneg (by linarith) (Real.exp_nonneg _))]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (tendsto_dyadicSpitzer_ptwise h hq hΦ_pos hψΦ hs).sub
        (tendsto_dyadicSpitzer_ptwise h hq' hΦ'_pos hψΦ' hs)
  have hq_top : Tendsto (fun m : ℕ ↦ q + (m : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := q + 1))).congr fun _ ↦ by ring
  have hlim_f : Tendsto (fun m : ℕ ↦ ∫ s in Ioi (0 : ℝ),
      (Real.exp (-(q + (m : ℝ) + 1) * s) / s) * ∫ ω, max 0 (L s ω) ∂P) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ ∫ s in Ioi (0 : ℝ),
        (Real.exp (-(q + (m : ℝ) + 1) * s) / s) * ∫ ω, max 0 (L s ω) ∂P) atTop
        (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := tendsto_integral_of_dominated_convergence
      (fun s ↦ (Real.exp (-q * s) / s) * ∫ ω, max 0 (L s ω) ∂P)
      (fun m ↦ (h.integrableOn_spitzer_posPart htop (by positivity : 0 < q + (m : ℝ) + 1)).1)
      (h.integrableOn_spitzer_posPart htop hq) (fun m ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hsp : 0 < s := hs
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.exp_nonneg _) hs.le)
          (integral_nonneg fun _ ↦ le_max_left (0 : ℝ) _))]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])) hs.le)
          (integral_nonneg fun _ ↦ le_max_left (0 : ℝ) _))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          simpa using ((Real.tendsto_exp_atBot.comp
            ((tendsto_neg_atTop_atBot.comp hq_top).atBot_mul_const hs)).div_const s).mul_const
            (∫ ω, max 0 (L s ω) ∂P))
    simpa only [integral_zero] using h0
  have heq := tendsto_nhds_unique (tendsto_const_nhds.sub hlim_f)
    ((tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      ((tendsto_laplaceRightInverse_atTop htop).comp hq_top))).congr fun m ↦
      (hdiff (by linarith [Nat.cast_nonneg (α := ℝ) m])).symm)
  linarith

/-- **General power-law Spitzer expectation identity**: for a spectrally negative Lévy process `L`
with Laplace exponent `ψ` satisfying `ψ θ = q > 0` and a power-law small-time bound
`𝔼[max 0 (L s)] ≤ C * s ^ β` (`0 < β ≤ 1`), the `Exp(q)`-horizon running-supremum expectation
equals `∫_0^∞ (e^{-q s} / s) 𝔼[max 0 (L s)] ds`. -/
theorem spitzer_expectation_exp_of_rpow_bound (h : HasLaplaceExponent P L ψ)
    {q θ C β : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hC : ∀ s ∈ Ioc (0 : ℝ) 1, ∫ ω, max 0 (L s ω) ∂P ≤ C * s ^ β) :
    (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, sSup ((L · ω) '' Icc 0 t) ∂P) =
      ∫ s in Ioi (0 : ℝ), (Real.exp (-q * s) / s) * ∫ ω, max 0 (L s ω) ∂P := by
  have hC_nn : 0 ≤ C := by
    have h1 := hC 1 ⟨zero_lt_one, le_rfl⟩; rw [Real.one_rpow, mul_one] at h1
    exact (integral_nonneg fun _ ↦ le_max_left _ _).trans h1
  refine tendsto_nhds_unique (tendsto_integral_dyadicSpitzer h hq hθ hψθ)
    (tendsto_integral_of_dominated_convergence _
      (fun n ↦ (dyadicSpitzer_measurable P L q n).aestronglyMeasurable)
      (integrableOn_exp_neg_rpow_add_const hq hC_nn hβ0 hβ1) (fun n ↦ ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hs ↦
        tendsto_dyadicSpitzer_ptwise h hq hθ hψθ hs))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  set r := dyadicGrid n s
  have hsr : s ≤ r := (dyadicGrid_bounds n hs.le).1; have hrp : 0 < r := hs.trans_le hsr
  rw [Real.norm_of_nonneg (dyadicSpitzer_nonneg q n hs), dyadicSpitzer]
  have h1 : (Real.exp (-q * r) / r) * ∫ ω, max 0 (L r ω) ∂P ≤
      C * Real.exp (-q * r) * (r ^ (β - 1) + 2) :=
    (mul_le_mul_of_nonneg_left (integral_posPart_le_rpow_add_linear h.isLevyProcess
      (fun _ ht ↦ h.integrable_posPart ht) hβ0 hC hrp)
      (div_nonneg (Real.exp_nonneg _) hrp.le)).trans_eq <| by
        rw [show (Real.exp (-q * r) / r) * (C * (r ^ β + 2 * r)) =
            C * Real.exp (-q * r) * (r ^ β / r + 2 * (r / r)) by ring,
          show r ^ β / r = r ^ (β - 1) by rw [Real.rpow_sub hrp, Real.rpow_one],
          div_self hrp.ne', mul_one]
  exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
    hC_nn) (by linarith [Real.rpow_le_rpow_of_nonpos hs hsr (by linarith : β - 1 ≤ 0)])
    (add_nonneg (Real.rpow_nonneg hrp.le _) zero_le_two) (mul_nonneg hC_nn (Real.exp_nonneg _)))

/-- Combining `spitzer_expectation_exp_of_rpow_bound` with `integral_exp_neg_sSup_eq`: when `ψ`
diverges at `+∞` and `𝔼[max 0 (L s)] ≤ C * s ^ β` (`0 < β ≤ 1`),
`∫_0^∞ (e^{-q s} / s) 𝔼[max 0 (L s)] ds = (laplaceRightInverse ψ q)⁻¹`. -/
theorem spitzer_expectation_exp_eq_inv_laplaceRightInverse_of_rpow_bound
    (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop)
    {q C β : ℝ} (hq : 0 < q) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hC : ∀ s ∈ Ioc (0 : ℝ) 1, ∫ ω, max 0 (L s ω) ∂P ≤ C * s ^ β) :
    ∫ s in Ioi (0 : ℝ), (Real.exp (-q * s) / s) * ∫ ω, max 0 (L s ω) ∂P =
      (laplaceRightInverse ψ q)⁻¹ := by
  have hΦ_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hψΦ := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hq.le
  rw [← spitzer_expectation_exp_of_rpow_bound h hq hΦ_pos hψΦ hβ0 hβ1 hC,
    h.integral_exp_neg_sSup_eq hq hΦ_pos hψΦ, one_div]

/-- **Tonelli CDF identity on `(-∞, t]`**: for any measurable real random variable `Y` with
integrable positive part `max 0 (t - Y)`, `∫ x in Iic t, P.real {ω | Y ω ≤ x} = 𝔼[max 0 (t - Y)]`.
-/
theorem integral_Iic_prob_le_eq_integral_posPart [IsProbabilityMeasure P] {Y : Ω → ℝ} {t : ℝ}
    (hY : Measurable Y) (hint : Integrable (fun ω ↦ max 0 (t - Y ω)) P) :
    ∫ x in Iic t, P.real {ω | Y ω ≤ x} = ∫ ω, max 0 (t - Y ω) ∂P := by
  let Φ (p : Ω × ℝ) : ℝ≥0∞ := ({p : Ω × ℝ | Y p.1 ≤ p.2}).indicator (fun _ ↦ 1) p
  have hswap := lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Iic t))
    (f := fun ω x ↦ Φ (ω, x))
    ((measurable_const.indicator
      (measurableSet_le (hY.comp measurable_fst) measurable_snd)).aemeasurable)
  simp_rw [show ∀ ω, ∫⁻ x in Iic t, Φ (ω, x) = ENNReal.ofReal (max 0 (t - Y ω)) from fun ω ↦ by
      have hI : MeasurableSet {x : ℝ | Y ω ≤ x} := measurableSet_le measurable_const measurable_id
      rw [show (fun x ↦ Φ (ω, x)) = {x : ℝ | Y ω ≤ x}.indicator (fun _ ↦ 1) by
            ext x; by_cases hx : Y ω ≤ x <;> simp [Φ, hx],
        lintegral_indicator hI, Measure.restrict_restrict hI,
        show {x : ℝ | Y ω ≤ x} ∩ Iic t = Icc (Y ω) t from rfl, setLIntegral_const, one_mul,
        Real.volume_Icc]
      rcases le_total 0 (t - Y ω) with hle | hle
      · simp [max_eq_right hle]
      · simp [max_eq_left hle, ENNReal.ofReal_of_nonpos hle],
    show ∀ x, ∫⁻ ω, Φ (ω, x) ∂P = ENNReal.ofReal (P.real {ω | Y ω ≤ x}) from fun x ↦ by
      rw [show (fun ω ↦ Φ (ω, x)) = {ω | Y ω ≤ x}.indicator (fun _ ↦ 1) by
            ext ω; by_cases hω : Y ω ≤ x <;> simp [Φ, hω],
        lintegral_indicator (measurableSet_le hY measurable_const), setLIntegral_const, one_mul,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]] at hswap
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ le_max_left _ _)] at hswap
  have hmono : Monotone fun x : ℝ ↦ P.real {ω | Y ω ≤ x} := fun _ _ hab ↦
    measureReal_mono fun _ hω ↦ hω.trans hab
  have hint_x : IntegrableOn (fun x : ℝ ↦ P.real {ω | Y ω ≤ x}) (Iic t) volume :=
    ⟨hmono.measurable.aestronglyMeasurable, by
      rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Iic fun _ _ ↦
        Real.eNorm_eq_ofReal measureReal_nonneg, ← hswap]
      exact ENNReal.ofReal_lt_top⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_x
    (ae_of_all _ fun _ ↦ measureReal_nonneg)] at hswap
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ measureReal_nonneg)
    (integral_nonneg fun _ ↦ le_max_left _ _)).mp hswap.symm

/-- **Tonelli CDF identity on `[0, t]` for a.e. nonnegative random variables**: if `0 ≤ Y` a.e. and
`max 0 (t - Y)` is integrable with `0 ≤ t`, then
`∫ x in (0 : ℝ)..t, P.real {ω | Y ω ≤ x} = 𝔼[max 0 (t - Y)]`. -/
theorem integral_Icc_zero_prob_le_eq_integral_posPart [IsProbabilityMeasure P] {Y : Ω → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hY : Measurable Y) (hnn : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hint : Integrable (fun ω ↦ max 0 (t - Y ω)) P) :
    ∫ x in (0 : ℝ)..t, P.real {ω | Y ω ≤ x} = ∫ ω, max 0 (t - Y ω) ∂P := by
  rw [intervalIntegral.integral_of_le ht, ← integral_Iic_prob_le_eq_integral_posPart hY hint]
  have hzero : ∀ x ∈ Iio (0 : ℝ), P.real {ω | Y ω ≤ x} = 0 := fun x hx ↦ by
    have hnull : P {ω | Y ω ≤ x} = 0 :=
      measure_mono_null (fun ω (hω : Y ω ≤ x) ↦ not_le.mpr (hω.trans_lt hx)) (ae_iff.mp hnn)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hmono : Monotone fun x : ℝ ↦ P.real {ω | Y ω ≤ x} := fun _ _ hab ↦
    measureReal_mono fun _ hω ↦ hω.trans hab
  have hIoc : IntegrableOn (fun x : ℝ ↦ P.real {ω | Y ω ≤ x}) (Ioc 0 t) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
      hmono.measurable.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (Real.norm_of_nonneg measureReal_nonneg).trans_le (probReal_le_one _))
  have hIic0 : IntegrableOn (fun x : ℝ ↦ P.real {ω | Y ω ≤ x}) (Iic 0) volume :=
    (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun_ae (by
      rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx; exact (hzero x hx).symm)
  rw [show Iic t = Iic 0 ∪ Ioc 0 t from (Iic_union_Ioc_eq_Iic ht).symm,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hIic0 hIoc,
    show ∫ x in Iic (0 : ℝ), P.real {ω | Y ω ≤ x} = 0 by
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
      exact setIntegral_eq_zero_of_forall_eq_zero hzero,
    zero_add]

/-! ### Section 2: Resolvent (`q`-Potential) Density for Spectrally Negative Lévy Processes -/

/-- Canonical `q`-potential (resolvent) density of a spectrally negative Lévy process `L` at rate
`q` with right-inverse parameter `Φq`, evaluated at `x : ℝ`. -/
def resolventDensity (P : Measure Ω) (L : ℝ → Ω → ℝ) (q Φq x : ℝ) : ℝ :=
  (Φq / q) * Real.exp (-Φq * x) *
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ min 0 x
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P

/-- Unfolding identity for `ProbabilityTheory.resolventDensity`. -/
theorem resolventDensity_def (P : Measure Ω) (L : ℝ → Ω → ℝ) (q Φq x : ℝ) :
    resolventDensity P L q Φq x =
      (Φq / q) * Real.exp (-Φq * x) *
        ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ min 0 x
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P :=
  rfl

private def resolventDensityLt (P : Measure Ω) (L : ℝ → Ω → ℝ) (q Φq x : ℝ) : ℝ :=
  (Φq / q) * Real.exp (-Φq * x) *
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, (if sInf ((L · ω) '' Icc 0 t) < x
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P

/-- Nonnegativity of `resolventDensity` when `0 < q` and `0 < Φq`. -/
theorem resolventDensity_nonneg {q Φq : ℝ} (hq : 0 < q) (hΦq : 0 < Φq) (x : ℝ) :
    0 ≤ resolventDensity P L q Φq x := by
  rw [resolventDensity_def]
  exact mul_nonneg (mul_nonneg (div_nonneg hΦq.le hq.le) (Real.exp_nonneg _))
    (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by split_ifs <;> positivity))

private def expProb (r : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (r * Real.exp (-r * t)))

private lemma isProbabilityMeasure_expProb {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (expProb r) := ⟨by
  rw [expProb, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_const hr)
      (ae_of_all _ fun _ ↦ by positivity),
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) 0]
  simp [hr.ne']⟩

private lemma expProb_Ioi {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    expProb r (Ioi a) = ENNReal.ofReal (Real.exp (-r * a)) := by
  rw [expProb, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_self_of_subset_left (Ioi_subset_Ioi ha),
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) a).const_mul r)
      (ae_of_all _ fun _ ↦ by positivity),
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) a]
  congr 1; field_simp [hr.ne']

private lemma integral_expProb_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {f : ℝ → E} :
    ∫ t, f t ∂(expProb r) = ∫ t in Ioi (0 : ℝ), (r * Real.exp (-r * t)) • f t := by
  rw [expProb, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [ENNReal.toReal_ofReal (by positivity)]

private lemma integral_map_expProb_eq [IsProbabilityMeasure P] {q C : ℝ} (hq : 0 < q)
    {Y : Ω × ℝ → ℝ} (hYm : Measurable Y) {g : ℝ → ℝ} (hgm : Measurable g)
    (hgbd : ∀ x, ‖g x‖ ≤ C) :
    ∫ x, g x ∂((P.prod (expProb q)).map Y) =
      ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, g (Y (ω, t)) ∂P := by
  have := isProbabilityMeasure_expProb hq
  rw [integral_map hYm.aemeasurable hgm.aestronglyMeasurable,
    integral_prod_symm (fun p : Ω × ℝ ↦ g (Y p))
      (Integrable.of_bound (hgm.comp hYm).aestronglyMeasurable C (ae_of_all _ fun p ↦ hgbd _)),
    integral_expProb_eq hq]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [smul_eq_mul]

private lemma measureReal_map_expProb_eq [IsProbabilityMeasure P] {q : ℝ} (hq : 0 < q)
    {Y : Ω × ℝ → ℝ} (hYm : Measurable Y) {A : Set ℝ} (hA : MeasurableSet A) :
    ((P.prod (expProb q)).map Y).real A =
      ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * P.real {ω | Y (ω, t) ∈ A} := by
  have := isProbabilityMeasure_expProb hq
  have h1 := integral_map_expProb_eq (P := P) hq hYm
    (g := A.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hA) (C := 1)
    (fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [h1]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg _ ?_
  have hAt : MeasurableSet {ω | Y (ω, t) ∈ A} :=
    (hYm.comp (measurable_id.prodMk measurable_const)) hA
  rw [show (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Y (ω, t))) =
      {ω | Y (ω, t) ∈ A}.indicator (fun _ ↦ 1) by
        ext ω; by_cases hω : Y (ω, t) ∈ A <;> simp [hω],
    integral_indicator hAt, setIntegral_const, smul_eq_mul, mul_one]

private lemma expMeasure_map_sSup_eq (h : HasLaplaceExponent P L ψ)
    {q θ : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) :
    (P.prod (expProb q)).map (fun p : Ω × ℝ ↦ sSup ((L · p.1) '' Icc 0 (max p.2 0))) =
      expProb θ := by
  have := h.isProbabilityMeasure; have := isProbabilityMeasure_expProb hq
  have := isProbabilityMeasure_expProb hθ
  set M_e : Ω × ℝ → ℝ := fun p ↦ sSup ((L · p.1) '' Icc 0 (max p.2 0))
  have hMm : Measurable M_e := measurable_sSup_uncurry h.isLevyProcess
  have hpos_a {a : ℝ} (ha : 0 < a) :
      ((P.prod (expProb q)).map M_e) (Ioi a) = expProb θ (Ioi a) := by
    rw [expProb_Ioi hθ ha.le, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      measureReal_map_expProb_eq hq hMm measurableSet_Ioi,
      show (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * P.real {ω | M_e (ω, t) ∈ Ioi a}) =
        Real.exp (-θ * a) by
          rw [← h.integral_exp_neg_prob_sSup_gt_eq hq hθ hψθ ha]
          exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
            simp [M_e, max_eq_left ht.le]]
  have hIoi (a : ℝ) : ((P.prod (expProb q)).map M_e) (Ioi a) = expProb θ (Ioi a) := by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [Measure.map_apply hMm measurableSet_Ioi,
        show M_e ⁻¹' Ioi a = univ from eq_univ_iff_forall.mpr fun p ↦ ha.trans_le
          (sSup_Icc_nonneg h.isLevyProcess (le_max_right p.2 0) p.1), measure_univ,
        expProb, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi ha.le),
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_const hθ)
          (ae_of_all _ fun _ ↦ by positivity),
        integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0]
      simp [hθ.ne']
    · have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioi (1 / ((n : ℝ) + 1)) := by
        ext x; simp only [mem_Ioi, mem_iUnion]
        exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hx; ⟨n, hn⟩,
          fun ⟨_, hn⟩ ↦ lt_trans (by positivity) hn⟩
      have hmono : Monotone (fun n : ℕ ↦ Ioi (1 / ((n : ℝ) + 1))) := fun _ _ hmn ↦
        Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity) (by gcongr))
      rw [hU, hmono.measure_iUnion, hmono.measure_iUnion]
      exact iSup_congr fun n ↦ hpos_a (by positivity)
    · exact hpos_a ha
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [show Iic a = (Ioi a)ᶜ from compl_Ioi.symm, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, hIoi a]

private lemma expMeasure_map_L_eq_conv (h : HasLaplaceExponent P L ψ)
    {q θ : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) :
    (P.prod (expProb q)).map (fun p : Ω × ℝ ↦ L (max p.2 0) p.1) =
      (expProb θ) ∗ ((P.prod (expProb q)).map
        (fun p : Ω × ℝ ↦ sInf ((L · p.1) '' Icc 0 (max p.2 0)))) := by
  have := h.isProbabilityMeasure; have := isProbabilityMeasure_expProb hq
  have := isProbabilityMeasure_expProb hθ
  set ρ := P.prod (expProb q)
  set L_e : Ω × ℝ → ℝ := fun p ↦ L (max p.2 0) p.1
  set M_e : Ω × ℝ → ℝ := fun p ↦ sSup ((L · p.1) '' Icc 0 (max p.2 0))
  set I_e : Ω × ℝ → ℝ := fun p ↦ sInf ((L · p.1) '' Icc 0 (max p.2 0))
  have hLm := h.isLevyProcess.measurable_uncurry
  have hMm := measurable_sSup_uncurry h.isLevyProcess
  have hIm := measurable_sInf_uncurry h.isLevyProcess
  have hcf {Y : Ω × ℝ → ℝ} (hYm : Measurable Y) (ξ : ℝ) :
      charFun (ρ.map Y) ξ =
        ∫ t in Ioi (0 : ℝ), ((q * Real.exp (-q * t) : ℝ) : ℂ) *
          ∫ ω, Complex.exp (Complex.I * (ξ : ℂ) * (Y (ω, t) : ℂ)) ∂P := by
    rw [charFun_apply_real, integral_map hYm.aemeasurable (by fun_prop),
      integral_prod_symm (fun p : Ω × ℝ ↦ Complex.exp ((ξ : ℂ) * (Y p : ℂ) * Complex.I))
        (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
          rw [show (ξ : ℂ) * (Y p : ℂ) * Complex.I = ((ξ * Y p : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I])), integral_expProb_eq hq]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Complex.real_smul]; congr 1
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; congr 1; ring)
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_conv, ← expMeasure_map_sSup_eq h hq hθ hψθ, hcf hLm, hcf hMm, hcf hIm]
  have h1 : (∫ t in Ioi (0 : ℝ), ((q * Real.exp (-q * t) : ℝ) : ℂ) *
      ∫ ω, Complex.exp (Complex.I * (ξ : ℂ) * (L_e (ω, t) : ℂ)) ∂P) =
      ∫ t in Ioi (0 : ℝ), ((q * Real.exp (-q * t) : ℝ) : ℂ) *
        ∫ ω, Complex.exp (Complex.I * (ξ : ℂ) * (L t ω : ℂ)) ∂P :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [L_e, max_eq_left ht.le]
  have h2 : (∫ t in Ioi (0 : ℝ), ((q * Real.exp (-q * t) : ℝ) : ℂ) *
      ∫ ω, Complex.exp (Complex.I * (ξ : ℂ) * (M_e (ω, t) : ℂ)) ∂P) =
      ∫ t in Ioi (0 : ℝ), ((q * Real.exp (-q * t) : ℝ) : ℂ) *
        ∫ ω, Complex.exp (Complex.I * (ξ : ℂ) * ((sSup ((L · ω) '' Icc 0 t) : ℝ) : ℂ)) ∂P :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [M_e, max_eq_left ht.le]
  have h3 : (∫ t in Ioi (0 : ℝ), ((q * Real.exp (-q * t) : ℝ) : ℂ) *
      ∫ ω, Complex.exp (Complex.I * (ξ : ℂ) * (I_e (ω, t) : ℂ)) ∂P) =
      ∫ t in Ioi (0 : ℝ), ((q * Real.exp (-q * t) : ℝ) : ℂ) *
        ∫ ω, Complex.exp (Complex.I * (ξ : ℂ) * ((sInf ((L · ω) '' Icc 0 t) : ℝ) : ℂ)) ∂P :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [I_e, max_eq_left ht.le]
  rw [h1, h2, h3]
  exact h.isLevyProcess.wienerHopf_charFun_factorization hq ξ

private lemma ae_measure_singleton_zero (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∀ᵐ x ∂volume, ν {x} = 0 := by
  let F (p : ℝ × ℝ) : ℝ≥0∞ := ({q : ℝ × ℝ | q.1 = q.2}).indicator (fun _ ↦ 1) p
  have hFm : Measurable F :=
    measurable_const.indicator (measurableSet_eq_fun measurable_fst measurable_snd)
  have h1 (x : ℝ) : ∫⁻ z, F (z, x) ∂ν = ν {x} := by
    rw [show (fun z ↦ F (z, x)) = ({x} : Set ℝ).indicator (fun _ ↦ 1) by
          ext z; by_cases hz : z = x <;> simp [F, hz],
      lintegral_indicator (measurableSet_singleton x), setLIntegral_const, one_mul]
  have hzero : ∫⁻ x : ℝ, ν {x} = 0 := by
    simp_rw [← h1]
    rw [lintegral_lintegral_swap (μ := volume) (ν := ν) (f := fun x z ↦ F (z, x))
      (hFm.comp measurable_swap).aemeasurable]
    refine (lintegral_eq_zero_iff (hFm.lintegral_prod_right')).mpr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [show (fun x ↦ F (z, x)) = ({z} : Set ℝ).indicator (fun _ ↦ 1) by
          ext x; by_cases hx : x = z
          · subst hx; simp [F]
          · simp [F, Ne.symm hx, hx],
      lintegral_indicator (measurableSet_singleton z), setLIntegral_const, Real.volume_singleton,
      mul_zero]
  have hmeas : Measurable fun x : ℝ ↦ ν {x} := by
    convert hFm.lintegral_prod_left' (μ := ν) using 1; ext x; exact (h1 x).symm
  exact (lintegral_eq_zero_iff hmeas).mp hzero

private lemma expProb_conv_eq_withDensity {θ : ℝ} (hθ : 0 < θ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν (Ioi 0) = 0) :
    (expProb θ) ∗ ν =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (θ * Real.exp (-θ * x) *
        ∫ z, (if z ≤ min 0 x then Real.exp (θ * z) else 0) ∂ν)) := by
  have := isProbabilityMeasure_expProb hθ
  have hν_ae : ∀ᵐ z ∂ν, z ≤ 0 := by
    rw [ae_iff]; exact measure_mono_null (fun z hz ↦ not_le.mp hz) hν
  let d_lt (x : ℝ) : ℝ := θ * Real.exp (-θ * x) * ∫ z, (if z < x then Real.exp (θ * z) else 0) ∂ν
  let d_le (x : ℝ) : ℝ :=
    θ * Real.exp (-θ * x) * ∫ z, (if z ≤ min 0 x then Real.exp (θ * z) else 0) ∂ν
  have hd_lt_int (x : ℝ) : Integrable (fun z : ℝ ↦ if z < x then Real.exp (θ * z) else 0) ν :=
    Integrable.of_bound
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).ite
        (measurableSet_lt measurable_id measurable_const) measurable_const).aestronglyMeasurable
      (max 1 (Real.exp (θ * x))) (ae_of_all _ fun z ↦ by
        split_ifs with hz
        · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le hθ.le)).trans
            (le_max_right _ _)
        · simp)
  have h_ae_eq :
      (fun x ↦ ENNReal.ofReal (d_lt x)) =ᵐ[volume] (fun x ↦ ENNReal.ofReal (d_le x)) := by
    filter_upwards [ae_measure_singleton_zero ν] with x hx
    congr 1; dsimp only [d_lt, d_le]; congr 1
    refine integral_congr_ae ?_
    have hx_ae : ∀ᵐ z ∂ν, z ≠ x := by
      rw [ae_iff]; exact measure_mono_null (fun z hz ↦ by simpa using hz) hx
    filter_upwards [hν_ae, hx_ae] with z hz0 hzx
    have hiff : z < x ↔ z ≤ min 0 x := by
      simp only [le_min_iff, hz0, true_and]; exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hzx⟩
    by_cases h : z < x
    · simp only [h, ite_true, hiff.mp h]
    · simp only [h, ite_false, show ¬(z ≤ min 0 x) from fun h' ↦ h (hiff.mpr h')]
  refine Measure.ext fun A hA ↦ ?_
  have haddm : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  rw [Measure.conv, Measure.map_apply haddm hA, ← lintegral_indicator_one (haddm hA),
    lintegral_prod_symm (fun p : ℝ × ℝ ↦ ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' A).indicator 1 p)
      (measurable_const.indicator (haddm hA)).aemeasurable]
  have hstep1 (z : ℝ) :
      ∫⁻ y, ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' A).indicator 1 (y, z) ∂(expProb θ) =
        ∫⁻ x in A, ({x : ℝ | z < x}).indicator
          (fun x ↦ ENNReal.ofReal (θ * Real.exp (-θ * (x - z)))) x := by
    have hslice_m : Measurable (fun y : ℝ ↦
        ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' A).indicator (1 : ℝ × ℝ → ℝ≥0∞) (y, z)) :=
      (measurable_const.indicator (haddm hA)).comp (measurable_id.prodMk measurable_const)
    rw [expProb, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hslice_m]
    simp only [Pi.mul_apply]
    have hrew : ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (θ * Real.exp (-θ * y)) *
          ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' A).indicator (1 : ℝ × ℝ → ℝ≥0∞) (y, z) =
        ∫⁻ y : ℝ, (Ioi (0 : ℝ)).indicator (fun y ↦ ENNReal.ofReal (θ * Real.exp (-θ * y)) *
          A.indicator 1 (y + z)) y := by
      rw [lintegral_indicator measurableSet_Ioi]
      exact setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        by_cases hy : y + z ∈ A <;> simp [hy]
    rw [hrew, ← lintegral_sub_right_eq_self _ z, ← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A <;> by_cases hzx : z < x
    · simp [Set.indicator_of_mem, sub_pos.mpr hzx, hzx, hx]
    · simp [Set.indicator_of_notMem, show ¬(0 < x - z) from fun h ↦ hzx (sub_pos.mp h), hzx, hx]
    · simp [Set.indicator_of_notMem, hx]
    · simp [Set.indicator_of_notMem, hx]
  simp_rw [hstep1]
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦
      ({q : ℝ × ℝ | q.1 < q.2}).indicator
        (fun q ↦ ENNReal.ofReal (θ * Real.exp (-θ * (q.2 - q.1)))) p) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_snd.sub measurable_fst))))).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  rw [lintegral_lintegral_swap (μ := ν) (ν := volume.restrict A)
    (f := fun z x ↦ ({x : ℝ | z < x}).indicator
      (fun x ↦ ENNReal.ofReal (θ * Real.exp (-θ * (x - z)))) x)
    (by convert hF_meas.aemeasurable using 1; ext ⟨z, x⟩; by_cases hzx : z < x <;> simp [hzx]),
    withDensity_apply _ hA]
  refine (setLIntegral_congr_fun hA fun x _ ↦ ?_).trans
    (lintegral_congr_ae (ae_restrict_of_ae h_ae_eq))
  have hlm : Measurable (fun z : ℝ ↦ ENNReal.ofReal (if z < x then Real.exp (θ * z) else 0)) :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)).ite
      (measurableSet_lt measurable_id measurable_const) measurable_const)
  rw [show ∫⁻ z, ({x : ℝ | z < x}).indicator
        (fun x ↦ ENNReal.ofReal (θ * Real.exp (-θ * (x - z)))) x ∂ν =
      ENNReal.ofReal (θ * Real.exp (-θ * x)) *
        ∫⁻ z, ENNReal.ofReal (if z < x then Real.exp (θ * z) else 0) ∂ν by
    rw [← lintegral_const_mul _ hlm]
    refine lintegral_congr fun z ↦ ?_
    by_cases hzx : z < x
    · rw [indicator_of_mem (show x ∈ {y : ℝ | z < y} from hzx),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ θ * Real.exp (-θ * x))]
      congr 1; simp only [hzx, ite_true]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    · simp [hzx],
    ← ofReal_integral_eq_lintegral_ofReal (hd_lt_int x)
      (ae_of_all _ fun z ↦ by dsimp only; split_ifs <;> positivity),
    ← ENNReal.ofReal_mul (by positivity)]

private lemma resolventDensity_eq_withDensity_density (h : HasLaplaceExponent P L ψ)
    {q θ : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) :
    (P.prod (expProb q)).map (fun p : Ω × ℝ ↦ L (max p.2 0) p.1) =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (q * resolventDensity P L q θ x)) ∧
    Measurable (fun x : ℝ ↦ resolventDensity P L q θ x) := by
  have := h.isProbabilityMeasure; have := isProbabilityMeasure_expProb hq
  set ρ := P.prod (expProb q)
  set I_e : Ω × ℝ → ℝ := fun p ↦ sInf ((L · p.1) '' Icc 0 (max p.2 0))
  have hIm : Measurable I_e := measurable_sInf_uncurry h.isLevyProcess
  have hν : (ρ.map I_e) (Ioi 0) = 0 := by
    rw [Measure.map_apply hIm measurableSet_Ioi,
      show I_e ⁻¹' Ioi 0 = ∅ from eq_empty_iff_forall_notMem.mpr fun p hp ↦
        not_lt_of_ge (sInf_Icc_nonpos h.isLevyProcess (le_max_right p.2 0) p.1) hp, measure_empty]
  have hpt (x : ℝ) : q * resolventDensity P L q θ x =
      θ * Real.exp (-θ * x) *
        ∫ z, (if z ≤ min 0 x then Real.exp (θ * z) else 0) ∂(ρ.map I_e) := by
    rw [resolventDensity_def, show q * ((θ / q) * Real.exp (-θ * x) *
        ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ min 0 x
            then Real.exp (θ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) =
        θ * Real.exp (-θ * x) * ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ min 0 x
            then Real.exp (θ * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P by field_simp [hq.ne']]
    congr 1
    rw [integral_map_expProb_eq hq hIm
      (g := fun z : ℝ ↦ if z ≤ min 0 x then Real.exp (θ * z) else 0)
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).ite
        (measurableSet_le measurable_id measurable_const) measurable_const) (C := 1) (fun z ↦ by
          split_ifs with hz
          · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
            exact mul_nonpos_of_nonneg_of_nonpos hθ.le (hz.trans (min_le_left 0 x))
          · simp)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [I_e, max_eq_left ht.le]
  refine ⟨?_, ?_⟩
  · rw [expMeasure_map_L_eq_conv h hq hθ hψθ, expProb_conv_eq_withDensity hθ hν]
    congr 1; ext x; rw [hpt x]
  · have hmeas_q : Measurable (fun x : ℝ ↦ q * resolventDensity P L q θ x) := by
      simp_rw [hpt]
      refine (by fun_prop : Measurable fun x : ℝ ↦ θ * Real.exp (-θ * x)).mul ?_
      have hm : Measurable (fun p : ℝ × ℝ ↦
          if p.1 ≤ min 0 p.2 then Real.exp (θ * p.1) else 0) :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).ite
          (measurableSet_le measurable_fst (measurable_const.min measurable_snd)) measurable_const
      refine measurable_integral_of_nonneg hm (fun p ↦ by split_ifs <;> positivity) fun x ↦
        Integrable.of_bound (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          1 (ae_of_all _ fun z ↦ by
            dsimp only [Function.comp_apply]; split_ifs with hz
            · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
              exact mul_nonpos_of_nonneg_of_nonpos hθ.le (hz.trans (min_le_left 0 x))
            · simp)
    convert hmeas_q.const_mul q⁻¹ using 1; ext x; field_simp [hq.ne']

/-- **Exponential-horizon resolvent convolution formula**: for a spectrally negative Lévy process
`L` with Laplace exponent `ψ` diverging at `+∞`, `q > 0`, and any bounded measurable test function
`h_test : ℝ → ℝ`, the `Exp(q)`-horizon expectation of `h_test (L t)` is given by integrating
`h_test` against `q * resolventDensity P L q (laplaceRightInverse ψ q)`. -/
theorem HasLaplaceExponent.integral_exp_neg_prob_L_eq_convolution (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q)
    {h_test : ℝ → ℝ} (hm : Measurable h_test) (hbd : ∃ C, ∀ x, |h_test x| ≤ C) :
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, h_test (L t ω) ∂P =
      ∫ x : ℝ, h_test x * (laplaceRightInverse ψ q * Real.exp (-laplaceRightInverse ψ q * x) *
        ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ min 0 x
            then Real.exp (laplaceRightInverse ψ q * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) := by
  have := h.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hbd; set Φq := laplaceRightInverse ψ q
  have hΦ_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hψΦ := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hq.le
  obtain ⟨hlaw, hrm⟩ := resolventDensity_eq_withDensity_density h hq hΦ_pos hψΦ
  have hlhs : ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, h_test (L t ω) ∂P =
      ∫ x, h_test x ∂((P.prod (expProb q)).map (fun p : Ω × ℝ ↦ L (max p.2 0) p.1)) := by
    rw [integral_map_expProb_eq (P := P) hq h.isLevyProcess.measurable_uncurry hm (C := C)
      (fun x ↦ by simpa [Real.norm_eq_abs] using hC x)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [max_eq_left ht.le]
  have hdm : Measurable fun x : ℝ ↦ ENNReal.ofReal (q * resolventDensity P L q Φq x) :=
    ENNReal.measurable_ofReal.comp (hrm.const_mul q)
  rw [hlhs, hlaw, integral_withDensity_eq_integral_toReal_smul hdm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg hq.le (resolventDensity_nonneg hq hΦ_pos x)),
    smul_eq_mul, mul_comm, resolventDensity_def]
  congr 1; rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hq.ne']

/-- Strict positivity of `deriv ψ (laplaceRightInverse ψ q)` and differentiability of
`laplaceRightInverse ψ` at every `q > 0`. -/
theorem HasLaplaceExponent.hasDerivAt_laplaceRightInverse (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) :
    0 < deriv ψ (laplaceRightInverse ψ q) ∧
      HasDerivAt (laplaceRightInverse ψ) (deriv ψ (laplaceRightInverse ψ q))⁻¹ q := by
  set Φq := laplaceRightInverse ψ q
  have hΦ_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hψΦ := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hq.le
  have hψ_diff : HasDerivAt ψ (deriv ψ Φq) Φq :=
    ((h.analyticOnNhd_psi Φq hΦ_pos).differentiableAt).hasDerivAt
  have hslope_le : ∀ w > Φq, q / Φq ≤ (ψ w - ψ Φq) / (w - Φq) := fun w hw ↦ by
    have hw0 : 0 < w := hΦ_pos.trans hw
    have hconv := h.convexOn_psi.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
      (show w ∈ Ici 0 from hw0.le) (sub_nonneg.mpr ((div_le_one hw0).mpr hw.le))
      (div_nonneg hΦ_pos.le hw0.le) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, h.psi_zero] at hconv
    rw [show Φq / w * w = Φq by field_simp [hw0.ne']] at hconv
    have hmul : w * ψ Φq ≤ Φq * ψ w := by
      have h1 := mul_le_mul_of_nonneg_left hconv hw0.le
      have hrew : w * (Φq / w * ψ w) = Φq * ψ w := by field_simp [hw0.ne']
      linarith
    rw [hψΦ, div_le_div_iff₀ hΦ_pos (sub_pos.mpr hw)]; nlinarith [hψΦ]
  have hderiv_pos : 0 < deriv ψ Φq := (div_pos hq hΦ_pos).trans_le <| by
    have htend : Tendsto (fun w : ℝ ↦ (ψ w - ψ Φq) / (w - Φq)) (𝓝[>] Φq) (𝓝 (deriv ψ Φq)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hψ_diff).mono_left
        (nhdsWithin_mono Φq (fun _ (hw : _ ∈ Ioi Φq) ↦ ne_of_gt hw))).congr fun w ↦ by
          simp [slope_def_field]
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun w hw ↦ hslope_le w hw)
  have hΦ_cont : ContinuousAt (laplaceRightInverse ψ) q :=
    ContinuousOn.continuousAt
      (continuousOn_laplaceRightInverse h.convexOn_psi h.continuousOn_psi h.psi_zero htop)
      (Ici_mem_nhds hq)
  exact ⟨hderiv_pos, hψ_diff.of_local_left_inverse hΦ_cont hderiv_pos.ne'
    (Filter.eventually_of_mem (Ioi_mem_nhds hq) fun r hr ↦
      psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hr.le)⟩

/-- Strict positivity of `deriv (laplaceRightInverse ψ) q` for every `q > 0`. -/
theorem HasLaplaceExponent.deriv_laplaceRightInverse_pos (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) :
    0 < deriv (laplaceRightInverse ψ) q := by
  obtain ⟨hpos, hderiv⟩ := h.hasDerivAt_laplaceRightInverse htop hq
  rw [hderiv.deriv]; exact inv_pos.mpr hpos

/-- **Explicit positive half-line resolvent density formula**: for a spectrally negative Lévy
process `L` with Laplace exponent `ψ` diverging at `+∞`, `q > 0`, and `x > 0`,
`resolventDensity P L q (Φ q) x = Φ'(q) * exp (-Φ(q) * x)`. -/
theorem HasLaplaceExponent.resolventDensity_of_pos (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    resolventDensity P L q (laplaceRightInverse ψ q) x =
      deriv (laplaceRightInverse ψ) q * Real.exp (-laplaceRightInverse ψ q * x) := by
  set Φq := laplaceRightInverse ψ q
  have hΦ_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hψΦ := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hq.le
  obtain ⟨hd_pos, hΦ_deriv⟩ := h.hasDerivAt_laplaceRightInverse htop hq
  let G (w : ℝ) : ℝ :=
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, Real.exp (w * sInf ((L · ω) '' Icc 0 t)) ∂P
  have hG_cont : ContinuousAt G Φq :=
    (h.isLevyProcess.analyticOnNhd_laplace_sInf_exp hq Φq hΦ_pos).continuousAt
  have hψ_diff : HasDerivAt ψ (deriv ψ Φq) Φq :=
    ((h.analyticOnNhd_psi Φq hΦ_pos).differentiableAt).hasDerivAt
  have hG_lim : Tendsto G (𝓝[≠] Φq) (𝓝 ((q / Φq) * (deriv ψ Φq)⁻¹)) := by
    have hslope : Tendsto (fun w : ℝ ↦ (ψ w - ψ Φq) / (w - Φq)) (𝓝[≠] Φq) (𝓝 (deriv ψ Φq)) :=
      (hasDerivAt_iff_tendsto_slope.mp hψ_diff).congr fun w ↦ by simp [slope_def_field]
    refine ((hslope.inv₀ hd_pos.ne').const_mul (q / Φq)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hΦ_pos), self_mem_nhdsWithin] with w hw hne
    dsimp only [G]; rw [h.laplace_sInf_exp_eq htop hq hw hne, inv_div, hψΦ]
  have hG_val : G Φq = (q / Φq) * deriv (laplaceRightInverse ψ) q := by
    rw [hΦ_deriv.deriv]
    exact tendsto_nhds_unique (hG_cont.tendsto.mono_left nhdsWithin_le_nhds) hG_lim
  rw [resolventDensity_def, min_eq_left hx.le,
    show (∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ 0
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) = G Φq from
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg _ (integral_congr_ae
        (ae_of_all _ fun ω ↦ by
          dsimp only; rw [ite_eq_left_iff]
          exact fun hn ↦ absurd (sInf_Icc_nonpos h.isLevyProcess ht.le ω) hn)), hG_val]
  calc Φq / q * Real.exp (-Φq * x) * (q / Φq * deriv (laplaceRightInverse ψ) q)
      = (Φq / q * (q / Φq)) * (deriv (laplaceRightInverse ψ) q * Real.exp (-Φq * x)) := by ring
    _ = deriv (laplaceRightInverse ψ) q * Real.exp (-Φq * x) := by
        rw [div_mul_div_cancel₀ hq.ne', div_self hΦ_pos.ne', one_mul]

private lemma prob_L_exp_lt_neg_add_resolventDensityLt_and_le (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    ((∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | L t ω < -u}) +
        (laplaceRightInverse ψ q)⁻¹ * resolventDensityLt P L q (laplaceRightInverse ψ q) (-u) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) < -u}) ∧
    ((∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | L t ω < -u}) +
        (laplaceRightInverse ψ q)⁻¹ * resolventDensity P L q (laplaceRightInverse ψ q) (-u) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) ≤ -u}) := by
  have := h.isProbabilityMeasure; have := isProbabilityMeasure_expProb hq
  set Φq := laplaceRightInverse ψ q
  have hΦ_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hψΦ := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hq.le
  have := isProbabilityMeasure_expProb hΦ_pos
  set ρ := P.prod (expProb q); set L_e : Ω × ℝ → ℝ := fun p ↦ L (max p.2 0) p.1
  set I_e : Ω × ℝ → ℝ := fun p ↦ sInf ((L · p.1) '' Icc 0 (max p.2 0))
  have hLm := h.isLevyProcess.measurable_uncurry
  have hIm := measurable_sInf_uncurry h.isLevyProcess
  have haddm : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hexp_m : Measurable (fun z : ℝ ↦ Real.exp (Φq * z)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hqΦ : q * Φq⁻¹ * (Φq / q) = 1 := by
    rw [div_eq_mul_inv, show q * Φq⁻¹ * (Φq * q⁻¹) = (Φq⁻¹ * Φq) * (q * q⁻¹) by ring,
      inv_mul_cancel₀ hΦ_pos.ne', mul_inv_cancel₀ hq.ne', one_mul]
  have hL_meas : (ρ.map L_e) (Iio (-u)) =
      ∫⁻ z, ENNReal.ofReal (if z < -u then 1 - Real.exp (Φq * u) * Real.exp (Φq * z) else 0)
        ∂(ρ.map I_e) := by
    rw [expMeasure_map_L_eq_conv h hq hΦ_pos hψΦ, Measure.conv,
      Measure.map_apply haddm measurableSet_Iio,
      ← lintegral_indicator_one (haddm measurableSet_Iio),
      lintegral_prod_symm (fun p : ℝ × ℝ ↦ ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iio (-u)).indicator 1 p)
        (measurable_const.indicator (haddm measurableSet_Iio)).aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    rw [show ∫⁻ y, ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iio (-u)).indicator 1 (y, z) ∂(expProb Φq) =
        expProb Φq (Iio (-u - z)) by
      rw [show (fun y ↦ ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iio (-u)).indicator (1 : ℝ × ℝ → ℝ≥0∞)
            (y, z)) = (Iio (-u - z)).indicator 1 by
          ext y; by_cases hy : y + z < -u
          · rw [indicator_of_mem hy, indicator_of_mem (show y < -u - z by linarith)]; rfl
          · rw [indicator_of_notMem hy, indicator_of_notMem (show ¬(y < -u - z) by linarith)],
        lintegral_indicator_one measurableSet_Iio]]
    split_ifs with hz
    · rw [expProb, withDensity_apply _ measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio,
        show Iio (-u - z) ∩ Ioi 0 = Ioo 0 (-u - z) by ext y; simp [and_comm],
        ← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_exp_neg_const hΦ_pos).mono_set Ioo_subset_Ioi_self)
          (ae_of_all _ fun _ ↦ by positivity),
        setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : 0 ≤ -u - z),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ -Real.exp (-Φq * y))
          (fun y _ ↦ (((hasDerivAt_id y).const_mul (-Φq)).exp.neg).congr_deriv (by dsimp; ring))
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
      congr 1; rw [mul_zero, Real.exp_zero, show Real.exp (-Φq * (-u - z)) =
        Real.exp (Φq * u) * Real.exp (Φq * z) by rw [← Real.exp_add]; congr 1; ring]; ring
    · rw [expProb, withDensity_apply _ measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio,
        show Iio (-u - z) ∩ Ioi 0 = ∅ by
          ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false,
            not_and]; intro h1 h2; linarith, setLIntegral_empty, ENNReal.ofReal_zero]
  have h1_int : Integrable (fun z : ℝ ↦ if z < -u then (1 : ℝ) else 0) (ρ.map I_e) :=
    Integrable.of_bound (measurable_const.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by split_ifs <;> simp)
  have hexp_bd {A : Set ℝ} [DecidablePred (· ∈ A)] (hA : ∀ z ∈ A, z ≤ -u) (z : ℝ) :
      ‖if z ∈ A then Real.exp (Φq * z) else 0‖ ≤ 1 := by
    split_ifs with hz
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]; nlinarith [hA z hz]
    · simp
  have h2_int : Integrable (fun z : ℝ ↦ if z < -u then Real.exp (Φq * z) else 0) (ρ.map I_e) :=
    Integrable.of_bound (hexp_m.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const).aestronglyMeasurable 1
      (ae_of_all _ (hexp_bd (A := Iio (-u)) fun _ h ↦ h.le))
  have hle_int : Integrable (fun z : ℝ ↦ if z ≤ -u then Real.exp (Φq * z) else 0) (ρ.map I_e) :=
    Integrable.of_bound (hexp_m.ite (measurableSet_le measurable_id measurable_const)
      measurable_const).aestronglyMeasurable 1 (ae_of_all _ (hexp_bd (A := Iic (-u)) fun _ h ↦ h))
  have hdiff_nn : ∀ z : ℝ, 0 ≤ if z < -u then 1 - Real.exp (Φq * u) * Real.exp (Φq * z) else 0 :=
    fun z ↦ by split_ifs with hz
               · rw [← Real.exp_add, sub_nonneg, Real.exp_le_one_iff]; nlinarith
               · exact le_rfl
  have hL_real : (ρ.map L_e).real (Iio (-u)) = (ρ.map I_e).real (Iio (-u)) -
      Real.exp (Φq * u) * ∫ z, (if z < -u then Real.exp (Φq * z) else 0) ∂(ρ.map I_e) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
        (Integrable.congr (h1_int.sub (h2_int.const_mul (Real.exp (Φq * u))))
          (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; split_ifs <;> simp))
        (ae_of_all _ hdiff_nn)] at hL_meas
    have heq := congrArg ENNReal.toReal hL_meas
    rw [ENNReal.toReal_ofReal (integral_nonneg hdiff_nn), ← measureReal_def] at heq
    rw [heq, show (fun z : ℝ ↦ if z < -u then 1 - Real.exp (Φq * u) * Real.exp (Φq * z) else 0) =
        fun z ↦ (if z < -u then (1 : ℝ) else 0) -
          Real.exp (Φq * u) * (if z < -u then Real.exp (Φq * z) else 0) by
          ext z; split_ifs <;> ring,
      integral_sub h1_int (h2_int.const_mul _), integral_const_mul]
    congr 1
    rw [show (fun z : ℝ ↦ if z < -u then (1 : ℝ) else 0) = (Iio (-u)).indicator (fun _ ↦ 1) by
          ext z; by_cases hz : z < -u <;> simp [hz],
      integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one]
  have hprob_eq {Y : Ω × ℝ → ℝ} (hYm : Measurable Y) (A : Set ℝ) (hA : MeasurableSet A) :
      (ρ.map Y).real A =
        q * ∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | Y (ω, t) ∈ A} := by
    rw [measureReal_map_expProb_eq hq hYm hA, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hI_prob (A : Set ℝ) (hA : MeasurableSet A) : (ρ.map I_e).real A =
      q * ∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) ∈ A} := by
    rw [hprob_eq hIm A hA]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [max_eq_left ht.le]
  have hexp_map {A : Set ℝ} [DecidablePred (· ∈ A)] (hAm : MeasurableSet A) (hA : ∀ z ∈ A, z ≤ -u) :
      ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ∈ A
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P =
      ∫ z, (if z ∈ A then Real.exp (Φq * z) else 0) ∂(ρ.map I_e) := by
    rw [integral_map_expProb_eq hq hIm (g := fun z ↦ if z ∈ A then Real.exp (Φq * z) else 0)
      (hexp_m.ite hAm measurable_const) (C := 1) (hexp_bd hA)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [max_eq_left ht.le]
  have hlt_map := hexp_map (A := Iio (-u)) measurableSet_Iio fun _ h ↦ h.le
  have hle_map := hexp_map (A := Iic (-u)) measurableSet_Iic fun _ h ↦ h
  have hI_lt := hI_prob (Iio (-u)) measurableSet_Iio
  have hI_le := hI_prob (Iic (-u)) measurableSet_Iic
  simp only [mem_Iio, mem_Iic] at hlt_map hle_map hI_lt hI_le
  have hlt_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | L t ω < -u}) +
      Φq⁻¹ * resolventDensityLt P L q Φq (-u) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) < -u} := by
    have h1 : (ρ.map L_e).real (Iio (-u)) =
        q * ∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | L t ω < -u} := by
      rw [hprob_eq hLm (Iio (-u)) measurableSet_Iio]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [max_eq_left ht.le]
    have h3 : q * (Φq⁻¹ * resolventDensityLt P L q Φq (-u)) =
        Real.exp (Φq * u) * ∫ z, (if z < -u then Real.exp (Φq * z) else 0) ∂(ρ.map I_e) := by
      rw [resolventDensityLt, hlt_map, show -Φq * -u = Φq * u by ring]
      linear_combination (Real.exp (Φq * u) *
        ∫ z, (if z < -u then Real.exp (Φq * z) else 0) ∂(ρ.map I_e)) * hqΦ
    exact mul_left_cancel₀ hq.ne' (by linarith)
  refine ⟨hlt_eq, ?_⟩
  have hdiff : q * (Φq⁻¹ * resolventDensity P L q Φq (-u) -
      Φq⁻¹ * resolventDensityLt P L q Φq (-u)) = (ρ.map I_e).real {-u} := by
    set J_le := ∫ z, (if z ≤ -u then Real.exp (Φq * z) else 0) ∂(ρ.map I_e)
    set J_lt := ∫ z, (if z < -u then Real.exp (Φq * z) else 0) ∂(ρ.map I_e)
    have halg : q * (Φq⁻¹ * ((Φq / q) * Real.exp (-Φq * -u) * J_le) -
        Φq⁻¹ * ((Φq / q) * Real.exp (-Φq * -u) * J_lt)) = Real.exp (Φq * u) * (J_le - J_lt) := by
      rw [show -Φq * -u = Φq * u by ring]
      linear_combination Real.exp (Φq * u) * (J_le - J_lt) * hqΦ
    rw [resolventDensity_def, resolventDensityLt, min_eq_right (by linarith : -u ≤ 0),
      hle_map, hlt_map, halg, show J_le - J_lt = (ρ.map I_e).real {-u} * Real.exp (-Φq * u) by
        rw [← integral_sub hle_int h2_int,
          show (fun z : ℝ ↦ (if z ≤ -u then Real.exp (Φq * z) else 0) -
              (if z < -u then Real.exp (Φq * z) else 0)) =
            ({-u} : Set ℝ).indicator (fun _ ↦ Real.exp (-Φq * u)) by
              ext z; rcases lt_trichotomy z (-u) with hlt | heq | hgt
              · simp [hlt, hlt.le, hlt.ne]
              · simp [heq, mul_neg, neg_mul]
              · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne'],
          integral_indicator (measurableSet_singleton (-u)), setIntegral_const, smul_eq_mul],
      mul_left_comm, ← Real.exp_add, show Φq * u + -Φq * u = 0 by ring, Real.exp_zero, mul_one]
  have hunion :
      (ρ.map I_e).real (Iio (-u)) + (ρ.map I_e).real {-u} = (ρ.map I_e).real (Iic (-u)) := by
    rw [← measureReal_union (disjoint_left.mpr fun z h1 h2 ↦ (ne_of_lt h1) h2)
      (measurableSet_singleton (-u)), show Iio (-u) ∪ {-u} = Iic (-u) by
        ext z; simp [le_iff_lt_or_eq]]
  have hlt_q := congrArg (fun x ↦ q * x) hlt_eq
  exact mul_left_cancel₀ hq.ne' (by linarith)

/-- **Negative half-line cancellation identity**: for a spectrally negative Lévy process `L` with
Laplace exponent `ψ` diverging at `+∞`, `q > 0`, and `u > 0`,
`(∫_0^∞ e^{-q t} P(L_t < -u) dt) + Φ(q)⁻¹ * resolventDensity P L q (Φ q) (-u) =
∫_0^∞ e^{-q t} P(inf_{[0,t]} L ≤ -u) dt`. -/
theorem HasLaplaceExponent.prob_L_exp_lt_neg_add_resolventDensity (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | L t ω < -u}) +
        (laplaceRightInverse ψ q)⁻¹ * resolventDensity P L q (laplaceRightInverse ψ q) (-u) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) ≤ -u} :=
  (prob_L_exp_lt_neg_add_resolventDensityLt_and_le h htop hq hu).2

/-- Concrete nontrivial witness: explicit `q`-potential (resolvent) density for deterministic
positive linear drift `L(t) = t * c` (`c > 0`) on `(Bool, Measure.dirac true)`. On `[0, ∞)` it
equals `c⁻¹ * exp (-(q / c) * x)` (matching `Φ'(q) * exp (-Φ(q) * x)`), and on `(-∞, 0)` it
vanishes identically. -/
theorem resolventDensity_linearDrift_witness {c q x : ℝ} (hc : 0 < c) (hq : 0 < q) :
    resolventDensity (Measure.dirac true) (fun (t : ℝ) (_ : Bool) ↦ t * c) q
        (laplaceRightInverse (fun u ↦ u * c) q) x =
      if 0 ≤ x then c⁻¹ * Real.exp (-(q / c) * x) else 0 := by
  have hL : HasLaplaceExponent (Measure.dirac true) (fun (t : ℝ) (_ : Bool) ↦ t * c)
      (fun u ↦ u * c) := hasLaplaceExponent_linearDrift_witness
  have hΦ : laplaceRightInverse (fun u ↦ u * c) q = q / c := eq_div_of_mul_eq hc.ne'
    (psi_laplaceRightInverse_eq hL.continuousOn_psi hL.psi_zero
      (tendsto_id.atTop_mul_const hc) hq.le)
  have hsInf {t : ℝ} (ht : 0 ≤ t) : sInf ((fun s : ℝ ↦ s * c) '' Icc 0 t) = 0 :=
    le_antisymm (csInf_le ⟨0, fun _ ⟨_, ⟨hs0, _⟩, hy⟩ ↦ hy ▸ mul_nonneg hs0 hc.le⟩
        ⟨0, ⟨le_rfl, ht⟩, zero_mul c⟩)
      (le_csInf ⟨0, ⟨0, ⟨le_rfl, ht⟩, zero_mul c⟩⟩
        fun _ ⟨_, ⟨hs0, _⟩, hy⟩ ↦ hy ▸ mul_nonneg hs0 hc.le)
  rw [resolventDensity_def, hΦ]; split_ifs with hx
  · rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ q * Real.exp (-q * t))
        fun t ht ↦ by simp [hsInf ht.le, min_eq_left hx],
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hq) 0]
    simp only [mul_zero, Real.exp_zero]; field_simp [hq.ne']
  · rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        simp [hsInf ht.le, min_eq_right (le_of_not_ge hx), not_le.mpr (lt_of_not_ge hx)],
      integral_zero, mul_zero]

end ProbabilityTheory
