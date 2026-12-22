module

public import PaperLib.Probability.Ergodic.SubadditiveCocycle

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Kingman's Subadditive Ergodic Theorem

This module proves Kingman's pointwise and $L^1$ subadditive ergodic theorem on finite measure
spaces via Steele's greedy finite-horizon block-tiling argument for nonpositive subadditive
cocycles, constructs the canonical invariant subadditive limit function, and deduces the ergodic
constant-limit collapse on probability spaces:

- Nonpositive subadditive cocycle convergence
  (`MeasureTheory.MeasurePreserving.exists_nonpos_subadditive_limit`) establishing $\mu$-a.e. and
  $L^1(\mu)$ convergence of $\frac{1}{n} G_n$ to a nonpositive integrable $\mathcal{I}_T$-measurable
  limit with integral $\gamma(G, \mu)$.
- Kingman's subadditive ergodic theorem
  (`MeasureTheory.MeasurePreserving.exists_subadditive_limit`) and the extracted
  $\mathcal{I}_T$-measurable limit (`MeasureTheory.subadditiveLimit`) satisfying $\mu$-a.e. and
  $L^1(\mu)$ convergence, exact $T$-invariance, conditional expectation domination
  $F_* \le \frac{1}{n} \mu[F_n \mid \mathcal{I}_T]$ $\mu$-a.e., and
  $\int F_* \, d\mu = \gamma(F, \mu)$.
- Ergodic subadditive limit collapse (`Ergodic.ae_tendsto_div_subadditiveConstant`,
  `Ergodic.tendsto_integral_abs_div_sub_subadditiveConstant`) and strict subadditivity limit
  witnesses on `(Bool, uniformBoolMeasure)`.

## Main declarations

- `MeasureTheory.MeasurePreserving.exists_nonpos_subadditive_limit`,
  `MeasureTheory.MeasurePreserving.exists_subadditive_limit`: Steele's nonpositive block-tiling
  convergence lemma and Kingman's pointwise and $L^1$ subadditive ergodic theorem.
- `MeasureTheory.subadditiveLimit`: canonical $\mathcal{I}_T$-measurable limit of $\frac{1}{n} F_n$,
  with `MeasureTheory.measurable_invariants_subadditiveLimit`,
  `MeasureTheory.integrable_subadditiveLimit`, `MeasureTheory.subadditiveLimit_comp`,
  `MeasureTheory.ae_tendsto_subadditiveLimit`,
  `MeasureTheory.tendsto_integral_abs_sub_subadditiveLimit`,
  `MeasureTheory.subadditiveLimit_ae_le_condExp_div`, and `MeasureTheory.integral_subadditiveLimit`.
- `Ergodic.ae_tendsto_div_subadditiveConstant`,
  `Ergodic.tendsto_integral_abs_div_sub_subadditiveConstant`: ergodic collapse to
  `MeasureTheory.subadditiveConstant F μ` $\mu$-a.e. and in $L^1(\mu)$.

## References

* Valerie Berthe, Karma Dajani, Charlene Kalle, Ela Krawczyk, Hamide Suluyer, et al., *Rational
  approximations, multidimensional continued fractions and lattice reduction*, arXiv:2303.07777
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

section PointwiseGrowthRates

variable {Ω : Type*} {T : Ω → Ω}

private noncomputable def kingmanGLow (G' : ℕ → Ω → ℝ) (ω : Ω) : EReal :=
  liminf (fun n : ℕ ↦ (↑(G' (n + 1) ω / ((n + 1 : ℕ) : ℝ)) : EReal)) atTop

private noncomputable def kingmanGHigh (G' : ℕ → Ω → ℝ) (ω : Ω) : EReal :=
  limsup (fun n : ℕ ↦ (↑(G' (n + 1) ω / ((n + 1 : ℕ) : ℝ)) : EReal)) atTop

private noncomputable def kingmanGTrunc (G' : ℕ → Ω → ℝ) (M : ℕ) (ω : Ω) : ℝ :=
  (max (kingmanGLow G' ω) (↑(-(M : ℝ)) : EReal)).toReal

private lemma kingmanGLow_nonpos {G' : ℕ → Ω → ℝ} (hnp : ∀ n ω, G' n ω ≤ 0) (ω : Ω) :
    kingmanGLow G' ω ≤ 0 :=
  Filter.liminf_le_of_frequently_le ((Eventually.of_forall fun n : ℕ ↦ EReal.coe_nonpos.mpr
    (div_nonpos_of_nonpos_of_nonneg (hnp (n + 1) ω) (Nat.cast_nonneg _))).frequently)

private lemma kingmanGLow_ne_top {G' : ℕ → Ω → ℝ} (hnp : ∀ n ω, G' n ω ≤ 0) (ω : Ω) :
    kingmanGLow G' ω ≠ ⊤ := fun ht ↦
  EReal.coe_ne_top (0 : ℝ) (top_le_iff.mp (ht ▸ kingmanGLow_nonpos hnp ω))

private lemma coe_kingmanGTrunc {G' : ℕ → Ω → ℝ} (hnp : ∀ n ω, G' n ω ≤ 0) (M : ℕ) (ω : Ω) :
    (↑(kingmanGTrunc G' M ω) : EReal) = max (kingmanGLow G' ω) (↑(-(M : ℝ)) : EReal) := by
  have hge : (↑(-(M : ℝ)) : EReal) ≤ max (kingmanGLow G' ω) (↑(-(M : ℝ)) : EReal) := le_max_right ..
  have hle : max (kingmanGLow G' ω) (↑(-(M : ℝ)) : EReal) ≤ (0 : EReal) :=
    max_le (kingmanGLow_nonpos hnp ω) (EReal.coe_nonpos.mpr (neg_nonpos.mpr (Nat.cast_nonneg M)))
  exact EReal.coe_toReal (fun h ↦ EReal.coe_ne_top (0 : ℝ) (top_le_iff.mp (h ▸ hle)))
    (fun h ↦ EReal.coe_ne_bot (-(M : ℝ)) (le_bot_iff.mp (h ▸ hge)))

private lemma kingmanGTrunc_bounds {G' : ℕ → Ω → ℝ} (hnp : ∀ n ω, G' n ω ≤ 0) (M : ℕ) (ω : Ω) :
    -(M : ℝ) ≤ kingmanGTrunc G' M ω ∧ kingmanGTrunc G' M ω ≤ 0 := by
  refine ⟨?_, ?_⟩ <;> rw [← EReal.coe_le_coe_iff, coe_kingmanGTrunc hnp]
  · exact le_max_right _ _
  · exact max_le (kingmanGLow_nonpos hnp ω)
      (EReal.coe_nonpos.mpr (neg_nonpos.mpr (Nat.cast_nonneg M)))

private lemma kingmanGTrunc_eq_toReal {G' : ℕ → Ω → ℝ} (hnp : ∀ n ω, G' n ω ≤ 0)
    {ω : Ω} (hb : kingmanGLow G' ω ≠ ⊥) {M : ℕ}
    (hM : Nat.ceil (-(kingmanGLow G' ω).toReal) ≤ M) :
    kingmanGTrunc G' M ω = (kingmanGLow G' ω).toReal := by
  rw [← EReal.coe_eq_coe_iff, coe_kingmanGTrunc hnp,
    ← EReal.coe_toReal (kingmanGLow_ne_top hnp ω) hb]
  refine max_eq_left (EReal.coe_le_coe_iff.mpr ?_)
  have := (Nat.le_ceil (-(kingmanGLow G' ω).toReal)).trans (Nat.cast_le.mpr hM); linarith

private lemma kingmanGLow_le_comp_of_step {G' : ℕ → Ω → ℝ} (hnp : ∀ n ω, G' n ω ≤ 0)
    {ω : Ω} (hstep : ∀ m : ℕ, G' (m + 2) ω ≤ G' 1 ω + G' (m + 1) (T ω)) :
    kingmanGLow G' ω ≤ kingmanGLow G' (T ω) := by
  by_contra hlt; rw [not_le] at hlt
  have hex_pair : ∃ c c' : ℝ,
      kingmanGLow G' (T ω) < (↑c' : EReal) ∧ c' < c ∧ (↑c : EReal) < kingmanGLow G' ω := by
    by_cases hbot : kingmanGLow G' (T ω) = ⊥
    · let b : ℝ := (kingmanGLow G' ω).toReal
      have hb : (↑b : EReal) = kingmanGLow G' ω :=
        EReal.coe_toReal (kingmanGLow_ne_top hnp ω) (fun hb ↦ lt_irrefl ⊥ (hbot ▸ hb ▸ hlt))
      rw [hbot]; refine ⟨b - 1, b - 2, EReal.bot_lt_coe _, by linarith, ?_⟩
      rw [← hb, EReal.coe_lt_coe_iff]; linarith
    · let a : ℝ := (kingmanGLow G' (T ω)).toReal; let b : ℝ := (kingmanGLow G' ω).toReal
      have ha := EReal.coe_toReal (kingmanGLow_ne_top hnp (T ω)) hbot
      have hb := EReal.coe_toReal (kingmanGLow_ne_top hnp ω) (fun hb ↦ not_lt_bot (hb ▸ hlt))
      have hab : a < b := EReal.coe_lt_coe_iff.mp (ha.symm ▸ hb.symm ▸ hlt)
      refine ⟨(a + 2 * b) / 3, (2 * a + b) / 3, ?_, by linarith, ?_⟩ <;>
        [rw [← ha, EReal.coe_lt_coe_iff]; rw [← hb, EReal.coe_lt_coe_iff]] <;> linarith
  obtain ⟨c, c', hc'T, hc'c, hcw⟩ := hex_pair
  have hfreqT : ∃ᶠ m : ℕ in atTop, G' (m + 1) (T ω) / ((m + 1 : ℕ) : ℝ) < c' := by
    simpa only [EReal.coe_lt_coe_iff] using Filter.frequently_lt_of_liminf_lt (h := hc'T)
  have hev : ∀ᶠ m : ℕ in atTop, c' * (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤ c := by
    filter_upwards [eventually_ge_atTop (Nat.ceil ((c' - 2 * c) / (c - c')))] with m hm
    have hlin := (div_le_iff₀ (sub_pos.mpr hc'c)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ))]
    push_cast at hlin ⊢; linarith
  have hfreq_shift : ∃ᶠ m : ℕ in atTop,
      (↑(G' (m + 2) ω / ((m + 2 : ℕ) : ℝ)) : EReal) ≤ (↑c : EReal) := by
    refine (hfreqT.and_eventually hev).mono fun m ⟨hm1, hm2⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    calc
      G' (m + 2) ω / ((m + 2 : ℕ) : ℝ) ≤ G' (m + 1) (T ω) / ((m + 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [hstep m, hnp 1 ω]) hm2_pos.le
      _ = (G' (m + 1) (T ω) / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
        rw [div_mul_div_cancel₀ hm1_pos.ne']
      _ ≤ c' * (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hm1.le (div_pos hm1_pos hm2_pos).le
      _ ≤ c := hm2
  have hfreq : ∃ᶠ k : ℕ in atTop,
      (↑(G' (k + 1) ω / ((k + 1 : ℕ) : ℝ)) : EReal) ≤ (↑c : EReal) := by
    rw [Filter.frequently_atTop] at hfreq_shift ⊢
    exact fun N ↦ let ⟨m, hm, hle⟩ := hfreq_shift N; ⟨m + 1, by omega, hle⟩
  exact not_le_of_gt hcw (Filter.liminf_le_of_frequently_le hfreq)

private def kingmanBadSet (G' : ℕ → Ω → ℝ) (M : ℕ) (ε : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∀ k : ℕ, 1 ≤ k → k ≤ K → (k : ℝ) * (kingmanGTrunc G' M ω + ε) < G' k ω}

private lemma antitone_kingmanBadSet (G' : ℕ → Ω → ℝ) (M : ℕ) (ε : ℝ) :
    Antitone (kingmanBadSet G' M ε) := fun _ _ hK _ hω k hk1 hk2 ↦ hω k hk1 (hk2.trans hK)

private lemma iInter_kingmanBadSet_eq_empty {G' : ℕ → Ω → ℝ} (hnp : ∀ n ω, G' n ω ≤ 0)
    (M : ℕ) {ε : ℝ} (hε : 0 < ε) : (⋂ K : ℕ, kingmanBadSet G' M ε K) = ∅ := by
  ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
  have hlt : kingmanGLow G' ω < (↑(kingmanGTrunc G' M ω + ε) : EReal) :=
    (le_max_left _ _).trans_lt ((coe_kingmanGTrunc hnp M ω).symm.trans_lt
      (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)))
  obtain ⟨m, hm⟩ := (Filter.frequently_lt_of_liminf_lt (h := hlt)).exists
  rw [EReal.coe_lt_coe_iff, div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))] at hm
  exact ⟨m + 1, fun hbad ↦ by linarith [hbad (m + 1) (by omega) le_rfl]⟩

private lemma greedy_tiling_aux {G' : ℕ → Ω → ℝ} (hnp : ∀ n ω, G' n ω ≤ 0)
    {M : ℕ} {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) {ω : Ω}
    (horbit : ∀ (j : ℕ) ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
      G' (m + n) (T^[j] ω) ≤ G' m (T^[j] ω) + G' n (T^[j + m] ω))
    (hinv : ∀ j : ℕ, kingmanGTrunc G' M (T^[j] ω) = kingmanGTrunc G' M ω) (N : ℕ) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N → G' m (T^[N - m] ω) ≤ (m : ℝ) * (kingmanGTrunc G' M ω + ε) +
      (M : ℝ) * (∑ t ∈ Finset.Ico (N - m) N,
        (kingmanBadSet G' M ε K).indicator (1 : Ω → ℝ) (T^[t] ω)) + (M : ℝ) * (K : ℝ) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hmN; obtain ⟨hM_lo, _⟩ := kingmanGTrunc_bounds hnp M ω
    have hind_nn : ∀ t : ℕ, 0 ≤ (kingmanBadSet G' M ε K).indicator (1 : Ω → ℝ) (T^[t] ω) :=
      fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    by_cases hmK : m ≤ K
    · have hsum_nn : 0 ≤ (M : ℝ) * ∑ t ∈ Finset.Ico (N - m) N,
          (kingmanBadSet G' M ε K).indicator (1 : Ω → ℝ) (T^[t] ω) :=
        mul_nonneg (Nat.cast_nonneg M) (Finset.sum_nonneg fun t _ ↦ hind_nn t)
      have h1 : (m : ℝ) * (-(M : ℝ)) ≤ (m : ℝ) * (kingmanGTrunc G' M ω + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
      have h2 : (m : ℝ) * (M : ℝ) ≤ (K : ℝ) * (M : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmK) (Nat.cast_nonneg M)
      exact (hnp m (T^[N - m] ω)).trans (by linarith)
    · rw [not_le] at hmK
      by_cases hbad : T^[N - m] ω ∈ kingmanBadSet G' M ε K
      · have hstep := horbit (N - m) (le_rfl : 1 ≤ 1) (by omega : 1 ≤ m - 1)
        have hj1 : N - m + 1 = N - (m - 1) := by omega
        rw [show 1 + (m - 1) = m by omega, hj1] at hstep
        have hih := ih (m - 1) (by omega) (by omega) (by omega)
        have hind1 : (kingmanBadSet G' M ε K).indicator (1 : Ω → ℝ) (T^[N - m] ω) = 1 :=
          indicator_of_mem hbad _
        have hsum_split : ∑ t ∈ Finset.Ico (N - m) N,
              (kingmanBadSet G' M ε K).indicator (1 : Ω → ℝ) (T^[t] ω) =
            (kingmanBadSet G' M ε K).indicator (1 : Ω → ℝ) (T^[N - m] ω) +
              ∑ t ∈ Finset.Ico (N - (m - 1)) N,
                (kingmanBadSet G' M ε K).indicator (1 : Ω → ℝ) (T^[t] ω) := by
          rw [← hj1]; exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
        have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm1
        rw [hsum_split, hind1, ← hcast, mul_add]; linarith [hnp 1 (T^[N - m] ω)]
      · simp only [kingmanBadSet, Set.mem_ofPred_eq, not_forall, not_lt] at hbad
        obtain ⟨k, hk1, hkK, hk_le⟩ := hbad; rw [hinv (N - m)] at hk_le
        have hstep := horbit (N - m) hk1 (by omega : 1 ≤ m - k)
        have haddk : k + (m - k) = m := by omega
        rw [haddk, show N - m + k = N - (m - k) by omega] at hstep
        have hih := ih (m - k) (by omega) (by omega) (by omega)
        have hM_mul : (M : ℝ) * ∑ t ∈ Finset.Ico (N - (m - k)) N,
              (kingmanBadSet G' M ε K).indicator (1 : Ω → ℝ) (T^[t] ω) ≤
            (M : ℝ) * ∑ t ∈ Finset.Ico (N - m) N,
              (kingmanBadSet G' M ε K).indicator (1 : Ω → ℝ) (T^[t] ω) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
              fun t _ _ ↦ hind_nn t) (Nat.cast_nonneg M)
        have hcast : (k : ℝ) + ((m - k : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast haddk
        have hlin : (k : ℝ) * (kingmanGTrunc G' M ω + ε) +
            ((m - k : ℕ) : ℝ) * (kingmanGTrunc G' M ω + ε) =
              (m : ℝ) * (kingmanGTrunc G' M ω + ε) := by rw [← add_mul, hcast]
        linarith

private lemma greedy_tiling_div_le {G' : ℕ → Ω → ℝ} (hnp : ∀ n ω, G' n ω ≤ 0)
    {M : ℕ} {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) {ω : Ω}
    (horbit : ∀ (j : ℕ) ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
      G' (m + n) (T^[j] ω) ≤ G' m (T^[j] ω) + G' n (T^[j + m] ω))
    (hinv : ∀ j : ℕ, kingmanGTrunc G' M (T^[j] ω) = kingmanGTrunc G' M ω) {N : ℕ} (hN : 1 ≤ N) :
    G' N ω / (N : ℝ) ≤ kingmanGTrunc G' M ω + ε +
      (M : ℝ) * birkhoffAverage ℝ T ((kingmanBadSet G' M ε K).indicator 1) N ω +
      ((M : ℝ) * (K : ℝ)) / (N : ℝ) := by
  have hraw := greedy_tiling_aux (T := T) hnp hε hK horbit hinv N N hN le_rfl
  simp only [Nat.sub_self, Function.iterate_zero, id_eq, Nat.Ico_zero_eq_range] at hraw
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hN_pos]; refine hraw.trans_eq ?_
  rw [show birkhoffAverage ℝ T ((kingmanBadSet G' M ε K).indicator 1) N ω =
      (∑ t ∈ Finset.range N, (kingmanBadSet G' M ε K).indicator (1 : Ω → ℝ) (T^[t] ω)) / (N : ℝ) by
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul]]
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'; field_simp [hN0]

end PointwiseGrowthRates

section NonpositiveSubadditiveConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

private lemma integrable_birkhoffAverage_of_integrable (hT : MeasurePreserving T μ μ)
    {f : Ω → ℝ} (hf : Integrable f μ) (n : ℕ) : Integrable (birkhoffAverage ℝ T f n) μ := by
  rw [show birkhoffAverage ℝ T f n = (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, fun ω ↦ f (T^[j] ω) by
    ext ω; simp [birkhoffAverage, birkhoffSum]]
  exact (integrable_finsetSum' _ fun j _ ↦ (hT.iterate j).integrable_comp_of_integrable hf).smul _

private lemma integral_birkhoffAverage_of_pos (hT : MeasurePreserving T μ μ)
    {f : Ω → ℝ} (hf : Integrable f μ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, birkhoffAverage ℝ T f n ω ∂μ = ∫ ω, f ω ∂μ := by
  have hcomp : ∀ j : ℕ, Integrable (fun ω ↦ f (T^[j] ω)) μ :=
    fun j ↦ (hT.iterate j).integrable_comp_of_integrable hf
  simp_rw [show ∀ ω, birkhoffAverage ℝ T f n ω = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (T^[j] ω)
    from fun ω ↦ by simp [birkhoffAverage, birkhoffSum]]
  rw [integral_const_mul, integral_finsetSum (Finset.range n) fun j _ ↦ hcomp j]
  simp_rw [show ∀ j : ℕ, ∫ ω, f (T^[j] ω) ∂μ = ∫ ω, f ω ∂μ from fun j ↦ by
    rw [← integral_map (hT.iterate j).aemeasurable
      ((hT.iterate j).map_eq.symm ▸ hf.aestronglyMeasurable), (hT.iterate j).map_eq]]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

private lemma measurable_kingmanGLow {G' : ℕ → Ω → ℝ} (hG' : ∀ n, Measurable (G' n)) :
    Measurable (kingmanGLow G') :=
  Measurable.liminf fun n ↦ measurable_coe_real_ereal.comp ((hG' (n + 1)).div_const _)

private lemma measurable_kingmanGTrunc {G' : ℕ → Ω → ℝ} (hG' : ∀ n, Measurable (G' n)) (M : ℕ) :
    Measurable (kingmanGTrunc G' M) :=
  measurable_ereal_toReal.comp ((measurable_kingmanGLow hG').max measurable_const)

private lemma integrable_kingmanGTrunc [IsFiniteMeasure μ] {G' : ℕ → Ω → ℝ}
    (hG' : ∀ n, Measurable (G' n)) (hnp : ∀ n ω, G' n ω ≤ 0) (M : ℕ) :
    Integrable (kingmanGTrunc G' M) μ :=
  Integrable.of_bound (measurable_kingmanGTrunc hG' M).aestronglyMeasurable (M : ℝ)
    (Eventually.of_forall fun ω ↦ by
      obtain ⟨h1, h2⟩ := kingmanGTrunc_bounds hnp M ω
      rw [Real.norm_eq_abs, abs_of_nonpos h2]; linarith)

private lemma measurableSet_kingmanBadSet {G' : ℕ → Ω → ℝ} (hG' : ∀ n, Measurable (G' n))
    (M : ℕ) (ε : ℝ) (K : ℕ) : MeasurableSet (kingmanBadSet G' M ε K) := by
  rw [show kingmanBadSet G' M ε K =
      ⋂ k ∈ Finset.Icc 1 K, {ω | (k : ℝ) * (kingmanGTrunc G' M ω + ε) < G' k ω} by
    ext ω; simp [kingmanBadSet, Finset.mem_Icc]]
  exact MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc 1 K)) fun k _ ↦
    measurableSet_lt (((measurable_kingmanGTrunc hG' M).add_const ε).const_mul (k : ℝ)) (hG' k)

private lemma tendsto_measureReal_kingmanBadSet (μ : Measure Ω) [IsFiniteMeasure μ]
    {G' : ℕ → Ω → ℝ} (hG' : ∀ n, Measurable (G' n)) (hnp : ∀ n ω, G' n ω ≤ 0) (M : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun K : ℕ ↦ μ.real (kingmanBadSet G' M ε K)) atTop (𝓝 0) := by
  have ht := tendsto_measure_iInter_atTop
    (fun K ↦ (measurableSet_kingmanBadSet hG' M ε K).nullMeasurableSet)
    (antitone_kingmanBadSet G' M ε) ⟨0, measure_ne_top μ _⟩
  rw [iInter_kingmanBadSet_eq_empty hnp M hε, measure_empty] at ht
  have ht_real := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at ht_real; exact ht_real.congr fun _ ↦ rfl

private lemma kingmanGLow_comp_ae_eq [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {G' : ℕ → Ω → ℝ} (hG' : ∀ n, Measurable (G' n)) (hnp : ∀ n ω, G' n ω ≤ 0)
    (hstep_ae : ∀ᵐ ω ∂μ, ∀ m : ℕ, G' (m + 2) ω ≤ G' 1 ω + G' (m + 1) (T ω)) :
    kingmanGLow G' ∘ T =ᵐ[μ] kingmanGLow G' := by
  have htrunc_ae : ∀ M : ℕ, kingmanGTrunc G' M ∘ T =ᵐ[μ] kingmanGTrunc G' M := fun M ↦ by
    have hint : Integrable (kingmanGTrunc G' M) μ := integrable_kingmanGTrunc hG' hnp M
    have hintT : Integrable (fun ω ↦ kingmanGTrunc G' M (T ω)) μ :=
      hT.integrable_comp_of_integrable hint
    have hnonneg : 0 ≤ᵐ[μ] fun ω ↦ kingmanGTrunc G' M (T ω) - kingmanGTrunc G' M ω := by
      filter_upwards [hstep_ae] with ω hω
      have hmax : max (kingmanGLow G' ω) (↑(-(M : ℝ)) : EReal) ≤
          max (kingmanGLow G' (T ω)) (↑(-(M : ℝ)) : EReal) :=
        max_le_max_right _ (kingmanGLow_le_comp_of_step (T := T) hnp hω)
      rw [← coe_kingmanGTrunc hnp, ← coe_kingmanGTrunc hnp, EReal.coe_le_coe_iff] at hmax
      exact sub_nonneg.mpr hmax
    have hint_zero : ∫ ω, (kingmanGTrunc G' M (T ω) - kingmanGTrunc G' M ω) ∂μ = 0 := by
      rw [integral_sub hintT hint,
        ← integral_map hT.aemeasurable (hT.map_eq.symm ▸ hint.aestronglyMeasurable),
        hT.map_eq, sub_self]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg (hintT.sub hint)).mp hint_zero]
      with ω hω
    simp only [Function.comp_apply, Pi.zero_apply] at hω ⊢; linarith
  filter_upwards [ae_all_iff.mpr htrunc_ae] with ω hω
  simp only [Function.comp_apply] at hω ⊢
  have hmax : ∀ M : ℕ, max (kingmanGLow G' (T ω)) (↑(-(M : ℝ)) : EReal) =
      max (kingmanGLow G' ω) (↑(-(M : ℝ)) : EReal) := fun M ↦ by
    rw [← coe_kingmanGTrunc hnp, ← coe_kingmanGTrunc hnp, hω M]
  by_cases hb1 : kingmanGLow G' (T ω) = ⊥
  · by_cases hb2 : kingmanGLow G' ω = ⊥
    · rw [hb1, hb2]
    · let r : ℝ := (kingmanGLow G' ω).toReal
      have hr : (↑r : EReal) = kingmanGLow G' ω := EReal.coe_toReal (kingmanGLow_ne_top hnp ω) hb2
      let M : ℕ := Nat.ceil (-r) + 1
      have hMr : -(M : ℝ) < r := by have := Nat.le_ceil (-r); push_cast [M]; linarith
      have hm := hmax M
      rw [hb1, max_eq_right bot_le, ← hr, max_eq_left (EReal.coe_le_coe_iff.mpr hMr.le),
        EReal.coe_eq_coe_iff] at hm
      linarith
  · let r : ℝ := (kingmanGLow G' (T ω)).toReal
    have hr : (↑r : EReal) = kingmanGLow G' (T ω) :=
      EReal.coe_toReal (kingmanGLow_ne_top hnp (T ω)) hb1
    let M : ℕ := Nat.ceil (-r) + 1
    have hMr : -(M : ℝ) < r := by have := Nat.le_ceil (-r); push_cast [M]; linarith
    have hm := hmax M; rw [← hr, max_eq_left (EReal.coe_le_coe_iff.mpr hMr.le)] at hm
    rcases le_total (kingmanGLow G' ω) (↑(-(M : ℝ)) : EReal) with hle | hge
    · rw [max_eq_right hle, EReal.coe_eq_coe_iff] at hm; linarith
    · rw [max_eq_left hge] at hm; exact hr.symm.trans hm

private lemma subadditiveConstant_le_integral_kingmanGTrunc [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {G' : ℕ → Ω → ℝ} (hG'_meas : ∀ n, Measurable (G' n))
    (hG'_np : ∀ n ω, G' n ω ≤ 0) (hG'_coc : IsSubadditiveCocycle T G' μ)
    (hbdd' : BddBelow ((fun n : ℕ ↦ (∫ ω, G' n ω ∂μ) / (n : ℝ)) '' Set.Ici 1))
    (hfull_orb : ∀ᵐ ω ∂μ,
      (∀ (j : ℕ) ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
        G' (m + n) (T^[j] ω) ≤ G' m (T^[j] ω) + G' n (T^[j + m] ω)) ∧
      (∀ j : ℕ, kingmanGLow G' (T^[j] ω) = kingmanGLow G' ω)) (M : ℕ) :
    subadditiveConstant G' μ ≤ ∫ ω, kingmanGTrunc G' M ω ∂μ := by
  suffices hε_le : ∀ {ε : ℝ}, 0 < ε →
      subadditiveConstant G' μ ≤ (∫ ω, kingmanGTrunc G' M ω ∂μ) + ε * μ.real univ by
    have hseq : Tendsto (fun q : ℕ ↦ (∫ ω, kingmanGTrunc G' M ω ∂μ) +
        (1 / ((q : ℝ) + 1)) * μ.real univ) atTop (𝓝 (∫ ω, kingmanGTrunc G' M ω ∂μ)) := by
      simpa [one_div] using (tendsto_const_nhds (x := ∫ ω, kingmanGTrunc G' M ω ∂μ)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul (tendsto_const_nhds (x := μ.real univ)))
    exact ge_of_tendsto' hseq fun _ ↦ hε_le (by positivity)
  intro ε hε
  suffices hK_le : ∀ {K : ℕ}, 1 ≤ K → subadditiveConstant G' μ ≤
      (∫ ω, kingmanGTrunc G' M ω ∂μ) + ε * μ.real univ +
        (M : ℝ) * μ.real (kingmanBadSet G' M ε K) by
    have hseqK : Tendsto (fun K : ℕ ↦ (∫ ω, kingmanGTrunc G' M ω ∂μ) + ε * μ.real univ +
        (M : ℝ) * μ.real (kingmanBadSet G' M ε (K + 1))) atTop
        (𝓝 ((∫ ω, kingmanGTrunc G' M ω ∂μ) + ε * μ.real univ)) := by
      simpa using (tendsto_const_nhds (x := (∫ ω, kingmanGTrunc G' M ω ∂μ) + ε * μ.real univ)).add
        (((tendsto_measureReal_kingmanBadSet μ hG'_meas hG'_np M hε).comp
          (tendsto_add_atTop_nat 1)).const_mul (M : ℝ))
    exact ge_of_tendsto' hseqK fun _ ↦ hK_le (by omega)
  intro K hK
  let indK : Ω → ℝ := (kingmanBadSet G' M ε K).indicator 1
  have hindK_meas := measurableSet_kingmanBadSet hG'_meas M ε K
  have hindK_int : Integrable indK μ := (integrable_const (1 : ℝ)).indicator hindK_meas
  have hint_trunc : Integrable (kingmanGTrunc G' M) μ := integrable_kingmanGTrunc hG'_meas hG'_np M
  have hN_bound : ∀ {N : ℕ}, 1 ≤ N → (∫ ω, G' N ω ∂μ) / (N : ℝ) ≤
      (∫ ω, kingmanGTrunc G' M ω ∂μ) + ε * μ.real univ +
        (M : ℝ) * μ.real (kingmanBadSet G' M ε K) +
        (((M : ℝ) * (K : ℝ)) / (N : ℝ)) * μ.real univ := by
    intro N hN
    have hba_int := integrable_birkhoffAverage_of_integrable hT hindK_int N
    have hae_le : (fun ω ↦ G' N ω / (N : ℝ)) ≤ᵐ[μ] fun ω ↦
        kingmanGTrunc G' M ω + ε + (M : ℝ) * birkhoffAverage ℝ T indK N ω +
          ((M : ℝ) * (K : ℝ)) / (N : ℝ) := by
      filter_upwards [hfull_orb] with ω ⟨horb, hinv⟩
      exact greedy_tiling_div_le (T := T) hG'_np hε hK horb
        (fun j ↦ by simp only [kingmanGTrunc, hinv j]) hN
    have hint_12 : Integrable (fun ω ↦ kingmanGTrunc G' M ω + ε) μ :=
      hint_trunc.add (integrable_const ε)
    have hint_123 : Integrable
        (fun ω ↦ kingmanGTrunc G' M ω + ε + (M : ℝ) * birkhoffAverage ℝ T indK N ω) μ :=
      hint_12.add (hba_int.const_mul (M : ℝ))
    have hint_rhs : Integrable (fun ω ↦ kingmanGTrunc G' M ω + ε +
        (M : ℝ) * birkhoffAverage ℝ T indK N ω + ((M : ℝ) * (K : ℝ)) / (N : ℝ)) μ :=
      hint_123.add (integrable_const _)
    have hmono := integral_mono_ae ((hG'_coc.integrable hN).div_const (N : ℝ)) hint_rhs hae_le
    rw [integral_div] at hmono; refine hmono.trans_eq ?_
    rw [integral_add hint_123 (integrable_const _),
      integral_add hint_12 (hba_int.const_mul (M : ℝ)),
      integral_add hint_trunc (integrable_const ε), integral_const_mul,
      (integral_birkhoffAverage_of_pos hT hindK_int hN).trans (integral_indicator_one hindK_meas),
      integral_const, integral_const, smul_eq_mul, smul_eq_mul]
    ring
  have h0 : Tendsto (fun n : ℕ ↦ (((M : ℝ) * (K : ℝ)) / ((n + 1 : ℕ) : ℝ)) * μ.real univ)
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((M : ℝ) * (K : ℝ))).mul
        (tendsto_const_nhds (x := μ.real univ))
  exact le_of_tendsto_of_tendsto
    ((hG'_coc.tendsto_integral_div_subadditiveConstant hT hbdd').comp (tendsto_add_atTop_nat 1))
    (by simpa using (tendsto_const_nhds (x := (∫ ω, kingmanGTrunc G' M ω ∂μ) + ε * μ.real univ +
      (M : ℝ) * μ.real (kingmanBadSet G' M ε K))).add h0)
    (Eventually.of_forall fun n ↦ hN_bound (N := n + 1) (by omega))

private lemma kingmanGHigh_le_kingmanGLow_ae [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {G' : ℕ → Ω → ℝ} (hG'_meas : ∀ n, Measurable (G' n))
    (hG'_np : ∀ n ω, G' n ω ≤ 0)
    (hfull_orb : ∀ᵐ ω ∂μ,
      (∀ (j : ℕ) ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
        G' (m + n) (T^[j] ω) ≤ G' m (T^[j] ω) + G' n (T^[j + m] ω)) ∧
      (∀ j : ℕ, kingmanGLow G' (T^[j] ω) = kingmanGLow G' ω))
    (hgLow_ne_bot : ∀ᵐ ω ∂μ, kingmanGLow G' ω ≠ ⊥) :
    ∀ᵐ ω ∂μ, kingmanGHigh G' ω ≤ kingmanGLow G' ω := by
  classical
  have hMq : ∀ (M q : ℕ), ∀ᵐ ω ∂μ,
      kingmanGHigh G' ω ≤ (↑(kingmanGTrunc G' M ω + 1 / ((q : ℝ) + 1)) : EReal) := by
    intro M q
    let ε : ℝ := 1 / ((q : ℝ) + 1); have hε : 0 < ε := by positivity
    let cSeq : ℕ → Ω → ℝ := fun K ↦
      μ[(kingmanBadSet G' M ε (K + 1)).indicator (1 : Ω → ℝ) | MeasurableSpace.invariants T]
    have hc_birk : ∀ K : ℕ, ∀ᵐ ω ∂μ,
        kingmanGHigh G' ω ≤ (↑(kingmanGTrunc G' M ω + ε + (M : ℝ) * cSeq K ω) : EReal) := fun K ↦ by
      have hind_int : Integrable ((kingmanBadSet G' M ε (K + 1)).indicator (1 : Ω → ℝ)) μ :=
        (integrable_const 1).indicator (measurableSet_kingmanBadSet hG'_meas M ε (K + 1))
      filter_upwards [hfull_orb, hT.ae_tendsto_birkhoffAverage_condExp hind_int] with ω
        ⟨horb, hinv⟩ hbirk
      have htail : Tendsto (fun n : ℕ ↦ ((M : ℝ) * ((K + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ))
          atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, one_div] using
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((M : ℝ) * ((K + 1 : ℕ) : ℝ))
      have hrhs : Tendsto (fun n : ℕ ↦ (↑(kingmanGTrunc G' M ω + ε +
          (M : ℝ) * birkhoffAverage ℝ T ((kingmanBadSet G' M ε (K + 1)).indicator 1) (n + 1) ω +
          ((M : ℝ) * ((K + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) : EReal))
          atTop (𝓝 (↑(kingmanGTrunc G' M ω + ε + (M : ℝ) * cSeq K ω) : EReal)) := by
        refine EReal.tendsto_coe.mpr ?_
        simpa [cSeq] using ((tendsto_const_nhds (x := kingmanGTrunc G' M ω + ε)).add
          ((hbirk.comp (tendsto_add_atTop_nat 1)).const_mul (M : ℝ))).add htail
      rw [← Filter.Tendsto.limsup_eq hrhs]
      exact Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr
        (greedy_tiling_div_le (T := T) hG'_np hε (by omega) horb
          (fun j ↦ by simp only [kingmanGTrunc, hinv j]) (by omega)))
    have hc_all : ∀ᵐ ω ∂μ, ∀ K : ℕ, 0 ≤ cSeq K ω ∧ cSeq (K + 1) ω ≤ cSeq K ω :=
      ae_all_iff.mpr fun K ↦
        (condExp_nonneg (Eventually.of_forall fun _ ↦
          indicator_nonneg (fun _ _ ↦ zero_le_one) _)).and
        (condExp_mono
          ((integrable_const 1).indicator (measurableSet_kingmanBadSet hG'_meas M ε (K + 2)))
          ((integrable_const 1).indicator (measurableSet_kingmanBadSet hG'_meas M ε (K + 1)))
          (Eventually.of_forall fun ω ↦ indicator_le_indicator_of_subset
            (antitone_kingmanBadSet G' M ε (by omega : K + 1 ≤ K + 2)) (fun _ ↦ zero_le_one) ω))
    let cInf : Ω → ℝ := fun ω ↦
      if ∀ K : ℕ, 0 ≤ cSeq K ω ∧ cSeq (K + 1) ω ≤ cSeq K ω then ⨅ K : ℕ, cSeq K ω else 0
    have hc_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun K : ℕ ↦ cSeq K ω) atTop (𝓝 (cInf ω)) := by
      filter_upwards [hc_all] with ω hω
      dsimp only [cInf]; rw [ite_eq_left hω]
      exact tendsto_atTop_ciInf (antitone_nat_of_succ_le fun K ↦ (hω K).2)
        ⟨0, by rintro _ ⟨K, rfl⟩; exact (hω K).1⟩
    have hc_dom : ∀ K : ℕ, ∀ᵐ ω ∂μ, ‖cSeq K ω‖ ≤ |cSeq 0 ω| := fun K ↦ by
      filter_upwards [hc_all] with ω hω
      have hanti_ω : Antitone (fun j : ℕ ↦ cSeq j ω) := antitone_nat_of_succ_le fun j ↦ (hω j).2
      rw [Real.norm_eq_abs, abs_of_nonneg (hω K).1]
      exact (hanti_ω (Nat.zero_le K)).trans (le_abs_self _)
    have hc_int_lim := tendsto_integral_of_dominated_convergence (fun ω ↦ |cSeq 0 ω|)
      (fun _ ↦ integrable_condExp.aestronglyMeasurable) integrable_condExp.abs hc_dom hc_tendsto
    have hcInf_int_zero : ∫ ω, cInf ω ∂μ = 0 :=
      tendsto_nhds_unique (hc_int_lim.congr fun K ↦
        (integral_condExp (MeasurableSpace.invariants_le T)).trans
          (integral_indicator_one (measurableSet_kingmanBadSet hG'_meas M ε (K + 1))))
        ((tendsto_measureReal_kingmanBadSet μ hG'_meas hG'_np M hε).comp (tendsto_add_atTop_nat 1))
    have hcInf_nn : 0 ≤ᵐ[μ] cInf := by
      filter_upwards [hc_all] with ω hω
      change (0 : ℝ) ≤ cInf ω; dsimp only [cInf]; rw [ite_eq_left hω]
      exact le_ciInf fun K ↦ (hω K).1
    have hcInf_int : Integrable cInf μ := by
      refine Integrable.mono' (g := fun ω ↦ |cSeq 0 ω|) integrable_condExp.abs
        (aestronglyMeasurable_of_tendsto_ae atTop
          (fun _ ↦ integrable_condExp.aestronglyMeasurable) hc_tendsto) ?_
      filter_upwards [hc_all] with ω hω
      have hnn : 0 ≤ cInf ω := by
        dsimp only [cInf]; rw [ite_eq_left hω]; exact le_ciInf fun K ↦ (hω K).1
      have hle0 : cInf ω ≤ cSeq 0 ω := by
        dsimp only [cInf]; rw [ite_eq_left hω]
        exact ciInf_le ⟨0, by rintro _ ⟨K, rfl⟩; exact (hω K).1⟩ 0
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle0.trans (le_abs_self _)
    filter_upwards [ae_all_iff.mpr hc_birk, hc_tendsto,
      (integral_eq_zero_iff_of_nonneg_ae hcInf_nn hcInf_int).mp hcInf_int_zero] with ω hKb hKt hK0
    rw [hK0, Pi.zero_apply] at hKt
    have hlim_rhs : Tendsto (fun K : ℕ ↦
        (↑(kingmanGTrunc G' M ω + ε + (M : ℝ) * cSeq K ω) : EReal)) atTop
        (𝓝 (↑(kingmanGTrunc G' M ω + ε) : EReal)) := by
      refine EReal.tendsto_coe.mpr ?_
      simpa using (tendsto_const_nhds (x := kingmanGTrunc G' M ω + ε)).add (hKt.const_mul (M : ℝ))
    exact ge_of_tendsto' hlim_rhs hKb
  filter_upwards [hgLow_ne_bot,
    ae_all_iff.mpr fun M ↦ ae_all_iff.mpr fun q ↦ hMq M q] with ω hb hall
  let r : ℝ := (kingmanGLow G' ω).toReal; let M : ℕ := Nat.ceil (-r)
  have hlim_q : Tendsto (fun q : ℕ ↦ (↑(r + 1 / ((q : ℝ) + 1)) : EReal))
      atTop (𝓝 (kingmanGLow G' ω)) := by
    rw [← EReal.coe_toReal (kingmanGLow_ne_top hG'_np ω) hb]
    exact EReal.tendsto_coe.mpr (by simpa only [add_zero, one_div] using
      (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ge_of_tendsto' hlim_q fun q ↦ by
    simpa only [kingmanGTrunc_eq_toReal hG'_np hb (M := M) le_rfl] using hall M q

private lemma ae_le_condExp_invariants_div_of_tendsto [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {F : ℕ → Ω → ℝ} (hF : IsSubadditiveCocycle T F μ)
    {f : Ω → ℝ} (hf_meas : Measurable[MeasurableSpace.invariants T] f) (hf_int : Integrable f μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ F n ω / (n : ℝ)) atTop (𝓝 (f ω)))
    {k : ℕ} (hk : 1 ≤ k) :
    f ≤ᵐ[μ] fun ω ↦ μ[F k | MeasurableSpace.invariants T] ω / (k : ℝ) := by
  have hmul_dom : ∀ᵐ ω ∂μ, ∀ m : ℕ, 1 ≤ m →
      F (m * k) ω / ((m * k : ℕ) : ℝ) ≤ birkhoffAverage ℝ (T^[k]) (F k) m ω / (k : ℝ) := by
    refine ae_all_iff.mpr fun m ↦ ?_
    by_cases hm : 1 ≤ m; swap; · exact Eventually.of_forall fun _ h ↦ (hm h).elim
    filter_upwards [hF.apply_mul_ae_le_birkhoffSum hk hm] with ω hle _
    rw [birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul, div_div,
      show (m : ℝ) * (k : ℝ) = ((m * k : ℕ) : ℝ) by push_cast; rfl]
    exact div_le_div_of_nonneg_right hle (Nat.cast_pos.mpr (Nat.mul_pos hm hk)).le
  have hmul_top : Tendsto (fun m : ℕ ↦ m * k) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_right m hk) tendsto_id
  have hae_le_iter : f ≤ᵐ[μ] (k : ℝ)⁻¹ • μ[F k | MeasurableSpace.invariants (T^[k])] := by
    filter_upwards [hlim, hmul_dom,
      (hT.iterate k).ae_tendsto_birkhoffAverage_condExp (hF.integrable hk)] with ω ht hdom hb
    simpa only [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul] using
      le_of_tendsto_of_tendsto (ht.comp (hmul_top.comp (tendsto_add_atTop_nat 1)))
        ((hb.comp (tendsto_add_atTop_nat 1)).div_const (k : ℝ))
        (Eventually.of_forall fun m ↦ hdom (m + 1) (by omega))
  have hmono_ce := condExp_mono (m := MeasurableSpace.invariants T) hf_int
    (integrable_condExp.smul (k : ℝ)⁻¹) hae_le_iter
  have hf_ce : μ[f | MeasurableSpace.invariants T] = f :=
    condExp_of_stronglyMeasurable (MeasurableSpace.invariants_le T)
      hf_meas.stronglyMeasurable hf_int
  have hsmul_ce := condExp_smul (μ := μ) (k : ℝ)⁻¹
    (μ[F k | MeasurableSpace.invariants (T^[k])]) (MeasurableSpace.invariants T)
  have htower := condExp_condExp_of_le (μ := μ) (f := F k)
    (MeasurableSpace.le_invariants_iterate T k) (MeasurableSpace.invariants_le (T^[k]))
  filter_upwards [hmono_ce, hsmul_ce, htower] with ω hle hsm ht
  rw [hf_ce] at hle
  calc
    f ω ≤ μ[(k : ℝ)⁻¹ • μ[F k | MeasurableSpace.invariants (T^[k])] |
        MeasurableSpace.invariants T] ω := hle
    _ = (k : ℝ)⁻¹ * μ[μ[F k | MeasurableSpace.invariants (T^[k])] |
          MeasurableSpace.invariants T] ω := by simpa [Pi.smul_apply, smul_eq_mul] using hsm
    _ = μ[F k | MeasurableSpace.invariants T] ω / (k : ℝ) := by rw [ht, div_eq_inv_mul]

private lemma tendsto_integral_abs_div_sub_of_nonpos
    (hT : MeasurePreserving T μ μ) {G' : ℕ → Ω → ℝ} (hG'_meas : ∀ n, Measurable (G' n))
    (hG'_np : ∀ n ω, G' n ω ≤ 0) (hG'_coc : IsSubadditiveCocycle T G' μ)
    (hbdd' : BddBelow ((fun n : ℕ ↦ (∫ ω, G' n ω ∂μ) / (n : ℝ)) '' Set.Ici 1))
    {g : Ω → ℝ} (hg_np : ∀ ω, g ω ≤ 0) (hg_int : Integrable g μ)
    (hg_G'_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ G' n ω / (n : ℝ)) atTop (𝓝 (g ω)))
    (hg_int_eq' : ∫ ω, g ω ∂μ = subadditiveConstant G' μ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, |G' n ω / (n : ℝ) - g ω| ∂μ) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  let posPart : ℕ → Ω → ℝ := fun n ω ↦ max (G' (n + 1) ω / ((n + 1 : ℕ) : ℝ) - g ω) 0
  have hpos_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ posPart n ω) atTop (𝓝 0) := by
    filter_upwards [hg_G'_tendsto] with ω ht
    have hsub : Tendsto (fun n : ℕ ↦ G' (n + 1) ω / ((n + 1 : ℕ) : ℝ) - g ω) atTop (𝓝 0) := by
      simpa [sub_self] using
        (ht.comp (tendsto_add_atTop_nat 1)).sub (tendsto_const_nhds (x := g ω))
    simpa [posPart] using hsub.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hpos_dom : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖posPart n ω‖ ≤ -g ω := fun n ↦
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (neg_nonneg.mpr (hg_np ω))
      have := div_nonpos_of_nonpos_of_nonneg (hG'_np (n + 1) ω)
        (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
      linarith
  have hpos_aem : ∀ n : ℕ, AEStronglyMeasurable (posPart n) μ := fun n ↦
    (((hG'_meas (n + 1)).div_const _).aestronglyMeasurable.sub
      hg_int.aestronglyMeasurable).sup aestronglyMeasurable_const
  have hpos_int_lim : Tendsto (fun n : ℕ ↦ ∫ ω, posPart n ω ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ -g ω) hpos_aem
      hg_int.neg hpos_dom hpos_tendsto
  have hdiff_lim : Tendsto
      (fun n : ℕ ↦ ∫ ω, (G' (n + 1) ω / ((n + 1 : ℕ) : ℝ) - g ω) ∂μ) atTop (𝓝 0) := by
    simp_rw [show ∀ n : ℕ, ∫ ω, (G' (n + 1) ω / ((n + 1 : ℕ) : ℝ) - g ω) ∂μ =
        (∫ ω, G' (n + 1) ω ∂μ) / ((n + 1 : ℕ) : ℝ) - ∫ ω, g ω ∂μ from fun n ↦ by
      rw [integral_sub ((hG'_coc.integrable (by omega)).div_const _) hg_int, integral_div],
      hg_int_eq']
    simpa [sub_self] using ((hG'_coc.tendsto_integral_div_subadditiveConstant hT hbdd').comp
      (tendsto_add_atTop_nat 1)).sub (tendsto_const_nhds (x := subadditiveConstant G' μ))
  have habs_eq : ∀ n : ℕ, ∫ ω, |G' (n + 1) ω / ((n + 1 : ℕ) : ℝ) - g ω| ∂μ =
      2 * (∫ ω, posPart n ω ∂μ) - ∫ ω, (G' (n + 1) ω / ((n + 1 : ℕ) : ℝ) - g ω) ∂μ := fun n ↦ by
    simp_rw [show ∀ ω : Ω, |G' (n + 1) ω / ((n + 1 : ℕ) : ℝ) - g ω| =
        2 * posPart n ω - (G' (n + 1) ω / ((n + 1 : ℕ) : ℝ) - g ω) from fun ω ↦ by
      dsimp only [posPart]
      rcases le_total 0 (G' (n + 1) ω / ((n + 1 : ℕ) : ℝ) - g ω) with hu | hu
      · rw [abs_of_nonneg hu, max_eq_left hu]; ring
      · rw [abs_of_nonpos hu, max_eq_right hu]; ring]
    have hsub_int : Integrable (fun ω ↦ G' (n + 1) ω / ((n + 1 : ℕ) : ℝ) - g ω) μ :=
      ((hG'_coc.integrable (by omega)).div_const _).sub hg_int
    have hp_int : Integrable (posPart n) μ := hsub_int.sup (integrable_zero _ _ _)
    rw [integral_sub (hp_int.const_mul 2) hsub_int, integral_const_mul]
  simp_rw [habs_eq]; simpa using (hpos_int_lim.const_mul 2).sub hdiff_lim

private lemma kingmanGLow_ne_bot_and_integrable [IsFiniteMeasure μ] {G' : ℕ → Ω → ℝ}
    (hG'_meas : ∀ n, Measurable (G' n)) (hG'_np : ∀ n ω, G' n ω ≤ 0)
    (hconst_le : ∀ M : ℕ, subadditiveConstant G' μ ≤ ∫ ω, kingmanGTrunc G' M ω ∂μ) :
    (∀ᵐ ω ∂μ, kingmanGLow G' ω ≠ ⊥) ∧ Integrable (fun ω ↦ (kingmanGLow G' ω).toReal) μ := by
  let hLim : Ω → ℝ≥0∞ := fun ω ↦ ⨆ M : ℕ, ENNReal.ofReal (-kingmanGTrunc G' M ω)
  have hhLim_meas : Measurable hLim :=
    Measurable.iSup fun M ↦ (measurable_kingmanGTrunc hG'_meas M).neg.ennreal_ofReal
  have hhLim_lint : ∫⁻ ω, hLim ω ∂μ ≤ ENNReal.ofReal (-subadditiveConstant G' μ) := by
    have hmono : Monotone (fun (M : ℕ) ω ↦ ENNReal.ofReal (-kingmanGTrunc G' M ω)) :=
      fun M₁ M₂ hM ω ↦ ENNReal.ofReal_le_ofReal (neg_le_neg (by
        have hmax : max (kingmanGLow G' ω) (↑(-(M₂ : ℝ)) : EReal) ≤
            max (kingmanGLow G' ω) (↑(-(M₁ : ℝ)) : EReal) :=
          max_le_max_left _ (EReal.coe_le_coe_iff.mpr (neg_le_neg (Nat.cast_le.mpr hM)))
        rwa [← coe_kingmanGTrunc hG'_np, ← coe_kingmanGTrunc hG'_np, EReal.coe_le_coe_iff] at hmax))
    dsimp only [hLim]
    rw [lintegral_iSup (f := fun M ω ↦ ENNReal.ofReal (-kingmanGTrunc G' M ω))
        (fun M ↦ (measurable_kingmanGTrunc hG'_meas M).neg.ennreal_ofReal) hmono, iSup_le_iff]
    intro M
    have hintM : Integrable (fun ω ↦ -kingmanGTrunc G' M ω) μ :=
      (integrable_kingmanGTrunc hG'_meas hG'_np M).neg
    rw [← ofReal_integral_eq_lintegral_ofReal hintM
        (Eventually.of_forall fun ω ↦ neg_nonneg.mpr (kingmanGTrunc_bounds hG'_np M ω).2),
      integral_neg]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (hconst_le M))
  refine ⟨?_, ⟨(measurable_ereal_toReal.comp
      (measurable_kingmanGLow hG'_meas)).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (hhLim_lint.trans_lt ENNReal.ofReal_lt_top)⟩⟩
  · filter_upwards [ae_lt_top hhLim_meas (hhLim_lint.trans_lt ENNReal.ofReal_lt_top).ne]
      with ω hlt hbot
    have heq : ∀ M : ℕ, ENNReal.ofReal (-kingmanGTrunc G' M ω) = (M : ℝ≥0∞) := fun M ↦ by
      have hm : kingmanGTrunc G' M ω = -(M : ℝ) := by
        rw [← EReal.coe_eq_coe_iff, coe_kingmanGTrunc hG'_np, hbot, max_eq_right bot_le]
      rw [hm, neg_neg, ENNReal.ofReal_natCast]
    exact hlt.ne (by simp only [hLim, heq, ENNReal.iSup_natCast])
  · by_cases hb : kingmanGLow G' ω = ⊥
    · simp [hb]
    · rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonpos (EReal.toReal_nonpos (kingmanGLow_nonpos hG'_np ω)),
        ← kingmanGTrunc_eq_toReal hG'_np hb (M := Nat.ceil (-(kingmanGLow G' ω).toReal)) le_rfl]
      exact le_iSup (fun m : ℕ ↦ ENNReal.ofReal (-kingmanGTrunc G' m ω)) _

/-- **Nonpositive subadditive cocycle convergence (Steele block-tiling lemma).** On a finite
measure space `(Ω, μ)` with a `μ`-preserving map `T`, if `G` is a subadditive cocycle over `T`
satisfying `G n ≤ᵐ[μ] 0` for all `n ≥ 1` and bounded-below normalized expectations, there exists an
integrable `MeasurableSpace.invariants T`-measurable function `g : Ω → ℝ` with `g ω ≤ 0` everywhere
such that `G n ω / n` converges to `g ω` both `μ`-almost everywhere and in `L¹(μ)`, with
`∫ ω, g ω ∂μ = subadditiveConstant G μ`. -/
theorem MeasurePreserving.exists_nonpos_subadditive_limit [IsFiniteMeasure μ]
    {G : ℕ → Ω → ℝ} (hT : MeasurePreserving T μ μ) (hG : IsSubadditiveCocycle T G μ)
    (hnonpos : ∀ ⦃n : ℕ⦄, 1 ≤ n → G n ≤ᵐ[μ] 0)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, G n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    ∃ g : Ω → ℝ, Measurable[MeasurableSpace.invariants T] g ∧ (∀ ω, g ω ≤ 0) ∧ Integrable g μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ G n ω / (n : ℝ)) atTop (𝓝 (g ω))) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, |G n ω / (n : ℝ) - g ω| ∂μ) atTop (𝓝 0) ∧
      ∫ ω, g ω ∂μ = subadditiveConstant G μ := by
  classical
  let G' : ℕ → Ω → ℝ := fun n ω ↦
    if hn : 1 ≤ n then min ((hG.integrable hn).aestronglyMeasurable.mk (G n) ω) 0 else 0
  have hG'_meas : ∀ n, Measurable (G' n) := fun n ↦ by
    by_cases hn : 1 ≤ n <;> simp only [G', hn, ↓reduceDIte]
    · exact (hG.integrable hn).aestronglyMeasurable.stronglyMeasurable_mk.measurable.min
        measurable_const
    · exact measurable_const
  have hG'_np : ∀ n ω, G' n ω ≤ 0 := fun n ω ↦ by by_cases hn : 1 ≤ n <;> simp [G', hn]
  have hGG' : ∀ ⦃n : ℕ⦄, 1 ≤ n → G n =ᵐ[μ] G' n := fun n hn ↦ by
    filter_upwards [(hG.integrable hn).aestronglyMeasurable.ae_eq_mk, hnonpos hn] with ω hmk hnp
    simp only [G', hn, ↓reduceDIte, ← hmk]; exact (min_eq_left hnp).symm
  have hG'_coc : IsSubadditiveCocycle T G' μ := hG.congr_ae hT.quasiMeasurePreserving hGG'
  have hbdd' : BddBelow ((fun n : ℕ ↦ (∫ ω, G' n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) := by
    rwa [show ((fun n : ℕ ↦ (∫ ω, G' n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) =
        ((fun n : ℕ ↦ (∫ ω, G n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) from
      Set.image_congr fun n hn ↦ by rw [integral_congr_ae (hGG' hn).symm]]
  obtain ⟨Ω₀, hΩ₀_null, _, hΩ₀_orb⟩ := hG'_coc.exists_forwardInvariant_ae_orbit_subadditive hT
  have hgLow_comp : kingmanGLow G' ∘ T =ᵐ[μ] kingmanGLow G' := by
    refine kingmanGLow_comp_ae_eq hT hG'_meas hG'_np ?_
    filter_upwards [mem_ae_iff.mpr hΩ₀_null] with ω hω m
    simpa only [Function.iterate_zero, id_eq, zero_add, Function.iterate_one,
      show 1 + (m + 1) = m + 2 by omega] using
      hΩ₀_orb ω hω 0 (le_rfl : 1 ≤ 1) (by omega : 1 ≤ m + 1)
  have hgLow_iter : ∀ j : ℕ, kingmanGLow G' ∘ T^[j] =ᵐ[μ] kingmanGLow G' := fun j ↦ by
    induction j with | zero => rfl | succ k ih =>
      rw [Function.iterate_succ]; exact (hT.quasiMeasurePreserving.ae_eq_comp ih).trans hgLow_comp
  have hfull_orb : ∀ᵐ ω ∂μ,
      (∀ (j : ℕ) ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
        G' (m + n) (T^[j] ω) ≤ G' m (T^[j] ω) + G' n (T^[j + m] ω)) ∧
      (∀ j : ℕ, kingmanGLow G' (T^[j] ω) = kingmanGLow G' ω) := by
    filter_upwards [mem_ae_iff.mpr hΩ₀_null, ae_all_iff.mpr hgLow_iter] with ω h1 h2
    exact ⟨hΩ₀_orb ω h1, h2⟩
  have hconst_le : ∀ M : ℕ, subadditiveConstant G' μ ≤ ∫ ω, kingmanGTrunc G' M ω ∂μ := fun M ↦
    subadditiveConstant_le_integral_kingmanGTrunc hT hG'_meas hG'_np hG'_coc hbdd' hfull_orb M
  obtain ⟨hgLow_ne_bot, hg₀_int⟩ := kingmanGLow_ne_bot_and_integrable hG'_meas hG'_np hconst_le
  let g₀ : Ω → ℝ := fun ω ↦ (kingmanGLow G' ω).toReal
  have hg₀_np : ∀ ω, g₀ ω ≤ 0 := fun ω ↦ EReal.toReal_nonpos (kingmanGLow_nonpos hG'_np ω)
  have hconst_le_g₀ : subadditiveConstant G' μ ≤ ∫ ω, g₀ ω ∂μ := by
    have hpt : ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ ↦ kingmanGTrunc G' M ω) atTop (𝓝 (g₀ ω)) := by
      filter_upwards [hgLow_ne_bot] with ω hb
      refine (tendsto_const_nhds (x := g₀ ω)).congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil (-g₀ ω))] with M hM
      exact (kingmanGTrunc_eq_toReal hG'_np hb hM).symm
    have hdom : ∀ M : ℕ, ∀ᵐ ω ∂μ, ‖kingmanGTrunc G' M ω‖ ≤ -g₀ ω := fun M ↦ by
      filter_upwards [hgLow_ne_bot] with ω hb
      rw [Real.norm_eq_abs, abs_of_nonpos (kingmanGTrunc_bounds hG'_np M ω).2, neg_le_neg_iff,
        ← EReal.coe_le_coe_iff, coe_kingmanGTrunc hG'_np,
        show (↑(g₀ ω) : EReal) = kingmanGLow G' ω from
          EReal.coe_toReal (kingmanGLow_ne_top hG'_np ω) hb]
      exact le_max_left _ _
    exact ge_of_tendsto' (tendsto_integral_of_dominated_convergence (fun ω ↦ -g₀ ω)
      (fun M ↦ (measurable_kingmanGTrunc hG'_meas M).aestronglyMeasurable)
      hg₀_int.neg hdom hpt) hconst_le
  have hg₀_ae_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ G' n ω / (n : ℝ)) atTop (𝓝 (g₀ ω)) := by
    filter_upwards [hgLow_ne_bot,
      kingmanGHigh_le_kingmanGLow_ae hT hG'_meas hG'_np hfull_orb hgLow_ne_bot] with ω hb hle
    have hcoe : (↑(g₀ ω) : EReal) = kingmanGLow G' ω :=
      EReal.coe_toReal (kingmanGLow_ne_top hG'_np ω) hb
    exact (tendsto_add_atTop_iff_nat 1).mp (EReal.tendsto_coe.mp
      (tendsto_of_le_liminf_of_limsup_le hcoe.le (hle.trans_eq hcoe.symm)))
  have hg₀_inv_asm : AEStronglyMeasurable[MeasurableSpace.invariants T] g₀ μ :=
    TauCeti.Probability.aestronglyMeasurable_invariants_of_comp_ae_eq hT.measurable
      hT.quasiMeasurePreserving hg₀_int.aestronglyMeasurable
      (hgLow_comp.mono fun _ hω ↦ congrArg EReal.toReal hω)
  let g : Ω → ℝ := fun ω ↦ min (hg₀_inv_asm.mk g₀ ω) 0
  have hg_meas : Measurable[MeasurableSpace.invariants T] g :=
    hg₀_inv_asm.stronglyMeasurable_mk.measurable.min measurable_const
  have hg_np : ∀ ω, g ω ≤ 0 := fun _ ↦ min_le_right _ _
  have hg_ae_eq : g =ᵐ[μ] g₀ := by
    filter_upwards [hg₀_inv_asm.ae_eq_mk] with ω hmk
    simp only [g, ← hmk, min_eq_left (hg₀_np ω)]
  have hg_int : Integrable g μ := hg₀_int.congr hg_ae_eq.symm
  have hg_G'_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ G' n ω / (n : ℝ)) atTop (𝓝 (g ω)) := by
    filter_upwards [hg₀_ae_tendsto, hg_ae_eq] with ω ht heq; rwa [heq]
  have hg_int_le : ∫ ω, g ω ∂μ ≤ subadditiveConstant G' μ := by
    refine le_csInf (Set.nonempty_Ici.image _) ?_; rintro _ ⟨k, hk, rfl⟩; dsimp only
    calc
      ∫ ω, g ω ∂μ ≤ ∫ ω, μ[G' k | MeasurableSpace.invariants T] ω / (k : ℝ) ∂μ :=
        integral_mono_ae hg_int (integrable_condExp.div_const (k : ℝ))
          (ae_le_condExp_invariants_div_of_tendsto hT hG'_coc hg_meas hg_int hg_G'_tendsto hk)
      _ = (∫ ω, G' k ω ∂μ) / (k : ℝ) := by
        rw [integral_div, integral_condExp (MeasurableSpace.invariants_le T)]
  have hg_int_eq' : ∫ ω, g ω ∂μ = subadditiveConstant G' μ :=
    le_antisymm hg_int_le (hconst_le_g₀.trans_eq (integral_congr_ae hg_ae_eq.symm))
  have hg_L1' := tendsto_integral_abs_div_sub_of_nonpos hT hG'_meas hG'_np hG'_coc hbdd'
    hg_np hg_int hg_G'_tendsto hg_int_eq'
  have hall_eq : ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → G n ω = G' n ω :=
    ae_all_iff.mpr fun n ↦ if hn : 1 ≤ n then (hGG' hn).mono fun _ h _ ↦ h
      else Eventually.of_forall fun _ h ↦ (hn h).elim
  refine ⟨g, hg_meas, hg_np, hg_int, ?_, ?_,
    hg_int_eq'.trans (subadditiveConstant_congr_ae hGG').symm⟩
  · filter_upwards [hg_G'_tendsto, hall_eq] with ω ht heq
    exact ht.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn; rw [heq n hn])
  · refine hg_L1'.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
    refine integral_congr_ae ?_; filter_upwards [hGG' hn] with ω hω; rw [hω]

end NonpositiveSubadditiveConvergence

section KingmanSubadditiveErgodic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {F : ℕ → Ω → ℝ}

/-- **Kingman's Subadditive Ergodic Theorem.** On a finite measure space `(Ω, μ)` with a
`μ`-preserving transformation `T`, if `F` is a subadditive cocycle over `T` whose normalized
expectations `(∫ ω, F n ω ∂μ) / n` (`n ≥ 1`) are bounded below in `ℝ`, there exists an integrable
`MeasurableSpace.invariants T`-measurable function `Fstar : Ω → ℝ` satisfying `Fstar ∘ T = Fstar`,
pointwise `μ`-a.e. and `L¹(μ)` convergence of `F n / n` to `Fstar`, conditional expectation
domination `Fstar ≤ᵐ[μ] μ[F n | invariants T] / n` for all `n ≥ 1`, and
`∫ ω, Fstar ω ∂μ = subadditiveConstant F μ`. -/
theorem MeasurePreserving.exists_subadditive_limit [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    ∃ Fstar : Ω → ℝ, Measurable[MeasurableSpace.invariants T] Fstar ∧ Integrable Fstar μ ∧
      (∀ ω, Fstar (T ω) = Fstar ω) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ F n ω / (n : ℝ)) atTop (𝓝 (Fstar ω))) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, |F n ω / (n : ℝ) - Fstar ω| ∂μ) atTop (𝓝 0) ∧
      (∀ ⦃n : ℕ⦄, 1 ≤ n → Fstar ≤ᵐ[μ] fun ω ↦ μ[F n | MeasurableSpace.invariants T] ω / (n : ℝ)) ∧
      ∫ ω, Fstar ω ∂μ = subadditiveConstant F μ ∧
      Tendsto (fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) atTop (𝓝 (subadditiveConstant F μ)) := by
  let G : ℕ → Ω → ℝ := nonposSubadditiveNormalization T F
  have hG_coc : IsSubadditiveCocycle T G μ := hF.nonposSubadditiveNormalization hT
  obtain ⟨g, hg_meas, _, hg_int, hg_ae, hg_L1, hg_int_eq⟩ :=
    hT.exists_nonpos_subadditive_limit hG_coc
      (fun _ hn ↦ hF.nonposSubadditiveNormalization_ae_nonpos hn)
      ((hF.bddBelow_nonposSubadditiveNormalization_iff hT).mpr hbdd)
  have hF1_int : Integrable (F 1) μ := hF.integrable le_rfl
  let h₁ : Ω → ℝ := μ[F 1 | MeasurableSpace.invariants T]
  have hh₁_int : Integrable h₁ μ := integrable_condExp
  let Fstar : Ω → ℝ := fun ω ↦ g ω + h₁ ω
  have hFstar_meas : Measurable[MeasurableSpace.invariants T] Fstar :=
    hg_meas.add stronglyMeasurable_condExp.measurable
  have hFstar_int : Integrable Fstar μ := hg_int.add hh₁_int
  have hdecomp : ∀ {n : ℕ}, 1 ≤ n → ∀ ω : Ω,
      F n ω / (n : ℝ) = G n ω / (n : ℝ) + birkhoffAverage ℝ T (F 1) n ω := fun {n} _ ω ↦ by
    simp only [G, nonposSubadditiveNormalization_apply, birkhoffAverage, smul_eq_mul,
      ← div_eq_inv_mul, sub_div, sub_add_cancel]
  have hFstar_ae : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ F n ω / (n : ℝ)) atTop (𝓝 (Fstar ω)) := by
    filter_upwards [hg_ae, hT.ae_tendsto_birkhoffAverage_condExp hF1_int] with ω hgw hbw
    refine (hgw.add hbw).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn; exact (hdecomp hn ω).symm
  have hFstar_L1 : Tendsto (fun n : ℕ ↦ ∫ ω, |F n ω / (n : ℝ) - Fstar ω| ∂μ) atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun n : ℕ ↦ (∫ ω, |G n ω / (n : ℝ) - g ω| ∂μ) +
        ∫ ω, |birkhoffAverage ℝ T (F 1) n ω - h₁ ω| ∂μ) atTop (𝓝 0) := by
      simpa using hg_L1.add (tendsto_integral_abs_birkhoffAverage_sub_condExp_of_integrable hT
        hF1_int)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
      hsum0
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hG_diff_int : Integrable (fun ω ↦ |G n ω / (n : ℝ) - g ω|) μ :=
      (((hG_coc.integrable hn).div_const (n : ℝ)).sub hg_int).abs
    have hB_diff_int : Integrable (fun ω ↦ |birkhoffAverage ℝ T (F 1) n ω - h₁ ω|) μ :=
      ((integrable_birkhoffAverage_of_integrable hT hF1_int n).sub hh₁_int).abs
    have hF_diff_int : Integrable (fun ω ↦ |F n ω / (n : ℝ) - Fstar ω|) μ :=
      (((hF.integrable hn).div_const (n : ℝ)).sub hFstar_int).abs
    rw [← integral_add hG_diff_int hB_diff_int]
    refine integral_mono hF_diff_int (hG_diff_int.add hB_diff_int) fun ω ↦ ?_
    dsimp only [Fstar]
    rw [hdecomp hn ω, show G n ω / (n : ℝ) + birkhoffAverage ℝ T (F 1) n ω - (g ω + h₁ ω) =
      (G n ω / (n : ℝ) - g ω) + (birkhoffAverage ℝ T (F 1) n ω - h₁ ω) by ring]
    exact abs_add_le _ _
  refine ⟨Fstar, hFstar_meas, hFstar_int,
    congrFun (MeasurableSpace.comp_eq_of_measurable_invariants hFstar_meas), hFstar_ae, hFstar_L1,
    fun _ hn ↦ ae_le_condExp_invariants_div_of_tendsto hT hF hFstar_meas hFstar_int hFstar_ae hn,
    ?_, hF.tendsto_integral_div_subadditiveConstant hT hbdd⟩
  rw [integral_add hg_int hh₁_int, hg_int_eq,
    hF.subadditiveConstant_nonposSubadditiveNormalization hT hbdd,
    integral_condExp (MeasurableSpace.invariants_le T), sub_add_cancel]

/-- The canonical `MeasurableSpace.invariants T`-measurable subadditive limit function of `F` over
`T` with respect to `μ`, extracted from `MeasurePreserving.exists_subadditive_limit` under its
hypotheses and defaulting to `0` otherwise. -/
noncomputable def subadditiveLimit (T : Ω → Ω) (F : ℕ → Ω → ℝ) (μ : Measure Ω) : Ω → ℝ := by
  classical exact
    if h : IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧ IsSubadditiveCocycle T F μ ∧
        BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) then
      have := h.1; (h.2.1.exists_subadditive_limit h.2.2.1 h.2.2.2).choose
    else 0

/-- Definitional expansion of `subadditiveLimit`. -/
lemma subadditiveLimit_def (T : Ω → Ω) (F : ℕ → Ω → ℝ) (μ : Measure Ω) :
    subadditiveLimit T F μ = by
      classical exact
        if h : IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧ IsSubadditiveCocycle T F μ ∧
            BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) then
          have := h.1; (h.2.1.exists_subadditive_limit h.2.2.1 h.2.2.2).choose
        else 0 := rfl

private lemma subadditiveLimit_spec [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    Measurable[MeasurableSpace.invariants T] (subadditiveLimit T F μ) ∧
      Integrable (subadditiveLimit T F μ) μ ∧
      (∀ ω, subadditiveLimit T F μ (T ω) = subadditiveLimit T F μ ω) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ F n ω / (n : ℝ)) atTop (𝓝 (subadditiveLimit T F μ ω))) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, |F n ω / (n : ℝ) - subadditiveLimit T F μ ω| ∂μ) atTop (𝓝 0) ∧
      (∀ ⦃n : ℕ⦄, 1 ≤ n →
        subadditiveLimit T F μ ≤ᵐ[μ] fun ω ↦ μ[F n | MeasurableSpace.invariants T] ω / (n : ℝ)) ∧
      ∫ ω, subadditiveLimit T F μ ω ∂μ = subadditiveConstant F μ ∧
      Tendsto (fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) atTop (𝓝 (subadditiveConstant F μ)) := by
  classical
  have hcond : IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧ IsSubadditiveCocycle T F μ ∧
      BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) := ⟨‹_›, hT, hF, hbdd⟩
  rw [subadditiveLimit_def, dite_eq_left hcond]
  exact (hcond.2.1.exists_subadditive_limit hcond.2.2.1 hcond.2.2.2).choose_spec

/-- `subadditiveLimit T F μ` is `MeasurableSpace.invariants T`-measurable for any `T`, `F`, `μ`. -/
theorem measurable_invariants_subadditiveLimit (T : Ω → Ω) (F : ℕ → Ω → ℝ) (μ : Measure Ω) :
    Measurable[MeasurableSpace.invariants T] (subadditiveLimit T F μ) := by
  classical rw [subadditiveLimit_def]; split_ifs with h
  · have := h.1; exact (h.2.1.exists_subadditive_limit h.2.2.1 h.2.2.2).choose_spec.1
  · exact measurable_const

/-- Function-level `T`-invariance `subadditiveLimit T F μ ∘ T = subadditiveLimit T F μ`. -/
@[simp, grind =]
theorem subadditiveLimit_comp (T : Ω → Ω) (F : ℕ → Ω → ℝ) (μ : Measure Ω) :
    subadditiveLimit T F μ ∘ T = subadditiveLimit T F μ :=
  MeasurableSpace.comp_eq_of_measurable_invariants (measurable_invariants_subadditiveLimit T F μ)

/-- Pointwise `T`-invariance `subadditiveLimit T F μ (T ω) = subadditiveLimit T F μ ω`. -/
theorem subadditiveLimit_comp_apply (T : Ω → Ω) (F : ℕ → Ω → ℝ) (μ : Measure Ω) (ω : Ω) :
    subadditiveLimit T F μ (T ω) = subadditiveLimit T F μ ω :=
  congrFun (subadditiveLimit_comp T F μ) ω

/-- Under finite-measure-preserving bounded-below subadditive dynamics, `subadditiveLimit T F μ` is
`μ`-integrable. -/
theorem integrable_subadditiveLimit [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    Integrable (subadditiveLimit T F μ) μ := (subadditiveLimit_spec hT hF hbdd).2.1

/-- Pointwise `μ`-almost-everywhere convergence of `F n ω / n` to `subadditiveLimit T F μ ω`. -/
theorem ae_tendsto_subadditiveLimit [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ F n ω / (n : ℝ)) atTop (𝓝 (subadditiveLimit T F μ ω)) :=
  (subadditiveLimit_spec hT hF hbdd).2.2.2.1

/-- `L¹(μ)` convergence of `F n / n` to `subadditiveLimit T F μ`. -/
theorem tendsto_integral_abs_sub_subadditiveLimit [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, |F n ω / (n : ℝ) - subadditiveLimit T F μ ω| ∂μ) atTop (𝓝 0) :=
  (subadditiveLimit_spec hT hF hbdd).2.2.2.2.1

/-- Almost-everywhere domination `subadditiveLimit T F μ ≤ᵐ[μ] μ[F n | invariants T] / n` for every
`n ≥ 1`. -/
theorem subadditiveLimit_ae_le_condExp_div [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1))
    {n : ℕ} (hn : 1 ≤ n) :
    subadditiveLimit T F μ ≤ᵐ[μ] fun ω ↦ μ[F n | MeasurableSpace.invariants T] ω / (n : ℝ) :=
  (subadditiveLimit_spec hT hF hbdd).2.2.2.2.2.1 hn

/-- Expectation identity `∫ ω, subadditiveLimit T F μ ω ∂μ = subadditiveConstant F μ`. -/
theorem integral_subadditiveLimit [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    ∫ ω, subadditiveLimit T F μ ω ∂μ = subadditiveConstant F μ :=
  (subadditiveLimit_spec hT hF hbdd).2.2.2.2.2.2.1

end KingmanSubadditiveErgodic

section ErgodicSubadditiveCollapse

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Ω → Ω} {F : ℕ → Ω → ℝ}

/-- On an ergodic probability space, `subadditiveLimit T F μ =ᵐ[μ] subadditiveConstant F μ`. -/
theorem _root_.Ergodic.subadditiveLimit_ae_eq_subadditiveConstant (hT : Ergodic T μ)
    (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    subadditiveLimit T F μ =ᵐ[μ] fun _ ↦ subadditiveConstant F μ := by
  have hint := integrable_subadditiveLimit hT.toMeasurePreserving hF hbdd
  have hce_self :
      μ[subadditiveLimit T F μ | MeasurableSpace.invariants T] = subadditiveLimit T F μ :=
    condExp_of_stronglyMeasurable (MeasurableSpace.invariants_le T)
      (measurable_invariants_subadditiveLimit T F μ).stronglyMeasurable hint
  have hce_const := hT.condExp_invariants_ae_eq_integral hint
  rw [hce_self, integral_subadditiveLimit hT.toMeasurePreserving hF hbdd] at hce_const
  exact hce_const

/-- **Ergodic subadditive pointwise convergence.** On a probability space `(Ω, μ)` with an ergodic
transformation `T`, for any subadditive cocycle `F` over `T` with bounded-below normalized
expectations, `F n ω / n` converges to `subadditiveConstant F μ` for `μ`-almost every `ω ∈ Ω`. -/
theorem _root_.Ergodic.ae_tendsto_div_subadditiveConstant (hT : Ergodic T μ)
    (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ F n ω / (n : ℝ)) atTop (𝓝 (subadditiveConstant F μ)) := by
  filter_upwards [ae_tendsto_subadditiveLimit hT.toMeasurePreserving hF hbdd,
    hT.subadditiveLimit_ae_eq_subadditiveConstant hF hbdd] with ω ht heq
  rwa [heq] at ht

/-- **Ergodic subadditive `L¹(μ)` convergence.** On a probability space `(Ω, μ)` with an ergodic
transformation `T`, for any subadditive cocycle `F` over `T` with bounded-below normalized
expectations, `∫ ω, |F n ω / n - subadditiveConstant F μ| ∂μ → 0` as `n → ∞`. -/
theorem _root_.Ergodic.tendsto_integral_abs_div_sub_subadditiveConstant (hT : Ergodic T μ)
    (hF : IsSubadditiveCocycle T F μ)
    (hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂μ) / (n : ℝ)) '' Set.Ici 1)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, |F n ω / (n : ℝ) - subadditiveConstant F μ| ∂μ) atTop (𝓝 0) := by
  refine (tendsto_integral_abs_sub_subadditiveLimit hT.toMeasurePreserving hF hbdd).congr fun n ↦ ?_
  refine integral_congr_ae ?_
  filter_upwards [hT.subadditiveLimit_ae_eq_subadditiveConstant hF hbdd] with ω heq
  rw [heq]

/-- Non-vacuity witness on `(Bool, uniformBoolMeasure)`: `strictSubadditiveWitnessCocycle n b / n`
converges a.e. to `0 < 1 / 2 = ∫ F 1`. -/
theorem ae_tendsto_strictSubadditiveWitnessCocycle_div :
    ∀ᵐ b ∂uniformBoolMeasure,
      Tendsto (fun n : ℕ ↦ strictSubadditiveWitnessCocycle n b / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [subadditiveConstant_strictSubadditiveWitnessCocycle] using
    ergodic_not_uniformBoolMeasure.ae_tendsto_div_subadditiveConstant
      isSubadditiveCocycle_strictSubadditiveWitnessCocycle
      bddBelow_strictSubadditiveWitnessCocycle

end ErgodicSubadditiveCollapse

end MeasureTheory
