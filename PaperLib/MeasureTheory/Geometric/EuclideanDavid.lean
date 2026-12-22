module

public import PaperLib.MeasureTheory.Geometric.AlbertiDichotomy
public import PaperLib.MeasureTheory.Geometric.EuclideanDavidLocus
public import PaperLib.MeasureTheory.Geometric.EuclideanDavidOpenness

import PaperLib.MeasureTheory.Covering.AsymptoticallyDoubling
import PaperLib.MeasureTheory.Geometric.MetricDensity
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Euclidean David Inclusion from `n` Independent Alberti Representations

This module proves Bate's Euclidean David inclusion theorem on top of
`PaperLib.MeasureTheory.Geometric.AlbertiDichotomy`,
`PaperLib.MeasureTheory.Geometric.EuclideanDavidLocus`, and
`PaperLib.MeasureTheory.Geometric.EuclideanDavidOpenness`:

1. **Multi-step chaining and openness**
   (`exists_openness_compact_of_n_independent_boundedBiLipAlbertiReps_on`,
   `exists_openness_compact_of_n_independent_boundedBiLipAlbertiReps`): starting from the good-cone
   curve loci extracted by `exists_good_alberti_cone_loci`, chaining `n` steps across density
   layers produces compact `K'₀ ⊆ K'₁ ⊆ A` with `0 < volume (f '' K'₀)` and `(3/4)`-openness
   density, whence `¬ PurelyUnrectifiable n A` whenever `μH[n] A < ∞`.
2. **`[Nontrivial]` witnesses** on `ℝ`.

## Main declarations

- `MeasureTheory.exists_openness_compact_of_n_independent_boundedBiLipAlbertiReps_on`,
  `MeasureTheory.exists_openness_compact_of_n_independent_boundedBiLipAlbertiReps`
- `MeasureTheory.not_purelyUnrectifiable_of_n_independent_boundedBiLipAlbertiReps_on`,
  `MeasureTheory.not_purelyUnrectifiable_of_n_independent_boundedBiLipAlbertiReps_subset`,
  `MeasureTheory.not_purelyUnrectifiable_of_n_independent_boundedBiLipAlbertiReps`
- `MeasureTheory.not_purelyUnrectifiable_unitInterval_davidWitness`,
  `MeasureTheory.purelyUnrectifiable_singleton_davidNegativeWitness`

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace MeasureTheory
open scoped ENNReal NNReal Topology InnerProductSpace

namespace MeasureTheory

/-! ### Part 1: Euclidean David Inclusion from `n` Independent Alberti Representations -/

section EuclideanDavidInclusion

private lemma xiSeparated_basis_coeffs {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {w : Fin n → EuclideanSpace ℝ (Fin n)} (hw : AreXiSeparatedVectors ξ w)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∃ c : Fin n → ℝ, (∑ i, c i • w i = u) ∧ ∀ i, ξ * ‖c i • w i‖ ≤ ‖u‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hli : LinearIndependent ℝ w := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    by_contra hne
    have hlt := hw c (fun h0 ↦ hne (congrFun h0 i)) i
    rw [hc, norm_zero] at hlt; linarith [mul_nonneg hξ (norm_nonneg (c i • w i))]
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hsum : ∑ i, b.repr u i • w i = u := by
    simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank] using b.sum_repr u
  refine ⟨fun i ↦ b.repr u i, hsum, fun i ↦ ?_⟩
  by_cases hi : b.repr u i = 0
  · simp [hi]
  · exact (hw (b.repr u) (fun h0 ↦ hi (congrFun h0 i)) i).le.trans_eq (by rw [hsum])

private structure GoodConeData {K : Type*} [MetricSpace K] [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} (μ : Measure K) (f : K → EuclideanSpace ℝ (Fin n)) (C_lip : ℝ≥0)
    (M Lmax : ℝ) (e : Fin n → EuclideanSpace ℝ (Fin n)) (σ : Fin n → ℝ)
    (ζ δ_spd ρ ε₁ : ℝ) (A : Set K) {S : Fin n → Set K}
    (𝒜 : ∀ i, BoundedBiLipAlbertiRep μ (S i) M Lmax) where
  (N₀ m₀ m₁ : ℕ) (c_rep : ℝ) (w : Fin n → EuclideanSpace ℝ (Fin n)) (K_base K_good : Set K)
  (w_est : Fin n → BoundedBiLipCurve K M Lmax × ℝ → ℝ≥0∞)
  (S₀ S₁ : Fin n → Set (BoundedBiLipCurve K M Lmax × ℝ))
  (hc_rep : 0 < c_rep) (hK_base : IsCompact K_base) (hK_good : IsCompact K_good)
  (hKg_sub : K_good ⊆ K_base) (hKb_sub : K_base ⊆ A) (hKg_pos : 0 < μ K_good)
  (hw_prop : ∀ i, w i ∈ albertiCone (e i) (σ i) \ {0} ∧ δ_spd ≤ ⟪w i, e i⟫_ℝ ∧
    ‖w i‖ ≤ (C_lip : ℝ) * max 0 M)
  (hw_sep : AreXiSeparatedVectors (2 * ζ) w) (hw_meas : ∀ i, Measurable (w_est i))
  (hS_meas : ∀ i, MeasurableSet (S₀ i) ∧ MeasurableSet (S₁ i) ∧ S₁ i ⊆ S₀ i)
  (hS₀_prop : ∀ i p, p ∈ S₀ i → p.2 ∈ p.1.dom ∧ p.1.extendFun p.2 ∈ K_base ∧
    ((N₀ : ℝ≥0∞) + 1)⁻¹ ≤ w_est i p ∧ w_est i p ≤ (N₀ : ℝ≥0∞) + 1 ∧
    p ∈ secantLocus f M Lmax (w i) ρ m₀)
  (hS₁_prop : ∀ i γ t, (γ, t) ∈ S₁ i → (γ, t) ∈ S₀ i ∧
    ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 / ((m₁ : ℝ) + 1) →
      ENNReal.ofReal ((1 - ε₁) * (2 * (q : ℝ))) ≤
        volume ({t' : ℝ | (γ, t') ∈ S₀ i} ∩ closedBall t (q : ℝ)))
  (h_lb : ∀ i {B : Set K}, MeasurableSet B → B ⊆ K_good →
    ENNReal.ofReal (c_rep / 2) * μ B ≤
      ∫⁻ γ, ∫⁻ t in {t : ℝ | (γ, t) ∈ S₁ i ∧ γ.extendFun t ∈ B},
        w_est i (γ, t) ∂volume ∂(𝒜 i).prob)
  (h_ub : ∀ i {B : Set K}, MeasurableSet B →
    ∫⁻ γ, ∫⁻ t in {t : ℝ | (γ, t) ∈ S₀ i ∧ γ.extendFun t ∈ B},
      w_est i (γ, t) ∂volume ∂(𝒜 i).prob ≤ μ B)

private lemma exists_good_alberti_cone_data {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure K} [IsFiniteMeasure μ] {A : Set K} (hA_comp : IsCompact A) (hA_pos : 0 < μ A)
    {f : K → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0} (hf : LipschitzWith C_lip f)
    {M Lmax : ℝ} {e : Fin n → EuclideanSpace ℝ (Fin n)} {σ : Fin n → ℝ}
    {ζ δ_spd : ℝ} (hδ_spd : 0 < δ_spd)
    (hsep : AreXiSeparatedCones (2 * ζ) (fun i ↦ albertiCone (e i) (σ i)))
    {S : Fin n → Set K} (hAS : ∀ i, A ⊆ S i)
    (𝒜 : ∀ i, BoundedBiLipAlbertiRep μ (S i) M Lmax)
    (hcone : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      f (γ.toFun t) - f (γ.toFun s) ∈ albertiCone (e i) (σ i))
    (hspd : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      δ_spd * ((t : ℝ) - (s : ℝ)) ≤ ⟪f (γ.toFun t) - f (γ.toFun s), e i⟫_ℝ)
    {ρ ε₁ : ℝ} (hρ : 0 < ρ) (hε₁ : ε₁ ∈ Ioo 0 1) :
    Nonempty (GoodConeData μ f C_lip M Lmax e σ ζ δ_spd ρ ε₁ A 𝒜) := by
  obtain ⟨N₀, m₀, m₁, c_rep, w, K_base, K_good, S₀, S₁, hc_rep, hK_base, hK_good,
      hKg_sub, hKb_sub, hKg_pos, hw_prop, hw_sep, hS_meas, hS₀_prop, hS₁_prop, h_lb, h_ub⟩ :=
    exists_good_alberti_cone_loci hn hA_comp hA_pos hf hδ_spd hsep hAS 𝒜 hcone hspd hρ hε₁
  exact ⟨⟨N₀, m₀, m₁, c_rep, w, K_base, K_good, fun i ↦ curveDensityEst (𝒜 i), S₀, S₁,
    hc_rep, hK_base, hK_good, hKg_sub, hKb_sub, hKg_pos, hw_prop, hw_sep,
    fun i ↦ measurable_curveDensityEst (𝒜 i), hS_meas, hS₀_prop, hS₁_prop, h_lb, h_ub⟩⟩

private lemma david_step_window_measure {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {n : ℕ} {μ : Measure K} {f : K → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0}
    {M Lmax : ℝ} {e : Fin n → EuclideanSpace ℝ (Fin n)} {σ : Fin n → ℝ}
    {ζ δ_spd ρ ε₁ : ℝ} {A : Set K} {S : Fin n → Set K}
    {𝒜 : ∀ i, BoundedBiLipAlbertiRep μ (S i) M Lmax}
    (gd : GoodConeData μ f C_lip M Lmax e σ ζ δ_spd ρ ε₁ A 𝒜) (i : Fin n)
    (hε₁ : ε₁ ∈ Ioo 0 1) {s c C_c r_win : ℝ} (hs : 0 < s) (hr_win : 0 < r_win)
    (hc_bd : |c| ≤ C_c * s) (hCc_nn : 0 ≤ C_c) (h_eps : ε₁ * (C_c + r_win) ≤ r_win / 4)
    (h_rad1 : (C_c + r_win) * s < 1 / ((gd.m₁ : ℝ) + 1))
    (γ : BoundedBiLipCurve K M Lmax) (t : ℝ) (ht : (γ, t) ∈ gd.S₁ i) :
    ENNReal.ofReal (r_win * s) ≤
      volume ({t' : ℝ | (γ, t') ∈ gd.S₀ i} ∩ closedBall (t + c) (r_win * s)) := by
  let r_real := (C_c + r_win) * s
  have hr_pos : 0 < r_real := mul_pos (add_pos_of_nonneg_of_pos hCc_nn hr_win) hs
  obtain ⟨q, hq_lo, hq_hi⟩ :=
    exists_rat_btwn (lt_min (by linarith : r_real < 2 * r_real) h_rad1)
  have hsub_cb : closedBall (t + c) (r_win * s) ⊆ closedBall t (q : ℝ) := fun t' ht' ↦ by
    rw [mem_closedBall, Real.dist_eq] at ht' ⊢
    have := abs_sub_le t' (t + c) t
    have : |(t + c) - t| ≤ C_c * s := by simpa [add_sub_cancel_left] using hc_bd
    linarith [hq_lo.le]
  let A_γ := {t' : ℝ | (γ, t') ∈ gd.S₀ i}
  have hAγ_meas : MeasurableSet A_γ :=
    (gd.hS_meas i).1.preimage (measurable_const.prodMk measurable_id)
  have h_cov :=
    (gd.hS₁_prop i γ t ht).2 q (hr_pos.trans hq_lo) (hq_hi.trans_le (min_le_right _ _))
  have h_diff_le :
      volume (closedBall t (q : ℝ) \ A_γ) ≤ ENNReal.ofReal (ε₁ * (2 * (q : ℝ))) := by
    have h1 := add_le_add h_cov (le_refl (volume (closedBall t (q : ℝ) \ A_γ)))
    rw [Set.inter_comm A_γ, measure_inter_add_sdiff (closedBall t (q : ℝ)) hAγ_meas,
      Real.volume_closedBall] at h1
    rw [show ENNReal.ofReal (2 * (q : ℝ)) =
        ENNReal.ofReal ((1 - ε₁) * (2 * (q : ℝ))) + ENNReal.ofReal (ε₁ * (2 * (q : ℝ))) by
      rw [← ENNReal.ofReal_add (mul_nonneg (sub_pos.mpr hε₁.2).le (by linarith))
        (mul_nonneg hε₁.1.le (by linarith))]; ring_nf] at h1
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h1
  have h_split_2 : volume (closedBall (t + c) (r_win * s)) ≤
      volume (A_γ ∩ closedBall (t + c) (r_win * s)) + volume (closedBall t (q : ℝ) \ A_γ) :=
    (measure_mono fun u hu ↦ (em (u ∈ A_γ)).elim (fun h ↦ Or.inl ⟨h, hu⟩)
      (fun h ↦ Or.inr ⟨hsub_cb hu, h⟩)).trans (measure_union_le _ _)
  have h_ineq : ENNReal.ofReal (r_win * s) + ENNReal.ofReal (ε₁ * (2 * (q : ℝ))) ≤
      ENNReal.ofReal (2 * (r_win * s)) := by
    rw [← ENNReal.ofReal_add (mul_pos hr_win hs).le (mul_nonneg hε₁.1.le (by linarith))]
    have hq2 : (q : ℝ) < 2 * r_real := hq_hi.trans_le (min_le_left _ _)
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hε₁.1])
  rw [Real.volume_closedBall] at h_split_2
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
    (h_ineq.trans (h_split_2.trans (add_le_add le_rfl h_diff_le)))

private lemma david_chaining_step {K : Type*} [MetricSpace K] [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {μ : Measure K} {f : K → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0}
    {M Lmax : ℝ} {e : Fin n → EuclideanSpace ℝ (Fin n)} {σ : Fin n → ℝ}
    {ζ δ_spd ρ ε₁ : ℝ} {A : Set K} {S : Fin n → Set K}
    {𝒜 : ∀ i, BoundedBiLipAlbertiRep μ (S i) M Lmax}
    (gd : GoodConeData μ f C_lip M Lmax e σ ζ δ_spd ρ ε₁ A 𝒜) (i : Fin n)
    (hρ0 : 0 ≤ ρ) (hε₁ : ε₁ ∈ Ioo 0 1) {B : Set K} (hB_comp : IsCompact B)
    (hBK : B ⊆ gd.K_good) {s c C_c r_win L_step δ_step : ℝ} (hs : 0 < s) (hr_win : 0 < r_win)
    (hc_bd : |c| ≤ C_c * s) (hCc_nn : 0 ≤ C_c) (h_eps : ε₁ * (C_c + r_win) ≤ r_win / 4)
    (h_rad0 : (C_c + r_win) * s < 1 / ((gd.m₀ : ℝ) + 1))
    (h_rad1 : (C_c + r_win) * s < 1 / ((gd.m₁ : ℝ) + 1))
    (hL_step : max 0 M * (C_c + r_win) ≤ L_step)
    (hδ_step : ρ * (C_c + r_win) + r_win * ‖gd.w i‖ ≤ δ_step) (hf_cont : Continuous f) :
    let B_next := {y ∈ gd.K_base | ∃ x ∈ B, dist y x ≤ L_step * s ∧
      dist (f y) (f x + c • gd.w i) ≤ δ_step * s}
    IsCompact B_next ∧ B_next ⊆ gd.K_base ∧
      ENNReal.ofReal (gd.c_rep / (4 * ((gd.N₀ : ℝ) + 1) ^ 2)) * μ B ≤ μ B_next := by
  intro B_next; classical
  have hP_comp : IsCompact {q ∈ B ×ˢ gd.K_base | dist q.2 q.1 ≤ L_step * s ∧
      dist (f q.2) (f q.1 + c • gd.w i) ≤ δ_step * s} :=
    (hB_comp.prod gd.hK_base).of_isClosed_subset ((hB_comp.prod gd.hK_base).isClosed.inter
      ((isClosed_le (continuous_snd.dist continuous_fst) continuous_const).inter
        (isClosed_le ((hf_cont.comp continuous_snd).dist
          ((hf_cont.comp continuous_fst).add continuous_const)) continuous_const))) fun _ h ↦ h.1
  have hBn_comp : IsCompact B_next :=
    (show B_next = Prod.snd '' {q ∈ B ×ˢ gd.K_base | dist q.2 q.1 ≤ L_step * s ∧
        dist (f q.2) (f q.1 + c • gd.w i) ≤ δ_step * s} by
      ext y; simp only [B_next, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
      exact ⟨fun ⟨hyK, x, hxB, h1, h2⟩ ↦ ⟨x, y, ⟨⟨hxB, hyK⟩, h1, h2⟩, rfl⟩,
        fun ⟨x, _, ⟨⟨hxB, hyK⟩, h1, h2⟩, hyy⟩ ↦ hyy ▸ ⟨hyK, x, hxB, h1, h2⟩⟩) ▸
      hP_comp.image continuous_snd
  refine ⟨hBn_comp, fun _ h ↦ h.1, ?_⟩
  let K_fun (γ : BoundedBiLipCurve K M Lmax) (t' t : ℝ) : ℝ≥0∞ :=
    if t' ∈ {t' : ℝ | (γ, t') ∈ gd.S₀ i} ∧
        t ∈ {t : ℝ | (γ, t) ∈ gd.S₁ i ∧ γ.extendFun t ∈ B} ∧ |t' - (t + c)| ≤ r_win * s
      then gd.w_est i (γ, t) else 0
  have hK_meas (γ : BoundedBiLipCurve K M Lmax) : Measurable (Function.uncurry (K_fun γ)) :=
    Measurable.ite ((((gd.hS_meas i).1.preimage (measurable_const.prodMk measurable_id)).preimage
        measurable_fst).inter ((measurable_gamma_slice (gd.hS_meas i).2.1
          hB_comp.isClosed.measurableSet γ).preimage measurable_snd |>.inter
        (isClosed_le ((continuous_fst.sub (continuous_snd.add continuous_const)).abs)
          continuous_const).measurableSet))
      ((gd.hw_meas i).comp (measurable_const.prodMk measurable_snd)) measurable_const
  have h_gamma_lb (γ : BoundedBiLipCurve K M Lmax) :
      ENNReal.ofReal (r_win * s) *
          ∫⁻ t in {t : ℝ | (γ, t) ∈ gd.S₁ i ∧ γ.extendFun t ∈ B},
            gd.w_est i (γ, t) ∂volume ≤
        ∫⁻ t', ∫⁻ t, K_fun γ t' t ∂volume ∂volume := by
    rw [lintegral_lintegral_swap (hK_meas γ).aemeasurable]
    let B_γ := {t : ℝ | (γ, t) ∈ gd.S₁ i ∧ γ.extendFun t ∈ B}
    rw [← lintegral_indicator (measurable_gamma_slice (gd.hS_meas i).2.1
        hB_comp.isClosed.measurableSet γ), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ∈ B_γ
    · have hmS₀ : MeasurableSet {t' : ℝ | (γ, t') ∈ gd.S₀ i} :=
        (gd.hS_meas i).1.preimage (measurable_const.prodMk measurable_id)
      have heq : (fun t' : ℝ ↦ K_fun γ t' t) =
          ({t' : ℝ | (γ, t') ∈ gd.S₀ i} ∩ closedBall (t + c) (r_win * s)).indicator
            (fun _ ↦ gd.w_est i (γ, t)) := by
        ext t'; simp only [K_fun, Set.indicator_apply, mem_inter_iff, mem_ofPred_eq,
          mem_closedBall, Real.dist_eq]; split_ifs <;> simp_all [B_γ]
      rw [Set.indicator_of_mem (ht : t ∈ B_γ), heq,
        lintegral_indicator (hmS₀.inter measurableSet_closedBall), setLIntegral_const, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (david_step_window_measure gd i hε₁ hs hr_win hc_bd hCc_nn h_eps h_rad1 γ t ht.1) bot_le
    · simp [K_fun, B_γ, ht]
  have h_gamma_ub (γ : BoundedBiLipCurve K M Lmax) :
      ∫⁻ t', ∫⁻ t, K_fun γ t' t ∂volume ∂volume ≤
        ((gd.N₀ : ℝ≥0∞) + 1) ^ 2 * ENNReal.ofReal (2 * r_win * s) *
          ∫⁻ t' in {t' : ℝ | (γ, t') ∈ gd.S₀ i ∧ γ.extendFun t' ∈ B_next},
            gd.w_est i (γ, t') ∂volume := by
    let B'_γ := {t' : ℝ | (γ, t') ∈ gd.S₀ i ∧ γ.extendFun t' ∈ B_next}
    have h_inner (t' : ℝ) : ∫⁻ t, K_fun γ t' t ∂volume ≤
        B'_γ.indicator (fun t' ↦ ((gd.N₀ : ℝ≥0∞) + 1) ^ 2 * ENNReal.ofReal (2 * r_win * s) *
          gd.w_est i (γ, t')) t' := by
      by_cases hex : ∃ t, (γ, t) ∈ gd.S₁ i ∧ γ.extendFun t ∈ B ∧ |t' - (t + c)| ≤ r_win * s
      · by_cases ht'0 : (γ, t') ∈ gd.S₀ i
        · obtain ⟨t, ht1, htB, htc⟩ := hex
          have hp0 := gd.hS₀_prop i (γ, t) (gd.hS₁_prop i γ t ht1).1
          have hp'0 := gd.hS₀_prop i (γ, t') ht'0
          have hdt : |t' - t| ≤ (C_c + r_win) * s := by
            have := abs_add_le (t' - (t + c)) c
            rw [show t' - (t + c) + c = t' - t by ring] at this; linarith
          have hdy : dist (γ.extendFun t') (γ.extendFun t) ≤ L_step * s := by
            rw [γ.extendFun_apply hp'0.1, γ.extendFun_apply hp0.1]
            exact (γ.dist_le ⟨t', hp'0.1⟩ ⟨t, hp0.1⟩).trans <|
              (mul_le_mul_of_nonneg_right (le_max_right 0 M) (abs_nonneg _)).trans <|
              (mul_le_mul_of_nonneg_left hdt (le_max_left 0 M)).trans
              (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hL_step hs.le)
          have hdf :
              dist (f (γ.extendFun t')) (f (γ.extendFun t) + c • gd.w i) ≤ δ_step * s := by
            have hsec := (mem_secantLocus_iff.mp hp0.2.2.2.2).2 t' hp'0.1 (hdt.trans_lt h_rad0)
            have htri : ‖f (γ.extendFun t') - (f (γ.extendFun t) + c • gd.w i)‖ ≤
                ‖f (γ.extendFun t') - f (γ.extendFun t) - (t' - t) • gd.w i‖ +
                ‖(t' - t - c) • gd.w i‖ := by
              rw [show f (γ.extendFun t') - (f (γ.extendFun t) + c • gd.w i) =
                (f (γ.extendFun t') - f (γ.extendFun t) - (t' - t) • gd.w i) +
                  (t' - t - c) • gd.w i by module]; exact norm_add_le _ _
            have htc' : |t' - t - c| ≤ r_win * s := by
              rwa [show t' - t - c = t' - (t + c) by ring]
            have h_bd : ‖f (γ.extendFun t') - (f (γ.extendFun t) + c • gd.w i)‖ ≤
                ρ * |t' - t| + |t' - t - c| * ‖gd.w i‖ := by
              simpa [norm_smul, Real.norm_eq_abs] using htri.trans (add_le_add hsec le_rfl)
            rw [dist_eq_norm]
            exact h_bd.trans (((add_le_add (mul_le_mul_of_nonneg_left hdt hρ0)
              (mul_le_mul_of_nonneg_right htc' (norm_nonneg _))).trans_eq (by ring)).trans
                (mul_le_mul_of_nonneg_right hδ_step hs.le))
          have hmem_B' : t' ∈ B'_γ := ⟨ht'0, hp'0.2.1, γ.extendFun t, htB, hdy, hdf⟩
          rw [Set.indicator_of_mem hmem_B']
          have hsub_t : ∫⁻ t, K_fun γ t' t ∂volume ≤
              ∫⁻ _t in closedBall (t' - c) (r_win * s), ((gd.N₀ : ℝ≥0∞) + 1) ∂volume := by
            rw [← lintegral_indicator measurableSet_closedBall]
            refine lintegral_mono fun t ↦ ?_
            by_cases hcond : t' ∈ {t' : ℝ | (γ, t') ∈ gd.S₀ i} ∧
                t ∈ {t : ℝ | (γ, t) ∈ gd.S₁ i ∧ γ.extendFun t ∈ B} ∧
                |t' - (t + c)| ≤ r_win * s
            · have htcb : t ∈ closedBall (t' - c) (r_win * s) := by
                rw [mem_closedBall, Real.dist_eq, show t - (t' - c) = -(t' - (t + c)) by ring,
                  abs_neg]; exact hcond.2.2
              simp only [K_fun, hcond, and_self, ↓reduceIte, Set.indicator_of_mem htcb]
              exact (gd.hS₀_prop i (γ, t) (gd.hS₁_prop i γ t hcond.2.1.1).1).2.2.2.1
            · rw [show K_fun γ t' t = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
              exact bot_le
          exact (hsub_t.trans_eq (by rw [setLIntegral_const, Real.volume_closedBall, ← mul_assoc])
            ).trans ((le_mul_of_one_le_right bot_le ((ENNReal.mul_inv_cancel (by simp)
              (by simp)).ge.trans (mul_le_mul_of_nonneg_left hp'0.2.2.1 bot_le))).trans_eq
              (by rw [pow_two]; ring))
        · simp [K_fun, ht'0]
      · have h0 (t : ℝ) : K_fun γ t' t = 0 := by
          dsimp [K_fun]
          split_ifs with h <;> [exact absurd ⟨t, h.2.1.1, h.2.1.2, h.2.2⟩ hex; rfl]
        simp_rw [h0, lintegral_zero]; exact bot_le
    refine (lintegral_mono h_inner).trans_eq ?_
    rw [lintegral_indicator (measurable_gamma_slice (gd.hS_meas i).1
        hBn_comp.isClosed.measurableSet γ), lintegral_const_mul' _ _
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) ENNReal.ofReal_ne_top)]
  have h_tot : ENNReal.ofReal (r_win * s) * (ENNReal.ofReal (gd.c_rep / 2) * μ B) ≤
      ((gd.N₀ : ℝ≥0∞) + 1) ^ 2 * ENNReal.ofReal (2 * r_win * s) * μ B_next := calc
    ENNReal.ofReal (r_win * s) * (ENNReal.ofReal (gd.c_rep / 2) * μ B)
        ≤ ∫⁻ γ, ENNReal.ofReal (r_win * s) * ∫⁻ t in {t : ℝ | (γ, t) ∈ gd.S₁ i ∧
            γ.extendFun t ∈ B}, gd.w_est i (γ, t) ∂volume ∂(𝒜 i).prob := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_of_nonneg_left (gd.h_lb i hB_comp.isClosed.measurableSet hBK) bot_le
      _ ≤ ∫⁻ γ, ((gd.N₀ : ℝ≥0∞) + 1) ^ 2 * ENNReal.ofReal (2 * r_win * s) *
            ∫⁻ t' in {t' : ℝ | (γ, t') ∈ gd.S₀ i ∧ γ.extendFun t' ∈ B_next},
              gd.w_est i (γ, t') ∂volume ∂(𝒜 i).prob :=
          lintegral_mono fun γ ↦ (h_gamma_lb γ).trans (h_gamma_ub γ)
      _ ≤ ((gd.N₀ : ℝ≥0∞) + 1) ^ 2 * ENNReal.ofReal (2 * r_win * s) * μ B_next := by
          rw [lintegral_const_mul' _ _
            (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) ENNReal.ofReal_ne_top)]
          exact mul_le_mul_of_nonneg_left (gd.h_ub i hBn_comp.isClosed.measurableSet) bot_le
  rw [show ENNReal.ofReal (2 * r_win * s) = 2 * ENNReal.ofReal (r_win * s) by
      rw [mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]] at h_tot
  have h_cancel : ENNReal.ofReal (gd.c_rep / 2) * μ B ≤
      2 * ((gd.N₀ : ℝ≥0∞) + 1) ^ 2 * μ B_next :=
    (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (mul_pos hr_win hs)).ne'
      ENNReal.ofReal_ne_top).mp (h_tot.trans_eq (by ring))
  have hden_top : (2 : ℝ≥0∞) * ((gd.N₀ : ℝ≥0∞) + 1) ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp))
  have hdiv : ENNReal.ofReal (gd.c_rep / 2) / (2 * ((gd.N₀ : ℝ≥0∞) + 1) ^ 2) * μ B ≤
      μ B_next := by
    rwa [← ENNReal.mul_le_mul_iff_right (by positivity) hden_top, ← mul_assoc,
      ENNReal.mul_div_cancel (by positivity) hden_top]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ bot_le) hdiv
  rw [show (2 : ℝ≥0∞) * ((gd.N₀ : ℝ≥0∞) + 1) ^ 2 =
      ENNReal.ofReal (2 * ((gd.N₀ : ℝ) + 1) ^ 2) by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one], ← ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))

private lemma david_chaining_n_steps {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {n : ℕ} (hn : 1 ≤ n) {μ : Measure K} {f : K → EuclideanSpace ℝ (Fin n)}
    {C_lip : ℝ≥0} (hf : LipschitzWith C_lip f) {M Lmax : ℝ}
    {e : Fin n → EuclideanSpace ℝ (Fin n)} {σ : Fin n → ℝ} {ζ δ_spd ρ ε₁ : ℝ} {A : Set K}
    {S : Fin n → Set K} {𝒜 : ∀ i, BoundedBiLipAlbertiRep μ (S i) M Lmax}
    (gd : GoodConeData μ f C_lip M Lmax e σ ζ δ_spd ρ ε₁ A 𝒜)
    {η r₀ Φ C_c r_win L_step δ_step ε_K : ℝ} (hc_rep_le : gd.c_rep ≤ 2) (hρ0 : 0 ≤ ρ)
    (hε₁ : ε₁ ∈ Ioo 0 1) (hζ : 0 < ζ) (hη : 0 < η) (hΦ : 0 < Φ) (hCc_nn : 0 ≤ C_c)
    (hr_win : 0 < r_win) (h_w_min : ∀ i, Φ ≤ 2 * ζ * C_c * ‖gd.w i‖)
    (h_eps : ε₁ * (C_c + r_win) ≤ r_win / 4) (hL_step : max 0 M * (C_c + r_win) ≤ L_step)
    (hδ_step : ρ * (C_c + r_win) + r_win * (∑ i, ‖gd.w i‖) ≤ δ_step)
    (h_init_ball : Φ / (4 * ((C_lip : ℝ) + 1)) + n * L_step < 1)
    (h_init_img : (C_lip : ℝ) * (Φ / (4 * ((C_lip : ℝ) + 1))) + n * δ_step ≤ Φ / 2)
    (hlo : ∀ x ∈ gd.K_good, ∀ r ∈ Ioo (0 : ℝ) r₀, ENNReal.ofReal (η * r ^ n) ≤ μ (ball x r))
    {K_cur K_next : Set K} (hK_cur_sub : K_cur ⊆ gd.K_good)
    (hK_next : IsCompact K_next) (hK_next_sub : K_next ⊆ gd.K_good)
    {R_dens : ℝ} (h_dens : ∀ x ∈ K_cur, ∀ r ∈ Ioo (0 : ℝ) R_dens,
      μ (ball x r \ K_next) < ENNReal.ofReal (ε_K * r ^ n))
    (hε_K_pos : 0 < ε_K) (hε_K_half : ε_K ≤ η / 2)
    (hε_K_step : n * ε_K ≤ (gd.c_rep / (4 * ((gd.N₀ : ℝ) + 1) ^ 2)) ^ n * (η / 2) *
      (Φ / (4 * ((C_lip : ℝ) + 1))) ^ n / 2)
    {x₀ : K} (hx₀ : x₀ ∈ K_cur) {s : ℝ} (hs_pos : 0 < s) (hs_r0 : s < r₀)
    (hs_Rd : s < R_dens)
    (hs_rad0 : (C_c + r_win) * s < 1 / ((gd.m₀ : ℝ) + 1))
    (hs_rad1 : (C_c + r_win) * s < 1 / ((gd.m₁ : ℝ) + 1))
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ ≤ Φ * s) :
    ∃ B_end : Set K, IsCompact B_end ∧ B_end ⊆ K_next ∩ ball x₀ s ∧
      ENNReal.ofReal ((gd.c_rep / (4 * ((gd.N₀ : ℝ) + 1) ^ 2)) ^ n * (η / 2) *
        (Φ / (4 * ((C_lip : ℝ) + 1))) ^ n / 2 * s ^ n) ≤ μ B_end ∧
      ∀ y ∈ B_end, dist (f y) (f x₀ + u) ≤ (Φ / 2) * s := by
  classical
  obtain ⟨c_coeff, hc_sum, hc_bd_raw⟩ :=
    xiSeparated_basis_coeffs hn (by positivity) gd.hw_sep u
  have hc_bd (i : Fin n) : |c_coeff i| ≤ C_c * s := by
    have h1 := (hc_bd_raw i).trans hu; rw [norm_smul, Real.norm_eq_abs, ← mul_assoc] at h1
    have hwi_pos : 0 < ‖gd.w i‖ := by
      by_contra! h0; have := h_w_min i
      rw [le_antisymm h0 (norm_nonneg _), mul_zero] at this; linarith
    rw [show 2 * ζ * |c_coeff i| * ‖gd.w i‖ = |c_coeff i| * (2 * ζ * ‖gd.w i‖) by ring] at h1
    exact le_of_mul_le_mul_right (h1.trans ((mul_le_mul_of_nonneg_right (h_w_min i)
      hs_pos.le).trans_eq (by ring))) (by positivity)
  let c_step := gd.c_rep / (4 * ((gd.N₀ : ℝ) + 1) ^ 2)
  have hc_rep_pos := gd.hc_rep; have hc_step_pos : 0 < c_step := by positivity
  have hc_step_le : c_step ≤ 1 := (div_le_one (by positivity)).mpr
    (hc_rep_le.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) gd.N₀]))
  let r_ratio := Φ / (4 * ((C_lip : ℝ) + 1)); have hr_ratio_pos : 0 < r_ratio := by positivity
  have hL_step_nn : 0 ≤ L_step := (mul_nonneg (le_max_left 0 M) (by linarith)).trans hL_step
  have hr_ratio_lt : r_ratio < 1 := by
    have : 0 ≤ n * L_step := mul_nonneg (Nat.cast_nonneg n) hL_step_nn; linarith
  let r_init := r_ratio * s; let c₀ := (η / 2) * r_ratio ^ n
  have hr_init_pos : 0 < r_init := mul_pos hr_ratio_pos hs_pos
  have hr_init_lt : r_init < s := mul_lt_of_lt_one_left hs_pos hr_ratio_lt
  have h_n_eps : (n : ℝ) * ε_K ≤ c_step ^ n * c₀ / 2 := by
    simpa only [c_step, c₀, r_ratio, mul_assoc] using hε_K_step
  have h_init_sum : r_init + (n : ℝ) * (L_step * s) < s :=
    (show r_init + (n : ℝ) * (L_step * s) = (r_ratio + n * L_step) * s by dsimp [r_init]; ring
      ).trans_lt ((mul_lt_mul_of_pos_right h_init_ball hs_pos).trans_eq (one_mul s))
  have hB0_lb : ENNReal.ofReal (c₀ * s ^ n) ≤ μ (K_next ∩ closedBall x₀ r_init) := by
    have h_sum : ENNReal.ofReal (η * r_init ^ n) ≤
        μ (K_next ∩ closedBall x₀ r_init) + ENNReal.ofReal (ε_K * r_init ^ n) :=
      (hlo x₀ (hK_cur_sub hx₀) r_init ⟨hr_init_pos, hr_init_lt.trans hs_r0⟩).trans ((measure_mono
        fun z hz ↦ (em (z ∈ K_next)).elim (fun h ↦ Or.inl ⟨h, ball_subset_closedBall hz⟩)
          (fun h ↦ Or.inr ⟨hz, h⟩)).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl
              (h_dens x₀ hx₀ r_init ⟨hr_init_pos, hr_init_lt.trans hs_Rd⟩).le)))
    rw [show ENNReal.ofReal (η * r_init ^ n) =
        ENNReal.ofReal ((η - ε_K) * r_init ^ n) + ENNReal.ofReal (ε_K * r_init ^ n) by
      rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) (pow_nonneg hr_init_pos.le n))
        (mul_nonneg hε_K_pos.le (pow_nonneg hr_init_pos.le n))]; congr 1; ring] at h_sum
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h_sum)
    rw [show c₀ * s ^ n = (η / 2) * r_init ^ n by dsimp [c₀, r_init]; rw [mul_pow]; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_init_pos.le n)
  have h_ind : ∀ j ≤ n, ∃ B_j : Set K, IsCompact B_j ∧ B_j ⊆ K_next ∧
      (∀ y ∈ B_j, dist y x₀ ≤ r_init + (j : ℝ) * (L_step * s) ∧
        dist (f y) (f x₀ + ∑ k : Fin n, if (k : ℕ) < j then c_coeff k • gd.w k else 0) ≤
          (C_lip : ℝ) * r_init + (j : ℝ) * (δ_step * s)) ∧
      ENNReal.ofReal ((c_step ^ j * c₀ - (j : ℝ) * ε_K) * s ^ n) ≤ μ B_j := by
    intro j hj; induction j with
    | zero =>
      refine ⟨K_next ∩ closedBall x₀ r_init, hK_next.inter_right isClosed_closedBall,
        inter_subset_left, fun y hy ↦ ?_, by simpa using hB0_lb⟩
      have hy_r : dist y x₀ ≤ r_init := mem_closedBall.mp hy.2
      have hfy : dist (f y) (f x₀) ≤ (C_lip : ℝ) * r_init :=
        (hf.dist_le_mul y x₀).trans (mul_le_mul_of_nonneg_left hy_r C_lip.val_nonneg)
      exact ⟨by simpa using hy_r, by simpa using hfy⟩
    | succ j ih =>
      have hj_lt : j < n := hj
      obtain ⟨B_j, hBj_comp, hBj_sub, hBj_prop, hBj_lb⟩ := ih (Nat.le_of_succ_le hj)
      have h_w_le : ‖gd.w ⟨j, hj_lt⟩‖ ≤ ∑ i, ‖gd.w i‖ :=
        Finset.single_le_sum (fun i _ ↦ norm_nonneg (gd.w i)) (Finset.mem_univ _)
      obtain ⟨hBtmp_comp, _, hBtmp_lb⟩ := david_chaining_step gd ⟨j, hj_lt⟩ hρ0 hε₁ hBj_comp
        (hBj_sub.trans hK_next_sub) hs_pos hr_win (hc_bd ⟨j, hj_lt⟩) hCc_nn h_eps hs_rad0
        hs_rad1 hL_step
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h_w_le hr_win.le)).trans hδ_step)
        hf.continuous
      let B_tmp := {y ∈ gd.K_base | ∃ x ∈ B_j, dist y x ≤ L_step * s ∧
        dist (f y) (f x + c_coeff ⟨j, hj_lt⟩ • gd.w ⟨j, hj_lt⟩) ≤ δ_step * s}
      have h_dist_tmp :
          ∀ y ∈ B_tmp, dist y x₀ ≤ r_init + ((j + 1 : ℕ) : ℝ) * (L_step * s) :=
        fun y ⟨_, x, hxB, hyx, _⟩ ↦ by
          have := (hBj_prop x hxB).1; push_cast; linarith [dist_triangle y x x₀]
      have hBtmp_ball : B_tmp ⊆ ball x₀ s := fun y hy ↦ mem_ball.mpr ((h_dist_tmp y hy).trans_lt <|
        by have : ((j + 1 : ℕ) : ℝ) * (L_step * s) ≤ (n : ℝ) * (L_step * s) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hj)
                (mul_nonneg hL_step_nn hs_pos.le)
           linarith)
      refine ⟨B_tmp ∩ K_next, hBtmp_comp.inter_right hK_next.isClosed, inter_subset_right,
        fun y hy ↦ ⟨h_dist_tmp y hy.1, ?_⟩, ?_⟩
      · obtain ⟨_, x, hxB, _, hfy⟩ := hy.1
        have hsum_step :
            (∑ k : Fin n, if (k : ℕ) < j + 1 then c_coeff k • gd.w k else 0) =
              (∑ k : Fin n, if (k : ℕ) < j then c_coeff k • gd.w k else 0) +
                c_coeff ⟨j, hj_lt⟩ • gd.w ⟨j, hj_lt⟩ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj_lt⟩ : Fin n)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj_lt⟩ : Fin n))]
          simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false, zero_add]
          rw [add_comm (c_coeff ⟨j, hj_lt⟩ • gd.w ⟨j, hj_lt⟩)]
          refine congrArg (· + _) (Finset.sum_congr rfl fun k hk ↦ ?_)
          rw [if_congr (Nat.lt_succ_iff_lt_or_eq.trans
            (or_iff_left fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h))) rfl rfl]
        rw [hsum_step, ← add_assoc]
        have htri := dist_triangle (f y) (f x + c_coeff ⟨j, hj_lt⟩ • gd.w ⟨j, hj_lt⟩)
          ((f x₀ + ∑ k : Fin n, if (k : ℕ) < j then c_coeff k • gd.w k else 0) +
            c_coeff ⟨j, hj_lt⟩ • gd.w ⟨j, hj_lt⟩)
        rw [dist_add_right] at htri; have hx_f := (hBj_prop x hxB).2; push_cast; linarith
      · have h_union_le : ENNReal.ofReal c_step * μ B_j ≤
            μ (B_tmp ∩ K_next) + ENNReal.ofReal (ε_K * s ^ n) :=
          hBtmp_lb.trans ((measure_mono fun z hz ↦ (em (z ∈ K_next)).elim
            (fun h ↦ Or.inl ⟨hz, h⟩) (fun h ↦ Or.inr ⟨hBtmp_ball hz, h⟩)).trans
            ((measure_union_le _ _).trans
              (add_le_add le_rfl (h_dens x₀ hx₀ s ⟨hs_pos, hs_Rd⟩).le)))
        have hc₀_nn : 0 ≤ c₀ := mul_nonneg (half_pos hη).le (pow_nonneg hr_ratio_pos.le n)
        have hpow : c_step ^ n ≤ c_step ^ (j + 1) :=
          pow_le_pow_of_le_one hc_step_pos.le hc_step_le hj
        have hj1_le : ((j + 1 : ℕ) : ℝ) * ε_K ≤ n * ε_K :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hε_K_pos.le
        have h1 :
            ENNReal.ofReal ((c_step ^ (j + 1) * c₀ - ((j + 1 : ℕ) : ℝ) * ε_K) * s ^ n) +
              ENNReal.ofReal (ε_K * s ^ n) ≤ ENNReal.ofReal c_step * μ B_j := by
          have h_mul :
              ENNReal.ofReal (c_step * (c_step ^ j * c₀ - (j : ℝ) * ε_K) * s ^ n) ≤
                ENNReal.ofReal c_step * μ B_j := by
            rw [mul_assoc, ENNReal.ofReal_mul hc_step_pos.le]
            exact mul_le_mul_of_nonneg_left hBj_lb bot_le
          refine le_trans ?_ h_mul
          rw [← ENNReal.ofReal_add (mul_nonneg (by nlinarith [h_n_eps]) (pow_nonneg hs_pos.le n))
            (mul_nonneg hε_K_pos.le (pow_nonneg hs_pos.le n)), ← add_mul]
          refine ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs_pos.le n))
          have h_j_eps : c_step * ((j : ℝ) * ε_K) ≤ (j : ℝ) * ε_K :=
            mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg j) hε_K_pos.le) hc_step_le
          have h_pow_step : c_step * (c_step ^ j * c₀) = c_step ^ (j + 1) * c₀ := by
            rw [pow_succ']; ring
          push_cast; linarith
        exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (h1.trans h_union_le)
  obtain ⟨B_n, hBn_comp, hBn_sub, hBn_prop, hBn_lb⟩ := h_ind n le_rfl
  refine ⟨B_n, hBn_comp, fun y hy ↦ ⟨hBn_sub hy, mem_ball.mpr ((hBn_prop y hy).1.trans_lt
    h_init_sum)⟩, le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by dsimp only [c_step, c₀, r_ratio]; linarith) (pow_nonneg hs_pos.le n))) hBn_lb,
    fun y hy ↦ ?_⟩
  have h2 := (hBn_prop y hy).2
  rw [show (∑ k : Fin n, if (k : ℕ) < n then c_coeff k • gd.w k else 0) = u by
    simpa only [Fin.is_lt, ↓reduceIte] using hc_sum] at h2
  exact h2.trans ((show (C_lip : ℝ) * r_init + (n : ℝ) * (δ_step * s) =
    ((C_lip : ℝ) * r_ratio + n * δ_step) * s by dsimp [r_init]; ring).le.trans
    (mul_le_mul_of_nonneg_right h_init_img hs_pos.le))

private lemma exists_densLayerSeq {K : Type*} [MetricSpace K]
    [MeasurableSpace K] [BorelSpace K] {n : ℕ} {μ : Measure K} [IsFiniteMeasure μ]
    (hμ_ad : IsAsymptoticallyDoubling μ) {C₀ r₀ ε_K : ℝ} (hC₀ : 0 < C₀) (hr₀ : 0 < r₀)
    (hε_K : 0 < ε_K)
    {K₀ : Set K} (hup : ∀ x ∈ K₀, ∀ r ∈ Ioo (0 : ℝ) r₀, μ (ball x r) ≤ ENNReal.ofReal (C₀ * r ^ n))
    (hK₀_comp : IsCompact K₀) (hK₀_pos : 0 < μ K₀) :
    ∃ (K_nat : ℕ → Set K) (R_nat : ℕ → ℝ), K_nat 0 = K₀ ∧ R_nat 0 = r₀ ∧
      (∀ k, IsCompact (K_nat k)) ∧ (∀ k, 0 < μ (K_nat k)) ∧
      (∀ k, K_nat (k + 1) ⊆ K_nat k) ∧ (∀ k, 0 < R_nat k) ∧
      (∀ k, ∀ x ∈ K_nat (k + 1), ∀ r ∈ Ioo (0 : ℝ) (R_nat (k + 1)),
        μ (ball x r \ K_nat k) < ENNReal.ofReal (ε_K * r ^ n)) := by
  let DS := {E : Set K // E ⊆ K₀ ∧ IsCompact E ∧ 0 < μ E}
  let step (p : DS) : {q : DS × ℝ // q.1.val ⊆ p.val ∧ 0 < q.2 ∧
      ∀ x ∈ q.1.val, ∀ r ∈ Ioo (0 : ℝ) q.2,
        μ (ball x r \ p.val) < ENNReal.ofReal (ε_K * r ^ n)} :=
    let h := exists_compact_density_subset hμ_ad hC₀ hr₀
      (fun x hx r hr ↦ hup x (p.property.1 hx) r hr) p.property.2.1 p.property.2.2 hε_K
    ⟨(⟨h.choose, h.choose_spec.choose_spec.1.trans p.property.1,
        h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.1⟩,
        h.choose_spec.choose), h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.2.2.1,
      h.choose_spec.choose_spec.2.2.2.2⟩
  let K_st : ℕ → DS := Nat.rec ⟨K₀, Subset.rfl, hK₀_comp, hK₀_pos⟩ fun _ p ↦ (step p).val.1
  let R_nat : ℕ → ℝ := fun k ↦ Nat.rec r₀ (fun k' _ ↦ (step (K_st k')).val.2) k
  exact ⟨fun k ↦ (K_st k).val, R_nat, rfl, rfl, fun k ↦ (K_st k).property.2.1, fun k ↦
      (K_st k).property.2.2,
    fun k ↦ (step (K_st k)).property.1, fun | 0 => hr₀ | k + 1 => (step (K_st k)).property.2.1,
    fun k ↦ (step (K_st k)).property.2.2⟩

private lemma openness_compact_of_goodConeData
    {K : Type*} [MetricSpace K] [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} (hn : 1 ≤ n) {μ : Measure K} [IsFiniteMeasure μ]
    (hμ_ad : IsAsymptoticallyDoubling μ) {η C₀ r₀ : ℝ} (hη : 0 < η) (hC₀ : 0 < C₀)
    (hr₀ : 0 < r₀)
    {f : K → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0} (hf : LipschitzWith C_lip f)
    {M Lmax : ℝ} {e : Fin n → EuclideanSpace ℝ (Fin n)} {σ : Fin n → ℝ}
    {ζ δ_spd ρ ε₁ : ℝ} {A : Set K} {S : Fin n → Set K}
    (hlo : ∀ x ∈ A, ∀ r ∈ Ioo (0 : ℝ) r₀, ENNReal.ofReal (η * r ^ n) ≤ μ (ball x r))
    (hup : ∀ x ∈ A, ∀ r ∈ Ioo (0 : ℝ) r₀, μ (ball x r) ≤ ENNReal.ofReal (C₀ * r ^ n))
    {𝒜 : ∀ i, BoundedBiLipAlbertiRep μ (S i) M Lmax}
    (gd : GoodConeData μ f C_lip M Lmax e σ ζ δ_spd ρ ε₁ A 𝒜)
    (hc_rep_le : gd.c_rep ≤ 2) (hρ0 : 0 ≤ ρ) (hε₁ : ε₁ ∈ Ioo 0 1) (hζ : 0 < ζ)
    {Φ C_c r_win L_step δ_step : ℝ} (hΦ : 0 < Φ) (hCc_nn : 0 ≤ C_c) (hr_win : 0 < r_win)
    (hw_min : ∀ i, Φ ≤ 2 * ζ * C_c * ‖gd.w i‖)
    (h_eps : ε₁ * (C_c + r_win) ≤ r_win / 4)
    (hL_step : max 0 M * (C_c + r_win) ≤ L_step)
    (hδ_step : ρ * (C_c + r_win) + r_win * (∑ i, ‖gd.w i‖) ≤ δ_step)
    (h_init_ball : Φ / (4 * ((C_lip : ℝ) + 1)) + n * L_step < 1)
    (h_init_img : (C_lip : ℝ) * (Φ / (4 * ((C_lip : ℝ) + 1))) + n * δ_step ≤ Φ / 2) :
    ∃ (K'₀ K'₁ : Set K) (β R₀ : ℝ),
      K'₀ ⊆ K'₁ ∧ K'₁ ⊆ A ∧ IsCompact K'₀ ∧ IsCompact K'₁ ∧
      0 < volume (f '' K'₀) ∧ 0 < β ∧ 0 < R₀ ∧ ∀ x ∈ K'₀, ∀ r ∈ Ioo (0 : ℝ) R₀,
        ENNReal.ofReal (3 / 4 : ℝ) * volume (ball (f x) (β * r)) ≤
          volume (ball (f x) (β * r) ∩ f '' (ball x r ∩ K'₁)) := by
  let c_step := gd.c_rep / (4 * ((gd.N₀ : ℝ) + 1) ^ 2)
  let c_min := c_step ^ n * (η / 2) * (Φ / (4 * ((C_lip : ℝ) + 1))) ^ n / 2
  have hc_min : 0 < c_min := by have := gd.hc_rep; positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le zero_lt_one hn
  let ε_K := min (η / 2) (c_min / (2 * (n : ℝ))); have hε_K : 0 < ε_K := by positivity
  have hε_K_step : (n : ℝ) * ε_K ≤ c_min / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n)).trans_eq
      (by field_simp [hn_pos.ne'])
  let M_lay : ℕ := Nat.ceil (4 * C₀ * 20 ^ n / c_min) + 1
  have hM_lay : 4 * C₀ * 20 ^ n / c_min ≤ (M_lay : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp [M_lay]; push_cast; linarith)
  obtain ⟨K_nat, R_nat, hK0, _, hK_comp_nat, hK_pos_nat, hK_step_nat, hR_pos_nat,
      hK_dens_nat⟩ :=
    exists_densLayerSeq hμ_ad hC₀ hr₀ hε_K
      (fun x hx r hr ↦ hup x (gd.hKb_sub (gd.hKg_sub hx)) r hr) gd.hK_good gd.hKg_pos
  have hK_sub_good (k : ℕ) : K_nat k ⊆ gd.K_good := by
    induction k with | zero => exact hK0.le | succ k ih => exact (hK_step_nat k).trans ih
  let R_min_arr : ℝ := (Finset.range (2 * M_lay + 1)).inf'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) R_nat
  have hR_min_pos : 0 < R_min_arr := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hR_pos_nat k
  let R₀ : ℝ := min r₀ (min R_min_arr
    (min (1 / (((gd.m₀ : ℝ) + 1) * (C_c + r_win)))
      (1 / (((gd.m₁ : ℝ) + 1) * (C_c + r_win)))))
  have hR₀ : 0 < R₀ := lt_min hr₀ (lt_min hR_min_pos (lt_min (by positivity) (by positivity)))
  have hR₀_r0 : R₀ ≤ r₀ := min_le_left _ _
  have hR₀_arr : R₀ ≤ R_min_arr := (min_le_right _ _).trans (min_le_left _ _)
  have hR₀_m0 : R₀ ≤ 1 / (((gd.m₀ : ℝ) + 1) * (C_c + r_win)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR₀_m1 : R₀ ≤ 1 / (((gd.m₁ : ℝ) + 1) * (C_c + r_win)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h_chain_for (off : ℕ) (hoff : off + M_lay ≤ 2 * M_lay) :
      ∀ (m : Fin M_lay) {x : K}, x ∈ K_nat (m.val + 1 + off) →
      ∀ {s : ℝ}, 0 < s → s < R₀ → ∀ {u : EuclideanSpace ℝ (Fin n)}, ‖u‖ ≤ Φ * s →
      ∃ B_end : Set K, IsCompact B_end ∧ B_end ⊆ K_nat (m.val + off) ∩ ball x s ∧
        ENNReal.ofReal (c_min * s ^ n) ≤ μ B_end ∧
        ∀ y ∈ B_end, dist (f y) (f x + u) ≤ (Φ / 2) * s :=
    fun m x hx s hs_pos hs_R0 u hu ↦ by
      have hs_Rd : s < R_nat (m.val + off + 1) := (hs_R0.trans_le hR₀_arr).trans_le
        (Finset.inf'_le (f := R_nat) (Finset.mem_range.mpr (by have := m.isLt; omega)))
      have hs_rad0 : (C_c + r_win) * s < 1 / ((gd.m₀ : ℝ) + 1) :=
        (lt_div_iff₀ (by positivity)).mpr <| by
          have hlt := (lt_div_iff₀ (by positivity)).mp (hs_R0.trans_le hR₀_m0); linarith
      have hs_rad1 : (C_c + r_win) * s < 1 / ((gd.m₁ : ℝ) + 1) :=
        (lt_div_iff₀ (by positivity)).mpr <| by
          have hlt := (lt_div_iff₀ (by positivity)).mp (hs_R0.trans_le hR₀_m1); linarith
      exact david_chaining_n_steps hn hf gd hc_rep_le hρ0 hε₁ hζ hη hΦ hCc_nn hr_win hw_min
        h_eps hL_step hδ_step h_init_ball h_init_img
        (fun x hx r hr ↦ hlo x (gd.hKb_sub (gd.hKg_sub hx)) r hr)
        (hK_sub_good (m.val + 1 + off)) (hK_comp_nat (m.val + off))
        (hK_sub_good _)
        (fun z hz r hr ↦ hK_dens_nat (m.val + off) z
          (by rwa [show m.val + off + 1 = m.val + 1 + off by omega]) r hr)
        hε_K (min_le_left _ _) (hε_K_step.trans (half_le_self hc_min.le)) hx hs_pos
          (hs_R0.trans_le hR₀_r0) hs_Rd hs_rad0 hs_rad1 hu
  have h_open_off (off : ℕ) (hoff : off + M_lay ≤ 2 * M_lay) :
      ∀ x ∈ K_nat (M_lay + off), ∀ r ∈ Ioo (0 : ℝ) R₀,
        ENNReal.ofReal (3 / 4 : ℝ) * volume (ball (f x) ((Φ / 8) * r)) ≤
          volume (ball (f x) ((Φ / 8) * r) ∩ f '' (ball x r ∩ K_nat off)) :=
    fun x hx r hr ↦ by
      simpa only [Fin.val_zero, zero_add] using openness_of_compact_layers hn hf.continuous hC₀
        hΦ hc_min hM_lay (fun m ↦ K_nat (m.val + off))
        (fun z hz s hs ↦ hup z (gd.hKb_sub (gd.hKg_sub (hK_sub_good _ hz)))
          s ⟨hs.1, hs.2.trans_le hR₀_r0⟩)
        (fun m ↦ hK_comp_nat (m.val + off))
        (fun m ↦ by rw [Fin.val_succ, Fin.val_castSucc, Nat.add_right_comm]; exact hK_step_nat _)
        (fun m x hx s hs_pos hs_r0 {u} hu ↦ h_chain_for off hoff m
          (by rw [Fin.val_succ] at hx; exact hx) hs_pos hs_r0 hu) hx hr.1 hr.2
  have h_pos_img : 0 < volume (f '' K_nat M_lay) := by
    obtain ⟨x_top, hx_top⟩ : (K_nat (2 * M_lay)).Nonempty := by
      by_contra! h0; have := hK_pos_nat (2 * M_lay)
      rw [h0, measure_empty] at this; exact lt_irrefl 0 this
    have h_top := h_open_off M_lay (by omega) x_top (by rw [← two_mul]; exact hx_top)
      (R₀ / 2) ⟨half_pos hR₀, half_lt_self hR₀⟩
    have hball_pos :
        0 < ENNReal.ofReal (3 / 4 : ℝ) * volume (ball (f x_top) ((Φ / 8) * (R₀ / 2))) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (isOpen_ball.measure_pos volume ⟨f x_top, mem_ball_self (by positivity)⟩).ne'
    exact hball_pos.trans_le (h_top.trans (measure_mono (inter_subset_right.trans
      (image_mono inter_subset_right))))
  exact ⟨K_nat M_lay, K_nat 0, Φ / 8, R₀, (hK_sub_good M_lay).trans hK0.symm.le,
    hK0.le.trans (gd.hKg_sub.trans gd.hKb_sub), hK_comp_nat M_lay, hK_comp_nat 0, h_pos_img,
    div_pos hΦ (by norm_num), hR₀, by simpa only [add_zero] using h_open_off 0 (by omega)⟩

/-- **Euclidean David Inclusion (openness form, general ambient sets `S i ⊇ A`)**: on a compact
metric space `K` with `n ≥ 1`, `n`-regular bounds `η r^n ≤ μ(B(x, r)) ≤ C₀ r^n` on `A`, a
`C_lip`-Lipschitz map `f : K → ℝ^n`, and `n` `2ζ`-separated cone-directed
`BoundedBiLipAlbertiRep`s on sets `S i ⊇ A` of positive `e_i`-speed, there exist compact subsets
`K'₀ ⊆ K'₁ ⊆ A` with `0 < volume (f '' K'₀)` and `(3/4)`-openness density for `(K'₀, K'₁)`. -/
theorem exists_openness_compact_of_n_independent_boundedBiLipAlbertiReps_on
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} (hn : 1 ≤ n) {μ : Measure K} [IsFiniteMeasure μ]
    (hμ_ad : IsAsymptoticallyDoubling μ) {η C₀ r₀ : ℝ} (hη : 0 < η) (hC₀ : 0 < C₀)
    (hr₀ : 0 < r₀)
    {A : Set K}
    (hlo : ∀ x ∈ A, ∀ r ∈ Ioo (0 : ℝ) r₀, ENNReal.ofReal (η * r ^ n) ≤ μ (ball x r))
    (hup : ∀ x ∈ A, ∀ r ∈ Ioo (0 : ℝ) r₀, μ (ball x r) ≤ ENNReal.ofReal (C₀ * r ^ n))
    (hA_comp : IsCompact A) (hA_pos : 0 < μ A)
    {f : K → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0} (hf : LipschitzWith C_lip f)
    {M Lmax : ℝ} {e : Fin n → EuclideanSpace ℝ (Fin n)} {σ : Fin n → ℝ}
    {ζ δ_spd : ℝ} (hζ : 0 < ζ) (hδ_spd : 0 < δ_spd)
    (hsep : AreXiSeparatedCones (2 * ζ) (fun i ↦ albertiCone (e i) (σ i)))
    {S : Fin n → Set K} (hAS : ∀ i, A ⊆ S i)
    (𝒜 : ∀ i, BoundedBiLipAlbertiRep μ (S i) M Lmax)
    (hcone : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      f (γ.toFun t) - f (γ.toFun s) ∈ albertiCone (e i) (σ i))
    (hspd : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      δ_spd * ((t : ℝ) - (s : ℝ)) ≤ ⟪f (γ.toFun t) - f (γ.toFun s), e i⟫_ℝ) :
    ∃ (K'₀ K'₁ : Set K) (β R₀ : ℝ),
      K'₀ ⊆ K'₁ ∧ K'₁ ⊆ A ∧ IsCompact K'₀ ∧ IsCompact K'₁ ∧
      0 < volume (f '' K'₀) ∧ 0 < β ∧ 0 < R₀ ∧
      ∀ x ∈ K'₀, ∀ r ∈ Ioo (0 : ℝ) R₀,
        ENNReal.ofReal (3 / 4 : ℝ) * volume (ball (f x) (β * r)) ≤
          volume (ball (f x) (β * r) ∩ f '' (ball x r ∩ K'₁)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let e_max := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ ‖e i‖
  have he_max_ge (i : Fin n) : ‖e i‖ ≤ e_max :=
    (Finset.le_sup'_iff Finset.univ_nonempty (f := fun j : Fin n ↦ ‖e j‖)).mpr
      ⟨i, Finset.mem_univ i, le_rfl⟩
  have he_max_nn : 0 ≤ e_max := (norm_nonneg (e ⟨0, hn⟩)).trans (he_max_ge ⟨0, hn⟩)
  let w_min_lb := δ_spd / (e_max + 1); have hw_min_lb : 0 < w_min_lb := by positivity
  let a_c : ℝ := 1 / (2 * ζ * w_min_lb); have ha_c : 0 < a_c := by positivity
  let w_max_ub : ℝ := (C_lip : ℝ) * max 0 M
  let a_w : ℝ := 1 / (8 * (n : ℝ) * (n * w_max_ub + 1))
  have ha_w : 0 < a_w := by positivity
  let ε₁ : ℝ := min (1 / 2 : ℝ) (a_w / (4 * (a_c + a_w)))
  have hε₁_mem : ε₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  let ρ : ℝ := 1 / (8 * (n : ℝ) * (a_c + a_w + 1))
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨gd⟩ := exists_good_alberti_cone_data hn hA_comp hA_pos hf hδ_spd hsep hAS 𝒜 hcone
    hspd hρ_pos hε₁_mem
  have hc_rep_le : gd.c_rep ≤ 2 := by
    have hle_ub :
        ∫⁻ γ, ∫⁻ t in {t : ℝ | (γ, t) ∈ gd.S₁ ⟨0, hn⟩ ∧ γ.extendFun t ∈ gd.K_good},
          gd.w_est ⟨0, hn⟩ (γ, t) ∂volume ∂(𝒜 ⟨0, hn⟩).prob ≤ μ gd.K_good := by
      refine (lintegral_mono fun γ ↦ ?_).trans
        (gd.h_ub ⟨0, hn⟩ gd.hK_good.isClosed.measurableSet)
      exact lintegral_mono_set
        (s := {t : ℝ | (γ, t) ∈ gd.S₁ ⟨0, hn⟩ ∧ γ.extendFun t ∈ gd.K_good})
        (t := {t : ℝ | (γ, t) ∈ gd.S₀ ⟨0, hn⟩ ∧ γ.extendFun t ∈ gd.K_good})
        fun t ht ↦ ⟨(gd.hS_meas ⟨0, hn⟩).2.2 ht.1, ht.2⟩
    have hle := (ENNReal.mul_le_mul_iff_left gd.hKg_pos.ne' (measure_ne_top μ gd.K_good)).mp
      ((gd.h_lb ⟨0, hn⟩ gd.hK_good.isClosed.measurableSet Subset.rfl).trans
        (hle_ub.trans_eq (one_mul _).symm))
    rw [← ENNReal.ofReal_one] at hle
    linarith [(ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle]
  let L_coef : ℝ := (max 0 M + 1) * (a_c + a_w)
  have hL_coef : 0 < L_coef := mul_pos (by positivity) (add_pos ha_c ha_w)
  let Φ : ℝ := 1 / (4 * ((C_lip : ℝ) + 1) + 4 * (n : ℝ) * L_coef + 1)
  have hΦ : 0 < Φ := by positivity
  let C_c : ℝ := a_c * Φ; let r_win : ℝ := a_w * Φ; let L_step : ℝ := L_coef * Φ
  let δ_step : ℝ := (ρ * (a_c + a_w) + a_w * (∑ i, ‖gd.w i‖)) * Φ
  have hw_min (i : Fin n) : Φ ≤ 2 * ζ * C_c * ‖gd.w i‖ := by
    have h3 : w_min_lb ≤ ‖gd.w i‖ := (div_le_iff₀ (by positivity : 0 < e_max + 1)).mpr
      (((gd.hw_prop i).2.1.trans (real_inner_le_norm (gd.w i) (e i))).trans
        (mul_le_mul_of_nonneg_left ((he_max_ge i).trans_lt (lt_add_one _)).le (norm_nonneg _)))
    have h4 : (2 * ζ * a_c * w_min_lb) * Φ = Φ := by dsimp [a_c]; field_simp
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * ζ * a_c) hΦ.le]
  have h_eps : ε₁ * (C_c + r_win) ≤ r_win / 4 := by
    rw [show C_c + r_win = (a_c + a_w) * Φ by dsimp [C_c, r_win]; ring]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (by dsimp [r_win]; field_simp [(add_pos ha_c ha_w).ne'])
  have h_init_ball : Φ / (4 * ((C_lip : ℝ) + 1)) + n * L_step < 1 := by
    have h1 : Φ / (4 * ((C_lip : ℝ) + 1)) ≤ Φ :=
      div_le_self hΦ.le (by nlinarith [C_lip.coe_nonneg])
    have h2 : Φ * (1 + (n : ℝ) * L_coef) < 1 := by
      dsimp [Φ]; rw [one_div_mul_eq_div, div_lt_one (by positivity)]
      nlinarith [C_lip.coe_nonneg]
    dsimp [L_step]; linarith
  have h_init_img : (C_lip : ℝ) * (Φ / (4 * ((C_lip : ℝ) + 1))) + n * δ_step ≤ Φ / 2 := by
    have h_sum_w : ∑ i : Fin n, ‖gd.w i‖ ≤ n * w_max_ub :=
      (Finset.sum_le_sum fun i _ ↦ (gd.hw_prop i).2.2).trans_eq (by simp [w_max_ub, nsmul_eq_mul])
    have h_t1 : (C_lip : ℝ) * (Φ / (4 * ((C_lip : ℝ) + 1))) ≤ Φ / 4 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [C_lip.coe_nonneg, hΦ.le]
    have hρ_bd : (n : ℝ) * ρ * (a_c + a_w) ≤ 1 / 8 := by
      dsimp [ρ]; rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [show 0 ≤ (n : ℝ) * (a_c + a_w) by positivity]
    have haw_bd : (n : ℝ) * a_w * (∑ i, ‖gd.w i‖) ≤ 1 / 8 := by
      have h1 : (n : ℝ) * a_w * (∑ i, ‖gd.w i‖) ≤ (n : ℝ) * a_w * (n * w_max_ub) := by gcongr
      have h2 : (n : ℝ) * a_w * (n * w_max_ub) =
          ((n : ℝ) * w_max_ub) / (8 * (n * w_max_ub + 1)) := by
        dsimp [a_w]; field_simp [hn_pos_r.ne']
      have h3 : ((n : ℝ) * w_max_ub) / (8 * (n * w_max_ub + 1)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [show 0 ≤ (n : ℝ) * w_max_ub by positivity]
      exact h1.trans (h2.symm ▸ h3)
    have h_t2 : (n : ℝ) * δ_step ≤ Φ / 4 := by dsimp [δ_step]; nlinarith [hΦ.le]
    linarith
  exact openness_compact_of_goodConeData (δ_step := δ_step) hn hμ_ad hη hC₀ hr₀ hf hlo hup gd
    hc_rep_le hρ_pos.le hε₁_mem hζ hΦ (mul_nonneg ha_c.le hΦ.le) (mul_pos ha_w hΦ) hw_min h_eps
    (by dsimp [L_step, L_coef, C_c, r_win]; nlinarith)
    (le_of_eq (by dsimp [δ_step, C_c, r_win]; ring)) h_init_ball h_init_img

/-- **Euclidean David Inclusion (openness form)**: specialization of
`exists_openness_compact_of_n_independent_boundedBiLipAlbertiReps_on` to global representations
`S i = univ`. -/
theorem exists_openness_compact_of_n_independent_boundedBiLipAlbertiReps
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} (hn : 1 ≤ n) {μ : Measure K} [IsFiniteMeasure μ]
    (hμ_ad : IsAsymptoticallyDoubling μ) {η C₀ r₀ : ℝ} (hη : 0 < η) (hC₀ : 0 < C₀)
    (hr₀ : 0 < r₀)
    (hlo : ∀ x : K, ∀ r ∈ Ioo (0 : ℝ) r₀, ENNReal.ofReal (η * r ^ n) ≤ μ (ball x r))
    (hup : ∀ x : K, ∀ r ∈ Ioo (0 : ℝ) r₀, μ (ball x r) ≤ ENNReal.ofReal (C₀ * r ^ n))
    {A : Set K} (hA_comp : IsCompact A) (hA_pos : 0 < μ A)
    {f : K → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0} (hf : LipschitzWith C_lip f)
    {M Lmax : ℝ} {e : Fin n → EuclideanSpace ℝ (Fin n)} {σ : Fin n → ℝ}
    {ζ δ_spd : ℝ} (hζ : 0 < ζ) (hδ_spd : 0 < δ_spd)
    (hsep : AreXiSeparatedCones (2 * ζ) (fun i ↦ albertiCone (e i) (σ i)))
    (𝒜 : Fin n → BoundedBiLipAlbertiRep μ univ M Lmax)
    (hcone : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      f (γ.toFun t) - f (γ.toFun s) ∈ albertiCone (e i) (σ i))
    (hspd : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      δ_spd * ((t : ℝ) - (s : ℝ)) ≤ ⟪f (γ.toFun t) - f (γ.toFun s), e i⟫_ℝ) :
    ∃ (K'₀ K'₁ : Set K) (β R₀ : ℝ),
      K'₀ ⊆ K'₁ ∧ K'₁ ⊆ A ∧ IsCompact K'₀ ∧ IsCompact K'₁ ∧
      0 < volume (f '' K'₀) ∧ 0 < β ∧ 0 < R₀ ∧
      ∀ x ∈ K'₀, ∀ r ∈ Ioo (0 : ℝ) R₀,
        ENNReal.ofReal (3 / 4 : ℝ) * volume (ball (f x) (β * r)) ≤
          volume (ball (f x) (β * r) ∩ f '' (ball x r ∩ K'₁)) :=
  exists_openness_compact_of_n_independent_boundedBiLipAlbertiReps_on hn hμ_ad hη hC₀ hr₀
    (fun x _ ↦ hlo x) (fun x _ ↦ hup x) hA_comp hA_pos hf hζ hδ_spd hsep
    (fun _ ↦ subset_univ A) 𝒜 hcone hspd

/-- **Euclidean David Inclusion (subset form on general ambient sets `S i ⊇ A`)**: on a compact
metric space `K` with `n ≥ 1`, an `n`-regular finite Borel measure `μ` on `A`
(`η r^n ≤ μ(B(x, r)) ≤ C₀ r^n` for `x ∈ A`), a compact subset `A ⊆ K` with `0 < μ A` and
`μH[n] A < ∞`, a Lipschitz map `f : K → ℝ^n`, and `n` linearly independent cone-directed
`BoundedBiLipAlbertiRep`s on `S i ⊇ A` of positive speed, `A` is **not** purely
`n`-unrectifiable. -/
theorem not_purelyUnrectifiable_of_n_independent_boundedBiLipAlbertiReps_on
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} (hn : 1 ≤ n) {μ : Measure K} [IsFiniteMeasure μ]
    (hμ_ad : IsAsymptoticallyDoubling μ) {η C₀ r₀ : ℝ} (hη : 0 < η) (hC₀ : 0 < C₀)
    (hr₀ : 0 < r₀)
    {A : Set K}
    (hlo : ∀ x ∈ A, ∀ r ∈ Ioo (0 : ℝ) r₀, ENNReal.ofReal (η * r ^ n) ≤ μ (ball x r))
    (hup : ∀ x ∈ A, ∀ r ∈ Ioo (0 : ℝ) r₀, μ (ball x r) ≤ ENNReal.ofReal (C₀ * r ^ n))
    (hA_comp : IsCompact A) (hA_pos : 0 < μ A) (hA_fin : μH[n] A < ⊤)
    {f : K → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0} (hf : LipschitzWith C_lip f)
    {M Lmax : ℝ} {e : Fin n → EuclideanSpace ℝ (Fin n)} {σ : Fin n → ℝ}
    {ζ δ_spd : ℝ} (hζ : 0 < ζ) (hδ_spd : 0 < δ_spd)
    (hsep : AreXiSeparatedCones (2 * ζ) (fun i ↦ albertiCone (e i) (σ i)))
    {S : Fin n → Set K} (hAS : ∀ i, A ⊆ S i)
    (𝒜 : ∀ i, BoundedBiLipAlbertiRep μ (S i) M Lmax)
    (hcone : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      f (γ.toFun t) - f (γ.toFun s) ∈ albertiCone (e i) (σ i))
    (hspd : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      δ_spd * ((t : ℝ) - (s : ℝ)) ≤ ⟪f (γ.toFun t) - f (γ.toFun s), e i⟫_ℝ) :
    ¬ PurelyUnrectifiable n A := by
  obtain ⟨K'₀, K'₁, β, R₀, hK'₀₁, hK'₁A, hK'₀, hK'₁, hpos, hβ, hR₀, hopen⟩ :=
    exists_openness_compact_of_n_independent_boundedBiLipAlbertiReps_on hn hμ_ad hη hC₀ hr₀
      hlo hup hA_comp hA_pos hf hζ hδ_spd hsep hAS 𝒜 hcone hspd
  have hnot := not_purelyUnrectifiable_of_compact_openness hK'₀₁ hK'₀ hK'₁
    ((measure_mono hK'₁A).trans_lt hA_fin) hf.lipschitzOnWith hpos hβ hR₀ hopen
  exact fun hpu ↦ hnot (hpu.mono (hK'₀₁.trans hK'₁A))

/-- **Euclidean David Inclusion (subset form)**: specialization of
`not_purelyUnrectifiable_of_n_independent_boundedBiLipAlbertiReps_on` to `S i = univ`. -/
theorem not_purelyUnrectifiable_of_n_independent_boundedBiLipAlbertiReps_subset
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} (hn : 1 ≤ n) {μ : Measure K} [IsFiniteMeasure μ]
    (hμ_ad : IsAsymptoticallyDoubling μ) {η C₀ r₀ : ℝ} (hη : 0 < η) (hC₀ : 0 < C₀)
    (hr₀ : 0 < r₀)
    (hlo : ∀ x : K, ∀ r ∈ Ioo (0 : ℝ) r₀, ENNReal.ofReal (η * r ^ n) ≤ μ (ball x r))
    (hup : ∀ x : K, ∀ r ∈ Ioo (0 : ℝ) r₀, μ (ball x r) ≤ ENNReal.ofReal (C₀ * r ^ n))
    {A : Set K} (hA_comp : IsCompact A) (hA_pos : 0 < μ A) (hA_fin : μH[n] A < ⊤)
    {f : K → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0} (hf : LipschitzWith C_lip f)
    {M Lmax : ℝ} {e : Fin n → EuclideanSpace ℝ (Fin n)} {σ : Fin n → ℝ}
    {ζ δ_spd : ℝ} (hζ : 0 < ζ) (hδ_spd : 0 < δ_spd)
    (hsep : AreXiSeparatedCones (2 * ζ) (fun i ↦ albertiCone (e i) (σ i)))
    (𝒜 : Fin n → BoundedBiLipAlbertiRep μ univ M Lmax)
    (hcone : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      f (γ.toFun t) - f (γ.toFun s) ∈ albertiCone (e i) (σ i))
    (hspd : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      δ_spd * ((t : ℝ) - (s : ℝ)) ≤ ⟪f (γ.toFun t) - f (γ.toFun s), e i⟫_ℝ) :
    ¬ PurelyUnrectifiable n A :=
  not_purelyUnrectifiable_of_n_independent_boundedBiLipAlbertiReps_on hn hμ_ad hη hC₀ hr₀
    (fun x _ ↦ hlo x) (fun x _ ↦ hup x) hA_comp hA_pos hA_fin hf hζ hδ_spd hsep
    (fun _ ↦ subset_univ A) 𝒜 hcone hspd

/-- **Euclidean David Inclusion**: a compact metric space `K` with `n ≥ 1`, `μH[n] K < ∞`, an
`n`-regular finite Borel measure `μ` (`η r^n ≤ μ(B(x, r)) ≤ C₀ r^n`), a Lipschitz map
`f : K → ℝ^n`, and `n` linearly independent cone-directed `BoundedBiLipAlbertiRep`s of positive
speed is **not** purely `n`-unrectifiable. -/
theorem not_purelyUnrectifiable_of_n_independent_boundedBiLipAlbertiReps
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} (hn : 1 ≤ n) {μ : Measure K} [IsFiniteMeasure μ]
    (hμ_ad : IsAsymptoticallyDoubling μ) {η C₀ r₀ : ℝ} (hη : 0 < η) (hC₀ : 0 < C₀)
    (hr₀ : 0 < r₀)
    (hlo : ∀ x : K, ∀ r ∈ Ioo (0 : ℝ) r₀, ENNReal.ofReal (η * r ^ n) ≤ μ (ball x r))
    (hup : ∀ x : K, ∀ r ∈ Ioo (0 : ℝ) r₀, μ (ball x r) ≤ ENNReal.ofReal (C₀ * r ^ n))
    (hK_fin : μH[n] (univ : Set K) < ⊤) (hμ_pos : 0 < μ univ)
    {f : K → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0} (hf : LipschitzWith C_lip f)
    {M Lmax : ℝ} {e : Fin n → EuclideanSpace ℝ (Fin n)} {σ : Fin n → ℝ}
    {ζ δ_spd : ℝ} (hζ : 0 < ζ) (hδ_spd : 0 < δ_spd)
    (hsep : AreXiSeparatedCones (2 * ζ) (fun i ↦ albertiCone (e i) (σ i)))
    (𝒜 : Fin n → BoundedBiLipAlbertiRep μ univ M Lmax)
    (hcone : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      f (γ.toFun t) - f (γ.toFun s) ∈ albertiCone (e i) (σ i))
    (hspd : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      δ_spd * ((t : ℝ) - (s : ℝ)) ≤ ⟪f (γ.toFun t) - f (γ.toFun s), e i⟫_ℝ) :
    ¬ PurelyUnrectifiable n (univ : Set K) :=
  not_purelyUnrectifiable_of_n_independent_boundedBiLipAlbertiReps_subset hn hμ_ad hη hC₀ hr₀
    hlo hup isCompact_univ hμ_pos hK_fin hf hζ hδ_spd hsep 𝒜 hcone hspd

end EuclideanDavidInclusion

/-! ### Part 2: `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness: `[0, 1] ⊆ ℝ` satisfies `¬ PurelyUnrectifiable 1 (Icc (0 : ℝ) 1)`. -/
theorem not_purelyUnrectifiable_unitInterval_davidWitness :
    Nontrivial ℝ ∧ ¬ PurelyUnrectifiable 1 (Set.Icc (0 : ℝ) 1) := by
  refine ⟨inferInstance, ?_⟩
  rw [← Module.finrank_self ℝ, purelyUnrectifiable_finrank_iff]
  simp [Real.volume_Icc]

/-- Negative witness: a singleton `{0} ⊆ ℝ` is purely `1`-unrectifiable. -/
theorem purelyUnrectifiable_singleton_davidNegativeWitness :
    Nontrivial ℝ ∧ PurelyUnrectifiable 1 ({0} : Set ℝ) := by
  refine ⟨inferInstance, ?_⟩
  rw [← Module.finrank_self ℝ, purelyUnrectifiable_finrank_iff]
  simp

end Witnesses

end MeasureTheory
