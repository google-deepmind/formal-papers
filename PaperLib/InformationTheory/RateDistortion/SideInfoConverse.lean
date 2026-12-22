module

public import PaperLib.InformationTheory.RateDistortion.BitMeasures
public import PaperLib.InformationTheory.RateDistortion.SideInfo

import PaperLib.InformationTheory.RateDistortion.BitChainRule
import PaperLib.InformationTheory.RateDistortion.ChannelSimplex
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Distortion Side-Information Rate-Distortion Converse

Uniform channel-mixture convexity, i.i.d.\ mutual-information subadditivity, single-letter
coordinate channels, and the multi-distortion weak converse for lossy source coding with side
information unknown to both encoder and decoder.

## Main declarations

- `InformationTheory.uniformChannelMix`, `InformationTheory.uniformChannelMix_def`,
  `InformationTheory.uniformChannelMix_apply`,
  `InformationTheory.sideInfoDistortion_uniformChannelMix`,
  `InformationTheory.channelMutualInfo_uniformChannelMix_le`.
- `InformationTheory.bitMutualInfoRV_pi_ge_sum_of_map`,
  `InformationTheory.bitMutualInfoRV_pi_ge_sum`, `InformationTheory.coordChannel`,
  `InformationTheory.coordChannel_def`, `InformationTheory.sideInfoJointPMF_coordChannel`,
  `InformationTheory.channelJointPMF_coordChannel`,
  `InformationTheory.sum_sideInfoDistortion_coordChannel`,
  `InformationTheory.channelMutualInfo_uniform_coordChannel_le`,
  `InformationTheory.sideInfoRD_le_of_rate_le_add_tendsto`,
  `InformationTheory.sideInfoRD_le_of_eventually_rate_le`,
  `InformationTheory.sideInfoRD_le_of_limsup_le`.

## References

* Jiakun Liu, H. Vincent Poor, Iickho Song, Wenyi Zhang, *A Rate-Distortion Analysis for
  Composite Sources Under Subsource-Dependent Fidelity Criteria*, arXiv:2405.11818 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section SubadditivityAndConverse

variable {S X Xhat Λ : Type*}

private lemma uniformChannelMix_sum [Fintype Xhat] {n : ℕ} (hn : 1 ≤ n)
    (W : Fin n → DiscreteChannel X Xhat) (x : X) :
    ∑ xhat : Xhat, ∑ i : Fin n, ENNReal.ofReal (1 / (n : ℝ)) * W i x xhat = 1 := by
  rw [Finset.sum_comm]
  have hrow : ∀ i : Fin n, (∑ xhat : Xhat, ENNReal.ofReal (1 / (n : ℝ)) * W i x xhat) =
      ENNReal.ofReal (1 / (n : ℝ)) := fun i ↦ by
    rw [← Finset.mul_sum, (tsum_fintype _).symm.trans (W i x).tsum_coe, mul_one]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    mul_one_div_cancel hn_pos.ne', ENNReal.ofReal_one]

/-- Uniform mixture `n⁻¹ ∑ i, W i` of `n ≥ 1` discrete channels. -/
def uniformChannelMix [Fintype Xhat] {n : ℕ} (hn : 1 ≤ n)
    (W : Fin n → DiscreteChannel X Xhat) : DiscreteChannel X Xhat :=
  fun x ↦ PMF.ofFintype (fun xhat ↦ ∑ i : Fin n, ENNReal.ofReal (1 / (n : ℝ)) * W i x xhat)
    (uniformChannelMix_sum hn W x)

/-- Definitional unfolding of `uniformChannelMix`. -/
lemma uniformChannelMix_def [Fintype Xhat] {n : ℕ} (hn : 1 ≤ n)
    (W : Fin n → DiscreteChannel X Xhat) (x : X) :
    uniformChannelMix hn W x =
      PMF.ofFintype (fun xhat ↦ ∑ i : Fin n, ENNReal.ofReal (1 / (n : ℝ)) * W i x xhat)
        (by
          rw [Finset.sum_comm]
          have hrow : ∀ i : Fin n,
              (∑ xhat : Xhat, ENNReal.ofReal (1 / (n : ℝ)) * W i x xhat) =
                ENNReal.ofReal (1 / (n : ℝ)) := fun i ↦ by
            rw [← Finset.mul_sum, (tsum_fintype _).symm.trans (W i x).tsum_coe, mul_one]
          simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
            mul_one_div_cancel hn_pos.ne', ENNReal.ofReal_one]) := by rfl

@[simp]
theorem uniformChannelMix_apply [Fintype Xhat] {n : ℕ} (hn : 1 ≤ n)
    (W : Fin n → DiscreteChannel X Xhat) (x : X) (xhat : Xhat) :
    uniformChannelMix hn W x xhat = ∑ i : Fin n, ENNReal.ofReal (1 / (n : ℝ)) * W i x xhat := by
  exact PMF.ofFintype_apply _ _

/-- Linearity of `sideInfoDistortion` under `uniformChannelMix`. -/
theorem sideInfoDistortion_uniformChannelMix [Fintype S] [Fintype X] [Fintype Xhat]
    {n : ℕ} (hn : 1 ≤ n) (pSX : PMF (S × X)) (W : Fin n → DiscreteChannel X Xhat)
    (d : S → X → Xhat → ℝ) :
    sideInfoDistortion pSX (uniformChannelMix hn W) d =
      (1 / (n : ℝ)) * ∑ i : Fin n, sideInfoDistortion pSX (W i) d := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [sideInfoDistortion_def, uniformChannelMix_apply]
  have hterm : ∀ (s : S) (x : X) (xhat : Xhat),
      (pSX (s, x)).toReal * (∑ i : Fin n, ENNReal.ofReal (1 / (n : ℝ)) * W i x xhat).toReal *
        d s x xhat =
      ∑ i : Fin n, (1 / (n : ℝ)) * ((pSX (s, x)).toReal * (W i x xhat).toReal * d s x xhat) := by
    intro s x xhat
    rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((W i x).apply_ne_top xhat)), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (one_div_nonneg.mpr hn_pos.le)]
    ring
  simp_rw [hterm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Xhat))]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := X))]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]

/-- Convexity of `W ↦ channelMutualInfo p W` under `uniformChannelMix`. -/
theorem channelMutualInfo_uniformChannelMix_le [Fintype X] [Fintype Xhat] :
    ∀ {n : ℕ} (hn : 1 ≤ n) (p : PMF X) (W : Fin n → DiscreteChannel X Xhat),
      channelMutualInfo p (uniformChannelMix hn W) ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, channelMutualInfo p (W i)
  | 0, hn, _, _ => by omega
  | 1, _, p, W => by
    have heq : uniformChannelMix (le_refl 1) W = W 0 := by
      ext x xhat
      simp [uniformChannelMix_apply]
    rw [heq]
    simp
  | n + 2, _, p, W => by
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    have hn2_pos : (0 : ℝ) < (n + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    let a : ℝ≥0 := ⟨1 / ((n + 2 : ℕ) : ℝ), by positivity⟩
    let b : ℝ≥0 := ⟨((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ), by positivity⟩
    have hab : a + b = 1 := by
      ext
      change (1 : ℝ) / ((n + 2 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) = 1
      rw [← add_div]
      have hnum : (1 : ℝ) + ((n + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hnum, div_self hn2_pos.ne']
    let W_tail : DiscreteChannel X Xhat := uniformChannelMix hn1 (fun j : Fin (n + 1) ↦ W j.succ)
    have hmix_eq : uniformChannelMix (by omega : 1 ≤ n + 2) W = channelMix hab (W 0) W_tail := by
      ext x xhat
      rw [uniformChannelMix_apply, channelMix_apply, PMF.mix_apply, Fin.sum_univ_succ]
      congr 1
      · change ENNReal.ofReal (1 / ((n + 2 : ℕ) : ℝ)) * W 0 x xhat = (a : ℝ≥0∞) * W 0 x xhat
        rw [ENNReal.ofReal_eq_coe_nnreal]
        rfl
      · rw [uniformChannelMix_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc]
        congr 1
        have hmul_r : ((b : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))) = 1 / ((n + 2 : ℕ) : ℝ) := by
          change (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * (1 / ((n + 1 : ℕ) : ℝ)) =
            1 / ((n + 2 : ℕ) : ℝ)
          field_simp [hn2_pos.ne', hn1_pos.ne']
        rw [← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg b), hmul_r]
    rw [hmix_eq]
    have hconv := channelMutualInfo_channelMix_le hab p (W 0) W_tail
    have hih := channelMutualInfo_uniformChannelMix_le hn1 p (fun j : Fin (n + 1) ↦ W j.succ)
    have hb_nonneg : (0 : ℝ) ≤ b := NNReal.coe_nonneg b
    calc channelMutualInfo p (channelMix hab (W 0) W_tail)
        ≤ (a : ℝ) * channelMutualInfo p (W 0) + (b : ℝ) * channelMutualInfo p W_tail := hconv
      _ ≤ (a : ℝ) * channelMutualInfo p (W 0) +
            (b : ℝ) * ((1 / ((n + 1 : ℕ) : ℝ)) *
              ∑ j : Fin (n + 1), channelMutualInfo p (W j.succ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hih hb_nonneg)
      _ = (1 / ((n + 2 : ℕ) : ℝ)) * ∑ i : Fin (n + 2), channelMutualInfo p (W i) := by
          have hsum_succ : (∑ i : Fin (n + 2), channelMutualInfo p (W i)) =
              channelMutualInfo p (W 0) + ∑ j : Fin (n + 1), channelMutualInfo p (W j.succ) :=
            Fin.sum_univ_succ _
          rw [hsum_succ, mul_add]
          congr 1
          rw [← mul_assoc]
          congr 1
          change (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * (1 / ((n + 1 : ℕ) : ℝ)) =
            1 / ((n + 2 : ℕ) : ℝ)
          field_simp [hn2_pos.ne', hn1_pos.ne']

private lemma indepFun_of_map_prod_eq_bind {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} {X_rv : Ω → α} {Y_rv : Ω → β}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (p : PMF α) (q : PMF β)
    (hmap : P.map (fun ω ↦ (X_rv ω, Y_rv ω)) =
      (p.bind fun a ↦ q.map fun b ↦ (a, b)).toMeasure) :
    X_rv ⟂ᵢ[P] Y_rv := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  let μ : PMF (α × β) := p.bind fun a ↦ q.map fun b ↦ (a, b)
  have hμ_val : ∀ (a : α) (b : β), μ (a, b) = p a * q b := fun a b ↦ by
    dsimp only [μ]
    rw [PMF.bind_apply, tsum_eq_single a]
    · rw [PMF.map_apply, tsum_eq_single b]
      · simp
      · intro b' hb'; simp [Prod.ext_iff, Ne.symm hb']
    · intro a' ha'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun b' ↦ ?_, mul_zero]
      split_ifs with heq
      · simp only [Prod.mk.injEq] at heq; exact False.elim (ha' heq.1.symm)
      · rfl
  have hmap_X : P.map X_rv = p.toMeasure := by
    have hc : X_rv = Prod.fst ∘ (fun ω ↦ (X_rv ω, Y_rv ω)) := rfl
    rw [hc, ← Measure.map_map measurable_fst (hX.prodMk hY), hmap,
      PMF.toMeasure_map _ _ measurable_fst]
    congr 1
    rw [PMF.map_bind]
    have hrow : (fun a : α ↦ (q.map fun b ↦ (a, b)).map Prod.fst) = PMF.pure := funext fun a ↦ by
      rw [PMF.map_comp]
      exact PMF.map_const _ _
    rw [hrow, PMF.bind_pure]
  have hmap_Y : P.map Y_rv = q.toMeasure := by
    have hc : Y_rv = Prod.snd ∘ (fun ω ↦ (X_rv ω, Y_rv ω)) := rfl
    rw [hc, ← Measure.map_map measurable_snd (hX.prodMk hY), hmap,
      PMF.toMeasure_map _ _ measurable_snd]
    congr 1
    rw [PMF.map_bind]
    have hrow : (fun a : α ↦ (q.map fun b ↦ (a, b)).map Prod.snd) = fun _ ↦ q := funext fun _ ↦ by
      rw [PMF.map_comp]
      exact PMF.map_id _
    rw [hrow, PMF.bind_const]
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hinter : X_rv ⁻¹' s ∩ Y_rv ⁻¹' t = (fun ω ↦ (X_rv ω, Y_rv ω)) ⁻¹' (s ×ˢ t) := by
    ext ω; simp
  rw [hinter, ← Measure.map_apply (hX.prodMk hY) (hs.prod ht), hmap,
    ← Measure.map_apply hX hs, hmap_X, ← Measure.map_apply hY ht, hmap_Y,
    PMF.toMeasure_apply_fintype μ (s ×ˢ t), PMF.toMeasure_apply_fintype p s,
    PMF.toMeasure_apply_fintype q t, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (b : β),
      (s ×ˢ t).indicator (fun z : α × β ↦ μ z) (a, b) =
        s.indicator (fun a ↦ p a) a * t.indicator (fun b ↦ q b) b := fun a b ↦ by
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [ha, hb, hμ_val]
  simp_rw [hterm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]

private lemma bitMutualInfoRV_split_indep {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β]
    [Finite γ] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → α} {X_rest : Ω → β} {Y : Ω → γ}
    (hX₀ : Measurable X₀) (hX_rest : Measurable X_rest) (hY : Measurable Y)
    (hind : X₀ ⟂ᵢ[P] X_rest) :
    bitMutualInfoRV X₀ Y P + bitMutualInfoRV X_rest Y P ≤
      bitMutualInfoRV (fun ω ↦ (X₀ ω, X_rest ω)) Y P := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have : Fintype γ := Fintype.ofFinite γ
  let X_pair : Ω → α × β := fun ω ↦ (X₀ ω, X_rest ω)
  have hX_pair : Measurable X_pair := hX₀.prodMk hX_rest
  have hchain1 := bitMutualInfoRV_eq_bitCondMutualInfoRV_add (P := P) hX_pair hY measurable_fst
  have hcomp_fst : (Prod.fst ∘ X_pair) = X₀ := rfl
  rw [hcomp_fst] at hchain1
  let YX₀ : Ω → γ × α := fun ω ↦ (Y ω, X₀ ω)
  have hYX₀ : Measurable YX₀ := hY.prodMk hX₀
  have hchain2 := bitMutualInfoRV_eq_bitCondMutualInfoRV_add (P := P) hYX₀ hX_rest measurable_snd
  have hcomp_snd : (Prod.snd ∘ YX₀) = X₀ := rfl
  rw [hcomp_snd] at hchain2
  have hzero : bitMutualInfoRV X₀ X_rest P = 0 :=
    (bitMutualInfoRV_eq_zero_iff_indepFun hX₀.aemeasurable hX_rest.aemeasurable).mpr hind
  have hle_dp1 : bitMutualInfoRV X_rest Y P ≤ bitMutualInfoRV X_rest YX₀ P :=
    bitMutualInfoRV_comp_le hX_rest.aemeasurable hYX₀.aemeasurable measurable_id measurable_fst
  have hcomm1 : bitMutualInfoRV X_rest YX₀ P = bitMutualInfoRV YX₀ X_rest P :=
    bitMutualInfoRV_comm hX_rest.aemeasurable hYX₀.aemeasurable
  have hcomm2 : bitCondMutualInfoRV YX₀ X_rest X₀ P = bitCondMutualInfoRV X_rest YX₀ X₀ P :=
    bitCondMutualInfoRV_comm (Z := X₀) hYX₀ hX_rest
  have hcond_le : bitCondMutualInfoRV X_rest YX₀ X₀ P ≤
      bitCondMutualInfoRV X_pair Y X₀ P := by
    rw [bitCondMutualInfoRV_def, bitCondMutualInfoRV_def]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rcases eq_or_ne (P (X₀ ⁻¹' {a})) 0 with ha0 | ha_ne
    · simp [ha0]
    · have : IsProbabilityMeasure (P[|X₀ ⁻¹' {a}]) := cond_isProbabilityMeasure ha_ne
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have h_ae : (fun ω ↦ (Y ω, a)) =ᵐ[P[|X₀ ⁻¹' {a}]] YX₀ := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {ω | (Y ω, a) ≠ YX₀ ω} ⊆ (X₀ ⁻¹' {a})ᶜ := by
          intro ω hω hmem
          apply hω
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
          simp [YX₀, hmem]
        refine measure_mono_null hsub ?_
        rw [cond_apply (hX₀ (measurableSet_singleton a))]
        simp
      have hmap_eq : (P[|X₀ ⁻¹' {a}]).map (fun ω ↦ (X_rest ω, YX₀ ω)) =
          (P[|X₀ ⁻¹' {a}]).map (fun ω ↦ (X_rest ω, (Y ω, a))) := by
        refine Measure.map_congr ?_
        filter_upwards [h_ae] with ω hω
        simp [hω]
      have h1 : bitMutualInfoRV X_rest YX₀ (P[|X₀ ⁻¹' {a}]) ≤
          bitMutualInfoRV X_rest Y (P[|X₀ ⁻¹' {a}]) := by
        have hle := bitMutualInfoRV_comp_le (P := P[|X₀ ⁻¹' {a}])
          hX_rest.aemeasurable hY.aemeasurable
          (measurable_id : Measurable (id : β → β))
          ((measurable_id : Measurable (id : γ → γ)).prodMk (measurable_const (a := a)))
        rw [bitMutualInfoRV_def, bitMutualInfoRV_def] at hle
        rw [bitMutualInfoRV_def, bitMutualInfoRV_def, hmap_eq]
        exact hle
      have h2 : bitMutualInfoRV X_rest Y (P[|X₀ ⁻¹' {a}]) ≤
          bitMutualInfoRV X_pair Y (P[|X₀ ⁻¹' {a}]) :=
        bitMutualInfoRV_comp_le hX_pair.aemeasurable hY.aemeasurable measurable_snd measurable_id
      exact h1.trans h2
  have hrest_le : bitMutualInfoRV X_rest Y P ≤ bitCondMutualInfoRV X_pair Y X₀ P := by
    calc bitMutualInfoRV X_rest Y P
        ≤ bitMutualInfoRV X_rest YX₀ P := hle_dp1
      _ = bitMutualInfoRV YX₀ X_rest P := hcomm1
      _ = bitCondMutualInfoRV YX₀ X_rest X₀ P + bitMutualInfoRV X₀ X_rest P := hchain2
      _ = bitCondMutualInfoRV X_rest YX₀ X₀ P := by rw [hzero, add_zero, hcomm2]
      _ ≤ bitCondMutualInfoRV X_pair Y X₀ P := hcond_le
  rw [hchain1, add_comm]
  exact add_le_add_left hrest_le _

/-- General i.i.d. mutual-information subadditivity for any random variable `Y_rv` paired with
an i.i.d. product sequence `X_rv : Ω → (Fin n → X)`. -/
theorem bitMutualInfoRV_pi_ge_sum_of_map {Ω : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Xhat] [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat] :
    ∀ (n : ℕ) (pX : PMF X) {P : Measure Ω} [IsProbabilityMeasure P]
      {X_rv : Ω → (Fin n → X)} {Y_rv : Ω → (Fin n → Xhat)},
      Measurable X_rv → Measurable Y_rv →
      P.map X_rv = (PMF.pi (fun _ : Fin n ↦ pX)).toMeasure →
      (∑ i : Fin n, bitMutualInfoRV (fun ω ↦ X_rv ω i) (fun ω ↦ Y_rv ω i) P) ≤
        bitMutualInfoRV X_rv Y_rv P
  | 0, _, _, _, _, _, _, _, _ => by simp
  | n + 1, pX, P, _, X_rv, Y_rv, hX, hY, hmap => by
    have : Fintype X := Fintype.ofFinite X
    have : Fintype Xhat := Fintype.ofFinite Xhat
    let X₀ : Ω → X := fun ω ↦ X_rv ω 0
    let X_rest : Ω → (Fin n → X) := fun ω ↦ Fin.tail (X_rv ω)
    let Y₀ : Ω → Xhat := fun ω ↦ Y_rv ω 0
    let Y_rest : Ω → (Fin n → Xhat) := fun ω ↦ Fin.tail (Y_rv ω)
    have hX₀ : Measurable X₀ := (measurable_pi_apply 0).comp hX
    have hX_rest : Measurable X_rest :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.succ).comp hX
    have hY₀ : Measurable Y₀ := (measurable_pi_apply 0).comp hY
    have hY_rest : Measurable Y_rest :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.succ).comp hY
    let uncons : (Fin (n + 1) → X) → X × (Fin n → X) := fun xs ↦ (xs 0, Fin.tail xs)
    have huncons : Measurable uncons :=
      (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ)
    let q_prod : PMF (X × (Fin n → X)) :=
      pX.bind fun x₀ ↦ (PMF.pi (fun _ : Fin n ↦ pX)).map fun xr ↦ (x₀, xr)
    have hmap_uncons : (PMF.pi (fun _ : Fin (n + 1) ↦ pX)).map uncons = q_prod := by
      ext ⟨x₀, xr⟩
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_eq_single (Fin.cons x₀ xr)]
      · have h0 : uncons (Fin.cons x₀ xr) = (x₀, xr) := by
          ext <;> simp [uncons]
        split_ifs with heq
        · dsimp only [q_prod]
          rw [PMF.bind_apply, tsum_eq_single x₀]
          · rw [PMF.map_apply, tsum_eq_single xr]
            · simp [PMF.pi_apply, Fin.prod_univ_succ]
            · intro xr' hxr'; simp [Prod.ext_iff, Ne.symm hxr']
          · intro x₀' hx₀'
            rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun xr' ↦ ?_, mul_zero]
            split_ifs with heq2
            · simp only [Prod.mk.injEq] at heq2; exact False.elim (hx₀' heq2.1.symm)
            · rfl
        · exact False.elim (heq h0.symm)
      · intro xs hxs
        have hne : (x₀, xr) ≠ uncons xs := by
          intro heq
          apply hxs
          ext j
          refine Fin.cases ?_ (fun k ↦ ?_) j
          · exact (Prod.mk.inj heq).1.symm
          · exact congrFun (Prod.mk.inj heq).2.symm k
        simp [hne]
    have hmap_pair : P.map (fun ω ↦ (X₀ ω, X_rest ω)) = q_prod.toMeasure := by
      have hc : (fun ω ↦ (X₀ ω, X_rest ω)) = uncons ∘ X_rv := rfl
      rw [hc, ← Measure.map_map huncons hX, hmap, PMF.toMeasure_map _ _ huncons, hmap_uncons]
    have hind : X₀ ⟂ᵢ[P] X_rest :=
      indepFun_of_map_prod_eq_bind hX₀ hX_rest pX (PMF.pi (fun _ : Fin n ↦ pX)) hmap_pair
    have hmap_rest : P.map X_rest = (PMF.pi (fun _ : Fin n ↦ pX)).toMeasure := by
      have hc : X_rest = Prod.snd ∘ (fun ω ↦ (X₀ ω, X_rest ω)) := rfl
      rw [hc, ← Measure.map_map measurable_snd (hX₀.prodMk hX_rest), hmap_pair,
        PMF.toMeasure_map _ _ measurable_snd]
      congr 1
      dsimp only [q_prod]
      rw [PMF.map_bind]
      have hrow : (fun x₀ : X ↦
            ((PMF.pi (fun _ : Fin n ↦ pX)).map fun xr ↦ (x₀, xr)).map Prod.snd) =
          fun _ ↦ PMF.pi (fun _ : Fin n ↦ pX) := funext fun _ ↦ by
        rw [PMF.map_comp]
        exact PMF.map_id _
      rw [hrow, PMF.bind_const]
    have hsplit := bitMutualInfoRV_split_indep hX₀ hX_rest hY hind
    have hpair_eq : bitMutualInfoRV (fun ω ↦ (X₀ ω, X_rest ω)) Y_rv P =
        bitMutualInfoRV X_rv Y_rv P := by
      refine le_antisymm ?_ ?_
      · have hcomp : uncons ∘ X_rv = fun ω ↦ (X₀ ω, X_rest ω) := rfl
        have hle := bitMutualInfoRV_comp_le (P := P) hX.aemeasurable hY.aemeasurable
          huncons measurable_id
        change bitMutualInfoRV (uncons ∘ X_rv) (id ∘ Y_rv) P ≤ _ at hle
        rw [hcomp, Function.id_comp] at hle
        exact hle
      · let consFn : X × (Fin n → X) → (Fin (n + 1) → X) := fun p ↦ Fin.cons p.1 p.2
        have hcons : Measurable consFn := measurable_pi_iff.mpr fun j ↦
          Fin.cases measurable_fst (fun k ↦ (measurable_pi_apply k).comp measurable_snd) j
        have hcomp : consFn ∘ (fun ω ↦ (X₀ ω, X_rest ω)) = X_rv := by
          ext ω j
          refine Fin.cases ?_ (fun k ↦ ?_) j
          · simp [consFn, X₀]
          · rfl
        have hle := bitMutualInfoRV_comp_le (P := P) (hX₀.prodMk hX_rest).aemeasurable
          hY.aemeasurable hcons measurable_id
        change bitMutualInfoRV (consFn ∘ fun ω ↦ (X₀ ω, X_rest ω)) (id ∘ Y_rv) P ≤ _ at hle
        rw [hcomp, Function.id_comp] at hle
        exact hle
    have h0_le : bitMutualInfoRV X₀ Y₀ P ≤ bitMutualInfoRV X₀ Y_rv P :=
      bitMutualInfoRV_comp_le hX₀.aemeasurable hY.aemeasurable measurable_id (measurable_pi_apply 0)
    have hrest_le : bitMutualInfoRV X_rest Y_rest P ≤ bitMutualInfoRV X_rest Y_rv P := by
      let tailFn : (Fin (n + 1) → Xhat) → (Fin n → Xhat) := Fin.tail
      have htail : Measurable tailFn :=
        measurable_pi_iff.mpr fun j : Fin n ↦ measurable_pi_apply j.succ
      exact bitMutualInfoRV_comp_le hX_rest.aemeasurable hY.aemeasurable measurable_id htail
    have hih := bitMutualInfoRV_pi_ge_sum_of_map n pX hX_rest hY_rest hmap_rest
    rw [Fin.sum_univ_succ]
    calc bitMutualInfoRV X₀ Y₀ P +
            ∑ j : Fin n, bitMutualInfoRV (fun ω ↦ X_rv ω j.succ) (fun ω ↦ Y_rv ω j.succ) P
        ≤ bitMutualInfoRV X₀ Y_rv P + bitMutualInfoRV X_rest Y_rest P :=
          add_le_add h0_le hih
      _ ≤ bitMutualInfoRV X₀ Y_rv P + bitMutualInfoRV X_rest Y_rv P :=
          add_le_add le_rfl hrest_le
      _ ≤ bitMutualInfoRV (fun ω ↦ (X₀ ω, X_rest ω)) Y_rv P := hsplit
      _ = bitMutualInfoRV X_rv Y_rv P := hpair_eq

/-- **Mutual-information subadditivity for product inputs**: when `X^n ~ pX^⊗n` and `Y^n = g(X^n)`
under `P := (PMF.pi (fun _ : Fin n ↦ pX)).toMeasure`,
`∑ i : Fin n, bitMutualInfoRV (fun x ↦ x i) (fun x ↦ g x i) P ≤ bitMutualInfoRV id g P`. -/
theorem bitMutualInfoRV_pi_ge_sum [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Xhat] [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    (n : ℕ) (pX : PMF X) (g : (Fin n → X) → (Fin n → Xhat)) :
    (∑ i : Fin n, bitMutualInfoRV (fun x ↦ x i) (fun x ↦ g x i)
      (PMF.pi (fun _ : Fin n ↦ pX)).toMeasure) ≤
    bitMutualInfoRV id g (PMF.pi (fun _ : Fin n ↦ pX)).toMeasure := by
  have hmap : (PMF.pi (fun _ : Fin n ↦ pX)).toMeasure.map id =
      (PMF.pi (fun _ : Fin n ↦ pX)).toMeasure := Measure.map_id
  exact bitMutualInfoRV_pi_ge_sum_of_map n pX measurable_id (measurable_of_finite g) hmap

/-- Single-letter coordinate conditional channel `W_{n, i}(x̂ | x)` induced by an $n$-letter map
`g : (Fin n → X) → (Fin n → Xhat)` under i.i.d. input law `pX^⊗n`. -/
def coordChannel (pX : PMF X) {n : ℕ} (g : (Fin n → X) → (Fin n → Xhat)) (i : Fin n) :
    DiscreteChannel X Xhat :=
  fun x ↦ (PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ pX)).map
    (fun rest ↦ g ((Equiv.piSplitAt i (fun _ ↦ X)).symm (x, rest)) i)

/-- Definitional unfolding of `coordChannel`. -/
lemma coordChannel_def (pX : PMF X) {n : ℕ} (g : (Fin n → X) → (Fin n → Xhat)) (i : Fin n) :
    coordChannel pX g i = fun x ↦ (PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ pX)).map
      (fun rest ↦ g ((Equiv.piSplitAt i (fun _ ↦ X)).symm (x, rest)) i) := by rfl

/-- Exact single-letter joint law of `(S_i, X_i, g(X^n)_i)` under `(pSX)^⊗n`. -/
theorem sideInfoJointPMF_coordChannel [Finite S] [Finite X] [Finite Xhat]
    (pSX : PMF (S × X)) {n : ℕ} (g : (Fin n → X) → (Fin n → Xhat)) (i : Fin n) :
    sideInfoJointPMF pSX (coordChannel (pSX.map Prod.snd) g i) =
      (PMF.pi (fun _ : Fin n ↦ pSX)).map (fun z ↦ ((z i).1, (z i).2, g (fun j ↦ (z j).2) i)) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Xhat := Fintype.ofFinite Xhat
  let eqvSX := (Equiv.piSplitAt i (fun _ : Fin n ↦ S × X)).symm
  let eqvX := (Equiv.piSplitAt i (fun _ : Fin n ↦ X)).symm
  let eqvRest : (({k : Fin n // k ≠ i} → S) × ({k : Fin n // k ≠ i} → X)) ≃
      ({k : Fin n // k ≠ i} → S × X) :=
    { toFun := fun p k ↦ (p.1 k, p.2 k)
      invFun := fun r ↦ (fun k ↦ (r k).1, fun k ↦ (r k).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  ext ⟨s, x, xhat⟩
  rw [sideInfoJointPMF_apply, PMF.map_apply, ← eqvSX.tsum_eq, _root_.tsum_prod',
    tsum_fintype, Fintype.sum_prod_type]
  have hsplit_pi : ∀ (sx : S × X) (r : {k : Fin n // k ≠ i} → S × X),
      PMF.pi (fun _ : Fin n ↦ pSX) (eqvSX (sx, r)) =
        pSX sx * PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ pSX) r := fun sx r ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqvSX (sx, r) i = sx := by simp [eqvSX]
    rw [hi]
    congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {k : Fin n // k ≠ i} :=
      { toFun := fun k ↦ ⟨k.val, (Finset.mem_erase.mp k.property).1⟩
        invFun := fun k ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← esub.symm.prod_comp]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : eqvSX (sx, r) k.val = r k := by simp [eqvSX, k.property]
    change pSX (eqvSX (sx, r) k.val) = pSX (r k)
    rw [hk]
  have hrow : ∀ (s' : S) (x' : X),
      (∑' r : {k : Fin n // k ≠ i} → S × X,
        if (s, x, xhat) = ((eqvSX ((s', x'), r) i).1, (eqvSX ((s', x'), r) i).2,
          g (fun j ↦ (eqvSX ((s', x'), r) j).2) i)
        then PMF.pi (fun _ : Fin n ↦ pSX) (eqvSX ((s', x'), r)) else 0) =
      if s' = s ∧ x' = x then
        pSX (s, x) * coordChannel (pSX.map Prod.snd) g i x xhat
      else 0 := fun s' x' ↦ by
    have hi : ∀ r, eqvSX ((s', x'), r) i = (s', x') := fun r ↦ by simp [eqvSX]
    by_cases hpair : s' = s ∧ x' = x
    · rcases hpair with ⟨rfl, rfl⟩
      simp only [true_and, ↓reduceIte]
      have hsnd_eq : ∀ r : {k : Fin n // k ≠ i} → S × X,
          (fun j : Fin n ↦ (eqvSX ((s', x'), r) j).2) = eqvX (x', fun k ↦ (r k).2) := by
        intro r
        ext j
        by_cases hji : j = i
        · subst hji; simp [eqvSX, eqvX]
        · simp [eqvSX, eqvX, hji]
      have hterm : ∀ r : {k : Fin n // k ≠ i} → S × X,
          (if (s', x', xhat) = ((eqvSX ((s', x'), r) i).1, (eqvSX ((s', x'), r) i).2,
              g (fun j ↦ (eqvSX ((s', x'), r) j).2) i)
            then PMF.pi (fun _ : Fin n ↦ pSX) (eqvSX ((s', x'), r)) else 0) =
          pSX (s', x') *
            (if xhat = g (eqvX (x', fun k ↦ (r k).2)) i
              then PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ pSX) r else 0) := fun r ↦ by
        rw [hi r, hsnd_eq r, hsplit_pi]
        by_cases hxhat : xhat = g (eqvX (x', fun k ↦ (r k).2)) i
        · simp [hxhat]
        · simp [Prod.ext_iff, hxhat]
      simp_rw [hterm, ENNReal.tsum_mul_left]
      congr 1
      rw [tsum_fintype, ← eqvRest.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ xr : {k : Fin n // k ≠ i} → X,
          (∑ sr : {k : Fin n // k ≠ i} → S,
            if xhat = g (eqvX (x', fun k ↦ (eqvRest (sr, xr) k).2)) i
            then PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ pSX) (eqvRest (sr, xr)) else 0) =
          if xhat = g (eqvX (x', xr)) i
          then PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ pSX.map Prod.snd) xr else 0 := fun xr ↦ by
        by_cases hxhat : xhat = g (eqvX (x', xr)) i
        · have hif : ∀ sr : {k : Fin n // k ≠ i} → S,
              (if xhat = g (eqvX (x', fun k ↦ (eqvRest (sr, xr) k).2)) i
                then PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ pSX) (eqvRest (sr, xr)) else 0) =
              ∏ k : {k : Fin n // k ≠ i}, pSX (sr k, xr k) := fun sr ↦ by
            have heq_xr : (fun k ↦ (eqvRest (sr, xr) k).2) = xr := rfl
            rw [heq_xr]
            simp only [hxhat, ↓reduceIte, PMF.pi_apply]
            rfl
          simp_rw [hif]
          simp only [hxhat, ↓reduceIte, PMF.pi_apply]
          have hsingle : ∀ k : {k : Fin n // k ≠ i},
              (PMF.map Prod.snd pSX) (xr k) = ∑ s'' : S, pSX (s'', xr k) := fun k ↦ by
            rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm,
              Finset.sum_eq_single (xr k)]
            · refine Finset.sum_congr rfl fun s'' _ ↦ ?_
              simp
            · intro x'' _ hx''
              refine Finset.sum_eq_zero fun s'' _ ↦ ?_
              simp [Ne.symm hx'']
            · intro hmem; exact False.elim (hmem (Finset.mem_univ (xr k)))
          simp_rw [hsingle]
          rw [Fintype.prod_sum]
        · simp only [hxhat, ↓reduceIte]
          refine Finset.sum_eq_zero fun sr _ ↦ ?_
          have heq_xr : (fun k ↦ (eqvRest (sr, xr) k).2) = xr := rfl
          rw [heq_xr]
          simp [hxhat]
      simp_rw [hinner]
      rw [coordChannel, PMF.map_apply, tsum_fintype]
    · simp only [hpair, ↓reduceIte]
      refine tsum_eq_zero_iff.mpr fun r ↦ ?_
      rw [hi r]
      split_ifs with heq
      · simp only [Prod.mk.injEq] at heq
        exact False.elim (hpair ⟨heq.1.symm, heq.2.1.symm⟩)
      · rfl
  refine Eq.trans ?_
    (Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun x' _ ↦
      (tsum_congr fun r ↦ by split_ifs <;> rfl).trans (hrow s' x')).symm
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [hx']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ x))
  · intro s' _ hs'; refine Finset.sum_eq_zero fun x' _ ↦ ?_; simp [hs']
  · intro hmem; exact False.elim (hmem (Finset.mem_univ s))

/-- Single-letter marginal law of `(X_i, g(X^n)_i)` under `(pX)^⊗n`. -/
theorem channelJointPMF_coordChannel [Finite X] [Finite Xhat]
    (pX : PMF X) {n : ℕ} (g : (Fin n → X) → (Fin n → Xhat)) (i : Fin n) :
    channelJointPMF pX (coordChannel pX g i) =
      (PMF.pi (fun _ : Fin n ↦ pX)).map (fun xs ↦ (xs i, g xs i)) := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Xhat := Fintype.ofFinite Xhat
  let pSX : PMF (Unit × X) := pX.map (fun x ↦ ((), x))
  have hpSX_snd : pSX.map Prod.snd = pX := by
    dsimp [pSX]
    rw [PMF.map_comp]
    exact PMF.map_id pX
  have h := sideInfoJointPMF_coordChannel pSX g i
  rw [hpSX_snd] at h
  have hmap := congrArg (PMF.map Prod.snd) h
  rw [map_snd_sideInfoJointPMF, hpSX_snd, PMF.map_comp] at hmap
  rw [hmap]
  have hpi : (PMF.pi (fun _ : Fin n ↦ pSX)).map (fun z : Fin n → Unit × X ↦ fun j ↦ (z j).2) =
      PMF.pi (fun _ : Fin n ↦ pX) := by
    ext xs
    rw [PMF.map_apply, tsum_fintype]
    let lift : (Fin n → X) → (Fin n → Unit × X) := fun ys j ↦ ((), ys j)
    have hbij : Function.Bijective lift := by
      refine ⟨fun a b hab ↦ funext fun j ↦ (Prod.mk.inj (congrFun hab j)).2,
        fun z ↦ ⟨fun j ↦ (z j).2, funext fun j ↦ Prod.ext rfl rfl⟩⟩
    rw [← Fintype.sum_bijective lift hbij _ _ (fun _ ↦ rfl)]
    rw [Finset.sum_eq_single xs]
    · simp only [lift, ↓reduceIte, PMF.pi_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp [pSX]
      rw [PMF.map_apply, tsum_eq_single (xs j)]
      · simp
      · intro x' hx'; simp [Prod.ext_iff, Ne.symm hx']
    · intro ys _ hys
      split_ifs with heq
      · exfalso
        apply hys
        ext j
        exact (congrFun heq j).symm
      · rfl
    · intro hmem; exact False.elim (hmem (Finset.mem_univ xs))
  rw [← hpi, PMF.map_comp]
  rfl

/-- Sum of coordinate distortions equals the block distortion expectation under `pSX^⊗n`. -/
theorem sum_sideInfoDistortion_coordChannel [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) {n : ℕ} (g : (Fin n → X) → (Fin n → Xhat))
    (d : S → X → Xhat → ℝ) :
    (∑ i : Fin n, sideInfoDistortion pSX (coordChannel (pSX.map Prod.snd) g i) d) =
      ∑ z : Fin n → S × X, (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal *
        ∑ i : Fin n, d (z i).1 (z i).2 (g (fun j ↦ (z j).2) i) := by
  classical
  have hcoord : ∀ i : Fin n,
      sideInfoDistortion pSX (coordChannel (pSX.map Prod.snd) g i) d =
        ∑ z : Fin n → S × X, (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal *
          d (z i).1 (z i).2 (g (fun j ↦ (z j).2) i) := by
    intro i
    rw [sideInfoDistortion_def]
    have hterm : ∀ (s : S) (x : X) (xhat : Xhat),
        (pSX (s, x)).toReal * (coordChannel (pSX.map Prod.snd) g i x xhat).toReal * d s x xhat =
        (sideInfoJointPMF pSX (coordChannel (pSX.map Prod.snd) g i) (s, x, xhat)).toReal *
          d s x xhat := by
      intro s x xhat
      rw [sideInfoJointPMF_apply, ENNReal.toReal_mul]
    simp_rw [hterm, sideInfoJointPMF_coordChannel]
    let π := PMF.pi (fun _ : Fin n ↦ pSX)
    let eval_i : (Fin n → S × X) → S × X × Xhat :=
      fun z ↦ ((z i).1, (z i).2, g (fun j ↦ (z j).2) i)
    have htriple : (∑ s : S, ∑ x : X, ∑ xhat : Xhat,
          (π.map eval_i (s, x, xhat)).toReal * d s x xhat) =
        ∑ t : S × X × Xhat, (π.map eval_i t).toReal * d t.1 t.2.1 t.2.2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fintype.sum_prod_type]
    rw [htriple]
    have hmap : ∀ t : S × X × Xhat,
        (π.map eval_i t).toReal = ∑ z : Fin n → S × X with eval_i z = t, (π z).toReal := by
      intro t
      have heq : π.map eval_i t = ∑ z : Fin n → S × X with eval_i z = t, π z := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : eval_i z = t
        · simp [hz]
        · have hz' : t ≠ eval_i z := Ne.symm hz
          simp [hz, hz']
      rw [heq, ENNReal.toReal_sum fun z _ ↦ π.apply_ne_top z]
    rw [← Finset.sum_fiberwise_of_maps_to (g := eval_i) (fun z _ ↦ Finset.mem_univ (eval_i z))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hmap t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [← (Finset.mem_filter.mp hz).2]
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.mul_sum]

/-- Information-theoretic upper bound on the uniform coordinate channel of an `(n, M)` block
code `(f, φ)`. -/
theorem channelMutualInfo_uniform_coordChannel_le [Fintype X] [Fintype Xhat]
    {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) (pX : PMF X)
    (f : (Fin n → X) → Fin M) (φ : Fin M → (Fin n → Xhat)) :
    channelMutualInfo pX (uniformChannelMix hn (coordChannel pX (φ ∘ f))) ≤
      Real.logb 2 (M : ℝ) / (n : ℝ) := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Xhat := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Xhat := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin M) := ⊤
  have _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
  have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let g : (Fin n → X) → (Fin n → Xhat) := φ ∘ f
  let P_n : Measure (Fin n → X) := (PMF.pi (fun _ : Fin n ↦ pX)).toMeasure
  have hcoord_mi : ∀ i : Fin n,
      ENNReal.ofReal (channelMutualInfo pX (coordChannel pX g i)) =
        bitMutualInfoRV (fun xs : Fin n → X ↦ xs i) (fun xs : Fin n → X ↦ g xs i) P_n := by
    intro i
    rw [← bitMutualInfo_channelJointPMF, channelJointPMF_coordChannel,
      ← PMF.toMeasure_map _ _
        ((measurable_pi_apply i).prodMk (measurable_of_finite (fun xs ↦ g xs i))),
      bitMutualInfoRV_def]
  have hsum_enn : ENNReal.ofReal (∑ i : Fin n, channelMutualInfo pX (coordChannel pX g i)) ≤
      ENNReal.ofReal (Real.logb 2 (M : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ channelMutualInfo_nonneg pX _)]
    simp_rw [hcoord_mi]
    have hsub := bitMutualInfoRV_pi_ge_sum n pX g
    have hdp : bitMutualInfoRV id g P_n ≤ bitMutualInfoRV id f P_n :=
      bitMutualInfoRV_comp_le (P := P_n) measurable_id.aemeasurable
        (measurable_of_finite f).aemeasurable measurable_id (measurable_of_finite φ)
    have hent : bitMutualInfoRV id f P_n ≤ ENNReal.ofReal (Real.logb 2 (M : ℝ)) := by
      have hcomm := bitMutualInfoRV_comm (P := P_n) measurable_id.aemeasurable
        (measurable_of_finite f).aemeasurable
      have hadd := bitMutualInfoRV_add_bitCondEntropyRV_eq (P := P_n) (measurable_of_finite f)
        measurable_id
      have hcard := bitEntropyRV_le_logb_card (P := P_n) f
      rw [Fintype.card_fin] at hcard
      calc bitMutualInfoRV id f P_n
          = bitMutualInfoRV f id P_n := hcomm
        _ ≤ bitMutualInfoRV f id P_n + bitCondEntropyRV f id P_n := le_self_add
        _ = bitEntropyRV f P_n := hadd
        _ ≤ ENNReal.ofReal (Real.logb 2 (M : ℝ)) := hcard
    exact hsub.trans (hdp.trans hent)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM_nn : 0 ≤ Real.logb 2 (M : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hM_ge1
  have hsum_real : (∑ i : Fin n, channelMutualInfo pX (coordChannel pX g i)) ≤
      Real.logb 2 (M : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff hlogM_nn).mp hsum_enn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc channelMutualInfo pX (uniformChannelMix hn (coordChannel pX g))
      ≤ (1 / (n : ℝ)) * ∑ i : Fin n, channelMutualInfo pX (coordChannel pX g i) :=
        channelMutualInfo_uniformChannelMix_le hn pX (coordChannel pX g)
    _ ≤ (1 / (n : ℝ)) * Real.logb 2 (M : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_real (one_div_nonneg.mpr hn_pos.le)
    _ = Real.logb 2 (M : ℝ) / (n : ℝ) := by ring

/-- **Multi-distortion side-information weak converse** (asymptotic rate upper bound form):
if a sequence of `(n, M_n)` block codes achieves distortion thresholds `D + ε` in probability
for all `l : Λ` and `ε > 0`, and `log₂(M_n) / n ≤ R + δ` eventually for every `δ > 0`, then
`sideInfoRD pSX d D ≤ ENNReal.ofReal R`. -/
theorem sideInfoRD_le_of_rate_le_add_tendsto [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (d : Λ → S → X → Xhat → ℝ) (D : Λ → ℝ) (R : ℝ)
    (M : ℕ → ℕ) (hM : ∀ n : ℕ, 1 ≤ n → 1 ≤ M n)
    (f : ∀ n : ℕ, (Fin n → X) → Fin (M n))
    (φ : ∀ n : ℕ, Fin (M n) → (Fin n → Xhat))
    (hrate : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in Filter.atTop, Real.logb 2 (M n : ℝ) / (n : ℝ) ≤ R + δ)
    (hdist : ∀ (l : Λ) (ε : ℝ), 0 < ε →
      Filter.Tendsto (fun n : ℕ ↦
        ∑ z : Fin n → S × X,
          if (1 / (n : ℝ)) *
              (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
          then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0)
        Filter.atTop (nhds 1)) :
    sideInfoRD pSX d D ≤ ENNReal.ofReal R := by
  classical
  let pX : PMF X := pSX.map Prod.snd
  let W_seq : ℕ → X → Xhat → ℝ := fun k ↦
    channelToMatrix (uniformChannelMix (Nat.succ_pos k) (coordChannel pX (φ (k + 1) ∘ f (k + 1))))
  have hW_mem : ∀ k : ℕ, W_seq k ∈ channelSimplex X Xhat := fun k ↦
    channelToMatrix_mem_channelSimplex _
  obtain ⟨W_lim, hW_lim_mem, ψ, hψ_mono, hψ_tendsto⟩ :=
    isCompact_channelSimplex.tendsto_subseq hW_mem
  let W_star : DiscreteChannel X Xhat := matrixToChannel hW_lim_mem
  have hW_star_d : ∀ l : Λ, sideInfoDistortion pSX W_star (d l) ≤ D l := by
    intro l
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let B : ℝ := ∑ s : S, ∑ x : X, ∑ xhat : Xhat, |d l s x xhat|
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun x _ ↦
      Finset.sum_nonneg fun xhat _ ↦ abs_nonneg _
    have hd_le_B : ∀ s x xhat, d l s x xhat ≤ B := fun s x xhat ↦
      (le_abs_self (d l s x xhat)).trans <|
        (Finset.single_le_sum (fun xhat' _ ↦ abs_nonneg (d l s x xhat'))
          (Finset.mem_univ xhat)).trans <|
          (Finset.single_le_sum (fun x' _ ↦ Finset.sum_nonneg fun xhat' _ ↦
            abs_nonneg (d l s x' xhat')) (Finset.mem_univ x)).trans <|
            Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun x' _ ↦
              Finset.sum_nonneg fun xhat' _ ↦ abs_nonneg (d l s' x' xhat')) (Finset.mem_univ s)
    let C : ℝ := B + |D l| + ε
    have hC_nn : 0 ≤ C := by positivity
    let p_good : ℕ → ℝ := fun n ↦
      ∑ z : Fin n → S × X,
        if (1 / (n : ℝ)) *
            (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
        then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0
    have h_step : ∀ k : ℕ,
        sideInfoDistortionMatrix pSX (d l) (W_seq (ψ k)) ≤
          D l + ε + C * (1 - p_good (ψ k + 1)) := by
      intro k
      let n := ψ k + 1
      have hn : 1 ≤ n := Nat.succ_pos (ψ k)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      let g := φ n ∘ f n
      let π := PMF.pi (fun _ : Fin n ↦ pSX)
      have hdist_eq : sideInfoDistortionMatrix pSX (d l) (W_seq (ψ k)) =
          ∑ z : Fin n → S × X, (π z).toReal *
            ((1 / (n : ℝ)) * ∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i)) := by
        rw [sideInfoDistortionMatrix_channelToMatrix, sideInfoDistortion_uniformChannelMix,
          sum_sideInfoDistortion_coordChannel]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        ring
      rw [hdist_eq]
      have hp_good : p_good n =
          ∑ z : Fin n → S × X,
            if (1 / (n : ℝ)) *
                (∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i)) ≤ D l + ε
            then (π z).toReal else 0 := rfl
      have h1_sub : 1 - p_good n =
          ∑ z : Fin n → S × X,
            if ¬ ((1 / (n : ℝ)) *
                (∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i)) ≤ D l + ε)
            then (π z).toReal else 0 := by
        have hsum1 : (∑ z : Fin n → S × X, (π z).toReal) = 1 := π.sum_toReal_eq_one
        rw [← hsum1, hp_good, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hc : (1 / (n : ℝ)) *
            (∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i)) ≤ D l + ε
        · rw [one_div] at hc
          simp [hc]
        · rw [one_div] at hc
          simp [hc]
      have hpt : ∀ z : Fin n → S × X,
          (π z).toReal *
              ((1 / (n : ℝ)) * ∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i)) ≤
            (π z).toReal * (D l + ε) +
              C * (if ¬ ((1 / (n : ℝ)) *
                  (∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i)) ≤ D l + ε)
                then (π z).toReal else 0) := by
        intro z
        by_cases hc : (1 / (n : ℝ)) *
            (∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i)) ≤ D l + ε
        · simp only [hc, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
          exact mul_le_mul_of_nonneg_left hc ENNReal.toReal_nonneg
        · simp only [hc, not_false_eq_true, ↓reduceIte]
          have havg_le_B : (1 / (n : ℝ)) *
              (∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i)) ≤ B := by
            have hsum_le : (∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i)) ≤
                (n : ℝ) * B := by
              calc (∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i))
                  ≤ ∑ _ : Fin n, B := Finset.sum_le_sum fun i _ ↦ hd_le_B _ _ _
                _ = (n : ℝ) * B := by simp
            calc (1 / (n : ℝ)) *
                (∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i))
                ≤ (1 / (n : ℝ)) * ((n : ℝ) * B) :=
                  mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hn_pos.le)
              _ = B := by field_simp [hn_pos.ne']
          have hB_le : B ≤ (D l + ε) + C := by
            dsimp [C]
            linarith [neg_abs_le (D l)]
          calc (π z).toReal *
                ((1 / (n : ℝ)) * ∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i))
              ≤ (π z).toReal * B := mul_le_mul_of_nonneg_left havg_le_B ENNReal.toReal_nonneg
            _ ≤ (π z).toReal * ((D l + ε) + C) :=
                mul_le_mul_of_nonneg_left hB_le ENNReal.toReal_nonneg
            _ = (π z).toReal * (D l + ε) + C * (π z).toReal := by ring
      calc (∑ z : Fin n → S × X, (π z).toReal *
              ((1 / (n : ℝ)) * ∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i)))
          ≤ ∑ z : Fin n → S × X, ((π z).toReal * (D l + ε) +
              C * (if ¬ ((1 / (n : ℝ)) *
                  (∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i)) ≤ D l + ε)
                then (π z).toReal else 0)) := Finset.sum_le_sum fun z _ ↦ hpt z
        _ = (∑ z : Fin n → S × X, (π z).toReal) * (D l + ε) +
              C * (∑ z : Fin n → S × X,
                if ¬ ((1 / (n : ℝ)) *
                    (∑ i : Fin n, d l (z i).1 (z i).2 (g (fun j ↦ (z j).2) i)) ≤ D l + ε)
                then (π z).toReal else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = D l + ε + C * (1 - p_good n) := by
            rw [π.sum_toReal_eq_one, one_mul, h1_sub]
    have hlim_lhs : Filter.Tendsto (fun k : ℕ ↦ sideInfoDistortionMatrix pSX (d l) (W_seq (ψ k)))
        Filter.atTop (nhds (sideInfoDistortion pSX W_star (d l))) := by
      have hc := (continuous_sideInfoDistortionMatrix pSX (d l)).tendsto W_lim
      rw [← sideInfoDistortionMatrix_channelToMatrix, channelToMatrix_matrixToChannel]
      exact hc.comp hψ_tendsto
    have hsub_tendsto : Filter.Tendsto (fun k : ℕ ↦ ψ k + 1) Filter.atTop Filter.atTop :=
      StrictMono.tendsto_atTop (fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) 1)
    have hlim_rhs : Filter.Tendsto (fun k : ℕ ↦ D l + ε + C * (1 - p_good (ψ k + 1)))
        Filter.atTop (nhds (D l + ε)) := by
      have hp := (hdist l ε hε).comp hsub_tendsto
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - p_good (ψ k + 1)) Filter.atTop (nhds 0) := by
        have h1' : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - p_good (ψ k + 1))
            Filter.atTop (nhds (1 - 1)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).sub hp
        rwa [sub_self] at h1'
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := D l + ε)).add ((tendsto_const_nhds (x := C)).mul h1)
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall h_step)
  have hW_star_mi : channelMutualInfo pX W_star ≤ R := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hsub_tendsto : Filter.Tendsto (fun k : ℕ ↦ ψ k + 1) Filter.atTop Filter.atTop :=
      StrictMono.tendsto_atTop (fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) 1)
    have hev : ∀ᶠ k : ℕ in Filter.atTop,
        channelMutualInfoMatrix pX (W_seq (ψ k)) ≤ R + δ := by
      have hev0 : ∀ᶠ k : ℕ in Filter.atTop,
          Real.logb 2 (M (ψ k + 1) : ℝ) / ((ψ k + 1 : ℕ) : ℝ) ≤ R + δ :=
        hsub_tendsto.eventually (hrate δ hδ)
      filter_upwards [hev0] with k hk
      rw [channelMutualInfoMatrix_channelToMatrix]
      exact (channelMutualInfo_uniform_coordChannel_le (Nat.succ_pos (ψ k))
        (hM (ψ k + 1) (Nat.succ_pos (ψ k))) pX (f (ψ k + 1)) (φ (ψ k + 1))).trans hk
    have hlim_mi : Filter.Tendsto (fun k : ℕ ↦ channelMutualInfoMatrix pX (W_seq (ψ k)))
        Filter.atTop (nhds (channelMutualInfo pX W_star)) := by
      have hc := (continuous_channelMutualInfoMatrix (Xhat := Xhat) pX).tendsto W_lim
      rw [← channelMutualInfoMatrix_channelToMatrix, channelToMatrix_matrixToChannel]
      exact hc.comp hψ_tendsto
    exact le_of_tendsto hlim_mi hev
  rw [sideInfoRD_def]
  have hmem : ENNReal.ofReal (channelMutualInfo pX W_star) ∈
      {r : ℝ≥0∞ | ∃ (W : DiscreteChannel X Xhat),
        (∀ l : Λ, sideInfoDistortion pSX W (d l) ≤ D l) ∧
        r = ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W)} :=
    ⟨W_star, hW_star_d, rfl⟩
  exact (sInf_le hmem).trans (ENNReal.ofReal_le_ofReal hW_star_mi)

/-- **Multi-distortion side-information weak converse** (eventually `log₂(M_n)/n ≤ R` form). -/
theorem sideInfoRD_le_of_eventually_rate_le [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (d : Λ → S → X → Xhat → ℝ) (D : Λ → ℝ) (R : ℝ)
    (M : ℕ → ℕ) (hM : ∀ n : ℕ, 1 ≤ n → 1 ≤ M n)
    (f : ∀ n : ℕ, (Fin n → X) → Fin (M n))
    (φ : ∀ n : ℕ, Fin (M n) → (Fin n → Xhat))
    (hrate : ∀ᶠ n : ℕ in Filter.atTop, Real.logb 2 (M n : ℝ) / (n : ℝ) ≤ R)
    (hdist : ∀ (l : Λ) (ε : ℝ), 0 < ε →
      Filter.Tendsto (fun n : ℕ ↦
        ∑ z : Fin n → S × X,
          if (1 / (n : ℝ)) *
              (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
          then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0)
        Filter.atTop (nhds 1)) :
    sideInfoRD pSX d D ≤ ENNReal.ofReal R :=
  sideInfoRD_le_of_rate_le_add_tendsto pSX d D R M hM f φ
    (fun δ hδ ↦ hrate.mono fun _ hn ↦ hn.trans (by linarith)) hdist

/-- **Multi-distortion side-information weak converse** (`limsup` form). -/
theorem sideInfoRD_le_of_limsup_le [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (d : Λ → S → X → Xhat → ℝ) (D : Λ → ℝ) (R : ℝ)
    (M : ℕ → ℕ) (hM : ∀ n : ℕ, 1 ≤ n → 1 ≤ M n)
    (f : ∀ n : ℕ, (Fin n → X) → Fin (M n))
    (φ : ∀ n : ℕ, Fin (M n) → (Fin n → Xhat))
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ Real.logb 2 (M n : ℝ) / (n : ℝ)))
    (hlimsup : Filter.limsup (fun n : ℕ ↦ Real.logb 2 (M n : ℝ) / (n : ℝ)) Filter.atTop ≤ R)
    (hdist : ∀ (l : Λ) (ε : ℝ), 0 < ε →
      Filter.Tendsto (fun n : ℕ ↦
        ∑ z : Fin n → S × X,
          if (1 / (n : ℝ)) *
              (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
          then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0)
        Filter.atTop (nhds 1)) :
    sideInfoRD pSX d D ≤ ENNReal.ofReal R :=
  sideInfoRD_le_of_rate_le_add_tendsto pSX d D R M hM f φ
    (fun δ hδ ↦ (Filter.eventually_lt_of_limsup_lt (hlimsup.trans_lt (by linarith)) hbdd).mono
      fun _ hn ↦ hn.le) hdist

end SubadditivityAndConverse

end InformationTheory

end
