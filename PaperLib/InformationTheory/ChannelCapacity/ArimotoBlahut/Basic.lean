module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Shannon

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Arimoto–Blahut Operator, KKT Partition, and Alternating-Maximization Monotonicity

Output-law uniqueness $p_1^* W = p_2^* W$ across `optimalInputSet W`, the Karush–Kuhn–Tucker
(KKT) stationarity and complementary-slackness characterization
$$
  D_{\mathrm{KL}}(W(\cdot \mid x) \Vert p^* W) \le (\log 2)\, C(W)
  \quad (\forall x \in X), \qquad
  p^*(x) > 0 \implies D_{\mathrm{KL}}(W(\cdot \mid x) \Vert p^* W) = (\log 2)\, C(W),
$$
the induced three-way KKT input-symbol partition (`channelTypeISet`, `channelTypeIISet`,
`channelTypeIIISet`), and the Arimoto–Blahut iterative operator `arimotoBlahutStep`, sequence
`arimotoBlahutSeq`, auxiliary capacity functional `arimotoBlahutAuxCap`, and optimality gap
`arimotoBlahutGap` with alternating-maximization monotonicity.

## Main declarations

- **Output uniqueness and KKT optimality**:
  `InformationTheory.channelOutputPMF_eq_of_mem_optimalInputSet`,
  `InformationTheory.toReal_channelOutputPMF_pos_of_mem_optimalInputSet`,
  `InformationTheory.discreteKLDiv_row_le_mul_infoCapacity`,
  `InformationTheory.discreteKLDiv_row_eq_mul_infoCapacity_of_ne_zero`.
- **Input-symbol KKT partition**:
  `InformationTheory.channelTypeISet`, `InformationTheory.channelTypeIISet`,
  `InformationTheory.channelTypeIIISet`,
  `InformationTheory.disjoint_channelTypeISet_channelTypeIISet`,
  `InformationTheory.disjoint_channelTypeISet_channelTypeIIISet`,
  `InformationTheory.disjoint_channelTypeIISet_channelTypeIIISet`,
  `InformationTheory.mem_channelTypeI_or_typeII_or_typeIII`,
  `InformationTheory.channelTypeISet_union_channelTypeIISet_union_channelTypeIIISet`.
- **Arimoto–Blahut operator, sequence, auxiliary capacity, and monotonicity**:
  `InformationTheory.arimotoBlahutWeight`, `InformationTheory.arimotoBlahutWeight_nonneg`,
  `InformationTheory.sum_arimotoBlahutWeight_pos`, `InformationTheory.arimotoBlahutStep`,
  `InformationTheory.arimotoBlahutStep_apply`, `InformationTheory.toReal_arimotoBlahutStep_apply`,
  `InformationTheory.arimotoBlahutStep_ne_zero_iff`,
  `InformationTheory.support_arimotoBlahutStep_eq_univ`, `InformationTheory.arimotoBlahutSeq`,
  `InformationTheory.arimotoBlahutSeq_zero`, `InformationTheory.arimotoBlahutSeq_succ`,
  `InformationTheory.support_arimotoBlahutSeq_eq_univ`, `InformationTheory.arimotoBlahutAuxCap`,
  `InformationTheory.arimotoBlahutAuxCap_eq_add`,
  `InformationTheory.arimotoBlahutAuxCap_sub_mul_channelMutualInfo`,
  `InformationTheory.mul_channelMutualInfo_le_arimotoBlahutAuxCap`,
  `InformationTheory.arimotoBlahutAuxCap_le_mul_channelMutualInfo_step`,
  `InformationTheory.arimotoBlahutGap`,
  `InformationTheory.arimotoBlahutGap_eq_zero_of_mem_optimalInputSet`,
  `InformationTheory.arimotoBlahutGap_nonneg`, `InformationTheory.arimotoBlahutGap_step_le`,
  `InformationTheory.arimotoBlahutGap_antitone`,
  `InformationTheory.channelMutualInfo_arimotoBlahutSeq_monotone`,
  `InformationTheory.arimotoBlahutAuxCap_arimotoBlahutSeq_monotone`,
  `InformationTheory.mul_infoCapacity_le_ciSup_discreteKLDiv`,
  `InformationTheory.mul_infoCapacity_sub_mul_channelMutualInfo_step_le_of_ciSup_sub_le`.

## References

* Michail Fasoulakis, Konstantinos Varsos, Apostolos Traganitis, *Revisit the Arimoto-Blahut
  algorithm: New Analysis with Approximation*, arXiv:2407.06013 (2025) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Set

namespace InformationTheory

/-! ### Private natural-base capacity helpers -/

section NaturalBaseHelpers

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma mix_toReal_apply {α : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α) (x : α) :
    (p.mix hab q x).toReal = (a : ℝ) * (p x).toReal + (b : ℝ) * (q x).toReal := by
  rw [PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

private def channelMutualInfoNat (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  Real.log 2 * channelMutualInfo p W

private lemma channelMutualInfoNat_def (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W = Real.log 2 * channelMutualInfo p W := rfl

private lemma channelMutualInfoNat_eq_sub (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      pmfShannonEntropyReal (channelOutputPMF p W) -
        ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x) := by
  rw [channelMutualInfoNat_def, channelMutualInfo_def, mul_div_cancel₀ _ log_two_pos.ne']

private lemma channelMutualInfoNat_eq_sum_discreteKLDiv (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      ∑ x : X, (p x).toReal *
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal) := by
  rw [channelMutualInfoNat_def, channelMutualInfo_eq_sum_discreteKLDiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, mul_comm (Real.log 2) (p x).toReal, mul_assoc,
    mul_div_cancel₀ _ log_two_pos.ne']

private lemma channelMutualInfoNat_nonneg (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ channelMutualInfoNat p W :=
  mul_nonneg log_two_pos.le (channelMutualInfo_nonneg p W)

private def infoCapacityNat (W : DiscreteChannel X Y) : ℝ :=
  Real.log 2 * infoCapacity W

private lemma infoCapacityNat_def (W : DiscreteChannel X Y) :
    infoCapacityNat W = Real.log 2 * infoCapacity W := rfl

private lemma channelMutualInfoNat_le_infoCapacityNat (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W ≤ infoCapacityNat W := by
  rw [channelMutualInfoNat_def, infoCapacityNat_def]
  exact mul_le_mul_of_nonneg_left (channelMutualInfo_le_infoCapacity p W) log_two_pos.le

private lemma infoCapacityNat_le_log_card_right [Nonempty X] (W : DiscreteChannel X Y) :
    infoCapacityNat W ≤ Real.log (Fintype.card Y) := by
  calc infoCapacityNat W
      = Real.log 2 * infoCapacity W := infoCapacityNat_def W
    _ ≤ Real.log 2 * Real.logb 2 (Fintype.card Y) :=
        mul_le_mul_of_nonneg_left (infoCapacity_le_logb_card_right W) log_two_pos.le
    _ = Real.log (Fintype.card Y) := by rw [Real.logb, mul_div_cancel₀ _ log_two_pos.ne']

private lemma mem_optimalInputSet_iff_nat {W : DiscreteChannel X Y} {p : PMF X} :
    p ∈ optimalInputSet W ↔ channelMutualInfoNat p W = infoCapacityNat W := by
  rw [mem_optimalInputSet_iff, channelMutualInfoNat_def, infoCapacityNat_def,
    mul_right_inj' log_two_pos.ne']

end NaturalBaseHelpers

/-! ### Output uniqueness and KKT optimality conditions -/

section KKTStationarity

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Uniqueness of the capacity-achieving output distribution**: any two input distributions
`p₁, p₂ ∈ optimalInputSet W` induce the exact same output distribution
`channelOutputPMF p₁ W = channelOutputPMF p₂ W`. -/
theorem channelOutputPMF_eq_of_mem_optimalInputSet {W : DiscreteChannel X Y} {p₁ p₂ : PMF X}
    (hp₁ : p₁ ∈ optimalInputSet W) (hp₂ : p₂ ∈ optimalInputSet W) :
    channelOutputPMF p₁ W = channelOutputPMF p₂ W := by
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  have hpos : (0 : ℝ≥0) < 2⁻¹ := by norm_num
  have hconc := add_mul_channelMutualInfo_le_mix hhalf p₁ p₂ W
  have hle := channelMutualInfo_le_infoCapacity (p₁.mix hhalf p₂) W
  rw [mem_optimalInputSet_iff] at hp₁ hp₂
  have hmi_eq : channelMutualInfo (p₁.mix hhalf p₂) W =
      ((2⁻¹ : ℝ≥0) : ℝ) * channelMutualInfo p₁ W +
        ((2⁻¹ : ℝ≥0) : ℝ) * channelMutualInfo p₂ W := by
    have h1 : ((2⁻¹ : ℝ≥0) : ℝ) * channelMutualInfo p₁ W +
        ((2⁻¹ : ℝ≥0) : ℝ) * channelMutualInfo p₂ W = infoCapacity W := by
      rw [hp₁, hp₂]
      simp only [NNReal.coe_inv, NNReal.coe_ofNat]
      ring
    linarith
  have hmi_nat : channelMutualInfoNat (p₁.mix hhalf p₂) W =
      ((2⁻¹ : ℝ≥0) : ℝ) * channelMutualInfoNat p₁ W +
        ((2⁻¹ : ℝ≥0) : ℝ) * channelMutualInfoNat p₂ W := by
    have h2 : ((2⁻¹ : ℝ≥0) : ℝ) * channelMutualInfoNat p₁ W +
        ((2⁻¹ : ℝ≥0) : ℝ) * channelMutualInfoNat p₂ W =
        Real.log 2 * (((2⁻¹ : ℝ≥0) : ℝ) * channelMutualInfo p₁ W +
          ((2⁻¹ : ℝ≥0) : ℝ) * channelMutualInfo p₂ W) := by
      simp only [channelMutualInfoNat_def]
      ring
    rw [channelMutualInfoNat_def, hmi_eq, h2]
  simp only [channelMutualInfoNat_eq_sub, channelOutputPMF_mix_left] at hmi_nat
  have hcond : (∑ x : X, ((p₁.mix hhalf p₂) x).toReal * pmfShannonEntropyReal (W x)) =
      ((2⁻¹ : ℝ≥0) : ℝ) * (∑ x : X, (p₁ x).toReal * pmfShannonEntropyReal (W x)) +
        ((2⁻¹ : ℝ≥0) : ℝ) * (∑ x : X, (p₂ x).toReal * pmfShannonEntropyReal (W x)) := by
    simp only [mix_toReal_apply hhalf, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hent_eq : ((2⁻¹ : ℝ≥0) : ℝ) * pmfShannonEntropyReal (channelOutputPMF p₁ W) +
      ((2⁻¹ : ℝ≥0) : ℝ) * pmfShannonEntropyReal (channelOutputPMF p₂ W) =
      pmfShannonEntropyReal ((channelOutputPMF p₁ W).mix hhalf (channelOutputPMF p₂ W)) := by
    linarith
  exact (add_mul_pmfShannonEntropyReal_eq_mix_iff hpos hpos hhalf _ _).1 hent_eq

private lemma pmfShannonEntropyReal_mix_sub_eq_discreteKLDiv {α : Type*} [Fintype α]
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (q₁ q₂ : PMF α) :
    pmfShannonEntropyReal (q₁.mix hab q₂) -
        ((a : ℝ) * pmfShannonEntropyReal q₁ + (b : ℝ) * pmfShannonEntropyReal q₂) =
      (a : ℝ) * discreteKLDiv (fun y ↦ (q₁ y).toReal)
        (fun y ↦ ((q₁.mix hab q₂) y).toReal) +
      (b : ℝ) * discreteKLDiv (fun y ↦ (q₂ y).toReal)
        (fun y ↦ ((q₁.mix hab q₂) y).toReal) := by
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
  simp only [pmfShannonEntropyReal_def, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mix_toReal_apply hab q₁ q₂ y]
  set u : ℝ := (q₁ y).toReal
  set v : ℝ := (q₂ y).toReal
  set w : ℝ := (a : ℝ) * u + (b : ℝ) * v
  have hu_nn : 0 ≤ u := ENNReal.toReal_nonneg
  have hv_nn : 0 ≤ v := ENNReal.toReal_nonneg
  have ha_pos : 0 < (a : ℝ) := ha
  have hb_pos : 0 < (b : ℝ) := hb
  rcases eq_or_lt_of_le (by positivity : 0 ≤ w) with hw0 | hw_pos
  · have hu0 : u = 0 := by nlinarith
    have hv0 : v = 0 := by nlinarith
    simp [← hw0, hu0, hv0]
  · have hlog_term : ∀ (c z : ℝ), c * (z * Real.log (z / w)) =
        -c * Real.negMulLog z - c * z * Real.log w := fun c z ↦ by
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      · rw [Real.negMulLog_def, Real.log_div hz hw_pos.ne']; ring
    rw [hlog_term (a : ℝ) u, hlog_term (b : ℝ) v, Real.negMulLog_def]
    dsimp only [w]; ring

private lemma discreteKLDiv_row_mix_le_infoCapacityNat {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp : p_star ∈ optimalInputSet W) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (x : X) :
    discreteKLDiv (fun y ↦ (W x y).toReal)
      (fun y ↦ (((channelOutputPMF p_star W).mix hab (W x)) y).toReal) ≤
      infoCapacityNat W := by
  set q_star := channelOutputPMF p_star W
  set m := q_star.mix hab (W x)
  set p_t := p_star.mix hab (PMF.pure x)
  have hm_eq : channelOutputPMF p_t W = m := by
    rw [channelOutputPMF_mix_left hab p_star (PMF.pure x) W, channelOutputPMF_pure]
  have hcond_mix : (∑ x' : X, (p_t x').toReal * pmfShannonEntropyReal (W x')) =
      (a : ℝ) * (∑ x' : X, (p_star x').toReal * pmfShannonEntropyReal (W x')) +
        (b : ℝ) * pmfShannonEntropyReal (W x) := by
    simp only [p_t, mix_toReal_apply hab]
    have hpure_sum : (∑ x' : X, ((PMF.pure x) x').toReal * pmfShannonEntropyReal (W x')) =
        pmfShannonEntropyReal (W x) := by
      classical
      rw [Finset.sum_eq_single x]
      · simp [PMF.pure_apply]
      · intro x' _ hx'; simp [PMF.pure_apply, hx']
      · intro hx; exact False.elim (hx (Finset.mem_univ x))
    calc ∑ x' : X, ((a : ℝ) * (p_star x').toReal + (b : ℝ) * ((PMF.pure x) x').toReal) *
            pmfShannonEntropyReal (W x')
        = ∑ x' : X, ((a : ℝ) * ((p_star x').toReal * pmfShannonEntropyReal (W x')) +
            (b : ℝ) * (((PMF.pure x) x').toReal * pmfShannonEntropyReal (W x'))) :=
          Finset.sum_congr rfl fun x' _ ↦ by ring
      _ = (a : ℝ) * (∑ x' : X, (p_star x').toReal * pmfShannonEntropyReal (W x')) +
            (b : ℝ) * (∑ x' : X, ((PMF.pure x) x').toReal * pmfShannonEntropyReal (W x')) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (a : ℝ) * (∑ x' : X, (p_star x').toReal * pmfShannonEntropyReal (W x')) +
            (b : ℝ) * pmfShannonEntropyReal (W x) := by
          rw [hpure_sum]
  have hmi_diff : channelMutualInfoNat p_t W - (a : ℝ) * channelMutualInfoNat p_star W =
      (a : ℝ) * discreteKLDiv (fun y ↦ (q_star y).toReal) (fun y ↦ (m y).toReal) +
        (b : ℝ) * discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (m y).toReal) := by
    rw [← pmfShannonEntropyReal_mix_sub_eq_discreteKLDiv ha hb hab q_star (W x)]
    rw [channelMutualInfoNat_eq_sub, channelMutualInfoNat_eq_sub, hm_eq, hcond_mix]
    ring
  have hkl_q_nn : 0 ≤ discreteKLDiv (fun y ↦ (q_star y).toReal) (fun y ↦ (m y).toReal) := by
    refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      q_star.sum_toReal_eq_one m.sum_toReal_eq_one fun y hy ↦ ?_
    have hm0 : m y = 0 := ((ENNReal.toReal_eq_zero_iff (m y)).1 hy).resolve_right (m.apply_ne_top y)
    have hq0 : q_star y = 0 := by
      by_contra hne
      have hpos : (0 : ℝ≥0∞) < (a : ℝ≥0∞) * q_star y :=
        ENNReal.mul_pos (ENNReal.coe_ne_zero.2 ha.ne') hne
      have hle : (a : ℝ≥0∞) * q_star y ≤ m y := by simp [m, PMF.mix_apply]
      exact (lt_of_lt_of_le hpos hle).ne' hm0
    simp [hq0]
  have hle_cap : channelMutualInfoNat p_t W ≤ infoCapacityNat W :=
    channelMutualInfoNat_le_infoCapacityNat p_t W
  have hp_cap : channelMutualInfoNat p_star W = infoCapacityNat W :=
    (mem_optimalInputSet_iff_nat).1 hp
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hb_pos : 0 < (b : ℝ) := hb
  have ha_nn : 0 ≤ (a : ℝ) := a.coe_nonneg
  have hmul_le : (b : ℝ) * discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (m y).toReal) ≤
      (b : ℝ) * infoCapacityNat W := by
    have h1 : (b : ℝ) * discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (m y).toReal) ≤
        channelMutualInfoNat p_t W - (a : ℝ) * channelMutualInfoNat p_star W := by
      linarith [mul_nonneg ha_nn hkl_q_nn]
    have h2 : channelMutualInfoNat p_t W - (a : ℝ) * channelMutualInfoNat p_star W ≤
        (b : ℝ) * infoCapacityNat W := by
      rw [hp_cap]
      have hsub : infoCapacityNat W - (a : ℝ) * infoCapacityNat W =
          (b : ℝ) * infoCapacityNat W := by
        have hb_eq : (b : ℝ) = 1 - (a : ℝ) := by linarith
        rw [hb_eq]; ring
      linarith
    exact h1.trans h2
  exact le_of_mul_le_mul_left hmul_le hb_pos

/-- If `p_star` achieves capacity on `W` and `W x y ≠ 0`, then the optimal output probability
`(channelOutputPMF p_star W y).toReal` is strictly positive. -/
theorem toReal_channelOutputPMF_pos_of_mem_optimalInputSet {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp : p_star ∈ optimalInputSet W) {x : X} {y : Y} (hW : W x y ≠ 0) :
    0 < (channelOutputPMF p_star W y).toReal := by
  classical
  by_contra hle
  have hq0 : (channelOutputPMF p_star W y).toReal = 0 :=
    le_antisymm (not_lt.1 hle) ENNReal.toReal_nonneg
  set w : ℝ := (W x y).toReal
  have hw_pos : 0 < w := ENNReal.toReal_pos hW ((W x).apply_ne_top y)
  set M : ℝ := infoCapacityNat W + ∑ y' ∈ Finset.univ.erase y, Real.negMulLog (W x y').toReal
  set b_real : ℝ := min (2⁻¹ : ℝ) (Real.exp (-(|M| + 1) / w))
  have hb_pos_r : 0 < b_real := lt_min (by norm_num) (Real.exp_pos _)
  have hb_lt_one : b_real < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set b : ℝ≥0 := ⟨b_real, hb_pos_r.le⟩
  set a : ℝ≥0 := 1 - b
  have ha_pos : 0 < a := tsub_pos_of_lt hb_lt_one
  have hb_pos : 0 < b := hb_pos_r
  have hab : a + b = 1 := tsub_add_cancel_of_le hb_lt_one.le
  have hkl := discreteKLDiv_row_mix_le_infoCapacityNat hp ha_pos hb_pos hab x
  set m := (channelOutputPMF p_star W).mix hab (W x)
  rw [discreteKLDiv_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ y)] at hkl
  have hy_term : (W x y).toReal * Real.log ((W x y).toReal / (m y).toReal) =
      -w * Real.log b_real := by
    have hmy : (m y).toReal = b_real * w := by
      rw [mix_toReal_apply hab, hq0, mul_zero, zero_add]
      rfl
    rw [hmy]
    change w * Real.log (w / (b_real * w)) = -w * Real.log b_real
    rw [show w / (b_real * w) = b_real⁻¹ by field_simp [hw_pos.ne', hb_pos_r.ne'], Real.log_inv]
    ring
  have hother_le : -∑ y' ∈ Finset.univ.erase y, Real.negMulLog (W x y').toReal ≤
      ∑ y' ∈ Finset.univ.erase y, (W x y').toReal * Real.log ((W x y').toReal / (m y').toReal) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun y' _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W x y')) with hw'0 | hw'_pos
    · simp [← hw'0]
    · have hm'_pos : 0 < (m y').toReal := by
        rw [mix_toReal_apply hab]
        have h1 : 0 ≤ (a : ℝ) * (channelOutputPMF p_star W y').toReal :=
          mul_nonneg a.coe_nonneg ENNReal.toReal_nonneg
        have h2 : 0 < (b : ℝ) * (W x y').toReal := mul_pos hb_pos_r hw'_pos
        linarith
      have hm'_le1 : (m y').toReal ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top (m.coe_le_one y')
      have hlog_le0 : Real.log (m y').toReal ≤ 0 := Real.log_nonpos hm'_pos.le hm'_le1
      rw [Real.log_div hw'_pos.ne' hm'_pos.ne']
      change -Real.negMulLog (W x y').toReal ≤
        (W x y').toReal * (Real.log (W x y').toReal - Real.log (m y').toReal)
      rw [Real.negMulLog]
      nlinarith
  have hlog_b_le : Real.log b_real ≤ -(|M| + 1) / w := by
    rw [Real.log_le_iff_le_exp hb_pos_r]
    exact min_le_right _ _
  have hcontra : |M| + 1 ≤ -w * Real.log b_real := by
    have hmul := mul_le_mul_of_nonpos_left hlog_b_le (neg_nonpos.mpr hw_pos.le)
    have hrhs : -w * (-(|M| + 1) / w) = |M| + 1 := by field_simp [hw_pos.ne']
    linarith
  linarith [le_abs_self M]

/-- **First KKT optimality inequality**: for any capacity-achieving input distribution `p_star`
and every input symbol `x : X`,
`discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p_star W y).toReal) ≤
  Real.log 2 * infoCapacity W`. -/
theorem discreteKLDiv_row_le_mul_infoCapacity {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp : p_star ∈ optimalInputSet W) (x : X) :
    discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p_star W y).toReal) ≤
      Real.log 2 * infoCapacity W := by
  change discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p_star W y).toReal) ≤
    infoCapacityNat W
  by_contra hlt
  push Not at hlt
  set q_star := channelOutputPMF p_star W
  set D := discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (q_star y).toReal)
  set δ : ℝ := D - infoCapacityNat W
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  set K : ℝ := ∑ y : Y, (W x y).toReal * ((W x y).toReal / (q_star y).toReal - 1)
  set t : ℝ := min (2⁻¹ : ℝ) (δ / (2 * (|K| + 1)))
  have hK_den_pos : 0 < 2 * (|K| + 1) := by positivity
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos hK_den_pos)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set b : ℝ≥0 := ⟨t, ht_pos.le⟩
  set a : ℝ≥0 := 1 - b
  have ha_pos : 0 < a := tsub_pos_of_lt ht_lt_one
  have hb_pos : 0 < b := ht_pos
  have hab : a + b = 1 := tsub_add_cancel_of_le ht_lt_one.le
  have hkl_mix := discreteKLDiv_row_mix_le_infoCapacityNat hp ha_pos hb_pos hab x
  set m := q_star.mix hab (W x)
  have hterm_ge : ∀ y : Y,
      (W x y).toReal * Real.log ((W x y).toReal / (q_star y).toReal) -
          t * ((W x y).toReal * ((W x y).toReal / (q_star y).toReal - 1)) ≤
        (W x y).toReal * Real.log ((W x y).toReal / (m y).toReal) := fun y ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W x y)) with hw0 | hw_pos
    · simp [← hw0]
    · have hWy_ne : W x y ≠ 0 := fun h ↦ by simp [h] at hw_pos
      have hq_pos : 0 < (q_star y).toReal :=
        toReal_channelOutputPMF_pos_of_mem_optimalInputSet hp hWy_ne
      have ha_r : (a : ℝ) = 1 - t := by
        rw [show (a : ℝ) = ((1 - b : ℝ≥0) : ℝ) from rfl, NNReal.coe_sub ht_lt_one.le]
        rfl
      have hm_eq : (m y).toReal =
          (q_star y).toReal * (1 + t * ((W x y).toReal / (q_star y).toReal - 1)) := by
        rw [mix_toReal_apply hab, ha_r]
        change (1 - t) * (q_star y).toReal + t * (W x y).toReal =
          (q_star y).toReal * (1 + t * ((W x y).toReal / (q_star y).toReal - 1))
        field_simp [hq_pos.ne']
        ring
      have hratio_pos : 0 < 1 + t * ((W x y).toReal / (q_star y).toReal - 1) := by
        have hm_pos : 0 < (m y).toReal := by
          rw [mix_toReal_apply hab]
          have h1 : 0 ≤ (a : ℝ) * (q_star y).toReal := mul_nonneg a.coe_nonneg hq_pos.le
          have h2 : 0 < (b : ℝ) * (W x y).toReal := mul_pos ht_pos hw_pos
          linarith
        rw [hm_eq] at hm_pos
        exact pos_of_mul_pos_right hm_pos hq_pos.le
      have hlog_sub := Real.log_le_sub_one_of_pos hratio_pos
      have hdiv_eq : (W x y).toReal / (m y).toReal =
          ((W x y).toReal / (q_star y).toReal) /
            (1 + t * ((W x y).toReal / (q_star y).toReal - 1)) := by
        rw [hm_eq]; field_simp [hq_pos.ne', hratio_pos.ne']
      rw [hdiv_eq, Real.log_div (div_pos hw_pos hq_pos).ne' hratio_pos.ne']
      have hmul_le :
          (W x y).toReal * Real.log (1 + t * ((W x y).toReal / (q_star y).toReal - 1)) ≤
            (W x y).toReal * (t * ((W x y).toReal / (q_star y).toReal - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hw_pos.le
      linarith
  have hsum_ge : D - t * K ≤
      discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (m y).toReal) := by
    dsimp only [D, K]
    rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun y _ ↦ hterm_ge y
  have htK_le : t * K ≤ δ / 2 := by
    have h1 : t * K ≤ t * (|K| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self K]) ht_pos.le
    have h2 : t * (|K| + 1) ≤ (δ / (2 * (|K| + 1))) * (|K| + 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have h3 : (δ / (2 * (|K| + 1))) * (|K| + 1) = δ / 2 := by
      field_simp [show (|K| + 1 : ℝ) ≠ 0 by positivity]
    linarith
  linarith

/-- **Second KKT optimality condition (complementary slackness)**: if `p_star` achieves capacity
on `W` and `p_star x ≠ 0`, then
`discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p_star W y).toReal) =
  Real.log 2 * infoCapacity W`. -/
theorem discreteKLDiv_row_eq_mul_infoCapacity_of_ne_zero {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp : p_star ∈ optimalInputSet W) {x : X} (hx : p_star x ≠ 0) :
    discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p_star W y).toReal) =
      Real.log 2 * infoCapacity W := by
  change discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p_star W y).toReal) =
    infoCapacityNat W
  have hsum_zero : ∑ x' : X, (p_star x').toReal *
      (infoCapacityNat W -
        discreteKLDiv (fun y ↦ (W x' y).toReal)
          (fun y ↦ (channelOutputPMF p_star W y).toReal)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p_star.sum_toReal_eq_one,
      one_mul, ← channelMutualInfoNat_eq_sum_discreteKLDiv, (mem_optimalInputSet_iff_nat).1 hp,
      sub_self]
  have hterm_nn : ∀ x' ∈ Finset.univ, 0 ≤ (p_star x').toReal *
      (infoCapacityNat W -
        discreteKLDiv (fun y ↦ (W x' y).toReal)
          (fun y ↦ (channelOutputPMF p_star W y).toReal)) := fun x' _ ↦
    mul_nonneg ENNReal.toReal_nonneg
      (sub_nonneg.mpr (discreteKLDiv_row_le_mul_infoCapacity hp x'))
  have hx_eq := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).1 hsum_zero x (Finset.mem_univ x)
  have hpx_pos : 0 < (p_star x).toReal := ENNReal.toReal_pos hx (p_star.apply_ne_top x)
  have hsub_zero := (mul_eq_zero.1 hx_eq).resolve_left hpx_pos.ne'
  exact (sub_eq_zero.1 hsub_zero).symm

end KKTStationarity

/-! ### Input-symbol KKT partition -/

section InputSymbolPartition

variable {X Y : Type*}

/-- Type-I input symbols: active inputs `x : X` with `p_star x ≠ 0`. -/
def channelTypeISet (_W : DiscreteChannel X Y) (p_star : PMF X) : Set X :=
  {x : X | p_star x ≠ 0}

/-- Definitional unfolding of `channelTypeISet`. -/
lemma channelTypeISet_def (W : DiscreteChannel X Y) (p_star : PMF X) :
    channelTypeISet W p_star = {x : X | p_star x ≠ 0} := by
  rfl

/-- Membership characterization for `channelTypeISet W p_star`. -/
@[simp, grind =]
theorem mem_channelTypeISet_iff {W : DiscreteChannel X Y} {p_star : PMF X} {x : X} :
    x ∈ channelTypeISet W p_star ↔ p_star x ≠ 0 := by
  exact Iff.rfl

/-- Type-II input symbols: inactive inputs `x : X` (`p_star x = 0`) that nonetheless attain
`discreteKLDiv (W(· | x) ‖ p_star W) = Real.log 2 * infoCapacity W`. -/
def channelTypeIISet [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (p_star : PMF X) :
    Set X :=
  {x : X | p_star x = 0 ∧
    discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p_star W y).toReal) =
      Real.log 2 * infoCapacity W}

/-- Definitional unfolding of `channelTypeIISet`. -/
lemma channelTypeIISet_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (p_star : PMF X) :
    channelTypeIISet W p_star =
      {x : X | p_star x = 0 ∧
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p_star W y).toReal) =
          Real.log 2 * infoCapacity W} := by
  rfl

/-- Membership characterization for `channelTypeIISet W p_star`. -/
@[simp, grind =]
theorem mem_channelTypeIISet_iff [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p_star : PMF X} {x : X} :
    x ∈ channelTypeIISet W p_star ↔
      p_star x = 0 ∧
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p_star W y).toReal) =
          Real.log 2 * infoCapacity W := by
  exact Iff.rfl

/-- Type-III input symbols: inactive inputs `x : X` (`p_star x = 0`) with strictly sub-capacity
row divergence `discreteKLDiv (W(· | x) ‖ p_star W) < Real.log 2 * infoCapacity W`. -/
def channelTypeIIISet [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (p_star : PMF X) :
    Set X :=
  {x : X | p_star x = 0 ∧
    discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p_star W y).toReal) <
      Real.log 2 * infoCapacity W}

/-- Definitional unfolding of `channelTypeIIISet`. -/
lemma channelTypeIIISet_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (p_star : PMF X) :
    channelTypeIIISet W p_star =
      {x : X | p_star x = 0 ∧
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p_star W y).toReal) <
          Real.log 2 * infoCapacity W} := by
  rfl

/-- Membership characterization for `channelTypeIIISet W p_star`. -/
@[simp, grind =]
theorem mem_channelTypeIIISet_iff [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p_star : PMF X} {x : X} :
    x ∈ channelTypeIIISet W p_star ↔
      p_star x = 0 ∧
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p_star W y).toReal) <
          Real.log 2 * infoCapacity W := by
  exact Iff.rfl

/-- `channelTypeISet W p_star` and `channelTypeIISet W p_star` are disjoint. -/
theorem disjoint_channelTypeISet_channelTypeIISet [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (p_star : PMF X) :
    Disjoint (channelTypeISet W p_star) (channelTypeIISet W p_star) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁ hx₂.1

/-- `channelTypeISet W p_star` and `channelTypeIIISet W p_star` are disjoint. -/
theorem disjoint_channelTypeISet_channelTypeIIISet [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (p_star : PMF X) :
    Disjoint (channelTypeISet W p_star) (channelTypeIIISet W p_star) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₃ ↦ hx₁ hx₃.1

/-- `channelTypeIISet W p_star` and `channelTypeIIISet W p_star` are disjoint. -/
theorem disjoint_channelTypeIISet_channelTypeIIISet [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (p_star : PMF X) :
    Disjoint (channelTypeIISet W p_star) (channelTypeIIISet W p_star) :=
  Set.disjoint_left.mpr fun _ hx₂ hx₃ ↦ hx₃.2.ne hx₂.2

/-- **Exhaustiveness of the KKT input-symbol partition**: for any capacity-achieving input
distribution `p_star ∈ optimalInputSet W`, every input symbol `x : X` belongs to
`channelTypeISet W p_star`, `channelTypeIISet W p_star`, or `channelTypeIIISet W p_star`. -/
theorem mem_channelTypeI_or_typeII_or_typeIII [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {p_star : PMF X} (hp : p_star ∈ optimalInputSet W) (x : X) :
    x ∈ channelTypeISet W p_star ∨
      x ∈ channelTypeIISet W p_star ∨
      x ∈ channelTypeIIISet W p_star := by
  by_cases hx : p_star x = 0
  · rcases lt_or_eq_of_le (discreteKLDiv_row_le_mul_infoCapacity hp x) with hlt | heq
    · exact Or.inr (Or.inr ⟨hx, hlt⟩)
    · exact Or.inr (Or.inl ⟨hx, heq⟩)
  · exact Or.inl hx

/-- Union identity
`channelTypeISet W p_star ∪ channelTypeIISet W p_star ∪ channelTypeIIISet W p_star = Set.univ`
at any capacity-achieving input distribution `p_star ∈ optimalInputSet W`. -/
theorem channelTypeISet_union_channelTypeIISet_union_channelTypeIIISet [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {p_star : PMF X} (hp : p_star ∈ optimalInputSet W) :
    channelTypeISet W p_star ∪ channelTypeIISet W p_star ∪ channelTypeIIISet W p_star =
      Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases mem_channelTypeI_or_typeII_or_typeIII hp x with h1 | h2 | h3
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr h3

end InputSymbolPartition

/-! ### Arimoto–Blahut operator, sequence, auxiliary capacity, and optimality gap -/

section ArimotoBlahutWeight

variable {X Y : Type*} [Fintype Y]

/-- Unnormalized Arimoto–Blahut update weight
`p(x) * exp(D_KL(W(· | x) ‖ p W))` at input symbol `x : X`. -/
def arimotoBlahutWeight (W : DiscreteChannel X Y) (p : PMF X) (x : X) : ℝ :=
  (p x).toReal *
    Real.exp (discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal))

/-- Definitional unfolding of `arimotoBlahutWeight`. -/
lemma arimotoBlahutWeight_def (W : DiscreteChannel X Y) (p : PMF X) (x : X) :
    arimotoBlahutWeight W p x =
      (p x).toReal *
        Real.exp
          (discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal)) := by
  rfl

/-- When `p x = 0`, the unnormalized Arimoto–Blahut weight `arimotoBlahutWeight W p x` vanishes. -/
@[simp, grind =]
theorem arimotoBlahutWeight_eq_zero_of_apply_eq_zero {W : DiscreteChannel X Y} {p : PMF X} {x : X}
    (hx : p x = 0) : arimotoBlahutWeight W p x = 0 := by
  simp [arimotoBlahutWeight_def, hx]

/-- Every unnormalized Arimoto–Blahut weight is nonnegative: `0 ≤ arimotoBlahutWeight W p x`. -/
theorem arimotoBlahutWeight_nonneg (W : DiscreteChannel X Y) (p : PMF X) (x : X) :
    0 ≤ arimotoBlahutWeight W p x := by
  rw [arimotoBlahutWeight_def]
  exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

/-- Positivity characterization for `arimotoBlahutWeight`:
`0 < arimotoBlahutWeight W p x ↔ p x ≠ 0`. -/
theorem arimotoBlahutWeight_pos_iff {W : DiscreteChannel X Y} {p : PMF X} {x : X} :
    0 < arimotoBlahutWeight W p x ↔ p x ≠ 0 := by
  rw [arimotoBlahutWeight_def, mul_pos_iff_of_pos_right (Real.exp_pos _)]
  exact ⟨fun h hp0 ↦ by simp [hp0] at h, fun hp ↦ ENNReal.toReal_pos hp (p.apply_ne_top x)⟩

end ArimotoBlahutWeight

section ArimotoBlahutOperator

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Lower bound `1 ≤ ∑ x : X, arimotoBlahutWeight W p x` from `exp(u) ≥ 1 + u` and nonnegativity of
mutual information. -/
theorem one_le_sum_arimotoBlahutWeight (W : DiscreteChannel X Y) (p : PMF X) :
    1 ≤ ∑ x : X, arimotoBlahutWeight W p x := by
  have hterm : ∀ x : X,
      (p x).toReal *
        (1 + discreteKLDiv (fun y ↦ (W x y).toReal)
          (fun y ↦ (channelOutputPMF p W y).toReal)) ≤
        arimotoBlahutWeight W p x := fun x ↦ by
    rw [arimotoBlahutWeight_def]
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (discreteKLDiv (fun y ↦ (W x y).toReal)
        (fun y ↦ (channelOutputPMF p W y).toReal))]) ENNReal.toReal_nonneg
  have hsum : (∑ x : X,
      (p x).toReal *
        (1 + discreteKLDiv (fun y ↦ (W x y).toReal)
          (fun y ↦ (channelOutputPMF p W y).toReal))) ≤
      ∑ x : X, arimotoBlahutWeight W p x :=
    Finset.sum_le_sum fun x _ ↦ hterm x
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib, p.sum_toReal_eq_one,
    ← channelMutualInfoNat_eq_sum_discreteKLDiv] at hsum
  linarith [channelMutualInfoNat_nonneg p W]

/-- The normalizing denominator `∑ x : X, arimotoBlahutWeight W p x` is strictly positive for
every input distribution `p : PMF X`. -/
theorem sum_arimotoBlahutWeight_pos (W : DiscreteChannel X Y) (p : PMF X) :
    0 < ∑ x : X, arimotoBlahutWeight W p x :=
  zero_lt_one.trans_le (one_le_sum_arimotoBlahutWeight W p)

/-- One step of the Arimoto–Blahut channel-capacity operator:
$T_W(p)(x) = \frac{p(x) \exp(D_{\mathrm{KL}}(W(\cdot \mid x) \Vert p W))}
{\sum_{x' \in X} p(x') \exp(D_{\mathrm{KL}}(W(\cdot \mid x') \Vert p W))}$. -/
def arimotoBlahutStep (W : DiscreteChannel X Y) (p : PMF X) : PMF X :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal
      (arimotoBlahutWeight W p x / ∑ x' : X, arimotoBlahutWeight W p x'))
    (by
      have hZ_pos := sum_arimotoBlahutWeight_pos W p
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
        div_nonneg (arimotoBlahutWeight_nonneg W p x) hZ_pos.le,
        ← Finset.sum_div, div_self hZ_pos.ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `arimotoBlahutStep`. -/
lemma arimotoBlahutStep_def (W : DiscreteChannel X Y) (p : PMF X) :
    arimotoBlahutStep W p =
      PMF.ofFintype
        (fun x ↦ ENNReal.ofReal
          (arimotoBlahutWeight W p x / ∑ x' : X, arimotoBlahutWeight W p x'))
        (by
          have hZ_pos := sum_arimotoBlahutWeight_pos W p
          rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
            div_nonneg (arimotoBlahutWeight_nonneg W p x) hZ_pos.le,
            ← Finset.sum_div, div_self hZ_pos.ne', ENNReal.ofReal_one]) := by
  rfl

/-- Pointwise `ENNReal` evaluation of `arimotoBlahutStep W p x`. -/
@[simp, grind =]
theorem arimotoBlahutStep_apply (W : DiscreteChannel X Y) (p : PMF X) (x : X) :
    arimotoBlahutStep W p x =
      ENNReal.ofReal
        (arimotoBlahutWeight W p x / ∑ x' : X, arimotoBlahutWeight W p x') := by
  rfl

/-- Pointwise real-valued evaluation of `(arimotoBlahutStep W p x).toReal`. -/
theorem toReal_arimotoBlahutStep_apply (W : DiscreteChannel X Y) (p : PMF X) (x : X) :
    (arimotoBlahutStep W p x).toReal =
      arimotoBlahutWeight W p x / ∑ x' : X, arimotoBlahutWeight W p x' := by
  rw [arimotoBlahutStep_apply, ENNReal.toReal_ofReal
    (div_nonneg (arimotoBlahutWeight_nonneg W p x) (sum_arimotoBlahutWeight_pos W p).le)]

/-- `arimotoBlahutStep W p` preserves the support of `p` pointwise:
`arimotoBlahutStep W p x ≠ 0 ↔ p x ≠ 0`. -/
theorem arimotoBlahutStep_ne_zero_iff (W : DiscreteChannel X Y) (p : PMF X) (x : X) :
    arimotoBlahutStep W p x ≠ 0 ↔ p x ≠ 0 := by
  rw [arimotoBlahutStep_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    div_pos_iff_of_pos_right (sum_arimotoBlahutWeight_pos W p), arimotoBlahutWeight_pos_iff]

/-- Support preservation under `arimotoBlahutStep W`:
`(arimotoBlahutStep W p).support = p.support`. -/
@[simp]
theorem support_arimotoBlahutStep (W : DiscreteChannel X Y) (p : PMF X) :
    (arimotoBlahutStep W p).support = p.support := by
  ext x
  simp only [PMF.mem_support_iff, arimotoBlahutStep_ne_zero_iff]

/-- Full-support preservation under `arimotoBlahutStep W`. -/
theorem support_arimotoBlahutStep_eq_univ (W : DiscreteChannel X Y) (p : PMF X)
    (hp : p.support = Set.univ) : (arimotoBlahutStep W p).support = Set.univ :=
  (support_arimotoBlahutStep W p).trans hp

/-- Arimoto–Blahut iterate sequence `p_t = (arimotoBlahutStep W)^[t] p₀`. -/
def arimotoBlahutSeq (W : DiscreteChannel X Y) (p₀ : PMF X) (t : ℕ) : PMF X :=
  (arimotoBlahutStep W)^[t] p₀

/-- Definitional unfolding of `arimotoBlahutSeq`. -/
lemma arimotoBlahutSeq_def (W : DiscreteChannel X Y) (p₀ : PMF X) (t : ℕ) :
    arimotoBlahutSeq W p₀ t = (arimotoBlahutStep W)^[t] p₀ := by
  rfl

/-- Zeroth iterate of `arimotoBlahutSeq` is the initial distribution `p₀`. -/
@[simp, grind =]
theorem arimotoBlahutSeq_zero (W : DiscreteChannel X Y) (p₀ : PMF X) :
    arimotoBlahutSeq W p₀ 0 = p₀ := by
  rfl

/-- Step recurrence `arimotoBlahutSeq W p₀ (t + 1) = arimotoBlahutStep W (arimotoBlahutSeq W p₀ t)`.
-/
@[simp, grind =]
theorem arimotoBlahutSeq_succ (W : DiscreteChannel X Y) (p₀ : PMF X) (t : ℕ) :
    arimotoBlahutSeq W p₀ (t + 1) = arimotoBlahutStep W (arimotoBlahutSeq W p₀ t) := by
  rw [arimotoBlahutSeq_def, Function.iterate_succ_apply', ← arimotoBlahutSeq_def]

/-- Support invariance along `arimotoBlahutSeq`:
`(arimotoBlahutSeq W p₀ t).support = p₀.support` for all `t : ℕ`. -/
@[simp]
theorem support_arimotoBlahutSeq (W : DiscreteChannel X Y) (p₀ : PMF X) (t : ℕ) :
    (arimotoBlahutSeq W p₀ t).support = p₀.support := by
  induction t with
  | zero => simp
  | succ t ih => rw [arimotoBlahutSeq_succ, support_arimotoBlahutStep, ih]

/-- Full-support invariance along `arimotoBlahutSeq`: if `p₀.support = Set.univ`, then
`(arimotoBlahutSeq W p₀ t).support = Set.univ` for every `t : ℕ`. -/
theorem support_arimotoBlahutSeq_eq_univ (W : DiscreteChannel X Y) (p₀ : PMF X)
    (hp₀ : p₀.support = Set.univ) (t : ℕ) :
    (arimotoBlahutSeq W p₀ t).support = Set.univ :=
  (support_arimotoBlahutSeq W p₀ t).trans hp₀

/-- Arimoto–Blahut auxiliary capacity functional
$J_W(p) = \log \sum_{x \in X} p(x) \exp(D_{\mathrm{KL}}(W(\cdot \mid x) \Vert p W))$. -/
def arimotoBlahutAuxCap (W : DiscreteChannel X Y) (p : PMF X) : ℝ :=
  Real.log (∑ x : X, arimotoBlahutWeight W p x)

/-- Definitional unfolding of `arimotoBlahutAuxCap`. -/
lemma arimotoBlahutAuxCap_def (W : DiscreteChannel X Y) (p : PMF X) :
    arimotoBlahutAuxCap W p = Real.log (∑ x : X, arimotoBlahutWeight W p x) := by
  rfl

/-- The Arimoto–Blahut auxiliary capacity functional is always nonnegative:
`0 ≤ arimotoBlahutAuxCap W p`. -/
theorem arimotoBlahutAuxCap_nonneg (W : DiscreteChannel X Y) (p : PMF X) :
    0 ≤ arimotoBlahutAuxCap W p :=
  Real.log_nonneg (one_le_sum_arimotoBlahutWeight W p)

/-- **Alternating-optimization identity for `arimotoBlahutAuxCap`**: whenever
`p.support = Set.univ`,
$$
  J_W(p) = H_{\mathbb{R}}(T_W(p)) +
    \sum_{x \in X} \sum_{y \in Y} T_W(p)(x)\, W(y \mid x)\,
      \log\!\left(\frac{p(x)\, W(y \mid x)}{(p W)(y)}\right).
$$ -/
theorem arimotoBlahutAuxCap_eq_add (W : DiscreteChannel X Y) (p : PMF X)
    (hp : p.support = Set.univ) :
    arimotoBlahutAuxCap W p =
      pmfShannonEntropyReal (arimotoBlahutStep W p) +
        ∑ x : X, ∑ y : Y,
          ((arimotoBlahutStep W p) x).toReal * (W x y).toReal *
            Real.log (((p x).toReal * (W x y).toReal) / (channelOutputPMF p W y).toReal) := by
  set Z : ℝ := ∑ x : X, arimotoBlahutWeight W p x
  have hZ_pos : 0 < Z := sum_arimotoBlahutWeight_pos W p
  set p' := arimotoBlahutStep W p
  have hp_pos : ∀ x : X, 0 < (p x).toReal := fun x ↦ by
    have hx : x ∈ p.support := hp ▸ Set.mem_univ x
    exact ENNReal.toReal_pos ((p.mem_support_iff x).1 hx) (p.apply_ne_top x)
  have hent : pmfShannonEntropyReal p' =
      Real.log Z -
        ∑ x : X, (p' x).toReal *
          (Real.log (p x).toReal +
            discreteKLDiv (fun y ↦ (W x y).toReal)
              (fun y ↦ (channelOutputPMF p W y).toReal)) := by
    rw [pmfShannonEntropyReal_def]
    have hterm : ∀ x : X, Real.negMulLog (p' x).toReal =
        (p' x).toReal * Real.log Z -
          (p' x).toReal *
            (Real.log (p x).toReal +
              discreteKLDiv (fun y ↦ (W x y).toReal)
                (fun y ↦ (channelOutputPMF p W y).toReal)) := fun x ↦ by
      rw [Real.negMulLog]
      have hp'x_eq : (p' x).toReal =
          ((p x).toReal * Real.exp (discreteKLDiv (fun y ↦ (W x y).toReal)
            (fun y ↦ (channelOutputPMF p W y).toReal))) / Z := by
        rw [toReal_arimotoBlahutStep_apply, arimotoBlahutWeight_def]
      have hlog_eq : Real.log (p' x).toReal =
          Real.log (p x).toReal +
            discreteKLDiv (fun y ↦ (W x y).toReal)
              (fun y ↦ (channelOutputPMF p W y).toReal) -
            Real.log Z := by
        rw [hp'x_eq, Real.log_div (mul_pos (hp_pos x) (Real.exp_pos _)).ne' hZ_pos.ne',
          Real.log_mul (hp_pos x).ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [hlog_eq]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, p'.sum_toReal_eq_one, one_mul]
  have hdouble : (∑ x : X, (p' x).toReal *
      (Real.log (p x).toReal +
        discreteKLDiv (fun y ↦ (W x y).toReal)
          (fun y ↦ (channelOutputPMF p W y).toReal))) =
      ∑ x : X, ∑ y : Y,
        (p' x).toReal * (W x y).toReal *
          Real.log (((p x).toReal * (W x y).toReal) / (channelOutputPMF p W y).toReal) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [discreteKLDiv_eq_sum]
    have hlog_p : Real.log (p x).toReal =
        ∑ y : Y, (W x y).toReal * Real.log (p x).toReal := by
      rw [← Finset.sum_mul, (W x).sum_toReal_eq_one, one_mul]
    rw [hlog_p, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W x y)) with hw0 | hw_pos
    · simp [← hw0]
    · have hq_pos : 0 < (channelOutputPMF p W y).toReal := by
        rw [toReal_channelOutputPMF_apply]
        exact lt_of_lt_of_le (mul_pos (hp_pos x) hw_pos)
          (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ x))
      have hlog_mul : Real.log (p x).toReal +
          Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal) =
          Real.log (((p x).toReal * (W x y).toReal) / (channelOutputPMF p W y).toReal) := by
        rw [← Real.log_mul (hp_pos x).ne' (div_pos hw_pos hq_pos).ne', mul_div_assoc']
      rw [← mul_add, hlog_mul, mul_assoc]
  rw [arimotoBlahutAuxCap_def]
  change Real.log Z = pmfShannonEntropyReal p' +
    ∑ x : X, ∑ y : Y,
      (p' x).toReal * (W x y).toReal *
        Real.log (((p x).toReal * (W x y).toReal) / (channelOutputPMF p W y).toReal)
  rw [hent, hdouble]
  ring

/-- At any capacity-achieving input distribution `p_star ∈ optimalInputSet W`, the unnormalized
Arimoto–Blahut weight sum equals `Real.exp (Real.log 2 * infoCapacity W)`. -/
theorem sum_arimotoBlahutWeight_eq_of_mem_optimalInputSet {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp : p_star ∈ optimalInputSet W) :
    ∑ x : X, arimotoBlahutWeight W p_star x = Real.exp (Real.log 2 * infoCapacity W) := by
  have hterm : ∀ x : X,
      arimotoBlahutWeight W p_star x =
        (p_star x).toReal * Real.exp (Real.log 2 * infoCapacity W) :=
    fun x ↦ by
      by_cases hx : p_star x = 0
      · simp [hx]
      · rw [arimotoBlahutWeight_def, discreteKLDiv_row_eq_mul_infoCapacity_of_ne_zero hp hx]
  simp_rw [hterm, ← Finset.sum_mul, p_star.sum_toReal_eq_one, one_mul]

/-- At any capacity-achieving input distribution `p_star ∈ optimalInputSet W`,
`arimotoBlahutAuxCap W p_star = Real.log 2 * infoCapacity W`. -/
theorem arimotoBlahutAuxCap_eq_of_mem_optimalInputSet {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp : p_star ∈ optimalInputSet W) :
    arimotoBlahutAuxCap W p_star = Real.log 2 * infoCapacity W := by
  rw [arimotoBlahutAuxCap_def, sum_arimotoBlahutWeight_eq_of_mem_optimalInputSet hp, Real.log_exp]

/-- **Fixed-point property of capacity-achieving distributions**: every
`p_star ∈ optimalInputSet W` is a fixed point of `arimotoBlahutStep W`. -/
theorem arimotoBlahutStep_eq_self_of_mem_optimalInputSet {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp : p_star ∈ optimalInputSet W) :
    arimotoBlahutStep W p_star = p_star := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' ((arimotoBlahutStep W p_star).apply_ne_top x)
    (p_star.apply_ne_top x)).1
  rw [toReal_arimotoBlahutStep_apply, sum_arimotoBlahutWeight_eq_of_mem_optimalInputSet hp]
  by_cases hx : p_star x = 0
  · simp [hx]
  · rw [arimotoBlahutWeight_def, discreteKLDiv_row_eq_mul_infoCapacity_of_ne_zero hp hx,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

/-- Arimoto–Blahut optimality gap `Real.log 2 * infoCapacity W - arimotoBlahutAuxCap W p`. -/
def arimotoBlahutGap (W : DiscreteChannel X Y) (p : PMF X) : ℝ :=
  Real.log 2 * infoCapacity W - arimotoBlahutAuxCap W p

/-- Definitional unfolding of `arimotoBlahutGap`. -/
lemma arimotoBlahutGap_def (W : DiscreteChannel X Y) (p : PMF X) :
    arimotoBlahutGap W p = Real.log 2 * infoCapacity W - arimotoBlahutAuxCap W p := by
  rfl

/-- The Arimoto–Blahut optimality gap vanishes at every capacity-achieving input distribution
`p_star ∈ optimalInputSet W`. -/
theorem arimotoBlahutGap_eq_zero_of_mem_optimalInputSet {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp : p_star ∈ optimalInputSet W) :
    arimotoBlahutGap W p_star = 0 := by
  rw [arimotoBlahutGap_def, arimotoBlahutAuxCap_eq_of_mem_optimalInputSet hp, sub_self]

/-- **First alternating-maximization identity**: for every input distribution `p : PMF X`,
$J_W(p) - (\log 2)\, I(p, W) = D_{\mathrm{KL}}(p \Vert T_W(p))$. -/
theorem arimotoBlahutAuxCap_sub_mul_channelMutualInfo (W : DiscreteChannel X Y) (p : PMF X) :
    arimotoBlahutAuxCap W p - Real.log 2 * channelMutualInfo p W =
      discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (arimotoBlahutStep W p x).toReal) := by
  change arimotoBlahutAuxCap W p - channelMutualInfoNat p W =
    discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (arimotoBlahutStep W p x).toReal)
  set Z : ℝ := ∑ x : X, arimotoBlahutWeight W p x
  have hZ_pos : 0 < Z := sum_arimotoBlahutWeight_pos W p
  rw [discreteKLDiv_eq_sum]
  have hterm : ∀ x : X,
      (p x).toReal * Real.log ((p x).toReal / (arimotoBlahutStep W p x).toReal) =
        (p x).toReal * Real.log Z -
          (p x).toReal *
            discreteKLDiv (fun y ↦ (W x y).toReal)
              (fun y ↦ (channelOutputPMF p W y).toReal) := fun x ↦ by
    by_cases hx : p x = 0
    · simp [hx]
    · have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
      set D_x : ℝ :=
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal)
      have hstep : (arimotoBlahutStep W p x).toReal = (p x).toReal * Real.exp D_x / Z := by
        rw [toReal_arimotoBlahutStep_apply, arimotoBlahutWeight_def]
      have hdiv : (p x).toReal / (arimotoBlahutStep W p x).toReal = Z / Real.exp D_x := by
        rw [hstep]
        field_simp [hpx_pos.ne', hZ_pos.ne', (Real.exp_pos D_x).ne']
      rw [hdiv, Real.log_div hZ_pos.ne' (Real.exp_pos D_x).ne', Real.log_exp]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul,
    ← channelMutualInfoNat_eq_sum_discreteKLDiv, arimotoBlahutAuxCap_def]
  rfl

/-- **Lower bound of the alternating-maximization sandwich**:
`Real.log 2 * channelMutualInfo p W ≤ arimotoBlahutAuxCap W p` for every `p : PMF X`. -/
theorem mul_channelMutualInfo_le_arimotoBlahutAuxCap (W : DiscreteChannel X Y) (p : PMF X) :
    Real.log 2 * channelMutualInfo p W ≤ arimotoBlahutAuxCap W p := by
  have hkl : 0 ≤
      discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (arimotoBlahutStep W p x).toReal) :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      p.sum_toReal_eq_one (arimotoBlahutStep W p).sum_toReal_eq_one fun x hx ↦ by
        have hstep0 : arimotoBlahutStep W p x = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 hx).resolve_right
            ((arimotoBlahutStep W p).apply_ne_top x)
        have hp0 : p x = 0 :=
          not_ne_iff.1 ((arimotoBlahutStep_ne_zero_iff W p x).not.1 (not_not.2 hstep0))
        simp [hp0]
  linarith [arimotoBlahutAuxCap_sub_mul_channelMutualInfo W p]

/-- **Second alternating-maximization identity**: for every `p : PMF X`,
$$
  (\log 2)\, I(T_W(p), W) - J_W(p) =
    \sum_{y \in Y} (T_W(p) W)(y)\,
      D_{\mathrm{KL}}\!\left(
        \frac{T_W(p)(\cdot)\, W(y \mid \cdot)}{(T_W(p) W)(y)} \;\Big\Vert\;
        \frac{p(\cdot)\, W(y \mid \cdot)}{(p W)(y)}
      \right).
$$ -/
theorem mul_channelMutualInfo_step_sub_arimotoBlahutAuxCap (W : DiscreteChannel X Y) (p : PMF X) :
    Real.log 2 * channelMutualInfo (arimotoBlahutStep W p) W - arimotoBlahutAuxCap W p =
      ∑ y : Y, (channelOutputPMF (arimotoBlahutStep W p) W y).toReal *
        discreteKLDiv
          (fun x ↦
            ((arimotoBlahutStep W p) x).toReal * (W x y).toReal /
              (channelOutputPMF (arimotoBlahutStep W p) W y).toReal)
          (fun x ↦
            (p x).toReal * (W x y).toReal / (channelOutputPMF p W y).toReal) := by
  set p' := arimotoBlahutStep W p
  set Z : ℝ := ∑ x : X, arimotoBlahutWeight W p x
  have hZ_pos : 0 < Z := sum_arimotoBlahutWeight_pos W p
  have hrow_diff : ∀ x : X,
      (p' x).toReal *
        (discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p' W y).toReal) -
          Real.log Z) =
        ∑ y : Y, (p' x).toReal * (W x y).toReal *
          Real.log
            ((((p' x).toReal * (W x y).toReal) / (channelOutputPMF p' W y).toReal) /
              (((p x).toReal * (W x y).toReal) / (channelOutputPMF p W y).toReal)) := by
    intro x
    by_cases hx' : p' x = 0
    · simp [hx']
    · have hx : p x ≠ 0 := (arimotoBlahutStep_ne_zero_iff W p x).1 hx'
      have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
      have hp'x_pos : 0 < (p' x).toReal := ENNReal.toReal_pos hx' (p'.apply_ne_top x)
      have hlog_Z : Real.log Z =
          (∑ y : Y, (W x y).toReal * Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal)) -
            Real.log ((p' x).toReal / (p x).toReal) := by
        have hstep : (p' x).toReal =
            ((p x).toReal * Real.exp (discreteKLDiv (fun y ↦ (W x y).toReal)
              (fun y ↦ (channelOutputPMF p W y).toReal))) / Z := by
          rw [toReal_arimotoBlahutStep_apply, arimotoBlahutWeight_def]
        have hdiv : (p' x).toReal / (p x).toReal =
            Real.exp (discreteKLDiv (fun y ↦ (W x y).toReal)
              (fun y ↦ (channelOutputPMF p W y).toReal)) / Z := by
          rw [hstep]
          field_simp [hpx_pos.ne', hZ_pos.ne']
        have hlog_step : Real.log ((p' x).toReal / (p x).toReal) =
            discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal) -
              Real.log Z := by
          rw [hdiv, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
        rw [discreteKLDiv_eq_sum] at hlog_step
        linarith
      rw [discreteKLDiv_eq_sum, hlog_Z]
      have hlog_mul : Real.log ((p' x).toReal / (p x).toReal) =
          ∑ y : Y, (W x y).toReal * Real.log ((p' x).toReal / (p x).toReal) := by
        rw [← Finset.sum_mul, (W x).sum_toReal_eq_one, one_mul]
      rw [hlog_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W x y)) with hw0 | hw_pos
      · simp [← hw0]
      · have hq_pos : 0 < (channelOutputPMF p W y).toReal := by
          rw [toReal_channelOutputPMF_apply]
          exact lt_of_lt_of_le (mul_pos hpx_pos hw_pos)
            (Finset.single_le_sum (f := fun x'' : X ↦ (p x'').toReal * (W x'' y).toReal)
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ x))
        have hq'_pos : 0 < (channelOutputPMF p' W y).toReal := by
          rw [toReal_channelOutputPMF_apply]
          exact lt_of_lt_of_le (mul_pos hp'x_pos hw_pos)
            (Finset.single_le_sum (f := fun x'' : X ↦ (p' x'').toReal * (W x'' y).toReal)
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ x))
        have hratio_eq :
            (((p' x).toReal * (W x y).toReal) / (channelOutputPMF p' W y).toReal) /
              (((p x).toReal * (W x y).toReal) / (channelOutputPMF p W y).toReal) =
            ((W x y).toReal / (channelOutputPMF p' W y).toReal) /
              (((W x y).toReal / (channelOutputPMF p W y).toReal) *
                ((p' x).toReal / (p x).toReal)⁻¹) := by
          field_simp [hpx_pos.ne', hp'x_pos.ne', hw_pos.ne', hq_pos.ne', hq'_pos.ne']
        have hlog_eq : Real.log ((W x y).toReal / (channelOutputPMF p' W y).toReal) -
            (Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal) -
              Real.log ((p' x).toReal / (p x).toReal)) =
            Real.log
              ((((p' x).toReal * (W x y).toReal) / (channelOutputPMF p' W y).toReal) /
                (((p x).toReal * (W x y).toReal) / (channelOutputPMF p W y).toReal)) := by
          rw [hratio_eq, Real.log_div (div_pos hw_pos hq'_pos).ne'
            (mul_pos (div_pos hw_pos hq_pos) (inv_pos.mpr (div_pos hp'x_pos hpx_pos))).ne',
            Real.log_mul (div_pos hw_pos hq_pos).ne' (inv_pos.mpr (div_pos hp'x_pos hpx_pos)).ne',
            Real.log_inv]
          ring
        rw [← mul_sub, ← mul_sub, hlog_eq, mul_assoc]
  have hlhs : channelMutualInfoNat p' W - arimotoBlahutAuxCap W p =
      ∑ x : X,
        (p' x).toReal *
          (discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p' W y).toReal) -
            Real.log Z) := by
    rw [channelMutualInfoNat_eq_sum_discreteKLDiv, arimotoBlahutAuxCap_def]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p'.sum_toReal_eq_one, one_mul]
    rfl
  change channelMutualInfoNat p' W - arimotoBlahutAuxCap W p = _
  rw [hlhs]
  simp_rw [hrow_diff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [discreteKLDiv_eq_sum, Finset.mul_sum]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF p' W y)) with hq'0 | hq'_pos
  · rw [← hq'0]
    simp only [zero_mul, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hprod0 : (p' x).toReal * (W x y).toReal = 0 := by
      have hle : (p' x).toReal * (W x y).toReal ≤ (channelOutputPMF p' W y).toReal := by
        rw [toReal_channelOutputPMF_apply]
        exact Finset.single_le_sum (f := fun x'' : X ↦ (p' x'').toReal * (W x'' y).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
      exact le_antisymm (hle.trans_eq hq'0.symm)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    simp [hprod0]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hq'_pos.ne']

/-- **Upper bound of the alternating-maximization sandwich**:
`arimotoBlahutAuxCap W p ≤ Real.log 2 * channelMutualInfo (arimotoBlahutStep W p) W` for every
`p : PMF X`. -/
theorem arimotoBlahutAuxCap_le_mul_channelMutualInfo_step (W : DiscreteChannel X Y) (p : PMF X) :
    arimotoBlahutAuxCap W p ≤ Real.log 2 * channelMutualInfo (arimotoBlahutStep W p) W := by
  set p' := arimotoBlahutStep W p
  have hsum_nn : 0 ≤ ∑ y : Y, (channelOutputPMF p' W y).toReal *
      discreteKLDiv
        (fun x ↦ (p' x).toReal * (W x y).toReal / (channelOutputPMF p' W y).toReal)
        (fun x ↦ (p x).toReal * (W x y).toReal / (channelOutputPMF p W y).toReal) := by
    refine Finset.sum_nonneg fun y _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF p' W y)) with hq'0 | hq'_pos
    · simp [← hq'0]
    · refine mul_nonneg hq'_pos.le ?_
      have hq_pos : 0 < (channelOutputPMF p W y).toReal := by
        by_contra hle
        have hq0 : (channelOutputPMF p W y).toReal = 0 :=
          le_antisymm (not_lt.1 hle) ENNReal.toReal_nonneg
        have hzero : (channelOutputPMF p' W y).toReal = 0 := by
          rw [toReal_channelOutputPMF_apply]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hle_x : (p x).toReal * (W x y).toReal ≤ (channelOutputPMF p W y).toReal := by
            rw [toReal_channelOutputPMF_apply]
            exact Finset.single_le_sum (f := fun x'' : X ↦ (p x'').toReal * (W x'' y).toReal)
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ x)
          have hpxw0 : (p x).toReal * (W x y).toReal = 0 :=
            le_antisymm (hle_x.trans_eq hq0)
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          rcases mul_eq_zero.1 hpxw0 with hpx0 | hwy0
          · have hp0 : p x = 0 :=
              ((ENNReal.toReal_eq_zero_iff (p x)).1 hpx0).resolve_right (p.apply_ne_top x)
            have hp'0 : p' x = 0 :=
              not_ne_iff.1 ((arimotoBlahutStep_ne_zero_iff W p x).not.mpr (not_not.2 hp0))
            simp [hp'0]
          · simp [hwy0]
        linarith
      refine discreteKLDiv_nonneg
        (fun x ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hq'_pos.le)
        (fun x ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hq_pos.le)
        ?_ ?_ fun x hx ↦ ?_
      · rw [← Finset.sum_div, ← toReal_channelOutputPMF_apply, div_self hq'_pos.ne']
      · rw [← Finset.sum_div, ← toReal_channelOutputPMF_apply, div_self hq_pos.ne']
      · rcases div_eq_zero_iff.1 hx with hnum | hden
        · rcases mul_eq_zero.1 hnum with hpx0 | hwy0
          · have hp0 : p x = 0 :=
              ((ENNReal.toReal_eq_zero_iff (p x)).1 hpx0).resolve_right (p.apply_ne_top x)
            have hp'0 : p' x = 0 :=
              not_ne_iff.1 ((arimotoBlahutStep_ne_zero_iff W p x).not.mpr (not_not.2 hp0))
            simp [hp'0]
          · simp [hwy0]
        · exact False.elim (hq_pos.ne' hden)
  linarith [mul_channelMutualInfo_step_sub_arimotoBlahutAuxCap W p]

/-- Nonnegativity of the Arimoto–Blahut optimality gap: `0 ≤ arimotoBlahutGap W p` for every
`p : PMF X`. -/
theorem arimotoBlahutGap_nonneg (W : DiscreteChannel X Y) (p : PMF X) :
    0 ≤ arimotoBlahutGap W p := by
  rw [arimotoBlahutGap_def, sub_nonneg]
  change arimotoBlahutAuxCap W p ≤ infoCapacityNat W
  exact (arimotoBlahutAuxCap_le_mul_channelMutualInfo_step W p).trans
    (channelMutualInfoNat_le_infoCapacityNat (arimotoBlahutStep W p) W)

/-- Mutual-information optimality gap after one Arimoto–Blahut step is bounded above by the
preceding auxiliary optimality gap:
`Real.log 2 * infoCapacity W - Real.log 2 * channelMutualInfo (arimotoBlahutStep W p) W ≤
  arimotoBlahutGap W p`. -/
theorem mul_infoCapacity_sub_mul_channelMutualInfo_step_le (W : DiscreteChannel X Y)
    (p : PMF X) :
    Real.log 2 * infoCapacity W - Real.log 2 * channelMutualInfo (arimotoBlahutStep W p) W ≤
      arimotoBlahutGap W p :=
  sub_le_sub_left (arimotoBlahutAuxCap_le_mul_channelMutualInfo_step W p)
    (Real.log 2 * infoCapacity W)

/-- Single-step monotone descent of the Arimoto–Blahut optimality gap:
`arimotoBlahutGap W (arimotoBlahutStep W p) ≤ arimotoBlahutGap W p`. -/
theorem arimotoBlahutGap_step_le (W : DiscreteChannel X Y) (p : PMF X) :
    arimotoBlahutGap W (arimotoBlahutStep W p) ≤ arimotoBlahutGap W p := by
  have h1 := sub_le_sub_left
    (mul_channelMutualInfo_le_arimotoBlahutAuxCap W (arimotoBlahutStep W p))
    (Real.log 2 * infoCapacity W)
  exact h1.trans (mul_infoCapacity_sub_mul_channelMutualInfo_step_le W p)

/-- Monotone descent of `arimotoBlahutGap` along any Arimoto–Blahut iterate sequence:
`Antitone (fun t ↦ arimotoBlahutGap W (arimotoBlahutSeq W p₀ t))`. -/
theorem arimotoBlahutGap_antitone (W : DiscreteChannel X Y) (p₀ : PMF X) :
    Antitone (fun t ↦ arimotoBlahutGap W (arimotoBlahutSeq W p₀ t)) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [arimotoBlahutSeq_succ]
    exact arimotoBlahutGap_step_le W (arimotoBlahutSeq W p₀ t)

/-- Monotone ascent of `channelMutualInfo` along any Arimoto–Blahut iterate sequence:
`Monotone (fun t ↦ channelMutualInfo (arimotoBlahutSeq W p₀ t) W)`. -/
theorem channelMutualInfo_arimotoBlahutSeq_monotone (W : DiscreteChannel X Y) (p₀ : PMF X) :
    Monotone (fun t ↦ channelMutualInfo (arimotoBlahutSeq W p₀ t) W) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [arimotoBlahutSeq_succ]
    refine le_of_mul_le_mul_left ?_ log_two_pos
    exact (mul_channelMutualInfo_le_arimotoBlahutAuxCap W _).trans
      (arimotoBlahutAuxCap_le_mul_channelMutualInfo_step W _)

/-- Monotone ascent of `arimotoBlahutAuxCap` along any Arimoto–Blahut iterate sequence:
`Monotone (fun t ↦ arimotoBlahutAuxCap W (arimotoBlahutSeq W p₀ t))`. -/
theorem arimotoBlahutAuxCap_arimotoBlahutSeq_monotone (W : DiscreteChannel X Y) (p₀ : PMF X) :
    Monotone (fun t ↦ arimotoBlahutAuxCap W (arimotoBlahutSeq W p₀ t)) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [arimotoBlahutSeq_succ]
    exact (arimotoBlahutAuxCap_le_mul_channelMutualInfo_step W _).trans
      (mul_channelMutualInfo_le_arimotoBlahutAuxCap W _)

omit [Fintype X] [Fintype Y] in
private lemma channelOutputPMF_ne_zero_of_support_eq_univ (W : DiscreteChannel X Y)
    {p : PMF X} (hp : p.support = Set.univ) (q : PMF X) {y : Y}
    (hy : channelOutputPMF q W y ≠ 0) : channelOutputPMF p W y ≠ 0 := by
  simp only [channelOutputPMF_def, PMF.bind_apply, ne_eq, tsum_eq_zero_iff, not_forall] at hy ⊢
  obtain ⟨x, hx⟩ := hy
  have hpx : p x ≠ 0 := (p.mem_support_iff x).1 (hp ▸ Set.mem_univ x)
  exact ⟨x, mul_ne_zero hpx (right_ne_zero_of_mul hx)⟩

private lemma sum_mul_discreteKLDiv_eq_channelMutualInfoNat_add (W : DiscreteChannel X Y)
    {p : PMF X} (hp : p.support = Set.univ) (q : PMF X) :
    (∑ x : X, (q x).toReal *
        discreteKLDiv (fun y ↦ (W x y).toReal)
          (fun y ↦ (channelOutputPMF p W y).toReal)) =
      channelMutualInfoNat q W +
        discreteKLDiv (fun y ↦ (channelOutputPMF q W y).toReal)
          (fun y ↦ (channelOutputPMF p W y).toReal) := by
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum]
  rw [channelMutualInfoNat_def, channelMutualInfo_eq_sum, Finset.mul_sum]
  have hterm2 : (∑ y : Y, (channelOutputPMF q W y).toReal *
      Real.log ((channelOutputPMF q W y).toReal / (channelOutputPMF p W y).toReal)) =
      ∑ x : X, ∑ y : Y, (q x).toReal * (W x y).toReal *
        Real.log ((channelOutputPMF q W y).toReal / (channelOutputPMF p W y).toReal) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, toReal_channelOutputPMF_apply]
  rw [hterm2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hqx : q x = 0
  · simp [hqx]
  by_cases hxy : W x y = 0
  · simp [hxy]
  have hqxy : channelOutputPMF q W y ≠ 0 := by
    rw [channelOutputPMF_apply_fintype]
    intro h0
    have hle : q x * W x y ≤ ∑ x' : X, q x' * W x' y :=
      Finset.single_le_sum (f := fun x' : X ↦ q x' * W x' y) (fun _ _ ↦ zero_le)
        (Finset.mem_univ x)
    have hmul : q x * W x y = 0 := le_antisymm (hle.trans_eq h0) zero_le
    rcases mul_eq_zero.mp hmul with h1 | h2 <;> [exact hqx h1; exact hxy h2]
  have hpxy : channelOutputPMF p W y ≠ 0 :=
    channelOutputPMF_ne_zero_of_support_eq_univ W hp q hqxy
  have hxy_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hxy ((W x).apply_ne_top y)
  have hqy_pos : 0 < (channelOutputPMF q W y).toReal :=
    ENNReal.toReal_pos hqxy ((channelOutputPMF q W).apply_ne_top y)
  have hpy_pos : 0 < (channelOutputPMF p W y).toReal :=
    ENNReal.toReal_pos hpxy ((channelOutputPMF p W).apply_ne_top y)
  have hlog : Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal) =
      Real.log ((W x y).toReal / (channelOutputPMF q W y).toReal) +
        Real.log ((channelOutputPMF q W y).toReal / (channelOutputPMF p W y).toReal) := by
    rw [← Real.log_mul (div_pos hxy_pos hqy_pos).ne' (div_pos hqy_pos hpy_pos).ne',
      div_mul_div_cancel₀ hqy_pos.ne']
  rw [Real.logb, hlog]
  field_simp [log_two_pos.ne']

/-- **Dual capacity upper bound**: on a nonempty finite input alphabet `X`, for any full-support
input distribution `p` (`p.support = Set.univ`),
`Real.log 2 * infoCapacity W ≤ ⨆ x : X, D_KL(W(· | x) ‖ p W)`. -/
theorem mul_infoCapacity_le_ciSup_discreteKLDiv [Nonempty X] (W : DiscreteChannel X Y)
    {p : PMF X} (hp : p.support = Set.univ) :
    Real.log 2 * infoCapacity W ≤
      ⨆ x : X, discreteKLDiv (fun y ↦ (W x y).toReal)
        (fun y ↦ (channelOutputPMF p W y).toReal) := by
  rw [infoCapacity_def, ← le_div_iff₀' log_two_pos]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  rw [le_div_iff₀' log_two_pos]
  have heq := sum_mul_discreteKLDiv_eq_channelMutualInfoNat_add W hp q
  have hnn : 0 ≤ discreteKLDiv (fun y ↦ (channelOutputPMF q W y).toReal)
      (fun y ↦ (channelOutputPMF p W y).toReal) := by
    refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (channelOutputPMF q W).sum_toReal_eq_one (channelOutputPMF p W).sum_toReal_eq_one
      fun y hpy ↦ ?_
    have hpy0 : channelOutputPMF p W y = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hpy).resolve_right ((channelOutputPMF p W).apply_ne_top y)
    have hqy0 : channelOutputPMF q W y = 0 := by
      by_contra hne
      exact (channelOutputPMF_ne_zero_of_support_eq_univ W hp q hne) hpy0
    simp [hqy0]
  have hmi_le : channelMutualInfoNat q W ≤
      ∑ x : X, (q x).toReal *
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal) := by
    linarith
  change channelMutualInfoNat q W ≤ _
  refine hmi_le.trans ?_
  calc ∑ x : X, (q x).toReal *
        discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal)
      ≤ ∑ x : X, (q x).toReal *
          ⨆ x' : X, discreteKLDiv (fun y ↦ (W x' y).toReal)
            (fun y ↦ (channelOutputPMF p W y).toReal) := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact le_ciSup (Finite.bddAbove_range fun x' : X ↦
          discreteKLDiv (fun y ↦ (W x' y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal)) x
    _ = ⨆ x' : X, discreteKLDiv (fun y ↦ (W x' y).toReal)
          (fun y ↦ (channelOutputPMF p W y).toReal) := by
        rw [← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]

/-- **Dual stopping-criterion error bound**: if `p` has full support (`p.support = Set.univ`) and
`(⨆ x : X, D_KL(W(· | x) ‖ p W)) - arimotoBlahutAuxCap W p ≤ ε`, then the updated distribution
`arimotoBlahutStep W p` satisfies
`Real.log 2 * infoCapacity W - Real.log 2 * channelMutualInfo (arimotoBlahutStep W p) W ≤ ε`. -/
theorem mul_infoCapacity_sub_mul_channelMutualInfo_step_le_of_ciSup_sub_le [Nonempty X]
    (W : DiscreteChannel X Y) {p : PMF X} (hp : p.support = Set.univ) {ε : ℝ}
    (hgap : (⨆ x : X, discreteKLDiv (fun y ↦ (W x y).toReal)
      (fun y ↦ (channelOutputPMF p W y).toReal)) - arimotoBlahutAuxCap W p ≤ ε) :
    Real.log 2 * infoCapacity W -
      Real.log 2 * channelMutualInfo (arimotoBlahutStep W p) W ≤ ε := by
  have hup := mul_infoCapacity_le_ciSup_discreteKLDiv W hp
  have hlo := arimotoBlahutAuxCap_le_mul_channelMutualInfo_step W p
  linarith

end ArimotoBlahutOperator

/-! ### Benchmark witnesses -/

section Witnesses

/-- On the binary symmetric channel `binarySymmetricChannel ε hε0 hε1`, `PMF.uniformFintype Bool`
is a fixed point of `arimotoBlahutStep`, satisfies `arimotoBlahutGap = 0`, and places every input
symbol in `channelTypeISet`. -/
example (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let W := binarySymmetricChannel ε hε0 hε1
    let u := PMF.uniformFintype Bool
    arimotoBlahutStep W u = u ∧
      (∀ t : ℕ, arimotoBlahutSeq W u t = u) ∧
      arimotoBlahutGap W u = 0 ∧
      channelTypeISet W u = Set.univ := by
  intro W u
  have hu_opt : u ∈ optimalInputSet W :=
    uniformFintype_mem_optimalInputSet_binarySymmetricChannel ε hε0 hε1
  have hstep : arimotoBlahutStep W u = u := arimotoBlahutStep_eq_self_of_mem_optimalInputSet hu_opt
  refine ⟨hstep, fun t ↦ ?_, arimotoBlahutGap_eq_zero_of_mem_optimalInputSet hu_opt, ?_⟩
  · induction t with
    | zero => simp
    | succ t ih => rw [arimotoBlahutSeq_succ, ih, hstep]
  · ext b
    simp [u]

/-- Non-vacuity of `channelTypeISet`, `channelTypeIISet`, and `channelTypeIIISet`: on `Option Bool`
with a noiseless copy on `some b` (`b : Bool`) and a completely noisy uniform row on `none`, the
balanced input supported on `some` achieves capacity `Real.log 2` with `some b ∈ channelTypeISet`
and `none ∈ channelTypeIIISet`; replacing the `none` row with a duplicate of `PMF.pure false` puts
`none ∈ channelTypeIISet`. -/
example :
    ∃ (W₂ W₃ : DiscreteChannel (Option Bool) Bool) (p_star : PMF (Option Bool)),
      p_star ∈ optimalInputSet W₂ ∧
      p_star ∈ optimalInputSet W₃ ∧
      (none : Option Bool) ∈ channelTypeIISet W₂ p_star ∧
      (none : Option Bool) ∈ channelTypeIIISet W₃ p_star := by
  let W₂ : DiscreteChannel (Option Bool) Bool := fun x ↦ match x with
    | none => PMF.pure false
    | some b => PMF.pure b
  let W₃ : DiscreteChannel (Option Bool) Bool := fun x ↦ match x with
    | none => PMF.uniformFintype Bool
    | some b => PMF.pure b
  let p_star : PMF (Option Bool) := (PMF.uniformFintype Bool).map some
  have hp_none : p_star none = 0 := by
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun b ↦ by simp]
  have hp_some : ∀ b : Bool, p_star (some b) = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    rw [PMF.map_apply, tsum_eq_single b]
    · simp [Fintype.card_bool]
    · intro b' hb'; simp [hb'.symm]
  have hout : ∀ (W : DiscreteChannel (Option Bool) Bool),
      (∀ b : Bool, W (some b) = PMF.pure b) →
      channelOutputPMF p_star W = PMF.uniformFintype Bool := fun W hW ↦ by
    ext y
    rw [channelOutputPMF_apply_fintype, Fintype.sum_option, hp_none, zero_mul, zero_add]
    simp_rw [hp_some, hW]
    cases y <;> simp [Fintype.card_bool]
  have hout₂ : channelOutputPMF p_star W₂ = PMF.uniformFintype Bool := hout W₂ fun _ ↦ rfl
  have hout₃ : channelOutputPMF p_star W₃ = PMF.uniformFintype Bool := hout W₃ fun _ ↦ rfl
  have hmi : ∀ (W : DiscreteChannel (Option Bool) Bool),
      (∀ b : Bool, W (some b) = PMF.pure b) →
      channelMutualInfoNat p_star W = Real.log 2 := fun W hW ↦ by
    rw [channelMutualInfoNat_eq_sub, hout W hW, Fintype.sum_option, hp_none]
    simp only [ENNReal.toReal_zero, zero_mul, zero_add]
    have hent_u : pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2 := by
      simpa [Fintype.card_bool] using
        (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl
    have hcond : (∑ b : Bool, (p_star (some b)).toReal * pmfShannonEntropyReal (W (some b))) =
        0 := Finset.sum_eq_zero fun b _ ↦ by simp [hW b]
    rw [hent_u, hcond, sub_zero]
  have hcap : ∀ (W : DiscreteChannel (Option Bool) Bool),
      channelMutualInfoNat p_star W = Real.log 2 →
      infoCapacityNat W = Real.log 2 ∧ p_star ∈ optimalInputSet W := fun W hW_mi ↦ by
    have hle : infoCapacityNat W ≤ Real.log 2 := by
      simpa [Fintype.card_bool] using infoCapacityNat_le_log_card_right W
    have hge : Real.log 2 ≤ infoCapacityNat W :=
      hW_mi ▸ channelMutualInfoNat_le_infoCapacityNat p_star W
    have hcap_eq : infoCapacityNat W = Real.log 2 := le_antisymm hle hge
    exact ⟨hcap_eq, (mem_optimalInputSet_iff_nat).2 (hW_mi.trans hcap_eq.symm)⟩
  obtain ⟨hcap₂, hopt₂⟩ := hcap W₂ (hmi W₂ fun _ ↦ rfl)
  obtain ⟨hcap₃, hopt₃⟩ := hcap W₃ (hmi W₃ fun _ ↦ rfl)
  rw [infoCapacityNat_def] at hcap₂ hcap₃
  refine ⟨W₂, W₃, p_star, hopt₂, hopt₃, ?_, ?_⟩
  · rw [mem_channelTypeIISet_iff, hout₂, hcap₂]
    refine ⟨hp_none, ?_⟩
    rw [discreteKLDiv_eq_sum]
    have hterm : ∀ y : Bool,
        (W₂ none y).toReal *
          Real.log ((W₂ none y).toReal / (PMF.uniformFintype Bool y).toReal) =
          if y = false then Real.log 2 else 0 := fun y ↦ by
      cases y <;> simp [W₂, PMF.pure_apply, Fintype.card_bool]
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
    simp
  · rw [mem_channelTypeIIISet_iff, hout₃, hcap₃]
    refine ⟨hp_none, ?_⟩
    have hkl0 : discreteKLDiv (fun y ↦ (W₃ none y).toReal)
        (fun y ↦ (PMF.uniformFintype Bool y).toReal) = 0 :=
      discreteKLDiv_self _
    rw [hkl0]
    exact log_two_pos

end Witnesses

end InformationTheory

end
