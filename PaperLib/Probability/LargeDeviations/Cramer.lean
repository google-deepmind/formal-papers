module

public import PaperLib.Probability.LargeDeviations.CramerRate

import PaperLib.Probability.LargeDeviations.Basic
import Mathlib.Probability.Moments.Tilted
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Non-Asymptotic Chernoff Bounds and Univariate Cramér's Large Deviation Theorem

Exact non-asymptotic half-line Chernoff bounds in logarithmic and exponential forms, closed-set
asymptotic upper bounds under $L^1$ integrability, unconditional open-set asymptotic lower bounds
for arbitrary independent identically distributed real random variables via bounded conditioning
and Esscher exponential tilting, and Cramér's full good-rate large deviation theorem.

## Main declarations

- `ProbabilityTheory.ereal_mul_log_prob_empiricalMean_ge_le`,
  `ProbabilityTheory.ereal_mul_log_prob_empiricalMean_le_le`,
  `ProbabilityTheory.prob_empiricalMean_ge_le_exp_cramerRatePos`,
  `ProbabilityTheory.prob_empiricalMean_le_le_exp_cramerRateNeg`,
  `ProbabilityTheory.prob_empiricalMean_ge_le_exp_cramerRate`,
  `ProbabilityTheory.prob_empiricalMean_le_le_exp_cramerRate`.
- `ProbabilityTheory.limsup_empiricalMean_isClosed_le`,
  `ProbabilityTheory.le_liminf_empiricalMean_isOpen`,
  `ProbabilityTheory.hasLDP_empiricalMean`,
  `ProbabilityTheory.hasLDP_empiricalMean_of_forall_integrable_exp`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Non-asymptotic Chernoff bounds and Cramér's large deviation theorem -/

section CramerLDP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Non-asymptotic right-tail Chernoff bound (logarithmic form)** for empirical averages. -/
theorem ereal_mul_log_prob_empiricalMean_ge_le [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) (a : ℝ) :
    (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P {ω | a ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω}) ≤
        -(cramerRatePos (X 0) P a : EReal) := by
  let E : Set Ω := {ω | a ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω}
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_inv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hn_pos
  by_cases hP0 : P E = 0
  · rw [show P {ω | a ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω} = 0 from hP0,
      ENNReal.log_zero, EReal.mul_bot_of_pos (by exact_mod_cast hn_inv_pos)]; exact bot_le
  have hP_top : P E ≠ ∞ := measure_ne_top P E
  have hPreal_pos : 0 < P.real E := ENNReal.toReal_pos hP0 hP_top
  let c : ℝ := ((n : ℝ) + 1)⁻¹ * log (P.real E)
  have hc_nonpos : c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_inv_pos.le (log_nonpos hPreal_pos.le
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)))
  have hsup : cramerRatePos (X 0) P a ≤ ENNReal.ofReal (-c) := by
    rw [cramerRatePos_def]; refine sSup_le ?_; rintro _ ⟨t, ⟨ht, ht0⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hmeas : ∀ k, AEMeasurable (X k) P := fun k ↦ (hident k).aemeasurable_fst
    have hint_k : ∀ k ∈ Finset.range (n + 1), Integrable (fun ω ↦ exp (t * X k ω)) P := fun k _ ↦
      ((hident k).symm.comp (measurable_const_mul t).exp).integrable_iff.mp ht
    have hsum_int : Integrable (fun ω ↦ exp (t * (∑ k ∈ Finset.range (n + 1), X k) ω)) P := by
      rw [← mgf_pos_iff, hindep.mgf_sum₀ hmeas]
      exact Finset.prod_pos fun k hk ↦ mgf_pos (hint_k k hk)
    have hcgf_sum : cgf (∑ k ∈ Finset.range (n + 1), X k) P t = ((n : ℝ) + 1) * cgf (X 0) P t := by
      have hid (k : ℕ) : cgf (X k) P t = cgf (X 0) P t := by
        rw [cgf, cgf, mgf_congr_of_identDistrib (X k) (X 0) (hident k) t]
      rw [hindep.cgf_sum₀ hmeas hint_k, Finset.sum_congr rfl fun k _ ↦ hid k,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    have hset : E = {ω | ((n : ℝ) + 1) * a ≤ (∑ k ∈ Finset.range (n + 1), X k) ω} := by
      ext ω; simp only [E, mem_ofPred_eq, Finset.sum_apply]
      rw [inv_mul_eq_div, le_div_iff₀' hn_pos]
    have hchern : P.real E ≤ exp (-(((n : ℝ) + 1) * (t * a - cgf (X 0) P t))) := by
      rw [hset]; refine (measure_ge_le_exp_cgf (((n : ℝ) + 1) * a) ht0 hsum_int).trans_eq ?_
      rw [hcgf_sum]; congr 1; ring
    have hmul :=
      mul_le_mul_of_nonneg_left ((log_le_log hPreal_pos hchern).trans_eq (log_exp _)) hn_inv_pos.le
    dsimp only [c]; linarith [show ((n : ℝ) + 1)⁻¹ * -(((n : ℝ) + 1) * (t * a - cgf (X 0) P t)) =
      -(t * a - cgf (X 0) P t) by field_simp [hn_pos.ne']]
  change (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P E) ≤ -(cramerRatePos (X 0) P a : EReal)
  rw [ENNReal.log_pos_real hP0 hP_top, ← EReal.coe_mul]
  lift cramerRatePos (X 0) P a to ℝ≥0 using ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup with r
  have hr_le : (r : ℝ) ≤ -c := (ENNReal.ofReal_le_ofReal_iff (neg_nonneg.mpr hc_nonpos)).mp
    (by simpa [ENNReal.ofReal_coe_nnreal] using hsup)
  change _ ≤ -((r : ℝ) : EReal); rw [← EReal.coe_neg]
  exact EReal.coe_le_coe_iff.mpr (by dsimp [c, Measure.real] at hr_le; linarith)

/-- **Non-asymptotic left-tail Chernoff bound (logarithmic form)** for empirical averages. -/
theorem ereal_mul_log_prob_empiricalMean_le_le [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) (a : ℝ) :
    (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤ a}) ≤
        -(cramerRateNeg (X 0) P a : EReal) := by
  have hge := ereal_mul_log_prob_empiricalMean_ge_le
    (hindep.comp (fun _ ↦ (- ·)) (fun _ ↦ measurable_neg))
    (fun k ↦ (hident k).comp measurable_neg) n (-a)
  change _ ≤ -(cramerRatePos (-X 0) P (-a) : EReal) at hge
  rw [cramerRatePos_neg, neg_neg] at hge
  convert hge using 4; ext ω
  simp only [Function.comp_apply, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff, mem_ofPred_eq]

private lemma prob_le_exp_of_ereal_inv_mul_log_le {E : Set Ω} {n : ℕ} {r : ℝ≥0∞}
    (h : (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P E) ≤ -(r : EReal)) :
    P E ≤ EReal.exp (-(((n + 1 : ℝ) : EReal) * (r : EReal))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← ENNReal.exp_log (P E)]; refine EReal.exp_monotone ?_
  have hmul := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hn_pos.le)
  have hleft : ((n + 1 : ℝ) : EReal) * ((((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P E)) =
      ENNReal.log (P E) := by
    cases ENNReal.log (P E) with
    | bot => rw [EReal.mul_bot_of_pos (by exact_mod_cast inv_pos.mpr hn_pos),
        EReal.mul_bot_of_pos (by exact_mod_cast hn_pos)]
    | top => rw [EReal.mul_top_of_pos (by exact_mod_cast inv_pos.mpr hn_pos),
        EReal.mul_top_of_pos (by exact_mod_cast hn_pos)]
    | coe v => norm_cast; field_simp [hn_pos.ne']
  rwa [hleft, mul_neg] at hmul

/-- **Non-asymptotic right-tail Chernoff bound (exponential form)** for empirical averages. -/
theorem prob_empiricalMean_ge_le_exp_cramerRatePos [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) (a : ℝ) :
    P {ω | a ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω} ≤
      EReal.exp (-(((n + 1 : ℝ) : EReal) * (cramerRatePos (X 0) P a : EReal))) :=
  prob_le_exp_of_ereal_inv_mul_log_le (ereal_mul_log_prob_empiricalMean_ge_le hindep hident n a)

/-- **Non-asymptotic left-tail Chernoff bound (exponential form)** for empirical averages. -/
theorem prob_empiricalMean_le_le_exp_cramerRateNeg [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) (a : ℝ) :
    P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤ a} ≤
      EReal.exp (-(((n + 1 : ℝ) : EReal) * (cramerRateNeg (X 0) P a : EReal))) :=
  prob_le_exp_of_ereal_inv_mul_log_le (ereal_mul_log_prob_empiricalMean_le_le hindep hident n a)

/-- Above `P[X 0]`, the right-tail probability is at most `EReal.exp (-(n + 1) * I(a))`. -/
theorem prob_empiricalMean_ge_le_exp_cramerRate [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0 : Integrable (X 0) P) (n : ℕ) {a : ℝ} (ha : P[X 0] ≤ a) :
    P {ω | a ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω} ≤
      EReal.exp (-(((n + 1 : ℝ) : EReal) * (cramerRate (X 0) P a : EReal))) := by
  rw [cramerRate_eq_cramerRatePos_of_ge hX0 ha]
  exact prob_empiricalMean_ge_le_exp_cramerRatePos hindep hident n a

/-- Below `P[X 0]`, the left-tail probability is at most `EReal.exp (-(n + 1) * I(a))`. -/
theorem prob_empiricalMean_le_le_exp_cramerRate [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0 : Integrable (X 0) P) (n : ℕ) {a : ℝ} (ha : a ≤ P[X 0]) :
    P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤ a} ≤
      EReal.exp (-(((n + 1 : ℝ) : EReal) * (cramerRate (X 0) P a : EReal))) := by
  rw [cramerRate_eq_cramerRateNeg_of_le hX0 ha]
  exact prob_empiricalMean_le_le_exp_cramerRateNeg hindep hident n a

/-- **Cramér's closed-set upper bound** under `Integrable (X 0) P`. -/
theorem limsup_empiricalMean_isClosed_le [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0 : Integrable (X 0) P) {F : Set ℝ} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log ((P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω)) F))
        atTop ≤ -((sInf (cramerRate (X 0) P '' F) : ℝ≥0∞) : EReal) := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω
  have hmap_apply (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) : (P.map (S n)) A = P (S n ⁻¹' A) :=
    Measure.map_apply_of_aemeasurable
      ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hident k).aemeasurable_fst).const_mul _) hA
  have hn_nn (n : ℕ) : (0 : EReal) ≤ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (inv_nonneg.mpr (by positivity))
  have hbot_empty (B : ℕ → Set Ω) (hB : ∀ n, P (B n) = 0) :
      limsup (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (B n))) atTop = ⊥ := by
    have heq (n : ℕ) : (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (B n)) = ⊥ := by
      rw [hB n, ENNReal.log_zero]
      exact EReal.mul_bot_of_pos (by exact_mod_cast inv_pos.mpr (by positivity : (0 : ℝ) < n + 1))
    simp_rw [heq, limsup_const_bot]
  by_cases hF_empty : F = ∅
  · subst hF_empty; simp_rw [measure_empty, ENNReal.log_zero]
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    rw [EReal.mul_bot_of_pos (by exact_mod_cast inv_pos.mpr (by positivity : (0 : ℝ) < n + 1))]
    exact bot_le
  let m : ℝ := P[X 0]
  by_cases hmF : m ∈ F
  · have hinf0 : sInf (cramerRate (X 0) P '' F) = 0 := le_antisymm
      ((sInf_le (mem_image_of_mem _ hmF)).trans (cramerRate_integral_eq_zero hX0).le) bot_le
    rw [hinf0, EReal.coe_ennreal_zero, neg_zero]
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    exact mul_nonpos_of_nonneg_of_nonpos (hn_nn n)
      (ENNReal.log_le_zero_iff.mpr (hmap_apply n hF.measurableSet ▸ prob_le_one))
  let Fneg : Set ℝ := F ∩ Iio m; let Fpos : Set ℝ := F ∩ Ioi m
  have hF_union : F = Fneg ∪ Fpos := by
    ext x; simp only [Fneg, Fpos, mem_union, mem_inter_iff, mem_Iio, mem_Ioi]
    exact ⟨fun hx ↦ (lt_trichotomy x m).elim (fun h ↦ Or.inl ⟨hx, h⟩)
      (·.elim (fun h ↦ (hmF (h ▸ hx)).elim) fun h ↦ Or.inr ⟨hx, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hbound_pos :
      limsup (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (S n ⁻¹' Fpos))) atTop ≤
        -((sInf (cramerRate (X 0) P '' Fpos) : ℝ≥0∞) : EReal) := by
    by_cases hpos_ne : Fpos.Nonempty
    · let apos : ℝ := sInf Fpos; have hb_pos : BddBelow Fpos := ⟨m, fun _ hx ↦ hx.2.le⟩
      have hapos_ge_m : m ≤ apos := le_csInf hpos_ne fun _ hx ↦ hx.2.le
      have hapos_mem_F : apos ∈ F :=
        hF.closure_eq ▸ closure_mono inter_subset_left (csInf_mem_closure hpos_ne hb_pos)
      have hinf_eq : sInf (cramerRate (X 0) P '' Fpos) = cramerRate (X 0) P apos := by
        refine le_antisymm (sInf_le ⟨apos, ⟨hapos_mem_F, lt_of_le_of_ne hapos_ge_m fun h_eq ↦
          hmF (h_eq ▸ hapos_mem_F)⟩, rfl⟩) (le_sInf ?_)
        rintro _ ⟨x, hx, rfl⟩
        exact monotoneOn_cramerRate_Ici hX0 hapos_ge_m hx.2.le (csInf_le hb_pos hx)
      rw [hinf_eq, cramerRate_eq_cramerRatePos_of_ge hX0 hapos_ge_m]
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
      have hsub : S n ⁻¹' Fpos ⊆ {ω | apos ≤ S n ω} := fun _ hω ↦ csInf_le hb_pos hω
      exact (mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub)) (hn_nn n)).trans
        (ereal_mul_log_prob_empiricalMean_ge_le hindep hident n apos)
    · rw [not_nonempty_iff_eq_empty.mp hpos_ne, hbot_empty _ (fun _ ↦ by simp)]; exact bot_le
  have hbound_neg :
      limsup (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (S n ⁻¹' Fneg))) atTop ≤
        -((sInf (cramerRate (X 0) P '' Fneg) : ℝ≥0∞) : EReal) := by
    by_cases hneg_ne : Fneg.Nonempty
    · let aneg : ℝ := sSup Fneg; have hb_neg : BddAbove Fneg := ⟨m, fun _ hx ↦ hx.2.le⟩
      have haneg_le_m : aneg ≤ m := csSup_le hneg_ne fun _ hx ↦ hx.2.le
      have haneg_mem_F : aneg ∈ F :=
        hF.closure_eq ▸ closure_mono inter_subset_left (csSup_mem_closure hneg_ne hb_neg)
      have hinf_eq : sInf (cramerRate (X 0) P '' Fneg) = cramerRate (X 0) P aneg := by
        refine le_antisymm (sInf_le ⟨aneg, ⟨haneg_mem_F, lt_of_le_of_ne haneg_le_m fun h_eq ↦
          hmF (h_eq ▸ haneg_mem_F)⟩, rfl⟩) (le_sInf ?_)
        rintro _ ⟨x, hx, rfl⟩
        exact antitoneOn_cramerRate_Iic hX0 hx.2.le haneg_le_m (le_csSup hb_neg hx)
      rw [hinf_eq, cramerRate_eq_cramerRateNeg_of_le hX0 haneg_le_m]
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
      have hsub : S n ⁻¹' Fneg ⊆ {ω | S n ω ≤ aneg} := fun _ hω ↦ le_csSup hb_neg hω
      exact (mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub)) (hn_nn n)).trans
        (ereal_mul_log_prob_empiricalMean_le_le hindep hident n aneg)
    · rw [not_nonempty_iff_eq_empty.mp hneg_ne, hbot_empty _ (fun _ ↦ by simp)]; exact bot_le
  calc limsup (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log ((P.map (S n)) F)) atTop
    _ ≤ limsup (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P (S n ⁻¹' Fneg) + P (S n ⁻¹' Fpos))) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n ↦ by
          rw [hmap_apply n hF.measurableSet, hF_union, preimage_union]
          exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_union_le _ _)) (hn_nn n))
    _ ≤ max (-(sInf (cramerRate (X 0) P '' Fneg) : ℝ≥0∞) : EReal)
          (-(sInf (cramerRate (X 0) P '' Fpos) : ℝ≥0∞) : EReal) := by
        have hadd := limsup_mul_log_add
          (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
          (fun n ↦ P (S n ⁻¹' Fneg)) (fun n ↦ P (S n ⁻¹' Fpos))
        simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at hadd
        exact hadd.le.trans (max_le_max hbound_neg hbound_pos)
    _ = -((sInf (cramerRate (X 0) P '' F) : ℝ≥0∞) : EReal) := by
        conv_rhs => rw [hF_union]
        rw [image_union, sInf_union]
        rcases le_total (sInf (cramerRate (X 0) P '' Fneg))
          (sInf (cramerRate (X 0) P '' Fpos)) with h | h
        · rw [inf_eq_left.mpr h, max_eq_left
            (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h))]
        · rw [inf_eq_right.mpr h, max_eq_right
            (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h))]

private lemma pi_ball_lower_of_tilted {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hsupp : μ (Icc (-M) M) = 1) {t x₀ η : ℝ} (hη : 0 < η)
    (hmean : deriv (cgf id μ) t = x₀) (n : ℕ) :
    ENNReal.ofReal (exp (-((n + 1 : ℝ) * (t * x₀ - cgf id μ t + |t| * η))) *
      (1 - M ^ 2 / ((n + 1 : ℝ) * η ^ 2))) ≤
      Measure.pi (fun _ : Fin (n + 1) ↦ μ)
        {y : Fin (n + 1) → ℝ | |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < η} := by
  have hae_Icc : ∀ᵐ u ∂μ, u ∈ Icc (-M) M :=
    ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr hsupp)
  have hint_all : ∀ s : ℝ, s ∈ integrableExpSet id μ := fun s ↦
    integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable hae_Icc
  have ht_int : t ∈ interior (integrableExpSet id μ) := by simp [eq_univ_of_forall hint_all]
  let f : ℝ → ℝ := fun u ↦ t * u; let ν : Measure ℝ := μ.tilted f
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (hint_all t)
  have hμ_wd : μ = ν.withDensity (fun u ↦ ENNReal.ofReal (exp (-(t * u - cgf id μ t)))) := by
    ext A hA; have hμ_eq : μ A = (ν.tilted (-f)) A := by rw [tilted_neg_same (f := f) (hint_all t)]
    rw [hμ_eq, tilted_apply' _ _ hA, withDensity_apply _ hA]
    refine setLIntegral_congr_fun hA fun u _ ↦ ?_
    rw [show ∫ v, exp ((-f) v) ∂ν = (mgf id μ t)⁻¹ by rw [integral_exp_tilted]; simp [f, mgf],
      div_inv_eq_mul, ← exp_cgf (X := id) (hint_all t), ← exp_add]
    congr 2; dsimp [f]; ring
  have hpi_wd : Measure.pi (fun _ : Fin (n + 1) ↦ μ) =
      (Measure.pi (fun _ : Fin (n + 1) ↦ ν)).withDensity
        (fun y ↦ ∏ i : Fin (n + 1), ENNReal.ofReal (exp (-(t * y i - cgf id μ t)))) := by
    have : SigmaFinite (ν.withDensity fun u ↦ ENNReal.ofReal (exp (-(t * u - cgf id μ t)))) := by
      rw [← hμ_wd]; infer_instance
    conv_lhs => rw [hμ_wd]
    exact TauCeti.pi_withDensity (fun _ : Fin (n + 1) ↦ ν)
      (fun _ ↦ ((measurable_const_mul t).sub_const _).neg.exp.ennreal_ofReal)
  let B : Set (Fin (n + 1) → ℝ) := {y | |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < η}
  have hB_meas : MeasurableSet B := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdens_ge : ∀ y ∈ B,
      ENNReal.ofReal (exp (-((n + 1 : ℝ) * (t * x₀ - cgf id μ t + |t| * η)))) ≤
        ∏ i : Fin (n + 1), ENNReal.ofReal (exp (-(t * y i - cgf id μ t))) := fun y hy ↦ by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le, ← exp_sum]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    have hs : (∑ i : Fin (n + 1), -(t * y i - cgf id μ t)) =
        -((n + 1 : ℝ) * (t * (((n + 1 : ℝ))⁻¹ * ∑ i, y i) - cgf id μ t)) := by
      rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp [hn_pos.ne']
    rw [hs, neg_le_neg_iff]; refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
    linarith [(by ring_nf : t * (((n + 1 : ℝ))⁻¹ * ∑ i, y i) - t * x₀ =
        t * (((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀)).trans_le
      ((le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left hy.le (abs_nonneg t))))]
  let Q := Measure.pi (fun _ : Fin (n + 1) ↦ ν)
  have hmean_ν : ν[id] = x₀ := (integral_tilted_mul_self ht_int).trans hmean
  let Ysum : (Fin (n + 1) → ℝ) → ℝ := ∑ i : Fin (n + 1), fun y ↦ y i
  have hmem_coord : ∀ i : Fin (n + 1), MemLp (fun y : Fin (n + 1) → ℝ ↦ y i) 2 Q := fun i ↦
    (memLp_tilted_mul (X := id) ht_int 2).comp_measurePreserving (measurePreserving_eval _ i)
  have hmean_sum : Q[Ysum] = (n + 1 : ℝ) * x₀ := by
    rw [show Ysum = fun y ↦ ∑ i : Fin (n + 1), y i by ext; simp [Ysum],
      integral_finsetSum _ fun i _ ↦ (hmem_coord i).integrable one_le_two]
    have hc : ∀ i : Fin (n + 1), Q[fun y : Fin (n + 1) → ℝ ↦ y i] = x₀ := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin (n + 1) ↦ ν) i
      have hi := integral_map (μ := Q) hmp.measurable.aemeasurable
        (f := id) measurable_id.aestronglyMeasurable
      rwa [hmp.map_eq, hmean_ν, eq_comm] at hi
    simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have hvar_sum : Var[Ysum; Q] ≤ (n + 1 : ℝ) * M ^ 2 := by
    have hv := variance_sum_pi (μ := fun _ : Fin (n + 1) ↦ ν) (X := fun _ ↦ id)
      (fun _ ↦ memLp_tilted_mul (X := id) ht_int 2)
    dsimp only [Ysum, id_eq] at hv ⊢
    rw [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
    exact mul_le_mul_of_nonneg_left
      ((variance_le_sq_of_bounded ((tilted_absolutelyContinuous μ _).ae_le hae_Icc)
        measurable_id.aemeasurable).trans_eq (by ring)) hn_pos.le
  have hB_compl : Bᶜ = {y : Fin (n + 1) → ℝ | ((n : ℝ) + 1) * η ≤ |Ysum y - Q[Ysum]|} := by
    ext y; rw [hmean_sum]
    simp only [B, mem_compl_iff, mem_ofPred_eq, not_lt, Ysum, Finset.sum_apply]
    rw [show ((n : ℝ) + 1)⁻¹ * (∑ i, y i) - x₀ =
        (((n : ℝ) + 1))⁻¹ * ((∑ i, y i) - ((n : ℝ) + 1) * x₀) by field_simp [hn_pos.ne'],
      abs_mul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div, le_div_iff₀' hn_pos]
  have hcheb : Q Bᶜ ≤ ENNReal.ofReal (M ^ 2 / (((n : ℝ) + 1) * η ^ 2)) := by
    rw [hB_compl]
    refine (meas_ge_le_variance_div_sq (memLp_finsetSum' _ fun i _ ↦ hmem_coord i)
      (mul_pos hn_pos hη)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (div_le_div_of_nonneg_right hvar_sum (by positivity)).trans_eq
      (by field_simp [hn_pos.ne', hη.ne'])
  have hQB_ge : ENNReal.ofReal (1 - M ^ 2 / (((n : ℝ) + 1) * η ^ 2)) ≤ Q B := by
    rw [ENNReal.ofReal_sub 1 (by positivity), tsub_le_iff_right, ENNReal.ofReal_one,
      ← measure_univ (μ := Q), ← measure_add_measure_compl hB_meas]; gcongr
  calc ENNReal.ofReal (exp (-((n + 1 : ℝ) * (t * x₀ - cgf id μ t + |t| * η))) *
        (1 - M ^ 2 / ((n + 1 : ℝ) * η ^ 2)))
    _ ≤ ENNReal.ofReal (exp (-((n + 1 : ℝ) * (t * x₀ - cgf id μ t + |t| * η)))) * Q B := by
        rw [ENNReal.ofReal_mul (exp_pos _).le]; gcongr
    _ ≤ ∫⁻ y in B, ∏ i : Fin (n + 1), ENNReal.ofReal (exp (-(t * y i - cgf id μ t))) ∂Q := by
        rw [← setLIntegral_const]; exact setLIntegral_mono' hB_meas hdens_ge
    _ = Measure.pi (fun _ : Fin (n + 1) ↦ μ) B := by rw [hpi_wd, withDensity_apply _ hB_meas]

private lemma conditioned_tilted_liminf_ge {μ : Measure ℝ} [IsProbabilityMeasure μ] {k : ℕ}
    (hq_pos : 0 < μ (Icc (-(k : ℝ)) (k : ℝ))) {t_star x₀ α δ : ℝ} (hδ : 0 < δ)
    (hmean : deriv (cgf id ((μ (Icc (-(k : ℝ)) (k : ℝ)))⁻¹ • μ.restrict (Icc (-(k : ℝ)) (k : ℝ))))
      t_star = x₀)
    (hval : t_star * x₀ -
      cgf id ((μ (Icc (-(k : ℝ)) (k : ℝ)))⁻¹ • μ.restrict (Icc (-(k : ℝ)) (k : ℝ))) t_star ≤
        α + log (μ (Icc (-(k : ℝ)) (k : ℝ))).toReal) :
    ((-α : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (Measure.pi (fun _ : Fin (n + 1) ↦ μ)
          {y : Fin (n + 1) → ℝ | |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < δ})) atTop := by
  let K : Set ℝ := Icc (-(k : ℝ)) (k : ℝ); let q : ℝ≥0∞ := μ K
  have hq_top : q ≠ ∞ := measure_ne_top μ K
  let ν : Measure ℝ := q⁻¹ • μ.restrict K
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hq_pos.ne' hq_top⟩
  have hν_supp : ν K = 1 := by
    change q⁻¹ * (μ.restrict K) K = 1; rw [Measure.restrict_apply measurableSet_Icc, inter_self]
    exact ENNReal.inv_mul_cancel hq_pos.ne' hq_top
  refine le_of_forall_lt fun w hw ↦ ?_
  obtain ⟨ε, hε, hwε⟩ : ∃ ε > 0, w < ((-(α + ε) : ℝ) : EReal) := by
    cases w with
    | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe _⟩
    | top => exact (not_top_lt hw).elim
    | coe w_r =>
      have hw' := EReal.coe_lt_coe_iff.mp hw
      exact ⟨(-α - w_r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  let ρ : ℝ := min (δ / 2) (ε / (|t_star| + 1))
  have hρ_pos : 0 < ρ := lt_min (half_pos hδ) (div_pos hε (by positivity))
  have ht_ρ : |t_star| * ρ ≤ ε :=
    (mul_le_mul (by linarith) (min_le_right _ _) hρ_pos.le (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (k : ℝ) ^ 2 / ρ ^ 2)
  let g_seq : ℕ → EReal := fun n ↦ ((-(α + ε) + (n + 1 : ℝ)⁻¹ * log (1 / 2) : ℝ) : EReal)
  have hg_tendsto : Tendsto g_seq atTop (𝓝 ((-(α + ε) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (by
      simpa using ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const
          (log (1 / 2))).const_add _)
  refine hwε.trans_le (hg_tendsto.liminf_eq ▸ liminf_le_liminf ?_)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hhalf : (1 : ℝ) / 2 ≤ 1 - (k : ℝ) ^ 2 / (((n : ℝ) + 1) * ρ ^ 2) := by
    have h1 := (div_lt_iff₀ (sq_pos_of_pos hρ_pos)).mp
      (hN₀.trans_le ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))
    have h2 : (k : ℝ) ^ 2 / (((n : ℝ) + 1) * ρ ^ 2) < 1 / 2 :=
      (div_lt_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hρ_pos)) zero_lt_two).mpr (by linarith)
    linarith
  have hpi_ge : q ^ (n + 1) * Measure.pi (fun _ : Fin (n + 1) ↦ ν)
        {y : Fin (n + 1) → ℝ | |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < ρ} ≤
      Measure.pi (fun _ : Fin (n + 1) ↦ μ)
        {y : Fin (n + 1) → ℝ | |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < δ} := by
    have h_smul_pi : Measure.pi (fun _ : Fin (n + 1) ↦ μ.restrict K) =
        q ^ (n + 1) • Measure.pi (fun _ : Fin (n + 1) ↦ ν) := by
      refine Measure.pi_eq fun s _ ↦ ?_
      simp only [smul_apply, Measure.pi_pi, smul_eq_mul]
      simp_rw [show ∀ A : Set ℝ, (μ.restrict K) A = q * ν A from fun A ↦ by
        change (μ.restrict K) A = q * (q⁻¹ * (μ.restrict K) A)
        rw [← mul_assoc, ENNReal.mul_inv_cancel hq_pos.ne' hq_top, one_mul]]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : q ^ (n + 1) * Measure.pi (fun _ : Fin (n + 1) ↦ ν)
        {y : Fin (n + 1) → ℝ | |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < ρ} =
      Measure.pi (fun _ : Fin (n + 1) ↦ μ.restrict K)
        {y : Fin (n + 1) → ℝ | |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < ρ} := by
      rw [h_smul_pi]; rfl
    exact h1.trans_le (((Measure.restrict_pi_pi (fun _ : Fin (n + 1) ↦ μ) (fun _ ↦ K)) ▸
      Measure.restrict_le_self _).trans
      (measure_mono fun y (hy : |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < ρ) ↦ hy.trans hρδ))
  have htilted := (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hhalf (exp_pos _).le)).trans
    (pi_ball_lower_of_tilted hν_supp hρ_pos hmean n)
  have hmeas_ge : q ^ (n + 1) * ENNReal.ofReal
      (exp (-((n + 1 : ℝ) * (t_star * x₀ - cgf id ν t_star + |t_star| * ρ))) * (1 / 2)) ≤
      Measure.pi (fun _ : Fin (n + 1) ↦ μ)
        {y : Fin (n + 1) → ℝ | |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < δ} :=
    (mul_le_mul_right htilted (q ^ (n + 1))).trans hpi_ge
  have hlog_ge := ENNReal.log_monotone hmeas_ge
  rw [ENNReal.log_mul_add, ENNReal.log_pow, ENNReal.log_pos_real hq_pos.ne' hq_top,
    ENNReal.log_ofReal_of_pos (mul_pos (exp_pos _) (by norm_num)),
    log_mul (exp_pos _).ne' (by norm_num), log_exp] at hlog_ge
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog_ge
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le)))
  have hnat_eq : ((n + 1 : ℕ) : EReal) = (((n + 1 : ℕ) : ℝ) : EReal) := EReal.coe_natCast.symm
  rw [hnat_eq, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul]
  refine EReal.coe_le_coe_iff.mpr ?_
  have h_exp_le : t_star * x₀ - cgf id ν t_star + |t_star| * ρ - log q.toReal ≤ α + ε := by linarith
  have h_alg : ((n : ℝ) + 1)⁻¹ * (((n + 1 : ℕ) : ℝ) * log q.toReal +
      (-((n + 1 : ℝ) * (t_star * x₀ - cgf id ν t_star + |t_star| * ρ)) + log (1 / 2))) =
    -(t_star * x₀ - cgf id ν t_star + |t_star| * ρ - log q.toReal) +
      ((n : ℝ) + 1)⁻¹ * log (1 / 2) := by push_cast; field_simp [hn_pos.ne']; ring
  linarith

private lemma atom_lower_of_measure_Ioi_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {x₀ : ℝ}
    (h0 : μ (Ioi x₀) = 0) {r : ℝ} (hr : ∀ t : ℝ, 0 ≤ t → t * x₀ - cgf id μ t ≤ r) :
    ENNReal.ofReal (exp (-r)) ≤ μ {x₀} := by
  have hae_le : ∀ᵐ u ∂μ, u ≤ x₀ := by rw [ae_iff]; change μ (Iic x₀)ᶜ = 0; rwa [compl_Iic]
  let g : ℕ → ℝ → ℝ≥0∞ := fun m u ↦
    (Iic x₀).indicator (fun v ↦ ENNReal.ofReal (exp ((m : ℝ) * (v - x₀)))) u
  have hg_meas : ∀ m, Measurable (g m) := fun m ↦
    (((measurable_id.sub_const x₀).const_mul (m : ℝ)).exp.ennreal_ofReal).indicator
      measurableSet_Iic
  have hg_le (m : ℕ) (u : ℝ) : g m u ≤ 1 := by
    dsimp only [g]; by_cases hu : u ∈ Iic x₀
    · rw [indicator_of_mem hu]; exact ENNReal.ofReal_le_one.mpr
        (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos m.cast_nonneg (sub_nonpos.mpr hu)))
    · rw [indicator_of_notMem hu]; exact bot_le
  have hg_tendsto (u : ℝ) : Tendsto (fun m ↦ g m u) atTop (𝓝 (({x₀} : Set ℝ).indicator 1 u)) := by
    dsimp only [g]; by_cases hu : u ∈ Iic x₀
    · simp_rw [indicator_of_mem hu]; rcases (mem_Iic.mp hu).eq_or_lt with rfl | hlt
      · rw [indicator_of_mem (mem_singleton u)]; simp
      · rw [indicator_of_notMem (mem_singleton_iff.not.mpr hlt.ne)]
        exact (ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_exp_atBot.comp
            (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.mpr hlt)))
    · have hne : u ∉ ({x₀} : Set ℝ) := fun h ↦ hu (mem_Iic.mpr (mem_singleton_iff.mp h).le)
      simp_rw [indicator_of_notMem hne, indicator_of_notMem hu]; exact tendsto_const_nhds
  have hlim_int : Tendsto (fun m ↦ ∫⁻ u, g m u ∂μ) atTop (𝓝 (μ {x₀})) := by
    have hdct := tendsto_lintegral_of_dominated_convergence (μ := μ) (fun _ ↦ (1 : ℝ≥0∞)) hg_meas
      (fun m ↦ ae_of_all _ (hg_le m)) (by simp) (ae_of_all _ hg_tendsto)
    rwa [lintegral_indicator_one (measurableSet_singleton x₀)] at hdct
  refine ge_of_tendsto' hlim_int fun m ↦ ?_
  have hint_m : Integrable (fun u : ℝ ↦ exp ((m : ℝ) * u)) μ :=
    integrable_exp_mul_of_le (m : ℝ) x₀ m.cast_nonneg measurable_id.aemeasurable hae_le
  have hint_shift : Integrable (fun u : ℝ ↦ exp ((m : ℝ) * (u - x₀))) μ :=
    (hint_m.const_mul (exp (-((m : ℝ) * x₀)))).congr (ae_of_all _ fun _ ↦ by
      dsimp only; rw [← exp_add]; ring_nf)
  rw [lintegral_congr_ae (hae_le.mono fun _ hu ↦ indicator_of_mem hu _),
    ← ofReal_integral_eq_lintegral_ofReal hint_shift (ae_of_all _ fun _ ↦ (exp_pos _).le)]
  have hmgf : exp (cgf id μ (m : ℝ)) = ∫ u, exp ((m : ℝ) * u) ∂μ := exp_cgf (X := id) hint_m
  rw [show (fun u : ℝ ↦ exp ((m : ℝ) * (u - x₀))) =
      fun u ↦ exp (-((m : ℝ) * x₀)) * exp ((m : ℝ) * u) by ext; rw [← exp_add]; ring_nf,
    integral_const_mul, ← hmgf, ← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [hr (m : ℝ) m.cast_nonneg]))

private lemma atom_lower_of_measure_Iio_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {x₀ : ℝ}
    (h0 : μ (Iio x₀) = 0) {r : ℝ} (hr : ∀ t : ℝ, t ≤ 0 → t * x₀ - cgf id μ t ≤ r) :
    ENNReal.ofReal (exp (-r)) ≤ μ {x₀} := by
  let ν : Measure ℝ := μ.map (- ·)
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have h0_ν : ν (Ioi (-x₀)) = 0 := by
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    rwa [show (- ·) ⁻¹' Ioi (-x₀) = Iio x₀ by ext; simp]
  have hr_ν (t : ℝ) (ht : 0 ≤ t) : t * (-x₀) - cgf id ν t ≤ r := by
    have hmap : mgf id ν t = mgf (-id) μ t :=
      mgf_map (Y := (- ·)) (X := id) measurable_neg.aemeasurable
        ((measurable_const_mul t).exp.aestronglyMeasurable)
    have hcgf : cgf id ν t = cgf id μ (-t) := by rw [cgf, hmap, mgf_neg, ← cgf]
    rw [hcgf]; simpa [mul_neg, neg_mul] using hr (-t) (neg_nonpos.mpr ht)
  have hsing : ν {-x₀} = μ {x₀} := by
    rw [Measure.map_apply measurable_neg (measurableSet_singleton (-x₀))]; congr 1; ext; simp
  exact hsing ▸ atom_lower_of_measure_Ioi_eq_zero h0_ν hr_ν

private lemma atom_ball_liminf_ge {μ : Measure ℝ} [IsProbabilityMeasure μ] {x₀ δ : ℝ}
    (hδ : 0 < δ) {r₀ : ℝ≥0} (hatom_ge : ENNReal.ofReal (exp (-(r₀ : ℝ))) ≤ μ {x₀}) :
    -(((r₀ : ℝ≥0∞) : EReal)) ≤
      liminf (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (Measure.pi (fun _ : Fin (n + 1) ↦ μ)
          {y : Fin (n + 1) → ℝ | |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < δ})) atTop := by
  have hpoint (n : ℕ) : ((-(r₀ : ℝ) : ℝ) : EReal) ≤ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (Measure.pi (fun _ : Fin (n + 1) ↦ μ)
        {y : Fin (n + 1) → ℝ | |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < δ}) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsub : (Set.univ.pi fun _ : Fin (n + 1) ↦ ({x₀} : Set ℝ)) ⊆
        {y : Fin (n + 1) → ℝ | |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < δ} := fun y hy ↦ by
      simp only [mem_ofPred_eq, fun i ↦ mem_singleton_iff.mp (hy i trivial), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
      rw [inv_mul_cancel_left₀ hn_pos.ne', sub_self, abs_zero]; exact hδ
    have hmeas_ge : ENNReal.ofReal (exp (-(r₀ : ℝ))) ^ (n + 1) ≤
        Measure.pi (fun _ : Fin (n + 1) ↦ μ)
          {y : Fin (n + 1) → ℝ | |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < δ} := by
      calc ENNReal.ofReal (exp (-(r₀ : ℝ))) ^ (n + 1)
        _ ≤ μ {x₀} ^ (n + 1) := pow_le_pow_left hatom_ge (n + 1)
        _ = Measure.pi (fun _ : Fin (n + 1) ↦ μ)
              (Set.univ.pi fun _ : Fin (n + 1) ↦ ({x₀} : Set ℝ)) := by
            rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := measure_mono hsub
    have hlog_ge := ENNReal.log_monotone hmeas_ge
    rw [ENNReal.log_pow, ENNReal.log_ofReal_of_pos (exp_pos _), log_exp] at hlog_ge
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog_ge
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le)))
    have hnat_eq : ((n + 1 : ℕ) : EReal) = (((n + 1 : ℕ) : ℝ) : EReal) := EReal.coe_natCast.symm
    rw [hnat_eq, ← EReal.coe_mul, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr (by push_cast; field_simp [hn_pos.ne']; rfl)
  change -(((r₀ : ℝ) : EReal)) ≤ _; rw [← EReal.coe_neg]
  exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hpoint)

private lemma exists_truncation_critical_point {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {x₀ α : ℝ} (hpos : 0 < μ (Ioi x₀)) (hneg : 0 < μ (Iio x₀))
    (hα : ∀ t : ℝ, ENNReal.ofReal (exp (-α)) < ∫⁻ u, ENNReal.ofReal (exp (t * (u - x₀))) ∂μ) :
    ∃ k : ℕ, 0 < μ (Icc (-(k : ℝ)) (k : ℝ)) ∧
      ∃ t_star : ℝ,
        deriv (cgf id ((μ (Icc (-(k : ℝ)) (k : ℝ)))⁻¹ • μ.restrict (Icc (-(k : ℝ)) (k : ℝ))))
          t_star = x₀ ∧
        t_star * x₀ -
          cgf id ((μ (Icc (-(k : ℝ)) (k : ℝ)))⁻¹ • μ.restrict (Icc (-(k : ℝ)) (k : ℝ))) t_star ≤
            α + log (μ (Icc (-(k : ℝ)) (k : ℝ))).toReal := by
  have hiSup (s y : ℝ) (hs : 0 < μ {u | 0 < s * (u - y)}) :
      ∃ n : ℕ, 0 < μ {u ∈ Icc (-(n : ℝ)) (n : ℝ) | ((n + 1 : ℝ))⁻¹ ≤ s * (u - y)} := by
    have hunion : (⋃ n : ℕ, {u ∈ Icc (-(n : ℝ)) (n : ℝ) | ((n + 1 : ℝ))⁻¹ ≤ s * (u - y)}) =
        {u | 0 < s * (u - y)} := by
      ext u; simp only [mem_iUnion, mem_Icc, mem_ofPred_eq]
      refine ⟨fun ⟨n, _, h⟩ ↦ (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)).trans_le h,
        fun hu ↦ ?_⟩
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((s * (u - y))⁻¹); obtain ⟨N₂, hN₂⟩ := exists_nat_ge |u|
      refine ⟨max N₁ N₂, abs_le.mp (hN₂.trans (Nat.cast_le.mpr (le_max_right _ _))),
        ((inv_lt_comm₀ (by positivity) hu).mpr
          (hN₁.trans_le (by exact_mod_cast (le_max_left N₁ N₂).trans (Nat.le_succ _)))).le⟩
    have hmono : Monotone (fun n : ℕ ↦
        {u ∈ Icc (-(n : ℝ)) (n : ℝ) | ((n + 1 : ℝ))⁻¹ ≤ s * (u - y)}) := fun m n hmn u ⟨hu1, hu2⟩ ↦
      ⟨⟨by linarith [hu1.1, Nat.cast_le (α := ℝ).mpr hmn], hu1.2.trans (Nat.cast_le.mpr hmn)⟩,
        (inv_anti₀ (by positivity : (0 : ℝ) < m + 1)
          (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans hu2⟩
    exact lt_iSup_iff.mp ((hunion ▸ hmono.measure_iUnion) ▸ hs)
  obtain ⟨n₁, hn₁⟩ := hiSup 1 x₀ (by convert hpos using 2; ext u; simp [sub_pos])
  obtain ⟨n₂, hn₂⟩ := hiSup (-1) x₀ (by convert hneg using 2; ext u; simp)
  let k₀ : ℕ := max n₁ n₂; let η : ℝ := ((k₀ + 1 : ℝ))⁻¹
  have hη : 0 < η := inv_pos.mpr (by positivity)
  let A_pos : Set ℝ := Icc (-(k₀ : ℝ)) (k₀ : ℝ) ∩ Ici (x₀ + η)
  let A_neg : Set ℝ := Icc (-(k₀ : ℝ)) (k₀ : ℝ) ∩ Iic (x₀ - η)
  have hp_pos : 0 < μ A_pos := hn₁.trans_le (measure_mono fun u ⟨hu1, hu2⟩ ↦
    ⟨⟨by linarith [hu1.1, Nat.cast_le (α := ℝ).mpr (le_max_left n₁ n₂)],
      hu1.2.trans (Nat.cast_le.mpr (le_max_left n₁ n₂))⟩, mem_Ici.mpr (by
      have hinv : η ≤ ((n₁ : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1)
      linarith)⟩)
  have hp_neg : 0 < μ A_neg := hn₂.trans_le (measure_mono fun u ⟨hu1, hu2⟩ ↦
    ⟨⟨by linarith [hu1.1, Nat.cast_le (α := ℝ).mpr (le_max_right n₁ n₂)],
      hu1.2.trans (Nat.cast_le.mpr (le_max_right n₁ n₂))⟩, mem_Iic.mpr (by
      have hinv : η ≤ ((n₂ : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right n₁ n₂) 1)
      linarith)⟩)
  let p_min : ℝ := min (μ.real A_pos) (μ.real A_neg)
  have hp_min : 0 < p_min := lt_min (ENNReal.toReal_pos hp_pos.ne' (measure_ne_top _ _))
    (ENNReal.toReal_pos hp_neg.ne' (measure_ne_top _ _))
  let F (k : ℕ) (t : ℝ) : ℝ := ∫ u in Icc (-(k : ℝ)) (k : ℝ), exp (t * (u - x₀)) ∂μ
  have hF_int (k : ℕ) (t : ℝ) : IntegrableOn (fun u ↦ exp (t * (u - x₀)))
      (Icc (-(k : ℝ)) (k : ℝ)) μ :=
    ((integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable
      (ae_restrict_mem measurableSet_Icc) (t := t)).const_mul (exp (-(t * x₀)))).congr
      (ae_of_all _ fun _ ↦ by dsimp only [id_eq]; rw [← exp_add]; ring_nf)
  have hF_lint (k : ℕ) (t : ℝ) : ENNReal.ofReal (F k t) =
      ∫⁻ u in Icc (-(k : ℝ)) (k : ℝ), ENNReal.ofReal (exp (t * (u - x₀))) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hF_int k t) (ae_of_all _ fun _ ↦ (exp_pos _).le)
  have hF_cont (k : ℕ) : Continuous (F k) := by
    have heq : F k = fun t ↦ exp (-(t * x₀)) * mgf id (μ.restrict (Icc (-(k : ℝ)) (k : ℝ))) t := by
      ext t; dsimp only [F]; rw [mgf, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [id_eq]; rw [← exp_add]; ring_nf)
    rw [heq]; exact (by fun_prop : Continuous fun t ↦ exp (-(t * x₀))).mul
      (continuous_mgf fun _ ↦ integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable
        (ae_restrict_mem measurableSet_Icc))
  have hF_coerc (k : ℕ) (hk : k₀ ≤ k) (t : ℝ) : p_min * exp (|t| * η) ≤ F k t := by
    have hsub_pos : A_pos ⊆ Icc (-(k : ℝ)) (k : ℝ) := fun u ⟨hu, _⟩ ↦
      ⟨by linarith [hu.1, Nat.cast_le (α := ℝ).mpr hk], hu.2.trans (Nat.cast_le.mpr hk)⟩
    have hsub_neg : A_neg ⊆ Icc (-(k : ℝ)) (k : ℝ) := fun u ⟨hu, _⟩ ↦
      ⟨by linarith [hu.1, Nat.cast_le (α := ℝ).mpr hk], hu.2.trans (Nat.cast_le.mpr hk)⟩
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      calc p_min * exp (t * η) ≤ ∫ _ in A_pos, exp (t * η) ∂μ := by
            rw [setIntegral_const, smul_eq_mul]; gcongr; exact min_le_left _ _
        _ ≤ ∫ u in A_pos, exp (t * (u - x₀)) ∂μ :=
            setIntegral_mono_on (integrableOn_const (by finiteness))
              ((hF_int k t).mono_set hsub_pos) (measurableSet_Icc.inter measurableSet_Ici)
              fun u ⟨_, hu⟩ ↦ exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (by linarith [mem_Ici.mp hu]) ht)
        _ ≤ F k t := setIntegral_mono_set (hF_int k t) (ae_of_all _ fun _ ↦ (exp_pos _).le)
            (Eventually.of_forall hsub_pos)
    · rw [abs_of_nonpos ht]
      calc p_min * exp (-t * η) ≤ ∫ _ in A_neg, exp (-t * η) ∂μ := by
            rw [setIntegral_const, smul_eq_mul]; gcongr; exact min_le_right _ _
        _ ≤ ∫ u in A_neg, exp (t * (u - x₀)) ∂μ :=
            setIntegral_mono_on (integrableOn_const (by finiteness))
              ((hF_int k t).mono_set hsub_neg) (measurableSet_Icc.inter measurableSet_Iic)
              fun u ⟨_, hu⟩ ↦ exp_le_exp.mpr (by nlinarith [mem_Iic.mp hu])
        _ ≤ F k t := setIntegral_mono_set (hF_int k t) (ae_of_all _ fun _ ↦ (exp_pos _).le)
            (Eventually.of_forall hsub_neg)
  let C (m : ℕ) : Set ℝ := {t | F (k₀ + m) t ≤ exp (-α)}
  have hC_closed (m : ℕ) : IsClosed (C m) := isClosed_Iic.preimage (hF_cont (k₀ + m))
  have hC0_comp : IsCompact (C 0) := by
    let R : ℝ := (|log (exp (-α) / p_min)| + 1) / η
    refine (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset (hC_closed 0) fun t ht ↦
      abs_le.mp (le_of_not_gt fun hgt ↦ ?_)
    have hexp : exp (-α) < p_min * exp (|t| * η) := by
      have h1 := exp_lt_exp.mpr
        ((le_abs_self _).trans_lt ((lt_add_one _).trans ((div_lt_iff₀ hη).mp hgt)))
      rwa [exp_log (div_pos (exp_pos _) hp_min), div_lt_iff₀ hp_min, mul_comm] at h1
    exact (hexp.trans_le (hF_coerc k₀ le_rfl t)).not_ge (by simpa [C] using ht)
  have hC_anti : Antitone C := fun m₁ m₂ hm t ht ↦ le_trans (setIntegral_mono_set
    (hF_int (k₀ + m₂) t) (ae_of_all _ fun _ ↦ (exp_pos _).le)
    (Eventually.of_forall fun u (hu : u ∈ Icc _ _) ↦
      ⟨by linarith [hu.1, Nat.cast_le (α := ℝ).mpr (Nat.add_le_add_left hm k₀)],
        hu.2.trans (Nat.cast_le.mpr (Nat.add_le_add_left hm k₀))⟩)) ht
  have hC_disj : Disjoint (C 0) (⋂ m : ℕ, C m) := by
    rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro t ⟨_, ht⟩; rw [mem_iInter] at ht
    let g (m : ℕ) (u : ℝ) : ℝ≥0∞ := (Icc (-((k₀ + m : ℕ) : ℝ)) ((k₀ + m : ℕ) : ℝ)).indicator
      (fun v ↦ ENNReal.ofReal (exp (t * (v - x₀)))) u
    have hg_meas (m : ℕ) : Measurable (g m) :=
      (((measurable_id.sub_const x₀).const_mul t).exp.ennreal_ofReal).indicator measurableSet_Icc
    have hg_mono : Monotone g := fun m₁ m₂ hm u ↦ indicator_le_indicator_of_subset
      (fun v hv ↦ by
        rw [mem_Icc] at hv ⊢
        exact ⟨by linarith [hv.1, Nat.cast_le (α := ℝ).mpr (Nat.add_le_add_left hm k₀)],
          hv.2.trans (Nat.cast_le.mpr (Nat.add_le_add_left hm k₀))⟩) (fun _ ↦ bot_le) u
    have hmct : (⨆ m : ℕ, ENNReal.ofReal (F (k₀ + m) t)) =
        ∫⁻ u, ENNReal.ofReal (exp (t * (u - x₀))) ∂μ := by
      have hfg (m : ℕ) : ENNReal.ofReal (F (k₀ + m) t) = ∫⁻ u, g m u ∂μ := by
        rw [hF_lint]; exact (lintegral_indicator measurableSet_Icc _).symm
      simp_rw [hfg]; rw [← lintegral_iSup hg_meas hg_mono]
      refine lintegral_congr fun u ↦ le_antisymm (iSup_le fun _ ↦ indicator_le_self _ _ u) ?_
      obtain ⟨N, hN⟩ := exists_nat_ge |u|
      have huN : u ∈ Icc (-((k₀ + N : ℕ) : ℝ)) ((k₀ + N : ℕ) : ℝ) :=
        ⟨by linarith [(abs_le.mp hN).1, Nat.cast_le (α := ℝ).mpr (Nat.le_add_left N k₀)],
          (abs_le.mp hN).2.trans (Nat.cast_le.mpr (Nat.le_add_left N k₀))⟩
      exact le_iSup_of_le N (by dsimp only [g]; rw [indicator_of_mem huN])
    exact (hα t).not_ge (hmct ▸ iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (ht m))
  obtain ⟨u_fin, hu_disj⟩ := hC0_comp.elim_finite_subfamily_closed C hC_closed hC_disj
  let k : ℕ := k₀ + u_fin.sup id; have hk_ge : k₀ ≤ k := Nat.le_add_right _ _
  have hF_gt (t : ℝ) : exp (-α) < F k t := lt_of_not_ge fun hle ↦ hu_disj.le_bot
    ⟨hC_anti (Nat.zero_le _) hle, mem_biInter fun m hm ↦ hC_anti (Finset.le_sup (f := id) hm) hle⟩
  let K : Set ℝ := Icc (-(k : ℝ)) (k : ℝ)
  have hq_pos : 0 < μ K := hp_pos.trans_le (measure_mono fun u ⟨hu, _⟩ ↦
    ⟨by linarith [hu.1, Nat.cast_le (α := ℝ).mpr hk_ge], hu.2.trans (Nat.cast_le.mpr hk_ge)⟩)
  have hq_top : μ K ≠ ∞ := measure_ne_top μ K
  have hq_real : 0 < (μ K).toReal := ENNReal.toReal_pos hq_pos.ne' hq_top
  let ν : Measure ℝ := (μ K)⁻¹ • μ.restrict K
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hq_pos.ne' hq_top⟩
  have hdom_ν : integrableExpSet id ν = univ := eq_univ_of_forall fun s ↦
    integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable
      (ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr (by
        change (μ K)⁻¹ * (μ.restrict K) K = 1
        rw [Measure.restrict_apply measurableSet_Icc, inter_self]
        exact ENNReal.inv_mul_cancel hq_pos.ne' hq_top)))
  have hF_eq (t : ℝ) : F k t = (μ K).toReal * exp (cgf id ν t - t * x₀) := by
    have ht_ν : t ∈ integrableExpSet id ν := by simp [hdom_ν]
    rw [sub_eq_add_neg, exp_add, exp_cgf (X := id) ht_ν, mgf_smul_measure, ENNReal.toReal_inv,
      mgf, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hq_real.ne', one_mul, mul_comm,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [id_eq]; rw [← exp_add]; ring_nf)
  let g (t : ℝ) : ℝ := t * x₀ - cgf id ν t
  have hcgf_an : AnalyticOnNhd ℝ (cgf id ν) univ := by
    simpa [hdom_ν] using analyticOnNhd_cgf (X := id) (μ := ν)
  have hg_cont : Continuous g :=
    (continuous_id.mul continuous_const).sub (continuousOn_univ.mp hcgf_an.continuousOn)
  let R₁ : ℝ := (|log ((μ K).toReal / p_min)| + 1) / η
  have hsub_g : {t | 0 ≤ g t} ⊆ Icc (-R₁) R₁ := fun t ht ↦ abs_le.mp (le_of_not_gt fun hgt ↦ by
    have h1 := exp_lt_exp.mpr
      ((le_abs_self _).trans_lt ((lt_add_one _).trans ((div_lt_iff₀ hη).mp hgt)))
    rw [exp_log (div_pos hq_real hp_min), div_lt_iff₀ hp_min, mul_comm] at h1
    have h2 := (hF_coerc k hk_ge t).trans_eq (hF_eq t)
    have h3 : 1 < exp (cgf id ν t - t * x₀) := (lt_mul_iff_one_lt_right hq_real).mp (h1.trans_le h2)
    have ht' : 0 ≤ t * x₀ - cgf id ν t := ht
    linarith [one_lt_exp_iff.mp h3])
  obtain ⟨t_star, ht_mem, ht_max_K⟩ := ((isCompact_Icc (a := -R₁) (b := R₁)).of_isClosed_subset
    (isClosed_Ici.preimage hg_cont) hsub_g).exists_isMaxOn ⟨0, by simp [g]⟩ hg_cont.continuousOn
  have hlocal : IsLocalMax g t_star := Filter.Eventually.of_forall fun t ↦
    (le_total 0 (g t)).elim (fun ht ↦ ht_max_K ht) (·.trans ht_mem)
  have hderiv_g : HasDerivAt g (x₀ - deriv (cgf id ν) t_star) t_star := by
    have hd := ((hasDerivAt_id t_star).mul_const x₀).sub
      (hcgf_an t_star trivial).differentiableAt.hasDerivAt
    rw [one_mul] at hd; exact hd
  have hmean : deriv (cgf id ν) t_star = x₀ := by linarith [hlocal.hasDerivAt_eq_zero hderiv_g]
  have hlog_gt := log_lt_log (exp_pos _) ((hF_gt t_star).trans_eq (hF_eq t_star))
  rw [log_exp, log_mul hq_real.ne' (exp_pos _).ne', log_exp] at hlog_gt
  exact ⟨k, hq_pos, t_star, hmean, by linarith⟩

private lemma general_ball_liminf_ge {μ : Measure ℝ} [IsProbabilityMeasure μ] (x₀ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    -((cramerRate id μ x₀ : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (Measure.pi (fun _ : Fin (n + 1) ↦ μ)
          {y : Fin (n + 1) → ℝ | |((n + 1 : ℝ))⁻¹ * (∑ i, y i) - x₀| < δ})) atTop := by
  by_cases hI_top : cramerRate id μ x₀ = ∞
  · rw [hI_top, EReal.coe_ennreal_top, EReal.neg_top]; exact bot_le
  lift cramerRate id μ x₀ to ℝ≥0 using hI_top with r₀ hr₀
  have hr₀_bound : ∀ t ∈ integrableExpSet id μ, t * x₀ - cgf id μ t ≤ (r₀ : ℝ) := fun t ht ↦
    (ENNReal.ofReal_le_ofReal_iff r₀.coe_nonneg).mp
      (ENNReal.ofReal_coe_nnreal ▸ hr₀ ▸ le_sSup ⟨t, ht, rfl⟩)
  by_cases h_right : μ (Ioi x₀) = 0
  · have hae_le : ∀ᵐ u ∂μ, u ≤ x₀ := by rw [ae_iff]; change μ (Iic x₀)ᶜ = 0; rwa [compl_Iic]
    exact atom_ball_liminf_ge hδ (atom_lower_of_measure_Ioi_eq_zero h_right fun t ht ↦
      hr₀_bound t (integrable_exp_mul_of_le t x₀ ht measurable_id.aemeasurable hae_le))
  by_cases h_left : μ (Iio x₀) = 0
  · have hae_ge : ∀ᵐ u ∂μ, -u ≤ -x₀ := by
      have h1 : ∀ᵐ u ∂μ, x₀ ≤ u := by rw [ae_iff]; change μ (Ici x₀)ᶜ = 0; rwa [compl_Ici]
      exact h1.mono fun _ hu ↦ neg_le_neg hu
    exact atom_ball_liminf_ge hδ (atom_lower_of_measure_Iio_eq_zero h_left fun t ht ↦
      hr₀_bound t ((integrable_exp_mul_of_le (-t) (-x₀) (neg_nonneg.mpr ht)
        measurable_neg.aemeasurable hae_ge).congr (ae_of_all _ fun _ ↦ by
          dsimp only [id_eq]; rw [neg_mul_neg])))
  change -(((r₀ : ℝ) : EReal)) ≤ _; rw [← EReal.coe_neg]
  refine le_of_forall_lt fun w hw ↦ ?_
  obtain ⟨α, hα_gt, hwα⟩ : ∃ α : ℝ, (r₀ : ℝ) < α ∧ w < ((-α : ℝ) : EReal) := by
    cases w with
    | bot => exact ⟨(r₀ : ℝ) + 1, lt_add_one _, EReal.bot_lt_coe _⟩
    | top => exact (not_top_lt hw).elim
    | coe w_r =>
      have hw' := EReal.coe_lt_coe_iff.mp hw
      exact ⟨((r₀ : ℝ) - w_r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hα_lint (t : ℝ) : ENNReal.ofReal (exp (-α)) <
      ∫⁻ u, ENNReal.ofReal (exp (t * (u - x₀))) ∂μ := by
    by_cases ht : t ∈ integrableExpSet id μ
    · have hint_shift : Integrable (fun u : ℝ ↦ exp (t * (u - x₀))) μ :=
        (ht.const_mul (exp (-(t * x₀)))).congr (ae_of_all _ fun _ ↦ by
          dsimp only [id_eq]; rw [← exp_add]; ring_nf)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_shift (ae_of_all _ fun _ ↦ (exp_pos _).le)]
      have hmgf : exp (cgf id μ t) = ∫ u, exp (t * u) ∂μ := exp_cgf (X := id) ht
      have h_eq : ∫ u, exp (t * (u - x₀)) ∂μ = exp (-(t * x₀ - cgf id μ t)) := by
        rw [show (fun u : ℝ ↦ exp (t * (u - x₀))) = fun u ↦ exp (-(t * x₀)) * exp (t * u) by
          ext; rw [← exp_add]; ring_nf, integral_const_mul, ← hmgf, ← exp_add]
        congr 1; ring
      rw [h_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).mpr
        (exp_lt_exp.mpr (neg_lt_neg ((hr₀_bound t ht).trans_lt hα_gt)))
    · rw [show ∫⁻ u, ENNReal.ofReal (exp (t * (u - x₀))) ∂μ = ∞ from by_contra fun hne_top ↦ ht <|
        ((lintegral_ofReal_ne_top_iff_integrable
          (((measurable_id.sub_const x₀).const_mul t).exp.aestronglyMeasurable)
          (ae_of_all _ fun _ ↦ (exp_pos _).le)).mp hne_top |>.const_mul (exp (t * x₀))).congr
          (ae_of_all _ fun _ ↦ by dsimp only [id_eq]; rw [← exp_add]; ring_nf)]
      exact ENNReal.ofReal_lt_top
  obtain ⟨k, hq_pos, t_star, hmean, hval⟩ := exists_truncation_critical_point
    (pos_iff_ne_zero.mpr h_right) (pos_iff_ne_zero.mpr h_left) hα_lint
  exact hwα.trans_le (conditioned_tilted_liminf_ge hq_pos hδ hmean hval)

/-- **Cramér's unconditional open-set lower bound** for arbitrary i.i.d. real random variables. -/
theorem le_liminf_empiricalMean_isOpen [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    {G : Set ℝ} (hG : IsOpen G) :
    -((sInf (cramerRate (X 0) P '' G) : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω)) G))
          atTop := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω
  let μ : Measure ℝ := P.map (X 0)
  have hX0_meas : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hX0_meas).mpr inferInstance
  have hlaw_avg (n : ℕ) {U : Set ℝ} (hU : MeasurableSet U) :
      (P.map (S n)) U = Measure.pi (fun _ : Fin (n + 1) ↦ μ)
        {y : Fin (n + 1) → ℝ | ((n + 1 : ℝ))⁻¹ * (∑ i, y i) ∈ U} := by
    let avg : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ ((n + 1 : ℝ))⁻¹ * ∑ i, y i
    have havg_meas : Measurable avg := by fun_prop
    let tup : Ω → Fin (n + 1) → ℝ := fun ω i ↦ X (i : ℕ) ω
    have htup_meas : ∀ i : Fin (n + 1), AEMeasurable (X (i : ℕ)) P :=
      fun i ↦ (hident (i : ℕ)).aemeasurable_fst
    have hpi_eq : P.map tup = Measure.pi (fun _ : Fin (n + 1) ↦ μ) :=
      ((hindep.precomp Fin.val_injective).map_fun_eq_pi_map htup_meas).trans
        (congrArg Measure.pi (funext fun i ↦ (hident (i : ℕ)).map_eq))
    have hcomp : S n = avg ∘ tup := by
      ext ω; simp only [S, avg, tup, Function.comp_apply]
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) (n + 1)]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable havg_meas.aemeasurable
      (AEMeasurable.of_eval htup_meas), hpi_eq, Measure.map_apply havg_meas hU]; rfl
  rw [EReal.neg_le, sInf_image, EReal.coe_ennreal_iInf]
  refine le_iInf fun x₀ ↦ ?_
  rw [EReal.coe_ennreal_iInf]; refine le_iInf fun hx₀G ↦ EReal.neg_le.mp ?_
  obtain ⟨δ, hδ, hball_G⟩ := Metric.isOpen_iff.mp hG x₀ hx₀G
  have h_id_map : cramerRate id μ x₀ = cramerRate (X 0) P x₀ :=
    congrFun (cramerRate_id_map hX0_meas) x₀
  refine h_id_map ▸ (general_ball_liminf_ge (μ := μ) x₀ hδ).trans (liminf_le_liminf ?_)
  exact Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (hlaw_avg n hG.measurableSet ▸
      measure_mono fun y hy ↦ hball_G (by simpa [Metric.mem_ball, Real.dist_eq] using hy)))
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (by positivity)))

/-- **Cramér's large deviation theorem** (`TauCeti.Probability.HasLDP`) for empirical averages of
i.i.d. real random variables whenever `0 ∈ interior (integrableExpSet (X 0) P)`. -/
theorem hasLDP_empiricalMean [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (h0 : 0 ∈ interior (integrableExpSet (X 0) P)) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω))
      (cramerRate (X 0) P) := by
  refine ⟨lowerSemicontinuous_cramerRate (X 0) P, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · rw [← sInf_image]
    simpa [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      le_liminf_empiricalMean_isOpen hindep hident hG
  · rw [← sInf_image]
    simpa [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      limsup_empiricalMean_isClosed_le hindep hident
        (integrable_of_mem_interior_integrableExpSet h0) hF

/-- **Cramér's large deviation theorem** when `∀ t : ℝ, Integrable (fun ω ↦ exp (t * X 0 ω)) P`. -/
theorem hasLDP_empiricalMean_of_forall_integrable_exp [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hexp : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * X 0 ω)) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω))
      (cramerRate (X 0) P) := by
  have huniv : integrableExpSet (X 0) P = univ := eq_univ_of_forall fun t ↦ hexp t
  exact hasLDP_empiricalMean hindep hident (by simp [huniv])

end CramerLDP

end ProbabilityTheory
