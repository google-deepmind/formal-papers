module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Exact-Constant Quantile Concentration and DKW Corollaries

This module establishes exact-constant finite-sample quantile concentration for empirical
distributions on `ℝ`, together with distribution-free Dvoretzky–Kiefer–Wolfowitz (DKW)
corollaries derived from `PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz`:

1. **Exact-Constant Finite-Sample Quantile Concentration (Hoeffding)**: for any Borel probability
   measure `Q` on `ℝ`, `β ∈ (0, 1)`, and two-sided quantile-slope bound `p_low > 0` around
   `q := Q.quantile β`, the empirical quantile deviates from `q` by more than `ε > 0` with
   probability at most `2 * exp (-2 * |κ| * ε ^ 2 * p_low ^ 2)` on `Measure.pi` and for i.i.d.
   samples, with mean-value slope helpers and confidence-level inversion.
2. **Distribution-Free Dvoretzky–Kiefer–Wolfowitz (DKW) Corollaries**: universal constants
   `ProbabilityTheory.dkwConst` (`exp 16`) and `ProbabilityTheory.dkwRate` (`3 / 128`) bounding
   `P {ε ≤ D_KS(P̂, Q)} ≤ dkwConst * exp (-dkwRate * |κ| * ε ^ 2)`, deduced directly from
   Massart's tight DKW–Massart inequality `2 * exp (-2 * |κ| * ε ^ 2)` in
   `PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz`.
3. **Concrete Uniform `[0, 1]` Specialization**: quantile separation and Hoeffding concentration on
   `volume.restrict (Set.Icc (0 : ℝ) 1)` (`p_low = 1`).

## Main declarations

- `ProbabilityTheory.cdf_sub_ge_of_deriv_ge`, `ProbabilityTheory.quantile_separation_of_cdf_sub_ge`,
  `ProbabilityTheory.quantile_separation_of_deriv_ge`,
  `ProbabilityTheory.mem_interior_of_cdf_pos_of_cdf_lt_one`,
  `ProbabilityTheory.quantile_separation_of_hasDerivAt_support`
- `ProbabilityTheory.measurable_empiricalQuantileOfFintype`,
  `ProbabilityTheory.measureReal_abs_empiricalQuantile_sub_gt_le`,
  `ProbabilityTheory.measureReal_abs_empiricalQuantile_iid_sub_gt_le`,
  `ProbabilityTheory.measureReal_abs_empiricalQuantile_iid_sub_gt_sqrt_log_le`
- `ProbabilityTheory.dkwConst`, `ProbabilityTheory.dkwConst_def`,
  `ProbabilityTheory.dkwConst_pos`, `ProbabilityTheory.one_le_dkwConst`,
  `ProbabilityTheory.dkwRate`, `ProbabilityTheory.dkwRate_def`, `ProbabilityTheory.dkwRate_pos`
- `ProbabilityTheory.isProbabilityMeasure_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.cdf_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_uniform_ge_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_iid_ge_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_iid_ge_sqrt_log_le`
- `ProbabilityTheory.continuous_cdf_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.hasDerivAt_cdf_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.quantile_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.quantile_separation_volume_restrict_Icc_zero_one`,
  `ProbabilityTheory.measureReal_abs_empiricalQuantile_uniform_sub_gt_le`

## References

- J. Shao, *Mathematical Statistics*, Springer (1999), §5.3 (finite-sample quantile concentration).
- A. Dvoretzky, J. Kiefer, and J. Wolfowitz, *Asymptotic minimax character of the sample
  distribution function and of the classical multinomial estimator*, Ann. Math. Statist. 27
  (1956), 642–669.
- P. Massart, *The tight constant in the Dvoretzky–Kiefer–Wolfowitz inequality*, Ann. Probab. 18
  (1990), no. 3, 1269–1283.
* Siyi Wang, Zifan Wang, Karl H. Johansson, *Risk-Averse Learning with Varying Risk Levels*,
  arXiv:2512.22986 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Exact-Constant Finite-Sample Quantile Concentration via Hoeffding -/

section QuantileSlopeHelpers

/-- Mean-value increment lower bound for a continuous CDF: if `cdf Q` is continuous and has
derivative at least `p_low` everywhere on `{y | 0 < cdf Q y ∧ cdf Q y < 1}`, then
`p_low * (y - x) ≤ cdf Q y - cdf Q x` whenever `x ≤ y`, `0 < cdf Q x`, and `cdf Q y < 1`. -/
theorem cdf_sub_ge_of_deriv_ge (Q : Measure ℝ) (hcont : Continuous (cdf Q)) {p_low : ℝ}
    (hderiv : ∀ y : ℝ, 0 < cdf Q y → cdf Q y < 1 →
      DifferentiableAt ℝ (cdf Q) y ∧ p_low ≤ deriv (cdf Q) y)
    {x y : ℝ} (hxy : x ≤ y) (hx : 0 < cdf Q x) (hy : cdf Q y < 1) :
    p_low * (y - x) ≤ cdf Q y - cdf Q x := by
  let D : Set ℝ := {z : ℝ | 0 < cdf Q z ∧ cdf Q z < 1}
  have hD_ord : D.OrdConnected := ⟨fun a ha b hb z hz ↦
    ⟨ha.1.trans_le (monotone_cdf Q hz.1), (monotone_cdf Q hz.2).trans_lt hb.2⟩⟩
  have hD_int : interior D = D := (isOpen_Ioo.preimage hcont).interior_eq
  exact hD_ord.convex.mul_sub_le_image_sub_of_le_deriv hcont.continuousOn
    (hD_int.symm ▸ fun z hz ↦ (hderiv z hz.1 hz.2).1.differentiableWithinAt)
    (hD_int.symm ▸ fun z hz ↦ (hderiv z hz.1 hz.2).2)
    x ⟨hx, (monotone_cdf Q hxy).trans_lt hy⟩ y ⟨hx.trans_le (monotone_cdf Q hxy), hy⟩ hxy

/-- Two-sided quantile separation from a pairwise CDF increment lower bound on
`{y | 0 < cdf Q y ∧ cdf Q y < 1}` when `cdf Q` is continuous. -/
theorem quantile_separation_of_cdf_sub_ge (Q : Measure ℝ) (hcont : Continuous (cdf Q))
    {β p_low : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hsep : ∀ x y : ℝ, x ≤ y → 0 < cdf Q x → cdf Q y < 1 → p_low * (y - x) ≤ cdf Q y - cdf Q x) :
    (∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β) ∧
      (∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y →
        p_low * (Q.quantile β - y) ≤ β - cdf Q y) := by
  have hq : cdf Q (Q.quantile β) = β := Measure.cdf_quantile Q hcont hβ.1 hβ.2
  refine ⟨fun y hqy hy1 ↦ ?_, fun y hyq hy0 ↦ ?_⟩
  · have h := hsep (Q.quantile β) y hqy.le (by rw [hq]; exact hβ.1) hy1; rwa [hq] at h
  · have h := hsep y (Q.quantile β) hyq.le hy0 (by rw [hq]; exact hβ.2); rwa [hq] at h

/-- Two-sided quantile separation around `Q.quantile β` for a continuous CDF whose derivative is
bounded below by `p_low` wherever `0 < cdf Q y < 1`. -/
theorem quantile_separation_of_deriv_ge (Q : Measure ℝ) (hcont : Continuous (cdf Q))
    {β p_low : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hderiv : ∀ y : ℝ, 0 < cdf Q y → cdf Q y < 1 →
      DifferentiableAt ℝ (cdf Q) y ∧ p_low ≤ deriv (cdf Q) y) :
    (∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β) ∧
      (∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y →
        p_low * (Q.quantile β - y) ≤ β - cdf Q y) :=
  quantile_separation_of_cdf_sub_ge Q hcont hβ fun _ _ hxy hx hy ↦
    cdf_sub_ge_of_deriv_ge Q hcont hderiv hxy hx hy

/-- Any point where a continuous probability CDF lies strictly between `0` and `1` lies in the
interior of any preconnected set carrying the full measure. -/
theorem mem_interior_of_cdf_pos_of_cdf_lt_one (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hcont : Continuous (cdf Q)) {s : Set ℝ} (hs : IsPreconnected s) (hQs : Q sᶜ = 0)
    {y : ℝ} (hy0 : 0 < cdf Q y) (hy1 : cdf Q y < 1) :
    y ∈ interior s := by
  have ha : ∃ a ∈ s, a < y := by
    by_contra! hle
    have hIic : Q (Set.Iic y) = 0 := (measure_congr
      (Iio_ae_eq_Iic' ((Measure.continuousAt_cdf_iff Q y).mp hcont.continuousAt))).symm.trans
      (measure_mono_null (t := sᶜ) (fun z hz hzs ↦ (hle z hzs).not_gt hz) hQs)
    have hcdf0 : cdf Q y = 0 := by simp [cdf_eq_real, Measure.real, hIic]
    linarith
  have hb : ∃ b ∈ s, y < b := by
    by_contra! hle
    have hIoi : Q (Set.Ioi y) = 0 :=
      measure_mono_null (t := sᶜ) (fun z hz hzs ↦ (hle z hzs).not_gt hz) hQs
    have hreal : Q.real (Set.Ioi y) = 0 := by simp [Measure.real, hIoi]
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hreal; linarith
  obtain ⟨a, ha_mem, hay⟩ := ha; obtain ⟨b, hb_mem, hyb⟩ := hb
  exact interior_mono (Set.Ioo_subset_Icc_self.trans (hs.ordConnected.out ha_mem hb_mem))
    (by rw [isOpen_Ioo.interior_eq]; exact ⟨hay, hyb⟩)

/-- Two-sided quantile separation around `Q.quantile β` from a derivative lower bound `p_low ≤ f y`
on the interior of a preconnected full-measure support `s`. -/
theorem quantile_separation_of_hasDerivAt_support (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hcont : Continuous (cdf Q)) {s : Set ℝ} (hs : IsPreconnected s) (hQs : Q sᶜ = 0)
    {β p_low : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (f : ℝ → ℝ)
    (hf : ∀ y ∈ interior s, HasDerivAt (cdf Q) (f y) y ∧ p_low ≤ f y) :
    (∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β) ∧
      (∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y →
        p_low * (Q.quantile β - y) ≤ β - cdf Q y) := by
  refine quantile_separation_of_deriv_ge Q hcont hβ fun y hy0 hy1 ↦ ?_
  obtain ⟨hderiv, hlow⟩ := hf y (mem_interior_of_cdf_pos_of_cdf_lt_one Q hcont hs hQs hy0 hy1)
  exact ⟨hderiv.differentiableAt, hderiv.deriv.symm ▸ hlow⟩

end QuantileSlopeHelpers

section HoeffdingQuantileConcentration

/-- For any nonempty finite index type `κ` and interior level `β ∈ (0, 1)`, the empirical quantile
`x ↦ (empiricalMeasureOfFintype x : Measure ℝ).quantile β` is Borel measurable on `κ → ℝ`. -/
theorem measurable_empiricalQuantileOfFintype {κ : Type*} [Fintype κ] [Nonempty κ]
    {β : ℝ} (_hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Measurable fun x : κ → ℝ ↦
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β :=
  (Measure.measurable_uncurry_quantile_probabilityMeasure.comp
    (measurable_id.prodMk measurable_const :
      Measurable fun P : ProbabilityMeasure ℝ ↦ (P, β))).comp
    TauCeti.Probability.measurable_empiricalMeasureOfFintype

private lemma measureReal_pi_sum_indicator_sub_cdf_ge_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (y sgn δ : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : κ ↦ Q).real {x : κ → ℝ | (Fintype.card κ : ℝ) * δ ≤
      ∑ i : κ, sgn * ((Set.Iic y).indicator (1 : ℝ → ℝ) (x i) - cdf Q y)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  let μ : Measure (κ → ℝ) := Measure.pi (fun _ : κ ↦ Q)
  let φ : ℝ → ℝ := fun z ↦ sgn * ((Set.Iic y).indicator (1 : ℝ → ℝ) z - cdf Q y)
  have hφ_meas : Measurable φ :=
    measurable_const.mul ((measurable_const.indicator measurableSet_Iic).sub_const _)
  let Z : κ → (κ → ℝ) → ℝ := fun i x ↦ φ (x i)
  let a : ℝ := if sgn = 1 then -cdf Q y else cdf Q y - 1
  let cSub : ℝ≥0 := (‖(a + 1) - a‖₊ / 2) ^ 2
  have hcSub_val : (cSub : ℝ) = 1 / 4 := by dsimp only [cSub]; rw [add_sub_cancel_left]; norm_num
  have hZ_mem : ∀ i : κ, ∀ x : κ → ℝ, Z i x ∈ Set.Icc a (a + 1) := fun i x ↦ by
    have hind : (Set.Iic y).indicator (1 : ℝ → ℝ) (x i) ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases hxi : x i ≤ y <;> simp [hxi]
    rcases hsgn with rfl | rfl
    · simp only [Z, φ, one_mul, a, ↓reduceIte, Set.mem_Icc]
      exact ⟨by linarith [hind.1], by linarith [hind.2]⟩
    · simp only [Z, φ, neg_mul, one_mul, a, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte,
        Set.mem_Icc]
      exact ⟨by linarith [hind.2], by linarith [hind.1]⟩
  have hZ_mean : ∀ i : κ, μ[Z i] = 0 := fun i ↦ by
    rw [show μ[Z i] = ∫ z, φ z ∂Q by rw [← (measurePreserving_eval (fun _ : κ ↦ Q) i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable hφ_meas.aestronglyMeasurable]]
    have hind_int : Integrable (fun z ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) z) Q :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    dsimp only [φ]; rw [integral_const_mul, integral_sub hind_int (integrable_const _),
      integral_indicator_one measurableSet_Iic, integral_const, probReal_univ, smul_eq_mul,
      one_mul, ← cdf_eq_real]; simp
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (iIndepFun_pi fun _ ↦
    hφ_meas.aemeasurable) (s := Finset.univ) (fun i _ ↦
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hφ_meas.comp
        (measurable_pi_apply i)).aemeasurable (ae_of_all μ (hZ_mem i)) (hZ_mean i))
    (ε := (Fintype.card κ : ℝ) * δ) (mul_nonneg hcard_pos.le hδ)).trans_eq ?_
  congr 1; rw [show (↑(∑ _i : κ, cSub) : ℝ) = (Fintype.card κ : ℝ) / 4 by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
      hcSub_val]; ring]
  field_simp [hcard_pos.ne']; ring

private lemma ae_pi_eval_mem {κ : Type*} [Fintype κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {s : Set ℝ} (hs : MeasurableSet s) (hQ : Q s = 0) :
    ∀ᵐ x ∂(Measure.pi fun _ : κ ↦ Q), ∀ i : κ, x i ∉ s := by
  rw [ae_all_iff]; intro i
  have hnull : (Measure.pi fun _ : κ ↦ Q) ((fun x : κ → ℝ ↦ x i) ⁻¹' s) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply i) hs,
      (measurePreserving_eval (fun _ : κ ↦ Q) i).map_eq, hQ]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx using hx

private lemma sum_sgn_indicator_sub_eq {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (y c sgn : ℝ) :
    ∑ i : κ, sgn * ((Set.Iic y).indicator (1 : ℝ → ℝ) (x i) - c) =
      (Fintype.card κ : ℝ) * (sgn * (empiricalCdfOfFintype x y - c)) := by
  have hne : (Fintype.card κ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [empiricalCdfOfFintype_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; field_simp [hne]

private lemma measureReal_empiricalQuantile_upper_gt_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {β p_low ε : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p_low) (hε : 0 < ε)
    (hup : ∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β) :
    (Measure.pi fun _ : κ ↦ Q).real {x : κ → ℝ | Q.quantile β + ε <
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2 * p_low ^ 2) := by
  let q : ℝ := Q.quantile β
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  by_cases h1 : cdf Q (q + ε) < 1
  · have hsep := hup (q + ε) (by linarith) h1
    have hsub : {x : κ → ℝ | q + ε < (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure ℝ).quantile β} ⊆ {x : κ → ℝ | (Fintype.card κ : ℝ) * (p_low * ε) ≤ ∑ i : κ,
        (-1 : ℝ) * ((Set.Iic (q + ε)).indicator (1 : ℝ → ℝ) (x i) - cdf Q (q + ε))} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [Measure.lt_quantile_iff _ hβ.1 hβ.2, ← empiricalCdfOfFintype_def] at hx
      rw [sum_sgn_indicator_sub_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hcard_pos.le
    refine (measureReal_mono hsub).trans ((measureReal_pi_sum_indicator_sub_cdf_ge_le (κ := κ) Q
      (q + ε) (-1) (p_low * ε) (Or.inr rfl) (mul_nonneg hp.le hε.le)).trans_eq ?_); congr 1; ring
  · have hIoi : Q (Set.Ioi (q + ε)) = 0 := (measureReal_eq_zero_iff).mp (by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
        le_antisymm (cdf_le_one Q _) (not_lt.mp h1), sub_self])
    suffices (Measure.pi fun _ : κ ↦ Q).real {x : κ → ℝ | q + ε <
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β} = 0 by
      rw [this]; exact (Real.exp_pos _).le
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (ae_pi_eval_mem Q measurableSet_Ioi hIoi))
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, not_forall, not_lt] at hx ⊢
    rw [Measure.lt_quantile_iff _ hβ.1 hβ.2, ← empiricalCdfOfFintype_def,
      empiricalCdfOfFintype_apply] at hx
    by_contra! hall
    rw [(Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (Set.mem_Iic.mpr (hall i)) _).trans
      (by simp : ∑ _i : κ, (1 : ℝ) = Fintype.card κ), inv_mul_cancel₀ hcard_pos.ne'] at hx
    linarith [hβ.2]

private lemma measureReal_empiricalQuantile_lower_lt_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {β p_low ε : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p_low) (hε : 0 < ε)
    (hlo : ∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y → p_low * (Q.quantile β - y) ≤ β - cdf Q y) :
    (Measure.pi fun _ : κ ↦ Q).real {x : κ → ℝ |
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β <
        Q.quantile β - ε} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2 * p_low ^ 2) := by
  let q : ℝ := Q.quantile β
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  by_cases h0 : 0 < cdf Q (q - ε)
  · have hsep := hlo (q - ε) (by linarith) h0
    have hsub : {x : κ → ℝ | (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure ℝ).quantile β < q - ε} ⊆ {x : κ → ℝ | (Fintype.card κ : ℝ) * (p_low * ε) ≤
        ∑ i : κ, (1 : ℝ) * ((Set.Iic (q - ε)).indicator (1 : ℝ → ℝ) (x i) - cdf Q (q - ε))} := by
      intro x hx; simp only [Set.mem_ofPred_eq] at hx ⊢
      have hxle := (Measure.quantile_le_iff _ hβ.1 hβ.2).mp hx.le
      rw [← empiricalCdfOfFintype_def] at hxle
      rw [sum_sgn_indicator_sub_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hcard_pos.le
    refine (measureReal_mono hsub).trans ((measureReal_pi_sum_indicator_sub_cdf_ge_le (κ := κ) Q
      (q - ε) 1 (p_low * ε) (Or.inl rfl) (mul_nonneg hp.le hε.le)).trans_eq ?_); congr 1; ring
  · have hIic : Q (Set.Iic (q - ε)) = 0 := (measureReal_eq_zero_iff).mp (by
      rw [← cdf_eq_real, le_antisymm (not_lt.mp h0) (cdf_nonneg Q _)])
    suffices (Measure.pi fun _ : κ ↦ Q).real {x : κ → ℝ |
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β < q - ε} = 0 by
      rw [this]; exact (Real.exp_pos _).le
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (ae_pi_eval_mem Q measurableSet_Iic hIic))
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, not_forall, not_not] at hx ⊢
    have hxle := (Measure.quantile_le_iff _ hβ.1 hβ.2).mp hx.le
    rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply] at hxle
    by_contra! hall
    have hsum0 : ∑ i : κ, (Set.Iic (q - ε)).indicator (1 : ℝ → ℝ) (x i) = 0 :=
      (Finset.sum_congr rfl fun i _ ↦
        Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr (hall i))) _).trans (by simp)
    rw [hsum0, mul_zero] at hxle; linarith [hβ.1]

/-- **Exact-constant finite-sample quantile (VaR) concentration via Hoeffding (product form)**:
for any probability measure `Q` on `ℝ`, level `β ∈ (0, 1)`, positive slope lower bound `p_low > 0`
satisfying the two-sided quantile-separation conditions around `q := Q.quantile β`, and `ε > 0`,
`Q^κ {x | ε < |(empiricalMeasureOfFintype x).quantile β - Q.quantile β|} ≤
  2 * exp (-2 * |κ| * ε² * p_low²)`. -/
theorem measureReal_abs_empiricalQuantile_sub_gt_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {β p_low ε : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p_low) (hε : 0 < ε)
    (hup : ∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β)
    (hlo : ∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y → p_low * (Q.quantile β - y) ≤ β - cdf Q y) :
    (Measure.pi fun _ : κ ↦ Q).real {x : κ → ℝ | ε <
      |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β -
        Q.quantile β|} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2 * p_low ^ 2) := by
  let μ : Measure (κ → ℝ) := Measure.pi (fun _ : κ ↦ Q)
  have hunion : {x : κ → ℝ | ε < |(TauCeti.Probability.empiricalMeasureOfFintype x :
      Measure ℝ).quantile β - Q.quantile β|} ⊆ {x : κ → ℝ | Q.quantile β + ε <
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β} ∪ {x : κ → ℝ |
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β <
        Q.quantile β - ε} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    exact (lt_abs.mp hx).imp (fun h ↦ by linarith) (fun h ↦ by linarith)
  have h_up := measureReal_empiricalQuantile_upper_gt_le (κ := κ) Q hβ hp hε hup
  have h_lo := measureReal_empiricalQuantile_lower_lt_le (κ := κ) Q hβ hp hε hlo
  exact ((measureReal_mono hunion).trans (measureReal_union_le _ _)).trans (by linarith)

private lemma iid_map_pi_eq {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype κ] [Nonempty κ] {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q) :
    IsProbabilityMeasure Q ∧ P.map (fun ω i ↦ X i ω) = Measure.pi fun _ : κ ↦ Q := by
  refine ⟨?_, ?_⟩
  · rw [← hmap (Classical.arbitrary κ)]
    exact (Measure.isProbabilityMeasure_map_iff (hX _).aemeasurable).mpr inferInstance
  · rw [h_indep.map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable]
    exact congrArg Measure.pi (funext hmap)

/-- **Exact-constant finite-sample quantile concentration for i.i.d. random variables**:
for mutually independent measurable random variables `X : κ → Ω → ℝ` with common law `Q`,
`P {ω | ε < |(empiricalMeasureOfFintype (fun i ↦ X i ω)).quantile β - Q.quantile β|} ≤
  2 * exp (-2 * |κ| * ε ^ 2 * p_low ^ 2)`. -/
theorem measureReal_abs_empiricalQuantile_iid_sub_gt_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    {β p_low ε : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p_low) (hε : 0 < ε)
    (hup : ∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β)
    (hlo : ∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y → p_low * (Q.quantile β - y) ≤ β - cdf Q y) :
    P.real {ω | ε <
      |(TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ).quantile β -
        Q.quantile β|} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2 * p_low ^ 2) := by
  obtain ⟨hQ_prob, hpi⟩ := iid_map_pi_eq h_indep hX hmap
  have hmeas_S : MeasurableSet {x : κ → ℝ | ε < |(TauCeti.Probability.empiricalMeasureOfFintype x :
      Measure ℝ).quantile β - Q.quantile β|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((measurable_empiricalQuantileOfFintype hβ).sub_const (Q.quantile β)))
  rw [← show (fun ω (i : κ) ↦ X i ω) ⁻¹' {x : κ → ℝ | ε <
      |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β - Q.quantile β|} =
      {ω | ε < |(TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) :
        Measure ℝ).quantile β - Q.quantile β|} from rfl,
    ← map_measureReal_apply (measurable_pi_iff.mpr hX) hmeas_S, hpi]
  exact measureReal_abs_empiricalQuantile_sub_gt_le Q hβ hp hε hup hlo

/-- **Confidence-level Hoeffding quantile concentration**: for any `0 < γ ≤ 2`, setting
`ε = √(log (2 / γ)) / (p_low * √(2 * |κ|))` gives quantile deviation exceeding `ε` with
probability at most `γ`. -/
theorem measureReal_abs_empiricalQuantile_iid_sub_gt_sqrt_log_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    {β p_low γ : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p_low)
    (hγ0 : 0 < γ) (hγ2 : γ ≤ 2)
    (hup : ∀ y : ℝ, Q.quantile β < y → cdf Q y < 1 → p_low * (y - Q.quantile β) ≤ cdf Q y - β)
    (hlo : ∀ y : ℝ, y < Q.quantile β → 0 < cdf Q y → p_low * (Q.quantile β - y) ≤ β - cdf Q y) :
    P.real {ω | Real.sqrt (Real.log (2 / γ)) / (p_low * Real.sqrt (2 * (Fintype.card κ : ℝ))) <
      |(TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ).quantile β -
        Q.quantile β|} ≤ γ := by
  rcases eq_or_lt_of_le hγ2 with rfl | hγ_lt
  · exact measureReal_le_one.trans (by norm_num)
  · have hlog_pos : 0 < Real.log (2 / γ) := Real.log_pos ((one_lt_div hγ0).mpr hγ_lt)
    have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    let ε : ℝ := Real.sqrt (Real.log (2 / γ)) / (p_low * Real.sqrt (2 * (Fintype.card κ : ℝ)))
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    refine (measureReal_abs_empiricalQuantile_iid_sub_gt_le
      h_indep hX hmap hβ hp hε_pos hup hlo).trans_eq ?_
    have hsq : ε ^ 2 = Real.log (2 / γ) / (p_low ^ 2 * (2 * (Fintype.card κ : ℝ))) := by
      dsimp only [ε]; rw [div_pow, mul_pow, Real.sq_sqrt hlog_pos.le, Real.sq_sqrt (by positivity)]
    rw [show -2 * (Fintype.card κ : ℝ) * ε ^ 2 * p_low ^ 2 = Real.log (γ / 2) by
      rw [hsq, show -2 * (Fintype.card κ : ℝ) * (Real.log (2 / γ) /
          (p_low ^ 2 * (2 * (Fintype.card κ : ℝ)))) * p_low ^ 2 = -Real.log (2 / γ) by
        field_simp [hcard_pos.ne', hp.ne'], ← Real.log_inv, inv_div],
      Real.exp_log (div_pos hγ0 zero_lt_two)]; ring

end HoeffdingQuantileConcentration

/-! ### 2. Distribution-Free DKW Exponential Concentration Corollaries -/

section DkwConstants

/-- Universal prefactor `exp 16` in the weakened Dvoretzky–Kiefer–Wolfowitz corollary bound
(exceeding Massart's sharp prefactor `2`). -/
@[expose] def dkwConst : ℝ := Real.exp 16

/-- Unfolding identity for `ProbabilityTheory.dkwConst`. -/
lemma dkwConst_def : dkwConst = Real.exp 16 := rfl

/-- Positivity of `ProbabilityTheory.dkwConst`. -/
theorem dkwConst_pos : 0 < dkwConst := by rw [dkwConst_def]; exact Real.exp_pos 16

/-- `ProbabilityTheory.dkwConst` is at least `1`. -/
theorem one_le_dkwConst : 1 ≤ dkwConst := by rw [dkwConst_def]; exact Real.one_le_exp (by norm_num)

/-- Universal exponential rate `3 / 128` in the weakened Dvoretzky–Kiefer–Wolfowitz corollary
bound (below Massart's sharp rate `2`). -/
@[expose] def dkwRate : ℝ := 3 / 128

/-- Unfolding identity for `ProbabilityTheory.dkwRate`. -/
lemma dkwRate_def : dkwRate = 3 / 128 := rfl

/-- Positivity of `ProbabilityTheory.dkwRate`. -/
theorem dkwRate_pos : 0 < dkwRate := by rw [dkwRate_def]; norm_num

end DkwConstants

section DkwUniformAndGeneral

/-- The uniform measure on `[0, 1]`, `volume.restrict (Set.Icc (0 : ℝ) 1)`, is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- Exact CDF formula for `volume.restrict (Set.Icc (0 : ℝ) 1)`: `cdf U t = max 0 (min t 1)`. -/
theorem cdf_volume_restrict_Icc_zero_one (t : ℝ) :
    cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) t = max 0 (min t 1) := by
  have hprob := isProbabilityMeasure_volume_restrict_Icc_zero_one
  rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic,
    show Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (min t 1) by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]; tauto,
    Real.volume_Icc, sub_zero]
  rcases le_total 0 (min t 1) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]

private lemma two_mul_exp_le_dkwConst_mul_exp {n ε : ℝ} (hn : 0 ≤ n) :
    2 * Real.exp (-2 * n * ε ^ 2) ≤ dkwConst * Real.exp (-dkwRate * n * ε ^ 2) := by
  have hconst : (2 : ℝ) ≤ dkwConst := by
    rw [dkwConst_def]; linarith [Real.add_one_le_exp (16 : ℝ)]
  have hrate : dkwRate ≤ 2 := by rw [dkwRate_def]; norm_num
  have hexp : -2 * n * ε ^ 2 ≤ -dkwRate * n * ε ^ 2 := by
    have hnn : 0 ≤ n * ε ^ 2 := mul_nonneg hn (sq_nonneg ε)
    nlinarith
  exact mul_le_mul hconst (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le dkwConst_pos.le

/-- **Distribution-free DKW inequality for general i.i.d. random variables** (weakened corollary
of `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_ge_le`): for mutually independent
measurable real random variables `X : κ → Ω → ℝ` with common law `Q` on `(Ω, P)` and any `ε ≥ 0`,
`P {ω | ε ≤ D_KS(P̂_{X(ω)}, Q)} ≤ dkwConst * exp (-dkwRate * |κ| * ε ^ 2)`. -/
theorem measureReal_kolmogorovSmirnovDist_iid_ge_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      dkwConst * Real.exp (-dkwRate * (Fintype.card κ : ℝ) * ε ^ 2) := by
  obtain ⟨hQ_prob, _⟩ := iid_map_pi_eq h_indep hX hmap
  exact (measureReal_kolmogorovSmirnovDist_ge_le hX hmap h_indep hε).trans
    (two_mul_exp_le_dkwConst_mul_exp (Nat.cast_nonneg _))

/-- **Distribution-free Dvoretzky–Kiefer–Wolfowitz (DKW) inequality on `Measure.pi`** (weakened
corollary of `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_ge_le`): for any Borel
probability measure `Q` on `ℝ`, any nonempty finite index type `κ`, and any `ε ≥ 0`,
`Q^κ {x | ε ≤ D_KS(P̂_x, Q)} ≤ dkwConst * exp (-dkwRate * |κ| * ε ^ 2)`. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      dkwConst * Real.exp (-dkwRate * (Fintype.card κ : ℝ) * ε ^ 2) :=
  measureReal_kolmogorovSmirnovDist_iid_ge_le
    (iIndepFun_pi fun _ ↦ aemeasurable_id) measurable_pi_apply
    (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ Q) i).map_eq) hε

/-- **Uniform `[0, 1]` DKW inequality** (weakened corollary of
`ProbabilityTheory.measureReal_kolmogorovSmirnovDist_ge_le`): for any nonempty finite index type
`κ` and `ε ≥ 0`, under the product uniform measure on `[0, 1]^κ`,
`P {u | ε ≤ D_KS(P̂_u, U_{[0,1]})} ≤ dkwConst * exp (-dkwRate * |κ| * ε ^ 2)`. -/
theorem measureReal_kolmogorovSmirnovDist_uniform_ge_le
    {κ : Type*} [Fintype κ] [Nonempty κ] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
      {u : κ → ℝ | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
        (volume.restrict (Set.Icc (0 : ℝ) 1))} ≤
      dkwConst * Real.exp (-dkwRate * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  exact measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le _ hε


/-- **Confidence-level DKW inequality for i.i.d. random variables**:
for `0 < γ ≤ dkwConst`, setting `ε = √(log (dkwConst / γ) / (dkwRate * |κ|))` yields
`P {ω | ε ≤ D_KS(P̂_{X(ω)}, Q)} ≤ γ`. -/
theorem measureReal_kolmogorovSmirnovDist_iid_ge_sqrt_log_le
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {Q : Measure ℝ} {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = Q)
    {γ : ℝ} (hγ0 : 0 < γ) (hγc : γ ≤ dkwConst) :
    P.real {ω | Real.sqrt (Real.log (dkwConst / γ) / (dkwRate * (Fintype.card κ : ℝ))) ≤
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤ γ := by
  have hlog_nn : 0 ≤ Real.log (dkwConst / γ) := Real.log_nonneg ((one_le_div hγ0).mpr hγc)
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hrad_nn : 0 ≤ Real.log (dkwConst / γ) / (dkwRate * (Fintype.card κ : ℝ)) :=
    div_nonneg hlog_nn (mul_nonneg dkwRate_pos.le hcard_pos.le)
  let ε : ℝ := Real.sqrt (Real.log (dkwConst / γ) / (dkwRate * (Fintype.card κ : ℝ)))
  refine (measureReal_kolmogorovSmirnovDist_iid_ge_le h_indep hX hmap (ε := ε)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [show -dkwRate * (Fintype.card κ : ℝ) * ε ^ 2 = Real.log (γ / dkwConst) by
    rw [show -dkwRate * (Fintype.card κ : ℝ) * ε ^ 2 =
        -(dkwRate * (Fintype.card κ : ℝ)) * ε ^ 2 by ring, Real.sq_sqrt hrad_nn,
      show -(dkwRate * (Fintype.card κ : ℝ)) *
        (Real.log (dkwConst / γ) / (dkwRate * (Fintype.card κ : ℝ))) =
        -Real.log (dkwConst / γ) by field_simp [dkwRate_pos.ne', hcard_pos.ne'],
      ← Real.log_inv, inv_div], Real.exp_log (div_pos hγ0 dkwConst_pos)]
  field_simp [dkwConst_pos.ne']

end DkwUniformAndGeneral

/-! ### 3. Concrete `[Nontrivial]` Uniform `[0, 1]` Instantiation and Witness -/

section UniformWitness

/-- The CDF of `volume.restrict (Set.Icc (0 : ℝ) 1)` is continuous on `ℝ`. -/
theorem continuous_cdf_volume_restrict_Icc_zero_one :
    Continuous (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  rw [show cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) = fun t : ℝ ↦ max 0 (min t 1) from
    funext cdf_volume_restrict_Icc_zero_one]
  exact continuous_const.max (continuous_id.min continuous_const)

/-- On the open unit interval `(0, 1)`, the CDF of `volume.restrict (Set.Icc (0 : ℝ) 1)` has
derivative `1`. -/
theorem hasDerivAt_cdf_volume_restrict_Icc_zero_one {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) 1 y := by
  refine (hasDerivAt_id y).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  rw [cdf_volume_restrict_Icc_zero_one, min_eq_left hz.2.le, max_eq_right hz.1.le, id_eq]

/-- For every interior level `β ∈ (0, 1)`, the quantile of `volume.restrict (Set.Icc (0 : ℝ) 1)`
equals `β`. -/
theorem quantile_volume_restrict_Icc_zero_one {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).quantile β = β := by
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Measure.quantile_le_iff _ hβ.1 hβ.2, cdf_volume_restrict_Icc_zero_one]
  exact ⟨fun h ↦ (le_max_iff.mp h).elim (fun h0 ↦ absurd h0 hβ.1.not_ge)
    (fun h1 ↦ (le_min_iff.mp h1).1), fun h ↦ le_max_of_le_right (le_min h hβ.2.le)⟩

/-- The uniform distribution `volume.restrict (Set.Icc (0 : ℝ) 1)` satisfies the two-sided
quantile separation condition with optimal slope lower bound `p_low = 1`. -/
theorem quantile_separation_volume_restrict_Icc_zero_one {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ y : ℝ, (volume.restrict (Set.Icc (0 : ℝ) 1)).quantile β < y →
        cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) y < 1 →
        1 * (y - (volume.restrict (Set.Icc (0 : ℝ) 1)).quantile β) ≤
          cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) y - β) ∧
      (∀ y : ℝ, y < (volume.restrict (Set.Icc (0 : ℝ) 1)).quantile β →
        0 < cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) y →
        1 * ((volume.restrict (Set.Icc (0 : ℝ) 1)).quantile β - y) ≤
          β - cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) y) := by
  have hprob := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have hsupp : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  exact quantile_separation_of_hasDerivAt_support (volume.restrict (Set.Icc (0 : ℝ) 1))
    continuous_cdf_volume_restrict_Icc_zero_one isPreconnected_Icc hsupp hβ (fun _ ↦ 1)
    fun y hy ↦ ⟨hasDerivAt_cdf_volume_restrict_Icc_zero_one (by rwa [interior_Icc] at hy), le_rfl⟩

/-- Exact-constant Hoeffding quantile concentration instantiated on the uniform `[0, 1]` law
with `p_low = 1`. -/
theorem measureReal_abs_empiricalQuantile_uniform_sub_gt_le
    {κ : Type*} [Fintype κ] [Nonempty κ] {β ε : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    (Measure.pi fun _ : κ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
      {x : κ → ℝ | ε <
        |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile β - β|} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have hprob := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have hsep := quantile_separation_volume_restrict_Icc_zero_one hβ
  simpa only [quantile_volume_restrict_Icc_zero_one hβ, one_pow, mul_one] using
    measureReal_abs_empiricalQuantile_sub_gt_le
      (κ := κ) (volume.restrict (Set.Icc (0 : ℝ) 1)) hβ zero_lt_one hε hsep.1 hsep.2

/-- **Concrete `[Nontrivial]` witness for both quantile Hoeffding concentration and DKW**:
on the nontrivial space `Fin 2 → ℝ` with product uniform `[0, 1]` law (`p_low = 1`, `β = 1 / 2`,
`ε = 1 / 4`), both tail events have strictly positive probability (`≥ 1 / 64 > 0`) and satisfy
the exact Hoeffding quantile concentration bound `2 * exp (-1 / 4)` and the distribution-free
DKW bound `dkwConst * exp (-dkwRate / 8)`. -/
private theorem exists_nontrivial_dkw_quantile_witness :
    Nontrivial ℝ ∧
      0 < (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {x : Fin 2 → ℝ | (1 / 4 : ℝ) <
          |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile (1 / 2) -
            1 / 2|} ∧
      (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {x : Fin 2 → ℝ | (1 / 4 : ℝ) <
          |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile (1 / 2) -
            1 / 2|} ≤
        2 * Real.exp (-2 * (Fintype.card (Fin 2) : ℝ) * (1 / 4 : ℝ) ^ 2) ∧
      0 < (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {x : Fin 2 → ℝ | (1 / 4 : ℝ) ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
          (volume.restrict (Set.Icc (0 : ℝ) 1))} ∧
      (Measure.pi fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {x : Fin 2 → ℝ | (1 / 4 : ℝ) ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
          (volume.restrict (Set.Icc (0 : ℝ) 1))} ≤
        dkwConst * Real.exp (-dkwRate * (Fintype.card (Fin 2) : ℝ) * (1 / 4 : ℝ) ^ 2) := by
  let U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob := isProbabilityMeasure_volume_restrict_Icc_zero_one
  let box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) (1 / 8)
  have hbox_pos : 0 < (Measure.pi fun _ : Fin 2 ↦ U).real box := by
    have hU_Ioo : U (Set.Ioo (0 : ℝ) (1 / 8)) = ENNReal.ofReal (1 / 8) := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by norm_num))),
        Real.volume_Ioo, sub_zero]
    rw [measureReal_def, Measure.pi_pi]; simp only [hU_Ioo, Finset.prod_const, Finset.card_fin]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hcdf_one : ∀ x : Fin 2 → ℝ, x ∈ box →
      cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) (1 / 8) = 1 := by
    intro x hx; simp only [box, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo] at hx
    rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply,
      show ∑ i : Fin 2, (Set.Iic (1 / 8 : ℝ)).indicator (1 : ℝ → ℝ) (x i) = 2 from
        (Finset.sum_congr rfl fun i _ ↦
          Set.indicator_of_mem (Set.mem_Iic.mpr (hx i).2.le) _).trans (by simp),
      Fintype.card_fin]; norm_num
  refine ⟨inferInstance, hbox_pos.trans_le (measureReal_mono fun x hx ↦ ?_),
    measureReal_abs_empiricalQuantile_uniform_sub_gt_le ⟨by norm_num, by norm_num⟩ (by norm_num),
    hbox_pos.trans_le (measureReal_mono fun x hx ↦ ?_),
    measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le U (by norm_num)⟩
  · simp only [Set.mem_ofPred_eq]
    have hq_le : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile (1 / 2) ≤
        1 / 8 :=
      (Measure.quantile_le_iff _ (t := 1 / 2) (by norm_num) (by norm_num)).mpr
        (by rw [hcdf_one x hx]; norm_num)
    exact lt_abs.mpr (Or.inr (by linarith))
  · simp only [Set.mem_ofPred_eq]
    have hU : cdf U (1 / 8) = 1 / 8 := by rw [cdf_volume_restrict_Icc_zero_one]; norm_num
    have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) U (1 / 8)
    rw [hcdf_one x hx, hU] at hle
    exact (by norm_num : (1 / 4 : ℝ) ≤ |1 - 1 / 8|).trans hle

end UniformWitness

end ProbabilityTheory
