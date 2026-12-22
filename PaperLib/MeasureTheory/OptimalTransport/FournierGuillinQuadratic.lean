module

public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.MeasureTheory.OptimalTransport.DyadicMultiscale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture
import TauCeti.MeasureTheory.OptimalTransport.Cost.Partition
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable

/-!
# Quadratic Empirical Wasserstein Convergence in Two Dimensions

Quantitative non-asymptotic convergence rates for the expected squared $2$-Wasserstein distance
between a probability measure $\mu$ on $\mathbb{R}^2$ and its empirical measure $\mu_N$ across all
moment regimes $q > 2$ (Fournier and Guillin, 2015, Theorem 1 for $p = d = 2$), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Integrability & Dirac witness**: `MeasureTheory.integrable_wassersteinEDist_two_sq_empirical`,
  `MeasureTheory.integral_wassersteinEDist_two_sq_empirical_dirac`.
- **Planar dyadic shell $W_2^2$ inequality**:
  `MeasureTheory.wassersteinEDist_two_sq_le_fournierGuillin_dyadic`.
- **Moment regimes ($q > 4$, $q = 4$, $2 < q < 4$) & convergence to $0$**:
  `MeasureTheory.exists_integral_wassersteinEDist_two_sq_empirical_le_of_four_lt`,
  `MeasureTheory.exists_integral_wassersteinEDist_two_sq_empirical_le_of_eq_four`,
  `MeasureTheory.exists_integral_wassersteinEDist_two_sq_empirical_le_of_lt_four`,
  `MeasureTheory.tendsto_integral_wassersteinEDist_two_sq_empirical_zero`.
- **Sharpness at $q = 5 / 2$**:
  `MeasureTheory.exists_not_fournierGuillin_twoDim_sqrtN_log_of_moment_five_halves`.

## References

* Wataru Nozawa, *Mean-Field Analysis and Optimal Control of a Dynamic Rating and Matchmaking
  System*, arXiv:2512.22038 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Integrability and Dirac witness -/

section IntegrabilityAndDirac

private lemma edist_sq_le_two_mul_enorm_sq {E : Type*} [NormedAddCommGroup E] (x y : E) :
    edist x y ^ (2 : ℝ) ≤ 2 * ‖x‖ₑ ^ (2 : ℝ) + 2 * ‖y‖ₑ ^ (2 : ℝ) := by
  have hreal : dist x y ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    rw [dist_eq_norm]
    have h2 : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two, edist_dist,
    ← ENNReal.ofReal_pow dist_nonneg, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg x), ← ENNReal.ofReal_pow (norm_nonneg y),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma wassersteinEDist_two_sq_le_two_mul_moments {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    TauCeti.wassersteinEDist 2 α β ^ (2 : ℝ) ≤
      2 * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂α) + 2 * (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂β) := by
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral (X := E) measurable_edist
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (⟨by simp, by simp⟩ : TauCeti.IsCoupling (α.prod β) α β)
  simp only [ENNReal.toReal_ofNat] at hle
  have hm1 : Measurable fun z : E × E ↦ ‖z.1‖ₑ ^ (2 : ℝ) :=
    (measurable_eNorm.comp measurable_fst).pow_const _
  have hm2 : Measurable fun z : E × E ↦ ‖z.2‖ₑ ^ (2 : ℝ) :=
    (measurable_eNorm.comp measurable_snd).pow_const _
  refine hle.trans ?_
  calc ∫⁻ z : E × E, edist z.1 z.2 ^ (2 : ℝ) ∂(α.prod β)
      ≤ ∫⁻ z : E × E, (2 * ‖z.1‖ₑ ^ (2 : ℝ) + 2 * ‖z.2‖ₑ ^ (2 : ℝ)) ∂(α.prod β) :=
        lintegral_mono fun z ↦ edist_sq_le_two_mul_enorm_sq z.1 z.2
    _ = 2 * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂α) + 2 * (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂β) := by
        rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul _ hm1,
          lintegral_const_mul _ hm2, lintegral_prod _ hm1.aemeasurable,
          lintegral_prod _ hm2.aemeasurable]
        simp [lintegral_const, measure_univ]

/-- Integrability of `x ↦ W₂(μ_N(x), μ) ^ 2` under the i.i.d. product measure `μ ^ ⊗ι` whenever
`μ` has finite second moment. -/
theorem integrable_wassersteinEDist_two_sq_empirical {E : Type*} [NormedAddCommGroup E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ)
    {ι : Type*} [Fintype ι] [Nonempty ι] :
    Integrable
      (fun x : ι → E ↦
        (TauCeti.wassersteinEDist 2
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) μ).toReal ^ 2)
      (Measure.pi fun _ : ι ↦ μ) := by
  have hm_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, id_eq] using
      hμ.memLp_id.integrable_norm_rpow (by norm_num) (by norm_num)
  have hmeas : Measurable fun x : ι → E ↦
      (TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) μ).toReal ^ 2 := by
    have hcomm : (fun x : ι → E ↦ (TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) μ).toReal ^ 2) =
        fun x : ι → E ↦ (TauCeti.wassersteinEDist 2 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal ^ 2 :=
      funext fun x ↦ by rw [TauCeti.wassersteinEDist_comm (hd := measurable_edist)]
    rw [hcomm]
    exact ((TauCeti.measurable_wassersteinEDist 2).comp
      (measurable_const (a := (⟨μ, inferInstance⟩ : ProbabilityMeasure E)).prodMk
        TauCeti.Probability.measurable_empiricalMeasureOfFintype)).ennreal_toReal.pow_const 2
  let M : ℝ := ∫ y : E, ‖y‖ ^ 2 ∂μ
  let g : (ι → E) → ℝ := fun x ↦ 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖x i‖ ^ 2) + 2 * M
  have hg_int : Integrable g (Measure.pi fun _ : ι ↦ μ) :=
    (((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_comp_eval (i := i) hm_sq).const_mul _).const_mul 2).add (integrable_const _)
  refine hg_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) =
      ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖x i‖ ^ 2) := by
    rw [TauCeti.Probability.lintegral_empiricalMeasureOfFintype (measurable_eNorm.pow_const _),
      show ((Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) by
        rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast],
      show ∑ i : ι, ‖x i‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∑ i : ι, ‖x i‖ ^ 2) by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)],
      ← ENNReal.ofReal_mul (by positivity)]
  have h2 : ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal M := by
    simp_rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact (ofReal_integral_eq_lintegral_ofReal hm_sq (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  have hsum0 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖x i‖ ^ 2 :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hbound : TauCeti.wassersteinEDist 2
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) μ ^ (2 : ℝ) ≤
      ENNReal.ofReal (g x) :=
    (wassersteinEDist_two_sq_le_two_mul_moments _ μ).trans_eq (by
      rw [h1, h2, show (2 : ℝ≥0∞) =
        ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)])
  have hfin : TauCeti.wassersteinEDist 2
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) μ ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hbound
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hbound)
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound

/-- **Positive Dirac witness:** for any `a : E` and nonempty finite sample size `ι`, the expected
squared $2$-Wasserstein distance between the empirical measure of i.i.d. draws from
`Measure.dirac a` and `Measure.dirac a` is identically `0`. -/
theorem integral_wassersteinEDist_two_sq_empirical_dirac {E : Type*} [PseudoEMetricSpace E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : E) :
    ∫ x : ι → E,
        (TauCeti.wassersteinEDist 2
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) (Measure.dirac a)).toReal ^
          2
      ∂(Measure.pi fun _ : ι ↦ Measure.dirac a) = 0 := by
  have hpi : (Measure.pi fun _ : ι ↦ Measure.dirac a) = Measure.dirac (fun _ : ι ↦ a) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    by_cases hmem : ∀ i : ι, a ∈ s i
    · rw [Set.indicator_of_mem (fun i _ ↦ hmem i), Pi.one_apply]; symm
      exact Finset.prod_eq_one fun i _ ↦ by
        rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hmem i), Pi.one_apply]
    · push Not at hmem; obtain ⟨i, hi⟩ := hmem
      rw [Set.indicator_of_notMem (fun h ↦ hi (Set.mem_pi.1 h i (mem_univ i)))]; symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi])
  rw [hpi, integral_dirac]
  have hemp : (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : ι ↦ a) : Measure E) =
      Measure.dirac a := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_smul]
  rw [hemp, TauCeti.wassersteinEDist_dirac_dirac (by norm_num : (2 : ℝ≥0∞) ≠ 0) a a,
    edist_self, ENNReal.toReal_zero, zero_pow two_ne_zero]

end IntegrabilityAndDirac

/-! ### 2. Planar dyadic shell `W₂²` inequality -/

section PlanarDyadicShell

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev ann (k : ℕ) : Set R2 := fournierGuillinAnnulus 2 k

private abbrev cube (k : ℕ) : Set R2 := fournierGuillinCube 2 k

private abbrev cell (k ℓ : ℕ) (F : Fin 2 → Fin (2 ^ ℓ)) : Set R2 := fournierGuillinCell 2 k ℓ F

private abbrev emp {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → R2) : Measure R2 :=
  (TauCeti.Probability.empiricalMeasureOfFintype x : Measure R2)

private lemma two_pow_sq (k : ℕ) : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private def matchedMeasure {X : Type*} [MeasurableSpace X] (α β : Measure X) : Measure X :=
  if α Set.univ ≤ β Set.univ then α else (β Set.univ / α Set.univ) • α

private def excessMeasure {X : Type*} [MeasurableSpace X] (α β : Measure X) : Measure X :=
  if α Set.univ ≤ β Set.univ then 0 else ((α Set.univ - β Set.univ) / α Set.univ) • α

private lemma matchedMeasure_add_excessMeasure {X : Type*} [MeasurableSpace X]
    (α β : Measure X) [IsFiniteMeasure α] : matchedMeasure α β + excessMeasure α β = α := by
  unfold matchedMeasure excessMeasure; split_ifs with h
  · simp
  · have hlt : β Set.univ < α Set.univ := lt_of_not_ge h
    rw [← add_smul, ← ENNReal.add_div, add_tsub_cancel_of_le hlt.le,
      ENNReal.div_self (ne_of_gt (lt_of_le_of_lt zero_le hlt)) (measure_ne_top α _), one_smul]

private lemma matchedMeasure_univ {X : Type*} [MeasurableSpace X]
    (α β : Measure X) [IsFiniteMeasure α] :
    matchedMeasure α β Set.univ = min (α Set.univ) (β Set.univ) := by
  unfold matchedMeasure; split_ifs with h
  · exact (min_eq_left h).symm
  · have hlt : β Set.univ < α Set.univ := lt_of_not_ge h
    rw [smul_apply, smul_eq_mul,
      ENNReal.div_mul_cancel (ne_of_gt (lt_of_le_of_lt zero_le hlt)) (measure_ne_top α _),
      min_eq_right hlt.le]

private lemma excessMeasure_univ {X : Type*} [MeasurableSpace X]
    (α β : Measure X) [IsFiniteMeasure α] :
    excessMeasure α β Set.univ = α Set.univ - β Set.univ := by
  unfold excessMeasure; split_ifs with h
  · simp [tsub_eq_zero_of_le h]
  · rw [smul_apply, smul_eq_mul, ENNReal.div_mul_cancel
      (ne_of_gt (lt_of_le_of_lt zero_le (lt_of_not_ge h))) (measure_ne_top α _)]

private lemma matchedMeasure_le {X : Type*} [MeasurableSpace X] (α β : Measure X) :
    matchedMeasure α β ≤ α := by
  unfold matchedMeasure; split_ifs with h
  · exact le_rfl
  · exact fun s ↦ (mul_le_mul_left (ENNReal.div_le_of_le_mul (by simpa using (not_le.1 h).le)) _
      ).trans_eq (one_mul _)

private lemma excessMeasure_le {X : Type*} [MeasurableSpace X] (α β : Measure X) :
    excessMeasure α β ≤ α := by
  unfold excessMeasure; split_ifs with h
  · exact Measure.zero_le α
  · exact fun s ↦ (mul_le_mul_left (ENNReal.div_le_of_le_mul (by simp)) _).trans_eq (one_mul _)

private lemma ennreal_tsub_add_tsub_eq_ofReal_abs {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    (a - b) + (b - a) = ENNReal.ofReal |a.toReal - b.toReal| := by
  rcases le_total a b with h | h
  · rw [tsub_eq_zero_of_le h, zero_add, abs_of_nonpos (sub_nonpos.2 (ENNReal.toReal_mono hb h)),
      neg_sub, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb,
      ENNReal.ofReal_toReal ha]
  · rw [tsub_eq_zero_of_le h, add_zero, abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono ha h)),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
      ENNReal.ofReal_toReal hb]

private lemma measure_eq_sum_restrict_ann (μ : Measure R2) :
    μ = Measure.sum (fun k : ℕ ↦ μ.restrict (ann k)) := by
  ext s hs; rw [Measure.sum_apply _ hs]
  conv_lhs => rw [show s = ⋃ k : ℕ, s ∩ ann k by
    rw [← Set.inter_iUnion, iUnion_fournierGuillinAnnulus, Set.inter_univ]]
  rw [measure_iUnion (fun _ _ hjk ↦ (pairwise_disjoint_fournierGuillinAnnulus 2 hjk).mono
    inter_subset_right inter_subset_right)
    fun k ↦ hs.inter (measurableSet_fournierGuillinAnnulus 2 k)]
  exact tsum_congr fun k ↦ (Measure.restrict_apply hs).symm

private lemma enorm_sq_le_of_mem_cube {k : ℕ} {x : R2} (hx : x ∈ cube k) :
    ‖x‖ₑ ^ (2 : ℝ) ≤ 2 * ENNReal.ofReal ((4 : ℝ) ^ k) := by
  dsimp only [cube] at hx; rw [fournierGuillinCube_def] at hx
  have hsq : ‖x‖ ^ 2 ≤ 2 * (4 : ℝ) ^ k := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hc : ∀ i : Fin 2, ‖x i‖ ^ 2 ≤ (4 : ℝ) ^ k := fun i ↦ two_pow_sq k ▸
      pow_le_pow_left₀ (norm_nonneg _)
        (by rw [Real.norm_eq_abs, abs_le]; exact ⟨(hx i).1.le, (hx i).2⟩) 2
    linarith [hc 0, hc 1]
  calc ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x‖ ^ 2) := by
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x)]
    _ ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal hsq
    _ = 2 * ENNReal.ofReal ((4 : ℝ) ^ k) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

private lemma transportCost_edist_sq_of_equal_mass_le {α β : Measure R2}
    [IsFiniteMeasure α] [IsFiniteMeasure β] (hmass : α Set.univ = β Set.univ) :
    TauCeti.transportCost (fun z : R2 × R2 ↦ edist z.1 z.2 ^ (2 : ℝ)) α β ≤
      2 * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂α) + 2 * (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂β) := by
  rcases eq_or_ne (α Set.univ) 0 with h0 | hne
  · rw [Measure.measure_univ_eq_zero.1 h0, Measure.measure_univ_eq_zero.1 (hmass.symm.trans h0)]
    exact (TauCeti.transportCost_le_lintegral TauCeti.isCoupling_zero _).trans (by simp)
  · set M := α Set.univ; have hMtop : M ≠ ∞ := measure_ne_top α Set.univ
    let π := M⁻¹ • α.prod β
    have hcoup : TauCeti.IsCoupling π α β := ⟨by
      ext s hs; rw [Measure.fst_apply hs, smul_apply, smul_eq_mul, ← Set.prod_univ,
        Measure.prod_prod, ← hmass, mul_comm (α s) M, ← mul_assoc,
        ENNReal.inv_mul_cancel hne hMtop, one_mul], by
      ext s hs; rw [Measure.snd_apply hs, smul_apply, smul_eq_mul, ← Set.univ_prod,
        Measure.prod_prod, ← mul_assoc, ENNReal.inv_mul_cancel hne hMtop, one_mul]⟩
    have hm1 : Measurable fun z : R2 × R2 ↦ ‖z.1‖ₑ ^ (2 : ℝ) :=
      (measurable_eNorm.comp measurable_fst).pow_const _
    have hm2 : Measurable fun z : R2 × R2 ↦ ‖z.2‖ₑ ^ (2 : ℝ) :=
      (measurable_eNorm.comp measurable_snd).pow_const _
    refine (TauCeti.transportCost_le_lintegral hcoup _).trans ?_
    calc ∫⁻ z : R2 × R2, edist z.1 z.2 ^ (2 : ℝ) ∂π
        ≤ ∫⁻ z : R2 × R2, (2 * ‖z.1‖ₑ ^ (2 : ℝ) + 2 * ‖z.2‖ₑ ^ (2 : ℝ)) ∂π :=
          lintegral_mono fun z ↦ edist_sq_le_two_mul_enorm_sq z.1 z.2
      _ = 2 * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂α) + 2 * (∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂β) := by
          rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul _ hm1,
            lintegral_const_mul _ hm2, ← hcoup.fst_eq, ← hcoup.snd_eq, Measure.fst, Measure.snd,
            lintegral_map (measurable_eNorm.pow_const _) measurable_fst,
            lintegral_map (measurable_eNorm.pow_const _) measurable_snd]

private def dyadicParentTwo {ℓ : ℕ} (F : Fin 2 → Fin (2 ^ (ℓ + 1))) : Fin 2 → Fin (2 ^ ℓ) :=
  fun i ↦ ⟨(F i).val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact (F i).isLt)⟩

private lemma cell_subset_parent (k ℓ : ℕ) (F : Fin 2 → Fin (2 ^ (ℓ + 1))) :
    cell k (ℓ + 1) F ⊆ cell k ℓ (dyadicParentTwo F) := by
  intro x hx; dsimp only [cell] at hx ⊢; rw [fournierGuillinCell_def] at hx ⊢; intro i
  have hxi := hx i; rw [fournierGuillinIoc_def] at hxi ⊢
  have hw : 0 < fournierGuillinWidth k (ℓ + 1) := by rw [fournierGuillinWidth_def]; positivity
  have hw2 : fournierGuillinWidth k ℓ = 2 * fournierGuillinWidth k (ℓ + 1) := by
    rw [fournierGuillinWidth_def, fournierGuillinWidth_def, pow_succ]; ring
  have h1 : (2 : ℝ) * (((F i).val / 2 : ℕ) : ℝ) ≤ ((F i).val : ℝ) := by
    exact_mod_cast Nat.mul_div_le (F i).val 2
  have h2 : ((F i).val : ℝ) + 1 ≤ (2 : ℝ) * ((((F i).val / 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (by omega : (F i).val + 1 ≤ 2 * ((F i).val / 2 + 1))
  dsimp only [dyadicParentTwo, Set.mem_Ioc] at hxi ⊢
  rw [hw2]; exact ⟨by nlinarith [hxi.1], by nlinarith [hxi.2]⟩

private lemma isMultiscalePartition_cube (k L : ℕ) :
    IsMultiscalePartition (X := ↥(cube k)) L (fun ℓ ↦ Fin 2 → Fin (2 ^ ℓ))
      (fun ℓ F ↦ Subtype.val ⁻¹' cell k ℓ F)
      (fun ℓ ↦ Real.sqrt 2 * fournierGuillinWidth k ℓ) where
  measurable_cell := fun ℓ _ F ↦
    (measurableSet_fournierGuillinCell 2 k ℓ F).preimage measurable_subtypeVal
  pairwise_disjoint := fun ℓ _ F G hFG ↦
    (pairwise_disjoint_fournierGuillinCell 2 k ℓ hFG).preimage Subtype.val
  iUnion_eq_univ := fun ℓ _ ↦ by
    ext ⟨x, hx⟩; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    have hx' : x ∈ ⋃ F : Fin 2 → Fin (2 ^ ℓ), cell k ℓ F := by rwa [iUnion_fournierGuillinCell]
    simpa only [mem_iUnion] using hx'
  level_zero_unique := ⟨⟨⟨fun _ ↦ ⟨0, by norm_num⟩⟩, fun f ↦ funext fun i ↦
    Fin.ext (by have := (f i).isLt; simp at this; omega)⟩⟩
  r_nonneg := fun ℓ _ ↦ by rw [fournierGuillinWidth_def]; positivity
  diam_le := fun ℓ _ F ↦ by
    refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
    change dist x.val y.val ≤ Real.sqrt 2 * fournierGuillinWidth k ℓ
    have hx' : x.val ∈ fournierGuillinCell 2 k ℓ F := hx
    have hy' : y.val ∈ fournierGuillinCell 2 k ℓ F := hy
    rw [fournierGuillinCell_def] at hx' hy'
    have hcoord : ∀ i : Fin 2, |x.val i - y.val i| ≤ fournierGuillinWidth k ℓ := fun i ↦ by
      have hxi := hx' i; have hyi := hy' i
      rw [fournierGuillinIoc_def, Set.mem_Ioc] at hxi hyi; rw [abs_le]; constructor <;> linarith
    have hw0 : 0 ≤ fournierGuillinWidth k ℓ := by rw [fournierGuillinWidth_def]; positivity
    have hsq : dist x.val y.val ^ 2 ≤ (Real.sqrt 2 * fournierGuillinWidth k ℓ) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), two_mul]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using add_le_add
        (pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2)
        (pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2)
    exact le_of_sq_le_sq hsq (by positivity)
  nested := fun ℓ _ F G ↦ by
    by_cases hFG : dyadicParentTwo F = G
    · left; subst hFG; exact Set.preimage_mono (cell_subset_parent k ℓ F)
    · right
      exact ((pairwise_disjoint_fournierGuillinCell 2 k ℓ hFG).mono_left
        (cell_subset_parent k ℓ F)).preimage Subtype.val

private lemma transportCost_edist_sq_le_comap_cube {k : ℕ} {α β : Measure R2}
    (hα : α (cube k)ᶜ = 0) (hβ : β (cube k)ᶜ = 0) :
    TauCeti.transportCost (fun z : R2 × R2 ↦ edist z.1 z.2 ^ (2 : ℝ)) α β ≤
      TauCeti.transportCost (fun z : ↥(cube k) × ↥(cube k) ↦ edist z.1 z.2 ^ (2 : ℝ))
        (Measure.comap Subtype.val α) (Measure.comap Subtype.val β) := by
  have hemb := MeasurableEmbedding.subtypeVal (measurableSet_fournierGuillinCube 2 k)
  have hmap : ∀ {γ : Measure R2}, γ (cube k)ᶜ = 0 →
      (Measure.comap Subtype.val γ).map Subtype.val = γ := fun {γ} hγ ↦ by
    ext s hs
    rw [Measure.map_apply hemb.measurable hs, Measure.comap_apply Subtype.val Subtype.val_injective
      hemb.measurableSet_image' _ (hemb.measurable hs),
      show Subtype.val '' ((Subtype.val : ↥(cube k) → _) ⁻¹' s) = s ∩ cube k by
        ext x; simp [Set.mem_inter_iff, and_comm],
      ← Measure.restrict_apply hs, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hγ)]
  refine TauCeti.le_transportCost fun π' hπ' ↦ ?_
  let f : ↥(cube k) × ↥(cube k) → R2 × R2 := Prod.map Subtype.val Subtype.val
  have hf : Measurable f := hemb.measurable.prodMap hemb.measurable
  have hcoup : TauCeti.IsCoupling (π'.map f) α β := ⟨by
    rw [Measure.fst, Measure.map_map measurable_fst hf]
    change π'.map (Subtype.val ∘ Prod.fst) = α
    rw [← Measure.map_map hemb.measurable measurable_fst, ← Measure.fst, hπ'.fst_eq, hmap hα], by
    rw [Measure.snd, Measure.map_map measurable_snd hf]
    change π'.map (Subtype.val ∘ Prod.snd) = β
    rw [← Measure.map_map hemb.measurable measurable_snd, ← Measure.snd, hπ'.snd_eq, hmap hβ]⟩
  exact (TauCeti.transportCost_le_lintegral hcoup _).trans_eq
    (by rw [lintegral_map (measurable_edist.pow_const _) hf]; rfl)

private lemma measure_cube_compl_eq_zero_of_le_restrict {k : ℕ} {γ μ : Measure R2}
    (hle : γ ≤ μ.restrict (ann k)) : γ (cube k)ᶜ = 0 :=
  le_antisymm ((hle _).trans_eq (by
    rw [Measure.restrict_apply (measurableSet_fournierGuillinCube 2 k).compl,
      Set.disjoint_iff_inter_eq_empty.1
        (Set.disjoint_compl_left_iff_subset.2 (fournierGuillinAnnulus_subset_cube 2 k)),
      measure_empty])) zero_le

private lemma tsum_ofReal_pow_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, ENNReal.ofReal (r ^ n) = ENNReal.ofReal (1 - r)⁻¹ := by
  simp_rw [ENNReal.ofReal_pow hr0, ENNReal.tsum_geometric,
    show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, ← ENNReal.ofReal_sub _ hr0,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.2 hr1)]

private lemma rpow_nat_comm {a : ℝ} (ha : 0 < a) (b : ℝ) (k : ℕ) :
    (a ^ b) ^ k = (a ^ k) ^ b := by
  rw [← Real.rpow_natCast (a ^ b) k, ← Real.rpow_mul ha.le, mul_comm b k,
    Real.rpow_mul ha.le, Real.rpow_natCast]

private lemma tsum_ofReal_four_inv_pow_le_two : ∑' ℓ : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ) ≤ 2 := by
  rw [tsum_ofReal_pow_eq (by norm_num) (by norm_num),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private lemma sq_sqrt_two_mul_width (k ℓ : ℕ) :
    (Real.sqrt 2 * fournierGuillinWidth k ℓ) ^ 2 = 8 * (4 : ℝ) ^ k * (4 : ℝ)⁻¹ ^ ℓ := by
  rw [fournierGuillinWidth_def, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_pow,
    two_pow_sq (k + 1), pow_succ, ← pow_mul, mul_comm ℓ 2, pow_mul,
    show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num]
  ring

private lemma sum_abs_matched_cells_le (μ ν : Measure R2) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (k ℓ : ℕ) :
    ∑ F : Fin 2 → Fin (2 ^ ℓ),
        ENNReal.ofReal
          |(matchedMeasure (μ.restrict (ann k)) (ν.restrict (ann k)) (cell k ℓ F)).toReal -
            (matchedMeasure (ν.restrict (ann k)) (μ.restrict (ann k)) (cell k ℓ F)).toReal| ≤
      ENNReal.ofReal |(μ (ann k)).toReal - (ν (ann k)).toReal| +
        ∑ F : Fin 2 → Fin (2 ^ ℓ),
          ENNReal.ofReal |(μ (cell k ℓ F ∩ ann k)).toReal - (ν (cell k ℓ F ∩ ann k)).toReal| := by
  set μk := μ.restrict (ann k); set νk := ν.restrict (ann k)
  set α := matchedMeasure μk νk; set β := matchedMeasure νk μk
  set exA := excessMeasure μk νk; set exB := excessMeasure νk μk
  have hpt : ∀ F : Fin 2 → Fin (2 ^ ℓ),
      ENNReal.ofReal |(α (cell k ℓ F)).toReal - (β (cell k ℓ F)).toReal| ≤
      exA (cell k ℓ F) + exB (cell k ℓ F) +
        ENNReal.ofReal |(μ (cell k ℓ F ∩ ann k)).toReal - (ν (cell k ℓ F ∩ ann k)).toReal| := by
    intro F; set S := cell k ℓ F
    have hSm : MeasurableSet S := measurableSet_fournierGuillinCell 2 k ℓ F
    have hAf : exA S ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μk _) (excessMeasure_le μk νk _)
    have hBf : exB S ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top νk _) (excessMeasure_le νk μk _)
    have hαr : (α S).toReal + (exA S).toReal = (μ (S ∩ ann k)).toReal := by
      rw [← ENNReal.toReal_add (ne_top_of_le_ne_top (measure_ne_top μk _) (matchedMeasure_le _ _ _))
        hAf, ← add_apply, matchedMeasure_add_excessMeasure μk νk, Measure.restrict_apply hSm]
    have hβr : (β S).toReal + (exB S).toReal = (ν (S ∩ ann k)).toReal := by
      rw [← ENNReal.toReal_add (ne_top_of_le_ne_top (measure_ne_top νk _) (matchedMeasure_le _ _ _))
        hBf, ← add_apply, matchedMeasure_add_excessMeasure νk μk, Measure.restrict_apply hSm]
    have hreal : |(α S).toReal - (β S).toReal| ≤
        (exA S).toReal + (exB S).toReal + |(μ (S ∩ ann k)).toReal - (ν (S ∩ ann k)).toReal| := by
      have h1 := abs_sub ((μ (S ∩ ann k)).toReal - (ν (S ∩ ann k)).toReal)
        ((exA S).toReal - (exB S).toReal)
      have h2 := abs_sub (exA S).toReal (exB S).toReal
      rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg] at h2
      rw [show (α S).toReal - (β S).toReal = ((μ (S ∩ ann k)).toReal - (ν (S ∩ ann k)).toReal) -
        ((exA S).toReal - (exB S).toReal) by linarith]; linarith
    exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (by
      rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
        ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hAf, ENNReal.ofReal_toReal hBf])
  have hsum_le : ∀ γ : Measure R2, ∑ F : Fin 2 → Fin (2 ^ ℓ), γ (cell k ℓ F) ≤ γ Set.univ :=
    fun γ ↦ (measure_biUnion_finset
      (fun _ _ _ _ hFG ↦ pairwise_disjoint_fournierGuillinCell 2 k ℓ hFG)
      (fun F _ ↦ measurableSet_fournierGuillinCell 2 k ℓ F)).symm.trans_le
      (measure_mono (subset_univ _))
  calc _ ≤ (∑ F, exA (cell k ℓ F)) + (∑ F, exB (cell k ℓ F)) + _ := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun F _ ↦ hpt F
    _ ≤ (exA Set.univ + exB Set.univ) + _ := by
        have := hsum_le exA; have := hsum_le exB; gcongr
    _ = _ := by
        rw [excessMeasure_univ, excessMeasure_univ, Measure.restrict_apply_univ,
          Measure.restrict_apply_univ,
          ennreal_tsub_add_tsub_eq_ofReal_abs (measure_ne_top μ _) (measure_ne_top ν _)]

private lemma transportCost_edist_sq_matched_shell_le (μ ν : Measure R2)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) :
    TauCeti.transportCost (fun z : R2 × R2 ↦ edist z.1 z.2 ^ (2 : ℝ))
      (matchedMeasure (μ.restrict (ann k)) (ν.restrict (ann k)))
      (matchedMeasure (ν.restrict (ann k)) (μ.restrict (ann k))) ≤
      ENNReal.ofReal 32 * ENNReal.ofReal ((4 : ℝ) ^ k) *
        (ENNReal.ofReal |(μ (ann k)).toReal - (ν (ann k)).toReal| +
          ∑' ℓ : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ) *
            ∑ F : Fin 2 → Fin (2 ^ ℓ),
              ENNReal.ofReal |(μ (cell k ℓ F ∩ ann k)).toReal -
                (ν (cell k ℓ F ∩ ann k)).toReal|) := by
  set μk := μ.restrict (ann k); set νk := ν.restrict (ann k)
  set α := matchedMeasure μk νk; set β := matchedMeasure νk μk
  have hαC : α (cube k)ᶜ = 0 := measure_cube_compl_eq_zero_of_le_restrict (matchedMeasure_le μk νk)
  have hβC : β (cube k)ᶜ = 0 := measure_cube_compl_eq_zero_of_le_restrict (matchedMeasure_le νk μk)
  set α' : Measure ↥(cube k) := Measure.comap Subtype.val α
  set β' : Measure ↥(cube k) := Measure.comap Subtype.val β
  have hemb := MeasurableEmbedding.subtypeVal (measurableSet_fournierGuillinCube 2 k)
  have hcomap_cell : ∀ (γ : Measure R2) (ℓ : ℕ) (F : Fin 2 → Fin (2 ^ ℓ)),
      Measure.comap Subtype.val γ (Subtype.val ⁻¹' cell k ℓ F) = γ (cell k ℓ F) := fun γ ℓ F ↦ by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective hemb.measurableSet_image' _
      ((measurableSet_fournierGuillinCell 2 k ℓ F).preimage hemb.measurable)]
    have hsub : cell k ℓ F ⊆ cube k := by
      dsimp only [cell, cube]; rw [← iUnion_fournierGuillinCell 2 k ℓ]; exact Set.subset_iUnion _ F
    rw [show Subtype.val '' ((Subtype.val : ↥(cube k) → _) ⁻¹' cell k ℓ F) = cell k ℓ F by
      ext x; exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩]
  have hcomap_univ : ∀ {γ : Measure R2}, γ (cube k)ᶜ = 0 →
      Measure.comap Subtype.val γ Set.univ = γ Set.univ := fun {γ} hγ ↦ by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective hemb.measurableSet_image' _
      MeasurableSet.univ, Subtype.coe_image_univ,
      ← measure_add_measure_compl (measurableSet_fournierGuillinCube 2 k), hγ, add_zero]
  have hmass : α' Set.univ = β' Set.univ := by
    rw [hcomap_univ hαC, hcomap_univ hβC, matchedMeasure_univ, matchedMeasure_univ, min_comm]
  have : IsFiniteMeasure α' := ⟨by
    rw [hcomap_univ hαC]
    exact lt_of_le_of_lt (matchedMeasure_le μk νk Set.univ) (measure_lt_top μk Set.univ)⟩
  set S : ℝ≥0∞ := ENNReal.ofReal 16 * ENNReal.ofReal ((4 : ℝ) ^ k) *
    ∑' ℓ : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ) *
      ∑ F : Fin 2 → Fin (2 ^ ℓ), ENNReal.ofReal |(α (cell k ℓ F)).toReal - (β (cell k ℓ F)).toReal|
  have hcost_le_S : TauCeti.transportCost (fun z : R2 × R2 ↦ edist z.1 z.2 ^ (2 : ℝ)) α β ≤ S := by
    have hstep : ∀ L : ℕ, TauCeti.transportCost (fun z : R2 × R2 ↦ edist z.1 z.2 ^ (2 : ℝ)) α β ≤
        ENNReal.ofReal (8 * (4 : ℝ) ^ k * (4 : ℝ)⁻¹ ^ L) * α' Set.univ + S := fun L ↦ by
      refine (transportCost_edist_sq_le_comap_cube hαC hβC).trans ?_
      have hd' : Measurable fun z : ↥(cube k) × ↥(cube k) ↦ edist z.1 z.2 := measurable_edist
      have hW' := TauCeti.wassersteinEDist_rpow_eq_transportCost hd'
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) α' β'
      simp only [ENNReal.toReal_ofNat] at hW'; rw [← hW']
      have hms := wassersteinEDist_rpow_le_of_isMultiscalePartition hd'
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hmass
        (isMultiscalePartition_cube k L)
      simp only [ENNReal.toReal_ofNat] at hms
      refine hms.trans (add_le_add ?_ ?_)
      · rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by rw [fournierGuillinWidth_def]; positivity),
          sq_sqrt_two_mul_width]
      · rw [Finset.mul_sum]
        have hterm : ∀ ℓ ∈ Finset.Icc 1 L,
            (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.sqrt 2 * fournierGuillinWidth k (ℓ - 1)) ^
              (2 : ℝ) * ∑ F : Fin 2 → Fin (2 ^ ℓ),
                ENNReal.ofReal |(α' (Subtype.val ⁻¹' cell k ℓ F)).toReal -
                  (β' (Subtype.val ⁻¹' cell k ℓ F)).toReal|) =
            ENNReal.ofReal 16 * ENNReal.ofReal ((4 : ℝ) ^ k) *
              (ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ) * ∑ F : Fin 2 → Fin (2 ^ ℓ),
                ENNReal.ofReal |(α (cell k ℓ F)).toReal - (β (cell k ℓ F)).toReal|) := fun ℓ hℓ ↦ by
          rw [Finset.sum_congr rfl fun F _ ↦ by rw [hcomap_cell α ℓ F, hcomap_cell β ℓ F],
            ENNReal.rpow_two, ← ENNReal.ofReal_pow (by rw [fournierGuillinWidth_def]; positivity),
            sq_sqrt_two_mul_width, ← mul_assoc, ← mul_assoc]
          congr 1
          have h4ℓ : (4 : ℝ)⁻¹ ^ (ℓ - 1) = 4 * (4 : ℝ)⁻¹ ^ ℓ := by
            conv_rhs =>
              rw [show ℓ = (ℓ - 1) + 1 from (Nat.sub_add_cancel (Finset.mem_Icc.1 hℓ).1).symm,
                pow_succ]
            ring
          rw [h4ℓ, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ by
              rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; dsimp only [S]; gcongr
        exact sum_le_tsum _
    have h0 : Tendsto (fun L : ℕ ↦ (8 * (4 : ℝ) ^ k) * (4 : ℝ)⁻¹ ^ L) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 4⁻¹) (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul (8 * (4 : ℝ) ^ k)
    have h1 : Tendsto (fun L : ℕ ↦ ENNReal.ofReal (8 * (4 : ℝ) ^ k * (4 : ℝ)⁻¹ ^ L)) atTop (𝓝 0) :=
      by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    have h2 : Tendsto (fun L : ℕ ↦ ENNReal.ofReal (8 * (4 : ℝ) ^ k * (4 : ℝ)⁻¹ ^ L) * α' Set.univ)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr (measure_ne_top α' Set.univ))
    simpa only [zero_add] using ge_of_tendsto (h2.add tendsto_const_nhds)
      (Eventually.of_forall hstep)
  refine hcost_le_S.trans ?_
  set A := ENNReal.ofReal |(μ (ann k)).toReal - (ν (ann k)).toReal|
  set D := ∑' ℓ : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ) * ∑ F : Fin 2 → Fin (2 ^ ℓ),
    ENNReal.ofReal |(μ (cell k ℓ F ∩ ann k)).toReal - (ν (cell k ℓ F ∩ ann k)).toReal|
  dsimp only [S]
  calc _ ≤ ENNReal.ofReal 16 * ENNReal.ofReal ((4 : ℝ) ^ k) *
          ((∑' ℓ : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ)) * A + D) := by
        rw [← ENNReal.tsum_mul_right, ← tsum_add]; gcongr with ℓ
        rw [← mul_add]; gcongr; exact sum_abs_matched_cells_le μ ν k ℓ
    _ ≤ ENNReal.ofReal 16 * ENNReal.ofReal ((4 : ℝ) ^ k) * (2 * A + 2 * D) := by
        have := tsum_ofReal_four_inv_pow_le_two
        have : D ≤ 2 * D := le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2); gcongr
    _ = ENNReal.ofReal 32 * ENNReal.ofReal ((4 : ℝ) ^ k) * (A + D) := by
        rw [← mul_add, ← mul_assoc, mul_comm _ (2 : ℝ≥0∞), ← mul_assoc,
          show (2 : ℝ≥0∞) * ENNReal.ofReal 16 = ENNReal.ofReal 32 by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]; norm_num]

/-- **Planar dyadic shell `W₂²` inequality:** for any two probability measures `μ` and `ν` on
`EuclideanSpace ℝ (Fin 2)`, `W₂(μ, ν) ^ 2` is bounded by an explicit multiscale sum of mass
discrepancies over concentric dyadic annuli `fournierGuillinAnnulus 2 k` and nested dyadic subcells
`fournierGuillinCell 2 k ℓ F`. -/
theorem wassersteinEDist_two_sq_le_fournierGuillin_dyadic
    (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) ≤
      ENNReal.ofReal 64 * ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k) *
        (ENNReal.ofReal |(μ (fournierGuillinAnnulus 2 k)).toReal -
            (ν (fournierGuillinAnnulus 2 k)).toReal| +
          ∑' ℓ : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ) *
            ∑ F : Fin 2 → Fin (2 ^ ℓ),
              ENNReal.ofReal
                |(μ (fournierGuillinCell 2 k ℓ F ∩ fournierGuillinAnnulus 2 k)).toReal -
                  (ν (fournierGuillinCell 2 k ℓ F ∩ fournierGuillinAnnulus 2 k)).toReal|) := by
  let c : R2 × R2 → ℝ≥0∞ := fun z ↦ edist z.1 z.2 ^ (2 : ℝ)
  have hW : TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) = TauCeti.transportCost c μ ν := by
    simpa only [ENNReal.toReal_ofNat] using TauCeti.wassersteinEDist_rpow_eq_transportCost
      measurable_edist (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) μ ν
  rw [hW]
  let μm := fun k ↦ matchedMeasure (μ.restrict (ann k)) (ν.restrict (ann k))
  let νm := fun k ↦ matchedMeasure (ν.restrict (ann k)) (μ.restrict (ann k))
  let μex := fun k ↦ excessMeasure (μ.restrict (ann k)) (ν.restrict (ann k))
  let νex := fun k ↦ excessMeasure (ν.restrict (ann k)) (μ.restrict (ann k))
  have hsplit : ∀ (γ₁ γ₂ : Measure R2) [IsProbabilityMeasure γ₁] [IsProbabilityMeasure γ₂],
      γ₁ = Measure.sum (fun k ↦ matchedMeasure (γ₁.restrict (ann k)) (γ₂.restrict (ann k))) +
        Measure.sum (fun k ↦ excessMeasure (γ₁.restrict (ann k)) (γ₂.restrict (ann k))) := by
    intro γ₁ γ₂ _ _
    conv_lhs => rw [measure_eq_sum_restrict_ann γ₁]
    ext s hs; simp only [add_apply, Measure.sum_apply _ hs, ← tsum_add]
    exact tsum_congr fun k ↦ by
      rw [← add_apply, matchedMeasure_add_excessMeasure (γ₁.restrict (ann k)) (γ₂.restrict (ann k))]
  have hμ_split : μ = Measure.sum μm + Measure.sum μex := hsplit μ ν
  have hν_split : ν = Measure.sum νm + Measure.sum νex := hsplit ν μ
  have : IsFiniteMeasure (Measure.sum μex) :=
    ⟨lt_of_le_of_lt ((hμ_split ▸ Measure.le_add_left le_rfl) Set.univ) (measure_lt_top μ Set.univ)⟩
  have : IsFiniteMeasure (Measure.sum νex) :=
    ⟨lt_of_le_of_lt ((hν_split ▸ Measure.le_add_left le_rfl) Set.univ) (measure_lt_top ν Set.univ)⟩
  have hex_mass : (Measure.sum μex) Set.univ = (Measure.sum νex) Set.univ := by
    have hsum_m : (Measure.sum μm) Set.univ = (Measure.sum νm) Set.univ := by
      simp only [Measure.sum_apply _ MeasurableSet.univ]
      exact tsum_congr fun k ↦ by rw [matchedMeasure_univ, matchedMeasure_univ, min_comm]
    have hne : (Measure.sum μm) Set.univ ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ Set.univ)
      ((hμ_split ▸ Measure.le_add_right le_rfl) Set.univ)
    have htot : (Measure.sum μm) Set.univ + (Measure.sum μex) Set.univ =
        (Measure.sum νm) Set.univ + (Measure.sum νex) Set.univ := by
      rw [← add_apply, ← hμ_split, ← add_apply, ← hν_split, measure_univ, measure_univ]
    rwa [hsum_m, ENNReal.add_right_inj (hsum_m ▸ hne)] at htot
  have hex_cost : TauCeti.transportCost c (Measure.sum μex) (Measure.sum νex) ≤
      ENNReal.ofReal 4 * ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k) *
        ENNReal.ofReal |(μ (ann k)).toReal - (ν (ann k)).toReal| := by
    refine (transportCost_edist_sq_of_equal_mass_le hex_mass).trans ?_
    rw [lintegral_sum_measure, lintegral_sum_measure]
    have hbk : ∀ (γ₁ γ₂ : Measure R2) (k : ℕ),
        ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(excessMeasure (γ₁.restrict (ann k)) (γ₂.restrict (ann k))) ≤
        2 * ENNReal.ofReal ((4 : ℝ) ^ k) *
          (excessMeasure (γ₁.restrict (ann k)) (γ₂.restrict (ann k))) Set.univ := fun γ₁ γ₂ k ↦
      (lintegral_mono_ae (ae_iff.2 (measure_mono_null (t := (cube k)ᶜ)
        (fun x hx hxC ↦ hx (enorm_sq_le_of_mem_cube hxC))
        (measure_cube_compl_eq_zero_of_le_restrict
          (excessMeasure_le (γ₁.restrict (ann k)) (γ₂.restrict (ann k))))))).trans_eq
        (lintegral_const _)
    calc 2 * (∑' k, ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μex k) + 2 * (∑' k, ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂νex k)
        ≤ 2 * (∑' k, 2 * ENNReal.ofReal ((4 : ℝ) ^ k) * μex k Set.univ) +
            2 * (∑' k, 2 * ENNReal.ofReal ((4 : ℝ) ^ k) * νex k Set.univ) := by
          gcongr with k; · exact hbk μ ν k
          · exact hbk ν μ k
      _ = ENNReal.ofReal 4 * ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k) *
            (μex k Set.univ + νex k Set.univ) := by
          rw [← mul_add, ← tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rw [show ENNReal.ofReal 4 = (2 : ℝ≥0∞) * 2 by norm_num]; ring
      _ = _ := by
          congr 1; refine tsum_congr fun k ↦ ?_; congr 1
          rw [excessMeasure_univ, excessMeasure_univ, Measure.restrict_apply_univ,
            Measure.restrict_apply_univ]
          exact ennreal_tsub_add_tsub_eq_ofReal_abs (measure_ne_top μ _) (measure_ne_top ν _)
  set A := fun k : ℕ ↦ ENNReal.ofReal |(μ (ann k)).toReal - (ν (ann k)).toReal|
  set B := fun k : ℕ ↦ ∑' ℓ : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ) *
    ∑ F : Fin 2 → Fin (2 ^ ℓ),
      ENNReal.ofReal |(μ (cell k ℓ F ∩ ann k)).toReal - (ν (cell k ℓ F ∩ ann k)).toReal|
  calc TauCeti.transportCost c μ ν
      ≤ TauCeti.transportCost c (Measure.sum μm) (Measure.sum νm) +
          TauCeti.transportCost c (Measure.sum μex) (Measure.sum νex) := by
        rw [hμ_split, hν_split]; exact TauCeti.transportCost_add_le c _ _ _ _
    _ ≤ (∑' k, ENNReal.ofReal 32 * ENNReal.ofReal ((4 : ℝ) ^ k) * (A k + B k)) +
          ENNReal.ofReal 4 * ∑' k, ENNReal.ofReal ((4 : ℝ) ^ k) * A k :=
        add_le_add ((TauCeti.transportCost_sum_le c μm νm).trans
          (tsum_le_tsum fun k ↦ transportCost_edist_sq_matched_shell_le μ ν k)) hex_cost
    _ ≤ ENNReal.ofReal 64 * ∑' k, ENNReal.ofReal ((4 : ℝ) ^ k) * (A k + B k) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
        refine tsum_le_tsum fun k ↦ ?_
        have h36 : ENNReal.ofReal 32 + ENNReal.ofReal 4 ≤ ENNReal.ofReal 64 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
        calc ENNReal.ofReal 32 * ENNReal.ofReal ((4 : ℝ) ^ k) * (A k + B k) +
              ENNReal.ofReal 4 * (ENNReal.ofReal ((4 : ℝ) ^ k) * A k)
            ≤ (ENNReal.ofReal 32 + ENNReal.ofReal 4) *
                (ENNReal.ofReal ((4 : ℝ) ^ k) * (A k + B k)) := by
              rw [add_mul, mul_assoc]; have : A k ≤ A k + B k := le_self_add; gcongr
          _ ≤ ENNReal.ofReal 64 * (ENNReal.ofReal ((4 : ℝ) ^ k) * (A k + B k)) := by gcongr

end PlanarDyadicShell

/-! ### 3. Expectation over `Measure.pi` and all three moment regimes -/

section MomentRegimes

private lemma hasFiniteMoment_mono {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    {p₁ p₂ : ℝ≥0∞} (hle : p₁ ≤ p₂) {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p₂ μ) : TauCeti.HasFiniteMoment p₁ μ :=
  let ⟨x, hx⟩ := TauCeti.hasFiniteMoment_def.1 hμ
  TauCeti.hasFiniteMoment_def.2 ⟨x, hx.mono_exponent hle⟩

private lemma measurable_tsum_ennreal {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) : Measurable fun x ↦ ∑' i, f i x := by
  simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun i _ ↦ hf i

private lemma measurable_ofReal_abs_empirical_sub {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {ι : Type*} [Fintype ι] [Nonempty ι] {S : Set X} (hS : MeasurableSet S) :
    Measurable fun x : ι → X ↦ ENNReal.ofReal
      |((TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) S).toReal -
        (μ S).toReal| := by
  have heq : (fun x : ι → X ↦ ENNReal.ofReal
        |((TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) S).toReal - (μ S).toReal|) =
      fun x : ι → X ↦ ENNReal.ofReal
        |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, S.indicator (1 : X → ℝ) (x j)) - μ.real S| :=
    funext fun x ↦ by rw [← Measure.real_def, ← Measure.real_def,
      empiricalMeasureOfFintype_real_eq hS x]
  rw [heq]
  exact ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
    (((Finset.measurable_sum _ fun j _ ↦
      (measurable_const.indicator hS).comp (measurable_pi_apply j)).const_mul _).sub
      measurable_const))

private lemma sum_measureReal_cell_inter_annulus (μ : Measure R2) [IsProbabilityMeasure μ]
    (k ℓ : ℕ) : ∑ F : Fin 2 → Fin (2 ^ ℓ), μ.real (cell k ℓ F ∩ ann k) = μ.real (ann k) := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 2 → Fin (2 ^ ℓ)))
      (fun F ↦ cell k ℓ F ∩ ann k) := fun _ _ _ _ hFG ↦
    (pairwise_disjoint_fournierGuillinCell 2 k ℓ hFG).mono inter_subset_left inter_subset_left
  have hmeas : ∀ F ∈ (Finset.univ : Finset (Fin 2 → Fin (2 ^ ℓ))),
      MeasurableSet (cell k ℓ F ∩ ann k) := fun F _ ↦
    (measurableSet_fournierGuillinCell 2 k ℓ F).inter (measurableSet_fournierGuillinAnnulus 2 k)
  rw [← measureReal_biUnion_finset hdisj hmeas]; congr 1
  rw [show (⋃ F ∈ (Finset.univ : Finset (Fin 2 → Fin (2 ^ ℓ))), cell k ℓ F ∩ ann k) =
        (⋃ F : Fin 2 → Fin (2 ^ ℓ), cell k ℓ F) ∩ ann k by ext x; simp,
    iUnion_fournierGuillinCell 2 k ℓ,
    Set.inter_eq_right.2 (fournierGuillinAnnulus_subset_cube 2 k)]

private lemma tsum_ofReal_four_inv_mul_min_le (a b : ℝ) :
    ∑' ℓ : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ) * ENNReal.ofReal (min a ((2 : ℝ) ^ ℓ * b)) ≤
      2 * ENNReal.ofReal (min a b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    calc _ ≤ (∑' ℓ : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ)) * ENNReal.ofReal a := by
          rw [← ENNReal.tsum_mul_right]; gcongr with ℓ; exact min_le_left _ _
      _ ≤ 2 * ENNReal.ofReal a := by have := tsum_ofReal_four_inv_pow_le_two; gcongr
  · rw [min_eq_right hba]
    calc _ ≤ (∑' ℓ : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ ℓ)) * ENNReal.ofReal b := by
          rw [← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun ℓ ↦
            (mul_le_mul_right (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _).trans_eq (by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [← mul_assoc, show (4 : ℝ)⁻¹ ^ ℓ * (2 : ℝ) ^ ℓ = (2 : ℝ)⁻¹ ^ ℓ by
                rw [← mul_pow]; congr 1; norm_num])
      _ = 2 * ENNReal.ofReal b := by
          rw [tsum_ofReal_pow_eq (by norm_num) (by norm_num)]; norm_num

private lemma ofReal_integral_wasserstein_two_sq_le_shell_tsum (N : ℕ) [NeZero N]
    (μ : Measure R2) [IsProbabilityMeasure μ] (hμ2 : TauCeti.HasFiniteMoment 2 μ) :
    ENNReal.ofReal (∫ x : Fin N → R2,
        (TauCeti.wassersteinEDist 2 (emp x) μ).toReal ^ 2 ∂(Measure.pi fun _ : Fin N ↦ μ)) ≤
      ENNReal.ofReal 192 * ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k *
        min (2 * μ.real (ann k)) (Real.sqrt (μ.real (ann k) / (N : ℝ)))) := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
  let P : Measure (Fin N → R2) := Measure.pi fun _ : Fin N ↦ μ
  let disc (S : Set R2) (x : Fin N → R2) : ℝ≥0∞ :=
    ENNReal.ofReal |(emp x S).toReal - (μ S).toReal|
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_wassersteinEDist_two_sq_empirical (ι := Fin N) μ hμ2)
    (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hdisc_m : ∀ {S}, MeasurableSet S → Measurable (disc S) :=
    measurable_ofReal_abs_empirical_sub μ
  have hmℓ : ∀ k ℓ : ℕ, Measurable fun x : Fin N → R2 ↦ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ) *
      ∑ F : Fin 2 → Fin (2 ^ ℓ), disc (cell k ℓ F ∩ ann k) x := fun k ℓ ↦
    measurable_const.mul (Finset.measurable_sum _ fun F _ ↦ hdisc_m
      ((measurableSet_fournierGuillinCell 2 k ℓ F).inter
        (measurableSet_fournierGuillinAnnulus 2 k)))
  have hmShell : ∀ k : ℕ, Measurable fun x : Fin N → R2 ↦ ENNReal.ofReal ((4 : ℝ) ^ k) *
      (disc (ann k) x + ∑' ℓ : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ) *
        ∑ F : Fin 2 → Fin (2 ^ ℓ), disc (cell k ℓ F ∩ ann k) x) := fun k ↦
    measurable_const.mul ((hdisc_m (measurableSet_fournierGuillinAnnulus 2 k)).add
      (measurable_tsum_ennreal (hmℓ k)))
  have hdisc_int : ∀ {S}, MeasurableSet S →
      ∫⁻ x, disc S x ∂P ≤ ENNReal.ofReal (min (2 * μ.real S) (Real.sqrt (μ.real S / N))) :=
    fun hS ↦ by simpa only [disc, emp, Measure.real_def, Fintype.card_fin] using
      lintegral_ofReal_abs_empiricalMeasureOfFintype_sub_le (ι := Fin N) μ hS
  calc _ ≤ ∫⁻ x, ENNReal.ofReal 64 * ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k) *
          (disc (ann k) x + ∑' ℓ : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ) *
            ∑ F : Fin 2 → Fin (2 ^ ℓ), disc (cell k ℓ F ∩ ann k) x) ∂P :=
        lintegral_mono fun x ↦ le_trans (by
          by_cases hfin : TauCeti.wassersteinEDist 2 (emp x) μ = ∞
          · rw [hfin]; simp
          · rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hfin])
          (wassersteinEDist_two_sq_le_fournierGuillin_dyadic _ μ)
    _ = ENNReal.ofReal 64 * ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k) *
          ((∫⁻ x, disc (ann k) x ∂P) + ∑' ℓ : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ ℓ) *
            ∑ F : Fin 2 → Fin (2 ^ ℓ), ∫⁻ x, disc (cell k ℓ F ∩ ann k) x ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_tsum fun k ↦ (hmShell k).aemeasurable]
        congr 1; refine tsum_congr fun k ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (hdisc_m (measurableSet_fournierGuillinAnnulus 2 k)),
          lintegral_tsum fun ℓ ↦ (hmℓ k ℓ).aemeasurable]
        congr 2; refine tsum_congr fun ℓ ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum _ fun F _ ↦ hdisc_m
            ((measurableSet_fournierGuillinCell 2 k ℓ F).inter
              (measurableSet_fournierGuillinAnnulus 2 k))]
    _ ≤ ENNReal.ofReal 64 * ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k) *
          (3 * ENNReal.ofReal (min (2 * μ.real (ann k)) (Real.sqrt (μ.real (ann k) / N)))) := by
        gcongr with k
        have hℓ_le : ∀ ℓ : ℕ, ∑ F : Fin 2 → Fin (2 ^ ℓ), ∫⁻ x, disc (cell k ℓ F ∩ ann k) x ∂P ≤
            ENNReal.ofReal (min (2 * μ.real (ann k))
              ((2 : ℝ) ^ ℓ * Real.sqrt (μ.real (ann k) / N))) := fun ℓ ↦ by
          calc _ ≤ ENNReal.ofReal (∑ F : Fin 2 → Fin (2 ^ ℓ),
                  min (2 * μ.real (cell k ℓ F ∩ ann k))
                    (Real.sqrt (μ.real (cell k ℓ F ∩ ann k) / N))) := by
                rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
                  le_min (mul_nonneg (by norm_num) measureReal_nonneg) (Real.sqrt_nonneg _)]
                exact Finset.sum_le_sum fun F _ ↦ hdisc_int
                  ((measurableSet_fournierGuillinCell 2 k ℓ F).inter
                    (measurableSet_fournierGuillinAnnulus 2 k))
            _ ≤ _ := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hcs := sum_min_two_mul_sqrt_div_le
                  (p := fun F : Fin 2 → Fin (2 ^ ℓ) ↦ μ.real (cell k ℓ F ∩ ann k))
                  (fun _ ↦ measureReal_nonneg) (N : ℝ)
                rw [sum_measureReal_cell_inter_annulus μ k ℓ,
                  show Real.sqrt (Fintype.card (Fin 2 → Fin (2 ^ ℓ)) : ℝ) = (2 : ℝ) ^ ℓ by
                    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
                      Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_sq (by positivity)]] at hcs
                exact hcs
        set m := ENNReal.ofReal (min (2 * μ.real (ann k)) (Real.sqrt (μ.real (ann k) / N)))
        have htsum_le := (tsum_le_tsum fun ℓ ↦ mul_le_mul_right (hℓ_le ℓ) _).trans
          (tsum_ofReal_four_inv_mul_min_le (2 * μ.real (ann k)) (Real.sqrt (μ.real (ann k) / N)))
        calc _ ≤ m + 2 * m :=
              add_le_add (hdisc_int (measurableSet_fournierGuillinAnnulus 2 k)) htsum_le
          _ = 3 * m := by ring
    _ = ENNReal.ofReal 192 * ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ) ^ k *
          min (2 * μ.real (ann k)) (Real.sqrt (μ.real (ann k) / (N : ℝ)))) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [ENNReal.ofReal_mul (by positivity), show ENNReal.ofReal 192 = ENNReal.ofReal 64 * 3 by
          rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num]; ring

private lemma tsum_ennreal_eq_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, f k = f 0 + ∑' m : ℕ, f (m + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦
    le_iSup_of_le (n + 1) (by rw [Finset.sum_range_succ', add_comm]))
  cases n with
  | zero => simp
  | succ n => rw [Finset.sum_range_succ']; exact le_iSup_of_le n (by rw [add_comm])

private lemma tsum_ennreal_split (f : ℕ → ℝ≥0∞) (K : ℕ) :
    ∑' k : ℕ, f k = (∑ k ∈ Finset.range K, f k) + ∑' m : ℕ, f (K + m) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]; congr 1
    simpa only [add_zero, add_assoc, add_comm 1] using tsum_ennreal_eq_zero_add (fun m ↦ f (K + m))

private lemma measureReal_annulus_succ_le_markov {q : ℝ} (hq : 0 < q) (μ : Measure R2)
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ) (k : ℕ) :
    μ.real (ann (k + 1)) ≤ ((2 : ℝ) ^ q)⁻¹ ^ k * ∫ z, ‖z‖ ^ q ∂μ := by
  have hint : Integrable (fun z : R2 ↦ ‖z‖ ^ q) μ := by
    simpa only [ENNReal.toReal_ofReal hq.le, id_eq] using
      hμ.memLp_id.integrable_norm_rpow (by simp [hq]) (by simp)
  rw [inv_pow]; refine (le_inv_mul_iff₀ (by positivity)).2 ?_
  calc ((2 : ℝ) ^ q) ^ k * μ.real (ann (k + 1))
      = ∫ _ in ann (k + 1), ((2 : ℝ) ^ q) ^ k ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ z in ann (k + 1), ‖z‖ ^ q ∂μ :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _)) hint.integrableOn
          (measurableSet_fournierGuillinAnnulus 2 (k + 1)) fun z hz ↦ by
            rw [rpow_nat_comm two_pos]
            exact Real.rpow_le_rpow (by positivity)
              (two_pow_le_norm_of_mem_fournierGuillinAnnulus_succ hz) hq.le
    _ ≤ ∫ z, ‖z‖ ^ q ∂μ :=
        setIntegral_le_integral hint (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg z) q)

private lemma ofReal_integral_wasserstein_two_sq_le_geom_min {q : ℝ} (hq : 2 < q) (N : ℕ) [NeZero N]
    (μ : Measure R2) [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ) :
    ENNReal.ofReal (∫ x : Fin N → R2,
        (TauCeti.wassersteinEDist 2 (emp x) μ).toReal ^ 2 ∂(Measure.pi fun _ : Fin N ↦ μ)) ≤
      ENNReal.ofReal (192 * (1 + ∫ z, ‖z‖ ^ q ∂μ) / Real.sqrt N) +
        ENNReal.ofReal (1536 * (1 + ∫ z, ‖z‖ ^ q ∂μ)) *
          ∑' k : ℕ, ENNReal.ofReal
            (min ((4 / (2 : ℝ) ^ q) ^ k) ((4 / (2 : ℝ) ^ (q / 2)) ^ k / Real.sqrt N)) := by
  have hμ2 : TauCeti.HasFiniteMoment 2 μ :=
    hasFiniteMoment_mono (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq.le) hμ
  set A : ℝ := 1 + ∫ z, ‖z‖ ^ q ∂μ
  have hA1 : 1 ≤ A := le_add_of_nonneg_right
    (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg z) q)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  refine (ofReal_integral_wasserstein_two_sq_le_shell_tsum N μ hμ2).trans ?_
  rw [tsum_ennreal_eq_zero_add, mul_add]
  refine add_le_add ?_ ?_
  · have hp0 : μ.real (ann 0) ≤ 1 := by
      simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one] using
        measureReal_mono (μ := μ) (subset_univ (ann 0))
    have h0 : (4 : ℝ) ^ 0 * min (2 * μ.real (ann 0)) (Real.sqrt (μ.real (ann 0) / N)) ≤
        A / Real.sqrt N :=
      calc _ ≤ Real.sqrt (μ.real (ann 0) / N) := by rw [pow_zero, one_mul]; exact min_le_right _ _
        _ ≤ Real.sqrt (1 / (N : ℝ)) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hp0 hNpos.le)
        _ = 1 / Real.sqrt N := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        _ ≤ A / Real.sqrt N := div_le_div_of_nonneg_right hA1 (Real.sqrt_nonneg _)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h0 (by norm_num))
  · rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpk : μ.real (ann (k + 1)) ≤ ((2 : ℝ) ^ q)⁻¹ ^ k * A :=
      (measureReal_annulus_succ_le_markov (by linarith) μ hμ k).trans (by gcongr; linarith)
    have hsqrtA : Real.sqrt A ≤ A :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
    have hsqrt2 : Real.sqrt (((2 : ℝ) ^ q)⁻¹ ^ k) = ((2 : ℝ) ^ (q / 2))⁻¹ ^ k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (q / 2))⁻¹ ^ k)]
      congr 1; rw [← pow_mul, mul_comm k 2, pow_mul]; congr 1
      rw [inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (q / 2)) 2, ← Real.rpow_mul two_pos.le,
        show q / 2 * (2 : ℕ) = q by push_cast; ring]
    have hterm : (4 : ℝ) ^ (k + 1) * min (2 * μ.real (ann (k + 1)))
        (Real.sqrt (μ.real (ann (k + 1)) / N)) ≤
        8 * A * min ((4 / (2 : ℝ) ^ q) ^ k) ((4 / (2 : ℝ) ^ (q / 2)) ^ k / Real.sqrt N) := by
      conv_rhs => rw [mul_min_of_nonneg _ _ (by positivity)]
      refine le_min ?_ ?_
      · calc _ ≤ (4 : ℝ) ^ (k + 1) * (2 * (((2 : ℝ) ^ q)⁻¹ ^ k * A)) :=
              mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (by gcongr)) (by positivity)
          _ = 8 * A * (4 / (2 : ℝ) ^ q) ^ k := by rw [pow_succ, div_eq_mul_inv, mul_pow]; ring
      · calc _ ≤ (4 : ℝ) ^ (k + 1) * Real.sqrt (((2 : ℝ) ^ q)⁻¹ ^ k * A / N) :=
              mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
                (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hpk hNpos.le))) (by positivity)
          _ = (4 * Real.sqrt A) * ((4 : ℝ) ^ k * ((2 : ℝ) ^ (q / 2))⁻¹ ^ k / Real.sqrt N) := by
              rw [pow_succ, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), hsqrt2]
              ring
          _ ≤ (8 * A) * ((4 : ℝ) ^ k * ((2 : ℝ) ^ (q / 2))⁻¹ ^ k / Real.sqrt N) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 8 * A * ((4 / (2 : ℝ) ^ (q / 2)) ^ k / Real.sqrt N) := by
              simp only [div_eq_mul_inv, mul_pow]
    linarith

/-- **Supercritical moment regime (`q > 4`):** if `μ` on `ℝ²` has finite `q`-th moment with
`q > 4`, then `𝔼[W₂(μ_N, μ)²] ≤ C (1 + ∫ ‖z‖^q dμ) / √N` for a constant `C > 0` depending only on
`q`. -/
theorem exists_integral_wassersteinEDist_two_sq_empirical_le_of_four_lt {q : ℝ} (hq : 4 < q) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin 2)))
      [IsProbabilityMeasure μ], TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ →
      ∫ x : Fin N → EuclideanSpace ℝ (Fin 2),
          (TauCeti.wassersteinEDist 2
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) μ).toReal ^ 2
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        C * (1 + ∫ z, ‖z‖ ^ q ∂μ) / Real.sqrt N := by
  set β : ℝ := 4 / (2 : ℝ) ^ (q / 2)
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < 1 := (div_lt_one (by positivity)).2 (by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ < (2 : ℝ) ^ (q / 2) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  refine ⟨192 + 1536 * (1 - β)⁻¹, by positivity, fun N _ μ _ hμ ↦ ?_⟩
  set A : ℝ := 1 + ∫ z, ‖z‖ ^ q ∂μ
  have hA0 : 0 ≤ A := add_nonneg zero_le_one
    (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg z) q)
  have hgeom : ∑' k : ℕ, ENNReal.ofReal (β ^ k / Real.sqrt N) =
      ENNReal.ofReal ((1 - β)⁻¹ / Real.sqrt N) := by
    simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg hβ0 _)]
    rw [ENNReal.tsum_mul_right, tsum_ofReal_pow_eq hβ0 hβ1, ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  calc _ ≤ ENNReal.ofReal (192 * A / Real.sqrt N) +
            ENNReal.ofReal (1536 * A) * ∑' k : ℕ, ENNReal.ofReal (β ^ k / Real.sqrt N) := by
          refine (ofReal_integral_wasserstein_two_sq_le_geom_min (by linarith) N μ hμ).trans ?_
          gcongr with k; exact min_le_right _ _
    _ = ENNReal.ofReal ((192 + 1536 * (1 - β)⁻¹) * A / Real.sqrt N) := by
          rw [hgeom, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Critical moment regime (`q = 4`):** if `μ` on `ℝ²` has finite fourth moment, then
`𝔼[W₂(μ_N, μ)²] ≤ C (1 + ∫ ‖z‖^4 dμ) log(2 + N) / √N` for an absolute constant `C > 0`. -/
theorem exists_integral_wassersteinEDist_two_sq_empirical_le_of_eq_four :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin 2)))
      [IsProbabilityMeasure μ], TauCeti.HasFiniteMoment 4 μ →
      ∫ x : Fin N → EuclideanSpace ℝ (Fin 2),
          (TauCeti.wassersteinEDist 2
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) μ).toReal ^ 2
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        C * (1 + ∫ z, ‖z‖ ^ 4 ∂μ) * Real.log (2 + N) / Real.sqrt N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := (192 + 1536 * 4) * (Real.log 2)⁻¹
  refine ⟨C, by positivity, fun N _ μ _ hμ ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog_ge : Real.log 2 ≤ Real.log (2 + (N : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hlog_pos : 0 < Real.log (2 + (N : ℝ)) := lt_of_lt_of_le hlog2 hlog_ge
  have h1_le_log : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 + (N : ℝ)) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hlog2, one_mul]; exact hlog_ge
  set A : ℝ := 1 + ∫ z, ‖z‖ ^ 4 ∂μ
  have hA0 : 0 ≤ A := add_nonneg zero_le_one (integral_nonneg fun z ↦ by positivity)
  set K : ℕ := Nat.log 2 N + 1
  have h4K_ge : Real.sqrt N ≤ (4 : ℝ) ^ K := by
    have hN_lt_2K : (N : ℝ) < (2 : ℝ) ^ K := by
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two N
    have hsqrt_le : Real.sqrt N ≤ (N : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hNpos.le)
    rw [← two_pow_sq K]; nlinarith
  have hK_le : (K : ℝ) ≤ 2 * (Real.log 2)⁻¹ * Real.log (2 + (N : ℝ)) := by
    have h2log : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne N)
    have hlogK : (Nat.log 2 N : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (2 + (N : ℝ)) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hlog2, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by linarith)
    have : (K : ℝ) = (Nat.log 2 N : ℝ) + 1 := by simp [K]
    linarith
  have htsum : ∑' k : ℕ, ENNReal.ofReal
      (min ((4 / (2 : ℝ) ^ (4 : ℝ)) ^ k) ((4 / (2 : ℝ) ^ ((4 : ℝ) / 2)) ^ k / Real.sqrt N)) ≤
      ENNReal.ofReal (4 * (Real.log 2)⁻¹ * Real.log (2 + (N : ℝ)) / Real.sqrt N) := by
    rw [show 4 / (2 : ℝ) ^ (4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
      show 4 / (2 : ℝ) ^ ((4 : ℝ) / 2) = 1 by norm_num]
    simp_rw [one_pow]; rw [tsum_ennreal_split _ K]
    calc _ ≤ ENNReal.ofReal ((K : ℝ) / Real.sqrt N) + ENNReal.ofReal (2 / Real.sqrt N) := by
          refine add_le_add ?_ ?_
          · exact (Finset.sum_le_sum fun _ _ ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)
              ).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div])
          · calc _ ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ K) * ∑' m : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) := by
                  rw [← ENNReal.tsum_mul_left]
                  exact tsum_le_tsum fun m ↦ (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq
                    (by rw [pow_add, ENNReal.ofReal_mul (by positivity)])
              _ ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ K) * 2 := by
                  have := tsum_ofReal_four_inv_pow_le_two; gcongr
              _ ≤ ENNReal.ofReal (2 / Real.sqrt N) := by
                  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                    ← ENNReal.ofReal_mul (by positivity)]
                  have hinv : (4 : ℝ)⁻¹ ^ K ≤ (Real.sqrt N)⁻¹ := by
                    rw [inv_pow]; exact inv_anti₀ (Real.sqrt_pos.2 hNpos) h4K_ge
                  exact ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_inv]; linarith)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith)
            (Real.sqrt_nonneg _))
  have hbase := ofReal_integral_wasserstein_two_sq_le_geom_min (q := 4) (by norm_num) N μ
    (by simpa using hμ)
  rw [show (∫ z : R2, ‖z‖ ^ (4 : ℝ) ∂μ) =
    ∫ z : R2, ‖z‖ ^ 4 ∂μ by simp_rw [Real.rpow_ofNat]] at hbase
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  calc _ ≤ ENNReal.ofReal (192 * A / Real.sqrt N +
            1536 * A * (4 * (Real.log 2)⁻¹ * Real.log (2 + (N : ℝ)) / Real.sqrt N)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity)]
          exact hbase.trans (add_le_add le_rfl (mul_le_mul_right htsum _))
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have h192 : 192 * A / Real.sqrt N ≤
              192 * (Real.log 2)⁻¹ * A * Real.log (2 + (N : ℝ)) / Real.sqrt N :=
            div_le_div_of_nonneg_right (by
              have := mul_le_mul_of_nonneg_left h1_le_log (by positivity : (0 : ℝ) ≤ 192 * A)
              linarith) (Real.sqrt_nonneg _)
          have hCeq : C * A * Real.log (2 + (N : ℝ)) / Real.sqrt N =
              192 * (Real.log 2)⁻¹ * A * Real.log (2 + (N : ℝ)) / Real.sqrt N +
              1536 * A * (4 * (Real.log 2)⁻¹ * Real.log (2 + (N : ℝ)) / Real.sqrt N) := by
            dsimp only [C]; ring
          linarith)

private lemma sum_pow_le_of_one_lt {β : ℝ} (hβ : 1 < β) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), β ^ k ≤ (β / (β - 1)) * β ^ K := by
  have hle : (β - 1) * ∑ k ∈ Finset.range (K + 1), β ^ k ≤ β * β ^ K := by
    rw [mul_comm, geom_sum_mul, pow_succ']; linarith
  rw [div_mul_eq_mul_div]; exact (le_div_iff₀' (sub_pos.2 hβ)).2 hle

/-- **Subcritical (heavy-tailed) moment regime (`2 < q < 4`):** if `μ` on `ℝ²` has finite `q`-th
moment with `2 < q < 4`, then `𝔼[W₂(μ_N, μ)²] ≤ C (1 + ∫ ‖z‖^q dμ) N^(-(q-2)/q)` for a constant
`C > 0` depending only on `q`. -/
theorem exists_integral_wassersteinEDist_two_sq_empirical_le_of_lt_four {q : ℝ}
    (hq2 : 2 < q) (hq4 : q < 4) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (μ : Measure (EuclideanSpace ℝ (Fin 2)))
      [IsProbabilityMeasure μ], TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ →
      ∫ x : Fin N → EuclideanSpace ℝ (Fin 2),
          (TauCeti.wassersteinEDist 2
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) μ).toReal ^ 2
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        C * (1 + ∫ z, ‖z‖ ^ q ∂μ) * (N : ℝ) ^ (-((q - 2) / q)) := by
  set α : ℝ := 4 / (2 : ℝ) ^ q; set β : ℝ := 4 / (2 : ℝ) ^ (q / 2)
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α < 1 := (div_lt_one (by positivity)).2 (by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ < (2 : ℝ) ^ q := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq2)
  have hβ1 : 1 < β := (one_lt_div (by positivity)).2 (by
    calc (2 : ℝ) ^ (q / 2) < (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 4 := by norm_num)
  have h1α : 0 < 1 - α := sub_pos.2 hα1; have hβm : 0 < β - 1 := sub_pos.2 hβ1
  set C : ℝ := 192 + 1536 * (β / (β - 1) + (1 - α)⁻¹)
  refine ⟨C, by positivity, fun N _ μ _ hμ ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNpos : (0 : ℝ) < N := by linarith
  set A : ℝ := 1 + ∫ z, ‖z‖ ^ q ∂μ
  have hA0 : 0 ≤ A := add_nonneg zero_le_one
    (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg z) q)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set t : ℝ := (N : ℝ) ^ ((1 : ℝ) / q)
  have ht1 : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  set K : ℕ := Nat.floor (Real.log t / Real.log 2)
  have h2K_le : (2 : ℝ) ^ K ≤ t := (Real.log_le_log_iff (by positivity) (by linarith)).1 (by
    rw [Real.log_pow]; exact (le_div_iff₀ hlog2).1
      (Nat.floor_le (div_nonneg (Real.log_nonneg ht1) hlog2.le)))
  have ht_lt_2K1 : t < (2 : ℝ) ^ (K + 1) :=
    (Real.log_lt_log_iff (by linarith) (by positivity)).1 (by
    rw [Real.log_pow]; push_cast; exact (div_lt_iff₀ hlog2).1 (Nat.lt_floor_add_one _))
  have hβK_le : β ^ K / Real.sqrt N ≤ (N : ℝ) ^ (-((q - 2) / q)) := by
    have hpow : β ^ K ≤ (N : ℝ) ^ ((2 - q / 2) / q) := by
      rw [show β = (2 : ℝ) ^ (2 - q / 2) by
          dsimp only [β]; rw [show (4 : ℝ) =
            (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_sub two_pos],
        rpow_nat_comm two_pos]
      exact (Real.rpow_le_rpow (by positivity) h2K_le (by linarith)).trans_eq
        (by rw [← Real.rpow_mul hNpos.le]; congr 1; ring)
    calc β ^ K / Real.sqrt N ≤ (N : ℝ) ^ ((2 - q / 2) / q) / (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]; exact div_le_div_of_nonneg_right hpow (by positivity)
      _ = (N : ℝ) ^ (-((q - 2) / q)) := by rw [← Real.rpow_sub hNpos]; congr 1; field_simp; ring
  have hαK1_le : α ^ (K + 1) ≤ (N : ℝ) ^ (-((q - 2) / q)) := by
    rw [show α = ((2 : ℝ) ^ (q - 2))⁻¹ by
        dsimp only [α]; rw [← Real.rpow_neg two_pos.le, neg_sub,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_sub two_pos],
      inv_pow, rpow_nat_comm two_pos]
    have hpow : (N : ℝ) ^ ((q - 2) / q) ≤ ((2 : ℝ) ^ (K + 1)) ^ (q - 2) :=
      (show (N : ℝ) ^ ((q - 2) / q) = t ^ (q - 2) by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
        ).trans_le (Real.rpow_le_rpow (by linarith) ht_lt_2K1.le (by linarith))
    exact (inv_anti₀ (by positivity) hpow).trans_eq (Real.rpow_neg hNpos.le _).symm
  have htsum : ∑' k : ℕ, ENNReal.ofReal (min (α ^ k) (β ^ k / Real.sqrt N)) ≤
      ENNReal.ofReal ((β / (β - 1) + (1 - α)⁻¹) * (N : ℝ) ^ (-((q - 2) / q))) := by
    rw [tsum_ennreal_split _ (K + 1), add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · calc _ ≤ ENNReal.ofReal ((∑ k ∈ Finset.range (K + 1), β ^ k) / Real.sqrt N) := by
            rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
            exact Finset.sum_le_sum fun _ _ ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
            calc _ ≤ (β / (β - 1)) * (β ^ K / Real.sqrt N) := by
                  rw [← mul_div_assoc]
                  exact div_le_div_of_nonneg_right (sum_pow_le_of_one_lt hβ1 K) (Real.sqrt_nonneg _)
              _ ≤ _ := mul_le_mul_of_nonneg_left hβK_le (by positivity))
    · calc _ ≤ ENNReal.ofReal (α ^ (K + 1)) * ∑' m : ℕ, ENNReal.ofReal (α ^ m) := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_le_tsum fun m ↦ (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq
              (by rw [pow_add, ENNReal.ofReal_mul (pow_nonneg hα0 _)])
        _ = ENNReal.ofReal ((1 - α)⁻¹ * α ^ (K + 1)) := by
            rw [tsum_ofReal_pow_eq hα0 hα1, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hαK1_le (by positivity))
  have hsqrtN_le : (1 : ℝ) / Real.sqrt N ≤ (N : ℝ) ^ (-((q - 2) / q)) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    rw [neg_le_neg_iff, div_le_iff₀ (by linarith)]; linarith
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  calc _ ≤ ENNReal.ofReal (192 * A * (1 / Real.sqrt N) +
            1536 * (β / (β - 1) + (1 - α)⁻¹) * A * (N : ℝ) ^ (-((q - 2) / q))) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            show 192 * A * (1 / Real.sqrt N) = 192 * A / Real.sqrt N by ring,
            show 1536 * (β / (β - 1) + (1 - α)⁻¹) * A * (N : ℝ) ^ (-((q - 2) / q)) =
              1536 * A * ((β / (β - 1) + (1 - α)⁻¹) * (N : ℝ) ^ (-((q - 2) / q))) by ring,
            ENNReal.ofReal_mul (by positivity)]
          exact (ofReal_integral_wasserstein_two_sq_le_geom_min hq2 N μ hμ).trans
            (add_le_add le_rfl (mul_le_mul_right htsum _))
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have h192 := mul_le_mul_of_nonneg_left hsqrtN_le (by positivity : (0 : ℝ) ≤ 192 * A)
          have hCeq : C * A * (N : ℝ) ^ (-((q - 2) / q)) = 192 * A * (N : ℝ) ^ (-((q - 2) / q)) +
              1536 * (β / (β - 1) + (1 - α)⁻¹) * A * (N : ℝ) ^ (-((q - 2) / q)) := by
            dsimp only [C]; ring
          linarith)

/-- **Qualitative convergence:** for any probability measure `μ` on `ℝ²` with finite `q`-th moment
(`q > 2`), the expected squared $2$-Wasserstein empirical error converges to `0` as `N → ∞`. -/
theorem tendsto_integral_wassersteinEDist_two_sq_empirical_zero {q : ℝ} (hq : 2 < q)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ) :
    Tendsto
      (fun N : ℕ ↦
        ∫ x : Fin (N + 1) → EuclideanSpace ℝ (Fin 2),
            (TauCeti.wassersteinEDist 2
              (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) μ).toReal ^ 2
          ∂(Measure.pi fun _ : Fin (N + 1) ↦ μ))
      atTop (𝓝 0) := by
  set q' : ℝ := min q 3
  have hq'2 : 2 < q' := lt_min hq (by norm_num)
  have hq'4 : q' < 4 := lt_of_le_of_lt (min_le_right q 3) (by norm_num)
  have hμ' : TauCeti.HasFiniteMoment (ENNReal.ofReal q') μ :=
    hasFiniteMoment_mono (ENNReal.ofReal_le_ofReal (min_le_left q 3)) hμ
  obtain ⟨C, _, hC⟩ := exists_integral_wassersteinEDist_two_sq_empirical_le_of_lt_four hq'2 hq'4
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ hC (N + 1) μ hμ') ?_
  have hpow : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-((q' - 2) / q'))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (div_pos (by linarith) (by linarith))).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simpa only [mul_zero] using hpow.const_mul (C * (1 + ∫ z, ‖z‖ ^ q' ∂μ))

end MomentRegimes

/-! ### 4. Sharpness lower bound and counterexample at `q = 5 / 2` -/

section SharpnessCounterexample

private def dyadicAtom (k : ℕ) : R2 := WithLp.toLp 2 ![((2 : ℝ) ^ k), 0]

private lemma norm_dyadicAtom (k : ℕ) : ‖dyadicAtom k‖ = (2 : ℝ) ^ k := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [dyadicAtom, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]

private lemma dist_dyadicAtom_ge {m k : ℕ} (hmk : m ≠ k) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ k ≤ dist (dyadicAtom m) (dyadicAtom k) := by
  have hd : dist (dyadicAtom m) (dyadicAtom k) = |(2 : ℝ) ^ m - (2 : ℝ) ^ k| := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [dyadicAtom, Real.sqrt_sq_eq_abs]
  rw [hd]
  rcases lt_or_gt_of_ne hmk with hlt | hgt
  · have hle : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hlt
    rw [pow_succ'] at hle; have : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [abs_of_nonpos (by linarith)]; linarith
  · have hle : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hgt
    rw [pow_succ'] at hle; have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [abs_of_nonneg (by linarith)]; linarith

private lemma bernoulli_sub_le_pow {t : ℝ} (ht1 : t ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * t ≤ (1 - t) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast; rw [pow_succ]
    calc 1 - ((N : ℝ) + 1) * t ≤ (1 - (N : ℝ) * t) * (1 - t) := by
          nlinarith [mul_nonneg (Nat.cast_nonneg N) (sq_nonneg t)]
      _ ≤ (1 - t) ^ N * (1 - t) := mul_le_mul_of_nonneg_right ih (sub_nonneg.2 ht1)

private lemma not_le_log_rpow_div_sqrt_of_ge_neg_third {f : ∀ N : ℕ, [NeZero N] → ℝ}
    (hlow : ∀ (N : ℕ) [NeZero N], (1 / 24 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ f N) :
    ¬ ∃ C γ : ℝ, ∀ (N : ℕ) [NeZero N], f N ≤ C * (Real.log (2 + N)) ^ γ / Real.sqrt N := by
  rintro ⟨C, γ, hCγ⟩
  set γ' : ℝ := max γ 1
  have hγ'pos : 0 < γ' := lt_of_lt_of_le zero_lt_one (le_max_right γ 1)
  have h2N_top : Tendsto (fun N : ℕ ↦ (2 : ℝ) + ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_add_const_left _ (2 : ℝ)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlog_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (2 + ((N + 1 : ℕ) : ℝ)) :=
    (Real.tendsto_log_atTop.comp h2N_top).eventually (Filter.eventually_ge_atTop 1)
  have hlim0 : Tendsto (fun N : ℕ ↦
      max C 0 * (Real.log (2 + ((N + 1 : ℕ) : ℝ))) ^ γ' / ((N + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ))
      atTop (𝓝 0) := by
    have hrpow : Tendsto (fun N : ℕ ↦
        (Real.log (2 + ((N + 1 : ℕ) : ℝ)) / (2 + ((N + 1 : ℕ) : ℝ)) ^ (1 / (6 * γ'))) ^ γ')
        atTop (𝓝 0) := by
      have h0 := ((isLittleO_log_rpow_atTop
          (by positivity : (0 : ℝ) < 1 / (6 * γ'))).tendsto_div_nhds_zero.comp
        h2N_top).rpow_const (Or.inr hγ'pos.le)
      simpa only [Function.comp_def, Real.zero_rpow hγ'pos.ne'] using h0
    refine squeeze_zero' (Eventually.of_forall fun N ↦ div_nonneg (mul_nonneg (le_max_right C 0)
      (Real.rpow_nonneg (Real.log_nonneg (by push_cast; linarith)) _)) (by positivity)) ?_
      (by simpa only [mul_zero] using hrpow.const_mul (max C 0 * (3 : ℝ) ^ (1 / 6 : ℝ)))
    filter_upwards [hlog_ev] with N hlogN
    have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [Real.div_rpow (by linarith) (by positivity), ← Real.rpow_mul (by linarith),
      show 1 / (6 * γ') * γ' = 1 / 6 by field_simp]
    have hden : (2 + ((N + 1 : ℕ) : ℝ)) ^ (1 / 6 : ℝ) ≤
        (3 : ℝ) ^ (1 / 6 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    calc _ = max C 0 * (3 : ℝ) ^ (1 / 6 : ℝ) * (Real.log (2 + ((N + 1 : ℕ) : ℝ))) ^ γ' *
            ((3 : ℝ) ^ (1 / 6 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ))⁻¹ := by
          rw [mul_inv]; field_simp
      _ ≤ max C 0 * (3 : ℝ) ^ (1 / 6 : ℝ) * (Real.log (2 + ((N + 1 : ℕ) : ℝ))) ^ γ' *
            ((2 + ((N + 1 : ℕ) : ℝ)) ^ (1 / 6 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden)
            (mul_nonneg (mul_nonneg (le_max_right C 0) (by positivity))
              (Real.rpow_nonneg (by linarith) _))
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hge_ev : ∀ᶠ N : ℕ in atTop, (1 / 24 : ℝ) ≤
      max C 0 * (Real.log (2 + ((N + 1 : ℕ) : ℝ))) ^ γ' / ((N + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) := by
    filter_upwards [hlog_ev] with N hlogN
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos N)
    have hmul := mul_le_mul_of_nonneg_right ((hlow (N + 1)).trans (hCγ (N + 1)))
      (Real.sqrt_nonneg ((N + 1 : ℕ) : ℝ))
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 hNpos).ne', Real.sqrt_eq_rpow, mul_assoc,
      ← Real.rpow_add hNpos, show -(1 / 3 : ℝ) + 1 / 2 = 1 / 6 by norm_num] at hmul
    exact (le_div_iff₀ (by positivity)).2 (hmul.trans
      ((mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (by linarith) _)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlogN (le_max_left γ 1))
          (le_max_right C 0))))
  exact absurd (ge_of_tendsto hlim0 hge_ev) (by norm_num)

/-- **Sharpness in the heavy-tailed regime (`q = 5 / 2`):** there exists a discrete probability
measure `μ` on `ℝ²` with finite `(5 / 2)`-th moment such that `𝔼[W₂(μ_N, μ)²] ≥ (1 / 24) N^(-1/3)`
for every `N ≥ 1`; in particular, no bound of the form `C (log(2 + N))^γ / √N` can hold. -/
theorem exists_not_fournierGuillin_twoDim_sqrtN_log_of_moment_five_halves :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure μ),
      TauCeti.HasFiniteMoment (ENNReal.ofReal (5 / 2)) μ ∧
      (∀ (N : ℕ) [NeZero N], (1 / 24 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        ∫ x : Fin N → EuclideanSpace ℝ (Fin 2),
            (TauCeti.wassersteinEDist 2
              (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) μ).toReal ^ 2
          ∂(Measure.pi fun _ : Fin N ↦ μ)) ∧
      ¬ ∃ C γ : ℝ, ∀ (N : ℕ) [NeZero N],
        ∫ x : Fin N → EuclideanSpace ℝ (Fin 2),
            (TauCeti.wassersteinEDist 2
              (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) μ).toReal ^ 2
          ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
        C * (Real.log (2 + N)) ^ γ / Real.sqrt N := by
  let μ : Measure R2 :=
    (7 / 8 : ℝ≥0∞) • Measure.sum (fun k : ℕ ↦ ((8 : ℝ≥0∞)⁻¹ ^ k) • Measure.dirac (dyadicAtom k))
  have h78 : (7 / 8 : ℝ≥0∞) = ENNReal.ofReal (7 / 8) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have h34e : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have h8inv : (8 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (8 : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h8 : (1 : ℝ≥0∞) - 8⁻¹ = 7 / 8 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, h8inv,
      ← ENNReal.ofReal_sub _ (by norm_num), h78]; norm_num
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one, ENNReal.tsum_geometric, h8]
    exact ENNReal.mul_inv_cancel (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num))⟩
  have hmom : TauCeti.HasFiniteMoment (ENNReal.ofReal (5 / 2)) μ := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num) 0 μ,
      ENNReal.toReal_ofReal (by norm_num)]
    have h25 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 6 := le_of_sq_le_sq (by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul two_pos.le]; norm_num)
      (by norm_num)
    have hmed : Measurable fun y : R2 ↦ edist (0 : R2) y ^ (5 / 2 : ℝ) :=
      (continuous_const.edist continuous_id).measurable.pow_const _
    refine (lt_of_le_of_lt (b := (7 / 8 : ℝ≥0∞) * ∑' k : ℕ, (3 / 4 : ℝ≥0∞) ^ k) ?_ ?_).ne
    · simp only [μ, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]; gcongr with k
      rw [lintegral_dirac' _ hmed, edist_dist, dist_zero_left, norm_dyadicAtom,
        ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) (by norm_num),
        ← rpow_nat_comm two_pos, h8inv, ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow, h34e, ← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith) k)
    · rw [show (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) from h34e]
      simp_rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      rw [tsum_ofReal_pow_eq (by norm_num) (by norm_num)]
      exact ENNReal.mul_lt_top (ENNReal.div_lt_top (by norm_num) (by norm_num))
        ENNReal.ofReal_lt_top
  have hmom2 : TauCeti.HasFiniteMoment 2 μ := hasFiniteMoment_mono
    (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by norm_num)) hmom
  have hlower : ∀ (N : ℕ) [NeZero N], (1 / 24 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      ∫ x : Fin N → R2,
          (TauCeti.wassersteinEDist 2 (emp x) μ).toReal ^ 2 ∂(Measure.pi fun _ : Fin N ↦ μ) :=
    fun N _ ↦ by
    have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN1
    set k : ℕ := Nat.clog 8 (2 * N)
    set B : Set R2 := Metric.ball (dyadicAtom k) ((1 / 2 : ℝ) * (2 : ℝ) ^ k)
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hmem_B : ∀ m : ℕ, dyadicAtom m ∈ B ↔ m = k := fun m ↦
      ⟨fun hm ↦ by by_contra hne; have :=
        dist_dyadicAtom_ge hne; rw [Metric.mem_ball] at hm; linarith,
       by rintro rfl; rw [Metric.mem_ball, dist_self]; positivity⟩
    have hμ_sing : μ {dyadicAtom k} = (7 / 8 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ ^ k := by
      simp only [μ, smul_apply, smul_eq_mul, Measure.sum_apply _ (measurableSet_singleton _)]
      congr 1; rw [tsum_eq_single k]; · simp
      · intro m hm
        have hne : dyadicAtom m ≠ dyadicAtom k := fun h ↦
          absurd (h ▸ (hmem_B k).2 rfl) (by rw [hmem_B]; exact hm)
        simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]
    have hμ_B : μ B = (7 / 8 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ ^ k := by
      simp only [μ, smul_apply, smul_eq_mul, Measure.sum_apply _ hB_meas]
      congr 1; rw [tsum_eq_single k]; · simp [(hmem_B k).2 rfl]
      · intro m hm; simp [Measure.dirac_apply' _ hB_meas, hmem_B, hm]
    let P : Measure (Fin N → R2) := Measure.pi fun _ : Fin N ↦ μ
    set S : Set (Fin N → R2) := Set.univ.pi fun _ ↦ Bᶜ
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ hB_meas.compl
    have hW_lower : ∀ x ∈ S, (7 / 32 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤
        (TauCeti.wassersteinEDist 2 (emp x) μ).toReal ^ 2 := fun x hx ↦ by
      have hempB : emp x B = 0 := by
        rw [emp, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, sum_apply]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB_meas,
            Set.indicator_of_notMem (hx i (mem_univ i)), mul_zero]
      have htc : ENNReal.ofReal ((7 / 32 : ℝ) * (2 : ℝ)⁻¹ ^ k) ≤
          TauCeti.wassersteinEDist 2 (emp x) μ ^ (2 : ℝ) := by
        have hW := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (emp x) μ
        simp only [ENNReal.toReal_ofNat] at hW; rw [hW]
        refine TauCeti.le_transportCost fun π hπ ↦ ?_
        have hπ_zero : π (B ×ˢ {dyadicAtom k}) = 0 := le_antisymm
          ((measure_mono (Set.prod_mono Subset.rfl (subset_univ _))).trans_eq (by
            rw [Set.prod_univ, ← Measure.fst_apply hB_meas, hπ.fst_eq, hempB])) zero_le
        have hπ_mass : π (Bᶜ ×ˢ {dyadicAtom k}) = (7 / 8 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ ^ k := by
          have htot : π (Set.univ ×ˢ {dyadicAtom k}) = μ {dyadicAtom k} := by
            rw [← hπ.snd_eq, Measure.snd_apply (measurableSet_singleton _), ← Set.univ_prod]
          rw [show (Set.univ : Set _) ×ˢ ({dyadicAtom k} : Set _) =
                (B ×ˢ {dyadicAtom k}) ∪ (Bᶜ ×ˢ {dyadicAtom k}) by
                rw [← Set.union_prod, Set.union_compl_self],
            measure_union (Set.disjoint_prod.2 (Or.inl disjoint_compl_right))
              (hB_meas.compl.prod (measurableSet_singleton _)), hπ_zero, zero_add] at htot
          rw [htot, hμ_sing]
        calc ENNReal.ofReal ((7 / 32 : ℝ) * (2 : ℝ)⁻¹ ^ k)
            = ENNReal.ofReal ((1 / 4 : ℝ) * (4 : ℝ) ^ k) * ((7 / 8 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ ^ k)
              := by
              rw [h78, h8inv, ← ENNReal.ofReal_pow (by norm_num),
                ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [show (2 : ℝ)⁻¹ ^ k = (4 : ℝ) ^ k * (8 : ℝ)⁻¹ ^ k by
                rw [← mul_pow]; congr 1; norm_num]; ring
          _ = ∫⁻ _ in Bᶜ ×ˢ {dyadicAtom k}, ENNReal.ofReal ((1 / 4 : ℝ) * (4 : ℝ) ^ k) ∂π := by
              rw [setLIntegral_const, hπ_mass]
          _ ≤ ∫⁻ z in Bᶜ ×ˢ {dyadicAtom k}, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
              refine setLIntegral_mono' (hB_meas.compl.prod (measurableSet_singleton _))
                fun z hz ↦ ?_
              have hz1 : (1 / 2 : ℝ) * (2 : ℝ) ^ k ≤ dist z.1 (dyadicAtom k) :=
                le_of_not_gt (hz.1 : ¬ dist z.1 (dyadicAtom k) < _)
              rw [hz.2, ENNReal.rpow_two, edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
              have hsq := pow_le_pow_left₀ (by positivity) hz1 2
              rw [mul_pow, two_pow_sq k] at hsq; exact ENNReal.ofReal_le_ofReal (by linarith)
          _ ≤ ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π := setLIntegral_le_lintegral _ _
      have hae : ∀ᵐ y ∂(emp x), y ∈ (Finset.univ.image x : Set R2) := by
        rw [ae_iff, emp, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, sum_apply]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [smul_apply, smul_eq_mul,
            show {a | a ∉ (Finset.univ.image x : Set R2)} =
              (Finset.univ.image x : Set R2)ᶜ from rfl,
            Measure.dirac_apply' _ (Finset.measurableSet _).compl,
            Set.indicator_of_notMem (by simp), mul_zero]
      have hfin : TauCeti.wassersteinEDist 2 (emp x) μ ≠ ∞ :=
        (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
          (TauCeti.hasFiniteMoment_of_ae_mem_finset (s := Finset.univ.image x) 0 hae)).1 hmom2
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_toReal hfin,
        ← ENNReal.ofReal_pow ENNReal.toReal_nonneg] at htc
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 htc
    have hPS : (9 / 16 : ℝ) ≤ P.real S := by
      have h8k1 : (8 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hμBc : μ Bᶜ = ENNReal.ofReal (1 - (7 / 8 : ℝ) * (8 : ℝ)⁻¹ ^ k) := by
        rw [measure_compl hB_meas (measure_ne_top μ B), measure_univ, hμ_B,
          show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, h78, h8inv,
          ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_sub _ (by positivity)]
      have hPeq : P S = ENNReal.ofReal ((1 - (7 / 8 : ℝ) * (8 : ℝ)⁻¹ ^ k) ^ N) := by
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hμBc,
          ← ENNReal.ofReal_pow (by linarith)]
      have h8k : (2 * N : ℝ) ≤ (8 : ℝ) ^ k := by
        exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 8) (2 * N)
      have hbern := bernoulli_sub_le_pow (t := (7 / 8 : ℝ) * (8 : ℝ)⁻¹ ^ k) (by linarith) N
      have hN8 : (N : ℝ) * (8 : ℝ)⁻¹ ^ k ≤ 1 / 2 := by
        rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
      rw [Measure.real_def, hPeq, ENNReal.toReal_ofReal (pow_nonneg (by linarith) N)]; linarith
    have h2k_inv : (3 / 8 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (2 : ℝ)⁻¹ ^ k := by
      have hpred : 8 ^ (k - 1) < 2 * N := Nat.pow_pred_clog_lt_self 8 (by omega)
      have hk1 : 1 ≤ k := Nat.le_of_lt_succ (by
        by_contra h0; push Not at h0
        have := Nat.le_pow_clog (by norm_num : 1 < 8) (2 * N)
        rw [show Nat.clog 8 (2 * N) = 0 by omega] at this; omega)
      have h8k_lt : (8 : ℝ) ^ k ≤ 512 / 27 * N := by
        have h8nat : 8 ^ k = 8 * 8 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 from (Nat.sub_add_cancel hk1).symm, pow_succ']
        have hlt : (8 : ℝ) ^ k < 16 * N := by exact_mod_cast (by rw [h8nat]; omega : 8 ^ k < 16 * N)
        linarith
      have h2k_le : (2 : ℝ) ^ k ≤ (8 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
        le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) (by
          rw [← pow_mul, mul_comm k 3, pow_mul, show (2 : ℝ) ^ 3 = 8 by norm_num, mul_pow,
            ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hNpos.le]
          norm_num; exact h8k_lt)
      rw [inv_pow, Real.rpow_neg hNpos.le,
        show (3 / 8 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ = ((8 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ))⁻¹ by
          rw [mul_inv]; norm_num]
      exact inv_anti₀ (by positivity) h2k_le
    calc (1 / 24 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))
        ≤ (7 / 32 : ℝ) * ((3 / 8 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) * (9 / 16 : ℝ) := by
          rw [show (7 / 32 : ℝ) * ((3 / 8 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) * (9 / 16 : ℝ) =
            (189 / 4096 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ ((7 / 32 : ℝ) * (2 : ℝ)⁻¹ ^ k) * P.real S :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2k_inv (by norm_num)) hPS (by norm_num)
            (by positivity)
      _ = ∫ _ in S, (7 / 32 : ℝ) * (2 : ℝ)⁻¹ ^ k ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S, (TauCeti.wassersteinEDist 2 (emp x) μ).toReal ^ 2 ∂P :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P S))
            (integrable_wassersteinEDist_two_sq_empirical (ι := Fin N) μ hmom2).integrableOn
            hS_meas hW_lower
      _ ≤ ∫ x, (TauCeti.wassersteinEDist 2 (emp x) μ).toReal ^ 2 ∂P :=
          setIntegral_le_integral (integrable_wassersteinEDist_two_sq_empirical (ι :=
            Fin N) μ hmom2)
            (ae_of_all _ fun _ ↦ sq_nonneg _)
  exact ⟨μ, hprob, hmom, hlower, not_le_log_rpow_div_sqrt_of_ge_neg_third hlower⟩

end SharpnessCounterexample

end MeasureTheory
