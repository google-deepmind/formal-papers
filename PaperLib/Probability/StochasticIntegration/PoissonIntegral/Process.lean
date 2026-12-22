module

public import PaperLib.Probability.StochasticIntegration.PoissonIntegral.L2Isometry

import PaperLib.Probability.Martingale.ContinuousLpDoob
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Martingale.LpLimit

/-!
# Continuous-Time Compensated Poisson Stochastic Integral and Predictable Versions

Constructs the continuous-time càdlàg `L²` martingale stochastic integral
`ProbabilityTheory.compensatedPoissonIntegral ℱ N ν P H` for any filtered Poisson random measure
and any `H` in `IsCompensatedPoissonIntegrable ℱ ν P`:

1. **Continuous-time integral**: adaptedness, martingale property, a.s. right-continuity, `L²`
   identification with `compensatedPoissonIntegralL2`, Itô isometry, covariance, orthogonal
   increment isometry, linearity, congruence, time-cutoff localization, and continuous-time Doob
   $L^2$ maximal inequality.
2. **Predictable version**: `exists_isStronglyPredictable_ae_eq_compensatedPoissonIntegral`
   constructs a strongly predictable indistinguishable/pointwise-a.e. version via monotone
   left-limit approximations of elementary compensated Poisson integrals.
3. **Witnesses**: nontrivial unit-variance integral witness and non-integrability witness.

## Main declarations

* `ProbabilityTheory.indist_iff_forall_ae_eq_of_ae_rightContinuous`.
* `ProbabilityTheory.compensatedPoissonIntegral`,
  `ProbabilityTheory.stronglyAdapted_compensatedPoissonIntegral`,
  `ProbabilityTheory.martingale_compensatedPoissonIntegral`,
  `ProbabilityTheory.ae_rightContinuous_compensatedPoissonIntegral`,
  `ProbabilityTheory.memLp_compensatedPoissonIntegral`,
  `ProbabilityTheory.ae_eq_compensatedPoissonIntegralL2`,
  `ProbabilityTheory.compensatedPoissonIntegral_zero_ae_eq`,
  `ProbabilityTheory.integral_compensatedPoissonIntegral_eq_zero`,
  `ProbabilityTheory.eLpNorm_compensatedPoissonIntegral_eq`,
  `ProbabilityTheory.integral_sq_compensatedPoissonIntegral`,
  `ProbabilityTheory.integral_mul_compensatedPoissonIntegral`,
  `ProbabilityTheory.integral_sq_compensatedPoissonIntegral_sub`,
  `ProbabilityTheory.compensatedPoissonIntegral_add_indist`,
  `ProbabilityTheory.compensatedPoissonIntegral_const_mul_indist`,
  `ProbabilityTheory.compensatedPoissonIntegral_sub_indist`,
  `ProbabilityTheory.compensatedPoissonIntegral_congr_indist`,
  `ProbabilityTheory.compensatedPoissonIntegral_indicator_Iic_indist`,
  `ProbabilityTheory.integral_sq_iSup_Icc_compensatedPoissonIntegral_le`,
  `ProbabilityTheory.exists_isStronglyPredictable_ae_eq_compensatedPoissonIntegral`.
* `ProbabilityTheory.exists_nontrivial_compensatedPoissonIntegral_witness`,
  `ProbabilityTheory.exists_filteredPoisson_not_isCompensatedPoissonIntegrable`.

## References

* Anas Dheyab Khalaf, Xiangjun Wang, *Stochastic Volterra integral equations with jumps and
  non-Lipschitz coefficients*, arXiv:2009.06449 (2020) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

private lemma timeMeasure_prod_prod_Ioc_compl_zero {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} [SFinite P] {ν : Measure Z} [SFinite ν] (t : ℝ≥0) :
    (((TauCeti.Probability.timeMeasure t).prod P).prod ν)
      (((Set.Ioc 0 t)ᶜ ×ˢ Set.univ) ×ˢ Set.univ) = 0 := by
  have h1 : TauCeti.Probability.timeMeasure t (Set.Ioc 0 t)ᶜ = 0 := by
    rw [timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self,
      measure_empty]
  have h2 : ((TauCeti.Probability.timeMeasure t).prod P) ((Set.Ioc 0 t)ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, h1, zero_mul]
  rw [Measure.prod_prod, h2, zero_mul]

private lemma stronglyMeasurable_finset_sum_process {ι Ω : Type*} {m : MeasurableSpace Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by
      simpa only [Finset.sum_empty] using
        (stronglyMeasurable_const : StronglyMeasurable[m] (fun _ ↦ (0 : ℝ))))
    fun a s ha ih hf ↦ ?_
  simp_rw [Finset.sum_insert ha]
  exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

namespace ProbabilityTheory

/-! ### Continuous-time right-continuous martingale integral `compensatedPoissonIntegral` -/

section ContinuousTimeIntegral

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]

/-- Two `P`-almost surely right-continuous processes are indistinguishable if and only if they
agree `P`-almost surely at every fixed time `t : ℝ≥0`. -/
theorem indist_iff_forall_ae_eq_of_ae_rightContinuous {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [TopologicalSpace E] [T2Space E] {X Y : ℝ≥0 → Ω → E}
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun u ↦ Y u ω) (Set.Ioi t) t) :
    (X ≡ᵐ[P] Y) ↔ ∀ t : ℝ≥0, X t =ᵐ[P] Y t := by
  refine ⟨fun h t ↦ h.ae_eq_eval t, fun h ↦ ?_⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  filter_upwards [hX, hY, (ae_ball_iff hDc).2 fun d _ ↦ h d] with ω hcX hcY heq t
  have hseq (n : ℕ) : ∃ d : ℝ≥0, d ∈ Set.Ioo t (t + 1 / ((n : ℝ≥0) + 1)) ∩ D := by
    refine hDd.inter_open_nonempty _ isOpen_Ioo ⟨t + 1 / (2 * ((n : ℝ≥0) + 1)), ?_⟩
    have hn : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
    exact ⟨lt_add_of_pos_right t (by positivity),
      add_lt_add_right (one_div_lt_one_div_of_lt hn (lt_mul_of_one_lt_left hn one_lt_two)) t⟩
  choose d hd using hseq
  have hd_tend : Tendsto d atTop (𝓝[Set.Ioi t] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_, .of_forall fun n ↦ (hd n).1.1⟩
    have hhi : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (t : ℝ)) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun n ↦ NNReal.coe_le_coe.mpr (hd n).1.1.le) fun n ↦ ?_
    simpa only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using
      (NNReal.coe_lt_coe.mpr (hd n).1.2).le
  exact tendsto_nhds_unique ((hcX t).tendsto.comp hd_tend)
    (((hcY t).tendsto.comp hd_tend).congr fun n ↦ (heq (d n) (hd n).2).symm)

private lemma exists_compensatedPoissonIntegral {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SigmaFinite ν] {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) {H : ℝ≥0 → Ω → Z → ℝ}
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun u ↦ I u ω) (Set.Ioi t) t) ∧
      (∀ t : ℝ≥0, MemLp (I t) 2 P) ∧
      (∀ t : ℝ≥0, I t =ᵐ[P] compensatedPoissonIntegralL2 hN t (hH.toLp t)) := by
  have := hN.isProbabilityMeasure; let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have happrox (k : ℕ) :=
    exists_elemCompPoisson_sum_approx hN hH (k : ℝ≥0)
      (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (k + 1))
  let s0 (k : ℕ) := (happrox k).choose_spec
  let s1 (k : ℕ) := (s0 k).choose_spec
  let s2 (k : ℕ) := (s1 k).choose_spec
  let s3 (k : ℕ) := (s2 k).choose_spec
  let s4 (k : ℕ) := (s3 k).choose_spec
  let s5 (k : ℕ) := (s4 k).choose_spec
  let s6 (k : ℕ) := (s5 k).choose_spec
  let s7 (k : ℕ) := (s6 k).choose_spec
  let s8 (k : ℕ) := (s7 k).choose_spec
  let s9 (k : ℕ) := (s8 k).choose_spec
  let m : ℕ → ℕ := fun k ↦ (happrox k).choose
  let c : ∀ k, Fin (m k) → ℝ := fun k ↦ (s0 k).choose
  let a : ∀ k, Fin (m k) → ℝ≥0 := fun k ↦ (s1 k).choose
  let b : ∀ k, Fin (m k) → ℝ≥0 := fun k ↦ (s2 k).choose
  let A : ∀ k, Fin (m k) → Set Ω := fun k ↦ (s4 k).choose
  let B : ∀ k, Fin (m k) → Set Z := fun k ↦ (s6 k).choose
  let hspec (k : ℕ) := s9 k
  let I : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦
    ∑ i : Fin (m k), c k i * elemCompPoisson N ν (a k i) (b k i) (A k i) (B k i) t ω
  have hI_adap (k : ℕ) : StronglyAdapted ℱ (I k) := (hspec k).1
  have hI_mart (k : ℕ) : Martingale (I k) ℱ P := (hspec k).2.1
  have hI_rc (k : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun u ↦ I k u ω) (Set.Ioi t) t :=
    (hspec k).2.2.1
  have hI_Lp (k : ℕ) (t : ℝ≥0) : MemLp (I k t) 2 P := (hspec k).2.2.2.1 t
  have hI_bound (k : ℕ) {t : ℝ≥0} (htk : t ≤ (k : ℝ≥0)) :
      eLpNorm (fun ω ↦ I k t ω - compensatedPoissonIntegralL2 hN t (hH.toLp t) ω) 2 P ≤
        ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (k + 1)) :=
    (hspec k).2.2.2.2 t htk
  have herr_sum (M : ℕ) : (∑' k : ℕ, P {ω | ∃ t ≤ (M : ℝ≥0),
      (2 : ℝ)⁻¹ ^ k < ‖I (k + 1) t ω - I k t ω‖}) ≠ ∞ := by
    have hbound (k : ℕ) (hk : M ≤ k) :
        P {ω | ∃ t ≤ (M : ℝ≥0), (2 : ℝ)⁻¹ ^ k < ‖I (k + 1) t ω - I k t ω‖} ≤ (4 : ℝ≥0∞)⁻¹ ^ k := by
      let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ I (k + 1) t ω - I k t ω
      have hD_mart : Martingale D ℱ P := (hI_mart (k + 1)).sub (hI_mart k)
      have hD_rc : ∀ᵐ ω ∂P, ∀ t < (M : ℝ≥0), ContinuousWithinAt (fun u ↦ D u ω) (Set.Ioi t) t := by
        filter_upwards [hI_rc (k + 1), hI_rc k] with ω h1 h2 t _; exact (h1 t).sub (h2 t)
      have hD_bdd := hD_mart.ae_bddAbove_Icc_norm_of_rightContinuous hD_rc
      let S_fn : Ω → ℝ := fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) M, ‖D t ω‖
      have hS_doob : eLpNorm S_fn 2 P ≤ 2 * eLpNorm (D (M : ℝ≥0)) 2 P := by
        have h := hD_mart.eLpNorm_iSup_Icc_norm_le_of_ennreal hD_rc (q := 2) (by norm_num)
          (by norm_num)
        rwa [show ((2 : ℝ≥0∞) / (2 - 1)) = 2 by
          rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ENNReal.add_sub_cancel_right ENNReal.one_ne_top,
            div_one]] at h
      have hDN_norm : eLpNorm (D (M : ℝ≥0)) 2 P ≤ 2 * (4 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
        have hdeq : D (M : ℝ≥0) =
            (fun ω ↦ I (k + 1) M ω - compensatedPoissonIntegralL2 hN M (hH.toLp M) ω) -
              (fun ω ↦ I k M ω - compensatedPoissonIntegralL2 hN M (hH.toLp M) ω) := by
          ext ω; simp [D]
        have hle1 : eLpNorm
            (fun ω ↦ I (k + 1) M ω - compensatedPoissonIntegralL2 hN M (hH.toLp M) ω) 2 P ≤
            (4 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
          refine (hI_bound (k + 1) (Nat.cast_le.mpr (hk.trans (Nat.le_succ k)))).trans ?_
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.ofReal_ofNat]
          exact pow_le_pow_of_le_one (a := (4 : ℝ≥0∞)⁻¹) zero_le (by norm_num) (Nat.le_succ _)
        have hle2 : eLpNorm
            (fun ω ↦ I k M ω - compensatedPoissonIntegralL2 hN M (hH.toLp M) ω) 2 P ≤
            (4 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
          refine (hI_bound k (Nat.cast_le.mpr hk)).trans_eq ?_
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
        rw [hdeq]
        calc eLpNorm ((fun ω ↦ I (k + 1) M ω - compensatedPoissonIntegralL2 hN M (hH.toLp M) ω) -
                (fun ω ↦ I k M ω - compensatedPoissonIntegralL2 hN M (hH.toLp M) ω)) 2 P
            ≤ eLpNorm (fun ω ↦ I (k + 1) M ω -
                  compensatedPoissonIntegralL2 hN M (hH.toLp M) ω) 2 P +
                eLpNorm (fun ω ↦ I k M ω - compensatedPoissonIntegralL2 hN M (hH.toLp M) ω) 2 P :=
              eLpNorm_sub_le one_le_two
          _ ≤ (4 : ℝ≥0∞)⁻¹ ^ (k + 1) + (4 : ℝ≥0∞)⁻¹ ^ (k + 1) := add_le_add hle1 hle2
          _ = 2 * (4 : ℝ≥0∞)⁻¹ ^ (k + 1) := (two_mul _).symm
      have hsub_ev : P {ω | ∃ t ≤ (M : ℝ≥0), (2 : ℝ)⁻¹ ^ k < ‖D t ω‖} ≤
          P {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ ‖S_fn ω‖ₑ} := by
        refine measure_mono_ae (hD_bdd.mono fun ω hbdd ⟨t, ht, hlt⟩ ↦ ?_)
        have hpos : 0 ≤ S_fn ω := (norm_nonneg (D 0 ω)).trans (le_ciSup hbdd ⟨0, zero_le, zero_le⟩)
        change (2 : ℝ≥0∞)⁻¹ ^ k ≤ ‖S_fn ω‖ₑ
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hpos]
        refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hlt.le.trans
          (le_ciSup hbdd ⟨t, zero_le, ht⟩)))
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      have hmeas := meas_ge_le_mul_pow_eLpNorm_eNorm P (p := 2) (ε := (2 : ℝ≥0∞)⁻¹ ^ k)
        two_ne_zero ENNReal.ofNat_ne_top (pow_ne_zero k (by norm_num))
        (fun hinf ↦ absurd hinf
          (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (two_ne_zero : (2 : ℝ≥0∞) ≠ 0))))
        (f := S_fn)
      rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.rpow_two] at hmeas
      refine hsub_ev.trans (hmeas.trans ?_)
      have hsq : eLpNorm S_fn 2 P ^ 2 ≤ ((4 : ℝ≥0∞)⁻¹ ^ k) ^ 2 := by
        have hmul : 2 * eLpNorm (D (M : ℝ≥0)) 2 P ≤ (4 : ℝ≥0∞)⁻¹ ^ k := by
          calc 2 * eLpNorm (D (M : ℝ≥0)) 2 P ≤ 2 * (2 * (4 : ℝ≥0∞)⁻¹ ^ (k + 1)) := by gcongr
            _ = (4 : ℝ≥0∞) * ((4 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ ^ k) := by rw [pow_succ']; ring
            _ = (4 : ℝ≥0∞)⁻¹ ^ k := by
                rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        gcongr; exact hS_doob.trans hmul
      have h24 : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      calc ((2 : ℝ≥0∞)⁻¹ ^ k)⁻¹ ^ 2 * eLpNorm S_fn 2 P ^ 2
          ≤ ((2 : ℝ≥0∞)⁻¹ ^ k)⁻¹ ^ 2 * ((4 : ℝ≥0∞)⁻¹ ^ k) ^ 2 := mul_le_mul_right hsq _
        _ = (4 : ℝ≥0∞)⁻¹ ^ k := by
            rw [ENNReal.inv_pow, inv_inv, ← mul_pow, ← mul_pow, h24, ← pow_mul, mul_comm k 2,
              pow_mul]
            congr 1; rw [← ENNReal.inv_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
    rw [← sum_add_tsum_compl (Finset.range M)]
    refine (ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top P _, ?_⟩).ne
    refine (tsum_le_tsum fun (k : ↥(Finset.range M : Set ℕ)ᶜ) ↦
      hbound k.val (by simpa using k.property)).trans_lt ?_
    refine (tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun k : ℕ ↦ (4 : ℝ≥0∞)⁻¹ ^ k)).trans_lt ?_
    rw [ENNReal.tsum_geometric]; norm_num
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop (fun k ↦ I k t ω)
  have hY_adap : StronglyAdapted ℱ Y := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t; exact StronglyMeasurable.limUnder fun k ↦ hI_adap k t
  have hbound : ∀ᵐ ω ∂P, ∀ M : ℕ, ∀ᶠ k in atTop, ∀ t ≤ (M : ℝ≥0),
      ‖I (k + 1) t ω - I k t ω‖ ≤ (2 : ℝ)⁻¹ ^ k :=
    ae_all_iff.mpr fun M ↦ (ae_eventually_notMem (herr_sum M)).mono fun ω hω ↦
      hω.mono fun k hk t ht ↦ le_of_not_gt fun h ↦ hk ⟨t, ht, h⟩
  have hpath : ∀ᵐ ω ∂P, (∀ M : ℕ, TendstoUniformlyOn (fun k t ↦ I k t ω) (fun t ↦ Y t ω) atTop
      (Set.Iic (M : ℝ≥0))) ∧ ∀ t : ℝ≥0, ContinuousWithinAt (fun u ↦ Y u ω) (Set.Ioi t) t := by
    filter_upwards [hbound, ae_all_iff.mpr hI_rc] with ω hω hrcω
    have hunif (M : ℕ) :
        TendstoUniformlyOn (fun k t ↦ I k t ω) (fun t ↦ Y t ω) atTop (Set.Iic (M : ℝ≥0)) := by
      have hs := tendstoUniformlyOn_tsum_nat_eventually
        (f := fun k t ↦ I (k + 1) t ω - I k t ω) (s := Set.Iic (M : ℝ≥0))
        (summable_geometric_of_abs_lt_one (by norm_num)) (hω M)
      have hconst : TendstoUniformlyOn (fun (_ : ℕ) t ↦ I 0 t ω) (fun t ↦ I 0 t ω) atTop
          (Set.Iic (M : ℝ≥0)) := fun _ hV ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hV
      have ht : TendstoUniformlyOn (fun k t ↦ I k t ω)
          (fun t ↦ (∑' k, (I (k + 1) t ω - I k t ω)) + I 0 t ω) atTop (Set.Iic (M : ℝ≥0)) := by
        have htel (k : ℕ) (t : ℝ≥0) :
            ∑ i ∈ Finset.range k, (I (i + 1) t ω - I i t ω) = I k t ω - I 0 t ω :=
          Finset.sum_range_sub (fun i ↦ I i t ω) k
        simpa only [Pi.add_def, htel, sub_add_cancel] using hs.add hconst
      exact ht.congr_right fun t ht' ↦ (ht.tendsto_at ht').limUnder_eq.symm
    refine ⟨hunif, fun t ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_gt t
    obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp (hunif M) (ε / 3)
      (by positivity)).exists_forall_of_atTop
    have hk_le (u : ℝ≥0) (hu : u ≤ (M : ℝ≥0)) : |Y u ω - I k u ω| < ε / 3 := by
      simpa only [Real.dist_eq] using hk k le_rfl u hu
    obtain ⟨δ, hδ, hrc⟩ := Metric.continuousWithinAt_iff.mp (hrcω k t) (ε / 3) (by positivity)
    refine ⟨min δ ((M : ℝ) - t), lt_min hδ (sub_pos.mpr (NNReal.coe_lt_coe.mpr hM)),
      fun u hu1 hu2 ↦ ?_⟩
    have huM : u ≤ (M : ℝ≥0) := by
      have hlt : dist u t < (M : ℝ) - t := hu2.trans_le (min_le_right _ _)
      rw [NNReal.dist_eq, abs_lt] at hlt
      exact NNReal.coe_le_coe.mp (by rw [NNReal.coe_natCast]; linarith [hlt.2])
    have h1 := hk_le u huM; have h2 := hk_le t hM.le
    have h3 : |I k u ω - I k t ω| < ε / 3 := by
      simpa only [Real.dist_eq] using hrc hu1 (hu2.trans_le (min_le_left _ _))
    rw [Real.dist_eq]; rw [abs_sub_comm] at h2
    calc |Y u ω - Y t ω|
        = |(Y u ω - I k u ω) + ((I k u ω - I k t ω) + (I k t ω - Y t ω))| := by ring_nf
      _ ≤ |Y u ω - I k u ω| + |(I k u ω - I k t ω) + (I k t ω - Y t ω)| := abs_add_le _ _
      _ ≤ |Y u ω - I k u ω| + (|I k u ω - I k t ω| + |I k t ω - Y t ω|) := by
          gcongr; exact abs_add_le _ _
      _ < ε := by linarith
  have hY_L2 (t : ℝ≥0) : Tendsto (fun k ↦ eLpNorm
      (fun ω ↦ I k t ω - compensatedPoissonIntegralL2 hN t (hH.toLp t) ω) 2 P) atTop (𝓝 0) := by
    obtain ⟨M, hM_le⟩ := exists_nat_ge t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)) |>.trans_eq (by simp))
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop M] with k hk
    exact hI_bound k (hM_le.trans (Nat.cast_le.mpr hk))
  have hY_ae (t : ℝ≥0) : Y t =ᵐ[P] compensatedPoissonIntegralL2 hN t (hH.toLp t) := by
    obtain ⟨φ, _, hsub⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hY_L2 t)).exists_seq_tendsto_ae
    filter_upwards [hpath, hsub] with ω hω hsubω
    obtain ⟨M, hM_le⟩ := exists_nat_ge t
    exact tendsto_nhds_unique (((hω.1 M).tendsto_at hM_le).comp
      (StrictMono.tendsto_atTop ‹StrictMono φ›)) hsubω
  have hY_Lp (t : ℝ≥0) : MemLp (Y t) 2 P := (Lp.memLp _).ae_eq (hY_ae t).symm
  have hY_L1 (t : ℝ≥0) : Tendsto (fun k ↦ eLpNorm (I k t - Y t) 1 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hY_L2 t) (fun _ ↦ zero_le) fun k ↦ ?_
    calc eLpNorm (I k t - Y t) 1 P
        ≤ eLpNorm (I k t - Y t) 2 P * P Set.univ ^ (1 / (1 : ℝ) - 1 / 2) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
            ((hI_Lp k t).sub (hY_Lp t)).aestronglyMeasurable
      _ = eLpNorm (fun ω ↦ I k t ω - compensatedPoissonIntegralL2 hN t (hH.toLp t) ω) 2 P := by
          simp only [measure_univ, ENNReal.one_rpow, mul_one]
          exact eLpNorm_congr_ae ((EventuallyEq.rfl).sub (hY_ae t))
  exact ⟨Y, hY_adap, martingale_of_tendsto_eLpNorm_one hI_mart hY_adap hY_L1,
    hpath.mono fun _ hω ↦ hω.2, hY_Lp, hY_ae⟩

/-- **Continuous-time compensated Poisson stochastic integral**: a canonical strongly adapted,
`P`-a.s. right-continuous `L²` martingale process agreeing `P`-a.s. at each time `t` with
`compensatedPoissonIntegralL2 hN t (hH.toLp t)`. -/
def compensatedPoissonIntegral (ℱ : Filtration ℝ≥0 mΩ) (N : Ω → Measure (ℝ≥0 × Z))
    (ν : Measure Z) (P : Measure Ω) (H : ℝ≥0 → Ω → Z → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : SigmaFinite ν ∧ IsFilteredPoissonRandomMeasure ℱ N ν P ∧
      IsCompensatedPoissonIntegrable ℱ ν P H then
    (let _ := h.1; exists_compensatedPoissonIntegral h.2.1 h.2.2).choose
  else 0

section Properties

variable {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SigmaFinite ν]
  {P : Measure Ω} {H K : ℝ≥0 → Ω → Z → ℝ}

private lemma compensatedPoissonIntegral_spec (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) :
    StronglyAdapted ℱ (compensatedPoissonIntegral ℱ N ν P H) ∧
    Martingale (compensatedPoissonIntegral ℱ N ν P H) ℱ P ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun u ↦ compensatedPoissonIntegral ℱ N ν P H u ω) (Set.Ioi t) t) ∧
    (∀ t : ℝ≥0, MemLp (compensatedPoissonIntegral ℱ N ν P H t) 2 P) ∧
    (∀ t : ℝ≥0, compensatedPoissonIntegral ℱ N ν P H t =ᵐ[P]
      compensatedPoissonIntegralL2 hN t (hH.toLp t)) := by
  classical
  have h : SigmaFinite ν ∧ IsFilteredPoissonRandomMeasure ℱ N ν P ∧
      IsCompensatedPoissonIntegrable ℱ ν P H := ⟨inferInstance, hN, hH⟩
  have heq : compensatedPoissonIntegral ℱ N ν P H =
      (exists_compensatedPoissonIntegral hN hH).choose := by
    rw [compensatedPoissonIntegral]; exact dite_eq_left h
  rw [heq]; exact (exists_compensatedPoissonIntegral hN hH).choose_spec

/-- `compensatedPoissonIntegral` is strongly `ℱ`-adapted. -/
theorem stronglyAdapted_compensatedPoissonIntegral (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) :
    StronglyAdapted ℱ (compensatedPoissonIntegral ℱ N ν P H) :=
  (compensatedPoissonIntegral_spec hN hH).1

/-- `compensatedPoissonIntegral` is an `ℱ`-martingale under `P`. -/
theorem martingale_compensatedPoissonIntegral (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) :
    Martingale (compensatedPoissonIntegral ℱ N ν P H) ℱ P :=
  (compensatedPoissonIntegral_spec hN hH).2.1

/-- `compensatedPoissonIntegral` has `P`-almost surely right-continuous sample paths. -/
theorem ae_rightContinuous_compensatedPoissonIntegral (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun u ↦ compensatedPoissonIntegral ℱ N ν P H u ω) (Set.Ioi t) t :=
  (compensatedPoissonIntegral_spec hN hH).2.2.1

/-- `compensatedPoissonIntegral` belongs to `L²(P)` at every time `t`. -/
theorem memLp_compensatedPoissonIntegral (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (t : ℝ≥0) :
    MemLp (compensatedPoissonIntegral ℱ N ν P H t) 2 P :=
  (compensatedPoissonIntegral_spec hN hH).2.2.2.1 t

/-- At each time `t`, `compensatedPoissonIntegral` agrees `P`-a.s. with
`compensatedPoissonIntegralL2`. -/
theorem ae_eq_compensatedPoissonIntegralL2 (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (t : ℝ≥0) :
    compensatedPoissonIntegral ℱ N ν P H t =ᵐ[P]
      compensatedPoissonIntegralL2 hN t (hH.toLp t) :=
  (compensatedPoissonIntegral_spec hN hH).2.2.2.2 t

/-- At time `0`, `compensatedPoissonIntegral` vanishes `P`-a.s. -/
theorem compensatedPoissonIntegral_zero_ae_eq (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) :
    compensatedPoissonIntegral ℱ N ν P H 0 =ᵐ[P] 0 := by
  have := hN.isProbabilityMeasure
  refine (ae_eq_compensatedPoissonIntegralL2 hN hH 0).trans ?_
  have hz : hH.toLp 0 = 0 := Lp.ext (by
    change (hH.toLp 0 : _ → ℝ) =ᵐ[compensatedPoissonMeasure ℱ P ν 0] (0 : Lp ℝ 2 _)
    rw [EventuallyEq, ae_iff]
    exact measure_mono_null (Set.subset_univ _) (by simp [compensatedPoissonMeasure_zero]))
  rw [hz, map_zero]; exact Lp.coeFn_zero ℝ 2 P

/-- `compensatedPoissonIntegral` has expectation zero at every time `t`. -/
theorem integral_compensatedPoissonIntegral_eq_zero (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (t : ℝ≥0) :
    ∫ ω, compensatedPoissonIntegral ℱ N ν P H t ω ∂P = 0 := by
  rw [integral_congr_ae (ae_eq_compensatedPoissonIntegralL2 hN hH t),
    integral_compensatedPoissonIntegralL2_eq_zero]

/-- `L²` norm isometry for `compensatedPoissonIntegral`. -/
theorem eLpNorm_compensatedPoissonIntegral_eq (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (t : ℝ≥0) :
    eLpNorm (compensatedPoissonIntegral ℱ N ν P H t) 2 P =
      eLpNorm (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) 2
        (((TauCeti.Probability.timeMeasure t).prod P).prod ν) := by
  rw [eLpNorm_congr_ae (ae_eq_compensatedPoissonIntegralL2 hN hH t), ← Lp.eNorm_def,
    ← eLpNorm_compensatedPoissonMeasure ℱ P ν hH.stronglyMeasurable t 2,
    eLpNorm_congr_ae (hH.memLp_compensatedPoissonMeasure t).coeFn_toLp.symm, ← Lp.eNorm_def]
  change ‖compensatedPoissonIntegralL2 hN t (hH.toLp t)‖ₑ = ‖hH.toLp t‖ₑ
  rw [← eNorm_norm, ← eNorm_norm (hH.toLp t), Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
    norm_compensatedPoissonIntegralL2]

/-- Itô second-moment isometry for `compensatedPoissonIntegral`. -/
theorem integral_sq_compensatedPoissonIntegral (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (t : ℝ≥0) :
    ∫ ω, compensatedPoissonIntegral ℱ N ν P H t ω ^ 2 ∂P =
      ∫ p : (ℝ≥0 × Ω) × Z, H p.1.1 p.1.2 p.2 ^ 2 ∂
        (((TauCeti.Probability.timeMeasure t).prod P).prod ν) := by
  have := hN.isProbabilityMeasure
  have hL : ∫ ω, compensatedPoissonIntegral ℱ N ν P H t ω ^ 2 ∂P =
      ‖compensatedPoissonIntegralL2 hN t (hH.toLp t)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [ae_eq_compensatedPoissonIntegralL2 hN hH t] with ω hω; rw [hω]; simp [sq]
  have hR : ∫ p : (ℝ≥0 × Ω) × Z, H p.1.1 p.1.2 p.2 ^ 2 ∂
      (((TauCeti.Probability.timeMeasure t).prod P).prod ν) = ‖hH.toLp t‖ ^ 2 := by
    change ∫ p : (ℝ≥0 × Ω) × Z, ((fun q : (ℝ≥0 × Ω) × Z ↦ H q.1.1 q.1.2 q.2) ^ 2) p ∂
      (((TauCeti.Probability.timeMeasure t).prod P).prod ν) = _
    rw [← integral_compensatedPoissonMeasure ℱ P ν (hH.stronglyMeasurable.pow 2) t,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hH.memLp_compensatedPoissonMeasure t).coeFn_toLp] with p hp
    change hH.toLp t p = _ at hp; rw [hp]; simp [sq]
  rw [hL, hR, norm_compensatedPoissonIntegralL2]

/-- Itô covariance isometry for two compensated Poisson integrals. -/
theorem integral_mul_compensatedPoissonIntegral (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H)
    (hK : IsCompensatedPoissonIntegrable ℱ ν P K) (t : ℝ≥0) :
    ∫ ω, compensatedPoissonIntegral ℱ N ν P H t ω *
        compensatedPoissonIntegral ℱ N ν P K t ω ∂P =
      ∫ p : (ℝ≥0 × Ω) × Z, H p.1.1 p.1.2 p.2 * K p.1.1 p.1.2 p.2 ∂
        (((TauCeti.Probability.timeMeasure t).prod P).prod ν) := by
  have := hN.isProbabilityMeasure
  have hL : ∫ ω, compensatedPoissonIntegral ℱ N ν P H t ω *
      compensatedPoissonIntegral ℱ N ν P K t ω ∂P =
      ⟪compensatedPoissonIntegralL2 hN t (hH.toLp t),
        compensatedPoissonIntegralL2 hN t (hK.toLp t)⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [ae_eq_compensatedPoissonIntegralL2 hN hH t,
      ae_eq_compensatedPoissonIntegralL2 hN hK t] with ω h1 h2
    rw [h1, h2]; simp [RCLike.inner_apply, mul_comm]
  have hR : ∫ p : (ℝ≥0 × Ω) × Z, H p.1.1 p.1.2 p.2 * K p.1.1 p.1.2 p.2 ∂
      (((TauCeti.Probability.timeMeasure t).prod P).prod ν) = ⟪hH.toLp t, hK.toLp t⟫_ℝ := by
    change ∫ p : (ℝ≥0 × Ω) × Z, ((fun q : (ℝ≥0 × Ω) × Z ↦ H q.1.1 q.1.2 q.2) *
      fun q : (ℝ≥0 × Ω) × Z ↦ K q.1.1 q.1.2 q.2) p ∂
      (((TauCeti.Probability.timeMeasure t).prod P).prod ν) = _
    rw [← integral_compensatedPoissonMeasure ℱ P ν
      (hH.stronglyMeasurable.mul hK.stronglyMeasurable) t, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hH.memLp_compensatedPoissonMeasure t).coeFn_toLp,
      (hK.memLp_compensatedPoissonMeasure t).coeFn_toLp] with p h1 h2
    change hH.toLp t p = _ at h1; change hK.toLp t p = _ at h2
    rw [h1, h2]; simp [RCLike.inner_apply, mul_comm]
  rw [hL, hR, inner_compensatedPoissonIntegralL2]

/-- Increment `L²` isometry on `[s, t]` for `compensatedPoissonIntegral`. -/
theorem integral_sq_compensatedPoissonIntegral_sub (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (compensatedPoissonIntegral ℱ N ν P H t ω -
        compensatedPoissonIntegral ℱ N ν P H s ω) ^ 2 ∂P =
      ∫ p : (ℝ≥0 × Ω) × Z, H p.1.1 p.1.2 p.2 ^ 2 ∂
          (((TauCeti.Probability.timeMeasure t).prod P).prod ν) -
        ∫ p : (ℝ≥0 × Ω) × Z, H p.1.1 p.1.2 p.2 ^ 2 ∂
          (((TauCeti.Probability.timeMeasure s).prod P).prod ν) := by
  have := hN.isProbabilityMeasure; let M := compensatedPoissonIntegral ℱ N ν P H
  have hM := martingale_compensatedPoissonIntegral hN hH
  have hMs := memLp_compensatedPoissonIntegral hN hH s
  have hMt := memLp_compensatedPoissonIntegral hN hH t
  have hcross : ∫ ω, M s ω * (M t ω - M s ω) ∂P = 0 := by
    have hD : P[M t - M s | ℱ s] =ᵐ[P] 0 := by
      filter_upwards [condExp_sub (hM.integrable t) (hM.integrable s) (ℱ s),
        hM.condExp_ae_eq hst] with ω h1 h2
      rw [h1, Pi.sub_apply, h2, condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyAdapted s)
        (hM.integrable s), sub_self, Pi.zero_apply]
    rw [← integral_condExp (ℱ.le s)]; refine integral_eq_zero_of_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hM.stronglyAdapted s)
      (hMs.integrable_mul (hMt.sub hMs)) ((hM.integrable t).sub (hM.integrable s)), hD]
      with ω hp hz
    change P[fun ω ↦ M s ω * (M t ω - M s ω) | ℱ s] ω = _ at hp
    rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
  have hexp : (fun ω ↦ (M t ω - M s ω) ^ 2) =
      fun ω ↦ (M t ω ^ 2 - M s ω ^ 2) - 2 * (M s ω * (M t ω - M s ω)) := by ext ω; ring
  have h1 : Integrable (fun ω ↦ M t ω ^ 2 - M s ω ^ 2) P := hMt.integrable_sq.sub hMs.integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * (M s ω * (M t ω - M s ω))) P :=
    (hMs.integrable_mul (hMt.sub hMs)).const_mul 2
  rw [hexp, integral_sub h1 h2, integral_sub hMt.integrable_sq hMs.integrable_sq,
    integral_const_mul, hcross, mul_zero, sub_zero, integral_sq_compensatedPoissonIntegral hN hH t,
    integral_sq_compensatedPoissonIntegral hN hH s]

/-- Additivity of `compensatedPoissonIntegral` up to indistinguishability. -/
theorem compensatedPoissonIntegral_add_indist (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H)
    (hK : IsCompensatedPoissonIntegrable ℱ ν P K) :
    compensatedPoissonIntegral ℱ N ν P (H + K) ≡ᵐ[P]
      compensatedPoissonIntegral ℱ N ν P H + compensatedPoissonIntegral ℱ N ν P K := by
  have hrc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt
      (fun u ↦ (compensatedPoissonIntegral ℱ N ν P H +
        compensatedPoissonIntegral ℱ N ν P K) u ω) (Set.Ioi t) t := by
    filter_upwards [ae_rightContinuous_compensatedPoissonIntegral hN hH,
      ae_rightContinuous_compensatedPoissonIntegral hN hK] with ω h1 h2 t; exact (h1 t).add (h2 t)
  rw [indist_iff_forall_ae_eq_of_ae_rightContinuous
    (ae_rightContinuous_compensatedPoissonIntegral hN (hH.add hK)) hrc]
  intro t; have hL := ae_eq_compensatedPoissonIntegralL2 hN (hH.add hK) t
  rw [hH.toLp_add hK, map_add] at hL
  filter_upwards [hL, Lp.coeFn_add (compensatedPoissonIntegralL2 hN t (hH.toLp t))
      (compensatedPoissonIntegralL2 hN t (hK.toLp t)),
    ae_eq_compensatedPoissonIntegralL2 hN hH t,
    ae_eq_compensatedPoissonIntegralL2 hN hK t] with ω h1 h2 h3 h4
  simp only [Pi.add_apply] at h2 ⊢; rw [h1, h2, h3, h4]

/-- Scalar homogeneity of `compensatedPoissonIntegral` up to indistinguishability. -/
theorem compensatedPoissonIntegral_const_mul_indist (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (c : ℝ) :
    compensatedPoissonIntegral ℱ N ν P (fun t ω z ↦ c * H t ω z) ≡ᵐ[P]
      fun t ω ↦ c * compensatedPoissonIntegral ℱ N ν P H t ω := by
  have hrc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt
      (fun u ↦ c * compensatedPoissonIntegral ℱ N ν P H u ω) (Set.Ioi t) t := by
    filter_upwards [ae_rightContinuous_compensatedPoissonIntegral hN hH] with ω hω t
    exact continuousWithinAt_const.mul (hω t)
  rw [indist_iff_forall_ae_eq_of_ae_rightContinuous
    (ae_rightContinuous_compensatedPoissonIntegral hN (hH.const_mul c)) hrc]
  intro t; have hL := ae_eq_compensatedPoissonIntegralL2 hN (hH.const_mul c) t
  rw [hH.toLp_const_mul c, map_smul] at hL
  filter_upwards [hL, Lp.coeFn_smul c (compensatedPoissonIntegralL2 hN t (hH.toLp t)),
    ae_eq_compensatedPoissonIntegralL2 hN hH t] with ω h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]

/-- Linearity under subtraction for `compensatedPoissonIntegral` up to indistinguishability. -/
theorem compensatedPoissonIntegral_sub_indist (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H)
    (hK : IsCompensatedPoissonIntegrable ℱ ν P K) :
    compensatedPoissonIntegral ℱ N ν P (H - K) ≡ᵐ[P]
      compensatedPoissonIntegral ℱ N ν P H - compensatedPoissonIntegral ℱ N ν P K := by
  rw [show H - K = H + fun t ω z ↦ -1 * K t ω z by ext t ω z; simp [sub_eq_add_neg]]
  refine (compensatedPoissonIntegral_add_indist hN hH (hK.const_mul (-1))).trans ?_
  filter_upwards [compensatedPoissonIntegral_const_mul_indist hN hK (-1)] with ω hω t
  simp only [Pi.add_apply, Pi.sub_apply, hω t]; ring

/-- Product-almost-everywhere congruence of `compensatedPoissonIntegral` up to
indistinguishability. -/
theorem compensatedPoissonIntegral_congr_indist (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H)
    (hK_sm : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × Z ↦ K p.1.1 p.1.2 p.2))
    (heq : ∀ T : ℝ≥0, (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) =ᵐ[
        ((TauCeti.Probability.timeMeasure T).prod P).prod ν]
        (fun p : (ℝ≥0 × Ω) × Z ↦ K p.1.1 p.1.2 p.2)) :
    compensatedPoissonIntegral ℱ N ν P H ≡ᵐ[P] compensatedPoissonIntegral ℱ N ν P K := by
  have hK := hH.congr hK_sm heq
  rw [indist_iff_forall_ae_eq_of_ae_rightContinuous
    (ae_rightContinuous_compensatedPoissonIntegral hN hH)
    (ae_rightContinuous_compensatedPoissonIntegral hN hK)]
  intro t
  have htoLp : hH.toLp t = hK.toLp t := by
    apply Lp.ext
    have h0 : eLpNorm ((fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) -
        (fun p : (ℝ≥0 × Ω) × Z ↦ K p.1.1 p.1.2 p.2)) 2
        (compensatedPoissonMeasure ℱ P ν t) = 0 := by
      rw [eLpNorm_compensatedPoissonMeasure ℱ P ν (hH.stronglyMeasurable.sub hK_sm) t 2,
        eLpNorm_congr_ae (EventuallyEq.sub (heq t) .rfl), sub_self, eLpNorm_zero]
    have hae : (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) =ᵐ[
        compensatedPoissonMeasure ℱ P ν t] (fun p : (ℝ≥0 × Ω) × Z ↦ K p.1.1 p.1.2 p.2) :=
      ((eLpNorm_eq_zero_iff two_ne_zero).mp h0).mono fun _ hp ↦ sub_eq_zero.mp (by simpa using hp)
    exact (hH.memLp_compensatedPoissonMeasure t).coeFn_toLp.trans
      (hae.trans (hK.memLp_compensatedPoissonMeasure t).coeFn_toLp.symm)
  filter_upwards [ae_eq_compensatedPoissonIntegralL2 hN hH t,
    ae_eq_compensatedPoissonIntegralL2 hN hK t] with ω h1 h2; rw [h1, h2, htoLp]

/-- Truncating an integrand at deterministic time `S` corresponds up to indistinguishability to
stopping `compensatedPoissonIntegral` at `S`. -/
theorem compensatedPoissonIntegral_indicator_Iic_indist
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (S : ℝ≥0) :
    compensatedPoissonIntegral ℱ N ν P (fun t ω z ↦ if t ≤ S then H t ω z else 0) ≡ᵐ[P]
      fun t ω ↦ compensatedPoissonIntegral ℱ N ν P H (min t S) ω := by
  have := hN.isProbabilityMeasure; have hHS := hH.ite_le_const S
  have hrc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt
      (fun u ↦ compensatedPoissonIntegral ℱ N ν P H (min u S) ω) (Set.Ioi t) t := by
    filter_upwards [ae_rightContinuous_compensatedPoissonIntegral hN hH] with ω hω t
    rcases lt_or_ge t S with htS | hSt
    · refine ((hω t).congr_of_eventuallyEq ?_ (by rw [min_eq_left htS.le])).mono_left le_rfl
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds htS] with u hu _; change u < S at hu; rw [min_eq_left hu.le]
    · refine (continuousWithinAt_const
          (b := compensatedPoissonIntegral ℱ N ν P H S ω)).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun u hu ↦ by
          dsimp only; rw [min_eq_right (hSt.trans hu.le)]) (by rw [min_eq_right hSt])
  rw [indist_iff_forall_ae_eq_of_ae_rightContinuous
    (ae_rightContinuous_compensatedPoissonIntegral hN hHS) hrc]
  intro t; rcases le_or_gt t S with htS | hSt
  · have htoLp : hHS.toLp t = hH.toLp t := by
      have h0 : eLpNorm ((fun p : (ℝ≥0 × Ω) × Z ↦ if p.1.1 ≤ S then H p.1.1 p.1.2 p.2 else 0) -
          (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2)) 2
          (compensatedPoissonMeasure ℱ P ν t) = 0 := by
        rw [eLpNorm_compensatedPoissonMeasure ℱ P ν
            (hHS.stronglyMeasurable.sub hH.stronglyMeasurable) t 2]
        refine (eLpNorm_eq_zero_iff two_ne_zero).mpr ?_
        filter_upwards [compl_mem_ae_iff.mpr (timeMeasure_prod_prod_Ioc_compl_zero t)] with p hp
        have hp_le : p.1.1 ≤ t := by by_contra hgt; exact hp ⟨⟨fun hx ↦ hgt hx.2, trivial⟩, trivial⟩
        simp [hp_le.trans htS]
      have hae : (fun p : (ℝ≥0 × Ω) × Z ↦ if p.1.1 ≤ S then H p.1.1 p.1.2 p.2 else 0) =ᵐ[
          compensatedPoissonMeasure ℱ P ν t] (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) :=
        ((eLpNorm_eq_zero_iff two_ne_zero).mp h0).mono fun _ hp ↦ sub_eq_zero.mp (by simpa using hp)
      exact Lp.ext ((hHS.memLp_compensatedPoissonMeasure t).coeFn_toLp.trans
        (hae.trans (hH.memLp_compensatedPoissonMeasure t).coeFn_toLp.symm))
    rw [min_eq_left htS]
    filter_upwards [ae_eq_compensatedPoissonIntegralL2 hN hHS t,
      ae_eq_compensatedPoissonIntegralL2 hN hH t] with ω h1 h2; rw [h1, h2, htoLp]
  · have heq := compensatedPoissonIntegralL2_trunc_eq hN hH hSt.le; rw [min_eq_right hSt.le]
    filter_upwards [ae_eq_compensatedPoissonIntegralL2 hN hHS t,
      ae_eq_compensatedPoissonIntegralL2 hN hH S] with ω h1 h2; rw [h1, h2, heq]

/-- **Continuous-time Doob $L^2$ maximal inequality** for `compensatedPoissonIntegral`. -/
theorem integral_sq_iSup_Icc_compensatedPoissonIntegral_le
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) (T : ℝ≥0) :
    ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, |compensatedPoissonIntegral ℱ N ν P H t ω|) ^ 2 ∂P ≤
      4 * ∫ p : (ℝ≥0 × Ω) × Z, H p.1.1 p.1.2 p.2 ^ 2 ∂
        (((TauCeti.Probability.timeMeasure T).prod P).prod ν) := by
  have := hN.isProbabilityMeasure
  have hdoob := (martingale_compensatedPoissonIntegral hN hH).integral_sq_iSup_Icc_norm_le
    ((ae_rightContinuous_compensatedPoissonIntegral hN hH).mono fun _ hω t _ ↦ hω t)
    (memLp_compensatedPoissonIntegral hN hH T)
  rw [← integral_sq_compensatedPoissonIntegral hN hH T]
  simpa only [Real.norm_eq_abs, sq_abs] using hdoob

end Properties

end ContinuousTimeIntegral

/-! ### Strongly predictable versions via monotone left-limit approximations -/

section PredictableVersion

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]

private lemma Ioc_min_eq_inter_proc (a b t : ℝ≥0) :
    Set.Ioc (min a t) (min b t) = Set.Ioc a b ∩ Set.Ioc 0 t := by
  ext x; simp only [Set.mem_Ioc, Set.mem_inter_iff, le_min_iff, min_lt_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ ↦ ⟨Or.inl h1, h2, h3⟩⟩
  rcases h1 with hax | htx
  · exact ⟨⟨hax, h2⟩, ⟨(zero_le (a := a)).trans_lt hax, h3⟩⟩
  · exact absurd h3 htx.not_ge

private noncomputable def elemPoissonLeftTrunc (N : Ω → Measure (ℝ≥0 × Z)) (a b : ℝ≥0)
    (B : Set Z) (R : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ k : ℕ, min (N ω (Set.Ioc (min a (t - 1 / ((k : ℝ≥0) + 1)))
    (min b (t - 1 / ((k : ℝ≥0) + 1))) ×ˢ B)) (R : ℝ≥0∞)

omit mΩ in
private lemma elemPoissonLeftTrunc_le (N : Ω → Measure (ℝ≥0 × Z)) (a b : ℝ≥0) (B : Set Z)
    (R : ℕ) (t : ℝ≥0) (ω : Ω) : elemPoissonLeftTrunc N a b B R t ω ≤ R :=
  iSup_le fun _ ↦ min_le_right _ _

omit mΩ in
private lemma elemPoissonLeftTrunc_mono (N : Ω → Measure (ℝ≥0 × Z)) (a b : ℝ≥0) (B : Set Z)
    (R : ℕ) (ω : Ω) : Monotone (fun t ↦ (elemPoissonLeftTrunc N a b B R t ω).toReal) := by
  intro s t hst
  refine ENNReal.toReal_mono (ne_of_lt ((elemPoissonLeftTrunc_le N a b B R t ω).trans_lt
    (ENNReal.natCast_lt_top (n := R)))) (iSup_mono fun k ↦ min_le_min_right _ (measure_mono ?_))
  refine Set.prod_mono_left ?_
  rw [Ioc_min_eq_inter_proc, Ioc_min_eq_inter_proc]
  exact Set.inter_subset_inter_right _ (Set.Ioc_subset_Ioc_right (tsub_le_tsub_right hst _))

private lemma stronglyAdapted_elemPoissonLeftTrunc {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (a b : ℝ≥0) {B : Set Z} (hB : MeasurableSet B)
    (R : ℕ) : StronglyAdapted ℱ (fun t ω ↦ (elemPoissonLeftTrunc N a b B R t ω).toReal) := by
  intro t
  refine Measurable.stronglyMeasurable (mα := ℱ t) (ENNReal.measurable_toReal.comp (Measurable.iSup
    fun k ↦ (Measurable.min ?_ measurable_const)))
  exact (hN.measurable_eval_Ioc_min a b (t - 1 / ((k : ℝ≥0) + 1)) hB).mono
    (ℱ.mono tsub_le_self) le_rfl

omit mΩ in
private lemma isLeftContinuous_elemPoissonLeftTrunc (N : Ω → Measure (ℝ≥0 × Z)) (a b : ℝ≥0)
    (B : Set Z) (R : ℕ) (ω : Ω) :
    IsLeftContinuous (fun t ↦ (elemPoissonLeftTrunc N a b B R t ω).toReal) := by
  intro t
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
  · simp [ContinuousWithinAt]
  · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    let S : ℝ := (elemPoissonLeftTrunc N a b B R t ω).toReal
    rcases le_or_gt S 0 with hS0 | hSpos
    · have hS_eq : S = 0 := le_antisymm hS0 ENNReal.toReal_nonneg
      refine ⟨1, zero_lt_one, fun s hs _ ↦ ?_⟩
      have hs0 : (elemPoissonLeftTrunc N a b B R s ω).toReal = 0 :=
        le_antisymm (hS_eq ▸ elemPoissonLeftTrunc_mono N a b B R ω hs.le) ENNReal.toReal_nonneg
      change dist (elemPoissonLeftTrunc N a b B R s ω).toReal S < ε
      rw [hs0, hS_eq, dist_self]; exact hε
    · have hlt_top : elemPoissonLeftTrunc N a b B R t ω ≠ ⊤ := ne_of_lt
        ((elemPoissonLeftTrunc_le N a b B R t ω).trans_lt (ENNReal.natCast_lt_top (n := R)))
      let η : ℝ := S - min (ε / 2) (S / 2)
      have hη_pos : 0 < η := by dsimp [η]; linarith [min_le_right (ε / 2) (S / 2)]
      have hη_lt : η < S := by dsimp [η]; linarith [lt_min (half_pos hε) (half_pos hSpos)]
      have hlt_iSup : ENNReal.ofReal η < elemPoissonLeftTrunc N a b B R t ω := by
        rw [← ENNReal.ofReal_toReal hlt_top]
        exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hη_pos.le hη_lt) |>.mpr hη_lt
      obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt_iSup
      let u₀ : ℝ≥0 := t - 1 / ((k : ℝ≥0) + 1)
      have hu₀_lt : u₀ < t := tsub_lt_self ht (by positivity)
      refine ⟨(t : ℝ) - u₀, sub_pos.mpr (NNReal.coe_lt_coe.mpr hu₀_lt), fun s hs hdist ↦ ?_⟩
      change s < t at hs
      have hu₀_lt_s : u₀ < s := by
        rw [NNReal.dist_eq, abs_of_neg (sub_neg.mpr (NNReal.coe_lt_coe.mpr hs)), neg_sub] at hdist
        exact NNReal.coe_lt_coe.mp (by linarith)
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr (NNReal.coe_lt_coe.mpr hu₀_lt_s))
      have hsub_u₀ : u₀ ≤ s - 1 / ((j : ℝ≥0) + 1) := by
        refine le_tsub_of_add_le_right ?_
        rw [← NNReal.coe_le_coe]; push_cast; linarith
      have h_le_s : min (N ω (Set.Ioc (min a u₀) (min b u₀) ×ˢ B)) (R : ℝ≥0∞) ≤
          elemPoissonLeftTrunc N a b B R s ω := by
        refine le_trans (min_le_min_right _ (measure_mono (Set.prod_mono_left ?_)))
          (le_iSup (fun k' : ℕ ↦ min (N ω (Set.Ioc (min a (s - 1 / ((k' : ℝ≥0) + 1)))
            (min b (s - 1 / ((k' : ℝ≥0) + 1))) ×ˢ B)) (R : ℝ≥0∞)) j)
        rw [Ioc_min_eq_inter_proc, Ioc_min_eq_inter_proc]
        exact Set.inter_subset_inter_right _ (Set.Ioc_subset_Ioc_right hsub_u₀)
      have hη_le_s : η ≤ (elemPoissonLeftTrunc N a b B R s ω).toReal := by
        rw [← ENNReal.toReal_ofReal hη_pos.le]
        exact ENNReal.toReal_mono (ne_of_lt ((elemPoissonLeftTrunc_le N a b B R s ω).trans_lt
          (ENNReal.natCast_lt_top (n := R)))) (hk.le.trans h_le_s)
      have hs_le_S : (elemPoissonLeftTrunc N a b B R s ω).toReal ≤ S :=
        elemPoissonLeftTrunc_mono N a b B R ω hs.le
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_le_S), neg_sub]
      dsimp [η] at hη_lt hη_le_s
      have hmin : min (ε / 2) (S / 2) ≤ ε / 2 := min_le_left _ _
      linarith

private noncomputable def elemCompPoissonPred (N : Ω → Measure (ℝ≥0 × Z)) (ν : Measure Z)
    (a b : ℝ≥0) (A : Set Ω) (B : Set Z) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (if a < t then A.indicator (1 : Ω → ℝ) ω else 0) *
    (limUnder atTop (fun R : ℕ ↦ (elemPoissonLeftTrunc N a b B R t ω).toReal) -
      (TauCeti.Probability.timeMeasure t (Set.Ioc a b)).toReal * (ν B).toReal)

private lemma isStronglyPredictable_elemCompPoissonPred {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} {P : Measure Ω}
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) (a b : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[ℱ a] A) {B : Set Z} (hB : MeasurableSet B) :
    IsStronglyPredictable ℱ (elemCompPoissonPred N ν a b A B) := by
  have hL (R : ℕ) : IsStronglyPredictable ℱ
      (fun t ω ↦ (elemPoissonLeftTrunc N a b B R t ω).toReal) :=
    (stronglyAdapted_elemPoissonLeftTrunc hN a b hB R).isStronglyPredictable_of_isLeftContinuous
      (isLeftContinuous_elemPoissonLeftTrunc N a b B R)
  have hL_inf : IsStronglyPredictable ℱ
      (fun t ω ↦ limUnder atTop (fun R : ℕ ↦ (elemPoissonLeftTrunc N a b B R t ω).toReal)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder hL
  have hA_ind : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ if a < p.1 then A.indicator (1 : Ω → ℝ) p.2 else 0) := by
    have heq : (fun p : ℝ≥0 × Ω ↦ if a < p.1 then A.indicator (1 : Ω → ℝ) p.2 else 0) =
        (Set.Ioi a ×ˢ A).indicator 1 := by
      ext ⟨t, ω⟩; by_cases ht : a < t <;> by_cases hω : ω ∈ A <;> simp [ht, hω]
    rw [heq]; exact stronglyMeasurable_const.indicator (measurableSet_predictable_Ioi_prod hA)
  have htm : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦
        (TauCeti.Probability.timeMeasure p.1 (Set.Ioc a b)).toReal * (ν B).toReal) := by
    have htm_cont : Continuous fun u : ℝ≥0 ↦
        (TauCeti.Probability.timeMeasure u (Set.Ioc a b)).toReal := by
      have htm_eq : (fun u : ℝ≥0 ↦ (TauCeti.Probability.timeMeasure u (Set.Ioc a b)).toReal) =
          fun u : ℝ≥0 ↦ max (min (b : ℝ) (u : ℝ) - (a : ℝ)) 0 := by
        ext u; rw [timeMeasure_Ioc, ENNReal.toReal_ofReal']; simp [NNReal.coe_min]
      rw [htm_eq]
      exact ((continuous_const.min NNReal.continuous_coe).sub continuous_const).max continuous_const
    exact (htm_cont.mul continuous_const).stronglyMeasurable.comp_measurable
      ℱ.measurable_fst_predictable
  exact hA_ind.mul (hL_inf.sub htm)

private lemma elemCompPoissonPred_ae_eq {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [SFinite ν] {P : Measure Ω} (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (a b : ℝ≥0) (A : Set Ω) {B : Set Z} (hB : MeasurableSet B) (hνB : ν B < ∞) (t : ℝ≥0) :
    elemCompPoissonPred N ν a b A B t =ᵐ[P] elemCompPoisson N ν a b A B t := by
  have := hN.isProbabilityMeasure
  rcases le_or_gt t a with hta | hat
  · refine .of_forall fun ω ↦ ?_
    have hemp : Set.Ioc (min a t) (min b t) = ∅ := by
      rcases le_total b t with hbt | htb
      · rw [min_eq_right hta, min_eq_left hbt]; exact Set.Ioc_eq_empty (not_lt.mpr hbt)
      · rw [min_eq_right hta, min_eq_right htb, Set.Ioc_self]
    have hm0 : TauCeti.Probability.timeMeasure t (Set.Ioc a b) = 0 := by
      rw [timeMeasure_def, Measure.restrict_apply measurableSet_Ioc]
      have hinter : Set.Ioc a b ∩ Set.Ioc 0 t = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        intro ⟨⟨hax, _⟩, ⟨_, hxt⟩⟩; exact hax.not_ge (hxt.trans hta)
      rw [hinter, measure_empty]
    simp [elemCompPoissonPred, elemCompPoisson_apply, hta.not_gt, hm0]
  · have hfin_t : (TauCeti.nnvolume.prod ν) (Set.Ioc (min a t) (min b t) ×ˢ B) < ∞ := by
      rw [Measure.prod_prod, nnvolume_Ioc]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hνB
    have hzero_t : (TauCeti.nnvolume.prod ν) ({t} ×ˢ B) = 0 := by
      rw [Measure.prod_prod, measure_singleton, zero_mul]
    have hlaw0 := hN.isPoisson.hasLaw ((measurableSet_singleton t).prod hB)
      (by rw [hzero_t]; exact ENNReal.zero_lt_top)
    have hN0 : ∀ᵐ ω ∂P, N ω ({t} ×ˢ B) = 0 := by
      have hm : Measurable fun ω ↦ N ω ({t} ×ˢ B) :=
        (Measure.measurable_coe ((measurableSet_singleton t).prod hB)).comp hN.measurable
      have hdirac : ((poissonMeasure ((TauCeti.nnvolume.prod ν) ({t} ×ˢ B)).toNNReal).map
          (Nat.cast : ℕ → ℝ≥0∞)) = Measure.dirac 0 := by
        rw [hzero_t]; simp [TauCeti.Probability.poissonMeasure_zero]
      have h0 : P.map (fun ω ↦ N ω ({t} ×ˢ B)) = Measure.dirac 0 := hlaw0.map_eq.trans hdirac
      rw [ae_iff]
      change P {ω | ¬ N ω ({t} ×ˢ B) = 0} = 0
      rw [show {ω | ¬ N ω ({t} ×ˢ B) = 0} =
          (fun ω ↦ N ω ({t} ×ˢ B)) ⁻¹' ({0} : Set ℝ≥0∞)ᶜ from rfl,
        ← Measure.map_apply hm (measurableSet_singleton (0 : ℝ≥0∞)).compl, h0,
        Measure.dirac_apply' (0 : ℝ≥0∞) (measurableSet_singleton (0 : ℝ≥0∞)).compl]
      simp
    filter_upwards [hN.isPoisson.ae_lt_top (measurableSet_Ioc.prod hB) hfin_t, hN0] with ω hlt h0
    have hlim_R : Tendsto (fun R : ℕ ↦ (elemPoissonLeftTrunc N a b B R t ω).toReal)
        atTop (𝓝 (N ω (Set.Ioc (min a t) (min b t) ×ˢ B)).toReal) := by
      let S : ℕ → Set (ℝ≥0 × Z) := fun k ↦
        Set.Ioc (min a (t - 1 / ((k : ℝ≥0) + 1))) (min b (t - 1 / ((k : ℝ≥0) + 1))) ×ˢ B
      let Slim : Set (ℝ≥0 × Z) := Set.Ioc (min a t) (min b t) ×ˢ B
      have hS_sub (k : ℕ) : S k ⊆ Slim := by
        refine Set.prod_mono_left ?_
        rw [Ioc_min_eq_inter_proc, Ioc_min_eq_inter_proc]
        exact Set.inter_subset_inter_right _ (Set.Ioc_subset_Ioc_right tsub_le_self)
      have hS_mono : Monotone S := fun i j hij ↦ by
        refine Set.prod_mono_left ?_
        rw [Ioc_min_eq_inter_proc, Ioc_min_eq_inter_proc]
        have hsub : t - 1 / ((i : ℝ≥0) + 1) ≤ t - 1 / ((j : ℝ≥0) + 1) :=
          tsub_le_tsub_left (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hij 1)) t
        exact Set.inter_subset_inter_right _ (Set.Ioc_subset_Ioc_right hsub)
      have hSlim_sub : Slim ⊆ (⋃ k : ℕ, S k) ∪ ({t} ×ˢ B) := by
        rintro ⟨x, z⟩ ⟨⟨hx1, hx2⟩, hz⟩
        have hxt_le : x ≤ t := hx2.trans (min_le_right b t)
        rcases eq_or_lt_of_le hxt_le with rfl | hxt
        · exact Or.inr ⟨rfl, hz⟩
        · refine Or.inl (Set.mem_iUnion.mpr ?_)
          have hax : a < x := by rwa [min_eq_left hat.le] at hx1
          have hmax_lt : max a x < t := max_lt hat hxt
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (NNReal.coe_lt_coe.mpr hmax_lt))
          have hle_t : max a x ≤ t - 1 / ((k : ℝ≥0) + 1) := by
            refine le_tsub_of_add_le_right ?_
            rw [← NNReal.coe_le_coe]
            simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
            linarith
          have ha_k : a ≤ t - 1 / ((k : ℝ≥0) + 1) := (le_max_left a x).trans hle_t
          have hx_k : x ≤ t - 1 / ((k : ℝ≥0) + 1) := (le_max_right a x).trans hle_t
          have hxb : x ≤ b := hx2.trans (min_le_left b t)
          refine ⟨k, ⟨?_, le_min hxb hx_k⟩, hz⟩
          rwa [min_eq_left ha_k]
      have hsup_eq : (⨆ k : ℕ, N ω (S k)) = N ω Slim := by
        refine le_antisymm (iSup_le fun k ↦ measure_mono (hS_sub k)) ?_
        calc N ω Slim
            ≤ N ω ((⋃ k : ℕ, S k) ∪ ({t} ×ˢ B)) := measure_mono hSlim_sub
          _ ≤ N ω (⋃ k : ℕ, S k) + N ω ({t} ×ˢ B) := measure_union_le _ _
          _ = ⨆ k : ℕ, N ω (S k) := by rw [h0, add_zero, hS_mono.measure_iUnion]
      obtain ⟨R₀, hR₀⟩ := exists_nat_gt (N ω Slim).toReal
      have hSlim_le : N ω Slim ≤ (R₀ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hR₀.le
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨R₀, fun R hR ↦ ?_⟩)
      have heq_R : elemPoissonLeftTrunc N a b B R t ω = N ω Slim := by
        rw [elemPoissonLeftTrunc, ← hsup_eq]
        refine iSup_congr fun k ↦ min_eq_left ?_
        exact (measure_mono (hS_sub k)).trans (hSlim_le.trans (Nat.cast_le.mpr hR))
      dsimp only; rw [heq_R]
    simp only [elemCompPoissonPred, elemCompPoisson_apply, hat, ↓reduceIte, hlim_R.limUnder_eq]

/-- Every continuous-time compensated Poisson stochastic integral admits a strongly predictable
version agreeing `P`-almost surely at every deterministic time `t : ℝ≥0`. -/
theorem exists_isStronglyPredictable_ae_eq_compensatedPoissonIntegral
    {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [SigmaFinite ν]
    {P : Measure Ω} (hN : IsFilteredPoissonRandomMeasure ℱ N ν P) {H : ℝ≥0 → Ω → Z → ℝ}
    (hH : IsCompensatedPoissonIntegrable ℱ ν P H) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ Y ∧
      ∀ t : ℝ≥0, Y t =ᵐ[P] compensatedPoissonIntegral ℱ N ν P H t := by
  have := hN.isProbabilityMeasure; let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have happrox (k : ℕ) :=
    exists_elemCompPoisson_sum_approx hN hH (k : ℝ≥0)
      (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (k + 1))
  let s0 (k : ℕ) := (happrox k).choose_spec
  let s1 (k : ℕ) := (s0 k).choose_spec
  let s2 (k : ℕ) := (s1 k).choose_spec
  let s3 (k : ℕ) := (s2 k).choose_spec
  let s4 (k : ℕ) := (s3 k).choose_spec
  let s5 (k : ℕ) := (s4 k).choose_spec
  let s6 (k : ℕ) := (s5 k).choose_spec
  let s7 (k : ℕ) := (s6 k).choose_spec
  let s8 (k : ℕ) := (s7 k).choose_spec
  let s9 (k : ℕ) := (s8 k).choose_spec
  let m : ℕ → ℕ := fun k ↦ (happrox k).choose
  let c : ∀ k, Fin (m k) → ℝ := fun k ↦ (s0 k).choose
  let a : ∀ k, Fin (m k) → ℝ≥0 := fun k ↦ (s1 k).choose
  let b : ∀ k, Fin (m k) → ℝ≥0 := fun k ↦ (s2 k).choose
  let A : ∀ k, Fin (m k) → Set Ω := fun k ↦ (s4 k).choose
  let hA : ∀ k i, MeasurableSet[ℱ (a k i)] (A k i) := fun k ↦ (s5 k).choose
  let B : ∀ k, Fin (m k) → Set Z := fun k ↦ (s6 k).choose
  let hB : ∀ k i, MeasurableSet (B k i) := fun k ↦ (s7 k).choose
  let hνB : ∀ k i, ν (B k i) < ∞ := fun k ↦ (s8 k).choose
  let hspec (k : ℕ) := s9 k
  let I : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦
    ∑ i : Fin (m k), c k i * elemCompPoisson N ν (a k i) (b k i) (A k i) (B k i) t ω
  let Yk : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦
    ∑ i : Fin (m k), c k i * elemCompPoissonPred N ν (a k i) (b k i) (A k i) (B k i) t ω
  have hYk_pred (k : ℕ) : IsStronglyPredictable ℱ (Yk k) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact stronglyMeasurable_finset_sum_process _ _ fun i _ ↦
      (isStronglyPredictable_elemCompPoissonPred hN (a k i) (b k i) (hA k i) (hB k i)).const_mul
        (c k i)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop (fun k ↦ Yk k t ω)
  have hY_pred : IsStronglyPredictable ℱ Y := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder hYk_pred
  refine ⟨Y, hY_pred, fun t ↦ ?_⟩
  have hYk_ae (k : ℕ) : Yk k t =ᵐ[P] I k t := by
    filter_upwards [(eventually_all_finset Finset.univ).mpr fun i _ ↦
      elemCompPoissonPred_ae_eq hN (a k i) (b k i) (A k i) (hB k i) (hνB k i) t] with ω hω
    exact Finset.sum_congr rfl fun i hi ↦ congrArg (c k i * ·) (hω i hi)
  obtain ⟨M, hMt⟩ := exists_nat_ge t
  have herr_sum : (∑' k : ℕ, P {ω | (2 : ℝ)⁻¹ ^ (k + 1) ≤
      ‖Yk k t ω - compensatedPoissonIntegral ℱ N ν P H t ω‖}) ≠ ∞ := by
    have hbound (k : ℕ) (hk : M ≤ k) :
        P {ω | (2 : ℝ)⁻¹ ^ (k + 1) ≤ ‖Yk k t ω - compensatedPoissonIntegral ℱ N ν P H t ω‖} ≤
          (4 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
      have heLp : eLpNorm (fun ω ↦ Yk k t ω - compensatedPoissonIntegral ℱ N ν P H t ω) 2 P ≤
          ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (k + 1)) := by
        have hcongr : (fun ω ↦ Yk k t ω - compensatedPoissonIntegral ℱ N ν P H t ω) =ᵐ[P]
            fun ω ↦ I k t ω - compensatedPoissonIntegralL2 hN t (hH.toLp t) ω :=
          (hYk_ae k).sub (ae_eq_compensatedPoissonIntegralL2 hN hH t)
        rw [eLpNorm_congr_ae hcongr]
        exact (hspec k).2.2.2.2 t (hMt.trans (Nat.cast_le.mpr hk))
      have hmeas := meas_ge_le_mul_pow_eLpNorm_eNorm P (p := 2) (ε := (2 : ℝ≥0∞)⁻¹ ^ (k + 1))
        two_ne_zero ENNReal.ofNat_ne_top (pow_ne_zero (k + 1) (by norm_num))
        (fun hinf ↦ absurd hinf
          (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (two_ne_zero : (2 : ℝ≥0∞) ≠ 0))))
        (f := fun ω ↦ Yk k t ω - compensatedPoissonIntegral ℱ N ν P H t ω)
      rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.rpow_two] at hmeas
      have hsub_set : {ω | (2 : ℝ)⁻¹ ^ (k + 1) ≤
          ‖Yk k t ω - compensatedPoissonIntegral ℱ N ν P H t ω‖} ⊆
          {ω | (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ≤
            ‖Yk k t ω - compensatedPoissonIntegral ℱ N ν P H t ω‖ₑ} := by
        intro ω hω
        change (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ≤ _
        rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
        refine le_trans ?_ (ENNReal.ofReal_le_ofReal hω)
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      refine (measure_mono hsub_set).trans (hmeas.trans ?_)
      have hle_sq : eLpNorm (fun ω ↦ Yk k t ω - compensatedPoissonIntegral ℱ N ν P H t ω) 2 P ^ 2 ≤
          ((4 : ℝ≥0∞)⁻¹ ^ (k + 1)) ^ 2 := by
        gcongr; refine heLp.trans_eq ?_
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      have h24 : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      calc ((2 : ℝ≥0∞)⁻¹ ^ (k + 1))⁻¹ ^ 2 *
              eLpNorm (fun ω ↦ Yk k t ω - compensatedPoissonIntegral ℱ N ν P H t ω) 2 P ^ 2
          ≤ ((2 : ℝ≥0∞)⁻¹ ^ (k + 1))⁻¹ ^ 2 * ((4 : ℝ≥0∞)⁻¹ ^ (k + 1)) ^ 2 :=
            mul_le_mul_right hle_sq _
        _ = (4 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
            rw [ENNReal.inv_pow, inv_inv, ← mul_pow, ← mul_pow, h24, ← pow_mul, mul_comm (k + 1) 2,
              pow_mul]
            congr 1; rw [← ENNReal.inv_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
    rw [← sum_add_tsum_compl (Finset.range M)]
    refine (ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top P _, ?_⟩).ne
    refine (tsum_le_tsum fun (k : ↥(Finset.range M : Set ℕ)ᶜ) ↦
      hbound k.val (by simpa using k.property)).trans_lt ?_
    refine (tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun k : ℕ ↦ (4 : ℝ≥0∞)⁻¹ ^ (k + 1))).trans_lt ?_
    refine (tsum_le_tsum fun k ↦ pow_le_pow_of_le_one (a := (4 : ℝ≥0∞)⁻¹) zero_le (by norm_num)
      (Nat.le_succ k)).trans_lt ?_
    rw [ENNReal.tsum_geometric]; norm_num
  filter_upwards [ae_eventually_notMem herr_sum] with ω hω
  have hconv : Tendsto (fun k ↦ Yk k t ω) atTop
      (𝓝 (compensatedPoissonIntegral ℱ N ν P H t ω)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1))
      (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hω] with k hk
    exact le_of_not_ge (fun hge ↦ hk hge)
  exact hconv.limUnder_eq

end PredictableVersion

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete nontrivial compensated Poisson stochastic integral witness on
`(Measure (ℝ≥0 × ℝ), (nnvolume.prod (Measure.dirac 1)).poissonLaw, id)`. -/
theorem exists_nontrivial_compensatedPoissonIntegral_witness :
    ∃ (Ω Z : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Z)
      (ℱ : Filtration ℝ≥0 ‹_›) (N : Ω → Measure (ℝ≥0 × Z)) (ν : Measure Z) (P : Measure Ω)
      (H : ℝ≥0 → Ω → Z → ℝ),
      SigmaFinite ν ∧ IsFilteredPoissonRandomMeasure ℱ N ν P ∧
      IsCompensatedPoissonIntegrable ℱ ν P H ∧
      (∫ ω, compensatedPoissonIntegral ℱ N ν P H 1 ω ∂P = 0) ∧
      (∫ ω, compensatedPoissonIntegral ℱ N ν P H 1 ω ^ 2 ∂P = 1) ∧
      (0 < ∫ ω, compensatedPoissonIntegral ℱ N ν P H 1 ω ^ 2 ∂P) := by
  let ν : Measure ℝ := Measure.dirac (1 : ℝ); let _ := sigmaFinite_nnvolume_prod ν
  let P : Measure (Measure (ℝ≥0 × ℝ)) := (TauCeti.nnvolume.prod ν).poissonLaw
  let ℱ := poissonProductFiltration ℝ
  let H : ℝ≥0 → Measure (ℝ≥0 × ℝ) → ℝ → ℝ := fun t _ _ ↦ if t ≤ 1 then 1 else 0
  have hN := isFilteredPoissonRandomMeasure_poissonLaw ℝ ν; have := hN.isProbabilityMeasure
  have hH : IsCompensatedPoissonIntegrable ℱ ν P H := by
    have hS : MeasurableSet[ℱ.predictable.prod inferInstance]
        {p : (ℝ≥0 × Measure (ℝ≥0 × ℝ)) × ℝ | p.1.1 ≤ 1} :=
      (measurableSet_Iic (a := (1 : ℝ≥0))).preimage (ℱ.measurable_fst_predictable.comp
        (@measurable_fst _ _ ℱ.predictable (inferInstance : MeasurableSpace ℝ)))
    have hsm : StronglyMeasurable[ℱ.predictable.prod inferInstance]
        (fun p : (ℝ≥0 × Measure (ℝ≥0 × ℝ)) × ℝ ↦ H p.1.1 p.1.2 p.2) := by
      rw [show (fun p : (ℝ≥0 × Measure (ℝ≥0 × ℝ)) × ℝ ↦ H p.1.1 p.1.2 p.2) =
          ({p : (ℝ≥0 × Measure (ℝ≥0 × ℝ)) × ℝ | p.1.1 ≤ 1}).indicator 1 by
        ext p; by_cases hp : p.1.1 ≤ 1 <;> simp [H, hp]]
      exact stronglyMeasurable_const.indicator hS
    refine ⟨hsm, fun T ↦ ?_⟩
    have : IsFiniteMeasure (((TauCeti.Probability.timeMeasure T).prod P).prod ν) := inferInstance
    exact MemLp.of_bound (hsm.mono (compensatedPoisson_predictable_prod_le ℱ)).aestronglyMeasurable
      1 (.of_forall fun p ↦ by dsimp [H]; split_ifs <;> norm_num)
  have hvar : ∫ ω, compensatedPoissonIntegral ℱ id ν P H 1 ω ^ 2 ∂P = 1 := by
    rw [integral_sq_compensatedPoissonIntegral hN hH 1]
    have hae : (fun p : (ℝ≥0 × Measure (ℝ≥0 × ℝ)) × ℝ ↦ H p.1.1 p.1.2 p.2 ^ 2) =ᵐ[
        ((TauCeti.Probability.timeMeasure 1).prod P).prod ν] fun _ ↦ (1 : ℝ) := by
      filter_upwards [compl_mem_ae_iff.mpr (timeMeasure_prod_prod_Ioc_compl_zero 1)] with p hp
      have hp1 : p.1.1 ≤ 1 := by by_contra hgt; exact hp ⟨⟨fun hx ↦ hgt hx.2, trivial⟩, trivial⟩
      simp [H, hp1]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, measureReal_def,
      ← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod,
      timeMeasure_univ, measure_univ, ENNReal.coe_one, one_mul, one_mul]; simp [ν]
  exact ⟨Measure (ℝ≥0 × ℝ), ℝ, inferInstance, inferInstance, ℱ, id, ν, P, H, inferInstance, hN,
    hH, integral_compensatedPoissonIntegral_eq_zero hN hH 1, hvar, by rw [hvar]; exact zero_lt_one⟩

/-- Sharpness witness: a non-integrable constant integrand fails `IsCompensatedPoissonIntegrable`
when the spatial intensity measure `ν` is infinite on `(0, ∞)`. -/
theorem exists_filteredPoisson_not_isCompensatedPoissonIntegrable :
    ∃ (Ω Z : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Z)
      (ℱ : Filtration ℝ≥0 ‹_›) (N : Ω → Measure (ℝ≥0 × Z)) (ν : Measure Z) (P : Measure Ω)
      (H : ℝ≥0 → Ω → Z → ℝ),
      SigmaFinite ν ∧ IsFilteredPoissonRandomMeasure ℱ N ν P ∧
      ¬ IsCompensatedPoissonIntegrable ℱ ν P H := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ)); let _ := sigmaFinite_nnvolume_prod ν
  let P : Measure (Measure (ℝ≥0 × ℝ)) := (TauCeti.nnvolume.prod ν).poissonLaw
  let ℱ := poissonProductFiltration ℝ; let H : ℝ≥0 → Measure (ℝ≥0 × ℝ) → ℝ → ℝ := fun _ _ _ ↦ 1
  have hN := isFilteredPoissonRandomMeasure_poissonLaw ℝ ν; have := hN.isProbabilityMeasure
  refine ⟨Measure (ℝ≥0 × ℝ), ℝ, inferInstance, inferInstance, ℱ, id, ν, P, H, inferInstance, hN,
    fun hH ↦ ?_⟩
  have hmem := ((memLp_const_iff (c := (1 : ℝ)) (p := 2) (μ :=
    ((TauCeti.Probability.timeMeasure 1).prod P).prod ν)
    (hp_ne_top := ENNReal.ofNat_ne_top)).mp (hH.memLp 1)).resolve_left one_ne_zero
  have huniv : (((TauCeti.Probability.timeMeasure 1).prod P).prod ν) Set.univ = ∞ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod,
      timeMeasure_univ, measure_univ]; simp [ν]
  exact hmem.ne huniv

end Witnesses

end ProbabilityTheory
