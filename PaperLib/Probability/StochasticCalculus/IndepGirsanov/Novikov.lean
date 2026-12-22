module

public import PaperLib.Probability.StochasticCalculus.IndepGirsanov.Exponential

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Martingale.Local.Nonnegative

/-!
# Localization, `L^p` Moment Bounds, and Multidimensional Novikov Criterion

This module establishes energy-hitting localizing sequences, `L^p` moment bounds under bounded
`multiItoQuadVar`, native local-martingale and supermartingale properties of
`ProbabilityTheory.indepStochasticExp`, unit-expectation martingale characterization, and the
multidimensional Novikov criterion for `IsFilteredIndepPreBrownian`.

## Main declarations

* `ProbabilityTheory.exists_isLocalizingSequence_multiItoQuadVar_le`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.memLp_indepStochasticExp_of_multiItoQuadVar_le`,
  `martingale_indepStochasticExp_of_multiItoQuadVar_le`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.locally_martingale_indepStochasticExp`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.supermartingale_indepStochasticExp`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_indepStochasticExp_le_one`,
  `martingale_indepStochasticExp_min_iff_integral_eq_one`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_indepStochasticExp_smul_eq_one_of_novikov`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_indepStochasticExp_eq_one_of_novikov`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.martingale_indepStochasticExp_min_of_novikov`,
  `uniformIntegrable_indepStochasticExp_min_of_novikov`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.martingale_indepStochasticExp_of_novikov`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.martingale_indepStochasticExp_of_bdd_on_Ioc`.

## References

* Shinji Kataoka, Kaoru Teranishi, Yasumasa Fujisaki, *Equivalence Between Continuous-Time
  Risk-Sensitive Control and Rényi Divergence Minimization*, arXiv:2609.07045 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Localization, bounded quadratic variation, local martingale, and supermartingale -/

namespace ProbabilityTheory

/-- Joint strictly positive monotone energy-hitting localizing sequence bounding
`multiItoQuadVar` uniformly at every stage for any finite family of locally Brownian-integrable
integrands `H : ι → ℝ≥0 → Ω → ℝ`. -/
theorem exists_isLocalizingSequence_multiItoQuadVar_le {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧ Monotone τ ∧
      (∀ n ω, (0 : WithTop ℝ≥0) < τ n ω) ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        multiItoQuadVar (fun i t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ n ω' then H i t ω' else 0) T ω ≤
          (Fintype.card ι : ℝ) * ((n : ℝ) + 1) := by
  classical
  have hcoord := fun i : ι ↦ exists_isLocalizingSequence_itoQuadVar_le (hH i)
  choose τi hτi_loc hτi_mono hτi_pos hτi_qv using hcoord
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ Finset.univ.inf fun i : ι ↦ τi i n ω
  have hinf_le_set (n : ℕ) (ω : Ω) (a : WithTop ℝ≥0) (s : Finset ι) (hs : s.Nonempty) :
      s.inf (fun i : ι ↦ τi i n ω) ≤ a ↔ ∃ i ∈ s, τi i n ω ≤ a := by
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | @insert i s hi ih =>
      by_cases hs' : s.Nonempty
      · simp only [Finset.inf_insert, inf_le_iff, ih hs', Finset.mem_insert, exists_eq_or_imp]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs']; simp
  have hinf_le {n : ℕ} {ω : Ω} {a : WithTop ℝ≥0} (hne : Nonempty ι) :
      σ n ω ≤ a ↔ ∃ i : ι, τi i n ω ≤ a := by
    simpa only [Finset.mem_univ, true_and] using
      hinf_le_set n ω a Finset.univ (Finset.univ_nonempty_iff.mpr hne)
  have hlt_inf {n : ℕ} {ω : Ω} {a : WithTop ℝ≥0} (ha : a < ⊤) :
      (∀ i : ι, a < τi i n ω) → a < σ n ω := by
    intro hall
    by_cases hne : Nonempty ι
    · refine lt_of_not_ge fun hle ↦ ?_
      obtain ⟨i, hi⟩ := (hinf_le hne).mp hle
      exact (hall i).not_ge hi
    · have hempty : (Finset.univ : Finset ι) = ∅ :=
        Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
      have htop : σ n ω = ⊤ := by simp [σ, hempty]
      rw [htop]; exact ha
  have hσ_stop (n : ℕ) : IsStoppingTime ℱ (σ n) := by
    intro t
    by_cases hne : Nonempty ι
    · have heq : {ω | σ n ω ≤ (t : WithTop ℝ≥0)} = ⋃ i : ι, {ω | τi i n ω ≤ t} := by
        ext ω; simpa only [Set.mem_ofPred_eq, Set.mem_iUnion] using hinf_le hne
      rw [heq]; exact MeasurableSet.iUnion fun i ↦ (hτi_loc i).isStoppingTime n t
    · have hempty : (Finset.univ : Finset ι) = ∅ :=
        Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
      have htop : σ n = fun _ ↦ ⊤ := by ext ω; simp [σ, hempty]
      rw [htop]
      have hno : {ω : Ω | (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h ↦ not_lt.mpr h (WithTop.coe_lt_top t)
      rw [hno]; exact @MeasurableSet.empty Ω (ℱ t)
  have hσ_mono : Monotone σ := fun m n hmn ω ↦
    Finset.le_inf fun i _ ↦ (Finset.inf_le (Finset.mem_univ i)).trans (hτi_mono i hmn ω)
  have hσ_pos (n : ℕ) (ω : Ω) : (0 : WithTop ℝ≥0) < σ n ω :=
    hlt_inf (WithTop.coe_lt_top 0) fun i ↦ hτi_pos i n ω
  have hσ_top : ∀ᵐ ω ∂P, Tendsto (fun n ↦ σ n ω) atTop (𝓝 ⊤) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hτi_loc i).tendsto_top] with ω hω
    rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ (hb.not_ge le_top).elim⟩
    have hev (i : ι) : ∀ᶠ n in atTop, a < τi i n ω := (tendsto_order.mp (hω i)).1 a ha
    filter_upwards [eventually_all.mpr hev] with n hn
    exact hlt_inf ha hn
  refine ⟨σ, ⟨⟨hσ_stop, hσ_top⟩, .of_forall fun ω _ _ hmn ↦ hσ_mono hmn ω⟩,
    hσ_mono, hσ_pos, fun n ↦ ?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ hτi_qv i n,
    ae_all_iff.mpr fun i ↦ (hH i).ite_le ((hτi_loc i).isStoppingTime n) |>.ae_integrableOn_sq]
    with ω hqv hsq T
  rw [multiItoQuadVar_apply]
  calc ∑ i : ι, itoQuadVar (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ σ n ω' then H i t ω' else 0) T ω
      ≤ ∑ i : ι, itoQuadVar
          (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τi i n ω' then H i t ω' else 0) T ω := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle_i : σ n ω ≤ τi i n ω := Finset.inf_le (Finset.mem_univ i)
        rw [itoQuadVar_apply, itoQuadVar_apply]
        refine setIntegral_mono_on ((hsq i T).mono'
          (((((hH i).ite_le (hσ_stop n)).isStronglyPredictable.pow 2).mono
            ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            by_cases hs : (s : WithTop ℝ≥0) ≤ σ n ω
            · rw [ite_eq_left hs, ite_eq_left (hs.trans hle_i)]
            · rw [ite_eq_right hs]; simp [sq_nonneg]))
          (hsq i T) measurableSet_Ioc fun s _ ↦ by
            by_cases hs : (s : WithTop ℝ≥0) ≤ σ n ω
            · rw [ite_eq_left hs, ite_eq_left (hs.trans hle_i)]
            · rw [ite_eq_right hs]; simp [sq_nonneg]
    _ ≤ ∑ _i : ι, ((n : ℝ) + 1) := Finset.sum_le_sum fun i _ ↦ hqv i T
    _ = (Fintype.card ι : ℝ) * ((n : ℝ) + 1) := by simp; ring

end ProbabilityTheory

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ}

/-- **General `L^p` moment bound under bounded `multiItoQuadVar`**: if
`multiItoQuadVar H T ≤ M` almost surely, then for every `p ≥ 1`,
`indepStochasticExp hB H T ∈ L^p(P)` with `∫ (Z_T)^p ≤ exp (p (p - 1) / 2 * M)`. -/
theorem memLp_indepStochasticExp_of_multiItoQuadVar_le (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0} {M : ℝ}
    (hQM : ∀ᵐ ω ∂P, multiItoQuadVar H T ω ≤ M) {p : ℝ} (hp : 1 ≤ p) :
    MemLp (indepStochasticExp hB H T) (ENNReal.ofReal p) P ∧
      ∫ ω, (indepStochasticExp hB H T ω) ^ p ∂P ≤ Real.exp (p * (p - 1) / 2 * M) := by
  have := hB.isProbabilityMeasure
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcoeff : 0 ≤ p * (p - 1) / 2 := by nlinarith
  have hsup := hB.integral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one hc hH p T
  let Zp : Ω → ℝ := indepStochasticExp hB (fun i s ω' ↦ p * H i s ω') T
  have hZp_eq : Zp =ᵐ[P] fun ω ↦ Real.exp (p * multiLocalItoIntegral hB H T ω -
      p ^ 2 / 2 * multiItoQuadVar H T ω) := by
    filter_upwards [(hB.multiLocalItoIntegral_const_mul_indist hc p hH).ae_eq_eval T] with ω hω
    dsimp only [Zp]
    rw [indepStochasticExp_eq_exp_multiLocalItoIntegral, hω, multiItoQuadVar_const_mul]
    congr 1; ring
  have hZp_int : Integrable Zp P := hsup.1.congr hZp_eq.symm
  have hZp_le : ∫ ω, Zp ω ∂P ≤ 1 := by rw [integral_congr_ae hZp_eq]; exact hsup.2
  have hle_ae : ∀ᵐ ω ∂P, (indepStochasticExp hB H T ω) ^ p ≤
      Zp ω * Real.exp (p * (p - 1) / 2 * M) := by
    filter_upwards [(indepStochasticExp_rpow_indist hB hc hH p).ae_eq_eval T, hQM] with ω hrpow hqM
    rw [hrpow]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqM hcoeff))
      (indepStochasticExp_nonneg _ _ _ _)
  have haesm : AEStronglyMeasurable (indepStochasticExp hB H T) P :=
    ((((isStronglyPredictable_indepStochasticExp hB fun i ↦
      (hH i).isStronglyPredictable).stronglyAdapted) T).mono (ℱ.le T)).aestronglyMeasurable
  have hint_rpow : Integrable (fun ω ↦ (indepStochasticExp hB H T ω) ^ p) P :=
    (hZp_int.mul_const _).mono'
      ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable haesm)
      (hle_ae.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (indepStochasticExp_nonneg _ _ _ _) _)]
        exact hω)
  refine ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp0)).mpr ?_, ?_⟩
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top haesm, ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) (ne_of_lt ?_)
    rw [lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (indepStochasticExp_nonneg _ _ _ _),
        ENNReal.ofReal_rpow_of_pos (indepStochasticExp_pos _ _ _ _)],
      ← ofReal_integral_eq_lintegral_ofReal hint_rpow
        (.of_forall fun _ ↦ Real.rpow_nonneg (indepStochasticExp_nonneg _ _ _ _) _)]
    exact ENNReal.ofReal_lt_top
  · calc ∫ ω, (indepStochasticExp hB H T ω) ^ p ∂P
        ≤ ∫ ω, Zp ω * Real.exp (p * (p - 1) / 2 * M) ∂P :=
          integral_mono_ae hint_rpow (hZp_int.mul_const _) hle_ae
      _ = (∫ ω, Zp ω ∂P) * Real.exp (p * (p - 1) / 2 * M) := integral_mul_const _ _
      _ ≤ 1 * Real.exp (p * (p - 1) / 2 * M) :=
          mul_le_mul_of_nonneg_right hZp_le (Real.exp_pos _).le
      _ = Real.exp (p * (p - 1) / 2 * M) := one_mul _

/-- **Bounded multidimensional quadratic variation**: if `multiItoQuadVar H t ≤ M` almost surely
for every `t : ℝ≥0`, then `indepStochasticExp hB H` is a true `L²`-martingale with `∫ Z_t = 1`
and `∫ (Z_t)^2 ≤ exp M`. -/
theorem martingale_indepStochasticExp_of_multiItoQuadVar_le
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {M : ℝ}
    (hQM : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, multiItoQuadVar H t ω ≤ M) :
    Martingale (indepStochasticExp hB H) ℱ P ∧
      (∀ t : ℝ≥0, ∫ ω, indepStochasticExp hB H t ω ∂P = 1) ∧
      (∀ t : ℝ≥0, ∫ ω, (indepStochasticExp hB H t ω) ^ 2 ∂P ≤ Real.exp M) := by
  have := hB.isProbabilityMeasure
  have hL2 (t : ℝ≥0) : MemLp (indepStochasticExp hB H t) 2 P ∧
      ∫ ω, (indepStochasticExp hB H t ω) ^ 2 ∂P ≤ Real.exp M := by
    have h2 := hB.memLp_indepStochasticExp_of_multiItoQuadVar_le hc hH (hQM t) (p := 2) one_le_two
    refine ⟨by simpa only [ENNReal.ofReal_ofNat] using h2.1, ?_⟩
    have hpow : (fun ω ↦ (indepStochasticExp hB H t ω) ^ 2) =
        fun ω ↦ (indepStochasticExp hB H t ω) ^ (2 : ℝ) := by
      ext ω; exact (Real.rpow_natCast _ 2).symm
    rw [hpow]
    simpa only [show (2 : ℝ) * (2 - 1) / 2 = 1 by norm_num, one_mul] using h2.2
  have hadp : StronglyAdapted ℱ (indepStochasticExp hB H) :=
    stronglyAdapted_indepStochasticExp hB fun i ↦ (hH i).isStronglyPredictable
  have hint (t : ℝ≥0) : Integrable (indepStochasticExp hB H t) P := (hL2 t).1.integrable one_le_two
  have hmart : Martingale (indepStochasticExp hB H) ℱ P := by
    refine ⟨hadp, fun {s t} hst ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
      (fun A _ _ ↦ (hint s).integrableOn) (fun A hA _ ↦ ?_)
      (hadp s).aestronglyMeasurable).symm
    have hC := setIntegral_indepGirsanovComplexExp_of_multiItoQuadVar_le hB hc hH hQM 0 hst hA
    have hsimp (u : ℝ≥0) : indepGirsanovComplexExp B H
        (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)) 0 u =
        fun ω ↦ (indepStochasticExp hB H u ω : ℂ) := by
      ext ω; simp [indepGirsanovComplexExp_apply, indepStochasticExp_apply]
    simp_rw [hsimp] at hC
    simpa only [integral_complex_ofReal, Complex.ofReal_re] using (congrArg Complex.re hC).symm
  have h1 (t : ℝ≥0) : ∫ ω, indepStochasticExp hB H t ω ∂P = 1 := by
    have h0 := hmart.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
    simp only [setIntegral_univ] at h0
    rw [← h0, integral_congr_ae (indepStochasticExp_zero_time_ae_eq hB hc hH)]; simp
  exact ⟨hmart, h1, fun t ↦ (hL2 t).2⟩

/-- **Native local martingale property**: for every family `H` of `LocallyBrownianIntegrable`
integrands, `indepStochasticExp hB H` is a native `(ℱ, P)`-local martingale. -/
theorem locally_martingale_indepStochasticExp (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (indepStochasticExp hB H) P := by
  classical
  obtain ⟨τ, hτ_loc, _, hτ_pos, hτ_qv⟩ := exists_isLocalizingSequence_multiItoQuadVar_le hH
  refine (isStronglyPredictable_indepStochasticExp hB fun i ↦ (hH i).isStronglyPredictable)
    |>.isStronglyProgressive.locally_martingale_of_ae_stopped_eq
      (Z := fun n ↦ indepStochasticExp hB
        (fun i (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H i t ω else 0))
      hτ_loc (fun n ↦ ?_) fun n t ↦ ?_
  · exact (hB.martingale_indepStochasticExp_of_multiItoQuadVar_le hc
      (fun i ↦ (hH i).ite_le (hτ_loc.isStoppingTime n))
      (fun u ↦ (hτ_qv n).mono fun ω hω ↦ hω u)).1
  · filter_upwards
      [(stoppedProcess_indepStochasticExp_indist hB hc hH (hτ_loc.isStoppingTime n)).ae_eq_eval t]
      with ω hω
    rw [stoppedProcess_indicator_comm']
    change indepStochasticExp hB _ t ω =
      {ω' | (⊥ : WithTop ℝ≥0) < τ n ω'}.indicator
        (stoppedProcess (indepStochasticExp hB H) (τ n) t) ω
    rw [indicator_of_mem (hτ_pos n ω)]; exact hω.symm

/-- **Supermartingale property**: for every family `H` of `LocallyBrownianIntegrable` integrands,
`indepStochasticExp hB H` is a true nonnegative `(ℱ, P)`-supermartingale. -/
theorem supermartingale_indepStochasticExp (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    Supermartingale (indepStochasticExp hB H) ℱ P := by
  have := hB.isProbabilityMeasure
  have h0_int : Integrable (indepStochasticExp hB H 0) P :=
    (integrable_const (1 : ℝ)).congr (indepStochasticExp_zero_time_ae_eq hB hc hH).symm
  exact (stronglyAdapted_indepStochasticExp hB fun i ↦ (hH i).isStronglyPredictable)
    |>.supermartingale_of_locally_martingale_of_nonneg
      (hB.locally_martingale_indepStochasticExp hc hH)
      (.of_forall fun ω t ↦ indepStochasticExp_nonneg hB H t ω) h0_int

/-- Every multidimensional stochastic exponential has expectation at most `1` at every time `t`. -/
theorem integral_indepStochasticExp_le_one (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (t : ℝ≥0) :
    ∫ ω, indepStochasticExp hB H t ω ∂P ≤ 1 := by
  have := hB.isProbabilityMeasure
  have hle := (hB.supermartingale_indepStochasticExp hc hH).setIntegral_le (i := 0) (j := t)
    bot_le MeasurableSet.univ
  simp only [setIntegral_univ] at hle
  refine hle.trans_eq ?_
  rw [integral_congr_ae (indepStochasticExp_zero_time_ae_eq hB hc hH)]; simp

/-- The horizon-stopped multidimensional stochastic exponential
`t ↦ indepStochasticExp hB H (min t T)` is a true `(ℱ, P)`-martingale if and only if
`∫ ω, indepStochasticExp hB H T ω ∂P = 1`. -/
theorem martingale_indepStochasticExp_min_iff_integral_eq_one
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (T : ℝ≥0) :
    Martingale (fun t ↦ indepStochasticExp hB H (min t T)) ℱ P ↔
      ∫ ω, indepStochasticExp hB H T ω ∂P = 1 := by
  have := hB.isProbabilityMeasure
  have hsup := hB.supermartingale_indepStochasticExp hc hH
  have hadp := stronglyAdapted_indepStochasticExp hB fun i ↦ (hH i).isStronglyPredictable
  constructor
  · intro hmart
    have h0 := hmart.setIntegral_eq (i := 0) (j := T) bot_le MeasurableSet.univ
    simp only [setIntegral_univ, min_self, show min (0 : ℝ≥0) T = 0 from min_eq_left bot_le] at h0
    rw [← h0, integral_congr_ae (indepStochasticExp_zero_time_ae_eq hB hc hH)]; simp
  · intro hT1
    refine ⟨fun t ↦ (hadp (min t T)).mono (ℱ.mono (min_le_left t T)), fun {s t} hst ↦ ?_⟩
    have hce_le :
        P[indepStochasticExp hB H (min t T) | ℱ s] ≤ᵐ[P] indepStochasticExp hB H (min s T) := by
      rcases le_total s T with hsT | hTs
      · simpa only [min_eq_left hsT] using hsup.condExp_ae_le (min_le_min_right T hst)
      · simp only [min_eq_right hTs, min_eq_right (hTs.trans hst)]
        exact (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
          ((hadp T).mono (ℱ.mono hTs)) (hsup.integrable T))).le
    have hint_le (u : ℝ≥0) (hu : u ≤ T) : ∫ ω, indepStochasticExp hB H u ω ∂P = 1 :=
      le_antisymm (hB.integral_indepStochasticExp_le_one hc hH u) <| by
        rw [← hT1]; simpa only [setIntegral_univ] using hsup.setIntegral_le hu MeasurableSet.univ
    have hdiff_zero : ∫ ω, (indepStochasticExp hB H (min s T) ω -
        P[indepStochasticExp hB H (min t T) | ℱ s] ω) ∂P = 0 := by
      rw [integral_sub (hsup.integrable (min s T)) integrable_condExp,
        integral_condExp (ℱ.le s), hint_le _ (min_le_right s T),
        hint_le _ (min_le_right t T), sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae (hce_le.mono fun _ hω ↦ sub_nonneg.mpr hω)
      ((hsup.integrable (min s T)).sub integrable_condExp)).mp hdiff_zero).mono
      fun _ hω ↦ (sub_eq_zero.mp hω).symm

/-! ### Multidimensional Novikov criterion and bounded-drift `L^p` bounds -/

/-- **Sub-critical scaling step for multidimensional Novikov's criterion**: under Novikov's
condition `Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H T ω)) P` at horizon `T`,
every scaled exponential `indepStochasticExp hB (r • H)` with `r ∈ (0, 1)` has expectation `1`
at time `T`. -/
theorem integral_indepStochasticExp_smul_eq_one_of_novikov
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H T ω)) P)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ ω, indepStochasticExp hB (fun i s ω' ↦ r * H i s ω') T ω ∂P = 1 := by
  classical
  have := hB.isProbabilityMeasure
  obtain ⟨τ, hτ_loc, _, _, hτ_qv⟩ := exists_isLocalizingSequence_multiItoQuadVar_le hH
  let Hn : ℕ → ι → ℝ≥0 → Ω → ℝ := fun n i t ω ↦
    if (t : WithTop ℝ≥0) ≤ τ n ω then H i t ω else 0
  let rHn : ℕ → ι → ℝ≥0 → Ω → ℝ := fun n i t ω ↦ r * Hn n i t ω
  have hHn_loc (n : ℕ) (i : ι) : LocallyBrownianIntegrable ℱ P (Hn n i) :=
    (hH i).ite_le (hτ_loc.isStoppingTime n)
  have hrHn_loc (n : ℕ) (i : ι) : LocallyBrownianIntegrable ℱ P (rHn n i) :=
    (hHn_loc n i).const_mul r
  let p : ℝ := (r * (2 - r))⁻¹
  let u : ℝ := 2 - r
  let v : ℝ := (2 - r) / (1 - r)
  have hr2 : 0 < 2 - r := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hp_gt : 1 < p := one_lt_inv_iff₀.mpr ⟨mul_pos hr0 hr2, by nlinarith⟩
  have hu_gt : 1 < u := by linarith
  have huv : u.HolderConjugate v := by
    rw [Real.holderConjugate_iff]; refine ⟨hu_gt, ?_⟩; dsimp only [u, v]; field_simp; ring
  have hp_bound (n : ℕ) :
      ∫⁻ ω, ‖indepStochasticExp hB (rHn n) T ω‖ₑ ^ p ∂P ≤
        (ENNReal.ofReal (∫ ω, Real.exp ((1 / 2) * multiItoQuadVar H T ω) ∂P)) ^ v⁻¹ := by
    have hfactor : ∀ᵐ ω ∂P, ‖indepStochasticExp hB (rHn n) T ω‖ₑ ^ p ≤
        (‖indepStochasticExp hB (Hn n) T ω‖ₑ ^ u⁻¹) *
          (ENNReal.ofReal (Real.exp ((1 / 2) * multiItoQuadVar H T ω))) ^ v⁻¹ := by
      filter_upwards [(hB.multiLocalItoIntegral_const_mul_indist hc r (hHn_loc n)).ae_eq_eval T,
        (stoppedProcess_multiItoQuadVar_indist (τ := τ n) hH).ae_eq_eval T,
        ae_monotone_multiItoQuadVar hH] with ω hmul hqstop hqmono
      have hqv_le : multiItoQuadVar (Hn n) T ω ≤ multiItoQuadVar H T ω := by
        rw [← hqstop]
        by_cases hT : (T : WithTop ℝ≥0) ≤ τ n ω
        · rw [stoppedProcess_eq_of_le hT]
        · have hlt := lt_of_not_ge hT
          cases hτ : τ n ω with
          | top => exact absurd (hτ ▸ le_top) hT
          | coe s =>
            rw [stoppedProcess_eq_of_ge hlt.le, show (τ n ω).untopA = s by rw [hτ]; rfl]
            exact hqmono (WithTop.coe_le_coe.mp (hτ ▸ hlt.le))
      rw [Real.eNorm_eq_ofReal (indepStochasticExp_nonneg _ _ _ _),
        Real.eNorm_eq_ofReal (indepStochasticExp_nonneg _ _ _ _),
        ENNReal.ofReal_rpow_of_pos (indepStochasticExp_pos _ _ _ _),
        ENNReal.ofReal_rpow_of_pos (indepStochasticExp_pos _ _ _ _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (indepStochasticExp_nonneg _ _ _ _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [indepStochasticExp_eq_exp_multiLocalItoIntegral,
        indepStochasticExp_eq_exp_multiLocalItoIntegral, ← Real.exp_mul, ← Real.exp_mul,
        ← Real.exp_mul, ← Real.exp_add, hmul, multiItoQuadVar_const_mul]
      refine Real.exp_le_exp.mpr ?_
      rw [show (r * multiLocalItoIntegral hB (Hn n) T ω -
            (1 / 2) * (r ^ 2 * multiItoQuadVar (Hn n) T ω)) * p =
          (multiLocalItoIntegral hB (Hn n) T ω - (1 / 2) * multiItoQuadVar (Hn n) T ω) * u⁻¹ +
            (1 / 2) * multiItoQuadVar (Hn n) T ω * v⁻¹ by dsimp only [p, u, v]; field_simp; ring]
      gcongr
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq P huv
      (((((stronglyAdapted_indepStochasticExp hB fun i ↦
        (hHn_loc n i).isStronglyPredictable) T).mono (ℱ.le T)).aestronglyMeasurable.eNorm).pow_const
          u⁻¹)
      ((hNov.aemeasurable.ennreal_ofReal).pow_const v⁻¹)
    have hrew1 : (∫⁻ ω, (‖indepStochasticExp hB (Hn n) T ω‖ₑ ^ u⁻¹) ^ u ∂P) ^ u⁻¹ ≤ 1 := by
      have hmart_n := hB.martingale_indepStochasticExp_of_multiItoQuadVar_le hc (hHn_loc n)
        (fun t ↦ (hτ_qv n).mono fun ω hω ↦ hω t)
      rw [lintegral_congr fun ω ↦ by
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (zero_lt_one.trans hu_gt).ne', ENNReal.rpow_one,
          Real.eNorm_eq_ofReal (indepStochasticExp_nonneg _ _ _ _)],
        ← ofReal_integral_eq_lintegral_ofReal (hmart_n.1.integrable T)
          (.of_forall fun _ ↦ indepStochasticExp_nonneg _ _ _ _), hmart_n.2.1 T, ENNReal.ofReal_one,
        ENNReal.one_rpow]
    have hrew2 :
        (∫⁻ ω, ((ENNReal.ofReal (Real.exp ((1 / 2) * multiItoQuadVar H T ω))) ^ v⁻¹) ^ v ∂P) ^
            v⁻¹ =
          (ENNReal.ofReal (∫ ω, Real.exp ((1 / 2) * multiItoQuadVar H T ω) ∂P)) ^ v⁻¹ := by
      rw [lintegral_congr fun ω ↦ by
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (div_pos hr2 h1r).ne', ENNReal.rpow_one],
        ← ofReal_integral_eq_lintegral_ofReal hNov (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    calc ∫⁻ ω, ‖indepStochasticExp hB (rHn n) T ω‖ₑ ^ p ∂P
        ≤ _ := lintegral_mono_ae hfactor
      _ ≤ (∫⁻ ω, (‖indepStochasticExp hB (Hn n) T ω‖ₑ ^ u⁻¹) ^ u ∂P) ^ u⁻¹ *
            (∫⁻ ω, ((ENNReal.ofReal (Real.exp ((1 / 2) * multiItoQuadVar H T ω))) ^ v⁻¹) ^ v ∂P) ^
              v⁻¹ := by simpa only [one_div, Pi.mul_apply] using hhol
      _ ≤ 1 * (ENNReal.ofReal (∫ ω, Real.exp ((1 / 2) * multiItoQuadVar H T ω) ∂P)) ^ v⁻¹ := by
          rw [hrew2]; gcongr
      _ = _ := one_mul _
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ indepStochasticExp hB (rHn n) T ω) atTop
      (𝓝 (indepStochasticExp hB (fun i s ω' ↦ r * H i s ω') T ω)) := by
    have hcongr (n : ℕ) :
        (fun i (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then r * H i t ω else 0) = rHn n := by
      ext i t ω; dsimp only [rHn, Hn]; split_ifs <;> ring
    filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr fun n ↦
        (stoppedProcess_indepStochasticExp_indist hB hc (fun i ↦ (hH i).const_mul r)
          (hτ_loc.isStoppingTime n)).ae_eq_eval T] with ω htop hstop
    refine tendsto_const_nhds.congr' <|
      (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))).mono fun n hn ↦ ?_
    have hs := hstop n; rw [stoppedProcess_eq_of_le hn.le, hcongr n] at hs; exact hs
  obtain ⟨_, _, hset⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le hp_gt
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr (div_nonneg hr2.le h1r.le))
      ENNReal.ofReal_ne_top)
    (fun n ↦ (((stronglyAdapted_indepStochasticExp hB fun i ↦
      (hrHn_loc n i).isStronglyPredictable) T).mono (ℱ.le T)).aestronglyMeasurable)
    hp_bound hlim_ae
  refine tendsto_nhds_unique (by simpa only [setIntegral_univ] using hset univ)
    (tendsto_const_nhds.congr fun n ↦ ?_)
  exact ((hB.martingale_indepStochasticExp_of_multiItoQuadVar_le hc (hrHn_loc n) fun t ↦
    (hτ_qv n).mono fun ω hω ↦ by
      rw [show rHn n = fun i s ω' ↦ r * Hn n i s ω' from rfl, multiItoQuadVar_const_mul]
      exact mul_le_mul_of_nonneg_left (hω t) (sq_nonneg r)).2.1 T).symm

/-- **Multidimensional Novikov's criterion (unit terminal expectation)**: if
`Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H T ω)) P`, then
`∫ ω, indepStochasticExp hB H T ω ∂P = 1`. -/
theorem integral_indepStochasticExp_eq_one_of_novikov (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H T ω)) P) :
    ∫ ω, indepStochasticExp hB H T ω ∂P = 1 := by
  have := hB.isProbabilityMeasure
  have hle_one := hB.integral_indepStochasticExp_le_one hc hH T
  have hsup := hB.supermartingale_indepStochasticExp hc hH
  let E : ℝ := ∫ ω, indepStochasticExp hB H T ω ∂P
  let C : ℝ := ∫ ω, Real.exp ((1 / 2) * multiItoQuadVar H T ω) ∂P
  have hE_nonneg : 0 ≤ E := integral_nonneg fun _ ↦ indepStochasticExp_nonneg _ _ _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one <| by
    have h1 := integral_mono (integrable_const (1 : ℝ)) hNov fun ω ↦
      Real.one_le_exp (mul_nonneg (by norm_num) (multiItoQuadVar_nonneg H T ω))
    simpa only [integral_const, probReal_univ, one_smul] using h1
  have hr_ineq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 1 ≤ E ^ r * C ^ (1 - r) := by
    have hconj : r⁻¹.HolderConjugate (1 - r)⁻¹ := by
      rw [Real.holderConjugate_iff]
      refine ⟨one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩, ?_⟩; rw [inv_inv, inv_inv]; ring
    have h1 := hB.integral_indepStochasticExp_smul_eq_one_of_novikov hc hH hNov hr0 hr1
    have hfactor : ∀ᵐ ω ∂P,
        ENNReal.ofReal (indepStochasticExp hB (fun i s ω' ↦ r * H i s ω') T ω) ≤
        (ENNReal.ofReal (indepStochasticExp hB H T ω)) ^ r *
          (ENNReal.ofReal (Real.exp ((1 / 2) * multiItoQuadVar H T ω))) ^ (1 - r) := by
      filter_upwards [(hB.multiLocalItoIntegral_const_mul_indist hc r hH).ae_eq_eval T]
        with ω hmul
      rw [ENNReal.ofReal_rpow_of_pos (indepStochasticExp_pos _ _ _ _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (indepStochasticExp_nonneg _ _ _ _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [indepStochasticExp_eq_exp_multiLocalItoIntegral,
        indepStochasticExp_eq_exp_multiLocalItoIntegral, ← Real.exp_mul, ← Real.exp_mul,
        ← Real.exp_add, hmul, multiItoQuadVar_const_mul]
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ (1 / 2) * (1 - r) ^ 2 * multiItoQuadVar H T ω :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (multiItoQuadVar_nonneg H T ω)
      linarith [show (multiLocalItoIntegral hB H T ω - (1 / 2) * multiItoQuadVar H T ω) * r +
          (1 / 2) * multiItoQuadVar H T ω * (1 - r) -
          (r * multiLocalItoIntegral hB H T ω - (1 / 2) * (r ^ 2 * multiItoQuadVar H T ω)) =
          (1 / 2) * (1 - r) ^ 2 * multiItoQuadVar H T ω by ring]
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj
      (((hsup.integrable T).aemeasurable.ennreal_ofReal).pow_const r)
      ((hNov.aemeasurable.ennreal_ofReal).pow_const (1 - r))
    have hlint1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal E ^ r * ENNReal.ofReal C ^ (1 - r) := by
      have hlhs : (1 : ℝ≥0∞) =
          ∫⁻ ω, ENNReal.ofReal (indepStochasticExp hB (fun i s ω' ↦ r * H i s ω') T ω) ∂P := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((hB.supermartingale_indepStochasticExp hc fun i ↦ (hH i).const_mul r).integrable T)
          (.of_forall fun _ ↦ indepStochasticExp_nonneg _ _ _ _), h1, ENNReal.ofReal_one]
      have hrewE : (∫⁻ ω, ((ENNReal.ofReal (indepStochasticExp hB H T ω)) ^ r) ^ r⁻¹ ∂P) ^
            (1 / r⁻¹) = ENNReal.ofReal E ^ r := by
        rw [one_div, inv_inv, lintegral_congr fun ω ↦ by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one],
          ← ofReal_integral_eq_lintegral_ofReal (hsup.integrable T)
            (.of_forall fun _ ↦ indepStochasticExp_nonneg _ _ _ _)]
      have hrewC :
          (∫⁻ ω, ((ENNReal.ofReal (Real.exp ((1 / 2) * multiItoQuadVar H T ω))) ^ (1 - r)) ^
              (1 - r)⁻¹ ∂P) ^ (1 / (1 - r)⁻¹) = ENNReal.ofReal C ^ (1 - r) := by
        rw [show (1 : ℝ) / (1 - r)⁻¹ = 1 - r by rw [one_div, inv_inv], lintegral_congr fun ω ↦ by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (sub_pos.mpr hr1).ne', ENNReal.rpow_one],
          ← ofReal_integral_eq_lintegral_ofReal hNov (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      calc (1 : ℝ≥0∞) = _ := hlhs
        _ ≤ _ := lintegral_mono_ae hfactor
        _ ≤ _ := by simpa only [Pi.mul_apply] using hhol
        _ = ENNReal.ofReal E ^ r * ENNReal.ofReal C ^ (1 - r) := by rw [hrewE, hrewC]
    rw [ENNReal.ofReal_rpow_of_nonneg hE_nonneg hr0.le,
      ENNReal.ofReal_rpow_of_nonneg hC_pos.le (sub_pos.mpr hr1).le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hE_nonneg _), ← ENNReal.ofReal_one] at hlint1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hE_nonneg _)
      (Real.rpow_nonneg hC_pos.le _))).mp hlint1
  have hE_pos : 0 < E := by
    by_contra hE0
    have hhalf := hr_ineq (r := 1 / 2) (by norm_num) (by norm_num)
    rw [le_antisymm (le_of_not_gt hE0) hE_nonneg, Real.zero_rpow (by norm_num), zero_mul] at hhalf
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ E ^ (1 - (n + 2 : ℝ)⁻¹) * C ^ (1 - (1 - (n + 2 : ℝ)⁻¹)))
      atTop (𝓝 E) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (n + 2 : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun n : ℕ ↦ 1 - (1 - (n + 2 : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_zero, mul_one] using
      ((Real.continuousAt_const_rpow hE_pos.ne').tendsto.comp h1).mul
        ((Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp h2)
  exact le_antisymm hle_one <| ge_of_tendsto hlim (.of_forall fun n ↦ by
    have hn : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    exact hr_ineq (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))
      (sub_lt_self 1 (inv_pos.mpr hn)))

/-- **Multidimensional Novikov's criterion (true martingale on `[0, T]`)**: if
`Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H T ω)) P`, then
`t ↦ indepStochasticExp hB H (min t T)` is a true `(ℱ, P)`-martingale. -/
theorem martingale_indepStochasticExp_min_of_novikov (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H T ω)) P) :
    Martingale (fun t ↦ indepStochasticExp hB H (min t T)) ℱ P :=
  (hB.martingale_indepStochasticExp_min_iff_integral_eq_one hc hH T).mpr
    (hB.integral_indepStochasticExp_eq_one_of_novikov hc hH hNov)

/-- **Multidimensional Novikov's criterion (uniform integrability on `[0, T]`)**: under
Novikov's condition at horizon `T`, the closed martingale `t ↦ indepStochasticExp hB H (min t T)`
is uniformly integrable in `L¹(P)`. -/
theorem uniformIntegrable_indepStochasticExp_min_of_novikov
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H T ω)) P) :
    UniformIntegrable (fun t ↦ indepStochasticExp hB H (min t T)) 1 P := by
  have := hB.isProbabilityMeasure
  have hmart := hB.martingale_indepStochasticExp_min_of_novikov hc hH hNov
  have hT_int : Integrable (indepStochasticExp hB H T) P := by
    simpa only [min_self] using hmart.integrable T
  have hUI := hT_int.uniformIntegrable_condExp (ℱ := fun t ↦ ℱ t) (fun t ↦ ℱ.le t)
  refine hUI.ae_eq fun t ↦ ?_
  rcases le_total t T with htT | hTt
  · simpa only [min_self, min_eq_left htT] using hmart.condExp_ae_eq htT
  · simpa only [min_self, min_eq_right hTt] using
      Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t)
        (((stronglyAdapted_indepStochasticExp hB fun i ↦ (hH i).isStronglyPredictable) T).mono
          (ℱ.mono hTt)) hT_int)

/-- **Global multidimensional Novikov criterion**: if
`Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H T ω)) P` holds for every finite horizon
`T : ℝ≥0`, then `indepStochasticExp hB H` is a global `(ℱ, P)`-martingale. -/
theorem martingale_indepStochasticExp_of_novikov (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (hNov : ∀ T : ℝ≥0, Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H T ω)) P) :
    Martingale (indepStochasticExp hB H) ℱ P := by
  refine ⟨stronglyAdapted_indepStochasticExp hB fun i ↦ (hH i).isStronglyPredictable,
    fun {s t} hst ↦ ?_⟩
  have hm := (hB.martingale_indepStochasticExp_min_of_novikov hc hH (hNov t)).condExp_ae_eq hst
  simpa only [min_self, min_eq_left hst] using hm

/-- **Horizon-localized bounded predictable drifts**: if `|H i s ω| ≤ K` for all `i`,
`s ∈ (0, T]`, and `ω`, then `indepStochasticExp hB H T ∈ L^p(P)` with
`∫ (Z_T)^p ≤ exp (p (p - 1) / 2 * card ι * K^2 * T)` for all `p ≥ 1`,
`∫ (Z_T)^2 ≤ exp (card ι * K^2 * T)`, `t ↦ indepStochasticExp hB H (min t T)` is a true
`(ℱ, P)`-martingale, and `∫ Z_T = 1`. -/
theorem martingale_indepStochasticExp_of_bdd_on_Ioc (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (T : ℝ≥0) {K : ℝ}
    (hHb : ∀ i, ∀ s ∈ Ioc 0 T, ∀ ω, |H i s ω| ≤ K) :
    (∀ p : ℝ, 1 ≤ p →
      MemLp (indepStochasticExp hB H T) (ENNReal.ofReal p) P ∧
        ∫ ω, (indepStochasticExp hB H T ω) ^ p ∂P ≤
          Real.exp (p * (p - 1) / 2 * (Fintype.card ι : ℝ) * K ^ 2 * (T : ℝ))) ∧
    (∫ ω, (indepStochasticExp hB H T ω) ^ 2 ∂P ≤
      Real.exp ((Fintype.card ι : ℝ) * K ^ 2 * (T : ℝ))) ∧
    Martingale (fun t ↦ indepStochasticExp hB H (min t T)) ℱ P ∧
    ∫ ω, indepStochasticExp hB H T ω ∂P = 1 := by
  have := hB.isProbabilityMeasure
  have hqv_le : ∀ᵐ ω ∂P,
      multiItoQuadVar H T ω ≤ (Fintype.card ι : ℝ) * K ^ 2 * (T : ℝ) :=
    (ae_all_iff.mpr fun i ↦ (hH i).ae_integrableOn_sq).mono fun ω hsq ↦ by
      rw [multiItoQuadVar_apply]
      calc ∑ i : ι, itoQuadVar (H i) T ω
          ≤ ∑ _i : ι, K ^ 2 * (T : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [itoQuadVar_apply]
            calc ∫ s in Ioc 0 T, (H i s ω) ^ 2 ∂nnvolume
                ≤ ∫ _ in Ioc 0 T, K ^ 2 ∂nnvolume :=
                  setIntegral_mono_on (hsq i T)
                    (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                    measurableSet_Ioc fun s hs ↦ by
                      rw [← sq_abs (H i s ω)]
                      exact pow_le_pow_left₀ (abs_nonneg _) (hHb i s hs ω) 2
              _ = K ^ 2 * (T : ℝ) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
                    ENNReal.coe_toReal, mul_comm]
        _ = (Fintype.card ι : ℝ) * K ^ 2 * (T : ℝ) := by simp [mul_assoc]
  have hLp (p : ℝ) (hp : 1 ≤ p) :
      MemLp (indepStochasticExp hB H T) (ENNReal.ofReal p) P ∧
        ∫ ω, (indepStochasticExp hB H T ω) ^ p ∂P ≤
          Real.exp (p * (p - 1) / 2 * (Fintype.card ι : ℝ) * K ^ 2 * (T : ℝ)) := by
    simpa only [mul_assoc] using hB.memLp_indepStochasticExp_of_multiItoQuadVar_le hc hH hqv_le hp
  have hL2 : ∫ ω, (indepStochasticExp hB H T ω) ^ 2 ∂P ≤
      Real.exp ((Fintype.card ι : ℝ) * K ^ 2 * (T : ℝ)) := by
    simpa only [Real.rpow_two, show (2 : ℝ) * (2 - 1) / 2 = 1 by norm_num, one_mul] using
      (hLp 2 one_le_two).2
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H T ω)) P :=
    Integrable.of_bound
      ((Real.continuous_exp.comp_stronglyMeasurable ((((isStronglyPredictable_multiItoQuadVar
        fun i ↦ (hH i).isStronglyPredictable).stronglyAdapted T).mono (ℱ.le T)).const_mul _))
        |>.aestronglyMeasurable)
      (Real.exp ((1 / 2) * ((Fintype.card ι : ℝ) * K ^ 2 * (T : ℝ))))
      (hqv_le.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (by norm_num)))
  exact ⟨hLp, hL2, hB.martingale_indepStochasticExp_min_of_novikov hc hH hNov,
    hB.integral_indepStochasticExp_eq_one_of_novikov hc hH hNov⟩

end ProbabilityTheory.IsFilteredIndepPreBrownian

