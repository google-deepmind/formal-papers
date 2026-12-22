module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Multivariate Delta Method, Slutsky Perturbations, and Tightness in Normed Spaces

This module develops asymptotic distributional calculus for sequences and filter-indexed families of
random elements taking values in real normed spaces across varying probability spaces `(Ω i, μ i)`:

1. **Normed-space Slutsky perturbation lemmas**: stability of `MeasureTheory.TendstoInDistribution`
   under additive and subtractive `o_P(1)` perturbations `V i` (`μ i {ω | ε ≤ ‖V i ω‖} → 0`)
   across varying probability spaces `(Ω i, μ i)`.
2. **Multivariate Fréchet delta method**: asymptotic normality and general distributional transfer
   `a i • (φ (X i ω) - φ x₀) → D (Y ω')` from `a i • (X i ω - x₀) → Y` when `a i → +∞` and
   `HasFDerivAt φ D x₀`, together with scalar-gradient `ProbabilityTheory.gaussianReal` and
   Jacobian-matrix `ProbabilityTheory.multivariateGaussian` specializations.
3. **Asymptotic norm tightness (`O_P(1)`) and non-vanishing (`not o_P(1)`)**: uniform upper tail
   bounds `μ i {ω | M < ‖W i ω‖} ≤ ENNReal.ofReal δ` and liminf lower tail bounds
   `μ' {ω' | Z ω' ≠ 0} - ENNReal.ofReal δ ≤ l.liminf (fun i ↦ μ i {ω | c < ‖W i ω‖})` from
   convergence in distribution.

## Main declarations

* `MeasureTheory.tendstoInDistribution_add_of_tendstoInProbability`,
  `MeasureTheory.tendstoInDistribution_sub_of_tendstoInProbability`: additive and subtractive
  normed-space Slutsky perturbation lemmas across varying probability spaces.
* `MeasureTheory.tendstoInDistribution_smul_fderiv_of_hasFDerivAt`,
  `MeasureTheory.tendstoInDistribution_smul_fderiv_of_aemeasurable_comp`: multivariate Fréchet
  delta method in real normed Borel spaces.
* `ProbabilityTheory.tendstoInDistribution_smul_fderiv_gaussianReal`,
  `ProbabilityTheory.tendstoInDistribution_smul_fderiv_multivariateGaussian`: scalar-gradient and
  rectangular-Jacobian Gaussian delta methods.
* `MeasureTheory.tendstoInDistribution_norm_tight`,
  `MeasureTheory.tendstoInDistribution_norm_pos_liminf`,
  `MeasureTheory.exists_pos_liminf_measure_norm_gt_of_ne_zero`,
  `MeasureTheory.tendstoInDistribution_norm_not_vanishing`: weak-convergence norm tightness
  (`O_P(1)`) and non-vanishing (`not o_P(1)`) tail bounds.

## References

* Ulysse Naepels, Paul Freulon, Victor M. Panaretos, *Graphical Modeling from Marginal
  Information via Optimal Transport*, arXiv:2610.40070 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Normed-Space Slutsky Perturbations -/

namespace MeasureTheory

section NormedSlutsky

variable {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [SeminormedAddCommGroup E] [SecondCountableTopology E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  {l : Filter ι} [l.IsCountablyGenerated]
  {U V : (i : ι) → Ω i → E} {Z : Ω' → E}

private lemma tendstoInDistribution_of_tendsto_norm_sub_ge
    {Y : (i : ι) → Ω i → E}
    (hU : TendstoInDistribution U l Z μ μ')
    (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hdiff : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ μ i {ω | ε ≤ ‖Y i ω - U i ω‖}) l (𝓝 0)) :
    TendstoInDistribution Y l Z μ μ' := by
  by_cases hE : IsEmpty E
  · exact absurd (by rw [← measure_univ (μ := μ'),
      Set.eq_empty_of_forall_notMem (s := (Set.univ : Set Ω')) fun ω' _ ↦ hE.false (Z ω'),
      measure_empty] : (1 : ℝ≥0∞) = 0) one_ne_zero
  · have : Nonempty E := not_isEmpty_iff.mp hE
    obtain ⟨x₀⟩ := this
    have hX : ∀ i, AEMeasurable (U i) (μ i) := hU.forall_aemeasurable
    refine ⟨hY, hU.aemeasurable_limit, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
    rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
    have hF_cont : Continuous F := hF_lip.continuous
    rcases eq_zero_or_pos L with rfl | hL
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, F x = c :=
        ⟨F x₀, fun x ↦ dist_le_zero.mp (by simpa using hF_lip.dist_le_mul x x₀)⟩
      simp_rw [Measure.coe_toProbabilityMeasure, funext hc, integral_const, probReal_univ, one_smul]
      exact tendsto_const_nhds
    · have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
      have hU_int : Tendsto (fun i ↦ ∫ x, F x ∂((μ i).map (U i))) l
          (𝓝 (∫ x, F x ∂(μ'.map Z))) := by
        simpa only [Measure.coe_toProbabilityMeasure] using
          (tendsto_iff_forall_lipschitz_integral_tendsto.mp hU.tendsto) F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
      rw [Metric.tendsto_nhds]; intro ε hε
      set δ : ℝ := ε / (2 * (L : ℝ))
      have hδ_pos : 0 < δ := by positivity
      have h_le (i : ι) :
          |∫ x, F x ∂((μ i).map (Y i)) - ∫ x, F x ∂(μ'.map Z)| ≤
            ε / 2 + M * (μ i).real {ω | δ ≤ ‖Y i ω - U i ω‖} +
              |∫ x, F x ∂((μ i).map (U i)) - ∫ x, F x ∂(μ'.map Z)| := by
        refine (abs_sub_le (∫ x, F x ∂((μ i).map (Y i))) (∫ x, F x ∂((μ i).map (U i)))
          (∫ x, F x ∂(μ'.map Z))).trans (add_le_add ?_ le_rfl)
        have h_int {W : Ω i → E} (hW : AEMeasurable W (μ i)) :
            Integrable (fun ω ↦ F (W ω)) (μ i) :=
          Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hW).aestronglyMeasurable
            (‖F x₀‖ + M) (ae_of_all _ fun ω ↦ by
              simp only [Real.norm_eq_abs]
              linarith [Real.dist_eq (F (W ω)) (F x₀) ▸ hF_bdd (W ω) x₀,
                abs_sub_abs_le_abs_sub (F (W ω)) (F x₀)])
        have h_int_diff : Integrable (fun ω ↦ |F (Y i ω) - F (U i ω)|) (μ i) :=
          ((h_int (hY i)).sub (h_int (hX i))).norm
        have hS_meas : NullMeasurableSet {ω | ‖Y i ω - U i ω‖ < δ} (μ i) :=
          nullMeasurableSet_lt
            ((continuous_norm.comp continuous_sub).measurable.comp_aemeasurable
              ((hY i).prodMk (hX i)))
            aemeasurable_const
        rw [integral_map (hY i) hF_cont.aestronglyMeasurable,
          integral_map (hX i) hF_cont.aestronglyMeasurable,
          ← integral_sub (h_int (hY i)) (h_int (hX i)), ← Real.norm_eq_abs]
        calc
          ‖∫ ω, F (Y i ω) - F (U i ω) ∂(μ i)‖
              ≤ ∫ ω, |F (Y i ω) - F (U i ω)| ∂(μ i) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ F (Y i ω) - F (U i ω))
          _ = (∫ ω in {ω | ‖Y i ω - U i ω‖ < δ}, |F (Y i ω) - F (U i ω)| ∂(μ i)) +
                ∫ ω in {ω | δ ≤ ‖Y i ω - U i ω‖}, |F (Y i ω) - F (U i ω)| ∂(μ i) := by
            rw [show {ω | δ ≤ ‖Y i ω - U i ω‖} = {ω | ‖Y i ω - U i ω‖ < δ}ᶜ by
              ext ω; simp [not_lt]]
            exact (integral_add_compl₀ hS_meas h_int_diff).symm
          _ ≤ (∫ _ in {ω | ‖Y i ω - U i ω‖ < δ}, (ε / 2) ∂(μ i)) +
                ∫ _ in {ω | δ ≤ ‖Y i ω - U i ω‖}, M ∂(μ i) :=
            add_le_add
              (setIntegral_mono_on₀ h_int_diff.integrableOn integrableOn_const hS_meas
                fun ω (hω : ‖Y i ω - U i ω‖ < δ) ↦
                  (Real.dist_eq (F (Y i ω)) (F (U i ω)) ▸ hF_lip.dist_le_mul (Y i ω) (U i ω)).trans
                    ((mul_le_mul_of_nonneg_left (dist_eq_norm (Y i ω) (U i ω) ▸ le_of_lt hω)
                      hL_pos.le).trans_eq (by dsimp [δ]; field_simp [hL_pos.ne'])))
              (setIntegral_mono h_int_diff.integrableOn integrableOn_const fun ω ↦ by
                simpa only [Real.dist_eq] using hF_bdd (Y i ω) (U i ω))
          _ = (ε / 2) * (μ i).real {ω | ‖Y i ω - U i ω‖ < δ} +
                M * (μ i).real {ω | δ ≤ ‖Y i ω - U i ω‖} := by
            simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
              Set.univ_inter, smul_eq_mul]; ring
          _ ≤ ε / 2 + M * (μ i).real {ω | δ ≤ ‖Y i ω - U i ω‖} := by
            nlinarith [measureReal_le_one (μ := μ i) (s := {ω | ‖Y i ω - U i ω‖ < δ})]
      have hdiff_real : Tendsto (fun i ↦ (μ i).real {ω | δ ≤ ‖Y i ω - U i ω‖}) l (𝓝 0) := by
        simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hdiff δ hδ_pos)
      have h_rem : Tendsto (fun i ↦ M * (μ i).real {ω | δ ≤ ‖Y i ω - U i ω‖} +
          |∫ x, F x ∂((μ i).map (U i)) - ∫ x, F x ∂(μ'.map Z)|) l (𝓝 0) := by
        simpa using (hdiff_real.const_mul M).add (tendsto_iff_norm_sub_tendsto_zero.mp hU_int)
      filter_upwards [h_rem.eventually (gt_mem_nhds (half_pos hε))] with i hi
      simp only [Real.dist_eq, Measure.coe_toProbabilityMeasure]; linarith [h_le i]

/-- **Normed-space Slutsky perturbation lemma (addition)**: in a second-countable real seminormed
space `E` with measurable open sets along a countably generated filter `l`, if `U i → Z` in
distribution across probability spaces `(Ω i, μ i)`, `V i → 0` in probability
(`∀ ε > 0, Tendsto (fun i ↦ μ i {ω | ε ≤ ‖V i ω‖}) l (𝓝 0)`), and `ω ↦ U i ω + V i ω` is
`(μ i)`-almost everywhere measurable for each `i`, then `U i + V i → Z` in distribution along
`l`. -/
theorem tendstoInDistribution_add_of_tendstoInProbability
    (hU : TendstoInDistribution U l Z μ μ')
    (hV : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ μ i {ω | ε ≤ ‖V i ω‖}) l (𝓝 0))
    (hUV : ∀ i, AEMeasurable (fun ω ↦ U i ω + V i ω) (μ i)) :
    TendstoInDistribution (fun i ω ↦ U i ω + V i ω) l Z μ μ' := by
  refine tendstoInDistribution_of_tendsto_norm_sub_ge hU hUV fun ε hε ↦ ?_
  refine (hV ε hε).congr fun i ↦ ?_
  congr 1; ext ω; simp

/-- **Normed-space Slutsky perturbation lemma (subtraction)**: in a second-countable real seminormed
space `E` with measurable open sets along a countably generated filter `l`, if `U i → Z` in
distribution across probability spaces `(Ω i, μ i)`, `V i → 0` in probability, and
`ω ↦ U i ω - V i ω` is `(μ i)`-almost everywhere measurable for each `i`, then
`U i - V i → Z` in distribution along `l`. -/
theorem tendstoInDistribution_sub_of_tendstoInProbability
    (hU : TendstoInDistribution U l Z μ μ')
    (hV : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ μ i {ω | ε ≤ ‖V i ω‖}) l (𝓝 0))
    (hUV : ∀ i, AEMeasurable (fun ω ↦ U i ω - V i ω) (μ i)) :
    TendstoInDistribution (fun i ω ↦ U i ω - V i ω) l Z μ μ' := by
  refine tendstoInDistribution_of_tendsto_norm_sub_ge hU hUV fun ε hε ↦ ?_
  refine (hV ε hε).congr fun i ↦ ?_
  congr 1; ext ω; simp

end NormedSlutsky

/-! ### 2. Weak-Convergence Norm Tightness (`O_P(1)`) and Non-Vanishing (`not o_P(1)`) -/

section WeakTightnessAndNonVanishing

variable {ι F Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- **Asymptotic norm tightness (`O_P(1)`) from convergence in distribution**: in a real seminormed
space `F` with measurable open sets, if `W i → Z` in distribution along a filter `l`, then for every
`δ > 0` there exists `M > 0` such that eventually `μ i {ω | M < ‖W i ω‖} ≤ ENNReal.ofReal δ`. -/
theorem tendstoInDistribution_norm_tight
    [SeminormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {l : Filter ι} {W : (i : ι) → Ω i → F} {Z : Ω' → F}
    (hW : TendstoInDistribution W l Z μ μ') {δ : ℝ} (hδ : 0 < δ) :
    ∃ M > 0, ∀ᶠ i in l, μ i {ω | M < ‖W i ω‖} ≤ ENNReal.ofReal δ := by
  let μZ : ProbabilityMeasure F := ⟨μ'.map Z, inferInstance⟩
  let C : ℕ → Set F := fun n ↦ {x : F | ((n : ℝ) + 1) ≤ ‖x‖}
  have hC_closed (n : ℕ) : IsClosed (C n) := isClosed_le continuous_const continuous_norm
  have hC_anti : Antitone C := fun a b hab x hx ↦ by
    change ((a : ℝ) + 1) ≤ ‖x‖
    have hbx : ((b : ℝ) + 1) ≤ ‖x‖ := hx
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have hC_inter : (⋂ n : ℕ, C n) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_ofPred_eq, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, by linarith⟩
  have htend : Tendsto (fun n : ℕ ↦ (μZ : Measure F) (C n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun n ↦ (hC_closed n).nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (μZ : Measure F) _⟩
  have hδ2 : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (half_pos hδ)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hδ2)).exists
  let M : ℝ := (N : ℝ) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hlimsup :
      (l.limsup fun i ↦ ((⟨(μ i).map (W i), inferInstance⟩ : ProbabilityMeasure F) :
        Measure F) (C N)) ≤ (μZ : Measure F) (C N) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hW.tendsto (hC_closed N)
  have hlt : (l.limsup fun i ↦ ((μ i).map (W i)) (C N)) < ENNReal.ofReal δ :=
    hlimsup.trans_lt (hN.trans ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ)))
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  have hmap : ((μ i).map (W i)) (C N) = μ i {ω | M ≤ ‖W i ω‖} :=
    Measure.map_apply_of_aemeasurable (hW.forall_aemeasurable i) (hC_closed N).measurableSet
  rw [hmap] at hi
  have hsub_M : {ω : Ω i | M < ‖W i ω‖} ⊆ {ω : Ω i | M ≤ ‖W i ω‖} :=
    fun ω (hω : M < ‖W i ω‖) ↦ hω.le
  exact (measure_mono hsub_M).trans hi.le

/-- **Asymptotic norm lower bound from convergence in distribution**: in a real normed space `F`
with measurable open sets, if `W i → Z` in distribution along `l`, then for every `δ > 0` there
exists `c > 0` such that
`μ' {ω' | Z ω' ≠ 0} - ENNReal.ofReal δ ≤ l.liminf (fun i ↦ μ i {ω | c < ‖W i ω‖})`. -/
theorem tendstoInDistribution_norm_pos_liminf
    [NormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {l : Filter ι} {W : (i : ι) → Ω i → F} {Z : Ω' → F}
    (hW : TendstoInDistribution W l Z μ μ') {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, μ' {ω' | Z ω' ≠ 0} - ENNReal.ofReal δ ≤ l.liminf (fun i ↦ μ i {ω | c < ‖W i ω‖}) := by
  by_cases hle : μ' {ω' | Z ω' ≠ 0} ≤ ENNReal.ofReal δ
  · exact ⟨1, zero_lt_one, by simp [tsub_eq_zero_of_le hle]⟩
  · push Not at hle
    let G : ℝ → Set F := fun c ↦ {x : F | c < ‖x‖}
    have hG_open (c : ℝ) : IsOpen (G c) := isOpen_lt continuous_const continuous_norm
    let A : ℕ → Set Ω' := fun n ↦ {ω' : Ω' | (1 : ℝ) / ((n : ℝ) + 1) < ‖Z ω'‖}
    have hA_mono : Monotone A := fun a b hab ω' hω' ↦ by
      change (1 : ℝ) / ((b : ℝ) + 1) < ‖Z ω'‖
      have ha' : (1 : ℝ) / ((a : ℝ) + 1) < ‖Z ω'‖ := hω'
      have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hab
      exact (one_div_le_one_div_of_le (by positivity) hab').trans_lt ha'
    have hA_union : (⋃ n : ℕ, A n) = {ω' : Ω' | Z ω' ≠ 0} := by
      ext ω'; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]
      refine ⟨fun ⟨n, hn⟩ hZ0 ↦ ?_, fun hZ0 ↦ ?_⟩
      · rw [hZ0, norm_zero] at hn; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hZ0)
        exact ⟨n, by simpa only [Nat.cast_add, Nat.cast_one] using hn⟩
    have htend : Tendsto (fun n : ℕ ↦ μ' (A n)) atTop (𝓝 (μ' {ω' | Z ω' ≠ 0})) := by
      rw [← hA_union]; exact tendsto_measure_iUnion_atTop hA_mono
    have hsub_lt : μ' {ω' | Z ω' ≠ 0} - ENNReal.ofReal δ < μ' {ω' | Z ω' ≠ 0} :=
      ENNReal.sub_lt_self (measure_ne_top μ' _) (zero_le.trans_lt hle).ne'
        (ENNReal.ofReal_pos.mpr hδ).ne'
    obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds hsub_lt)).exists
    let c : ℝ := (1 : ℝ) / ((N : ℝ) + 1)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hW.tendsto (hG_open c)
    have hmapZ : (μ'.map Z) (G c) = μ' (A N) :=
      Measure.map_apply_of_aemeasurable hW.aemeasurable_limit (hG_open c).measurableSet
    have hmapW : ∀ i, ((μ i).map (W i)) (G c) = μ i {ω | c < ‖W i ω‖} := fun i ↦
      Measure.map_apply_of_aemeasurable (hW.forall_aemeasurable i) (hG_open c).measurableSet
    simp only [Measure.coe_toProbabilityMeasure, hmapZ, hmapW] at hport
    exact ⟨c, hc_pos, hN.le.trans hport⟩

/-- **Strict positive liminf tail bound from convergence in distribution**: in a real normed space
`F` with measurable open sets, if `W i → Z` in distribution along `l` and `μ' {ω' | Z ω' ≠ 0} ≠ 0`,
then there exists `c > 0` such that `0 < l.liminf (fun i ↦ μ i {ω | c < ‖W i ω‖})`. -/
theorem exists_pos_liminf_measure_norm_gt_of_ne_zero
    [NormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {l : Filter ι} {W : (i : ι) → Ω i → F} {Z : Ω' → F}
    (hW : TendstoInDistribution W l Z μ μ') (hZ : μ' {ω' | Z ω' ≠ 0} ≠ 0) :
    ∃ c > 0, 0 < l.liminf (fun i ↦ μ i {ω | c < ‖W i ω‖}) := by
  have hp_pos : 0 < (μ' {ω' | Z ω' ≠ 0}).toReal := ENNReal.toReal_pos hZ (measure_ne_top μ' _)
  let δ : ℝ := (μ' {ω' | Z ω' ≠ 0}).toReal / 2
  have hδ_pos : 0 < δ := half_pos hp_pos
  obtain ⟨c, hc_pos, hc⟩ := tendstoInDistribution_norm_pos_liminf hW hδ_pos
  have hδ_lt : ENNReal.ofReal δ < μ' {ω' | Z ω' ≠ 0} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ' _)]
    exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr (half_lt_self hp_pos)
  exact ⟨c, hc_pos, (tsub_pos_of_lt hδ_lt).trans_le hc⟩

/-- **Asymptotic non-vanishing (`not o_P(1)`) from convergence in distribution**: in a real normed
space `F` with measurable open sets, if `W i → Z` in distribution along `l` and `Z ω' ≠ 0`
`μ'`-almost surely (`∀ᵐ ω' ∂μ', Z ω' ≠ 0`), then for every `δ > 0` there exists `c > 0` such that
`ENNReal.ofReal (1 - δ) ≤ l.liminf (fun i ↦ μ i {ω | c < ‖W i ω‖})`. -/
theorem tendstoInDistribution_norm_not_vanishing
    [NormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {l : Filter ι} {W : (i : ι) → Ω i → F} {Z : Ω' → F}
    (hW : TendstoInDistribution W l Z μ μ') (hZ : ∀ᵐ ω' ∂μ', Z ω' ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ENNReal.ofReal (1 - δ) ≤ l.liminf (fun i ↦ μ i {ω | c < ‖W i ω‖}) := by
  have hcompl : μ' {ω' | Z ω' ≠ 0}ᶜ = 0 := by
    rw [ae_iff] at hZ
    simpa only [Set.compl_def, Set.mem_ofPred_eq, not_not] using hZ
  have hnull : NullMeasurableSet {ω' : Ω' | Z ω' ≠ 0} μ' :=
    hW.aemeasurable_limit.nullMeasurable isOpen_ne.measurableSet
  have hone : μ' {ω' | Z ω' ≠ 0} = 1 := by
    have huniv : μ' {ω' | Z ω' ≠ 0} + μ' {ω' | Z ω' ≠ 0}ᶜ = μ' Set.univ :=
      measure_add_measure_compl₀ hnull
    rw [hcompl, add_zero, measure_univ] at huniv
    exact huniv
  obtain ⟨c, hc_pos, hc⟩ := tendstoInDistribution_norm_pos_liminf hW hδ
  rw [hone, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hδ.le] at hc
  exact ⟨c, hc_pos, hc⟩

end WeakTightnessAndNonVanishing

/-! ### 3. Multivariate Fréchet Delta Method -/

section MultivariateDeltaMethod

variable {ι E F Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]
  {l : Filter ι} [l.IsCountablyGenerated]
  {a : ι → ℝ} {X : (i : ι) → Ω i → E} {x₀ : E} {Y : Ω' → E}
  {φ : E → F} {D : E →L[ℝ] F}

omit [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] [l.IsCountablyGenerated] in
private lemma tendsto_measure_smul_sub_fderiv_ge
    (ha : Tendsto a l atTop)
    (hdist : TendstoInDistribution (fun i ω ↦ a i • (X i ω - x₀)) l Y μ μ')
    (hφ : HasFDerivAt φ D x₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ μ i
      {ω | ε ≤ ‖a i • (φ (X i ω) - φ x₀) - D (a i • (X i ω - x₀))‖}) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds ENNReal.zero_ne_top]
  intro η hη
  have hη_real_pos : 0 < (min η 1).toReal :=
    ENNReal.toReal_pos (lt_min hη zero_lt_one).ne'
      (lt_of_le_of_lt (min_le_right η 1) ENNReal.one_lt_top).ne
  obtain ⟨M, hM_pos, hev⟩ := tendstoInDistribution_norm_tight hdist (half_pos hη_real_pos)
  have hc_pos : 0 < ε / (2 * M) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hφ.isLittleO.bound hc_pos)
  filter_upwards [hev, ha.eventually (eventually_gt_atTop (M / δ))] with i hi hai
  have hai_pos : 0 < a i := (div_pos hM_pos hδ_pos).trans hai
  have hsub : {ω : Ω i | ε ≤ ‖a i • (φ (X i ω) - φ x₀) - D (a i • (X i ω - x₀))‖} ⊆
      {ω : Ω i | M < ‖a i • (X i ω - x₀)‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hle
    have hnorm_X : ‖X i ω - x₀‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg hai_pos.le] at hle
      exact lt_of_mul_lt_mul_left (hle.trans_lt ((div_lt_iff₀ hδ_pos).mp hai)) hai_pos.le
    have hfderiv := hδ (by rwa [dist_eq_norm] : dist (X i ω) x₀ < δ)
    have hlin : a i • (φ (X i ω) - φ x₀) - D (a i • (X i ω - x₀)) =
        a i • (φ (X i ω) - φ x₀ - D (X i ω - x₀)) := by
      rw [map_smul, ← smul_sub]
    have hbound : ‖a i • (φ (X i ω) - φ x₀) - D (a i • (X i ω - x₀))‖ < ε := by
      rw [hlin, norm_smul, Real.norm_of_nonneg hai_pos.le]
      calc
        a i * ‖φ (X i ω) - φ x₀ - D (X i ω - x₀)‖
            ≤ a i * (ε / (2 * M) * ‖X i ω - x₀‖) :=
          mul_le_mul_of_nonneg_left hfderiv hai_pos.le
        _ = ε / (2 * M) * (a i * ‖X i ω - x₀‖) := by ring
        _ = ε / (2 * M) * ‖a i • (X i ω - x₀)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hai_pos.le]
        _ ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left hle hc_pos.le
        _ = ε / 2 := by field_simp [hM_pos.ne']
        _ < ε := half_lt_self hε
    exact not_le_of_gt hbound hω
  have hle_half : ENNReal.ofReal ((min η 1).toReal / 2) < η := by
    have hlt1 : ENNReal.ofReal ((min η 1).toReal / 2) < ENNReal.ofReal (min η 1).toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hη_real_pos).mpr (half_lt_self hη_real_pos)
    rw [ENNReal.ofReal_toReal (lt_of_le_of_lt (min_le_right η 1) ENNReal.one_lt_top).ne] at hlt1
    exact hlt1.trans_le (min_le_left η 1)
  rw [zero_tsub, zero_add, Set.mem_Icc]
  refine ⟨zero_le, ?_⟩
  exact ((measure_mono hsub).trans hi).trans hle_half.le

/-- **Multivariate Fréchet delta method (`AEMeasurable` composition form)**: variant of
`MeasureTheory.tendstoInDistribution_smul_fderiv_of_hasFDerivAt` assuming directly that
`ω ↦ φ (X i ω)` is `(μ i)`-almost everywhere measurable for each `i`. -/
theorem tendstoInDistribution_smul_fderiv_of_aemeasurable_comp
    (ha : Tendsto a l atTop)
    (hφX : ∀ i, AEMeasurable (fun ω ↦ φ (X i ω)) (μ i))
    (hφ : HasFDerivAt φ D x₀)
    (hdist : TendstoInDistribution (fun i ω ↦ a i • (X i ω - x₀)) l Y μ μ') :
    TendstoInDistribution (fun i ω ↦ a i • (φ (X i ω) - φ x₀)) l (fun ω' ↦ D (Y ω')) μ μ' := by
  have hlin : TendstoInDistribution (fun i ω ↦ D (a i • (X i ω - x₀))) l
      (fun ω' ↦ D (Y ω')) μ μ' :=
    hdist.continuous_comp D.continuous
  have hrem_meas (i : ι) :
      AEMeasurable (fun ω ↦ a i • (φ (X i ω) - φ x₀) - D (a i • (X i ω - x₀))) (μ i) :=
    ((measurable_const_smul (a i)).comp_aemeasurable ((hφX i).sub_const (φ x₀))).sub
      (D.measurable.comp_aemeasurable (hdist.forall_aemeasurable i))
  have hsum_meas (i : ι) :
      AEMeasurable (fun ω ↦ D (a i • (X i ω - x₀)) +
        (a i • (φ (X i ω) - φ x₀) - D (a i • (X i ω - x₀)))) (μ i) :=
    (D.measurable.comp_aemeasurable (hdist.forall_aemeasurable i)).add (hrem_meas i)
  have hadd := tendstoInDistribution_add_of_tendstoInProbability hlin
    (fun ε hε ↦ tendsto_measure_smul_sub_fderiv_ge ha hdist hφ hε) hsum_meas
  simpa only [add_sub_cancel] using hadd

/-- **Multivariate Fréchet delta method**: on real normed Borel spaces `E` and `F` with
`SecondCountableTopology F` along a countably generated filter `l`, if `a i → +∞`,
`a i • (X i - x₀) → Y` in distribution, each `X i` is `(μ i)`-almost everywhere measurable,
`φ : E → F` is Borel measurable, and `HasFDerivAt φ D x₀`, then
`a i • (φ (X i ω) - φ x₀) → D (Y ω')` in distribution along `l`. -/
theorem tendstoInDistribution_smul_fderiv_of_hasFDerivAt
    (ha : Tendsto a l atTop)
    (hX : ∀ i, AEMeasurable (X i) (μ i))
    (hφ_meas : Measurable φ)
    (hφ : HasFDerivAt φ D x₀)
    (hdist : TendstoInDistribution (fun i ω ↦ a i • (X i ω - x₀)) l Y μ μ') :
    TendstoInDistribution (fun i ω ↦ a i • (φ (X i ω) - φ x₀)) l (fun ω' ↦ D (Y ω')) μ μ' :=
  tendstoInDistribution_smul_fderiv_of_aemeasurable_comp ha
    (fun i ↦ hφ_meas.comp_aemeasurable (hX i)) hφ hdist

end MultivariateDeltaMethod

end MeasureTheory

namespace ProbabilityTheory

section GaussianDeltaSpecializations

variable {ι κ Ω' Ω'' : Type*} [Fintype κ] [DecidableEq κ]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [MeasurableSpace Ω''] {μ'' : Measure Ω''} [IsProbabilityMeasure μ'']
  {l : Filter ι} [l.IsCountablyGenerated]

omit [l.IsCountablyGenerated] in
private lemma tendstoInDistribution_congr_target_law
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (i : ι) → Ω i → E} {Z₁ : Ω' → E} {Z₂ : Ω'' → E}
    (hZ₁ : AEMeasurable Z₁ μ') (hZ₂ : AEMeasurable Z₂ μ'') (hmap : μ'.map Z₁ = μ''.map Z₂) :
    TendstoInDistribution X l Z₁ μ μ' ↔ TendstoInDistribution X l Z₂ μ μ'' := by
  have hpm : (μ'.map Z₁).toProbabilityMeasure = (μ''.map Z₂).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj (μ'.map Z₁) (μ''.map Z₂)).mpr hmap
  exact ⟨fun h ↦ ⟨h.forall_aemeasurable, hZ₂, hpm ▸ h.tendsto⟩,
    fun h ↦ ⟨h.forall_aemeasurable, hZ₁, hpm.symm ▸ h.tendsto⟩⟩

/-- **Scalar-gradient Gaussian delta method**: if `a i → +∞`, `a i • (X i - x₀) → Y` in
distribution with `HasLaw Y (multivariateGaussian 0 S) μ'` (`S.PosSemidef`), `φ :
EuclideanSpace ℝ κ → ℝ` is Borel measurable with gradient `grad` at `x₀`
(`HasFDerivAt φ (innerSL ℝ grad) x₀`), and `W` has law
`gaussianReal 0 ⟨grad.ofLp ⬝ᵥ S.mulVec grad.ofLp, hS.dotProduct_mulVec_nonneg grad.ofLp⟩`, then
`a i * (φ (X i ω) - φ x₀) → W` in distribution along `l`. -/
theorem tendstoInDistribution_smul_fderiv_gaussianReal
    {a : ι → ℝ} {X : (i : ι) → Ω i → EuclideanSpace ℝ κ} {x₀ grad : EuclideanSpace ℝ κ}
    {Y : Ω' → EuclideanSpace ℝ κ} {S : Matrix κ κ ℝ} {φ : EuclideanSpace ℝ κ → ℝ} {W : Ω'' → ℝ}
    (hS : S.PosSemidef) (ha : Tendsto a l atTop)
    (hX : ∀ i, AEMeasurable (X i) (μ i))
    (hφ_meas : Measurable φ)
    (hφ : HasFDerivAt φ (innerSL ℝ grad) x₀)
    (hdist : TendstoInDistribution (fun i ω ↦ a i • (X i ω - x₀)) l Y μ μ')
    (hY : HasLaw Y (multivariateGaussian 0 S) μ')
    (hW : HasLaw W
      (gaussianReal 0
        (NNReal.mk (grad.ofLp ⬝ᵥ S.mulVec grad.ofLp) (hS.dotProduct_mulVec_nonneg grad.ofLp)))
      μ'') :
    TendstoInDistribution (fun i ω ↦ a i * (φ (X i ω) - φ x₀)) l W μ μ'' := by
  have hdelta := tendstoInDistribution_smul_fderiv_of_hasFDerivAt ha hX hφ_meas hφ hdist
  have hv : ⟪grad, S.toEuclideanLin grad⟫.toNNReal =
      NNReal.mk (grad.ofLp ⬝ᵥ S.mulVec grad.ofLp) (hS.dotProduct_mulVec_nonneg grad.ofLp) := by
    apply NNReal.coe_injective
    have heq : ⟪grad, S.toEuclideanLin grad⟫ = grad.ofLp ⬝ᵥ S.mulVec grad.ofLp := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, mul_comm]
    rw [heq]
    exact Real.coe_toNNReal _ (hS.dotProduct_mulVec_nonneg grad.ofLp)
  let proj : EuclideanSpace ℝ κ → ℝ := fun z ↦ innerSL ℝ grad z
  have hproj_meas : Measurable proj := (innerSL ℝ grad).measurable
  have hY_proj : HasLaw (fun ω' ↦ innerSL ℝ grad (Y ω'))
      (gaussianReal 0
        (NNReal.mk (grad.ofLp ⬝ᵥ S.mulVec grad.ofLp) (hS.dotProduct_mulVec_nonneg grad.ofLp)))
      μ' := by
    refine ⟨hproj_meas.comp_aemeasurable hY.aemeasurable, ?_⟩
    change μ'.map (proj ∘ Y) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable hY.aemeasurable,
      hY.map_eq]
    change Measure.map (fun x : EuclideanSpace ℝ κ ↦ ⟪grad, x⟫) (multivariateGaussian 0 S) = _
    rw [TauCeti.Probability.map_inner_multivariateGaussian 0 grad hS, inner_zero_right, hv]
  exact (tendstoInDistribution_congr_target_law hY_proj.aemeasurable hW.aemeasurable
    (hY_proj.map_eq.trans hW.map_eq.symm)).mp hdelta

/-- **Vector-Jacobian Gaussian delta method**: if `a i → +∞`, `a i • (X i - x₀) → Y` in
distribution with `HasLaw Y (multivariateGaussian 0 S) μ'` (`S.PosSemidef`), `φ :
EuclideanSpace ℝ κ → EuclideanSpace ℝ ν` is Borel measurable with Jacobian matrix `D : Matrix ν κ ℝ`
at `x₀` (`HasFDerivAt φ (LinearMap.toContinuousLinearMap D.toEuclideanLin) x₀`), and `W` has law
`multivariateGaussian 0 (D * S * D.transpose)`, then `a i • (φ (X i ω) - φ x₀) → W` in
distribution along `l`. -/
theorem tendstoInDistribution_smul_fderiv_multivariateGaussian
    {ν : Type*} [Fintype ν] [DecidableEq ν]
    {a : ι → ℝ} {X : (i : ι) → Ω i → EuclideanSpace ℝ κ} {x₀ : EuclideanSpace ℝ κ}
    {Y : Ω' → EuclideanSpace ℝ κ} {S : Matrix κ κ ℝ}
    {φ : EuclideanSpace ℝ κ → EuclideanSpace ℝ ν} {D : Matrix ν κ ℝ}
    {W : Ω'' → EuclideanSpace ℝ ν}
    (hS : S.PosSemidef) (ha : Tendsto a l atTop)
    (hX : ∀ i, AEMeasurable (X i) (μ i))
    (hφ_meas : Measurable φ)
    (hφ : HasFDerivAt φ (LinearMap.toContinuousLinearMap D.toEuclideanLin) x₀)
    (hdist : TendstoInDistribution (fun i ω ↦ a i • (X i ω - x₀)) l Y μ μ')
    (hY : HasLaw Y (multivariateGaussian 0 S) μ')
    (hW : HasLaw W (multivariateGaussian 0 (D * S * D.transpose)) μ'') :
    TendstoInDistribution (fun i ω ↦ a i • (φ (X i ω) - φ x₀)) l W μ μ'' := by
  let L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ν :=
    LinearMap.toContinuousLinearMap D.toEuclideanLin
  have hdelta := tendstoInDistribution_smul_fderiv_of_hasFDerivAt ha hX hφ_meas hφ hdist
  have hLY_map : μ'.map (fun ω' ↦ L (Y ω')) = multivariateGaussian 0 (D * S * D.transpose) := by
    have hcomp : (fun ω' ↦ L (Y ω')) = (fun x ↦ D.toEuclideanLin x + 0) ∘ Y := by
      ext ω'; simp [L]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      (by fun_prop : Measurable (fun x ↦ D.toEuclideanLin x + 0)).aemeasurable hY.aemeasurable,
      hY.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hS D 0, map_zero, add_zero]
  exact (tendstoInDistribution_congr_target_law (L.measurable.comp_aemeasurable hY.aemeasurable)
    hW.aemeasurable (hLY_map.trans hW.map_eq.symm)).mp hdelta

end GaussianDeltaSpecializations

end ProbabilityTheory
