module

public import PaperLib.Probability.Independence.HoffmannJorgensen

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Lévy and Hoffmann–Jørgensen $L^q$ Moment Inequalities

Higher-moment ($L^q$) extensions of Lévy's and Hoffmann–Jørgensen's maximal inequalities for finite
sums of mutually independent random vectors, building on `ProbabilityTheory.maxPartialNorm`,
`ProbabilityTheory.maxSingleNorm`, and the tail bounds of
`PaperLib.Probability.Independence.HoffmannJorgensen`.

## Main declarations

- `ProbabilityTheory.memLp_maxSingleNorm`, `ProbabilityTheory.memLp_maxPartialNorm`: $\mathcal{L}^p$
  membership of `maxSingleNorm` and `maxPartialNorm` for every $p \in [0, \infty]$.
- `ProbabilityTheory.integral_rpow_maxPartialNorm_le_two_mul`,
  `ProbabilityTheory.integral_maxPartialNorm_le_two_mul`: Lévy's $L^q$ ($q > 0$) and $L^1$ maximal
  inequalities for independent symmetric random vectors in second-countable Borel real seminormed
  spaces.
- `ProbabilityTheory.rpow_integral_le_of_tail`: abstract layer-cake $L^q$ ($q \ge 1$) self-bounding
  estimate from a quadratic Hoffmann–Jørgensen tail recursion.
- `ProbabilityTheory.rpow_integral_maxPartialNorm_le`,
  `ProbabilityTheory.rpow_integral_maxPartialNorm_le_of_le_two`: general non-symmetric
  Hoffmann–Jørgensen $L^q$ ($q \ge 1$) and $1 \le q \le 2$ moment inequalities in second-countable
  Borel seminormed additive commutative groups.
- `ProbabilityTheory.rpow_integral_maxPartialNorm_le_of_symm`,
  `ProbabilityTheory.rpow_integral_maxPartialNorm_le_of_symm_le_two`: sharpened symmetric
  Hoffmann–Jørgensen $L^q$ ($q \ge 1$) and $1 \le q \le 2$ moment inequalities in real seminormed
  spaces.
- `ProbabilityTheory.exists_rademacher_hoffmannJorgensen_moment_witness`: `[Nontrivial]` two-step
  Rademacher witness exercising both Lévy's $L^1$ and Hoffmann–Jørgensen's $L^2$ moment bounds.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

section MemLp

/-- If each coordinate $X_i$ is a.e.-measurable and lies in $\mathcal{L}^p(\mu)$, then
`maxSingleNorm X` lies in $\mathcal{L}^p(\mu)$. -/
theorem memLp_maxSingleNorm {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {p : ℝ≥0∞} {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hLp : ∀ i, MemLp (X i) p μ) :
    MemLp (maxSingleNorm X) p μ := by
  have hnorm : ∀ i : Fin n, MemLp (fun ω ↦ ‖X i ω‖) p μ := fun i ↦
    (hLp i).of_le_eNorm (continuous_norm.measurable.comp_aemeasurable (hX i)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simp [eNorm_eq_nnNorm])
  have hsum : ∀ s : Finset (Fin n), MemLp (fun ω ↦ ∑ i ∈ s, ‖X i ω‖) p μ := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hnorm a).add ih
  refine (hsum Finset.univ).mono' (aemeasurable_maxSingleNorm hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (maxSingleNorm_nonneg X ω), maxSingleNorm_le_iff]
  exact ⟨Finset.sum_nonneg fun i _ ↦ norm_nonneg (X i ω),
    fun i ↦ Finset.single_le_sum (fun j _ ↦ norm_nonneg (X j ω)) (Finset.mem_univ i)⟩

/-- If each coordinate $X_i$ is a.e.-measurable into a second-countable Borel seminormed additive
commutative group and lies in $\mathcal{L}^p(\mu)$, then `maxPartialNorm X` lies in
$\mathcal{L}^p(\mu)$. -/
theorem memLp_maxPartialNorm {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hLp : ∀ i, MemLp (X i) p μ) :
    MemLp (maxPartialNorm X) p μ :=
  ((memLp_maxSingleNorm hX hLp).const_mul (n : ℝ)).mono'
    (aemeasurable_maxPartialNorm hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (maxPartialNorm_nonneg X ω)]
      exact maxPartialNorm_le_mul_maxSingleNorm X ω)

end MemLp

section LayercakeHelpers

private lemma integrable_rpow_of_memLp_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {q : ℝ} (hq : 0 < q) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_Lp : MemLp f (ENNReal.ofReal q) μ) :
    Integrable (fun ω ↦ (f ω) ^ q) μ := by
  have h := hf_Lp.integrable_norm_rpow (by simp [hq]) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq.le] at h
  exact h.congr (Eventually.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hf_nn ω)])

private lemma integrableOn_measureReal_gt_Ioi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (hf_nn : 0 ≤ᵐ[μ] f) :
    IntegrableOn (fun u : ℝ ↦ μ.real {ω : Ω | u < f ω}) (Ioi (0 : ℝ)) volume := by
  have hanti : Antitone (fun u : ℝ ↦ μ.real {ω : Ω | u < f ω}) :=
    fun _ _ hab ↦ measureReal_mono fun _ hω ↦ lt_of_le_of_lt hab hω
  refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    rw [Real.eNorm_eq_ofReal measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)],
    ← lintegral_eq_lintegral_meas_lt μ hf_nn hf.aemeasurable]
  exact hf.lintegral_lt_top

private lemma integral_rpow_eq_layercake {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {q : ℝ} (hq : 0 < q) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable (fun ω ↦ (f ω) ^ q) μ) :
    ∫ ω, (f ω) ^ q ∂μ = ∫ t in Ioi (0 : ℝ), (q * t ^ (q - 1)) * μ.real {ω | t < f ω} := by
  have hf_nn' : 0 ≤ᵐ[μ] fun ω ↦ (f ω) ^ q :=
    Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hf_nn ω) q
  rw [hf_int.integral_eq_integral_meas_lt hf_nn',
    (integral_comp_rpow_Ioi_of_pos (g := fun y ↦ μ.real {ω | y < (f ω) ^ q}) hq).symm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have heq : {ω | t ^ q < (f ω) ^ q} = {ω | t < f ω} := by
    ext ω; exact Real.rpow_lt_rpow_iff (le_of_lt ht) (hf_nn ω) hq
  rw [smul_eq_mul, heq]

private lemma integrableOn_rpow_mul_measureReal_gt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {q : ℝ} (hq : 0 < q) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable (fun ω ↦ (f ω) ^ q) μ) :
    IntegrableOn (fun t : ℝ ↦ (q * t ^ (q - 1)) * μ.real {ω | t < f ω}) (Ioi 0) volume := by
  have hf_nn' : 0 ≤ᵐ[μ] fun ω ↦ (f ω) ^ q :=
    Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hf_nn ω) q
  have h_comp := (integrableOn_Ioi_comp_rpow_iff
    (fun y : ℝ ↦ μ.real {ω | y < (f ω) ^ q}) hq.ne').mpr
      (integrableOn_measureReal_gt_Ioi hf_int hf_nn')
  refine h_comp.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have heq : {ω | t ^ q < (f ω) ^ q} = {ω | t < f ω} := by
    ext ω; exact Real.rpow_lt_rpow_iff (le_of_lt ht) (hf_nn ω) hq
  simp only [abs_of_pos hq, smul_eq_mul, heq]

private lemma layercake_rescale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {q a : ℝ} (hq : 0 < q) (ha : 0 < a) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable (fun ω ↦ (f ω) ^ q) μ) :
    (∫ ω, (f ω) ^ q ∂μ = a ^ q * ∫ t in Ioi (0 : ℝ),
        (q * t ^ (q - 1)) * μ.real {ω | a * t < f ω}) ∧
      IntegrableOn (fun t : ℝ ↦ (q * t ^ (q - 1)) * μ.real {ω | a * t < f ω})
        (Ioi 0) volume := by
  let g : ℝ → ℝ := fun u ↦ (q * u ^ (q - 1)) * μ.real {ω | u < f ω}
  have h_lc := integral_rpow_eq_layercake hq hf_nn hf_int
  have h_int := integrableOn_rpow_mul_measureReal_gt hq hf_nn hf_int
  have haq : a * a ^ (q - 1) = a ^ q := by
    rw [← Real.rpow_one_add' ha.le (by linarith)]; congr 1; ring
  constructor
  · have hsub := integral_comp_mul_left_Ioi' g 0 ha
    rw [mul_zero, smul_eq_mul] at hsub
    calc ∫ ω, (f ω) ^ q ∂μ = ∫ u in Ioi (0 : ℝ), g u := h_lc
      _ = a * ∫ t in Ioi (0 : ℝ), g (a * t) := hsub.symm
      _ = ∫ t in Ioi (0 : ℝ), a * g (a * t) := (integral_const_mul a _).symm
      _ = ∫ t in Ioi (0 : ℝ), a ^ q * ((q * t ^ (q - 1)) * μ.real {ω | a * t < f ω}) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          simp only [g]; rw [Real.mul_rpow ha.le (le_of_lt ht)]
          calc a * (q * (a ^ (q - 1) * t ^ (q - 1)) * μ.real {ω | a * t < f ω})
              = (a * a ^ (q - 1)) * ((q * t ^ (q - 1)) * μ.real {ω | a * t < f ω}) := by ring
            _ = a ^ q * ((q * t ^ (q - 1)) * μ.real {ω | a * t < f ω}) := by rw [haq]
      _ = a ^ q * ∫ t in Ioi (0 : ℝ), (q * t ^ (q - 1)) * μ.real {ω | a * t < f ω} :=
          integral_const_mul _ _
  · have hcomp : IntegrableOn (fun t : ℝ ↦ (a ^ (q - 1))⁻¹ * g (a * t)) (Ioi 0) volume :=
      ((integrableOn_Ioi_comp_mul_left_iff g 0 ha).mpr
        (by simpa [mul_zero] using h_int)).const_mul _
    refine hcomp.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have hane : a ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    simp only [g]; rw [Real.mul_rpow ha.le (le_of_lt ht)]; field_simp [hane]

private lemma rpow_inv_add_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ (1 / q) ≤ a ^ (1 / q) + b ^ (1 / q) := by
  exact_mod_cast NNReal.rpow_add_le_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ (by positivity)
    (div_le_one_of_le₀ hq (by linarith))

end LayercakeHelpers

section LevyMoments

/-- **Lévy's $L^q$ Maximal Inequality** ($q > 0$) for mutually independent symmetric random vectors
in a second-countable Borel real seminormed space:
$\int (\max_{k \le n} \|\sum_{i < k} X_i\|)^q\,\mathrm{d}\mu \le
2 \int \|\sum_{i < n} X_i\|^q\,\mathrm{d}\mu$. -/
theorem integral_rpow_maxPartialNorm_le_two_mul {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E} {q : ℝ} (hq : 0 < q)
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hsymm : ∀ i, μ.map (X i) = μ.map (-X i))
    (hLq : ∀ i, MemLp (X i) (ENNReal.ofReal q) μ) :
    ∫ ω, (maxPartialNorm X ω) ^ q ∂μ ≤ 2 * ∫ ω, ‖∑ i : Fin n, X i ω‖ ^ q ∂μ := by
  have := hind.isProbabilityMeasure
  have hM_Lp : MemLp (maxPartialNorm X) (ENNReal.ofReal q) μ := memLp_maxPartialNorm hX hLq
  have hM_int : Integrable (fun ω ↦ (maxPartialNorm X ω) ^ q) μ :=
    integrable_rpow_of_memLp_nonneg hq (maxPartialNorm_nonneg X) hM_Lp
  have hS_meas : AEMeasurable (fun ω ↦ ‖∑ i : Fin n, X i ω‖) μ :=
    (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).measurable
      |>.comp_aemeasurable (AEMeasurable.of_eval hX)
  have hS_Lp : MemLp (fun ω ↦ ‖∑ i : Fin n, X i ω‖) (ENNReal.ofReal q) μ :=
    hM_Lp.mono' hS_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sum_le_maxPartialNorm X ω)
  have hS_int : Integrable (fun ω ↦ ‖∑ i : Fin n, X i ω‖ ^ q) μ :=
    integrable_rpow_of_memLp_nonneg hq (fun _ ↦ norm_nonneg _) hS_Lp
  rw [integral_rpow_eq_layercake hq (maxPartialNorm_nonneg X) hM_int,
    integral_rpow_eq_layercake hq (fun _ ↦ norm_nonneg _) hS_int, ← integral_const_mul]
  refine setIntegral_mono_on
    (integrableOn_rpow_mul_measureReal_gt hq (maxPartialNorm_nonneg X) hM_int)
    ((integrableOn_rpow_mul_measureReal_gt hq (fun _ ↦ norm_nonneg _) hS_int).const_mul 2)
    measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := ht
  have hlevy := measureReal_maxPartialNorm_gt_le_two_mul hX hind hsymm t
  have hmul := mul_le_mul_of_nonneg_left hlevy (by positivity : 0 ≤ q * t ^ (q - 1))
  linarith

/-- **Lévy's $L^1$ Maximal Inequality** for mutually independent symmetric integrable random vectors
in a second-countable Borel real seminormed space:
$\int \max_{k \le n} \|\sum_{i < k} X_i\|\,\mathrm{d}\mu \le
2 \int \|\sum_{i < n} X_i\|\,\mathrm{d}\mu$. -/
theorem integral_maxPartialNorm_le_two_mul {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hsymm : ∀ i, μ.map (X i) = μ.map (-X i))
    (hInt : ∀ i, Integrable (X i) μ) :
    ∫ ω, maxPartialNorm X ω ∂μ ≤ 2 * ∫ ω, ‖∑ i : Fin n, X i ω‖ ∂μ := by
  have hL1 : ∀ i, MemLp (X i) (ENNReal.ofReal 1) μ := fun i ↦ by
    rw [ENNReal.ofReal_one]; exact memLp_one_iff_integrable.mpr (hInt i)
  simpa only [Real.rpow_one] using
    integral_rpow_maxPartialNorm_le_two_mul one_pos hX hind hsymm hL1

end LevyMoments

section HoffmannJorgensenMoments

private lemma self_bounding_rpow_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N : Ω → ℝ} {q a K : ℝ}
    (hq : 1 ≤ q) (ha : 0 < a) (hK : 0 < K)
    (hM_nn : ∀ ω, 0 ≤ M ω) (hN_nn : ∀ ω, 0 ≤ N ω)
    (hM_int_1 : Integrable M μ) (hM_int_q : Integrable (fun ω ↦ (M ω) ^ q) μ)
    (hN_int_q : Integrable (fun ω ↦ (N ω) ^ q) μ)
    (hEM_pos : 0 < ∫ ω, M ω ∂μ)
    (htail : ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | a * t < M ω} ≤ μ.real {ω | t < N ω} + K * (μ.real {ω | t < M ω}) ^ 2) :
    let t₀ : ℝ := 2 * K * a ^ q * ∫ ω, M ω ∂μ
    ∫ ω, (M ω) ^ q ∂μ ≤ 2 * ((a * t₀) ^ q + a ^ q * ∫ ω, (N ω) ^ q ∂μ) := by
  intro t₀
  have hq_pos : 0 < q := by linarith
  let c : ℝ := 1 / (2 * a ^ q)
  have ht₀_pos : 0 < t₀ := by positivity
  have h_markov : ∀ t : ℝ, t₀ ≤ t → K * μ.real {ω | t < M ω} ≤ c := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
    have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hM_nn) hM_int_1 t
    have h_t0 : t₀ * μ.real {ω | t < M ω} ≤ ∫ ω, M ω ∂μ :=
      (mul_le_mul_of_nonneg_right ht measureReal_nonneg).trans
        ((mul_le_mul_of_nonneg_left (measureReal_mono fun _ h ↦ le_of_lt (show t < M _ from h))
          ht_pos.le).trans hmk)
    have h_mul : (K * μ.real {ω | t < M ω}) * (2 * a ^ q) * ∫ ω, M ω ∂μ ≤ 1 * ∫ ω, M ω ∂μ := by
      calc (K * μ.real {ω | t < M ω}) * (2 * a ^ q) * ∫ ω, M ω ∂μ
          = t₀ * μ.real {ω | t < M ω} := by simp only [t₀]; ring
        _ ≤ 1 * ∫ ω, M ω ∂μ := by linarith
    exact (le_div_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right h_mul hEM_pos)
  obtain ⟨h_rescale, h_int_aM⟩ := layercake_rescale hq_pos ha hM_nn hM_int_q
  have h_int_M := integrableOn_rpow_mul_measureReal_gt hq_pos hM_nn hM_int_q
  have h_int_N := integrableOn_rpow_mul_measureReal_gt hq_pos hN_nn hN_int_q
  have h_low : (∫ t in Ioc (0 : ℝ) t₀, (q * t ^ (q - 1)) * μ.real {ω | a * t < M ω}) ≤ t₀ ^ q := by
    have h_int_pow : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1)) (Ioc 0 t₀) volume :=
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)) :
        ContinuousOn _ (Icc 0 t₀)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc (∫ t in Ioc (0 : ℝ) t₀, (q * t ^ (q - 1)) * μ.real {ω | a * t < M ω})
        ≤ ∫ t in Ioc (0 : ℝ) t₀, q * t ^ (q - 1) :=
          setIntegral_mono_on (h_int_aM.mono_set Ioc_subset_Ioi_self) h_int_pow measurableSet_Ioc
            fun t ht ↦ by
              have hqpow_nn : 0 ≤ q * t ^ (q - 1) := by have := ht.1.le; positivity
              simpa only [mul_one] using mul_le_mul_of_nonneg_left measureReal_le_one hqpow_nn
      _ = t₀ ^ q := by
          rw [← intervalIntegral.integral_of_le ht₀_pos.le, intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith)), show q - 1 + 1 = q by ring,
            Real.zero_rpow hq_pos.ne', sub_zero]
          field_simp [hq_pos.ne']
  have h_high : (∫ t in Ioi t₀, (q * t ^ (q - 1)) * μ.real {ω | a * t < M ω}) ≤
      (∫ ω, (N ω) ^ q ∂μ) + c * (∫ ω, (M ω) ^ q ∂μ) := by
    have hN_sub := h_int_N.mono_set (Ioi_subset_Ioi ht₀_pos.le)
    have hM_sub := (h_int_M.mono_set (Ioi_subset_Ioi ht₀_pos.le)).const_mul c
    have h_pt : ∀ t ∈ Ioi t₀, (q * t ^ (q - 1)) * μ.real {ω | a * t < M ω} ≤
        (q * t ^ (q - 1)) * μ.real {ω | t < N ω} +
          c * ((q * t ^ (q - 1)) * μ.real {ω | t < M ω}) := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos (le_of_lt ht)
      have h_sq : K * (μ.real {ω | t < M ω}) ^ 2 ≤ c * μ.real {ω | t < M ω} := by
        rw [show K * (μ.real {ω | t < M ω}) ^ 2 =
          (K * μ.real {ω | t < M ω}) * μ.real {ω | t < M ω} by ring]
        exact mul_le_mul_of_nonneg_right (h_markov t (le_of_lt ht)) measureReal_nonneg
      have h_mul := mul_le_mul_of_nonneg_left ((htail t ht_pos.le).trans (add_le_add_right h_sq _))
        (by positivity : 0 ≤ q * t ^ (q - 1))
      linarith
    have hnn_int : ∀ g : Ω → ℝ, 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ (q * t ^ (q - 1)) * μ.real {ω | t < g ω} := fun g ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      exact mul_nonneg (by positivity) measureReal_nonneg
    calc (∫ t in Ioi t₀, (q * t ^ (q - 1)) * μ.real {ω | a * t < M ω})
        ≤ (∫ t in Ioi t₀, (q * t ^ (q - 1)) * μ.real {ω | t < N ω}) +
            c * (∫ t in Ioi t₀, (q * t ^ (q - 1)) * μ.real {ω | t < M ω}) := by
          rw [← integral_const_mul, ← integral_add hN_sub hM_sub]
          exact setIntegral_mono_on (h_int_aM.mono_set (Ioi_subset_Ioi ht₀_pos.le))
            (hN_sub.add hM_sub) measurableSet_Ioi h_pt
      _ ≤ (∫ ω, (N ω) ^ q ∂μ) + c * (∫ ω, (M ω) ^ q ∂μ) := by
          rw [integral_rpow_eq_layercake hq_pos hN_nn hN_int_q,
            integral_rpow_eq_layercake hq_pos hM_nn hM_int_q]
          exact add_le_add
            (setIntegral_mono_set h_int_N (hnn_int N)
              (EventuallySubset.of_subset (Ioi_subset_Ioi ht₀_pos.le)))
            (mul_le_mul_of_nonneg_left
              (setIntegral_mono_set h_int_M (hnn_int M)
                (EventuallySubset.of_subset (Ioi_subset_Ioi ht₀_pos.le)))
              (by positivity))
  have hapos : 0 < a ^ q := by positivity
  have h_split : (∫ t in Ioi (0 : ℝ), (q * t ^ (q - 1)) * μ.real {ω | a * t < M ω}) =
      (∫ t in Ioc (0 : ℝ) t₀, (q * t ^ (q - 1)) * μ.real {ω | a * t < M ω}) +
        (∫ t in Ioi t₀, (q * t ^ (q - 1)) * μ.real {ω | a * t < M ω}) := by
    rw [(Ioc_union_Ioi_eq_Ioi ht₀_pos.le).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (h_int_aM.mono_set Ioc_subset_Ioi_self)
        (h_int_aM.mono_set (Ioi_subset_Ioi ht₀_pos.le))]
  have h1 : ∫ ω, (M ω) ^ q ∂μ ≤
      a ^ q * (t₀ ^ q + ((∫ ω, (N ω) ^ q ∂μ) + c * (∫ ω, (M ω) ^ q ∂μ))) := by
    calc ∫ ω, (M ω) ^ q ∂μ = a ^ q * _ := h_rescale
      _ = a ^ q * (_ + _) := by rw [h_split]
      _ ≤ a ^ q * (t₀ ^ q + ((∫ ω, (N ω) ^ q ∂μ) + c * (∫ ω, (M ω) ^ q ∂μ))) :=
          mul_le_mul_of_nonneg_left (add_le_add h_low h_high) hapos.le
  have h2 : a ^ q * (c * (∫ ω, (M ω) ^ q ∂μ)) = (1 / 2) * (∫ ω, (M ω) ^ q ∂μ) := by
    simp only [c]; field_simp [hapos.ne']
  have hat : a ^ q * t₀ ^ q = (a * t₀) ^ q := (Real.mul_rpow ha.le ht₀_pos.le).symm
  linarith

/-- Abstract layer-cake $L^q$ ($q \ge 1$) self-bounding inequality from a Hoffmann–Jørgensen
quadratic tail recursion $\mu_{\mathbb{R}}(\{a t < M\}) \le \mu_{\mathbb{R}}(\{t < N\}) +
K\,\mu_{\mathbb{R}}(\{t < M\})^2$ ($t \ge 0$). -/
theorem rpow_integral_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N : Ω → ℝ} {q a K : ℝ}
    (hq : 1 ≤ q) (ha : 0 < a) (hK : 0 < K)
    (hM_nn : ∀ ω, 0 ≤ M ω) (hN_nn : ∀ ω, 0 ≤ N ω)
    (hM_Lp : MemLp M (ENNReal.ofReal q) μ) (hN_Lp : MemLp N (ENNReal.ofReal q) μ)
    (htail : ∀ t : ℝ, 0 ≤ t →
      μ.real {ω | a * t < M ω} ≤ μ.real {ω | t < N ω} + K * (μ.real {ω | t < M ω}) ^ 2) :
    (∫ ω, (M ω) ^ q ∂μ) ^ (1 / q) ≤
      4 * K * a * a ^ q * ∫ ω, M ω ∂μ + 2 * a * (∫ ω, (N ω) ^ q ∂μ) ^ (1 / q) := by
  have hq_pos : 0 < q := by linarith
  have hM_int_q : Integrable (fun ω ↦ (M ω) ^ q) μ :=
    integrable_rpow_of_memLp_nonneg hq_pos hM_nn hM_Lp
  have hN_int_q : Integrable (fun ω ↦ (N ω) ^ q) μ :=
    integrable_rpow_of_memLp_nonneg hq_pos hN_nn hN_Lp
  have hM_int_1 : Integrable M μ := memLp_one_iff_integrable.mp (hM_Lp.mono_exponent
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq))
  let I_M : ℝ := ∫ ω, (M ω) ^ q ∂μ
  let I_N : ℝ := ∫ ω, (N ω) ^ q ∂μ
  let E_M : ℝ := ∫ ω, M ω ∂μ
  have hIM_nn : 0 ≤ I_M := integral_nonneg fun ω ↦ Real.rpow_nonneg (hM_nn ω) q
  have hIN_nn : 0 ≤ I_N := integral_nonneg fun ω ↦ Real.rpow_nonneg (hN_nn ω) q
  have hEM_nn : 0 ≤ E_M := integral_nonneg hM_nn
  by_cases hEM0 : E_M = 0
  · have hM_ae0 : M =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hM_nn) hM_int_1).mp hEM0
    have hIM0 : I_M = 0 := by
      have h_ae : (fun ω ↦ (M ω) ^ q) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hM_ae0] with ω hω; simp [hω, Real.zero_rpow hq_pos.ne']
      rw [show I_M = ∫ ω, (M ω) ^ q ∂μ from rfl, integral_congr_ae h_ae, integral_zero]
    change I_M ^ (1 / q) ≤ 4 * K * a * a ^ q * E_M + 2 * a * I_N ^ (1 / q)
    rw [hIM0, Real.zero_rpow (one_div_pos.mpr hq_pos).ne']; positivity
  have hEM_pos : 0 < E_M := lt_of_le_of_ne hEM_nn (Ne.symm hEM0)
  let t₀ : ℝ := 2 * K * a ^ q * E_M
  have ht₀_pos : 0 < t₀ := by positivity
  have h_self : I_M ≤ 2 * ((a * t₀) ^ q + a ^ q * I_N) :=
    self_bounding_rpow_integral hq ha hK hM_nn hN_nn hM_int_1 hM_int_q hN_int_q hEM_pos htail
  change I_M ^ (1 / q) ≤ 4 * K * a * a ^ q * E_M + 2 * a * I_N ^ (1 / q)
  have h2_rpow : (2 : ℝ) ^ (1 / q) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ hq hq_pos.le)).trans_eq
      (Real.rpow_one 2)
  have h_pow_inv : ∀ x : ℝ, 0 ≤ x → (x ^ q) ^ (1 / q) = x := fun x hx ↦ by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  calc I_M ^ (1 / q)
      ≤ (2 * ((a * t₀) ^ q + a ^ q * I_N)) ^ (1 / q) :=
        Real.rpow_le_rpow hIM_nn h_self (by positivity)
    _ = (2 : ℝ) ^ (1 / q) * ((a * t₀) ^ q + a ^ q * I_N) ^ (1 / q) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 * ((a * t₀) ^ q + a ^ q * I_N) ^ (1 / q) :=
        mul_le_mul_of_nonneg_right h2_rpow (by positivity)
    _ ≤ 2 * (((a * t₀) ^ q) ^ (1 / q) + (a ^ q * I_N) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left (rpow_inv_add_le (by positivity) (by positivity) hq) (by norm_num)
    _ = 2 * (a * t₀ + a * I_N ^ (1 / q)) := by
        rw [h_pow_inv (a * t₀) (by positivity), Real.mul_rpow (by positivity) hIN_nn,
          h_pow_inv a ha.le]
    _ = 4 * K * a * a ^ q * E_M + 2 * a * I_N ^ (1 / q) := by simp only [t₀]; ring

/-- **Hoffmann–Jørgensen $L^q$ Moment Inequality** (general non-symmetric form): for mutually
independent a.e.-measurable $\mathcal{L}^q$ ($q \ge 1$) random vectors $X_0, \dots, X_{n - 1}$ in a
second-countable Borel seminormed additive commutative group,
$(\int M_n^q\,\mathrm{d}\mu)^{1/q} \le 16 \cdot 4^q \int M_n\,\mathrm{d}\mu +
8 (\int N_n^q\,\mathrm{d}\mu)^{1/q}$. -/
theorem rpow_integral_maxPartialNorm_le {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E} {q : ℝ} (hq : 1 ≤ q)
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hLq : ∀ i, MemLp (X i) (ENNReal.ofReal q) μ) :
    (∫ ω, (maxPartialNorm X ω) ^ q ∂μ) ^ (1 / q) ≤
      16 * (4 : ℝ) ^ q * ∫ ω, maxPartialNorm X ω ∂μ +
        8 * (∫ ω, (maxSingleNorm X ω) ^ q ∂μ) ^ (1 / q) := by
  have := hind.isProbabilityMeasure
  have h := rpow_integral_le_of_tail hq (a := 4) (K := 1) (by norm_num) one_pos
    (maxPartialNorm_nonneg X) (maxSingleNorm_nonneg X)
    (memLp_maxPartialNorm hX hLq) (memLp_maxSingleNorm hX hLq)
    fun t _ ↦ by
      simpa only [show (4 : ℝ) * t = 3 * t + t by ring, one_mul] using
        measureReal_maxPartialNorm_gt_three_mul_add_le hX hind t t
  linarith

/-- Specialized general (non-symmetric) **Hoffmann–Jørgensen $L^q$ Moment Inequality** for
$1 \le q \le 2$:
$(\int M_n^q\,\mathrm{d}\mu)^{1/q} \le 256\bigl(\int M_n\,\mathrm{d}\mu +
(\int N_n^q\,\mathrm{d}\mu)^{1/q}\bigr)$. -/
theorem rpow_integral_maxPartialNorm_le_of_le_two {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E} {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hLq : ∀ i, MemLp (X i) (ENNReal.ofReal q) μ) :
    (∫ ω, (maxPartialNorm X ω) ^ q ∂μ) ^ (1 / q) ≤
      256 * (∫ ω, maxPartialNorm X ω ∂μ + (∫ ω, (maxSingleNorm X ω) ^ q ∂μ) ^ (1 / q)) := by
  have h := rpow_integral_maxPartialNorm_le hq1 hX hind hLq
  have h4q : (4 : ℝ) ^ q ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq2).trans_eq (by norm_num)
  have hEM_nn : 0 ≤ ∫ ω, maxPartialNorm X ω ∂μ := integral_nonneg (maxPartialNorm_nonneg X)
  have hIN_nn : 0 ≤ (∫ ω, (maxSingleNorm X ω) ^ q ∂μ) ^ (1 / q) :=
    Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (maxSingleNorm_nonneg X ω) q) _
  nlinarith

/-- **Hoffmann–Jørgensen $L^q$ Moment Inequality** (sharper symmetric form): for mutually
independent symmetric a.e.-measurable $\mathcal{L}^q$ ($q \ge 1$) random vectors in a
second-countable Borel real seminormed space,
$(\int M_n^q\,\mathrm{d}\mu)^{1/q} \le 24 \cdot 3^q \int M_n\,\mathrm{d}\mu +
6 (\int N_n^q\,\mathrm{d}\mu)^{1/q}$. -/
theorem rpow_integral_maxPartialNorm_le_of_symm {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E} {q : ℝ} (hq : 1 ≤ q)
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hsymm : ∀ i, μ.map (X i) = μ.map (-X i))
    (hLq : ∀ i, MemLp (X i) (ENNReal.ofReal q) μ) :
    (∫ ω, (maxPartialNorm X ω) ^ q ∂μ) ^ (1 / q) ≤
      24 * (3 : ℝ) ^ q * ∫ ω, maxPartialNorm X ω ∂μ +
        6 * (∫ ω, (maxSingleNorm X ω) ^ q ∂μ) ^ (1 / q) := by
  have := hind.isProbabilityMeasure
  have h := rpow_integral_le_of_tail hq (a := 3) (K := 2) (by norm_num) (by norm_num)
    (maxPartialNorm_nonneg X) (maxSingleNorm_nonneg X)
    (memLp_maxPartialNorm hX hLq) (memLp_maxSingleNorm hX hLq)
    fun t _ ↦ by
      simpa only [show (3 : ℝ) * t = 2 * t + t by ring] using
        measureReal_maxPartialNorm_gt_two_mul_add_le_of_symm hX hind hsymm t t
  linarith

/-- Specialized symmetric **Hoffmann–Jørgensen $L^q$ Moment Inequality** for $1 \le q \le 2$:
$(\int M_n^q\,\mathrm{d}\mu)^{1/q} \le 216\bigl(\int M_n\,\mathrm{d}\mu +
(\int N_n^q\,\mathrm{d}\mu)^{1/q}\bigr)$. -/
theorem rpow_integral_maxPartialNorm_le_of_symm_le_two {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E} {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hsymm : ∀ i, μ.map (X i) = μ.map (-X i))
    (hLq : ∀ i, MemLp (X i) (ENNReal.ofReal q) μ) :
    (∫ ω, (maxPartialNorm X ω) ^ q ∂μ) ^ (1 / q) ≤
      216 * (∫ ω, maxPartialNorm X ω ∂μ + (∫ ω, (maxSingleNorm X ω) ^ q ∂μ) ^ (1 / q)) := by
  have h := rpow_integral_maxPartialNorm_le_of_symm hq1 hX hind hsymm hLq
  have h3q : (3 : ℝ) ^ q ≤ 9 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq2).trans_eq (by norm_num)
  have hEM_nn : 0 ≤ ∫ ω, maxPartialNorm X ω ∂μ := integral_nonneg (maxPartialNorm_nonneg X)
  have hIN_nn : 0 ≤ (∫ ω, (maxSingleNorm X ω) ^ q ∂μ) ^ (1 / q) :=
    Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (maxSingleNorm_nonneg X ω) q) _
  nlinarith

end HoffmannJorgensenMoments

section Witnesses

open TauCeti.Probability

/-- `[Nontrivial]` two-step Rademacher witness on $(\mathrm{Fin}\,2 \to \mathbb{R},
\mu_{\mathrm{Rad}}^{\otimes 2})$ exercising both `integral_maxPartialNorm_le_two_mul` and
`rpow_integral_maxPartialNorm_le` at $q = 2$ with strictly positive $L^2$ maximal norm. -/
theorem exists_rademacher_hoffmannJorgensen_moment_witness :
    Nontrivial ℝ ∧
      let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure)
      let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
      (∀ i, AEMeasurable (X i) μ) ∧ iIndepFun X μ ∧ (∀ i, μ.map (X i) = μ.map (-X i)) ∧
        (∀ i, MemLp (X i) (ENNReal.ofReal 2) μ) ∧
        0 < (∫ ω, (maxPartialNorm X ω) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ∧
        ∫ ω, maxPartialNorm X ω ∂μ ≤ 2 * ∫ ω, ‖∑ i : Fin 2, X i ω‖ ∂μ ∧
        (∫ ω, (maxPartialNorm X ω) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
          16 * (4 : ℝ) ^ (2 : ℝ) * ∫ ω, maxPartialNorm X ω ∂μ +
            8 * (∫ ω, (maxSingleNorm X ω) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  refine ⟨inferInstance, ?_⟩
  intro μ X
  have hmeas : ∀ i : Fin 2, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX : ∀ i : Fin 2, AEMeasurable (X i) μ := fun i ↦ (hmeas i).aemeasurable
  have hind : iIndepFun X μ := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hproj (i : Fin 2) : μ.map (X i) = rademacherMeasure :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) i).map_eq
  have hsymm (i : Fin 2) : μ.map (X i) = μ.map (-X i) := by
    have hneg_eq : (-X i) = Neg.neg ∘ X i := rfl
    rw [hneg_eq, ← Measure.map_map continuous_neg.measurable (hmeas i), hproj i]
    exact rademacherMeasure_map_neg.symm
  have hsupp : ∀ᵐ ω ∂μ, ∀ i : Fin 2, ω i = 1 ∨ ω i = -1 :=
    ae_all_iff.mpr fun i ↦ ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hproj i)
  have hL2 : ∀ i : Fin 2, MemLp (X i) (ENNReal.ofReal 2) μ := fun i ↦
    MemLp.of_bound (hmeas i).aestronglyMeasurable 1 (by
      filter_upwards [hsupp] with ω hω
      rcases hω i with h | h <;> simp [X, h])
  have hInt : ∀ i : Fin 2, Integrable (X i) μ := fun i ↦
    memLp_one_iff_integrable.mp ((hL2 i).mono_exponent
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)))
  have hM2_int : Integrable (fun ω ↦ (maxPartialNorm X ω) ^ (2 : ℝ)) μ :=
    integrable_rpow_of_memLp_nonneg (by norm_num) (maxPartialNorm_nonneg X)
      (memLp_maxPartialNorm hX hL2)
  have h_one_le : (1 : ℝ) ≤ ∫ ω, (maxPartialNorm X ω) ^ (2 : ℝ) ∂μ := by
    have hae : (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) ≤ᵐ[μ] fun ω ↦ (maxPartialNorm X ω) ^ (2 : ℝ) := by
      filter_upwards [hsupp] with ω hω
      have h1 : (1 : ℝ) ≤ maxPartialNorm X ω := le_maxPartialNorm_iff.mpr ⟨1, by decide, by
        have hf : Finset.univ.filter (fun i : Fin 2 ↦ i.val < 1) = {0} := by decide
        have h0 : ‖X 0 ω‖ = 1 := by rcases hω 0 with h | h <;> simp [X, h]
        rw [hf, Finset.sum_singleton]; exact h0.ge⟩
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one h1 (by norm_num : (0 : ℝ) ≤ 2)
    simpa [integral_const, probReal_univ] using integral_mono_ae (integrable_const 1) hM2_int hae
  have hpos : 0 < (∫ ω, (maxPartialNorm X ω) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos h_one_le) _
  exact ⟨hX, hind, hsymm, hL2, hpos,
    integral_maxPartialNorm_le_two_mul hX hind hsymm hInt,
    rpow_integral_maxPartialNorm_le (by norm_num) hX hind hL2⟩

end Witnesses

end ProbabilityTheory
