module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Even-Moment Bounds and Exponential-Weight Volterra Contractions

Elementary even-power moment bounds, Fatou lifting across $L^2(\mu)$-limits, and explicit
exponential-weight Volterra contraction inequalities for both the whole-line kernel
$(t - s)^{-1/2}$ and the narrow-wedge singular kernel $\sqrt{t}\,((t - s) s)^{-1/2}$.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Even-Moment Bounds and Exponential-Weight Volterra Contractions -/

section MomentAndVolterra

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma pow_even_nonneg (m : ℕ) (x : ℝ) : 0 ≤ x ^ (2 * m) := by
  rw [pow_mul]; exact pow_nonneg (sq_nonneg x) m

/-- Elementary even-power triangle inequality:
$(x + y)^{2m} \le 2^{2m} (x^{2m} + y^{2m})$. -/
lemma pow_even_add_le (m : ℕ) (x y : ℝ) :
    (x + y) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) * (x ^ (2 * m) + y ^ (2 * m)) := by
  have habs_eq : ∀ u : ℝ, u ^ (2 * m) = |u| ^ (2 * m) := fun u ↦ by
    rw [pow_mul, pow_mul, sq_abs]
  rw [habs_eq (x + y), habs_eq x, habs_eq y]
  rcases le_total |x| |y| with h | h
  · calc |x + y| ^ (2 * m)
        ≤ (2 * |y|) ^ (2 * m) :=
          pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le x y).trans (by linarith)) _
      _ = 2 ^ (2 * m) * |y| ^ (2 * m) := mul_pow 2 |y| (2 * m)
      _ ≤ 2 ^ (2 * m) * (|x| ^ (2 * m) + |y| ^ (2 * m)) := by
          gcongr; linarith [pow_nonneg (abs_nonneg x) (2 * m)]
  · calc |x + y| ^ (2 * m)
        ≤ (2 * |x|) ^ (2 * m) :=
          pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le x y).trans (by linarith)) _
      _ = 2 ^ (2 * m) * |x| ^ (2 * m) := mul_pow 2 |x| (2 * m)
      _ ≤ 2 ^ (2 * m) * (|x| ^ (2 * m) + |y| ^ (2 * m)) := by
          gcongr; linarith [pow_nonneg (abs_nonneg y) (2 * m)]

/-- Any $f \in L^{2m}(\mu)$ ($m \ge 1$) has integrable even power $f^{2m}$. -/
lemma integrable_pow_even_of_memLp {m : ℕ} (hm : 1 ≤ m) {μ : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f ((2 * m : ℕ) : ℝ≥0∞) μ) :
    Integrable (fun om ↦ (f om) ^ (2 * m)) μ := by
  have h1 := hf.integrable_norm_pow (by omega : 2 * m ≠ 0)
  refine h1.congr (.of_forall fun om ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]

/-- On a probability space, $L^{2m}(\mu) \subseteq L^2(\mu)$ for every $m \ge 1$. -/
lemma memLp_two_of_memLp_even {m : ℕ} (hm : 1 ≤ m) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f ((2 * m : ℕ) : ℝ≥0∞) μ) :
    MemLp f 2 μ :=
  hf.mono_exponent (by exact_mod_cast (by omega : 2 ≤ 2 * m))

/-- Elementary $L^2$-from-$L^{2m}$ moment bound on a probability space:
$\mathbb{E}[f^2] \le 2 (\mathbb{E}[f^{2m}])^{1/m}$ for $m \ge 1$. -/
theorem integral_sq_le_two_mul_rpow_pow_even {m : ℕ} (hm : 1 ≤ m) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f ((2 * m : ℕ) : ℝ≥0∞) μ) :
    ∫ om, (f om) ^ 2 ∂μ ≤ 2 * (∫ om, (f om) ^ (2 * m) ∂μ) ^ ((1 : ℝ) / m) := by
  let I : ℝ := ∫ om, (f om) ^ (2 * m) ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg fun om ↦ pow_even_nonneg m (f om)
  have hf2 : Integrable (fun om ↦ (f om) ^ 2) μ := (memLp_two_of_memLp_even hm hf).integrable_sq
  have hf2m : Integrable (fun om ↦ (f om) ^ (2 * m)) μ := integrable_pow_even_of_memLp hm hf
  rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
  · have hae0 : (fun om ↦ (f om) ^ (2 * m)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun om ↦ pow_even_nonneg m (f om)) hf2m).mp hI0.symm
    have hsq0 : ∫ om, (f om) ^ 2 ∂μ = 0 := by
      refine integral_eq_zero_of_ae (hae0.mono fun om hom ↦ ?_)
      have hf0 : f om = 0 := eq_zero_of_pow_eq_zero hom
      simp [hf0]
    rw [hsq0]; positivity
  · let c : ℝ := I ^ ((1 : ℝ) / (2 * m : ℝ))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hIpos _
    have hpt : ∀ om, c ^ (2 * m - 2) * (f om) ^ 2 ≤ c ^ (2 * m) + (f om) ^ (2 * m) := fun om ↦ by
      have hexp : 2 * m - 2 + 2 = 2 * m := by omega
      rcases le_total |f om| c with hle | hge
      · calc c ^ (2 * m - 2) * (f om) ^ 2
            = c ^ (2 * m - 2) * |f om| ^ 2 := by rw [sq_abs]
          _ ≤ c ^ (2 * m - 2) * c ^ 2 := by gcongr
          _ = c ^ (2 * m) := by rw [← pow_add, hexp]
          _ ≤ c ^ (2 * m) + (f om) ^ (2 * m) := by linarith [pow_even_nonneg m (f om)]
      · calc c ^ (2 * m - 2) * (f om) ^ 2
            = c ^ (2 * m - 2) * |f om| ^ 2 := by rw [sq_abs]
          _ ≤ |f om| ^ (2 * m - 2) * |f om| ^ 2 := by gcongr
          _ = |f om| ^ (2 * m) := by rw [← pow_add, hexp]
          _ = (f om) ^ (2 * m) := by rw [pow_mul, sq_abs, ← pow_mul]
          _ ≤ c ^ (2 * m) + (f om) ^ (2 * m) := by linarith [pow_nonneg hc_pos.le (2 * m)]
    have hint := integral_mono (hf2.const_mul (c ^ (2 * m - 2)))
      ((integrable_const (c ^ (2 * m))).add hf2m) hpt
    dsimp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add (integrable_const _) hf2m, integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hint
    have hc2m : c ^ (2 * m) = I := by
      dsimp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hIpos.le]
      have hm_ne : (2 * m : ℝ) ≠ 0 := by positivity
      have h1 : (1 : ℝ) / (2 * m : ℝ) * ((2 * m : ℕ) : ℝ) = 1 := by
        push_cast; field_simp [hm_ne]
      rw [h1, Real.rpow_one]
    have hc2 : c ^ 2 = I ^ ((1 : ℝ) / m) := by
      dsimp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hIpos.le]
      congr 1; push_cast
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
    have hsplit : c ^ (2 * m) = c ^ (2 * m - 2) * c ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hbound : c ^ (2 * m - 2) * ∫ om, (f om) ^ 2 ∂μ ≤ c ^ (2 * m - 2) * (2 * c ^ 2) := by
      have hI_eq : ∫ om, (f om) ^ (2 * m) ∂μ = I := rfl
      rw [hI_eq, hc2m] at hint
      nlinarith [hsplit, hc2m]
    rw [← hc2]
    exact le_of_mul_le_mul_left hbound (pow_pos hc_pos _)

/-- Fatou lifting of uniform $L^{2m}$ bounds across $L^2(\mu)$-convergence: if $f_n \to f$ in
$L^2(\mu)$ and $\int f_n^{2m}\,d\mu \le C$ for all $n$, then $f \in L^{2m}(\mu)$ and
$\int f^{2m}\,d\mu \le C$. -/
theorem memLp_pow_even_of_tendsto_L2 {m : ℕ} (hm : 1 ≤ m) {μ : Measure Ω}
    {fSeq : ℕ → Ω → ℝ} {f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hfSeq_lp : ∀ n, MemLp (fSeq n) 2 μ) (hf_lp : MemLp f 2 μ)
    (htend : Tendsto (fun n ↦ (hfSeq_lp n).toLp (fSeq n)) atTop (𝓝 (hf_lp.toLp f)))
    (hbound : ∀ n, MemLp (fSeq n) ((2 * m : ℕ) : ℝ≥0∞) μ ∧ ∫ om, (fSeq n om) ^ (2 * m) ∂μ ≤ C) :
    MemLp f ((2 * m : ℕ) : ℝ≥0∞) μ ∧ ∫ om, (f om) ^ (2 * m) ∂μ ≤ C := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htend_eLp : Tendsto (fun n ↦ eLpNorm (fSeq n - f) 2 μ) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖(hfSeq_lp n).toLp (fSeq n) - hf_lp.toLp f‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        (htend.sub (tendsto_const_nhds (x := hf_lp.toLp f))).norm
    have hof : Tendsto (fun n ↦ ENNReal.ofReal ‖(hfSeq_lp n).toLp (fSeq n) - hf_lp.toLp f‖)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
    refine hof.congr fun n ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hfSeq_lp n).toLp (fSeq n)) (hf_lp.toLp f),
      (hfSeq_lp n).coeFn_toLp, hf_lp.coeFn_toLp] with om hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2]; rfl
  have hmeas : TendstoInMeasure μ fSeq atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 htend_eLp
  obtain ⟨ns, _, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  let g : ℕ → Ω → ℝ≥0∞ := fun k om ↦ ENNReal.ofReal ((fSeq (ns k) om) ^ (2 * m))
  have hg_meas : ∀ k, AEMeasurable (g k) μ := fun k ↦
    ENNReal.measurable_ofReal.comp_aemeasurable ((hfSeq_lp (ns k)).aestronglyMeasurable.pow
      (2 * m)).aemeasurable
  have hlint_le : ∫⁻ om, ENNReal.ofReal ((f om) ^ (2 * m)) ∂μ ≤ ENNReal.ofReal C := by
    have hae_eq : (fun om ↦ ENNReal.ofReal ((f om) ^ (2 * m))) =ᵐ[μ]
        fun om ↦ liminf (fun k ↦ g k om) atTop := by
      filter_upwards [hns_ae] with om hom
      have hconv : Tendsto (fun k ↦ g k om) atTop (𝓝 (ENNReal.ofReal ((f om) ^ (2 * m)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hom.pow (2 * m))
      exact hconv.liminf_eq.symm
    rw [lintegral_congr_ae hae_eq]
    refine (lintegral_liminf_le' hg_meas).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun k ↦ ?_))
    have hint_k := integrable_pow_even_of_memLp hm (hbound (ns k)).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (.of_forall fun _ ↦ pow_even_nonneg m _)]
    exact ENNReal.ofReal_le_ofReal (hbound (ns k)).2
  have hfin : ∫⁻ om, ENNReal.ofReal ((f om) ^ (2 * m)) ∂μ < ∞ :=
    hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hf_mem : MemLp f ((2 * m : ℕ) : ℝ≥0∞) μ := by
    have hm2_ne : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by
      have : 2 * m ≠ 0 := by omega
      exact_mod_cast this
    have hm2_top : ((2 * m : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    rw [memLp_iff_eLpNorm_of_ne_zero hm2_ne]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm2_ne hm2_top hf_lp.aestronglyMeasurable,
      ENNReal.toReal_natCast]
    have hpow : (∫⁻ om, ‖f om‖ₑ ^ ((2 * m : ℕ) : ℝ) ∂μ) =
        ∫⁻ om, ENNReal.ofReal ((f om) ^ (2 * m)) ∂μ := by
      refine lintegral_congr fun om ↦ ?_
      rw [ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        pow_mul, sq_abs, ← pow_mul]
    rw [hpow]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  refine ⟨hf_mem, ?_⟩
  have hint_f := integrable_pow_even_of_memLp hm hf_mem
  have heq_f := ofReal_integral_eq_lintegral_ofReal hint_f (.of_forall fun _ ↦ pow_even_nonneg m _)
  rw [← heq_f] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hlint_le

/-- Exponential-weight contraction for the Abel-$1/2$ kernel $(t - s)^{-1/2}$ on $[0, T]$:
for any $T > 0$ and $c > 0$, there exists $\gamma \ge 0$ such that
$\int_0^t e^{-\gamma (t - s)} (t - s)^{-1/2}\,ds \le c$ for all $t \in [0, T]$. -/
theorem exists_exp_weight_inv_sqrt_le {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    ∃ γ ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) T,
      ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹ ≤ c := by
  let η : ℝ := min ((c / 4) ^ 2) T
  have hη_pos : 0 < η := lt_min (by positivity) hT
  have h2sqrtη : 2 * √η ≤ c / 2 := by
    have h1 : √η ≤ c / 4 := by
      calc √η ≤ √((c / 4) ^ 2) := Real.sqrt_le_sqrt (min_le_left _ _)
        _ = c / 4 := Real.sqrt_sq (by positivity)
    linarith
  let γ : ℝ := max 0 (Real.log (4 * √T / c + 1) / η)
  have hγ_nn : 0 ≤ γ := le_max_left _ _
  have hexp_γ : 2 * √T * Real.exp (-(γ * η)) ≤ c / 2 := by
    have hA_pos : 0 < 4 * √T / c + 1 := by positivity
    have hlog_le : Real.log (4 * √T / c + 1) ≤ γ * η := by
      have h1 : Real.log (4 * √T / c + 1) / η ≤ γ := le_max_right _ _
      exact (div_le_iff₀ hη_pos).mp h1
    have hexp_le : Real.exp (-(γ * η)) ≤ (4 * √T / c + 1)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_log hA_pos]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hlog_le)
    have hinv_le : (4 * √T / c + 1)⁻¹ ≤ c / (4 * √T) := by
      rw [inv_le_comm₀ hA_pos (by positivity)]
      have hne : c ≠ 0 := hc.ne'
      have hsq : √T ≠ 0 := by positivity
      calc (c / (4 * √T))⁻¹ = 4 * √T / c := by field_simp [hne, hsq]
        _ ≤ 4 * √T / c + 1 := by linarith
    calc 2 * √T * Real.exp (-(γ * η))
        ≤ 2 * √T * (c / (4 * √T)) :=
          mul_le_mul_of_nonneg_left (hexp_le.trans hinv_le) (by positivity)
      _ = c / 2 := by
          have hsq : √T ≠ 0 := by positivity
          field_simp [hsq]; ring
  refine ⟨γ, hγ_nn, fun t ht ↦ ?_⟩
  have hint_all : IntegrableOn (fun s : ℝ ↦ Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹)
      (Ioo 0 t) := by
    refine (integrableOn_inv_sqrt_sub ht.1).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (by fun_prop)).measurable.mul
        ((Real.continuous_sqrt.comp (by fun_prop)).measurable.inv)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (by positivity)]
      have he : Real.exp (-(γ * (t - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (t - s))]
  rcases le_or_gt t η with hle | hgt
  · have hstep : ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹ ≤
        ∫ s in Ioo (0 : ℝ) t, (√(t - s))⁻¹ := by
      refine setIntegral_mono_on hint_all (integrableOn_inv_sqrt_sub ht.1) measurableSet_Ioo
        fun s hs ↦ ?_
      have he : Real.exp (-(γ * (t - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (t - s))]
    rw [integral_Ioo_inv_sqrt_sub ht.1] at hstep
    have hsq : 2 * √t ≤ 2 * √η := by gcongr
    linarith
  · have hsplit : ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹ =
        (∫ s in Ioc (0 : ℝ) (t - η), Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹) +
          (∫ s in Ioc (t - η) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹) := by
      rw [← integral_Ioc_eq_integral_Ioo]
      have hunion : Ioc (0 : ℝ) (t - η) ∪ Ioc (t - η) t = Ioc 0 t :=
        Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
      rw [← hunion]
      have hint_ioc : IntegrableOn (fun s : ℝ ↦ Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹)
          (Ioc 0 t) := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_all
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_ioc.mono_set (hunion ▸ subset_union_left))
        (hint_ioc.mono_set (hunion ▸ subset_union_right))
    rw [hsplit]
    have hpart1 : ∫ s in Ioc (0 : ℝ) (t - η), Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹ ≤
        2 * √T * Real.exp (-(γ * η)) := by
      have hi1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹)
          (Ioc 0 (t - η)) :=
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_all).mono_set
          (Ioc_subset_Ioc_right (by linarith))
      have hi2 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(γ * η)) * (√(t - s))⁻¹)
          (Ioc 0 (t - η)) :=
        (((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (integrableOn_inv_sqrt_sub ht.1)).mono_set
          (Ioc_subset_Ioc_right (by linarith))).const_mul _
      have h1 : ∫ s in Ioc (0 : ℝ) (t - η), Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹ ≤
          ∫ s in Ioc (0 : ℝ) (t - η), Real.exp (-(γ * η)) * (√(t - s))⁻¹ :=
        setIntegral_mono_on hi1 hi2 measurableSet_Ioc fun s hs ↦ by
          have he : Real.exp (-(γ * (t - s))) ≤ Real.exp (-(γ * η)) :=
            Real.exp_le_exp.mpr (by nlinarith [hs.2])
          exact mul_le_mul_of_nonneg_right he (by positivity)
      rw [MeasureTheory.integral_const_mul] at h1
      have h2 : ∫ s in Ioc (0 : ℝ) (t - η), (√(t - s))⁻¹ ≤ ∫ s in Ioc (0 : ℝ) t, (√(t - s))⁻¹ :=
        setIntegral_mono_set ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr
          (integrableOn_inv_sqrt_sub ht.1))
          (.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall (Ioc_subset_Ioc_right (by linarith)))
      conv_rhs at h2 => rw [integral_Ioc_eq_integral_Ioo, integral_Ioo_inv_sqrt_sub ht.1]
      have h3 : 2 * √t ≤ 2 * √T := by gcongr; exact ht.2
      calc ∫ s in Ioc (0 : ℝ) (t - η), Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹
          ≤ Real.exp (-(γ * η)) * (2 * √T) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le)
        _ = 2 * √T * Real.exp (-(γ * η)) := mul_comm _ _
    have hpart2 : ∫ s in Ioc (t - η) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹ ≤ 2 * √η := by
      have hi1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹)
          (Ioc (t - η) t) :=
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_all).mono_set
          (Ioc_subset_Ioc_left (by linarith))
      have hi2 : IntegrableOn (fun s : ℝ ↦ (√(t - s))⁻¹) (Ioc (t - η) t) :=
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr
          (integrableOn_inv_sqrt_sub ht.1)).mono_set (Ioc_subset_Ioc_left (by linarith))
      have h1 : ∫ s in Ioc (t - η) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹ ≤
          ∫ s in Ioc (t - η) t, (√(t - s))⁻¹ :=
        setIntegral_mono_on hi1 hi2 measurableSet_Ioc fun s hs ↦ by
          have he : Real.exp (-(γ * (t - s))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
          nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (t - s))]
      have heval : ∫ s in Ioc (t - η) t, (√(t - s))⁻¹ = 2 * √η := by
        rw [← intervalIntegral.integral_of_le (by linarith : t - η ≤ t)]
        have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (√u)⁻¹) t
          (a := t - η) (b := t)
        rw [sub_self, sub_sub_cancel] at hcomp
        rw [hcomp, intervalIntegral.integral_of_le hη_pos.le, integral_Ioc_eq_integral_Ioo]
        have hsub : ∫ u in Ioo (0 : ℝ) η, (√u)⁻¹ = ∫ u in Ioo (0 : ℝ) η, (√(η - u))⁻¹ := by
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hη_pos.le,
            ← intervalIntegral.integral_of_le hη_pos.le]
          simpa [sub_zero, sub_self] using
            (intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (√u)⁻¹) η
              (a := 0) (b := η)).symm
        rw [hsub, integral_Ioo_inv_sqrt_sub hη_pos.le]
      exact h1.trans heval.le
    linarith

/-- Exponential-weight contraction for the narrow-wedge singular kernel
$\sqrt{t}\,((t - s) s)^{-1/2}$ on $(0, T]$: for any $T > 0$ and $c > 0$, there exists
$\gamma \ge 0$ such that
$\sqrt{t} \int_0^t e^{-\gamma (t - s)} ((t - s) s)^{-1/2}\,ds \le c$ for all $t \in (0, T]$. -/
theorem exists_exp_weight_inv_sqrt_mul_sqrt_le {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    ∃ γ ≥ (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) T,
      √t * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹ ≤ c := by
  let δ : ℝ := min T ((c / (2 * Real.pi)) ^ 2)
  have hδ_pos : 0 < δ := lt_min hT (by positivity)
  have hδ_bound : √δ * Real.pi ≤ c / 2 := by
    have h1 : √δ ≤ c / (2 * Real.pi) := by
      calc √δ ≤ √((c / (2 * Real.pi)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = c / (2 * Real.pi) := Real.sqrt_sq (by positivity)
    calc √δ * Real.pi ≤ (c / (2 * Real.pi)) * Real.pi := by gcongr
      _ = c / 2 := by field_simp [Real.pi_ne_zero]
  let η : ℝ := min (1 / 2 : ℝ) ((c / (8 * √T)) ^ 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  have hη_bound : 4 * √T * √η ≤ c / 2 := by
    have h1 : √η ≤ c / (8 * √T) := by
      calc √η ≤ √((c / (8 * √T)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = c / (8 * √T) := Real.sqrt_sq (by positivity)
    calc 4 * √T * √η ≤ 4 * √T * (c / (8 * √T)) := by gcongr
      _ = c / 2 := by
          have hsq : √T ≠ 0 := by positivity
          field_simp [hsq]; ring
  let γ : ℝ := max 0 (Real.log (2 * Real.pi * √T / c + 1) / (δ * η))
  have hγ_nn : 0 ≤ γ := le_max_left _ _
  have hexp_γ : √T * Real.pi * Real.exp (-(γ * (δ * η))) ≤ c / 2 := by
    have hA_pos : 0 < 2 * Real.pi * √T / c + 1 := by positivity
    have hlog_le : Real.log (2 * Real.pi * √T / c + 1) ≤ γ * (δ * η) :=
      (div_le_iff₀ (mul_pos hδ_pos hη_pos)).mp (le_max_right _ _)
    have hexp_le : Real.exp (-(γ * (δ * η))) ≤ (2 * Real.pi * √T / c + 1)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_log hA_pos]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hlog_le)
    have hinv_le : (2 * Real.pi * √T / c + 1)⁻¹ ≤ c / (2 * Real.pi * √T) := by
      rw [inv_le_comm₀ hA_pos (by positivity)]
      have hne : c ≠ 0 := hc.ne'
      have hsq : √T ≠ 0 := by positivity
      calc (c / (2 * Real.pi * √T))⁻¹ = 2 * Real.pi * √T / c := by
            field_simp [hne, hsq, Real.pi_ne_zero]
        _ ≤ 2 * Real.pi * √T / c + 1 := by linarith
    calc √T * Real.pi * Real.exp (-(γ * (δ * η)))
        ≤ √T * Real.pi * (c / (2 * Real.pi * √T)) :=
          mul_le_mul_of_nonneg_left (hexp_le.trans hinv_le) (by positivity)
      _ = c / 2 := by
          have hsq : √T ≠ 0 := by positivity
          field_simp [hsq, Real.pi_ne_zero]
  refine ⟨γ, hγ_nn, fun t ht ↦ ?_⟩
  have hbase_int : IntegrableOn (fun s : ℝ ↦ (√((t - s) * s))⁻¹) (Ioo 0 t) := by
    simpa only [sub_zero] using integrableOn_inv_sqrt_mul_sqrt ht.1
  have hbase_val : ∫ s in Ioo (0 : ℝ) t, (√((t - s) * s))⁻¹ = Real.pi := by
    simpa only [sub_zero] using integral_Ioo_inv_sqrt_mul_sqrt ht.1
  have hint_all : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹) (Ioo 0 t) := by
    refine hbase_int.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (by fun_prop)).measurable.mul
        ((Real.continuous_sqrt.comp (by fun_prop)).measurable.inv)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (by positivity)]
      have he : Real.exp (-(γ * (t - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg ((t - s) * s))]
  rcases le_or_gt t δ with hle | hgt
  · have h1 : ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹ ≤ Real.pi := by
      rw [← hbase_val]
      refine setIntegral_mono_on hint_all hbase_int measurableSet_Ioo fun s hs ↦ ?_
      have he : Real.exp (-(γ * (t - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg ((t - s) * s))]
    calc √t * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹
        ≤ √δ * Real.pi := mul_le_mul (Real.sqrt_le_sqrt hle) h1
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity) (Real.sqrt_nonneg _)
      _ ≤ c / 2 := hδ_bound
      _ ≤ c := by linarith
  · let t₁ : ℝ := t * (1 - η)
    have ht1_pos : 0 < t₁ := mul_pos ht.1 (by linarith)
    have ht1_lt : t₁ < t := by dsimp only [t₁]; nlinarith [ht.1]
    have hsplit : ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹ =
        (∫ s in Ioc (0 : ℝ) t₁, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹) +
          (∫ s in Ioc t₁ t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹) := by
      rw [← integral_Ioc_eq_integral_Ioo]
      have hunion : Ioc (0 : ℝ) t₁ ∪ Ioc t₁ t = Ioc 0 t :=
        Ioc_union_Ioc_eq_Ioc ht1_pos.le ht1_lt.le
      rw [← hunion]
      have hint_ioc := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_all
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_ioc.mono_set (hunion ▸ subset_union_left))
        (hint_ioc.mono_set (hunion ▸ subset_union_right))
    rw [hsplit, mul_add]
    have hpart1 : √t * ∫ s in Ioc (0 : ℝ) t₁, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹ ≤
        c / 2 := by
      have hi1 := ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_all).mono_set
        (Ioc_subset_Ioc_right ht1_lt.le)
      have hi2 := (((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hbase_int).mono_set
        (Ioc_subset_Ioc_right ht1_lt.le)).const_mul (Real.exp (-(γ * (δ * η))))
      have h1 : ∫ s in Ioc (0 : ℝ) t₁, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹ ≤
          ∫ s in Ioc (0 : ℝ) t₁, Real.exp (-(γ * (δ * η))) * (√((t - s) * s))⁻¹ :=
        setIntegral_mono_on hi1 hi2 measurableSet_Ioc fun s hs ↦ by
          have hts : δ * η ≤ t - s := by dsimp only [t₁] at hs; nlinarith [hs.2]
          have he : Real.exp (-(γ * (t - s))) ≤ Real.exp (-(γ * (δ * η))) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul_of_nonneg_right he (by positivity)
      rw [MeasureTheory.integral_const_mul] at h1
      have h2 : ∫ s in Ioc (0 : ℝ) t₁, (√((t - s) * s))⁻¹ ≤ Real.pi := by
        rw [← hbase_val, ← integral_Ioc_eq_integral_Ioo]
        exact setIntegral_mono_set ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hbase_int)
          (.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall (Ioc_subset_Ioc_right ht1_lt.le))
      calc √t * ∫ s in Ioc (0 : ℝ) t₁, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹
          ≤ √T * (Real.exp (-(γ * (δ * η))) * Real.pi) :=
            mul_le_mul (Real.sqrt_le_sqrt ht.2)
              (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
              (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity)
              (Real.sqrt_nonneg _)
        _ = √T * Real.pi * Real.exp (-(γ * (δ * η))) := by ring
        _ ≤ c / 2 := hexp_γ
    have hpart2 : √t * ∫ s in Ioc t₁ t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹ ≤
        c / 2 := by
      have hi1 := ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_all).mono_set
        (Ioc_subset_Ioc_left ht1_pos.le)
      have hi2 := (((integrableOn_Ioc_iff_integrableOn_Ioo).mpr
        (integrableOn_inv_sqrt_sub ht.1.le)).mono_set (Ioc_subset_Ioc_left ht1_pos.le)).const_mul
        ((√(t / 2))⁻¹)
      have h1 : ∫ s in Ioc t₁ t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹ ≤
          ∫ s in Ioc t₁ t, (√(t / 2))⁻¹ * (√(t - s))⁻¹ :=
        setIntegral_mono_on hi1 hi2 measurableSet_Ioc fun s hs ↦ by
          have hs_ge : t / 2 ≤ s := by dsimp only [t₁] at hs; nlinarith [hs.1]
          have he : Real.exp (-(γ * (t - s))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
          have hsq : √((t - s) * s) = √(t - s) * √s := Real.sqrt_mul (sub_nonneg.mpr hs.2) s
          have hinv_s : (√s)⁻¹ ≤ (√(t / 2))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (half_pos ht.1)) (Real.sqrt_le_sqrt hs_ge)
          calc Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹
              ≤ 1 * (√((t - s) * s))⁻¹ := mul_le_mul_of_nonneg_right he (by positivity)
            _ = (√s)⁻¹ * (√(t - s))⁻¹ := by rw [one_mul, hsq, mul_inv, mul_comm]
            _ ≤ (√(t / 2))⁻¹ * (√(t - s))⁻¹ :=
                mul_le_mul_of_nonneg_right hinv_s (by positivity)
      rw [MeasureTheory.integral_const_mul] at h1
      have heval : ∫ s in Ioc t₁ t, (√(t - s))⁻¹ = 2 * √(t * η) := by
        rw [← intervalIntegral.integral_of_le ht1_lt.le]
        have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (√u)⁻¹) t
          (a := t₁) (b := t)
        rw [sub_self, show t - t₁ = t * η by dsimp only [t₁]; ring] at hcomp
        rw [hcomp, intervalIntegral.integral_of_le (mul_pos ht.1 hη_pos).le,
          integral_Ioc_eq_integral_Ioo]
        have hsub : ∫ u in Ioo (0 : ℝ) (t * η), (√u)⁻¹ =
            ∫ u in Ioo (0 : ℝ) (t * η), (√(t * η - u))⁻¹ := by
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (mul_pos ht.1 hη_pos).le,
            ← intervalIntegral.integral_of_le (mul_pos ht.1 hη_pos).le]
          simpa [sub_zero, sub_self] using
            (intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (√u)⁻¹) (t * η)
              (a := 0) (b := t * η)).symm
        rw [hsub, integral_Ioo_inv_sqrt_sub (mul_pos ht.1 hη_pos).le]
      have hsq2 : √2 ≤ 2 := by
        calc √2 ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq (by norm_num)
      have hprod_eq : √t * ((√(t / 2))⁻¹ * (2 * √(t * η))) = 2 * √2 * √t * √η := by
        rw [Real.sqrt_div ht.1.le, Real.sqrt_mul ht.1.le]
        have hsqt : √t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
        have hsq2_ne : √2 ≠ 0 := by positivity
        field_simp [hsqt, hsq2_ne]
      calc √t * ∫ s in Ioc t₁ t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹
          ≤ √t * ((√(t / 2))⁻¹ * (2 * √(t * η))) :=
            mul_le_mul_of_nonneg_left (h1.trans (by rw [heval])) (Real.sqrt_nonneg _)
        _ = 2 * √2 * √t * √η := hprod_eq
        _ ≤ 4 * √T * √η := by
            have h1' : 2 * √2 ≤ 4 := by linarith
            have h2' : √t ≤ √T := Real.sqrt_le_sqrt ht.2
            have h3' : 2 * √2 * √t ≤ 4 * √T :=
              mul_le_mul h1' h2' (Real.sqrt_nonneg _) (by norm_num)
            exact mul_le_mul_of_nonneg_right h3' (Real.sqrt_nonneg _)
        _ ≤ c / 2 := hη_bound
    linarith

end MomentAndVolterra

end ProbabilityTheory
