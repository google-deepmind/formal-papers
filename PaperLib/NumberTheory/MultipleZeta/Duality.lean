module

public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog

/-!
# Nielsen Multiple Zeta Value Duality

Iterated-logarithm integral representation of Nielsen multiple zeta values
$\zeta(k + 2, \{1\}^n)$, integration-by-parts symmetry yielding the Nielsen MZV duality identity
$\zeta(k + 2, \{1\}^n) = \zeta(n + 2, \{1\}^k)$, the general $k \ge 2$ form
$\zeta(k, \{1\}^n) = \zeta(n + 2, \{1\}^{k - 2})$, and Euler's identity $\zeta(2, 1) = \zeta(3)$.

## Main declarations

- `MultipleZeta.multipleZeta_cons_replicate_one_eq_integral`
- `MultipleZeta.multipleZeta_cons_replicate_one_duality`
- `MultipleZeta.multipleZeta_duality_of_two_le`
- `MultipleZeta.multipleZeta_two_one_eq_three`
-/

@[expose] public section

namespace MultipleZeta

open Filter MeasureTheory Set
open scoped Topology

section NielsenDuality

private lemma image_exp_neg_Ioi_duality : (fun u : ℝ ↦ Real.exp (-u)) '' Ioi 0 = Ioo 0 1 := by
  ext t; simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    fun ⟨h0, h1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg h0 h1),
      by rw [neg_neg, Real.exp_log h0]⟩⟩

private lemma hasDerivWithinAt_exp_neg_Ioi_duality : ∀ u ∈ Ioi (0 : ℝ),
    HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) (Ioi 0) u :=
  fun u _ ↦ (((hasDerivAt_neg u).exp).congr_deriv (by ring)).hasDerivWithinAt

private lemma integrableOn_exp_neg_mul_pow_duality (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ m) (Ioi 0) := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)

private lemma integrableOn_Ioi_pow_mul_exp_neg_mul (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-(b * u))) (Ioi 0) := by
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb).mpr
    (by simpa only [mul_zero] using integrableOn_exp_neg_mul_pow_duality k)
  refine IntegrableOn.congr_fun (hcomp.const_mul (b ^ k)⁻¹) (fun u _ ↦ ?_) measurableSet_Ioi
  change (b ^ k)⁻¹ * (Real.exp (-(b * u)) * (b * u) ^ k) = u ^ k * Real.exp (-(b * u))
  rw [mul_pow, ← mul_assoc, mul_comm ((b ^ k)⁻¹), mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero k hb.ne'), mul_comm]

private lemma integral_Ioi_pow_mul_exp_neg_mul (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(b * u))) = (k.factorial : ℝ) / b ^ (k + 1) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ by
      dsimp only; rw [mul_pow, ← mul_assoc, mul_comm ((b ^ k)⁻¹), mul_assoc,
        inv_mul_cancel_left₀ (pow_ne_zero k hb.ne'), mul_comm] :
      EqOn _ (fun u : ℝ ↦ (b ^ k)⁻¹ * (Real.exp (-(b * u)) * (b * u) ^ k)) (Ioi 0)),
    integral_const_mul,
    integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb,
    mul_zero, smul_eq_mul,
    show (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ k) = (k.factorial : ℝ) by
      simpa only [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, Real.rpow_natCast] using
        (Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)).symm,
    pow_succ, div_eq_mul_inv, mul_inv]; ring

private lemma neg_log_one_sub_pow_div_factorial_eq_tsum (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (-Real.log (1 - t)) ^ (n + 1) / ((n + 1).factorial : ℝ) =
      ∑' m : ℕ, multipleHarmonicUnit m n * t ^ (m + 1) / (m + 1 : ℝ) := by
  have hnorm : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
  have hC := multiplePolylog_replicate_one (n + 1) hnorm
  rw [List.replicate_succ, multiplePolylog_cons_replicate_one (Or.inr ⟨le_rfl, hnorm⟩) n] at hC
  have hlog : Complex.log (1 - (t : ℂ)) = (Real.log (1 - t) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log (by linarith [ht.2])]
  rw [hlog] at hC
  have hcast :
      (∑' m : ℕ, (multipleHarmonicUnit m n : ℂ) * (t : ℂ) ^ (m + 1) / ((m + 1 : ℂ) ^ 1)) =
      ((∑' m : ℕ, multipleHarmonicUnit m n * t ^ (m + 1) / (m + 1 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun m ↦ ?_; push_cast; rw [pow_one]
  rw [hcast] at hC
  have hLHS : (-((Real.log (1 - t) : ℂ))) ^ (n + 1) / ((n + 1).factorial : ℂ) =
      (((-Real.log (1 - t)) ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hLHS] at hC
  exact (Complex.ofReal_injective hC).symm

private lemma integrableOn_neg_log_pow_mul_pow (k m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (-Real.log t) ^ k * t ^ m) (Ioo 0 1) := by
  rw [← image_exp_neg_Ioi_duality,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi_duality (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
  refine (integrableOn_Ioi_pow_mul_exp_neg_mul k (b := (m + 1 : ℝ)) (by positivity)).congr_fun
    (fun u _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-u)), Real.log_exp, neg_neg]
  rw [← Real.exp_natCast_mul, mul_comm (Real.exp (-u)), mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma integral_Ioo_neg_log_pow_mul_pow (k m : ℕ) :
    (∫ t in Ioo (0 : ℝ) 1, (-Real.log t) ^ k * t ^ m) =
      (k.factorial : ℝ) / ((m + 1 : ℝ) ^ (k + 1)) := by
  rw [← image_exp_neg_Ioi_duality,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi_duality (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ by
      simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-u)), Real.log_exp, neg_neg]
      rw [← Real.exp_natCast_mul, mul_comm (Real.exp (-u)), mul_assoc, ← Real.exp_add]
      congr 2; ring :
      EqOn _ (fun u : ℝ ↦ u ^ k * Real.exp (-((m + 1 : ℝ) * u))) (Ioi 0))]
  exact integral_Ioi_pow_mul_exp_neg_mul k (by positivity)

private lemma multipleZeta_cons_replicate_one_eq_tsum {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    multipleZeta (k :: List.replicate n 1) =
      ∑' m : ℕ, multipleHarmonicUnit m n / ((m + 1 : ℝ) ^ k) := by
  apply Complex.ofReal_injective
  rw [← multiplePolylog_one,
    multiplePolylog_cons_replicate_one (Or.inl ⟨hk, by simp⟩) n, Complex.ofReal_tsum]
  refine tsum_congr fun m ↦ ?_; simp [one_pow]

/-- Integral representation of Nielsen multiple zeta values: for all $k, n \in \mathbb{N}$,
$\zeta(k + 2, \{1\}^n) = \int_0^1 \frac{(-\log t)^k}{k!} \frac{(-\log(1 - t))^{n+1}}{(n + 1)!}
  \frac{dt}{t}$. -/
theorem multipleZeta_cons_replicate_one_eq_integral (k n : ℕ) :
    multipleZeta ((k + 2) :: List.replicate n 1) =
      ∫ t in Ioo (0 : ℝ) 1,
        (-Real.log t) ^ k / (k.factorial : ℝ) *
          ((-Real.log (1 - t)) ^ (n + 1) / ((n + 1).factorial : ℝ)) / t := by
  let g : ℕ → ℝ → ℝ := fun m t ↦
    (multipleHarmonicUnit m n / ((k.factorial : ℝ) * (m + 1 : ℝ))) * ((-Real.log t) ^ k * t ^ m)
  have hcongr : EqOn
      (fun t : ℝ ↦ (-Real.log t) ^ k / (k.factorial : ℝ) *
        ((-Real.log (1 - t)) ^ (n + 1) / ((n + 1).factorial : ℝ)) / t)
      (fun t : ℝ ↦ ∑' m : ℕ, g m t) (Ioo 0 1) := fun t ht ↦ by
    dsimp only
    rw [neg_log_one_sub_pow_div_factorial_eq_tsum n ht, ← tsum_mul_left, ← tsum_div_const]
    refine tsum_congr fun m ↦ ?_; dsimp only [g]
    have ht0 : t ≠ 0 := ht.1.ne'
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    rw [pow_succ]; field_simp [ht0, hfac, hm1]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hg_int : ∀ m : ℕ, IntegrableOn (g m) (Ioo 0 1) := fun m ↦
    (integrableOn_neg_log_pow_mul_pow k m).const_mul _
  have hg_nn : ∀ m : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ g m t := fun m t ht ↦ by
    have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
    exact mul_nonneg (div_nonneg (multipleHarmonicUnit_nonneg m n) (by positivity))
      (mul_nonneg (pow_nonneg hlog_nn k) (pow_nonneg ht.1.le m))
  have hg_eval : ∀ m : ℕ, (∫ t in Ioo (0 : ℝ) 1, g m t) =
      multipleHarmonicUnit m n / ((m + 1 : ℝ) ^ (k + 2)) := fun m ↦ by
    dsimp only [g]
    rw [integral_const_mul, integral_Ioo_neg_log_pow_mul_pow k m]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    rw [pow_succ (m + 1 : ℝ) (k + 1)]; field_simp [hfac, hm1]
  have hg_sum : Summable fun m : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, ‖g m t‖ := by
    have hnorm_eq : ∀ m : ℕ, (∫ t in Ioo (0 : ℝ) 1, ‖g m t‖) =
        multipleHarmonicUnit m n / ((m + 1 : ℝ) ^ (k + 2)) := fun m ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo
        (fun t ht ↦ Real.norm_of_nonneg (hg_nn m t ht)), hg_eval m]
    simp_rw [hnorm_eq]
    exact summable_multipleHarmonicUnit_div_pow (by omega : 2 ≤ k + 2) n
  rw [← integral_tsum_of_summable_integral_norm hg_int hg_sum,
    multipleZeta_cons_replicate_one_eq_tsum (by omega : 2 ≤ k + 2) n]
  exact (tsum_congr hg_eval).symm

private lemma integrable_tsum_of_summable_norm_duality {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : ℕ → α → ℝ} (hg_int : ∀ m : ℕ, Integrable (g m) μ)
    (hg_sum : Summable fun m : ℕ ↦ ∫ a, ‖g m a‖ ∂μ) :
    Integrable (fun a ↦ ∑' m : ℕ, g m a) μ := by
  refine ⟨aestronglyMeasurable_iff_aemeasurable.mpr (AEMeasurable.tsum fun m ↦
      (hg_int m).1.aemeasurable), ?_⟩
  have h1 : ∀ᵐ a ∂μ, ‖∑' m : ℕ, g m a‖ₑ ≤ ∑' m : ℕ, ‖g m a‖ₑ := by
    have hfin : ∫⁻ a, ∑' m : ℕ, ‖g m a‖ₑ ∂μ < ⊤ := by
      rw [lintegral_tsum (fun m ↦ (hg_int m).1.eNorm)]
      have heq : (fun m : ℕ ↦ ∫⁻ a, ‖g m a‖ₑ ∂μ) =
          fun m : ℕ ↦ ENNReal.ofReal (∫ a, ‖g m a‖ ∂μ) := funext fun m ↦
        (ofReal_integral_norm_eq_lintegral_eNorm (hg_int m)).symm
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) hg_sum]
      exact ENNReal.ofReal_lt_top
    refine (ae_lt_top' (AEMeasurable.tsum fun m ↦ (hg_int m).1.eNorm) hfin.ne).mono fun a ha ↦ ?_
    have hsum_a : Summable (fun m : ℕ ↦ ‖g m a‖) := by
      have hnn : Summable (fun m : ℕ ↦ (‖g m a‖₊ : ℝ)) :=
        NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp (by
          simpa only [eNorm_eq_nnNorm] using ha.ne))
      exact hnn
    have hle : ‖∑' m : ℕ, g m a‖ ≤ ∑' m : ℕ, ‖g m a‖ := norm_tsum_le_tsum_norm hsum_a
    have hcoe := ENNReal.ofReal_le_ofReal hle
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_a, ofReal_norm] at hcoe
    refine hcoe.trans_eq (tsum_congr fun m ↦ ?_)
    exact ofReal_norm _
  have hlt : ∫⁻ a, ∑' m : ℕ, ‖g m a‖ₑ ∂μ < ⊤ := by
    rw [lintegral_tsum (fun m ↦ (hg_int m).1.eNorm)]
    have heq : (fun m : ℕ ↦ ∫⁻ a, ‖g m a‖ₑ ∂μ) =
        fun m : ℕ ↦ ENNReal.ofReal (∫ a, ‖g m a‖ ∂μ) := funext fun m ↦
      (ofReal_integral_norm_eq_lintegral_eNorm (hg_int m)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) hg_sum]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (lintegral_mono_ae h1) hlt

private lemma integrableOn_duality_lhs (k n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (-Real.log t) ^ k / (k.factorial : ℝ) *
      ((-Real.log (1 - t)) ^ (n + 1) / ((n + 1).factorial : ℝ)) / t) (Ioo 0 1) := by
  let g : ℕ → ℝ → ℝ := fun m t ↦
    (multipleHarmonicUnit m n / ((k.factorial : ℝ) * (m + 1 : ℝ))) * ((-Real.log t) ^ k * t ^ m)
  have hcongr : EqOn (fun t : ℝ ↦ ∑' m : ℕ, g m t)
      (fun t : ℝ ↦ (-Real.log t) ^ k / (k.factorial : ℝ) *
        ((-Real.log (1 - t)) ^ (n + 1) / ((n + 1).factorial : ℝ)) / t) (Ioo 0 1) := fun t ht ↦ by
    dsimp only
    rw [neg_log_one_sub_pow_div_factorial_eq_tsum n ht, ← tsum_mul_left, ← tsum_div_const]
    refine (tsum_congr fun m ↦ ?_).symm; dsimp only [g]
    have ht0 : t ≠ 0 := ht.1.ne'
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    rw [pow_succ]; field_simp [ht0, hfac, hm1]
  have hg_int : ∀ m : ℕ, IntegrableOn (g m) (Ioo 0 1) := fun m ↦
    (integrableOn_neg_log_pow_mul_pow k m).const_mul _
  have hg_sum : Summable fun m : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, ‖g m t‖ := by
    have hnorm_eq : ∀ m : ℕ, (∫ t in Ioo (0 : ℝ) 1, ‖g m t‖) =
        multipleHarmonicUnit m n / ((m + 1 : ℝ) ^ (k + 2)) := fun m ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by
        have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
        exact Real.norm_of_nonneg (mul_nonneg
          (div_nonneg (multipleHarmonicUnit_nonneg m n) (by positivity))
          (mul_nonneg (pow_nonneg hlog_nn k) (pow_nonneg ht.1.le m))))]
      dsimp only [g]
      rw [integral_const_mul, integral_Ioo_neg_log_pow_mul_pow k m]
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      rw [pow_succ (m + 1 : ℝ) (k + 1)]; field_simp [hfac, hm1]
    simp_rw [hnorm_eq]
    exact summable_multipleHarmonicUnit_div_pow (by omega : 2 ≤ k + 2) n
  exact IntegrableOn.congr_fun (integrable_tsum_of_summable_norm_duality hg_int hg_sum)
    hcongr measurableSet_Ioo

private lemma tendsto_neg_log_pow_mul_self_nhdsGT_zero (a : ℕ) :
    Tendsto (fun t : ℝ ↦ (-Real.log t) ^ a * t) (𝓝[>] 0) (𝓝 0) := by
  cases a with
  | zero =>
    refine ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).congr fun t ↦ ?_
    simp
  | succ a =>
    have hbase : Tendsto (fun t : ℝ ↦ (-Real.log t) * t ^ (1 / (a + 1 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_log_mul_rpow_nhdsGT_zero
        (by positivity : (0 : ℝ) < 1 / (a + 1 : ℝ))).neg
      rw [neg_zero] at h
      exact h.congr (fun t ↦ by ring)
    have hp := hbase.pow (a + 1)
    rw [zero_pow (Nat.succ_ne_zero a)] at hp
    refine hp.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / (a + 1 : ℝ))) (a + 1),
      ← Real.rpow_mul ht0.le, Nat.cast_add, Nat.cast_one,
      one_div_mul_cancel (by positivity : (a + 1 : ℝ) ≠ 0), Real.rpow_one]

private lemma tendsto_neg_log_pow_mul_neg_log_one_sub_pow_zero (a b : ℕ) (hb : 1 ≤ b) :
    Tendsto (fun t : ℝ ↦ (-Real.log t) ^ a * (-Real.log (1 - t)) ^ b) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ (-Real.log t) ^ a * t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_neg_log_pow_mul_self_nhdsGT_zero a
  have h2 : Tendsto (fun t : ℝ ↦ (-Real.log (1 - t)) / t) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) 1 0 := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 :=
        ((Real.hasDerivAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp 0 hsub).congr_deriv (by ring)
      exact hlog.neg.congr_deriv (by ring)
    have hslope := hd.tendsto_slope_zero_right
    refine hslope.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have h3 : Tendsto (fun t : ℝ ↦ (-Real.log (1 - t)) ^ (b - 1)) (𝓝[>] 0) (𝓝 (0 ^ (b - 1))) := by
    have hlog0 : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t)) 0 :=
      ContinuousAt.comp (f := fun x : ℝ ↦ 1 - x)
        (Real.continuousAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)) (by fun_prop)
    have hc : ContinuousAt (fun t : ℝ ↦ (-Real.log (1 - t)) ^ (b - 1)) 0 :=
      (hlog0.neg).pow (b - 1)
    simpa only [sub_zero, Real.log_one, neg_zero] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hprod := (h1.mul h2).mul h3
  rw [zero_mul, zero_mul] at hprod
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  dsimp only
  have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
  conv_rhs => rw [show b = 1 + (b - 1) by omega, pow_add, pow_one]
  field_simp [ht0]

private lemma tendsto_setIntegral_Icc_Ioo {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    Tendsto (fun m : ℕ ↦ ∫ t in (1 / ((m : ℝ) + 3))..(1 - 1 / ((m : ℝ) + 3)), f t)
      atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, f t)) := by
  let a : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 3)
  have ha : ∀ m : ℕ, 0 < a m ∧ a m < 1 - a m ∧ 1 - a m < 1 := fun m ↦ by
    dsimp only [a]
    have hm : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hlt : 1 / ((m : ℝ) + 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
    exact ⟨by positivity, by linarith, by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 3) by positivity]⟩
  have hrew : (fun m : ℕ ↦ ∫ t in a m..(1 - a m), f t) =
      fun m : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, (Ioo (a m) (1 - a m)).indicator f t :=
    funext fun m ↦ by
      rw [intervalIntegral.integral_of_le (ha m).2.1.le, integral_Ioc_eq_integral_Ioo]
      have h1 := setIntegral_indicator (μ := volume) (s := Ioo (0 : ℝ) 1)
        (t := Ioo (a m) (1 - a m)) (f := f) measurableSet_Ioo
      rw [Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo (ha m).1.le (ha m).2.2.le)] at h1
      exact h1.symm
  change Tendsto (fun m : ℕ ↦ ∫ t in a m..(1 - a m), f t) atTop _
  rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖)
    (fun m ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioo) hf.norm
    (fun m ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦ by
      by_cases h : t ∈ Ioo (a m) (1 - a m)
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (3 : ℝ) tendsto_natCast_atTop_atTop)
  have h1a_lim : Tendsto (fun m ↦ 1 - a m) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_lim
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ha_lim.eventually (gt_mem_nhds ht.1), h1a_lim.eventually (lt_mem_nhds ht.2)]
    with m h1 h2
  exact (Set.indicator_of_mem (s := Ioo (a m) (1 - a m)) ⟨h1, h2⟩ f).symm

/-- Nielsen MZV duality: for all $k, n \in \mathbb{N}$,
$\zeta(k + 2, \{1\}^n) = \zeta(n + 2, \{1\}^k)$. -/
theorem multipleZeta_cons_replicate_one_duality (k n : ℕ) :
    multipleZeta ((k + 2) :: List.replicate n 1) =
      multipleZeta ((n + 2) :: List.replicate k 1) := by
  rw [multipleZeta_cons_replicate_one_eq_integral k n,
    multipleZeta_cons_replicate_one_eq_integral n k]
  let f : ℝ → ℝ := fun t ↦ (-Real.log t) ^ k / (k.factorial : ℝ) *
    ((-Real.log (1 - t)) ^ (n + 1) / ((n + 1).factorial : ℝ)) / t
  let g : ℝ → ℝ := fun t ↦ (-Real.log t) ^ (k + 1) / ((k + 1).factorial : ℝ) *
    ((-Real.log (1 - t)) ^ n / (n.factorial : ℝ)) / (1 - t)
  let F : ℝ → ℝ := fun t ↦ (-Real.log t) ^ (k + 1) / ((k + 1).factorial : ℝ) *
    ((-Real.log (1 - t)) ^ (n + 1) / ((n + 1).factorial : ℝ))
  have himg : (fun t : ℝ ↦ 1 - t) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext y; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨x, ⟨h0, h1⟩, hy⟩ ↦ hy ▸ ⟨by linarith, by linarith⟩,
      fun ⟨h0, h1⟩ ↦ ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hd_sub : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun y : ℝ ↦ 1 - y) (-1) (Ioo 0 1) x := fun x _ ↦
    (((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)).hasDerivWithinAt
  have hchange : (∫ t in Ioo (0 : ℝ) 1, g t) =
      ∫ t in Ioo (0 : ℝ) 1,
        (-Real.log t) ^ n / (n.factorial : ℝ) *
          ((-Real.log (1 - t)) ^ (k + 1) / ((k + 1).factorial : ℝ)) / t := by
    nth_rw 2 [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd_sub
      (fun _ _ _ _ h ↦ by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only [smul_eq_mul, abs_neg, abs_one, one_mul, sub_sub_cancel]; dsimp only [g]; ring
  rw [← hchange]
  have hf_int : IntegrableOn f (Ioo 0 1) := integrableOn_duality_lhs k n
  have hg_int : IntegrableOn g (Ioo 0 1) := by
    have hbase := integrableOn_duality_lhs n k
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd_sub
      (fun _ _ _ _ h ↦ by linarith)] at hbase
    exact hbase.congr_fun (fun t _ ↦ by
      simp only [smul_eq_mul, abs_neg, abs_one, one_mul, sub_sub_cancel]; dsimp only [g]; ring)
      measurableSet_Ioo
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (g t - f t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hd_neg_log : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-(t⁻¹)) t :=
      (Real.hasDerivAt_log ht0).neg
    have hd1 : HasDerivAt (fun x : ℝ ↦ (-Real.log x) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (-((-Real.log t) ^ k / (k.factorial : ℝ) / t)) t := by
      refine ((hd_neg_log.pow (k + 1)).div_const _).congr_deriv ?_
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hk1, hfac, ht0]
    have hd2 : HasDerivAt (fun x : ℝ ↦ (-Real.log (1 - x)) ^ (n + 1) / ((n + 1).factorial : ℝ))
        ((-Real.log (1 - t)) ^ n / (n.factorial : ℝ) / (1 - t)) t := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
        ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hlog : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) (1 / (1 - t)) t :=
        (((Real.hasDerivAt_log h1t).comp t hsub).neg).congr_deriv (by field_simp [h1t])
      refine ((hlog.pow (n + 1)).div_const _).congr_deriv ?_
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hn1, hfac, h1t]
    refine (hd1.mul hd2).congr_deriv ?_; dsimp only [f, g]; ring
  let a : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 3)
  have hlim_sub : Tendsto (fun m : ℕ ↦ (∫ t in a m..(1 - a m), g t) -
      ∫ t in a m..(1 - a m), f t) atTop
      (𝓝 ((∫ t in Ioo (0 : ℝ) 1, g t) - ∫ t in Ioo (0 : ℝ) 1, f t)) :=
    (tendsto_setIntegral_Icc_Ioo hg_int).sub (tendsto_setIntegral_Icc_Ioo hf_int)
  have hlim_F : Tendsto (fun m : ℕ ↦ F (1 - a m) - F (a m)) atTop (𝓝 0) := by
    have ha_lim : Tendsto a atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ (3 : ℝ) tendsto_natCast_atTop_atTop))
        (Eventually.of_forall fun m ↦ Set.mem_Ioi.mpr (by dsimp only [a]; positivity))
    have hF0 : Tendsto (fun t : ℝ ↦ F t) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_neg_log_pow_mul_neg_log_one_sub_pow_zero (k + 1) (n + 1)
        (Nat.succ_pos n)).div_const (((k + 1).factorial : ℝ) * ((n + 1).factorial : ℝ))
      rw [zero_div] at h
      exact h.congr (fun t ↦ by dsimp only [F]; ring)
    have hF1 : Tendsto (fun t : ℝ ↦ F (1 - t)) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_neg_log_pow_mul_neg_log_one_sub_pow_zero (n + 1) (k + 1)
        (Nat.succ_pos k)).div_const (((k + 1).factorial : ℝ) * ((n + 1).factorial : ℝ))
      rw [zero_div] at h
      exact h.congr (fun t ↦ by dsimp only [F]; rw [sub_sub_cancel]; ring)
    simpa only [Function.comp_def, sub_zero] using (hF1.comp ha_lim).sub (hF0.comp ha_lim)
  have heq_m : ∀ m : ℕ, (∫ t in a m..(1 - a m), g t) - (∫ t in a m..(1 - a m), f t) =
      F (1 - a m) - F (a m) := fun m ↦ by
    have hm : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have ha0 : 0 < a m := by dsimp only [a]; positivity
    have hlt : a m < 1 - a m := by
      dsimp only [a]
      have h : 1 / ((m : ℝ) + 3) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
      linarith
    have hsub : Set.uIcc (a m) (1 - a m) ⊆ Ioo (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hlt.le]
      exact fun t ht ↦ ⟨ha0.trans_le ht.1, ht.2.trans_lt (by linarith)⟩
    have hf_m : IntervalIntegrable f volume (a m) (1 - a m) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
        (hf_int.mono_set (Set.Ioo_subset_Ioo ha0.le (by linarith)))
    have hg_m : IntervalIntegrable g volume (a m) (1 - a m) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
        (hg_int.mono_set (Set.Ioo_subset_Ioo ha0.le (by linarith)))
    rw [← intervalIntegral.integral_sub hg_m hf_m]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hF_deriv t (hsub ht)) (hg_m.sub hf_m)
  have hzero : (∫ t in Ioo (0 : ℝ) 1, g t) - (∫ t in Ioo (0 : ℝ) 1, f t) = 0 :=
    tendsto_nhds_unique hlim_sub (by simpa only [heq_m] using hlim_F)
  linarith

/-- Nielsen MZV duality in the $k \ge 2$ form:
$\zeta(k, \{1\}^n) = \zeta(n + 2, \{1\}^{k - 2})$. -/
theorem multipleZeta_duality_of_two_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    multipleZeta (k :: List.replicate n 1) =
      multipleZeta ((n + 2) :: List.replicate (k - 2) 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simpa only [Nat.add_sub_cancel] using multipleZeta_cons_replicate_one_duality m n

/-- Euler's identity: $\zeta(2, 1) = \zeta(3)$. -/
theorem multipleZeta_two_one_eq_three : multipleZeta [2, 1] = multipleZeta [3] := by
  simpa using multipleZeta_cons_replicate_one_duality 0 1

end NielsenDuality

end MultipleZeta
