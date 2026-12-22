module

public import PaperLib.Probability.BrownianMotion.TwoSidedWiener.Basic

/-!
# Stationary Ornstein–Uhlenbeck Process on Tempered Two-Sided Wiener Space

This module defines the stationary Ornstein–Uhlenbeck variable `PaperLib.ProbabilityTheory.ouVar`
on the full-measure shift-invariant tempered two-sided Wiener space
`PaperLib.ProbabilityTheory.TemperedWienerPath` and establishes its analytical and dynamical
properties:

1. **Tempered growth bounds and exponential integrability**:
   `TemperedWienerPath.exists_forall_abs_le_mul`, `TemperedWienerPath.exists_linear_bound`, and
   `TemperedWienerPath.integrableOn_exp_mul_Iic`.
2. **Stationary Ornstein–Uhlenbeck variable (`PaperLib.ProbabilityTheory.ouVar`)**:
   defined as `ouVar ω = - ∫ r in Set.Iic (0 : ℝ), Real.exp r * ω r`, with `ouVar_def`,
   `ouVar_zero`, and Borel measurability `measurable_ouVar` proved via compact-open continuity of
   finite-horizon truncations.
3. **Shift representation, path continuity, and pathwise Langevin identity**:
   `ouVar_temperedWienerShift_eq_sub_integral_Iic`, `ouVar_temperedWienerShift`,
   `continuous_ouVar_temperedWienerShift`, `measurable_ouVar_temperedWienerShift_uncurry`, and the
   pathwise integrated Langevin identity `ouVar_temperedWienerShift_sub_add_integral`.
4. **Sublinear growth, temperedness, and Cesàro limits**:
   `tendsto_ouVar_temperedWienerShift_div_atTop`, `tendsto_ouVar_temperedWienerShift_div_atBot`,
   `tendsto_exp_neg_mul_abs_ouVar_temperedWienerShift_atTop`,
   `tendsto_exp_mul_abs_ouVar_temperedWienerShift_atBot`,
   `tendsto_integral_ouVar_temperedWienerShift_div_atTop`, and
   `tendsto_integral_ouVar_temperedWienerShift_div_atBot`.
5. **Damped exponential tail integrals and tempered radius decay**:
   `integrableOn_exp_add_ouVar_Iic` and `tendsto_exp_neg_mul_integral_exp_ouVar_atTop`.
6. **Non-vacuity witness**:
   `negRampTwoSided`, `negRampTwoSided_apply`, `negRampTwoSided_mem_temperedWienerSet`,
   `negRampPath`, `negRampPath_def`, `negRampPath_apply`, `ouVar_negRampPath_lt_zero`, and
   `exists_ouVar_ne_zero`.

## Main declarations

* `TemperedWienerPath.exists_forall_abs_le_mul`, `TemperedWienerPath.exists_linear_bound`,
  `TemperedWienerPath.integrableOn_exp_mul_Iic`.
* `ouVar`, `ouVar_def`, `ouVar_zero`, `measurable_ouVar`.
* `ouVar_temperedWienerShift_eq_sub_integral_Iic`, `ouVar_temperedWienerShift`,
  `continuous_ouVar_temperedWienerShift`, `measurable_ouVar_temperedWienerShift_uncurry`,
  `ouVar_temperedWienerShift_sub_add_integral`.
* `tendsto_ouVar_temperedWienerShift_div_atTop`, `tendsto_ouVar_temperedWienerShift_div_atBot`,
  `tendsto_exp_neg_mul_abs_ouVar_temperedWienerShift_atTop`,
  `tendsto_exp_mul_abs_ouVar_temperedWienerShift_atBot`,
  `tendsto_integral_ouVar_temperedWienerShift_div_atTop`,
  `tendsto_integral_ouVar_temperedWienerShift_div_atBot`.
* `integrableOn_exp_add_ouVar_Iic`, `tendsto_exp_neg_mul_integral_exp_ouVar_atTop`.
* `negRampTwoSided`, `negRampTwoSided_apply`, `negRampTwoSided_mem_temperedWienerSet`,
  `negRampPath`, `negRampPath_def`, `negRampPath_apply`, `ouVar_negRampPath_lt_zero`,
  `exists_ouVar_ne_zero`.

## References

* Anhui Gu, Yangrong Li, *Sufficient Criteria for Existence of Pullback Attractors for
  Stochastic Lattice Dynamical Systems with Deterministic Non-autonomous Terms*, arXiv:1404.0488
  (2014) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Tempered Sublinear-Growth Bounds and Exponential Integrability -/

private lemma exists_forall_abs_le_mul_of_tendsto_div {f : ℝ → ℝ}
    (hf_top : Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 0))
    (hf_bot : Tendsto (fun t : ℝ ↦ f t / t) atBot (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, M ≤ |t| → |f t| ≤ ε * |t| := by
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hf_top ε hε
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hf_bot ε hε)
  refine ⟨max 1 (max R₁ (-R₂)), le_max_left _ _, fun t ht ↦ ?_⟩
  have ht_pos : 0 < |t| := by linarith [le_max_left (1 : ℝ) (max R₁ (-R₂))]
  have hdiv : |f t / t| < ε := by
    rcases le_or_gt 0 t with h0 | h0
    · have hR : R₁ ≤ t := by
        linarith [abs_of_nonneg h0, le_max_right (1 : ℝ) (max R₁ (-R₂)), le_max_left R₁ (-R₂)]
      simpa only [Real.dist_eq, sub_zero] using hR₁ t hR
    · have hR : t ≤ R₂ := by
        linarith [abs_of_neg h0, le_max_right (1 : ℝ) (max R₁ (-R₂)), le_max_right R₁ (-R₂)]
      simpa only [Real.dist_eq, sub_zero] using hR₂ t hR
  rw [abs_div, div_lt_iff₀ ht_pos] at hdiv
  exact hdiv.le

private lemma exists_const_add_mul_abs_le_of_tendsto_div {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_top : Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 0))
    (hf_bot : Tendsto (fun t : ℝ ↦ f t / t) atBot (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |f t| ≤ C + ε * |t| := by
  obtain ⟨M, _, hMb⟩ := exists_forall_abs_le_mul_of_tendsto_div hf_top hf_bot hε
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.continuousOn (s := Set.Icc (-M) M))
  refine ⟨max K 0, le_max_right _ _, fun t ↦ ?_⟩
  rcases le_or_gt M |t| with h | h
  · exact (hMb t h).trans (le_add_of_nonneg_left (le_max_right K 0))
  · have ht_mem : t ∈ Set.Icc (-M) M := abs_le.mp h.le
    have hKt : |f t| ≤ K := by simpa only [Real.norm_eq_abs] using hK t ht_mem
    exact hKt.trans ((le_max_left K 0).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le (abs_nonneg t))))

namespace TemperedWienerPath

/-- Every tempered Wiener path eventually grows slower than any prescribed linear slope `ε > 0`
for `|t| ≥ M` with `M ≥ 1`. -/
theorem exists_forall_abs_le_mul (ω : TemperedWienerPath) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, M ≤ |t| → |ω t| ≤ ε * |t| := by
  obtain ⟨htop, hbot⟩ := mem_temperedWienerSet_iff.mp ω.mem_temperedWienerSet'
  exact exists_forall_abs_le_mul_of_tendsto_div htop hbot hε

/-- Every tempered Wiener path satisfies a global linear growth bound `|ω t| ≤ C * (1 + |t|)`. -/
theorem exists_linear_bound (ω : TemperedWienerPath) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |ω t| ≤ C * (1 + |t|) := by
  obtain ⟨M, _, hMb⟩ := ω.exists_forall_abs_le_mul one_pos
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((map_continuous ω).continuousOn (s := Set.Icc (-M) M))
  refine ⟨max 1 (max K 0), le_trans zero_le_one (le_max_left _ _), fun t ↦ ?_⟩
  have h1C : 1 ≤ max 1 (max K 0) := le_max_left _ _
  have hKC : K ≤ max 1 (max K 0) := (le_max_left K 0).trans (le_max_right _ _)
  rcases le_or_gt M |t| with h | h
  · have h1 : |ω t| ≤ |t| := by simpa only [one_mul] using hMb t h
    have h2 : |t| ≤ 1 + |t| := le_add_of_nonneg_left zero_le_one
    have h3 : 1 + |t| ≤ max 1 (max K 0) * (1 + |t|) :=
      le_mul_of_one_le_left (by positivity) h1C
    exact h1.trans (h2.trans h3)
  · have hKt : |ω t| ≤ K := by
      simpa only [Real.norm_eq_abs] using hK t (abs_le.mp h.le)
    have h3 : max 1 (max K 0) ≤ max 1 (max K 0) * (1 + |t|) :=
      le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t])
    exact hKt.trans (hKC.trans h3)

/-- On every half-line `Set.Iic T`, the exponentially weighted path `r ↦ Real.exp r * ω r` is
Lebesgue integrable. -/
theorem integrableOn_exp_mul_Iic (ω : TemperedWienerPath) (T : ℝ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp r * ω r) (Set.Iic T) volume := by
  obtain ⟨C, hC, hCb⟩ := ω.exists_linear_bound
  let K : ℝ := C * max 2 (Real.exp (T / 2) * (1 + max T 0))
  have hdom : IntegrableOn (fun r : ℝ ↦ K * Real.exp ((1 / 2 : ℝ) * r)) (Set.Iic T) volume :=
    (_root_.integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) T).const_mul K
  refine hdom.mono' (Real.continuous_exp.mul (map_continuous ω)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun r (hr : r ≤ T) ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos r)]
  have hbound : Real.exp r * (1 + |r|) ≤
      max 2 (Real.exp (T / 2) * (1 + max T 0)) * Real.exp ((1 / 2 : ℝ) * r) := by
    rcases le_or_gt r 0 with hr0 | hr0
    · have hexp_lin : 1 + |r| ≤ 2 * Real.exp (-r / 2) := by
        have h1 : 1 + (-r) / 2 ≤ Real.exp ((-r) / 2) := by
          linarith [Real.add_one_le_exp ((-r) / 2)]
        rw [abs_of_nonpos hr0]; linarith
      have hexp_eq : Real.exp r * Real.exp (-r / 2) = Real.exp ((1 / 2 : ℝ) * r) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul : Real.exp r * (1 + |r|) ≤ 2 * Real.exp ((1 / 2 : ℝ) * r) := by
        rw [← hexp_eq]
        linarith [mul_le_mul_of_nonneg_left hexp_lin (Real.exp_pos r).le]
      exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hr_le : |r| ≤ max T 0 := by rw [abs_of_pos hr0]; exact hr.trans (le_max_left T 0)
      have hexp_le : Real.exp (r / 2) ≤ Real.exp (T / 2) := Real.exp_le_exp.mpr (by linarith)
      have hexp_split : Real.exp r = Real.exp (r / 2) * Real.exp ((1 / 2 : ℝ) * r) := by
        rw [← Real.exp_add]; congr 1; ring
      have hprod : Real.exp (r / 2) * (1 + |r|) ≤ Real.exp (T / 2) * (1 + max T 0) :=
        mul_le_mul hexp_le (by linarith) (by positivity) (Real.exp_pos _).le
      have h1 : Real.exp r * (1 + |r|) ≤
          (Real.exp (T / 2) * (1 + max T 0)) * Real.exp ((1 / 2 : ℝ) * r) := by
        rw [hexp_split, mul_right_comm]
        exact mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  calc Real.exp r * |ω r| ≤ C * (Real.exp r * (1 + |r|)) := by
        nlinarith [hCb r, Real.exp_pos r]
    _ ≤ K * Real.exp ((1 / 2 : ℝ) * r) := by
        simpa [K, mul_assoc] using mul_le_mul_of_nonneg_left hbound hC

end TemperedWienerPath

/-! ### 2. Stationary Ornstein–Uhlenbeck Variable -/

private lemma tempered_zero_apply (r : ℝ) : (0 : TemperedWienerPath) r = 0 := rfl

/-- Stationary Ornstein–Uhlenbeck random variable on `TemperedWienerPath`, defined pathwise by
`ouVar ω = - ∫ r in Set.Iic (0 : ℝ), Real.exp r * ω r` (integrating by parts the formal
stochastic integral `∫_{-∞}^0 e^r dω(r)`). -/
noncomputable def ouVar (ω : TemperedWienerPath) : ℝ :=
  - ∫ r in Set.Iic (0 : ℝ), Real.exp r * ω r

/-- Definitional expansion of `PaperLib.ProbabilityTheory.ouVar`. -/
theorem ouVar_def (ω : TemperedWienerPath) :
    ouVar ω = - ∫ r in Set.Iic (0 : ℝ), Real.exp r * ω r := by rfl

/-- The stationary Ornstein–Uhlenbeck variable vanishes on the zero path. -/
@[simp, grind =]
theorem ouVar_zero : ouVar 0 = 0 := by
  simp [ouVar_def, tempered_zero_apply]

private lemma continuous_trunc_integral (n : ℕ) :
    Continuous (fun g : C(ℝ, ℝ) ↦ ∫ r in (-(n : ℝ))..0, Real.exp r * g r) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let δ : ℝ := ε / ((n : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε hn_pos
  have hU : TendstoUniformlyOn (fun (g : C(ℝ, ℝ)) (x : ℝ) ↦ g x) g₀ (𝓝 g₀)
      (Set.Icc (-(n : ℝ)) 0) :=
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp tendsto_id)
      (Set.Icc (-(n : ℝ)) 0) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU δ hδ] with g hg
  have hi_g : IntervalIntegrable (fun r : ℝ ↦ Real.exp r * g r) volume (-(n : ℝ)) 0 :=
    (Real.continuous_exp.mul (map_continuous g)).intervalIntegrable _ _
  have hi_g₀ : IntervalIntegrable (fun r : ℝ ↦ Real.exp r * g₀ r) volume (-(n : ℝ)) 0 :=
    (Real.continuous_exp.mul (map_continuous g₀)).intervalIntegrable _ _
  have hsub : (∫ r in (-(n : ℝ))..0, Real.exp r * g r) -
      ∫ r in (-(n : ℝ))..0, Real.exp r * g₀ r =
      ∫ r in (-(n : ℝ))..0, Real.exp r * (g r - g₀ r) := by
    rw [← intervalIntegral.integral_sub hi_g hi_g₀]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    ring
  rw [Real.dist_eq, hsub]
  have hnorm : ‖∫ r in (-(n : ℝ))..0, Real.exp r * (g r - g₀ r)‖ ≤ δ * |0 - (-(n : ℝ))| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
    rw [Set.uIoc_of_le (by linarith : -(n : ℝ) ≤ 0)] at hr
    have hr_mem : r ∈ Set.Icc (-(n : ℝ)) 0 := Set.Ioc_subset_Icc_self hr
    have hdist : |g r - g₀ r| < δ := by
      simpa only [Real.dist_eq, abs_sub_comm] using hg r hr_mem
    have hexp : Real.exp r ≤ 1 := Real.exp_le_one_iff.mpr hr_mem.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos r)]
    calc
      Real.exp r * |g r - g₀ r| ≤ 1 * |g r - g₀ r| :=
        mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
      _ = |g r - g₀ r| := one_mul _
      _ ≤ δ := hdist.le
  have hlen : |0 - (-(n : ℝ))| = (n : ℝ) := by
    rw [sub_neg_eq_add, zero_add, abs_of_nonneg (Nat.cast_nonneg n)]
  rw [Real.norm_eq_abs, hlen] at hnorm
  have hlt : δ * (n : ℝ) < ε := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn_pos]
    nlinarith
  exact hnorm.trans_lt hlt

/-- The stationary Ornstein–Uhlenbeck variable `ouVar : TemperedWienerPath → ℝ` is Borel
measurable. -/
@[fun_prop]
theorem measurable_ouVar : Measurable ouVar := by
  let f : ℕ → TemperedWienerPath → ℝ :=
    fun n ω ↦ - ∫ r in (-(n : ℝ))..0, Real.exp r * ω r
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    ((continuous_trunc_integral n).comp
      (TwoSidedWienerPath.continuous_toContinuousMap.comp
        TemperedWienerPath.continuous_toTwoSided)).neg.measurable
  refine measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have h_bot : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hlim := (intervalIntegral_tendsto_integral_Iic 0
    (ω.integrableOn_exp_mul_Iic 0) h_bot).neg
  simpa only [f, ouVar_def] using hlim

/-! ### 3. Shift Representation, Path Continuity, and Pathwise Langevin Identity -/

private lemma setIntegral_Iic_comp_add_right (f : ℝ → ℝ) (b t : ℝ) :
    ∫ r in Set.Iic b, f (r + t) = ∫ u in Set.Iic (b + t), f u := by
  have h_emb : MeasurableEmbedding (fun x : ℝ ↦ x + t) :=
    (Homeomorph.addRight t).isClosedEmbedding.measurableEmbedding
  have h_pre : (fun x : ℝ ↦ x + t) ⁻¹' Set.Iic (b + t) = Set.Iic b := by
    ext x
    simp
  rw [← h_pre, ← h_emb.setIntegral_map, map_add_right_eq_self]

private lemma integrableOn_exp_mul_shift_Iic (ω : TemperedWienerPath) (t : ℝ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp r * ω (r + t)) (Set.Iic (0 : ℝ)) volume := by
  have h_emb : MeasurableEmbedding (fun x : ℝ ↦ x + t) :=
    (Homeomorph.addRight t).isClosedEmbedding.measurableEmbedding
  have h_pre : (fun x : ℝ ↦ x + t) ⁻¹' Set.Iic t = Set.Iic (0 : ℝ) := by
    ext x
    simp
  have h_int : IntegrableOn (fun r : ℝ ↦ Real.exp (r + t) * ω (r + t))
      (Set.Iic (0 : ℝ)) volume := by
    rw [← h_pre]
    change IntegrableOn ((fun u : ℝ ↦ Real.exp u * ω u) ∘ (fun x : ℝ ↦ x + t))
      ((fun x : ℝ ↦ x + t) ⁻¹' Set.Iic t) volume
    rw [← h_emb.integrableOn_map_iff, map_add_right_eq_self]
    exact ω.integrableOn_exp_mul_Iic t
  have hexp_eq : ∀ r : ℝ, Real.exp r = Real.exp (-t) * Real.exp (r + t) := fun r ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have h_eq : (fun r : ℝ ↦ Real.exp r * ω (r + t)) =
      fun r : ℝ ↦ Real.exp (-t) * (Real.exp (r + t) * ω (r + t)) := by
    ext r; rw [hexp_eq r]; ring
  rw [h_eq]
  exact h_int.const_mul (Real.exp (-t))

/-- Half-line integral representation of the shifted Ornstein–Uhlenbeck variable:
`ouVar (temperedWienerShift t ω) = ω t - Real.exp (-t) * ∫ u in Set.Iic t, Real.exp u * ω u`. -/
theorem ouVar_temperedWienerShift_eq_sub_integral_Iic (t : ℝ) (ω : TemperedWienerPath) :
    ouVar (temperedWienerShift t ω) =
      ω t - Real.exp (-t) * ∫ u in Set.Iic t, Real.exp u * ω u := by
  rw [ouVar_def]
  have hcongr : ∫ r in Set.Iic (0 : ℝ), Real.exp r * temperedWienerShift t ω r =
      ∫ r in Set.Iic (0 : ℝ), (Real.exp r * ω (r + t) - Real.exp r * ω t) := by
    refine setIntegral_congr_fun measurableSet_Iic fun r _ ↦ ?_
    rw [temperedWienerShift_apply]; ring
  rw [hcongr, integral_sub (integrableOn_exp_mul_shift_Iic ω t)
    ((integrableOn_exp_Iic 0).mul_const (ω t)),
    integral_mul_const, integral_exp_Iic_zero, one_mul]
  have hshift : ∫ r in Set.Iic (0 : ℝ), Real.exp r * ω (r + t) =
      Real.exp (-t) * ∫ u in Set.Iic t, Real.exp u * ω u := by
    have heq : (fun r : ℝ ↦ Real.exp r * ω (r + t)) =
        fun r : ℝ ↦ Real.exp (-t) * (Real.exp (r + t) * ω (r + t)) := by
      ext r
      have hexp : Real.exp r = Real.exp (-t) * Real.exp (r + t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [heq, integral_const_mul, setIntegral_Iic_comp_add_right (fun u ↦ Real.exp u * ω u) 0 t,
      zero_add]
  rw [hshift]; ring

/-- Exact shift formula for `ouVar`: `ouVar (temperedWienerShift t ω) = ω t + Real.exp (-t) *
ouVar ω - Real.exp (-t) * ∫ u in 0..t, Real.exp u * ω u`. -/
theorem ouVar_temperedWienerShift (t : ℝ) (ω : TemperedWienerPath) :
    ouVar (temperedWienerShift t ω) =
      ω t + Real.exp (-t) * ouVar ω - Real.exp (-t) * ∫ u in (0 : ℝ)..t, Real.exp u * ω u := by
  rw [ouVar_temperedWienerShift_eq_sub_integral_Iic]
  have hsplit := intervalIntegral.integral_Iic_sub_Iic
    (ω.integrableOn_exp_mul_Iic 0) (ω.integrableOn_exp_mul_Iic t)
  have hIic : ∫ u in Set.Iic t, Real.exp u * ω u =
      -ouVar ω + ∫ u in (0 : ℝ)..t, Real.exp u * ω u := by
    rw [ouVar_def]; linarith
  rw [hIic]; ring

/-- For every `ω : TemperedWienerPath`, the shifted Ornstein–Uhlenbeck trajectory
`t ↦ ouVar (temperedWienerShift t ω)` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_ouVar_temperedWienerShift (ω : TemperedWienerPath) :
    Continuous (fun t : ℝ ↦ ouVar (temperedWienerShift t ω)) := by
  have heq : (fun t : ℝ ↦ ouVar (temperedWienerShift t ω)) =
      fun t : ℝ ↦ ω t + Real.exp (-t) * ouVar ω -
        Real.exp (-t) * ∫ u in (0 : ℝ)..t, Real.exp u * ω u := by
    ext t; exact ouVar_temperedWienerShift t ω
  rw [heq]
  have hcont_int : Continuous (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, Real.exp u * ω u) :=
    (intervalIntegral.differentiable_integral_of_continuous
      (Real.continuous_exp.mul (map_continuous ω))).continuous
  exact ((map_continuous ω).add
    ((Real.continuous_exp.comp continuous_neg).mul continuous_const)).sub
    ((Real.continuous_exp.comp continuous_neg).mul hcont_int)

/-- Joint Borel measurability of `(t, ω) ↦ ouVar (temperedWienerShift t ω)`. -/
@[fun_prop]
theorem measurable_ouVar_temperedWienerShift_uncurry :
    Measurable (fun p : ℝ × TemperedWienerPath ↦ ouVar (temperedWienerShift p.1 p.2)) :=
  measurable_ouVar.comp measurable_temperedWienerShift_uncurry

/-- **Pathwise integrated Langevin equation**: for every `t : ℝ` and `ω : TemperedWienerPath`,
`ouVar (temperedWienerShift t ω) - ouVar ω + ∫ s in (0 : ℝ)..t,
ouVar (temperedWienerShift s ω) = ω t`. -/
theorem ouVar_temperedWienerShift_sub_add_integral (t : ℝ) (ω : TemperedWienerPath) :
    ouVar (temperedWienerShift t ω) - ouVar ω +
      ∫ s in (0 : ℝ)..t, ouVar (temperedWienerShift s ω) = ω t := by
  let H : ℝ → ℝ := fun s ↦ Real.exp (-s) * ∫ u in (0 : ℝ)..s, Real.exp u * ω u
  have hcont_f : Continuous (fun u : ℝ ↦ Real.exp u * ω u) :=
    Real.continuous_exp.mul (map_continuous ω)
  have hderiv_H : ∀ s : ℝ, HasDerivAt H (ω s - H s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, Real.exp u * ω u)
        (Real.exp s * ω s) s :=
      (hcont_f.integral_hasStrictDerivAt 0 s).hasDerivAt
    have hprod := h1.mul h2
    have hval : (-Real.exp (-s)) * (∫ u in (0 : ℝ)..s, Real.exp u * ω u) +
        Real.exp (-s) * (Real.exp s * ω s) = ω s - H s := by
      have hexp : Real.exp (-s) * Real.exp s = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        (-Real.exp (-s)) * (∫ u in (0 : ℝ)..s, Real.exp u * ω u) +
            Real.exp (-s) * (Real.exp s * ω s)
            = (Real.exp (-s) * Real.exp s) * ω s - H s := by dsimp [H]; ring
        _ = ω s - H s := by rw [hexp, one_mul]
    exact hval ▸ hprod
  have hcont_H : Continuous H :=
    (Real.continuous_exp.comp continuous_neg).mul
      (intervalIntegral.differentiable_integral_of_continuous hcont_f).continuous
  have hint_H' : IntervalIntegrable (fun s : ℝ ↦ ω s - H s) volume 0 t :=
    ((map_continuous ω).sub hcont_H).intervalIntegrable 0 t
  have h_int_H' : ∫ s in (0 : ℝ)..t, (ω s - H s) = H t := by
    have h0 : H 0 = 0 := by simp [H]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_H s) hint_H', h0, sub_zero]
  have hint_exp : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s) * ouVar ω) volume 0 t :=
    ((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable 0 t
  have h_int_exp : ∫ s in (0 : ℝ)..t, Real.exp (-s) * ouVar ω = (1 - Real.exp (-t)) * ouVar ω := by
    have hderiv_e : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-s)) s := by
      intro s
      simpa using (hasDerivAt_neg s).exp.fun_neg
    have hint_e : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s)) volume 0 t :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_e s) hint_e]
    simp only [neg_zero, Real.exp_zero]
    ring
  have hcongr : ∫ s in (0 : ℝ)..t, ouVar (temperedWienerShift s ω) =
      ∫ s in (0 : ℝ)..t, ((ω s - H s) + Real.exp (-s) * ouVar ω) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [ouVar_temperedWienerShift s ω]
    dsimp [H]
    ring
  rw [hcongr, intervalIntegral.integral_add hint_H' hint_exp, h_int_H', h_int_exp,
    ouVar_temperedWienerShift t ω]
  dsimp [H]
  ring

/-! ### 4. Sublinear Growth, Temperedness, and Cesàro Limits -/

private lemma integrableOn_exp_mul_neg_Iic {t : ℝ} (ht : t ≤ 0) :
    IntegrableOn (fun u : ℝ ↦ Real.exp u * (-u)) (Set.Iic t) volume := by
  have hdom : IntegrableOn (fun u : ℝ ↦ 2 * Real.exp ((1 / 2 : ℝ) * u)) (Set.Iic t) volume :=
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) t).const_mul 2
  refine hdom.mono' (Real.continuous_exp.mul continuous_neg).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun u (hu : u ≤ t) ↦ ?_)
  have hu0 : u ≤ 0 := hu.trans ht
  have h1 : -u ≤ 2 * Real.exp (-u / 2) := by
    linarith [Real.add_one_le_exp ((-u) / 2)]
  have hexp : Real.exp u * Real.exp (-u / 2) = Real.exp ((1 / 2 : ℝ) * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos u), abs_of_nonneg (neg_nonneg.mpr hu0)]
  calc
    Real.exp u * (-u) ≤ Real.exp u * (2 * Real.exp (-u / 2)) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    _ = 2 * (Real.exp u * Real.exp (-u / 2)) := by ring
    _ = 2 * Real.exp ((1 / 2 : ℝ) * u) := by rw [hexp]

private lemma integral_exp_mul_neg_Iic {t : ℝ} (ht : t ≤ 0) :
    ∫ u in Set.Iic t, Real.exp u * (-u) = Real.exp t * (1 - t) := by
  have hderiv : ∀ u ∈ Set.Iic t,
      HasDerivAt (fun x : ℝ ↦ Real.exp x * (1 - x)) (Real.exp u * (-u)) u := by
    intro u _
    have hd := (Real.hasDerivAt_exp u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
    have heq : Real.exp u * (1 - u) + Real.exp u * (0 - 1) = Real.exp u * (-u) := by ring
    exact heq ▸ hd
  have hbot : Tendsto (fun u : ℝ ↦ Real.exp u * (1 - u)) atBot (𝓝 0) := by
    have hpow : Tendsto (fun u : ℝ ↦ (-u) ^ 1 * Real.exp (-(-u))) atBot (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop
    have hsum : Tendsto (fun u : ℝ ↦ Real.exp u + (-u) ^ 1 * Real.exp (-(-u))) atBot (𝓝 (0 + 0)) :=
      Real.tendsto_exp_atBot.add hpow
    rw [add_zero] at hsum
    refine hsum.congr fun u ↦ ?_
    rw [pow_one, neg_neg]
    ring
  rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_mul_neg_Iic ht) hbot,
    sub_zero]

/-- Sublinear growth of the shifted Ornstein–Uhlenbeck trajectory as `t → +∞`:
`ouVar (temperedWienerShift t ω) / t → 0`. -/
theorem tendsto_ouVar_temperedWienerShift_div_atTop (ω : TemperedWienerPath) :
    Tendsto (fun t : ℝ ↦ ouVar (temperedWienerShift t ω) / t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM, hMb⟩ := ω.exists_forall_abs_le_mul (by positivity : 0 < ε / 4)
  let I_M : ℝ := |∫ u in Set.Iic M, Real.exp u * ω u|
  have hlim_I : Tendsto (fun t : ℝ ↦ Real.exp (-t) * I_M / t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t) * I_M) atTop (𝓝 (0 * I_M)) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const I_M
    rw [zero_mul] at h1
    exact h1.div_atTop tendsto_id
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hlim_I (ε / 4) (by positivity)
  refine ⟨max M T₁, fun t ht ↦ ?_⟩
  have hMt : M ≤ t := (le_max_left M T₁).trans ht
  have hT₁t : T₁ ≤ t := (le_max_right M T₁).trans ht
  have ht_pos : 0 < t := by linarith
  have h_eq := ouVar_temperedWienerShift_eq_sub_integral_Iic t ω
  have h_split := intervalIntegral.integral_Iic_sub_Iic
    (ω.integrableOn_exp_mul_Iic M) (ω.integrableOn_exp_mul_Iic t)
  have h_Iic : ∫ u in Set.Iic t, Real.exp u * ω u =
      (∫ u in Set.Iic M, Real.exp u * ω u) + ∫ u in M..t, Real.exp u * ω u := by
    linarith
  have h_int_M_t : |∫ u in M..t, Real.exp u * ω u| ≤ (ε / 4) * t * Real.exp t := by
    have h_mono : ∫ u in M..t, ‖Real.exp u * ω u‖ ≤
        ∫ u in M..t, ((ε / 4) * t) * Real.exp u := by
      refine intervalIntegral.integral_mono_on hMt ?_ ?_ fun u hu ↦ ?_
      · exact (Real.continuous_exp.mul (map_continuous ω)).norm.intervalIntegrable M t
      · exact (continuous_const.mul Real.continuous_exp).intervalIntegrable M t
      · have hu_abs : M ≤ |u| := by
          have hu_pos : 0 ≤ u := by linarith [hu.1]
          rw [abs_of_nonneg hu_pos]
          exact hu.1
        have hωu : |ω u| ≤ (ε / 4) * |u| := hMb u hu_abs
        have hu_pos : 0 ≤ u := by linarith [hu.1]
        rw [abs_of_nonneg hu_pos] at hωu
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos u)]
        calc
          Real.exp u * |ω u| ≤ Real.exp u * ((ε / 4) * u) :=
            mul_le_mul_of_nonneg_left hωu (Real.exp_pos u).le
          _ ≤ Real.exp u * ((ε / 4) * t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu.2 (by positivity))
              (Real.exp_pos u).le
          _ = ((ε / 4) * t) * Real.exp u := by ring
    have h_eval : ∫ u in M..t, ((ε / 4) * t) * Real.exp u =
        ((ε / 4) * t) * (Real.exp t - Real.exp M) := by
      rw [intervalIntegral.integral_const_mul, integral_exp]
    have h_norm := intervalIntegral.norm_integral_le_integral_norm hMt
      (f := fun u : ℝ ↦ Real.exp u * ω u) (μ := volume)
    rw [Real.norm_eq_abs] at h_norm
    have h_le_exp : ((ε / 4) * t) * (Real.exp t - Real.exp M) ≤ ((ε / 4) * t) * Real.exp t :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos M).le) (by positivity)
    refine h_norm.trans (h_mono.trans (h_eval.symm ▸ h_le_exp))
  have h1 : |ω t / t| ≤ ε / 4 := by
    have hωt : |ω t| ≤ (ε / 4) * t := by
      simpa only [abs_of_pos ht_pos] using hMb t (by rwa [abs_of_pos ht_pos])
    rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
    exact hωt
  have h2 : |Real.exp (-t) * (∫ u in Set.Iic M, Real.exp u * ω u) / t| ≤ ε / 4 := by
    have hT := hT₁ t hT₁t
    rw [Real.dist_eq, sub_zero] at hT
    simpa only [I_M, abs_div, abs_mul, abs_abs] using hT.le
  have h3 : |Real.exp (-t) * (∫ u in M..t, Real.exp u * ω u) / t| ≤ ε / 4 := by
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos (-t)), abs_of_pos ht_pos, div_le_iff₀ ht_pos]
    calc Real.exp (-t) * |∫ u in M..t, Real.exp u * ω u|
        ≤ Real.exp (-t) * ((ε / 4) * t * Real.exp t) :=
          mul_le_mul_of_nonneg_left h_int_M_t (Real.exp_pos (-t)).le
      _ = (ε / 4) * t * (Real.exp (-t) * Real.exp t) := by ring
      _ = (ε / 4) * t := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_decomp : ouVar (temperedWienerShift t ω) / t =
      ω t / t - Real.exp (-t) * (∫ u in Set.Iic M, Real.exp u * ω u) / t -
        Real.exp (-t) * (∫ u in M..t, Real.exp u * ω u) / t := by
    rw [h_eq, h_Iic]; ring
  rw [Real.dist_eq, sub_zero, h_decomp]
  linarith [abs_sub (ω t / t - Real.exp (-t) * (∫ u in Set.Iic M, Real.exp u * ω u) / t)
      (Real.exp (-t) * (∫ u in M..t, Real.exp u * ω u) / t),
    abs_sub (ω t / t) (Real.exp (-t) * (∫ u in Set.Iic M, Real.exp u * ω u) / t)]

/-- Sublinear growth of the shifted Ornstein–Uhlenbeck trajectory as `t → -∞`:
`ouVar (temperedWienerShift t ω) / t → 0`. -/
theorem tendsto_ouVar_temperedWienerShift_div_atBot (ω : TemperedWienerPath) :
    Tendsto (fun t : ℝ ↦ ouVar (temperedWienerShift t ω) / t) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM, hMb⟩ := ω.exists_forall_abs_le_mul (by positivity : 0 < ε / 4)
  refine eventually_atBot.mpr ⟨-M, fun t ht ↦ ?_⟩
  have ht_neg : t < 0 := by linarith
  have ht_abs : |t| = -t := abs_of_neg ht_neg
  have hMt : M ≤ |t| := by rw [ht_abs]; linarith
  have h_eq := ouVar_temperedWienerShift_eq_sub_integral_Iic t ω
  have h_int_bound : |∫ u in Set.Iic t, Real.exp u * ω u| ≤
      (ε / 4) * (Real.exp t * (1 - t)) := by
    have h_norm := norm_integral_le_integral_norm (f := fun u : ℝ ↦ Real.exp u * ω u)
      (μ := volume.restrict (Set.Iic t))
    rw [Real.norm_eq_abs] at h_norm
    have h_mono : ∫ u in Set.Iic t, ‖Real.exp u * ω u‖ ≤
        ∫ u in Set.Iic t, (ε / 4) * (Real.exp u * (-u)) := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Iic fun u (hu : u ≤ t) ↦ ?_
      · exact (ω.integrableOn_exp_mul_Iic t).norm
      · exact (integrableOn_exp_mul_neg_Iic ht_neg.le).const_mul (ε / 4)
      · have hu_neg : u < 0 := hu.trans_lt ht_neg
        have hu_abs : |u| = -u := abs_of_neg hu_neg
        have hMu : M ≤ |u| := by rw [hu_abs]; linarith
        have hωu : |ω u| ≤ (ε / 4) * (-u) := by simpa only [hu_abs] using hMb u hMu
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos u)]
        calc
          Real.exp u * |ω u| ≤ Real.exp u * ((ε / 4) * (-u)) :=
            mul_le_mul_of_nonneg_left hωu (Real.exp_pos u).le
          _ = (ε / 4) * (Real.exp u * (-u)) := by ring
    have h_eval : ∫ u in Set.Iic t, (ε / 4) * (Real.exp u * (-u)) =
        (ε / 4) * (Real.exp t * (1 - t)) := by
      rw [integral_const_mul, integral_exp_mul_neg_Iic ht_neg.le]
    exact h_norm.trans (h_mono.trans h_eval.le)
  have h_second : Real.exp (-t) * |∫ u in Set.Iic t, Real.exp u * ω u| ≤ (ε / 2) * (-t) := by
    calc
      Real.exp (-t) * |∫ u in Set.Iic t, Real.exp u * ω u|
          ≤ Real.exp (-t) * ((ε / 4) * (Real.exp t * (1 - t))) :=
        mul_le_mul_of_nonneg_left h_int_bound (Real.exp_pos (-t)).le
      _ = (ε / 4) * (1 - t) * (Real.exp (-t) * Real.exp t) := by ring
      _ = (ε / 4) * (1 - t) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (ε / 4) * (2 * (-t)) := by nlinarith
      _ = (ε / 2) * (-t) := by ring
  have hωt : |ω t| ≤ (ε / 4) * (-t) := by
    simpa only [ht_abs] using hMb t hMt
  have h_tot : |ouVar (temperedWienerShift t ω)| ≤ (3 * ε / 4) * (-t) := by
    rw [h_eq]
    calc
      |ω t - Real.exp (-t) * ∫ u in Set.Iic t, Real.exp u * ω u|
          ≤ |ω t| + |Real.exp (-t) * ∫ u in Set.Iic t, Real.exp u * ω u| := abs_sub _ _
      _ = |ω t| + Real.exp (-t) * |∫ u in Set.Iic t, Real.exp u * ω u| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
      _ ≤ (ε / 4) * (-t) + (ε / 2) * (-t) := add_le_add hωt h_second
      _ = (3 * ε / 4) * (-t) := by ring
  rw [Real.dist_eq, sub_zero, abs_div, ht_abs, div_lt_iff₀ (by linarith : 0 < -t)]
  nlinarith

/-- Forward exponential temperedness: for every `γ > 0`,
`Real.exp (-γ * t) * |ouVar (temperedWienerShift t ω)| → 0` as `t → +∞`. -/
theorem tendsto_exp_neg_mul_abs_ouVar_temperedWienerShift_atTop
    (ω : TemperedWienerPath) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * |ouVar (temperedWienerShift t ω)|) atTop (𝓝 0) := by
  have h_exp : Tendsto (fun t : ℝ ↦ (1 / γ) * ((γ * t) ^ 1 * Real.exp (-(γ * t)))) atTop
      (𝓝 ((1 / γ) * 0)) :=
    tendsto_const_nhds.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hγ))
  rw [mul_zero] at h_exp
  have h_prod : Tendsto (fun t : ℝ ↦
      ((1 / γ) * ((γ * t) ^ 1 * Real.exp (-(γ * t)))) *
        |ouVar (temperedWienerShift t ω) / t|) atTop (𝓝 (0 * 0)) :=
    h_exp.mul (by simpa only [abs_zero] using (tendsto_ouVar_temperedWienerShift_div_atTop ω).abs)
  rw [mul_zero] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop (1 : ℝ)] with t (ht : 1 ≤ t)
  have ht_pos : 0 < t := by linarith
  rw [pow_one, abs_div, abs_of_pos ht_pos]
  field_simp [hγ.ne', ht_pos.ne']

/-- Backward exponential temperedness: for every `γ > 0`,
`Real.exp (γ * t) * |ouVar (temperedWienerShift t ω)| → 0` as `t → -∞`. -/
theorem tendsto_exp_mul_abs_ouVar_temperedWienerShift_atBot
    (ω : TemperedWienerPath) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t : ℝ ↦ Real.exp (γ * t) * |ouVar (temperedWienerShift t ω)|) atBot (𝓝 0) := by
  have h_exp : Tendsto (fun t : ℝ ↦ (1 / γ) * ((γ * (-t)) ^ 1 * Real.exp (-(γ * (-t))))) atBot
      (𝓝 ((1 / γ) * 0)) :=
    tendsto_const_nhds.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        ((tendsto_id.const_mul_atTop hγ).comp tendsto_neg_atBot_atTop))
  rw [mul_zero] at h_exp
  have h_prod : Tendsto (fun t : ℝ ↦
      ((1 / γ) * ((γ * (-t)) ^ 1 * Real.exp (-(γ * (-t))))) *
        |ouVar (temperedWienerShift t ω) / t|) atBot (𝓝 (0 * 0)) :=
    h_exp.mul (by simpa only [abs_zero] using (tendsto_ouVar_temperedWienerShift_div_atBot ω).abs)
  rw [mul_zero] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [Filter.Iic_mem_atBot (-1 : ℝ)] with t (ht : t ≤ -1)
  have ht_neg : t < 0 := by linarith
  rw [pow_one, abs_div, abs_of_neg ht_neg, show -(γ * (-t)) = γ * t by ring]
  field_simp [hγ.ne', ht_neg.ne]

/-- Forward Cesàro limit of the Ornstein–Uhlenbeck trajectory:
`(∫ s in 0..t, ouVar (temperedWienerShift s ω)) / t → 0` as `t → +∞`. -/
theorem tendsto_integral_ouVar_temperedWienerShift_div_atTop (ω : TemperedWienerPath) :
    Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, ouVar (temperedWienerShift s ω)) / t) atTop (𝓝 0) := by
  obtain ⟨htop, _⟩ := mem_temperedWienerSet_iff.mp ω.mem_temperedWienerSet'
  have hlim : Tendsto (fun t : ℝ ↦
      ω t / t - ouVar (temperedWienerShift t ω) / t + ouVar ω / t) atTop (𝓝 (0 - 0 + 0)) :=
    (htop.sub (tendsto_ouVar_temperedWienerShift_div_atTop ω)).add
      (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop (1 : ℝ)] with t (ht : 1 ≤ t)
  have ht0 : t ≠ 0 := by linarith
  have h_lang : ∫ s in (0 : ℝ)..t, ouVar (temperedWienerShift s ω) =
      ω t - ouVar (temperedWienerShift t ω) + ouVar ω := by
    linarith [ouVar_temperedWienerShift_sub_add_integral t ω]
  rw [h_lang]
  field_simp [ht0]

/-- Backward Cesàro limit of the Ornstein–Uhlenbeck trajectory:
`(∫ s in 0..t, ouVar (temperedWienerShift s ω)) / t → 0` as `t → -∞`. -/
theorem tendsto_integral_ouVar_temperedWienerShift_div_atBot (ω : TemperedWienerPath) :
    Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, ouVar (temperedWienerShift s ω)) / t) atBot (𝓝 0) := by
  obtain ⟨_, hbot⟩ := mem_temperedWienerSet_iff.mp ω.mem_temperedWienerSet'
  have hlim : Tendsto (fun t : ℝ ↦
      ω t / t - ouVar (temperedWienerShift t ω) / t + ouVar ω / t) atBot (𝓝 (0 - 0 + 0)) :=
    (hbot.sub (tendsto_ouVar_temperedWienerShift_div_atBot ω)).add
      (tendsto_const_nhds.div_atBot tendsto_id)
  rw [sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.Iic_mem_atBot (-1 : ℝ)] with t (ht : t ≤ -1)
  have ht0 : t ≠ 0 := by linarith
  have h_lang : ∫ s in (0 : ℝ)..t, ouVar (temperedWienerShift s ω) =
      ω t - ouVar (temperedWienerShift t ω) + ouVar ω := by
    linarith [ouVar_temperedWienerShift_sub_add_integral t ω]
  rw [h_lang]
  field_simp [ht0]

/-! ### 5. Damped Exponential Tail Integrals and Tempered Radius Decay -/

private lemma integral_ouVar_shift_sub (ω : TemperedWienerPath) (s t : ℝ) :
    ∫ r in s..0, ouVar (temperedWienerShift (r - t) ω) =
      ω (-t) - ouVar (temperedWienerShift (-t) ω) -
        ω (s - t) + ouVar (temperedWienerShift (s - t) ω) := by
  let z : ℝ → ℝ := fun v ↦ ouVar (temperedWienerShift v ω)
  have hz_cont : Continuous z := continuous_ouVar_temperedWienerShift ω
  have h_comp : ∫ r in s..0, z (r - t) = ∫ v in (s - t)..(-t), z v := by
    simpa only [zero_sub] using
      intervalIntegral.integral_comp_sub_right (a := s) (b := 0) (f := z) t
  have h_adj := intervalIntegral.integral_add_adjacent_intervals
    (hz_cont.intervalIntegrable (μ := volume) (s - t) 0)
    (hz_cont.intervalIntegrable (μ := volume) 0 (-t))
  have h_symm : ∫ v in (s - t)..0, z v = - ∫ v in 0..(s - t), z v :=
    intervalIntegral.integral_symm 0 (s - t)
  have h1 : ∫ v in (0 : ℝ)..(-t), z v = ω (-t) - z (-t) + ouVar ω := by
    linarith [ouVar_temperedWienerShift_sub_add_integral (-t) ω]
  have h2 : ∫ v in (0 : ℝ)..(s - t), z v = ω (s - t) - z (s - t) + ouVar ω := by
    linarith [ouVar_temperedWienerShift_sub_add_integral (s - t) ω]
  change ∫ r in s..0, z (r - t) = _
  rw [h_comp, ← h_adj, h_symm, h1, h2]
  dsimp [z]
  ring

private lemma continuous_ouVar_shift_sub_integral (ω : TemperedWienerPath) (t : ℝ) :
    Continuous (fun s : ℝ ↦ ∫ r in s..0, ouVar (temperedWienerShift (r - t) ω)) := by
  have heq : (fun s : ℝ ↦ ∫ r in s..0, ouVar (temperedWienerShift (r - t) ω)) =
      fun s : ℝ ↦ ω (-t) - ouVar (temperedWienerShift (-t) ω) -
        ω (s - t) + ouVar (temperedWienerShift (s - t) ω) := by
    ext s
    exact integral_ouVar_shift_sub ω s t
  rw [heq]
  have h1 : Continuous (fun s : ℝ ↦ ω (s - t)) :=
    (map_continuous ω).comp (continuous_id.sub continuous_const)
  have h2 : Continuous (fun s : ℝ ↦ ouVar (temperedWienerShift (s - t) ω)) :=
    (continuous_ouVar_temperedWienerShift ω).comp (continuous_id.sub continuous_const)
  exact ((continuous_const.sub h1).add h2)

private lemma exists_exp_add_ouVar_bound (ω : TemperedWienerPath) {γ c : ℝ} (hγ : 0 < γ)
    (hc : 0 < c) (a b : ℝ) :
    ∃ C₀ : ℝ, ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃s : ℝ⦄, s ≤ 0 →
      Real.exp (c * s + a * ouVar (temperedWienerShift (s - t) ω) +
        b * ∫ r in s..0, ouVar (temperedWienerShift (r - t) ω)) ≤
        (Real.exp C₀ * Real.exp ((γ / 2) * t)) * Real.exp ((c / 2) * s) := by
  let M_coef : ℝ := |a| + 4 * |b| + 1
  have hM_pos : 0 < M_coef := by positivity
  let ε : ℝ := min (γ / 2) (c / 2) / M_coef
  have hε : 0 < ε := div_pos (lt_min (half_pos hγ) (half_pos hc)) hM_pos
  obtain ⟨htop_ω, hbot_ω⟩ := mem_temperedWienerSet_iff.mp ω.mem_temperedWienerSet'
  obtain ⟨C₁, _, hωb⟩ := exists_const_add_mul_abs_le_of_tendsto_div
    (map_continuous ω) htop_ω hbot_ω hε
  obtain ⟨C₂, _, hzb⟩ := exists_const_add_mul_abs_le_of_tendsto_div
    (continuous_ouVar_temperedWienerShift ω)
    (tendsto_ouVar_temperedWienerShift_div_atTop ω)
    (tendsto_ouVar_temperedWienerShift_div_atBot ω) hε
  let C_ε : ℝ := max C₁ C₂
  have hω_all : ∀ u : ℝ, |ω u| ≤ C_ε + ε * |u| :=
    fun u ↦ (hωb u).trans (add_le_add_left (le_max_left _ _) _)
  have hz_all : ∀ u : ℝ, |ouVar (temperedWienerShift u ω)| ≤ C_ε + ε * |u| :=
    fun u ↦ (hzb u).trans (add_le_add_left (le_max_right _ _) _)
  refine ⟨(|a| + 4 * |b|) * C_ε, fun t ht s hs ↦ ?_⟩
  have hst_abs : |s - t| = -s + t := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have ht_abs : |-t| = t := by
    rw [abs_of_nonpos (neg_nonpos.mpr ht)]
    ring
  have h_int_eq := integral_ouVar_shift_sub ω s t
  have h_ab : a * ouVar (temperedWienerShift (s - t) ω) +
      b * ∫ r in s..0, ouVar (temperedWienerShift (r - t) ω) ≤
      (|a| + 4 * |b|) * C_ε + (γ / 2) * t + (c / 2) * (-s) := by
    have hz_st := hz_all (s - t)
    have hω_st := hω_all (s - t)
    have hz_t := hz_all (-t)
    have hω_t := hω_all (-t)
    rw [hst_abs] at hz_st hω_st
    rw [ht_abs] at hz_t hω_t
    have h1 : a * ouVar (temperedWienerShift (s - t) ω) ≤
        |a| * |ouVar (temperedWienerShift (s - t) ω)| := le_trans (le_abs_self _) (abs_mul a _).le
    have h2 : b * ∫ r in s..0, ouVar (temperedWienerShift (r - t) ω) ≤
        |b| * (|ω (-t)| + |ouVar (temperedWienerShift (-t) ω)| + |ω (s - t)| +
          |ouVar (temperedWienerShift (s - t) ω)|) := by
      rw [h_int_eq]
      calc
        b * (ω (-t) - ouVar (temperedWienerShift (-t) ω) - ω (s - t) +
            ouVar (temperedWienerShift (s - t) ω))
            ≤ |b| * |ω (-t) - ouVar (temperedWienerShift (-t) ω) - ω (s - t) +
                ouVar (temperedWienerShift (s - t) ω)| := by
              rw [← abs_mul]; exact le_abs_self _
        _ ≤ |b| * (|ω (-t)| + |ouVar (temperedWienerShift (-t) ω)| + |ω (s - t)| +
              |ouVar (temperedWienerShift (s - t) ω)|) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)
            have htri1 := abs_add_le (ω (-t) - ouVar (temperedWienerShift (-t) ω) - ω (s - t))
              (ouVar (temperedWienerShift (s - t) ω))
            have htri2 := abs_sub (ω (-t) - ouVar (temperedWienerShift (-t) ω)) (ω (s - t))
            have htri3 := abs_sub (ω (-t)) (ouVar (temperedWienerShift (-t) ω))
            linarith
    have h3 : |a| * |ouVar (temperedWienerShift (s - t) ω)| ≤ |a| * (C_ε + ε * (-s + t)) :=
      mul_le_mul_of_nonneg_left hz_st (abs_nonneg a)
    have h4 : |b| * (|ω (-t)| + |ouVar (temperedWienerShift (-t) ω)| + |ω (s - t)| +
          |ouVar (temperedWienerShift (s - t) ω)|) ≤
        |b| * (4 * C_ε + 2 * ε * (-s) + 4 * ε * t) := by
      refine mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg b)
    have hε_γ : ε * (|a| + 4 * |b|) ≤ γ / 2 := by
      have hmin : ε * M_coef ≤ γ / 2 := by
        dsimp [ε]; rw [div_mul_cancel₀ _ hM_pos.ne']; exact min_le_left _ _
      nlinarith [show |a| + 4 * |b| ≤ M_coef by dsimp [M_coef]; linarith]
    have hε_c : ε * (|a| + 2 * |b|) ≤ c / 2 := by
      have hmin : ε * M_coef ≤ c / 2 := by
        dsimp [ε]; rw [div_mul_cancel₀ _ hM_pos.ne']; exact min_le_right _ _
      nlinarith [show |a| + 2 * |b| ≤ M_coef by dsimp [M_coef]; linarith [abs_nonneg b]]
    have h_t_mul := mul_le_mul_of_nonneg_right hε_γ ht
    have h_s_mul := mul_le_mul_of_nonneg_right hε_c (neg_nonneg.mpr hs)
    linarith
  calc
    Real.exp (c * s + a * ouVar (temperedWienerShift (s - t) ω) +
        b * ∫ r in s..0, ouVar (temperedWienerShift (r - t) ω))
        ≤ Real.exp ((|a| + 4 * |b|) * C_ε + (γ / 2) * t + (c / 2) * s) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp ((|a| + 4 * |b|) * C_ε) * Real.exp ((γ / 2) * t)) * Real.exp ((c / 2) * s) := by
      rw [Real.exp_add, Real.exp_add]

/-- Damped exponential tail integrability: for `c > 0` and any `a, b, T : ℝ`,
`s ↦ Real.exp (c * s + a * ouVar (temperedWienerShift s ω) +
b * ∫ r in s..0, ouVar (temperedWienerShift r ω))` is integrable on `Set.Iic T`. -/
theorem integrableOn_exp_add_ouVar_Iic (ω : TemperedWienerPath) {c : ℝ} (hc : 0 < c)
    (a b T : ℝ) :
    IntegrableOn (fun s : ℝ ↦
      Real.exp (c * s + a * ouVar (temperedWienerShift s ω) +
        b * ∫ r in s..0, ouVar (temperedWienerShift r ω))) (Set.Iic T) volume := by
  have hcont : Continuous (fun s : ℝ ↦
      Real.exp (c * s + a * ouVar (temperedWienerShift s ω) +
        b * ∫ r in s..0, ouVar (temperedWienerShift r ω))) := by
    refine Real.continuous_exp.comp (((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_ouVar_temperedWienerShift ω))).add
      (continuous_const.mul ?_))
    simpa only [sub_zero] using continuous_ouVar_shift_sub_integral ω 0
  obtain ⟨C₀, hC₀⟩ := exists_exp_add_ouVar_bound ω zero_lt_one hc a b
  have hIic0 : IntegrableOn (fun s : ℝ ↦
      Real.exp (c * s + a * ouVar (temperedWienerShift s ω) +
        b * ∫ r in s..0, ouVar (temperedWienerShift r ω))) (Set.Iic 0) volume := by
    have hdom : IntegrableOn (fun s : ℝ ↦ Real.exp C₀ * Real.exp ((c / 2) * s))
        (Set.Iic 0) volume :=
      (integrableOn_exp_mul_Iic (half_pos hc) 0).const_mul (Real.exp C₀)
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun s (hs : s ≤ 0) ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa only [sub_zero, mul_zero, Real.exp_zero, mul_one] using hC₀ (le_refl (0 : ℝ)) hs
  rcases le_or_gt T 0 with hT | hT
  · exact hIic0.mono_set (Set.Iic_subset_Iic.mpr hT)
  · have hunion : Set.Iic T = Set.Iic 0 ∪ Set.Icc 0 T := by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      exact ⟨fun hx ↦ (le_or_gt x 0).imp id fun hx0 ↦ ⟨hx0.le, hx⟩,
        fun h ↦ h.elim (fun hx ↦ hx.trans hT.le) And.right⟩
    rw [hunion]
    exact hIic0.union hcont.integrableOn_Icc

/-- Tempered exponential tail decay: for every `γ > 0`, `c > 0`, and `a, b : ℝ`,
`Real.exp (-γ * t) * ∫ s in Set.Iic 0, Real.exp (c * s + a * ouVar (θ_{s - t} ω) +
b * ∫ r in s..0, ouVar (θ_{r - t} ω)) → 0` as `t → +∞`. -/
theorem tendsto_exp_neg_mul_integral_exp_ouVar_atTop (ω : TemperedWienerPath) {γ c : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) (a b : ℝ) :
    Tendsto (fun t : ℝ ↦
      Real.exp (-γ * t) * ∫ s in Set.Iic (0 : ℝ),
        Real.exp (c * s + a * ouVar (temperedWienerShift (s - t) ω) +
          b * ∫ r in s..0, ouVar (temperedWienerShift (r - t) ω))) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀⟩ := exists_exp_add_ouVar_bound ω hγ hc a b
  have hlim_upper : Tendsto (fun t : ℝ ↦ (Real.exp C₀ * (2 / c)) * Real.exp (-(γ / 2) * t))
      atTop (𝓝 ((Real.exp C₀ * (2 / c)) * 0)) :=
    tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hγ))))
  rw [mul_zero] at hlim_upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper ?_ ?_
  · filter_upwards with t
    refine mul_nonneg (Real.exp_pos _).le ?_
    exact setIntegral_nonneg measurableSet_Iic fun s _ ↦ (Real.exp_pos _).le
  · filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
    let g : ℝ → ℝ := fun s ↦ Real.exp (c * s + a * ouVar (temperedWienerShift (s - t) ω) +
      b * ∫ r in s..0, ouVar (temperedWienerShift (r - t) ω))
    have hg_cont : Continuous g := by
      refine Real.continuous_exp.comp (((continuous_const.mul continuous_id).add
        (continuous_const.mul ((continuous_ouVar_temperedWienerShift ω).comp
          (continuous_id.sub continuous_const)))).add
        (continuous_const.mul (continuous_ouVar_shift_sub_integral ω t)))
    have hdom : IntegrableOn
        (fun s : ℝ ↦ (Real.exp C₀ * Real.exp ((γ / 2) * t)) * Real.exp ((c / 2) * s))
        (Set.Iic 0) volume :=
      (integrableOn_exp_mul_Iic (half_pos hc) 0).const_mul _
    have hg_int : IntegrableOn g (Set.Iic 0) volume := by
      refine hdom.mono' hg_cont.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun s (hs : s ≤ 0) ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hC₀ ht hs
    have h_mono : ∫ s in Set.Iic (0 : ℝ), g s ≤
        ∫ s in Set.Iic (0 : ℝ), (Real.exp C₀ * Real.exp ((γ / 2) * t)) * Real.exp ((c / 2) * s) :=
      setIntegral_mono_on hg_int hdom measurableSet_Iic fun s (hs : s ≤ 0) ↦ hC₀ ht hs
    have h_dom_eval :
        ∫ s in Set.Iic (0 : ℝ), (Real.exp C₀ * Real.exp ((γ / 2) * t)) * Real.exp ((c / 2) * s) =
        (Real.exp C₀ * Real.exp ((γ / 2) * t)) * (2 / c) := by
      rw [integral_const_mul, integral_exp_mul_Iic (half_pos hc) 0, mul_zero, Real.exp_zero]
      congr 1
      field_simp [hc.ne']
    have h_mul := mul_le_mul_of_nonneg_left (h_mono.trans_eq h_dom_eval) (Real.exp_pos (-γ * t)).le
    have h_rhs : Real.exp (-γ * t) * ((Real.exp C₀ * Real.exp ((γ / 2) * t)) * (2 / c)) =
        (Real.exp C₀ * (2 / c)) * Real.exp (-(γ / 2) * t) := by
      calc
        Real.exp (-γ * t) * ((Real.exp C₀ * Real.exp ((γ / 2) * t)) * (2 / c))
            = (Real.exp C₀ * (2 / c)) * (Real.exp (-γ * t) * Real.exp ((γ / 2) * t)) := by ring
        _ = (Real.exp C₀ * (2 / c)) * Real.exp (-(γ / 2) * t) := by
            rw [← Real.exp_add]
            congr 2
            ring
    exact h_mul.trans_eq h_rhs

/-! ### 6. Non-Vacuity Witness -/

/-- Auxiliary bounded continuous two-sided Wiener path `t ↦ max 0 (min 1 (-t))` used for the
non-vacuity witness of `ouVar`. -/
def negRampTwoSided : TwoSidedWienerPath :=
  ⟨⟨fun t : ℝ ↦ max 0 (min 1 (-t)), continuous_const.max (continuous_const.min continuous_neg)⟩,
    by simp⟩

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.negRampTwoSided` at `t : ℝ`. -/
@[simp, grind =]
theorem negRampTwoSided_apply (t : ℝ) : negRampTwoSided t = max 0 (min 1 (-t)) := by rfl

/-- Membership witness that `negRampTwoSided` belongs to `temperedWienerSet`. -/
theorem negRampTwoSided_mem_temperedWienerSet : negRampTwoSided ∈ temperedWienerSet := by
  rw [mem_temperedWienerSet_iff]
  refine ⟨?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
    have h0 : min 1 (-t) ≤ 0 := (min_le_right 1 (-t)).trans (neg_nonpos.mpr ht)
    rw [negRampTwoSided_apply, max_eq_left h0, zero_div]
  · have hinv : Tendsto (fun t : ℝ ↦ 1 / t) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atBot tendsto_id
    refine hinv.congr' ?_
    filter_upwards [Filter.Iic_mem_atBot (-1 : ℝ)] with t (ht : t ≤ -1)
    have h1 : 1 ≤ -t := by linarith
    rw [negRampTwoSided_apply, min_eq_left h1, max_eq_right zero_le_one]

/-- Explicit nontrivial bounded continuous path in `TemperedWienerPath` given by
`t ↦ max 0 (min 1 (-t))`, vanishing for `t ≥ 0` and saturating to `1` for `t ≤ -1`. -/
def negRampPath : TemperedWienerPath :=
  ⟨negRampTwoSided, negRampTwoSided_mem_temperedWienerSet⟩

/-- Definitional expansion of `PaperLib.ProbabilityTheory.negRampPath`. -/
theorem negRampPath_def :
    negRampPath = ⟨negRampTwoSided, negRampTwoSided_mem_temperedWienerSet⟩ := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.negRampPath` at `t : ℝ`. -/
@[simp, grind =]
theorem negRampPath_apply (t : ℝ) : negRampPath t = max 0 (min 1 (-t)) := by rfl

/-- The stationary Ornstein–Uhlenbeck variable is strictly negative on `negRampPath`. -/
theorem ouVar_negRampPath_lt_zero : ouVar negRampPath < 0 := by
  rw [ouVar_def, neg_lt_zero]
  have hsub : Set.Iic (-1 : ℝ) ⊆ Set.Iic (0 : ℝ) := Set.Iic_subset_Iic.mpr (by norm_num)
  have h_le : ∫ r in Set.Iic (-1 : ℝ), Real.exp r * negRampPath r ≤
      ∫ r in Set.Iic (0 : ℝ), Real.exp r * negRampPath r := by
    refine setIntegral_mono_set (negRampPath.integrableOn_exp_mul_Iic 0) ?_
      (Eventually.of_forall fun _ h ↦ hsub h)
    exact (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun r _ ↦
      mul_nonneg (Real.exp_pos r).le (le_max_left _ _))
  have h_eq : ∫ r in Set.Iic (-1 : ℝ), Real.exp r * negRampPath r = Real.exp (-1) := by
    have hcongr : ∫ r in Set.Iic (-1 : ℝ), Real.exp r * negRampPath r =
        ∫ r in Set.Iic (-1 : ℝ), Real.exp r := by
      refine setIntegral_congr_fun measurableSet_Iic fun r (hr : r ≤ -1) ↦ ?_
      rw [negRampPath_apply, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    rw [hcongr, integral_exp_Iic (-1)]
  exact (Real.exp_pos (-1)).trans_le (h_eq ▸ h_le)

/-- Non-vacuity witness: `ouVar` is not identically zero on `TemperedWienerPath`. -/
theorem exists_ouVar_ne_zero : ∃ ω : TemperedWienerPath, ouVar ω ≠ 0 :=
  ⟨negRampPath, ouVar_negRampPath_lt_zero.ne⟩

end PaperLib.ProbabilityTheory
