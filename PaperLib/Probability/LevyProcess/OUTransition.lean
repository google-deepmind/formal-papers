module

public import PaperLib.Probability.LevyProcess.SubordinatorCumulants

import PaperLib.Probability.LevyProcess.SubordinatorFourier

/-!
# Ornstein–Uhlenbeck Transition Lévy Densities and Moment Identities

Develops the transition-law and cumulant infrastructure for one-dimensional Lévy-driven
Ornstein–Uhlenbeck (OU) processes $dX_t = -b X_t\,dt + dL_t$ ($b > 0$, time scale $T > 0$):

1. **BDLP-to-stationary kernel $U(x)$ and OU transition Lévy density** (`ouStationaryTailU`,
   `ouStationaryLevyDensity`, `ouTransitionLevyDensity`): exact $a$-remainder representation for
   $a = e^{-b t}$ (`ouTransitionLevyDensity_eq_aRemainder`, `ouTransitionLevyDensity_eq_sub`) and
   the first-order linear ODE $\overline{\nu}_X(x) + x \overline{\nu}_X'(x) = -\nu_L(x) / (T b)$
   (`ouStationaryLevyDensity_ode`).
2. **Pure-jump OU transition characteristic exponent**
   (`isSubordinatorLevyMeasure_ouTransitionLevyDensity`, `pureJumpCharExp_ouTransition`):
   $(1/T) \int_0^t \psi_L(u e^{-b s})\,ds = \psi_{Z(t)}(u)$ via Fubini and exponential
   substitution.
3. **OU transition cumulant relations** (`cumulant_id_ou_transition_one`,
   `cumulant_id_ou_transition_of_two_le`, `integral_Ioi_pow_mul_ouTransitionLevyDensity`,
   `cumulant_id_ou_bdlp_one`, `cumulant_id_ou_bdlp_of_two_le`): exact formulas expressing
   transition cumulants of $X_t \mid X_0 = x_0$ in terms of stationary cumulants and BDLP
   cumulants.

## Main declarations

* `ProbabilityTheory.ouStationaryTailU`, `ProbabilityTheory.ouStationaryLevyDensity`,
  `ProbabilityTheory.ouTransitionLevyDensity`,
  `ProbabilityTheory.ouTransitionLevyDensity_eq_aRemainder`,
  `ProbabilityTheory.ouTransitionLevyDensity_eq_sub`,
  `ProbabilityTheory.ouStationaryLevyDensity_ode`.
* `ProbabilityTheory.isSubordinatorLevyMeasure_ouTransitionLevyDensity`,
  `ProbabilityTheory.pureJumpCharExp_ouTransition`.
* `ProbabilityTheory.cumulant_id_ou_transition_one`,
  `ProbabilityTheory.cumulant_id_ou_transition_of_two_le`,
  `ProbabilityTheory.integral_Ioi_pow_mul_ouTransitionLevyDensity`,
  `ProbabilityTheory.cumulant_id_ou_bdlp_one`,
  `ProbabilityTheory.cumulant_id_ou_bdlp_of_two_le`.

## References

* Nicola Cufaro Petroni, Piergiacomo Sabino, *Tempered stable distributions and finite variation
  Ornstein-Uhlenbeck processes*, arXiv:2011.09147 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory (isSubordinatorLevyMeasure_withDensity)

/-! ### OU stationary kernel $U(x)$, transition density, and ODE -/

section OUKernelAndODE

/-- Tail kernel $U(x)$ mapping a BDLP Lévy density `νL` to the OU stationary Lévy density:
`∫_{-∞}^x νL(y) dy` for `x < 0`, `∫_x^∞ νL(y) dy` for `x > 0`, and `0` at `x = 0`. -/
def ouStationaryTailU (νL : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then ∫ y in Set.Iic x, νL y
  else if 0 < x then ∫ y in Set.Ici x, νL y
  else 0

/-- Definitional unfolding of `ProbabilityTheory.ouStationaryTailU`. -/
theorem ouStationaryTailU_def (νL : ℝ → ℝ) (x : ℝ) :
    ouStationaryTailU νL x =
      if x < 0 then ∫ y in Set.Iic x, νL y
      else if 0 < x then ∫ y in Set.Ici x, νL y
      else 0 := rfl

@[simp, grind =]
theorem ouStationaryTailU_of_neg (νL : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    ouStationaryTailU νL x = ∫ y in Set.Iic x, νL y := by
  simp [ouStationaryTailU_def, hx]

@[simp, grind =]
theorem ouStationaryTailU_of_pos (νL : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    ouStationaryTailU νL x = ∫ y in Set.Ici x, νL y := by
  simp [ouStationaryTailU_def, hx, not_lt.mpr hx.le]

@[simp, grind =]
theorem ouStationaryTailU_zero (νL : ℝ → ℝ) : ouStationaryTailU νL 0 = 0 := by
  simp [ouStationaryTailU_def]

/-- Nonnegativity of `ouStationaryTailU` for nonnegative `νL`. -/
theorem ouStationaryTailU_nonneg {νL : ℝ → ℝ} (hnn : ∀ y, 0 ≤ νL y) (x : ℝ) :
    0 ≤ ouStationaryTailU νL x := by
  rw [ouStationaryTailU_def]
  split_ifs
  · exact setIntegral_nonneg measurableSet_Iic fun y _ ↦ hnn y
  · exact setIntegral_nonneg measurableSet_Ici fun y _ ↦ hnn y
  · exact le_rfl

/-- `ouStationaryTailU νL` is increasing on `(-∞, 0)` when `νL` is nonnegative and integrable on
left half-lines. -/
theorem monotoneOn_ouStationaryTailU_Iio {νL : ℝ → ℝ} (hnn : ∀ y, 0 ≤ νL y)
    (hint : ∀ r < 0, IntegrableOn νL (Set.Iic r)) :
    MonotoneOn (ouStationaryTailU νL) (Set.Iio 0) := by
  intro x hx y hy hxy
  rw [ouStationaryTailU_of_neg _ hx, ouStationaryTailU_of_neg _ hy]
  exact setIntegral_mono_set (hint y hy) (ae_of_all _ hnn)
    (Set.Iic_subset_Iic.mpr hxy).eventuallySubset

/-- `ouStationaryTailU νL` is decreasing on `(0, ∞)` when `νL` is nonnegative and integrable on
right half-lines. -/
theorem antitoneOn_ouStationaryTailU_Ioi {νL : ℝ → ℝ} (hnn : ∀ y, 0 ≤ νL y)
    (hint : ∀ r > 0, IntegrableOn νL (Set.Ici r)) :
    AntitoneOn (ouStationaryTailU νL) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [ouStationaryTailU_of_pos _ hx, ouStationaryTailU_of_pos _ hy]
  exact setIntegral_mono_set (hint x hx) (ae_of_all _ hnn)
    (Set.Ici_subset_Ici.mpr hxy).eventuallySubset

private lemma measurable_ite_Iio_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Iio 0)) :
    Measurable (fun x ↦ if x < 0 then f x else 0) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have hord : Set.OrdConnected {x : ℝ | x < 0 ∧ c < f x} :=
    ⟨fun x hx y hy z hz ↦
      ⟨hz.2.trans_lt hy.1, hx.2.trans_le (hf hx.1 (hz.2.trans_lt hy.1) hz.1)⟩⟩
  by_cases hc : c < 0
  · rw [show (fun x ↦ if x < 0 then f x else 0) ⁻¹' Set.Ioi c =
        {x : ℝ | x < 0 ∧ c < f x} ∪ Set.Ici 0 by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ici]
      split_ifs with hx <;> simp [hx, hc, not_lt.mp]]
    exact hord.measurableSet.union measurableSet_Ici
  · rw [show (fun x ↦ if x < 0 then f x else 0) ⁻¹' Set.Ioi c =
        {x : ℝ | x < 0 ∧ c < f x} by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
      split_ifs with hx <;> simp [hx, hc]]
    exact hord.measurableSet

private lemma measurable_ite_Ioi_of_antitoneOn {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0)) :
    Measurable (fun x ↦ if 0 < x then f x else 0) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have hord : Set.OrdConnected {x : ℝ | 0 < x ∧ c < f x} :=
    ⟨fun x hx y hy z hz ↦
      ⟨hx.1.trans_le hz.1, hy.2.trans_le (hf (hx.1.trans_le hz.1) hy.1 hz.2)⟩⟩
  by_cases hc : c < 0
  · rw [show (fun x ↦ if 0 < x then f x else 0) ⁻¹' Set.Ioi c =
        Set.Iic 0 ∪ {x : ℝ | 0 < x ∧ c < f x} by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iic]
      split_ifs with hx <;> simp [hx, hc, not_lt.mp]]
    exact measurableSet_Iic.union hord.measurableSet
  · rw [show (fun x ↦ if 0 < x then f x else 0) ⁻¹' Set.Ioi c =
        {x : ℝ | 0 < x ∧ c < f x} by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
      split_ifs with hx <;> simp [hx, hc]]
    exact hord.measurableSet

/-- Measurability of `ouStationaryTailU νL` when `νL` is nonnegative and tail-integrable. -/
theorem measurable_ouStationaryTailU {νL : ℝ → ℝ} (hnn : ∀ y, 0 ≤ νL y)
    (hint_neg : ∀ r < 0, IntegrableOn νL (Set.Iic r))
    (hint_pos : ∀ r > 0, IntegrableOn νL (Set.Ici r)) :
    Measurable (ouStationaryTailU νL) := by
  have heq : ouStationaryTailU νL =
      fun x ↦ (if x < 0 then ouStationaryTailU νL x else 0) +
        (if 0 < x then ouStationaryTailU νL x else 0) := by
    ext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [hx, not_lt.mpr hx.le]
    · simp
    · simp [hx, not_lt.mpr hx.le]
  rw [heq]
  exact (measurable_ite_Iio_of_monotoneOn (monotoneOn_ouStationaryTailU_Iio hnn hint_neg)).add
    (measurable_ite_Ioi_of_antitoneOn (antitoneOn_ouStationaryTailU_Ioi hnn hint_pos))

/-- Stationary OU Lévy density `ouStationaryTailU νL x / (T * b * |x|)`. -/
def ouStationaryLevyDensity (νL : ℝ → ℝ) (T b x : ℝ) : ℝ :=
  ouStationaryTailU νL x / (T * b * |x|)

/-- Definitional unfolding of `ProbabilityTheory.ouStationaryLevyDensity`. -/
theorem ouStationaryLevyDensity_def (νL : ℝ → ℝ) (T b x : ℝ) :
    ouStationaryLevyDensity νL T b x = ouStationaryTailU νL x / (T * b * |x|) := rfl

@[simp, grind =]
theorem ouStationaryLevyDensity_zero (νL : ℝ → ℝ) (T b : ℝ) :
    ouStationaryLevyDensity νL T b 0 = 0 := by
  simp [ouStationaryLevyDensity_def]

/-- Nonnegativity of `ouStationaryLevyDensity` for `0 ≤ T`, `0 ≤ b`, and nonnegative `νL`. -/
theorem ouStationaryLevyDensity_nonneg {νL : ℝ → ℝ} (hnn : ∀ y, 0 ≤ νL y)
    {T b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) (x : ℝ) :
    0 ≤ ouStationaryLevyDensity νL T b x :=
  div_nonneg (ouStationaryTailU_nonneg hnn x) (mul_nonneg (mul_nonneg hT hb) (abs_nonneg x))

/-- Time-`t` OU transition Lévy density associated with a BDLP Lévy density `νL`, time scale `T`,
and mean reversion `b`. -/
def ouTransitionLevyDensity (νL : ℝ → ℝ) (T b t x : ℝ) : ℝ :=
  if x < 0 then (∫ y in Set.Icc (x / Real.exp (-b * t)) x, νL y) / (T * b * |x|)
  else if 0 < x then (∫ y in Set.Icc x (x / Real.exp (-b * t)), νL y) / (T * b * |x|)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.ouTransitionLevyDensity`. -/
theorem ouTransitionLevyDensity_def (νL : ℝ → ℝ) (T b t x : ℝ) :
    ouTransitionLevyDensity νL T b t x =
      if x < 0 then (∫ y in Set.Icc (x / Real.exp (-b * t)) x, νL y) / (T * b * |x|)
      else if 0 < x then (∫ y in Set.Icc x (x / Real.exp (-b * t)), νL y) / (T * b * |x|)
      else 0 := rfl

@[simp, grind =]
theorem ouTransitionLevyDensity_of_neg (νL : ℝ → ℝ) (T b t : ℝ) {x : ℝ} (hx : x < 0) :
    ouTransitionLevyDensity νL T b t x =
      (∫ y in Set.Icc (x / Real.exp (-b * t)) x, νL y) / (T * b * |x|) := by
  simp [ouTransitionLevyDensity_def, hx]

@[simp, grind =]
theorem ouTransitionLevyDensity_of_pos (νL : ℝ → ℝ) (T b t : ℝ) {x : ℝ} (hx : 0 < x) :
    ouTransitionLevyDensity νL T b t x =
      (∫ y in Set.Icc x (x / Real.exp (-b * t)), νL y) / (T * b * |x|) := by
  simp [ouTransitionLevyDensity_def, hx, not_lt.mpr hx.le]

@[simp, grind =]
theorem ouTransitionLevyDensity_zero (νL : ℝ → ℝ) (T b t : ℝ) :
    ouTransitionLevyDensity νL T b t 0 = 0 := by
  simp [ouTransitionLevyDensity_def]

/-- Nonnegativity of `ouTransitionLevyDensity` for `0 ≤ T`, `0 ≤ b`, and nonnegative `νL`. -/
theorem ouTransitionLevyDensity_nonneg {νL : ℝ → ℝ} (hnn : ∀ y, 0 ≤ νL y)
    {T b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) (t x : ℝ) :
    0 ≤ ouTransitionLevyDensity νL T b t x := by
  rw [ouTransitionLevyDensity_def]
  split_ifs
  · exact div_nonneg (setIntegral_nonneg measurableSet_Icc fun y _ ↦ hnn y)
      (mul_nonneg (mul_nonneg hT hb) (abs_nonneg x))
  · exact div_nonneg (setIntegral_nonneg measurableSet_Icc fun y _ ↦ hnn y)
      (mul_nonneg (mul_nonneg hT hb) (abs_nonneg x))
  · exact le_rfl

/-- Measurability of `ouTransitionLevyDensity νL T b t` for any measurable nonnegative `νL`. -/
@[fun_prop]
theorem measurable_ouTransitionLevyDensity {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y) (T b t : ℝ) :
    Measurable (ouTransitionLevyDensity νL T b t) := by
  let a : ℝ := Real.exp (-b * t)
  have hneg_meas : Measurable fun x : ℝ ↦
      (∫⁻ y, Set.indicator {p : ℝ × ℝ | p.1 / a ≤ p.2 ∧ p.2 ≤ p.1}
        (fun p ↦ ENNReal.ofReal (νL p.2)) (x, y) ∂volume).toReal := by
    have hm : Measurable fun p : ℝ × ℝ ↦
        Set.indicator {p : ℝ × ℝ | p.1 / a ≤ p.2 ∧ p.2 ≤ p.1}
          (fun p ↦ ENNReal.ofReal (νL p.2)) p :=
      (ENNReal.measurable_ofReal.comp (hmeas.comp measurable_snd)).indicator
        ((measurableSet_le (measurable_fst.div_const a) measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst))
    exact (Measurable.lintegral_prod_right' hm).ennreal_toReal
  have hpos_meas : Measurable fun x : ℝ ↦
      (∫⁻ y, Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 / a}
        (fun p ↦ ENNReal.ofReal (νL p.2)) (x, y) ∂volume).toReal := by
    have hm : Measurable fun p : ℝ × ℝ ↦
        Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 / a}
          (fun p ↦ ENNReal.ofReal (νL p.2)) p :=
      (ENNReal.measurable_ofReal.comp (hmeas.comp measurable_snd)).indicator
        ((measurableSet_le measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.div_const a)))
    exact (Measurable.lintegral_prod_right' hm).ennreal_toReal
  have hIcc_eq (c d : ℝ) : (∫ y in Set.Icc c d, νL y) =
      (∫⁻ y, Set.indicator (Set.Icc c d) (fun y ↦ ENNReal.ofReal (νL y)) y ∂volume).toReal := by
    rw [lintegral_indicator measurableSet_Icc]
    by_cases hint : IntegrableOn νL (Set.Icc c d)
    · rw [integral_eq_lintegral_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun y _ ↦ hnn y))
        hmeas.aestronglyMeasurable]
    · rw [integral_undef hint]
      have htop : ∫⁻ y in Set.Icc c d, ENNReal.ofReal (νL y) = ⊤ := by
        by_contra hlt
        refine hint ⟨hmeas.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        refine (setLIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_).trans_lt
          (lt_top_iff_ne_top.mpr hlt)
        exact Real.eNorm_eq_ofReal (hnn y)
      rw [htop, ENNReal.toReal_top]
  have heq : ouTransitionLevyDensity νL T b t = fun x ↦
      if x < 0 then
        ((∫⁻ y, Set.indicator {p : ℝ × ℝ | p.1 / a ≤ p.2 ∧ p.2 ≤ p.1}
          (fun p ↦ ENNReal.ofReal (νL p.2)) (x, y) ∂volume).toReal) / (T * b * |x|)
      else if 0 < x then
        ((∫⁻ y, Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 / a}
          (fun p ↦ ENNReal.ofReal (νL p.2)) (x, y) ∂volume).toReal) / (T * b * |x|)
      else 0 := by
    ext x
    rw [ouTransitionLevyDensity_def]
    split_ifs
    · exact congrArg (· / (T * b * |x|)) (hIcc_eq (x / a) x)
    · exact congrArg (· / (T * b * |x|)) (hIcc_eq x (x / a))
    · rfl
  rw [heq]
  exact Measurable.ite measurableSet_Iio
    (hneg_meas.div (measurable_const.mul continuous_abs.measurable))
    (Measurable.ite measurableSet_Ioi
      (hpos_meas.div (measurable_const.mul continuous_abs.measurable)) measurable_const)

/-- Exact $a$-remainder difference formula for the OU transition Lévy density (`a = exp (-b * t)`):
`ouTransitionLevyDensity νL T b t x =
  (ouStationaryTailU νL x - ouStationaryTailU νL (x / a)) / (T * b * |x|)`. -/
theorem ouTransitionLevyDensity_eq_aRemainder {νL : ℝ → ℝ} {T b t x : ℝ} (hx : x ≠ 0)
    (ht : 0 ≤ t) (hb : 0 < b)
    (hneg : x < 0 → IntegrableOn νL (Set.Iic x))
    (hpos : 0 < x → IntegrableOn νL (Set.Ici x)) :
    ouTransitionLevyDensity νL T b t x =
      (ouStationaryTailU νL x - ouStationaryTailU νL (x / Real.exp (-b * t))) / (T * b * |x|) := by
  set a : ℝ := Real.exp (-b * t)
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rcases lt_or_gt_of_ne hx with hxn | hxp
  · have hxa_le : x / a ≤ x := by
      rw [div_le_iff₀ ha0]; nlinarith
    have hxa_neg : x / a < 0 := div_neg_of_neg_of_pos hxn ha0
    have hint := hneg hxn
    have hdisj : Disjoint (Set.Iic (x / a)) (Set.Ioc (x / a) x) :=
      disjoint_left.mpr fun _ (h1 : _ ≤ x / a) (h2 : x / a < _ ∧ _) ↦ not_lt_of_ge h1 h2.1
    have hunion : Set.Iic x = Set.Iic (x / a) ∪ Set.Ioc (x / a) x :=
      (Set.Iic_union_Ioc_eq_Iic hxa_le).symm
    have hadd : (∫ y in Set.Iic x, νL y) =
        (∫ y in Set.Iic (x / a), νL y) + ∫ y in Set.Ioc (x / a) x, νL y := by
      rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ioc
        (hint.mono_set (Set.Iic_subset_Iic.mpr hxa_le))
        (hint.mono_set Set.Ioc_subset_Iic_self)
    rw [ouTransitionLevyDensity_of_neg _ _ _ _ hxn, ouStationaryTailU_of_neg _ hxn,
      ouStationaryTailU_of_neg _ hxa_neg, integral_Icc_eq_integral_Ioc, hadd,
      add_sub_cancel_left]
  · have hx_le : x ≤ x / a := by
      rw [le_div_iff₀ ha0]; nlinarith
    have hxa_pos : 0 < x / a := div_pos hxp ha0
    have hint := hpos hxp
    have hdisj : Disjoint (Set.Ico x (x / a)) (Set.Ici (x / a)) :=
      disjoint_left.mpr fun _ (h1 : _ ∧ _ < x / a) (h2 : x / a ≤ _) ↦ not_lt_of_ge h2 h1.2
    have hunion : Set.Ici x = Set.Ico x (x / a) ∪ Set.Ici (x / a) :=
      (Set.Ico_union_Ici_eq_Ici hx_le).symm
    have hadd : (∫ y in Set.Ici x, νL y) =
        (∫ y in Set.Ico x (x / a), νL y) + ∫ y in Set.Ici (x / a), νL y := by
      rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ici
        (hint.mono_set Set.Ico_subset_Ici_self)
        (hint.mono_set (Set.Ici_subset_Ici.mpr hx_le))
    rw [ouTransitionLevyDensity_of_pos _ _ _ _ hxp, ouStationaryTailU_of_pos _ hxp,
      ouStationaryTailU_of_pos _ hxa_pos, integral_Icc_eq_integral_Ico, hadd,
      add_sub_cancel_right]

/-- Scaling-difference identity:
`ouTransitionLevyDensity νL T b t x =
  ouStationaryLevyDensity νL T b x -
    ouStationaryLevyDensity νL T b (x / exp (-b * t)) / exp (-b * t)`. -/
theorem ouTransitionLevyDensity_eq_sub {νL : ℝ → ℝ} {T b t x : ℝ} (hx : x ≠ 0)
    (ht : 0 ≤ t) (hb : 0 < b)
    (hneg : x < 0 → IntegrableOn νL (Set.Iic x))
    (hpos : 0 < x → IntegrableOn νL (Set.Ici x)) :
    ouTransitionLevyDensity νL T b t x =
      ouStationaryLevyDensity νL T b x -
        ouStationaryLevyDensity νL T b (x / Real.exp (-b * t)) / Real.exp (-b * t) := by
  rw [ouTransitionLevyDensity_eq_aRemainder hx ht hb hneg hpos, ouStationaryLevyDensity_def,
    ouStationaryLevyDensity_def, abs_div, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-b * t) ≠ 0 := (Real.exp_pos _).ne'
  by_cases hTb : T * b = 0
  · simp [hTb]
  · have hax : |x| ≠ 0 := abs_ne_zero.mpr hx
    field_simp [hexp, hax, hTb]

/-- Derivative of `ouStationaryTailU νL` at `x > 0` equals `-νL x` when `νL` is continuous at `x`
and integrable on `[x / 2, ∞)`. -/
theorem hasDerivAt_ouStationaryTailU_pos {νL : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hint : IntegrableOn νL (Set.Ici (x / 2))) (hcont : ContinuousAt νL x) :
    HasDerivAt (ouStationaryTailU νL) (-(νL x)) x := by
  have hev : ouStationaryTailU νL =ᶠ[𝓝 x]
      fun y ↦ (∫ z in Set.Ici (x / 2), νL z) - ∫ z in (x / 2)..y, νL z := by
    filter_upwards [Ioi_mem_nhds (by linarith : x / 2 < x)] with y (hy : x / 2 < y)
    have hy0 : 0 < y := by linarith
    have hdisj : Disjoint (Set.Ico (x / 2) y) (Set.Ici y) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
    have hadd : (∫ z in Set.Ici (x / 2), νL z) =
        (∫ z in Set.Ico (x / 2) y, νL z) + ∫ z in Set.Ici y, νL z := by
      rw [← Set.Ico_union_Ici_eq_Ici hy.le]
      exact setIntegral_union hdisj measurableSet_Ici
        (hint.mono_set Set.Ico_subset_Ici_self)
        (hint.mono_set (Set.Ici_subset_Ici.mpr hy.le))
    rw [ouStationaryTailU_of_pos _ hy0, hadd,
      intervalIntegral.integral_of_le hy.le, integral_Ico_eq_integral_Ioc, add_sub_cancel_left]
  rw [hev.hasDerivAt_iff]
  have hint_x : IntervalIntegrable νL volume (x / 2) x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hint.mono_set fun _ hz ↦ hz.1.le)
  have hmeas : StronglyMeasurableAtFilter νL (𝓝 x) := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Ioi_mem_nhds (by linarith : x / 2 < x))
    exact ⟨Metric.ball x δ, Metric.ball_mem_nhds x hδ,
      (hint.mono_set (fun z hz ↦ (hsub hz).le)).aestronglyMeasurable⟩
  simpa using (hasDerivAt_const x (∫ z in Set.Ici (x / 2), νL z)).fun_sub
    (intervalIntegral.integral_hasDerivAt_right hint_x hmeas hcont)

/-- Derivative of `ouStationaryTailU νL` at `x < 0` equals `νL x` when `νL` is continuous at `x`
and integrable on `(-∞, x / 2]`. -/
theorem hasDerivAt_ouStationaryTailU_neg {νL : ℝ → ℝ} {x : ℝ} (hx : x < 0)
    (hint : IntegrableOn νL (Set.Iic (x / 2))) (hcont : ContinuousAt νL x) :
    HasDerivAt (ouStationaryTailU νL) (νL x) x := by
  have hev : ouStationaryTailU νL =ᶠ[𝓝 x]
      fun y ↦ (∫ z in Set.Iic (x / 2), νL z) + ∫ z in (x / 2)..y, νL z := by
    filter_upwards [Iio_mem_nhds (by linarith : x < x / 2)] with y (hy : y < x / 2)
    have hy0 : y < 0 := by linarith
    have hdisj : Disjoint (Set.Iic y) (Set.Ioc y (x / 2)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
    have hadd : (∫ z in Set.Iic (x / 2), νL z) =
        (∫ z in Set.Iic y, νL z) + ∫ z in Set.Ioc y (x / 2), νL z := by
      rw [← Set.Iic_union_Ioc_eq_Iic hy.le]
      exact setIntegral_union hdisj measurableSet_Ioc
        (hint.mono_set (Set.Iic_subset_Iic.mpr hy.le))
        (hint.mono_set Set.Ioc_subset_Iic_self)
    rw [ouStationaryTailU_of_neg _ hy0, hadd, intervalIntegral.integral_of_ge hy.le]
    ring
  rw [hev.hasDerivAt_iff]
  have hint_x : IntervalIntegrable νL volume (x / 2) x :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : x ≤ x / 2)).mpr
      (hint.mono_set Set.Ioc_subset_Iic_self)).symm
  have hmeas : StronglyMeasurableAtFilter νL (𝓝 x) := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Iio_mem_nhds (by linarith : x < x / 2))
    exact ⟨Metric.ball x δ, Metric.ball_mem_nhds x hδ,
      (hint.mono_set (fun z hz ↦ (hsub hz).le)).aestronglyMeasurable⟩
  simpa using (hasDerivAt_const x (∫ z in Set.Iic (x / 2), νL z)).fun_add
    (intervalIntegral.integral_hasDerivAt_right hint_x hmeas hcont)

/-- First-order ODE relating the OU stationary Lévy density `ouStationaryLevyDensity νL T b` and
the BDLP Lévy density `νL`:
`ouStationaryLevyDensity νL T b x + x * deriv (ouStationaryLevyDensity νL T b) x =
  -(νL x) / (T * b)`
for every `x ≠ 0` where `νL` is continuous and tail-integrable. -/
theorem ouStationaryLevyDensity_ode {νL : ℝ → ℝ} {T b x : ℝ} (hx : x ≠ 0) (hT : 0 < T) (hb : 0 < b)
    (hcont : ContinuousAt νL x)
    (hneg : x < 0 → IntegrableOn νL (Set.Iic (x / 2)))
    (hpos : 0 < x → IntegrableOn νL (Set.Ici (x / 2))) :
    HasDerivAt (ouStationaryLevyDensity νL T b)
        (-(νL x) / (T * b * x) - ouStationaryLevyDensity νL T b x / x) x ∧
      ouStationaryLevyDensity νL T b x + x * deriv (ouStationaryLevyDensity νL T b) x =
        -(νL x) / (T * b) := by
  have hTb : T * b ≠ 0 := (mul_pos hT hb).ne'
  rcases lt_or_gt_of_ne hx with hxn | hxp
  · have hU := hasDerivAt_ouStationaryTailU_neg hxn (hneg hxn) hcont
    have hev : ouStationaryLevyDensity νL T b =ᶠ[𝓝 x]
        fun y ↦ ouStationaryTailU νL y / (-(T * b * y)) := by
      filter_upwards [Iio_mem_nhds hxn] with y (hy : y < 0)
      rw [ouStationaryLevyDensity_def, abs_of_neg hy]
      ring_nf
    have hden : HasDerivAt (fun y : ℝ ↦ -(T * b * y)) (-(T * b)) x := by
      simpa using ((hasDerivAt_id x).const_mul (T * b)).fun_neg
    have hden_ne : -(T * b * x) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hTb hx)
    have hdiv := (hU.div hden hden_ne).congr_of_eventuallyEq hev
    have hder : (νL x * -(T * b * x) - ouStationaryTailU νL x * -(T * b)) /
        (-(T * b * x)) ^ 2 =
        -(νL x) / (T * b * x) - ouStationaryLevyDensity νL T b x / x := by
      rw [ouStationaryLevyDensity_def, abs_of_neg hxn]
      field_simp [hTb, hx]
    rw [hder] at hdiv
    refine ⟨hdiv, ?_⟩
    rw [hdiv.deriv]
    field_simp [hTb, hx]
    ring
  · have hU := hasDerivAt_ouStationaryTailU_pos hxp (hpos hxp) hcont
    have hev : ouStationaryLevyDensity νL T b =ᶠ[𝓝 x]
        fun y ↦ ouStationaryTailU νL y / (T * b * y) := by
      filter_upwards [Ioi_mem_nhds hxp] with y (hy : 0 < y)
      rw [ouStationaryLevyDensity_def, abs_of_pos hy]
    have hden : HasDerivAt (fun y : ℝ ↦ T * b * y) (T * b) x := by
      simpa using (hasDerivAt_id x).const_mul (T * b)
    have hdiv := (hU.div hden (by positivity : T * b * x ≠ 0)).congr_of_eventuallyEq hev
    have hder : (-(νL x) * (T * b * x) - ouStationaryTailU νL x * (T * b)) /
        (T * b * x) ^ 2 =
        -(νL x) / (T * b * x) - ouStationaryLevyDensity νL T b x / x := by
      rw [ouStationaryLevyDensity_def, abs_of_pos hxp]
      field_simp [hTb, hx]
    rw [hder] at hdiv
    refine ⟨hdiv, ?_⟩
    rw [hdiv.deriv]
    field_simp [hTb, hx]
    ring

end OUKernelAndODE

/-! ### Pure-jump OU transition characteristic exponent -/

section OUTransitionCharExp

private lemma integrableOn_Ioc_mul_subordinator {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y))) :
    IntegrableOn (fun y : ℝ ↦ y * νL y) (Set.Ioc 0 1) := by
  have h1 := hsub.2
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas.ennreal_ofReal ENNReal.measurable_ofReal
    measurableSet_Ioo] at h1
  refine ⟨(measurable_id.mul hmeas).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  refine (setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_).trans_lt h1
  simp only [Pi.mul_apply, Real.eNorm_eq_ofReal (mul_nonneg hy.1.le (hnn y)),
    ENNReal.ofReal_mul hy.1.le, mul_comm]

private lemma integrableOn_Ioi_one_subordinator {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y))) :
    IntegrableOn νL (Set.Ioi 1) := by
  have hfin := hsub.1.1.measure_norm_ge_lt_top one_pos
  have hle : (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)) (Set.Ioi 1) < ∞ :=
    (measure_mono (show Set.Ioi (1 : ℝ) ⊆ {x : ℝ | (1 : ℝ) ≤ ‖x‖} from fun x hx ↦ by
      simpa [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hx)] using hx.le)).trans_lt hfin
  rw [withDensity_apply _ measurableSet_Ioi] at hle
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  exact (setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦
    Real.eNorm_eq_ofReal (hnn y)).trans_lt hle

private lemma integrableOn_Ici_of_subordinator {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {x : ℝ} (hx : 0 < x) : IntegrableOn νL (Set.Ici x) := by
  have hfin := hsub.1.1.measure_norm_ge_lt_top hx
  have hle : (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)) (Set.Ici x) < ∞ :=
    (measure_mono (show Set.Ici x ⊆ {y : ℝ | x ≤ ‖y‖} from fun y hy ↦ by
      simpa [Real.norm_eq_abs, abs_of_pos (hx.trans_le hy)] using hy)).trans_lt hfin
  rw [withDensity_apply _ measurableSet_Ici] at hle
  exact ⟨hmeas.aestronglyMeasurable,
    (setLIntegral_congr_fun measurableSet_Ici fun y _ ↦ Real.eNorm_eq_ofReal (hnn y)).trans_lt hle⟩

private lemma lintegral_Icc_inv_mul_eq_log {a y : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hy : 0 < y) :
    ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal x⁻¹ = ENNReal.ofReal (-Real.log a) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.Icc (a * y) y) :=
    continuousOn_inv₀.mono fun x hx ↦ (lt_of_lt_of_le (mul_pos ha0 hy) hx.1).ne'
  have hderiv : ∀ x ∈ uIcc (a * y) y, HasDerivAt Real.log x⁻¹ x := fun x hx ↦ by
    rw [uIcc_of_le (by nlinarith)] at hx
    exact Real.hasDerivAt_log (lt_of_lt_of_le (mul_pos ha0 hy) hx.1).ne'
  have hint : ∫ x in (a * y)..y, x⁻¹ = -Real.log a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc (by nlinarith)),
      Real.log_mul ha0.ne' hy.ne']
    ring
  rw [← hint, intervalIntegral.integral_of_le (by nlinarith), integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun x hx ↦
        inv_nonneg.mpr ((mul_pos ha0 hy).le.trans hx.1.le))]
  exact setLIntegral_congr Ioo_ae_eq_Icc.symm

private lemma ouTransition_tonelli_ennreal {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {T b t : ℝ} (hT : 0 < T) (hb : 0 < b)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (f x * ouTransitionLevyDensity νL T b t x) =
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (νL y / (T * b)) *
        ∫⁻ x in Set.Icc (Real.exp (-b * t) * y) y, ENNReal.ofReal (f x / x) := by
  set a : ℝ := Real.exp (-b * t)
  have ha0 : 0 < a := Real.exp_pos _
  have hTb : 0 < T * b := mul_pos hT hb
  have hinner (x : ℝ) (hx : 0 < x) :
      ENNReal.ofReal (f x * ouTransitionLevyDensity νL T b t x) =
        ∫⁻ y in Set.Ioi (0 : ℝ), Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 / a}
          (fun p ↦ ENNReal.ofReal (f p.1 / (T * b * p.1) * νL p.2)) (x, y) := by
    have hint_y : IntegrableOn νL (Set.Icc x (x / a)) :=
      (integrableOn_Ici_of_subordinator hmeas hnn hsub hx).mono_set Set.Icc_subset_Ici_self
    have h_ofR : ENNReal.ofReal (∫ y in Set.Icc x (x / a), νL y) =
        ∫⁻ y in Set.Icc x (x / a), ENNReal.ofReal (νL y) :=
      ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ hnn)
    have hfx := hf_nn x hx
    rw [ouTransitionLevyDensity_of_pos _ _ _ _ hx, abs_of_pos hx,
      show f x * ((∫ y in Set.Icc x (x / a), νL y) / (T * b * x)) =
        (f x / (T * b * x)) * ∫ y in Set.Icc x (x / a), νL y by ring,
      ENNReal.ofReal_mul (div_nonneg hfx (mul_nonneg hTb.le hx.le)), h_ofR,
      ← lintegral_const_mul _ hmeas.ennreal_ofReal,
      ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioi]
    have hsub_set : Set.Icc x (x / a) ⊆ Set.Ioi (0 : ℝ) :=
      fun _ hy ↦ hx.trans_le hy.1
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Set.Icc x (x / a)
    · have hy0 : y ∈ Set.Ioi (0 : ℝ) := hsub_set hy
      have hy' : (x, y) ∈ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 / a} := hy
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy0, Set.indicator_of_mem hy',
        ENNReal.ofReal_mul (div_nonneg hfx (mul_nonneg hTb.le hx.le))]
    · have hy' : (x, y) ∉ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 / a} := hy
      by_cases hy0 : y ∈ Set.Ioi (0 : ℝ)
      · simp [Set.indicator_of_notMem hy, Set.indicator_of_mem hy0, Set.indicator_of_notMem hy']
      · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy0]
  have hprod_meas : Measurable fun p : ℝ × ℝ ↦
      Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 / a}
        (fun p ↦ ENNReal.ofReal (f p.1 / (T * b * p.1) * νL p.2)) p :=
    (ENNReal.measurable_ofReal.comp
      (((hf_meas.comp measurable_fst).div (measurable_const.mul measurable_fst)).mul
        (hmeas.comp measurable_snd))).indicator
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.div_const a)))
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_lintegral_swap hprod_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hmul_c : ENNReal.ofReal (νL y / (T * b)) *
      ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal (f x / x) =
      ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal (νL y / (T * b)) * ENNReal.ofReal (f x / x) :=
    (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hf_meas.div measurable_id))).symm
  rw [hmul_c, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Set.Icc (a * y) y
  · have hx0 : x ∈ Set.Ioi (0 : ℝ) := (mul_pos ha0 hy).trans_le hx.1
    have hxy : (x, y) ∈ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 / a} :=
      ⟨hx.2, (le_div_iff₀ ha0).mpr (by linarith [hx.1])⟩
    simp only [Set.indicator_of_mem hx0, Set.indicator_of_mem hxy, Set.indicator_of_mem hx,
      ← ENNReal.ofReal_mul (div_nonneg (hnn y) hTb.le)]
    congr 1; ring
  · have hxy : (x, y) ∉ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 / a} := fun h ↦
      hx ⟨by linarith [(le_div_iff₀ ha0).mp h.2], h.1⟩
    by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
    · simp [Set.indicator_of_mem hx0, Set.indicator_of_notMem hxy, Set.indicator_of_notMem hx]
    · simp [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hx]

private lemma lintegral_Ioi_min_one_ouTransition_lt_top {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {T b t : ℝ} (hT : 0 < T) (hb : 0 < b) (ht : 0 ≤ t) :
    ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (min x 1 * ouTransitionLevyDensity νL T b t x) < ⊤ := by
  set a : ℝ := Real.exp (-b * t)
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hTb : 0 < T * b := mul_pos hT hb
  have hton := ouTransition_tonelli_ennreal hmeas hnn hsub hT hb (t := t)
    (f := fun x : ℝ ↦ min x 1) (measurable_id.min measurable_const)
    fun _ hx ↦ le_min hx.le zero_le_one
  rw [hton]
  have hsplit : (Set.Ioi (0 : ℝ)) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h ↦ by by_cases h1 : y ≤ 1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr (not_le.mp h1)],
      fun h ↦ h.elim (·.1) (zero_lt_one.trans)⟩
  rw [hsplit]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · have hbd1 : ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (νL y / (T * b)) *
        ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal (min x 1 / x) ≤
        ENNReal.ofReal ((1 - a) / (T * b)) * ∫⁻ y in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (y * νL y) := by
      rw [show ENNReal.ofReal ((1 - a) / (T * b)) *
            ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (y * νL y) =
          ∫⁻ y in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal ((1 - a) / (T * b)) * ENNReal.ofReal (y * νL y) from
        (lintegral_const_mul _ ((measurable_id.mul hmeas).ennreal_ofReal)).symm]
      refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun y hy ↦ ?_)
      have hinner_le : ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal (min x 1 / x) ≤
          ENNReal.ofReal ((1 - a) * y) := by
        calc _ ≤ ∫⁻ _ in Set.Icc (a * y) y, (1 : ℝ≥0∞) :=
              setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun x hx ↦ by
                have hx0 : 0 < x := (mul_pos ha0 hy.1).trans_le hx.1
                have hx1 : x ≤ 1 := hx.2.trans hy.2
                rw [min_eq_left hx1, div_self hx0.ne', ENNReal.ofReal_one])
          _ = ENNReal.ofReal ((1 - a) * y) := by
              rw [setLIntegral_const, Real.volume_Icc, one_mul]
              congr 1; ring
      refine (mul_le_mul_right hinner_le _).trans ?_
      rw [← ENNReal.ofReal_mul (div_nonneg (hnn y) hTb.le),
        ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr ha1) hTb.le)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
    refine hbd1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    have hint1 := integrableOn_Ioc_mul_subordinator hmeas hnn hsub
    exact (setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦
      (Real.eNorm_eq_ofReal (mul_nonneg hy.1.le (hnn y))).symm).trans_lt hint1.2
  · have hbd2 : ∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (νL y / (T * b)) *
        ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal (min x 1 / x) ≤
        ENNReal.ofReal (t / T) * ∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (νL y) := by
      rw [← lintegral_const_mul _ hmeas.ennreal_ofReal]
      refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun y hy ↦ ?_)
      have hy0 : 0 < y := zero_lt_one.trans hy
      have hinner_le : ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal (min x 1 / x) ≤
          ENNReal.ofReal (b * t) := by
        calc _ ≤ ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal x⁻¹ :=
              setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun x hx ↦ by
                have hx0 : 0 < x := (mul_pos ha0 hy0).trans_le hx.1
                exact ENNReal.ofReal_le_ofReal (by
                  rw [← one_div]; exact div_le_div_of_nonneg_right (min_le_right _ _) hx0.le))
          _ = ENNReal.ofReal (-Real.log a) := lintegral_Icc_inv_mul_eq_log ha0 ha1 hy0
          _ = ENNReal.ofReal (b * t) := by simp [a]
      refine (mul_le_mul_right hinner_le _).trans ?_
      rw [← ENNReal.ofReal_mul (div_nonneg (hnn y) hTb.le),
        ← ENNReal.ofReal_mul (div_nonneg ht hT.le)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp [hT.ne', hb.ne']))
    refine hbd2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    have hint2 := integrableOn_Ioi_one_subordinator hmeas hnn hsub
    exact (setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦
      (Real.eNorm_eq_ofReal (hnn y)).symm).trans_lt hint2.2

/-- The OU transition Lévy density `ouTransitionLevyDensity νL T b t` defines a subordinator Lévy
measure whenever `νL` is a subordinator BDLP Lévy density and `T, b > 0`, `t ≥ 0`. -/
theorem isSubordinatorLevyMeasure_ouTransitionLevyDensity {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y) (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {T b t : ℝ} (hT : 0 < T) (hb : 0 < b) (ht : 0 ≤ t) :
    IsSubordinatorLevyMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)) := by
  have hzero_ou : ∀ x ≤ 0, ouTransitionLevyDensity νL T b t x = 0 := fun x hx ↦ by
    rcases hx.eq_or_lt with rfl | hxn
    · simp
    · rw [ouTransitionLevyDensity_of_neg _ _ _ _ hxn]
      have h0 : ∫ y in Set.Icc (x / Real.exp (-b * t)) x, νL y = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ hzero y (hy.2.trans hx)
      rw [h0, zero_div]
  have hlt := lintegral_Ioi_min_one_ouTransition_lt_top hmeas hnn hsub hT hb ht
  have hsmall : IntegrableOn (fun x : ℝ ↦ x * ouTransitionLevyDensity νL T b t x)
      (Set.Ioo 0 1) := by
    refine ⟨(measurable_id.mul
      (measurable_ouTransitionLevyDensity hmeas hnn T b t)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ x in Set.Ioo (0 : ℝ) 1, ‖x * ouTransitionLevyDensity νL T b t x‖ₑ
        = ∫⁻ x in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (min x 1 * ouTransitionLevyDensity νL T b t x) :=
          setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
            have hdn := ouTransitionLevyDensity_nonneg hnn hT.le hb.le t x
            rw [Real.eNorm_eq_ofReal (mul_nonneg hx.1.le hdn), min_eq_left hx.2.le]
      _ ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (min x 1 * ouTransitionLevyDensity νL T b t x) :=
          lintegral_mono_set Set.Ioo_subset_Ioi_self
      _ < ⊤ := hlt
  have hlarge : IntegrableOn (ouTransitionLevyDensity νL T b t) (Set.Ici 1) := by
    refine ⟨(measurable_ouTransitionLevyDensity hmeas hnn T b t).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ x in Set.Ici (1 : ℝ), ‖ouTransitionLevyDensity νL T b t x‖ₑ
        = ∫⁻ x in Set.Ici (1 : ℝ),
            ENNReal.ofReal (min x 1 * ouTransitionLevyDensity νL T b t x) :=
          setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ by
            have hdn := ouTransitionLevyDensity_nonneg hnn hT.le hb.le t x
            rw [Real.eNorm_eq_ofReal hdn, min_eq_right hx, one_mul]
      _ ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (min x 1 * ouTransitionLevyDensity νL T b t x) :=
          lintegral_mono_set (Set.Ici_subset_Ioi.mpr zero_lt_one)
      _ < ⊤ := hlt
  exact isSubordinatorLevyMeasure_withDensity (measurable_ouTransitionLevyDensity hmeas hnn T b t)
    (ouTransitionLevyDensity_nonneg hnn hT.le hb.le t) hzero_ou hsmall hlarge

/-- **Pure-jump OU transition characteristic exponent identity**:
`(1 / T) * ∫ s in 0..t, pureJumpCharExp ν 0 (u * exp (-b * s)) = pureJumpCharExp νZ 0 u`. -/
theorem pureJumpCharExp_ouTransition {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y) (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {T b t : ℝ} (hT : 0 < T) (hb : 0 < b) (ht : 0 ≤ t) (u : ℝ) :
    (1 / (T : ℂ)) * ∫ s in (0 : ℝ)..t,
        pureJumpCharExp (volume.withDensity fun x ↦ ENNReal.ofReal (νL x)) 0
          (u * Real.exp (-b * s)) =
      pureJumpCharExp
        (volume.withDensity fun x ↦ ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)) 0 u := by
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (νL x)
  let νZ : Measure ℝ :=
    volume.withDensity fun x ↦ ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)
  have hsubZ := isSubordinatorLevyMeasure_ouTransitionLevyDensity hmeas hnn hzero hsub hT hb ht
  have hfv : IsFiniteVariationLevyMeasure ν :=
    (isSubordinatorLevyMeasure_iff_finiteVariation.mp hsub).2
  have hfvZ : IsFiniteVariationLevyMeasure νZ :=
    (isSubordinatorLevyMeasure_iff_finiteVariation.mp hsubZ).2
  have hcexp_bound (v : ℝ) {x : ℝ} (hx : 0 ≤ x) :
      ‖Complex.exp (Complex.I * v * x) - 1‖ ≤ max 2 |v| * min 1 x := by
    have htri : ‖Complex.exp (Complex.I * v * x) - 1‖ ≤ |v * x| := by
      have hftc : ∫ w in (0 : ℝ)..(v * x), Complex.I * Complex.exp (Complex.I * w) =
          Complex.exp (Complex.I * v * x) - 1 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun w : ℝ ↦ Complex.exp (Complex.I * w))
          (fun w _ ↦ by simpa [mul_comm] using
            ((Complex.ofRealCLM.hasDerivAt (x := w)).const_mul Complex.I).cexp)
          ((by fun_prop : Continuous fun w : ℝ ↦ _).intervalIntegrable _ _)]
        simp [mul_assoc]
      rw [← hftc]
      simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (f := fun w : ℝ ↦ Complex.I * Complex.exp (Complex.I * w)) (a := 0) (b := v * x)
        fun w _ ↦ by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]; simp
    have h2 : ‖Complex.exp (Complex.I * v * x) - 1‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp (Complex.I * v * x)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
          rw [show Complex.I * (v : ℂ) * (x : ℂ) = ((v * x : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
    rcases le_total 1 x with hx1 | hx1
    · rw [min_eq_left hx1, mul_one]; exact h2.trans (le_max_left 2 |v|)
    · rw [min_eq_right hx1]
      exact htri.trans (by
        rw [abs_mul, abs_of_nonneg hx]
        exact mul_le_mul_of_nonneg_right (le_max_right 2 |v|) hx)
  have hint_s_y :
      Integrable (uncurry fun s y : ℝ ↦
        (Complex.exp (Complex.I * (u * Real.exp (-b * s)) * y) - 1) * ((νL y : ℝ) : ℂ))
        ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioi 0))) := by
    have hmin_int : IntegrableOn (fun y : ℝ ↦ min (1 : ℝ) y * νL y) (Set.Ioi 0) := by
      have h1 : Integrable (fun y : ℝ ↦ min (1 : ℝ) y)
          ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (νL y)) := by
        rw [← restrict_withDensity measurableSet_Ioi]
        exact hsub.integrableOn_min_one
      have h2 := (integrable_withDensity_iff_integrable_smul₀' hmeas.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h1
      refine h2.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hnn y), smul_eq_mul, mul_comm]
    have hprod_meas : Measurable (uncurry fun s y : ℝ ↦
        (Complex.exp (Complex.I * (u * Real.exp (-b * s)) * y) - 1) * ((νL y : ℝ) : ℂ)) :=
      ((Complex.continuous_exp.measurable.comp (by fun_prop)).sub measurable_const).mul
        (Complex.continuous_ofReal.measurable.comp (hmeas.comp measurable_snd))
    refine ((integrableOn_const (hs := measure_Ioc_lt_top.ne) :
        IntegrableOn (fun _ : ℝ ↦ max 2 |u|) (Set.Ioc 0 t)).mul_prod hmin_int).mono'
      hprod_meas.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
    rcases p with ⟨s, y⟩
    rcases hp with ⟨hs, hy⟩
    dsimp only [uncurry]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn y)]
    have hbd := hcexp_bound (u * Real.exp (-b * s)) hy.le
    rw [Complex.ofReal_mul] at hbd
    have hexp_le : |u * Real.exp (-b * s)| ≤ |u| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg u) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    have hmin_nn : 0 ≤ min (1 : ℝ) y := le_min zero_le_one hy.le
    have hmax_le : max (2 : ℝ) |u * Real.exp (-b * s)| ≤ max 2 |u| := max_le_max_left 2 hexp_le
    calc ‖Complex.exp (Complex.I * ((u : ℂ) * ↑(Real.exp (-b * s))) * ↑y) - 1‖ * νL y
        ≤ max 2 |u * Real.exp (-b * s)| * min 1 y * νL y :=
          mul_le_mul_of_nonneg_right hbd (hnn y)
      _ ≤ max 2 |u| * min 1 y * νL y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax_le hmin_nn) (hnn y)
      _ = max 2 |u| * (min 1 y * νL y) := by ring
  have h_lhs_eq :
      ∫ s in (0 : ℝ)..t, pureJumpCharExp ν 0 (u * Real.exp (-b * s)) =
        ∫ y in Set.Ioi (0 : ℝ), (νL y : ℂ) * ∫ s in (0 : ℝ)..t,
          (Complex.exp (Complex.I * (u * Real.exp (-b * s)) * y) - 1) := by
    have heq_s (s : ℝ) : pureJumpCharExp ν 0 (u * Real.exp (-b * s)) =
        ∫ y in Set.Ioi (0 : ℝ),
          (Complex.exp (Complex.I * (u * Real.exp (-b * s)) * y) - 1) * ((νL y : ℝ) : ℂ) := by
      rw [pureJumpCharExp_def, Complex.ofReal_zero, mul_zero, zero_mul, zero_add,
        integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ)) fun y hy ↦ by
          rw [hzero y (not_lt.mp hy), ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [ENNReal.toReal_ofReal (hnn y), Complex.real_smul, mul_comm, Complex.ofReal_mul]
    simp_rw [heq_s]
    rw [intervalIntegral.integral_of_le ht,
      integral_integral_swap hint_s_y]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [intervalIntegral.integral_of_le ht, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    ring
  set a : ℝ := Real.exp (-b * t)
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsub_y {y : ℝ} (hy : 0 < y) :
      (1 / (T : ℂ)) * ∫ s in (0 : ℝ)..t,
          (Complex.exp (Complex.I * (u * Real.exp (-b * s)) * y) - 1) =
        ∫ x in Set.Icc (a * y) y,
          (Complex.exp (Complex.I * u * x) - 1) / ((T * b * x : ℝ) : ℂ) := by
    let f : ℝ → ℝ := fun s ↦ y * Real.exp (-b * s)
    let f' : ℝ → ℝ := fun s ↦ -b * y * Real.exp (-b * s)
    let g : ℝ → ℂ := fun x ↦ (Complex.exp (Complex.I * u * x) - 1) / ((T * b * x : ℝ) : ℂ)
    have hf_cont : ContinuousOn f (uIcc 0 t) := by fun_prop
    have hf_deriv : ∀ s ∈ Set.Ioo (min 0 t) (max 0 t), HasDerivAt f (f' s) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun w : ℝ ↦ -b * w) (-b) s := by
        simpa using (hasDerivAt_id s).const_mul (-b)
      convert (h1.exp).const_mul y using 1
      dsimp [f']; ring
    have hf'_nonpos : ∀ s ∈ Set.Ioo (min 0 t) (max 0 t), f' s ≤ 0 := fun s _ ↦ by
      dsimp [f']; exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hy.le]) (Real.exp_nonneg _)
    have hcomp := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
      (g := g) hf_cont hf_deriv hf'_nonpos
    have hpt (s : ℝ) : f' s • (g ∘ f) s =
        -((1 / (T : ℂ)) * (Complex.exp (Complex.I * (u * Real.exp (-b * s)) * y) - 1)) := by
      dsimp [f, f', g]
      rw [show Complex.I * (u : ℂ) * ((y * Real.exp (-b * s) : ℝ) : ℂ) =
        Complex.I * ((u : ℂ) * ↑(Real.exp (-b * s))) * ↑y by push_cast; ring]
      push_cast
      have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
      have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      have hexp_ne : (Real.exp (-b * s) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      field_simp [hT_ne, hb_ne, hexp_ne, hy_ne]
    have hcomp2 : (∫ s in (0 : ℝ)..t, f' s • (g ∘ f) s) =
        -((1 / (T : ℂ)) * ∫ s in (0 : ℝ)..t,
          (Complex.exp (Complex.I * (u * Real.exp (-b * s)) * y) - 1)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      exact hpt s
    have hrhs_swap : (∫ x in f 0..f t, g x) = -∫ x in Set.Icc (a * y) y, g x := by
      have hf0 : f 0 = y := by simp [f]
      have hft : f t = a * y := by dsimp [f, a]; ring
      rw [hf0, hft, intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le (by nlinarith), integral_Icc_eq_integral_Ioc]
    rw [hcomp2, hrhs_swap] at hcomp
    exact neg_inj.mp hcomp
  let F : ℝ × ℝ → ℂ := fun p ↦
    if p.2 ≤ p.1 ∧ p.1 ≤ p.2 / a then
      (Complex.exp (Complex.I * u * p.2) - 1) * ((νL p.1 / (T * b * p.2) : ℝ) : ℂ)
    else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite
      ((measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_snd.div_const a))) ?_ measurable_const
    exact ((Complex.continuous_exp.measurable.comp (by fun_prop)).sub measurable_const).mul
      (Complex.continuous_ofReal.measurable.comp
        ((hmeas.comp measurable_fst).div (measurable_const.mul measurable_snd)))
  have hF_int :
      Integrable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlt := lintegral_Ioi_min_one_ouTransition_lt_top hmeas hnn hsub hT hb ht
    have hton := ouTransition_tonelli_ennreal hmeas hnn hsub hT hb (t := t)
      (f := fun x : ℝ ↦ min x 1) (measurable_id.min measurable_const)
      fun _ hx ↦ le_min hx.le zero_le_one
    have hbd_prod :
        ∫⁻ p, ‖F p‖ₑ ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (Set.Ioi (0 : ℝ)))) ≤
          ENNReal.ofReal (max 2 |u|) *
            ∫⁻ x in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (min x 1 * ouTransitionLevyDensity νL T b t x) := by
      have hinner_meas : Measurable fun y : ℝ ↦
          ENNReal.ofReal (νL y / (T * b)) *
            ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal (min x 1 / x) := by
        have h1 : (fun y : ℝ ↦ ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal (min x 1 / x)) =
            fun y ↦ ∫⁻ x, Set.indicator {p : ℝ × ℝ | a * p.1 ≤ p.2 ∧ p.2 ≤ p.1}
              (fun p ↦ ENNReal.ofReal (min p.2 1 / p.2)) (y, x) ∂volume := by
          ext y
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ Set.Icc (a * y) y
          · have hxy : (y, x) ∈ {p : ℝ × ℝ | a * p.1 ≤ p.2 ∧ p.2 ≤ p.1} := hx
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxy]
          · have hxy : (y, x) ∉ {p : ℝ × ℝ | a * p.1 ≤ p.2 ∧ p.2 ≤ p.1} := hx
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxy]
        have hm2 : Measurable fun p : ℝ × ℝ ↦
            Set.indicator {p : ℝ × ℝ | a * p.1 ≤ p.2 ∧ p.2 ≤ p.1}
              (fun p ↦ ENNReal.ofReal (min p.2 1 / p.2)) p :=
          (ENNReal.measurable_ofReal.comp
            ((measurable_snd.min measurable_const).div measurable_snd)).indicator
            ((measurableSet_le (measurable_const.mul measurable_fst) measurable_snd).inter
              (measurableSet_le measurable_snd measurable_fst))
        have h2 : Measurable fun y : ℝ ↦
            ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal (min x 1 / x) := by
          rw [h1]
          exact Measurable.lintegral_prod_right' hm2
        exact (ENNReal.measurable_ofReal.comp (hmeas.div_const (T * b))).mul h2
      rw [hton, lintegral_prod _ hF_meas.eNorm.aemeasurable,
        ← lintegral_const_mul _ hinner_meas]
      refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun y hy ↦ ?_)
      have hmul_in : ENNReal.ofReal (max 2 |u|) * (ENNReal.ofReal (νL y / (T * b)) *
            ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal (min x 1 / x)) =
          ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal (max 2 |u|) *
            (ENNReal.ofReal (νL y / (T * b)) * ENNReal.ofReal (min x 1 / x)) := by
        rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
      rw [hmul_in, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hx0]
        dsimp only [F]
        by_cases hxy : x ≤ y ∧ y ≤ x / a
        · have hax : x ∈ Set.Icc (a * y) y := ⟨by linarith [(le_div_iff₀ ha0).mp hxy.2], hxy.1⟩
          have hTb : 0 < T * b := mul_pos hT hb
          rw [ite_eq_left hxy, eNorm_mul,
            ← ofReal_norm (Complex.exp (Complex.I * u * x) - 1),
            ← ofReal_norm ((νL y / (T * b * x) : ℝ) : ℂ), Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (hnn y) (mul_nonneg hTb.le hx0.le)),
            ← ENNReal.ofReal_mul (norm_nonneg _), Set.indicator_of_mem hax]
          calc ENNReal.ofReal (‖Complex.exp (Complex.I * u * x) - 1‖ * (νL y / (T * b * x)))
              ≤ ENNReal.ofReal ((max 2 |u| * min 1 x) * (νL y / (T * b * x))) :=
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                  (hcexp_bound u hx0.le) (div_nonneg (hnn y) (mul_nonneg hTb.le hx0.le)))
            _ = ENNReal.ofReal (max 2 |u|) *
                  (ENNReal.ofReal (νL y / (T * b)) * ENNReal.ofReal (min x 1 / x)) := by
                rw [← ENNReal.ofReal_mul (div_nonneg (hnn y) hTb.le),
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 1; rw [min_comm 1 x]; ring
        · rw [ite_eq_right hxy, eNorm_zero]; exact bot_le
      · rw [Set.indicator_of_notMem hx0]; exact bot_le
    exact hbd_prod.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)
  have h1 : (1 / (T : ℂ)) * ∫ s in (0 : ℝ)..t, pureJumpCharExp ν 0 (u * Real.exp (-b * s)) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ), F (y, x) := by
    rw [h_lhs_eq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [show (1 / (T : ℂ)) * ((νL y : ℂ) * ∫ s in (0 : ℝ)..t,
          (Complex.exp (Complex.I * (u * Real.exp (-b * s)) * y) - 1)) =
        (νL y : ℂ) * ((1 / (T : ℂ)) * ∫ s in (0 : ℝ)..t,
          (Complex.exp (Complex.I * (u * Real.exp (-b * s)) * y) - 1)) by ring,
      hsub_y hy, ← integral_const_mul]
    symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (a * y) y)]
    · rw [Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (fun x (hx : x ∈ Set.Icc (a * y) y) ↦ (mul_pos ha0 hy).trans_le hx.1)]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      have hxy : x ≤ y ∧ y ≤ x / a := ⟨hx.2, (le_div_iff₀ ha0).mpr (by linarith [hx.1])⟩
      dsimp only [F]; rw [ite_eq_left hxy]
      push_cast; ring
    · intro x hx
      have hxy : ¬ (x ≤ y ∧ y ≤ x / a) := fun h ↦
        hx ⟨by linarith [(le_div_iff₀ ha0).mp h.2], h.1⟩
      exact ite_eq_right hxy
  rw [h1, integral_integral_swap hF_int]
  rw [pureJumpCharExp_def, Complex.ofReal_zero, mul_zero, zero_mul, zero_add,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_ouTransitionLevyDensity hmeas hnn T b t).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := fun x : ℝ ↦ (ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)).toReal •
        (Complex.exp (Complex.I * (u : ℂ) * x) - 1)) (s := Set.Ioi (0 : ℝ)) fun x hx ↦ by
      have hxz : ouTransitionLevyDensity νL T b t x = 0 := by
        rcases (not_lt.mp hx).eq_or_lt with rfl | hxn
        · simp
        · rw [ouTransitionLevyDensity_of_neg _ _ _ _ hxn,
            setIntegral_eq_zero_of_forall_eq_zero fun y (hy : y ∈ Set.Icc _ x) ↦
              hzero y (hy.2.trans hxn.le),
            zero_div]
      rw [hxz, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hdn := ouTransitionLevyDensity_nonneg hnn hT.le hb.le t x
  rw [ENNReal.toReal_ofReal hdn, Complex.real_smul, ouTransitionLevyDensity_of_pos _ _ _ _ hx,
    abs_of_pos hx]
  have hset : ∫ y in Set.Ioi (0 : ℝ), F (y, x) =
      ∫ y in Set.Icc x (x / a),
        (Complex.exp (Complex.I * u * x) - 1) * ((νL y / (T * b * x) : ℝ) : ℂ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc x (x / a))]
    · rw [Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (fun y (hy : y ∈ Set.Icc x (x / a)) ↦ hx.trans_le hy.1)]
      refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
      have hy' : x ≤ y ∧ y ≤ x / a := hy
      dsimp only [F]; rw [ite_eq_left hy']
    · intro y hy
      have hy' : ¬ (x ≤ y ∧ y ≤ x / a) := hy
      exact ite_eq_right hy'
  rw [hset]
  have hpull : (∫ y in Set.Icc x (x / a),
      (Complex.exp (Complex.I * u * x) - 1) * ((νL y / (T * b * x) : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * u * x) - 1) *
        ((((∫ y in Set.Icc x (x / a), νL y) / (T * b * x) : ℝ)) : ℂ) := by
    simp_rw [div_eq_mul_inv, Complex.ofReal_mul, ← mul_assoc]
    rw [integral_mul_const, integral_const_mul, integral_complex_ofReal]
  rw [hpull, mul_comm]

end OUTransitionCharExp

/-! ### OU transition cumulant relations -/

section OUTransitionCumulants

private lemma cumulant_id_aRemainder {μX μZ : Measure ℝ} {a : ℝ} (hrem : IsARemainder μX μZ a)
    (hX : (0 : ℝ) ∈ interior (integrableExpSet id μX))
    (hZ : (0 : ℝ) ∈ interior (integrableExpSet id μZ)) (k : ℕ) :
    cumulant id k μZ = (1 - a ^ k) * cumulant id k μX := by
  let := hrem.isProbabilityMeasure
  let := hrem.isProbabilityMeasure_remainder
  let : IsProbabilityMeasure (μX.map (a * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul a).aemeasurable).mpr inferInstance
  have hXa : (0 : ℝ) ∈ interior (integrableExpSet id (μX.map (a * ·))) := by
    have heq : integrableExpSet id (μX.map (a * ·)) =
        integrableExpSet (fun x ↦ a * x) μX := by
      ext t
      have hcont_exp : Continuous fun x : ℝ ↦ Real.exp (t * id x) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      simp only [integrableExpSet, Set.mem_ofPred_eq,
        integrable_map_measure hcont_exp.aestronglyMeasurable (measurable_const_mul a).aemeasurable]
      rfl
    rw [heq]
    exact zero_mem_interior_integrableExpSet_const_mul hX a
  have h1 : cumulant id k μX = cumulant id k (μX.map (a * ·)) + cumulant id k μZ := by
    conv_lhs => rw [hrem.eq_conv]
    exact cumulant_id_conv hXa hZ k
  have h2 : cumulant id k (μX.map (a * ·)) = a ^ k * cumulant id k μX := by
    rw [cumulant_id_map (measurable_const_mul a).aemeasurable]
    exact cumulant_const_mul (X := id) hX a k
  rw [h2] at h1
  linarith

/-- **OU transition first cumulant in terms of the stationary first cumulant**:
`cumulant id 1 (Measure.dirac (x₀ * exp (-b * t)) ∗ μZ) =
  x₀ * exp (-b * t) + cumulant id 1 μX * (1 - exp (-b * t))`. -/
theorem cumulant_id_ou_transition_one {μX μZ : Measure ℝ} {b t x₀ : ℝ}
    (hrem : IsARemainder μX μZ (Real.exp (-b * t)))
    (hX : (0 : ℝ) ∈ interior (integrableExpSet id μX))
    (hZ : (0 : ℝ) ∈ interior (integrableExpSet id μZ)) :
    cumulant id 1 (Measure.dirac (x₀ * Real.exp (-b * t)) ∗ μZ) =
      x₀ * Real.exp (-b * t) + cumulant id 1 μX * (1 - Real.exp (-b * t)) := by
  let := hrem.isProbabilityMeasure_remainder
  rw [cumulant_id_dirac_conv_one _ hZ, cumulant_id_aRemainder hrem hX hZ 1, pow_one]
  ring

/-- **OU transition higher cumulants (`k ≥ 2`) in terms of stationary cumulants**:
`cumulant id k (Measure.dirac (x₀ * exp (-b * t)) ∗ μZ) =
  cumulant id k μX * (1 - exp (-k * b * t))`. -/
theorem cumulant_id_ou_transition_of_two_le {μX μZ : Measure ℝ} {b t x₀ : ℝ}
    (hrem : IsARemainder μX μZ (Real.exp (-b * t)))
    (hX : (0 : ℝ) ∈ interior (integrableExpSet id μX))
    (hZ : (0 : ℝ) ∈ interior (integrableExpSet id μZ)) {k : ℕ} (hk : 2 ≤ k) :
    cumulant id k (Measure.dirac (x₀ * Real.exp (-b * t)) ∗ μZ) =
      cumulant id k μX * (1 - Real.exp (-(k : ℝ) * b * t)) := by
  let := hrem.isProbabilityMeasure_remainder
  rw [cumulant_id_dirac_conv_of_two_le _ hZ hk, cumulant_id_aRemainder hrem hX hZ k,
    ← Real.exp_natCast_mul, mul_comm]
  congr 3; ring

/-- **OU transition Lévy-density power-moment identity**: for `k ≥ 1`, `T, b > 0`, `t ≥ 0`,
`∫ x > 0, x ^ k * ouTransitionLevyDensity νL T b t x =
  ((1 - exp (-k * b * t)) / (k * b * T)) * ∫ y > 0, y ^ k * νL y`. -/
theorem integral_Ioi_pow_mul_ouTransitionLevyDensity {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {T b t : ℝ} (hT : 0 < T) (hb : 0 < b) (ht : 0 ≤ t) {k : ℕ} (hk : 1 ≤ k)
    (hint : IntegrableOn (fun y : ℝ ↦ y ^ k * νL y) (Set.Ioi 0)) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ k * ouTransitionLevyDensity νL T b t x =
      ((1 - Real.exp (-(k : ℝ) * b * t)) / ((k : ℝ) * b * T)) *
        ∫ y in Set.Ioi (0 : ℝ), y ^ k * νL y := by
  set a : ℝ := Real.exp (-b * t)
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hTb : 0 < T * b := mul_pos hT hb
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h_enn :
      ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (x ^ k * ouTransitionLevyDensity νL T b t x) =
        ENNReal.ofReal ((1 - Real.exp (-(k : ℝ) * b * t)) / ((k : ℝ) * b * T)) *
          ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (y ^ k * νL y) := by
    rw [ouTransition_tonelli_ennreal hmeas hnn hsub hT hb (by fun_prop)
        (fun x hx ↦ pow_nonneg hx.le k)]
    have hinner (y : ℝ) (hy : 0 < y) :
        ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal (x ^ k / x) =
          ENNReal.ofReal (y ^ k * (1 - a ^ k) / k) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ m) (Set.Icc (a * y) y) := by fun_prop
      have hderiv : ∀ x ∈ uIcc (a * y) y,
          HasDerivAt (fun x : ℝ ↦ x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (x ^ m) x := fun x _ ↦ by
        have hm0 : ((m : ℝ) + 1) ≠ 0 := by positivity
        convert (hasDerivAt_pow (m + 1) x).div_const ((m + 1 : ℕ) : ℝ) using 1
        simp [hm0]
      have hint_x : ∫ x in (a * y)..y, x ^ m = y ^ (m + 1) * (1 - a ^ (m + 1)) / (m + 1 : ℕ) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont.intervalIntegrable_of_Icc (by nlinarith)), mul_pow]
        ring
      rw [← hint_x, intervalIntegral.integral_of_le (by nlinarith), integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun x hx ↦
            pow_nonneg ((mul_pos ha0 hy).le.trans hx.1.le) _),
        setLIntegral_congr Ioo_ae_eq_Icc.symm]
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hx0 : 0 < x := (mul_pos ha0 hy).trans hx.1
      congr 1
      rw [pow_succ, mul_div_cancel_right₀ _ hx0.ne']
    have hmul_rhs :
        ENNReal.ofReal ((1 - Real.exp (-(k : ℝ) * b * t)) / ((k : ℝ) * b * T)) *
            ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (y ^ k * νL y) =
          ∫⁻ y in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((1 - Real.exp (-(k : ℝ) * b * t)) / ((k : ℝ) * b * T)) *
              ENNReal.ofReal (y ^ k * νL y) :=
      (lintegral_const_mul _
        (((by fun_prop : Measurable fun y : ℝ ↦ y ^ k).mul hmeas).ennreal_ofReal)).symm
    rw [hmul_rhs]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [hinner y hy, ← ENNReal.ofReal_mul (div_nonneg (hnn y) hTb.le),
      ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (by nlinarith [mul_nonneg (mul_nonneg hk_pos.le hb.le) ht])))
        (mul_nonneg (mul_nonneg hk_pos.le hb.le) hT.le))]
    congr 1
    rw [← Real.exp_natCast_mul]
    have hexp : (k : ℝ) * (-b * t) = -(k : ℝ) * b * t := by ring
    rw [hexp]
    field_simp [hk_pos.ne', hT.ne', hb.ne']
  have hint_ou :
      IntegrableOn (fun x : ℝ ↦ x ^ k * ouTransitionLevyDensity νL T b t x) (Set.Ioi 0) := by
    refine ⟨((by fun_prop : Measurable fun x : ℝ ↦ x ^ k).mul
        (measurable_ouTransitionLevyDensity hmeas hnn T b t)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ x in Set.Ioi (0 : ℝ), ‖x ^ k * ouTransitionLevyDensity νL T b t x‖ₑ
        = ∫⁻ x in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (x ^ k * ouTransitionLevyDensity νL T b t x) :=
          setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ Real.eNorm_eq_ofReal
            (mul_nonneg (pow_nonneg hx.le k) (ouTransitionLevyDensity_nonneg hnn hT.le hb.le t x))
      _ = ENNReal.ofReal ((1 - Real.exp (-(k : ℝ) * b * t)) / ((k : ℝ) * b * T)) *
            ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (y ^ k * νL y) := h_enn
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦
            (Real.eNorm_eq_ofReal (mul_nonneg (pow_nonneg hy.le k) (hnn y))).symm).trans_lt hint.2)
  have hcoef_nn : 0 ≤ (1 - Real.exp (-(k : ℝ) * b * t)) / ((k : ℝ) * b * T) :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by nlinarith [mul_nonneg (mul_nonneg hk_pos.le hb.le) ht])))
      (mul_nonneg (mul_nonneg hk_pos.le hb.le) hT.le)
  refine (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (pow_nonneg hx.le k) (ouTransitionLevyDensity_nonneg hnn hT.le hb.le t x))
    (mul_nonneg hcoef_nn (setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      mul_nonneg (pow_nonneg hy.le k) (hnn y)))).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint_ou
      ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun x hx ↦
        mul_nonneg (pow_nonneg hx.le k) (ouTransitionLevyDensity_nonneg hnn hT.le hb.le t x)),
    h_enn, ENNReal.ofReal_mul hcoef_nn,
    ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun y hy ↦
        mul_nonneg (pow_nonneg hy.le k) (hnn y))]

private lemma integrable_exp_mul_sub_one_ouTransition {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y) (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {T b t r : ℝ} (hT : 0 < T) (hb : 0 < b) (ht : 0 ≤ t) (hr : 0 < r)
    (hint : Integrable (fun y : ℝ ↦ Real.exp (r * y) - 1)
      (volume.withDensity fun y ↦ ENNReal.ofReal (νL y))) :
    Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1)
      (volume.withDensity fun x ↦ ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)) := by
  set a : ℝ := Real.exp (-b * t)
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hTb : 0 < T * b := mul_pos hT hb
  have hsubZ := isSubordinatorLevyMeasure_ouTransitionLevyDensity hmeas hnn hzero hsub hT hb ht
  have h_enn :
      ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((Real.exp (r * x) - 1) * ouTransitionLevyDensity νL T b t x) < ⊤ := by
    rw [ouTransition_tonelli_ennreal hmeas hnn hsub hT hb (by fun_prop)
      (fun x hx ↦ sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hr.le hx.le)))]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h ↦ by by_cases h1 : y ≤ 1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr (not_le.mp h1)],
        fun h ↦ h.elim (·.1) (zero_lt_one.trans)⟩
    rw [hsplit]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · have hbd1 : ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (νL y / (T * b)) *
          ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal ((Real.exp (r * x) - 1) / x) ≤
          ENNReal.ofReal ((1 - a) * r * Real.exp r / (T * b)) *
            ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (y * νL y) := by
        rw [show ENNReal.ofReal ((1 - a) * r * Real.exp r / (T * b)) *
              ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (y * νL y) =
            ∫⁻ y in Set.Ioc (0 : ℝ) 1,
              ENNReal.ofReal ((1 - a) * r * Real.exp r / (T * b)) * ENNReal.ofReal (y * νL y) from
          (lintegral_const_mul _ ((measurable_id.mul hmeas).ennreal_ofReal)).symm]
        refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun y hy ↦ ?_)
        have hinner_le :
            ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal ((Real.exp (r * x) - 1) / x) ≤
              ENNReal.ofReal ((1 - a) * r * Real.exp r * y) := by
          calc _ ≤ ∫⁻ _ in Set.Icc (a * y) y, ENNReal.ofReal (r * Real.exp r) :=
                setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun x hx ↦ by
                  have hx0 : 0 < x := (mul_pos ha0 hy.1).trans_le hx.1
                  have hx1 : x ≤ 1 := hx.2.trans hy.2
                  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hx0).mpr ?_)
                  have hmvt : Real.exp (r * x) - 1 ≤ r * x * Real.exp (r * x) := by
                    have h1 : 1 - r * x ≤ Real.exp (-(r * x)) := by
                      linarith [Real.add_one_le_exp (-(r * x))]
                    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (r * x))
                    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
                    linarith
                  calc Real.exp (r * x) - 1 ≤ r * x * Real.exp (r * x) := hmvt
                    _ ≤ r * x * Real.exp r := mul_le_mul_of_nonneg_left
                        (Real.exp_le_exp.mpr (by nlinarith)) (mul_nonneg hr.le hx0.le)
                    _ = r * Real.exp r * x := by ring)
            _ = ENNReal.ofReal ((1 - a) * r * Real.exp r * y) := by
                rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
        refine (mul_le_mul_right hinner_le _).trans ?_
        rw [← ENNReal.ofReal_mul (div_nonneg (hnn y) hTb.le),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
      refine hbd1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      have hint1 := integrableOn_Ioc_mul_subordinator hmeas hnn hsub
      exact (setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦
        (Real.eNorm_eq_ofReal (mul_nonneg hy.1.le (hnn y))).symm).trans_lt hint1.2
    · have hbd2 : ∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (νL y / (T * b)) *
          ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal ((Real.exp (r * x) - 1) / x) ≤
          ENNReal.ofReal (t / T) *
            ∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal ((Real.exp (r * y) - 1) * νL y) := by
        rw [show ENNReal.ofReal (t / T) *
              ∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal ((Real.exp (r * y) - 1) * νL y) =
            ∫⁻ y in Set.Ioi (1 : ℝ),
              ENNReal.ofReal (t / T) * ENNReal.ofReal ((Real.exp (r * y) - 1) * νL y) from
          (lintegral_const_mul _ (((by fun_prop : Measurable fun y : ℝ ↦
            Real.exp (r * y) - 1).mul hmeas).ennreal_ofReal)).symm]
        refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun y hy ↦ ?_)
        have hy0 : 0 < y := zero_lt_one.trans hy
        have hinner_le :
            ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal ((Real.exp (r * x) - 1) / x) ≤
              ENNReal.ofReal (b * t * (Real.exp (r * y) - 1)) := by
          calc _ ≤ ∫⁻ x in Set.Icc (a * y) y,
                ENNReal.ofReal (Real.exp (r * y) - 1) * ENNReal.ofReal x⁻¹ :=
                setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun x hx ↦ by
                  have hx0 : 0 < x := (mul_pos ha0 hy0).trans_le hx.1
                  rw [← ENNReal.ofReal_mul
                        (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hr.le hy0.le))),
                    div_eq_mul_inv]
                  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                    (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith [hx.2])) 1)
                    (inv_nonneg.mpr hx0.le)))
            _ = ENNReal.ofReal (Real.exp (r * y) - 1) *
                  ∫⁻ x in Set.Icc (a * y) y, ENNReal.ofReal x⁻¹ :=
                lintegral_const_mul _ (by fun_prop)
            _ = ENNReal.ofReal (Real.exp (r * y) - 1) * ENNReal.ofReal (b * t) := by
                rw [lintegral_Icc_inv_mul_eq_log ha0 ha1 hy0]; simp [a]
            _ = ENNReal.ofReal (b * t * (Real.exp (r * y) - 1)) := by
                rw [← ENNReal.ofReal_mul
                    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hr.le hy0.le))),
                  mul_comm]
        refine (mul_le_mul_right hinner_le _).trans ?_
        rw [← ENNReal.ofReal_mul (div_nonneg (hnn y) hTb.le),
          ← ENNReal.ofReal_mul (div_nonneg ht hT.le)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp [hT.ne', hb.ne']))
      refine hbd2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      have hint_w : IntegrableOn (fun y : ℝ ↦ (Real.exp (r * y) - 1) * νL y) (Set.Ioi 1) := by
        have h1 : Integrable (fun y : ℝ ↦ Real.exp (r * y) - 1)
            ((volume.restrict (Set.Ioi (1 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (νL y)) := by
          rw [← restrict_withDensity measurableSet_Ioi]
          exact hint.integrableOn
        have h2 := (integrable_withDensity_iff_integrable_smul₀' hmeas.ennreal_ofReal.aemeasurable
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h1
        refine h2.congr (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hnn y), smul_eq_mul, mul_comm]
      exact (setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 1 < y) ↦
        (Real.eNorm_eq_ofReal (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp
          (mul_nonneg hr.le (zero_le_one.trans hy.le)))) (hnn y))).symm).trans_lt hint_w.2
  rw [Integrable]
  refine ⟨(by fun_prop : Measurable fun x : ℝ ↦ Real.exp (r * x) - 1).aestronglyMeasurable, ?_⟩
  let νZ : Measure ℝ :=
    volume.withDensity fun x ↦ ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)
  have hνZ_res : νZ.restrict (Set.Ioi (0 : ℝ)) = νZ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff, show {a : ℝ | a ∉ Set.Ioi (0 : ℝ)} = Set.Iic 0 by ext x; simp]
    exact hsubZ.1.2
  change HasFiniteIntegral (fun x : ℝ ↦ Real.exp (r * x) - 1) νZ
  rw [HasFiniteIntegral, ← hνZ_res,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_ouTransitionLevyDensity hmeas hnn T b t).ennreal_ofReal
      (by fun_prop) measurableSet_Ioi]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_).trans_lt h_enn
  simp only [Pi.mul_apply, Real.eNorm_eq_ofReal
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hr.le hx.le))),
    ← ENNReal.ofReal_mul (ouTransitionLevyDensity_nonneg hnn hT.le hb.le t x), mul_comm]

private lemma integrableOn_Ioi_pow_mul_of_subordinator {νL : ℝ → ℝ} (hmeas : Measurable νL)
    (hnn : ∀ y, 0 ≤ νL y)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun y : ℝ ↦ Real.exp (r * y) - 1)
      (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun y : ℝ ↦ y ^ k * νL y) (Set.Ioi 0) := by
  have h0 : Integrable (fun y : ℝ ↦ y ^ k * Real.exp (0 * y))
      (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)) :=
    integrable_pow_mul_exp_of_subordinator hsub hr hint (by linarith) hk
  have h1 : Integrable (fun y : ℝ ↦ y ^ k * Real.exp (0 * y))
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (νL y)) := by
    rw [← restrict_withDensity measurableSet_Ioi]
    exact h0.integrableOn
  have h2 := (integrable_withDensity_iff_integrable_smul₀' hmeas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp h1
  refine h2.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hnn y), smul_eq_mul, zero_mul, Real.exp_zero, mul_one, mul_comm]

private lemma integral_withDensity_pow_eq_Ioi {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ y, 0 ≤ g y) (hg_zero : ∀ y ≤ 0, g y = 0) (k : ℕ) :
    (∫ y, y ^ k ∂(volume.withDensity fun y ↦ ENNReal.ofReal (g y))) =
      ∫ y in Set.Ioi (0 : ℝ), y ^ k * g y := by
  rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ)) fun y hy ↦ by
      rw [hg_zero y (not_lt.mp hy), ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [ENNReal.toReal_ofReal (hg_nn y), smul_eq_mul, mul_comm]

private lemma ouTransitionLevyDensity_nonpos_zero {νL : ℝ → ℝ} (hzero : ∀ y ≤ 0, νL y = 0)
    (T b t : ℝ) : ∀ x ≤ 0, ouTransitionLevyDensity νL T b t x = 0 := fun x hx ↦ by
  rcases hx.eq_or_lt with rfl | hxn
  · simp
  · rw [ouTransitionLevyDensity_of_neg _ _ _ _ hxn,
      setIntegral_eq_zero_of_forall_eq_zero fun y (hy : y ∈ Set.Icc _ x) ↦
        hzero y (hy.2.trans hx),
      zero_div]

/-- **BDLP-driven OU transition first cumulant**:
`cumulant id 1 (Measure.dirac (x₀ * exp (-b * t)) ∗ μZ) =
  x₀ * exp (-b * t) + cumulant id 1 μL * ((1 - exp (-b * t)) / (b * T))`. -/
theorem cumulant_id_ou_bdlp_one {νL : ℝ → ℝ} (hmeas : Measurable νL) (hnn : ∀ y, 0 ≤ νL y)
    (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {r T b t x₀ : ℝ} (hr : 0 < r)
    (hint : Integrable (fun y : ℝ ↦ Real.exp (r * y) - 1)
      (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    (hT : 0 < T) (hb : 0 < b) (ht : 0 ≤ t) :
    let ν := volume.withDensity fun y ↦ ENNReal.ofReal (νL y)
    let νZ := volume.withDensity fun x ↦ ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)
    let μL := pureJumpLevyMeasure 0 ν (isSubordinatorLevyMeasure_iff_finiteVariation.mp hsub).2
    let μZ := pureJumpLevyMeasure 0 νZ
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp
        (isSubordinatorLevyMeasure_ouTransitionLevyDensity hmeas hnn hzero hsub hT hb ht)).2
    cumulant id 1 (Measure.dirac (x₀ * Real.exp (-b * t)) ∗ μZ) =
      x₀ * Real.exp (-b * t) + cumulant id 1 μL * ((1 - Real.exp (-b * t)) / (b * T)) := by
  intro ν νZ μL μZ
  have hsubZ := isSubordinatorLevyMeasure_ouTransitionLevyDensity hmeas hnn hzero hsub hT hb ht
  have hintZ := integrable_exp_mul_sub_one_ouTransition hmeas hnn hzero hsub hT hb ht hr hint
  have hZ_int := zero_mem_interior_integrableExpSet_pureJumpLevyMeasure 0 hsubZ hr hintZ
  have hint_id_L := integrableOn_Ioi_pow_mul_of_subordinator hmeas hnn hsub hr hint (k := 1) le_rfl
  have hmom := integral_Ioi_pow_mul_ouTransitionLevyDensity hmeas hnn hsub hT hb ht (k := 1) le_rfl
    hint_id_L
  have hint_L_eq := integral_withDensity_pow_eq_Ioi hmeas hnn hzero 1
  have hint_Z_eq := integral_withDensity_pow_eq_Ioi
    (measurable_ouTransitionLevyDensity hmeas hnn T b t)
    (ouTransitionLevyDensity_nonneg hnn hT.le hb.le t)
    (ouTransitionLevyDensity_nonpos_zero hzero T b t) 1
  simp only [pow_one] at hint_L_eq hint_Z_eq hmom
  rw [cumulant_id_dirac_conv_one _ hZ_int,
    cumulant_id_pureJumpLevyMeasure_zero_drift hsubZ hr hintZ le_rfl,
    cumulant_id_pureJumpLevyMeasure_zero_drift hsub hr hint le_rfl]
  simp only [pow_one] at *
  rw [hint_Z_eq, hint_L_eq, hmom]
  simp only [Nat.cast_one, one_mul, neg_mul]
  ring

/-- **BDLP-driven OU transition higher cumulants (`k ≥ 2`)**:
`cumulant id k (Measure.dirac (x₀ * exp (-b * t)) ∗ μZ) =
  cumulant id k μL * ((1 - exp (-k * b * t)) / (k * b * T))`. -/
theorem cumulant_id_ou_bdlp_of_two_le {νL : ℝ → ℝ} (hmeas : Measurable νL) (hnn : ∀ y, 0 ≤ νL y)
    (hzero : ∀ y ≤ 0, νL y = 0)
    (hsub : IsSubordinatorLevyMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    {r T b t x₀ : ℝ} (hr : 0 < r)
    (hint : Integrable (fun y : ℝ ↦ Real.exp (r * y) - 1)
      (volume.withDensity fun y ↦ ENNReal.ofReal (νL y)))
    (hT : 0 < T) (hb : 0 < b) (ht : 0 ≤ t) {k : ℕ} (hk : 2 ≤ k) :
    let ν := volume.withDensity fun y ↦ ENNReal.ofReal (νL y)
    let νZ := volume.withDensity fun x ↦ ENNReal.ofReal (ouTransitionLevyDensity νL T b t x)
    let μL := pureJumpLevyMeasure 0 ν (isSubordinatorLevyMeasure_iff_finiteVariation.mp hsub).2
    let μZ := pureJumpLevyMeasure 0 νZ
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp
        (isSubordinatorLevyMeasure_ouTransitionLevyDensity hmeas hnn hzero hsub hT hb ht)).2
    cumulant id k (Measure.dirac (x₀ * Real.exp (-b * t)) ∗ μZ) =
      cumulant id k μL * ((1 - Real.exp (-(k : ℝ) * b * t)) / ((k : ℝ) * b * T)) := by
  intro ν νZ μL μZ
  have hsubZ := isSubordinatorLevyMeasure_ouTransitionLevyDensity hmeas hnn hzero hsub hT hb ht
  have hintZ := integrable_exp_mul_sub_one_ouTransition hmeas hnn hzero hsub hT hb ht hr hint
  have hZ_int := zero_mem_interior_integrableExpSet_pureJumpLevyMeasure 0 hsubZ hr hintZ
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  have hint_pow_L := integrableOn_Ioi_pow_mul_of_subordinator hmeas hnn hsub hr hint hk1
  have hmom := integral_Ioi_pow_mul_ouTransitionLevyDensity hmeas hnn hsub hT hb ht hk1 hint_pow_L
  have hint_L_eq := integral_withDensity_pow_eq_Ioi hmeas hnn hzero k
  have hint_Z_eq := integral_withDensity_pow_eq_Ioi
    (measurable_ouTransitionLevyDensity hmeas hnn T b t)
    (ouTransitionLevyDensity_nonneg hnn hT.le hb.le t)
    (ouTransitionLevyDensity_nonpos_zero hzero T b t) k
  rw [cumulant_id_dirac_conv_of_two_le _ hZ_int hk,
    cumulant_id_pureJumpLevyMeasure_zero_drift hsubZ hr hintZ hk1,
    cumulant_id_pureJumpLevyMeasure_zero_drift hsub hr hint hk1,
    hint_Z_eq, hint_L_eq, hmom, mul_comm]

end OUTransitionCumulants

end ProbabilityTheory
