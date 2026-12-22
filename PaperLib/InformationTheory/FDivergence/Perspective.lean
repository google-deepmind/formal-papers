module

public import PaperLib.InformationTheory.FDivergence.Csiszar
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.Renyi.Hellinger

/-!
# Perspective $f$-Divergence Integrands, Recession Slope, and Classical Bridges

This module extends `PaperLib.InformationTheory.FDivergence.Csiszar` with the extended-real
recession slope `InformationTheory.fDivRecessionSlope`, the parametric shifted perspective
integrand `InformationTheory.perspectiveFDivIntegrand`, the divergence
`InformationTheory.perspectiveFDiv`, their canonical equivalences
`InformationTheory.perspectiveFDivIntegrand_eq_csiszarPerspective` and
`InformationTheory.perspectiveFDiv_eq_csiszarFDiv` with `InformationTheory.csiszarFDiv`,
parameter-dependent subgradient invariance, and unconditional bridges to `klDiv`, `ehellingerSq`,
and `jensenShannonDiv`.

## Main declarations

* `InformationTheory.fDivRecessionSlope`, `InformationTheory.tendsto_fDivRecessionSlope`,
  `InformationTheory.fDivRecessionSlope_ne_bot`: the recession slope
  `lim_{u → ∞} f(u) / u ∈ [-∞, +∞]` via `fDivAtZero (fDivDual f)`.
* `InformationTheory.perspectiveFDivIntegrand`,
  `InformationTheory.perspectiveFDivIntegrand_smul`,
  `InformationTheory.perspectiveFDivIntegrand_dual`,
  `InformationTheory.perspectiveFDivIntegrand_eq_csiszarPerspective`: positively homogeneous shifted
  perspective integrand on `ℝ × ℝ`, its dual symmetry, and bridge to `csiszarPerspective`.
* `InformationTheory.perspectiveFDiv`, `InformationTheory.perspectiveFDiv_eq_csiszarFDiv`,
  `InformationTheory.perspectiveFDiv_self`,
  `InformationTheory.perspectiveFDiv_eq_lintegral_of_subgrad`,
  `InformationTheory.perspectiveFDiv_eq_lintegral_of_ac`,
  `InformationTheory.perspectiveFDiv_eq_lintegral_of_nonneg`,
  `InformationTheory.perspectiveFDiv_dual`, `InformationTheory.perspectiveFDiv_eq_fDiv_of_ac`:
  parametric perspective $f$-divergence, equivalence with `csiszarFDiv`, subgradient and
  dominating-measure invariance, dual swap invariance, and coincidence with `fDiv` under `μ ≪ ν`.
* `InformationTheory.perspectiveFDiv_mul_log_eq_klDiv`,
  `InformationTheory.perspectiveFDiv_half_sqrt_sub_one_sq_eq_ehellingerSq`,
  `InformationTheory.perspectiveFDiv_jensenShannon_eq_jensenShannonDiv`: unconditional bridges to
  `klDiv`, `ehellingerSq`, and `jensenShannonDiv` for all probability measures.
* `InformationTheory.perspectiveFDiv_bernoulliMeasure`,
  `InformationTheory.exists_bool_perspectiveFDiv_interior_and_singular`: Bernoulli evaluation
  and evaluations on interior and mutually singular binary distributions.

## References

* Tomohiro Nishiyama, *On Relations Between Tight Bounds for Symmetric $f$-Divergences and
  Binary Divergences*, arXiv:2210.09571 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Extended-real recession slope -/

section RecessionSlope

/-- Right-hand recession slope `lim_{u → ∞} f(u) / u ∈ [-∞, +∞]` in `EReal`, defined via
`fDivAtZero (fDivDual f)`. -/
noncomputable def fDivRecessionSlope (f : ℝ → ℝ) : EReal :=
  fDivAtZero (fDivDual f)

/-- Definitional unfolding of `fDivRecessionSlope`. -/
theorem fDivRecessionSlope_def (f : ℝ → ℝ) :
    fDivRecessionSlope f = fDivAtZero (fDivDual f) := by rfl

/-- For any function `f` convex on `(0, ∞)`, `((f u / u : ℝ) : EReal)` converges as `u → ∞` to
`fDivRecessionSlope f`. -/
theorem tendsto_fDivRecessionSlope {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    Tendsto (fun u : ℝ ↦ ((f u / u : ℝ) : EReal)) atTop (𝓝 (fDivRecessionSlope f)) := by
  have ht_dual := tendsto_fDivAtZero (convexOn_fDivDual hf)
  have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
      (eventually_atTop.mpr ⟨1, fun u hu ↦ inv_pos.mpr (zero_lt_one.trans_le hu)⟩)
  refine (ht_dual.comp hinv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [Function.comp_apply, fDivDual_def, inv_inv, div_eq_inv_mul]

/-- For any function `f` convex on `(0, ∞)`, `fDivRecessionSlope f ≠ ⊥`. -/
theorem fDivRecessionSlope_ne_bot {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    fDivRecessionSlope f ≠ ⊥ :=
  fDivAtZero_ne_bot (convexOn_fDivDual hf)

end RecessionSlope

/-! ### Shifted perspective integrand on `ℝ × ℝ` -/

section PerspectiveIntegrand

/-- Shifted extended-nonnegative perspective integrand of a generator `f` with slope parameter `a`
evaluated at densities `p, q : ℝ`: equals `q * fDivShifted f a (p / q)` for `q > 0`,
`p * fDivShifted (fDivDual f) (-a) 0` for `q ≤ 0 < p`, and `0` when `p, q ≤ 0`. -/
noncomputable def perspectiveFDivIntegrand (f : ℝ → ℝ) (a p q : ℝ) : ℝ≥0∞ :=
  if 0 < q then ENNReal.ofReal q * fDivShifted f a (p / q)
  else if 0 < p then ENNReal.ofReal p * fDivShifted (fDivDual f) (-a) 0
  else 0

/-- Definitional unfolding of `perspectiveFDivIntegrand`. -/
theorem perspectiveFDivIntegrand_def (f : ℝ → ℝ) (a p q : ℝ) :
    perspectiveFDivIntegrand f a p q =
      if 0 < q then ENNReal.ofReal q * fDivShifted f a (p / q)
      else if 0 < p then ENNReal.ofReal p * fDivShifted (fDivDual f) (-a) 0
      else 0 := by rfl

/-- Evaluation of `perspectiveFDivIntegrand` when `0 < q`. -/
theorem perspectiveFDivIntegrand_of_pos_right (f : ℝ → ℝ) (a p : ℝ) {q : ℝ} (hq : 0 < q) :
    perspectiveFDivIntegrand f a p q = ENNReal.ofReal q * fDivShifted f a (p / q) := by
  rw [perspectiveFDivIntegrand_def, ite_eq_left hq]

/-- Evaluation of `perspectiveFDivIntegrand` when `q ≤ 0` and `0 < p`. -/
theorem perspectiveFDivIntegrand_of_nonpos_right_of_pos_left (f : ℝ → ℝ) (a : ℝ) {p q : ℝ}
    (hp : 0 < p) (hq : q ≤ 0) :
    perspectiveFDivIntegrand f a p q = ENNReal.ofReal p * fDivShifted (fDivDual f) (-a) 0 := by
  rw [perspectiveFDivIntegrand_def, ite_eq_right (not_lt.mpr hq), ite_eq_left hp]

/-- Evaluation of `perspectiveFDivIntegrand` when `p = 0` and `q = 0`. -/
@[simp, grind =]
theorem perspectiveFDivIntegrand_zero_zero (f : ℝ → ℝ) (a : ℝ) :
    perspectiveFDivIntegrand f a 0 0 = 0 := by
  simp [perspectiveFDivIntegrand_def]

/-- Diagonal vanishing of `perspectiveFDivIntegrand` for `p ≥ 0` when `f 1 = 0`. -/
@[simp, grind =]
theorem perspectiveFDivIntegrand_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (a : ℝ) {p : ℝ}
    (hp : 0 ≤ p) :
    perspectiveFDivIntegrand f a p p = 0 := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  · rw [perspectiveFDivIntegrand_of_pos_right f a p hp_pos, div_self hp_pos.ne',
      fDivShifted_one hf1, mul_zero]

/-- Interior evaluation of `perspectiveFDivIntegrand` when `0 < p` and `0 < q`. -/
theorem perspectiveFDivIntegrand_of_pos_of_pos (f : ℝ → ℝ) (a : ℝ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    perspectiveFDivIntegrand f a p q = ENNReal.ofReal (q * f (p / q) - a * (p - q)) := by
  rw [perspectiveFDivIntegrand_of_pos_right f a p hq, fDivShifted_of_pos f a (div_pos hp hq),
    ← ENNReal.ofReal_mul hq.le]
  congr 1; field_simp [hq.ne']

/-- **Positive homogeneity of degree one**: for `0 ≤ c`,
`perspectiveFDivIntegrand f a (c * p) (c * q)` equals
`ENNReal.ofReal c * perspectiveFDivIntegrand f a p q`. -/
theorem perspectiveFDivIntegrand_smul (f : ℝ → ℝ) (a : ℝ) {c p q : ℝ} (hc : 0 ≤ c) :
    perspectiveFDivIntegrand f a (c * p) (c * q) =
      ENNReal.ofReal c * perspectiveFDivIntegrand f a p q := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · by_cases hq : 0 < q
    · have hcq : 0 < c * q := mul_pos hc_pos hq
      rw [perspectiveFDivIntegrand_of_pos_right f a _ hcq,
        perspectiveFDivIntegrand_of_pos_right f a p hq,
        mul_div_mul_left _ _ hc_pos.ne', ENNReal.ofReal_mul hc, mul_assoc]
    · have hcq_le : c * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (not_lt.mp hq)
      by_cases hp : 0 < p
      · have hcp : 0 < c * p := mul_pos hc_pos hp
        rw [perspectiveFDivIntegrand_of_nonpos_right_of_pos_left f a hcp hcq_le,
          perspectiveFDivIntegrand_of_nonpos_right_of_pos_left f a hp (not_lt.mp hq),
          ENNReal.ofReal_mul hc, mul_assoc]
      · have hcp_le : c * p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (not_lt.mp hp)
        rw [perspectiveFDivIntegrand_def, ite_eq_right (not_lt.mpr hcq_le),
          ite_eq_right (not_lt.mpr hcp_le), perspectiveFDivIntegrand_def, ite_eq_right hq,
          ite_eq_right hp, mul_zero]

private lemma fDivShifted_fDivDual_dual_zero (f : ℝ → ℝ) (a : ℝ) :
    fDivShifted (fDivDual (fDivDual f)) (-(-a)) 0 = fDivShifted f a 0 := by
  rw [fDivShifted_of_nonpos _ _ le_rfl, fDivShifted_of_nonpos _ _ le_rfl, neg_neg]
  refine iSup_congr fun s ↦ ?_
  rw [fDivDual_dual f s.property.1]

/-- **Duality symmetry of the perspective integrand**: for `0 ≤ p, q`,
`perspectiveFDivIntegrand (fDivDual f) (-a) q p = perspectiveFDivIntegrand f a p q`. -/
theorem perspectiveFDivIntegrand_dual (f : ℝ → ℝ) (a : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    perspectiveFDivIntegrand (fDivDual f) (-a) q p = perspectiveFDivIntegrand f a p q := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · rcases hq.eq_or_lt with rfl | hq_pos
    · simp
    · rw [perspectiveFDivIntegrand_of_nonpos_right_of_pos_left _ _ hq_pos le_rfl,
        perspectiveFDivIntegrand_of_pos_right _ _ 0 hq_pos, zero_div,
        fDivShifted_fDivDual_dual_zero]
  · rcases hq.eq_or_lt with rfl | hq_pos
    · rw [perspectiveFDivIntegrand_of_pos_right _ _ 0 hp_pos, zero_div,
        perspectiveFDivIntegrand_of_nonpos_right_of_pos_left _ _ hp_pos le_rfl]
    · rw [perspectiveFDivIntegrand_of_pos_of_pos _ _ hq_pos hp_pos,
        perspectiveFDivIntegrand_of_pos_of_pos _ _ hp_pos hq_pos]
      congr 1; rw [fDivDual_def, inv_div]
      calc p * ((q / p) * f (p / q)) - (-a) * (q - p)
          = q * f (p / q) - a * (p - q) := by field_simp [hp_pos.ne']; ring

/-- Borel measurability of `x ↦ perspectiveFDivIntegrand f a (p x) (q x)` for measurable
functions `p, q : α → ℝ` and `f` convex on `(0, ∞)`. -/
@[fun_prop]
theorem measurable_perspectiveFDivIntegrand {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (a : ℝ) {p q : α → ℝ} (hp : Measurable p)
    (hq : Measurable q) :
    Measurable (fun x ↦ perspectiveFDivIntegrand f a (p x) (q x)) := by
  have hm₁ : Measurable (fun x ↦ ENNReal.ofReal (q x) * fDivShifted f a (p x / q x)) :=
    (ENNReal.measurable_ofReal.comp hq).mul ((measurable_fDivShifted hf a).comp (hp.div hq))
  have hm₂ : Measurable (fun x ↦ ENNReal.ofReal (p x) * fDivShifted (fDivDual f) (-a) 0) :=
    (ENNReal.measurable_ofReal.comp hp).mul measurable_const
  exact hm₁.piecewise (measurableSet_lt measurable_const hq)
    (hm₂.piecewise (measurableSet_lt measurable_const hp) measurable_const)

/-- **Pointwise subgradient exchange identity** for `perspectiveFDivIntegrand` when `p, q ≥ 0`. -/
theorem perspectiveFDivIntegrand_add_subgrad_diff {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a b : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t)
    (hb : ∀ t > 0, b * (t - 1) ≤ f t) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    perspectiveFDivIntegrand f a p q + ENNReal.ofReal (max (a - b) 0) * ENNReal.ofReal p +
        ENNReal.ofReal (max (b - a) 0) * ENNReal.ofReal q =
      perspectiveFDivIntegrand f b p q + ENNReal.ofReal (max (b - a) 0) * ENNReal.ofReal p +
        ENNReal.ofReal (max (a - b) 0) * ENNReal.ofReal q := by
  set cp := max (a - b) 0; set cm := max (b - a) 0
  rcases hq.eq_or_lt with rfl | hq_pos
  · rcases hp.eq_or_lt with rfl | hp_pos
    · simp
    · have hdual := fDivShifted_add_subgrad_exchange (convexOn_fDivDual hf) (fDivDual_one hf1)
        (fun t ht ↦ fDivDual_subgrad_le hb ht) (fun t ht ↦ fDivDual_subgrad_le ha ht) le_rfl
      have hcp_eq : max (-b - -a) 0 = cp := by dsimp [cp]; congr 1; ring
      have hcm_eq : max (-a - -b) 0 = cm := by dsimp [cm]; congr 1; ring
      rw [hcp_eq, hcm_eq] at hdual
      have hmul := congrArg (ENNReal.ofReal p * ·) hdual
      simp only [mul_add, ENNReal.ofReal_zero, mul_zero, add_zero] at hmul
      rw [perspectiveFDivIntegrand_of_nonpos_right_of_pos_left f a hp_pos le_rfl,
        perspectiveFDivIntegrand_of_nonpos_right_of_pos_left f b hp_pos le_rfl, ENNReal.ofReal_zero,
        mul_zero, add_zero, mul_zero, add_zero]
      calc ENNReal.ofReal p * fDivShifted (fDivDual f) (-a) 0 + ENNReal.ofReal cp * ENNReal.ofReal p
          = ENNReal.ofReal p * fDivShifted (fDivDual f) (-a) 0 +
              ENNReal.ofReal p * ENNReal.ofReal cp := by rw [mul_comm (ENNReal.ofReal cp)]
        _ = ENNReal.ofReal p * fDivShifted (fDivDual f) (-b) 0 +
              ENNReal.ofReal p * ENNReal.ofReal cm := hmul.symm
        _ = ENNReal.ofReal p * fDivShifted (fDivDual f) (-b) 0 +
              ENNReal.ofReal cm * ENNReal.ofReal p := by rw [mul_comm (ENNReal.ofReal cm)]
  · have h := fDivShifted_add_subgrad_exchange hf hf1 ha hb (div_nonneg hp hq_pos.le)
    have hmul := congrArg (ENNReal.ofReal q * ·) h
    simp only [mul_add] at hmul
    have hp_eq : ENNReal.ofReal q * (ENNReal.ofReal cp * ENNReal.ofReal (p / q)) =
        ENNReal.ofReal cp * ENNReal.ofReal p := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul hq_pos.le, mul_div_cancel₀ _ hq_pos.ne', mul_comm]
    have hp_eq' : ENNReal.ofReal q * (ENNReal.ofReal cm * ENNReal.ofReal (p / q)) =
        ENNReal.ofReal cm * ENNReal.ofReal p := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul hq_pos.le, mul_div_cancel₀ _ hq_pos.ne', mul_comm]
    rw [hp_eq, hp_eq'] at hmul
    rw [perspectiveFDivIntegrand_of_pos_right f a p hq_pos,
      perspectiveFDivIntegrand_of_pos_right f b p hq_pos]
    rw [mul_comm (ENNReal.ofReal q) (ENNReal.ofReal cm),
      mul_comm (ENNReal.ofReal q) (ENNReal.ofReal cp)] at hmul
    exact hmul

/-- **Canonical bridge for the perspective integrand**: for `f` convex on `(0, ∞)` with `f 1 = 0`
and `0 ≤ p, q`, `perspectiveFDivIntegrand f (fDivSubgrad f) p q = csiszarPerspective f p q`. -/
theorem perspectiveFDivIntegrand_eq_csiszarPerspective {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    perspectiveFDivIntegrand f (fDivSubgrad f) p q = csiszarPerspective f p q := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · rcases hp.eq_or_lt with rfl | hp_pos
    · simp
    · rw [perspectiveFDivIntegrand_of_nonpos_right_of_pos_left f (fDivSubgrad f) hp_pos le_rfl,
        csiszarPerspective_of_nonpos f p le_rfl, fDivRecession_eq_fDivShifted_dual hf hf1]
  · rw [perspectiveFDivIntegrand_of_pos_right f (fDivSubgrad f) p hq_pos,
      csiszarPerspective_of_pos f p hq_pos, fDivIntegrand_def]

end PerspectiveIntegrand

/-! ### Perspective $f$-divergence, invariance, duality, and classical bridges -/

section MeasurePerspectiveFDiv

variable {α : Type*} [MeasurableSpace α]

/-- **Perspective Csiszár $f$-divergence** `D_f(μ ‖ ν)` in `ℝ≥0∞`, defined for all measures
`μ, ν` via the positively homogeneous shifted integrand against the dominating measure `μ + ν`. -/
noncomputable def perspectiveFDiv (f : ℝ → ℝ) (μ ν : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, perspectiveFDivIntegrand f (fDivSubgrad f)
    ((μ.rnDeriv (μ + ν) x).toReal) ((ν.rnDeriv (μ + ν) x).toReal) ∂(μ + ν)

/-- Definitional unfolding of `perspectiveFDiv`. -/
theorem perspectiveFDiv_def (f : ℝ → ℝ) (μ ν : Measure α) :
    perspectiveFDiv f μ ν =
      ∫⁻ x, perspectiveFDivIntegrand f (fDivSubgrad f)
        ((μ.rnDeriv (μ + ν) x).toReal) ((ν.rnDeriv (μ + ν) x).toReal) ∂(μ + ν) := by rfl

/-- Self-divergence vanishes for any `σ`-finite measure when `f 1 = 0`. -/
@[simp, grind =]
theorem perspectiveFDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (μ : Measure α) [SigmaFinite μ] :
    perspectiveFDiv f μ μ = 0 := by
  rw [perspectiveFDiv_def, ← two_smul ℝ≥0 μ]
  have hwd : μ = ((2 : ℝ≥0) • μ).withDensity (fun _ ↦ (2 : ℝ≥0∞)⁻¹) := by
    ext s hs
    rw [withDensity_apply _ hs, setLIntegral_const, smul_apply,
      ENNReal.smul_def, smul_eq_mul, ENNReal.coe_ofNat, mul_left_comm, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hrn0 : (((2 : ℝ≥0) • μ).withDensity (fun _ ↦ (2 : ℝ≥0∞)⁻¹)).rnDeriv ((2 : ℝ≥0) • μ) =ᵐ[
      (2 : ℝ≥0) • μ] fun _ ↦ (2 : ℝ≥0∞)⁻¹ :=
    Measure.rnDeriv_withDensity ((2 : ℝ≥0) • μ) measurable_const
  have hrn : μ.rnDeriv ((2 : ℝ≥0) • μ) =ᵐ[(2 : ℝ≥0) • μ] fun _ ↦ (2 : ℝ≥0∞)⁻¹ := by
    simpa only [← hwd] using hrn0
  refine (lintegral_congr_ae (g := 0) ?_).trans lintegral_zero
  filter_upwards [hrn] with x hx
  simp only [Pi.zero_apply, hx]
  exact perspectiveFDivIntegrand_self hf1 _ ENNReal.toReal_nonneg

/-- **Dominating-measure invariance** for an arbitrary slope `a : ℝ`: for any finite measures
`μ, ν` and any `σ`-finite dominating measure `ξ` with `μ ≪ ξ` and `ν ≪ ξ`, the Lebesgue integral
of `perspectiveFDivIntegrand f a` against `μ + ν` equals its Lebesgue integral against `ξ`. -/
theorem perspectiveFDiv_eq_lintegral_of_ac_subgrad {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {μ ν ξ : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ξ]
    (hμξ : μ ≪ ξ) (hνξ : ν ≪ ξ) (a : ℝ) :
    ∫⁻ x, perspectiveFDivIntegrand f a
        ((μ.rnDeriv (μ + ν) x).toReal) ((ν.rnDeriv (μ + ν) x).toReal) ∂(μ + ν) =
      ∫⁻ x, perspectiveFDivIntegrand f a
        ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal) ∂ξ := by
  set ρ := μ + ν
  have hρξ : ρ ≪ ξ := hμξ.add_left hνξ
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hm_ρ : Measurable fun x ↦ perspectiveFDivIntegrand f a
      ((μ.rnDeriv ρ x).toReal) ((ν.rnDeriv ρ x).toReal) :=
    measurable_perspectiveFDivIntegrand hf a (μ.measurable_rnDeriv ρ).ennreal_toReal
      (ν.measurable_rnDeriv ρ).ennreal_toReal
  have hcongr : (fun x ↦ perspectiveFDivIntegrand f a
        ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal)) =ᵐ[ξ]
      fun x ↦ ρ.rnDeriv ξ x * perspectiveFDivIntegrand f a
        ((μ.rnDeriv ρ x).toReal) ((ν.rnDeriv ρ x).toReal) := by
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := ξ) hμρ,
      Measure.rnDeriv_mul_rnDeriv (κ := ξ) hνρ, ρ.rnDeriv_ne_top ξ] with x hxμ hxν hρtop
    have hμx : (μ.rnDeriv ξ x).toReal =
        (ρ.rnDeriv ξ x).toReal * (μ.rnDeriv ρ x).toReal := by
      rw [← hxμ, Pi.mul_apply, ENNReal.toReal_mul, mul_comm]
    have hνx : (ν.rnDeriv ξ x).toReal =
        (ρ.rnDeriv ξ x).toReal * (ν.rnDeriv ρ x).toReal := by
      rw [← hxν, Pi.mul_apply, ENNReal.toReal_mul, mul_comm]
    rw [hμx, hνx, perspectiveFDivIntegrand_smul f a ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hρtop]
  rw [lintegral_congr_ae hcongr, lintegral_rnDeriv_mul hρξ hm_ρ.aemeasurable]

/-- **Dominating-measure invariance** of `perspectiveFDiv`: for finite measures `μ, ν` and any
`σ`-finite dominating measure `ξ` with `μ ≪ ξ` and `ν ≪ ξ`, `perspectiveFDiv f μ ν` equals
`∫⁻ x, perspectiveFDivIntegrand f (fDivSubgrad f) (μ.rnDeriv ξ x).toReal (ν.rnDeriv ξ x).toReal ∂ξ`.
-/
theorem perspectiveFDiv_eq_lintegral_of_ac {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {μ ν ξ : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ξ]
    (hμξ : μ ≪ ξ) (hνξ : ν ≪ ξ) :
    perspectiveFDiv f μ ν =
      ∫⁻ x, perspectiveFDivIntegrand f (fDivSubgrad f)
        ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal) ∂ξ := by
  rw [perspectiveFDiv_def, perspectiveFDiv_eq_lintegral_of_ac_subgrad hf hμξ hνξ]

/-- **Subgradient invariance** for equal-mass finite measures (in particular probability measures):
for any subgradient `a` at `1` and any `σ`-finite dominating measure `ξ`, `perspectiveFDiv f μ ν`
equals `∫⁻ x, perspectiveFDivIntegrand f a (μ.rnDeriv ξ x).toReal (ν.rnDeriv ξ x).toReal ∂ξ`. -/
theorem perspectiveFDiv_eq_lintegral_of_subgrad {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) {μ ν ξ : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ξ] (hmass : μ Set.univ = ν Set.univ)
    (hμξ : μ ≪ ξ) (hνξ : ν ≪ ξ) :
    perspectiveFDiv f μ ν =
      ∫⁻ x, perspectiveFDivIntegrand f a
        ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal) ∂ξ := by
  rw [perspectiveFDiv_eq_lintegral_of_ac hf hμξ hνξ]
  set b := fDivSubgrad f
  have hb : ∀ t > 0, b * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  set cp := max (b - a) 0; set cm := max (a - b) 0
  have hp_meas : Measurable fun x ↦ (μ.rnDeriv ξ x).toReal :=
    (μ.measurable_rnDeriv ξ).ennreal_toReal
  have hq_meas : Measurable fun x ↦ (ν.rnDeriv ξ x).toReal :=
    (ν.measurable_rnDeriv ξ).ennreal_toReal
  have hm_of_p : Measurable fun x ↦ ENNReal.ofReal ((μ.rnDeriv ξ x).toReal) :=
    ENNReal.measurable_ofReal.comp hp_meas
  have hm_of_q : Measurable fun x ↦ ENNReal.ofReal ((ν.rnDeriv ξ x).toReal) :=
    ENNReal.measurable_ofReal.comp hq_meas
  have hp_int : ∫⁻ x, ENNReal.ofReal ((μ.rnDeriv ξ x).toReal) ∂ξ = μ Set.univ := by
    have hae : (fun x ↦ ENNReal.ofReal ((μ.rnDeriv ξ x).toReal)) =ᵐ[ξ] μ.rnDeriv ξ :=
      (μ.rnDeriv_ne_top ξ).mono fun _ hx ↦ ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hμξ]
  have hq_int : ∫⁻ x, ENNReal.ofReal ((ν.rnDeriv ξ x).toReal) ∂ξ = ν Set.univ := by
    have hae : (fun x ↦ ENNReal.ofReal ((ν.rnDeriv ξ x).toReal)) =ᵐ[ξ] ν.rnDeriv ξ :=
      (ν.rnDeriv_ne_top ξ).mono fun _ hx ↦ ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hνξ]
  have hpt : ∀ x,
      perspectiveFDivIntegrand f b ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal) +
          ENNReal.ofReal cp * ENNReal.ofReal ((μ.rnDeriv ξ x).toReal) +
          ENNReal.ofReal cm * ENNReal.ofReal ((ν.rnDeriv ξ x).toReal) =
        perspectiveFDivIntegrand f a ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal) +
          ENNReal.ofReal cm * ENNReal.ofReal ((μ.rnDeriv ξ x).toReal) +
          ENNReal.ofReal cp * ENNReal.ofReal ((ν.rnDeriv ξ x).toReal) :=
    fun x ↦ perspectiveFDivIntegrand_add_subgrad_diff hf hf1 hb ha
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hint := lintegral_congr hpt (μ := ξ)
  have hmb : Measurable fun x ↦ perspectiveFDivIntegrand f b
      ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal) :=
    measurable_perspectiveFDivIntegrand hf b hp_meas hq_meas
  have hma : Measurable fun x ↦ perspectiveFDivIntegrand f a
      ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal) :=
    measurable_perspectiveFDivIntegrand hf a hp_meas hq_meas
  have hlhs : ∫⁻ x, (perspectiveFDivIntegrand f b
      ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal) +
        ENNReal.ofReal cp * ENNReal.ofReal ((μ.rnDeriv ξ x).toReal) +
        ENNReal.ofReal cm * ENNReal.ofReal ((ν.rnDeriv ξ x).toReal)) ∂ξ =
      (∫⁻ x, perspectiveFDivIntegrand f b
        ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal) ∂ξ) +
        (ENNReal.ofReal cp * ν Set.univ + ENNReal.ofReal cm * ν Set.univ) := by
    rw [lintegral_add_left (f := fun x ↦ perspectiveFDivIntegrand f b
          ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal) +
          ENNReal.ofReal cp * ENNReal.ofReal ((μ.rnDeriv ξ x).toReal))
        (hmb.add (measurable_const.mul hm_of_p)),
      lintegral_add_left (f := fun x ↦ perspectiveFDivIntegrand f b
          ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal)) hmb,
      lintegral_const_mul _ hm_of_p, lintegral_const_mul _ hm_of_q,
      hp_int, hq_int, hmass, add_assoc]
  have hrhs : ∫⁻ x, (perspectiveFDivIntegrand f a
      ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal) +
        ENNReal.ofReal cm * ENNReal.ofReal ((μ.rnDeriv ξ x).toReal) +
        ENNReal.ofReal cp * ENNReal.ofReal ((ν.rnDeriv ξ x).toReal)) ∂ξ =
      (∫⁻ x, perspectiveFDivIntegrand f a
        ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal) ∂ξ) +
        (ENNReal.ofReal cp * ν Set.univ + ENNReal.ofReal cm * ν Set.univ) := by
    rw [lintegral_add_left (f := fun x ↦ perspectiveFDivIntegrand f a
          ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal) +
          ENNReal.ofReal cm * ENNReal.ofReal ((μ.rnDeriv ξ x).toReal))
        (hma.add (measurable_const.mul hm_of_p)),
      lintegral_add_left (f := fun x ↦ perspectiveFDivIntegrand f a
          ((μ.rnDeriv ξ x).toReal) ((ν.rnDeriv ξ x).toReal)) hma,
      lintegral_const_mul _ hm_of_p, lintegral_const_mul _ hm_of_q,
      hp_int, hq_int, hmass, add_assoc,
      add_comm (ENNReal.ofReal cm * ν Set.univ) (ENNReal.ofReal cp * ν Set.univ)]
  rw [hlhs, hrhs] at hint
  have hfin : ENNReal.ofReal cp * ν Set.univ + ENNReal.ofReal cm * ν Set.univ ≠ ∞ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν Set.univ),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν Set.univ)⟩
  exact (ENNReal.add_left_inj hfin).mp hint

/-- **Canonical equivalence with `csiszarFDiv`**: for `f` convex on `(0, ∞)` with `f 1 = 0` and
`σ`-finite measures `μ, ν`, `perspectiveFDiv f μ ν = csiszarFDiv f μ ν`. -/
theorem perspectiveFDiv_eq_csiszarFDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    perspectiveFDiv f μ ν = csiszarFDiv f μ ν := by
  rw [perspectiveFDiv_def, csiszarFDiv_eq_lintegral_add hf μ ν]
  exact lintegral_congr fun x ↦
    perspectiveFDivIntegrand_eq_csiszarPerspective hf hf1
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- **Dual swap invariance**: for equal-mass finite measures `μ, ν` (in particular probability
measures) and `f` convex on `(0, ∞)` with `f 1 = 0`,
`perspectiveFDiv (fDivDual f) μ ν = perspectiveFDiv f ν μ`. -/
theorem perspectiveFDiv_dual {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    perspectiveFDiv (fDivDual f) μ ν = perspectiveFDiv f ν μ := by
  rw [perspectiveFDiv_eq_csiszarFDiv (convexOn_fDivDual hf) (fDivDual_one hf1),
    perspectiveFDiv_eq_csiszarFDiv hf hf1, csiszarFDiv_dual hf hf1 hmass]

/-- **Unshifted integral formula for bounded nonnegative generators**: when `f ≥ 0` on `(0, ∞)`
with `f 1 = 0`, finite right-hand limit `f 0` at `0`, and finite recession slope `c`,
`perspectiveFDiv f μ ν` equals the `ENNReal.ofReal` integral over `μ + ν` (hence any `ξ`). -/
theorem perspectiveFDiv_eq_lintegral_of_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hnonneg : ∀ t > 0, 0 ≤ f t) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {c : ℝ} (hc : Tendsto (fun u : ℝ ↦ f u / u) atTop (𝓝 c))
    {μ ν ξ : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ξ]
    (hmass : μ Set.univ = ν Set.univ) (hμξ : μ ≪ ξ) (hνξ : ν ≪ ξ) :
    perspectiveFDiv f μ ν = ∫⁻ x, ENNReal.ofReal (
      let p := (μ.rnDeriv ξ x).toReal
      let q := (ν.rnDeriv ξ x).toReal
      if 0 < q then (if 0 < p then q * f (p / q) else q * f 0)
      else p * c) ∂ξ := by
  rw [perspectiveFDiv_eq_csiszarFDiv hf hf1]
  exact csiszarFDiv_eq_lintegral_of_nonneg hf hf1 hnonneg hcont0 hc hmass hμξ hνξ

/-- **Coincidence with `fDiv` under absolute continuity**: for probability measures `μ ≪ ν` and
convex `f` on `(0, ∞)`, `perspectiveFDiv f μ ν = fDiv f μ ν`. -/
theorem perspectiveFDiv_eq_fDiv_of_ac {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    perspectiveFDiv f μ ν = fDiv f μ ν := by
  rw [perspectiveFDiv_eq_lintegral_of_ac hf hμν Measure.AbsolutelyContinuous.rfl, fDiv_of_ac f hμν]
  refine lintegral_congr_ae ?_
  filter_upwards [ν.rnDeriv_self] with x hx
  simp [hx, perspectiveFDivIntegrand_of_pos_right _ _ _ zero_lt_one, fDivIntegrand_def]

/-- **Unconditional Kullback–Leibler bridge**: for all probability measures `μ, ν` (without
assuming `μ ≪ ν`), `perspectiveFDiv (fun t ↦ t * Real.log t) μ ν = klDiv μ ν`. -/
theorem perspectiveFDiv_mul_log_eq_klDiv (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    perspectiveFDiv (fun t : ℝ ↦ t * Real.log t) μ ν = klDiv μ ν := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  rw [perspectiveFDiv_eq_csiszarFDiv hcvx (by simp), csiszarFDiv_mul_log]

private lemma convexOn_half_sqrt_sub_one_sq :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt t - 1) ^ 2) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hyy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hsq : a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hnonneg : 0 ≤ a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by positivity
    have hdecomp : a * x + b * y - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
        a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      simp only [ha1, sub_sq, add_sq, mul_pow, hxx, hyy]
      ring
    linarith
  have h1 : (1 / 2 : ℝ) * (Real.sqrt (a * x + b * y) - 1) ^ 2 =
      (1 / 2 : ℝ) * (a * x + b * y) + (1 / 2 : ℝ) - Real.sqrt (a * x + b * y) := by
    rw [sub_sq, Real.sq_sqrt (by linarith [mul_nonneg ha hx.le, mul_nonneg hb hy.le])]; ring
  have h2 : a * ((1 / 2 : ℝ) * (Real.sqrt x - 1) ^ 2) + b * ((1 / 2 : ℝ) * (Real.sqrt y - 1) ^ 2) =
      (1 / 2 : ℝ) * (a * x + b * y) + (1 / 2 : ℝ) - (a * Real.sqrt x + b * Real.sqrt y) := by
    rw [sub_sq, sub_sq, hxx, hyy]
    linear_combination (1 / 2 : ℝ) * hab
  simp only [smul_eq_mul]
  linarith

/-- **Unconditional squared Hellinger bridge**: for all probability measures `μ, ν`,
`perspectiveFDiv (fun t ↦ (1 / 2) * (Real.sqrt t - 1) ^ 2) μ ν = ehellingerSq μ ν`. -/
theorem perspectiveFDiv_half_sqrt_sub_one_sq_eq_ehellingerSq (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    perspectiveFDiv (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt t - 1) ^ 2) μ ν = ehellingerSq μ ν := by
  set f := fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt t - 1) ^ 2
  have hf1 : f 1 = 0 := by simp [f]
  have hf0 : f 0 = 1 / 2 := by simp [f]
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    have hc : Continuous f := by fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hrec : Tendsto (fun u : ℝ ↦ f u / u) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hev : (fun u : ℝ ↦ f u / u) =ᶠ[atTop]
        fun u : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * u⁻¹ - (Real.sqrt u)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      dsimp [f]
      rw [sub_sq, Real.sq_sqrt hu.le]
      have hsq : Real.sqrt u / u = (Real.sqrt u)⁻¹ := by
        rw [div_eq_iff hu.ne', inv_mul_eq_div, eq_div_iff (Real.sqrt_pos.mpr hu).ne',
          Real.mul_self_sqrt hu.le]
      calc (1 / 2 : ℝ) * (u - 2 * Real.sqrt u * 1 + 1 ^ 2) / u
          = (1 / 2 : ℝ) + (1 / 2 : ℝ) * u⁻¹ - Real.sqrt u / u := by field_simp [hu.ne']; ring
        _ = (1 / 2 : ℝ) + (1 / 2 : ℝ) * u⁻¹ - (Real.sqrt u)⁻¹ := by rw [hsq]
    have hlim : Tendsto (fun u : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * u⁻¹ - (Real.sqrt u)⁻¹)
        atTop (𝓝 ((1 / 2 : ℝ) + (1 / 2 : ℝ) * 0 - 0)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).sub
        (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
    refine (by simpa using hlim : Tendsto (fun u : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * u⁻¹ -
      (Real.sqrt u)⁻¹) atTop (𝓝 (1 / 2 : ℝ))).congr' hev.symm
  rw [perspectiveFDiv_eq_lintegral_of_nonneg convexOn_half_sqrt_sub_one_sq hf1
      (fun _ _ ↦ by positivity) hcont0 hrec (by simp)
      (Measure.AbsolutelyContinuous.rfl.add_right ν)
      (Measure.AbsolutelyContinuous.rfl.add_right' μ),
    ehellingerSq_def, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  set p := (μ.rnDeriv (μ + ν) x).toReal; set q := (ν.rnDeriv (μ + ν) x).toReal
  have hp : 0 ≤ p := ENNReal.toReal_nonneg; have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
  rw [hhalf, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  by_cases hq_pos : 0 < q
  · rcases hp.eq_or_lt with hp0 | hp_pos
    · rw [← hp0, ite_eq_left hq_pos, ite_eq_right (lt_irrefl 0),
        show (1 / 2 : ℝ) * (Real.sqrt 0 - 1) ^ 2 = f 0 from rfl, hf0, Real.sqrt_zero, zero_sub,
        neg_sq, Real.sq_sqrt hq_pos.le, mul_comm]
    · rw [ite_eq_left hq_pos, ite_eq_left hp_pos]
      have hpp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
      have hqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq_pos.le
      rw [Real.sqrt_div hp_pos.le, sub_sq, sub_sq, hpp, hqq]
      field_simp [hq_pos.ne']
      rw [hqq, mul_sub, ← sq, hpp]
      ring
  · have hq0 : q = 0 := le_antisymm (not_lt.mp hq_pos) hq
    rcases hp.eq_or_lt with hp0 | hp_pos
    · rw [← hp0, hq0]; simp
    · rw [ite_eq_right hq_pos, hq0, Real.sqrt_zero, sub_zero, Real.sq_sqrt hp_pos.le, mul_comm]

private lemma jensenShannon_gen_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ (1 / 2 : ℝ) * (t * Real.log t - (t + 1) * Real.log ((t + 1) / 2)) := by
  have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u * Real.log u) := convexOn_mul_log
  have h := hcvx.2 (le_of_lt ht) zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at h
  have hmid : (1 / 2 : ℝ) * t + 1 / 2 * 1 = (t + 1) / 2 := by ring
  rw [hmid] at h
  linarith

private lemma convexOn_jensenShannon_gen :
    ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (t * Real.log t - (t + 1) * Real.log ((t + 1) / 2))) := by
  set g := fun t : ℝ ↦ (1 / 2 : ℝ) * (t * Real.log t - (t + 1) * Real.log ((t + 1) / 2))
  have hdiff : DifferentiableOn ℝ g (Set.Ioi 0) := by
    refine DifferentiableOn.mul (differentiableOn_const _) (DifferentiableOn.sub ?_ ?_)
    · exact differentiableOn_id.mul (Real.differentiableOn_log.mono fun _ hx ↦ hx.ne')
    · refine (differentiableOn_id.add (differentiableOn_const _)).mul ?_
      exact Real.differentiableOn_log.comp
        ((differentiableOn_id.add (differentiableOn_const _)).div_const _)
        (fun x hx ↦ by
          have hx_pos : (0 : ℝ) < x := hx
          change (x + 1) / 2 ≠ 0
          linarith)
  have hderiv1 : Set.EqOn (deriv g) (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (2 * x / (x + 1)))
      (Set.Ioi 0) := by
    intro x hx
    have hx1 : (0 : ℝ) < x + 1 := by linarith [Set.mem_Ioi.mp hx]
    have hd1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x := by
      convert (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne') using 1
      · rfl
      · dsimp; field_simp [hx.ne']
    have hd2 : HasDerivAt (fun t : ℝ ↦ (t + 1) * Real.log ((t + 1) / 2))
        (Real.log ((x + 1) / 2) + 1) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t + 1) / 2) (1 / 2) x := by
        simpa using ((hasDerivAt_id x).add_const 1).div_const 2
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((t + 1) / 2))
          (((x + 1) / 2)⁻¹ * (1 / 2)) x :=
        (Real.hasDerivAt_log (by positivity)).comp x hlin
      convert ((hasDerivAt_id x).add_const 1).mul hlog using 1
      · rfl
      · dsimp; field_simp [hx1.ne']
    have hd : HasDerivAt g ((1 / 2 : ℝ) * (Real.log x - Real.log ((x + 1) / 2))) x := by
      simpa [g] using (hd1.sub hd2).const_mul (1 / 2 : ℝ)
    rw [hd.deriv, ← Real.log_div hx.ne' (by positivity)]
    congr 2; field_simp [hx1.ne']
  have hdiff1 : DifferentiableOn ℝ (deriv g) (Set.Ioi 0) := by
    refine DifferentiableOn.congr ?_ hderiv1
    refine DifferentiableOn.const_mul (Real.differentiableOn_log.comp ?_ fun x hx ↦ ?_) _
    · refine DifferentiableOn.div (differentiableOn_id.const_mul 2)
        (differentiableOn_id.add (differentiableOn_const 1)) fun x hx ↦ ?_
      have : (0 : ℝ) < x := hx
      linarith
    · have hx_pos : (0 : ℝ) < x := hx
      exact ne_of_gt (by positivity)
  refine convexOn_of_deriv2_nonneg (convex_Ioi (0 : ℝ)) hdiff.continuousOn
    (by rwa [interior_Ioi]) (by rwa [interior_Ioi]) ?_
  have hderiv2 : Set.EqOn (deriv (deriv g)) (fun x : ℝ ↦ 1 / (2 * x * (x + 1))) (Set.Ioi 0) := by
    intro x hx
    have hx_pos : (0 : ℝ) < x := hx
    have hx1 : (0 : ℝ) < x + 1 := by linarith
    have hev : deriv g =ᶠ[𝓝 x] fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (2 * t / (t + 1)) :=
      eventually_nhds_iff.mpr ⟨Set.Ioi 0, fun y hy ↦ hderiv1 hy, isOpen_Ioi, hx⟩
    rw [hev.deriv_eq]
    have hquot : HasDerivAt (fun t : ℝ ↦ 2 * t / (t + 1)) (2 / (x + 1) ^ 2) x := by
      convert ((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_id x).add_const 1) hx1.ne' using 1
      · ext t; dsimp
      · simp only [id_eq]; field_simp [hx1.ne']; ring
    have hlog : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (2 * t / (t + 1)))
        ((1 / 2 : ℝ) * ((2 * x / (x + 1))⁻¹ * (2 / (x + 1) ^ 2))) x :=
      ((Real.hasDerivAt_log (by positivity)).comp x hquot).const_mul (1 / 2 : ℝ)
    rw [hlog.deriv]
    field_simp [hx_pos.ne', hx1.ne']
  intro x hx
  rw [interior_Ioi] at hx
  change 0 ≤ deriv (deriv g) x
  rw [hderiv2 hx]
  have hx_pos : (0 : ℝ) < x := hx
  positivity

/-- **Unconditional Jensen–Shannon bridge**: for all probability measures `μ, ν`,
`perspectiveFDiv (fun t ↦ (1 / 2) * (t * Real.log t - (t + 1) * Real.log ((t + 1) / 2))) μ ν =
jensenShannonDiv μ ν`. -/
theorem perspectiveFDiv_jensenShannon_eq_jensenShannonDiv (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    perspectiveFDiv
        (fun t : ℝ ↦ (1 / 2 : ℝ) * (t * Real.log t - (t + 1) * Real.log ((t + 1) / 2))) μ ν =
      jensenShannonDiv μ ν := by
  set fJS := fun t : ℝ ↦ (1 / 2 : ℝ) * (t * Real.log t - (t + 1) * Real.log ((t + 1) / 2))
  have hf1 : fJS 1 = 0 := by simp [fJS]
  have hf0 : fJS 0 = (1 / 2 : ℝ) * Real.log 2 := by
    simp [fJS, Real.log_inv]
  have hcont0 : Tendsto fJS (𝓝[>] 0) (𝓝 (fJS 0)) := by
    have h1 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝 0) (𝓝 0) := by
        simpa using Real.continuous_mul_log.tendsto 0
      exact hc0.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ (t + 1) * Real.log ((t + 1) / 2)) (𝓝[>] 0)
        (𝓝 ((0 + 1) * Real.log ((0 + 1) / 2))) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (t + 1) * Real.log ((t + 1) / 2)) 0 := by
        refine (continuousAt_id.add continuousAt_const).mul ?_
        exact Real.continuousAt_log (by norm_num) |>.comp
          ((continuousAt_id.add continuousAt_const).div_const 2)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto fJS (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * (0 - (0 + 1) * Real.log ((0 + 1) / 2)))) :=
      (h1.sub h2).const_mul (1 / 2 : ℝ)
    simpa [fJS] using hlim
  have hrec : Tendsto (fun u : ℝ ↦ fJS u / u) atTop (𝓝 ((1 / 2 : ℝ) * Real.log 2)) := by
    have hev : (fun u : ℝ ↦ fJS u / u) =ᶠ[atTop]
        fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.log 2 - Real.log (1 + u⁻¹) -
          u⁻¹ * Real.log ((u + 1) / 2)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hu1 : (0 : ℝ) < u + 1 := by linarith
      dsimp [fJS]
      have hlog : Real.log ((u + 1) / 2) = Real.log u + Real.log (1 + u⁻¹) - Real.log 2 := by
        have harg : (u + 1) / 2 = u * (1 + u⁻¹) / 2 := by field_simp [hu.ne']
        rw [harg, Real.log_div (by positivity) two_ne_zero, Real.log_mul hu.ne' (by positivity)]
      rw [hlog]; field_simp [hu.ne']; ring
    have h1 : Tendsto (fun u : ℝ ↦ Real.log (1 + u⁻¹)) atTop (𝓝 (Real.log 1)) := by
      have hadd : Tendsto (fun u : ℝ ↦ (1 : ℝ) + u⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
    have h2 : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.log ((u + 1) / 2)) atTop (𝓝 0) := by
      have hlog_eq : (fun u : ℝ ↦ u⁻¹ * Real.log ((u + 1) / 2)) =ᶠ[atTop]
          fun u : ℝ ↦ u⁻¹ * Real.log u + u⁻¹ * Real.log (1 + u⁻¹) - u⁻¹ * Real.log 2 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        have hu1 : (0 : ℝ) < u + 1 := by linarith
        have harg : (u + 1) / 2 = u * (1 + u⁻¹) / 2 := by field_simp [hu.ne']
        rw [harg, Real.log_div (by positivity) two_ne_zero, Real.log_mul hu.ne' (by positivity)]
        ring
      have ha : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.log u) atTop (𝓝 0) := by
        simpa [div_eq_inv_mul] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hb : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.log (1 + u⁻¹)) atTop (𝓝 (0 * Real.log 1)) :=
        tendsto_inv_atTop_zero.mul h1
      have hc : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.log 2) atTop (𝓝 (0 * Real.log 2)) :=
        tendsto_inv_atTop_zero.mul tendsto_const_nhds
      refine (by simpa using (ha.add hb).sub hc : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.log u +
        u⁻¹ * Real.log (1 + u⁻¹) - u⁻¹ * Real.log 2) atTop (𝓝 0)).congr' hlog_eq.symm
    have hlim : Tendsto (fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.log 2 - Real.log (1 + u⁻¹) -
        u⁻¹ * Real.log ((u + 1) / 2))) atTop (𝓝 ((1 / 2 : ℝ) * (Real.log 2 - Real.log 1 - 0))) :=
      ((tendsto_const_nhds.sub h1).sub h2).const_mul (1 / 2 : ℝ)
    refine (by simpa using hlim : Tendsto (fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.log 2 -
      Real.log (1 + u⁻¹) - u⁻¹ * Real.log ((u + 1) / 2))) atTop
        (𝓝 ((1 / 2 : ℝ) * Real.log 2))).congr' hev.symm
  set ξ := μ + ν
  have hμξ : μ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνξ : ν ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  rw [perspectiveFDiv_eq_lintegral_of_nonneg convexOn_jensenShannon_gen hf1
    (fun _ ht ↦ jensenShannon_gen_nonneg ht) hcont0 hrec (by simp) hμξ hνξ]
  set m : Measure α := (2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν
  have hm_prob : IsProbabilityMeasure m := by
    refine ⟨?_⟩
    simp only [m, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
      ENNReal.coe_inv two_ne_zero]
    exact ENNReal.inv_two_add_inv_two
  have hmξ : m ≪ ξ := (hμξ.smul_left _).add_left (hνξ.smul_left _)
  have hcvx_kl : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have ha1 : ∀ t > 0, (1 : ℝ) * (t - 1) ≤ t * Real.log t := fun t ht ↦ by
    have h := klFun_nonneg ht.le; rw [klFun_apply] at h; linarith
  rw [jensenShannonDiv_def, ← perspectiveFDiv_mul_log_eq_klDiv μ m,
    ← perspectiveFDiv_mul_log_eq_klDiv ν m,
    perspectiveFDiv_eq_lintegral_of_subgrad hcvx_kl (by simp) ha1 (by simp) hμξ hmξ,
    perspectiveFDiv_eq_lintegral_of_subgrad hcvx_kl (by simp) ha1 (by simp) hνξ hmξ,
    ← lintegral_const_mul _ (measurable_perspectiveFDivIntegrand hcvx_kl 1
      (μ.measurable_rnDeriv ξ).ennreal_toReal (m.measurable_rnDeriv ξ).ennreal_toReal),
    ← lintegral_const_mul _ (measurable_perspectiveFDivIntegrand hcvx_kl 1
      (ν.measurable_rnDeriv ξ).ennreal_toReal (m.measurable_rnDeriv ξ).ennreal_toReal),
    ← lintegral_add_left ((measurable_perspectiveFDivIntegrand hcvx_kl 1
      (μ.measurable_rnDeriv ξ).ennreal_toReal
      (m.measurable_rnDeriv ξ).ennreal_toReal).const_mul _)]
  refine lintegral_congr_ae ?_
  have hm_rn : m.rnDeriv ξ =ᵐ[ξ] (2⁻¹ : ℝ≥0) • μ.rnDeriv ξ + (2⁻¹ : ℝ≥0) • ν.rnDeriv ξ := by
    have h1 := Measure.rnDeriv_add' ((2⁻¹ : ℝ≥0) • μ) ((2⁻¹ : ℝ≥0) • ν) ξ
    have h2 := Measure.rnDeriv_smul_left' μ ξ (2⁻¹ : ℝ≥0)
    have h3 := Measure.rnDeriv_smul_left' ν ξ (2⁻¹ : ℝ≥0)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    simp [m, hx1, hx2, hx3]
  filter_upwards [hm_rn, μ.rnDeriv_ne_top ξ, ν.rnDeriv_ne_top ξ] with x hmx hμtop hνtop
  set p := (μ.rnDeriv ξ x).toReal; set q := (ν.rnDeriv ξ x).toReal
  have hp : 0 ≤ p := ENNReal.toReal_nonneg; have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hrx : (m.rnDeriv ξ x).toReal = (p + q) / 2 := by
    rw [hmx, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ENNReal.smul_def, ENNReal.smul_def,
      smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hμtop)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hνtop),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp only [p, q, ENNReal.coe_inv two_ne_zero, ENNReal.toReal_inv, ENNReal.coe_toReal,
      NNReal.coe_ofNat]
    ring
  dsimp only
  rw [hrx]
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.coe_inv two_ne_zero, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
  rw [hhalf]
  by_cases hq_pos : 0 < q
  · have hr_pos : 0 < (p + q) / 2 := by linarith
    rcases hp.eq_or_lt with hp0 | hp_pos
    · have hr_pos' : 0 < q / 2 := by linarith
      rw [← hp0, ite_eq_left hq_pos, ite_eq_right (lt_irrefl 0),
        show (1 / 2 : ℝ) * (0 * Real.log 0 - (0 + 1) * Real.log ((0 + 1) / 2)) = fJS 0 from rfl,
        hf0, zero_add,
        perspectiveFDivIntegrand_of_pos_right _ _ 0 hr_pos', zero_div,
        perspectiveFDivIntegrand_of_pos_of_pos _ _ hq_pos hr_pos']
      have h0 : fDivShifted (fun t : ℝ ↦ t * Real.log t) 1 0 = ENNReal.ofReal 1 := by
        have hev : fDivShifted (fun t : ℝ ↦ t * Real.log t) 1 =ᶠ[𝓝[>] 0]
            fun t : ℝ ↦ ENNReal.ofReal (t * Real.log t - 1 * (t - 1)) :=
          eventually_nhdsWithin_of_forall fun t ht ↦ fDivShifted_of_pos _ 1 ht
        have hlim : Tendsto (fun t : ℝ ↦ t * Real.log t - 1 * (t - 1)) (𝓝[>] 0) (𝓝 1) := by
          have hc0 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝 0) (𝓝 0) := by
            simpa using Real.continuous_mul_log.tendsto 0
          simpa using (hc0.mono_left nhdsWithin_le_nhds).sub
            ((tendsto_id.sub tendsto_const_nhds).const_mul (1 : ℝ) |>.mono_left nhdsWithin_le_nhds)
        exact tendsto_nhds_unique
          (((continuousOn_fDivShifted hcvx_kl (by simp) ha1 0
            (mem_Ici.mpr le_rfl)).tendsto.mono_left
            (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr' hev)
          (ENNReal.continuous_ofReal.tendsto 1 |>.comp hlim)
      have hnn0 : 0 ≤ (1 / 2 : ℝ) * ((q / 2) * 1) := by positivity
      have hnn2 : 0 ≤ (1 / 2 : ℝ) * ((q / 2) * (q / (q / 2) * Real.log (q / (q / 2))) -
          1 * (q - q / 2)) := by
        have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (mul_nonneg hr_pos'.le (sub_nonneg.mpr (ha1 _ (div_pos hq_pos hr_pos'))))
        convert h using 2; field_simp [hr_pos'.ne']
      rw [h0, ← ENNReal.ofReal_mul hr_pos'.le, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add hnn0 hnn2]
      congr 1
      have hdiv : q / (q / 2) = 2 := by field_simp [hq_pos.ne']
      rw [hdiv]; ring
    · have hr_pos : 0 < (p + q) / 2 := by linarith
      have hpq_pos : 0 < p + q := by linarith
      have hnn1 : 0 ≤ (1 / 2 : ℝ) * (((p + q) / 2) *
          (p / ((p + q) / 2) * Real.log (p / ((p + q) / 2))) - 1 * (p - (p + q) / 2)) := by
        have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (mul_nonneg hr_pos.le (sub_nonneg.mpr (ha1 _ (div_pos hp_pos hr_pos))))
        convert h using 2; field_simp [hr_pos.ne']
      have hnn2 : 0 ≤ (1 / 2 : ℝ) * (((p + q) / 2) *
          (q / ((p + q) / 2) * Real.log (q / ((p + q) / 2))) - 1 * (q - (p + q) / 2)) := by
        have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (mul_nonneg hr_pos.le (sub_nonneg.mpr (ha1 _ (div_pos hq_pos hr_pos))))
        convert h using 2; field_simp [hr_pos.ne']
      rw [ite_eq_left hq_pos, ite_eq_left hp_pos,
        perspectiveFDivIntegrand_of_pos_of_pos _ _ hp_pos hr_pos,
        perspectiveFDivIntegrand_of_pos_of_pos _ _ hq_pos hr_pos,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add hnn1 hnn2]
      congr 1
      have hd1 : p / ((p + q) / 2) = 2 * p / (p + q) := by field_simp [hr_pos.ne']
      have hd2 : q / ((p + q) / 2) = 2 * q / (p + q) := by field_simp [hr_pos.ne']
      have hd3 : (p / q + 1) / 2 = (p + q) / (2 * q) := by field_simp [hq_pos.ne']
      rw [hd1, hd2, hd3, Real.log_div hp_pos.ne' hq_pos.ne',
        Real.log_div (by positivity) hpq_pos.ne',
        Real.log_div (by positivity) hpq_pos.ne',
        Real.log_div hpq_pos.ne' (by positivity),
        Real.log_mul two_ne_zero hp_pos.ne', Real.log_mul two_ne_zero hq_pos.ne']
      field_simp [hq_pos.ne', hr_pos.ne']; ring
  · have hq0 : q = 0 := le_antisymm (not_lt.mp hq_pos) hq
    rcases hp.eq_or_lt with hp0 | hp_pos
    · rw [← hp0, hq0]; simp
    · have hr_pos : 0 < (p + q) / 2 := by linarith
      rw [ite_eq_right hq_pos, hq0, add_zero]
      have hr_pos' : 0 < p / 2 := by linarith
      have hnn1 : 0 ≤ (1 / 2 : ℝ) * ((p / 2) * (p / (p / 2) * Real.log (p / (p / 2))) -
          1 * (p - p / 2)) := by
        have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (mul_nonneg hr_pos'.le (sub_nonneg.mpr (ha1 _ (div_pos hp_pos hr_pos'))))
        convert h using 2; field_simp [hr_pos'.ne']
      have hnn0 : 0 ≤ (1 / 2 : ℝ) * ((p / 2) * 1) := by positivity
      rw [perspectiveFDivIntegrand_of_pos_of_pos _ _ hp_pos hr_pos',
        perspectiveFDivIntegrand_of_pos_right _ _ 0 hr_pos', zero_div]
      have h0 : fDivShifted (fun t : ℝ ↦ t * Real.log t) 1 0 = ENNReal.ofReal 1 := by
        have hev : fDivShifted (fun t : ℝ ↦ t * Real.log t) 1 =ᶠ[𝓝[>] 0]
            fun t : ℝ ↦ ENNReal.ofReal (t * Real.log t - 1 * (t - 1)) :=
          eventually_nhdsWithin_of_forall fun t ht ↦ fDivShifted_of_pos _ 1 ht
        have hlim : Tendsto (fun t : ℝ ↦ t * Real.log t - 1 * (t - 1)) (𝓝[>] 0) (𝓝 1) := by
          have hc0 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝 0) (𝓝 0) := by
            simpa using Real.continuous_mul_log.tendsto 0
          simpa using (hc0.mono_left nhdsWithin_le_nhds).sub
            ((tendsto_id.sub tendsto_const_nhds).const_mul (1 : ℝ) |>.mono_left nhdsWithin_le_nhds)
        exact tendsto_nhds_unique
          (((continuousOn_fDivShifted hcvx_kl (by simp) ha1 0
            (mem_Ici.mpr le_rfl)).tendsto.mono_left
            (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr' hev)
          (ENNReal.continuous_ofReal.tendsto 1 |>.comp hlim)
      rw [h0, ← ENNReal.ofReal_mul hr_pos'.le, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add hnn1 hnn0]
      congr 1
      have hdiv : p / (p / 2) = 2 := by field_simp [hp_pos.ne']
      rw [hdiv]; ring

/-! ### Finite-space, Bernoulli evaluation, and non-vacuity witnesses -/

/-- **Finite-space evaluation**: for equal-mass finite measures `μ, ν` on a finite measurable
singleton space and any subgradient `a` at `1`, `perspectiveFDiv f μ ν` equals the finite sum
of `perspectiveFDivIntegrand f a (μ.real {x}) (ν.real {x})`. -/
theorem perspectiveFDiv_fintype_of_subgrad {β : Type*} [MeasurableSpace β] [Fintype β]
    [MeasurableSingletonClass β] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) (μ ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    perspectiveFDiv f μ ν =
      ∑ x : β, perspectiveFDivIntegrand f a (μ.real {x}) (ν.real {x}) := by
  let ξ : Measure β := Measure.count
  have hμξ : μ ≪ ξ := Measure.AbsolutelyContinuous.mk fun s _ hξs ↦ by
    have hs_eq : s = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
      have h1 : (1 : ℝ≥0∞) ≤ ξ s :=
        (Measure.count_singleton x).symm.trans_le (measure_mono (Set.singleton_subset_iff.mpr hx))
      exact one_ne_zero (le_antisymm (h1.trans_eq hξs) bot_le)
    simp [hs_eq]
  have hνξ : ν ≪ ξ := Measure.AbsolutelyContinuous.mk fun s _ hξs ↦ by
    have hs_eq : s = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
      have h1 : (1 : ℝ≥0∞) ≤ ξ s :=
        (Measure.count_singleton x).symm.trans_le (measure_mono (Set.singleton_subset_iff.mpr hx))
      exact one_ne_zero (le_antisymm (h1.trans_eq hξs) bot_le)
    simp [hs_eq]
  rw [perspectiveFDiv_eq_lintegral_of_subgrad hf hf1 ha hmass hμξ hνξ, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hξx : ξ {x} = 1 := Measure.count_singleton x
  rw [hξx, mul_one,
    Measure.rnDeriv_eq_measure_singleton_div (by rw [hξx]; exact one_ne_zero)
      (by rw [hξx]; exact ENNReal.one_ne_top),
    Measure.rnDeriv_eq_measure_singleton_div (by rw [hξx]; exact one_ne_zero)
      (by rw [hξx]; exact ENNReal.one_ne_top),
    hξx, div_one, div_one]
  rfl

/-- **Finite-space evaluation** (canonical subgradient): `perspectiveFDiv f μ ν` on a finite
measurable singleton space equals the finite sum over atoms. -/
theorem perspectiveFDiv_fintype {β : Type*} [MeasurableSpace β] [Fintype β]
    [MeasurableSingletonClass β] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    perspectiveFDiv f μ ν =
      ∑ x : β, perspectiveFDivIntegrand f (fDivSubgrad f) (μ.real {x}) (ν.real {x}) :=
  perspectiveFDiv_fintype_of_subgrad hf hf1 (fun _ ht ↦ fDivSubgrad_spec hf hf1 ht) μ ν hmass

/-- **Two-point Bernoulli evaluation**: for interior parameters `p, q ∈ (0, 1)`,
`perspectiveFDiv f (bernoulliMeasure true false p) (bernoulliMeasure true false q)` equals
the explicit two-term sum. -/
theorem perspectiveFDiv_bernoulliMeasure {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    perspectiveFDiv f (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      ENNReal.ofReal ((q : ℝ) * f ((p : ℝ) / (q : ℝ)) +
        (1 - (q : ℝ)) * f ((1 - (p : ℝ)) / (1 - (q : ℝ)))) := by
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  rw [perspectiveFDiv_fintype_of_subgrad hf hf1 ha _ _ (by simp), Fintype.sum_bool]
  have hpt : (bernoulliMeasure true false p).real ({true} : Set Bool) = (p : ℝ) := by
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl
      (by decide)]
  have hqt : (bernoulliMeasure true false q).real ({true} : Set Bool) = (q : ℝ) := by
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl
      (by decide)]
  have hpf : (bernoulliMeasure true false p).real ({false} : Set Bool) = 1 - (p : ℝ) := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
      (by decide) rfl]
  have hqf : (bernoulliMeasure true false q).real ({false} : Set Bool) = 1 - (q : ℝ) := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
      (by decide) rfl]
  rw [hpt, hqt, hpf, hqf,
    perspectiveFDivIntegrand_of_pos_of_pos f a hp0 hq0,
    perspectiveFDivIntegrand_of_pos_of_pos f a (sub_pos.mpr hp1) (sub_pos.mpr hq1)]
  have h1 : 0 ≤ (q : ℝ) * f ((p : ℝ) / (q : ℝ)) - a * ((p : ℝ) - (q : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (ha ((p : ℝ) / (q : ℝ)) (div_pos hp0 hq0)) hq0.le
    calc 0 ≤ (q : ℝ) * f ((p : ℝ) / (q : ℝ)) - (q : ℝ) * (a * ((p : ℝ) / (q : ℝ) - 1)) :=
          sub_nonneg.mpr this
      _ = (q : ℝ) * f ((p : ℝ) / (q : ℝ)) - a * ((p : ℝ) - (q : ℝ)) := by
          field_simp [hq0.ne']
  have h2 : 0 ≤ (1 - (q : ℝ)) * f ((1 - (p : ℝ)) / (1 - (q : ℝ))) -
      a * ((1 - (p : ℝ)) - (1 - (q : ℝ))) := by
    have hq1_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
    have := mul_le_mul_of_nonneg_left
      (ha ((1 - (p : ℝ)) / (1 - (q : ℝ))) (div_pos (sub_pos.mpr hp1) hq1_pos)) hq1_pos.le
    calc 0 ≤ (1 - (q : ℝ)) * f ((1 - (p : ℝ)) / (1 - (q : ℝ))) -
            (1 - (q : ℝ)) * (a * ((1 - (p : ℝ)) / (1 - (q : ℝ)) - 1)) := sub_nonneg.mpr this
      _ = (1 - (q : ℝ)) * f ((1 - (p : ℝ)) / (1 - (q : ℝ))) -
            a * ((1 - (p : ℝ)) - (1 - (q : ℝ))) := by
          field_simp [hq1_pos.ne']
  rw [← ENNReal.ofReal_add h1 h2]
  congr 1; ring

/-- **Non-vacuity witness on `Bool`**: exhibits both a distinct interior Bernoulli pair where
`perspectiveFDiv` is finite and a mutually singular pair `(δ_true, δ_false)` where
`perspectiveFDiv` evaluates the sum of the right-hand limit at `0` and the recession slope. -/
theorem exists_bool_perspectiveFDiv_interior_and_singular {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    (∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      perspectiveFDiv f μ ν < ⊤) ∧
      perspectiveFDiv f (Measure.dirac true) (Measure.dirac false) =
        fDivShifted (fDivDual f) (-fDivSubgrad f) 0 + fDivShifted f (fDivSubgrad f) 0 := by
  let p : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false p
  let ν : Measure Bool := bernoulliMeasure true false q
  refine ⟨⟨μ, ν, inferInstance, inferInstance, ?_, ?_⟩, ?_⟩
  · intro heq
    have h := congrArg (fun m : Measure Bool ↦ m.real ({true} : Set Bool)) heq
    simp only [μ, ν] at h
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl
        (by decide),
      bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl
        (by decide)] at h
    norm_num [p, q] at h
  · rw [perspectiveFDiv_bernoulliMeasure hf hf1 (by norm_num [p] : 0 < (p : ℝ))
      (by norm_num [p]) (by norm_num [q]) (by norm_num [q])]
    exact ENNReal.ofReal_lt_top
  · rw [perspectiveFDiv_fintype hf hf1 _ _ (by simp), Fintype.sum_bool]
    have ht1 : (Measure.dirac true : Measure Bool).real ({true} : Set Bool) = 1 := by
      simp [Measure.real]
    have ht2 : (Measure.dirac false : Measure Bool).real ({true} : Set Bool) = 0 := by
      simp [Measure.real]
    have hf1' : (Measure.dirac true : Measure Bool).real ({false} : Set Bool) = 0 := by
      simp [Measure.real]
    have hf2' : (Measure.dirac false : Measure Bool).real ({false} : Set Bool) = 1 := by
      simp [Measure.real]
    rw [ht1, ht2, hf1', hf2',
      perspectiveFDivIntegrand_of_nonpos_right_of_pos_left f (fDivSubgrad f) zero_lt_one le_rfl,
      perspectiveFDivIntegrand_of_pos_right f (fDivSubgrad f) 0 zero_lt_one, zero_div,
      ENNReal.ofReal_one, one_mul, one_mul]

end MeasurePerspectiveFDiv

end InformationTheory
