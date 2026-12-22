module

public import TauCeti.Analysis.SpecialFunctions.Bessel.I
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

/-!
# First-Order Marcum Q-Function

Analytic and probabilistic properties of the first-order Marcum $Q$-function $Q_1(a, b)$, defined
for $a \in \mathbb{R}$ and $b \ge 0$ as the upper tail probability of the noncentral $\chi^2_2$
distribution with noncentrality parameter $a^2$, equivalently
$$Q_1(a, b) = \int_b^\infty x \exp\!\left(-\frac{x^2 + a^2}{2}\right) I_0(ax)\,dx.$$

## Main declarations

* `Real.marcumQOne`, `Real.marcumQOne_def`, `Real.marcumQOne_of_nonneg`: the first-order Marcum
  $Q$-function $Q_1(a, b)$ and its upper-tail integral representation.
* `Real.integral_Ioc_noncentralChiSquaredPDFReal_two_eq`,
  `Real.integral_zero_to_noncentralChiSquaredPDFReal_two_eq`: lower-tail integral of the
  noncentral $\chi^2_2$ density in terms of $1 - Q_1(a, \sqrt{\zeta})$.
* `Real.marcumQOne_zero_right`, `Real.marcumQOne_nonneg`, `Real.marcumQOne_le_one`,
  `Real.strictAntiOn_marcumQOne`, `Real.marcumQOne_zero_left`: boundary value $Q_1(a, 0) = 1$,
  probability bounds $0 \le Q_1(a, b) \le 1$, strict antitonicity on $[0, \infty)$, and the
  Rayleigh specialization $Q_1(0, b) = \exp(-b^2 / 2)$.
* `Real.hasDerivAt_marcumQOne`, `Real.deriv_marcumQOne`: differentiability with respect to the
  second argument for $b > 0$, giving
  $\frac{\partial}{\partial b} Q_1(a, b) = -b \exp(-(a^2 + b^2)/2) I_0(ab)$.
* `Real.regularizedHGFun_zero_one_re_eq_besselI`: connection between the regularized confluent
  hypergeometric function ${}_0\tilde{F}_1(; 1; z)$ and $I_0(2\sqrt{z})$ for $z \ge 0$.

## References

* Hussein A. Ammar, Raviraj Adve, Shahram Shahbazpanahi, Gary Boudreau, *Optimizing RRH
  Placement Under a Noise-Limited Point-to-Point Wireless Backhaul*, arXiv:2102.02970 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped NNReal Topology

namespace Real

private def ricianStdDensity (a x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * exp (-(x + a ^ 2) / 2) * besselI 0 (a * sqrt x)

private lemma continuous_ricianStdDensity (a : ℝ) : Continuous (ricianStdDensity a) := by
  unfold ricianStdDensity
  have h0 : Continuous (besselI 0) := by
    simpa using continuous_besselI_natCast 0
  fun_prop

private lemma noncentralChiSquaredPDFReal_two_eq_ricianStdDensity (a : ℝ) {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.noncentralChiSquaredPDFReal 2 (a ^ 2).toNNReal x =
      ricianStdDensity a x := by
  unfold ricianStdDensity
  rcases eq_or_ne a 0 with rfl | ha
  · have hparam : ((0 : ℝ) ^ 2).toNNReal = 0 := by simp
    rw [hparam, TauCeti.Probability.noncentralChiSquaredPDFReal_zero_noncentrality]
    simp only [Nat.ofNat_nonneg, hx, and_self, ↓reduceIte, zero_mul, besselI_zero, mul_one,
      sq, add_zero]
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx.le]
    have h1 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h1, sub_self, rpow_zero, rpow_one, Real.Gamma_one]
    ring
  · have hl : (0 : ℝ≥0) < (a ^ 2).toNNReal :=
      Real.toNNReal_pos.mpr (sq_pos_of_ne_zero ha)
    rw [TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI (by norm_num) hl hx,
      Real.coe_toNNReal (a ^ 2) (sq_nonneg a)]
    have hexp1 : (2 : ℝ) / 4 - 1 / 2 = 0 := by norm_num
    have hexp2 : (2 : ℝ) / 2 - 1 = 0 := by norm_num
    rw [hexp1, rpow_zero, mul_one, hexp2, sqrt_mul (sq_nonneg a), sqrt_sq_eq_abs]
    have hbessel : besselI 0 (|a| * sqrt x) = besselI 0 (a * sqrt x) := by
      rcases le_or_gt 0 a with ha0 | ha0
      · rw [abs_of_nonneg ha0]
      · rw [abs_of_neg ha0, neg_mul]
        have hneg := besselI_int_neg 0 (a * sqrt x)
        simpa using hneg
    rw [hbessel]

private lemma intervalIntegral_ncx2_eq_ricianStdDensity (a : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x in (0 : ℝ)..u,
      TauCeti.Probability.noncentralChiSquaredPDFReal 2 (a ^ 2).toNNReal x) =
      ∫ x in (0 : ℝ)..u, ricianStdDensity a x := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hu]
  exact Filter.Eventually.of_forall fun x hx ↦
    noncentralChiSquaredPDFReal_two_eq_ricianStdDensity a hx.1

/-- The first-order Marcum $Q$-function $Q_1(a, b)$ for $a \in \mathbb{R}$ and $b \ge 0$,
defined as the upper tail probability $\int_{b^2}^\infty f_{\chi^2_2(a^2)}(u)\,du$ of the
noncentral $\chi^2_2$ distribution with noncentrality parameter $a^2$ (and equal to $1$ for
$b < 0$). -/
def marcumQOne (a b : ℝ) : ℝ :=
  if 0 ≤ b then
    ∫ u in Ioi (b ^ 2), TauCeti.Probability.noncentralChiSquaredPDFReal 2 (a ^ 2).toNNReal u
  else 1

/-- Unfolding lemma for `Real.marcumQOne`. -/
theorem marcumQOne_def (a b : ℝ) :
    marcumQOne a b =
      if 0 ≤ b then
        ∫ u in Ioi (b ^ 2),
          TauCeti.Probability.noncentralChiSquaredPDFReal 2 (a ^ 2).toNNReal u
      else 1 := by
  unfold marcumQOne
  rfl

/-- For `0 ≤ b`, `Real.marcumQOne a b` equals the upper-tail integral of the noncentral
$\chi^2_2$ density over `(b ^ 2, ∞)`. -/
theorem marcumQOne_of_nonneg (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    marcumQOne a b =
      ∫ u in Ioi (b ^ 2),
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 (a ^ 2).toNNReal u := by
  simp [marcumQOne_def, hb]

/-- For `0 ≤ b`, the lower-tail integral of the noncentral $\chi^2_2$ density over `(0, b ^ 2]`
equals `1 - Real.marcumQOne a b`. -/
theorem integral_Ioc_noncentralChiSquaredPDFReal_two_eq (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (∫ u in Ioc 0 (b ^ 2),
      TauCeti.Probability.noncentralChiSquaredPDFReal 2 (a ^ 2).toNNReal u) =
      1 - marcumQOne a b := by
  let l : ℝ≥0 := (a ^ 2).toNNReal
  have hint : Integrable (TauCeti.Probability.noncentralChiSquaredPDFReal 2 l) :=
    TauCeti.Probability.integrable_noncentralChiSquaredPDFReal 2 l
  have htot :
      (∫ u, TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u) = 1 :=
    TauCeti.Probability.integral_noncentralChiSquaredPDFReal_eq_one (by norm_num) l
  have hsplit := integral_add_compl (s := Iic (b ^ 2)) measurableSet_Iic hint
  have hIic :
      (∫ u in Iic (b ^ 2),
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u) =
      ∫ u in Ioc 0 (b ^ 2),
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u := by
    rw [← Iic_union_Ioc_eq_Iic (sq_nonneg b),
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn
        hint.integrableOn]
    have hzero :
        (∫ u in Iic (0 : ℝ),
          TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      exact TauCeti.Probability.noncentralChiSquaredPDFReal_of_nonpos hu
    rw [hzero, zero_add]
  rw [compl_Iic] at hsplit
  rw [marcumQOne_of_nonneg a hb]
  change (∫ u in Ioc 0 (b ^ 2),
      TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u) =
    1 - ∫ u in Ioi (b ^ 2),
      TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u
  linarith [hsplit, htot, hIic]

/-- For `0 ≤ ζ`, the interval integral of the noncentral $\chi^2_2$ density over `0..ζ` equals
`1 - Real.marcumQOne a (Real.sqrt ζ)`. -/
theorem integral_zero_to_noncentralChiSquaredPDFReal_two_eq (a : ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    (∫ u in (0 : ℝ)..ζ,
      TauCeti.Probability.noncentralChiSquaredPDFReal 2 (a ^ 2).toNNReal u) =
      1 - marcumQOne a (sqrt ζ) := by
  rw [intervalIntegral.integral_of_le hζ]
  have h := integral_Ioc_noncentralChiSquaredPDFReal_two_eq a (sqrt_nonneg ζ)
  rwa [sq_sqrt hζ] at h

/-- Boundary value at `b = 0`: `Q₁(a, 0) = 1`. -/
@[simp]
theorem marcumQOne_zero_right (a : ℝ) : marcumQOne a 0 = 1 := by
  have h := integral_Ioc_noncentralChiSquaredPDFReal_two_eq a le_rfl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Ioc_self,
    Measure.restrict_empty, integral_zero_measure] at h
  linarith

/-- Nonnegativity of `Real.marcumQOne`. -/
theorem marcumQOne_nonneg (a b : ℝ) : 0 ≤ marcumQOne a b := by
  rw [marcumQOne_def]
  split_ifs with hb
  · exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦
      TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg 2 _ u
  · exact zero_le_one

/-- Upper bound `Real.marcumQOne a b ≤ 1`. -/
theorem marcumQOne_le_one (a b : ℝ) : marcumQOne a b ≤ 1 := by
  rw [marcumQOne_def]
  split_ifs with hb
  · have h := integral_Ioc_noncentralChiSquaredPDFReal_two_eq a hb
    have hnonneg :
        0 ≤ ∫ u in Ioc 0 (b ^ 2),
          TauCeti.Probability.noncentralChiSquaredPDFReal 2 (a ^ 2).toNNReal u :=
      setIntegral_nonneg measurableSet_Ioc fun u _ ↦
        TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg 2 _ u
    rw [marcumQOne_of_nonneg a hb] at h
    linarith
  · exact le_rfl

/-- `Real.marcumQOne a` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_marcumQOne (a : ℝ) : StrictAntiOn (marcumQOne a) (Ici 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  let l : ℝ≥0 := (a ^ 2).toNNReal
  have hsq : b₁ ^ 2 < b₂ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg hb₁, abs_of_nonneg hb₂]
    exact hlt)
  have h1 : (∫ u in Ioc 0 (b₁ ^ 2),
      TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u) = 1 - marcumQOne a b₁ :=
    integral_Ioc_noncentralChiSquaredPDFReal_two_eq a hb₁
  have h2 : (∫ u in Ioc 0 (b₂ ^ 2),
      TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u) = 1 - marcumQOne a b₂ :=
    integral_Ioc_noncentralChiSquaredPDFReal_two_eq a hb₂
  have hint : Integrable (TauCeti.Probability.noncentralChiSquaredPDFReal 2 l) :=
    TauCeti.Probability.integrable_noncentralChiSquaredPDFReal 2 l
  have hunion : Ioc 0 (b₂ ^ 2) = Ioc 0 (b₁ ^ 2) ∪ Ioc (b₁ ^ 2) (b₂ ^ 2) :=
    (Ioc_union_Ioc_eq_Ioc (sq_nonneg b₁) hsq.le).symm
  have hadd :
      (∫ u in Ioc 0 (b₂ ^ 2),
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u) =
      (∫ u in Ioc 0 (b₁ ^ 2),
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u) +
      ∫ u in Ioc (b₁ ^ 2) (b₂ ^ 2),
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u := by
    rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn]
  have hpos :
      0 < ∫ u in Ioc (b₁ ^ 2) (b₂ ^ 2),
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u := by
    let m : ℝ := (b₁ ^ 2 + b₂ ^ 2) / 2
    have hm1 : b₁ ^ 2 < m := by dsimp [m]; linarith
    have hm2 : m < b₂ ^ 2 := by dsimp [m]; linarith
    have hm_pos : 0 < m := lt_of_le_of_lt (sq_nonneg b₁) hm1
    have hsub : Ioc m (b₂ ^ 2) ⊆ Ioc (b₁ ^ 2) (b₂ ^ 2) :=
      Ioc_subset_Ioc hm1.le le_rfl
    have hle :
        (∫ u in Ioc m (b₂ ^ 2),
          TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u) ≤
        ∫ u in Ioc (b₁ ^ 2) (b₂ ^ 2),
          TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u :=
      setIntegral_mono_set hint.integrableOn
        (ae_of_all _ fun u ↦ TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg 2 l u)
        hsub.eventuallySubset
    have hm_pos_int :
        0 < ∫ u in Ioc m (b₂ ^ 2),
          TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u := by
      rw [← intervalIntegral.integral_of_le hm2.le]
      refine intervalIntegral.integral_pos hm2 ?_ (fun u _ ↦ ?_)
        ⟨(m + b₂ ^ 2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      · refine ContinuousOn.congr (continuous_ricianStdDensity a).continuousOn fun u hu ↦ ?_
        exact noncentralChiSquaredPDFReal_two_eq_ricianStdDensity a (lt_of_lt_of_le hm_pos hu.1)
      · exact TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg 2 l u
      · exact TauCeti.Probability.noncentralChiSquaredPDFReal_pos (by norm_num)
          (Or.inl (by norm_num)) (by linarith)
    exact lt_of_lt_of_le hm_pos_int hle
  linarith

/-- Rayleigh specialization at `a = 0`: `Q₁(0, b) = exp(-b^2 / 2)` for `0 ≤ b`. -/
theorem marcumQOne_zero_left {b : ℝ} (hb : 0 ≤ b) :
    marcumQOne 0 b = exp (-b ^ 2 / 2) := by
  have h := integral_zero_to_noncentralChiSquaredPDFReal_two_eq 0 (sq_nonneg b)
  rw [sqrt_sq hb, intervalIntegral_ncx2_eq_ricianStdDensity 0 (sq_nonneg b)] at h
  have hsimp : (∫ x in (0 : ℝ)..(b ^ 2), ricianStdDensity 0 x) = 1 - exp (-b ^ 2 / 2) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := b ^ 2)
      (f := fun t ↦ -exp (-t / 2))
      (f' := fun t ↦ ricianStdDensity 0 t)
      (fun t _ ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ -exp (-s / 2)) (-(exp (-t / 2) * (-1 / 2))) t :=
          (((hasDerivAt_id t).neg.div_const (2 : ℝ)).exp).neg
        convert hd using 1
        unfold ricianStdDensity
        simp only [sq, mul_zero, add_zero, zero_mul, besselI_zero, ↓reduceIte]
        ring)
      ((continuous_ricianStdDensity 0).intervalIntegrable 0 (b ^ 2))
    simp only [neg_zero, zero_div, exp_zero] at hftc
    linarith
  linarith

/-- Derivative of `Real.marcumQOne a` with respect to its second argument for `0 < b`:
$$\frac{\partial}{\partial b} Q_1(a, b) = -b \exp\!\left(-\frac{a^2 + b^2}{2}\right) I_0(ab).$$ -/
theorem hasDerivAt_marcumQOne (a : ℝ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (marcumQOne a)
      (-b * exp (-(a ^ 2 + b ^ 2) / 2) * besselI 0 (a * b)) b := by
  have hcont := continuous_ricianStdDensity a
  have hftc :
      HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, ricianStdDensity a x)
        (ricianStdDensity a (b ^ 2)) (b ^ 2) :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (b ^ 2))
      (hcont.stronglyMeasurableAtFilter volume (𝓝 (b ^ 2))) hcont.continuousAt
  have hcomp :
      HasDerivAt (fun t ↦ 1 - ∫ x in (0 : ℝ)..(t ^ 2), ricianStdDensity a x)
        (-(ricianStdDensity a (b ^ 2) * (2 * b))) b := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * b) b := by
      simpa using (hasDerivAt_pow 2 b)
    exact (HasDerivAt.comp (h₂ := fun u ↦ ∫ x in (0 : ℝ)..u, ricianStdDensity a x)
      (h := fun t : ℝ ↦ t ^ 2) b hftc hsq).const_sub 1
  have heq : marcumQOne a =ᶠ[𝓝 b]
      fun t ↦ 1 - ∫ x in (0 : ℝ)..(t ^ 2), ricianStdDensity a x := by
    filter_upwards [eventually_gt_nhds hb] with t ht
    have h := integral_zero_to_noncentralChiSquaredPDFReal_two_eq a (sq_nonneg t)
    rw [sqrt_sq ht.le, intervalIntegral_ncx2_eq_ricianStdDensity a (sq_nonneg t)] at h
    linarith
  refine hcomp.congr_of_eventuallyEq heq |>.congr_deriv ?_
  simp only [ricianStdDensity, sqrt_sq hb.le]
  have hexp : -(b ^ 2 + a ^ 2) / 2 = -(a ^ 2 + b ^ 2) / 2 := by ring
  rw [hexp]
  ring

/-- Derivative value `deriv (Real.marcumQOne a) b` for `0 < b`. -/
theorem deriv_marcumQOne (a : ℝ) {b : ℝ} (hb : 0 < b) :
    deriv (marcumQOne a) b = -b * exp (-(a ^ 2 + b ^ 2) / 2) * besselI 0 (a * b) :=
  (hasDerivAt_marcumQOne a hb).deriv

/-- Connection between the regularized confluent hypergeometric function
${}_0\tilde{F}_1(; 1; z)$ and $I_0(2\sqrt{z})$ for `0 ≤ z`. -/
theorem regularizedHGFun_zero_one_re_eq_besselI {z : ℝ} (hz : 0 ≤ z) :
    (Complex.regularizedHGFun 0 {1} (z : ℂ)).re = besselI 0 (2 * sqrt z) := by
  rcases eq_or_lt_of_le hz with rfl | hzpos
  · simp [Complex.regularizedHGFun_zero, Complex.regularizedHGFunCoeff_zero_singleton, besselI_zero]
  · have hx : 0 < 2 * sqrt z := by positivity
    have h := regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI 1 hx
    have harg : (2 * sqrt z) ^ 2 / 4 = z := by
      rw [mul_pow, sq_sqrt hz]
      ring
    simpa [harg] using h

end Real
