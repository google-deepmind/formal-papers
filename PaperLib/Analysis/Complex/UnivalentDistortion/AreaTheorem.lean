module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.PlaneSeparation.Area
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.Fourier.AreaEnergy
import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.JordanCurve.Interval

/-!
# Normalized Univalent Maps, Koebe Rotations, and Gronwall's Area Theorem

This module defines the normalized univalent (*schlicht*) class $\mathcal{S}$ on
`Metric.ball (0 : ℂ) 1`, the Koebe function and its rotations, and exterior schlicht Laurent
expansions on `{z : ℂ | 1 < ‖z‖}`, and proves Gronwall's area theorem
$\sum_{n=1}^\infty n |b_n|^2 \le 1$, Joukowski rigidity at $|b_1| = 1$, and sharpness witnesses.

## Main declarations

* `Complex.IsSchlicht`, `Complex.koebeFun`, `Complex.rotatedKoebeFun`,
  `Complex.HasExteriorSchlichtExpansion`: normalized univalent class $\mathcal{S}$, Koebe rotations,
  and exterior schlicht Laurent expansions.
* `Complex.summable_mul_norm_sq_of_hasExteriorSchlichtExpansion`,
  `Complex.tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion`,
  `Complex.norm_coeff_one_le_one_of_hasExteriorSchlichtExpansion`,
  `Complex.norm_coeff_one_eq_one_iff_of_hasExteriorSchlichtExpansion`,
  `Complex.eq_joukowski_of_hasExteriorSchlichtExpansion_of_norm_eq_one`,
  `Complex.hasExteriorSchlichtExpansion_joukowski`, `Complex.tsum_mul_norm_sq_joukowski`: Gronwall's
  area theorem $\sum_{n=1}^\infty n |b_n|^2 \le 1$, Joukowski rigidity, and sharpness.

## References

* K. Chandrasekran, D. J. Prabhakaran, *New Hohlov Type Integral Operator involving Clausen's
  Hypergeometric Functions*, arXiv:2205.13389 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

/-! ### Normalized schlicht functions, Koebe rotations, and exterior schlicht expansions -/

/-- Normalized univalent (*schlicht*) class $\mathcal{S}$ on `Metric.ball (0 : ℂ) 1`: holomorphic
and injective on $B(0, 1)$ with $f(0) = 0$ and $f'(0) = 1$. -/
def IsSchlicht (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.InjOn f (Metric.ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1

/-- Definitional characterization of `Complex.IsSchlicht`. -/
@[simp, grind =] theorem isSchlicht_iff {f : ℂ → ℂ} :
    IsSchlicht f ↔ DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.InjOn f (Metric.ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 := by rfl

/-- Every normalized schlicht function is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlicht.differentiableOn {f : ℂ → ℂ} (hf : IsSchlicht f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := hf.1

/-- Every normalized schlicht function is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlicht.injOn {f : ℂ → ℂ} (hf : IsSchlicht f) : Set.InjOn f (Metric.ball 0 1) := hf.2.1

/-- Every normalized schlicht function vanishes at `0`. -/
theorem IsSchlicht.map_zero {f : ℂ → ℂ} (hf : IsSchlicht f) : f 0 = 0 := hf.2.2.1

/-- Every normalized schlicht function has derivative `1` at `0`. -/
theorem IsSchlicht.deriv_zero {f : ℂ → ℂ} (hf : IsSchlicht f) : deriv f 0 = 1 := hf.2.2.2

/-- Membership in `Complex.IsSchlicht` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlicht.congr {f₁ f₂ : ℂ → ℂ} (hf : IsSchlicht f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsSchlicht f₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  exact ⟨hf.1.congr heq.symm, hf.2.1.congr heq, (heq h0).symm.trans hf.map_zero,
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq.symm.trans hf.deriv_zero⟩

/-- The identity map belongs to the normalized schlicht class $\mathcal{S}$. -/
theorem isSchlicht_id : IsSchlicht id :=
  ⟨differentiableOn_id, Function.injective_id.injOn, rfl, deriv_id 0⟩

/-- Positive non-vacuity witness for `Complex.IsSchlicht`. -/
theorem exists_isSchlicht : ∃ f : ℂ → ℂ, IsSchlicht f := ⟨id, isSchlicht_id⟩

/-- Negative witness for `Complex.IsSchlicht`: `z ↦ z ^ 2` fails normalization and injectivity. -/
theorem not_isSchlicht_sq : ¬ IsSchlicht (fun z : ℂ ↦ z ^ 2) := fun hf ↦
  one_ne_zero (hf.deriv_zero.symm.trans (by simp))

/-- Negative non-tautology witness for `Complex.IsSchlicht`. -/
theorem exists_not_isSchlicht : ∃ f : ℂ → ℂ, ¬ IsSchlicht f := ⟨fun z ↦ z ^ 2, not_isSchlicht_sq⟩

/-- The Koebe function $k(z) = z / (1 - z)^2$ on `ℂ`. -/
noncomputable def koebeFun (z : ℂ) : ℂ := z / (1 - z) ^ 2

/-- Definitional formula for `Complex.koebeFun` as a function `ℂ → ℂ`. -/
theorem koebeFun_def : koebeFun = fun z : ℂ ↦ z / (1 - z) ^ 2 := by rfl

/-- Pointwise evaluation formula `koebeFun z = z / (1 - z) ^ 2`. -/
@[simp, grind =] theorem koebeFun_apply (z : ℂ) : koebeFun z = z / (1 - z) ^ 2 := by rfl

/-- The Koebe function vanishes at the origin. -/
theorem koebeFun_zero : koebeFun 0 = 0 := by simp

/-- The rotated Koebe function $k_\theta(z) = z / (1 - e^{i\theta} z)^2$
for $\theta \in \mathbb{R}$. -/
noncomputable def rotatedKoebeFun (θ : ℝ) (z : ℂ) : ℂ := z / (1 - Complex.exp (θ * I) * z) ^ 2

/-- Definitional formula for `Complex.rotatedKoebeFun θ` as a function `ℂ → ℂ`. -/
theorem rotatedKoebeFun_def (θ : ℝ) :
    rotatedKoebeFun θ = fun z : ℂ ↦ z / (1 - Complex.exp (θ * I) * z) ^ 2 := by rfl

/-- Pointwise evaluation formula `rotatedKoebeFun θ z = z / (1 - Complex.exp (θ * I) * z) ^ 2`. -/
@[simp, grind =] theorem rotatedKoebeFun_apply (θ : ℝ) (z : ℂ) :
    rotatedKoebeFun θ z = z / (1 - Complex.exp (θ * I) * z) ^ 2 := by rfl

/-- At rotation angle `0`, `Complex.rotatedKoebeFun` agrees with `Complex.koebeFun`. -/
theorem rotatedKoebeFun_zero (z : ℂ) : rotatedKoebeFun 0 z = koebeFun z := by simp

/-- Every rotated Koebe function vanishes at the origin. -/
theorem rotatedKoebeFun_zero_right (θ : ℝ) : rotatedKoebeFun θ 0 = 0 := by simp

/-- Conjugation-rotation relation $k_\theta(z) = e^{-i\theta} k(e^{i\theta} z)$. -/
theorem rotatedKoebeFun_eq_exp_mul_koebeFun (θ : ℝ) (z : ℂ) :
    rotatedKoebeFun θ z = Complex.exp (-θ * I) * koebeFun (Complex.exp (θ * I) * z) := by
  simp only [rotatedKoebeFun_apply, koebeFun_apply, mul_div_assoc', ← mul_assoc, ← Complex.exp_add]
  simp [neg_mul]

/-- Injective holomorphic exterior Laurent expansion $g(\zeta) = \zeta + b_0 + \sum_{n=1}^\infty
b_n \zeta^{-n}$ on `{z : ℂ | 1 < ‖z‖}`. -/
def HasExteriorSchlichtExpansion (g : ℂ → ℂ) (b₀ : ℂ) (b : ℕ → ℂ) : Prop :=
  DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖} ∧ Set.InjOn g {z : ℂ | 1 < ‖z‖} ∧
    ∀ ⦃ζ : ℂ⦄, 1 < ‖ζ‖ → HasSum (fun n : ℕ ↦ b (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))) (g ζ - ζ - b₀)

/-- Definitional characterization of `Complex.HasExteriorSchlichtExpansion`. -/
@[simp, grind =] theorem hasExteriorSchlichtExpansion_iff {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ} :
    HasExteriorSchlichtExpansion g b₀ b ↔ DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖} ∧
      Set.InjOn g {z : ℂ | 1 < ‖z‖} ∧ ∀ ⦃ζ : ℂ⦄, 1 < ‖ζ‖ →
        HasSum (fun n : ℕ ↦ b (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))) (g ζ - ζ - b₀) := by rfl

/-! ### Gronwall's area theorem and Joukowski rigidity -/

private def extLaurentCoeff (b₀ : ℂ) (b : ℕ → ℂ) (n : ℤ) : ℂ :=
  if n = 0 then b₀ else if n = 1 then 1 else if n < 0 then b (-n).toNat else 0

private lemma extLaurentCoeff_zero (b₀ : ℂ) (b : ℕ → ℂ) : extLaurentCoeff b₀ b 0 = b₀ := rfl

private lemma extLaurentCoeff_one (b₀ : ℂ) (b : ℕ → ℂ) : extLaurentCoeff b₀ b 1 = 1 := rfl

private lemma extLaurentCoeff_of_two_le (b₀ : ℂ) (b : ℕ → ℂ) {n : ℕ} (hn : 2 ≤ n) :
    extLaurentCoeff b₀ b (n : ℤ) = 0 := by
  rw [extLaurentCoeff, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma extLaurentCoeff_neg_add_one (b₀ : ℂ) (b : ℕ → ℂ) (n : ℕ) :
    extLaurentCoeff b₀ b (-((n : ℤ) + 1)) = b (n + 1) := by
  have hnat : (-(-((n : ℤ) + 1))).toNat = n + 1 := by omega
  rw [extLaurentCoeff, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    hnat]

private lemma hasLaurentSeriesOnAnnulus_of_hasExteriorSchlichtExpansion
    {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ} (hg : HasExteriorSchlichtExpansion g b₀ b) :
    TauCeti.HasLaurentSeriesOnAnnulus g (extLaurentCoeff b₀ b) 0 1 ⊤ := by
  refine ⟨zero_le_one, ENNReal.ofReal_lt_top, fun {ζ} hζ ↦ ?_⟩
  have h1 : 1 < ‖ζ‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hζ.2
  have hpos : HasSum (fun n : ℕ ↦ (ζ - 0) ^ (n : ℤ) • extLaurentCoeff b₀ b (n : ℤ)) (ζ + b₀) := by
    have hfin : HasSum (fun n : ℕ ↦ (ζ - 0) ^ (n : ℤ) • extLaurentCoeff b₀ b (n : ℤ))
        (∑ n ∈ Finset.range 2, (ζ - 0) ^ (n : ℤ) • extLaurentCoeff b₀ b (n : ℤ)) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        rw [extLaurentCoeff_of_two_le b₀ b (not_lt.mp (Finset.mem_range.not.mp hn)), smul_zero]
    have hval : (∑ n ∈ Finset.range 2, (ζ - 0) ^ (n : ℤ) • extLaurentCoeff b₀ b (n : ℤ)) =
        ζ + b₀ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero, Nat.cast_zero,
        zpow_zero, extLaurentCoeff_zero, Nat.cast_one, zpow_one, extLaurentCoeff_one, smul_eq_mul]
      ring
    rwa [hval] at hfin
  have hneg : HasSum (fun n : ℕ ↦ (ζ - 0) ^ (-((n : ℤ) + 1)) •
      extLaurentCoeff b₀ b (-((n : ℤ) + 1))) (g ζ - ζ - b₀) :=
    (hg.2.2 h1).congr_fun fun n ↦ by
      rw [sub_zero, extLaurentCoeff_neg_add_one, smul_eq_mul]; push_cast; ring
  have htot := HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ ↦ (ζ - 0) ^ n • extLaurentCoeff b₀ b n) hpos hneg
  rwa [show (ζ + b₀) + (g ζ - ζ - b₀) = g ζ by ring] at htot

private lemma fourierCoeffOn_circleMap_eq_circleLaurentCoeff
    {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ f (circleMap 0 r θ)) n =
      (r : ℂ) ^ n * TauCeti.circleLaurentCoeff f 0 r n := by
  rw [AddCircle.fourierCoeffOn_eq_integral, TauCeti.circleLaurentCoeff_def]
  have h1 := TauCeti.circleIntegral_sub_zpow_sub_one_smul f 0 hr.ne' (-n)
  simp only [sub_zero, smul_eq_mul, real_smul, ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat]
    at h1 ⊢
  rw [h1]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hint : (∫ θ in 0..2 * Real.pi,
        AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) * f (circleMap 0 r θ)) =
      (r : ℂ) ^ n * ∫ θ in 0..2 * Real.pi, circleMap 0 r θ ^ (-n) * f (circleMap 0 r θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [AddCircle.fourier_coe_apply]
    simp only [sub_zero, circleMap, zero_add]
    rw [mul_zpow, ← exp_intCast_mul]
    have hexp : Complex.exp (2 * ↑Real.pi * I * ↑(-n) * ↑θ / ↑(2 * Real.pi)) =
        Complex.exp (↑(-n) * (↑θ * I)) := by congr 1; push_cast; field_simp [hpi]
    have hrpow : (r : ℂ) ^ n * ((r : ℂ) ^ (-n) * Complex.exp (↑(-n) * (↑θ * I))) =
        Complex.exp (↑(-n) * (↑θ * I)) := by
      rw [← mul_assoc, ← zpow_add₀ hr0, add_neg_cancel, zpow_zero, one_mul]
    rw [hexp]; linear_combination -hrpow * f (↑r * Complex.exp (↑θ * I))
  rw [hint]; field_simp [hpi, I_ne_zero]

private lemma exterior_circle_curve_props
    {g : ℂ → ℂ} (hgd : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖})
    (hginj : Set.InjOn g {z : ℂ | 1 < ‖z‖}) {r : ℝ} (hr : 1 < r) :
    let γ : ℝ → ℂ := fun θ ↦ g (circleMap 0 r θ)
    AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) ∧ γ 0 = γ (2 * Real.pi) ∧
      Set.InjOn γ (Ico 0 (2 * Real.pi)) ∧
      ∀ θ : ℝ, HasDerivAt γ ((circleMap 0 r θ * I) • deriv g (circleMap 0 r θ)) θ := by
  intro γ
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hopen : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ {z : ℂ | 1 < ‖z‖} := fun θ ↦ by
    simp [norm_circleMap_zero, abs_of_pos hr0, hr]
  refine ⟨(TauCeti.absolutelyContinuousOnInterval_circleMap 0 r 0 (2 * Real.pi)).comp_of_contDiffAt
    fun _ ⟨θ, _, hθ⟩ ↦ ((hgd.contDiffOn hopen).contDiffAt
      (hopen.mem_nhds (hθ ▸ hmem θ))).restrict_scalars ℝ, ?_,
    fun θ₁ hθ₁ θ₂ hθ₂ heq ↦ injOn_circleMap_of_abs_sub_le' hr0.ne' (by linarith) hθ₁ hθ₂
      (hginj (hmem θ₁) (hmem θ₂) heq),
    fun θ ↦ ((hgd.differentiableAt (hopen.mem_nhds (hmem θ))).hasDerivAt).scomp θ
      (hasDerivAt_circleMap 0 r θ)⟩
  change g (circleMap 0 r 0) = g (circleMap 0 r (2 * Real.pi))
  rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, (periodic_circleMap 0 r) 0]

private lemma signedArea_circleMap_of_hasExteriorSchlichtExpansion
    {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ} (hg : HasExteriorSchlichtExpansion g b₀ b)
    {r : ℝ} (hr : 1 < r) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * (r ^ (2 * (n + 1)))⁻¹)
      (r ^ 2 - TauCeti.signedArea (fun θ ↦ g (circleMap 0 r θ)) 0 (2 * Real.pi) / Real.pi) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hL := hasLaurentSeriesOnAnnulus_of_hasExteriorSchlichtExpansion hg
  obtain ⟨hAC, hclosed, _, hderiv⟩ := exterior_circle_curve_props hg.1 hg.2.1 hr
  let γ : ℝ → ℂ := fun θ ↦ g (circleMap 0 r θ)
  have hopen : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hcont_γ' : Continuous (fun θ ↦ (circleMap 0 r θ * I) • deriv g (circleMap 0 r θ)) :=
    Continuous.smul ((continuous_circleMap 0 r).mul continuous_const)
      ((hg.1.deriv hopen).continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
        simp [norm_circleMap_zero, abs_of_pos hr0, hr])
  have harea := TauCeti.hasSum_mul_sq_fourierCoeffOn_signedArea Real.two_pi_pos hAC
    (Eventually.of_forall fun θ _ ↦ hderiv θ) hclosed
    ((hcont_γ'.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top)
  have hcoeff : ∀ n : ℤ, AddCircle.fourierCoeffOn Real.two_pi_pos γ n =
      (r : ℂ) ^ n * extLaurentCoeff b₀ b n := fun n ↦ by
    rw [fourierCoeffOn_circleMap_eq_circleLaurentCoeff hr0 n,
      hL.circleLaurentCoeff_eq hr ENNReal.ofReal_lt_top n]
  have hpos : HasSum (fun n : ℕ ↦ Real.pi * ((n : ℤ) : ℝ) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (n : ℤ)‖ ^ 2) (Real.pi * r ^ 2) := by
    have hfin : HasSum (fun n : ℕ ↦ Real.pi * ((n : ℤ) : ℝ) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (n : ℤ)‖ ^ 2)
        (∑ n ∈ Finset.range 2, Real.pi * ((n : ℤ) : ℝ) *
          ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (n : ℤ)‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        rw [hcoeff (n : ℤ),
          extLaurentCoeff_of_two_le b₀ b (not_lt.mp (Finset.mem_range.not.mp hn))]
        simp
    have hval : (∑ n ∈ Finset.range 2, Real.pi * ((n : ℤ) : ℝ) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (n : ℤ)‖ ^ 2) = Real.pi * r ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
        Int.cast_zero, mul_zero, zero_mul, Nat.cast_one, Int.cast_one, mul_one, hcoeff 1,
        zpow_one, extLaurentCoeff_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    rwa [hval] at hfin
  have hneg_sum : Summable (fun n : ℕ ↦ Real.pi * ((-((n : ℤ) + 1) : ℤ) : ℝ) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (-((n : ℤ) + 1))‖ ^ 2) :=
    harea.summable.comp_injective fun _ _ hmn ↦ by omega
  have hneg := hneg_sum.hasSum
  have heq := harea.unique (HasSum.of_nat_of_neg_add_one
    (f :=
      fun n : ℤ ↦ Real.pi * (n : ℝ) * ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ n‖ ^ 2) hpos hneg)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrhs : -Real.pi⁻¹ * (∑' n : ℕ, Real.pi * ((-((n : ℤ) + 1) : ℤ) : ℝ) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (-((n : ℤ) + 1))‖ ^ 2) =
      r ^ 2 - TauCeti.signedArea γ 0 (2 * Real.pi) / Real.pi := by
    have htsum : (∑' n : ℕ, Real.pi * ((-((n : ℤ) + 1) : ℤ) : ℝ) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (-((n : ℤ) + 1))‖ ^ 2) =
        TauCeti.signedArea γ 0 (2 * Real.pi) - Real.pi * r ^ 2 := by linarith
    rw [htsum]; field_simp [hpi]; ring
  have hneg_scaled := hneg.mul_left (-Real.pi⁻¹)
  rw [hrhs] at hneg_scaled
  refine hneg_scaled.congr_fun fun n ↦ ?_
  rw [hcoeff (-((n : ℤ) + 1)), extLaurentCoeff_neg_add_one]
  simp only [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow,
    Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hpow : (r ^ (-((n : ℤ) + 1))) ^ 2 = (r ^ (2 * (n + 1)))⁻¹ := by
    rw [← zpow_natCast, ← zpow_mul,
      show (-((n : ℤ) + 1)) * (2 : ℕ) = -((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
  rw [hpow]; field_simp [hpi]; push_cast; ring

private lemma signedArea_ne_zero_of_hasExteriorSchlichtExpansion
    {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ} (hg : HasExteriorSchlichtExpansion g b₀ b)
    {r : ℝ} (hr : 1 < r) :
    TauCeti.signedArea (fun θ ↦ g (circleMap 0 r θ)) 0 (2 * Real.pi) ≠ 0 := by
  obtain ⟨hAC, hclosed, hinj, _⟩ := exterior_circle_curve_props hg.1 hg.2.1 hr
  let γ : ℝ → ℂ := fun θ ↦ g (circleMap 0 r θ)
  have hJ : TauCeti.IsJordanCurve (γ '' uIcc 0 (2 * Real.pi)) := by
    rw [uIcc_of_le Real.two_pi_pos.le]
    exact TauCeti.isJordanCurve_image_Icc Real.two_pi_pos
      (uIcc_of_le Real.two_pi_pos.le ▸ hAC.continuousOn) hclosed hinj
  have hpos := hJ.measureReal_filledHull_sdiff_pos
  have habs := hAC.abs_signedArea_eq_volume_real Real.two_pi_pos hclosed hinj
  intro hzero; rw [hzero, abs_zero] at habs; linarith

private noncomputable def gronwallSeries (b : ℕ → ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * (r ^ (2 * (n + 1)))⁻¹

private lemma gronwall_area_core
    {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ} (hg : HasExteriorSchlichtExpansion g b₀ b) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2) ∧
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2) ≤ 1 := by
  let A : ℝ → ℝ := fun r ↦ TauCeti.signedArea (fun θ ↦ g (circleMap 0 r θ)) 0 (2 * Real.pi)
  have hSA : ∀ {r : ℝ}, 1 < r → A r = Real.pi * (r ^ 2 - gronwallSeries b r) := by
    intro r hr
    have hs := (signedArea_circleMap_of_hasExteriorSchlichtExpansion hg hr).tsum_eq
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    change gronwallSeries b r = r ^ 2 - A r / Real.pi at hs
    field_simp [hpi] at hs; linarith
  have hS_sum : ∀ {r : ℝ}, 1 < r →
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * (r ^ (2 * (n + 1)))⁻¹) :=
    fun hr ↦ (signedArea_circleMap_of_hasExteriorSchlichtExpansion hg hr).summable
  have hterm_le : ∀ {r₀ r : ℝ}, 0 < r₀ → r₀ ≤ r → ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * (r ^ (2 * (n + 1)))⁻¹ ≤
        ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * (r₀ ^ (2 * (n + 1)))⁻¹ := fun hr₀ hrr₀ n ↦
    mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hr₀ _) (pow_le_pow_left₀ hr₀.le hrr₀ _))
      (by positivity)
  have hS_cont : ∀ {r₀ : ℝ}, 1 < r₀ → ContinuousOn (gronwallSeries b) (Ici r₀) := by
    intro r₀ hr₀
    have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
    refine continuousOn_tsum (fun n ↦ continuousOn_const.mul
      ((continuousOn_pow (2 * (n + 1))).inv₀ fun r hr ↦ pow_ne_zero _ (hr₀_pos.trans_le hr).ne'))
      (hS_sum hr₀) fun n r hr ↦ ?_
    have hr_pos : 0 < r := hr₀_pos.trans_le hr
    rw [Real.norm_of_nonneg (by positivity)]; exact hterm_le hr₀_pos hr n
  have hA_pos : ∀ {r : ℝ}, 1 < r → 0 < A r := by
    intro r hr
    by_contra hle; push Not at hle
    have hlt := lt_of_le_of_ne hle (signedArea_ne_zero_of_hasExteriorSchlichtExpansion hg hr)
    let R : ℝ := max r (Real.sqrt (|gronwallSeries b r| + 1) + 1)
    have hrR : r ≤ R := le_max_left _ _
    have hAR_pos : 0 < A R := by
      rw [hSA (hr.trans_le hrR)]
      have hSR : gronwallSeries b R ≤ gronwallSeries b r :=
        Summable.tsum_le_tsum (hterm_le (zero_lt_one.trans hr) hrR)
          (hS_sum (hr.trans_le hrR)) (hS_sum hr)
      have hR_gt : Real.sqrt (|gronwallSeries b r| + 1) < R := by
        linarith [le_max_right r (Real.sqrt (|gronwallSeries b r| + 1) + 1)]
      have hR_sq : |gronwallSeries b r| + 1 < R ^ 2 := by
        have h2 := pow_lt_pow_left₀ hR_gt (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at h2
      exact mul_pos Real.pi_pos (by linarith [le_abs_self (gronwallSeries b r)])
    have hcontA : ContinuousOn A (Icc r R) :=
      (continuousOn_const.mul ((continuousOn_pow 2).sub
        ((hS_cont hr).mono Icc_subset_Ici_self))).congr fun x hx ↦ hSA (hr.trans_le hx.1)
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hrR hcontA ⟨hlt.le, hAR_pos.le⟩
    exact signedArea_ne_zero_of_hasExteriorSchlichtExpansion hg (hr.trans_le hc.1) hc0
  have hfin_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 ≤ 1 := by
    intro N
    have hc : ContinuousAt (fun r : ℝ ↦
        ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * (r ^ (2 * (n + 1)))⁻¹) 1 :=
      (continuousOn_finsetSum _ fun n _ ↦ continuousOn_const.mul
        ((continuousOn_pow (2 * (n + 1))).inv₀ fun r hr ↦ pow_ne_zero _ hr)).continuousAt
        (isOpen_ne.mem_nhds one_ne_zero)
    have hlim : Tendsto (fun r : ℝ ↦
        ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * (r ^ (2 * (n + 1)))⁻¹)
        (𝓝[>] 1) (𝓝 (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2)) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_rhs : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 1) (𝓝 1) := by
      simpa using ((continuous_pow 2).continuousAt (x := (1 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlim hlim_rhs ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr1 : 1 < r := hr
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have hsum_le : ∑ n ∈ Finset.range N,
        ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 * (r ^ (2 * (n + 1)))⁻¹ ≤ gronwallSeries b r :=
      (hS_sum hr1).sum_le_tsum (Finset.range N) fun n _ ↦ by positivity
    have hAr := hA_pos hr1
    rw [hSA hr1] at hAr
    linarith [pos_of_mul_pos_right hAr Real.pi_pos.le]
  have hsummable : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2) :=
    summable_of_sum_range_le (fun n ↦ by positivity) hfin_le
  exact ⟨hsummable, hsummable.tsum_le_of_sum_range_le hfin_le⟩

/-- **Gronwall's Area Theorem (summability):** for any exterior schlicht Laurent expansion on
`{z : ℂ | 1 < ‖z‖}`, the weighted series $\sum_{n=1}^\infty n |b_n|^2$ is summable. -/
theorem summable_mul_norm_sq_of_hasExteriorSchlichtExpansion {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (hg : HasExteriorSchlichtExpansion g b₀ b) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2) := (gronwall_area_core hg).1

/-- **Gronwall's Area Theorem (inequality):** for any exterior schlicht Laurent expansion on
`{z : ℂ | 1 < ‖z‖}`, $\sum_{n=1}^\infty n |b_n|^2 \le 1$. -/
theorem tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion
    {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ} (hg : HasExteriorSchlichtExpansion g b₀ b) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2) ≤ 1 := (gronwall_area_core hg).2

/-- First-coefficient corollary of Gronwall's area theorem: $|b_1| \le 1$. -/
theorem norm_coeff_one_le_one_of_hasExteriorSchlichtExpansion
    {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ} (hg : HasExteriorSchlichtExpansion g b₀ b) :
    ‖b 1‖ ≤ 1 := by
  have hsing := (summable_mul_norm_sq_of_hasExteriorSchlichtExpansion hg).sum_le_tsum
    ({0} : Finset ℕ) fun n _ ↦ by positivity
  have h0 : ‖b 1‖ ^ 2 ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b (n + 1)‖ ^ 2 := by simpa using hsing
  have hsq : ‖b 1‖ ^ 2 ≤ 1 := h0.trans (tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion hg)
  nlinarith [norm_nonneg (b 1)]

/-- Equality $|b_1| = 1$ in Gronwall's area theorem holds if and only if $|b_1| = 1$ and $b_n = 0$
for every $n \ge 2$. -/
theorem norm_coeff_one_eq_one_iff_of_hasExteriorSchlichtExpansion
    {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ} (hg : HasExteriorSchlichtExpansion g b₀ b) :
    ‖b 1‖ = 1 ↔ ‖b 1‖ = 1 ∧ ∀ n : ℕ, 2 ≤ n → b n = 0 := by
  refine ⟨fun hb1 ↦ ⟨hb1, fun n hn ↦ ?_⟩, fun h ↦ h.1⟩
  have hsum := summable_mul_norm_sq_of_hasExteriorSchlichtExpansion hg
  have hle := tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion hg
  let k : ℕ := n - 1
  have hk0 : k ≠ 0 := by omega
  have hnk : k + 1 = n := by omega
  have hpair := hsum.sum_le_tsum ({0, k} : Finset ℕ) fun m _ ↦ by positivity
  rw [Finset.sum_pair hk0.symm] at hpair
  simp only [zero_add, Nat.cast_one, one_mul, hb1, one_pow, hnk] at hpair
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsq_le : ‖b n‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hn_pos
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))

/-- Under $|b_1| = 1$, an exterior schlicht map reduces to the Joukowski map
$g(\zeta) = \zeta + b_0 + b_1 \zeta^{-1}$ throughout `{z : ℂ | 1 < ‖z‖}`. -/
theorem eq_joukowski_of_hasExteriorSchlichtExpansion_of_norm_eq_one
    {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ} (hg : HasExteriorSchlichtExpansion g b₀ b)
    (hb1 : ‖b 1‖ = 1) :
    ∀ ζ : ℂ, 1 < ‖ζ‖ → g ζ = ζ + b₀ + b 1 * ζ⁻¹ := by
  have hvan := (norm_coeff_one_eq_one_iff_of_hasExteriorSchlichtExpansion hg).mp hb1 |>.2
  intro ζ hζ
  have hfin : HasSum (fun n : ℕ ↦ b (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ)))
      (∑ n ∈ ({0} : Finset ℕ), b (n + 1) * ζ ^ (-((n + 1 : ℕ) : ℤ))) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      rw [hvan (n + 1) (by have := Finset.mem_singleton.not.mp hn; omega), zero_mul]
  have heq := (hg.2.2 hζ).unique (by simpa [zpow_neg_one] using hfin)
  linear_combination heq

/-- **Joukowski sharpness witness:** for $b_0 \in \mathbb{C}$ and $|u| = 1$,
$g(\zeta) = \zeta + b_0 + u \zeta^{-1}$ has an exterior schlicht expansion on `{1 < ‖z‖}`. -/
theorem hasExteriorSchlichtExpansion_joukowski (b₀ : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    HasExteriorSchlichtExpansion (fun ζ : ℂ ↦ ζ + b₀ + u * ζ⁻¹) b₀
      (fun n : ℕ ↦ if n = 1 then u else 0) := by
  refine ⟨(differentiableOn_id.add (differentiableOn_const b₀)).add
    ((differentiableOn_const u).mul
      (differentiableOn_inv.mono fun ζ hζ ↦ norm_pos_iff.mp (zero_lt_one.trans hζ))), ?_, ?_⟩
  · intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have hz₁ : ζ₁ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ₁)
    have hz₂ : ζ₂ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ₂)
    have hprod : (ζ₁ - ζ₂) * (1 - u / (ζ₁ * ζ₂)) = 0 := by
      have hdiff : (ζ₁ + b₀ + u * ζ₁⁻¹) - (ζ₂ + b₀ + u * ζ₂⁻¹) = 0 := sub_eq_zero.mpr heq
      field_simp [hz₁, hz₂] at hdiff ⊢; linear_combination hdiff
    rcases mul_eq_zero.mp hprod with hsub | hfac
    · exact sub_eq_zero.mp hsub
    · exfalso
      have h1 : 1 < ‖ζ₁‖ := hζ₁
      have h2 : 1 < ‖ζ₂‖ := hζ₂
      have hnorm1 : ‖u / (ζ₁ * ζ₂)‖ = 1 := by rw [(sub_eq_zero.mp hfac).symm, norm_one]
      have hnorm_lt : ‖u / (ζ₁ * ζ₂)‖ < 1 := by
        rw [norm_div, hu, norm_mul, div_lt_one (mul_pos (zero_lt_one.trans h1)
          (zero_lt_one.trans h2))]; nlinarith
      linarith
  · intro ζ _
    have hfin : HasSum
        (fun n : ℕ ↦ (if n + 1 = 1 then u else 0) * ζ ^ (-((n + 1 : ℕ) : ℤ)))
        (∑ n ∈ ({0} : Finset ℕ), (if n + 1 = 1 then u else 0) * ζ ^ (-((n + 1 : ℕ) : ℤ))) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        rw [ite_eq_right (by have := Finset.mem_singleton.not.mp hn; omega), zero_mul]
    convert hfin using 1; simp; ring

/-- The Joukowski map attains equality $\sum_{n=1}^\infty n |b_n|^2 = 1$. -/
theorem tsum_mul_norm_sq_joukowski {u : ℂ} (hu : ‖u‖ = 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖(if n + 1 = 1 then u else 0 : ℂ)‖ ^ 2) = 1 := by
  rw [tsum_eq_single 0]
  · simp [hu]
  · intro n hn; rw [ite_eq_right (by omega)]; simp

/-- Positive non-vacuity witness for `Complex.HasExteriorSchlichtExpansion`. -/
theorem exists_hasExteriorSchlichtExpansion :
    ∃ (g : ℂ → ℂ) (b₀ : ℂ) (b : ℕ → ℂ), HasExteriorSchlichtExpansion g b₀ b :=
  ⟨_, 0, _, hasExteriorSchlichtExpansion_joukowski 0 norm_one⟩

/-- Negative non-tautology witness for `Complex.HasExteriorSchlichtExpansion`. -/
theorem exists_not_hasExteriorSchlichtExpansion :
    ∃ (g : ℂ → ℂ) (b₀ : ℂ) (b : ℕ → ℂ), ¬ HasExteriorSchlichtExpansion g b₀ b := by
  refine ⟨fun _ ↦ 0, 0, fun _ ↦ 0, fun hg ↦ ?_⟩
  have heq : (2 : ℂ) = 3 := hg.2.1 (by norm_num) (by norm_num) rfl
  norm_num at heq

end Complex
