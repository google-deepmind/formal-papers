module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Weighted Disk Orthogonality, Degree Filtration, and Hilbert Basis of Zernike Polynomials

Develops the $L^2(\mathbb{D}, (1 - |z|^2)^\gamma\,\mathrm{d}x\,\mathrm{d}y)$ theory of the
generalized two-dimensional Zernike (disk) polynomials `Complex.zernikePoly γ m n` for `-1 < γ`:

1. **Unnormalized weighted disk Lebesgue measure** `Complex.zernikeDiskMeasure γ` on
   `Metric.ball (0 : ℂ) 1` with density `(1 - ‖z‖ ^ 2) ^ γ`, its `π`-rescaling bridge to
   `Complex.weightedDiskAreaMeasure γ`, exact total mass `π / (γ + 1)`, Bochner and radial
   `circleAverage` Fubini formulas, and `MemLp` bounds for functions continuous on the closed unit
   disk.
2. **Exact orthogonality and squared norms**: defines `Complex.zernikeNormSq γ m n`, proves its
   positivity, symmetry, and Pochhammer quotient form, and establishes
   `Complex.integral_zernikePoly_mul_conj` and `Complex.integral_wunscheDiskPoly_mul_conj` via
   angular Fourier orthogonality and radial Jacobi polynomial reduction.
3. **Top homogeneous term, degree filtration, and Hilbert basis completeness**: proves that
   `Complex.zernikePoly γ m n` differs from $(\gamma + m + 1)_n (\gamma + n + 1)_m \bar{z}^m z^n$
   by mixed monomials of total degree strictly below `m + n`, deduces the exact degree-filtration
   span equality with mixed monomials $\bar{z}^a z^b$, and constructs the complete orthonormal
   Hilbert basis `Complex.zernikeHilbertBasis hγ` of
   `MeasureTheory.Lp ℂ 2 (Complex.zernikeDiskMeasure γ)` via the complex Stone–Weierstrass
   theorem, together with Parseval's identity and $L^2$ uniqueness criteria.

## Main declarations

* `Complex.zernikeDiskMeasure`, `Complex.zernikeDiskMeasure_def`,
  `Complex.zernikeDiskMeasure_zero`, `Complex.zernikeDiskMeasure_eq_smul_weightedDiskAreaMeasure`,
  `Complex.weightedDiskAreaMeasure_eq_smul_zernikeDiskMeasure`,
  `Complex.zernikeDiskMeasure_univ`, `Complex.zernikeDiskMeasure_real_univ`,
  `Complex.instIsFiniteMeasureZernikeDiskMeasure`, `Complex.isFiniteMeasure_zernikeDiskMeasure`,
  `Complex.ae_mem_ball_zernikeDiskMeasure`, `Complex.ae_zernikeDiskMeasure_iff`,
  `Complex.integral_zernikeDiskMeasure_eq`,
  `Complex.integral_zernikeDiskMeasure_eq_integral_circleAverage`,
  `Complex.memLp_zernikeDiskMeasure_of_continuousOn_closedBall`,
  `Complex.memLp_zernikePoly`, `Complex.memLp_wunscheDiskPoly`.
* `Complex.zernikeNormSq`, `Complex.zernikeNormSq_def`, `Complex.zernikeNormSq_zero_zero`,
  `Complex.zernikeNormSq_pos`, `Complex.zernikeNormSq_symm`, `Complex.zernikeNormSq_eq_div`,
  `Complex.integral_zernikePoly_mul_conj`, `Complex.setIntegral_ball_zernikePoly_mul_conj`,
  `Complex.integral_norm_zernikePoly_sq`, `Complex.integral_wunscheDiskPoly_mul_conj`,
  `Complex.integral_norm_wunscheDiskPoly_sq`.
* `Complex.zernikePoly_sub_leading_mem_span`, `Complex.zernikePoly_mem_span_conj_pow_mul_pow`,
  `Complex.conj_pow_mul_pow_mem_span_zernikePoly`,
  `Complex.span_zernikePoly_le_eq_span_conj_pow_mul_pow`,
  `Complex.span_range_zernikePoly_eq_span_conj_pow_mul_pow`.
* `Complex.orthonormalZernike`, `Complex.orthonormalZernike_def`,
  `Complex.integral_orthonormalZernike_mul_conj`, `Complex.orthonormalZernikeLp`,
  `Complex.orthonormalZernikeLp_def`, `Complex.orthonormal_orthonormalZernikeLp`,
  `Complex.orthogonal_span_range_orthonormalZernikeLp_eq_bot`,
  `Complex.zernikeHilbertBasis`, `Complex.zernikeHilbertBasis_def`,
  `Complex.coe_zernikeHilbertBasis`, `Complex.coeFn_zernikeHilbertBasis`,
  `Complex.hasSum_norm_inner_zernikeHilbertBasis_sq`,
  `Complex.ae_eq_zero_of_forall_integral_zernikePoly_mul_conj_eq_zero`,
  `Complex.zernikeValidIndex`, `Complex.ZernikeValidIndex`, `Complex.zernikeValidIndexEquiv`,
  `Complex.euclideanSpaceEquiv`, `Complex.euclideanSpaceMeasurableEquiv`,
  `Complex.lpZeroEquivClosedBall`, `Complex.lpZeroEquivEuclidean`,
  `Complex.zernikeNormSq_zero`, `Complex.orthonormalZernike_zero_eq_of_le`,
  `Complex.orthonormalZernike_zero_eq_of_ge`,
  `Complex.orthonormalZernike_zero_eq_radialZernikePoly`,
  `Complex.zernikeNormSq_zero_one_one`, `Complex.integral_norm_zernikePoly_zero_one_one_sq`.

## References

* A. El Hamyani, A. Ghanmi, A. Intissar, *Generalized Zernike polynomials: Integral
  representation and Cauchy transform*, arXiv:1605.00281 (2016) (source licensed under CC BY
  4.0).
-/

open Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal Nat Real ComplexConjugate InnerProductSpace

namespace Complex

/-! ### 1. Private Pochhammer, Gamma, Angular, and Radial Helpers -/

section Helpers

private lemma ascPochhammer_eval_pos_of_pos {n : ℕ} {a : ℝ} (ha : 0 < a) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_add (a b : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (a + b)).eval x =
      (ascPochhammer ℝ a).eval x * (ascPochhammer ℝ b).eval (x + a) := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast; ring

private lemma factorial_mul_choose_eq_ascPochhammer_real (r : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma gamma_add_nat_eq_ascPochhammer_mul_gamma {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Real.Gamma (s + k) = (ascPochhammer ℝ k).eval s * Real.Gamma s := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < s + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos.ne', ih, ascPochhammer_succ_eval]
    ring

private lemma measurable_zernike_weight (γ : ℝ) :
    Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ γ)) :=
  ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const γ).ennreal_ofReal

private lemma one_sub_norm_sq_pos_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

private lemma intervalIntegral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [Complex.ofReal_mul]
  · set c : ℂ := (k : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ ↦ by
      have ht : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      refine ((ht.cexp).div_const c).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc]; dsimp only [c]; ring_nf
    have hcont : Continuous (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 _)]
    have hper : Complex.exp (c * (2 * ↑Real.pi)) = 1 := by
      dsimp only [c]
      rw [show (k : ℂ) * Complex.I * (2 * ↑Real.pi) =
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [Complex.ofReal_mul, hper, div_eq_mul_inv]

private lemma circleAverage_zernikePoly_mul_conj (γ : ℝ) (m n m' n' : ℕ) (r : ℝ) :
    Real.circleAverage (fun z ↦ zernikePoly γ m n z * conj (zernikePoly γ m' n' z)) 0 r =
      if (n : ℤ) - (m : ℤ) = (n' : ℤ) - (m' : ℤ) then
        zernikePoly γ m n (r : ℂ) * conj (zernikePoly γ m' n' (r : ℂ))
      else 0 := by
  rw [Real.circleAverage_def]
  set k : ℤ := ((n : ℤ) - (m : ℤ)) - ((n' : ℤ) - (m' : ℤ))
  have hpoint : ∀ θ : ℝ,
      zernikePoly γ m n (circleMap 0 r θ) * conj (zernikePoly γ m' n' (circleMap 0 r θ)) =
        (zernikePoly γ m n (r : ℂ) * conj (zernikePoly γ m' n' (r : ℂ))) *
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := fun θ ↦ by
    rw [show circleMap 0 r θ = Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ) by
      rw [circleMap_zero, mul_comm], zernikePoly_mul_exp_I, zernikePoly_mul_exp_I, map_mul,
      ← Complex.exp_conj,
      show conj ((((n' : ℤ) - (m' : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
        -((((n' : ℤ) - (m' : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) by simp [conj_ofReal]]
    rw [mul_mul_mul_comm, ← Complex.exp_add,
      show (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I +
        -((((n' : ℤ) - (m' : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      (k : ℂ) * (θ : ℂ) * Complex.I by dsimp only [k]; push_cast; ring]
    ring
  simp_rw [hpoint, intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I]
  split_ifs with hk heq heq
  · rw [Complex.real_smul]
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    push_cast at h2pi ⊢; field_simp [h2pi]
  · exact absurd (sub_eq_zero.mp hk) heq
  · exact absurd (sub_eq_zero.mpr heq) hk
  · simp

private lemma zernikePoly_ofReal_nonneg (γ : ℝ) (m n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    zernikePoly γ m n (r : ℂ) =
      (((-1 : ℝ) ^ (min m n) * ((min m n)! : ℝ) *
        (ascPochhammer ℝ (max m n)).eval (γ + ((min m n : ℕ) : ℝ) + 1) *
        r ^ (max m n - min m n) *
        (jacobiPoly ℝ ((max m n - min m n : ℕ) : ℝ) γ (min m n)).eval
          (1 - 2 * r ^ 2) : ℝ) : ℂ) := by
  have hnorm : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr
  rcases le_total m n with hmn | hnm
  · rw [zernikePoly_eq_jacobiPoly_of_le γ hmn (r : ℂ), min_eq_left hmn, max_eq_right hmn, hnorm]
    push_cast; ring
  · rw [zernikePoly_eq_jacobiPoly_of_ge γ hnm (r : ℂ), min_eq_right hnm, max_eq_left hnm,
      hnorm, conj_ofReal]; push_cast; ring

private lemma intervalIntegral_comp_one_sub_two_sq (g : ℝ → ℝ) :
    ∫ r in (0 : ℝ)..1, g (1 - 2 * r ^ 2) * (2 * r) =
      (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, g u := by
  let ψ : ℝ → ℝ := fun r ↦ 1 - 2 * r ^ 2
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (f := ψ) (f' := fun r ↦ -4 * r) (a := 0) (b := 1)
    (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn
    (fun r _ ↦ (((hasDerivAt_pow 2 r).const_mul (2 : ℝ)).const_sub (1 : ℝ)).congr_deriv
      (by ring))
    (fun r hr ↦ by rw [min_eq_left zero_le_one] at hr; linarith [hr.1]) (g := g)
  rw [show (fun r : ℝ ↦ g (1 - 2 * r ^ 2) * (2 * r)) =
      fun r : ℝ ↦ (-1 / 2 : ℝ) * ((g ∘ ψ) r * (-4 * r)) by ext r; dsimp [ψ]; ring,
    intervalIntegral.integral_const_mul, hsub, show ψ 0 = 1 by dsimp [ψ]; ring,
    show ψ 1 = -1 by dsimp [ψ]; ring, intervalIntegral.integral_symm (-1) 1]
  ring

private lemma integral_norm_sq_eq_re_integral_mul_conj {μ : Measure ℂ} {f : ℂ → ℂ}
    (hf : Integrable (fun z ↦ f z * conj (f z)) μ) :
    ∫ z, ‖f z‖ ^ 2 ∂μ = (∫ z, f z * conj (f z) ∂μ).re := by
  rw [← RCLike.re_eq_complex_re, ← integral_re hf]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    dsimp only; rw [RCLike.re_eq_complex_re, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq])

end Helpers

end Complex

public section

noncomputable section

namespace Complex

/-! ### 2. Unnormalized Weighted Disk Lebesgue Measure `zernikeDiskMeasure` -/

section ZernikeDiskMeasure

/-- The unnormalized weighted disk Lebesgue measure
$\mathrm{d}\mu_\gamma(z) = (1 - |z|^2)^\gamma\,\mathrm{d}x\,\mathrm{d}y$ on the open unit disk
`Metric.ball (0 : ℂ) 1`. -/
@[expose] def zernikeDiskMeasure (γ : ℝ) : Measure ℂ :=
  (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) 1)).withDensity
    (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ γ))

/-- Definitional expansion of `Complex.zernikeDiskMeasure`. -/
theorem zernikeDiskMeasure_def (γ : ℝ) :
    zernikeDiskMeasure γ =
      (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) 1)).withDensity
        (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ γ)) :=
  rfl

/-- At weight `γ = 0`, `Complex.zernikeDiskMeasure 0` is planar Lebesgue measure restricted to the
open unit disk `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem zernikeDiskMeasure_zero :
    zernikeDiskMeasure 0 = MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) 1) := by
  rw [zernikeDiskMeasure_def]; simp

/-- `Complex.weightedDiskAreaMeasure γ` is `π⁻¹` times `Complex.zernikeDiskMeasure γ`. -/
theorem weightedDiskAreaMeasure_eq_smul_zernikeDiskMeasure (γ : ℝ) :
    weightedDiskAreaMeasure γ = ENNReal.ofReal Real.pi⁻¹ • zernikeDiskMeasure γ := by
  ext s hs
  rw [weightedDiskAreaMeasure_def, diskAreaMeasure_def, zernikeDiskMeasure_def, smul_apply,
    withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_smul, lintegral_smul_measure]

/-- `Complex.zernikeDiskMeasure γ` is `π` times `Complex.weightedDiskAreaMeasure γ`. -/
theorem zernikeDiskMeasure_eq_smul_weightedDiskAreaMeasure (γ : ℝ) :
    zernikeDiskMeasure γ = ENNReal.ofReal Real.pi • weightedDiskAreaMeasure γ := by
  rw [weightedDiskAreaMeasure_eq_smul_zernikeDiskMeasure, smul_smul,
    ← ENNReal.ofReal_mul Real.pi_pos.le, mul_inv_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one,
    one_smul]

/-- Exact total mass `zernikeDiskMeasure γ Set.univ = ENNReal.ofReal (Real.pi / (γ + 1))` for
`-1 < γ`. -/
theorem zernikeDiskMeasure_univ {γ : ℝ} (hγ : -1 < γ) :
    zernikeDiskMeasure γ Set.univ = ENNReal.ofReal (Real.pi / (γ + 1)) := by
  have : Fact (-1 < γ) := ⟨hγ⟩
  rw [zernikeDiskMeasure_eq_smul_weightedDiskAreaMeasure, smul_apply, weightedDiskAreaMeasure_univ,
    smul_eq_mul, ← ENNReal.ofReal_mul Real.pi_pos.le, mul_one_div]

/-- `Complex.zernikeDiskMeasure γ` is a finite measure whenever `-1 < γ`. -/
theorem isFiniteMeasure_zernikeDiskMeasure {γ : ℝ} (hγ : -1 < γ) :
    IsFiniteMeasure (zernikeDiskMeasure γ) :=
  ⟨by rw [zernikeDiskMeasure_univ hγ]; exact ENNReal.ofReal_lt_top⟩

/-- Typeclass instance registering `IsFiniteMeasure (zernikeDiskMeasure γ)` under
`[Fact (-1 < γ)]`. -/
instance instIsFiniteMeasureZernikeDiskMeasure (γ : ℝ) [Fact (-1 < γ)] :
    IsFiniteMeasure (zernikeDiskMeasure γ) :=
  isFiniteMeasure_zernikeDiskMeasure Fact.out

/-- Real total mass `(zernikeDiskMeasure γ).real Set.univ = Real.pi / (γ + 1)` for `-1 < γ`. -/
theorem zernikeDiskMeasure_real_univ {γ : ℝ} (hγ : -1 < γ) :
    (zernikeDiskMeasure γ).real Set.univ = Real.pi / (γ + 1) := by
  have hpos : 0 ≤ Real.pi / (γ + 1) := div_nonneg Real.pi_pos.le (by linarith)
  rw [Measure.real, zernikeDiskMeasure_univ hγ, ENNReal.toReal_ofReal hpos]

/-- `Complex.zernikeDiskMeasure γ` is concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_zernikeDiskMeasure (γ : ℝ) :
    ∀ᵐ z ∂zernikeDiskMeasure γ, z ∈ ball (0 : ℂ) 1 := by
  rw [zernikeDiskMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem isOpen_ball.measurableSet)

/-- Almost-everywhere equivalence between `Complex.zernikeDiskMeasure γ` and planar Lebesgue
measure restricted to `Metric.ball (0 : ℂ) 1`. -/
theorem ae_zernikeDiskMeasure_iff {γ : ℝ} {p : ℂ → Prop} :
    (∀ᵐ z ∂zernikeDiskMeasure γ, p z) ↔
      ∀ᵐ z ∂MeasureTheory.volume.restrict (ball (0 : ℂ) 1), p z := by
  rw [zernikeDiskMeasure_def, ae_withDensity_iff (measurable_zernike_weight γ)]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hz _ ↦ hz⟩
  filter_upwards [h, ae_restrict_mem isOpen_ball.measurableSet] with z hz hz_ball
  exact hz (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos (one_sub_norm_sq_pos_of_mem_ball hz_ball) γ)).ne'

/-- Any function continuous on `Metric.ball (0 : ℂ) 1` is `AEStronglyMeasurable` with respect to
`Complex.zernikeDiskMeasure γ`. -/
theorem aestronglyMeasurable_zernikeDiskMeasure_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] {γ : ℝ} {g : ℂ → E} (hg : ContinuousOn g (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable g (zernikeDiskMeasure γ) := by
  rw [zernikeDiskMeasure_eq_smul_weightedDiskAreaMeasure]
  exact (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hg).smul_measure _

/-- Bochner integration against `Complex.zernikeDiskMeasure γ` is `π` times integration against
`Complex.weightedDiskAreaMeasure γ`. -/
theorem integral_zernikeDiskMeasure_eq_mul_integral_weightedDiskAreaMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ) (g : ℂ → E) :
    ∫ z, g z ∂zernikeDiskMeasure γ = Real.pi • ∫ z, g z ∂weightedDiskAreaMeasure γ := by
  rw [zernikeDiskMeasure_eq_smul_weightedDiskAreaMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Bochner integration against `Complex.zernikeDiskMeasure γ` equals Lebesgue set integration on
`Metric.ball (0 : ℂ) 1` against `(1 - ‖z‖ ^ 2) ^ γ`. -/
theorem integral_zernikeDiskMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) (g : ℂ → E) :
    ∫ z, g z ∂zernikeDiskMeasure γ =
      ∫ z in Metric.ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2) ^ γ) • g z := by
  rw [integral_zernikeDiskMeasure_eq_mul_integral_weightedDiskAreaMeasure,
    integral_weightedDiskAreaMeasure_eq, integral_diskAreaMeasure_eq, smul_smul,
    mul_inv_cancel₀ Real.pi_pos.ne', one_smul]

/-- Integrability with respect to `Complex.zernikeDiskMeasure γ` is equivalent to integrability
with respect to `Complex.weightedDiskAreaMeasure γ`. -/
theorem integrable_zernikeDiskMeasure_iff_weightedDiskAreaMeasure {E : Type*}
    [NormedAddCommGroup E] {γ : ℝ} {g : ℂ → E} :
    Integrable g (zernikeDiskMeasure γ) ↔ Integrable g (weightedDiskAreaMeasure γ) := by
  rw [zernikeDiskMeasure_eq_smul_weightedDiskAreaMeasure]
  exact integrable_smul_measure (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top

/-- Radial `circleAverage` Fubini formula for `Complex.zernikeDiskMeasure γ`. -/
theorem integral_zernikeDiskMeasure_eq_integral_circleAverage {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ} {g : ℂ → E}
    (hg : Integrable g (zernikeDiskMeasure γ)) :
    ∫ z, g z ∂zernikeDiskMeasure γ =
      ∫ r in Ioo (0 : ℝ) 1,
        (2 * Real.pi * r * (1 - r ^ 2) ^ γ) • Real.circleAverage g 0 r := by
  rw [integral_zernikeDiskMeasure_eq_mul_integral_weightedDiskAreaMeasure,
    integral_weightedDiskAreaMeasure_eq_integral_circleAverage
      (integrable_zernikeDiskMeasure_iff_weightedDiskAreaMeasure.mp hg), ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [smul_smul]; congr 1; ring

/-- Every function continuous on the closed unit disk `Metric.closedBall (0 : ℂ) 1` belongs to
`MemLp g p (zernikeDiskMeasure γ)` for all `-1 < γ` and `p : ℝ≥0∞`. -/
theorem memLp_zernikeDiskMeasure_of_continuousOn_closedBall {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ} (hγ : -1 < γ) {g : ℂ → E} (hg : ContinuousOn g (closedBall (0 : ℂ) 1))
    (p : ℝ≥0∞) :
    MemLp g p (zernikeDiskMeasure γ) := by
  have : Fact (-1 < γ) := ⟨hγ⟩
  obtain ⟨C, hC⟩ :=
    (ProperSpace.isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg
  refine MemLp.of_bound
    (aestronglyMeasurable_zernikeDiskMeasure_of_continuousOn (hg.mono ball_subset_closedBall)) C ?_
  exact (ae_mem_ball_zernikeDiskMeasure γ).mono fun z hz ↦ hC z (ball_subset_closedBall hz)

/-- Every function continuous on `Metric.closedBall (0 : ℂ) 1` is integrable with respect to
`Complex.zernikeDiskMeasure γ` for `-1 < γ`. -/
theorem integrable_zernikeDiskMeasure_of_continuousOn_closedBall {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ} (hγ : -1 < γ) {g : ℂ → E} (hg : ContinuousOn g (closedBall (0 : ℂ) 1)) :
    Integrable g (zernikeDiskMeasure γ) :=
  memLp_one_iff_integrable.mp (memLp_zernikeDiskMeasure_of_continuousOn_closedBall hγ hg 1)

/-- Every generalized Zernike polynomial `Complex.zernikePoly γ m n` belongs to
`L²(zernikeDiskMeasure γ)` for `-1 < γ`. -/
theorem memLp_zernikePoly {γ : ℝ} (hγ : -1 < γ) (m n : ℕ) :
    MemLp (zernikePoly γ m n) 2 (zernikeDiskMeasure γ) :=
  memLp_zernikeDiskMeasure_of_continuousOn_closedBall hγ
    (continuous_zernikePoly γ m n).continuousOn 2

/-- Every Wünsche disk polynomial `Complex.wunscheDiskPoly γ m n` belongs to
`L²(zernikeDiskMeasure γ)` for `-1 < γ`. -/
theorem memLp_wunscheDiskPoly {γ : ℝ} (hγ : -1 < γ) (m n : ℕ) :
    MemLp (wunscheDiskPoly γ m n) 2 (zernikeDiskMeasure γ) := by
  have hcont : Continuous (wunscheDiskPoly γ m n) := by
    rw [funext (wunscheDiskPoly_def γ m n)]
    exact (continuous_conj.comp (continuous_zernikePoly γ m n)).div_const _
  exact memLp_zernikeDiskMeasure_of_continuousOn_closedBall hγ hcont.continuousOn 2

end ZernikeDiskMeasure

/-! ### 3. Exact Squared Norms and Weighted Disk Orthogonality -/

section Orthogonality

/-- Exact squared $L^2(\mathbb{D}, (1 - |z|^2)^\gamma\,\mathrm{d}x\,\mathrm{d}y)$ norm of
`Complex.zernikePoly γ m n`:
$\frac{\pi}{\gamma + m + n + 1}\, m!\, n!\, (\gamma + m + 1)_n\, (\gamma + n + 1)_m$. -/
@[expose] def zernikeNormSq (γ : ℝ) (m n : ℕ) : ℝ :=
  Real.pi / (γ + (m : ℝ) + (n : ℝ) + 1) * (m ! : ℝ) * (n ! : ℝ) *
    (ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) *
    (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1)

/-- Definitional expansion of `Complex.zernikeNormSq`. -/
theorem zernikeNormSq_def (γ : ℝ) (m n : ℕ) :
    zernikeNormSq γ m n =
      Real.pi / (γ + (m : ℝ) + (n : ℝ) + 1) * (m ! : ℝ) * (n ! : ℝ) *
        (ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) *
        (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) :=
  rfl

@[simp, grind =]
theorem zernikeNormSq_zero_zero (γ : ℝ) :
    zernikeNormSq γ 0 0 = Real.pi / (γ + 1) := by
  simp [zernikeNormSq_def]

/-- Strict positivity of `Complex.zernikeNormSq γ m n` in the integrable regime `-1 < γ`. -/
theorem zernikeNormSq_pos {γ : ℝ} (hγ : -1 < γ) (m n : ℕ) :
    0 < zernikeNormSq γ m n := by
  rw [zernikeNormSq_def]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact mul_pos (mul_pos (mul_pos (mul_pos (div_pos Real.pi_pos (by linarith))
    (Nat.cast_pos.mpr m.factorial_pos)) (Nat.cast_pos.mpr n.factorial_pos))
    (ascPochhammer_eval_pos_of_pos (by linarith)))
    (ascPochhammer_eval_pos_of_pos (by linarith))

/-- Bidegree symmetry `zernikeNormSq γ m n = zernikeNormSq γ n m`. -/
theorem zernikeNormSq_symm (γ : ℝ) (m n : ℕ) :
    zernikeNormSq γ m n = zernikeNormSq γ n m := by
  rw [zernikeNormSq_def, zernikeNormSq_def,
    show γ + (n : ℝ) + (m : ℝ) + 1 = γ + (m : ℝ) + (n : ℝ) + 1 by ring]
  ring

/-- Pochhammer quotient representation of `Complex.zernikeNormSq γ m n` for `-1 < γ`:
`zernikeNormSq γ m n = (π / (γ + m + n + 1)) * m! * n! * ((γ + 1)_{m+n})^2 /
((γ + 1)_m * (γ + 1)_n)`. -/
theorem zernikeNormSq_eq_div {γ : ℝ} (hγ : -1 < γ) (m n : ℕ) :
    zernikeNormSq γ m n =
      Real.pi / (γ + (m : ℝ) + (n : ℝ) + 1) * (m ! : ℝ) * (n ! : ℝ) *
        ((ascPochhammer ℝ (m + n)).eval (γ + 1)) ^ 2 /
        ((ascPochhammer ℝ m).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + 1)) := by
  have hm_ne : (ascPochhammer ℝ m).eval (γ + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith)).ne'
  have hn_ne : (ascPochhammer ℝ n).eval (γ + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith)).ne'
  have hsplit1 : (ascPochhammer ℝ (m + n)).eval (γ + 1) =
      (ascPochhammer ℝ m).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) := by
    simpa [show γ + 1 + (m : ℝ) = γ + (m : ℝ) + 1 by ring] using
      ascPochhammer_eval_add m n (γ + 1)
  have hsplit2 : (ascPochhammer ℝ (m + n)).eval (γ + 1) =
      (ascPochhammer ℝ n).eval (γ + 1) * (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) := by
    rw [Nat.add_comm m n]
    simpa [show γ + 1 + (n : ℝ) = γ + (n : ℝ) + 1 by ring] using
      ascPochhammer_eval_add n m (γ + 1)
  have hsq : ((ascPochhammer ℝ (m + n)).eval (γ + 1)) ^ 2 =
      ((ascPochhammer ℝ m).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + 1)) *
        ((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) *
          (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1)) := by
    rw [sq]; nth_rw 1 [hsplit1]; rw [hsplit2]; ring
  rw [zernikeNormSq_def, hsq]
  field_simp [hm_ne, hn_ne]

private lemma radial_jacobi_zernikeNormSq_eq {γ : ℝ} (hγ : -1 < γ) (m n : ℕ) :
    let p := min m n
    let q := max m n
    let d := q - p
    let C₁ : ℝ := (-1 : ℝ) ^ p * (p ! : ℝ) * (ascPochhammer ℝ q).eval (γ + (p : ℝ) + 1)
    Real.pi * C₁ * C₁ * (2 ^ ((d : ℝ) + γ + 1))⁻¹ *
      (∫ u in (-1 : ℝ)..1, (1 - u) ^ (d : ℝ) * (1 + u) ^ γ *
        (jacobiPoly ℝ (d : ℝ) γ p).eval u * (jacobiPoly ℝ (d : ℝ) γ p).eval u) =
      zernikeNormSq γ m n := by
  intro p q d C₁
  have hd_gt : -1 < (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hpd : p + d = q := by omega
  have hpq_sum : 2 * (p : ℝ) + (d : ℝ) + γ + 1 = γ + (m : ℝ) + (n : ℝ) + 1 := by
    have hreal := congrArg (Nat.cast : ℕ → ℝ) (show 2 * p + d = m + n by omega)
    push_cast at hreal; linarith
  have hsq_int : ∫ u in (-1 : ℝ)..1, (1 - u) ^ (d : ℝ) * (1 + u) ^ γ *
        (jacobiPoly ℝ (d : ℝ) γ p).eval u * (jacobiPoly ℝ (d : ℝ) γ p).eval u =
      2 ^ ((d : ℝ) + γ + 1) / (2 * (p : ℝ) + (d : ℝ) + γ + 1) *
        (Real.Gamma ((p : ℝ) + (d : ℝ) + 1) * Real.Gamma ((p : ℝ) + γ + 1) /
          (Real.Gamma ((p : ℝ) + (d : ℝ) + γ + 1) * (p ! : ℝ))) := by
    have hJ_sq : (fun u : ℝ ↦ (1 - u) ^ (d : ℝ) * (1 + u) ^ γ *
          (jacobiPoly ℝ (d : ℝ) γ p).eval u * (jacobiPoly ℝ (d : ℝ) γ p).eval u) =
        fun u : ℝ ↦
          (1 - u) ^ (d : ℝ) * (1 + u) ^ γ * ((jacobiPoly ℝ (d : ℝ) γ p).eval u) ^ 2 := by
      ext u; rw [sq, ← mul_assoc]
    rw [hJ_sq]
    exact Polynomial.integral_jacobiPoly_sq hd_gt hγ p
      (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  have hΓ_q : Real.Gamma ((p : ℝ) + (d : ℝ) + 1) = (q ! : ℝ) := by
    rw [show (p : ℝ) + (d : ℝ) = (q : ℝ) by exact_mod_cast hpd, Real.Gamma_nat_eq_factorial q]
  have hΓ_pos : 0 < γ + (p : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hΓ_step : Real.Gamma ((p : ℝ) + (d : ℝ) + γ + 1) =
      (ascPochhammer ℝ d).eval (γ + (p : ℝ) + 1) * Real.Gamma ((p : ℝ) + γ + 1) := by
    rw [show (p : ℝ) + (d : ℝ) + γ + 1 = (γ + (p : ℝ) + 1) + (d : ℝ) by ring,
      gamma_add_nat_eq_ascPochhammer_mul_gamma hΓ_pos d,
      show (p : ℝ) + γ + 1 = γ + (p : ℝ) + 1 by ring]
  have hpoch_q : (ascPochhammer ℝ q).eval (γ + (p : ℝ) + 1) =
      (ascPochhammer ℝ d).eval (γ + (p : ℝ) + 1) *
        (ascPochhammer ℝ p).eval (γ + (q : ℝ) + 1) := by
    have hcast : γ + (p : ℝ) + 1 + (d : ℝ) = γ + (q : ℝ) + 1 := by
      have h1 : (p : ℝ) + (d : ℝ) = (q : ℝ) := by exact_mod_cast hpd
      linarith
    have hadd := ascPochhammer_eval_add d p (γ + (p : ℝ) + 1)
    rwa [show d + p = q by omega, hcast] at hadd
  have hfac_pq : (p ! : ℝ) * (q ! : ℝ) = (m ! : ℝ) * (n ! : ℝ) := by
    rcases le_total m n with hle | hge
    · simp [p, q, min_eq_left hle, max_eq_right hle]
    · simp [p, q, min_eq_right hge, max_eq_left hge, mul_comm]
  have hpoch_pq :
      (ascPochhammer ℝ q).eval (γ + (p : ℝ) + 1) *
        (ascPochhammer ℝ p).eval (γ + (q : ℝ) + 1) =
      (ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) *
        (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) := by
    rcases le_total m n with hle | hge
    · simp [p, q, min_eq_left hle, max_eq_right hle]
    · simp [p, q, min_eq_right hge, max_eq_left hge, mul_comm]
  have hC_sq : C₁ * C₁ =
      (p ! : ℝ) * (p ! : ℝ) *
        ((ascPochhammer ℝ d).eval (γ + (p : ℝ) + 1) *
          (ascPochhammer ℝ p).eval (γ + (q : ℝ) + 1)) *
        (ascPochhammer ℝ q).eval (γ + (p : ℝ) + 1) := by
    dsimp only [C₁]
    have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc _ = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ p) * ((p ! : ℝ) * (p ! : ℝ)) *
          (ascPochhammer ℝ q).eval (γ + (p : ℝ) + 1) *
          (ascPochhammer ℝ q).eval (γ + (p : ℝ) + 1) := by ring
      _ = _ := by rw [hsign, one_mul]; nth_rw 1 [hpoch_q]
  have h2_ne : (2 : ℝ) ^ ((d : ℝ) + γ + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hden_ne : γ + (m : ℝ) + (n : ℝ) + 1 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hp_fac_ne : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  have hΓp_ne : Real.Gamma ((p : ℝ) + γ + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) p])).ne'
  have hpoch_d_ne : (ascPochhammer ℝ d).eval (γ + (p : ℝ) + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos hΓ_pos).ne'
  have hrhs : zernikeNormSq γ m n =
      Real.pi / (γ + (m : ℝ) + (n : ℝ) + 1) * ((p ! : ℝ) * (q ! : ℝ)) *
        ((ascPochhammer ℝ q).eval (γ + (p : ℝ) + 1) *
          (ascPochhammer ℝ p).eval (γ + (q : ℝ) + 1)) := by
    rw [zernikeNormSq_def, hfac_pq, hpoch_pq]; ring
  rw [hsq_int, hpq_sum, hΓ_q, hΓ_step, hrhs,
    show Real.pi * C₁ * C₁ = Real.pi * (C₁ * C₁) by ring, hC_sq]
  field_simp [h2_ne, hden_ne, hp_fac_ne, hΓp_ne, hpoch_d_ne]

/-- **Weighted disk orthogonality and squared $L^2$ norm of generalized Zernike polynomials**:
for `-1 < γ` and all `m, n, m', n' : ℕ`,
$\int_{\mathbb{D}} \mathcal{Z}_{m,n}^\gamma(z)\, \overline{\mathcal{Z}_{m',n'}^\gamma(z)}\,
\mathrm{d}\mu_\gamma(z) = \delta_{m,m'}\,\delta_{n,n'}\,\| \mathcal{Z}_{m,n}^\gamma \|_\gamma^2$. -/
theorem integral_zernikePoly_mul_conj {γ : ℝ} (hγ : -1 < γ) (m n m' n' : ℕ) :
    ∫ z, zernikePoly γ m n z * conj (zernikePoly γ m' n' z) ∂zernikeDiskMeasure γ =
      if m = m' ∧ n = n' then (zernikeNormSq γ m n : ℂ) else 0 := by
  let g : ℂ → ℂ := fun z ↦ zernikePoly γ m n z * conj (zernikePoly γ m' n' z)
  have hg_int : Integrable g (zernikeDiskMeasure γ) :=
    integrable_zernikeDiskMeasure_of_continuousOn_closedBall hγ
      ((continuous_zernikePoly γ m n).mul
        (continuous_conj.comp (continuous_zernikePoly γ m' n'))).continuousOn
  rw [show (∫ z, zernikePoly γ m n z * conj (zernikePoly γ m' n' z) ∂zernikeDiskMeasure γ) =
      ∫ z, g z ∂zernikeDiskMeasure γ from rfl,
    integral_zernikeDiskMeasure_eq_integral_circleAverage hg_int]
  by_cases hang : (n : ℤ) - (m : ℤ) = (n' : ℤ) - (m' : ℤ)
  · set p := min m n
    set q := max m n
    set p' := min m' n'
    set q' := max m' n'
    set d := q - p
    have hd_eq : q' - p' = d := by omega
    have hmn_iff : (m = m' ∧ n = n') ↔ p = p' := by omega
    set C₁ : ℝ := (-1 : ℝ) ^ p * (p ! : ℝ) * (ascPochhammer ℝ q).eval (γ + (p : ℝ) + 1)
    set C₂ : ℝ :=
      (-1 : ℝ) ^ p' * (p' ! : ℝ) * (ascPochhammer ℝ q').eval (γ + (p' : ℝ) + 1)
    let J : ℝ → ℝ := fun u ↦ (1 - u) ^ (d : ℝ) * (1 + u) ^ γ *
      (jacobiPoly ℝ (d : ℝ) γ p).eval u * (jacobiPoly ℝ (d : ℝ) γ p').eval u
    have hrad : ∫ r in Ioo (0 : ℝ) 1,
        (2 * Real.pi * r * (1 - r ^ 2) ^ γ) • Real.circleAverage g 0 r =
        (((Real.pi * C₁ * C₂ * (2 ^ ((d : ℝ) + γ + 1))⁻¹ *
          ∫ u in (-1 : ℝ)..1, J u) : ℝ) : ℂ) := by
      have hcongr : ∫ r in Ioo (0 : ℝ) 1,
          (2 * Real.pi * r * (1 - r ^ 2) ^ γ) • Real.circleAverage g 0 r =
          ∫ r in Ioo (0 : ℝ) 1,
            (((Real.pi * C₁ * C₂ * (2 ^ ((d : ℝ) + γ))⁻¹) *
              (J (1 - 2 * r ^ 2) * (2 * r)) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ ?_
        have havg : Real.circleAverage g 0 r =
            zernikePoly γ m n (r : ℂ) * conj (zernikePoly γ m' n' (r : ℂ)) := by
          dsimp only [g]; rw [circleAverage_zernikePoly_mul_conj]; split_ifs; rfl
        rw [havg, zernikePoly_ofReal_nonneg γ m n hr0.le,
          zernikePoly_ofReal_nonneg γ m' n' hr0.le, hd_eq, conj_ofReal, Complex.real_smul,
          ← ofReal_mul, ← ofReal_mul]
        congr 1
        have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [hr0, hr1]
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
        have hu1 : (1 - (1 - 2 * r ^ 2)) ^ (d : ℝ) = (2 : ℝ) ^ (d : ℝ) * (r ^ 2) ^ d := by
          rw [show 1 - (1 - 2 * r ^ 2) = 2 * r ^ 2 by ring,
            Real.mul_rpow zero_le_two hr2.le, Real.rpow_natCast (r ^ 2) d]
        have hu2 : (1 + (1 - 2 * r ^ 2)) ^ γ = (2 : ℝ) ^ γ * (1 - r ^ 2) ^ γ := by
          rw [show 1 + (1 - 2 * r ^ 2) = 2 * (1 - r ^ 2) by ring,
            Real.mul_rpow zero_le_two h1mr2.le]
        have h2cancel :
            (2 ^ ((d : ℝ) + γ))⁻¹ * ((2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ γ) = 1 := by
          rw [← Real.rpow_add two_pos, inv_mul_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne']
        have hrd : r ^ d * r ^ d = (r ^ 2) ^ d := by rw [← pow_add, ← two_mul, pow_mul]
        dsimp only [J]
        change 2 * Real.pi * r * (1 - r ^ 2) ^ γ *
            ((C₁ * r ^ d * (jacobiPoly ℝ (d : ℝ) γ p).eval (1 - 2 * r ^ 2)) *
              (C₂ * r ^ d * (jacobiPoly ℝ (d : ℝ) γ p').eval (1 - 2 * r ^ 2))) = _
        rw [hu1, hu2]
        linear_combination -(Real.pi * C₁ * C₂ * (r ^ 2) ^ d * (1 - r ^ 2) ^ γ *
          (jacobiPoly ℝ (d : ℝ) γ p).eval (1 - 2 * r ^ 2) *
          (jacobiPoly ℝ (d : ℝ) γ p').eval (1 - 2 * r ^ 2) * (2 * r)) * h2cancel +
          (2 * Real.pi * r * (1 - r ^ 2) ^ γ * C₁ * C₂ *
            (jacobiPoly ℝ (d : ℝ) γ p).eval (1 - 2 * r ^ 2) *
            (jacobiPoly ℝ (d : ℝ) γ p').eval (1 - 2 * r ^ 2)) * hrd
      rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal]
      congr 1
      rw [intervalIntegral.integral_const_mul, intervalIntegral_comp_one_sub_two_sq J]
      have h2step :
          (2 ^ ((d : ℝ) + γ))⁻¹ * (1 / 2 : ℝ) = (2 ^ ((d : ℝ) + γ + 1))⁻¹ := by
        rw [Real.rpow_add two_pos _ 1, Real.rpow_one, mul_inv, one_div]
      linear_combination (Real.pi * C₁ * C₂ * ∫ u in (-1 : ℝ)..1, J u) * h2step
    rw [hrad]
    have hd_gt : -1 < (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    split_ifs with hmn
    · obtain ⟨rfl, rfl⟩ := hmn
      exact congrArg Complex.ofReal (radial_jacobi_zernikeNormSq_eq hγ m n)
    · have hpp' : p ≠ p' := fun h ↦ hmn (hmn_iff.mpr h)
      rw [show ∫ u in (-1 : ℝ)..1, J u = 0 from
        Polynomial.integral_jacobiPoly_mul_eq_zero hd_gt hγ hpp']
      simp
  · have hne : ¬ (m = m' ∧ n = n') := fun ⟨hm, hn⟩ ↦ hang (by subst hm hn; rfl)
    simp only [hne, ↓reduceIte]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r _ ↦ ?_
    dsimp only [g]; rw [circleAverage_zernikePoly_mul_conj]; split_ifs; simp

/-- Explicit set-integral form of weighted disk orthogonality on `Metric.ball (0 : ℂ) 1` against
`((1 - ‖z‖ ^ 2) ^ γ : ℂ)` for `-1 < γ`. -/
theorem setIntegral_ball_zernikePoly_mul_conj {γ : ℝ} (hγ : -1 < γ) (m n m' n' : ℕ) :
    ∫ z in Metric.ball (0 : ℂ) 1, zernikePoly γ m n z *
        conj (zernikePoly γ m' n' z) * (((1 - ‖z‖ ^ 2) ^ γ : ℝ) : ℂ) =
      if m = m' ∧ n = n' then (zernikeNormSq γ m n : ℂ) else 0 := by
  rw [← integral_zernikePoly_mul_conj hγ m n m' n', integral_zernikeDiskMeasure_eq]
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ ?_
  rw [Complex.real_smul, mul_comm]

/-- Real squared $L^2(\mu_\gamma)$ norm identity
`∫ z, ‖zernikePoly γ m n z‖ ^ 2 ∂zernikeDiskMeasure γ = zernikeNormSq γ m n`
(`-1 < γ`). -/
theorem integral_norm_zernikePoly_sq {γ : ℝ} (hγ : -1 < γ) (m n : ℕ) :
    ∫ z, ‖zernikePoly γ m n z‖ ^ 2 ∂zernikeDiskMeasure γ = zernikeNormSq γ m n := by
  have hint : Integrable (fun z ↦ zernikePoly γ m n z * conj (zernikePoly γ m n z))
      (zernikeDiskMeasure γ) :=
    integrable_zernikeDiskMeasure_of_continuousOn_closedBall hγ
      ((continuous_zernikePoly γ m n).mul
        (continuous_conj.comp (continuous_zernikePoly γ m n))).continuousOn
  rw [integral_norm_sq_eq_re_integral_mul_conj hint, integral_zernikePoly_mul_conj hγ m n m n]
  simp

/-- Weighted disk orthogonality and squared norms of Wünsche's unit-boundary normalized disk
polynomials `Complex.wunscheDiskPoly` for `-1 < γ`. -/
theorem integral_wunscheDiskPoly_mul_conj {γ : ℝ} (hγ : -1 < γ) (m n m' n' : ℕ) :
    ∫ z, wunscheDiskPoly γ m n z * conj (wunscheDiskPoly γ m' n' z) ∂zernikeDiskMeasure γ =
      if m = m' ∧ n = n' then
        ((Real.pi / (γ + (m : ℝ) + (n : ℝ) + 1) * (m ! : ℝ) * (n ! : ℝ) /
          ((ascPochhammer ℝ m).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + 1)) : ℝ) : ℂ)
      else 0 := by
  have hrew : (fun z : ℂ ↦ wunscheDiskPoly γ m n z * conj (wunscheDiskPoly γ m' n' z)) =
      fun z : ℂ ↦
        (((ascPochhammer ℝ (m + n)).eval (γ + 1) *
          (ascPochhammer ℝ (m' + n')).eval (γ + 1) : ℝ) : ℂ)⁻¹ *
          (zernikePoly γ n m z * conj (zernikePoly γ n' m' z)) := by
    ext z
    rw [wunscheDiskPoly_def, wunscheDiskPoly_def, conj_zernikePoly, conj_zernikePoly,
      map_div₀, conj_ofReal, ofReal_mul]
    ring
  rw [hrew, integral_const_mul, integral_zernikePoly_mul_conj hγ n m n' m']
  split_ifs with hnm hmn hmn
  · obtain ⟨rfl, rfl⟩ := hmn
    have hmn_ne : (ascPochhammer ℝ (m + n)).eval (γ + 1) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith)).ne'
    have hm_ne : (ascPochhammer ℝ m).eval (γ + 1) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith)).ne'
    have hn_ne : (ascPochhammer ℝ n).eval (γ + 1) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith)).ne'
    rw [zernikeNormSq_symm γ n m, zernikeNormSq_eq_div hγ m n, ← ofReal_inv, ← ofReal_mul]
    congr 1; field_simp [hmn_ne, hm_ne, hn_ne]
  · exact absurd ⟨hnm.2, hnm.1⟩ hmn
  · exact absurd ⟨hmn.2, hmn.1⟩ hnm
  · simp

/-- Real squared $L^2(\mu_\gamma)$ norm of `Complex.wunscheDiskPoly γ m n` for `-1 < γ`:
$\|P_{m,n}^\gamma\|_{L^2(\mu_\gamma)}^2 = \frac{\pi}{\gamma + m + n + 1}
\frac{m!\,n!}{(\gamma + 1)_m (\gamma + 1)_n}$. -/
theorem integral_norm_wunscheDiskPoly_sq {γ : ℝ} (hγ : -1 < γ) (m n : ℕ) :
    ∫ z, ‖wunscheDiskPoly γ m n z‖ ^ 2 ∂zernikeDiskMeasure γ =
      Real.pi / (γ + (m : ℝ) + (n : ℝ) + 1) * (m ! : ℝ) * (n ! : ℝ) /
        ((ascPochhammer ℝ m).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + 1)) := by
  have hw_cont : Continuous (wunscheDiskPoly γ m n) := by
    rw [funext (wunscheDiskPoly_def γ m n)]
    exact (continuous_conj.comp (continuous_zernikePoly γ m n)).div_const _
  have hint : Integrable (fun z ↦ wunscheDiskPoly γ m n z * conj (wunscheDiskPoly γ m n z))
      (zernikeDiskMeasure γ) :=
    integrable_zernikeDiskMeasure_of_continuousOn_closedBall hγ
      (hw_cont.mul (continuous_conj.comp hw_cont)).continuousOn
  rw [integral_norm_sq_eq_re_integral_mul_conj hint, integral_wunscheDiskPoly_mul_conj hγ m n m n]
  split_ifs with h
  · exact ofReal_re _
  · exact absurd ⟨rfl, rfl⟩ h

end Orthogonality

/-! ### 4. Top Homogeneous Term and Degree Filtration -/

section DegreeFiltration

private lemma sum_zernike_top_coeff (γ : ℝ) (m n : ℕ) :
    ∑ j ∈ range (min m n + 1),
      (m ! : ℝ) * (n ! : ℝ) * (ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) /
        ((j ! : ℝ) * ((m - j)! : ℝ) * ((n - j)! : ℝ)) =
      (ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) *
        (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) := by
  have hterm : ∀ j ∈ range (min m n + 1),
      (m ! : ℝ) * (n ! : ℝ) * (ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) /
        ((j ! : ℝ) * ((m - j)! : ℝ) * ((n - j)! : ℝ)) =
      (n ! : ℝ) * (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) *
        (Ring.choose (m : ℝ) j * Ring.choose (γ + (n : ℝ)) (n - j)) := fun j hj ↦ by
    have hj_min : j ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hjm : j ≤ m := hj_min.trans (Nat.min_le_left m n)
    have hjn : j ≤ n := hj_min.trans (Nat.min_le_right m n)
    have hj_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hmj_ne : ((m - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
    have hnj_ne : ((n - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
    have hch_m : Ring.choose (m : ℝ) j * ((j ! : ℝ) * ((m - j)! : ℝ)) = (m ! : ℝ) := by
      rw [Ring.choose_natCast, ← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hpoch_split : (ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) =
        (ascPochhammer ℝ (n - j)).eval (γ + 1 + (j : ℝ)) *
          (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) := by
      have hadd := ascPochhammer_eval_add (n - j) m (γ + 1 + (j : ℝ))
      rwa [show n - j + m = m + n - j by omega,
        show γ + 1 + (j : ℝ) + ((n - j : ℕ) : ℝ) = γ + (n : ℝ) + 1 by
          rw [Nat.cast_sub hjn]; ring] at hadd
    have hch_n : ((n - j)! : ℝ) * Ring.choose (γ + (n : ℝ)) (n - j) =
        (ascPochhammer ℝ (n - j)).eval (γ + 1 + (j : ℝ)) := by
      have h1 := factorial_mul_choose_eq_ascPochhammer_real (γ + 1 + (j : ℝ)) (n - j)
      rwa [show γ + 1 + (j : ℝ) + ((n - j : ℕ) : ℝ) - 1 = γ + (n : ℝ) by
        rw [Nat.cast_sub hjn]; ring] at h1
    rw [hpoch_split, ← hch_n, ← hch_m]
    field_simp [hj_ne, hmj_ne, hnj_ne]
  rw [sum_congr rfl hterm]
  have hexpand : ∑ j ∈ range (min m n + 1),
        (n ! : ℝ) * (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) *
          (Ring.choose (m : ℝ) j * Ring.choose (γ + (n : ℝ)) (n - j)) =
      ∑ j ∈ range (n + 1),
        (n ! : ℝ) * (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) *
          (Ring.choose (m : ℝ) j * Ring.choose (γ + (n : ℝ)) (n - j)) := by
    refine sum_subset (range_mono (Nat.succ_le_succ (Nat.min_le_right m n))) fun j hj hnot ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hgt : min m n < j :=
      Nat.not_le.mp (fun hle ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le hle)))
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : m < j), Nat.cast_zero,
      zero_mul, mul_zero]
  rw [hexpand, ← mul_sum, ← Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ Ring.choose (m : ℝ) a * Ring.choose (γ + (n : ℝ)) b),
    ← Ring.add_choose_eq n (Commute.all (m : ℝ) (γ + (n : ℝ)))]
  have hend : (n ! : ℝ) * Ring.choose ((m : ℝ) + (γ + (n : ℝ))) n =
      (ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) := by
    rw [show (m : ℝ) + (γ + (n : ℝ)) = (γ + (m : ℝ) + 1) + (n : ℝ) - 1 by ring]
    exact factorial_mul_choose_eq_ascPochhammer_real (γ + (m : ℝ) + 1) n
  linear_combination (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) * hend

/-- **Top homogeneous term of `Complex.zernikePoly`**: for all `γ : ℝ` and `m, n : ℕ`,
subtracting the leading homogeneous bidegree-`(m, n)` term
$(\gamma + m + 1)_n (\gamma + n + 1)_m \bar{z}^m z^n$ from `zernikePoly γ m n` yields a
`ℂ`-linear combination of mixed monomials $\bar{z}^a z^b$ of total degree `a + b < m + n`. -/
theorem zernikePoly_sub_leading_mem_span (γ : ℝ) (m n : ℕ) :
    (fun z : ℂ ↦ zernikePoly γ m n z -
      (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) *
        (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) : ℝ) : ℂ) *
        conj z ^ m * z ^ n) ∈
      Submodule.span ℂ
        {f : ℂ → ℂ | ∃ a b : ℕ, a + b < m + n ∧ f = fun z ↦ conj z ^ a * z ^ b} := by
  let c : ℕ → ℝ := fun j ↦
    (m ! : ℝ) * (n ! : ℝ) * (ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) /
      ((j ! : ℝ) * ((m - j)! : ℝ) * ((n - j)! : ℝ))
  have hpoint : (fun z : ℂ ↦ zernikePoly γ m n z -
        (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) *
          (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) : ℝ) : ℂ) *
          conj z ^ m * z ^ n) =
      ∑ j ∈ range (min m n + 1), ∑ k ∈ range j,
        ((((-1 : ℝ) ^ (j + k) * c j * (j.choose k : ℝ)) : ℝ) : ℂ) •
          (fun z : ℂ ↦ conj z ^ (m - j + k) * z ^ (n - j + k)) := by
    ext z
    rw [Finset.sum_apply]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [zernikePoly_def, ← sum_zernike_top_coeff γ m n, mul_sum, ofReal_sum, sum_mul, sum_mul,
      ← sum_sub_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_min : j ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hjm : j ≤ m := hj_min.trans (Nat.min_le_left m n)
    have hjn : j ≤ n := hj_min.trans (Nat.min_le_right m n)
    have h1mz : (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) =
        ∑ k ∈ range (j + 1), (j.choose k : ℂ) * (-1 : ℂ) ^ k * conj z ^ k * z ^ k := by
      have hz2 : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 + (-(conj z * z)) := by
        rw [ofReal_sub, ofReal_one, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
      rw [ofReal_pow, hz2, add_comm, add_pow]
      refine sum_congr rfl fun k _ ↦ by
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, mul_pow]; ring
    have hc_eq : (m ! : ℂ) * (n ! : ℂ) *
        ((-1 : ℂ) ^ j * (((ascPochhammer ℝ (m + n - j)).eval
            (γ + 1 + (j : ℝ)) : ℝ) : ℂ) /
          ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ))) =
        (-1 : ℂ) ^ j * ((c j : ℝ) : ℂ) := by dsimp only [c]; push_cast; ring
    have hterm_k : ∀ k ∈ range (j + 1),
        (-1 : ℂ) ^ j * ((c j : ℝ) : ℂ) *
          ((j.choose k : ℂ) * (-1 : ℂ) ^ k * conj z ^ k * z ^ k) *
          conj z ^ (m - j) * z ^ (n - j) =
        ((((-1 : ℝ) ^ (j + k) * c j * (j.choose k : ℝ)) : ℝ) : ℂ) *
          (conj z ^ (m - j + k) * z ^ (n - j + k)) := fun k _ ↦ by
      push_cast; rw [pow_add (-1 : ℂ) j k, pow_add (conj z) (m - j) k, pow_add z (n - j) k]; ring
    calc _ = (-1 : ℂ) ^ j * ((c j : ℝ) : ℂ) * (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) *
            conj z ^ (m - j) * z ^ (n - j) - ((c j : ℝ) : ℂ) * conj z ^ m * z ^ n := by
          rw [← hc_eq]; ring
      _ = (∑ k ∈ range (j + 1),
            ((((-1 : ℝ) ^ (j + k) * c j * (j.choose k : ℝ)) : ℝ) : ℂ) *
              (conj z ^ (m - j + k) * z ^ (n - j + k))) -
          ((c j : ℝ) : ℂ) * conj z ^ m * z ^ n := by
          rw [h1mz, mul_sum, sum_mul, sum_mul, sum_congr rfl hterm_k]
      _ = _ := by
          rw [sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
            Nat.sub_add_cancel hjm, Nat.sub_add_cancel hjn, ← two_mul, pow_mul]
          norm_num; ring
  rw [hpoint]
  refine sum_mem fun j hj ↦ sum_mem fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hj_min : j ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hkj : k < j := mem_range.mp hk
  exact ⟨m - j + k, n - j + k, by omega, rfl⟩

/-- Every `Complex.zernikePoly γ m n` belongs to the `ℂ`-linear span of mixed monomials
$\bar{z}^a z^b$ of total degree `a + b ≤ m + n`. -/
theorem zernikePoly_mem_span_conj_pow_mul_pow (γ : ℝ) (m n : ℕ) :
    zernikePoly γ m n ∈ Submodule.span ℂ
      {f : ℂ → ℂ | ∃ a b : ℕ, a + b ≤ m + n ∧ f = fun z ↦ conj z ^ a * z ^ b} := by
  let S_le : Set (ℂ → ℂ) :=
    {f : ℂ → ℂ | ∃ a b : ℕ, a + b ≤ m + n ∧ f = fun z ↦ conj z ^ a * z ^ b}
  have hdiff : (fun z : ℂ ↦ zernikePoly γ m n z -
      (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) *
        (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) : ℝ) : ℂ) *
        conj z ^ m * z ^ n) ∈ Submodule.span ℂ S_le :=
    Submodule.span_mono
      (fun _ hx ↦ by obtain ⟨a, b, hab, hf⟩ := hx; exact ⟨a, b, hab.le, hf⟩)
      (zernikePoly_sub_leading_mem_span γ m n)
  have hlead : ((((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) *
        (ascPochhammer ℝ m).eval (γ + (n : ℝ) + 1) : ℝ) : ℂ) •
      (fun z : ℂ ↦ conj z ^ m * z ^ n)) ∈ Submodule.span ℂ S_le :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, n, le_rfl, rfl⟩)
  convert (Submodule.span ℂ S_le).add_mem hdiff hlead using 1
  ext z; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Every mixed monomial `z ↦ conj z ^ a * z ^ b` belongs to the `ℂ`-linear span of
`{zernikePoly γ m n | m + n ≤ a + b}` whenever `-1 < γ`. -/
theorem conj_pow_mul_pow_mem_span_zernikePoly {γ : ℝ} (hγ : -1 < γ) (a b : ℕ) :
    (fun z : ℂ ↦ conj z ^ a * z ^ b) ∈ Submodule.span ℂ
      {f : ℂ → ℂ | ∃ m n : ℕ, m + n ≤ a + b ∧ f = zernikePoly γ m n} := by
  have hind : ∀ d : ℕ, ∀ p q : ℕ, p + q = d → (fun z : ℂ ↦ conj z ^ p * z ^ q) ∈
      Submodule.span ℂ
        {f : ℂ → ℂ | ∃ m n : ℕ, m + n ≤ d ∧ f = zernikePoly γ m n} := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro p q hpq
      let Z_d : Set (ℂ → ℂ) :=
        {f : ℂ → ℂ | ∃ m n : ℕ, m + n ≤ d ∧ f = zernikePoly γ m n}
      have hM_sub : Submodule.span ℂ
          {f : ℂ → ℂ | ∃ u v : ℕ, u + v < p + q ∧ f = fun z ↦ conj z ^ u * z ^ v} ≤
          Submodule.span ℂ Z_d := by
        rw [Submodule.span_le]
        rintro f ⟨u, v, huv, rfl⟩
        have huv_d : u + v < d := hpq ▸ huv
        exact Submodule.span_mono
          (fun _ hx ↦ by
            obtain ⟨m, n, hmn, hf⟩ := hx; exact ⟨m, n, hmn.trans huv_d.le, hf⟩)
          (ih (u + v) huv_d u v rfl)
      have hdiff_mem := hM_sub (zernikePoly_sub_leading_mem_span γ p q)
      have hz_mem : zernikePoly γ p q ∈ Submodule.span ℂ Z_d :=
        Submodule.subset_span ⟨p, q, hpq.le, rfl⟩
      set κ : ℂ := (((ascPochhammer ℝ q).eval (γ + (p : ℝ) + 1) *
        (ascPochhammer ℝ p).eval (γ + (q : ℝ) + 1) : ℝ) : ℂ)
      have hκ_ne : κ ≠ 0 := ofReal_ne_zero.mpr (mul_pos
        (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) p]))
        (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) q]))).ne'
      have hmul_mem : (κ • (fun z : ℂ ↦ conj z ^ p * z ^ q)) ∈ Submodule.span ℂ Z_d := by
        convert (Submodule.span ℂ Z_d).sub_mem hz_mem hdiff_mem using 1
        ext z; dsimp only [κ, Pi.sub_apply, Pi.smul_apply]; rw [smul_eq_mul]; ring
      have hinv := (Submodule.span ℂ Z_d).smul_mem κ⁻¹ hmul_mem
      rwa [smul_smul, inv_mul_cancel₀ hκ_ne, one_smul] at hinv
  exact hind (a + b) a b rfl

/-- **Exact degree filtration of Zernike polynomials**: for `-1 < γ` and every `d : ℕ`, the
generalized Zernike polynomials `{zernikePoly γ m n | m + n ≤ d}` span the same `ℂ`-subspace
of `ℂ → ℂ` as the mixed monomials `{z ↦ conj z ^ a * z ^ b | a + b ≤ d}`. -/
theorem span_zernikePoly_le_eq_span_conj_pow_mul_pow {γ : ℝ} (hγ : -1 < γ) (d : ℕ) :
    Submodule.span ℂ {f : ℂ → ℂ | ∃ m n : ℕ, m + n ≤ d ∧ f = zernikePoly γ m n} =
      Submodule.span ℂ
        {f : ℂ → ℂ | ∃ a b : ℕ, a + b ≤ d ∧ f = fun z ↦ conj z ^ a * z ^ b} := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨m, n, hmn, rfl⟩
    exact Submodule.span_mono
      (fun _ hx ↦ by obtain ⟨a, b, hab, hf⟩ := hx; exact ⟨a, b, hab.trans hmn, hf⟩)
      (zernikePoly_mem_span_conj_pow_mul_pow γ m n)
  · rintro _ ⟨a, b, hab, rfl⟩
    exact Submodule.span_mono
      (fun _ hx ↦ by obtain ⟨m, n, hmn, hf⟩ := hx; exact ⟨m, n, hmn.trans hab, hf⟩)
      (conj_pow_mul_pow_mem_span_zernikePoly hγ a b)

/-- Over all bidegrees `(m, n) : ℕ × ℕ`, `{zernikePoly γ m n}` spans the full space of mixed
polynomials `span ℂ {z ↦ conj z ^ a * z ^ b}` whenever `-1 < γ`. -/
theorem span_range_zernikePoly_eq_span_conj_pow_mul_pow {γ : ℝ} (hγ : -1 < γ) :
    Submodule.span ℂ (Set.range fun p : ℕ × ℕ ↦ zernikePoly γ p.1 p.2) =
      Submodule.span ℂ
        (Set.range fun p : ℕ × ℕ ↦ fun z : ℂ ↦ conj z ^ p.1 * z ^ p.2) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨⟨m, n⟩, rfl⟩
    exact Submodule.span_mono
      (fun _ hx ↦ by obtain ⟨a, b, _, hf⟩ := hx; exact ⟨(a, b), hf.symm⟩)
      (zernikePoly_mem_span_conj_pow_mul_pow γ m n)
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact Submodule.span_mono
      (fun _ hx ↦ by obtain ⟨m, n, _, hf⟩ := hx; exact ⟨(m, n), hf.symm⟩)
      (conj_pow_mul_pow_mem_span_zernikePoly hγ a b)

end DegreeFiltration

/-! ### 5. Orthonormal Zernike Family, Stone–Weierstrass Completeness, and `HilbertBasis` -/

section HilbertBasis

/-- The $L^2(\mathbb{D}, (1 - |z|^2)^\gamma\,\mathrm{d}x\,\mathrm{d}y)$-orthonormalized Zernike
polynomial $e_{m,n}^\gamma(z) = \|\mathcal{Z}_{m,n}^\gamma\|_{L^2(\mu_\gamma)}^{-1}
\mathcal{Z}_{m,n}^\gamma(z)$ indexed by `p = (m, n) : ℕ × ℕ`. -/
@[expose] def orthonormalZernike (γ : ℝ) (p : ℕ × ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt (zernikeNormSq γ p.1 p.2))⁻¹ : ℂ) * zernikePoly γ p.1 p.2 z

/-- Definitional expansion of `Complex.orthonormalZernike`. -/
theorem orthonormalZernike_def (γ : ℝ) (p : ℕ × ℕ) (z : ℂ) :
    orthonormalZernike γ p z =
      ((Real.sqrt (zernikeNormSq γ p.1 p.2))⁻¹ : ℂ) * zernikePoly γ p.1 p.2 z :=
  rfl

/-- `Complex.orthonormalZernike γ p` is continuous on `ℂ`. -/
theorem continuous_orthonormalZernike (γ : ℝ) (p : ℕ × ℕ) :
    Continuous (orthonormalZernike γ p) := by
  rw [funext (orthonormalZernike_def γ p)]
  exact continuous_const.mul (continuous_zernikePoly γ p.1 p.2)

/-- `Complex.orthonormalZernike γ p` belongs to `L²(zernikeDiskMeasure γ)` for `-1 < γ`. -/
theorem memLp_orthonormalZernike {γ : ℝ} (hγ : -1 < γ) (p : ℕ × ℕ) :
    MemLp (orthonormalZernike γ p) 2 (zernikeDiskMeasure γ) :=
  memLp_zernikeDiskMeasure_of_continuousOn_closedBall hγ
    (continuous_orthonormalZernike γ p).continuousOn 2

/-- Integral orthonormality of `Complex.orthonormalZernike γ` against
`Complex.zernikeDiskMeasure γ` for `-1 < γ`. -/
theorem integral_orthonormalZernike_mul_conj {γ : ℝ} (hγ : -1 < γ) (p q : ℕ × ℕ) :
    ∫ z, orthonormalZernike γ p z * conj (orthonormalZernike γ q z) ∂zernikeDiskMeasure γ =
      if p = q then 1 else 0 := by
  have hrew : (fun z : ℂ ↦ orthonormalZernike γ p z * conj (orthonormalZernike γ q z)) =
      fun z : ℂ ↦
        (((Real.sqrt (zernikeNormSq γ p.1 p.2))⁻¹ *
          (Real.sqrt (zernikeNormSq γ q.1 q.2))⁻¹ : ℝ) : ℂ) *
          (zernikePoly γ p.1 p.2 z * conj (zernikePoly γ q.1 q.2 z)) := by
    ext z
    rw [orthonormalZernike_def, orthonormalZernike_def, map_mul, map_inv₀, conj_ofReal,
      ofReal_mul, ofReal_inv, ofReal_inv]
    ring
  rw [hrew, integral_const_mul, integral_zernikePoly_mul_conj hγ p.1 p.2 q.1 q.2]
  split_ifs with hpq_ext hpq hpq
  · subst hpq
    have hpos : 0 < zernikeNormSq γ p.1 p.2 := zernikeNormSq_pos hγ p.1 p.2
    have hsqrt_ne : Real.sqrt (zernikeNormSq γ p.1 p.2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [← ofReal_mul]
    have hcancel : (Real.sqrt (zernikeNormSq γ p.1 p.2))⁻¹ *
        (Real.sqrt (zernikeNormSq γ p.1 p.2))⁻¹ * zernikeNormSq γ p.1 p.2 = 1 := by
      nth_rw 3 [← Real.mul_self_sqrt hpos.le]; field_simp [hsqrt_ne]
    rw [hcancel, ofReal_one]
  · exact absurd (Prod.ext hpq_ext.1 hpq_ext.2) hpq
  · exact absurd ⟨congrArg Prod.fst hpq, congrArg Prod.snd hpq⟩ hpq_ext
  · simp

/-- The `p`-th orthonormal Zernike function packaged in
`MeasureTheory.Lp ℂ 2 (zernikeDiskMeasure γ)` for `-1 < γ`. -/
@[expose] def orthonormalZernikeLp {γ : ℝ} (hγ : -1 < γ) (p : ℕ × ℕ) :
    MeasureTheory.Lp ℂ 2 (zernikeDiskMeasure γ) :=
  (memLp_orthonormalZernike hγ p).toLp (orthonormalZernike γ p)

/-- Definitional expansion of `Complex.orthonormalZernikeLp`. -/
theorem orthonormalZernikeLp_def {γ : ℝ} (hγ : -1 < γ) (p : ℕ × ℕ) :
    orthonormalZernikeLp hγ p =
      (memLp_orthonormalZernike hγ p).toLp (orthonormalZernike γ p) :=
  rfl

/-- Almost-everywhere representative of `Complex.orthonormalZernikeLp hγ p`. -/
theorem coeFn_orthonormalZernikeLp {γ : ℝ} (hγ : -1 < γ) (p : ℕ × ℕ) :
    ⇑(orthonormalZernikeLp hγ p) =ᵐ[zernikeDiskMeasure γ] orthonormalZernike γ p :=
  (memLp_orthonormalZernike hγ p).coeFn_toLp

/-- `Complex.orthonormalZernikeLp hγ` is an orthonormal family in
`MeasureTheory.Lp ℂ 2 (zernikeDiskMeasure γ)`. -/
theorem orthonormal_orthonormalZernikeLp {γ : ℝ} (hγ : -1 < γ) :
    Orthonormal ℂ (orthonormalZernikeLp hγ) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [MeasureTheory.L2.inner_def]
  have hcongr : ∫ z, inner ℂ (orthonormalZernikeLp hγ p z) (orthonormalZernikeLp hγ q z)
        ∂zernikeDiskMeasure γ =
      ∫ z, orthonormalZernike γ q z *
        conj (orthonormalZernike γ p z) ∂zernikeDiskMeasure γ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_orthonormalZernikeLp hγ p, coeFn_orthonormalZernikeLp hγ q] with z hp hq
    rw [hp, hq, RCLike.inner_apply]
  rw [hcongr, integral_orthonormalZernike_mul_conj hγ q p]
  split_ifs with hqp hpq hpq
  · rfl
  · exact absurd hqp.symm hpq
  · exact absurd hpq.symm hqp
  · rfl

private def closedDiskMonomial (a b : ℕ) : C(closedBall (0 : ℂ) 1, ℂ) where
  toFun w := conj (w : ℂ) ^ a * (w : ℂ) ^ b
  continuous_toFun :=
    ((continuous_conj.comp continuous_subtypeVal).pow a).mul (continuous_subtypeVal.pow b)

private lemma dense_span_closedDiskMonomial :
    Dense ((Submodule.span ℂ
      {F : C(closedBall (0 : ℂ) 1, ℂ) | ∃ a b : ℕ, F = closedDiskMonomial a b} :
        Submodule ℂ C(closedBall (0 : ℂ) 1, ℂ)) : Set C(closedBall (0 : ℂ) 1, ℂ)) := by
  set K : Set ℂ := closedBall (0 : ℂ) 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let M := Submodule.span ℂ {F : C(K, ℂ) | ∃ a b : ℕ, F = closedDiskMonomial a b}
  have hmul_gen : ∀ a b a' b' : ℕ,
      closedDiskMonomial a b * closedDiskMonomial a' b' = closedDiskMonomial (a + a') (b + b') :=
    fun a b a' b' ↦ by ext w; simp [closedDiskMonomial, pow_add]; ring
  have hmul_mem : ∀ f ∈ M, ∀ g ∈ M, f * g ∈ M := fun f hf ↦ by
    refine Submodule.span_induction ?_ (fun _ _ ↦ by simp)
      (fun x y _ _ hx hy g hg ↦ by rw [add_mul]; exact M.add_mem (hx g hg) (hy g hg))
      (fun c x _ hx g hg ↦ by rw [smul_mul_assoc]; exact M.smul_mem c (hx g hg)) hf
    rintro _ ⟨a, b, rfl⟩ g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [mul_add]; exact M.add_mem hx hy)
      (fun c x _ hx ↦ by rw [mul_smul_comm]; exact M.smul_mem c hx) hg
    rintro _ ⟨a', b', rfl⟩; rw [hmul_gen]; exact Submodule.subset_span ⟨a + a', b + b', rfl⟩
  have hstar_le : ((polynomialFunctions K).starClosure : Set C(K, ℂ)) ⊆
      (M : Set C(K, ℂ)) := by
    intro f hf; rw [polynomialFunctions.starClosure_eq_adjoin_X] at hf
    induction hf using Algebra.adjoin_induction with
    | mem g hg =>
      push _ ∈ _ at hg; rw [star_eq_iff_star_eq, eq_comm (b := g)] at hg
      obtain (rfl | rfl) := hg
      · rw [show toContinuousMapOnAlgHom K Polynomial.X = closedDiskMonomial 0 1 by
          ext w; simp [closedDiskMonomial]]
        exact Submodule.subset_span ⟨0, 1, rfl⟩
      · rw [show star (toContinuousMapOnAlgHom K Polynomial.X) = closedDiskMonomial 1 0 by
          ext w; simp [closedDiskMonomial]]
        exact Submodule.subset_span ⟨1, 0, rfl⟩
    | algebraMap r =>
      rw [show algebraMap ℂ C(K, ℂ) r = r • closedDiskMonomial 0 0 by
        ext w; simp [Algebra.algebraMap_eq_smul_one, closedDiskMonomial]]
      exact M.smul_mem r (Submodule.subset_span ⟨0, 0, rfl⟩)
    | add _ _ _ _ hx hy => exact M.add_mem hx hy
    | mul _ _ _ _ hx hy => exact hmul_mem _ hx _ hy
  intro f
  have hf_top : f ∈ (polynomialFunctions K).starClosure.topologicalClosure := by
    rw [polynomialFunctions.starClosure_topologicalClosure K]; trivial
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at hf_top
  exact closure_mono hstar_le hf_top

private lemma integral_bcf_mul_eq_zero_of_monomial {γ : ℝ} (hγ : -1 < γ)
    {G : ℂ → ℂ} (hG_mem : MemLp G 2 (zernikeDiskMeasure γ))
    (hmon_zero : ∀ a b : ℕ, ∫ z, (conj z ^ a * z ^ b) * G z ∂zernikeDiskMeasure γ = 0)
    (ψ : BoundedContinuousFunction ℂ ℂ) :
    ∫ z, G z * conj (ψ z) ∂zernikeDiskMeasure γ = 0 := by
  classical
  have : Fact (-1 < γ) := ⟨hγ⟩
  set μ : Measure ℂ := zernikeDiskMeasure γ
  set K : Set ℂ := closedBall (0 : ℂ) 1
  have hG_norm_int : Integrable (fun z ↦ ‖G z‖) μ := (hG_mem.integrable one_le_two).norm
  let extZero : C(K, ℂ) → ℂ → ℂ := fun F z ↦ if hz : z ∈ K then F ⟨z, hz⟩ else 0
  have hext_memLp : ∀ F : C(K, ℂ), MemLp (extZero F) 2 μ := fun F ↦ by
    have hcontOn : ContinuousOn (extZero F) (ball (0 : ℂ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (ball (0 : ℂ) 1).domRestrict (extZero F) =
          F ∘ Set.inclusion ball_subset_closedBall := by
        ext ⟨z, hz⟩; simp [extZero, show z ∈ K from ball_subset_closedBall hz]
      rw [heq]; exact F.continuous.comp (continuous_inclusion ball_subset_closedBall)
    refine MemLp.of_bound (aestronglyMeasurable_zernikeDiskMeasure_of_continuousOn hcontOn)
      ‖F‖ (Eventually.of_forall fun z ↦ ?_)
    dsimp only [extZero]; split_ifs with hz
    · exact F.norm_coe_le_norm ⟨z, hz⟩
    · simp [norm_nonneg]
  have hext_int : ∀ F : C(K, ℂ), Integrable (fun z ↦ extZero F z * G z) μ := fun F ↦
    (hext_memLp F).integrable_mul hG_mem
  let T : C(K, ℂ) → ℂ := fun F ↦ ∫ z, extZero F z * G z ∂μ
  have hT_cont : Continuous T := by
    refine Metric.continuous_iff.mpr fun F ε hε ↦ ⟨ε / (∫ z, ‖G z‖ ∂μ + 1),
      div_pos hε (add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos),
      fun H hHF ↦ ?_⟩
    have hdiff_eq : T H - T F = ∫ z, extZero (H - F) z * G z ∂μ := by
      dsimp only [T]; rw [← integral_sub (hext_int H) (hext_int F)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [extZero]; split_ifs <;> simp [sub_mul]
    rw [dist_eq_norm, hdiff_eq]
    have hpt : ∀ z : ℂ,
        ‖extZero (H - F) z * G z‖ ≤ ‖H - F‖ * ‖G z‖ := fun z ↦ by
      rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp only [extZero]; split_ifs with hz
      · exact (H - F).norm_coe_le_norm ⟨z, hz⟩
      · simp [norm_nonneg]
    have hle1 : ‖∫ z, extZero (H - F) z * G z ∂μ‖ ≤
        ‖H - F‖ * ∫ z, ‖G z‖ ∂μ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hG_norm_int.const_mul _) (Eventually.of_forall hpt)).trans_eq ?_
      exact integral_const_mul _ _
    have hInt_nn : 0 ≤ ∫ z, ‖G z‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    have hden_pos : 0 < ∫ z, ‖G z‖ ∂μ + 1 := by linarith
    rw [dist_eq_norm] at hHF
    calc ‖∫ z, extZero (H - F) z * G z ∂μ‖
        ≤ ‖H - F‖ * (∫ z, ‖G z‖ ∂μ + 1) :=
          hle1.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
      _ < (ε / (∫ z, ‖G z‖ ∂μ + 1)) * (∫ z, ‖G z‖ ∂μ + 1) :=
          mul_lt_mul_of_pos_right hHF hden_pos
      _ = ε := div_mul_cancel₀ ε hden_pos.ne'
  have hT_span : ∀ F ∈ Submodule.span ℂ
      {F : C(K, ℂ) | ∃ a b : ℕ, F = closedDiskMonomial a b}, T F = 0 := fun F hF ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨a, b, rfl⟩; dsimp only [T]; rw [← hmon_zero a b]
      refine integral_congr_ae ((ae_mem_ball_zernikeDiskMeasure γ).mono fun z hz ↦ ?_)
      simp [extZero, show z ∈ K from ball_subset_closedBall hz, closedDiskMonomial]
    · dsimp only [T]
      rw [show (fun z ↦ extZero 0 z * G z) = fun _ ↦ 0 by
        ext z; dsimp only [extZero]; split_ifs <;> simp, integral_zero]
    · intro x y _ _ hx hy; dsimp only [T] at hx hy ⊢
      rw [show (fun z ↦ extZero (x + y) z * G z) =
        fun z ↦ extZero x z * G z + extZero y z * G z
        by ext z; dsimp only [extZero]; split_ifs <;> simp [add_mul],
        integral_add (hext_int x) (hext_int y), hx, hy, add_zero]
    · intro c x _ hx; dsimp only [T] at hx ⊢
      rw [show (fun z ↦ extZero (c • x) z * G z) = fun z ↦ c * (extZero x z * G z)
        by ext z; dsimp only [extZero]; split_ifs <;> simp [mul_assoc],
        integral_const_mul, hx, mul_zero]
  have hT_all : ∀ F : C(K, ℂ), T F = 0 := fun F ↦
    (isClosed_eq hT_cont continuous_const).closure_subset_iff.mpr hT_span
      (dense_span_closedDiskMonomial F)
  rw [← hT_all ((star ψ).toContinuousMap.restrict K)]; dsimp only [T]
  refine integral_congr_ae ((ae_mem_ball_zernikeDiskMeasure γ).mono fun z hz_ball ↦ ?_)
  simp [extZero, show z ∈ K from ball_subset_closedBall hz_ball, RCLike.star_def, mul_comm]

/-- **Completeness of the orthonormal Zernike family**: for `-1 < γ`, the orthogonal complement of
the `ℂ`-linear span of `Complex.orthonormalZernikeLp hγ` in
`MeasureTheory.Lp ℂ 2 (zernikeDiskMeasure γ)` is trivial. -/
theorem orthogonal_span_range_orthonormalZernikeLp_eq_bot {γ : ℝ} (hγ : -1 < γ) :
    (Submodule.span ℂ (Set.range (orthonormalZernikeLp hγ)))ᗮ = ⊥ := by
  have : Fact (-1 < γ) := ⟨hγ⟩
  set μ : Measure ℂ := zernikeDiskMeasure γ
  rw [Submodule.eq_bot_iff]; intro G hG
  have hG_mem : MemLp (⇑G) 2 μ := Lp.memLp G
  have hzern_zero : ∀ m n : ℕ, ∫ z, zernikePoly γ m n z * G z ∂μ = 0 := fun m n ↦ by
    have h0 := (Submodule.mem_orthogonal _ _).mp hG _ (Submodule.subset_span ⟨(n, m), rfl⟩)
    rw [MeasureTheory.L2.inner_def] at h0
    have h1 : (((Real.sqrt (zernikeNormSq γ n m))⁻¹ : ℝ) : ℂ) *
        ∫ z, zernikePoly γ m n z * G z ∂μ = 0 := by
      rw [← integral_const_mul, ← h0]; refine integral_congr_ae ?_
      filter_upwards [coeFn_orthonormalZernikeLp hγ (n, m)] with z hz
      rw [hz, RCLike.inner_apply, orthonormalZernike_def, map_mul, map_inv₀, conj_ofReal,
        conj_zernikePoly, ofReal_inv]; ring
    exact (mul_eq_zero.mp h1).resolve_left
      (ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (zernikeNormSq_pos hγ n m)).ne'))
  have hpoly_int :
      ∀ f ∈ Submodule.span ℂ (Set.range fun p : ℕ × ℕ ↦ zernikePoly γ p.1 p.2),
        Integrable (fun z ↦ f z * G z) μ ∧ ∫ z, f z * G z ∂μ = 0 := fun f hf ↦ by
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hf
    · rintro _ ⟨⟨m, n⟩, rfl⟩
      exact ⟨(memLp_zernikePoly hγ m n).integrable_mul hG_mem, hzern_zero m n⟩
    · intro x y _ _ ⟨hx_int, hx0⟩ ⟨hy_int, hy0⟩
      rw [show (fun z ↦ (x + y) z * G z) =
        fun z ↦ x z * G z + y z * G z by ext z; simp [add_mul]]
      exact ⟨hx_int.add hy_int, by rw [integral_add hx_int hy_int, hx0, hy0, add_zero]⟩
    · intro c x _ ⟨hx_int, hx0⟩
      rw [show (fun z ↦ (c • x) z * G z) = fun z ↦ c * (x z * G z) by ext z; simp [mul_assoc]]
      exact ⟨hx_int.const_mul c, by rw [integral_const_mul, hx0, mul_zero]⟩
  have hmon_zero : ∀ a b : ℕ, ∫ z, (conj z ^ a * z ^ b) * G z ∂μ = 0 := fun a b ↦
    (hpoly_int _ (by rw [span_range_zernikePoly_eq_span_conj_pow_mul_pow hγ]
                     exact Submodule.subset_span ⟨(a, b), rfl⟩)).2
  have hbcf_zero : ∀ ψ : BoundedContinuousFunction ℂ ℂ,
      inner ℂ (BoundedContinuousFunction.toLp 2 μ ℂ ψ) G = 0 := fun ψ ↦ by
    rw [MeasureTheory.L2.inner_def,
      ← integral_bcf_mul_eq_zero_of_monomial hγ hG_mem hmon_zero ψ]
    refine integral_congr_ae ?_
    filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) 2 μ ℂ ψ] with z hz_lp
    rw [hz_lp, RCLike.inner_apply]
  have hGG : inner ℂ G G = 0 :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).closure_subset_iff.mpr
      (by rintro _ ⟨ψ, rfl⟩; exact hbcf_zero ψ)
      ((BoundedContinuousFunction.toLp_denseRange ℂ μ ℂ (p := 2) (by simp)) G)
  exact inner_self_eq_zero.mp hGG

/-- **Complete orthonormal `HilbertBasis` of generalized Zernike polynomials** in
`MeasureTheory.Lp ℂ 2 (zernikeDiskMeasure γ)` for `-1 < γ`, indexed by `(m, n) : ℕ × ℕ`. -/
@[expose] noncomputable def zernikeHilbertBasis {γ : ℝ} (hγ : -1 < γ) :
    HilbertBasis (ℕ × ℕ) ℂ (MeasureTheory.Lp ℂ 2 (zernikeDiskMeasure γ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_orthonormalZernikeLp hγ)
    (orthogonal_span_range_orthonormalZernikeLp_eq_bot hγ)

/-- Definitional expansion of `Complex.zernikeHilbertBasis`. -/
theorem zernikeHilbertBasis_def {γ : ℝ} (hγ : -1 < γ) :
    zernikeHilbertBasis hγ = HilbertBasis.mkOfOrthogonalEqBot
      (orthonormal_orthonormalZernikeLp hγ)
      (orthogonal_span_range_orthonormalZernikeLp_eq_bot hγ) := rfl

@[simp, grind =]
theorem coe_zernikeHilbertBasis {γ : ℝ} (hγ : -1 < γ) :
    ⇑(zernikeHilbertBasis hγ) = orthonormalZernikeLp hγ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Almost-everywhere pointwise representation of `Complex.zernikeHilbertBasis hγ p` as
`Complex.orthonormalZernike γ p`. -/
theorem coeFn_zernikeHilbertBasis {γ : ℝ} (hγ : -1 < γ) (p : ℕ × ℕ) :
    ⇑(zernikeHilbertBasis hγ p) =ᵐ[zernikeDiskMeasure γ] orthonormalZernike γ p := by
  rw [coe_zernikeHilbertBasis]; exact coeFn_orthonormalZernikeLp hγ p

/-- **Parseval's identity for the Zernike Hilbert basis**: for `-1 < γ` and every
`f : MeasureTheory.Lp ℂ 2 (zernikeDiskMeasure γ)`,
`∑_{p : ℕ × ℕ} ‖⟪zernikeHilbertBasis hγ p, f⟫_ℂ‖ ^ 2 = ‖f‖ ^ 2`. -/
theorem hasSum_norm_inner_zernikeHilbertBasis_sq {γ : ℝ} (hγ : -1 < γ)
    (f : MeasureTheory.Lp ℂ 2 (zernikeDiskMeasure γ)) :
    HasSum (fun p : ℕ × ℕ ↦ ‖⟪zernikeHilbertBasis hγ p, f⟫_ℂ‖ ^ 2)
      (‖f‖ ^ 2) := by
  have h := Complex.reCLM.hasSum ((zernikeHilbertBasis hγ).hasSum_inner_mul_inner f f)
  have hlim : Complex.reCLM ⟪f, f⟫_ℂ = ‖f‖ ^ 2 := by
    rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hlim] at h; refine h.congr_fun fun p ↦ ?_
  rw [Complex.reCLM_apply, ← inner_conj_symm f (zernikeHilbertBasis hγ p),
    mul_comm (conj _), Complex.mul_conj, ofReal_re, Complex.normSq_eq_norm_sq]

/-- **$L^2(\mu_\gamma)$ uniqueness / completeness criterion for Zernike polynomials**: if
`f ∈ L²(zernikeDiskMeasure γ)` (`-1 < γ`) satisfies
`∫ z, f z * conj (zernikePoly γ m n z) ∂zernikeDiskMeasure γ = 0` for all `m, n : ℕ`, then
`f = 0` almost everywhere with respect to `zernikeDiskMeasure γ`. -/
theorem ae_eq_zero_of_forall_integral_zernikePoly_mul_conj_eq_zero {γ : ℝ} (hγ : -1 < γ)
    {f : ℂ → ℂ} (hf : MemLp f 2 (zernikeDiskMeasure γ))
    (hzero : ∀ m n : ℕ, ∫ z, f z * conj (zernikePoly γ m n z) ∂zernikeDiskMeasure γ = 0) :
    f =ᵐ[zernikeDiskMeasure γ] 0 := by
  let b := zernikeHilbertBasis hγ
  let F : Lp ℂ 2 (zernikeDiskMeasure γ) := hf.toLp f
  have hrepr : b.repr F = 0 := by
    ext p
    rw [b.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply, MeasureTheory.L2.inner_def]
    have hcongr : ∫ z, inner ℂ (b p z) (F z) ∂zernikeDiskMeasure γ =
        (((Real.sqrt (zernikeNormSq γ p.1 p.2))⁻¹ : ℝ) : ℂ) *
          ∫ z, f z * conj (zernikePoly γ p.1 p.2 z) ∂zernikeDiskMeasure γ := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [coeFn_zernikeHilbertBasis hγ p, hf.coeFn_toLp] with z hbp hF
      rw [hbp, hF, RCLike.inner_apply, orthonormalZernike_def, map_mul, map_inv₀, conj_ofReal,
        ofReal_inv]; ring
    rw [hcongr, hzero p.1 p.2, mul_zero]
  have hF0 : F = 0 := b.repr.injective (hrepr.trans (map_zero b.repr).symm)
  exact hf.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hF0)
end HilbertBasis

/-! ### 6. Unweighted (`γ = 0`) Specialization, Index Bijection, and Euclidean Bridge -/
section UnweightedAndEuclideanBridge
/-- Canonical admissibility predicate for 2D Zernike indices `(n, m) : ℕ × ℤ`. -/
@[expose] def zernikeValidIndex (n : ℕ) (m : ℤ) : Prop :=
  m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0
/-- Definitional expansion of `Complex.zernikeValidIndex`. -/
theorem zernikeValidIndex_def (n : ℕ) (m : ℤ) :
    zernikeValidIndex n m = (m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0) := rfl
/-- Characterization of `Complex.zernikeValidIndex`. -/
@[simp, grind =] theorem zernikeValidIndex_iff (n : ℕ) (m : ℤ) :
    zernikeValidIndex n m ↔ m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0 := Iff.rfl
/-- Canonical structure of admissible Zernike indices `(deg, order) : ℕ × ℤ`. -/
@[ext] structure ZernikeValidIndex : Type where
  /-- Total radial degree `n : ℕ`. -/ deg : ℕ
  /-- Azimuthal order `m : ℤ`. -/ order : ℤ
  /-- Admissibility witness `|m| ≤ n` and `(n - |m|) % 2 = 0`. -/
  valid : zernikeValidIndex deg order
/-- Canonical bijection between `ZernikeValidIndex` and bidegrees `ℕ × ℕ`. -/
@[expose] def zernikeValidIndexEquiv : ZernikeValidIndex ≃ ℕ × ℕ where
  toFun idx :=
    if 0 ≤ idx.order then
      ((idx.deg - idx.order.natAbs) / 2, (idx.deg + idx.order.natAbs) / 2)
    else ((idx.deg + idx.order.natAbs) / 2, (idx.deg - idx.order.natAbs) / 2)
  invFun pq := ⟨pq.1 + pq.2, (pq.2 : ℤ) - (pq.1 : ℤ), by dsimp [zernikeValidIndex]; omega⟩
  left_inv idx := by rcases idx with ⟨n, m, h1, h2⟩; ext <;> dsimp <;> split_ifs <;> omega
  right_inv pq := by rcases pq with ⟨p, q⟩; dsimp; split_ifs <;> apply Prod.ext <;> omega
@[simp] theorem zernikeValidIndexEquiv_fst_add_snd (idx : ZernikeValidIndex) :
    (zernikeValidIndexEquiv idx).1 + (zernikeValidIndexEquiv idx).2 = idx.deg := by
  rcases idx with ⟨n, m, h1, h2⟩; dsimp [zernikeValidIndexEquiv]; split_ifs <;> omega
@[simp] theorem zernikeValidIndexEquiv_snd_sub_fst (idx : ZernikeValidIndex) :
    ((zernikeValidIndexEquiv idx).2 : ℤ) - ((zernikeValidIndexEquiv idx).1 : ℤ) =
      idx.order := by
  rcases idx with ⟨n, m, h1, h2⟩; dsimp [zernikeValidIndexEquiv]; split_ifs <;> omega
/-- Canonical `ℝ`-linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def euclideanSpaceEquiv : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[z.re, z.im]; invFun x := ⟨x 0, x 1⟩
  left_inv z := by apply Complex.ext <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
    simp [Real.norm_eq_abs, sq_abs, ← sq]
@[simp] theorem euclideanSpaceEquiv_apply (z : ℂ) :
    euclideanSpaceEquiv z = !₂[z.re, z.im] := rfl
@[simp] theorem euclideanSpaceEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanSpaceEquiv.symm x = ⟨x 0, x 1⟩ := rfl
/-- Canonical measure-preserving measurable equivalence `ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def euclideanSpaceMeasurableEquiv : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  Complex.measurableEquivPi.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
@[simp] theorem euclideanSpaceMeasurableEquiv_apply (z : ℂ) :
    euclideanSpaceMeasurableEquiv z = !₂[z.re, z.im] := by
  ext i; fin_cases i <;> simp [euclideanSpaceMeasurableEquiv]
@[simp] theorem euclideanSpaceMeasurableEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanSpaceMeasurableEquiv.symm x = ⟨x 0, x 1⟩ := by
  apply Complex.ext <;> simp [euclideanSpaceMeasurableEquiv, Complex.measurableEquivPi_symm_apply]
theorem volume_preserving_euclideanSpaceMeasurableEquiv :
    MeasurePreserving euclideanSpaceMeasurableEquiv MeasureTheory.volume MeasureTheory.volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).symm.comp
    Complex.volume_preserving_equiv_pi
theorem euclideanSpaceMeasurableEquiv_preimage_ball :
    euclideanSpaceMeasurableEquiv ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      Metric.ball (0 : ℂ) 1 := by
  ext z; simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
  rw [show euclideanSpaceMeasurableEquiv z = euclideanSpaceEquiv z by ext i; fin_cases i <;> simp,
    euclideanSpaceEquiv.norm_map]
theorem measurePreserving_euclideanSpaceMeasurableEquiv_ball :
    MeasurePreserving euclideanSpaceMeasurableEquiv
      (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) 1))
      (MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  have h := volume_preserving_euclideanSpaceMeasurableEquiv.restrict_preimage_emb
    euclideanSpaceMeasurableEquiv.measurableEmbedding
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  rwa [euclideanSpaceMeasurableEquiv_preimage_ball] at h
theorem map_euclideanSpaceMeasurableEquiv_zernikeDiskMeasure_zero :
    Measure.map euclideanSpaceMeasurableEquiv (zernikeDiskMeasure 0) =
      MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [zernikeDiskMeasure_zero]; exact measurePreserving_euclideanSpaceMeasurableEquiv_ball.map_eq
theorem zernikeDiskMeasure_zero_eq_closedBall :
    zernikeDiskMeasure 0 = MeasureTheory.volume.restrict (Metric.closedBall (0 : ℂ) 1) := by
  rw [zernikeDiskMeasure_zero]
  refine Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩)
  · rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
  · rw [Metric.closedBall_sdiff_ball,
      MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume (0 : ℂ) 1]
private lemma refl_mp_closedBall :
    MeasurePreserving (MeasurableEquiv.refl ℂ) (zernikeDiskMeasure 0)
      (MeasureTheory.volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
  ⟨measurable_id, by rw [show ⇑(MeasurableEquiv.refl ℂ) = id from rfl,
    Measure.map_id, zernikeDiskMeasure_zero_eq_closedBall]⟩
private lemma mp_symm_of_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β} (hmp : MeasurePreserving e μ ν) :
    MeasurePreserving e.symm ν μ :=
  ⟨e.symm.measurable, by
    rw [← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable]; simp⟩
private def lpEquivOfMP {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (hmp : MeasurePreserving e μ ν) :
    MeasureTheory.Lp ℂ 2 μ ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 ν :=
  let hsymm := mp_symm_of_equiv hmp
  let f : MeasureTheory.Lp ℂ 2 μ →ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 ν :=
    MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ (⇑e.symm) hsymm
  let g : MeasureTheory.Lp ℂ 2 ν →ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 μ :=
    MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ (⇑e) hmp
  { toFun := f, map_add' := f.map_add, map_smul' := f.map_smul, norm_map' := f.norm_map
    invFun := g
    left_inv x := by
      ext1; filter_upwards [MeasureTheory.Lp.coeFn_compMeasurePreserving (f x) hmp,
        hmp.quasiMeasurePreserving.ae_eq_comp
          (MeasureTheory.Lp.coeFn_compMeasurePreserving x hsymm)] with z h1 h2
      simpa [f, g, Function.comp] using h1.trans h2
    right_inv x := by
      ext1; filter_upwards [MeasureTheory.Lp.coeFn_compMeasurePreserving (g x) hsymm,
        hsymm.quasiMeasurePreserving.ae_eq_comp
          (MeasureTheory.Lp.coeFn_compMeasurePreserving x hmp)] with z h1 h2
      simpa [f, g, Function.comp] using h1.trans h2 }
/-- Canonical `ℂ`-linear isometric equivalence `Lp ℂ 2 (zernikeDiskMeasure 0) ≃ₗᵢ[ℂ]
Lp ℂ 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1))`. -/
def lpZeroEquivClosedBall :
    MeasureTheory.Lp ℂ 2 (zernikeDiskMeasure 0) ≃ₗᵢ[ℂ]
      MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
  lpEquivOfMP (MeasurableEquiv.refl ℂ) refl_mp_closedBall
theorem lpZeroEquivClosedBall_apply (x : MeasureTheory.Lp ℂ 2 (zernikeDiskMeasure 0)) :
    ⇑(lpZeroEquivClosedBall x) =ᵐ[MeasureTheory.volume.restrict (Metric.closedBall (0 : ℂ) 1)]
      ⇑x :=
  (MeasureTheory.Lp.coeFn_compMeasurePreserving x
    (mp_symm_of_equiv refl_mp_closedBall)).trans (Eventually.of_forall fun _ ↦ rfl)
theorem lpZeroEquivClosedBall_toLp {f : ℂ → ℂ} (hf : MemLp f 2 (zernikeDiskMeasure 0)) :
    lpZeroEquivClosedBall (hf.toLp f) =
      (by rwa [← zernikeDiskMeasure_zero_eq_closedBall] :
        MemLp f 2 (MeasureTheory.volume.restrict (Metric.closedBall (0 : ℂ) 1))).toLp f :=
  MeasureTheory.Lp.toLp_compMeasurePreserving hf (mp_symm_of_equiv refl_mp_closedBall)
/-- Canonical `ℂ`-linear isometric equivalence `Lp ℂ 2 (zernikeDiskMeasure 0) ≃ₗᵢ[ℂ]
Lp ℂ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))`. -/
def lpZeroEquivEuclidean :
    MeasureTheory.Lp ℂ 2 (zernikeDiskMeasure 0) ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2
      (MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  lpEquivOfMP euclideanSpaceMeasurableEquiv
    (by rw [zernikeDiskMeasure_zero]; exact measurePreserving_euclideanSpaceMeasurableEquiv_ball)
theorem lpZeroEquivEuclidean_apply (x : MeasureTheory.Lp ℂ 2 (zernikeDiskMeasure 0)) :
    ⇑(lpZeroEquivEuclidean x) =ᵐ[
        MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
      fun p ↦ x (euclideanSpaceMeasurableEquiv.symm p) :=
  (MeasureTheory.Lp.coeFn_compMeasurePreserving x (mp_symm_of_equiv (by
    rw [zernikeDiskMeasure_zero]
    exact measurePreserving_euclideanSpaceMeasurableEquiv_ball))).trans
    (Eventually.of_forall fun _ ↦ rfl)
theorem zernikeNormSq_zero (m n : ℕ) :
    zernikeNormSq 0 m n = Real.pi / ((m : ℝ) + (n : ℝ) + 1) * (((m + n)! : ℝ) ^ 2) := by
  rw [zernikeNormSq_eq_div (by norm_num : (-1 : ℝ) < 0) m n]
  simp only [zero_add, ascPochhammer_eval_one]
  have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hm, hn]
private lemma inv_sqrt_zernikeNormSq_zero (m n : ℕ) : (Real.sqrt (zernikeNormSq 0 m n))⁻¹ =
    Real.sqrt (((m : ℝ) + (n : ℝ) + 1) / Real.pi) / ((m + n)! : ℝ) := by
  rw [zernikeNormSq_zero, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_inv,
    Real.sqrt_div (by positivity), inv_div, ← Real.sqrt_div (by positivity), ← div_eq_mul_inv]
theorem conj_orthonormalZernike (γ : ℝ) (p : ℕ × ℕ) (z : ℂ) :
    conj (orthonormalZernike γ p z) = orthonormalZernike γ (p.2, p.1) z := by
  rw [orthonormalZernike_def, orthonormalZernike_def, map_mul, map_inv₀, conj_ofReal,
    conj_zernikePoly, zernikeNormSq_symm]
theorem orthonormalZernike_zero_eq_of_le {m n : ℕ} (hmn : m ≤ n) (z : ℂ) :
    orthonormalZernike 0 (m, n) z =
      ((Real.sqrt (((m : ℝ) + (n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        (-1 : ℂ) ^ m * z ^ (n - m) *
        (((Polynomial.jacobiPoly ℝ ((n - m : ℕ) : ℝ) 0 m).eval
          (1 - 2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  dsimp only [orthonormalZernike]
  rw [zernikePoly_eq_jacobiPoly_of_le 0 hmn z, ← ofReal_inv, inv_sqrt_zernikeNormSq_zero]
  have h1 : (ascPochhammer ℝ n).eval (0 + (m : ℝ) + 1) = (((m + n)! : ℝ) / (m ! : ℝ)) := by
    have hadd := ascPochhammer_eval_add m n 1
    simp only [ascPochhammer_eval_one,
      show (1 : ℝ) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hadd
    rw [zero_add, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, hadd]
    have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m); field_simp [hm0]
  rw [h1]; push_cast
  have hmn0 : (((m + n)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm0 : ((m ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hmn0, hm0]
theorem orthonormalZernike_zero_eq_of_ge {m n : ℕ} (hnm : n ≤ m) (z : ℂ) :
    orthonormalZernike 0 (m, n) z =
      ((Real.sqrt (((m : ℝ) + (n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) * (-1 : ℂ) ^ n *
        conj z ^ (m - n) * (((Polynomial.jacobiPoly ℝ ((m - n : ℕ) : ℝ) 0 n).eval
          (1 - 2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  have h := congrArg conj (orthonormalZernike_zero_eq_of_le hnm z)
  rw [conj_orthonormalZernike] at h; rw [h]
  simp only [map_mul, conj_ofReal, map_pow, map_neg, map_one]; rw [add_comm (n : ℝ) m]
theorem orthonormalZernike_zero_eq_radialZernikePoly {m n : ℕ} (hmn : m ≤ n) (z : ℂ) :
    orthonormalZernike 0 (m, n) z =
      ((Real.sqrt (((m : ℝ) + (n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (Complex.arg z : ℂ) * Complex.I) *
        ((Real.radialZernikePoly (m + n) (n - m) ‖z‖ : ℝ) : ℂ) := by
  dsimp only [orthonormalZernike]
  rw [zernikePoly_zero_eq_radialZernikePoly_all hmn z, ← ofReal_inv, inv_sqrt_zernikeNormSq_zero]
  have hnorm : Real.sqrt (z * conj z).re = ‖z‖ := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg z)]
  rw [hnorm]; push_cast
  have hmn0 : (((m + n)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hmn0]
end UnweightedAndEuclideanBridge
/-! ### 7. Concrete Non-Vacuity Benchmarks -/
/-- Concrete benchmark for `(γ, m, n) = (0, 1, 1)`: `zernikeNormSq 0 1 1 = 4 * π / 3`. -/
theorem zernikeNormSq_zero_one_one : zernikeNormSq 0 1 1 = 4 * Real.pi / 3 := by
  rw [zernikeNormSq_def]
  simp only [Nat.cast_one, Nat.factorial_one, ascPochhammer_one, Polynomial.eval_X]; ring
/-- Concrete integral benchmark at `γ = 0`:
`∫ z in Metric.ball (0 : ℂ) 1, ‖zernikePoly 0 1 1 z‖ ^ 2 = 4 * π / 3`. -/
theorem integral_norm_zernikePoly_zero_one_one_sq :
    ∫ z in Metric.ball (0 : ℂ) 1, ‖zernikePoly 0 1 1 z‖ ^ 2 = 4 * Real.pi / 3 := by
  rw [← zernikeDiskMeasure_zero, integral_norm_zernikePoly_sq (by norm_num : (-1 : ℝ) < 0) 1 1,
    zernikeNormSq_zero_one_one]
end Complex
