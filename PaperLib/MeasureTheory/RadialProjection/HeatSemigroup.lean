module

public import PaperLib.MeasureTheory.Geometric.RieszFourierEnergy

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral

/-!
# Euclidean Heat-Kernel Semigroup and Quadratic Subordination Inequalities

This module develops the `m`-dimensional Euclidean Gaussian heat kernel `euclideanHeatKernel m t`,
its measure convolution `euclideanHeatConv m μ t`, and the frequency and physical quadratic
scale-subordination identities required for Calderón heat-window visibility estimates:

- **Unit normalization and Chapman–Kolmogorov semigroup identity**: for every `t > 0`,
  `euclideanHeatKernel m t` integrates to `1` over `EuclideanSpace ℝ (Fin m)`, and completing the
  square yields `∫ z, K_a(u - z) * K_b(z - v) = K_{a + b}(u - v)` for all `a, b > 0`.
- **Measure heat-convolution semigroup and Plancherel difference law**: for any finite Borel measure
  `μ` on `EuclideanSpace ℝ (Fin m)`, convolving `euclideanHeatConv m μ a` against `K_b` yields
  `euclideanHeatConv m μ (a + b)`, and expanding `(μ * K_t - μ * K_{2 t}) ^ 2` via
  `integral_charFun_norm_sq_mul_exp_eq` identifies its `L^2` integral with
  `(2 * π) ^ (-m) * ∫ η, ‖charFun μ η‖ ^ 2 * (e ^ (-t ‖η‖ ^ 2) - e ^ (-2 t ‖η‖ ^ 2)) ^ 2`.
- **Scale-subordination bounds**: integrating against `t ^ (-α - 1)` (`0 < α < 1`) bounds the
  quadratic difference integral by a constant times `∫⁻ η, ‖charFun μ η‖ₑ ^ 2 * ‖η‖ₑ ^ (2 * α)`,
  while integrating `(ν * K_t) ^ 2` against `t ^ (α - 1)` (`0 < m - 2 * α`) evaluates in `ℝ≥0∞` to
  an explicit positive constant multiple of `rieszEnergy (m - 2 * α) ν`.

## Main declarations

- `MeasureTheory.euclideanHeatKernel`, `MeasureTheory.euclideanHeatKernel_def`,
  `MeasureTheory.integral_euclideanHeatKernel`, `MeasureTheory.integral_euclideanHeatKernel_mul_eq`:
  Euclidean Gaussian heat kernel, unit mass integral, and Chapman–Kolmogorov semigroup identity.
- `MeasureTheory.euclideanHeatConv`, `MeasureTheory.euclideanHeatConv_def`,
  `MeasureTheory.integral_euclideanHeatConv_mul_kernel_eq`: measure heat convolution and semigroup
  action.
- `MeasureTheory.lintegral_euclideanHeatConv_diff_sq_subordination_le`,
  `MeasureTheory.lintegral_euclideanHeatConv_sq_subordination_eq`: frequency `charFun` difference
  subordination inequality and physical Riesz-energy subordination identity.

## References

* Paige Bright, Ben Lund, Thang Pham, *On a radial projection conjecture and pinned directions
  in finite spaces*, arXiv:2311.05127 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Euclidean heat kernel and Chapman–Kolmogorov semigroup convolution -/

/-- The `m`-dimensional Euclidean Gaussian heat kernel
`(4 * π * t) ^ (-m / 2) * exp (-‖z‖ ^ 2 / (4 * t))` on `EuclideanSpace ℝ (Fin m)`. -/
def euclideanHeatKernel (m : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (4 * Real.pi * t) ^ (-(m : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t))

/-- Explicit formula for `MeasureTheory.euclideanHeatKernel`. -/
lemma euclideanHeatKernel_def (m : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    euclideanHeatKernel m t z =
      (4 * Real.pi * t) ^ (-(m : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t)) := by
  unfold euclideanHeatKernel
  rfl

/-- Strict positivity of `euclideanHeatKernel m t z` for `0 < t`. -/
theorem euclideanHeatKernel_pos (m : ℕ) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin m)) :
    0 < euclideanHeatKernel m t z := by
  rw [euclideanHeatKernel_def]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- Nonnegativity of `euclideanHeatKernel m t z` for `0 < t`. -/
theorem euclideanHeatKernel_nonneg (m : ℕ) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ euclideanHeatKernel m t z :=
  (euclideanHeatKernel_pos m ht z).le

/-- Evenness `K_t (-z) = K_t z` of `euclideanHeatKernel`. -/
theorem euclideanHeatKernel_neg (m : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    euclideanHeatKernel m t (-z) = euclideanHeatKernel m t z := by
  rw [euclideanHeatKernel_def, euclideanHeatKernel_def, norm_neg]

/-- Symmetry `K_t (x - y) = K_t (y - x)` of `euclideanHeatKernel`. -/
theorem euclideanHeatKernel_sub_comm (m : ℕ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    euclideanHeatKernel m t (x - y) = euclideanHeatKernel m t (y - x) := by
  rw [← neg_sub y x, euclideanHeatKernel_neg]

/-- Uniform on-diagonal upper bound `K_t z ≤ (4 * π * t) ^ (-m / 2)` for `0 < t`. -/
theorem euclideanHeatKernel_le (m : ℕ) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin m)) :
    euclideanHeatKernel m t z ≤ (4 * Real.pi * t) ^ (-(m : ℝ) / 2) := by
  rw [euclideanHeatKernel_def]
  have hexp : Real.exp (-‖z‖ ^ 2 / (4 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (by positivity) _)).trans_eq (mul_one _)

/-- Spatial continuity of `euclideanHeatKernel m t`. -/
theorem continuous_euclideanHeatKernel (m : ℕ) (t : ℝ) :
    Continuous (euclideanHeatKernel m t) := by
  unfold euclideanHeatKernel
  fun_prop

/-- Joint measurability of `(t, z) ↦ euclideanHeatKernel m t z`. -/
theorem measurable_euclideanHeatKernel_uncurry (m : ℕ) :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ euclideanHeatKernel m p.1 p.2 := by
  unfold euclideanHeatKernel
  have hm1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      (4 * Real.pi * p.1) ^ (-(m : ℝ) / 2) :=
    ((measurable_const.mul measurable_fst).pow_const _)
  have hm2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      Real.exp (-‖p.2‖ ^ 2 / (4 * p.1)) :=
    Real.continuous_exp.measurable.comp
      (((measurable_snd.norm.pow_const 2).neg).div (measurable_const.mul measurable_fst))
  exact hm1.mul hm2

private lemma integrable_euclideanHeatKernel (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (euclideanHeatKernel m t) volume := by
  set b : ℝ := (4 * t)⁻¹
  have hb_pos : 0 < b := by positivity
  have hb_re : 0 < (b : ℂ).re := by simp [hb_pos]
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin m)) hb_re 0 0
  have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-‖z‖ ^ 2 / (4 * t))) =
      fun z ↦ (Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2 +
        0 * ⟪(0 : EuclideanSpace ℝ (Fin m)), z⟫)).re := by
    ext z
    have harg : -(b : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * ⟪(0 : EuclideanSpace ℝ (Fin m)), z⟫ =
        ((-‖z‖ ^ 2 / (4 * t) : ℝ) : ℂ) := by
      dsimp [b]; push_cast; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hint_exp : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (-‖z‖ ^ 2 / (4 * t))) volume := heq ▸ hc.re
  unfold euclideanHeatKernel
  exact hint_exp.const_mul _

/-- For every dimension `m` and scale `t > 0`, `euclideanHeatKernel m t` integrates to `1` over
`EuclideanSpace ℝ (Fin m)`. -/
theorem integral_euclideanHeatKernel (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ z : EuclideanSpace ℝ (Fin m), euclideanHeatKernel m t z) = 1 := by
  set b : ℝ := (4 * t)⁻¹
  have hb_pos : 0 < b := by positivity
  have hb_re : 0 < (b : ℂ).re := by simp [hb_pos]
  have hfg := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin m)) hb_re 0 0
  have hint_exp :
      (∫ z : EuclideanSpace ℝ (Fin m), Real.exp (-‖z‖ ^ 2 / (4 * t))) =
        (4 * Real.pi * t) ^ ((m : ℝ) / 2) := by
    apply Complex.ofReal_injective
    have hlhs : ((∫ z : EuclideanSpace ℝ (Fin m), Real.exp (-‖z‖ ^ 2 / (4 * t)) : ℝ) : ℂ) =
        ∫ z : EuclideanSpace ℝ (Fin m),
          Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * ⟪(0 : EuclideanSpace ℝ (Fin m)), z⟫) := by
      calc ((∫ z : EuclideanSpace ℝ (Fin m), Real.exp (-‖z‖ ^ 2 / (4 * t)) : ℝ) : ℂ)
          = ∫ z : EuclideanSpace ℝ (Fin m),
              ((Real.exp (-‖z‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := integral_ofReal.symm
        _ = ∫ z : EuclideanSpace ℝ (Fin m),
              Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * ⟪(0 : EuclideanSpace ℝ (Fin m)), z⟫) := by
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            dsimp only
            rw [Complex.ofReal_exp]
            congr 1
            dsimp [b]; push_cast; ring
    rw [hlhs, hfg, finrank_euclideanSpace_fin]
    have hzero : (0 : ℂ) ^ 2 * (‖(0 : EuclideanSpace ℝ (Fin m))‖ : ℂ) ^ 2 / (4 * (b : ℂ)) = 0 := by
      simp
    rw [hzero, Complex.exp_zero, mul_one]
    have hdiv : (Real.pi : ℂ) / (b : ℂ) = ((4 * Real.pi * t : ℝ) : ℂ) := by
      dsimp [b]
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      push_cast
      field_simp
    have hexp_cast : (m / 2 : ℂ) = (((m : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv, hexp_cast, ← Complex.ofReal_cpow (by positivity)]
  have h4pi_pos : 0 < 4 * Real.pi * t := by positivity
  calc (∫ z : EuclideanSpace ℝ (Fin m), euclideanHeatKernel m t z)
      = (4 * Real.pi * t) ^ (-(m : ℝ) / 2) *
          ∫ z : EuclideanSpace ℝ (Fin m), Real.exp (-‖z‖ ^ 2 / (4 * t)) := by
        unfold euclideanHeatKernel
        exact integral_const_mul _ _
    _ = (4 * Real.pi * t) ^ (-(m : ℝ) / 2) * (4 * Real.pi * t) ^ ((m : ℝ) / 2) := by
        rw [hint_exp]
    _ = 1 := by
        rw [← Real.rpow_add h4pi_pos]
        have : -(m : ℝ) / 2 + (m : ℝ) / 2 = 0 := by ring
        rw [this, Real.rpow_zero]

private lemma euclideanHeatKernel_mul_completing_square (m : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (w z : EuclideanSpace ℝ (Fin m)) :
    euclideanHeatKernel m a (w - z) * euclideanHeatKernel m b z =
      euclideanHeatKernel m (a + b) w *
        euclideanHeatKernel m (a * b / (a + b)) (z - (b / (a + b)) • w) := by
  set c : ℝ := a * b / (a + b)
  set θ : ℝ := b / (a + b)
  have hab : 0 < a + b := add_pos ha hb
  have hc_pos : 0 < c := by positivity
  have hquad : (b * ‖w - z‖ ^ 2 + a * ‖z‖ ^ 2) * (a + b) =
      (a + b) ^ 2 * ‖z - θ • w‖ ^ 2 + a * b * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real w z, norm_sub_sq_real z (θ • w), inner_smul_right,
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ θ), mul_pow, real_inner_comm z w]
    dsimp [θ]
    have hab_ne : a + b ≠ 0 := hab.ne'
    field_simp
    ring
  have hexp : -‖w - z‖ ^ 2 / (4 * a) + (-‖z‖ ^ 2 / (4 * b)) =
      -‖w‖ ^ 2 / (4 * (a + b)) + (-‖z - θ • w‖ ^ 2 / (4 * c)) := by
    have ha_ne : a ≠ 0 := ha.ne'
    have hb_ne : b ≠ 0 := hb.ne'
    have hab_ne : a + b ≠ 0 := hab.ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hc_inv : 1 / (4 * c) = (a + b) / (4 * a * b) := by
      dsimp [c]; field_simp
    rw [div_eq_mul_inv (-‖z - θ • w‖ ^ 2) (4 * c), ← one_div, hc_inv]
    field_simp
    linarith [hquad]
  have hpref : (4 * Real.pi * a) ^ (-(m : ℝ) / 2) * (4 * Real.pi * b) ^ (-(m : ℝ) / 2) =
      (4 * Real.pi * (a + b)) ^ (-(m : ℝ) / 2) * (4 * Real.pi * c) ^ (-(m : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    dsimp [c]
    have hab_ne : a + b ≠ 0 := hab.ne'
    field_simp
  rw [euclideanHeatKernel_def, euclideanHeatKernel_def, euclideanHeatKernel_def,
    euclideanHeatKernel_def]
  calc (4 * Real.pi * a) ^ (-(m : ℝ) / 2) * Real.exp (-‖w - z‖ ^ 2 / (4 * a)) *
        ((4 * Real.pi * b) ^ (-(m : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * b)))
      = ((4 * Real.pi * a) ^ (-(m : ℝ) / 2) * (4 * Real.pi * b) ^ (-(m : ℝ) / 2)) *
          Real.exp (-‖w - z‖ ^ 2 / (4 * a) + (-‖z‖ ^ 2 / (4 * b))) := by
        rw [Real.exp_add]; ring
    _ = ((4 * Real.pi * (a + b)) ^ (-(m : ℝ) / 2) * (4 * Real.pi * c) ^ (-(m : ℝ) / 2)) *
          Real.exp (-‖w‖ ^ 2 / (4 * (a + b)) + (-‖z - θ • w‖ ^ 2 / (4 * c))) := by
        rw [hpref, hexp]
    _ = (4 * Real.pi * (a + b)) ^ (-(m : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * (a + b))) *
          ((4 * Real.pi * c) ^ (-(m : ℝ) / 2) * Real.exp (-‖z - θ • w‖ ^ 2 / (4 * c))) := by
        rw [Real.exp_add]; ring

/-- **Chapman–Kolmogorov semigroup identity for `euclideanHeatKernel`**: for `0 < a`, `0 < b`, and
`u v : EuclideanSpace ℝ (Fin m)`, convolving `K_a` and `K_b` yields `K_{a + b} (u - v)`. -/
theorem integral_euclideanHeatKernel_mul_eq (m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u v : EuclideanSpace ℝ (Fin m)) :
    (∫ z : EuclideanSpace ℝ (Fin m),
        euclideanHeatKernel m a (u - z) * euclideanHeatKernel m b (z - v)) =
      euclideanHeatKernel m (a + b) (u - v) := by
  set w : EuclideanSpace ℝ (Fin m) := u - v
  set c : ℝ := a * b / (a + b)
  set θ : ℝ := b / (a + b)
  have hc_pos : 0 < c := by
    have : 0 < a + b := add_pos ha hb
    positivity
  have hshift : (∫ x : EuclideanSpace ℝ (Fin m),
        euclideanHeatKernel m a (u - x) * euclideanHeatKernel m b (x - v)) =
      ∫ z : EuclideanSpace ℝ (Fin m),
        euclideanHeatKernel m a (w - z) * euclideanHeatKernel m b z := by
    have h1 := integral_add_right_eq_self
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (fun x ↦ euclideanHeatKernel m a (u - x) * euclideanHeatKernel m b (x - v)) v
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hwz : u - (z + v) = w - z := by dsimp [w]; abel
    rw [hwz, add_sub_cancel_right]
  rw [hshift]
  have hcongr : (fun z : EuclideanSpace ℝ (Fin m) ↦
        euclideanHeatKernel m a (w - z) * euclideanHeatKernel m b z) =
      fun z ↦ euclideanHeatKernel m (a + b) w * euclideanHeatKernel m c (z - θ • w) :=
    funext fun z ↦ euclideanHeatKernel_mul_completing_square m ha hb w z
  rw [hcongr, integral_const_mul, integral_sub_right_eq_self, integral_euclideanHeatKernel m hc_pos,
    mul_one]

/-! ### 2. Measure heat convolutions and quadratic `charFun` difference identities -/

/-- Heat convolution `z ↦ ∫ x, euclideanHeatKernel m t (z - x) ∂μ` of a Borel measure `μ` on
`EuclideanSpace ℝ (Fin m)`. -/
def euclideanHeatConv (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin m), euclideanHeatKernel m t (z - x) ∂μ

/-- Explicit integral formula for `MeasureTheory.euclideanHeatConv`. -/
lemma euclideanHeatConv_def (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    euclideanHeatConv m μ t z =
      ∫ x : EuclideanSpace ℝ (Fin m), euclideanHeatKernel m t (z - x) ∂μ := by
  unfold euclideanHeatConv
  rfl

/-- Nonnegativity of `euclideanHeatConv m μ t z` for `0 < t`. -/
theorem euclideanHeatConv_nonneg (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ euclideanHeatConv m μ t z :=
  integral_nonneg fun x ↦ euclideanHeatKernel_nonneg m ht (z - x)

/-- Uniform upper bound `euclideanHeatConv m μ t z ≤ μ.real univ * (4 * π * t) ^ (-m / 2)`. -/
theorem euclideanHeatConv_le (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin m)) :
    euclideanHeatConv m μ t z ≤ μ.real univ * (4 * Real.pi * t) ^ (-(m : ℝ) / 2) := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦
      euclideanHeatKernel m t (z - x)) μ := by
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
        euclideanHeatKernel m t (z - x) :=
      (continuous_euclideanHeatKernel m t).comp (continuous_const.sub continuous_id)
    refine (integrable_const ((4 * Real.pi * t) ^ (-(m : ℝ) / 2))).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (euclideanHeatKernel_nonneg m ht _)]
    exact euclideanHeatKernel_le m ht _
  calc euclideanHeatConv m μ t z
      ≤ ∫ _ : EuclideanSpace ℝ (Fin m), (4 * Real.pi * t) ^ (-(m : ℝ) / 2) ∂μ :=
        integral_mono hint (integrable_const _) (fun x ↦ euclideanHeatKernel_le m ht (z - x))
    _ = μ.real univ * (4 * Real.pi * t) ^ (-(m : ℝ) / 2) := integral_const _

/-- Joint measurability of `(t, z) ↦ euclideanHeatConv m μ t z` for finite Borel `μ`. -/
theorem measurable_euclideanHeatConv_uncurry (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure μ] :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ euclideanHeatConv m μ p.1 p.2 := by
  have hm : Measurable fun q : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) ↦
      euclideanHeatKernel m q.1.1 (q.1.2 - q.2) :=
    (measurable_euclideanHeatKernel_uncurry m).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

/-- Spatial measurability of `euclideanHeatConv m μ t`. -/
theorem measurable_euclideanHeatConv (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure μ] (t : ℝ) :
    Measurable (euclideanHeatConv m μ t) :=
  (measurable_euclideanHeatConv_uncurry m μ).comp (measurable_const.prodMk measurable_id)

/-- Integrability of `z ↦ euclideanHeatConv m μ a z * euclideanHeatKernel m b (w - z)`. -/
theorem integrable_euclideanHeatConv_mul_kernel (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure μ] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (w : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      euclideanHeatConv m μ a z * euclideanHeatKernel m b (w - z)) volume := by
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      (μ.real univ * (4 * Real.pi * a) ^ (-(m : ℝ) / 2)) *
        euclideanHeatKernel m b (w - z)) volume :=
    ((integrable_euclideanHeatKernel m hb).comp_sub_left w).const_mul _
  have hm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin m) ↦
      euclideanHeatConv m μ a z * euclideanHeatKernel m b (w - z)) volume :=
    ((measurable_euclideanHeatConv m μ a).mul
      ((continuous_euclideanHeatKernel m b).comp
        (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
  refine hdom.mono' hm (Eventually.of_forall fun z ↦ ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (euclideanHeatConv_nonneg m μ ha z)
    (euclideanHeatKernel_nonneg m hb (w - z)))]
  exact mul_le_mul_of_nonneg_right (euclideanHeatConv_le m μ ha z)
    (euclideanHeatKernel_nonneg m hb (w - z))

/-- Semigroup action `(μ * K_a) * K_b = μ * K_{a + b}` for finite Borel measures. -/
theorem integral_euclideanHeatConv_mul_kernel_eq (m : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : EuclideanSpace ℝ (Fin m)) :
    (∫ z : EuclideanSpace ℝ (Fin m),
        euclideanHeatConv m μ a z * euclideanHeatKernel m b (w - z)) =
      euclideanHeatConv m μ (a + b) w := by
  let H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun z x ↦ euclideanHeatKernel m a (z - x) * euclideanHeatKernel m b (w - z)
  have hH_meas : Measurable (Function.uncurry H) := by
    have c1 : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        euclideanHeatKernel m a (p.1 - p.2) :=
      (continuous_euclideanHeatKernel m a).comp (continuous_fst.sub continuous_snd)
    have c2 : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        euclideanHeatKernel m b (w - p.1) :=
      (continuous_euclideanHeatKernel m b).comp (continuous_const.sub continuous_fst)
    exact (c1.mul c2).measurable
  have hH_int : Integrable (Function.uncurry H) (volume.prod μ) := by
    have hg : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
        (4 * Real.pi * a) ^ (-(m : ℝ) / 2) * euclideanHeatKernel m b (w - z)) volume :=
      ((integrable_euclideanHeatKernel m hb).comp_sub_left w).const_mul _
    refine (hg.mul_prod (integrable_const (1 : ℝ))).mono' hH_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp [Function.uncurry, H]
    simp only [mul_one, abs_of_nonneg (mul_nonneg
      (euclideanHeatKernel_nonneg m ha _) (euclideanHeatKernel_nonneg m hb _))]
    exact mul_le_mul_of_nonneg_right (euclideanHeatKernel_le m ha _)
      (euclideanHeatKernel_nonneg m hb _)
  calc (∫ z : EuclideanSpace ℝ (Fin m),
        euclideanHeatConv m μ a z * euclideanHeatKernel m b (w - z))
      = ∫ z : EuclideanSpace ℝ (Fin m), (∫ x, H z x ∂μ) := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ x : EuclideanSpace ℝ (Fin m), ∫ z, H z x ∂volume ∂μ := integral_integral_swap hH_int
    _ = euclideanHeatConv m μ (a + b) w := by
        unfold euclideanHeatConv
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hcomm : (fun z ↦ H z x) =
            fun z ↦ euclideanHeatKernel m b (w - z) * euclideanHeatKernel m a (z - x) :=
          funext fun z ↦ mul_comm _ _
        rw [hcomm, integral_euclideanHeatKernel_mul_eq m hb ha w x, add_comm b a]

private lemma integrable_euclideanHeatConv_mul (m : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      euclideanHeatConv m μ a z * euclideanHeatConv m μ b z) volume := by
  have h1 : Integrable (euclideanHeatConv m μ b) volume := by
    let G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ :=
      fun z x ↦ euclideanHeatKernel m b (z - x)
    have hG_cont : Continuous (Function.uncurry G) :=
      (continuous_euclideanHeatKernel m b).comp (continuous_fst.sub continuous_snd)
    have hG_int : Integrable (Function.uncurry G) (volume.prod μ) := by
      have hnorm : ∀ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
          ‖Function.uncurry G p‖ₑ = ENNReal.ofReal (euclideanHeatKernel m b (p.1 - p.2)) :=
        fun p ↦ by
          dsimp [Function.uncurry, G]
          rw [← ofReal_norm, Real.norm_of_nonneg (euclideanHeatKernel_nonneg m hb _)]
      refine ⟨hG_cont.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      simp_rw [hnorm]
      have hmG : Measurable fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          ENNReal.ofReal (euclideanHeatKernel m b (p.1 - p.2)) :=
        ENNReal.measurable_ofReal.comp hG_cont.measurable
      have hmG_u : Measurable (Function.uncurry fun z x : EuclideanSpace ℝ (Fin m) ↦
          ENNReal.ofReal (euclideanHeatKernel m b (z - x))) := hmG
      rw [lintegral_prod _ hmG.aemeasurable, lintegral_lintegral_swap hmG_u.aemeasurable]
      have hconst : ∀ x : EuclideanSpace ℝ (Fin m),
          (∫⁻ z : EuclideanSpace ℝ (Fin m),
            ENNReal.ofReal (euclideanHeatKernel m b (z - x))) = 1 := fun x ↦ by
        have hint_x : Integrable (fun z ↦ euclideanHeatKernel m b (z - x)) volume :=
          (integrable_euclideanHeatKernel m hb).comp_sub_right x
        have hnn_x : 0 ≤ᵐ[volume] fun z ↦ euclideanHeatKernel m b (z - x) :=
          Eventually.of_forall fun _ ↦ euclideanHeatKernel_nonneg m hb _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_x hnn_x, integral_sub_right_eq_self,
          integral_euclideanHeatKernel m hb, ENNReal.ofReal_one]
      simp_rw [hconst]
      rw [lintegral_const, one_mul]
      exact measure_lt_top μ univ
    exact hG_int.integral_prod_left
  have hm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin m) ↦
      euclideanHeatConv m μ a z * euclideanHeatConv m μ b z) volume :=
    ((measurable_euclideanHeatConv m μ a).mul
      (measurable_euclideanHeatConv m μ b)).aestronglyMeasurable
  refine (h1.const_mul (μ.real univ * (4 * Real.pi * a) ^ (-(m : ℝ) / 2))).mono' hm
    (Eventually.of_forall fun z ↦ ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (euclideanHeatConv_nonneg m μ ha z) (euclideanHeatConv_nonneg m μ hb z))]
  exact mul_le_mul_of_nonneg_right (euclideanHeatConv_le m μ ha z)
    (euclideanHeatConv_nonneg m μ hb z)

private lemma integral_euclideanHeatConv_mul_eq_double (m : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ z : EuclideanSpace ℝ (Fin m),
        euclideanHeatConv m μ a z * euclideanHeatConv m μ b z) =
      ∫ x : EuclideanSpace ℝ (Fin m), ∫ y : EuclideanSpace ℝ (Fin m),
        euclideanHeatKernel m (a + b) (x - y) ∂μ ∂μ := by
  let H : EuclideanSpace ℝ (Fin m) →
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun z p ↦ euclideanHeatKernel m a (z - p.1) * euclideanHeatKernel m b (z - p.2)
  have hH_cont : Continuous (Function.uncurry H) := by
    have c1 : Continuous fun q : EuclideanSpace ℝ (Fin m) ×
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
        euclideanHeatKernel m a (q.1 - q.2.1) :=
      (continuous_euclideanHeatKernel m a).comp
        (continuous_fst.sub (continuous_fst.comp continuous_snd))
    have c2 : Continuous fun q : EuclideanSpace ℝ (Fin m) ×
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦
        euclideanHeatKernel m b (q.1 - q.2.2) :=
      (continuous_euclideanHeatKernel m b).comp
        (continuous_fst.sub (continuous_snd.comp continuous_snd))
    exact c1.mul c2
  have hH_int : Integrable (Function.uncurry H) (volume.prod (μ.prod μ)) := by
    refine ⟨hH_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hnorm : ∀ q : EuclideanSpace ℝ (Fin m) ×
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)),
        ‖Function.uncurry H q‖ₑ = ENNReal.ofReal (H q.1 q.2) := fun q ↦ by
      dsimp [Function.uncurry, H]
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg
        (euclideanHeatKernel_nonneg m ha _) (euclideanHeatKernel_nonneg m hb _))]
    simp_rw [hnorm]
    have hmH_p : Measurable fun q : EuclideanSpace ℝ (Fin m) ×
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦ ENNReal.ofReal (H q.1 q.2) :=
      ENNReal.measurable_ofReal.comp hH_cont.measurable
    have hmH : Measurable (Function.uncurry fun z p ↦ ENNReal.ofReal (H z p)) := hmH_p
    rw [lintegral_prod _ hmH_p.aemeasurable, lintegral_lintegral_swap hmH.aemeasurable]
    have hinner_le : ∀ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
        (∫⁻ z : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (H z p)) ≤
          ENNReal.ofReal ((4 * Real.pi * (a + b)) ^ (-(m : ℝ) / 2)) := fun p ↦ by
      have hp_eq : (fun z : EuclideanSpace ℝ (Fin m) ↦ H z p) =
          fun z ↦ euclideanHeatKernel m a (p.1 - z) * euclideanHeatKernel m b (z - p.2) :=
        funext fun z ↦ by dsimp [H]; rw [euclideanHeatKernel_sub_comm m a z p.1]
      have hint_p : Integrable (fun z ↦ H z p) volume := by
        rw [hp_eq]
        have hdom : Integrable (fun z ↦ (4 * Real.pi * a) ^ (-(m : ℝ) / 2) *
            euclideanHeatKernel m b (z - p.2)) volume :=
          ((integrable_euclideanHeatKernel m hb).comp_sub_right p.2).const_mul _
        refine hdom.mono' (((continuous_euclideanHeatKernel m a).comp
            (continuous_const.sub continuous_id)).mul
            ((continuous_euclideanHeatKernel m b).comp
              (continuous_id.sub continuous_const))).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ ?_)
        simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (euclideanHeatKernel_nonneg m ha _) (euclideanHeatKernel_nonneg m hb _))]
        exact mul_le_mul_of_nonneg_right (euclideanHeatKernel_le m ha _)
          (euclideanHeatKernel_nonneg m hb _)
      have hnn_p : 0 ≤ᵐ[volume] fun z ↦ H z p :=
        Eventually.of_forall fun _ ↦ mul_nonneg (euclideanHeatKernel_nonneg m ha _)
          (euclideanHeatKernel_nonneg m hb _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_p hnn_p, hp_eq,
        integral_euclideanHeatKernel_mul_eq m ha hb p.1 p.2]
      exact ENNReal.ofReal_le_ofReal (euclideanHeatKernel_le m (add_pos ha hb) _)
    refine (lintegral_mono hinner_le).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (μ.prod μ) univ)
  have hprod_z : ∀ z : EuclideanSpace ℝ (Fin m),
      euclideanHeatConv m μ a z * euclideanHeatConv m μ b z = ∫ p, H z p ∂(μ.prod μ) :=
    fun z ↦ by
      unfold euclideanHeatConv
      rw [← integral_prod_mul (f := fun x ↦ euclideanHeatKernel m a (z - x))
        (g := fun y ↦ euclideanHeatKernel m b (z - y))]
  have hK_int : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      euclideanHeatKernel m (a + b) (p.1 - p.2)) (μ.prod μ) := by
    refine (integrable_const ((4 * Real.pi * (a + b)) ^ (-(m : ℝ) / 2))).mono'
      ((continuous_euclideanHeatKernel m (a + b)).comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (euclideanHeatKernel_nonneg m (add_pos ha hb) _)]
    exact euclideanHeatKernel_le m (add_pos ha hb) _
  calc (∫ z : EuclideanSpace ℝ (Fin m),
        euclideanHeatConv m μ a z * euclideanHeatConv m μ b z)
      = ∫ z : EuclideanSpace ℝ (Fin m), ∫ p, H z p ∂(μ.prod μ) :=
        integral_congr_ae (Eventually.of_forall hprod_z)
    _ = ∫ p, (∫ z : EuclideanSpace ℝ (Fin m), H z p) ∂(μ.prod μ) :=
        integral_integral_swap hH_int
    _ = ∫ p, euclideanHeatKernel m (a + b) (p.1 - p.2) ∂(μ.prod μ) := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        dsimp only
        have hp_eq : (fun z ↦ H z p) =
            fun z ↦ euclideanHeatKernel m a (p.1 - z) * euclideanHeatKernel m b (z - p.2) :=
          funext fun z ↦ by dsimp [H]; rw [euclideanHeatKernel_sub_comm m a z p.1]
        rw [hp_eq]
        exact integral_euclideanHeatKernel_mul_eq m ha hb p.1 p.2
    _ = ∫ x : EuclideanSpace ℝ (Fin m), ∫ y : EuclideanSpace ℝ (Fin m),
          euclideanHeatKernel m (a + b) (x - y) ∂μ ∂μ := integral_prod _ hK_int

private lemma lintegral_euclideanHeatConv_sq_eq_double (m : ℕ)
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure ν]
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ z : EuclideanSpace ℝ (Fin m),
        ENNReal.ofReal ((euclideanHeatConv m ν t z) ^ 2)) =
      ∫⁻ p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
        ENNReal.ofReal (euclideanHeatKernel m (2 * t) (p.1 - p.2)) ∂(ν.prod ν) := by
  have hint_lhs : Integrable
      (fun z : EuclideanSpace ℝ (Fin m) ↦ (euclideanHeatConv m ν t z) ^ 2) volume := by
    simpa only [sq] using integrable_euclideanHeatConv_mul m ν ht ht
  have hnn_lhs : 0 ≤ᵐ[volume] fun z : EuclideanSpace ℝ (Fin m) ↦
      (euclideanHeatConv m ν t z) ^ 2 :=
    Eventually.of_forall fun _ ↦ sq_nonneg _
  have ht2 : 0 < 2 * t := by positivity
  have hint_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      euclideanHeatKernel m (2 * t) (p.1 - p.2)) (ν.prod ν) := by
    refine (integrable_const ((4 * Real.pi * (2 * t)) ^ (-(m : ℝ) / 2))).mono'
      ((continuous_euclideanHeatKernel m (2 * t)).comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (euclideanHeatKernel_nonneg m ht2 _)]
    exact euclideanHeatKernel_le m ht2 _
  have hnn_rhs : 0 ≤ᵐ[ν.prod ν] fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      euclideanHeatKernel m (2 * t) (p.1 - p.2) :=
    Eventually.of_forall fun _ ↦ euclideanHeatKernel_nonneg m ht2 _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs hnn_lhs,
    ← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_rhs]
  congr 1
  simpa only [sq, two_mul] using
    (integral_euclideanHeatConv_mul_eq_double m ν ht ht).trans
      (integral_prod _ (by simpa only [two_mul] using hint_rhs)).symm

private lemma integral_euclideanHeatConv_mul_eq_charFun (m : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ z : EuclideanSpace ℝ (Fin m),
        euclideanHeatConv m μ a z * euclideanHeatConv m μ b z) =
      (2 * Real.pi) ^ (-(m : ℝ)) *
        ∫ η : EuclideanSpace ℝ (Fin m),
          ‖charFun μ η‖ ^ 2 * Real.exp (-(a + b) * ‖η‖ ^ 2) := by
  have hab : 0 < a + b := add_pos ha hb
  have hpl := integral_charFun_norm_sq_mul_exp_eq μ hab
  rw [finrank_euclideanSpace_fin] at hpl
  rw [integral_euclideanHeatConv_mul_eq_double m μ ha hb, hpl, ← mul_assoc]
  have hpref : (2 * Real.pi) ^ (-(m : ℝ)) * (Real.pi / (a + b)) ^ ((m : ℝ) / 2) =
      (4 * Real.pi * (a + b)) ^ (-(m : ℝ) / 2) := by
    have h2pi : (2 * Real.pi) ^ (-(m : ℝ)) =
        ((2 * Real.pi) ^ (2 : ℝ)) ^ (-(m : ℝ) / 2) := by
      rw [← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hsq : (2 * Real.pi) ^ (2 : ℝ) = 4 * Real.pi ^ 2 := by
      rw [Real.rpow_two]; ring
    have hdiv : (Real.pi / (a + b)) ^ ((m : ℝ) / 2) =
        ((a + b) / Real.pi) ^ (-(m : ℝ) / 2) := by
      have hinv : ((a + b) / Real.pi)⁻¹ = Real.pi / (a + b) := inv_div _ _
      rw [← hinv, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1; ring
    rw [h2pi, hsq, hdiv, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    have hpi_ne := Real.pi_ne_zero
    field_simp
  rw [hpref, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  unfold euclideanHeatKernel
  exact MeasureTheory.integral_const_mul ((4 * Real.pi * (a + b)) ^ (-(m : ℝ) / 2)) _

private lemma integrable_charFun_norm_sq_mul_exp (m : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ]
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun η : EuclideanSpace ℝ (Fin m) ↦
      ‖charFun μ η‖ ^ 2 * Real.exp (-c * ‖η‖ ^ 2)) volume := by
  have hb_re : 0 < (c : ℂ).re := by simp [hc]
  have hfg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin m)) hb_re 0 0
  have heq : (fun η : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-c * ‖η‖ ^ 2)) =
      fun η ↦ (Complex.exp (-(c : ℂ) * (‖η‖ : ℂ) ^ 2 +
        0 * ⟪(0 : EuclideanSpace ℝ (Fin m)), η⟫)).re := by
    ext η
    have harg : -(c : ℂ) * (‖η‖ : ℂ) ^ 2 + 0 * ⟪(0 : EuclideanSpace ℝ (Fin m)), η⟫ =
        ((-c * ‖η‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hg : Integrable (fun η : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (-c * ‖η‖ ^ 2)) volume := heq ▸ hfg.re
  have hm : AEStronglyMeasurable (fun η : EuclideanSpace ℝ (Fin m) ↦
      ‖charFun μ η‖ ^ 2 * Real.exp (-c * ‖η‖ ^ 2)) volume :=
    (((measurable_charFun (μ := μ)).norm.pow_const 2).mul (by fun_prop)).aestronglyMeasurable
  refine (hg.const_mul (μ.real univ ^ 2)).mono' hm (Eventually.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le η) 2) (Real.exp_pos _).le

private lemma lintegral_euclideanHeatConv_diff_sq_eq_charFun (m : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ z : EuclideanSpace ℝ (Fin m),
        ENNReal.ofReal ((euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2)) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ))) *
        ∫⁻ η : EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal (‖charFun μ η‖ ^ 2 *
            (Real.exp (-t * ‖η‖ ^ 2) - Real.exp (-2 * t * ‖η‖ ^ 2)) ^ 2) := by
  have ht2 : 0 < 2 * t := by positivity
  let f11 : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun z ↦ euclideanHeatConv m μ t z * euclideanHeatConv m μ t z
  let f12 : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun z ↦ euclideanHeatConv m μ t z * euclideanHeatConv m μ (2 * t) z
  let f22 : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun z ↦ euclideanHeatConv m μ (2 * t) z * euclideanHeatConv m μ (2 * t) z
  have hi11 : Integrable f11 volume := integrable_euclideanHeatConv_mul m μ ht ht
  have hi12 : Integrable f12 volume := integrable_euclideanHeatConv_mul m μ ht ht2
  have hi22 : Integrable f22 volume := integrable_euclideanHeatConv_mul m μ ht2 ht2
  have hdiff_eq : (fun z : EuclideanSpace ℝ (Fin m) ↦
        (euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2) =
      fun z ↦ (f11 z - 2 * f12 z) + f22 z :=
    funext fun z ↦ by dsimp [f11, f12, f22]; ring
  have hdiff_int : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      (euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2) volume := by
    rw [hdiff_eq]
    exact (hi11.sub (hi12.const_mul 2)).add hi22
  have hdiff_nn : 0 ≤ᵐ[volume] fun z : EuclideanSpace ℝ (Fin m) ↦
      (euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2 :=
    Eventually.of_forall fun _ ↦ sq_nonneg _
  let g2 : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun η ↦ ‖charFun μ η‖ ^ 2 * Real.exp (-(2 * t) * ‖η‖ ^ 2)
  let g3 : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun η ↦ ‖charFun μ η‖ ^ 2 * Real.exp (-(3 * t) * ‖η‖ ^ 2)
  let g4 : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun η ↦ ‖charFun μ η‖ ^ 2 * Real.exp (-(4 * t) * ‖η‖ ^ 2)
  have hc2 : Integrable g2 volume :=
    integrable_charFun_norm_sq_mul_exp m μ (c := 2 * t) (by positivity)
  have hc3 : Integrable g3 volume :=
    integrable_charFun_norm_sq_mul_exp m μ (c := 3 * t) (by positivity)
  have hc4 : Integrable g4 volume :=
    integrable_charFun_norm_sq_mul_exp m μ (c := 4 * t) (by positivity)
  have hcf_eq : (fun η : EuclideanSpace ℝ (Fin m) ↦
        ‖charFun μ η‖ ^ 2 * (Real.exp (-t * ‖η‖ ^ 2) - Real.exp (-2 * t * ‖η‖ ^ 2)) ^ 2) =
      fun η ↦ (g2 η - 2 * g3 η) + g4 η := by
    ext η
    dsimp [g2, g3, g4]
    have he2 : Real.exp (-t * ‖η‖ ^ 2) * Real.exp (-t * ‖η‖ ^ 2) =
        Real.exp (-(2 * t) * ‖η‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (-t * ‖η‖ ^ 2) * Real.exp (-2 * t * ‖η‖ ^ 2) =
        Real.exp (-(3 * t) * ‖η‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have he4 : Real.exp (-2 * t * ‖η‖ ^ 2) * Real.exp (-2 * t * ‖η‖ ^ 2) =
        Real.exp (-(4 * t) * ‖η‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖charFun μ η‖ ^ 2 * (Real.exp (-t * ‖η‖ ^ 2) - Real.exp (-2 * t * ‖η‖ ^ 2)) ^ 2
        = ‖charFun μ η‖ ^ 2 *
            (Real.exp (-t * ‖η‖ ^ 2) * Real.exp (-t * ‖η‖ ^ 2) -
              2 * (Real.exp (-t * ‖η‖ ^ 2) * Real.exp (-2 * t * ‖η‖ ^ 2)) +
              Real.exp (-2 * t * ‖η‖ ^ 2) * Real.exp (-2 * t * ‖η‖ ^ 2)) := by ring
      _ = (‖charFun μ η‖ ^ 2 * Real.exp (-(2 * t) * ‖η‖ ^ 2) -
            2 * (‖charFun μ η‖ ^ 2 * Real.exp (-(3 * t) * ‖η‖ ^ 2))) +
            ‖charFun μ η‖ ^ 2 * Real.exp (-(4 * t) * ‖η‖ ^ 2) := by
          rw [he2, he3, he4]; ring
  have hcf_int : Integrable (fun η : EuclideanSpace ℝ (Fin m) ↦
      ‖charFun μ η‖ ^ 2 * (Real.exp (-t * ‖η‖ ^ 2) - Real.exp (-2 * t * ‖η‖ ^ 2)) ^ 2) volume := by
    rw [hcf_eq]
    exact (hc2.sub (hc3.const_mul 2)).add hc4
  have hcf_nn : 0 ≤ᵐ[volume] fun η : EuclideanSpace ℝ (Fin m) ↦
      ‖charFun μ η‖ ^ 2 * (Real.exp (-t * ‖η‖ ^ 2) - Real.exp (-2 * t * ‖η‖ ^ 2)) ^ 2 :=
    Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hboch : (∫ z : EuclideanSpace ℝ (Fin m),
        (euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2) =
      (2 * Real.pi) ^ (-(m : ℝ)) *
        ∫ η : EuclideanSpace ℝ (Fin m),
          ‖charFun μ η‖ ^ 2 * (Real.exp (-t * ‖η‖ ^ 2) - Real.exp (-2 * t * ‖η‖ ^ 2)) ^ 2 := by
    have lhs_split : (∫ z, (f11 z - 2 * f12 z) + f22 z) =
        (∫ z, f11 z) - 2 * (∫ z, f12 z) + ∫ z, f22 z := by
      have h1 : Integrable (fun z ↦ f11 z - 2 * f12 z) volume := hi11.sub (hi12.const_mul 2)
      have h2 : Integrable (fun z ↦ 2 * f12 z) volume := hi12.const_mul 2
      rw [integral_add h1 hi22, integral_sub hi11 h2, MeasureTheory.integral_const_mul]
    have rhs_split : (∫ η, (g2 η - 2 * g3 η) + g4 η) =
        (∫ η, g2 η) - 2 * (∫ η, g3 η) + ∫ η, g4 η := by
      have h1 : Integrable (fun η ↦ g2 η - 2 * g3 η) volume := hc2.sub (hc3.const_mul 2)
      have h2 : Integrable (fun η ↦ 2 * g3 η) volume := hc3.const_mul 2
      rw [integral_add h1 hc4, integral_sub hc2 h2, MeasureTheory.integral_const_mul]
    rw [hdiff_eq, lhs_split, hcf_eq, rhs_split]
    have e11 : (∫ z, f11 z) = (2 * Real.pi) ^ (-(m : ℝ)) * ∫ η, g2 η := by
      simpa only [f11, g2, show -(t + t) = -(2 * t) by ring] using
        integral_euclideanHeatConv_mul_eq_charFun m μ ht ht
    have e12 : (∫ z, f12 z) = (2 * Real.pi) ^ (-(m : ℝ)) * ∫ η, g3 η := by
      simpa only [f12, g3, show -(t + 2 * t) = -(3 * t) by ring] using
        integral_euclideanHeatConv_mul_eq_charFun m μ ht ht2
    have e22 : (∫ z, f22 z) = (2 * Real.pi) ^ (-(m : ℝ)) * ∫ η, g4 η := by
      simpa only [f22, g4, show -(2 * t + 2 * t) = -(4 * t) by ring] using
        integral_euclideanHeatConv_mul_eq_charFun m μ ht2 ht2
    rw [e11, e12, e22]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int hdiff_nn, hboch,
    ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
    ofReal_integral_eq_lintegral_ofReal hcf_int hcf_nn]

/-! ### 3. Frequency and physical scale-subordination bounds -/

private lemma lintegral_rpow_mul_exp_diff_sq_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (r : ℝ) (hr : 0 ≤ r) :
    (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-α - 1) * (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2)) ≤
      ENNReal.ofReal ((1 + α⁻¹) * r ^ α) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [Real.zero_rpow hα0.ne']
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) r⁻¹ ∪ Ioi r⁻¹ :=
    (Ioc_union_Ioi_eq_Ioi (inv_nonneg.mpr hr_pos.le)).symm
  have hlow : (∫⁻ t in Ioc (0 : ℝ) r⁻¹,
        ENNReal.ofReal (t ^ (-α - 1) * (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2)) ≤
      ENNReal.ofReal (r ^ α) := by
    have hpt : ∀ t ∈ Ioc (0 : ℝ) r⁻¹,
        ENNReal.ofReal (t ^ (-α - 1) * (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2) ≤
          ENNReal.ofReal (r ^ (α + 1)) := fun t ht ↦ by
      have ht_pos : 0 < t := ht.1
      have ht_le : t ≤ r⁻¹ := ht.2
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiff_nn : 0 ≤ Real.exp (-t * r) - Real.exp (-2 * t * r) := by
        have hle_exp : Real.exp (-2 * t * r) ≤ Real.exp (-t * r) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith
      have hdiff_le : Real.exp (-t * r) - Real.exp (-2 * t * r) ≤ t * r := by
        have hfac : Real.exp (-t * r) - Real.exp (-2 * t * r) =
            Real.exp (-t * r) * (1 - Real.exp (-t * r)) := by
          have : -2 * t * r = -t * r + (-t * r) := by ring
          rw [this, Real.exp_add]; ring
        have h1 : 1 - Real.exp (-t * r) ≤ t * r := by
          linarith [Real.add_one_le_exp (-t * r)]
        have h2 : Real.exp (-t * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h1_nn : 0 ≤ 1 - Real.exp (-t * r) := sub_nonneg.mpr h2
        rw [hfac]
        exact (mul_le_mul_of_nonneg_right h2 h1_nn).trans (by linarith)
      have hsq_le : (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2 ≤ t ^ 2 * r ^ 2 := by
        calc (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2
            ≤ (t * r) ^ 2 := pow_le_pow_left₀ hdiff_nn hdiff_le 2
          _ = t ^ 2 * r ^ 2 := mul_pow t r 2
      calc t ^ (-α - 1) * (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2
          ≤ t ^ (-α - 1) * (t ^ 2 * r ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg ht_pos.le _)
        _ = (t ^ (-α - 1) * t ^ (2 : ℝ)) * r ^ 2 := by rw [Real.rpow_two]; ring
        _ = t ^ (1 - α) * r ^ 2 := by
            rw [← Real.rpow_add ht_pos]; congr 2; ring
        _ ≤ (r⁻¹) ^ (1 - α) * r ^ 2 :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow ht_pos.le ht_le (by linarith)) (sq_nonneg r)
        _ = r ^ (α + 1) := by
            rw [Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le,
              ← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]
            congr 1; push_cast; ring
    calc (∫⁻ t in Ioc (0 : ℝ) r⁻¹,
          ENNReal.ofReal (t ^ (-α - 1) * (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2))
        ≤ ∫⁻ _ in Ioc (0 : ℝ) r⁻¹, ENNReal.ofReal (r ^ (α + 1)) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal (r ^ (α + 1)) * volume (Ioc (0 : ℝ) r⁻¹) := setLIntegral_const _ _
      _ = ENNReal.ofReal (r ^ α) := by
          rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _)]
          congr 1
          have hr_inv : r⁻¹ = r ^ (-1 : ℝ) := (Real.rpow_neg_one r).symm
          rw [hr_inv, ← Real.rpow_add hr_pos]
          congr 1; ring
  have hhigh : (∫⁻ t in Ioi r⁻¹,
        ENNReal.ofReal (t ^ (-α - 1) * (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2)) ≤
      ENNReal.ofReal (α⁻¹ * r ^ α) := by
    have hpt : ∀ t ∈ Ioi r⁻¹,
        ENNReal.ofReal (t ^ (-α - 1) * (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2) ≤
          ENNReal.ofReal (t ^ (-α - 1)) := fun t ht ↦ by
      have ht_pos : 0 < t := (inv_pos.mpr hr_pos).trans ht
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 ≤ Real.exp (-t * r) - Real.exp (-2 * t * r) := by
        have hle_exp : Real.exp (-2 * t * r) ≤ Real.exp (-t * r) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith
      have h2 : Real.exp (-t * r) - Real.exp (-2 * t * r) ≤ 1 := by
        have hexp_le : Real.exp (-t * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hexp2_pos : 0 < Real.exp (-2 * t * r) := Real.exp_pos _
        linarith
      have hsq_le : (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2 ≤ 1 := by
        calc (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2
            ≤ 1 ^ 2 := pow_le_pow_left₀ h1 h2 2
          _ = 1 := one_pow 2
      exact (mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg ht_pos.le _)).trans_eq (mul_one _)
    have hlt_neg : -α - 1 < -1 := by linarith
    have hr_inv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
    have hint_tail : IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1)) (Ioi r⁻¹) :=
      integrableOn_Ioi_rpow_of_lt hlt_neg hr_inv_pos
    have hnn_tail : 0 ≤ᵐ[volume.restrict (Ioi r⁻¹)] fun t : ℝ ↦ t ^ (-α - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (hr_inv_pos.trans ht).le _
    calc (∫⁻ t in Ioi r⁻¹,
          ENNReal.ofReal (t ^ (-α - 1) * (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2))
        ≤ ∫⁻ t in Ioi r⁻¹, ENNReal.ofReal (t ^ (-α - 1)) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = ENNReal.ofReal (∫ t in Ioi r⁻¹, t ^ (-α - 1)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_tail hnn_tail).symm
      _ = ENNReal.ofReal (α⁻¹ * r ^ α) := by
          congr 1
          rw [integral_Ioi_rpow_of_lt hlt_neg hr_inv_pos]
          have hexp_s : -α - 1 + 1 = -α := by ring
          rw [hexp_s, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, neg_neg]
          have hα_ne := hα0.ne'
          field_simp
  calc (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-α - 1) * (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2))
      = (∫⁻ t in Ioc (0 : ℝ) r⁻¹,
          ENNReal.ofReal (t ^ (-α - 1) * (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2)) +
        ∫⁻ t in Ioi r⁻¹,
          ENNReal.ofReal (t ^ (-α - 1) * (Real.exp (-t * r) - Real.exp (-2 * t * r)) ^ 2) := by
        rw [hsplit]
        exact lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)
    _ ≤ ENNReal.ofReal (r ^ α) + ENNReal.ofReal (α⁻¹ * r ^ α) := add_le_add hlow hhigh
    _ = ENNReal.ofReal ((1 + α⁻¹) * r ^ α) := by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg hr_pos.le _) (by positivity)]
        congr 1; ring

private lemma lintegral_rpow_mul_exp_neg_mul_Ioi_eq' {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r * t))) =
      ENNReal.ofReal (Real.Gamma a) * (ENNReal.ofReal r) ^ (-a) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ha)]
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos ha)).ne']
    by_contra hne
    have hlt_top : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1)) < ⊤ :=
      lt_top_iff_ne_top.mpr hne
    have hm : AEMeasurable (fun t : ℝ ↦ t ^ (a - 1)) (volume.restrict (Ioi (0 : ℝ))) :=
      (ContinuousOn.aestronglyMeasurable
        (fun t ht ↦ (Real.continuousAt_rpow_const t (a - 1)
          (Or.inl (mem_Ioi.mp ht).ne')).continuousWithinAt)
        measurableSet_Ioi).aemeasurable
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1)) (Ioi (0 : ℝ)) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · exact hlt_top
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (mem_Ioi.mp ht).le _
    exact not_integrableOn_Ioi_rpow (a - 1) hint
  · have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr_pos
    have hval_pos : 0 < (1 / r) ^ a * Real.Gamma a :=
      mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hr_pos) a) (Real.Gamma_pos_of_pos ha)
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi (0 : ℝ)) := by
      by_contra hni
      have h0 : ∫ t : ℝ in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-(r * t)) = 0 :=
        MeasureTheory.integral_undef hni
      linarith
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hval,
      one_div, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, mul_comm,
      ENNReal.ofReal_mul (Real.Gamma_pos_of_pos ha).le, ENNReal.ofReal_rpow_of_pos hr_pos]

private lemma lintegral_rpow_neg_mul_exp_neg_div_Ioi_eq' {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-a - 1) * Real.exp (-(r / t))) =
      ENNReal.ofReal (Real.Gamma a) * (ENNReal.ofReal r) ^ (-a) := by
  have himg : Inv.inv '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ inv_pos.mpr hy,
      fun hx ↦ ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt Inv.inv (-(u ^ 2)⁻¹) (Ioi (0 : ℝ)) u :=
    fun u hu ↦ (hasDerivAt_inv (mem_Ioi.mp hu).ne').hasDerivWithinAt
  have hinj : InjOn Inv.inv (Ioi (0 : ℝ)) := inv_injective.injOn
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-a - 1) * Real.exp (-(r / t)))
  calc ∫⁻ t in Ioi (0 : ℝ), g t
      = ∫⁻ t in Inv.inv '' Ioi (0 : ℝ), g t := by rw [himg]
    _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (|-(u ^ 2)⁻¹|) * g u⁻¹ :=
        lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj g
    _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (a - 1) * Real.exp (-(r * u))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hu_pos : 0 < u := mem_Ioi.mp hu
        simp only [g, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu_pos)),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg u)), div_inv_eq_mul]
        congr 1
        rw [Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le]
        have hsq : (u ^ 2)⁻¹ = u ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu_pos.le]
          norm_num
        rw [hsq, ← mul_assoc, ← Real.rpow_add hu_pos]
        congr 2; ring
    _ = ENNReal.ofReal (Real.Gamma a) * (ENNReal.ofReal r) ^ (-a) :=
        lintegral_rpow_mul_exp_neg_mul_Ioi_eq' ha hr

/-- **Frequency `charFun` difference scale-subordination inequality**: for `0 < α < 1` and any
finite Borel measure `μ` on `EuclideanSpace ℝ (Fin m)`, integrating `(μ * K_t - μ * K_{2 t}) ^ 2`
against `(1 / 2) * t ^ (-α - 1)` on `(0, ∞)` is bounded by a finite constant multiple of
`∫⁻ η, ‖charFun μ η‖ₑ ^ 2 * ‖η‖ₑ ^ (2 * α)`. -/
theorem lintegral_euclideanHeatConv_diff_sq_subordination_le (m : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-α - 1)) *
          ∫⁻ z : EuclideanSpace ℝ (Fin m),
            ENNReal.ofReal
              ((euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (2 * Real.pi) ^ (-(m : ℝ)) * (1 + α⁻¹)) *
        ∫⁻ η : EuclideanSpace ℝ (Fin m), ‖charFun μ η‖ₑ ^ 2 * ‖η‖ₑ ^ (2 * α) := by
  let Φ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun t η ↦
    ENNReal.ofReal (‖charFun μ η‖ ^ 2 *
      (t ^ (-α - 1) * (Real.exp (-t * ‖η‖ ^ 2) - Real.exp (-2 * t * ‖η‖ ^ 2)) ^ 2))
  have hmΦ : Measurable (Function.uncurry Φ) := by
    have hc_cf : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ ‖charFun μ q.2‖ ^ 2 :=
      ((measurable_charFun (μ := μ)).norm.pow_const 2).comp measurable_snd
    have hm_exp : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦
        q.1 ^ (-α - 1) * (Real.exp (-q.1 * ‖q.2‖ ^ 2) - Real.exp (-2 * q.1 * ‖q.2‖ ^ 2)) ^ 2 := by
      have hm_r : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ ‖q.2‖ ^ 2 :=
        (measurable_snd.norm.pow_const 2)
      have hm_e1 : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦
          Real.exp (-q.1 * ‖q.2‖ ^ 2) :=
        Real.continuous_exp.measurable.comp (measurable_fst.neg.mul hm_r)
      have hm_e2 : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦
          Real.exp (-2 * q.1 * ‖q.2‖ ^ 2) :=
        Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_fst).mul hm_r)
      exact (measurable_fst.pow_const _).mul ((hm_e1.sub hm_e2).pow_const 2)
    exact ENNReal.measurable_ofReal.comp (hc_cf.mul hm_exp)
  have hstep1 : (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-α - 1)) *
          ∫⁻ z : EuclideanSpace ℝ (Fin m),
            ENNReal.ofReal
              ((euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2)) =
      ENNReal.ofReal ((1 / 2 : ℝ) * (2 * Real.pi) ^ (-(m : ℝ))) *
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ η : EuclideanSpace ℝ (Fin m), Φ t η := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [lintegral_euclideanHeatConv_diff_sq_eq_charFun m μ ht, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 2 : ℝ) * t ^ (-α - 1)),
      show (1 / 2 : ℝ) * t ^ (-α - 1) * (2 * Real.pi) ^ (-(m : ℝ)) =
        ((1 / 2 : ℝ) * (2 * Real.pi) ^ (-(m : ℝ))) * t ^ (-α - 1) by ring,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(m : ℝ))),
      mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun η ↦ ?_
    dsimp [Φ]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    congr 1; ring
  rw [hstep1, lintegral_lintegral_swap hmΦ.aemeasurable]
  have hinner_η : ∀ η : EuclideanSpace ℝ (Fin m),
      (∫⁻ t in Ioi (0 : ℝ), Φ t η) ≤
        ENNReal.ofReal (1 + α⁻¹) * (‖charFun μ η‖ₑ ^ 2 * ‖η‖ₑ ^ (2 * α)) := fun η ↦ by
    have hpull : (∫⁻ t in Ioi (0 : ℝ), Φ t η) =
        ENNReal.ofReal (‖charFun μ η‖ ^ 2) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
            (t ^ (-α - 1) * (Real.exp (-t * ‖η‖ ^ 2) - Real.exp (-2 * t * ‖η‖ ^ 2)) ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp [Φ]
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    rw [hpull]
    have hcf_sq : ENNReal.ofReal (‖charFun μ η‖ ^ 2) = ‖charFun μ η‖ₑ ^ 2 := by
      rw [sq, sq, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    have hrpow_η : ENNReal.ofReal ((‖η‖ ^ 2) ^ α) = ‖η‖ₑ ^ (2 * α) := by
      by_cases hη : η = 0
      · simp [hη, Real.zero_rpow hα0.ne', ENNReal.zero_rpow_of_pos (by positivity : 0 < 2 * α)]
      · have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
        rw [← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul hη_pos.le,
          show ((2 : ℕ) : ℝ) * α = 2 * α by push_cast; rfl,
          ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hη_pos]
    calc ENNReal.ofReal (‖charFun μ η‖ ^ 2) *
          (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
            (t ^ (-α - 1) * (Real.exp (-t * ‖η‖ ^ 2) - Real.exp (-2 * t * ‖η‖ ^ 2)) ^ 2))
        ≤ ‖charFun μ η‖ₑ ^ 2 * ENNReal.ofReal ((1 + α⁻¹) * (‖η‖ ^ 2) ^ α) := by
          rw [hcf_sq]
          exact mul_le_mul_right
            (lintegral_rpow_mul_exp_diff_sq_le hα0 hα1 (‖η‖ ^ 2) (sq_nonneg _)) _
      _ = ENNReal.ofReal (1 + α⁻¹) * (‖charFun μ η‖ₑ ^ 2 * ‖η‖ₑ ^ (2 * α)) := by
          rw [ENNReal.ofReal_mul (by positivity), hrpow_η]
          ring
  calc ENNReal.ofReal ((1 / 2 : ℝ) * (2 * Real.pi) ^ (-(m : ℝ))) *
        (∫⁻ η : EuclideanSpace ℝ (Fin m), ∫⁻ t in Ioi (0 : ℝ), Φ t η)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (2 * Real.pi) ^ (-(m : ℝ))) *
          ∫⁻ η : EuclideanSpace ℝ (Fin m),
            ENNReal.ofReal (1 + α⁻¹) * (‖charFun μ η‖ₑ ^ 2 * ‖η‖ₑ ^ (2 * α)) := by
        gcongr with η
        exact hinner_η η
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * (2 * Real.pi) ^ (-(m : ℝ)) * (1 + α⁻¹)) *
          ∫⁻ η : EuclideanSpace ℝ (Fin m), ‖charFun μ η‖ₑ ^ 2 * ‖η‖ₑ ^ (2 * α) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]

/-- **Physical quadratic heat-convolution Riesz-energy subordination identity**: for any finite
Borel measure `ν` on `EuclideanSpace ℝ (Fin m)` and `0 < m - 2 * α`, integrating `(ν * K_t) ^ 2`
against `(1 / 2) * t ^ (α - 1)` on `(0, ∞)` equals an explicit positive constant multiple of
`rieszEnergy (m - 2 * α) ν`. -/
theorem lintegral_euclideanHeatConv_sq_subordination_eq {m : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure ν]
    {α : ℝ} (hβ_pos : 0 < (m : ℝ) - 2 * α) :
    let β : ℝ := (m : ℝ) - 2 * α
    (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (α - 1)) *
          ∫⁻ z : EuclideanSpace ℝ (Fin m), ENNReal.ofReal ((euclideanHeatConv m ν t z) ^ 2)) =
      ENNReal.ofReal ((1 / 2 : ℝ) * (8 * Real.pi) ^ (-(m : ℝ) / 2) *
          (8 : ℝ) ^ (β / 2) * Real.Gamma (β / 2)) *
        rieszEnergy β ν := by
  intro β
  have ha2 : 0 < β / 2 := by dsimp [β] at *; linarith
  let Ψ : ℝ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
    fun t p ↦ ENNReal.ofReal (t ^ (-(β / 2) - 1) * Real.exp (-((‖p.1 - p.2‖ ^ 2 / 8) / t)))
  have hmΨ : Measurable (Function.uncurry Ψ) := by
    refine ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const _).mul ?_)
    refine Real.continuous_exp.measurable.comp ?_
    have hm_diff : Measurable fun q : ℝ ×
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ↦ ‖q.2.1 - q.2.2‖ ^ 2 / 8 :=
      (((measurable_fst.comp measurable_snd).sub
        (measurable_snd.comp measurable_snd)).norm.pow_const 2).div_const 8
    exact (hm_diff.div measurable_fst).neg
  have hstep1 : (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (α - 1)) *
          ∫⁻ z : EuclideanSpace ℝ (Fin m), ENNReal.ofReal ((euclideanHeatConv m ν t z) ^ 2)) =
      ENNReal.ofReal ((1 / 2 : ℝ) * (8 * Real.pi) ^ (-(m : ℝ) / 2)) *
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ p, Ψ t p ∂(ν.prod ν) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [lintegral_euclideanHeatConv_sq_eq_double m ν ht,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p ↦ ?_
    dsimp [Ψ]
    rw [euclideanHeatKernel_def, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h8pi : (4 * Real.pi * (2 * t)) ^ (-(m : ℝ) / 2) =
        (8 * Real.pi) ^ (-(m : ℝ) / 2) * t ^ (-(m : ℝ) / 2) := by
      rw [show 4 * Real.pi * (2 * t) = (8 * Real.pi) * t by ring,
        Real.mul_rpow (by positivity) ht.le]
    have hexp_t : t ^ (α - 1) * t ^ (-(m : ℝ) / 2) = t ^ (-(β / 2) - 1) := by
      rw [← Real.rpow_add ht]; congr 1; dsimp [β]; ring
    have hexp_e : -‖p.1 - p.2‖ ^ 2 / (4 * (2 * t)) = -((‖p.1 - p.2‖ ^ 2 / 8) / t) := by ring
    rw [h8pi, hexp_e]
    calc (1 / 2 : ℝ) * t ^ (α - 1) *
          ((8 * Real.pi) ^ (-(m : ℝ) / 2) * t ^ (-(m : ℝ) / 2) *
            Real.exp (-((‖p.1 - p.2‖ ^ 2 / 8) / t)))
        = (1 / 2 : ℝ) * (8 * Real.pi) ^ (-(m : ℝ) / 2) *
            (t ^ (α - 1) * t ^ (-(m : ℝ) / 2)) *
            Real.exp (-((‖p.1 - p.2‖ ^ 2 / 8) / t)) := by ring
      _ = (1 / 2 : ℝ) * (8 * Real.pi) ^ (-(m : ℝ) / 2) *
            (t ^ (-(β / 2) - 1) * Real.exp (-((‖p.1 - p.2‖ ^ 2 / 8) / t))) := by
          rw [hexp_t]; ring
  rw [hstep1, lintegral_lintegral_swap hmΨ.aemeasurable, rieszEnergy_eq_lintegral_prod,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p ↦ ?_
  dsimp [Ψ]
  rw [lintegral_rpow_neg_mul_exp_neg_div_Ioi_eq' ha2 (by positivity)]
  have hp_rpow : (ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 / 8)) ^ (-(β / 2)) =
      ENNReal.ofReal ((8 : ℝ) ^ (β / 2)) * edist p.1 p.2 ^ (-β) := by
    have hdiv : ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 / 8) =
        ENNReal.ofReal ((8 : ℝ)⁻¹) * edist p.1 p.2 ^ (2 : ℝ) := by
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), sq,
        ENNReal.ofReal_mul (norm_nonneg _), ← dist_eq_norm, ← edist_dist, ← sq,
        ENNReal.rpow_two]
    have h8 : (ENNReal.ofReal ((8 : ℝ)⁻¹)) ^ (-(β / 2)) = ENNReal.ofReal ((8 : ℝ) ^ (β / 2)) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
      congr 1
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
    rw [hdiv, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
      (by rw [ENNReal.rpow_two]; exact ENNReal.pow_ne_top (edist_ne_top p.1 p.2)),
      h8, ← ENNReal.rpow_mul]
    congr 2; ring
  rw [hp_rpow, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

end MeasureTheory
