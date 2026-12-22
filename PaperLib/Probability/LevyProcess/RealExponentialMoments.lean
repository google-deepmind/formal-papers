module

public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
public import Mathlib.Probability.Moments.Basic

import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.Moments.Basic

/-!
# One-Dimensional Lévy–Khintchine Representation and Real Exponential Moments

Establishes the canonical one-dimensional Lévy–Khintchine theory on $\mathbb{R}$ relative to the
unit-ball truncation $x \mapsto x \mathbf{1}_{\{|x| \le 1\}}$, exact distributional
specializations, and Sato's exponential-moment characterization and moment/cumulant generating
function identities (Sato Theorems 25.3 and 25.17):

1. **Canonical 1D isometry and unit-ball triplets** (`ProbabilityTheory.realEquivEuc1`,
   `ProbabilityTheory.RealLevyTriplet`, `ProbabilityTheory.RealLevyTriplet.toLevyTriplet`,
   `ProbabilityTheory.RealLevyTriplet.ofLevyTriplet`,
   `ProbabilityTheory.RealLevyTriplet.equivLevyTriplet`): explicit bijection between
   unit-ball 1D triplets and `LevyTriplet 1`, driven by the truncation-difference bound
   `ProbabilityTheory.abs_div_one_add_sq_sub_indicator_le`.
2. **One-dimensional Lévy–Khintchine representation** (`ProbabilityTheory.realLevyExponent`,
   `ProbabilityTheory.realLevyMeasure`, `ProbabilityTheory.charFun_realLevyMeasure`,
   `ProbabilityTheory.existsUnique_realLevyTriplet_of_isInfinitelyDivisible`,
   `ProbabilityTheory.RealLevyTriplet.ofInfinitelyDivisible`): pushforward identification,
   uniqueness, and existence for every infinitely divisible probability measure on $\mathbb{R}$.
3. **Exact specializations** (`ProbabilityTheory.realLevyMeasure_gaussian`,
   `ProbabilityTheory.realLevyMeasure_compoundPoisson_shift`,
   `ProbabilityTheory.realLevyMeasure_poisson_affine`): real Gaussians, shifted compound Poisson
   laws, and affine-transformed Poisson distributions.
4. **Real exponential moments and cumulants** (`ProbabilityTheory.realLevyCumulant`,
   `ProbabilityTheory.integrable_exp_mul_realLevyMeasure_iff`,
   `ProbabilityTheory.integrable_realLevyCumulantKernel_of_integrableOn`,
   `ProbabilityTheory.mgf_id_realLevyMeasure`, `ProbabilityTheory.cgf_id_realLevyMeasure`,
   `ProbabilityTheory.integrableOn_exp_mul_of_nonpos`): big-jump / small-jump factorization at
   threshold $1$, uniform second-moment approximation for bounded jumps via
   `TauCeti.tendsto_lintegral_of_rpow_bound`, and automatic positive exponential moments for
   spectrally negative laws.
5. **Non-vacuity and sharpness witnesses**: Gaussian plus negative-Dirac positive witness, an
   affine Poisson witness, and the geometric-tail discrete measure
   $\sum_{n \ge 2} 2^{-n} \delta_n$ witnessing sharpness at $p = 1$.

## Main declarations

* `ProbabilityTheory.realEquivEuc1`, `ProbabilityTheory.abs_div_one_add_sq_sub_indicator_le`,
  `ProbabilityTheory.integrable_realLevyTruncDiff`.
* `ProbabilityTheory.RealLevyTriplet`, `ProbabilityTheory.RealLevyTriplet.toLevyTriplet`,
  `ProbabilityTheory.RealLevyTriplet.ofLevyTriplet`,
  `ProbabilityTheory.RealLevyTriplet.equivLevyTriplet`.
* `ProbabilityTheory.realLevyKernel`, `ProbabilityTheory.realLevyExponent`,
  `ProbabilityTheory.realLevyMeasure`, `ProbabilityTheory.charFun_realLevyMeasure`,
  `ProbabilityTheory.isInfinitelyDivisible_realLevyMeasure`,
  `ProbabilityTheory.existsUnique_realLevyTriplet_of_isInfinitelyDivisible`,
  `ProbabilityTheory.RealLevyTriplet.ofInfinitelyDivisible`.
* `ProbabilityTheory.realLevyMeasure_gaussian`,
  `ProbabilityTheory.realLevyMeasure_compoundPoisson_shift`,
  `ProbabilityTheory.realLevyMeasure_poisson_affine`.
* `ProbabilityTheory.realLevyCumulantKernel`, `ProbabilityTheory.realLevyCumulant`,
  `ProbabilityTheory.integrable_exp_mul_realLevyMeasure_iff`,
  `ProbabilityTheory.integrable_realLevyCumulantKernel_of_integrableOn`,
  `ProbabilityTheory.mgf_id_realLevyMeasure`, `ProbabilityTheory.cgf_id_realLevyMeasure`,
  `ProbabilityTheory.integrableOn_exp_mul_of_nonpos`.
* `ProbabilityTheory.posWitnessTriplet`, `ProbabilityTheory.sharpWitnessTriplet`.

## References

* E. M. Freeburg, *Hierarchical symmetry selects log-Poisson cascades: classification,
  uniqueness, and stability*, arXiv:2604.01632 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Canonical one-dimensional Euclidean isometry -/

section RealEquivEuc1

/-- Canonical linear isometric equivalence between $\mathbb{R}$ and
`EuclideanSpace ℝ (Fin 1)`. -/
def realEquivEuc1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ ↦ x)
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    change √(∑ _ : Fin 1, ‖x‖ ^ 2) = ‖x‖
    simpa using Real.sqrt_sq_eq_abs x

/-- Defining formula for `ProbabilityTheory.realEquivEuc1`. -/
theorem realEquivEuc1_def (x : ℝ) : realEquivEuc1 x = WithLp.toLp 2 (fun _ ↦ x) := (rfl)

@[simp]
theorem realEquivEuc1_apply (x : ℝ) (i : Fin 1) : realEquivEuc1 x i = x := (rfl)

@[simp]
theorem realEquivEuc1_symm_apply (z : EuclideanSpace ℝ (Fin 1)) :
    realEquivEuc1.symm z = z 0 := (rfl)

theorem realEquivEuc1_inner (x y : ℝ) : ⟪realEquivEuc1 x, realEquivEuc1 y⟫ = x * y := by
  rw [PiLp.inner_apply]; simp [mul_comm]

@[simp]
theorem realEquivEuc1_inner_right (z : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    ⟪z, realEquivEuc1 u⟫ = z 0 * u := by
  rw [PiLp.inner_apply]; simp [mul_comm]

private lemma map_realEquivEuc1_symm_comp (ν : Measure ℝ) :
    (ν.map realEquivEuc1).map realEquivEuc1.symm = ν := by
  rw [Measure.map_map realEquivEuc1.symm.continuous.measurable realEquivEuc1.continuous.measurable,
    realEquivEuc1.symm_comp_self, Measure.map_id]

private lemma map_realEquivEuc1_comp_symm (ν : Measure (EuclideanSpace ℝ (Fin 1))) :
    (ν.map realEquivEuc1.symm).map realEquivEuc1 = ν := by
  rw [Measure.map_map realEquivEuc1.continuous.measurable realEquivEuc1.symm.continuous.measurable,
    realEquivEuc1.self_comp_symm, Measure.map_id]

end RealEquivEuc1

/-! ### One-dimensional unit-ball Lévy triplets and bridge to `LevyTriplet 1` -/

section RealLevyTripletSection

private lemma measurableSet_abs_le_one : MeasurableSet {x : ℝ | |x| ≤ 1} :=
  (isClosed_le continuous_abs continuous_const).measurableSet

private lemma measurableSet_one_lt_abs : MeasurableSet {x : ℝ | 1 < |x|} :=
  (isOpen_lt continuous_const continuous_abs).measurableSet

/-- Sharp truncation-difference bound comparing the smooth cutoff $x / (1 + x^2)$ and the closed
unit-ball cutoff $x \mathbf{1}_{|x| \le 1}$ on $\mathbb{R}$. -/
theorem abs_div_one_add_sq_sub_indicator_le (x : ℝ) :
    |x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x| ≤ min (1 : ℝ) (x ^ 2) := by
  have hden : 0 < 1 + x ^ 2 := by positivity
  by_cases hx : |x| ≤ 1
  · have hxsq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    have hmem : x ∈ {y : ℝ | |y| ≤ 1} := hx
    rw [Set.indicator_of_mem hmem, id_eq, min_eq_right hxsq]
    rw [show x / (1 + x ^ 2) - x = -(x * x ^ 2 / (1 + x ^ 2)) by
      field_simp [hden.ne']; ring, abs_neg, abs_div, abs_mul, abs_of_pos hden,
      abs_of_nonneg (sq_nonneg x)]
    calc |x| * x ^ 2 / (1 + x ^ 2)
        ≤ 1 * x ^ 2 / 1 := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hx (sq_nonneg x)) zero_lt_one (by linarith [sq_nonneg x])
      _ = x ^ 2 := by ring
  · have hx1 : 1 < |x| := not_le.mp hx
    have hxsq : 1 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    rw [Set.indicator_of_notMem hx, sub_zero, min_eq_left hxsq, abs_div, abs_of_pos hden,
      div_le_one hden]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]

/-- For every real Lévy measure $\nu$, the truncation difference
$x \mapsto x / (1 + x^2) - x \mathbf{1}_{|x| \le 1}$ is $\nu$-integrable. -/
theorem integrable_realLevyTruncDiff {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    Integrable (fun x : ℝ ↦ x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x) ν := by
  have hmeas : Measurable fun x : ℝ ↦
      x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x :=
    (measurable_id.div (measurable_const.add (measurable_id.pow_const 2))).sub
      (measurable_id.indicator measurableSet_abs_le_one)
  refine hν.integrable_min_one_norm_sq.mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  simpa only [Real.norm_eq_abs, sq_abs] using abs_div_one_add_sq_sub_indicator_le x

/-- A canonical one-dimensional Lévy characteristic triplet $(b, \sigma^2, \nu)$ on $\mathbb{R}$
relative to the closed unit-ball cutoff $x \mapsto x \mathbf{1}_{\{|x| \le 1\}}$. -/
@[ext]
structure RealLevyTriplet where
  /-- The drift parameter $b \in \mathbb{R}$ relative to $x \mapsto x \mathbf{1}_{|x| \le 1}$. -/
  drift : ℝ
  /-- The Gaussian variance parameter $\sigma^2 \ge 0$. -/
  var : ℝ
  /-- Nonnegativity of the Gaussian variance parameter. -/
  var_nonneg : 0 ≤ var
  /-- The Lévy jump intensity measure $\nu$ on $\mathbb{R}$. -/
  levyMeasure : Measure ℝ
  /-- Proof that `levyMeasure` is a Lévy measure. -/
  isLevyMeasure : IsLevyMeasure levyMeasure

namespace RealLevyTriplet

/-- Convert a one-dimensional unit-ball triplet `τ : RealLevyTriplet` to the canonical smooth
`LevyTriplet 1` on `EuclideanSpace ℝ (Fin 1)`. -/
def toLevyTriplet (τ : RealLevyTriplet) : LevyTriplet 1 where
  drift := realEquivEuc1
    (τ.drift + ∫ x, (x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x) ∂τ.levyMeasure)
  cov := Matrix.of fun _ _ ↦ τ.var
  cov_posSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j ↦ by simp) fun x ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_one]
    nlinarith [sq_nonneg (x 0), τ.var_nonneg]
  levyMeasure := τ.levyMeasure.map realEquivEuc1
  isLevyMeasure := by
    refine ⟨?_, ?_⟩
    · rw [Measure.map_apply realEquivEuc1.continuous.measurable (measurableSet_singleton 0),
        show realEquivEuc1 ⁻¹' {(0 : EuclideanSpace ℝ (Fin 1))} = {0} by
          ext x; simp [realEquivEuc1.map_eq_zero_iff],
        τ.isLevyMeasure.measure_singleton_zero]
    · rw [lintegral_map (by fun_prop) realEquivEuc1.continuous.measurable]
      simpa only [LinearIsometryEquiv.norm_map] using τ.isLevyMeasure.2

@[simp, grind =]
theorem toLevyTriplet_drift (τ : RealLevyTriplet) :
    τ.toLevyTriplet.drift = realEquivEuc1 (τ.drift +
      ∫ x, (x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x) ∂τ.levyMeasure) := (rfl)

@[simp, grind =]
theorem toLevyTriplet_cov (τ : RealLevyTriplet) :
    τ.toLevyTriplet.cov = Matrix.of fun _ _ ↦ τ.var := (rfl)

@[simp, grind =]
theorem toLevyTriplet_levyMeasure (τ : RealLevyTriplet) :
    τ.toLevyTriplet.levyMeasure = τ.levyMeasure.map realEquivEuc1 := (rfl)

/-- Convert a smooth `LevyTriplet 1` on `EuclideanSpace ℝ (Fin 1)` to a one-dimensional
unit-ball triplet `RealLevyTriplet`. -/
def ofLevyTriplet (σ : LevyTriplet 1) : RealLevyTriplet where
  drift := σ.drift 0 - ∫ x, (x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x)
    ∂(σ.levyMeasure.map realEquivEuc1.symm)
  var := σ.cov 0 0
  var_nonneg := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp σ.cov_posSemidef).2 (fun _ ↦ 1)
    simpa [dotProduct, Matrix.mulVec] using h
  levyMeasure := σ.levyMeasure.map realEquivEuc1.symm
  isLevyMeasure := by
    refine ⟨?_, ?_⟩
    · rw [Measure.map_apply realEquivEuc1.symm.continuous.measurable (measurableSet_singleton 0),
        show realEquivEuc1.symm ⁻¹' {(0 : ℝ)} = {0} by
          ext z
          exact ⟨fun h ↦ by ext i; fin_cases i; exact h,
            fun h ↦ by have hz : z = 0 := h; simp [hz]⟩,
        σ.isLevyMeasure.measure_singleton_zero]
    · rw [lintegral_map (by fun_prop) realEquivEuc1.symm.continuous.measurable]
      simpa only [LinearIsometryEquiv.norm_map] using σ.isLevyMeasure.2

@[simp, grind =]
theorem ofLevyTriplet_drift (σ : LevyTriplet 1) :
    (ofLevyTriplet σ).drift = σ.drift 0 -
      ∫ x, (x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x)
        ∂(σ.levyMeasure.map realEquivEuc1.symm) := (rfl)

@[simp, grind =]
theorem ofLevyTriplet_var (σ : LevyTriplet 1) : (ofLevyTriplet σ).var = σ.cov 0 0 := (rfl)

@[simp, grind =]
theorem ofLevyTriplet_levyMeasure (σ : LevyTriplet 1) :
    (ofLevyTriplet σ).levyMeasure = σ.levyMeasure.map realEquivEuc1.symm := (rfl)

@[simp]
theorem ofLevyTriplet_toLevyTriplet (τ : RealLevyTriplet) :
    ofLevyTriplet τ.toLevyTriplet = τ := by
  ext : 1
  · simp [map_realEquivEuc1_symm_comp]
  · simp
  · exact map_realEquivEuc1_symm_comp _

@[simp]
theorem toLevyTriplet_ofLevyTriplet (σ : LevyTriplet 1) :
    (ofLevyTriplet σ).toLevyTriplet = σ := by
  ext : 1
  · ext i; fin_cases i; simp
  · ext i j; fin_cases i; fin_cases j; rfl
  · exact map_realEquivEuc1_comp_symm _

/-- Canonical bijection between one-dimensional unit-ball triplets `RealLevyTriplet` and
smooth triplets `LevyTriplet 1`. -/
def equivLevyTriplet : RealLevyTriplet ≃ LevyTriplet 1 where
  toFun := toLevyTriplet
  invFun := ofLevyTriplet
  left_inv := ofLevyTriplet_toLevyTriplet
  right_inv := toLevyTriplet_ofLevyTriplet

@[simp]
theorem equivLevyTriplet_apply (τ : RealLevyTriplet) :
    equivLevyTriplet τ = τ.toLevyTriplet := (rfl)

@[simp]
theorem equivLevyTriplet_symm_apply (σ : LevyTriplet 1) :
    equivLevyTriplet.symm σ = ofLevyTriplet σ := (rfl)

end RealLevyTriplet

end RealLevyTripletSection

/-! ### One-dimensional Lévy–Khintchine exponent, measure, and representation -/

section RealLevyMeasureSection

private lemma norm_cexp_mul_I_sub_one_sub_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ 3 * θ ^ 2 := by
  by_cases hθ : |θ| ≤ 1
  · have h1 := Complex.norm_exp_sub_one_sub_id_le
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hθ : ‖(θ : ℂ) * Complex.I‖ ≤ 1)
    rw [show ‖(θ : ℂ) * Complex.I‖ ^ 2 = θ ^ 2 by simp [Complex.norm_real, Real.norm_eq_abs]] at h1
    nlinarith [sq_nonneg θ]
  · have hgt : 1 < |θ| := not_le.mp hθ
    have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖
        ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ + ‖(θ : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖) + |θ| :=
          add_le_add (norm_sub_le _ _) (by simp [Complex.norm_real, Real.norm_eq_abs])
      _ = 2 + |θ| := by rw [hexp, norm_one]; ring
      _ ≤ 3 * θ ^ 2 := by nlinarith [sq_abs θ]

/-- The unit-ball compensated one-dimensional Lévy–Khintchine jump kernel
$e^{i u x} - 1 - i u x \mathbf{1}_{\{|x| \le 1\}}$. -/
def realLevyKernel (u x : ℝ) : ℂ :=
  Complex.exp ((x * u : ℝ) * Complex.I) - 1 -
    ((u * Set.indicator {y : ℝ | |y| ≤ 1} id x : ℝ) : ℂ) * Complex.I

/-- Defining equation for `ProbabilityTheory.realLevyKernel`. -/
theorem realLevyKernel_def (u x : ℝ) :
    realLevyKernel u x =
      Complex.exp ((x * u : ℝ) * Complex.I) - 1 -
        ((u * Set.indicator {y : ℝ | |y| ≤ 1} id x : ℝ) : ℂ) * Complex.I := (rfl)

@[simp, grind =]
theorem realLevyKernel_zero_left (x : ℝ) : realLevyKernel 0 x = 0 := by
  simp [realLevyKernel_def]

@[simp, grind =]
theorem realLevyKernel_zero_right (u : ℝ) : realLevyKernel u 0 = 0 := by
  simp [realLevyKernel_def]

/-- Uniform domination bound for `ProbabilityTheory.realLevyKernel`. -/
theorem norm_realLevyKernel_le (u x : ℝ) :
    ‖realLevyKernel u x‖ ≤ (2 + 3 * u ^ 2) * min (1 : ℝ) (x ^ 2) := by
  by_cases hx : |x| ≤ 1
  · have hxsq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    have hmem : x ∈ {y : ℝ | |y| ≤ 1} := hx
    rw [realLevyKernel_def, Set.indicator_of_mem hmem, id_eq, min_eq_right hxsq]
    have h1 := norm_cexp_mul_I_sub_one_sub_le (x * u)
    rw [show ((u * x : ℝ) : ℂ) = ((x * u : ℝ) : ℂ) by rw [mul_comm]]
    calc ‖Complex.exp ((x * u : ℝ) * Complex.I) - 1 - ((x * u : ℝ) : ℂ) * Complex.I‖
        ≤ 3 * (x * u) ^ 2 := h1
      _ = (3 * u ^ 2) * x ^ 2 := by ring
      _ ≤ (2 + 3 * u ^ 2) * x ^ 2 := by nlinarith [sq_nonneg x]
  · have hx1 : 1 < |x| := not_le.mp hx
    have hxsq : 1 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    rw [realLevyKernel_def, Set.indicator_of_notMem hx, mul_zero, Complex.ofReal_zero,
      zero_mul, sub_zero, min_eq_left hxsq, mul_one]
    have hexp : ‖Complex.exp ((x * u : ℝ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I (x * u)
    calc ‖Complex.exp ((x * u : ℝ) * Complex.I) - 1‖
        ≤ ‖Complex.exp ((x * u : ℝ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hexp, norm_one]; norm_num
      _ ≤ 2 + 3 * u ^ 2 := by linarith [sq_nonneg u]

/-- For every real Lévy measure $\nu$ and $u \in \mathbb{R}$, `realLevyKernel u` is
$\nu$-integrable. -/
theorem integrable_realLevyKernel {ν : Measure ℝ} (hν : IsLevyMeasure ν) (u : ℝ) :
    Integrable (realLevyKernel u) ν := by
  have hmeas : Measurable (realLevyKernel u) := by
    rw [show realLevyKernel u = fun x ↦ Complex.exp ((x * u : ℝ) * Complex.I) - 1 -
        ((u * Set.indicator {y : ℝ | |y| ≤ 1} id x : ℝ) : ℂ) * Complex.I from
      funext (realLevyKernel_def u)]
    exact (by fun_prop : Measurable fun x : ℝ ↦
        Complex.exp ((x * u : ℝ) * Complex.I) - 1).sub
      ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul
        (measurable_id.indicator measurableSet_abs_le_one))).mul measurable_const)
  refine (hν.integrable_min_one_norm_sq.const_mul (2 + 3 * u ^ 2)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simpa only [Real.norm_eq_abs, sq_abs] using norm_realLevyKernel_le u x

/-- The one-dimensional unit-ball Lévy–Khintchine characteristic exponent
$\Psi_\tau(u) = i b u - \frac{1}{2}\sigma^2 u^2 + \int_{\mathbb{R}}
(e^{i u x} - 1 - i u x \mathbf{1}_{|x| \le 1})\,\mathrm{d}\nu(x)$. -/
def realLevyExponent (τ : RealLevyTriplet) (u : ℝ) : ℂ :=
  ((τ.drift * u : ℝ) : ℂ) * Complex.I - ((τ.var * u ^ 2 / 2 : ℝ) : ℂ) +
    ∫ x, realLevyKernel u x ∂τ.levyMeasure

/-- Defining equation for `ProbabilityTheory.realLevyExponent`. -/
theorem realLevyExponent_def (τ : RealLevyTriplet) (u : ℝ) :
    realLevyExponent τ u =
      ((τ.drift * u : ℝ) : ℂ) * Complex.I - ((τ.var * u ^ 2 / 2 : ℝ) : ℂ) +
        ∫ x, realLevyKernel u x ∂τ.levyMeasure := (rfl)

@[simp, grind =]
theorem realLevyExponent_zero (τ : RealLevyTriplet) : realLevyExponent τ 0 = 0 := by
  simp [realLevyExponent_def]

/-- Exact bridge between `realLevyExponent τ` and `levyKhintchineExponent τ.toLevyTriplet`. -/
theorem realLevyExponent_eq_levyKhintchineExponent (τ : RealLevyTriplet) (u : ℝ) :
    realLevyExponent τ u = levyKhintchineExponent τ.toLevyTriplet (realEquivEuc1 u) := by
  rw [levyKhintchineExponent_def, realLevyExponent_def, RealLevyTriplet.toLevyTriplet_drift,
    RealLevyTriplet.toLevyTriplet_cov, RealLevyTriplet.toLevyTriplet_levyMeasure,
    realEquivEuc1_inner]
  have hquad : (1 / 2 : ℝ) * ((realEquivEuc1 u).ofLp ⬝ᵥ
      (Matrix.of fun (_ _ : Fin 1) ↦ τ.var).mulVec (realEquivEuc1 u).ofLp) =
      τ.var * u ^ 2 / 2 := by
    simp [dotProduct, Matrix.mulVec]; ring
  have hmeas_k : AEStronglyMeasurable (levyKhintchineKernel (realEquivEuc1 u))
      (τ.levyMeasure.map realEquivEuc1) := by
    rw [show levyKhintchineKernel (realEquivEuc1 u) = fun z ↦
        Complex.exp ((⟪z, realEquivEuc1 u⟫ : ℂ) * Complex.I) - 1 -
          (((⟪z, realEquivEuc1 u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) from
      funext (levyKhintchineKernel_def _)]
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦
        Complex.exp ((⟪z, realEquivEuc1 u⟫ : ℂ) * Complex.I) - 1 -
          (((⟪z, realEquivEuc1 u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) := by
      fun_prop (disch := intro z; exact (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne')
    exact hcont.aestronglyMeasurable
  rw [hquad, integral_map realEquivEuc1.continuous.measurable.aemeasurable hmeas_k]
  let td : ℝ → ℝ := fun x ↦ x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x
  have htd_int : Integrable (fun x : ℝ ↦ ((u * td x : ℝ) : ℂ) * Complex.I) τ.levyMeasure :=
    ((integrable_realLevyTruncDiff τ.isLevyMeasure).const_mul u).ofReal.mul_const Complex.I
  have hpt : ∀ x : ℝ, levyKhintchineKernel (realEquivEuc1 u) (realEquivEuc1 x) =
      realLevyKernel u x - ((u * td x : ℝ) : ℂ) * Complex.I := fun x ↦ by
    rw [levyKhintchineKernel_def, realLevyKernel_def, realEquivEuc1_inner,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs]
    dsimp only [td]; push_cast; ring
  simp_rw [hpt]
  rw [integral_sub (integrable_realLevyKernel τ.isLevyMeasure u) htd_int, integral_mul_const,
    integral_complex_ofReal, integral_const_mul]
  push_cast; ring

/-- Inverse bridge from `levyKhintchineExponent σ` to `realLevyExponent (ofLevyTriplet σ)`. -/
theorem levyKhintchineExponent_eq_realLevyExponent (σ : LevyTriplet 1)
    (u : EuclideanSpace ℝ (Fin 1)) :
    levyKhintchineExponent σ u =
      realLevyExponent (RealLevyTriplet.ofLevyTriplet σ) (realEquivEuc1.symm u) := by
  calc levyKhintchineExponent σ u
      = levyKhintchineExponent (RealLevyTriplet.ofLevyTriplet σ).toLevyTriplet
          (realEquivEuc1 (realEquivEuc1.symm u)) := by
        rw [RealLevyTriplet.toLevyTriplet_ofLevyTriplet, realEquivEuc1.apply_symm_apply]
    _ = _ := (realLevyExponent_eq_levyKhintchineExponent _ _).symm

/-- The canonical infinitely divisible Borel probability measure on $\mathbb{R}$ associated with
a one-dimensional unit-ball triplet `τ : RealLevyTriplet`. -/
def realLevyMeasure (τ : RealLevyTriplet) : Measure ℝ :=
  (levyKhintchineSemigroup τ.toLevyTriplet 1).map realEquivEuc1.symm

/-- Defining equation for `ProbabilityTheory.realLevyMeasure`. -/
theorem realLevyMeasure_def (τ : RealLevyTriplet) :
    realLevyMeasure τ = (levyKhintchineSemigroup τ.toLevyTriplet 1).map realEquivEuc1.symm :=
  (rfl)

instance isProbabilityMeasure_realLevyMeasure (τ : RealLevyTriplet) :
    IsProbabilityMeasure (realLevyMeasure τ) :=
  (Measure.isProbabilityMeasure_map_iff
    realEquivEuc1.symm.continuous.measurable.aemeasurable).mpr inferInstance

/-- Every `realLevyMeasure τ` is infinitely divisible on $\mathbb{R}$. -/
theorem isInfinitelyDivisible_realLevyMeasure (τ : RealLevyTriplet) :
    IsInfinitelyDivisible (realLevyMeasure τ) :=
  (isInfinitelyDivisible_levyKhintchineSemigroup τ.toLevyTriplet 1).map
    realEquivEuc1.symm.toLinearEquiv.toAddMonoidHom realEquivEuc1.symm.continuous.measurable

/-- Characteristic function of `realLevyMeasure τ`: $\widehat{\mu_\tau}(u) = \exp(\Psi_\tau(u))$.
-/
theorem charFun_realLevyMeasure (τ : RealLevyTriplet) (u : ℝ) :
    charFun (realLevyMeasure τ) u = Complex.exp (realLevyExponent τ u) := by
  rw [realLevyMeasure_def, charFun_apply_real,
    integral_map realEquivEuc1.symm.continuous.measurable.aemeasurable (by fun_prop)]
  have hinner : ∀ z : EuclideanSpace ℝ (Fin 1),
      (u : ℂ) * (realEquivEuc1.symm z : ℂ) * Complex.I =
        (⟪z, realEquivEuc1 u⟫ : ℂ) * Complex.I := fun z ↦ by
    rw [realEquivEuc1_inner_right, realEquivEuc1_symm_apply]; push_cast; ring
  simp_rw [hinner]
  rw [← charFun_apply, charFun_levyKhintchineSemigroup, NNReal.coe_one, Complex.ofReal_one,
    one_mul, realLevyExponent_eq_levyKhintchineExponent]

/-- Characterization of `realLevyMeasure τ` by its characteristic function. -/
theorem realLevyMeasure_eq_of_charFun {τ : RealLevyTriplet} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hchar : ∀ u : ℝ, charFun μ u = Complex.exp (realLevyExponent τ u)) :
    μ = realLevyMeasure τ :=
  Measure.ext_of_charFun (funext fun u ↦ by rw [hchar u, charFun_realLevyMeasure])

/-- Injectivity of `ProbabilityTheory.realLevyMeasure`: distinct 1D Lévy triplets determine
distinct Borel probability measures on $\mathbb{R}$. -/
theorem realLevyMeasure_injective : Function.Injective realLevyMeasure := by
  intro τ₁ τ₂ h
  have h1 : levyKhintchineSemigroup τ₁.toLevyTriplet 1 =
      levyKhintchineSemigroup τ₂.toLevyTriplet 1 := by
    have hmap := congrArg (Measure.map realEquivEuc1) h
    simpa only [realLevyMeasure_def, map_realEquivEuc1_comp_symm] using hmap
  have htri : τ₁.toLevyTriplet = τ₂.toLevyTriplet := by
    rw [← ofInfinitelyDivisible_levyKhintchineSemigroup_one τ₁.toLevyTriplet]
    exact ofInfinitelyDivisible_eq (isInfinitelyDivisible_levyKhintchineSemigroup _ 1) h1
  exact RealLevyTriplet.equivLevyTriplet.injective htri

/-- **One-dimensional Lévy–Khintchine representation**: every infinitely divisible probability
measure on $\mathbb{R}$ is `realLevyMeasure τ` for a unique `τ : RealLevyTriplet`. -/
theorem existsUnique_realLevyTriplet_of_isInfinitelyDivisible {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) : ∃! τ : RealLevyTriplet, μ = realLevyMeasure τ := by
  have hμE : IsInfinitelyDivisible (μ.map realEquivEuc1) :=
    hμ.map realEquivEuc1.toLinearEquiv.toAddMonoidHom realEquivEuc1.continuous.measurable
  obtain ⟨σ, hσ, -⟩ := existsUnique_levyTriplet_of_isInfinitelyDivisible hμE
  refine ⟨RealLevyTriplet.ofLevyTriplet σ, ?_, fun τ' hτ' ↦ ?_⟩
  · dsimp only
    rw [realLevyMeasure_def, RealLevyTriplet.toLevyTriplet_ofLevyTriplet, ← hσ,
      map_realEquivEuc1_symm_comp]
  · exact realLevyMeasure_injective (by
      rw [← hτ', realLevyMeasure_def, RealLevyTriplet.toLevyTriplet_ofLevyTriplet, ← hσ,
        map_realEquivEuc1_symm_comp])

/-- Characterization of infinite divisibility on $\mathbb{R}$ via `RealLevyTriplet`. -/
theorem isInfinitelyDivisible_iff_existsUnique_realLevyTriplet (μ : Measure ℝ) :
    IsInfinitelyDivisible μ ↔ ∃! τ : RealLevyTriplet, μ = realLevyMeasure τ :=
  ⟨existsUnique_realLevyTriplet_of_isInfinitelyDivisible,
    fun ⟨τ, hτ, _⟩ ↦ hτ ▸ isInfinitelyDivisible_realLevyMeasure τ⟩

/-- The unique canonical one-dimensional Lévy triplet of an infinitely divisible probability
measure on $\mathbb{R}$. -/
def RealLevyTriplet.ofInfinitelyDivisible {μ : Measure ℝ} (hμ : IsInfinitelyDivisible μ) :
    RealLevyTriplet :=
  (existsUnique_realLevyTriplet_of_isInfinitelyDivisible hμ).exists.choose

/-- Recovering an infinitely divisible measure on $\mathbb{R}$ from
`RealLevyTriplet.ofInfinitelyDivisible`. -/
theorem RealLevyTriplet.ofInfinitelyDivisible_spec {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) :
    μ = realLevyMeasure (RealLevyTriplet.ofInfinitelyDivisible hμ) :=
  (existsUnique_realLevyTriplet_of_isInfinitelyDivisible hμ).exists.choose_spec

/-- Uniqueness characterization of `RealLevyTriplet.ofInfinitelyDivisible`. -/
theorem RealLevyTriplet.ofInfinitelyDivisible_eq {μ : Measure ℝ} (hμ : IsInfinitelyDivisible μ)
    {τ : RealLevyTriplet} (hτ : μ = realLevyMeasure τ) :
    RealLevyTriplet.ofInfinitelyDivisible hμ = τ :=
  (existsUnique_realLevyTriplet_of_isInfinitelyDivisible hμ).unique
    (RealLevyTriplet.ofInfinitelyDivisible_spec hμ) hτ

@[simp, grind =]
theorem RealLevyTriplet.ofInfinitelyDivisible_realLevyMeasure (τ : RealLevyTriplet) :
    RealLevyTriplet.ofInfinitelyDivisible (isInfinitelyDivisible_realLevyMeasure τ) = τ :=
  RealLevyTriplet.ofInfinitelyDivisible_eq _ rfl

end RealLevyMeasureSection

/-! ### Exact specializations: Gaussian, shifted compound Poisson, and affine Poisson -/

section Specializations

private lemma integrable_indicator_abs_le_one (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun x : ℝ ↦ Set.indicator {y : ℝ | |y| ≤ 1} id x) ν :=
  Integrable.of_bound ((measurable_id.indicator measurableSet_abs_le_one).aestronglyMeasurable) 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      by_cases hx : |x| ≤ 1
      · simpa [Set.indicator_of_mem (show x ∈ {y : ℝ | |y| ≤ 1} from hx)] using hx
      · simp [Set.indicator_of_notMem (show x ∉ {y : ℝ | |y| ≤ 1} from hx)])

private lemma integral_realLevyKernel_of_isFiniteMeasure (ν : Measure ℝ) [IsFiniteMeasure ν]
    (u : ℝ) :
    ∫ x, realLevyKernel u x ∂ν = (∫ x, (Complex.exp ((x * u : ℝ) * Complex.I) - 1) ∂ν) -
      ((u * ∫ x, Set.indicator {y : ℝ | |y| ≤ 1} id x ∂ν : ℝ) : ℂ) * Complex.I := by
  have hcexp : Integrable (fun x : ℝ ↦ Complex.exp ((x * u : ℝ) * Complex.I) - 1) ν :=
    Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun x ↦ by
      have hexp : ‖Complex.exp ((x * u : ℝ) * Complex.I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I (x * u)
      calc ‖Complex.exp ((x * u : ℝ) * Complex.I) - 1‖
          ≤ ‖Complex.exp ((x * u : ℝ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hexp, norm_one]; norm_num)
  have hiu : Integrable (fun x : ℝ ↦
      ((u * Set.indicator {y : ℝ | |y| ≤ 1} id x : ℝ) : ℂ) * Complex.I) ν :=
    ((integrable_indicator_abs_le_one ν).const_mul u).ofReal.mul_const Complex.I
  simp_rw [realLevyKernel_def]
  rw [integral_sub hcexp hiu, integral_mul_const, integral_complex_ofReal, integral_const_mul]

/-- A real triplet with zero Lévy measure generates `gaussianReal τ.drift τ.var.toNNReal`. -/
theorem realLevyMeasure_gaussian (τ : RealLevyTriplet) (h0 : τ.levyMeasure = 0) :
    realLevyMeasure τ = gaussianReal τ.drift τ.var.toNNReal := by
  refine (realLevyMeasure_eq_of_charFun fun u ↦ ?_).symm
  rw [charFun_gaussianReal, realLevyExponent_def, h0]
  have hvar : (τ.var.toNNReal : ℝ) = τ.var := Real.coe_toNNReal _ τ.var_nonneg
  simp only [integral_zero_measure, add_zero]
  congr 1; push_cast; rw [hvar]; ring

/-- A pure-jump triplet with finite jump intensity $\nu$ and drift
$c + \int_{|x| \le 1} x\,\mathrm{d}\nu(x)$ generates the shifted compound Poisson law
$(P_1^\nu) \circ (c + \cdot)^{-1}$. -/
theorem realLevyMeasure_compoundPoisson_shift (τ : RealLevyTriplet) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (h0 : ν {0} = 0) (c : ℝ) (hvar : τ.var = 0) (hlevy : τ.levyMeasure = ν)
    (hdrift : τ.drift = c + ∫ x in {y : ℝ | |y| ≤ 1}, x ∂ν) :
    realLevyMeasure τ = (compoundPoissonSemigroup ν 1).map (c + ·) := by
  have _ := h0
  have _ : IsProbabilityMeasure ((compoundPoissonSemigroup ν 1).map (c + ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_add c).aemeasurable).mpr inferInstance
  refine (realLevyMeasure_eq_of_charFun fun u ↦ ?_).symm
  rw [charFun_apply_real, integral_map (measurable_const_add c).aemeasurable (by fun_prop)]
  have hshift : ∫ x, Complex.exp ((u : ℂ) * ((c + x : ℝ) : ℂ) * Complex.I)
      ∂compoundPoissonSemigroup ν 1 =
      Complex.exp ((c * u : ℝ) * Complex.I) * charFun (compoundPoissonSemigroup ν 1) u := by
    rw [charFun_apply_real, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [← Complex.exp_add]; push_cast; ring_nf)
  rw [hshift, charFun_compoundPoissonSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul,
    ← Complex.exp_add]
  congr 1
  rw [realLevyExponent_def, hvar, hlevy, hdrift, integral_realLevyKernel_of_isFiniteMeasure ν u,
    ← integral_indicator measurableSet_abs_le_one]
  have hcp_eq : ∫ z, (Complex.exp (inner ℝ z u * Complex.I) - 1) ∂ν =
      ∫ x, (Complex.exp ((x * u : ℝ) * Complex.I) - 1) ∂ν :=
    integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])
  rw [hcp_eq]
  change ((c * u : ℝ) : ℂ) * Complex.I + ∫ x, (Complex.exp ((x * u : ℝ) * Complex.I) - 1) ∂ν =
    (((c + ∫ x, {y : ℝ | |y| ≤ 1}.indicator id x ∂ν) * u : ℝ) : ℂ) * Complex.I -
      ((0 * u ^ 2 / 2 : ℝ) : ℂ) + ((∫ x, (Complex.exp ((x * u : ℝ) * Complex.I) - 1) ∂ν) -
      ((u * ∫ x, {y : ℝ | |y| ≤ 1}.indicator id x ∂ν : ℝ) : ℂ) * Complex.I)
  push_cast; ring

/-- A pure-jump triplet with single-atom jump intensity $\lambda \delta_b$ ($b \ne 0$,
$\lambda \ge 0$) and drift $c + \lambda b \mathbf{1}_{|b| \le 1}$ generates the affine Poisson law
$\mathrm{Po}(\lambda) \circ (n \mapsto c + b n)^{-1}$. -/
theorem realLevyMeasure_poisson_affine (τ : RealLevyTriplet) {c lam b : ℝ} (hlam : 0 ≤ lam)
    (hb : b ≠ 0) (hvar : τ.var = 0)
    (hlevy : τ.levyMeasure = ENNReal.ofReal lam • Measure.dirac b)
    (hdrift : τ.drift = c + if |b| ≤ 1 then lam * b else 0) :
    realLevyMeasure τ = (poissonMeasure lam.toNNReal).map (fun n : ℕ ↦ c + b * n) := by
  have _ := hb
  have _ : IsProbabilityMeasure
      ((poissonMeasure lam.toNNReal).map (fun n : ℕ ↦ c + b * n)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_from_top.aemeasurable).mpr inferInstance
  refine (realLevyMeasure_eq_of_charFun fun u ↦ ?_).symm
  rw [charFun_apply_real, integral_map measurable_from_top.aemeasurable (by fun_prop)]
  have hpo : ∫ n : ℕ, Complex.exp ((u : ℂ) * ((c + b * (n : ℝ) : ℝ) : ℂ) * Complex.I)
      ∂poissonMeasure lam.toNNReal =
      Complex.exp ((c * u : ℝ) * Complex.I) * charFun Po(ℝ, lam.toNNReal) (b * u) := by
    rw [charFun_apply_real, integral_map measurable_from_top.aemeasurable (by fun_prop),
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun n ↦ by
      dsimp only; rw [← Complex.exp_add]; push_cast; ring_nf)
  rw [hpo, charFun_map_cast_poissonMeasure, ← Complex.exp_add]
  congr 1
  rw [realLevyExponent_def, hvar, hlevy, integral_smul_measure,
    integral_dirac (fun x ↦ realLevyKernel u x) b, ENNReal.toReal_ofReal hlam, Complex.real_smul,
    hdrift, realLevyKernel_def]
  have hlam' : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ hlam
  by_cases hble : |b| ≤ 1
  · have hmem : b ∈ {y : ℝ | |y| ≤ 1} := hble
    simp only [hble, ↓reduceIte, hmem, Set.indicator_of_mem, id_eq, zero_mul, zero_div,
      Complex.ofReal_zero, sub_zero]
    push_cast; rw [hlam']; ring
  · have hnot : b ∉ {y : ℝ | |y| ≤ 1} := hble
    simp only [hble, ↓reduceIte, Set.indicator_of_notMem hnot, mul_zero, Complex.ofReal_zero,
      zero_mul, sub_zero, add_zero, zero_div]
    push_cast; rw [hlam']

end Specializations

/-! ### Real Lévy cumulants and bounded-jump exponential moments -/

section BoundedJumpMGF

/-- The real exponential cumulant jump kernel
$e^{p x} - 1 - p x \mathbf{1}_{\{|x| \le 1\}}$. -/
def realLevyCumulantKernel (p x : ℝ) : ℝ :=
  Real.exp (p * x) - 1 - p * Set.indicator {y : ℝ | |y| ≤ 1} id x

/-- Defining equation for `ProbabilityTheory.realLevyCumulantKernel`. -/
theorem realLevyCumulantKernel_def (p x : ℝ) :
    realLevyCumulantKernel p x =
      Real.exp (p * x) - 1 - p * Set.indicator {y : ℝ | |y| ≤ 1} id x := (rfl)

@[simp, grind =]
theorem realLevyCumulantKernel_zero_left (x : ℝ) : realLevyCumulantKernel 0 x = 0 := by
  simp [realLevyCumulantKernel_def]

@[simp, grind =]
theorem realLevyCumulantKernel_zero_right (p : ℝ) : realLevyCumulantKernel p 0 = 0 := by
  simp [realLevyCumulantKernel_def]

/-- The real Lévy cumulant function
$\kappa_\tau(p) = b p + \frac{1}{2}\sigma^2 p^2 + \int_{\mathbb{R}}
(e^{p x} - 1 - p x \mathbf{1}_{\{|x| \le 1\}})\,\mathrm{d}\nu(x)$. -/
def realLevyCumulant (τ : RealLevyTriplet) (p : ℝ) : ℝ :=
  τ.drift * p + τ.var * p ^ 2 / 2 + ∫ x, realLevyCumulantKernel p x ∂τ.levyMeasure

/-- Defining equation for `ProbabilityTheory.realLevyCumulant`. -/
theorem realLevyCumulant_def (τ : RealLevyTriplet) (p : ℝ) :
    realLevyCumulant τ p = τ.drift * p + τ.var * p ^ 2 / 2 +
      ∫ x, (Real.exp (p * x) - 1 - p * Set.indicator {y : ℝ | |y| ≤ 1} id x) ∂τ.levyMeasure :=
  (rfl)

@[simp, grind =]
theorem realLevyCumulant_zero (τ : RealLevyTriplet) : realLevyCumulant τ 0 = 0 := by
  simp [realLevyCumulant_def]

private lemma abs_exp_sub_one_sub_id_le {θ R : ℝ} (hθ : |θ| ≤ R) :
    |Real.exp θ - 1 - θ| ≤ (Real.exp R + 1 + R) * θ ^ 2 := by
  have hR0 : 0 ≤ R := (abs_nonneg θ).trans hθ
  have hC1 : 1 ≤ Real.exp R + 1 + R := by linarith [Real.exp_pos R]
  by_cases h1 : |θ| ≤ 1
  · have hc := Complex.norm_exp_sub_one_sub_id_le
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using h1 : ‖(θ : ℂ)‖ ≤ 1)
    have hre : |Real.exp θ - 1 - θ| ≤ θ ^ 2 := by
      simpa only [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs] using hc
    exact hre.trans (le_mul_of_one_le_left (sq_nonneg θ) hC1)
  · have hgt : 1 < |θ| := not_le.mp h1
    have hsq : 1 ≤ θ ^ 2 := by nlinarith [sq_abs θ, abs_nonneg θ]
    have hexp : Real.exp θ ≤ Real.exp R := Real.exp_le_exp.mpr ((le_abs_self θ).trans hθ)
    have htri : |Real.exp θ - 1 - θ| ≤ Real.exp R + 1 + R := by
      calc |Real.exp θ - 1 - θ|
          ≤ |Real.exp θ - 1| + |θ| := abs_sub _ _
        _ ≤ (|Real.exp θ| + |(1 : ℝ)|) + |θ| := add_le_add (abs_sub _ _) le_rfl
        _ = Real.exp θ + 1 + |θ| := by rw [abs_of_pos (Real.exp_pos θ), abs_one]
        _ ≤ Real.exp R + 1 + R := by linarith
    exact htri.trans (le_mul_of_one_le_right (by positivity) hsq)

private lemma abs_realLevyCumulantKernel_le_of_abs_le_one {p x : ℝ} (hx : |x| ≤ 1) :
    |realLevyCumulantKernel p x| ≤ ((Real.exp |p| + 1 + |p|) * p ^ 2) * min (1 : ℝ) (x ^ 2) := by
  have hxsq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have hmem : x ∈ {y : ℝ | |y| ≤ 1} := hx
  rw [realLevyCumulantKernel_def, Set.indicator_of_mem hmem, id_eq, min_eq_right hxsq]
  exact (abs_exp_sub_one_sub_id_le
    ((abs_mul p x).trans_le (mul_le_of_le_one_right (abs_nonneg p) hx))).trans_eq (by ring)

private lemma measurable_realLevyCumulantKernel (p : ℝ) :
    Measurable (realLevyCumulantKernel p) := by
  rw [show realLevyCumulantKernel p = fun x ↦
      Real.exp (p * x) - 1 - p * Set.indicator {y : ℝ | |y| ≤ 1} id x from
    funext (realLevyCumulantKernel_def p)]
  exact ((measurable_const.mul measurable_id).exp.sub measurable_const).sub
    (measurable_const.mul (measurable_id.indicator measurableSet_abs_le_one))

private lemma integrable_realLevyCumulantKernel_of_bounded {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (hsupp : ν {x : ℝ | 1 < |x|} = 0) (p : ℝ) :
    Integrable (realLevyCumulantKernel p) ν := by
  have hae : ∀ᵐ x ∂ν, |x| ≤ 1 := by rw [ae_iff]; simpa [not_le] using hsupp
  refine (hν.integrable_min_one_norm_sq.const_mul ((Real.exp |p| + 1 + |p|) * p ^ 2)).mono
    (measurable_realLevyCumulantKernel p).aestronglyMeasurable ?_
  filter_upwards [hae] with x hx
  simp only [Real.norm_eq_abs, sq_abs]
  exact (abs_realLevyCumulantKernel_le_of_abs_le_one (p := p) hx).trans (le_abs_self _)

private lemma tendsto_setIntegral_abs_ge_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure ℝ} (hν : IsLevyMeasure ν) {f : ℝ → E}
    (hf : Integrable f ν) :
    Tendsto (fun n : ℕ ↦ ∫ x in {x : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ |x|}, f x ∂ν)
      atTop (𝓝 (∫ x, f x ∂ν)) := by
  have hmeas : ∀ n : ℕ, MeasurableSet {x : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ |x|} := fun _ ↦
    (isClosed_le continuous_const continuous_abs).measurableSet
  simp_rw [← integral_indicator (hmeas _)]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
    (fun n ↦ hf.aestronglyMeasurable.indicator (hmeas n)) hf.norm
    (fun n ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _) ?_
  have hae : ∀ᵐ x ∂ν, x ≠ 0 := by rw [ae_iff]; simpa [not_not] using hν.measure_singleton_zero
  filter_upwards [hae] with x hx
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ |x| :=
    le_trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)) hN.le
  exact (Set.indicator_of_mem hle _).symm

private lemma mgf_compoundPoissonSemigroup_one {ν : Measure ℝ} [IsFiniteMeasure ν] {p : ℝ}
    (hp : Integrable (fun x : ℝ ↦ Real.exp (p * x)) ν) :
    mgf id (compoundPoissonSemigroup ν 1) p = Real.exp (∫ x, (Real.exp (p * x) - 1) ∂ν) := by
  rcases eq_or_ne (ν Set.univ) 0 with h0 | _
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp h0
    simp [hν0, mgf_dirac']
  · rw [compoundPoissonSemigroup_def, mul_one]
    have hcond := TauCeti.Probability.mgf_compoundPoissonMeasure_cond
      (f := AddMonoidHom.id ℝ) measurable_id (measure_ne_top ν Set.univ)
      (integrableOn_univ.mpr hp)
    simp only [AddMonoidHom.coe_id, id_eq] at hcond
    rw [hcond]
    congr 1
    rw [Measure.restrict_univ, integral_sub hp (integrable_const 1), integral_const, smul_eq_mul,
      mul_one]

private def approxMeasure (σ : RealLevyTriplet) (n : ℕ) : Measure ℝ :=
  let νn := σ.levyMeasure.restrict {x : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ |x|}
  let cn := ∫ x, Set.indicator {y : ℝ | |y| ≤ 1} id x ∂νn
  gaussianReal (σ.drift - cn) σ.var.toNNReal ∗ compoundPoissonSemigroup νn 1

private lemma isFiniteMeasure_restrict_abs_ge (σ : RealLevyTriplet) (n : ℕ) :
    IsFiniteMeasure (σ.levyMeasure.restrict {x : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ |x|}) :=
  σ.isLevyMeasure.isFiniteMeasure_restrict_norm_ge (ε := (1 : ℝ) / ((n : ℝ) + 1)) (by positivity)

private lemma isProbabilityMeasure_approxMeasure (σ : RealLevyTriplet) (n : ℕ) :
    IsProbabilityMeasure (approxMeasure σ n) := by
  let := isFiniteMeasure_restrict_abs_ge σ n
  exact inferInstanceAs (IsProbabilityMeasure
    (gaussianReal _ σ.var.toNNReal ∗ compoundPoissonSemigroup _ 1))

private lemma charFun_approxMeasure (σ : RealLevyTriplet) (n : ℕ) (u : ℝ) :
    charFun (approxMeasure σ n) u =
      Complex.exp (((σ.drift * u : ℝ) : ℂ) * Complex.I - ((σ.var * u ^ 2 / 2 : ℝ) : ℂ) +
        ∫ x in {x : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ |x|}, realLevyKernel u x ∂σ.levyMeasure) := by
  set νn : Measure ℝ := σ.levyMeasure.restrict {x : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ |x|}
  let := isFiniteMeasure_restrict_abs_ge σ n
  set cn : ℝ := ∫ x, Set.indicator {y : ℝ | |y| ≤ 1} id x ∂νn
  change charFun (gaussianReal (σ.drift - cn) σ.var.toNNReal ∗ compoundPoissonSemigroup νn 1) u = _
  rw [charFun_conv, charFun_gaussianReal, charFun_compoundPoissonSemigroup, NNReal.coe_one,
    Complex.ofReal_one, one_mul, ← Complex.exp_add]
  congr 1
  have hvar : (σ.var.toNNReal : ℝ) = σ.var := Real.coe_toNNReal _ σ.var_nonneg
  have hcp_eq : ∫ z, (Complex.exp (inner ℝ z u * Complex.I) - 1) ∂νn =
      ∫ x, (Complex.exp ((x * u : ℝ) * Complex.I) - 1) ∂νn :=
    integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])
  rw [integral_realLevyKernel_of_isFiniteMeasure νn u, hcp_eq]
  push_cast; rw [hvar]; ring

private lemma tendsto_approxMeasure (σ : RealLevyTriplet) :
    let _ := isProbabilityMeasure_approxMeasure σ
    Tendsto (fun n : ℕ ↦
        ProbabilityMeasure.toFiniteMeasure ((approxMeasure σ n).toProbabilityMeasure))
      atTop (𝓝 (ProbabilityMeasure.toFiniteMeasure
        ((realLevyMeasure σ).toProbabilityMeasure))) := by
  let _ := isProbabilityMeasure_approxMeasure σ
  change Tendsto (ProbabilityMeasure.toFiniteMeasure ∘
        fun n : ℕ ↦ (approxMeasure σ n).toProbabilityMeasure)
      atTop (𝓝 (ProbabilityMeasure.toFiniteMeasure
        ((realLevyMeasure σ).toProbabilityMeasure)))
  rw [← ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ ?_
  change Tendsto (fun n : ℕ ↦ charFun (approxMeasure σ n) u) atTop
    (𝓝 (charFun (realLevyMeasure σ) u))
  simp_rw [charFun_approxMeasure, charFun_realLevyMeasure, realLevyExponent_def]
  have hcont : Continuous fun w : ℂ ↦
      Complex.exp (((σ.drift * u : ℝ) : ℂ) * Complex.I - ((σ.var * u ^ 2 / 2 : ℝ) : ℂ) + w) :=
    by fun_prop
  exact (hcont.tendsto _).comp
    (tendsto_setIntegral_abs_ge_inv σ.isLevyMeasure (integrable_realLevyKernel σ.isLevyMeasure u))

private lemma mgf_id_approxMeasure (σ : RealLevyTriplet)
    (hsupp : σ.levyMeasure {x : ℝ | 1 < |x|} = 0) (n : ℕ) (q : ℝ) :
    Integrable (fun x ↦ Real.exp (q * x)) (approxMeasure σ n) ∧
      mgf id (approxMeasure σ n) q = Real.exp (σ.drift * q + σ.var * q ^ 2 / 2 +
        ∫ x in {x : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ |x|},
          realLevyCumulantKernel q x ∂σ.levyMeasure) := by
  set s : Set ℝ := {x : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ |x|}
  set νn : Measure ℝ := σ.levyMeasure.restrict s
  let := isFiniteMeasure_restrict_abs_ge σ n
  set cn : ℝ := ∫ x, Set.indicator {y : ℝ | |y| ≤ 1} id x ∂νn
  have hae : ∀ᵐ x ∂νn, |x| ≤ 1 := by
    rw [ae_iff]
    exact le_antisymm (calc νn {x : ℝ | ¬ |x| ≤ 1} = νn {x : ℝ | 1 < |x|} := by simp_rw [not_le]
        _ ≤ σ.levyMeasure {x : ℝ | 1 < |x|} := Measure.restrict_apply_le s _
        _ = 0 := hsupp) bot_le
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (q * x)) νn :=
    Integrable.of_bound (by fun_prop) (Real.exp |q|) (by
      filter_upwards [hae] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact (le_abs_self _).trans ((abs_mul q x).symm ▸ mul_le_of_le_one_right (abs_nonneg q) hx))
  have hvar : (σ.var.toNNReal : ℝ) = σ.var := Real.coe_toNNReal _ σ.var_nonneg
  have hmgf : mgf id (approxMeasure σ n) q = Real.exp (σ.drift * q + σ.var * q ^ 2 / 2 +
      ∫ x, realLevyCumulantKernel q x ∂νn) := by
    change mgf id (gaussianReal (σ.drift - cn) σ.var.toNNReal ∗ compoundPoissonSemigroup νn 1) q = _
    rw [TauCeti.mgf_id_conv, Pi.mul_apply, mgf_id_gaussianReal,
      mgf_compoundPoissonSemigroup_one hexp_int, ← Real.exp_add]
    congr 1
    have hsplit : ∫ x, realLevyCumulantKernel q x ∂νn =
        (∫ x, (Real.exp (q * x) - 1) ∂νn) - q * cn := by
      simp_rw [realLevyCumulantKernel_def]
      rw [integral_sub (f := fun x ↦ Real.exp (q * x) - 1)
          (g := fun x ↦ q * Set.indicator {y : ℝ | |y| ≤ 1} id x)
          (hexp_int.sub (integrable_const 1)) ((integrable_indicator_abs_le_one νn).const_mul q),
        integral_const_mul]
    rw [hsplit, hvar]; ring
  refine ⟨?_, hmgf⟩
  let := isProbabilityMeasure_approxMeasure σ n
  exact (mgf_pos_iff (X := id) (μ := approxMeasure σ n) (t := q)).mp
    (by rw [hmgf]; exact Real.exp_pos _)

private lemma lintegral_exp_mul_realLevyMeasure_of_bounded (σ : RealLevyTriplet)
    (hsupp : σ.levyMeasure {x : ℝ | 1 < |x|} = 0) (p : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (p * x)) ∂(realLevyMeasure σ) =
      ENNReal.ofReal (Real.exp (realLevyCumulant σ p)) := by
  have hint_2p := integrable_realLevyCumulantKernel_of_bounded σ.isLevyMeasure hsupp (2 * p)
  have hint_p := integrable_realLevyCumulantKernel_of_bounded σ.isLevyMeasure hsupp p
  set K : ℝ := ∫ x, |realLevyCumulantKernel (2 * p) x| ∂σ.levyMeasure
  let C : ℝ≥0 := ⟨Real.exp (σ.drift * (2 * p) + σ.var * (2 * p) ^ 2 / 2 + K),
    (Real.exp_pos _).le⟩
  let g : ℝ → ℝ≥0 := fun x ↦ ⟨Real.exp (p * x), (Real.exp_pos _).le⟩
  have hg_val : ∀ x : ℝ, (g x : ℝ) = Real.exp (p * x) := fun _ ↦ rfl
  have hC_val : (C : ℝ) = Real.exp (σ.drift * (2 * p) + σ.var * (2 * p) ^ 2 / 2 + K) := rfl
  have hg_cont : Continuous g :=
    continuous_induced_rng.mpr (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (p * x))
  have hsq_bound : ∀ n : ℕ, ∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂(approxMeasure σ n) ≤ C := fun n ↦ by
    obtain ⟨hint_n, hmgf_n⟩ := mgf_id_approxMeasure σ hsupp n (2 * p)
    have hsq_eq : (fun x : ℝ ↦ (g x : ℝ≥0∞) ^ 2) = fun x ↦ ENNReal.ofReal (Real.exp (2 * p * x)) :=
      funext fun x ↦ by
        rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, hg_val,
          ← Real.exp_natCast_mul]
        congr 2; ring
    rw [hsq_eq, ← ofReal_integral_eq_lintegral_ofReal hint_n
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    change ENNReal.ofReal (mgf id (approxMeasure σ n) (2 * p)) ≤ _
    rw [hmgf_n, ← ENNReal.ofReal_coe_nnreal, hC_val]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    let s : Set ℝ := {x : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ |x|}
    have hint_nu : Integrable (realLevyCumulantKernel (2 * p)) (σ.levyMeasure.restrict s) :=
      hint_2p.restrict
    have hle_K : ∫ x in s, realLevyCumulantKernel (2 * p) x ∂σ.levyMeasure ≤ K :=
      (integral_mono hint_nu hint_nu.abs (fun _ ↦ le_abs_self _)).trans
        (integral_mono_measure (Measure.restrict_le_self (s := s))
          (ae_of_all _ fun _ ↦ abs_nonneg _) hint_2p.abs)
    change σ.drift * (2 * p) + σ.var * (2 * p) ^ 2 / 2 +
        ∫ x in s, realLevyCumulantKernel (2 * p) x ∂σ.levyMeasure ≤
      σ.drift * (2 * p) + σ.var * (2 * p) ^ 2 / 2 + K
    linarith [hle_K]
  have htend_lin := TauCeti.tendsto_lintegral_of_rpow_bound hg_cont (tendsto_approxMeasure σ)
    (p := (2 : ℝ)) one_lt_two (.of_forall fun n ↦ by
      simpa only [ENNReal.rpow_two,
        ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        Measure.coe_toProbabilityMeasure] using hsq_bound n)
  have hlhs_eq : ∀ n : ℕ, ∫⁻ x, (g x : ℝ≥0∞) ∂(approxMeasure σ n) =
      ENNReal.ofReal (Real.exp (σ.drift * p + σ.var * p ^ 2 / 2 +
        ∫ x in {x : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ |x|},
          realLevyCumulantKernel p x ∂σ.levyMeasure)) := fun n ↦ by
    obtain ⟨hint_np, hmgf_np⟩ := mgf_id_approxMeasure σ hsupp n p
    have hg_eq : (fun x : ℝ ↦ (g x : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (Real.exp (p * x)) :=
      funext fun x ↦ by rw [← ENNReal.ofReal_coe_nnreal, hg_val]
    rw [hg_eq, ← ofReal_integral_eq_lintegral_ofReal hint_np
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact congrArg ENNReal.ofReal hmgf_np
  have hrhs_tend : Tendsto (fun n : ℕ ↦ ∫⁻ x, (g x : ℝ≥0∞) ∂(approxMeasure σ n)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (realLevyCumulant σ p)))) := by
    simp_rw [hlhs_eq]
    have hcont : Continuous fun w : ℝ ↦
        ENNReal.ofReal (Real.exp (σ.drift * p + σ.var * p ^ 2 / 2 + w)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact (hcont.tendsto _).comp (tendsto_setIntegral_abs_ge_inv σ.isLevyMeasure hint_p)
  have heq := tendsto_nhds_unique htend_lin hrhs_tend
  simpa only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    Measure.coe_toProbabilityMeasure, ← ENNReal.ofReal_coe_nnreal, hg_val] using heq

private lemma integrable_exp_mul_realLevyMeasure_of_bounded (σ : RealLevyTriplet)
    (hsupp : σ.levyMeasure {x : ℝ | 1 < |x|} = 0) (p : ℝ) :
    Integrable (fun x ↦ Real.exp (p * x)) (realLevyMeasure σ) := by
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  simp_rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le,
    lintegral_exp_mul_realLevyMeasure_of_bounded σ hsupp p]
  exact ENNReal.ofReal_lt_top

private lemma mgf_id_realLevyMeasure_of_bounded (σ : RealLevyTriplet)
    (hsupp : σ.levyMeasure {x : ℝ | 1 < |x|} = 0) (p : ℝ) :
    mgf id (realLevyMeasure σ) p = Real.exp (realLevyCumulant σ p) := by
  have h := lintegral_exp_mul_realLevyMeasure_of_bounded σ hsupp p
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_mul_realLevyMeasure_of_bounded σ hsupp p)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le).mp h

end BoundedJumpMGF

/-! ### Sato's exponential-moment equivalence and MGF/CGF identities -/

section SatoExponentialMoments

private lemma bigJumpMeasure_map_realEquivEuc1 (ν : Measure ℝ) :
    bigJumpMeasure (ν.map realEquivEuc1) 1 = (bigJumpMeasure ν 1).map realEquivEuc1 := by
  have huniv : (ν.map realEquivEuc1) Set.univ = ν Set.univ := by
    rw [Measure.map_apply realEquivEuc1.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
  by_cases hfin : ν Set.univ < ⊤
  · rw [bigJumpMeasure_of_lt_top (huniv ▸ hfin), bigJumpMeasure_of_lt_top hfin]
  · have htop : ν Set.univ = ⊤ := top_unique (not_lt.mp hfin)
    rw [bigJumpMeasure_of_eq_top (huniv.trans htop), bigJumpMeasure_of_eq_top htop,
      Measure.restrict_map realEquivEuc1.continuous.measurable
        (isClosed_le continuous_const continuous_norm).measurableSet]
    congr 2; ext x; simp

private lemma smallJumpMeasure_map_realEquivEuc1 (ν : Measure ℝ) :
    smallJumpMeasure (ν.map realEquivEuc1) 1 = (smallJumpMeasure ν 1).map realEquivEuc1 := by
  have huniv : (ν.map realEquivEuc1) Set.univ = ν Set.univ := by
    rw [Measure.map_apply realEquivEuc1.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
  by_cases hfin : ν Set.univ < ⊤
  · rw [smallJumpMeasure_of_lt_top (huniv ▸ hfin), smallJumpMeasure_of_lt_top hfin,
      Measure.map_zero]
  · have htop : ν Set.univ = ⊤ := top_unique (not_lt.mp hfin)
    rw [smallJumpMeasure_of_eq_top (huniv.trans htop), smallJumpMeasure_of_eq_top htop,
      Measure.restrict_map realEquivEuc1.continuous.measurable
        (isOpen_lt continuous_norm continuous_const).measurableSet]
    congr 2; ext x; simp

private lemma compoundPoissonSemigroup_map_realEquivEuc1_symm (ν : Measure ℝ)
    [IsFiniteMeasure ν] :
    (compoundPoissonSemigroup (ν.map realEquivEuc1) 1).map realEquivEuc1.symm =
      compoundPoissonSemigroup ν 1 := by
  let _ : IsFiniteMeasure (ν.map realEquivEuc1) :=
    (Measure.isFiniteMeasure_map_iff realEquivEuc1.continuous.measurable.aemeasurable).mpr
      inferInstance
  let _ : IsProbabilityMeasure
      ((compoundPoissonSemigroup (ν.map realEquivEuc1) 1).map realEquivEuc1.symm) :=
    (Measure.isProbabilityMeasure_map_iff realEquivEuc1.symm.continuous.measurable.aemeasurable).mpr
      inferInstance
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_apply_real,
    integral_map realEquivEuc1.symm.continuous.measurable.aemeasurable (by fun_prop)]
  have hinner : ∀ z : EuclideanSpace ℝ (Fin 1),
      (u : ℂ) * (realEquivEuc1.symm z : ℂ) * Complex.I =
        (⟪z, realEquivEuc1 u⟫ : ℂ) * Complex.I := fun z ↦ by
    rw [realEquivEuc1_inner_right, realEquivEuc1_symm_apply]; push_cast; ring
  simp_rw [hinner]
  rw [← charFun_apply, charFun_compoundPoissonSemigroup, charFun_compoundPoissonSemigroup,
    integral_map realEquivEuc1.continuous.measurable.aemeasurable (by fun_prop)]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [realEquivEuc1_inner, Real.inner_apply, mul_comm x u]

private lemma realLevyMeasure_eq_conv_bigJump (τ : RealLevyTriplet) :
    let νbig := bigJumpMeasure τ.levyMeasure 1
    let σsmall := RealLevyTriplet.ofLevyTriplet (τ.toLevyTriplet.smallJump 1)
    realLevyMeasure τ = compoundPoissonSemigroup νbig 1 ∗ realLevyMeasure σsmall := by
  intro νbig σsmall
  have _ : IsFiniteMeasure νbig := isFiniteMeasure_bigJumpMeasure τ.isLevyMeasure zero_lt_one
  have _ : IsFiniteMeasure (bigJumpMeasure τ.toLevyTriplet.levyMeasure 1) :=
    isFiniteMeasure_bigJumpMeasure τ.toLevyTriplet.isLevyMeasure zero_lt_one
  have hmap := congrArg (Measure.map realEquivEuc1.symm)
    (levyKhintchineSemigroup_eq_conv_bigJump τ.toLevyTriplet zero_lt_one 1)
  have hhom := Measure.map_conv_addMonoidHom
    realEquivEuc1.symm.toLinearEquiv.toAddMonoidHom realEquivEuc1.symm.continuous.measurable
    (μ := compoundPoissonSemigroup (bigJumpMeasure τ.toLevyTriplet.levyMeasure 1) 1)
    (ν := levyKhintchineSemigroup (τ.toLevyTriplet.smallJump 1) 1)
  change (compoundPoissonSemigroup (bigJumpMeasure τ.toLevyTriplet.levyMeasure 1) 1 ∗
      levyKhintchineSemigroup (τ.toLevyTriplet.smallJump 1) 1).map realEquivEuc1.symm =
    (compoundPoissonSemigroup (bigJumpMeasure τ.toLevyTriplet.levyMeasure 1) 1).map
      realEquivEuc1.symm ∗
    (levyKhintchineSemigroup (τ.toLevyTriplet.smallJump 1) 1).map realEquivEuc1.symm at hhom
  rw [← realLevyMeasure_def, hhom, RealLevyTriplet.toLevyTriplet_levyMeasure,
    bigJumpMeasure_map_realEquivEuc1, compoundPoissonSemigroup_map_realEquivEuc1_symm] at hmap
  change realLevyMeasure τ = compoundPoissonSemigroup νbig 1 ∗
      (levyKhintchineSemigroup σsmall.toLevyTriplet 1).map realEquivEuc1.symm
  rw [RealLevyTriplet.toLevyTriplet_ofLevyTriplet]
  exact hmap

private lemma smallJumpMeasure_ofLevyTriplet_eq (τ : RealLevyTriplet) :
    (RealLevyTriplet.ofLevyTriplet (τ.toLevyTriplet.smallJump 1)).levyMeasure =
      smallJumpMeasure τ.levyMeasure 1 := by
  rw [RealLevyTriplet.ofLevyTriplet_levyMeasure, LevyTriplet.smallJump_levyMeasure,
    RealLevyTriplet.toLevyTriplet_levyMeasure, smallJumpMeasure_map_realEquivEuc1,
    map_realEquivEuc1_symm_comp]

private lemma smallJumpMeasure_one_null_one_lt_abs (ν : Measure ℝ) :
    smallJumpMeasure ν 1 {x : ℝ | 1 < |x|} = 0 := by
  by_cases hfin : ν Set.univ < ⊤
  · simp [hfin]
  · rw [smallJumpMeasure_of_eq_top (top_unique (not_lt.mp hfin)),
      Measure.restrict_apply measurableSet_one_lt_abs,
      show {x : ℝ | 1 < |x|} ∩ {x : ℝ | ‖x‖ < (1 : ℝ)} = ∅ by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Real.norm_eq_abs,
          Set.mem_empty_iff_false, iff_false, not_and, not_lt]; exact le_of_lt,
      measure_empty]

private lemma integrable_bigJumpMeasure_iff_integrableOn {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (p : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (p * x)) (bigJumpMeasure ν 1) ↔
      IntegrableOn (fun x : ℝ ↦ Real.exp (p * x)) {x : ℝ | 1 < |x|} ν := by
  set νbig := bigJumpMeasure ν 1
  have _ : IsFiniteMeasure νbig := isFiniteMeasure_bigJumpMeasure hν zero_lt_one
  have hrest : νbig.restrict {x : ℝ | 1 < |x|} = ν.restrict {x : ℝ | 1 < |x|} := by
    by_cases hfin : ν Set.univ < ⊤
    · simp [νbig, hfin]
    · rw [show νbig = ν.restrict {x : ℝ | (1 : ℝ) ≤ ‖x‖} from
          bigJumpMeasure_of_eq_top (top_unique (not_lt.mp hfin)) 1,
        Measure.restrict_restrict measurableSet_one_lt_abs]
      congr 1; ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Real.norm_eq_abs, and_iff_left_iff_imp]
      exact le_of_lt
  have hcompl : IntegrableOn (fun x : ℝ ↦ Real.exp (p * x)) {x : ℝ | 1 < |x|}ᶜ νbig := by
    refine Integrable.of_bound (by fun_prop) (Real.exp |p|) ?_
    filter_upwards [ae_restrict_mem measurableSet_one_lt_abs.compl] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact (le_abs_self _).trans ((abs_mul p x).symm ▸
      mul_le_of_le_one_right (abs_nonneg p) (not_lt.mp hx))
  rw [← integrableOn_univ]
  constructor
  · intro h; rw [IntegrableOn, ← hrest]; exact h.mono_set (Set.subset_univ _)
  · intro h
    have hbig : IntegrableOn (fun x : ℝ ↦ Real.exp (p * x)) {x : ℝ | 1 < |x|} νbig := by
      rwa [IntegrableOn, hrest]
    rw [show (Set.univ : Set ℝ) = {x : ℝ | 1 < |x|} ∪ {x : ℝ | 1 < |x|}ᶜ from
      (Set.union_compl_self _).symm]
    exact hbig.union hcompl

/-- **Sato's exponential-moment equivalence** (Sato Theorem 25.3): for any real Lévy triplet
`τ` and $p \in \mathbb{R}$, $x \mapsto e^{p x}$ is integrable with respect to `realLevyMeasure τ`
if and only if it is integrable on $\{|x| > 1\}$ with respect to `τ.levyMeasure`. -/
theorem integrable_exp_mul_realLevyMeasure_iff (τ : RealLevyTriplet) (p : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (p * x)) (realLevyMeasure τ) ↔
      IntegrableOn (fun x : ℝ ↦ Real.exp (p * x)) {x : ℝ | 1 < |x|} τ.levyMeasure := by
  set νbig := bigJumpMeasure τ.levyMeasure 1
  set σsmall := RealLevyTriplet.ofLevyTriplet (τ.toLevyTriplet.smallJump 1)
  have _ : IsFiniteMeasure νbig := isFiniteMeasure_bigJumpMeasure τ.isLevyMeasure zero_lt_one
  have hsupp : σsmall.levyMeasure {x : ℝ | 1 < |x|} = 0 := by
    rw [smallJumpMeasure_ofLevyTriplet_eq]; exact smallJumpMeasure_one_null_one_lt_abs τ.levyMeasure
  have hsmall_pos : 0 < mgf id (realLevyMeasure σsmall) p :=
    mgf_pos (integrable_exp_mul_realLevyMeasure_of_bounded σsmall hsupp p)
  have hmgf_conv : mgf id (realLevyMeasure τ) p =
      mgf id (compoundPoissonSemigroup νbig 1) p * mgf id (realLevyMeasure σsmall) p := by
    rw [realLevyMeasure_eq_conv_bigJump τ]; exact congrFun TauCeti.mgf_id_conv p
  have hbig_iff : Integrable (fun x : ℝ ↦ Real.exp (p * x)) (compoundPoissonSemigroup νbig 1) ↔
      Integrable (fun x : ℝ ↦ Real.exp (p * x)) νbig := by
    by_cases h0 : νbig Set.univ = 0
    · simp only [Measure.measure_univ_eq_zero.mp h0, compoundPoissonSemigroup_zero_measure]
      exact ⟨fun _ ↦ integrable_zero_measure, fun _ ↦ integrable_dirac' (by fun_prop) (by simp)⟩
    · have hr : (νbig Set.univ).toNNReal ≠ 0 := by
        rw [ne_eq, ENNReal.toNNReal_eq_zero_iff]
        exact not_or.mpr ⟨h0, measure_ne_top νbig Set.univ⟩
      have hcp := TauCeti.Probability.integrable_exp_mul_compoundPoissonMeasure_iff
        (μ := ProbabilityTheory.cond νbig Set.univ) (f := AddMonoidHom.id ℝ) hr measurable_id p
      simp only [AddMonoidHom.coe_id, id_eq] at hcp
      rw [compoundPoissonSemigroup_def, mul_one, hcp]
      simp only [ProbabilityTheory.cond, Measure.restrict_univ]
      refine ⟨fun h ↦ ?_, fun h ↦ Integrable.smul_measure h (ENNReal.inv_ne_top.mpr h0)⟩
      have h1 := Integrable.smul_measure h (measure_ne_top νbig Set.univ)
      rwa [smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top νbig Set.univ), one_smul] at h1
  have h_eq := hbig_iff.trans (integrable_bigJumpMeasure_iff_integrableOn τ.isLevyMeasure p)
  constructor
  · intro h
    have hpos : 0 < mgf id (realLevyMeasure τ) p := mgf_pos h
    rw [hmgf_conv] at hpos
    refine h_eq.mp (mgf_pos_iff (X := id).mp (by_contra fun hle ↦ ?_))
    have h0 : mgf id (compoundPoissonSemigroup νbig 1) p = 0 :=
      le_antisymm (not_lt.mp hle) mgf_nonneg
    simp [h0] at hpos
  · intro hon
    have hbig_int := h_eq.mpr hon
    exact mgf_pos_iff (X := id).mp (hmgf_conv ▸ mul_pos (mgf_pos hbig_int) hsmall_pos)

/-- Characterization of the exponential-integrability domain `integrableExpSet id` of
`realLevyMeasure τ`. -/
@[simp]
theorem integrableExpSet_id_realLevyMeasure (τ : RealLevyTriplet) :
    integrableExpSet id (realLevyMeasure τ) =
      {p : ℝ | IntegrableOn (fun x : ℝ ↦ Real.exp (p * x)) {x : ℝ | 1 < |x|} τ.levyMeasure} := by
  ext p; exact integrable_exp_mul_realLevyMeasure_iff τ p

/-- Integrability of `realLevyCumulantKernel p` under any real Lévy measure whose large-jump
exponential moment $\int_{\{|x| > 1\}} e^{p x}\,\mathrm{d}\nu(x)$ is finite. -/
theorem integrable_realLevyCumulantKernel_of_integrableOn {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    {p : ℝ} (hp : IntegrableOn (fun x : ℝ ↦ Real.exp (p * x)) {x : ℝ | 1 < |x|} ν) :
    Integrable (realLevyCumulantKernel p) ν := by
  have hsmall : IntegrableOn (realLevyCumulantKernel p) {x : ℝ | 1 < |x|}ᶜ ν := by
    refine (hν.integrable_min_one_norm_sq.const_mul
      ((Real.exp |p| + 1 + |p|) * p ^ 2)).restrict.mono
      (measurable_realLevyCumulantKernel p).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_one_lt_abs.compl] with x hx
    simp only [Real.norm_eq_abs, sq_abs]
    exact (abs_realLevyCumulantKernel_le_of_abs_le_one (p := p) (not_lt.mp hx)).trans
      (le_abs_self _)
  have hfin : ν {x : ℝ | 1 < |x|} < ∞ :=
    (measure_mono (show {x : ℝ | 1 < |x|} ⊆ {x : ℝ | (1 : ℝ) ≤ ‖x‖} from fun x (hx : 1 < |x|) ↦
      by simpa [Real.norm_eq_abs] using hx.le)).trans_lt (hν.measure_norm_ge_lt_top zero_lt_one)
  have hbig : IntegrableOn (realLevyCumulantKernel p) {x : ℝ | 1 < |x|} ν := by
    refine (hp.sub (integrableOn_const (C := (1 : ℝ)) hfin.ne)).congr_fun (fun x hx ↦ ?_)
      measurableSet_one_lt_abs
    have hnot : x ∉ {y : ℝ | |y| ≤ 1} := not_le.mpr (show (1 : ℝ) < |x| from hx)
    simp [realLevyCumulantKernel_def, hnot]
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = {x : ℝ | 1 < |x|} ∪ {x : ℝ | 1 < |x|}ᶜ from
    (Set.union_compl_self _).symm]
  exact hbig.union hsmall

/-- **Moment-generating function formula for infinitely divisible laws on $\mathbb{R}$**
(Sato Theorem 25.17): whenever $\int_{\{|x| > 1\}} e^{p x}\,\mathrm{d}\nu(x) < \infty$,
`mgf id (realLevyMeasure τ) p = Real.exp (realLevyCumulant τ p)`. -/
theorem mgf_id_realLevyMeasure (τ : RealLevyTriplet) {p : ℝ}
    (hp : IntegrableOn (fun x : ℝ ↦ Real.exp (p * x)) {x : ℝ | 1 < |x|} τ.levyMeasure) :
    mgf id (realLevyMeasure τ) p = Real.exp (realLevyCumulant τ p) := by
  set νbig := bigJumpMeasure τ.levyMeasure 1
  set νsmall := smallJumpMeasure τ.levyMeasure 1
  set σsmall := RealLevyTriplet.ofLevyTriplet (τ.toLevyTriplet.smallJump 1)
  have _ : IsFiniteMeasure νbig := isFiniteMeasure_bigJumpMeasure τ.isLevyMeasure zero_lt_one
  have hsupp : σsmall.levyMeasure {x : ℝ | 1 < |x|} = 0 := by
    rw [smallJumpMeasure_ofLevyTriplet_eq]; exact smallJumpMeasure_one_null_one_lt_abs τ.levyMeasure
  have hbig_exp := (integrable_bigJumpMeasure_iff_integrableOn τ.isLevyMeasure p).mpr hp
  rw [realLevyMeasure_eq_conv_bigJump τ, TauCeti.mgf_id_conv, Pi.mul_apply,
    mgf_compoundPoissonSemigroup_one hbig_exp, mgf_id_realLevyMeasure_of_bounded σsmall hsupp p,
    ← Real.exp_add]
  congr 1
  have hsum : νbig + νsmall = τ.levyMeasure := bigJumpMeasure_add_smallJumpMeasure τ.levyMeasure 1
  have htd_big := integrable_realLevyTruncDiff (isLevyMeasure_bigJumpMeasure τ.isLevyMeasure 1)
  have htd_small := integrable_realLevyTruncDiff (isLevyMeasure_smallJumpMeasure τ.isLevyMeasure 1)
  have htd_sum : ∫ x, (x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x) ∂τ.levyMeasure =
      (∫ x, (x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x) ∂νbig) +
        ∫ x, (x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x) ∂νsmall := by
    rw [← hsum]; exact integral_add_measure htd_big htd_small
  have hid_big := integrable_indicator_abs_le_one νbig
  have hsm_big : Integrable (fun x : ℝ ↦ x / (1 + x ^ 2)) νbig :=
    (htd_big.add hid_big).congr (ae_of_all _ fun x ↦ by simp)
  have hcorr : (∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂bigJumpMeasure τ.toLevyTriplet.levyMeasure 1) 0 =
      ∫ x, x / (1 + x ^ 2) ∂νbig := by
    have _ : IsFiniteMeasure (bigJumpMeasure τ.toLevyTriplet.levyMeasure 1) :=
      isFiniteMeasure_bigJumpMeasure τ.toLevyTriplet.isLevyMeasure zero_lt_one
    have hcont_z : Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / (1 + ‖z‖ ^ 2)) • z :=
      (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        fun z ↦ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne').smul continuous_id
    have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / (1 + ‖z‖ ^ 2)) • z)
        (bigJumpMeasure τ.toLevyTriplet.levyMeasure 1) :=
      Integrable.of_bound hcont_z.aestronglyMeasurable (1 / 2) (ae_of_all _ fun z ↦ by
        have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div,
          div_le_div_iff₀ hpos zero_lt_two]
        nlinarith [sq_nonneg (‖z‖ - 1)])
    have hproj := (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).integral_comp_comm hint_z
    rw [RealLevyTriplet.toLevyTriplet_levyMeasure, bigJumpMeasure_map_realEquivEuc1] at hproj ⊢
    change (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0) (∫ z, (1 / (1 + ‖z‖ ^ 2)) • z
        ∂(νbig.map realEquivEuc1)) = ∫ x, x / (1 + x ^ 2) ∂νbig
    have hrhs : ∫ z, (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0) ((1 / (1 + ‖z‖ ^ 2)) • z)
        ∂(νbig.map realEquivEuc1) = ∫ x, x / (1 + x ^ 2) ∂νbig := by
      rw [integral_map realEquivEuc1.continuous.measurable.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [Real.norm_eq_abs, sq_abs, mul_comm, div_eq_mul_inv]
    exact (show (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0) (∫ z, (1 / (1 + ‖z‖ ^ 2)) • z
        ∂(νbig.map realEquivEuc1)) = ∫ z, (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0)
        ((1 / (1 + ‖z‖ ^ 2)) • z) ∂(νbig.map realEquivEuc1) from hproj.symm).trans hrhs
  have hdrift_small : σsmall.drift =
      τ.drift - ∫ x, Set.indicator {y : ℝ | |y| ≤ 1} id x ∂νbig := by
    have hdr0 : σsmall.drift =
        τ.drift + ∫ x, (x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x) ∂τ.levyMeasure -
          (∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂bigJumpMeasure τ.toLevyTriplet.levyMeasure 1) 0 -
          ∫ x, (x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x) ∂νsmall := by
      simp only [σsmall, RealLevyTriplet.ofLevyTriplet_drift, LevyTriplet.smallJump_drift,
        RealLevyTriplet.toLevyTriplet_drift, PiLp.sub_apply, realEquivEuc1_apply]
      rw [← RealLevyTriplet.ofLevyTriplet_levyMeasure (τ.toLevyTriplet.smallJump 1),
        smallJumpMeasure_ofLevyTriplet_eq]
    rw [hdr0, htd_sum, hcorr, integral_sub hsm_big hid_big]; ring
  have hker_τ := integrable_realLevyCumulantKernel_of_integrableOn τ.isLevyMeasure hp
  have hker_sum : ∫ x, realLevyCumulantKernel p x ∂τ.levyMeasure =
      (∫ x, realLevyCumulantKernel p x ∂νbig) + ∫ x, realLevyCumulantKernel p x ∂νsmall := by
    rw [← hsum] at hker_τ ⊢
    exact integral_add_measure hker_τ.left_of_add_measure hker_τ.right_of_add_measure
  have hker_big_eq : ∫ x, realLevyCumulantKernel p x ∂νbig = (∫ x, (Real.exp (p * x) - 1) ∂νbig) -
      p * ∫ x, Set.indicator {y : ℝ | |y| ≤ 1} id x ∂νbig := by
    simp_rw [realLevyCumulantKernel_def]
    rw [integral_sub (f := fun x ↦ Real.exp (p * x) - 1)
        (g := fun x ↦ p * Set.indicator {y : ℝ | |y| ≤ 1} id x)
        (hbig_exp.sub (integrable_const 1)) (hid_big.const_mul p),
      integral_const_mul]
  have hσ_small_levy : σsmall.levyMeasure = νsmall := smallJumpMeasure_ofLevyTriplet_eq τ
  have hσ_small_var : σsmall.var = τ.var := by simp [σsmall]
  change (∫ x, (Real.exp (p * x) - 1) ∂νbig) +
      (σsmall.drift * p + σsmall.var * p ^ 2 / 2 +
        ∫ x, realLevyCumulantKernel p x ∂σsmall.levyMeasure) =
    τ.drift * p + τ.var * p ^ 2 / 2 + ∫ x, realLevyCumulantKernel p x ∂τ.levyMeasure
  rw [hker_sum, hker_big_eq, hσ_small_levy, hσ_small_var, hdrift_small]
  ring

/-- **Cumulant-generating function formula for infinitely divisible laws on $\mathbb{R}$**:
whenever $\int_{\{|x| > 1\}} e^{p x}\,\mathrm{d}\nu(x) < \infty$,
`cgf id (realLevyMeasure τ) p = realLevyCumulant τ p`. -/
theorem cgf_id_realLevyMeasure (τ : RealLevyTriplet) {p : ℝ}
    (hp : IntegrableOn (fun x : ℝ ↦ Real.exp (p * x)) {x : ℝ | 1 < |x|} τ.levyMeasure) :
    cgf id (realLevyMeasure τ) p = realLevyCumulant τ p := by
  rw [cgf, mgf_id_realLevyMeasure τ hp, Real.log_exp]

/-- **Spectrally negative exponential-moment sufficiency** (Sato Theorem 25.17): if
$\nu((0, \infty)) = 0$ and $p \ge 0$, then $x \mapsto e^{p x}$ is $\nu$-integrable on
$\{|x| > 1\}$. -/
theorem integrableOn_exp_mul_of_nonpos (τ : RealLevyTriplet)
    (hnonpos : τ.levyMeasure (Set.Ioi 0) = 0) {p : ℝ} (hp : 0 ≤ p) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (p * x)) {x : ℝ | 1 < |x|} τ.levyMeasure := by
  have _ : IsFiniteMeasure (τ.levyMeasure.restrict {x : ℝ | 1 < |x|}) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show {x : ℝ | 1 < |x|} ⊆ {x : ℝ | (1 : ℝ) ≤ ‖x‖} from
      fun x (hx : 1 < |x|) ↦ by simpa [Real.norm_eq_abs] using hx.le)).trans_lt
      (τ.isLevyMeasure.measure_norm_ge_lt_top zero_lt_one)⟩
  have hae : ∀ᵐ x ∂(τ.levyMeasure.restrict {x : ℝ | 1 < |x|}), x ≤ 0 := by
    rw [ae_iff]
    refine le_antisymm ?_ bot_le
    calc τ.levyMeasure.restrict {x : ℝ | 1 < |x|} {x : ℝ | ¬ x ≤ 0}
        = τ.levyMeasure.restrict {x : ℝ | 1 < |x|} (Set.Ioi 0) := by simp_rw [not_le]; rfl
      _ ≤ τ.levyMeasure (Set.Ioi 0) := Measure.restrict_apply_le _ _
      _ = 0 := hnonpos
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos hp hx

end SatoExponentialMoments

/-! ### Concrete positive and sharpness witnesses -/

section Witnesses

/-- Positive witness triplet: unit-variance Gaussian plus unit-rate jump of size $-2$ and drift
$1$ (spectrally negative). -/
def posWitnessTriplet : RealLevyTriplet where
  drift := 1
  var := 1
  var_nonneg := zero_le_one
  levyMeasure := Measure.dirac (-2 : ℝ)
  isLevyMeasure := isLevyMeasure_dirac (by norm_num)

/-- Positive witness: `posWitnessTriplet` has finite exponential moment of all nonnegative orders,
with exact MGF $\exp(\frac{1}{2} + e^{-2})$ and CGF $\frac{1}{2} + e^{-2}$ at $p = 1$. -/
theorem posWitnessTriplet_exp_moments :
    (∀ p : ℝ, 0 ≤ p →
      Integrable (fun x : ℝ ↦ Real.exp (p * x)) (realLevyMeasure posWitnessTriplet)) ∧
      mgf id (realLevyMeasure posWitnessTriplet) 1 =
        Real.exp (1 / 2 + Real.exp (-2)) ∧
      cgf id (realLevyMeasure posWitnessTriplet) 1 = 1 / 2 + Real.exp (-2) := by
  have hnonpos : posWitnessTriplet.levyMeasure (Set.Ioi 0) = 0 := by
    simp [posWitnessTriplet, Measure.dirac_apply' _ measurableSet_Ioi]
  have hp1 := integrableOn_exp_mul_of_nonpos posWitnessTriplet hnonpos zero_le_one
  have hcum : realLevyCumulant posWitnessTriplet 1 = 1 / 2 + Real.exp (-2) := by
    rw [realLevyCumulant_def]
    have hnot : (-2 : ℝ) ∉ {y : ℝ | |y| ≤ 1} := by norm_num
    change (1 : ℝ) * 1 + 1 * 1 ^ 2 / 2 + ∫ x, (Real.exp (1 * x) - 1 -
        1 * Set.indicator {y : ℝ | |y| ≤ 1} id x) ∂Measure.dirac (-2) = _
    rw [integral_dirac]
    simp only [hnot, Set.indicator_of_notMem, not_false_eq_true, mul_zero, sub_zero, one_mul,
      one_pow, one_div]
    ring
  refine ⟨fun p hp ↦ (integrable_exp_mul_realLevyMeasure_iff posWitnessTriplet p).mpr
    (integrableOn_exp_mul_of_nonpos posWitnessTriplet hnonpos hp), ?_, ?_⟩
  · rw [mgf_id_realLevyMeasure posWitnessTriplet hp1, hcum]
  · rw [cgf_id_realLevyMeasure posWitnessTriplet hp1, hcum]

/-- Concrete affine Poisson specialization witness: `realLevyMeasure` at rate $3$, jump $-2$, and
shift $1$ equals the affine pushforward of `poissonMeasure 3` along $n \mapsto 1 - 2 n$. -/
theorem poissonAffineWitness_eq :
    let τ : RealLevyTriplet :=
      ⟨1, 0, le_rfl, ENNReal.ofReal 3 • Measure.dirac (-2 : ℝ), by
        simpa using (isLevyMeasure_dirac (by norm_num : (-2 : ℝ) ≠ 0)).smul 3⟩
    realLevyMeasure τ = (poissonMeasure 3).map (fun n : ℕ ↦ (1 : ℝ) + (-2 : ℝ) * n) := by
  intro τ
  have h3 : (3 : ℝ).toNNReal = 3 := by norm_num
  simpa only [h3] using realLevyMeasure_poisson_affine τ (by norm_num : (0 : ℝ) ≤ 3)
    (by norm_num : (-2 : ℝ) ≠ 0) rfl rfl (by norm_num)

/-- Discrete geometric-tail Lévy measure $\sum_{n \ge 2} 2^{-n} \delta_n$ on $\mathbb{R}$. -/
def sharpWitnessMeasure : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ (n + 2))⁻¹ • Measure.dirac ((n + 2 : ℕ) : ℝ)

/-- Defining equation for `ProbabilityTheory.sharpWitnessMeasure`. -/
theorem sharpWitnessMeasure_def :
    sharpWitnessMeasure =
      Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ (n + 2))⁻¹ • Measure.dirac ((n + 2 : ℕ) : ℝ) :=
  (rfl)

/-- `sharpWitnessMeasure` is a finite Lévy measure on $\mathbb{R}$. -/
theorem isLevyMeasure_sharpWitnessMeasure : IsLevyMeasure sharpWitnessMeasure := by
  have _ : IsFiniteMeasure sharpWitnessMeasure := ⟨by
    rw [sharpWitnessMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one, ENNReal.inv_pow]
    calc ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2)
        ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := tsum_le_tsum fun n ↦ by
          rw [pow_add]
          exact mul_le_of_le_one_right bot_le (pow_le_one (by norm_num) 2)
      _ = (1 - (2⁻¹ : ℝ≥0∞))⁻¹ := ENNReal.tsum_geometric (2⁻¹ : ℝ≥0∞)
      _ < ⊤ := ENNReal.inv_lt_top.mpr (by norm_num)⟩
  refine isLevyMeasure_of_isFiniteMeasure ?_
  rw [sharpWitnessMeasure_def, Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_zero_iff]
  intro n
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton 0),
    Set.indicator_of_notMem (by
      simp only [Set.mem_singleton_iff]
      exact_mod_cast (by omega : 0 ≠ n + 2)), mul_zero]

/-- Sharpness witness triplet with `sharpWitnessMeasure` as its Lévy measure. -/
def sharpWitnessTriplet : RealLevyTriplet where
  drift := 0
  var := 0
  var_nonneg := le_rfl
  levyMeasure := sharpWitnessMeasure
  isLevyMeasure := isLevyMeasure_sharpWitnessMeasure

/-- Sharpness witness: `realLevyMeasure sharpWitnessTriplet` integrates $e^{x / 2}$ (since
$e^{1/2} < 2$), yet fails to integrate $e^x$ at $p = 1$ (since $e > 2$). -/
theorem sharpWitnessTriplet_exp_moments :
    Integrable (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * x)) (realLevyMeasure sharpWitnessTriplet) ∧
      ¬ IntegrableOn (fun x : ℝ ↦ Real.exp (1 * x)) {x : ℝ | 1 < |x|}
        sharpWitnessTriplet.levyMeasure ∧
      ¬ Integrable (fun x : ℝ ↦ Real.exp (1 * x)) (realLevyMeasure sharpWitnessTriplet) := by
  have hhalf_on : IntegrableOn (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * x))
      {x : ℝ | 1 < |x|} sharpWitnessMeasure := by
    refine ⟨by fun_prop, lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_⟩
    rw [sharpWitnessMeasure_def, lintegral_sum_measure]
    have hehalf : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by
        have h := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
        rw [Real.exp_neg] at h
        linarith
      have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (1 / 2 : ℝ))
      rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
      linarith
    set r : ℝ≥0 := ⟨Real.exp (1 / 2 : ℝ) / 2, by positivity⟩
    have hr : (r : ℝ≥0∞) < 1 := ENNReal.coe_lt_one_iff.mpr
      (by change Real.exp (1 / 2 : ℝ) / 2 < 1; linarith)
    have hterm : ∀ n : ℕ, ∫⁻ x, ‖Real.exp ((1 / 2 : ℝ) * x)‖ₑ
        ∂(((2 : ℝ≥0∞) ^ (n + 2))⁻¹ • Measure.dirac ((n + 2 : ℕ) : ℝ)) =
        (r : ℝ≥0∞) ^ (n + 2) := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop),
        Real.eNorm_eq_ofReal (Real.exp_pos _).le, ENNReal.inv_pow,
        show ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (n + 2)) by
          rw [ENNReal.ofReal_pow (by positivity)]; simp,
        smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.coe_pow,
        ← ENNReal.ofReal_coe_nnreal]
      congr 1
      have hr_coe : (r : ℝ) = Real.exp (1 / 2 : ℝ) * 2⁻¹ := by
        change Real.exp (1 / 2 : ℝ) / 2 = _; ring
      rw [NNReal.coe_pow, hr_coe, mul_pow, mul_comm ((2⁻¹ : ℝ) ^ (n + 2)), ← Real.exp_natCast_mul]
      congr 2; ring
    simp_rw [hterm]
    calc ∑' n : ℕ, (r : ℝ≥0∞) ^ (n + 2)
        ≤ ∑' n : ℕ, (r : ℝ≥0∞) ^ n := tsum_le_tsum fun n ↦ by
          rw [pow_add]
          exact mul_le_of_le_one_right bot_le (pow_le_one hr.le 2)
      _ = (1 - (r : ℝ≥0∞))⁻¹ := ENNReal.tsum_geometric _
      _ < ⊤ := ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr)
  have hnot_on : ¬ IntegrableOn (fun x : ℝ ↦ Real.exp (1 * x))
      {x : ℝ | 1 < |x|} sharpWitnessMeasure := by
    intro h
    have he1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    have hterm : ∀ n : ℕ, (1 : ℝ≥0∞) ≤ ∫⁻ x in {x : ℝ | 1 < |x|}, ‖Real.exp (1 * x)‖ₑ
        ∂(((2 : ℝ≥0∞) ^ (n + 2))⁻¹ • Measure.dirac ((n + 2 : ℕ) : ℝ)) := fun n ↦ by
      rw [← lintegral_indicator measurableSet_one_lt_abs, lintegral_smul_measure,
        lintegral_dirac' _ ((by fun_prop : Measurable fun x : ℝ ↦ ‖Real.exp (1 * x)‖ₑ).indicator
          measurableSet_one_lt_abs),
        Set.indicator_of_mem (show ((n + 2 : ℕ) : ℝ) ∈ {x : ℝ | 1 < |x|} by
          change (1 : ℝ) < |((n + 2 : ℕ) : ℝ)|
          rw [abs_of_nonneg (by positivity)]; norm_cast; omega),
        Real.eNorm_eq_ofReal (Real.exp_pos _).le, ENNReal.inv_pow,
        show ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (n + 2)) by
          rw [ENNReal.ofReal_pow (by positivity)]; simp,
        smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_mul, ← mul_one ((n + 2 : ℕ) : ℝ), Real.exp_natCast_mul, ← mul_pow, ← div_eq_inv_mul]
      exact one_le_pow₀ (by linarith)
    have hrestrict : sharpWitnessMeasure.restrict {x : ℝ | 1 < |x|} =
        Measure.sum fun n : ℕ ↦
          (((2 : ℝ≥0∞) ^ (n + 2))⁻¹ • Measure.dirac ((n + 2 : ℕ) : ℝ)).restrict
            {x : ℝ | 1 < |x|} := by
      ext s hs
      rw [Measure.restrict_apply hs, sharpWitnessMeasure_def,
        Measure.sum_apply _ (hs.inter measurableSet_one_lt_abs), Measure.sum_apply _ hs]
      exact tsum_congr fun n ↦ (Measure.restrict_apply hs).symm
    let I : ℝ≥0∞ := ∫⁻ x in {x : ℝ | 1 < |x|}, ‖Real.exp (1 * x)‖ₑ ∂sharpWitnessMeasure
    have hI_lt : I < ⊤ := h.2
    obtain ⟨N, hN⟩ := exists_nat_gt I.toReal
    have hNI : (N : ℝ≥0∞) ≤ I := by
      calc (N : ℝ≥0∞) = ∑ _n ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
        _ ≤ ∑ n ∈ Finset.range N, ∫⁻ x in {x : ℝ | 1 < |x|}, ‖Real.exp (1 * x)‖ₑ
              ∂(((2 : ℝ≥0∞) ^ (n + 2))⁻¹ • Measure.dirac ((n + 2 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun n _ ↦ hterm n
        _ ≤ ∑' n : ℕ, ∫⁻ x in {x : ℝ | 1 < |x|}, ‖Real.exp (1 * x)‖ₑ
              ∂(((2 : ℝ≥0∞) ^ (n + 2))⁻¹ • Measure.dirac ((n + 2 : ℕ) : ℝ)) :=
            sum_le_tsum (Finset.range N)
        _ = I := by dsimp only [I]; rw [hrestrict, lintegral_sum_measure]
    have hNI_real := ENNReal.toReal_mono hI_lt.ne hNI
    simp only [ENNReal.toReal_natCast] at hNI_real
    linarith
  refine ⟨(integrable_exp_mul_realLevyMeasure_iff sharpWitnessTriplet (1 / 2)).mpr hhalf_on,
    hnot_on, ?_⟩
  rwa [integrable_exp_mul_realLevyMeasure_iff]

end Witnesses

end ProbabilityTheory
