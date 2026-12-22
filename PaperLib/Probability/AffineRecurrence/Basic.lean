module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Polar Multivariate Regular Variation, Matrix Recurrence Products, and Top Lyapunov Exponents

Polar multivariate regular variation on Euclidean unit spheres, forward and backward matrix
recurrence products, deterministic and stochastic causal affine recurrence series, lower-truncated
logarithms and negative top Lyapunov exponents, and $n$-fold matrix product laws with their
spectral moment radius.

## Main declarations

- Polar multivariate regular variation:
  `ProbabilityTheory.evalOnUnitDirection`, `ProbabilityTheory.IsMultivariateRegularlyVarying`,
  `ProbabilityTheory.isMultivariateRegularlyVarying_iff`,
  `ProbabilityTheory.IsMultivariateRegularlyVarying.α_pos`,
  `ProbabilityTheory.IsMultivariateRegularlyVarying.isRegularlyVarying_norm`,
  `ProbabilityTheory.not_isMultivariateRegularlyVarying_zero`,
  `ProbabilityTheory.isMultivariateRegularlyVarying_pareto_single`.
- Matrix products and causal recurrence series (`namespace ProbabilityTheory.AffineRecurrence`):
  `matrixProd`, `sreProd`, `tupleMatrixProd`, `causalSeries`, `causalSolution`,
  `causalSeries_eq_mulVec_add`, `opNorm_smul_one`, `norm_mulVec_le_opNorm_mul_norm_toLp`.
- Lower-truncated logarithm and negative top Lyapunov condition:
  `truncLog`, `HasNegativeTopLyapunov`, `hasNegativeTopLyapunov_const_smul_one`,
  `not_hasNegativeTopLyapunov_const_smul_one`.
- Matrix product laws and spectral moment radius:
  `prodLaw`, `momentSpectralRadius`, `prodLaw_eq_map_matrixProd`,
  `momentSpectralRadius_eq_matrixProd`.
-/

@[expose] public section

open Filter MeasureTheory Matrix Set WithLp
open scoped BigOperators ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### 1. Polar Multivariate Regular Variation on Euclidean Spheres -/

section MultivariateRegularVariation

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]

/-- Evaluation of a bounded continuous test function $f \in C_b(\mathbb{S}^\iota, \mathbb{R})$ on
the normalized unit direction $v / \|v\|$ when $v \ne 0$, and $0$ at $v = 0$. -/
noncomputable def evalOnUnitDirection
    (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) ℝ)
    (v : EuclideanSpace ℝ ι) : ℝ :=
  if hv : v ≠ 0 then
    f ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  else 0

/-- Definitional unfolding of `evalOnUnitDirection`. -/
lemma evalOnUnitDirection_def
    (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) ℝ)
    (v : EuclideanSpace ℝ ι) :
    evalOnUnitDirection f v =
      if hv : v ≠ 0 then
        f ⟨‖v‖⁻¹ • v, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
      else 0 := rfl

/-- On any nonzero vector `v`, `evalOnUnitDirection f v` evaluates `f` at `‖v‖⁻¹ • v`. -/
lemma evalOnUnitDirection_of_ne_zero
    (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) ℝ)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    evalOnUnitDirection f v =
      f ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩ := by
  simp [evalOnUnitDirection_def, hv]

/-- At the origin `0`, `evalOnUnitDirection` vanishes. -/
@[simp, grind =]
lemma evalOnUnitDirection_zero
    (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) ℝ) :
    evalOnUnitDirection f 0 = 0 := by
  simp [evalOnUnitDirection_def]

/-- A random vector $V : \Omega \to \mathbb{R}^\iota$ (equipped with the $\ell^2$ Euclidean norm)
is multivariate regularly varying under $\mu$ with tail index $\alpha > 0$ if
$x \mapsto \mu.\mathrm{real}\{\omega \mid x < \|V(\omega)\|\}$ is regularly varying at $+\infty$ of
index $-\alpha$ (`Asymptotics.IsRegularlyVarying`) and there exists a Borel spectral probability
measure $P_\Theta$ on the unit sphere $\mathbb{S}^\iota$ such that for every $s > 0$ and every
$f \in C_b(\mathbb{S}^\iota, \mathbb{R})$,
$$\frac{\int_{\{\|V\| > s x\}} f(V / \|V\|)\,\mathrm{d}\mu}{\mu.\mathrm{real}\{\|V\| > x\}}
  \longrightarrow s^{-\alpha} \int_{\mathbb{S}^\iota} f(\theta)\,\mathrm{d}P_\Theta(\theta)
  \quad \text{as } x \to +\infty.$$ -/
def IsMultivariateRegularlyVarying (μ : Measure Ω) (V : Ω → EuclideanSpace ℝ ι) (α : ℝ) : Prop :=
  0 < α ∧
    Asymptotics.IsRegularlyVarying (fun x ↦ μ.real {ω | x < ‖V ω‖}) (-α) ∧
    ∃ P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1),
      IsProbabilityMeasure P_Θ ∧
      ∀ s : ℝ, 0 < s →
        ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) ℝ,
          Tendsto
            (fun x ↦
              (∫ ω in {ω | s * x < ‖V ω‖}, evalOnUnitDirection f (V ω) ∂μ) /
                μ.real {ω | x < ‖V ω‖})
            atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ))

/-- Definitional unfolding of `IsMultivariateRegularlyVarying`. -/
lemma isMultivariateRegularlyVarying_def (μ : Measure Ω) (V : Ω → EuclideanSpace ℝ ι) (α : ℝ) :
    IsMultivariateRegularlyVarying μ V α =
      (0 < α ∧
        Asymptotics.IsRegularlyVarying (fun x ↦ μ.real {ω | x < ‖V ω‖}) (-α) ∧
        ∃ P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1),
          IsProbabilityMeasure P_Θ ∧
          ∀ s : ℝ, 0 < s →
            ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) ℝ,
              Tendsto
                (fun x ↦
                  (∫ ω in {ω | s * x < ‖V ω‖}, evalOnUnitDirection f (V ω) ∂μ) /
                    μ.real {ω | x < ‖V ω‖})
                atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ))) := rfl

/-- Characterization of `IsMultivariateRegularlyVarying` by positivity of `α`, Karamata regular
variation of the radial tail, and convergence against bounded continuous spherical test
functions. -/
@[simp, grind =]
lemma isMultivariateRegularlyVarying_iff (μ : Measure Ω) (V : Ω → EuclideanSpace ℝ ι) (α : ℝ) :
    IsMultivariateRegularlyVarying μ V α ↔
      0 < α ∧
        Asymptotics.IsRegularlyVarying (fun x ↦ μ.real {ω | x < ‖V ω‖}) (-α) ∧
        ∃ P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1),
          IsProbabilityMeasure P_Θ ∧
          ∀ s : ℝ, 0 < s →
            ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) ℝ,
              Tendsto
                (fun x ↦
                  (∫ ω in {ω | s * x < ‖V ω‖}, evalOnUnitDirection f (V ω) ∂μ) /
                    μ.real {ω | x < ‖V ω‖})
                atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ)) := Iff.rfl

/-- Strict positivity of the tail index `α` of a multivariate regularly varying random vector. -/
lemma IsMultivariateRegularlyVarying.α_pos {μ : Measure Ω} {V : Ω → EuclideanSpace ℝ ι} {α : ℝ}
    (h : IsMultivariateRegularlyVarying μ V α) : 0 < α := h.1

/-- Karamata regular variation of index `-α` for the radial upper tail `x ↦ μ.real {x < ‖V‖}`. -/
lemma IsMultivariateRegularlyVarying.isRegularlyVarying_norm {μ : Measure Ω}
    {V : Ω → EuclideanSpace ℝ ι} {α : ℝ} (h : IsMultivariateRegularlyVarying μ V α) :
    Asymptotics.IsRegularlyVarying (fun x ↦ μ.real {ω | x < ‖V ω‖}) (-α) := h.2.1

/-- Non-tautology witness: the identically zero vector is not multivariate regularly varying for
any index $\alpha \in \mathbb{R}$. -/
theorem not_isMultivariateRegularlyVarying_zero (μ : Measure Ω) (α : ℝ) :
    ¬ IsMultivariateRegularlyVarying μ (fun _ : Ω ↦ (0 : EuclideanSpace ℝ ι)) α := by
  intro h
  obtain ⟨M, hM⟩ := eventually_atTop.mp (Asymptotics.isRegularlyVarying_iff.mp
    h.isRegularlyVarying_norm).1
  have hpos := hM (max M 1) (le_max_left M 1)
  have hx0 : 0 < max M 1 := zero_lt_one.trans_le (le_max_right M 1)
  have hempty : {ω : Ω | max M 1 < ‖(0 : EuclideanSpace ℝ ι)‖} = ∅ := by
    ext ω; simp [not_lt_of_gt hx0]
  rw [hempty, measureReal_empty] at hpos
  exact lt_irrefl 0 hpos

private lemma paretoMeasure_one_tail_eq {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) :
    (paretoMeasure 1 α).real (Ioi x) = x ^ (-α) := by
  have h_eq : ∫⁻ y in Ioi x, paretoPDF 1 α y =
      ∫⁻ y in Ioi x, ENNReal.ofReal (α * (1 : ℝ) ^ α * y ^ (-(α + 1))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ paretoPDF_of_le (hx.trans hy.out.le)
  rw [paretoMeasure, measureReal_def, withDensity_apply _ measurableSet_Ioi, h_eq,
    ← integral_eq_lintegral_of_nonneg_ae]
  · simp only [Real.one_rpow, mul_one]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith),
      show -(α + 1) + 1 = -α by ring]
    field_simp [hα.ne']
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with y hy using by positivity [lt_of_lt_of_le zero_lt_one (hx.trans hy.out.le)]
  · fun_prop

/-- Base case (under standard Lean axioms) witness: a $\mathrm{Pareto}(1, \alpha)$ random scalar
  embedded along a
standard coordinate unit vector $e_{i_0} \in \mathbb{S}^\iota$ is multivariate regularly varying of
index $\alpha > 0$ with Dirac spectral measure $\delta_{e_{i_0}}$. -/
theorem isMultivariateRegularlyVarying_pareto_single [DecidableEq ι] (i₀ : ι)
    {α : ℝ} (hα : 0 < α) :
    IsMultivariateRegularlyVarying (paretoMeasure 1 α)
      (fun r : ℝ ↦ r • EuclideanSpace.single i₀ (1 : ℝ)) α := by
  let e₀ : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 :=
    ⟨e₀, by rw [mem_sphere_zero_iff_norm, he₀_norm]⟩
  have hnorm_eq : ∀ r : ℝ, 0 ≤ r → ‖r • e₀‖ = r := fun r hr ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he₀_norm, mul_one]
  have hae_pos : ∀ᵐ r ∂(paretoMeasure 1 α), 1 ≤ r := by
    rw [ae_iff]
    have hzero : (paretoMeasure 1 α) (Iio 1) = 0 := by
      rw [paretoMeasure, withDensity_apply _ measurableSet_Iio]
      exact lintegral_paretoPDF_of_le le_rfl
    have hset : {a : ℝ | ¬ (1 : ℝ) ≤ a} = Iio 1 := by ext a; simp [not_le]
    rwa [hset]
  have hset : ∀ y : ℝ, 1 ≤ y → {r : ℝ | y < ‖r • e₀‖} =ᵐ[paretoMeasure 1 α] Ioi y := by
    intro y _
    filter_upwards [hae_pos] with r hr
    simp [Ioi, hnorm_eq r (zero_le_one.trans hr)]
  have hmeas_y : ∀ y : ℝ, 1 ≤ y →
      (paretoMeasure 1 α).real {r : ℝ | y < ‖r • e₀‖} = y ^ (-α) := fun y hy ↦ by
    rw [measureReal_congr (hset y hy)]
    exact paretoMeasure_one_tail_eq hα hy
  have hrv : Asymptotics.IsRegularlyVarying
      (fun x ↦ (paretoMeasure 1 α).real {r : ℝ | x < ‖r • e₀‖}) (-α) := by
    rw [Asymptotics.isRegularlyVarying_iff]
    refine ⟨?_, fun c hc ↦ tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
      rw [hmeas_y x hx]
      exact Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) (-α)
    · filter_upwards [Ici_mem_atTop (max 1 c⁻¹)] with x hx
      have hx1 : 1 ≤ x := (le_max_left 1 c⁻¹).trans hx
      have hcx1 : 1 ≤ c * x := by
        have hcinv : c⁻¹ ≤ x := (le_max_right 1 c⁻¹).trans hx
        calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
          _ ≤ c * x := mul_le_mul_of_nonneg_left hcinv hc.le
      rw [hmeas_y (c * x) hcx1, hmeas_y x hx1, Real.mul_rpow hc.le (zero_le_one.trans hx1),
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) (-α)).ne']
  refine ⟨hα, hrv, Measure.dirac θ₀, inferInstance, fun s hs f ↦ ?_⟩
  rw [integral_dirac]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop (max 1 s⁻¹)] with x hx
  have hx1 : 1 ≤ x := (le_max_left 1 s⁻¹).trans hx
  have hsx1 : 1 ≤ s * x := by
    have hsinv : s⁻¹ ≤ x := (le_max_right 1 s⁻¹).trans hx
    calc (1 : ℝ) = s * s⁻¹ := (mul_inv_cancel₀ hs.ne').symm
      _ ≤ s * x := mul_le_mul_of_nonneg_left hsinv hs.le
  have hint : ∫ r in {r : ℝ | s * x < ‖r • e₀‖}, evalOnUnitDirection f (r • e₀)
        ∂(paretoMeasure 1 α) =
      f θ₀ * (s * x) ^ (-α) := by
    have hcongr : EqOn (fun r ↦ evalOnUnitDirection f (r • e₀)) (fun _ ↦ f θ₀)
        ({r : ℝ | s * x < ‖r • e₀‖} ∩ {r : ℝ | 1 ≤ r}) := by
      rintro r ⟨_, hr2⟩
      have hrpos : 0 < r := zero_lt_one.trans_le hr2
      have hne : r • e₀ ≠ 0 := smul_ne_zero hrpos.ne' (by
        intro h0; rw [h0, norm_zero] at he₀_norm; exact zero_ne_one he₀_norm)
      dsimp only
      rw [evalOnUnitDirection_of_ne_zero f hne]
      congr 1; apply Subtype.ext
      simp only [θ₀, hnorm_eq r hrpos.le, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
    rw [setIntegral_congr_ae (measurableSet_lt measurable_const (by fun_prop))
        (by
          filter_upwards [hae_pos] with r hr hmem
          exact hcongr ⟨hmem, hr⟩),
      setIntegral_const, smul_eq_mul, hmeas_y (s * x) hsx1, mul_comm]
  rw [hint, hmeas_y x hx1, Real.mul_rpow hs.le (zero_le_one.trans hx1)]
  have hxα : x ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) (-α)).ne'
  field_simp [hxα]

end MultivariateRegularVariation

namespace AffineRecurrence

/-! ### 2. Matrix Products, Operator Norm Bounds, and Causal Affine Series -/

section MatrixProductsAndSeries

variable {ι : Type*} [Fintype ι]

private lemma measurable_matrix_mul {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix ι ι ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x * g x) :=
  Matrix.measurable_iff.mpr fun _ _ ↦
    Finset.measurable_sum Finset.univ fun _ _ ↦ hf.eval_matrix.mul hg.eval_matrix

variable [DecidableEq ι]

/-- Measurability of the $\ell^2$ operator norm on `Matrix ι ι ℝ`. -/
@[fun_prop]
lemma measurable_opNorm : Measurable (fun A : Matrix ι ι ℝ ↦ ‖A‖) := by
  simp_rw [Matrix.l2_opNorm_def]
  exact continuous_norm.measurable.comp
    ((toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)).trans
      LinearMap.toContinuousLinearMap).toLinearMap.continuous_of_finiteDimensional.measurable

/-- Sup-norm bound $\|A v\|_\infty \le \|A\| \cdot \|v\|_2$ under the $\ell^2$ operator norm. -/
lemma norm_mulVec_le_opNorm_mul_norm_toLp (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    ‖A *ᵥ v‖ ≤ ‖A‖ * ‖toLp 2 v‖ :=
  ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    PiLp.norm_apply_le (toLp 2 (A *ᵥ v)) i).trans
    (by simpa using Matrix.l2_opNorm_mulVec A (toLp 2 v))

/-- The $\ell^2$ operator norm of the identity matrix in $M_\iota(\mathbb{R})$ is at most $1$. -/
lemma opNorm_one_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hx : ((toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)).trans
      LinearMap.toContinuousLinearMap (1 : Matrix ι ι ℝ)) x = x := by
    ext i; exact congrFun (one_mulVec x.ofLp) i
  rw [hx, one_mul]

/-- On a nonempty finite index type $\iota$, the $\ell^2$ operator norm of $I_\iota$ equals $1$. -/
@[simp]
lemma opNorm_one [Nonempty ι] : ‖(1 : Matrix ι ι ℝ)‖ = 1 := by
  have hdiag : (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [hdiag, Matrix.l2_opNorm_diagonal, pi_norm_const, norm_one]

/-- On a nonempty finite index type $\iota$, $\|c \cdot I_\iota\| = |c|$. -/
@[simp]
lemma opNorm_smul_one [Nonempty ι] (c : ℝ) : ‖(c • 1 : Matrix ι ι ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, opNorm_one, mul_one]

/-- Forward matrix product $M_1 M_2 \cdots M_k$ of length $k \in \mathbb{N}$. -/
def matrixProd (M : ℤ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | k + 1 => matrixProd M k * M ((k : ℤ) + 1)

/-- At length `0`, `matrixProd M 0 = 1`. -/
@[simp, grind =]
lemma matrixProd_zero (M : ℤ → Matrix ι ι ℝ) : matrixProd M 0 = 1 := rfl

/-- Step equation `matrixProd M (k + 1) = matrixProd M k * M (k + 1)`. -/
@[simp, grind =]
lemma matrixProd_succ (M : ℤ → Matrix ι ι ℝ) (k : ℕ) :
    matrixProd M (k + 1) = matrixProd M k * M ((k : ℤ) + 1) := rfl

/-- At length `1`, `matrixProd M 1 = M 1`. -/
lemma matrixProd_one (M : ℤ → Matrix ι ι ℝ) : matrixProd M 1 = M 1 := by simp

/-- Backward recurrence matrix product $M_t M_{t-1} \cdots M_{t-k+1}$ of length $k$ starting at
time $t \in \mathbb{Z}$. -/
def sreProd (M : ℤ → Matrix ι ι ℝ) (t : ℤ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | k + 1 => sreProd M t k * M (t - k)

/-- At length `0`, `sreProd M t 0 = 1`. -/
@[simp, grind =]
lemma sreProd_zero (M : ℤ → Matrix ι ι ℝ) (t : ℤ) : sreProd M t 0 = 1 := rfl

/-- Step equation `sreProd M t (k + 1) = sreProd M t k * M (t - k)`. -/
@[simp, grind =]
lemma sreProd_succ (M : ℤ → Matrix ι ι ℝ) (t : ℤ) (k : ℕ) :
    sreProd M t (k + 1) = sreProd M t k * M (t - k) := rfl

/-- At length `1`, `sreProd M t 1 = M t`. -/
lemma sreProd_one (M : ℤ → Matrix ι ι ℝ) (t : ℤ) : sreProd M t 1 = M t := by simp

/-- Cocycle decomposition `sreProd M t (a + b) = sreProd M t a * sreProd M (t - a) b`. -/
lemma sreProd_add (M : ℤ → Matrix ι ι ℝ) (t : ℤ) (a b : ℕ) :
    sreProd M t (a + b) = sreProd M t a * sreProd M (t - a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, sreProd_succ, ih, sreProd_succ, Matrix.mul_assoc]
    congr 2; congr 1; push_cast; ring

/-- Left-factorization `sreProd M t (k + 1) = M t * sreProd M (t - 1) k`. -/
lemma sreProd_succ_left (M : ℤ → Matrix ι ι ℝ) (t : ℤ) (k : ℕ) :
    sreProd M t (k + 1) = M t * sreProd M (t - 1) k := by
  simpa [Nat.add_comm 1 k] using sreProd_add M t 1 k

/-- Ordered product $f(0) f(1) \cdots f(k - 1)$ of a finite tuple of square matrices. -/
def tupleMatrixProd : ∀ {k : ℕ}, (Fin k → Matrix ι ι ℝ) → Matrix ι ι ℝ
  | 0, _ => 1
  | _ + 1, f => tupleMatrixProd (Fin.init f) * f (Fin.last _)

/-- Empty tuple matrix product equals `1`. -/
@[simp, grind =]
lemma tupleMatrixProd_zero (f : Fin 0 → Matrix ι ι ℝ) : tupleMatrixProd f = 1 := rfl

/-- Recursive step for `tupleMatrixProd` on `Fin (k + 1)`. -/
lemma tupleMatrixProd_succ {k : ℕ} (f : Fin (k + 1) → Matrix ι ι ℝ) :
    tupleMatrixProd f = tupleMatrixProd (Fin.init f) * f (Fin.last k) := rfl

/-- Representation of `matrixProd` as a `tupleMatrixProd`. -/
lemma matrixProd_eq_tupleMatrixProd (M : ℤ → Matrix ι ι ℝ) (k : ℕ) :
    matrixProd M k = tupleMatrixProd (fun i : Fin k ↦ M ((i.val : ℤ) + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [matrixProd_succ, tupleMatrixProd_succ, Fin.val_last, ih]; rfl

/-- Representation of `sreProd` as a `tupleMatrixProd`. -/
lemma sreProd_eq_tupleMatrixProd (M : ℤ → Matrix ι ι ℝ) (t : ℤ) (k : ℕ) :
    sreProd M t k = tupleMatrixProd (fun i : Fin k ↦ M (t - i.val)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sreProd_succ, tupleMatrixProd_succ, Fin.val_last, ih]; rfl

/-- Measurability of `tupleMatrixProd`. -/
@[fun_prop]
lemma measurable_tupleMatrixProd {k : ℕ} : Measurable (tupleMatrixProd (ι := ι) (k := k)) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact measurable_matrix_mul
      (ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc))
      (measurable_pi_apply (Fin.last k))

/-- Measurability of `sreProd` on matrix trajectories `ℤ → Matrix ι ι ℝ`. -/
@[fun_prop]
lemma measurable_sreProd (t : ℤ) (k : ℕ) :
    Measurable (fun M : ℤ → Matrix ι ι ℝ ↦ sreProd M t k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact measurable_matrix_mul ih (measurable_pi_apply (t - k))

/-- Measurability of `matrixProd` on matrix trajectories `ℤ → Matrix ι ι ℝ`. -/
@[fun_prop]
lemma measurable_matrixProd (k : ℕ) :
    Measurable (fun M : ℤ → Matrix ι ι ℝ ↦ matrixProd M k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact measurable_matrix_mul ih (measurable_pi_apply ((k : ℤ) + 1))

/-- Submultiplicative product bound `‖sreProd M t k‖ ≤ ∏ i ∈ range k, ‖M (t - i)‖`. -/
lemma norm_sreProd_le_prod (M : ℤ → Matrix ι ι ℝ) (t : ℤ) (k : ℕ) :
    ‖sreProd M t k‖ ≤ ∏ i ∈ Finset.range k, ‖M (t - i)‖ := by
  induction k with
  | zero => simpa using opNorm_one_le (ι := ι)
  | succ k ih =>
    rw [sreProd_succ, Finset.prod_range_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

/-- Deterministic causal affine recurrence series
$\sum_{k=0}^\infty M_t M_{t-1} \cdots M_{t-k+1} Q_{t-k}$. -/
noncomputable def causalSeries (M : ℤ → Matrix ι ι ℝ) (Q : ℤ → ι → ℝ) (t : ℤ) : ι → ℝ :=
  ∑' k : ℕ, sreProd M t k *ᵥ Q (t - k)

/-- Definitional unfolding of `causalSeries`. -/
lemma causalSeries_def (M : ℤ → Matrix ι ι ℝ) (Q : ℤ → ι → ℝ) (t : ℤ) :
    causalSeries M Q t = ∑' k : ℕ, sreProd M t k *ᵥ Q (t - k) := rfl

/-- Under zero additive forcing `Q = 0`, `causalSeries` vanishes identically. -/
@[simp, grind =]
lemma causalSeries_zero_right (M : ℤ → Matrix ι ι ℝ) (t : ℤ) :
    causalSeries M (fun _ ↦ 0) t = 0 := by
  simp [causalSeries_def]

/-- When summable at `t - 1`, `causalSeries` solves the affine recurrence
$S_t = M_t S_{t-1} + Q_t$. -/
theorem causalSeries_eq_mulVec_add (M : ℤ → Matrix ι ι ℝ) (Q : ℤ → ι → ℝ)
    (t : ℤ) (hsum : Summable (fun k : ℕ ↦ sreProd M (t - 1) k *ᵥ Q (t - 1 - k))) :
    causalSeries M Q t = M t *ᵥ causalSeries M Q (t - 1) + Q t := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := (Matrix.mulVecLin (M t)).toContinuousLinearMap
  have hmap : HasSum (fun k : ℕ ↦ sreProd M t (k + 1) *ᵥ Q (t - ↑(k + 1)))
      (M t *ᵥ causalSeries M Q (t - 1)) := by
    refine (hsum.hasSum.mapL L).congr_fun fun k ↦ ?_
    change sreProd M t (k + 1) *ᵥ Q (t - ↑(k + 1)) =
      M t *ᵥ (sreProd M (t - 1) k *ᵥ Q (t - 1 - ↑k))
    rw [sreProd_succ_left, mulVec_mulVec, show t - ↑(k + 1) = t - 1 - ↑k by push_cast; ring]
  rw [causalSeries_def, ((summable_nat_add_iff 1).mp hmap.summable).tsum_eq_zero_add,
    hmap.tsum_eq]
  simp [add_comm]

/-- Stochastic causal affine recurrence solution process
$V_t(\omega) = \sum_{k=0}^\infty M_t(\omega) \cdots M_{t-k+1}(\omega) Q_{t-k}(\omega)$. -/
noncomputable def causalSolution {Ω : Type*} (M : ℤ → Ω → Matrix ι ι ℝ)
    (Q : ℤ → Ω → ι → ℝ) (t : ℤ) (ω : Ω) : ι → ℝ :=
  causalSeries (M · ω) (Q · ω) t

/-- Definitional unfolding of `causalSolution`. -/
lemma causalSolution_def {Ω : Type*} (M : ℤ → Ω → Matrix ι ι ℝ)
    (Q : ℤ → Ω → ι → ℝ) (t : ℤ) (ω : Ω) :
    causalSolution M Q t ω = causalSeries (M · ω) (Q · ω) t := rfl

/-- Under zero additive forcing `Q = 0`, `causalSolution` vanishes identically. -/
@[simp, grind =]
lemma causalSolution_zero_right {Ω : Type*} (M : ℤ → Ω → Matrix ι ι ℝ) (t : ℤ) (ω : Ω) :
    causalSolution M (fun _ _ ↦ 0) t ω = 0 := by
  simp [causalSolution_def]

end MatrixProductsAndSeries

/-! ### 3. Lower-Truncated Logarithm and Negative Top Lyapunov Exponent -/

section TopLyapunov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lower-truncated logarithm $\mathrm{truncLog}(L, x) = \max(\log x, -L)$ for $x > 0$ and $-L$
for $x \le 0$, guarding `Real.log 0 = 0`. -/
noncomputable def truncLog (L x : ℝ) : ℝ :=
  if x ≤ 0 then -L else max (Real.log x) (-L)

/-- Definitional unfolding of `truncLog`. -/
lemma truncLog_def (L x : ℝ) :
    truncLog L x = if x ≤ 0 then -L else max (Real.log x) (-L) := rfl

/-- On nonpositive inputs `x ≤ 0`, `truncLog L x = -L`. -/
lemma truncLog_nonpos {L x : ℝ} (hx : x ≤ 0) : truncLog L x = -L := by
  simp [truncLog_def, hx]

/-- At `0`, `truncLog L 0 = -L`. -/
@[simp, grind =]
lemma truncLog_zero (L : ℝ) : truncLog L 0 = -L := truncLog_nonpos le_rfl

/-- On strictly positive inputs `x > 0`, `truncLog L x = max (Real.log x) (-L)`. -/
lemma truncLog_pos {L x : ℝ} (hx : 0 < x) : truncLog L x = max (Real.log x) (-L) := by
  simp [truncLog_def, not_le.mpr hx]

/-- Lower bound `-L ≤ truncLog L x` for all `L, x : ℝ`. -/
lemma neg_le_truncLog (L x : ℝ) : -L ≤ truncLog L x := by
  rw [truncLog_def]; split_ifs <;> [exact le_rfl; exact le_max_right _ _]

/-- On strictly positive inputs `x > 0`, `Real.log x ≤ truncLog L x`. -/
lemma log_le_truncLog {x : ℝ} (hx : 0 < x) (L : ℝ) : Real.log x ≤ truncLog L x := by
  rw [truncLog_pos hx]; exact le_max_left _ _

/-- Exponential domination `x ≤ Real.exp (truncLog L x)` for all `x ≥ 0`. -/
lemma le_exp_truncLog {x : ℝ} (hx : 0 ≤ x) (L : ℝ) : x ≤ Real.exp (truncLog L x) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact (Real.exp_pos _).le
  · exact (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr (log_le_truncLog hpos L))

/-- Measurability of `truncLog L`. -/
@[fun_prop]
lemma measurable_truncLog (L : ℝ) : Measurable (truncLog L) :=
  Measurable.ite measurableSet_Iic measurable_const (Real.measurable_log.max measurable_const)

/-- Negative top Lyapunov exponent condition ($\gamma(M) < 0$): there exist a step length $k \ge 1$
and a lower truncation threshold $L \ge 0$ such that
$\int_\Omega \mathrm{truncLog}(L, \|M_1 \cdots M_k\|)\,\mathrm{d}\mu < 0$. -/
def HasNegativeTopLyapunov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (M : ℤ → Ω → Matrix ι ι ℝ) (μ : Measure Ω) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ L : ℝ, 0 ≤ L ∧ ∫ ω, truncLog L ‖matrixProd (M · ω) k‖ ∂μ < 0

/-- Definitional unfolding of `HasNegativeTopLyapunov`. -/
lemma hasNegativeTopLyapunov_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (M : ℤ → Ω → Matrix ι ι ℝ) (μ : Measure Ω) :
    HasNegativeTopLyapunov M μ =
      (∃ k : ℕ, 0 < k ∧ ∃ L : ℝ, 0 ≤ L ∧ ∫ ω, truncLog L ‖matrixProd (M · ω) k‖ ∂μ < 0) := rfl

/-- Characterization of `HasNegativeTopLyapunov`. -/
@[simp, grind =]
lemma hasNegativeTopLyapunov_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (M : ℤ → Ω → Matrix ι ι ℝ) (μ : Measure Ω) :
    HasNegativeTopLyapunov M μ ↔
      ∃ k : ℕ, 0 < k ∧ ∃ L : ℝ, 0 ≤ L ∧ ∫ ω, truncLog L ‖matrixProd (M · ω) k‖ ∂μ < 0 :=
  Iff.rfl

private lemma matrixProd_const_smul_one (c : ℝ) (k : ℕ) :
    matrixProd (fun _ : ℤ ↦ (c • 1 : Matrix ι ι ℝ)) k = c ^ k • 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [matrixProd_succ, ih, smul_mul_smul_comm, mul_one, pow_succ]

/-- Witness (under standard Lean axioms): on a nonempty index type, $M_t = c I_\iota$ with $|c| < 1$
  satisfies
`HasNegativeTopLyapunov` under any probability measure. -/
theorem hasNegativeTopLyapunov_const_smul_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Nonempty ι] {c : ℝ} (hc : |c| < 1) :
    HasNegativeTopLyapunov (fun _ _ ↦ (c • 1 : Matrix ι ι ℝ)) μ := by
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨1, Nat.one_pos, 1, zero_le_one, ?_⟩
    simp [probReal_univ]
  · have habs : 0 < |c| := abs_pos.mpr hc0
    have hlog : Real.log |c| < 0 := Real.log_neg habs hc
    refine ⟨1, Nat.one_pos, -Real.log |c|, by linarith, ?_⟩
    simpa [truncLog_pos habs, probReal_univ, Real.log_abs] using hlog

/-- Standard Lean axioms non-tautology witness: on a nonempty index type, $M_t = c I_\iota$ with
  $|c| \ge 1$
fails `HasNegativeTopLyapunov` under any probability measure. -/
theorem not_hasNegativeTopLyapunov_const_smul_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Nonempty ι] {c : ℝ} (hc : 1 ≤ |c|) :
    ¬ HasNegativeTopLyapunov (fun _ _ ↦ (c • 1 : Matrix ι ι ℝ)) μ := by
  rintro ⟨k, _, L, _, hlt⟩
  have hck : 1 ≤ |c ^ k| := by rw [abs_pow]; exact one_le_pow₀ hc
  have hle : 0 ≤ truncLog L |c ^ k| :=
    (Real.log_nonneg hck).trans (log_le_truncLog (zero_lt_one.trans_le hck) L)
  simp only [matrixProd_const_smul_one, opNorm_smul_one, integral_const, probReal_univ,
    one_smul] at hlt
  linarith

end TopLyapunov

/-! ### 4. Matrix Product Laws and Spectral Moment Radius -/

section ProductLawAndSpectralRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma list_ofFn_prod_eq_tupleMatrixProd :
    ∀ {n : ℕ} (g : Fin n → Matrix ι ι ℝ), (List.ofFn g).prod = tupleMatrixProd g
  | 0, _ => rfl
  | _ + 1, g => by
    rw [List.ofFn_succ', List.prod_concat, tupleMatrixProd_succ]
    congr 1; exact list_ofFn_prod_eq_tupleMatrixProd (Fin.init g)

@[fun_prop]
private lemma measurable_list_ofFn_prod (n : ℕ) :
    Measurable (fun g : Fin n → Matrix ι ι ℝ ↦ (List.ofFn g).prod) := by
  simpa only [list_ofFn_prod_eq_tupleMatrixProd] using measurable_tupleMatrixProd (ι := ι) (k := n)

/-- Law $\nu^{* n}$ of the $n$-fold ordered product $g_0 g_1 \cdots g_{n-1}$ of i.i.d. random
matrices with marginal law $\nu$. -/
noncomputable def prodLaw (ν : Measure (Matrix ι ι ℝ)) (n : ℕ) : Measure (Matrix ι ι ℝ) :=
  (Measure.pi (fun _ : Fin n ↦ ν)).map (fun g ↦ (List.ofFn g).prod)

/-- Definitional unfolding of `prodLaw`. -/
lemma prodLaw_def (ν : Measure (Matrix ι ι ℝ)) (n : ℕ) :
    prodLaw ν n = (Measure.pi (fun _ : Fin n ↦ ν)).map (fun g ↦ (List.ofFn g).prod) := rfl

/-- Probability-measure instance on `prodLaw ν n` when `ν` is a probability measure. -/
instance instIsProbabilityMeasureProdLaw (ν : Measure (Matrix ι ι ℝ)) [IsProbabilityMeasure ν]
    (n : ℕ) : IsProbabilityMeasure (prodLaw ν n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_list_ofFn_prod (ι := ι) n).aemeasurable).mpr
    inferInstance

/-- At `n = 0`, `prodLaw ν 0 = Measure.dirac 1`. -/
@[simp, grind =]
lemma prodLaw_zero (ν : Measure (Matrix ι ι ℝ)) [IsProbabilityMeasure ν] :
    prodLaw ν 0 = Measure.dirac 1 := by
  classical
  ext s hs
  rw [prodLaw_def, Measure.map_apply (measurable_list_ofFn_prod 0) hs, Measure.dirac_apply' _ hs]
  have hpre : (fun g : Fin 0 → Matrix ι ι ℝ ↦ (List.ofFn g).prod) ⁻¹' s =
      if (1 : Matrix ι ι ℝ) ∈ s then Set.univ else ∅ := by
    ext g; split_ifs with h <;> simp [h]
  rw [hpre]; split_ifs with h <;> simp [h]

/-- At `n = 1`, `prodLaw ν 1 = ν`. -/
@[simp, grind =]
lemma prodLaw_one (ν : Measure (Matrix ι ι ℝ)) [IsProbabilityMeasure ν] :
    prodLaw ν 1 = ν := by
  have heq : (fun g : Fin 1 → Matrix ι ι ℝ ↦ (List.ofFn g).prod) = Function.eval 0 := by
    funext g; simp
  rw [prodLaw_def, heq]
  exact (measurePreserving_eval (fun _ : Fin 1 ↦ ν) 0).map_eq

/-- Spectral moment radius
$\kappa_\nu(s) = \inf_{n \ge 1} (\int \|A\|^s\,\mathrm{d}\nu^{* n}(A))^{1/n}$. -/
noncomputable def momentSpectralRadius (ν : Measure (Matrix ι ι ℝ)) (s : ℝ) : ℝ :=
  ⨅ n : {n : ℕ // 0 < n}, (∫ A, ‖A‖ ^ s ∂(prodLaw ν n.val)) ^ ((n.val : ℝ)⁻¹)

/-- Definitional unfolding of `momentSpectralRadius`. -/
lemma momentSpectralRadius_def (ν : Measure (Matrix ι ι ℝ)) (s : ℝ) :
    momentSpectralRadius ν s =
      ⨅ n : {n : ℕ // 0 < n}, (∫ A, ‖A‖ ^ s ∂(prodLaw ν n.val)) ^ ((n.val : ℝ)⁻¹) := rfl

/-- At exponent `s = 0`, `momentSpectralRadius ν 0 = 1` for every probability measure `ν`. -/
@[simp, grind =]
lemma momentSpectralRadius_zero (ν : Measure (Matrix ι ι ℝ)) [IsProbabilityMeasure ν] :
    momentSpectralRadius ν 0 = 1 := by
  simp [momentSpectralRadius_def]

/-- Law identification between `prodLaw ν n` and the forward matrix product of an i.i.d. sequence
with marginal law $\nu$. -/
theorem prodLaw_eq_map_matrixProd {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℤ → Ω → Matrix ι ι ℝ} {ν : Measure (Matrix ι ι ℝ)}
    (hIndep : iIndepFun M μ) (hIdent : ∀ k, IdentDistrib (M k) (M 0) μ μ)
    (hν : ν = μ.map (M 0)) (n : ℕ) :
    prodLaw ν n = μ.map (fun ω ↦ matrixProd (M · ω) n) := by
  let idx : Fin n → ℤ := fun i ↦ (i.val : ℤ) + 1
  have hIndepFin : iIndepFun (fun i : Fin n ↦ M (idx i)) μ :=
    hIndep.precomp fun i j hij ↦ Fin.ext (by dsimp [idx] at hij; omega)
  have hmeas : ∀ i : Fin n, AEMeasurable (M (idx i)) μ := fun i ↦ (hIdent (idx i)).aemeasurable_fst
  have hmap_pi : μ.map (fun ω (i : Fin n) ↦ M (idx i) ω) = Measure.pi (fun _ : Fin n ↦ ν) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hIndepFin]
    congr 1; funext i; rw [hν, (hIdent (idx i)).map_eq]
  rw [prodLaw_def, ← hmap_pi,
    AEMeasurable.map_map_of_aemeasurable (measurable_list_ofFn_prod n).aemeasurable
      (AEMeasurable.of_eval hmeas)]
  congr 1; funext ω
  rw [Function.comp_apply, list_ofFn_prod_eq_tupleMatrixProd, matrixProd_eq_tupleMatrixProd]

/-- Identification of `momentSpectralRadius` with the infimum over i.i.d. forward matrix
products. -/
theorem momentSpectralRadius_eq_matrixProd {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℤ → Ω → Matrix ι ι ℝ} {ν : Measure (Matrix ι ι ℝ)}
    (hIndep : iIndepFun M μ) (hIdent : ∀ k, IdentDistrib (M k) (M 0) μ μ)
    (hν : ν = μ.map (M 0)) (s : ℝ) :
    momentSpectralRadius ν s =
      ⨅ n : {n : ℕ // 0 < n}, (∫ ω, ‖matrixProd (M · ω) n.val‖ ^ s ∂μ) ^ ((n.val : ℝ)⁻¹) := by
  rw [momentSpectralRadius_def]
  congr 1; funext n
  have hm : AEMeasurable (fun ω ↦ matrixProd (M · ω) n.val) μ := by
    have hcomp : (fun ω ↦ matrixProd (M · ω) n.val) =
        tupleMatrixProd ∘ (fun ω (i : Fin n.val) ↦ M ((i.val : ℤ) + 1) ω) :=
      funext fun ω ↦ matrixProd_eq_tupleMatrixProd (M · ω) n.val
    rw [hcomp]
    exact measurable_tupleMatrixProd.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hIdent ((i.val : ℤ) + 1)).aemeasurable_fst)
  rw [prodLaw_eq_map_matrixProd hIndep hIdent hν n.val,
    integral_map hm (measurable_opNorm.pow_const s).aestronglyMeasurable]

end ProductLawAndSpectralRadius

end AffineRecurrence

end ProbabilityTheory
