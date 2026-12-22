module

public import PaperLib.Analysis.BoundedDeformation.StrainMeasure
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.Matrix

/-!
# Unit Conditional Second-Moment Noise Calculus, Matrix Pull-Out, and Schur Forms

This module builds reusable measure-theoretic and matrix-algebraic infrastructure for discrete-time
martingale-difference noise, stochastic difference equations, and linear-quadratic control systems:

1. **Unit conditional second-moment calculus (`MeasureTheory.HasUnitCondVar`)**: properties of a
   square-integrable real random variable $w$ satisfying $\mathbb{E}[w^2 \mid \mathcal{G}] = 1$
   almost surely (coinciding with unit conditional variance when
   $\mathbb{E}[w \mid \mathcal{G}] = 0$), including trimmed measure invariance of the
   $w^2$-weighted measure, $L^2$-isometry of multiplication by $w$ against
   $\mathcal{G}$-measurable random vectors, $L^2$-contraction of the weighted conditional
   expectation $Y \mapsto \mathbb{E}[w Y \mid \mathcal{G}]$, and $L^\infty$ / integrability
   preservation for Banach-, scalar-, and matrix-valued observables.
2. **Coordinatewise `MemLp`, `StronglyMeasurable`, and `condExp` pull-out calculus**:
   characterizations of strong measurability and $L^p$-membership for finite-dimensional vectors and
   matrices (equipped with the Frobenius norm), bilinear $L^p$ and integrability bounds for
   matrix-vector and matrix-matrix products, commutation of conditional expectation with entry
   projections and transposition, matrix-vector and matrix-matrix pull-out identities, and
   inner-product orthogonality against $\mathcal{G}$-measurable test vectors.
3. **Schur-complement quadratic-form nonnegativity (`Matrix`)**: positive definiteness from a
   uniform spectral lower bound $R - \delta I \succeq 0$, completion-of-squares identity expressing
   $x^{\top} Q x + 2 (L^{\top} u)^{\top} x + u^{\top} R u$ via the Schur complement
   $Q - L^{\top} R^{-1} L$, and the resulting joint nonnegativity criterion.
4. **Concrete examples**: positive and negative examples on the fair-coin probability space `Bool`
   for `HasUnitCondVar`.

## Main declarations

- `MeasureTheory.HasUnitCondVar`, `MeasureTheory.hasUnitCondVar_def`,
  `MeasureTheory.hasUnitCondVar_iff`, `MeasureTheory.HasUnitCondVar.withDensity_sq_trim`,
  `MeasureTheory.HasUnitCondVar.lintegral_mul_sq_eq`,
  `MeasureTheory.HasUnitCondVar.eLpNorm_two_smul_eq`,
  `MeasureTheory.HasUnitCondVar.memLp_two_smul`,
  `MeasureTheory.HasUnitCondVar.integrable_sq_smul`,
  `MeasureTheory.HasUnitCondVar.integrable_mul_of_memLp_two`,
  `MeasureTheory.HasUnitCondVar.integrable_smul_of_memLp_two`,
  `MeasureTheory.HasUnitCondVar.eLpNorm_two_condExp_mul_le`,
  `MeasureTheory.HasUnitCondVar.memLp_two_condExp_mul`,
  `MeasureTheory.HasUnitCondVar.memLp_two_condExp_smul_pi`,
  `MeasureTheory.HasUnitCondVar.integrable_smul_of_memLp_top`,
  `MeasureTheory.HasUnitCondVar.integrable_sq_smul_of_memLp_top`,
  `MeasureTheory.HasUnitCondVar.memLp_top_condExp_smul`,
  `MeasureTheory.HasUnitCondVar.memLp_top_condExp_sq_smul`,
  `MeasureTheory.HasUnitCondVar.memLp_top_condExp_smul_real`,
  `MeasureTheory.HasUnitCondVar.memLp_top_condExp_sq_smul_real`,
  `MeasureTheory.HasUnitCondVar.memLp_top_condExp_smul_matrix`,
  `MeasureTheory.HasUnitCondVar.memLp_top_condExp_sq_smul_matrix`,
  `MeasureTheory.HasUnitCondVar.integrable_smul_of_memLp_top_matrix`,
  `MeasureTheory.HasUnitCondVar.integrable_sq_smul_of_memLp_top_matrix`.
- `MeasureTheory.stronglyMeasurable_pi_iff`, `MeasureTheory.stronglyMeasurable_matrix_iff`,
  `MeasureTheory.memLp_matrix_iff`,
  `MeasureTheory.MemLp.mulVec_of_memLp_top_memLp_two`,
  `MeasureTheory.MemLp.matrixMul_of_memLp_top`, `MeasureTheory.MemLp.transpose_matrix`,
  `MeasureTheory.MemLp.integrable_dotProduct_of_memLp_two`,
  `MeasureTheory.condExp_matrix_apply_ae`,
  `MeasureTheory.condExp_transpose_ae_eq`,
  `MeasureTheory.condExp_mulVec_of_stronglyMeasurable_left`,
  `MeasureTheory.condExp_mulVec_of_stronglyMeasurable_right`,
  `MeasureTheory.condExp_matrixMul_of_stronglyMeasurable_left`,
  `MeasureTheory.condExp_matrixMul_of_stronglyMeasurable_right`,
  `MeasureTheory.integral_dotProduct_condExp_eq`,
  `MeasureTheory.HasUnitCondVar.integral_dotProduct_smul_eq`,
  `MeasureTheory.HasUnitCondVar.condExp_mulVec_smul_ae_eq`,
  `MeasureTheory.HasUnitCondVar.condExp_mulVec_sq_smul_ae_eq`.
- `Matrix.posDef_of_sub_smul_one_posSemidef`, `Matrix.quadForm_eq_schur_add_sq`,
  `Matrix.quadForm_nonneg_of_schur`.
- `MeasureTheory.hasUnitCondVar_rademacherBool`,
  `MeasureTheory.condExp_rademacherBool_bot`, `MeasureTheory.not_hasUnitCondVar_zero_bool`.

## References

* Yiwei Wu, Xun Li, Qingxin Meng, *Discrete-Time LQ Stochastic Two-Person Nonzero-Sum Difference
  Games with Random Coefficients: Open-Loop Nash Equilibrium*, arXiv:2410.01741 (2025) (source
  licensed under CC0 1.0).
-/

public section

open Filter
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius

namespace MeasureTheory

/-! ### Section 1: Unit-conditional-variance noise calculus -/

section UnitCondVar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real random variable `w` has unit conditional second moment with respect to a sub-σ-algebra
`m` under a measure `μ` if `w ∈ L²(μ)` and `μ[w² | m] = 1` almost everywhere. -/
def HasUnitCondVar (μ : Measure Ω) (m : MeasurableSpace Ω) (w : Ω → ℝ) : Prop :=
  MemLp w 2 μ ∧ μ[fun ω ↦ (w ω) ^ 2 | m] =ᵐ[μ] 1

/-- Definitional unfolding of `HasUnitCondVar`. -/
theorem hasUnitCondVar_def (μ : Measure Ω) (m : MeasurableSpace Ω) (w : Ω → ℝ) :
    HasUnitCondVar μ m w ↔ MemLp w 2 μ ∧ μ[fun ω ↦ (w ω) ^ 2 | m] =ᵐ[μ] 1 :=
  Iff.rfl

@[simp, grind =]
theorem hasUnitCondVar_iff {μ : Measure Ω} {m : MeasurableSpace Ω} {w : Ω → ℝ} :
    HasUnitCondVar μ m w ↔ MemLp w 2 μ ∧ μ[fun ω ↦ (w ω) ^ 2 | m] =ᵐ[μ] 1 :=
  Iff.rfl

private theorem exists_ae_norm_le_of_memLp_top {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C := by
  have hlt : eLpNormEssSup f μ < ∞ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact hf.eLpNorm_lt_top
  refine ⟨(eLpNormEssSup f μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with ω hω
  exact ENNReal.toReal_mono hlt.ne hω

namespace HasUnitCondVar

variable {μ : Measure Ω} {m : MeasurableSpace Ω} {w : Ω → ℝ}

/-- The `L²` membership component of `HasUnitCondVar`. -/
theorem memLp (hw : HasUnitCondVar μ m w) : MemLp w 2 μ :=
  hw.1

/-- The unit conditional second-moment identity `μ[w² | m] =ᵐ[μ] 1`. -/
theorem condExp_sq_ae_eq_one (hw : HasUnitCondVar μ m w) :
    μ[fun ω ↦ (w ω) ^ 2 | m] =ᵐ[μ] 1 :=
  hw.2

/-- A unit-conditional-variance random variable has integrable square. -/
theorem integrable_sq (hw : HasUnitCondVar μ m w) : Integrable (fun ω ↦ (w ω) ^ 2) μ :=
  hw.memLp.integrable_sq

/-- On a finite measure space, a unit-conditional-variance random variable is integrable. -/
theorem integrable [IsFiniteMeasure μ] (hw : HasUnitCondVar μ m w) : Integrable w μ :=
  memLp_one_iff_integrable.mp (hw.memLp.mono_exponent one_le_two)

/-- Weighting `μ` by the density `ω ↦ (w ω)²` preserves its restriction to the sub-σ-algebra `m`. -/
theorem withDensity_sq_trim [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hw : HasUnitCondVar μ m w) :
    (μ.withDensity (fun ω ↦ ENNReal.ofReal ((w ω) ^ 2))).trim hm = μ.trim hm := by
  ext s hs
  rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs,
    withDensity_apply _ (hm s hs)]
  have hsq : Integrable (fun ω ↦ (w ω) ^ 2) μ := hw.integrable_sq
  have hnonneg : 0 ≤ᵐ[μ.restrict s] fun ω ↦ (w ω) ^ 2 :=
    Eventually.of_forall fun ω ↦ sq_nonneg (w ω)
  rw [← ofReal_integral_eq_lintegral_ofReal hsq.integrableOn hnonneg]
  have hint_eq : ∫ ω in s, (w ω) ^ 2 ∂μ = ∫ ω in s, (1 : ℝ) ∂μ := by
    calc
      ∫ ω in s, (w ω) ^ 2 ∂μ
        = ∫ ω in s, μ[fun x ↦ (w x) ^ 2 | m] ω ∂μ := (setIntegral_condExp hm hsq hs).symm
      _ = ∫ ω in s, (1 : ℝ) ∂μ :=
        setIntegral_congr_ae (hm s hs) (hw.condExp_sq_ae_eq_one.mono fun ω hω _ ↦ hω)
  rw [hint_eq, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ s)]

/-- For any `m`-measurable nonnegative extended-real function `f`, weighting the Lebesgue integral
by `(w ω)²` leaves the integral unchanged. -/
theorem lintegral_mul_sq_eq [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hw : HasUnitCondVar μ m w)
    {f : Ω → ℝ≥0∞} (hf : Measurable[m] f) :
    ∫⁻ ω, f ω * ENNReal.ofReal ((w ω) ^ 2) ∂μ = ∫⁻ ω, f ω ∂μ := by
  have hmeas_w : AEMeasurable (fun ω ↦ ENNReal.ofReal ((w ω) ^ 2)) μ :=
    hw.integrable_sq.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have htrim : (μ.withDensity (fun ω ↦ ENNReal.ofReal ((w ω) ^ 2))).trim hm = μ.trim hm :=
    hw.withDensity_sq_trim hm
  calc
    ∫⁻ ω, f ω * ENNReal.ofReal ((w ω) ^ 2) ∂μ
      = ∫⁻ ω, ENNReal.ofReal ((w ω) ^ 2) * f ω ∂μ := by simp_rw [mul_comm]
    _ = ∫⁻ ω, f ω ∂(μ.withDensity (fun ω ↦ ENNReal.ofReal ((w ω) ^ 2))) :=
      (lintegral_withDensity_eq_lintegral_mul₀ hmeas_w (hf.mono hm le_rfl).aemeasurable).symm
    _ = ∫⁻ ω, f ω ∂((μ.withDensity (fun ω ↦ ENNReal.ofReal ((w ω) ^ 2))).trim hm) :=
      (lintegral_trim hm hf).symm
    _ = ∫⁻ ω, f ω ∂(μ.trim hm) := by rw [htrim]
    _ = ∫⁻ ω, f ω ∂μ := lintegral_trim hm hf

/-- Multiplication by `w` is an `L²`-isometry on `m`-strongly measurable Banach-valued random
variables. -/
theorem eLpNorm_two_smul_eq [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hw : HasUnitCondVar μ m w)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Ω → E} (hZ : StronglyMeasurable[m] Z) :
    eLpNorm (fun ω ↦ w ω • Z ω) 2 μ = eLpNorm Z 2 μ := by
  have hZ_aesm : AEStronglyMeasurable[mΩ] Z μ := (hZ.mono hm).aestronglyMeasurable
  have hwZ_aesm : AEStronglyMeasurable[mΩ] (fun ω ↦ w ω • Z ω) μ :=
    hw.memLp.aestronglyMeasurable.smul hZ_aesm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hwZ_aesm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hZ_aesm]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  have hZ_meas : Measurable[m] (fun ω ↦ ‖Z ω‖ₑ ^ (2 : ℝ)) :=
    hZ.eNorm.pow_const (2 : ℝ)
  calc
    ∫⁻ ω, ‖w ω • Z ω‖ₑ ^ (2 : ℝ) ∂μ
      = ∫⁻ ω, ‖Z ω‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((w ω) ^ 2) ∂μ := by
        refine lintegral_congr fun ω ↦ ?_
        rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        congr 1
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
          sq_abs]
    _ = ∫⁻ ω, ‖Z ω‖ₑ ^ (2 : ℝ) ∂μ := hw.lintegral_mul_sq_eq hm hZ_meas

/-- Multiplication by `w` preserves `L²(μ)` membership for `m`-strongly measurable random vectors.
-/
theorem memLp_two_smul [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hw : HasUnitCondVar μ m w)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Ω → E} (hZ : StronglyMeasurable[m] Z) (hZ2 : MemLp Z 2 μ) :
    MemLp (fun ω ↦ w ω • Z ω) 2 μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, hw.eLpNorm_two_smul_eq hm hZ]
  exact hZ2.eLpNorm_lt_top

/-- Weighting an `m`-strongly measurable integrable random vector by `w²` preserves integrability.
-/
theorem integrable_sq_smul [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hw : HasUnitCondVar μ m w)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Ω → E} (hZ : StronglyMeasurable[m] Z) (hZ1 : Integrable Z μ) :
    Integrable (fun ω ↦ (w ω) ^ 2 • Z ω) μ := by
  refine ⟨hw.integrable_sq.aestronglyMeasurable.smul (hZ.mono hm).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hmeas : Measurable[m] (fun ω ↦ ‖Z ω‖ₑ) := hZ.eNorm
  have heq :
      ∫⁻ ω, ‖(w ω) ^ 2 • Z ω‖ₑ ∂μ = ∫⁻ ω, ‖Z ω‖ₑ * ENNReal.ofReal ((w ω) ^ 2) ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    rw [eNorm_smul, mul_comm, Real.eNorm_eq_ofReal (sq_nonneg (w ω))]
  rw [heq, hw.lintegral_mul_sq_eq hm hmeas]
  exact hZ1.hasFiniteIntegral

/-- Multiplying `w` with any real `L²(μ)` random variable produces an integrable function. -/
theorem integrable_mul_of_memLp_two (hw : HasUnitCondVar μ m w) {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Integrable (fun ω ↦ w ω * Y ω) μ :=
  hw.memLp.integrable_mul hY

/-- Scaling any Banach-valued `L²(μ)` random variable by `w` produces an integrable function. -/
theorem integrable_smul_of_memLp_two (hw : HasUnitCondVar μ m w)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Ω → E} (hY : MemLp Y 2 μ) :
    Integrable (fun ω ↦ w ω • Y ω) μ :=
  memLp_one_iff_integrable.mp (hw.memLp.smul hY)

/-- Symmetric truncation `clampReal R x = max (-R) (min R x)` for `R ≥ 0`. -/
private def clampReal (R x : ℝ) : ℝ := max (-R) (min R x)

private lemma abs_clampReal_eq (R x : ℝ) (hR : 0 ≤ R) : |clampReal R x| = min R |x| := by
  dsimp [clampReal]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right (le_trans (neg_nonpos.mpr hR) (le_min hR hx)),
      abs_of_nonneg (le_min hR hx), abs_of_nonneg hx]
  · rw [min_eq_right (hx.trans hR), abs_of_nonpos (max_le (neg_nonpos.mpr hR) hx),
      abs_of_nonpos hx, ← min_neg_neg, neg_neg]

private lemma clampReal_sq_le_mul (R x : ℝ) (hR : 0 ≤ R) :
    (clampReal R x) ^ 2 ≤ clampReal R x * x := by
  dsimp [clampReal]
  rcases le_total R x with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith), sq]
    exact mul_le_mul_of_nonneg_left h1 hR
  · rw [min_eq_right h1]
    rcases le_total x (-R) with h2 | h2
    · rw [max_eq_left h2, sq]; nlinarith
    · rw [max_eq_right h2, sq]

private lemma rpow_two_integral_eq_eLpNorm_toReal {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = (eLpNorm f 2 μ).toReal := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ by positivity)
    ((hf.aestronglyMeasurable.norm.pow 2).congr (ae_of_all _ fun ω ↦ by simp))]
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs, ENNReal.rpow_two, Real.rpow_two,
    ← ENNReal.ofReal_pow (abs_nonneg _)]

/-- The weighted conditional expectation `Y ↦ μ[w * Y | m]` is an `L²(μ)`-contraction. -/
theorem eLpNorm_two_condExp_mul_le [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hw : HasUnitCondVar μ m w)
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    eLpNorm (μ[fun ω ↦ w ω * Y ω | m]) 2 μ ≤ eLpNorm Y 2 μ := by
  set g : Ω → ℝ := μ[fun ω ↦ w ω * Y ω | m] with hg_def
  have hg_meas : StronglyMeasurable[m] g := stronglyMeasurable_condExp
  have hg_int : Integrable g μ := integrable_condExp
  have hwY_int : Integrable (fun ω ↦ w ω * Y ω) μ := hw.integrable_mul_of_memLp_two hY
  let trunc (n : ℕ) (ω : Ω) : ℝ := clampReal (n : ℝ) (g ω)
  have htrunc_meas : ∀ n : ℕ, StronglyMeasurable[m] (trunc n) := fun n ↦
    stronglyMeasurable_const.sup (stronglyMeasurable_const.inf hg_meas)
  have htrunc_bdd : ∀ (n : ℕ) (ω : Ω), |trunc n ω| ≤ (n : ℝ) := fun n ω ↦ by
    rw [show trunc n ω = clampReal (n : ℝ) (g ω) from rfl,
      abs_clampReal_eq _ _ (Nat.cast_nonneg n)]
    exact min_le_left _ _
  have htrunc_bound : ∀ n : ℕ, eLpNorm (trunc n) 2 μ ≤ eLpNorm Y 2 μ := by
    intro n
    have ht_aesm : AEStronglyMeasurable[mΩ] (trunc n) μ :=
      ((htrunc_meas n).mono hm).aestronglyMeasurable
    have ht_mem : MemLp (trunc n) 2 μ :=
      MemLp.of_bound ht_aesm (n : ℝ) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact htrunc_bdd n ω)
    have htw_mem : MemLp (fun ω ↦ w ω * trunc n ω) 2 μ := by
      simpa [smul_eq_mul] using hw.memLp_two_smul hm (htrunc_meas n) ht_mem
    have htw_norm : eLpNorm (fun ω ↦ w ω * trunc n ω) 2 μ = eLpNorm (trunc n) 2 μ := by
      simpa [smul_eq_mul] using hw.eLpNorm_two_smul_eq hm (htrunc_meas n)
    have htg_int : Integrable (fun ω ↦ trunc n ω * g ω) μ :=
      hg_int.bdd_mul ht_aesm
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact htrunc_bdd n ω)
    have htwY_int : Integrable (fun ω ↦ trunc n ω * (w ω * Y ω)) μ := by
      have : (fun ω ↦ trunc n ω * (w ω * Y ω)) = fun ω ↦ (w ω * trunc n ω) * Y ω := by
        ext ω; ring
      rw [this]
      exact htw_mem.integrable_mul hY
    have hce_pull : μ[fun ω ↦ trunc n ω * (w ω * Y ω) | m] =ᵐ[μ] fun ω ↦ trunc n ω * g ω :=
      condExp_mul_of_stronglyMeasurable_left (htrunc_meas n) htwY_int hwY_int
    have hint_eq : ∫ ω, trunc n ω * g ω ∂μ = ∫ ω, (w ω * trunc n ω) * Y ω ∂μ := by
      calc
        ∫ ω, trunc n ω * g ω ∂μ
          = ∫ ω, μ[fun x ↦ trunc n x * (w x * Y x) | m] ω ∂μ :=
            (integral_congr_ae hce_pull).symm
        _ = ∫ ω, trunc n ω * (w ω * Y ω) ∂μ := integral_condExp hm
        _ = ∫ ω, (w ω * trunc n ω) * Y ω ∂μ := integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    have hsq_le : ∫ ω, (trunc n ω) ^ 2 ∂μ ≤
        (eLpNorm (trunc n) 2 μ).toReal * (eLpNorm Y 2 μ).toReal := by
      calc
        ∫ ω, (trunc n ω) ^ 2 ∂μ
          ≤ ∫ ω, trunc n ω * g ω ∂μ :=
            integral_mono ht_mem.integrable_sq htg_int fun ω ↦
              clampReal_sq_le_mul (n : ℝ) (g ω) (Nat.cast_nonneg n)
        _ = ∫ ω, (w ω * trunc n ω) * Y ω ∂μ := hint_eq
        _ ≤ ∫ ω, ‖(w ω * trunc n ω) * Y ω‖ ∂μ :=
            le_trans (le_abs_self _) abs_integral_le_integral_abs
        _ = ∫ ω, ‖w ω * trunc n ω‖ * ‖Y ω‖ ∂μ := by simp_rw [norm_mul]
        _ ≤ (eLpNorm (fun ω ↦ w ω * trunc n ω) 2 μ).toReal * (eLpNorm Y 2 μ).toReal := by
            have h2eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
            have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
              Real.HolderConjugate.two_two (h2eq ▸ htw_mem) (h2eq ▸ hY)
            rwa [rpow_two_integral_eq_eLpNorm_toReal htw_mem,
              rpow_two_integral_eq_eLpNorm_toReal hY] at hcs
        _ = (eLpNorm (trunc n) 2 μ).toReal * (eLpNorm Y 2 μ).toReal := by rw [htw_norm]
    have hsq_eq : ∫ ω, (trunc n ω) ^ 2 ∂μ = ((eLpNorm (trunc n) 2 μ).toReal) ^ 2 := by
      have hsq1 := congrArg (· ^ 2) (rpow_two_integral_eq_eLpNorm_toReal ht_mem)
      have hnn : 0 ≤ ∫ ω, ‖trunc n ω‖ ^ (2 : ℝ) ∂μ :=
        integral_nonneg fun ω ↦ by positivity
      have hlhs : ((∫ ω, ‖trunc n ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 =
          ∫ ω, (trunc n ω) ^ 2 ∂μ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
        norm_num
      exact hlhs.symm.trans hsq1
    rw [hsq_eq] at hsq_le
    have htoReal : (eLpNorm (trunc n) 2 μ).toReal ≤ (eLpNorm Y 2 μ).toReal := by
      by_cases hzero : (eLpNorm (trunc n) 2 μ).toReal = 0
      · rw [hzero]; exact ENNReal.toReal_nonneg
      · have hpos : 0 < (eLpNorm (trunc n) 2 μ).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hzero)
        nlinarith
    exact (ENNReal.toReal_le_toReal ht_mem.eLpNorm_ne_top hY.eLpNorm_ne_top).mp htoReal
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hg_int.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hY.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hmono : Monotone (fun n : ℕ ↦ fun ω ↦ ‖trunc n ω‖ₑ ^ (2 : ℝ)) := by
    intro i j hij ω
    dsimp only
    gcongr
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_clampReal_eq _ _ (Nat.cast_nonneg i), abs_clampReal_eq _ _ (Nat.cast_nonneg j)]
    exact ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr hij))
  have hsup : ∀ ω, ⨆ n : ℕ, ‖trunc n ω‖ₑ ^ (2 : ℝ) = ‖g ω‖ₑ ^ (2 : ℝ) := fun ω ↦ by
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · gcongr
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_clampReal_eq _ _ (Nat.cast_nonneg n)]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    · obtain ⟨N, hN⟩ := exists_nat_ge |g ω|
      refine le_iSup_of_le N (le_of_eq ?_)
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_clampReal_eq _ _ (Nat.cast_nonneg N), min_eq_right hN]
  have hlint_le : ∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂μ := by
    have hmeas_seq : ∀ n : ℕ, Measurable[mΩ] (fun ω ↦ ‖trunc n ω‖ₑ ^ (2 : ℝ)) := fun n ↦
      ((htrunc_meas n).mono hm).eNorm.pow_const (2 : ℝ)
    calc
      ∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂μ
        = ∫⁻ ω, ⨆ n : ℕ, ‖trunc n ω‖ₑ ^ (2 : ℝ) ∂μ := by simp_rw [hsup]
      _ = ⨆ n : ℕ, ∫⁻ ω, ‖trunc n ω‖ₑ ^ (2 : ℝ) ∂μ := lintegral_iSup hmeas_seq hmono
      _ ≤ ∫⁻ ω, ‖Y ω‖ₑ ^ (2 : ℝ) ∂μ := by
        refine iSup_le fun n ↦ ?_
        have h := htrunc_bound n
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          ((htrunc_meas n).mono hm).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hY.aestronglyMeasurable] at h
        simp only [ENNReal.toReal_ofNat] at h
        have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2
        simpa [show (1 / (2 : ℝ)) * 2 = 1 by norm_num] using h2
  exact ENNReal.rpow_le_rpow hlint_le (by norm_num)

/-- The weighted conditional expectation `μ[w * Y | m]` of a real `L²(μ)` random variable `Y`
belongs to `L²(μ)`. -/
theorem memLp_two_condExp_mul [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hw : HasUnitCondVar μ m w)
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    MemLp (μ[fun ω ↦ w ω * Y ω | m]) 2 μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  exact (hw.eLpNorm_two_condExp_mul_le hm hY).trans_lt hY.eLpNorm_lt_top

/-- The conditional expectation of `|w|` is bounded almost everywhere by `1`. -/
private theorem condExp_abs_ae_le_one [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (hw : HasUnitCondVar μ m w) :
    μ[fun ω ↦ |w ω| | m] ≤ᵐ[μ] 1 := by
  have habs_le : ∀ ω, |w ω| ≤ ((1 : ℝ) + (w ω) ^ 2) / 2 := fun ω ↦ by
    nlinarith [sq_nonneg (|w ω| - 1), sq_abs (w ω)]
  have hrhs_int : Integrable (fun ω ↦ ((1 : ℝ) + (w ω) ^ 2) / 2) μ :=
    ((integrable_const (1 : ℝ)).add hw.integrable_sq).div_const 2
  have hmono : μ[fun ω ↦ |w ω| | m] ≤ᵐ[μ] μ[fun ω ↦ ((1 : ℝ) + (w ω) ^ 2) / 2 | m] :=
    condExp_mono hw.integrable.abs hrhs_int (ae_of_all _ habs_le)
  have hlin : μ[fun ω ↦ ((1 : ℝ) + (w ω) ^ 2) / 2 | m] =ᵐ[μ] 1 := by
    have hdiv : (fun ω ↦ ((1 : ℝ) + (w ω) ^ 2) / 2) =
        (2⁻¹ : ℝ) • ((fun _ : Ω ↦ (1 : ℝ)) + fun ω ↦ (w ω) ^ 2) := by
      ext ω; simp [div_eq_inv_mul]
    rw [hdiv]
    filter_upwards [condExp_smul (2⁻¹ : ℝ) ((fun _ : Ω ↦ (1 : ℝ)) + fun ω ↦ (w ω) ^ 2) m,
      condExp_add (integrable_const (1 : ℝ)) hw.integrable_sq m,
      hw.condExp_sq_ae_eq_one] with ω h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, condExp_const hm (1 : ℝ), h3]
    norm_num
  exact hmono.trans hlin.le

/-- Generic Banach-valued helper: if `g ∈ L∞(μ)` and `w` has unit conditional variance, then
`μ[w • g | m] ∈ L∞(μ)`. -/
private theorem memLp_top_condExp_smul_aux [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (hw : HasUnitCondVar μ m w) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : Ω → E} (hg : MemLp g ∞ μ) :
    MemLp (μ[fun ω ↦ w ω • g ω | m]) ∞ μ := by
  obtain ⟨C, hC0, hC⟩ := exists_ae_norm_le_of_memLp_top hg
  have hint : Integrable (fun ω ↦ w ω • g ω) μ :=
    memLp_one_iff_integrable.mp ((hw.memLp.mono_exponent one_le_two).smul hg)
  refine memLp_top_of_bound integrable_condExp.aestronglyMeasurable C ?_
  have h1 : ∀ᵐ ω ∂μ, ‖w ω • g ω‖ ≤ C * |w ω| :=
    hC.mono fun ω hω ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm C]
      exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
  have h2 := norm_condExp_le (μ := μ) (m := m) (fun ω ↦ w ω • g ω)
  have h3 := condExp_mono (m := m) hint.norm (hw.integrable.abs.const_mul C) h1
  have h4 : μ[fun x ↦ C * |w x| | m] =ᵐ[μ] fun x ↦ C * μ[fun y ↦ |w y| | m] x :=
    condExp_smul (μ := μ) C (fun ω ↦ |w ω|) m
  filter_upwards [h2, h3, h4, hw.condExp_abs_ae_le_one hm] with ω h2ω h3ω h4ω h5ω
  have hstep : ‖μ[fun x ↦ w x • g x | m] ω‖ ≤ C * μ[fun x ↦ |w x| | m] ω := by
    calc
      ‖μ[fun x ↦ w x • g x | m] ω‖
        ≤ μ[fun x ↦ ‖w x • g x‖ | m] ω := h2ω
      _ ≤ μ[fun x ↦ C * |w x| | m] ω := h3ω
      _ = C * μ[fun x ↦ |w x| | m] ω := h4ω
  exact hstep.trans (by nlinarith [show μ[fun x ↦ |w x| | m] ω ≤ 1 from h5ω])

/-- Generic Banach-valued helper: if `g ∈ L∞(μ)` and `w` has unit conditional variance, then
`μ[w² • g | m] ∈ L∞(μ)`. -/
private theorem memLp_top_condExp_sq_smul_aux (hw : HasUnitCondVar μ m w)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Ω → E} (hg : MemLp g ∞ μ) :
    MemLp (μ[fun ω ↦ (w ω) ^ 2 • g ω | m]) ∞ μ := by
  obtain ⟨C, _, hC⟩ := exists_ae_norm_le_of_memLp_top hg
  have hint : Integrable (fun ω ↦ (w ω) ^ 2 • g ω) μ :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hw.integrable_sq).smul hg)
  refine memLp_top_of_bound integrable_condExp.aestronglyMeasurable C ?_
  have h1 : ∀ᵐ ω ∂μ, ‖(w ω) ^ 2 • g ω‖ ≤ C * (w ω) ^ 2 :=
    hC.mono fun ω hω ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm C]
      exact mul_le_mul_of_nonneg_left hω (sq_nonneg _)
  have h2 := norm_condExp_le (μ := μ) (m := m) (fun ω ↦ (w ω) ^ 2 • g ω)
  have h3 := condExp_mono (m := m) hint.norm (hw.integrable_sq.const_mul C) h1
  have h4 : μ[fun x ↦ C * (w x) ^ 2 | m] =ᵐ[μ] fun x ↦ C * μ[fun y ↦ (w y) ^ 2 | m] x :=
    condExp_smul (μ := μ) C (fun ω ↦ (w ω) ^ 2) m
  filter_upwards [h2, h3, h4, hw.condExp_sq_ae_eq_one] with ω h2ω h3ω h4ω h5ω
  calc
    ‖μ[fun x ↦ (w x) ^ 2 • g x | m] ω‖
      ≤ μ[fun x ↦ ‖(w x) ^ 2 • g x‖ | m] ω := h2ω
    _ ≤ μ[fun x ↦ C * (w x) ^ 2 | m] ω := h3ω
    _ = C * μ[fun x ↦ (w x) ^ 2 | m] ω := h4ω
    _ = C := by rw [h5ω, Pi.one_apply, mul_one]

/-- For an `L∞(μ)` real observable `f`, the weighted conditional expectation `μ[w * f | m]` lies in
`L∞(μ)`. -/
theorem memLp_top_condExp_smul_real [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hw : HasUnitCondVar μ m w)
    {f : Ω → ℝ} (hf : MemLp f ∞ μ) :
    MemLp (μ[fun ω ↦ w ω * f ω | m]) ∞ μ := by
  simpa [smul_eq_mul] using hw.memLp_top_condExp_smul_aux hm hf

/-- For an `L∞(μ)` real observable `f`, the `w²`-weighted conditional expectation `μ[w² * f | m]`
lies in `L∞(μ)`. -/
theorem memLp_top_condExp_sq_smul_real (hw : HasUnitCondVar μ m w)
    {f : Ω → ℝ} (hf : MemLp f ∞ μ) :
    MemLp (μ[fun ω ↦ (w ω) ^ 2 * f ω | m]) ∞ μ := by
  simpa [smul_eq_mul] using hw.memLp_top_condExp_sq_smul_aux hf

/-- Scaling an `L∞(μ)` real matrix observable by `w` yields an integrable matrix-valued function. -/
theorem integrable_smul_of_memLp_top_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [IsFiniteMeasure μ] (hw : HasUnitCondVar μ m w) {T : Ω → Matrix ι κ ℝ} (hT : MemLp T ∞ μ) :
    Integrable (fun ω ↦ w ω • T ω) μ := by
  have hw1 : MemLp w 1 μ := hw.memLp.mono_exponent one_le_two
  exact memLp_one_iff_integrable.mp (hw1.smul hT)

/-- Scaling an `L∞(μ)` real matrix observable by `w²` yields an integrable matrix-valued function.
-/
theorem integrable_sq_smul_of_memLp_top_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hw : HasUnitCondVar μ m w) {T : Ω → Matrix ι κ ℝ} (hT : MemLp T ∞ μ) :
    Integrable (fun ω ↦ (w ω) ^ 2 • T ω) μ := by
  have hsq1 : MemLp (fun ω ↦ (w ω) ^ 2) 1 μ := memLp_one_iff_integrable.mpr hw.integrable_sq
  exact memLp_one_iff_integrable.mp (hsq1.smul hT)

/-- For an `L∞(μ)` real matrix observable `T`, `μ[w • T | m]` lies in `L∞(μ)`. -/
theorem memLp_top_condExp_smul_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hw : HasUnitCondVar μ m w)
    {T : Ω → Matrix ι κ ℝ} (hT : MemLp T ∞ μ) :
    MemLp (μ[fun ω ↦ w ω • T ω | m]) ∞ μ :=
  hw.memLp_top_condExp_smul_aux hm hT

/-- For an `L∞(μ)` real matrix observable `T`, `μ[w² • T | m]` lies in `L∞(μ)`. -/
theorem memLp_top_condExp_sq_smul_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hw : HasUnitCondVar μ m w) {T : Ω → Matrix ι κ ℝ} (hT : MemLp T ∞ μ) :
    MemLp (μ[fun ω ↦ (w ω) ^ 2 • T ω | m]) ∞ μ :=
  hw.memLp_top_condExp_sq_smul_aux hT

end HasUnitCondVar

end UnitCondVar

/-! ### Section 2: Coordinatewise `StronglyMeasurable`, `MemLp`, and `condExp` pull-out calculus -/

section CoordinateAndMatrixCalculus

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Coordinatewise characterization of strong measurability for finite-dimensional real vectors. -/
theorem stronglyMeasurable_pi_iff {ι : Type*} [Finite ι] {f : Ω → ι → ℝ} :
    StronglyMeasurable[m] f ↔ ∀ i, StronglyMeasurable[m] (fun ω ↦ f ω i) := by
  have := Fintype.ofFinite ι
  constructor
  · intro hf i
    exact (continuous_apply i).comp_stronglyMeasurable hf
  · intro hf
    rw [stronglyMeasurable_iff_measurable]
    exact Measurable.of_eval fun i ↦ (hf i).measurable

/-- Coordinatewise characterization of strong measurability for finite real matrices. -/
theorem stronglyMeasurable_matrix_iff {ι κ : Type*} [Finite ι] [Finite κ]
    {T : Ω → Matrix ι κ ℝ} :
    StronglyMeasurable[m] T ↔ ∀ i j, StronglyMeasurable[m] (fun ω ↦ T ω i j) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  constructor
  · intro hT i j
    have hcont : Continuous (fun A : Matrix ι κ ℝ ↦ A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hcont.comp_stronglyMeasurable hT
  · intro hT
    have : SecondCountableTopology (Matrix ι κ ℝ) :=
      inferInstanceAs (SecondCountableTopology (ι → κ → ℝ))
    have : TopologicalSpace.PseudoMetrizableSpace (Matrix ι κ ℝ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (ι → κ → ℝ))
    rw [stronglyMeasurable_iff_measurable]
    exact Measurable.of_eval_matrix T fun i j ↦ (hT i j).measurable

/-- Entrywise characterization of `Lᵖ(μ)` membership for real matrices under the Frobenius norm. -/
theorem memLp_matrix_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℝ≥0∞}
    {T : Ω → Matrix ι κ ℝ} :
    MemLp T p μ ↔ ∀ i j, MemLp (fun ω ↦ T ω i j) p μ := by
  let e : Matrix ι κ ℝ ≃L[ℝ] (ι × κ → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun A p ↦ A p.1 p.2
        invFun := fun v i j ↦ v (i, j)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  constructor
  · intro hT i j
    have hcomp : MemLp (e.toContinuousLinearMap ∘ T) p μ := e.toContinuousLinearMap.comp_memLp' hT
    exact (memLp_pi_iff.mp hcomp) (i, j)
  · intro hT
    have hcomp : MemLp (e.toContinuousLinearMap ∘ T) p μ :=
      memLp_pi_iff.mpr fun q ↦ hT q.1 q.2
    have hback : MemLp (e.symm.toContinuousLinearMap ∘ (e.toContinuousLinearMap ∘ T)) p μ :=
      e.symm.toContinuousLinearMap.comp_memLp' hcomp
    simpa [Function.comp_def] using hback

/-- Multiplying an `L∞(μ)` random matrix by an `L²(μ)` random vector yields an `L²(μ)` random
vector. -/
theorem MemLp.mulVec_of_memLp_top_memLp_two {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Ω → Matrix ι κ ℝ} {x : Ω → κ → ℝ}
    (hA : MemLp A ∞ μ) (hx : MemLp x 2 μ) :
    MemLp (fun ω ↦ A ω *ᵥ x ω) 2 μ := by
  rw [memLp_pi_iff]
  intro i
  have hA' := memLp_matrix_iff.mp hA
  have hx' := memLp_pi_iff.mp hx
  have heq : (fun ω ↦ (A ω *ᵥ x ω) i) = ∑ j : κ, fun ω ↦ A ω i j * x ω j := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact memLp_finsetSum' Finset.univ fun j _ ↦ (hA' i j).mul (hx' j)

/-- Multiplying two `L∞(μ)` random matrices yields an `L∞(μ)` random matrix. -/
theorem MemLp.matrixMul_of_memLp_top {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    {A : Ω → Matrix ι κ ℝ} {B : Ω → Matrix κ ρ ℝ}
    (hA : MemLp A ∞ μ) (hB : MemLp B ∞ μ) :
    MemLp (fun ω ↦ A ω * B ω) ∞ μ := by
  rw [memLp_matrix_iff]
  intro i k
  have hA' := memLp_matrix_iff.mp hA
  have hB' := memLp_matrix_iff.mp hB
  have heq : (fun ω ↦ (A ω * B ω) i k) = ∑ j : κ, fun ω ↦ A ω i j * B ω j k := by
    ext ω; simp [Matrix.mul_apply]
  rw [heq]
  exact memLp_finsetSum' Finset.univ fun j _ ↦ (hA' i j).mul (hB' j k)

/-- Matrix transposition preserves `Lᵖ(μ)` membership under the Frobenius norm. -/
theorem MemLp.transpose_matrix {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℝ≥0∞}
    {A : Ω → Matrix ι κ ℝ} (hA : MemLp A p μ) :
    MemLp (fun ω ↦ (A ω)ᵀ) p μ := by
  rw [memLp_matrix_iff] at hA ⊢
  intro j i
  simpa using hA i j

/-- The dot product of two `L²(μ)` random vectors is integrable. -/
theorem MemLp.integrable_dotProduct_of_memLp_two {ι : Type*} [Fintype ι]
    {x y : Ω → ι → ℝ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    Integrable (fun ω ↦ x ω ⬝ᵥ y ω) μ := by
  have hx' := memLp_pi_iff.mp hx
  have hy' := memLp_pi_iff.mp hy
  have heq : (fun ω ↦ x ω ⬝ᵥ y ω) = fun ω ↦ ∑ i : ι, x ω i * y ω i := by
    ext ω; simp [dotProduct]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hx' i).integrable_mul (hy' i)

/-- Coordinate evaluation commutes almost everywhere with conditional expectation on `ι → ℝ`. -/
private theorem condExp_pi_apply_ae {ι : Type*} [Fintype ι] {f : Ω → ι → ℝ} (hf : Integrable f μ)
    (i : ι) :
    (fun ω ↦ (μ[f | m] ω) i) =ᵐ[μ] μ[fun ω ↦ f ω i | m] :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp_condExp_comm hf

/-- Entry evaluation commutes almost everywhere with conditional expectation on `Matrix ι κ ℝ`. -/
theorem condExp_matrix_apply_ae {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : Ω → Matrix ι κ ℝ} (hT : Integrable T μ) (i : ι) (j : κ) :
    (fun ω ↦ (μ[T | m] ω) i j) =ᵐ[μ] μ[fun ω ↦ T ω i j | m] := by
  let L : Matrix ι κ ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  exact L.comp_condExp_comm hT

/-- Matrix transposition commutes almost everywhere with conditional expectation. -/
theorem condExp_transpose_ae_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : Ω → Matrix ι κ ℝ} (hT : Integrable T μ) :
    μ[fun ω ↦ (T ω)ᵀ | m] =ᵐ[μ] fun ω ↦ (μ[T | m] ω)ᵀ := by
  let L : Matrix ι κ ℝ →L[ℝ] Matrix κ ι ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  exact (L.comp_condExp_comm hT).symm

/-- Weighted conditional expectation `μ[w • Y | m]` of a finite-dimensional `L²(μ)` random vector
belongs to `L²(μ)`. -/
theorem HasUnitCondVar.memLp_two_condExp_smul_pi {ι : Type*} [Fintype ι]
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {w : Ω → ℝ} (hw : HasUnitCondVar μ m w)
    {Y : Ω → ι → ℝ} (hY : MemLp Y 2 μ) :
    MemLp (μ[fun ω ↦ w ω • Y ω | m]) 2 μ := by
  rw [memLp_pi_iff]
  intro i
  have hY_i : MemLp (fun ω ↦ Y ω i) 2 μ := (memLp_pi_iff.mp hY) i
  have hwY : Integrable (fun ω ↦ w ω • Y ω) μ := hw.integrable_smul_of_memLp_two hY
  have hcoord : (fun ω ↦ (μ[fun x ↦ w x • Y x | m] ω) i) =ᵐ[μ]
      μ[fun ω ↦ w ω * Y ω i | m] := by
    simpa [Pi.smul_apply, smul_eq_mul] using condExp_pi_apply_ae (m := m) hwY i
  exact (hw.memLp_two_condExp_mul hm hY_i).ae_eq hcoord.symm

/-- Continuous bilinear map for matrix-vector multiplication `A *ᵥ y`. -/
private noncomputable def mulVecCLM (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Matrix ι κ ℝ →L[ℝ] (κ → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun y ↦ A *ᵥ y
            map_add' := fun y₁ y₂ ↦ Matrix.mulVec_add A y₁ y₂
            map_smul' := fun c y ↦ Matrix.mulVec_smul A c y }
      map_add' := fun A₁ A₂ ↦ by
        ext y i; simp [Matrix.add_mulVec]
      map_smul' := fun c A ↦ by
        ext y i; simp [Matrix.smul_mulVec] }

/-- Continuous bilinear map for matrix multiplication `A * B`. -/
private noncomputable def matrixMulCLM (ι κ ρ : Type*) [Fintype ι] [Fintype κ] [Fintype ρ] :
    Matrix ι κ ℝ →L[ℝ] Matrix κ ρ ℝ →L[ℝ] Matrix ι ρ ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun B ↦ A * B
            map_add' := fun B₁ B₂ ↦ Matrix.mul_add A B₁ B₂
            map_smul' := fun c B ↦ Matrix.mul_smul A c B }
      map_add' := fun A₁ A₂ ↦ by
        ext B i k; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by
        ext B i k; simp [Matrix.smul_mul] }

/-- Continuous bilinear map for the dot product `u ⬝ᵥ v` on `ι → ℝ`. -/
private noncomputable def dotProductCLM (ι : Type*) [Fintype ι] :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ u ⬝ᵥ v
            map_add' := fun v₁ v₂ ↦ dotProduct_add u v₁ v₂
            map_smul' := fun c v ↦ by simp [dotProduct_smul] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [add_dotProduct]
      map_smul' := fun c u ↦ by ext v; simp [smul_dotProduct] }

/-- Left pull-out property of conditional expectation for matrix-vector multiplication. -/
theorem condExp_mulVec_of_stronglyMeasurable_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Ω → Matrix ι κ ℝ} {y : Ω → κ → ℝ}
    (hA : StronglyMeasurable[m] A)
    (hAy : Integrable (fun ω ↦ A ω *ᵥ y ω) μ) (hy : Integrable y μ) :
    μ[fun ω ↦ A ω *ᵥ y ω | m] =ᵐ[μ] fun ω ↦ A ω *ᵥ (μ[y | m] ω) :=
  condExp_bilin_of_stronglyMeasurable_left (mulVecCLM ι κ) hA hAy hy

/-- Right pull-out property of conditional expectation for matrix-vector multiplication. -/
theorem condExp_mulVec_of_stronglyMeasurable_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : Ω → Matrix ι κ ℝ} {z : Ω → κ → ℝ}
    (hz : StronglyMeasurable[m] z)
    (hTz : Integrable (fun ω ↦ T ω *ᵥ z ω) μ) (hT : Integrable T μ) :
    μ[fun ω ↦ T ω *ᵥ z ω | m] =ᵐ[μ] fun ω ↦ (μ[T | m] ω) *ᵥ z ω :=
  condExp_bilin_of_stronglyMeasurable_right (mulVecCLM ι κ) hz hTz hT

/-- Left pull-out property of conditional expectation for matrix-matrix multiplication. -/
theorem condExp_matrixMul_of_stronglyMeasurable_left {ι κ ρ : Type*}
    [Fintype ι] [Fintype κ] [Fintype ρ]
    {A : Ω → Matrix ι κ ℝ} {B : Ω → Matrix κ ρ ℝ}
    (hA : StronglyMeasurable[m] A)
    (hAB : Integrable (fun ω ↦ A ω * B ω) μ) (hB : Integrable B μ) :
    μ[fun ω ↦ A ω * B ω | m] =ᵐ[μ] fun ω ↦ A ω * (μ[B | m] ω) :=
  condExp_bilin_of_stronglyMeasurable_left (matrixMulCLM ι κ ρ) hA hAB hB

/-- Right pull-out property of conditional expectation for matrix-matrix multiplication. -/
theorem condExp_matrixMul_of_stronglyMeasurable_right {ι κ ρ : Type*}
    [Fintype ι] [Fintype κ] [Fintype ρ]
    {A : Ω → Matrix ι κ ℝ} {B : Ω → Matrix κ ρ ℝ}
    (hB : StronglyMeasurable[m] B)
    (hAB : Integrable (fun ω ↦ A ω * B ω) μ) (hA : Integrable A μ) :
    μ[fun ω ↦ A ω * B ω | m] =ᵐ[μ] fun ω ↦ (μ[A | m] ω) * B ω :=
  condExp_bilin_of_stronglyMeasurable_right (matrixMulCLM ι κ ρ) hB hAB hA

/-- For an `m`-strongly measurable `L²(μ)` vector `z` and any `L²(μ)` vector `y`, the expected dot
product `∫ z ⬝ᵥ y` equals `∫ z ⬝ᵥ μ[y | m]`. -/
theorem integral_dotProduct_condExp_eq {ι : Type*} [Fintype ι]
    [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {z y : Ω → ι → ℝ} (hz : StronglyMeasurable[m] z) (hz2 : MemLp z 2 μ) (hy2 : MemLp y 2 μ) :
    ∫ ω, z ω ⬝ᵥ y ω ∂μ = ∫ ω, z ω ⬝ᵥ (μ[y | m] ω) ∂μ := by
  have hy_int : Integrable y μ := memLp_one_iff_integrable.mp (hy2.mono_exponent one_le_two)
  have hzy_int : Integrable (fun ω ↦ z ω ⬝ᵥ y ω) μ := hz2.integrable_dotProduct_of_memLp_two hy2
  have hpull : μ[fun ω ↦ z ω ⬝ᵥ y ω | m] =ᵐ[μ] fun ω ↦ z ω ⬝ᵥ (μ[y | m] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (dotProductCLM ι) hz hzy_int hy_int
  calc
    ∫ ω, z ω ⬝ᵥ y ω ∂μ
      = ∫ ω, μ[fun x ↦ z x ⬝ᵥ y x | m] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, z ω ⬝ᵥ (μ[y | m] ω) ∂μ := integral_congr_ae hpull

/-- For a unit-conditional-variance noise `w`, an `m`-strongly measurable `L²(μ)` vector `z`, and
any `L²(μ)` vector `y`, `∫ z ⬝ᵥ (w • y) = ∫ z ⬝ᵥ μ[w • y | m]`. -/
theorem HasUnitCondVar.integral_dotProduct_smul_eq {ι : Type*} [Fintype ι]
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {w : Ω → ℝ} (hw : HasUnitCondVar μ m w)
    {z y : Ω → ι → ℝ} (hz : StronglyMeasurable[m] z) (hz2 : MemLp z 2 μ) (hy2 : MemLp y 2 μ) :
    ∫ ω, z ω ⬝ᵥ (w ω • y ω) ∂μ = ∫ ω, z ω ⬝ᵥ (μ[fun x ↦ w x • y x | m] ω) ∂μ := by
  have hwz2 : MemLp (fun ω ↦ w ω • z ω) 2 μ := hw.memLp_two_smul hm hz hz2
  have hwy_int : Integrable (fun ω ↦ w ω • y ω) μ := hw.integrable_smul_of_memLp_two hy2
  have hprod_int : Integrable (fun ω ↦ z ω ⬝ᵥ (w ω • y ω)) μ := by
    have heq : (fun ω ↦ z ω ⬝ᵥ (w ω • y ω)) = fun ω ↦ (w ω • z ω) ⬝ᵥ y ω := by
      ext ω; simp [dotProduct_smul, smul_dotProduct]
    rw [heq]
    exact hwz2.integrable_dotProduct_of_memLp_two hy2
  have hpull : μ[fun ω ↦ z ω ⬝ᵥ (w ω • y ω) | m] =ᵐ[μ]
      fun ω ↦ z ω ⬝ᵥ (μ[fun x ↦ w x • y x | m] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (dotProductCLM ι) hz hprod_int hwy_int
  calc
    ∫ ω, z ω ⬝ᵥ (w ω • y ω) ∂μ
      = ∫ ω, μ[fun x ↦ z x ⬝ᵥ (w x • y x) | m] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, z ω ⬝ᵥ (μ[fun x ↦ w x • y x | m] ω) ∂μ := integral_congr_ae hpull

/-- Pull-out identity for `μ[T *ᵥ (w • z) | m]` with `T ∈ L∞`, `z` `m`-strongly measurable in `L²`,
and unit-conditional-variance noise `w`. -/
theorem HasUnitCondVar.condExp_mulVec_smul_ae_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {w : Ω → ℝ} (hw : HasUnitCondVar μ m w)
    {T : Ω → Matrix ι κ ℝ} {z : Ω → κ → ℝ}
    (hT : MemLp T ∞ μ) (hz : StronglyMeasurable[m] z) (hz2 : MemLp z 2 μ) :
    μ[fun ω ↦ T ω *ᵥ (w ω • z ω) | m] =ᵐ[μ] fun ω ↦ (μ[fun x ↦ w x • T x | m] ω) *ᵥ z ω := by
  have hwz2 : MemLp (fun ω ↦ w ω • z ω) 2 μ := hw.memLp_two_smul hm hz hz2
  have hTwz_int : Integrable (fun ω ↦ (w ω • T ω) *ᵥ z ω) μ := by
    have heq : (fun ω ↦ (w ω • T ω) *ᵥ z ω) = fun ω ↦ T ω *ᵥ (w ω • z ω) := by
      ext ω; simp [Matrix.smul_mulVec, Matrix.mulVec_smul]
    rw [heq]
    exact memLp_one_iff_integrable.mp ((hT.mulVec_of_memLp_top_memLp_two hwz2).mono_exponent
      one_le_two)
  have hwT_int : Integrable (fun ω ↦ w ω • T ω) μ := hw.integrable_smul_of_memLp_top_matrix hT
  have heq : (fun ω ↦ T ω *ᵥ (w ω • z ω)) = fun ω ↦ (w ω • T ω) *ᵥ z ω := by
    ext ω; simp [Matrix.smul_mulVec, Matrix.mulVec_smul]
  rw [heq]
  exact condExp_mulVec_of_stronglyMeasurable_right hz hTwz_int hwT_int

/-- Pull-out identity for `μ[T *ᵥ (w² • z) | m]` with `T ∈ L∞`, `z` `m`-strongly measurable in
`L²`, and unit-conditional-variance noise `w`. -/
theorem HasUnitCondVar.condExp_mulVec_sq_smul_ae_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {w : Ω → ℝ} (hw : HasUnitCondVar μ m w)
    {T : Ω → Matrix ι κ ℝ} {z : Ω → κ → ℝ}
    (hT : MemLp T ∞ μ) (hz : StronglyMeasurable[m] z) (hz2 : MemLp z 2 μ) :
    μ[fun ω ↦ T ω *ᵥ ((w ω) ^ 2 • z ω) | m] =ᵐ[μ]
      fun ω ↦ (μ[fun x ↦ (w x) ^ 2 • T x | m] ω) *ᵥ z ω := by
  have hz1 : Integrable z μ := memLp_one_iff_integrable.mp (hz2.mono_exponent one_le_two)
  have hw2z_int : Integrable (fun ω ↦ (w ω) ^ 2 • z ω) μ := hw.integrable_sq_smul hm hz hz1
  have hTw2z_int : Integrable (fun ω ↦ ((w ω) ^ 2 • T ω) *ᵥ z ω) μ := by
    have heq : (fun ω ↦ ((w ω) ^ 2 • T ω) *ᵥ z ω) = fun ω ↦ T ω *ᵥ ((w ω) ^ 2 • z ω) := by
      ext ω; simp [Matrix.smul_mulVec, Matrix.mulVec_smul]
    rw [heq]
    obtain ⟨C, _, hC⟩ := exists_ae_norm_le_of_memLp_top hT
    exact (mulVecCLM ι κ).integrable_of_bilin_of_bdd_left C hT.aestronglyMeasurable hC hw2z_int
  have hw2T_int : Integrable (fun ω ↦ (w ω) ^ 2 • T ω) μ :=
    hw.integrable_sq_smul_of_memLp_top_matrix hT
  have heq : (fun ω ↦ T ω *ᵥ ((w ω) ^ 2 • z ω)) = fun ω ↦ ((w ω) ^ 2 • T ω) *ᵥ z ω := by
    ext ω; simp [Matrix.smul_mulVec, Matrix.mulVec_smul]
  rw [heq]
  exact condExp_mulVec_of_stronglyMeasurable_right hz hTw2z_int hw2T_int

end CoordinateAndMatrixCalculus

end MeasureTheory

/-! ### Section 3: Schur-complement quadratic-form nonnegativity -/

namespace Matrix

section SchurQuadForm

/-- A real matrix `R` satisfying `R - δ • 1 ⪰ 0` for some `δ > 0` is positive definite. -/
theorem posDef_of_sub_smul_one_posSemidef {m : Type*} [DecidableEq m] {R : Matrix m m ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hR : (R - δ • (1 : Matrix m m ℝ)).PosSemidef) : R.PosDef := by
  have h1 : (δ • (1 : Matrix m m ℝ)).PosDef := Matrix.PosDef.one.smul hδ
  have hsum : ((R - δ • (1 : Matrix m m ℝ)) + δ • (1 : Matrix m m ℝ)).PosDef :=
    Matrix.PosDef.posSemidef_add hR h1
  simpa [sub_add_cancel] using hsum

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Completion-of-squares identity expressing the joint quadratic form
`xᵀ Q x + 2 (Lᵀ u)ᵀ x + uᵀ R u` in terms of the Schur complement `Q - Lᵀ R⁻¹ L` whenever `R` is
positive definite. -/
theorem quadForm_eq_schur_add_sq [DecidableEq m] {R : Matrix m m ℝ} (hR : R.PosDef)
    (Q : Matrix n n ℝ) (L : Matrix m n ℝ) (x : n → ℝ) (u : m → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + 2 * ((Lᵀ *ᵥ u) ⬝ᵥ x) + u ⬝ᵥ (R *ᵥ u) =
      x ⬝ᵥ ((Q - Lᵀ * R⁻¹ * L) *ᵥ x) +
        (u + R⁻¹ *ᵥ (L *ᵥ x)) ⬝ᵥ (R *ᵥ (u + R⁻¹ *ᵥ (L *ᵥ x))) := by
  have hRunit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hR_symm : Rᵀ = R := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hmul : R *ᵥ (R⁻¹ *ᵥ (L *ᵥ x)) = L *ᵥ x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hRunit, Matrix.one_mulVec]
  have hcross1 : (R⁻¹ *ᵥ (L *ᵥ x)) ⬝ᵥ (R *ᵥ u) = (Lᵀ *ᵥ u) ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_symm, hmul, dotProduct_comm,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hcross2 : u ⬝ᵥ (R *ᵥ (R⁻¹ *ᵥ (L *ᵥ x))) = (Lᵀ *ᵥ u) ⬝ᵥ x := by
    rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hschur : (R⁻¹ *ᵥ (L *ᵥ x)) ⬝ᵥ (R *ᵥ (R⁻¹ *ᵥ (L *ᵥ x))) =
      x ⬝ᵥ ((Lᵀ * R⁻¹ * L) *ᵥ x) := by
    rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, hcross1, hcross2, hschur]
  ring

/-- Joint quadratic-form nonnegativity from a uniform lower bound `R - δ • 1 ⪰ 0` (`δ > 0`) and
positive semidefiniteness of the Schur complement `Q - Lᵀ R⁻¹ L ⪰ 0`. -/
theorem quadForm_nonneg_of_schur [DecidableEq m] {R : Matrix m m ℝ} {Q : Matrix n n ℝ}
    {L : Matrix m n ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hR : (R - δ • (1 : Matrix m m ℝ)).PosSemidef)
    (hS : (Q - Lᵀ * R⁻¹ * L).PosSemidef) (x : n → ℝ) (u : m → ℝ) :
    0 ≤ x ⬝ᵥ (Q *ᵥ x) + 2 * ((Lᵀ *ᵥ u) ⬝ᵥ x) + u ⬝ᵥ (R *ᵥ u) := by
  have hRpd : R.PosDef := posDef_of_sub_smul_one_posSemidef hδ hR
  rw [quadForm_eq_schur_add_sq hRpd Q L x u]
  exact add_nonneg (by simpa using hS.dotProduct_mulVec_nonneg x)
    (by simpa using hRpd.posSemidef.dotProduct_mulVec_nonneg (u + R⁻¹ *ᵥ (L *ᵥ x)))

end SchurQuadForm

end Matrix

/-! ### Section 4: Concrete positive and negative witnesses -/

namespace MeasureTheory

/-- Positive witness: `ProbabilityTheory.rademacherBool` satisfies `HasUnitCondVar` on the
fair-coin probability space `Bool` with respect to the trivial σ-algebra `⊥`. -/
theorem hasUnitCondVar_rademacherBool :
    HasUnitCondVar ProbabilityTheory.fairBoolMeasure ⊥ ProbabilityTheory.rademacherBool := by
  have : IsProbabilityMeasure ProbabilityTheory.fairBoolMeasure :=
    ProbabilityTheory.instIsProbabilityMeasureFairBoolMeasure
  refine hasUnitCondVar_iff.mpr ⟨ProbabilityTheory.memLp_rademacherBool, ?_⟩
  have hsq : (fun b : Bool ↦ (ProbabilityTheory.rademacherBool b) ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext b
    cases b <;>
      simp [ProbabilityTheory.rademacherBool_true, ProbabilityTheory.rademacherBool_false]
  rw [hsq, condExp_const bot_le (1 : ℝ)]
  rfl

/-- The Rademacher random variable on the fair-coin probability space has zero conditional mean
with respect to `⊥`. -/
theorem condExp_rademacherBool_bot :
    ProbabilityTheory.fairBoolMeasure[ProbabilityTheory.rademacherBool | ⊥] = 0 := by
  have : IsProbabilityMeasure ProbabilityTheory.fairBoolMeasure :=
    ProbabilityTheory.instIsProbabilityMeasureFairBoolMeasure
  rw [condExp_bot]
  ext b
  simp only [Pi.zero_apply, ProbabilityTheory.integral_rademacherBool]

/-- Negative witness: the constant zero function does not satisfy `HasUnitCondVar` on the
fair-coin probability space `Bool`. -/
theorem not_hasUnitCondVar_zero_bool :
    ¬ HasUnitCondVar ProbabilityTheory.fairBoolMeasure ⊥ (0 : Bool → ℝ) := by
  have : IsProbabilityMeasure ProbabilityTheory.fairBoolMeasure :=
    ProbabilityTheory.instIsProbabilityMeasureFairBoolMeasure
  intro h
  have hce : ProbabilityTheory.fairBoolMeasure[fun b : Bool ↦ ((0 : Bool → ℝ) b) ^ 2 | ⊥] =ᵐ[
      ProbabilityTheory.fairBoolMeasure] 1 :=
    h.condExp_sq_ae_eq_one
  have hzero : (fun b : Bool ↦ ((0 : Bool → ℝ) b) ^ 2) = 0 := by ext b; simp
  rw [hzero, condExp_zero] at hce
  have hnull : ProbabilityTheory.fairBoolMeasure {b : Bool | (0 : ℝ) ≠ (1 : ℝ)} = 0 := by
    simpa [EventuallyEq, ae_iff] using hce
  have huniv : ({b : Bool | (0 : ℝ) ≠ (1 : ℝ)} : Set Bool) = Set.univ := by
    ext b; simp
  rw [huniv, measure_univ] at hnull
  exact one_ne_zero hnull

end MeasureTheory

namespace Matrix

/-- Sharpness witness for Schur-complement nonnegativity: for `Q = 0`, `L = 1`, `R = 1` on
`Fin 1`, the Schur complement `Q - Lᵀ R⁻¹ L = -1` fails to be positive semidefinite. -/
theorem not_posSemidef_schur_fin_one_witness :
    ¬ ((0 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
  intro h
  have hnonneg : (0 : ℝ) ≤ (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
      (((0 : Matrix (Fin 1) (Fin 1) ℝ) -
          (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
            (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ))) := by
    simpa using h.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
  simp [dotProduct, Matrix.mulVec] at hnonneg
  linarith

/-- Sharpness witness for `Matrix.quadForm_nonneg_of_schur`: at `Q = 0`, `L = 1`, `R = 1` on
`Fin 1` with `x = 1` and `u = -1`, the joint quadratic form equals `-1 < 0`. -/
theorem quadForm_neg_fin_one_witness :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
    let L : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : Fin 1 → ℝ := fun _ ↦ 1
    let u : Fin 1 → ℝ := fun _ ↦ -1
    x ⬝ᵥ (Q *ᵥ x) + 2 * ((Lᵀ *ᵥ u) ⬝ᵥ x) + u ⬝ᵥ (R *ᵥ u) = -1 := by
  simp [dotProduct, Matrix.mulVec]
  norm_num

end Matrix
