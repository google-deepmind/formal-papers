module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.EReal.Operations

/-!
# Multivariate Linear Cumulant-Generating Functions, Convexity, and Fenchel-Legendre Bounds

This module develops multivariate linear cumulant-generating functions
$\Lambda_{X,\mu}(m) = \log \int_\Omega \exp\bigl(\sum_{i \in \iota} m_i X_i(\omega)\bigr)\,
d\mu(\omega)$
for finite families of real-valued random variables $X : \iota \to \Omega \to \mathbb{R}$, together
with general convexity-limit, two-root strict-convexity, and Fenchel-Legendre duality tools used in
asymptotic cumulant and large-deviation analysis.

## Main declarations

- `ProbabilityTheory.linearCgf`, `ProbabilityTheory.linearCgf_def`,
  `ProbabilityTheory.linearCgf_apply`, `ProbabilityTheory.linearCgf_zero`,
  `ProbabilityTheory.linearCgf_zero_measure`, `ProbabilityTheory.linearCgf_congr_ae`,
  `ProbabilityTheory.linearCgf_smul`, `ProbabilityTheory.linearCgf_const`,
  `ProbabilityTheory.linearCgf_add_const`, `ProbabilityTheory.exp_linearCgf`:
  definition and algebraic, measure-zero, almost-everywhere, scaling, and translation identities
  for the multivariate linear cumulant-generating function.
- `ProbabilityTheory.convexOn_linearCgf`:
  global convexity of $m \mapsto \Lambda_{X,\mu}(m)$ on $\mathbb{R}^\iota$ via Young's
  inequality and integration when $\exp\bigl(\sum_i m_i X_i\bigr) \in L^1(\mu)$ for all
  $m \in \mathbb{R}^\iota$.
- `ProbabilityTheory.le_linearCgf_of_integrable`,
  `ProbabilityTheory.nonneg_linearCgf_of_integral_eq_zero`:
  Jensen lower bound $\sum_i m_i \mathbb{E}_\mu[X_i] \le \Lambda_{X,\mu}(m)$ and nonnegativity
  $\Lambda_{X,\mu}(m) \ge 0$ for centered families.
- `ConvexOn.of_tendsto`, `ConcaveOn.of_tendsto`:
  preservation of convexity and concavity under pointwise convergence along any nontrivial filter.
- `StrictConvexOn.pos_of_two_roots`, `StrictConvexOn.neg_on_Ioo_of_zero_of_neg_root`,
  `StrictConvexOn.pos_of_lt_neg_root`, `StrictConvexOn.pos_of_pos_of_neg_root`,
  `StrictConvexOn.pos_of_zero_of_neg_root`:
  sign transitions of a strictly convex scalar function across two roots $r_1 < r_2$ and, in
  particular, across $-d < 0$.
- `ProbabilityTheory.fenchelConjugate_linear_eq_sSup`,
  `ProbabilityTheory.toReal_fenchelConjugate_linear_eq_sSup`,
  `ProbabilityTheory.bddAbove_linear_sub_of_coercive`,
  `ProbabilityTheory.sSup_linear_sub_nonneg_of_zero_min`,
  `ProbabilityTheory.sSup_linear_sub_nonneg_of_zero`:
  identification of `TauCeti.fenchelConjugate` for the Euclidean dot-product pairing on
  $\mathbb{R}^\iota$ with the real-valued Fenchel-Legendre supremum, coercivity boundedness, and
  lower bounds at zero minima.

## References

* A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K. P. Zybin, *Material surfaces in stochastic flows:
  integrals of motion and intermittency*, arXiv:2212.10253 (2022) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory

/-! ### Multivariate linear cumulant-generating function -/

section LinearCgf

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- The multivariate linear cumulant-generating function of a finite family of real-valued random
variables `X : ι → Ω → ℝ` with respect to a measure `μ`, sending `m : ι → ℝ` to
`ProbabilityTheory.cgf (fun ω ↦ ∑ i, m i * X i ω) μ 1`. -/
@[expose]
noncomputable def linearCgf (X : ι → Ω → ℝ) (μ : Measure Ω) (m : ι → ℝ) : ℝ :=
  cgf (fun ω ↦ ∑ i, m i * X i ω) μ 1

/-- Unapplied definitional equation for `ProbabilityTheory.linearCgf`. -/
theorem linearCgf_def (X : ι → Ω → ℝ) (μ : Measure Ω) :
    linearCgf X μ = fun m ↦ cgf (fun ω ↦ ∑ i, m i * X i ω) μ 1 :=
  rfl

/-- Applied definitional equation for `ProbabilityTheory.linearCgf`. -/
theorem linearCgf_apply (X : ι → Ω → ℝ) (μ : Measure Ω) (m : ι → ℝ) :
    linearCgf X μ m = cgf (fun ω ↦ ∑ i, m i * X i ω) μ 1 :=
  rfl

/-- At `m = 0`, the multivariate linear cumulant-generating function vanishes for any zero or
probability measure. -/
@[simp]
theorem linearCgf_zero (X : ι → Ω → ℝ) (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] :
    linearCgf X μ 0 = 0 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _ <;> simp [linearCgf]

/-- For the zero measure, the multivariate linear cumulant-generating function vanishes
identically. -/
@[simp]
theorem linearCgf_zero_measure (X : ι → Ω → ℝ) :
    linearCgf X (0 : Measure Ω) = 0 := by
  ext m
  simp [linearCgf]

/-- Componentwise `μ`-almost-everywhere equal families have the same multivariate linear
cumulant-generating function. -/
theorem linearCgf_congr_ae {X Y : ι → Ω → ℝ} {μ : Measure Ω} (h : ∀ i, X i =ᵐ[μ] Y i) :
    linearCgf X μ = linearCgf Y μ := by
  ext m
  simp only [linearCgf_apply, cgf]
  congr 1
  refine mgf_congr ?_
  have hall : ∀ᵐ ω ∂μ, ∀ i, X i ω = Y i ω := ae_all_iff.mpr h
  filter_upwards [hall] with ω hω
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i]

/-- Scalar multiplication in the parameter `m` corresponds to evaluating the univariate `cgf` of
`∑ i, m i * X i` at the scalar factor. -/
theorem linearCgf_smul (X : ι → Ω → ℝ) (μ : Measure Ω) (c : ℝ) (m : ι → ℝ) :
    linearCgf X μ (c • m) = cgf (fun ω ↦ ∑ i, m i * X i ω) μ c := by
  simp only [linearCgf_apply, cgf, mgf, Pi.smul_apply, smul_eq_mul]
  congr 3 with ω
  simp only [one_mul, Finset.mul_sum, mul_assoc]

/-- The multivariate linear cumulant-generating function of a constant vector `c : ι → ℝ` under a
probability measure is `∑ i, m i * c i`. -/
theorem linearCgf_const (c : ι → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ι → ℝ) :
    linearCgf (fun i _ ↦ c i) μ m = ∑ i, m i * c i := by
  simp [linearCgf_apply]

/-- Adding a deterministic drift `c : ι → ℝ` shifts `linearCgf` by `∑ i, m i * c i` whenever
`exp (∑ i, m i * X i)` is `μ`-integrable. -/
theorem linearCgf_add_const (X : ι → Ω → ℝ) (c : ι → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ι → ℝ} (hint : Integrable (fun ω ↦ Real.exp (∑ i, m i * X i ω)) μ) :
    linearCgf (fun i ω ↦ X i ω + c i) μ m = linearCgf X μ m + ∑ i, m i * c i := by
  have hint' : Integrable (fun ω ↦ Real.exp (1 * ∑ i, m i * X i ω)) μ := by
    simpa only [one_mul] using hint
  simp only [linearCgf_apply, cgf]
  have hsum : (fun ω ↦ ∑ i, m i * (X i ω + c i)) =
      fun ω ↦ (∑ i, m i * X i ω) + ∑ i, m i * c i := by
    ext ω
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsum, mgf_add_const, one_mul, Real.log_mul (mgf_pos hint').ne' (Real.exp_pos _).ne',
    Real.log_exp]

/-- Exponentiating `linearCgf` recovers the moment-generating function at `1` whenever the
exponential is integrable and the measure is nonzero. -/
theorem exp_linearCgf {X : ι → Ω → ℝ} {μ : Measure Ω} [NeZero μ] {m : ι → ℝ}
    (hX : Integrable (fun ω ↦ Real.exp (∑ i, m i * X i ω)) μ) :
    Real.exp (linearCgf X μ m) = mgf (fun ω ↦ ∑ i, m i * X i ω) μ 1 := by
  apply exp_cgf
  simpa only [one_mul] using hX

/-! ### Convexity and Jensen lower bounds -/

/-- On a probability space, if `exp (∑ i, m i * X i ω)` is `μ`-integrable for every `m : ι → ℝ`,
then `linearCgf X μ` is convex on `Set.univ`. -/
theorem convexOn_linearCgf {X : ι → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : ∀ m : ι → ℝ, Integrable (fun ω ↦ Real.exp (∑ i, m i * X i ω)) μ) :
    ConvexOn ℝ Set.univ (linearCgf X μ) := by
  refine ⟨convex_univ, fun m₁ _ m₂ _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have ha_lt : a < 1 := by linarith
  have hb_lt : b < 1 := by linarith
  set p : ℝ := a⁻¹
  set q : ℝ := b⁻¹
  have hp_gt : 1 < p := one_lt_inv₀ ha_pos |>.mpr ha_lt
  have hq_gt : 1 < q := one_lt_inv₀ hb_pos |>.mpr hb_lt
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp_gt, ?_⟩
    simp [p, q, hab]
  have hX1 : Integrable (fun ω ↦ Real.exp (1 * ∑ i, m₁ i * X i ω)) μ := by
    simpa only [one_mul] using hX m₁
  have hX2 : Integrable (fun ω ↦ Real.exp (1 * ∑ i, m₂ i * X i ω)) μ := by
    simpa only [one_mul] using hX m₂
  have hX12 : Integrable (fun ω ↦ Real.exp (1 * ∑ i, (a • m₁ + b • m₂) i * X i ω)) μ := by
    simpa only [one_mul] using hX (a • m₁ + b • m₂)
  set M₁ : ℝ := mgf (fun ω ↦ ∑ i, m₁ i * X i ω) μ 1
  set M₂ : ℝ := mgf (fun ω ↦ ∑ i, m₂ i * X i ω) μ 1
  set M₁₂ : ℝ := mgf (fun ω ↦ ∑ i, (a • m₁ + b • m₂) i * X i ω) μ 1
  have hM₁_pos : 0 < M₁ := mgf_pos hX1
  have hM₂_pos : 0 < M₂ := mgf_pos hX2
  have hM₁₂_pos : 0 < M₁₂ := mgf_pos hX12
  have hpt : ∀ ω, Real.exp (1 * ∑ i, (a • m₁ + b • m₂) i * X i ω) ≤
      (M₁ ^ a * M₂ ^ b) *
        (a * (Real.exp (1 * ∑ i, m₁ i * X i ω) / M₁) +
          b * (Real.exp (1 * ∑ i, m₂ i * X i ω) / M₂)) := by
    intro ω
    set u : ℝ := (Real.exp (1 * ∑ i, m₁ i * X i ω) / M₁) ^ a
    set v : ℝ := (Real.exp (1 * ∑ i, m₂ i * X i ω) / M₂) ^ b
    have hu_nn : 0 ≤ u := Real.rpow_nonneg (div_nonneg (Real.exp_pos _).le hM₁_pos.le) _
    have hv_nn : 0 ≤ v := Real.rpow_nonneg (div_nonneg (Real.exp_pos _).le hM₂_pos.le) _
    have hyoung : u * v ≤ u ^ p / p + v ^ q / q :=
      Real.young_inequality_of_nonneg hu_nn hv_nn hpq
    have hup : u ^ p / p = a * (Real.exp (1 * ∑ i, m₁ i * X i ω) / M₁) := by
      rw [← Real.rpow_mul (div_nonneg (Real.exp_pos _).le hM₁_pos.le)]
      simp [p, mul_inv_cancel₀ ha_pos.ne', div_inv_eq_mul, mul_comm]
    have hvq : v ^ q / q = b * (Real.exp (1 * ∑ i, m₂ i * X i ω) / M₂) := by
      rw [← Real.rpow_mul (div_nonneg (Real.exp_pos _).le hM₂_pos.le)]
      simp [q, mul_inv_cancel₀ hb_pos.ne', div_inv_eq_mul, mul_comm]
    have huv : (M₁ ^ a * M₂ ^ b) * (u * v) =
        Real.exp (1 * ∑ i, (a • m₁ + b • m₂) i * X i ω) := by
      simp only [u, v, Real.div_rpow (Real.exp_pos _).le hM₁_pos.le,
        Real.div_rpow (Real.exp_pos _).le hM₂_pos.le]
      have hM₁_rpow : (M₁ ^ a) ≠ 0 := (Real.rpow_pos_of_pos hM₁_pos a).ne'
      have hM₂_rpow : (M₂ ^ b) ≠ 0 := (Real.rpow_pos_of_pos hM₂_pos b).ne'
      calc
        (M₁ ^ a * M₂ ^ b) *
            ((Real.exp (1 * ∑ i, m₁ i * X i ω) ^ a / M₁ ^ a) *
              (Real.exp (1 * ∑ i, m₂ i * X i ω) ^ b / M₂ ^ b))
            = Real.exp (1 * ∑ i, m₁ i * X i ω) ^ a * Real.exp (1 * ∑ i, m₂ i * X i ω) ^ b := by
          field_simp [hM₁_rpow, hM₂_rpow]
        _ = Real.exp ((1 * ∑ i, m₁ i * X i ω) * a + (1 * ∑ i, m₂ i * X i ω) * b) := by
          rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
        _ = Real.exp (1 * ∑ i, (a • m₁ + b • m₂) i * X i ω) := by
          congr 1
          simp only [one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, Finset.sum_mul]
          congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc
      Real.exp (1 * ∑ i, (a • m₁ + b • m₂) i * X i ω)
          = (M₁ ^ a * M₂ ^ b) * (u * v) := huv.symm
      _ ≤ (M₁ ^ a * M₂ ^ b) * (u ^ p / p + v ^ q / q) :=
        mul_le_mul_of_nonneg_left hyoung (by positivity)
      _ = (M₁ ^ a * M₂ ^ b) *
            (a * (Real.exp (1 * ∑ i, m₁ i * X i ω) / M₁) +
              b * (Real.exp (1 * ∑ i, m₂ i * X i ω) / M₂)) := by
        rw [hup, hvq]
  have hrhs_int : Integrable (fun ω ↦ (M₁ ^ a * M₂ ^ b) *
      (a * (Real.exp (1 * ∑ i, m₁ i * X i ω) / M₁) +
        b * (Real.exp (1 * ∑ i, m₂ i * X i ω) / M₂))) μ :=
    ((hX1.div_const M₁).const_mul a |>.add ((hX2.div_const M₂).const_mul b)).const_mul _
  have hint_le : M₁₂ ≤ M₁ ^ a * M₂ ^ b := by
    calc
      M₁₂ = ∫ ω, Real.exp (1 * ∑ i, (a • m₁ + b • m₂) i * X i ω) ∂μ := rfl
      _ ≤ ∫ ω, (M₁ ^ a * M₂ ^ b) *
            (a * (Real.exp (1 * ∑ i, m₁ i * X i ω) / M₁) +
              b * (Real.exp (1 * ∑ i, m₂ i * X i ω) / M₂)) ∂μ :=
        integral_mono hX12 hrhs_int hpt
      _ = (M₁ ^ a * M₂ ^ b) * (a * (M₁ / M₁) + b * (M₂ / M₂)) := by
        rw [integral_const_mul, integral_add ((hX1.div_const M₁).const_mul a)
          ((hX2.div_const M₂).const_mul b), integral_const_mul, integral_const_mul,
          integral_div, integral_div]
        rfl
      _ = M₁ ^ a * M₂ ^ b * (a + b) := by
        rw [div_self hM₁_pos.ne', div_self hM₂_pos.ne']
        ring
      _ = M₁ ^ a * M₂ ^ b := by rw [hab, mul_one]
  calc
    linearCgf X μ (a • m₁ + b • m₂) = Real.log M₁₂ := rfl
    _ ≤ Real.log (M₁ ^ a * M₂ ^ b) := Real.log_le_log hM₁₂_pos hint_le
    _ = a * linearCgf X μ m₁ + b * linearCgf X μ m₂ := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hM₁_pos a).ne' (Real.rpow_pos_of_pos hM₂_pos b).ne',
        Real.log_rpow hM₁_pos, Real.log_rpow hM₂_pos]
      rfl

/-- Jensen's lower bound for the multivariate linear cumulant-generating function: on a
probability space, if each `X i` and `exp (∑ i, m i * X i)` are `μ`-integrable, then
`∑ i, m i * ∫ ω, X i ω ∂μ ≤ linearCgf X μ m`. -/
theorem le_linearCgf_of_integrable {X : ι → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX_int : ∀ i, Integrable (X i) μ) {m : ι → ℝ}
    (hexp : Integrable (fun ω ↦ Real.exp (∑ i, m i * X i ω)) μ) :
    ∑ i, m i * ∫ ω, X i ω ∂μ ≤ linearCgf X μ m := by
  classical
  have hsum_int : ∀ s : Finset ι, Integrable (fun ω ↦ ∑ i ∈ s, m i * X i ω) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((hX_int i).const_mul (m i)).add ih
  have hsum_mean : ∀ s : Finset ι,
      ∫ ω, ∑ i ∈ s, m i * X i ω ∂μ = ∑ i ∈ s, m i * ∫ ω, X i ω ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add ((hX_int i).const_mul (m i)) (hsum_int s), integral_const_mul, ih]
  set f : Ω → ℝ := fun ω ↦ ∑ i, m i * X i ω
  have hf_int : Integrable f μ := hsum_int Finset.univ
  have hjensen : Real.exp (∫ ω, f ω ∂μ) ≤ ∫ ω, Real.exp (f ω) ∂μ :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hf_int hexp
  rw [hsum_mean Finset.univ] at hjensen
  have hmgf : ∫ ω, Real.exp (f ω) ∂μ = mgf (fun ω ↦ ∑ i, m i * X i ω) μ 1 := by
    simp [mgf, f]
  rw [hmgf] at hjensen
  calc
    ∑ i, m i * ∫ ω, X i ω ∂μ = Real.log (Real.exp (∑ i, m i * ∫ ω, X i ω ∂μ)) :=
      (Real.log_exp _).symm
    _ ≤ Real.log (mgf (fun ω ↦ ∑ i, m i * X i ω) μ 1) :=
      Real.log_le_log (Real.exp_pos _) hjensen
    _ = linearCgf X μ m := rfl

/-- On a probability space, if each component `X i` is `μ`-integrable with mean zero and
`exp (∑ i, m i * X i ω)` is `μ`-integrable, then `0 ≤ linearCgf X μ m`. -/
theorem nonneg_linearCgf_of_integral_eq_zero {X : ι → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX_int : ∀ i, Integrable (X i) μ)
    (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0) {m : ι → ℝ}
    (hexp : Integrable (fun ω ↦ Real.exp (∑ i, m i * X i ω)) μ) :
    0 ≤ linearCgf X μ m := by
  have h := le_linearCgf_of_integrable hX_int hexp
  simpa [hX_mean] using h

end LinearCgf

end ProbabilityTheory

/-! ### Pointwise limits of convex and concave functions -/

section TendstoConvex

/-- A pointwise limit of convex real-valued functions along a nontrivial filter is convex. -/
theorem ConvexOn.of_tendsto {α E : Type*} [AddCommMonoid E] [Module ℝ E]
    {l : Filter α} [l.NeBot] {s : Set E} {w_n : α → E → ℝ} {w : E → ℝ}
    (hconv : ∀ n, ConvexOn ℝ s (w_n n))
    (htend : ∀ x ∈ s, Tendsto (fun n ↦ w_n n x) l (nhds (w x))) :
    ConvexOn ℝ s w := by
  obtain ⟨n₀, _⟩ := Filter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ l)
  have hs : Convex ℝ s := (hconv n₀).1
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ s := hs hx hy ha hb hab
  have hlim₁ : Tendsto (fun n ↦ w_n n (a • x + b • y)) l (nhds (w (a • x + b • y))) :=
    htend _ hxy
  have hlim₂ : Tendsto (fun n ↦ a * w_n n x + b * w_n n y) l (nhds (a * w x + b * w y)) :=
    ((htend x hx).const_mul a).add ((htend y hy).const_mul b)
  exact le_of_tendsto_of_tendsto hlim₁ hlim₂
    (Filter.Eventually.of_forall fun n ↦ (hconv n).2 hx hy ha hb hab)

/-- A pointwise limit of concave real-valued functions along a nontrivial filter is concave. -/
theorem ConcaveOn.of_tendsto {α E : Type*} [AddCommMonoid E] [Module ℝ E]
    {l : Filter α} [l.NeBot] {s : Set E} {w_n : α → E → ℝ} {w : E → ℝ}
    (hconc : ∀ n, ConcaveOn ℝ s (w_n n))
    (htend : ∀ x ∈ s, Tendsto (fun n ↦ w_n n x) l (nhds (w x))) :
    ConcaveOn ℝ s w := by
  obtain ⟨n₀, _⟩ := Filter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ l)
  have hs : Convex ℝ s := (hconc n₀).1
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ s := hs hx hy ha hb hab
  have hlim₁ : Tendsto (fun n ↦ a * w_n n x + b * w_n n y) l (nhds (a * w x + b * w y)) :=
    ((htend x hx).const_mul a).add ((htend y hy).const_mul b)
  have hlim₂ : Tendsto (fun n ↦ w_n n (a • x + b • y)) l (nhds (w (a • x + b • y))) :=
    htend _ hxy
  exact le_of_tendsto_of_tendsto hlim₁ hlim₂
    (Filter.Eventually.of_forall fun n ↦ (hconc n).2 hx hy ha hb hab)

end TendstoConvex

/-! ### Sign transitions of strictly convex scalar functions with two roots -/

section StrictConvexRoots

/-- A strictly convex real function vanishing at two distinct points `r₁ < r₂` is strictly
negative on `(r₁, r₂)` and strictly positive on `(-∞, r₁) ∪ (r₂, ∞)`. -/
theorem StrictConvexOn.pos_of_two_roots {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ Set.univ φ)
    {r₁ r₂ : ℝ} (hr : r₁ < r₂) (h1 : φ r₁ = 0) (h2 : φ r₂ = 0) :
    (∀ a ∈ Set.Ioo r₁ r₂, φ a < 0) ∧ (∀ a < r₁, 0 < φ a) ∧ (∀ a > r₂, 0 < φ a) := by
  have hspan : 0 < r₂ - r₁ := sub_pos.mpr hr
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    set t : ℝ := (r₂ - a) / (r₂ - r₁)
    set s : ℝ := (a - r₁) / (r₂ - r₁)
    have ht : 0 < t := div_pos (sub_pos.mpr ha.2) hspan
    have hs : 0 < s := div_pos (sub_pos.mpr ha.1) hspan
    have hts : t + s = 1 := by
      simp only [t, s]
      rw [← add_div, sub_add_sub_cancel, div_self hspan.ne']
    have hcomb : t • r₁ + s • r₂ = a := by
      simp only [t, s, smul_eq_mul]
      field_simp [hspan.ne']
      ring
    have hlt := hφ.2 (Set.mem_univ r₁) (Set.mem_univ r₂) hr.ne ht hs hts
    rw [hcomb, h1, h2, smul_zero, smul_zero, add_zero] at hlt
    exact hlt
  · intro a ha
    have hspan' : 0 < r₂ - a := sub_pos.mpr (ha.trans hr)
    set t : ℝ := (r₂ - r₁) / (r₂ - a)
    set s : ℝ := (r₁ - a) / (r₂ - a)
    have ht : 0 < t := div_pos hspan hspan'
    have hs : 0 < s := div_pos (sub_pos.mpr ha) hspan'
    have hts : t + s = 1 := by
      simp only [t, s]
      rw [← add_div, div_eq_one_iff_eq hspan'.ne']
      ring
    have hcomb : t • a + s • r₂ = r₁ := by
      simp only [t, s, smul_eq_mul]
      field_simp [hspan'.ne']
      ring
    have hlt := hφ.2 (Set.mem_univ a) (Set.mem_univ r₂) (ha.trans hr).ne ht hs hts
    rw [hcomb, h1, h2, smul_zero, add_zero, smul_eq_mul] at hlt
    exact pos_of_mul_pos_right hlt ht.le
  · intro a ha
    have hspan' : 0 < a - r₁ := sub_pos.mpr (hr.trans ha)
    set t : ℝ := (a - r₂) / (a - r₁)
    set s : ℝ := (r₂ - r₁) / (a - r₁)
    have ht : 0 < t := div_pos (sub_pos.mpr ha) hspan'
    have hs : 0 < s := div_pos hspan hspan'
    have hts : t + s = 1 := by
      simp only [t, s]
      rw [← add_div, div_eq_one_iff_eq hspan'.ne']
      ring
    have hcomb : t • r₁ + s • a = r₂ := by
      simp only [t, s, smul_eq_mul]
      field_simp [hspan'.ne']
      ring
    have hlt := hφ.2 (Set.mem_univ r₁) (Set.mem_univ a) (hr.trans ha).ne ht hs hts
    rw [hcomb, h1, h2, smul_zero, zero_add, smul_eq_mul] at hlt
    exact pos_of_mul_pos_right hlt hs.le

/-- If `φ : ℝ → ℝ` is strictly convex with `φ 0 = 0`, `φ (-d) = 0`, and `0 < d`, then
`φ a < 0` on `(-d, 0)`. -/
theorem StrictConvexOn.neg_on_Ioo_of_zero_of_neg_root {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ φ) {d : ℝ} (hd : 0 < d) (h0 : φ 0 = 0) (hd0 : φ (-d) = 0) :
    ∀ a ∈ Set.Ioo (-d) 0, φ a < 0 :=
  (hφ.pos_of_two_roots (neg_lt_zero.mpr hd) hd0 h0).1

/-- If `φ : ℝ → ℝ` is strictly convex with `φ 0 = 0`, `φ (-d) = 0`, and `0 < d`, then
`0 < φ a` for all `a < -d`. -/
theorem StrictConvexOn.pos_of_lt_neg_root {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ φ) {d : ℝ} (hd : 0 < d) (h0 : φ 0 = 0) (hd0 : φ (-d) = 0) :
    ∀ a < -d, 0 < φ a :=
  (hφ.pos_of_two_roots (neg_lt_zero.mpr hd) hd0 h0).2.1

/-- If `φ : ℝ → ℝ` is strictly convex with `φ 0 = 0`, `φ (-d) = 0`, and `0 < d`, then
`0 < φ a` for all `a > 0`. -/
theorem StrictConvexOn.pos_of_pos_of_neg_root {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ φ) {d : ℝ} (hd : 0 < d) (h0 : φ 0 = 0) (hd0 : φ (-d) = 0) :
    ∀ a > 0, 0 < φ a :=
  (hφ.pos_of_two_roots (neg_lt_zero.mpr hd) hd0 h0).2.2

/-- Sign transitions of a strictly convex scalar function `φ : ℝ → ℝ` vanishing at `0` and `-d`
(`0 < d`): `φ < 0` on `(-d, 0)`, `φ > 0` on `(-∞, -d)`, and `φ > 0` on `(0, ∞)`. -/
theorem StrictConvexOn.pos_of_zero_of_neg_root {φ : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ Set.univ φ) {d : ℝ} (hd : 0 < d) (h0 : φ 0 = 0) (hd0 : φ (-d) = 0) :
    (∀ a ∈ Set.Ioo (-d) 0, φ a < 0) ∧ (∀ a < -d, 0 < φ a) ∧ (∀ a > 0, 0 < φ a) :=
  hφ.pos_of_two_roots (neg_lt_zero.mpr hd) hd0 h0

end StrictConvexRoots

/-! ### Fenchel-Legendre conjugate bridge on finite-dimensional real coordinates -/

namespace ProbabilityTheory

section FenchelLinear

variable {ι : Type*} [Fintype ι]

/-- Identification of `TauCeti.fenchelConjugate` with respect to the Euclidean dot-product pairing
`dotProductBilin ℝ ℝ` on `ι → ℝ` and the real-valued Fenchel-Legendre supremum when the objective
`a ↦ ∑ i, m i * a i - J a` is bounded above. -/
theorem fenchelConjugate_linear_eq_sSup (J : (ι → ℝ) → ℝ) (m : ι → ℝ)
    (hbdd : BddAbove (Set.range fun a ↦ (∑ i, m i * a i) - J a)) :
    TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (fun a ↦ (J a : EReal)) m =
      ((sSup (Set.range fun a ↦ (∑ i, m i * a i) - J a) : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  set g : (ι → ℝ) → ℝ := fun a ↦ (∑ i, m i * a i) - J a
  have hterm : ∀ a, ((dotProductBilin ℝ ℝ a m : ℝ) : EReal) - (J a : EReal) = (g a : EReal) := by
    intro a
    rw [← EReal.coe_sub]
    congr 2
    simp only [dotProductBilin_apply_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (a i) (m i)
  simp_rw [hterm]
  apply le_antisymm
  · refine iSup_le fun a ↦ ?_
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨a, rfl⟩)
  · set z : EReal := ⨆ a, (g a : EReal)
    have h0 : (g 0 : EReal) ≤ z := le_iSup (fun a ↦ (g a : EReal)) 0
    cases hz : z using EReal.rec with
    | bot =>
      rw [hz] at h0
      exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe (g 0)))
    | top => exact le_top
    | coe r =>
      refine EReal.coe_le_coe_iff.mpr (csSup_le (Set.range_nonempty g) ?_)
      rintro _ ⟨a, rfl⟩
      have ha : (g a : EReal) ≤ (r : EReal) := hz ▸ le_iSup (fun a ↦ (g a : EReal)) a
      exact EReal.coe_le_coe_iff.mp ha

/-- Real-valued version of `ProbabilityTheory.fenchelConjugate_linear_eq_sSup`. -/
theorem toReal_fenchelConjugate_linear_eq_sSup (J : (ι → ℝ) → ℝ) (m : ι → ℝ)
    (hbdd : BddAbove (Set.range fun a ↦ (∑ i, m i * a i) - J a)) :
    (TauCeti.fenchelConjugate (dotProductBilin ℝ ℝ) (fun a ↦ (J a : EReal)) m).toReal =
      sSup (Set.range fun a ↦ (∑ i, m i * a i) - J a) := by
  rw [fenchelConjugate_linear_eq_sSup J m hbdd, EReal.toReal_coe]

/-- If `J : (ι → ℝ) → ℝ` is bounded below and superlinearly coercive with respect to the $\ell^1$
norm `∑ i, |a i|`, then `a ↦ (∑ i, m i * a i) - J a` is bounded above for every `m : ι → ℝ`. -/
theorem bddAbove_linear_sub_of_coercive {J : (ι → ℝ) → ℝ}
    (hbdd_below : ∃ B : ℝ, ∀ a : ι → ℝ, B ≤ J a)
    (hcoercive : ∀ K : ℝ, ∃ R : ℝ, ∀ a : ι → ℝ, R ≤ ∑ i, |a i| → K * (∑ i, |a i|) ≤ J a)
    (m : ι → ℝ) :
    BddAbove (Set.range fun a ↦ (∑ i, m i * a i) - J a) := by
  obtain ⟨B, hB⟩ := hbdd_below
  set M_m : ℝ := ∑ i, |m i|
  have hM_m_nn : 0 ≤ M_m := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨R, hR⟩ := hcoercive (M_m + 1)
  refine ⟨max 0 (M_m * max R 0 - B), ?_⟩
  rintro _ ⟨a, rfl⟩
  have hlin : ∑ i, m i * a i ≤ M_m * ∑ i, |a i| := by
    calc
      ∑ i, m i * a i ≤ ∑ i, |m i| * |a i| :=
        Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ ∑ i, |m i| * ∑ j, |a j| :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (a j)) (Finset.mem_univ i))
            (abs_nonneg _)
      _ = M_m * ∑ i, |a i| := (Finset.sum_mul _ _ _).symm
  by_cases ha : R ≤ ∑ i, |a i|
  · have hJa : (M_m + 1) * ∑ i, |a i| ≤ J a := hR a ha
    have hnorm_nn : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hdiff : (∑ i, m i * a i) - J a ≤ 0 := by nlinarith
    exact hdiff.trans (le_max_left _ _)
  · push Not at ha
    have hnorm_le : ∑ i, |a i| ≤ max R 0 := (ha.le).trans (le_max_left _ _)
    have hdiff : (∑ i, m i * a i) - J a ≤ M_m * max R 0 - B := by
      have h1 : M_m * ∑ i, |a i| ≤ M_m * max R 0 := mul_le_mul_of_nonneg_left hnorm_le hM_m_nn
      linarith [hB a]
    exact hdiff.trans (le_max_right _ _)

/-- If `J : (ι → ℝ) → ℝ` is nonnegative and vanishes at `a₀`, then the Fenchel-Legendre supremum
`sSup (Set.range fun a ↦ (∑ i, m i * a i) - J a)` is bounded below by `∑ i, m i * a₀ i`. -/
theorem sSup_linear_sub_nonneg_of_zero_min {J : (ι → ℝ) → ℝ}
    (hJ_nonneg : ∀ a, 0 ≤ J a) {a₀ : ι → ℝ} (hJ0 : J a₀ = 0)
    (m : ι → ℝ) (hbdd : BddAbove (Set.range fun a ↦ (∑ i, m i * a i) - J a)) :
    ∑ i, m i * a₀ i ≤ sSup (Set.range fun a ↦ (∑ i, m i * a i) - J a) := by
  have h0 : J a₀ ≤ 0 := hJ0.le
  have h1 : 0 ≤ J a₀ := hJ_nonneg a₀
  calc
    ∑ i, m i * a₀ i = (∑ i, m i * a₀ i) - J a₀ := by linarith
    _ ≤ sSup (Set.range fun a ↦ (∑ i, m i * a i) - J a) := le_csSup hbdd ⟨a₀, rfl⟩

/-- Corollary of `ProbabilityTheory.sSup_linear_sub_nonneg_of_zero_min` at `a₀ = 0`: if `J ≥ 0`
and `J 0 = 0`, then the real-valued Fenchel-Legendre conjugate of `J` is nonnegative everywhere. -/
theorem sSup_linear_sub_nonneg_of_zero {J : (ι → ℝ) → ℝ}
    (hJ_nonneg : ∀ a, 0 ≤ J a) (hJ0 : J 0 = 0)
    (m : ι → ℝ) (hbdd : BddAbove (Set.range fun a ↦ (∑ i, m i * a i) - J a)) :
    0 ≤ sSup (Set.range fun a ↦ (∑ i, m i * a i) - J a) := by
  have h := sSup_linear_sub_nonneg_of_zero_min hJ_nonneg hJ0 m hbdd
  simpa using h

end FenchelLinear

end ProbabilityTheory
