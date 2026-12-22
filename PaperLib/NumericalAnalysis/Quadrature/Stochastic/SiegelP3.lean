module

public import PaperLib.NumericalAnalysis.Quadrature.Stochastic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Order-3 Siegel–O'Brien Unbiased Quadrature Rule (`P_3`)

Reusable infrastructure for the order-3 Siegel–O'Brien stochastic quadrature rule on
$[-1, 1]$ and composite $K$-panel subinterval estimators on $[a, b]$:

1. **Siegel–O'Brien measure and rule**: `PaperLib.Quadrature.siegelP3Density`,
   `PaperLib.Quadrature.siegelP3Measure` (with `IsProbabilityMeasure`),
   `PaperLib.Quadrature.siegelP3Rule`, integrability and integral reduction
   (`PaperLib.Quadrature.integrable_siegelP3Measure_iff`,
   `PaperLib.Quadrature.integral_siegelP3Measure`), and unbiasedness
   (`PaperLib.Quadrature.integrable_siegelP3Rule`, `PaperLib.Quadrature.integral_siegelP3Rule`).
2. **Cubic polynomial exactness**: pointwise exactness
   (`PaperLib.Quadrature.siegelP3Rule_poly_eq_integral`) and zero variance
   (`PaperLib.Quadrature.variance_siegelP3Rule_poly`) for $\deg p \le 3$.
3. **$C^4$ Taylor residual and variance bounds**:
   `PaperLib.Quadrature.abs_evenPart_sub_taylor_le`,
   `PaperLib.Quadrature.abs_siegelP3Rule_sub_taylorIntegral_le`,
   `PaperLib.Quadrature.abs_siegelP3Rule_sub_integral_le`,
   `PaperLib.Quadrature.memLp_siegelP3Rule_of_contDiffOn`, and
   `PaperLib.Quadrature.variance_siegelP3Rule_le` ($\mathrm{Var} \le M_4^2 / 3024$).
4. **Composite $P_3$ estimator on uniform subintervals**:
   `PaperLib.Quadrature.uniformSubintervalLeft`, `PaperLib.Quadrature.uniformSubintervalRight`,
   `PaperLib.Quadrature.siegelP3RuleOn`, `PaperLib.Quadrature.compositeSiegelP3Estimator`,
   unbiasedness (`PaperLib.Quadrature.integral_compositeSiegelP3Estimator`), and $O(K^{-9})$ /
   $O((3K)^{-9})$ variance scaling (`PaperLib.Quadrature.variance_compositeSiegelP3Estimator_le`,
   `PaperLib.Quadrature.variance_compositeSiegelP3Estimator_evalCount_le`).
5. **Concrete witnesses**: cubic exactness
   (`PaperLib.Quadrature.variance_siegelP3Rule_cubicWitness`), exact quartic variance $16 / 525$
   (`PaperLib.Quadrature.variance_siegelP3Rule_quarticWitness`), and composite quartic scaling
   (`PaperLib.Quadrature.compositeSiegelP3_quartic_witness_variance_le`).

## Main definitions

- `PaperLib.Quadrature.siegelP3Density`, `PaperLib.Quadrature.siegelP3Measure`,
  `PaperLib.Quadrature.siegelP3Rule`.
- `PaperLib.Quadrature.uniformSubintervalLeft`, `PaperLib.Quadrature.uniformSubintervalRight`,
  `PaperLib.Quadrature.siegelP3RuleOn`, `PaperLib.Quadrature.compositeSiegelP3Estimator`.

## Main results

- `PaperLib.Quadrature.isProbabilityMeasure_siegelP3Measure`,
  `PaperLib.Quadrature.integrable_siegelP3Rule`, `PaperLib.Quadrature.integral_siegelP3Rule`.
- `PaperLib.Quadrature.siegelP3Rule_poly_eq_integral`,
  `PaperLib.Quadrature.variance_siegelP3Rule_poly`.
- `PaperLib.Quadrature.abs_evenPart_sub_taylor_le`,
  `PaperLib.Quadrature.abs_siegelP3Rule_sub_taylorIntegral_le`,
  `PaperLib.Quadrature.abs_siegelP3Rule_sub_integral_le`,
  `PaperLib.Quadrature.memLp_siegelP3Rule_of_contDiffOn`,
  `PaperLib.Quadrature.variance_siegelP3Rule_le`.
- `PaperLib.Quadrature.integral_compositeSiegelP3Estimator`,
  `PaperLib.Quadrature.variance_compositeSiegelP3Estimator_le`,
  `PaperLib.Quadrature.variance_compositeSiegelP3Estimator_evalCount_le`.
- `PaperLib.Quadrature.variance_siegelP3Rule_cubicWitness`,
  `PaperLib.Quadrature.variance_siegelP3Rule_quarticWitness`,
  `PaperLib.Quadrature.compositeSiegelP3_quartic_witness_integral`,
  `PaperLib.Quadrature.compositeSiegelP3_quartic_witness_variance_le`.

## References

- A. F. Siegel and F. O'Brien, *Unbiased Monte Carlo integration methods with exactness for low
  order polynomials*, SIAM J. Sci. Statist. Comput. **6** (1985), 169–181,
  doi:10.1137/0906014.
- S. Haber, *Stochastic quadrature formulas*, Math. Comp. **23** (1969), 751–764,
  doi:10.1090/s0025-5718-1969-0260139-1.
- R. E. Caflisch, *Monte Carlo and quasi-Monte Carlo methods*, Acta Numer. **7** (1998), 1–49,
  doi:10.1017/s0962492900002804.
- P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press (1984),
  doi:10.1016/c2013-0-10566-1.
- P. Glasserman, *Monte Carlo Methods in Financial Engineering*, Springer (2003),
  doi:10.1007/978-0-387-21617-1.
* Pablo Herrera, Jamie M. Taylor, Carlos Uriarte, Ignacio Muga, David Pardo, et al., *RUNNs:
  Ritz-Uzawa Neural Networks for Solving Variational Problems*, arXiv:2603.12982 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Quadrature

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Polynomial

/-! ### Siegel–O'Brien $P_3$ Measure and Rule -/

section SiegelP3

/-- The density of the order-3 Siegel–O'Brien quadrature measure on $(0, 1)$:
$\rho_3(x) = 3 x^2$ for $x \in (0, 1)$ and $0$ otherwise. -/
def siegelP3Density (x : ℝ) : ℝ≥0∞ :=
  if x ∈ Ioo 0 1 then ENNReal.ofReal (3 * x ^ 2) else 0

/-- The Siegel–O'Brien order-3 probability measure $\nu_3 = \rho_3(x)\,dx$ supported on $(0, 1)$. -/
def siegelP3Measure : Measure ℝ := volume.withDensity siegelP3Density

/-- The order-3 Siegel–O'Brien stochastic quadrature rule:
$P_3(L; x) = \frac{L(x) - 2 L(0) + L(-x)}{3 x^2} + 2 L(0)$. -/
def siegelP3Rule (L : ℝ → ℝ) (x : ℝ) : ℝ :=
  (L x - 2 * L 0 + L (-x)) / (3 * x ^ 2) + 2 * L 0

theorem siegelP3Density_def (x : ℝ) :
    siegelP3Density x = if x ∈ Ioo 0 1 then ENNReal.ofReal (3 * x ^ 2) else 0 := by rfl

theorem siegelP3Measure_def : siegelP3Measure = volume.withDensity siegelP3Density := by rfl

theorem siegelP3Rule_def (L : ℝ → ℝ) (x : ℝ) :
    siegelP3Rule L x = (L x - 2 * L 0 + L (-x)) / (3 * x ^ 2) + 2 * L 0 := by rfl

@[simp] theorem siegelP3Density_of_mem {x : ℝ} (hx : x ∈ Ioo 0 1) :
    siegelP3Density x = ENNReal.ofReal (3 * x ^ 2) := by
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp] theorem siegelP3Density_of_notMem {x : ℝ} (hx : x ∉ Ioo 0 1) :
    siegelP3Density x = 0 := by
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

private def siegelP3DensityReal (x : ℝ) : ℝ :=
  if x ∈ Ioo 0 1 then 3 * x ^ 2 else 0

private lemma siegelP3DensityReal_nonneg (x : ℝ) : 0 ≤ siegelP3DensityReal x := by
  unfold siegelP3DensityReal; split_ifs <;> positivity

private lemma toReal_siegelP3Density (x : ℝ) :
    (siegelP3Density x).toReal = siegelP3DensityReal x := by
  unfold siegelP3Density siegelP3DensityReal
  split_ifs
  · exact ENNReal.toReal_ofReal (by positivity)
  · simp

private lemma siegelP3Density_lt_top (x : ℝ) : siegelP3Density x < ⊤ := by
  unfold siegelP3Density; split_ifs <;> finiteness

@[fun_prop] theorem measurable_siegelP3Density : Measurable siegelP3Density := by
  exact Measurable.ite measurableSet_Ioo (by fun_prop) (by fun_prop)

private lemma measurable_siegelP3DensityReal : Measurable siegelP3DensityReal :=
  Measurable.ite measurableSet_Ioo (by fun_prop) (by fun_prop)

@[simp] theorem lintegral_siegelP3Density : ∫⁻ x, siegelP3Density x = 1 := by
  have heq : siegelP3Density = fun x ↦ ENNReal.ofReal (siegelP3DensityReal x) := by
    ext x; unfold siegelP3Density siegelP3DensityReal; split_ifs <;> simp
  have hind : siegelP3DensityReal = (Ioo (0 : ℝ) 1).indicator (fun x ↦ 3 * x ^ 2) := by
    ext x; simp [siegelP3DensityReal, Set.indicator]
  have hint_real : ∫ x, siegelP3DensityReal x = 1 := by
    rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hint : Integrable siegelP3DensityReal volume := by
    rw [hind, integrable_indicator_iff measurableSet_Ioo]
    exact ((continuous_const.mul (continuous_pow 2)).continuousOn).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ siegelP3DensityReal_nonneg),
    hint_real, ENNReal.ofReal_one]

/-- The order-3 Siegel–O'Brien measure `siegelP3Measure` is a Borel probability measure. -/
instance isProbabilityMeasure_siegelP3Measure : IsProbabilityMeasure siegelP3Measure where
  measure_univ := by simp [siegelP3Measure_def]

/-- Almost every point under `siegelP3Measure` lies strictly inside $(0, 1)$. -/
theorem ae_mem_Ioo_siegelP3Measure : ∀ᵐ x ∂siegelP3Measure, x ∈ Ioo 0 1 := by
  change siegelP3Measure (Ioo (0 : ℝ) 1)ᶜ = 0
  rw [siegelP3Measure_def, withDensity_apply _ measurableSet_Ioo.compl]
  exact setLIntegral_eq_zero measurableSet_Ioo.compl fun x hx ↦ siegelP3Density_of_notMem hx

/-- `siegelP3Measure` is absolutely continuous with respect to `volume.restrict (Ioo 0 1)`. -/
theorem siegelP3Measure_absolutelyContinuous_restrict :
    siegelP3Measure ≪ volume.restrict (Ioo 0 1) := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
  rw [siegelP3Measure_def, withDensity_apply _ hA]
  have hsub : A = (A ∩ Ioo 0 1) ∪ (A \ Ioo 0 1) := (inter_union_sdiff A (Ioo 0 1)).symm
  conv_lhs => rw [hsub]
  rw [lintegral_union (hA.diff measurableSet_Ioo)
    (Disjoint.mono_left inter_subset_right disjoint_sdiff_self_right)]
  have h1 : ∫⁻ x in A ∩ Ioo 0 1, siegelP3Density x = 0 :=
    setLIntegral_measure_zero _ _ (by rwa [← Measure.restrict_apply hA])
  have h2 : ∫⁻ x in A \ Ioo 0 1, siegelP3Density x = 0 :=
    setLIntegral_eq_zero (hA.diff measurableSet_Ioo) fun x hx ↦ siegelP3Density_of_notMem hx.2
  rw [h1, h2, add_zero]

@[simp] theorem siegelP3Rule_zero (x : ℝ) : siegelP3Rule (0 : ℝ → ℝ) x = 0 := by
  simp [siegelP3Rule_def]

@[simp] theorem siegelP3Rule_const (c x : ℝ) : siegelP3Rule (fun _ ↦ c) x = 2 * c := by
  have h : c - 2 * c + c = 0 := by ring
  rw [siegelP3Rule_def, h, zero_div, zero_add]

@[simp] theorem siegelP3Rule_neg (L : ℝ → ℝ) (x : ℝ) :
    siegelP3Rule L (-x) = siegelP3Rule L x := by
  simp only [siegelP3Rule_def, neg_neg, neg_sq]; ring

theorem siegelP3Rule_add (L₁ L₂ : ℝ → ℝ) (x : ℝ) :
    siegelP3Rule (fun t ↦ L₁ t + L₂ t) x = siegelP3Rule L₁ x + siegelP3Rule L₂ x := by
  simp only [siegelP3Rule_def]; ring

theorem siegelP3Rule_sub (L₁ L₂ : ℝ → ℝ) (x : ℝ) :
    siegelP3Rule (fun t ↦ L₁ t - L₂ t) x = siegelP3Rule L₁ x - siegelP3Rule L₂ x := by
  simp only [siegelP3Rule_def]; ring

theorem siegelP3Rule_smul (c : ℝ) (L : ℝ → ℝ) (x : ℝ) :
    siegelP3Rule (fun t ↦ c * L t) x = c * siegelP3Rule L x := by
  simp only [siegelP3Rule_def]; ring

/-- Integrability of a function $f$ under `siegelP3Measure` reduces to interval integrability of
$x \mapsto (3 x^2) f(x)$ on $[0, 1]$. -/
theorem integrable_siegelP3Measure_iff (f : ℝ → ℝ) :
    Integrable f siegelP3Measure ↔ IntervalIntegrable (fun x ↦ (3 * x ^ 2) * f x) volume 0 1 := by
  rw [siegelP3Measure_def,
    integrable_withDensity_iff measurable_siegelP3Density (ae_of_all _ siegelP3Density_lt_top)]
  have heq : (fun x ↦ f x * (siegelP3Density x).toReal) =
      (Ioo (0 : ℝ) 1).indicator (fun x ↦ (3 * x ^ 2) * f x) := by
    ext x
    rw [toReal_siegelP3Density]
    unfold siegelP3DensityReal
    by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [hx, mul_comm]
  rw [heq, integrable_indicator_iff measurableSet_Ioo,
    intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)]

/-- Evaluation of Bochner integrals under `siegelP3Measure` as interval integrals on $[0, 1]$. -/
theorem integral_siegelP3Measure (f : ℝ → ℝ) :
    ∫ x, f x ∂siegelP3Measure = ∫ x in (0 : ℝ)..1, (3 * x ^ 2) * f x := by
  let ρ : ℝ → ℝ≥0 := fun x ↦ ⟨siegelP3DensityReal x, siegelP3DensityReal_nonneg x⟩
  have hcoe : siegelP3Density = fun x ↦ (ρ x : ℝ≥0∞) := by
    ext x
    unfold siegelP3Density
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      congr 1; ext; dsimp [ρ, siegelP3DensityReal]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hx h).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ← ENNReal.coe_zero]
      congr 1; ext; dsimp [ρ, siegelP3DensityReal]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hx).symm
  have hρ : Measurable ρ := measurable_siegelP3DensityReal.nnreal_mk
  rw [siegelP3Measure_def, hcoe, integral_withDensity_eq_integral_smul hρ]
  have heq : (fun x ↦ ρ x • f x) = (Ioo (0 : ℝ) 1).indicator (fun x ↦ (3 * x ^ 2) * f x) := by
    ext x
    change siegelP3DensityReal x * f x = _
    unfold siegelP3DensityReal
    by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [hx]
  rw [heq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]

private lemma mul_siegelP3Rule_eqOn (L : ℝ → ℝ) :
    EqOn (fun x ↦ L x + L (-x) + (6 * x ^ 2 - 2) * L 0)
      (fun x ↦ (3 * x ^ 2) * siegelP3Rule L x) (uIoc 0 1) := by
  intro x hx
  rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
  dsimp only
  rw [siegelP3Rule_def]; field_simp [hx.1.ne']; ring

private lemma intervalIntegrable_siegelP3_split {L : ℝ → ℝ}
    (hL : IntervalIntegrable L volume (-1) 1) :
    IntervalIntegrable L volume 0 1 ∧ IntervalIntegrable (fun x ↦ L (-x)) volume 0 1 ∧
      IntervalIntegrable (fun x : ℝ ↦ (6 * x ^ 2 - 2) * L 0) volume 0 1 := by
  have hpos : IntervalIntegrable L volume 0 1 :=
    hL.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
  have h01 : IntervalIntegrable L volume (-1) 0 :=
    hL.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hneg : IntervalIntegrable (fun x ↦ L (-x)) volume 0 1 := by
    have h := (IntervalIntegrable.iff_comp_neg (a := (-1 : ℝ)) (b := 0)).1 h01
    simpa only [neg_neg, neg_zero] using h.symm
  have hpoly : IntervalIntegrable (fun x : ℝ ↦ (6 * x ^ 2 - 2) * L 0) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ (6 * x ^ 2 - 2) * L 0).intervalIntegrable 0 1
  exact ⟨hpos, hneg, hpoly⟩

/-- For every `IntervalIntegrable L volume (-1) 1`, `siegelP3Rule L` is integrable under
`siegelP3Measure`. -/
theorem integrable_siegelP3Rule {L : ℝ → ℝ} (hL : IntervalIntegrable L volume (-1) 1) :
    Integrable (siegelP3Rule L) siegelP3Measure := by
  obtain ⟨hpos, hneg, hpoly⟩ := intervalIntegrable_siegelP3_split hL
  exact (integrable_siegelP3Measure_iff (siegelP3Rule L)).2
    (((hpos.add hneg).add hpoly).congr (mul_siegelP3Rule_eqOn L))

/-- **Unbiasedness of `siegelP3Rule`**: for every `IntervalIntegrable L volume (-1) 1`,
$\int_{\mathbb{R}} P_3(L; x)\,d\nu_3(x) = \int_{-1}^1 L(x)\,dx$. -/
theorem integral_siegelP3Rule {L : ℝ → ℝ} (hL : IntervalIntegrable L volume (-1) 1) :
    ∫ x, siegelP3Rule L x ∂siegelP3Measure = ∫ x in (-1 : ℝ)..1, L x := by
  obtain ⟨hpos, hneg, hpoly⟩ := intervalIntegrable_siegelP3_split hL
  rw [integral_siegelP3Measure,
    ← intervalIntegral.integral_congr_ae (ae_of_all _ fun _ hx ↦ mul_siegelP3Rule_eqOn L hx),
    intervalIntegral.integral_add (hpos.add hneg) hpoly,
    intervalIntegral.integral_add hpos hneg, intervalIntegral.integral_comp_neg]
  have hzero : ∫ x in (0 : ℝ)..1, (6 * x ^ 2 - 2) * L 0 = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ ↦ 6 * x ^ 2).intervalIntegrable 0 1)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [hzero, add_zero, neg_zero]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hL.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num) : uIcc (-1 : ℝ) 0 ⊆ uIcc (-1) 1))
    hpos
  linarith

private lemma intervalIntegral_cubic_symm (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ t in (-1 : ℝ)..1, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) =
      2 * c₀ + (2 / 3 : ℝ) * c₂ := by
  let F : ℝ → ℝ := fun t ↦ c₀ * t + (c₁ / 2) * t ^ 2 + (c₂ / 3) * t ^ 3 + (c₃ / 4) * t ^ 4
  have hF : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) t := by
    intro t _
    have h0 := (hasDerivAt_id' t).const_mul c₀
    have h1 := (hasDerivAt_pow 2 t).const_mul (c₁ / 2)
    have h2 := (hasDerivAt_pow 3 t).const_mul (c₂ / 3)
    have h3 := (hasDerivAt_pow 4 t).const_mul (c₃ / 4)
    convert ((h0.fun_add h1).fun_add h2).fun_add h3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun t : ℝ ↦
      c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3).intervalIntegrable (-1) 1)]
  norm_num [F]; ring

/-- **Pointwise cubic polynomial exactness of `siegelP3Rule`**: if $p \in \mathbb{R}[X]$ has
degree at most $3$, then $P_3(p; x) = \int_{-1}^1 p(t)\,dt$ for every $x \ne 0$. -/
theorem siegelP3Rule_poly_eq_integral (p : ℝ[X]) (hp : p.natDegree ≤ 3) {x : ℝ} (hx : x ≠ 0) :
    siegelP3Rule (fun t ↦ p.eval t) x = ∫ t in (-1 : ℝ)..1, p.eval t := by
  have heval (t : ℝ) :
      p.eval t = p.coeff 0 + p.coeff 1 * t + p.coeff 2 * t ^ 2 + p.coeff 3 * t ^ 3 := by
    rw [p.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one]
  have hrule : siegelP3Rule (fun t ↦ p.eval t) x = 2 * p.coeff 0 + (2 / 3 : ℝ) * p.coeff 2 := by
    rw [siegelP3Rule_def, heval x, heval 0, heval (-x)]
    field_simp [hx]; ring
  have hint : ∫ t in (-1 : ℝ)..1, p.eval t = 2 * p.coeff 0 + (2 / 3 : ℝ) * p.coeff 2 := by
    simp_rw [heval]
    exact intervalIntegral_cubic_symm _ _ _ _
  rw [hrule, hint]

/-- **Zero variance on cubic polynomials**: if $\deg p \le 3$, then
$\mathrm{Var}_{\nu_3}[P_3(p; \cdot)] = 0$. -/
theorem variance_siegelP3Rule_poly (p : ℝ[X]) (hp : p.natDegree ≤ 3) :
    Var[siegelP3Rule (fun t ↦ p.eval t); siegelP3Measure] = 0 := by
  have hae : siegelP3Rule (fun t ↦ p.eval t) =ᵐ[siegelP3Measure]
      fun _ ↦ ∫ t in (-1 : ℝ)..1, p.eval t := by
    filter_upwards [ae_mem_Ioo_siegelP3Measure] with x hx
    exact siegelP3Rule_poly_eq_integral p hp hx.1.ne'
  rw [variance_congr hae, variance_eq_integral aemeasurable_const]
  simp

private lemma taylor_deg3_bound_at_zero {L : ℝ → ℝ} {M4 t : ℝ}
    (hL : ContDiffOn ℝ 4 L (Icc (-1) 1)) (hM4 : ∀ ξ ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv 4 L ξ| ≤ M4)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    |L t - (L 0 + iteratedDeriv 1 L 0 * t + (iteratedDeriv 2 L 0 / 2) * t ^ 2 +
      (iteratedDeriv 3 L 0 / 6) * t ^ 3)| ≤ M4 * t ^ 4 / 24 := by
  rcases eq_or_ne 0 t with rfl | hne
  · simp
  · obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne
      (hL.mono (uIcc_subset_Icc (by norm_num) ht))
    have hL0 : ContDiffAt ℝ 4 L 0 := hL.contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))
    have hderiv (j : ℕ) (hj : j ≤ 3) :
        iteratedDerivWithin j L (uIcc 0 t) 0 = iteratedDeriv j L 0 := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hne)
          (hL0.of_le (by exact_mod_cast (by omega : j ≤ 4))) left_mem_uIcc]
    have htay : taylorWithinEval L 3 (uIcc 0 t) 0 t =
        L 0 + iteratedDeriv 1 L 0 * t + (iteratedDeriv 2 L 0 / 2) * t ^ 2 +
          (iteratedDeriv 3 L 0 / 6) * t ^ 3 := by
      rw [taylor_within_apply]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
        pow_one, Nat.factorial_one, smul_eq_mul]
      rw [hderiv 0 (by omega), hderiv 1 (by omega), hderiv 2 (by omega), hderiv 3 (by omega),
        iteratedDeriv_zero]
      norm_num; ring
    have hξ_mem : ξ ∈ Ioo (-1 : ℝ) 1 := by
      rcases le_or_gt 0 t with h0t | ht0
      · rw [uIoo_of_le h0t] at hξ; exact ⟨by linarith [hξ.1], lt_of_lt_of_le hξ.2 ht.2⟩
      · rw [uIoo_of_ge ht0.le] at hξ; exact ⟨lt_of_le_of_lt ht.1 hξ.1, by linarith [hξ.2]⟩
    rw [htay] at hrem
    rw [hrem, sub_zero]
    norm_num
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 24),
      ← Even.pow_abs (by decide : Even 4) t]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM4 ξ hξ_mem) (by positivity)) (by norm_num)

/-- **Taylor remainder bound at $0$ for the even part $x \mapsto \frac{L(x) + L(-x)}{2}$**:
for $L \in C^4([-1, 1])$ with $|L^{(4)}| \le M_4$ on $(-1, 1)$ and $x \in [-1, 1]$,
$\left|\frac{L(x) + L(-x)}{2} - \left(L(0) + \frac{L''(0)}{2} x^2\right)\right| \le \frac{M_4}{24}
x^4$. -/
theorem abs_evenPart_sub_taylor_le {L : ℝ → ℝ} {M4 x : ℝ}
    (hL : ContDiffOn ℝ 4 L (Icc (-1) 1))
    (hM4 : ∀ ξ ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv 4 L ξ| ≤ M4) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(L x + L (-x)) / 2 - (L 0 + (iteratedDeriv 2 L 0 / 2) * x ^ 2)| ≤ M4 * x ^ 4 / 24 := by
  have hxneg : -x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 := taylor_deg3_bound_at_zero hL hM4 hx
  have h2 := taylor_deg3_bound_at_zero hL hM4 hxneg
  set p := L x - (L 0 + iteratedDeriv 1 L 0 * x + (iteratedDeriv 2 L 0 / 2) * x ^ 2 +
    (iteratedDeriv 3 L 0 / 6) * x ^ 3)
  set q := L (-x) - (L 0 + iteratedDeriv 1 L 0 * (-x) + (iteratedDeriv 2 L 0 / 2) * (-x) ^ 2 +
    (iteratedDeriv 3 L 0 / 6) * (-x) ^ 3)
  have heq : (L x + L (-x)) / 2 - (L 0 + (iteratedDeriv 2 L 0 / 2) * x ^ 2) = (p + q) / 2 := by
    simp only [p, q]; ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hq4 : M4 * (-x) ^ 4 / 24 = M4 * x ^ 4 / 24 := by ring
  rw [hq4] at h2
  linarith [abs_add_le p q]

/-- **Pointwise $O(x^2)$ deviation of `siegelP3Rule` from the degree-3 Taylor integral**:
for $L \in C^4([-1, 1])$ with $|L^{(4)}| \le M_4$ on $(-1, 1)$ and $x \in (0, 1)$,
$|P_3(L; x) - (2 L(0) + \frac{1}{3} L''(0))| \le \frac{1}{36} M_4 x^2$. -/
theorem abs_siegelP3Rule_sub_taylorIntegral_le {L : ℝ → ℝ} {M4 x : ℝ}
    (hL : ContDiffOn ℝ 4 L (Icc (-1) 1))
    (hM4 : ∀ ξ ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv 4 L ξ| ≤ M4) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |siegelP3Rule L x - (2 * L 0 + (1 / 3 : ℝ) * iteratedDeriv 2 L 0)| ≤
      (1 / 36 : ℝ) * M4 * x ^ 2 := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx2 : 0 < 3 * x ^ 2 := by positivity [hx.1]
  have heq : siegelP3Rule L x - (2 * L 0 + (1 / 3 : ℝ) * iteratedDeriv 2 L 0) =
      2 * ((L x + L (-x)) / 2 - (L 0 + (iteratedDeriv 2 L 0 / 2) * x ^ 2)) / (3 * x ^ 2) := by
    rw [siegelP3Rule_def]; field_simp [hx0]; ring
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hx2]
  have hx_mem : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.le⟩
  have hev := abs_evenPart_sub_taylor_le hL hM4 hx_mem
  calc 2 * |(L x + L (-x)) / 2 - (L 0 + (iteratedDeriv 2 L 0 / 2) * x ^ 2)| / (3 * x ^ 2)
      ≤ 2 * (M4 * x ^ 4 / 24) / (3 * x ^ 2) := by gcongr
    _ = (1 / 36 : ℝ) * M4 * x ^ 2 := by field_simp [hx0]; ring

/-- **Pointwise residual bound for `siegelP3Rule` against $\int_{-1}^1 L$**:
for $L \in C^4([-1, 1])$ with $|L^{(4)}| \le M_4$ on $(-1, 1)$ and $x \in (0, 1)$,
$|P_3(L; x) - \int_{-1}^1 L(t)\,dt| \le \frac{1}{36} M_4 x^2 + \frac{1}{60} M_4$. -/
theorem abs_siegelP3Rule_sub_integral_le {L : ℝ → ℝ} {M4 x : ℝ}
    (hL : ContDiffOn ℝ 4 L (Icc (-1) 1))
    (hM4 : ∀ ξ ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv 4 L ξ| ≤ M4) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |siegelP3Rule L x - ∫ t in (-1 : ℝ)..1, L t| ≤
      (1 / 36 : ℝ) * M4 * x ^ 2 + (1 / 60 : ℝ) * M4 := by
  let c0 : ℝ := 2 * L 0 + (1 / 3 : ℝ) * iteratedDeriv 2 L 0
  let T : ℝ → ℝ := fun t ↦
    L 0 + iteratedDeriv 1 L 0 * t + (iteratedDeriv 2 L 0 / 2) * t ^ 2 +
      (iteratedDeriv 3 L 0 / 6) * t ^ 3
  have hT_int : ∫ t in (-1 : ℝ)..1, T t = c0 := by
    have hc : 2 * L 0 + (2 / 3 : ℝ) * (iteratedDeriv 2 L 0 / 2) = c0 := by simp [c0]; ring
    rw [← hc]
    exact intervalIntegral_cubic_symm (L 0) (iteratedDeriv 1 L 0)
      (iteratedDeriv 2 L 0 / 2) (iteratedDeriv 3 L 0 / 6)
  have hL_int : IntervalIntegrable L volume (-1) 1 :=
    (hL.continuousOn.mono (by simp)).intervalIntegrable
  have hT_ii : IntervalIntegrable T volume (-1) 1 :=
    (by fun_prop : Continuous T).intervalIntegrable (-1) 1
  have hdiff : (∫ t in (-1 : ℝ)..1, L t) - c0 = ∫ t in (-1 : ℝ)..1, (L t - T t) := by
    rw [← hT_int, ← intervalIntegral.integral_sub hL_int hT_ii]
  have hbound : |∫ t in (-1 : ℝ)..1, (L t - T t)| ≤ (1 / 60 : ℝ) * M4 := by
    have hnorm : |∫ t in (-1 : ℝ)..1, (L t - T t)| ≤ ∫ t in (-1 : ℝ)..1, (M4 * t ^ 4 / 24) := by
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)).trans ?_
      refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) (hL_int.sub hT_ii).abs
        ((by fun_prop : Continuous fun t : ℝ ↦ M4 * t ^ 4 / 24).intervalIntegrable (-1) 1)
        fun t ht ↦ taylor_deg3_bound_at_zero hL hM4 ht
    have hint_bound : ∫ t in (-1 : ℝ)..1, (M4 * t ^ 4 / 24) = (1 / 60 : ℝ) * M4 := by
      simp_rw [mul_div_assoc]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow]
      norm_num; ring
    exact hnorm.trans_eq hint_bound
  have h1 := abs_siegelP3Rule_sub_taylorIntegral_le hL hM4 hx
  have htri : |siegelP3Rule L x - ∫ t in (-1 : ℝ)..1, L t| ≤
      |siegelP3Rule L x - c0| + |(∫ t in (-1 : ℝ)..1, L t) - c0| := by
    calc |siegelP3Rule L x - ∫ t in (-1 : ℝ)..1, L t|
        = |(siegelP3Rule L x - c0) - ((∫ t in (-1 : ℝ)..1, L t) - c0)| := by ring_nf
      _ ≤ |siegelP3Rule L x - c0| + |(∫ t in (-1 : ℝ)..1, L t) - c0| := abs_sub _ _
  linarith [hdiff ▸ hbound]

private lemma aemeasurable_siegelP3Rule_of_contDiffOn {L : ℝ → ℝ}
    (hL : ContDiffOn ℝ 4 L (Icc (-1) 1)) :
    AEStronglyMeasurable (siegelP3Rule L) siegelP3Measure := by
  have hcont_pos : ContinuousOn L (Ioo 0 1) :=
    hL.continuousOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl))
  have hcont_neg : ContinuousOn (fun x ↦ L (-x)) (Ioo 0 1) :=
    hL.continuousOn.comp continuousOn_neg fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcont_rule : ContinuousOn (siegelP3Rule L) (Ioo 0 1) := by
    unfold siegelP3Rule
    refine ContinuousOn.add ?_ continuousOn_const
    refine ContinuousOn.div ((hcont_pos.sub continuousOn_const).add hcont_neg)
      (by fun_prop) fun x hx ↦ by positivity [hx.1]
  exact (hcont_rule.aestronglyMeasurable measurableSet_Ioo).mono_ac
    siegelP3Measure_absolutelyContinuous_restrict

/-- Square-integrability of `siegelP3Rule L` under `siegelP3Measure` for $C^4([-1, 1])$
integrands. -/
theorem memLp_siegelP3Rule_of_contDiffOn {L : ℝ → ℝ} (hL : ContDiffOn ℝ 4 L (Icc (-1) 1)) :
    MemLp (siegelP3Rule L) 2 siegelP3Measure := by
  have hbdd : ∃ M4 : ℝ, ∀ ξ ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv 4 L ξ| ≤ M4 := by
    have hc_within : ContinuousOn (iteratedDerivWithin 4 L (Icc (-1) 1)) (Icc (-1) 1) :=
      hL.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1))
    obtain ⟨M4, hM4⟩ := isCompact_Icc.bddAbove_image hc_within.norm
    refine ⟨M4, fun ξ hξ ↦ ?_⟩
    have hcont_ξ : ContDiffAt ℝ 4 L ξ := hL.contDiffAt (Icc_mem_nhds hξ.1 hξ.2)
    have heq_ξ : iteratedDeriv 4 L ξ = iteratedDerivWithin 4 L (Icc (-1) 1) ξ := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1))
          hcont_ξ (Ioo_subset_Icc_self hξ)]
    rw [heq_ξ]
    exact hM4 ⟨ξ, Ioo_subset_Icc_self hξ, rfl⟩
  obtain ⟨M4, hM4⟩ := hbdd
  let c0 : ℝ := 2 * L 0 + (1 / 3 : ℝ) * iteratedDeriv 2 L 0
  have hM4_nn : 0 ≤ M4 := (abs_nonneg _).trans (hM4 0 (by norm_num))
  have hae : ∀ᵐ x ∂siegelP3Measure, ‖siegelP3Rule L x - c0‖ ≤ M4 / 36 := by
    filter_upwards [ae_mem_Ioo_siegelP3Measure] with x hx
    rw [Real.norm_eq_abs]
    have h1 := abs_siegelP3Rule_sub_taylorIntegral_le hL hM4 hx
    have hx_sq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    calc |siegelP3Rule L x - c0| ≤ (1 / 36 : ℝ) * M4 * x ^ 2 := h1
      _ ≤ (1 / 36 : ℝ) * M4 * 1 := by gcongr
      _ = M4 / 36 := by ring
  have hmeas : AEStronglyMeasurable (fun x ↦ siegelP3Rule L x - c0) siegelP3Measure :=
    (aemeasurable_siegelP3Rule_of_contDiffOn hL).sub aestronglyMeasurable_const
  have hmem_sub : MemLp (fun x ↦ siegelP3Rule L x - c0) 2 siegelP3Measure :=
    (memLp_const (M4 / 36)).mono' hmeas (by filter_upwards [hae] with x hx; simpa using hx)
  have hadd := hmem_sub.add (memLp_const c0)
  have heq : (fun x ↦ siegelP3Rule L x - c0) + (fun _ ↦ c0) = siegelP3Rule L := by
    ext x; simp [sub_add_cancel]
  rwa [heq] at hadd

/-- **$C^4$ variance bound for `siegelP3Rule`**: if $L \in C^4([-1, 1])$ and
$|L^{(4)}(t)| \le M_4$ for all $t \in (-1, 1)$, then
$\mathrm{Var}_{\nu_3}[P_3(L; \cdot)] \le \frac{1}{3024} M_4^2$. -/
theorem variance_siegelP3Rule_le {L : ℝ → ℝ} {M4 : ℝ} (hL : ContDiffOn ℝ 4 L (Icc (-1) 1))
    (hM4 : ∀ ξ ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv 4 L ξ| ≤ M4) :
    Var[siegelP3Rule L; siegelP3Measure] ≤ (1 / 3024 : ℝ) * M4 ^ 2 := by
  let c0 : ℝ := 2 * L 0 + (1 / 3 : ℝ) * iteratedDeriv 2 L 0
  have haes : AEStronglyMeasurable (fun x ↦ siegelP3Rule L x - c0) siegelP3Measure :=
    (aemeasurable_siegelP3Rule_of_contDiffOn hL).sub aestronglyMeasurable_const
  have hvar_eq : Var[siegelP3Rule L; siegelP3Measure] =
      Var[fun x ↦ siegelP3Rule L x - c0; siegelP3Measure] :=
    (variance_sub_const (aemeasurable_siegelP3Rule_of_contDiffOn hL) c0).symm
  have hvar_le : Var[fun x ↦ siegelP3Rule L x - c0; siegelP3Measure] ≤
      ∫ x, (siegelP3Rule L x - c0) ^ 2 ∂siegelP3Measure := variance_le_expectation_sq haes
  have hint_sq : Integrable (fun x ↦ (siegelP3Rule L x - c0) ^ 2) siegelP3Measure :=
    ((memLp_siegelP3Rule_of_contDiffOn hL).sub (memLp_const c0)).integrable_sq
  have hint_bound : Integrable (fun x : ℝ ↦ ((1 / 36 : ℝ) * M4 * x ^ 2) ^ 2) siegelP3Measure := by
    rw [integrable_siegelP3Measure_iff]
    exact (by fun_prop : Continuous fun x : ℝ ↦
      (3 * x ^ 2) * ((1 / 36 : ℝ) * M4 * x ^ 2) ^ 2).intervalIntegrable 0 1
  have hle_int : ∫ x, (siegelP3Rule L x - c0) ^ 2 ∂siegelP3Measure ≤
      ∫ x, ((1 / 36 : ℝ) * M4 * x ^ 2) ^ 2 ∂siegelP3Measure := by
    refine integral_mono_ae hint_sq hint_bound ?_
    filter_upwards [ae_mem_Ioo_siegelP3Measure] with x hx
    rw [← sq_abs (siegelP3Rule L x - c0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_siegelP3Rule_sub_taylorIntegral_le hL hM4 hx) 2
  have hcalc : ∫ x, ((1 / 36 : ℝ) * M4 * x ^ 2) ^ 2 ∂siegelP3Measure = (1 / 3024 : ℝ) * M4 ^ 2 := by
    rw [integral_siegelP3Measure]
    have heq : (fun x : ℝ ↦ (3 * x ^ 2) * ((1 / 36 : ℝ) * M4 * x ^ 2) ^ 2) =
        fun x : ℝ ↦ ((1 / 432 : ℝ) * M4 ^ 2) * x ^ 6 := by ext x; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  exact hvar_eq ▸ hvar_le.trans (hle_int.trans_eq hcalc)

end SiegelP3

/-! ### Composite $P_3$ Estimator on Uniform Subintervals -/

section CompositeSiegelP3

/-- Left endpoint $a + k \frac{b - a}{K}$ of the $k$-th subinterval in a $K$-panel uniform
subdivision of $[a, b]$. -/
def uniformSubintervalLeft (a b : ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  a + (k : ℝ) * ((b - a) / K)

/-- Right endpoint $a + (k + 1) \frac{b - a}{K}$ of the $k$-th subinterval in a $K$-panel uniform
subdivision of $[a, b]$. -/
def uniformSubintervalRight (a b : ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  a + ((k : ℝ) + 1) * ((b - a) / K)

/-- The order-3 Siegel–O'Brien quadrature rule rescaled to an interval $[c, d]$:
$P_3^{[c, d]}(L; x) = \frac{d - c}{2} P_3\bigl(y \mapsto L(\frac{d - c}{2} y +
\frac{c + d}{2}); x\bigr)$. -/
def siegelP3RuleOn (L : ℝ → ℝ) (c d x : ℝ) : ℝ :=
  ((d - c) / 2) * siegelP3Rule (fun y ↦ L (((d - c) / 2) * y + (c + d) / 2)) x

/-- The $K$-stratum composite Siegel–O'Brien $P_3$ estimator on $[a, b]$:
$\widehat{I}_{P_3, K}(L, a, b; Y)(\omega) = \sum_{k=0}^{K-1} P_3^{[a_k, a_{k+1}]}(L; Y_k(\omega))$.
-/
def compositeSiegelP3Estimator {Ω : Type*} (L : ℝ → ℝ) (a b : ℝ) (K : ℕ) (Y : Fin K → Ω → ℝ)
    (ω : Ω) : ℝ :=
  ∑ k : Fin K, siegelP3RuleOn L (uniformSubintervalLeft a b K k)
    (uniformSubintervalRight a b K k) (Y k ω)

theorem uniformSubintervalLeft_def (a b : ℝ) (K : ℕ) (k : Fin K) :
    uniformSubintervalLeft a b K k = a + (k : ℝ) * ((b - a) / K) := by rfl

theorem uniformSubintervalRight_def (a b : ℝ) (K : ℕ) (k : Fin K) :
    uniformSubintervalRight a b K k = a + ((k : ℝ) + 1) * ((b - a) / K) := by rfl

theorem siegelP3RuleOn_def (L : ℝ → ℝ) (c d x : ℝ) :
    siegelP3RuleOn L c d x =
      ((d - c) / 2) * siegelP3Rule (fun y ↦ L (((d - c) / 2) * y + (c + d) / 2)) x := by rfl

theorem compositeSiegelP3Estimator_def {Ω : Type*} (L : ℝ → ℝ) (a b : ℝ) (K : ℕ)
    (Y : Fin K → Ω → ℝ) (ω : Ω) :
    compositeSiegelP3Estimator L a b K Y ω =
      ∑ k : Fin K, siegelP3RuleOn L (uniformSubintervalLeft a b K k)
        (uniformSubintervalRight a b K k) (Y k ω) := by rfl

@[simp] theorem siegelP3RuleOn_self (L : ℝ → ℝ) (c x : ℝ) :
    siegelP3RuleOn L c c x = 0 := by simp [siegelP3RuleOn_def]

@[simp] theorem compositeSiegelP3Estimator_zero {Ω : Type*} (a b : ℝ) (K : ℕ)
    (Y : Fin K → Ω → ℝ) (ω : Ω) :
    compositeSiegelP3Estimator (0 : ℝ → ℝ) a b K Y ω = 0 := by
  simp [compositeSiegelP3Estimator_def, siegelP3RuleOn_def]

private lemma uniformSubinterval_width (a b : ℝ) (K : ℕ) (k : Fin K) :
    uniformSubintervalRight a b K k - uniformSubintervalLeft a b K k = (b - a) / K := by
  simp only [uniformSubintervalRight_def, uniformSubintervalLeft_def]; ring

private lemma uniformSubinterval_le {a b : ℝ} (hab : a ≤ b) (K : ℕ) (k : Fin K) :
    uniformSubintervalLeft a b K k ≤ uniformSubintervalRight a b K k := by
  have hw : 0 ≤ (b - a) / K := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg K)
  linarith [uniformSubinterval_width a b K k]

private lemma uniformSubinterval_mem_Icc {a b : ℝ} (hab : a ≤ b) (K : ℕ) (k : Fin K) :
    a ≤ uniformSubintervalLeft a b K k ∧ uniformSubintervalRight a b K k ≤ b := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have hw : 0 ≤ (b - a) / K := div_nonneg (sub_nonneg.mpr hab) hK.le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (k : ℝ) + 1 ≤ K := by exact_mod_cast k.isLt
  refine ⟨by rw [uniformSubintervalLeft_def]; linarith [mul_nonneg hk0 hw], ?_⟩
  rw [uniformSubintervalRight_def]
  have hmul : ((k : ℝ) + 1) * ((b - a) / K) ≤ K * ((b - a) / K) :=
    mul_le_mul_of_nonneg_right hk1 hw
  rw [mul_div_cancel₀ _ hK.ne'] at hmul
  linarith

private lemma sum_intervalIntegral_uniformSubintervals {a b : ℝ} (hab : a ≤ b) {K : ℕ}
    (hK : 1 ≤ K) {L : ℝ → ℝ} (hL : IntervalIntegrable L volume a b) :
    ∑ k : Fin K,
        ∫ x in uniformSubintervalLeft a b K k..uniformSubintervalRight a b K k, L x =
      ∫ x in a..b, L x := by
  have hsub (j : ℕ) (hj : j ≤ K) : a + (j : ℝ) * ((b - a) / K) ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hw : 0 ≤ (b - a) / K := div_nonneg (sub_nonneg.mpr hab) hKpos.le
    have hjK : (j : ℝ) ≤ K := by exact_mod_cast hj
    have hmul : (j : ℝ) * ((b - a) / K) ≤ K * ((b - a) / K) :=
      mul_le_mul_of_nonneg_right hjK hw
    rw [mul_div_cancel₀ _ hKpos.ne'] at hmul
    exact ⟨by nlinarith, by linarith⟩
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum :
      ∑ k : Fin K,
          ∫ x in uniformSubintervalLeft a b K k..uniformSubintervalRight a b K k, L x =
        ∑ j ∈ Finset.range K,
          ∫ x in (a + (j : ℝ) * ((b - a) / K))..(a + ((j + 1 : ℕ) : ℝ) * ((b - a) / K)),
            L x := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [uniformSubintervalLeft_def, uniformSubintervalRight_def, Nat.cast_add]
  rw [hsum, intervalIntegral.sum_integral_adjacent_intervals (fun j hj ↦
    hL.mono_set (uIcc_subset_uIcc (hsub j (le_of_lt hj)) (hsub (j + 1) hj)))]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hb : a + (K : ℝ) * ((b - a) / K) = b := by field_simp [hK0]; ring
  rw [hb]

/-- **Unbiasedness of `compositeSiegelP3Estimator`**: for $a \le b$, $K \ge 1$,
`IntervalIntegrable L volume a b`, and $Y_k \sim \nu_3$,
$\mathbb{E}_{P}[\widehat{I}_{P_3, K}(L, a, b; Y)] = \int_a^b L(x)\,dx$. -/
theorem integral_compositeSiegelP3Estimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {K : ℕ} (hK : 1 ≤ K)
    (hL : IntervalIntegrable L volume a b) {Y : Fin K → Ω → ℝ}
    (hY : ∀ k, HasLaw (Y k) siegelP3Measure P) :
    ∫ ω, compositeSiegelP3Estimator L a b K Y ω ∂P = ∫ x in a..b, L x := by
  have hint_k (k : Fin K) :
      IntervalIntegrable (fun y ↦ L (((uniformSubintervalRight a b K k -
        uniformSubintervalLeft a b K k) / 2) * y +
        (uniformSubintervalLeft a b K k + uniformSubintervalRight a b K k) / 2))
        volume (-1) 1 := by
    have hb := uniformSubinterval_mem_Icc hab K k
    have hle := uniformSubinterval_le hab K k
    have hLk : IntervalIntegrable L volume (uniformSubintervalLeft a b K k)
        (uniformSubintervalRight a b K k) :=
      hL.mono_set (uIcc_subset_uIcc
        (uIcc_of_le hab ▸ ⟨hb.1, le_trans hle hb.2⟩) (uIcc_of_le hab ▸ ⟨le_trans hb.1 hle, hb.2⟩))
    set ak := uniformSubintervalLeft a b K k
    set bk := uniformSubintervalRight a b K k
    set c := (bk - ak) / 2
    set d := (ak + bk) / 2
    by_cases hc : c = 0
    · simp only [hc, zero_mul, zero_add]; exact intervalIntegrable_const
    · have h1 : ak - d = -c := by simp only [c, d]; ring
      have h2 : bk - d = c := by simp only [c, d]; ring
      have hshift : IntervalIntegrable (fun u ↦ L (u + d)) volume (-c) c := by
        simpa only [h1, h2] using hLk.comp_add_right d
      have hmul := hshift.comp_mul_left (c := c)
      simpa only [neg_div, div_self hc] using hmul
  have hint_P3 (k : Fin K) :
      Integrable (fun ω ↦ siegelP3RuleOn L (uniformSubintervalLeft a b K k)
        (uniformSubintervalRight a b K k) (Y k ω)) P :=
    ((hY k).integrable_fun_comp (integrable_siegelP3Rule (hint_k k))).const_mul _
  have hint_eq (k : Fin K) :
      ∫ ω, siegelP3RuleOn L (uniformSubintervalLeft a b K k)
        (uniformSubintervalRight a b K k) (Y k ω) ∂P =
      ∫ x in uniformSubintervalLeft a b K k..uniformSubintervalRight a b K k, L x := by
    simp only [siegelP3RuleOn_def, integral_const_mul]
    have hrule : ∫ ω, siegelP3Rule (fun y ↦ L (((uniformSubintervalRight a b K k -
        uniformSubintervalLeft a b K k) / 2) * y +
        (uniformSubintervalLeft a b K k + uniformSubintervalRight a b K k) / 2)) (Y k ω) ∂P =
        ∫ y in (-1 : ℝ)..1, L (((uniformSubintervalRight a b K k -
        uniformSubintervalLeft a b K k) / 2) * y +
        (uniformSubintervalLeft a b K k + uniformSubintervalRight a b K k) / 2) := by
      rw [← Function.comp_def,
        (hY k).integral_comp (integrable_siegelP3Rule (hint_k k)).aestronglyMeasurable,
        integral_siegelP3Rule (hint_k k)]
    rw [hrule, ← intervalIntegral_affine_pullback_symm]
  simp only [compositeSiegelP3Estimator_def]
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_P3 k]
  simp_rw [hint_eq]
  exact sum_intervalIntegral_uniformSubintervals hab hK hL

private lemma iteratedDeriv_comp_affine_at {L : ℝ → ℝ} {n : ℕ} {c d y : ℝ}
    (hL : ContDiffAt ℝ n L (c * y + d)) :
    iteratedDeriv n (fun z ↦ L (c * z + d)) y = c ^ n * iteratedDeriv n L (c * y + d) := by
  have hshift : ∀ f : ℝ → ℝ, ∀ z : ℝ,
      iteratedDeriv n (fun u ↦ f (u + d)) z = iteratedDeriv n f (z + d) :=
    fun f z ↦ congrFun (iteratedDeriv_comp_add_const n f d) z
  suffices hmul : ∀ (m : ℕ) (f : ℝ → ℝ) (z : ℝ), ContDiffAt ℝ m f (c * z) →
      iteratedDeriv m (fun u ↦ f (c * u)) z = c ^ m * iteratedDeriv m f (c * z) by
    have heq : (fun z ↦ L (c * z + d)) = (fun z ↦ (fun u ↦ L (u + d)) (c * z)) := rfl
    have hLshift : ContDiffAt ℝ n (fun u ↦ L (u + d)) (c * y) :=
      hL.comp (c * y) (contDiffAt_id.add contDiffAt_const)
    rw [heq, hmul n (fun u ↦ L (u + d)) y hLshift, hshift L (c * y)]
  intro m
  induction m with
  | zero => intro f z _; simp
  | succ m ih =>
    intro f z hf
    obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (m := (m + 1 : ℕ)) le_rfl (by simp)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
    have hball_cd : ContDiffOn ℝ (m + 1 : ℕ) f (Metric.ball (c * z) r) := hU_cd.mono hr_sub
    have hev_cd : ∀ᶠ w in nhds (c * z), ContDiffAt ℝ (m + 1 : ℕ) f w := hf.eventually (by simp)
    have hpre : ∀ᶠ u in nhds z, ContDiffAt ℝ m f (c * u) := by
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds hev_cd]
        with u (hu : ContDiffAt ℝ (m + 1 : ℕ) f (c * u))
      exact hu.of_le (by exact_mod_cast Nat.le_succ m)
    have hev_eq : (fun u ↦ iteratedDeriv m (fun v ↦ f (c * v)) u) =ᶠ[nhds z]
        fun u ↦ c ^ m * iteratedDeriv m f (c * u) := by
      filter_upwards [hpre] with u hu; exact ih f u hu
    have heq_in_ball : iteratedDerivWithin m f (Metric.ball (c * z) r) =ᶠ[nhds (c * z)]
        iteratedDeriv m f := by
      filter_upwards [Metric.ball_mem_nhds (c * z) hr_pos, hev_cd] with w hw hfw
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
          (hfw.of_le (by exact_mod_cast Nat.le_succ m)) hw]
    have hdiff_within :
        DifferentiableWithinAt ℝ (iteratedDerivWithin m f (Metric.ball (c * z) r))
          (Metric.ball (c * z) r) (c * z) :=
      hball_cd.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr m.lt_succ_self)
        Metric.isOpen_ball.uniqueDiffOn _ (Metric.mem_ball_self hr_pos)
    have hdiff_f : DifferentiableAt ℝ (iteratedDeriv m f) (c * z) :=
      (hdiff_within.differentiableAt (Metric.ball_mem_nhds (c * z) hr_pos)).congr_of_eventuallyEq
        heq_in_ball.symm
    have hdiff_comp : DifferentiableAt ℝ (fun u ↦ iteratedDeriv m f (c * u)) z :=
      hdiff_f.comp z ((differentiableAt_const c).mul differentiableAt_id)
    have hchain : deriv (fun u ↦ iteratedDeriv m f (c * u)) z =
        deriv (iteratedDeriv m f) (c * z) * c := by
      have hmul_deriv : HasDerivAt (fun u : ℝ ↦ c * u) c z := by
        simpa using (hasDerivAt_id' z).const_mul c
      exact (hdiff_f.hasDerivAt.comp z hmul_deriv).deriv
    rw [iteratedDeriv_succ, hev_eq.deriv_eq, deriv_const_mul _ hdiff_comp, hchain,
      ← iteratedDeriv_succ, pow_succ]
    ring

/-- **Composite $O(K^{-9})$ variance bound for `compositeSiegelP3Estimator`**:
for $a \le b$, $K \ge 1$, $L \in C^4([a, b])$ with $|L^{(4)}(t)| \le M_4$ on $(a, b)$, and
pairwise independent $Y_k \sim \nu_3$,
$\mathrm{Var}_{P}[\widehat{I}_{P_3, K}(L, a, b; Y)] \le
\frac{1}{3096576} M_4^2 (b - a)^{10} K^{-9}$. -/
theorem variance_compositeSiegelP3Estimator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → ℝ} {a b M4 : ℝ} (hab : a ≤ b) {K : ℕ} (hK : 1 ≤ K)
    (hL : ContDiffOn ℝ 4 L (Icc a b))
    (hM4 : ∀ t ∈ Ioo a b, |iteratedDeriv 4 L t| ≤ M4)
    {Y : Fin K → Ω → ℝ} (hY : ∀ k, HasLaw (Y k) siegelP3Measure P)
    (hindep : Pairwise fun k₁ k₂ ↦ IndepFun (Y k₁) (Y k₂) P) :
    Var[compositeSiegelP3Estimator L a b K Y; P] ≤
      (1 / 3096576 : ℝ) * M4 ^ 2 * (b - a) ^ 10 * ((K : ℝ) ^ (-9 : ℤ)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hzero : compositeSiegelP3Estimator L a a K Y = 0 := by
      ext ω
      simp [compositeSiegelP3Estimator_def, uniformSubintervalLeft_def,
        uniformSubintervalRight_def]
    rw [hzero, variance_zero]; simp
  · have hba : 0 < b - a := sub_pos.mpr hab_lt
    let L_k (k : Fin K) (y : ℝ) : ℝ :=
      L (((uniformSubintervalRight a b K k - uniformSubintervalLeft a b K k) / 2) * y +
        (uniformSubintervalLeft a b K k + uniformSubintervalRight a b K k) / 2)
    have hwidth (k : Fin K) :
        (uniformSubintervalRight a b K k - uniformSubintervalLeft a b K k) / 2 =
          (b - a) / (2 * K) := by rw [uniformSubinterval_width]; ring
    have hc_pos (k : Fin K) :
        0 < (uniformSubintervalRight a b K k - uniformSubintervalLeft a b K k) / 2 := by
      rw [hwidth]; exact div_pos hba (mul_pos two_pos hKpos)
    have hLk_cd (k : Fin K) : ContDiffOn ℝ 4 (L_k k) (Icc (-1) 1) := by
      have haff : ContDiffOn ℝ 4 (fun y : ℝ ↦
          ((uniformSubintervalRight a b K k - uniformSubintervalLeft a b K k) / 2) * y +
            (uniformSubintervalLeft a b K k + uniformSubintervalRight a b K k) / 2)
          (Icc (-1) 1) :=
        (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
      refine hL.comp haff fun y hy ↦ ?_
      have hb := uniformSubinterval_mem_Icc hab K k
      have hc := (hc_pos k).le
      exact ⟨by nlinarith [hy.1, hb.1], by nlinarith [hy.2, hb.2]⟩
    have hLk_bound (k : Fin K) :
        ∀ y ∈ Ioo (-1 : ℝ) 1,
          |iteratedDeriv 4 (L_k k) y| ≤ ((b - a) / (2 * K)) ^ 4 * M4 := by
      intro y hy
      have hb := uniformSubinterval_mem_Icc hab K k
      have hc := hc_pos k
      set ak := uniformSubintervalLeft a b K k
      set bk := uniformSubintervalRight a b K k
      have hy_in : ((bk - ak) / 2) * y + (ak + bk) / 2 ∈ Ioo a b :=
        ⟨lt_of_le_of_lt hb.1 (by nlinarith [hy.1]), lt_of_lt_of_le (by nlinarith [hy.2]) hb.2⟩
      have hL_at : ContDiffAt ℝ 4 L (((bk - ak) / 2) * y + (ak + bk) / 2) :=
        hL.contDiffAt (Icc_mem_nhds hy_in.1 hy_in.2)
      change |iteratedDeriv 4 (fun z ↦ L (((bk - ak) / 2) * z + (ak + bk) / 2)) y| ≤ _
      rw [iteratedDeriv_comp_affine_at hL_at, hwidth k, abs_mul, abs_pow,
        abs_of_pos (div_pos hba (mul_pos two_pos hKpos))]
      rw [hwidth k] at hy_in
      exact mul_le_mul_of_nonneg_left (hM4 _ hy_in)
        (pow_nonneg (div_pos hba (mul_pos two_pos hKpos)).le 4)
    have hmem_k (k : Fin K) :
        MemLp (fun ω ↦ siegelP3RuleOn L (uniformSubintervalLeft a b K k)
          (uniformSubintervalRight a b K k) (Y k ω)) 2 P :=
      ((hY k).memLp_comp (memLp_siegelP3Rule_of_contDiffOn (hLk_cd k))).const_mul _
    have hind_k : Pairwise fun k₁ k₂ ↦
        IndepFun (fun ω ↦ siegelP3RuleOn L (uniformSubintervalLeft a b K k₁)
          (uniformSubintervalRight a b K k₁) (Y k₁ ω))
          (fun ω ↦ siegelP3RuleOn L (uniformSubintervalLeft a b K k₂)
            (uniformSubintervalRight a b K k₂) (Y k₂ ω)) P := by
      intro k₁ k₂ hne
      have hae (k : Fin K) : AEMeasurable (siegelP3Rule (L_k k)) (P.map (Y k)) :=
        (hY k).map_eq ▸ (aemeasurable_siegelP3Rule_of_contDiffOn (hLk_cd k)).aemeasurable
      exact (hindep hne).comp₀ (hY k₁).aemeasurable (hY k₂).aemeasurable
        ((hae k₁).const_mul _) ((hae k₂).const_mul _)
    have hvar_k (k : Fin K) :
        Var[fun ω ↦ siegelP3RuleOn L (uniformSubintervalLeft a b K k)
          (uniformSubintervalRight a b K k) (Y k ω); P] ≤
          (1 / 3096576 : ℝ) * M4 ^ 2 * (b - a) ^ 10 / (K : ℝ) ^ 10 := by
      have hrule_var :
          Var[fun ω ↦ siegelP3Rule (L_k k) (Y k ω); P] =
            Var[siegelP3Rule (L_k k); siegelP3Measure] := by
        change Var[(siegelP3Rule (L_k k)) ∘ Y k; P] = _
        rw [← (hY k).map_eq, variance_map ((hY k).map_eq ▸
          (aemeasurable_siegelP3Rule_of_contDiffOn (hLk_cd k)).aemeasurable)
          (hY k).aemeasurable]
      have hscale :
          (fun ω ↦ siegelP3RuleOn L (uniformSubintervalLeft a b K k)
            (uniformSubintervalRight a b K k) (Y k ω)) =
            fun ω ↦ ((b - a) / (2 * K)) * siegelP3Rule (L_k k) (Y k ω) := by
        ext ω; simp [siegelP3RuleOn_def, L_k, hwidth k]
      rw [hscale, variance_const_mul, hrule_var]
      calc ((b - a) / (2 * K)) ^ 2 * Var[siegelP3Rule (L_k k); siegelP3Measure]
          ≤ ((b - a) / (2 * K)) ^ 2 *
              ((1 / 3024 : ℝ) * (((b - a) / (2 * K)) ^ 4 * M4) ^ 2) := by
            gcongr; exact variance_siegelP3Rule_le (hLk_cd k) (hLk_bound k)
        _ = (1 / 3096576 : ℝ) * M4 ^ 2 * (b - a) ^ 10 / (K : ℝ) ^ 10 := by
            field_simp [hKpos.ne']; ring
    have hsum_fn : compositeSiegelP3Estimator L a b K Y = fun ω ↦
        ∑ k : Fin K, siegelP3RuleOn L (uniformSubintervalLeft a b K k)
          (uniformSubintervalRight a b K k) (Y k ω) := rfl
    rw [hsum_fn, variance_sum_of_pairwise_indepFun hmem_k hind_k]
    calc ∑ k : Fin K, Var[fun ω ↦ siegelP3RuleOn L (uniformSubintervalLeft a b K k)
            (uniformSubintervalRight a b K k) (Y k ω); P]
        ≤ ∑ _k : Fin K, ((1 / 3096576 : ℝ) * M4 ^ 2 * (b - a) ^ 10 / (K : ℝ) ^ 10) :=
          Finset.sum_le_sum fun k _ ↦ hvar_k k
      _ = (K : ℝ) * ((1 / 3096576 : ℝ) * M4 ^ 2 * (b - a) ^ 10 / (K : ℝ) ^ 10) := by simp
      _ = (1 / 3096576 : ℝ) * M4 ^ 2 * (b - a) ^ 10 * ((K : ℝ) ^ (-9 : ℤ)) := by
          rw [zpow_neg, show (9 : ℤ) = (9 : ℕ) from rfl, zpow_natCast]
          field_simp [hKpos.ne']

/-- **Evaluation-count $O(N_K^{-9})$ variance bound for `compositeSiegelP3Estimator`**, where
$N_K = 3 K$ is the total number of integrand evaluations across all $K$ strata. -/
theorem variance_compositeSiegelP3Estimator_evalCount_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → ℝ} {a b M4 : ℝ} (hab : a ≤ b) {K : ℕ} (hK : 1 ≤ K)
    (hL : ContDiffOn ℝ 4 L (Icc a b)) (hM4 : ∀ t ∈ Ioo a b, |iteratedDeriv 4 L t| ≤ M4)
    {Y : Fin K → Ω → ℝ} (hY : ∀ k, HasLaw (Y k) siegelP3Measure P)
    (hindep : Pairwise fun k₁ k₂ ↦ IndepFun (Y k₁) (Y k₂) P) :
    Var[compositeSiegelP3Estimator L a b K Y; P] ≤
      (729 / 114688 : ℝ) * M4 ^ 2 * (b - a) ^ 10 * ((3 * (K : ℝ)) ^ (-9 : ℤ)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have h := variance_compositeSiegelP3Estimator_le hab hK hL hM4 hY hindep
  have heq : (729 / 114688 : ℝ) * M4 ^ 2 * (b - a) ^ 10 * ((3 * (K : ℝ)) ^ (-9 : ℤ)) =
      (1 / 3096576 : ℝ) * M4 ^ 2 * (b - a) ^ 10 * ((K : ℝ) ^ (-9 : ℤ)) := by
    simp only [zpow_neg, show (9 : ℤ) = (9 : ℕ) from rfl, zpow_natCast]
    field_simp [hKpos.ne']; ring
  exact h.trans_eq heq.symm

end CompositeSiegelP3

/-! ### Concrete $P_3$ Evaluation and Variance Witnesses -/

section P3Witnesses

/-- Pointwise exactness of `siegelP3Rule` on $p(x) = x^3 + 2x^2 - x + 1$ for $x \in (0, 1)$. -/
theorem siegelP3Rule_cubicWitness_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    siegelP3Rule (fun t : ℝ ↦ t ^ 3 + 2 * t ^ 2 - t + 1) x = 10 / 3 := by
  rw [siegelP3Rule_def]; field_simp [hx.1.ne']; ring

/-- Exact expectation of `siegelP3Rule` on $x^3 + 2x^2 - x + 1$. -/
theorem integral_siegelP3Rule_cubicWitness :
    ∫ x, siegelP3Rule (fun t : ℝ ↦ t ^ 3 + 2 * t ^ 2 - t + 1) x ∂siegelP3Measure = 10 / 3 := by
  have hae : siegelP3Rule (fun t : ℝ ↦ t ^ 3 + 2 * t ^ 2 - t + 1) =ᵐ[siegelP3Measure]
      fun _ ↦ (10 / 3 : ℝ) := by
    filter_upwards [ae_mem_Ioo_siegelP3Measure] with x hx
    exact siegelP3Rule_cubicWitness_eq hx
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **Cubic zero-variance witness**: $\mathrm{Var}_{\nu_3}[P_3(x^3 + 2x^2 - x + 1)] = 0$. -/
theorem variance_siegelP3Rule_cubicWitness :
    Var[siegelP3Rule (fun t : ℝ ↦ t ^ 3 + 2 * t ^ 2 - t + 1); siegelP3Measure] = 0 := by
  have hdeg :
      (Polynomial.X ^ 3 + Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 -
        Polynomial.X + 1 : ℝ[X]).natDegree ≤ 3 := by
    compute_degree!
  let p : ℝ[X] := Polynomial.X ^ 3 + Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - Polynomial.X + 1
  have heq : (fun t : ℝ ↦ t ^ 3 + 2 * t ^ 2 - t + 1) = fun t ↦ p.eval t := by
    ext t; simp [p]
  rw [heq]
  exact variance_siegelP3Rule_poly p hdeg

/-- Pointwise evaluation of `siegelP3Rule` on the quartic $x^4$ for $x \in (0, 1)$. -/
theorem siegelP3Rule_quarticWitness_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    siegelP3Rule (fun t : ℝ ↦ t ^ 4) x = (2 / 3 : ℝ) * x ^ 2 := by
  rw [siegelP3Rule_def]; field_simp [hx.1.ne']; ring

/-- Exact expectation of `siegelP3Rule` on $x^4$: $\int P_3(x^4)\,d\nu_3 = 2/5$. -/
theorem integral_siegelP3Rule_quarticWitness :
    ∫ x, siegelP3Rule (fun t : ℝ ↦ t ^ 4) x ∂siegelP3Measure = 2 / 5 := by
  rw [integral_siegelP3Rule ((continuous_pow 4).intervalIntegrable (-1) 1), integral_pow]
  norm_num

/-- **Exact quartic variance witness**:
$\mathrm{Var}_{\nu_3}[P_3(x^4)] = \int_0^1 3 x^2 (\frac{2}{3} x^2 - \frac{2}{5})^2\,dx =
\frac{16}{525}$. -/
theorem variance_siegelP3Rule_quarticWitness :
    Var[siegelP3Rule (fun t : ℝ ↦ t ^ 4); siegelP3Measure] = 16 / 525 := by
  have haem : AEMeasurable (siegelP3Rule (fun t : ℝ ↦ t ^ 4)) siegelP3Measure :=
    (aemeasurable_siegelP3Rule_of_contDiffOn (contDiff_id.pow 4).contDiffOn).aemeasurable
  have hae : (fun x ↦ (siegelP3Rule (fun t : ℝ ↦ t ^ 4) x -
      ∫ y, siegelP3Rule (fun t : ℝ ↦ t ^ 4) y ∂siegelP3Measure) ^ 2) =ᵐ[siegelP3Measure]
      fun x ↦ ((2 / 3 : ℝ) * x ^ 2 - 2 / 5) ^ 2 := by
    filter_upwards [ae_mem_Ioo_siegelP3Measure] with x hx
    rw [siegelP3Rule_quarticWitness_eq hx, integral_siegelP3Rule_quarticWitness]
  rw [variance_eq_integral haem, integral_congr_ae hae, integral_siegelP3Measure]
  let F : ℝ → ℝ := fun x ↦ (4 / 21 : ℝ) * x ^ 7 - (8 / 25 : ℝ) * x ^ 5 + (4 / 25 : ℝ) * x ^ 3
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((3 * x ^ 2) * ((2 / 3 : ℝ) * x ^ 2 - 2 / 5) ^ 2) x := by
    intro x _
    have h1 := ((hasDerivAt_pow 7 x).const_mul (4 / 21 : ℝ)).fun_sub
      ((hasDerivAt_pow 5 x).const_mul (8 / 25 : ℝ))
    have h2 := h1.fun_add ((hasDerivAt_pow 3 x).const_mul (4 / 25 : ℝ))
    convert h2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun x : ℝ ↦
      (3 * x ^ 2) * ((2 / 3 : ℝ) * x ^ 2 - 2 / 5) ^ 2).intervalIntegrable 0 1)]
  norm_num [F]

/-- Strict positivity of the $P_3$ variance on $x^4$: $0 < \mathrm{Var}_{\nu_3}[P_3(x^4)]$. -/
theorem variance_siegelP3Rule_quarticWitness_pos :
    0 < Var[siegelP3Rule (fun t : ℝ ↦ t ^ 4); siegelP3Measure] := by
  rw [variance_siegelP3Rule_quarticWitness]; norm_num

/-- **Composite $P_3$ product-space expectation witness** for $x^4$ on $[0, 1]$ ($K \ge 1$):
$\mathbb{E}[\widehat{I}_{P_3, K}(x^4, 0, 1)] = 1/5$. -/
theorem compositeSiegelP3_quartic_witness_integral {K : ℕ} (hK : 1 ≤ K) :
    let P : Measure (Fin K → ℝ) := Measure.pi fun _ ↦ siegelP3Measure
    ∫ ω, compositeSiegelP3Estimator (fun x : ℝ ↦ x ^ 4) 0 1 K (fun k ω ↦ ω k) ω ∂P = 1 / 5 := by
  intro P
  have hY (k : Fin K) : HasLaw (fun ω : Fin K → ℝ ↦ ω k) siegelP3Measure P :=
    (measurePreserving_eval (fun _ : Fin K ↦ siegelP3Measure) k).hasLaw
  rw [integral_compositeSiegelP3Estimator zero_le_one hK
    ((continuous_pow 4).intervalIntegrable 0 1) hY, integral_pow]
  norm_num

/-- **Composite $P_3$ product-space variance scaling witness** for $x^4$ on $[0, 1]$ ($K \ge 1$):
$\mathrm{Var}[\widehat{I}_{P_3, K}(x^4, 0, 1)] \le \frac{1}{5376} K^{-9}$. -/
theorem compositeSiegelP3_quartic_witness_variance_le {K : ℕ} (hK : 1 ≤ K) :
    let P : Measure (Fin K → ℝ) := Measure.pi fun _ ↦ siegelP3Measure
    Var[compositeSiegelP3Estimator (fun x : ℝ ↦ x ^ 4) 0 1 K (fun k ω ↦ ω k); P] ≤
      (1 / 5376 : ℝ) * ((K : ℝ) ^ (-9 : ℤ)) := by
  intro P
  have hY (k : Fin K) : HasLaw (fun ω : Fin K → ℝ ↦ ω k) siegelP3Measure P :=
    (measurePreserving_eval (fun _ : Fin K ↦ siegelP3Measure) k).hasLaw
  have hindep : Pairwise fun k₁ k₂ ↦
      IndepFun (fun ω : Fin K → ℝ ↦ ω k₁) (fun ω : Fin K → ℝ ↦ ω k₂) P := by
    have hi := iIndepFun_pi (μ := fun _ : Fin K ↦ siegelP3Measure)
      (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
    intro k₁ k₂ hk; exact hi.indepFun hk
  have h4 : ∀ t ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 4 (fun x : ℝ ↦ x ^ 4) t| ≤ 24 := by
    intro t _
    rw [show (fun x : ℝ ↦ x ^ 4) = (· ^ 4) from rfl, iteratedDeriv_pow]
    norm_num
  have h := variance_compositeSiegelP3Estimator_le zero_le_one hK
    (contDiff_id.pow 4).contDiffOn h4 hY hindep
  have heq : (1 / 3096576 : ℝ) * (24 : ℝ) ^ 2 * (1 - 0) ^ 10 * ((K : ℝ) ^ (-9 : ℤ)) =
      (1 / 5376 : ℝ) * ((K : ℝ) ^ (-9 : ℤ)) := by norm_num
  exact h.trans_eq heq

end P3Witnesses

end PaperLib.Quadrature
