module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import PaperLib.Analysis.Approximation.SamplingWidths
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import PaperLib.Analysis.OrthogonalPolynomials.LegendreTriple

import Mathlib.Algebra.Polynomial.Derivative

/-!
# Legendre Polynomials on $[-1, 1]$ and Exact Christoffel Function Identities

This module bridges the canonical classical Legendre polynomials `PaperLib.Polynomial.legendre`
and orthonormal Legendre polynomials `Polynomial.orthonormalLegendre` onto `ℝ[X]` and $[-1, 1]$,
recording Rodrigues' formula, Legendre's differential equation, Bonnet's three-term recurrence,
Szegő's uniform bound $|P_n(x)| \le 1$, $L_2([-1, 1])$ orthonormality of
$L_k(x) = \sqrt{(2k+1)/2} \, P_k(x)$, and the exact Christoffel constant $\Lambda_m^2 = m^2 / 2$
under standard Lean axioms.

## Main definitions

* `PaperLib.OrthogonalPolynomials.legendrePoly`: the degree-$n$ Legendre polynomial $P_n \in
  \mathbb{R}[X]$ obtained by mapping `PaperLib.Polynomial.legendre n` along `algebraMap ℚ ℝ`.
* `PaperLib.OrthogonalPolynomials.normalizedLegendre`: the $L_2([-1, 1])$-normalized Legendre
  system $L_k \colon [-1, 1] \to \mathbb{C}$, $L_k(x) = \sqrt{(2k+1)/2} \, P_k(x)$, defined via
  `Polynomial.orthonormalLegendre`.

## Main results

* `PaperLib.OrthogonalPolynomials.rodrigues_legendrePoly`: Rodrigues' formula
  $2^n n! \, P_n = \frac{\mathrm{d}^n}{\mathrm{d}X^n} (X^2 - 1)^n$.
* `PaperLib.OrthogonalPolynomials.legendre_differential_eq`: Legendre's differential equation
  $((1 - X^2) P_n')' + n(n+1) P_n = 0$.
* `PaperLib.OrthogonalPolynomials.abs_eval_legendrePoly_le_one`: uniform bound $|P_n(x)| \le 1$
  for all $x \in [-1, 1]$.
* `PaperLib.OrthogonalPolynomials.integral_legendrePoly_mul_eq_zero` and
  `PaperLib.OrthogonalPolynomials.integral_legendrePoly_sq`: orthogonality and squared $L_2$ norm
  $\int_{-1}^1 P_n(x)^2 \, \mathrm{d}x = 2 / (2n + 1)$.
* `PaperLib.OrthogonalPolynomials.orthonormal_normalizedLegendre`: orthonormality of
  `normalizedLegendre` in $L_2([-1, 1])$.
* `PaperLib.OrthogonalPolynomials.eChristoffel_sq_normalizedLegendre`: exact Christoffel identity
  $\Lambda(\mathrm{span}\{L_0, \dots, L_{m-1}\})^2 = m^2 / 2$ on $[-1, 1]$.

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., American Mathematical Society Colloquium
  Publications, Vol. 23, Providence, RI, 1975, ISBN 978-0-8218-1023-1.
* C. Bernardi and Y. Maday, *Polynomial interpolation results in Sobolev spaces*, J. Comput. Appl.
  Math. **43** (1992), 53–80, `doi:10.1016/0377-0427(92)90259-Z`.
* Siamak Noorbaloochi, Glen Meeden, *Unbiasedness and Bayes Estimation*, arXiv:1512.03508 (2015)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Polynomial MeasureTheory Filter Set PaperLib.Approximation
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace PaperLib.OrthogonalPolynomials

/-! ### 1. Classical Legendre polynomials and Rodrigues' formula -/

/-- The classical degree-`n` Legendre polynomial $P_n \in \mathbb{R}[X]$ on $[-1, 1]$, defined by
scalar extension of `PaperLib.Polynomial.legendre n` along `algebraMap ℚ ℝ`. -/
@[expose]
def legendrePoly (n : ℕ) : ℝ[X] :=
  (PaperLib.Polynomial.legendre n).map (algebraMap ℚ ℝ)

/-- Evaluation at the right endpoint: $P_n(1) = 1$ for all $n \in \mathbb{N}$. -/
@[simp]
theorem legendrePoly_eval_one (n : ℕ) : (legendrePoly n).eval 1 = 1 := by
  rw [legendrePoly, eval_map, ← aeval_def, PaperLib.Polynomial.aeval_one_legendre]

/-- Evaluation at the left endpoint: $P_n(-1) = (-1)^n$ for all $n \in \mathbb{N}$. -/
@[simp]
theorem legendrePoly_eval_neg_one (n : ℕ) : (legendrePoly n).eval (-1) = (-1 : ℝ) ^ n := by
  rw [legendrePoly, eval_map, ← aeval_def, PaperLib.Polynomial.aeval_neg_one_legendre]

@[simp]
theorem legendrePoly_zero : legendrePoly 0 = 1 := by
  rw [legendrePoly, PaperLib.Polynomial.legendre_zero, Polynomial.map_one]

/-- The degree of `legendrePoly n` is `n`. -/
@[simp]
theorem natDegree_legendrePoly (n : ℕ) : (legendrePoly n).natDegree = n :=
  PaperLib.Polynomial.natDegree_map_legendre n

@[simp]
theorem legendrePoly_one : legendrePoly 1 = X := by
  rw [legendrePoly, PaperLib.Polynomial.legendre_one, Polynomial.map_X]

/-- **Rodrigues' formula** for `legendrePoly`:
`2^n * n! * P_n(X) = derivative^[n] ((X^2 - 1)^n)`. -/
theorem rodrigues_legendrePoly (n : ℕ) :
    C ((2 : ℝ) ^ n * (n.factorial : ℝ)) * legendrePoly n =
      derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ n) := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (PaperLib.Polynomial.rodrigues_legendre n)
  simpa [legendrePoly, ← iterate_derivative_map] using h

/-! ### 2. Legendre's differential equation, Bonnet recurrence, and uniform bound -/

/-- **Legendre's differential equation**:
`((1 - X^2) * P_n')' + n * (n + 1) * P_n = 0` in `ℝ[X]`. -/
theorem legendre_differential_eq (n : ℕ) :
    derivative ((1 - X ^ 2) * derivative (legendrePoly n)) +
      C ((n : ℝ) * (n + 1)) * legendrePoly n = 0 := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (PaperLib.Polynomial.legendre_ode n)
  simpa [legendrePoly, ← derivative_map] using h

/-- Differential recurrence `(n + 1) * (P_{n+1} - X * P_n) = (X^2 - 1) * P_n'`. -/
theorem succ_mul_legendrePoly_sub_X_mul (n : ℕ) :
    C ((n + 1 : ℕ) : ℝ) * (legendrePoly (n + 1) - X * legendrePoly n) =
      (X ^ 2 - 1) * derivative (legendrePoly n) := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℝ))
    (PaperLib.Polynomial.sub_one_mul_derivative_legendre n)
  simpa [legendrePoly, ← derivative_map] using h.symm

/-- **Bonnet's three-term recurrence** for Legendre polynomials:
`(n + 2) * P_{n+2} + (n + 1) * P_n = (2n + 3) * X * P_{n+1}`. -/
theorem bonnet_recurrence_legendrePoly (n : ℕ) :
    C ((n + 2 : ℕ) : ℝ) * legendrePoly (n + 2) +
      C ((n + 1 : ℕ) : ℝ) * legendrePoly n =
      C (2 * (n : ℝ) + 3) * X * legendrePoly (n + 1) := by
  have h := PaperLib.Polynomial.map_legendre_mul_add_two (R := ℝ) n
  dsimp only [legendrePoly]
  push_cast at h ⊢
  linear_combination h

/-- **Szegő's uniform bound**: for every $n \in \mathbb{N}$ and every $x \in [-1, 1]$,
`|(legendrePoly n).eval x| ≤ 1`. -/
theorem abs_eval_legendrePoly_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(legendrePoly n).eval x| ≤ 1 := by
  rw [legendrePoly, eval_map, ← aeval_def]
  exact Polynomial.abs_aeval_legendre_le_one n hx

/-! ### 3. Orthogonality, squared $L_2$ norm, and exact Christoffel constant -/

private lemma integral_orthonormalLegendre_mul_eq_scaled (m n : ℕ) :
    Real.sqrt ((2 * (m : ℝ) + 1) / 2) * Real.sqrt ((2 * (n : ℝ) + 1) / 2) *
      (∫ x in (-1 : ℝ)..1, (legendrePoly m).eval x * (legendrePoly n).eval x) =
      if m = n then 1 else 0 := by
  have hfun : (fun x : ℝ ↦
        (Polynomial.orthonormalLegendre m).eval x * (Polynomial.orthonormalLegendre n).eval x) =
      fun x : ℝ ↦
        (Real.sqrt ((2 * (m : ℝ) + 1) / 2) * Real.sqrt ((2 * (n : ℝ) + 1) / 2)) *
          ((legendrePoly m).eval x * (legendrePoly n).eval x) := by
    ext x
    simp only [Polynomial.eval_orthonormalLegendre, legendrePoly, eval_map, ← aeval_def]
    ring
  rw [← Polynomial.integral_orthonormalLegendre_mul m n, hfun,
    intervalIntegral.integral_const_mul]

/-- Sturm–Liouville orthogonality of Legendre polynomials on `[-1, 1]`:
for `m ≠ n`, `∫ x in (-1)..1, P_m(x) * P_n(x) = 0`. -/
theorem integral_legendrePoly_mul_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in (-1 : ℝ)..1, (legendrePoly m).eval x * (legendrePoly n).eval x = 0 := by
  have h := integral_orthonormalLegendre_mul_eq_scaled m n
  rw [ite_eq_right (fun heq ↦ hmn heq)] at h
  have hc : Real.sqrt ((2 * (m : ℝ) + 1) / 2) * Real.sqrt ((2 * (n : ℝ) + 1) / 2) ≠ 0 := by
    positivity
  exact (mul_eq_zero.mp h).resolve_left hc

/-- Exact squared $L_2([-1, 1])$ norm of `legendrePoly n`:
`∫ x in (-1)..1, P_n(x)^2 = 2 / (2n + 1)`. -/
theorem integral_legendrePoly_sq (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendrePoly n).eval x ^ 2 = 2 / (2 * (n : ℝ) + 1) := by
  have h := integral_orthonormalLegendre_mul_eq_scaled n n
  simp only [↓reduceIte, ← sq ((legendrePoly n).eval _)] at h
  have hnn : 0 ≤ (2 * (n : ℝ) + 1) / 2 := by positivity
  have hpos : (2 * (n : ℝ) + 1) / 2 ≠ 0 := by positivity
  rw [Real.mul_self_sqrt hnn] at h
  exact eq_div_of_mul_eq (by positivity) (by linear_combination 2 * h)

/-- The $L_2([-1, 1])$-normalized complex-valued Legendre basis function
$L_k(x) = \sqrt{(2k + 1) / 2} \, P_k(x)$ on `Set.Icc (-1 : ℝ) 1`, defined via
`Polynomial.orthonormalLegendre`. -/
@[expose]
def normalizedLegendre (k : ℕ) (x : Set.Icc (-1 : ℝ) 1) : ℂ :=
  (((Polynomial.orthonormalLegendre k).eval x.val : ℝ) : ℂ)

/-- Pointwise bound `‖normalizedLegendre k x‖ ^ 2 ≤ (2k + 1) / 2` on `[-1, 1]`, with equality at
`x = 1`. -/
theorem norm_sq_normalizedLegendre_le (k : ℕ) (x : Set.Icc (-1 : ℝ) 1) :
    ‖normalizedLegendre k x‖ ^ 2 ≤ (2 * (k : ℝ) + 1) / 2 := by
  have hnn : 0 ≤ (2 * (k : ℝ) + 1) / 2 := by positivity
  rw [normalizedLegendre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have habs := Polynomial.abs_eval_orthonormalLegendre_le k x.property
  have hsq : (Polynomial.orthonormalLegendre k).eval x.val ^ 2 ≤
      Real.sqrt ((2 * (k : ℝ) + 1) / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rwa [Real.sq_sqrt hnn] at hsq

/-- At the right endpoint `x = 1`, `‖normalizedLegendre k ⟨1, _⟩‖ ^ 2 = (2k + 1) / 2`. -/
@[simp]
theorem norm_sq_normalizedLegendre_one (k : ℕ) :
    ‖normalizedLegendre k ⟨1, by norm_num⟩‖ ^ 2 = (2 * (k : ℝ) + 1) / 2 := by
  have hnn : 0 ≤ (2 * (k : ℝ) + 1) / 2 := by positivity
  rw [normalizedLegendre, Complex.norm_real, Polynomial.eval_one_orthonormalLegendre,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnn]

/-- Restricted Lebesgue measure `Measure.comap Subtype.val volume` on `Set.Icc (-1 : ℝ) 1`. -/
@[expose]
def legendreIntervalMeasure : Measure (Set.Icc (-1 : ℝ) 1) :=
  Measure.comap Subtype.val (volume : Measure ℝ)

/-- `legendreIntervalMeasure` has finite total mass `2` on `Set.Icc (-1 : ℝ) 1`. -/
instance isFiniteMeasure_legendreIntervalMeasure : IsFiniteMeasure legendreIntervalMeasure := by
  refine ⟨?_⟩
  rw [legendreIntervalMeasure, Measure.comap_apply _ Subtype.val_injective
    (fun s hs ↦ (MeasurableEmbedding.subtypeVal measurableSet_Icc).measurableSet_image' hs) _
    MeasurableSet.univ, Subtype.coe_image_univ]
  exact measure_Icc_lt_top

/-- Each `normalizedLegendre k` belongs to $L_2([-1, 1])$ with respect to
`legendreIntervalMeasure`. -/
theorem memLp_normalizedLegendre (k : ℕ) :
    MemLp (normalizedLegendre k) 2 legendreIntervalMeasure := by
  have hcont : Continuous (normalizedLegendre k) := by
    unfold normalizedLegendre
    fun_prop
  exact MemLp.of_bound hcont.aestronglyMeasurable (Real.sqrt ((2 * (k : ℝ) + 1) / 2))
    (Eventually.of_forall fun x ↦ by
      have hsq := norm_sq_normalizedLegendre_le k x
      exact Real.le_sqrt_of_sq_le hsq)

/-- Orthonormality of `(normalizedLegendre k)_{k ∈ ℕ}` in $L_2([-1, 1])$. -/
theorem orthonormal_normalizedLegendre :
    Orthonormal ℂ fun k : ℕ ↦ (memLp_normalizedLegendre k).toLp (normalizedLegendre k) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  let f_ij : Set.Icc (-1 : ℝ) 1 → ℝ := fun x ↦
    (Polynomial.orthonormalLegendre i).eval x.val * (Polynomial.orthonormalLegendre j).eval x.val
  have hae : (fun x : Set.Icc (-1 : ℝ) 1 ↦
      ⟪(memLp_normalizedLegendre i).toLp (normalizedLegendre i) x,
        (memLp_normalizedLegendre j).toLp (normalizedLegendre j) x⟫_ℂ) =ᵐ[legendreIntervalMeasure]
      fun x : Set.Icc (-1 : ℝ) 1 ↦ (f_ij x : ℂ) := by
    filter_upwards [(memLp_normalizedLegendre i).coeFn_toLp,
      (memLp_normalizedLegendre j).coeFn_toLp] with x hxi hxj
    rw [hxi, hxj]
    have hreal : ∀ a b : ℝ, ⟪(a : ℂ), (b : ℂ)⟫_ℂ = ((a * b : ℝ) : ℂ) :=
      fun a b ↦ by simp [mul_comm]
    rw [normalizedLegendre, normalizedLegendre, hreal]
  rw [integral_congr_ae hae, integral_complex_ofReal]
  dsimp only [f_ij]
  have hsub_int : ∫ x : Set.Icc (-1 : ℝ) 1,
      (Polynomial.orthonormalLegendre i).eval x.val *
        (Polynomial.orthonormalLegendre j).eval x.val ∂legendreIntervalMeasure =
      ∫ t in (-1 : ℝ)..1,
        (Polynomial.orthonormalLegendre i).eval t *
          (Polynomial.orthonormalLegendre j).eval t := by
    rw [legendreIntervalMeasure,
      MeasureTheory.integral_subtype_comap measurableSet_Icc
        (fun t : ℝ ↦ (Polynomial.orthonormalLegendre i).eval t *
          (Polynomial.orthonormalLegendre j).eval t),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [hsub_int, Polynomial.integral_orthonormalLegendre_mul i j]
  split_ifs <;> simp

/-- Sum of squared norms at `x = 1`: $\sum_{k=0}^{m-1} (2k + 1) / 2 = m^2 / 2$. -/
theorem sum_legendre_weights (m : ℕ) :
    (∑ k : Fin m, (2 * (k.val : ℝ) + 1) / 2) = (m : ℝ) ^ 2 / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- **Exact Christoffel constant for Legendre polynomials on $[-1, 1]$**:
for every $m \in \mathbb{N}$,
`eChristoffel (span {L_0, …, L_{m-1}}) legendreIntervalMeasure ^ 2 = ENNReal.ofReal (m^2 / 2)`. -/
theorem eChristoffel_sq_normalizedLegendre (m : ℕ) :
    eChristoffel (Submodule.span ℂ (Set.range fun k : Fin m ↦ normalizedLegendre k.val))
      legendreIntervalMeasure ^ 2 =
      ENNReal.ofReal ((m : ℝ) ^ 2 / 2) := by
  have horth_m : Orthonormal ℂ fun k : Fin m ↦
      (memLp_normalizedLegendre k.val).toLp (normalizedLegendre k.val) :=
    orthonormal_normalizedLegendre.comp (fun k : Fin m ↦ k.val) (fun _ _ h ↦ Fin.ext h)
  rw [eChristoffel_sq_eq_eLpNorm_sum_norm_sq
      (fun k : Fin m ↦ memLp_normalizedLegendre k.val) horth_m]
  rcases eq_or_ne m 0 with rfl | hmnz
  · simp
  set g : Set.Icc (-1 : ℝ) 1 → ℝ := fun x ↦ ∑ k : Fin m, ‖normalizedLegendre k.val x‖ ^ 2
  have hg_cont : Continuous g := by
    unfold g normalizedLegendre
    fun_prop
  apply le_antisymm
  · rw [eLpNorm_exponent_top hg_cont.aestronglyMeasurable, eLpNormEssSup]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun x ↦ ?_)
    have hx_le : g x ≤ (m : ℝ) ^ 2 / 2 := by
      calc
        g x ≤ ∑ k : Fin m, (2 * (k.val : ℝ) + 1) / 2 :=
          Finset.sum_le_sum fun k _ ↦ norm_sq_normalizedLegendre_le k.val x
        _ = (m : ℝ) ^ 2 / 2 := sum_legendre_weights m
    have hnn : 0 ≤ g x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change ‖g x‖ₑ ≤ ENNReal.ofReal ((m : ℝ) ^ 2 / 2)
    rw [← ofReal_norm (g x), Real.norm_of_nonneg hnn]
    exact ENNReal.ofReal_le_ofReal hx_le
  · rw [eLpNorm_exponent_top hg_cont.aestronglyMeasurable]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let x₁ : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
    have hg1 : g x₁ = (m : ℝ) ^ 2 / 2 := by
      simp [g, x₁, norm_sq_normalizedLegendre_one, sum_legendre_weights]
    have hopen : IsOpen {x : Set.Icc (-1 : ℝ) 1 | (m : ℝ) ^ 2 / 2 - (ε : ℝ) < g x} :=
      isOpen_lt continuous_const hg_cont
    have hx₁_mem : x₁ ∈ {x : Set.Icc (-1 : ℝ) 1 | (m : ℝ) ^ 2 / 2 - (ε : ℝ) < g x} := by
      change (m : ℝ) ^ 2 / 2 - (ε : ℝ) < g x₁
      rw [hg1]
      have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
      linarith
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨δ, hδ_pos, hball⟩ := hopen x₁ hx₁_mem
    let r := min (δ / 2) 1
    have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
    have hr_le1 : r ≤ 1 := min_le_right _ _
    let U : Set (Set.Icc (-1 : ℝ) 1) := Subtype.val ⁻¹' Set.Ioo (1 - r) 1
    have hU_sub : U ⊆ Metric.ball x₁ δ := by
      intro x hx
      rw [Set.mem_preimage, Set.mem_Ioo] at hx
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hr_lt : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      constructor <;> linarith
    have hU_meas_pos : 0 < legendreIntervalMeasure U := by
      have hsub_eq : Subtype.val '' U = Set.Ioo (1 - r) 1 := by
        ext t
        simp only [U, Set.mem_image, Set.mem_preimage, Set.mem_Ioo, Subtype.exists]
        constructor
        · rintro ⟨_, _, ht, rfl⟩; exact ht
        · intro ht
          exact ⟨t, ⟨by linarith [ht.1, hr_le1], ht.2.le⟩, ht, rfl⟩
      rw [legendreIntervalMeasure, Measure.comap_apply _ Subtype.val_injective
        (fun s hs ↦ (MeasurableEmbedding.subtypeVal measurableSet_Icc).measurableSet_image' hs)
        _ (measurableSet_Ioo.preimage measurable_subtypeVal), hsub_eq, Real.volume_Ioo]
      simp [hr_pos]
    have hle_ess : ENNReal.ofReal ((m : ℝ) ^ 2 / 2 - (ε : ℝ)) ≤
        eLpNormEssSup g legendreIntervalMeasure := by
      by_contra hlt
      push Not at hlt
      have hae := eNorm_ae_le_eLpNormEssSup g legendreIntervalMeasure
      have hU_null : legendreIntervalMeasure
          {x | eLpNormEssSup g legendreIntervalMeasure < ‖g x‖ₑ} = 0 := by
        rw [ae_iff] at hae
        convert hae using 2
        ext x; simp
      have hU_in : U ⊆ {x | eLpNormEssSup g legendreIntervalMeasure < ‖g x‖ₑ} := by
        intro x hx
        have hxg : (m : ℝ) ^ 2 / 2 - (ε : ℝ) < g x := hball (hU_sub hx)
        change eLpNormEssSup g legendreIntervalMeasure < ‖g x‖ₑ
        refine lt_of_lt_of_le hlt ?_
        have hnn : 0 ≤ g x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [← ofReal_norm (g x), Real.norm_of_nonneg hnn]
        exact ENNReal.ofReal_le_ofReal hxg.le
      exact hU_meas_pos.ne' (measure_mono_null hU_in hU_null)
    have hsub_add : ENNReal.ofReal ((m : ℝ) ^ 2 / 2) ≤
        ENNReal.ofReal ((m : ℝ) ^ 2 / 2 - (ε : ℝ)) + (ε : ℝ≥0∞) := by
      have h1 : (m : ℝ) ^ 2 / 2 = ((m : ℝ) ^ 2 / 2 - (ε : ℝ)) + (ε : ℝ) := by ring
      conv_lhs => rw [h1]
      refine ENNReal.ofReal_add_le.trans ?_
      simp
    exact hsub_add.trans (by gcongr)

end PaperLib.OrthogonalPolynomials
