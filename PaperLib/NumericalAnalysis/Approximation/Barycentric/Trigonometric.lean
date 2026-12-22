module

public import PaperLib.NumericalAnalysis.Approximation.Barycentric.TrigonometricIdentities
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Trigonometric Barycentric Interpolation on Equispaced Nodes

This module develops Henrici's $2\pi$-periodic trigonometric barycentric interpolant together with
$\pi$-periodic, $\pi$-antiperiodic, and combined block-mirror-centrosymmetric longitude
barycentric evaluators on shifted equispaced grids $\phi_k = \phi_0 + \pi k / m$.

## Main declarations

* `Trigonometric.piPeriodicBarycentricEval`, `Trigonometric.piAntiperiodicBarycentricEval`,
  `Trigonometric.bmcLongitudeEval`, `Trigonometric.henriciBarycentricEval`: trigonometric
  barycentric evaluators in any real vector space `[AddCommGroup E] [Module ℝ E]`.
* `Trigonometric.piPeriodicCardinalBasis`, `Trigonometric.piAntiperiodicCardinalBasis`:
  explicit $C^\infty$ trigonometric polynomial cardinal basis functions.
* `Trigonometric.piPeriodicBarycentricEval_eq_sum_cardinalBasis`,
  `Trigonometric.piAntiperiodicBarycentricEval_eq_sum_cardinalBasis`: closed-form representation
  of the barycentric evaluators for all $\phi \in \mathbb{R}$.
* `Trigonometric.piPeriodicBarycentricEval_node`,
  `Trigonometric.piAntiperiodicBarycentricEval_node`,
  `Trigonometric.piPeriodicBarycentricEval_periodic`,
  `Trigonometric.piAntiperiodicBarycentricEval_add_pi`,
  `Trigonometric.piPeriodicBarycentricEval_const`,
  `Trigonometric.contDiff_piPeriodicBarycentricEval`,
  `Trigonometric.contDiff_piAntiperiodicBarycentricEval`,
  `Trigonometric.contDiff_bmcLongitudeEval`,
  `Trigonometric.tendsto_piPeriodicBarycentricEval_node`,
  `Trigonometric.tendsto_piAntiperiodicBarycentricEval_node`,
  `Trigonometric.henriciBarycentricEval_eq_bmcLongitudeEval`:
  interpolation, periodicity/antiperiodicity, constant reproduction, $C^\infty$ smoothness,
  removable-singularity limits, and the exact Henrici parity decomposition.

## References

* Michael Chiwere, Grady B. Wright, *Barycentric interpolation formulas for the sphere and the
  disk*, arXiv:2410.05439 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Trigonometric

section Evaluators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Barycentric trigonometric evaluator for a $\pi$-periodic function sampled at the $m$ shifted
equispaced nodes `equispacedNode m φ₀`: uses $\cot(\phi - \phi_k)$ weights when $m$ is even and
$\csc(\phi - \phi_k)$ weights when $m$ is odd, returning `f k` whenever
$\sin(\phi - \phi_k) = 0$. -/
noncomputable def piPeriodicBarycentricEval (m : ℕ) (φ₀ : ℝ) (f : Fin m → E) (φ : ℝ) : E := by
  classical
  exact
    if h : ∃ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) = 0 then f h.choose
    else if Even m then
      (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k))⁻¹ •
        ∑ k : Fin m, ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k)) • f k
    else
      (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹)⁻¹ •
        ∑ k : Fin m, ((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) • f k

/-- Definitional unfolding of `Trigonometric.piPeriodicBarycentricEval`. -/
theorem piPeriodicBarycentricEval_def (m : ℕ) (φ₀ : ℝ) (f : Fin m → E) (φ : ℝ) :
    piPeriodicBarycentricEval m φ₀ f φ =
      if h : ∃ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) = 0 then f h.choose
      else if Even m then
        (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k))⁻¹ •
          ∑ k : Fin m, ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k)) • f k
      else
        (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹)⁻¹ •
          ∑ k : Fin m, ((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) • f k := by
  classical
  rfl

/-- Barycentric trigonometric evaluator for a $\pi$-antiperiodic function sampled at the $m$ shifted
equispaced nodes `equispacedNode m φ₀`: uses $\csc$ numerator / $\cot$ denominator when $m$ is even,
and $\cot$ numerator / $\csc$ denominator when $m$ is odd, returning
$\cos(\phi - \phi_k) \cdot f_k$ whenever $\sin(\phi - \phi_k) = 0$. -/
noncomputable def piAntiperiodicBarycentricEval (m : ℕ) (φ₀ : ℝ) (f : Fin m → E) (φ : ℝ) : E := by
  classical
  exact
    if h : ∃ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) = 0 then
      Real.cos (φ - equispacedNode m φ₀ h.choose) • f h.choose
    else if Even m then
      (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k))⁻¹ •
        ∑ k : Fin m, ((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) • f k
    else
      (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹)⁻¹ •
        ∑ k : Fin m, ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k)) • f k

/-- Definitional unfolding of `Trigonometric.piAntiperiodicBarycentricEval`. -/
theorem piAntiperiodicBarycentricEval_def (m : ℕ) (φ₀ : ℝ) (f : Fin m → E) (φ : ℝ) :
    piAntiperiodicBarycentricEval m φ₀ f φ =
      if h : ∃ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) = 0 then
        Real.cos (φ - equispacedNode m φ₀ h.choose) • f h.choose
      else if Even m then
        (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k))⁻¹ •
          ∑ k : Fin m, ((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) • f k
      else
        (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹)⁻¹ •
          ∑ k : Fin m, ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k)) • f k := by
  classical
  rfl

/-- Combined block-mirror-centrosymmetric longitude evaluator summing the $\pi$-periodic
component `uEven` and the $\pi$-antiperiodic component `uOdd`. -/
noncomputable def bmcLongitudeEval (m : ℕ) (φ₀ : ℝ) (uEven uOdd : Fin m → E) (φ : ℝ) : E :=
  piPeriodicBarycentricEval m φ₀ uEven φ + piAntiperiodicBarycentricEval m φ₀ uOdd φ

/-- Definitional unfolding of `Trigonometric.bmcLongitudeEval`. -/
theorem bmcLongitudeEval_def (m : ℕ) (φ₀ : ℝ) (uEven uOdd : Fin m → E) (φ : ℝ) :
    bmcLongitudeEval m φ₀ uEven uOdd φ =
      piPeriodicBarycentricEval m φ₀ uEven φ + piAntiperiodicBarycentricEval m φ₀ uOdd φ :=
  rfl

/-- Henrici's $2\pi$-periodic trigonometric barycentric evaluator on the $2m$ shifted equispaced
nodes `equispacedTwoPiNode m φ₀`. -/
noncomputable def henriciBarycentricEval (m : ℕ) (φ₀ : ℝ) (f : Fin (2 * m) → E) (φ : ℝ) : E := by
  classical
  exact
    if h : ∃ k : Fin (2 * m), Real.sin ((φ - equispacedTwoPiNode m φ₀ k) / 2) = 0 then f h.choose
    else
      (∑ k : Fin (2 * m),
          (-1 : ℝ) ^ (k : ℕ) * Real.cot ((φ - equispacedTwoPiNode m φ₀ k) / 2))⁻¹ •
        ∑ k : Fin (2 * m),
          ((-1 : ℝ) ^ (k : ℕ) * Real.cot ((φ - equispacedTwoPiNode m φ₀ k) / 2)) • f k

/-- Definitional unfolding of `Trigonometric.henriciBarycentricEval`. -/
theorem henriciBarycentricEval_def (m : ℕ) (φ₀ : ℝ) (f : Fin (2 * m) → E) (φ : ℝ) :
    henriciBarycentricEval m φ₀ f φ =
      if h : ∃ k : Fin (2 * m), Real.sin ((φ - equispacedTwoPiNode m φ₀ k) / 2) = 0 then
        f h.choose
      else
        (∑ k : Fin (2 * m),
            (-1 : ℝ) ^ (k : ℕ) * Real.cot ((φ - equispacedTwoPiNode m φ₀ k) / 2))⁻¹ •
          ∑ k : Fin (2 * m),
            ((-1 : ℝ) ^ (k : ℕ) * Real.cot ((φ - equispacedTwoPiNode m φ₀ k) / 2)) • f k := by
  classical
  rfl

/-- Away from the $\pi$-grid nodes, `Trigonometric.bmcLongitudeEval` collapses into the
single-denominator barycentric longitude formula combining $\cot$ and $\csc$ weights. -/
theorem bmcLongitudeEval_of_forall_sin_ne_zero (m : ℕ) (φ₀ : ℝ) (uEven uOdd : Fin m → E)
    {φ : ℝ} (hφ : ∀ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) ≠ 0) :
    bmcLongitudeEval m φ₀ uEven uOdd φ =
      if Even m then
        (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k))⁻¹ •
          ∑ k : Fin m,
            (((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k)) • uEven k +
              ((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) • uOdd k)
      else
        (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹)⁻¹ •
          ∑ k : Fin m,
            (((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) • uEven k +
              ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k)) • uOdd k) := by
  classical
  have hno : ¬∃ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) = 0 := by
    rintro ⟨k, hk⟩
    exact hφ k hk
  simp only [bmcLongitudeEval_def, piPeriodicBarycentricEval_def, piAntiperiodicBarycentricEval_def,
    hno, ↓reduceDIte]
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte, ← smul_add, Finset.sum_add_distrib]
  · simp only [hm, ↓reduceIte, ← smul_add, Finset.sum_add_distrib]

end Evaluators

section CardinalBasis

/-- Explicit $C^\infty$ $\pi$-periodic trigonometric polynomial cardinal basis function at node $k$:
for even $m = 2r$,
$\frac{1}{m}\left(1 + \cos(m(\phi - \phi_k)) + 2\sum_{j=1}^{r-1} \cos(2j(\phi - \phi_k))\right)$,
and for odd $m = 2r + 1$,
$\frac{1}{m}\left(1 + 2\sum_{j=1}^{r} \cos(2j(\phi - \phi_k))\right)$. -/
noncomputable def piPeriodicCardinalBasis (m : ℕ) (φ₀ : ℝ) (k : Fin m) (φ : ℝ) : ℝ :=
  if Even m then
    (m : ℝ)⁻¹ * (1 + Real.cos ((m : ℝ) * (φ - equispacedNode m φ₀ k)) +
      2 * ∑ j ∈ Finset.Ico 1 (m / 2), Real.cos (2 * (j : ℝ) * (φ - equispacedNode m φ₀ k)))
  else
    (m : ℝ)⁻¹ * (1 +
      2 * ∑ j ∈ Finset.Ico 1 (m / 2 + 1), Real.cos (2 * (j : ℝ) * (φ - equispacedNode m φ₀ k)))

/-- Definitional unfolding of `Trigonometric.piPeriodicCardinalBasis`. -/
theorem piPeriodicCardinalBasis_def (m : ℕ) (φ₀ : ℝ) (k : Fin m) (φ : ℝ) :
    piPeriodicCardinalBasis m φ₀ k φ =
      if Even m then
        (m : ℝ)⁻¹ * (1 + Real.cos ((m : ℝ) * (φ - equispacedNode m φ₀ k)) +
          2 * ∑ j ∈ Finset.Ico 1 (m / 2), Real.cos (2 * (j : ℝ) * (φ - equispacedNode m φ₀ k)))
      else
        (m : ℝ)⁻¹ * (1 +
          2 * ∑ j ∈ Finset.Ico 1 (m / 2 + 1),
            Real.cos (2 * (j : ℝ) * (φ - equispacedNode m φ₀ k))) :=
  rfl

/-- Explicit $C^\infty$ $\pi$-antiperiodic trigonometric polynomial cardinal basis function at node
$k$: for even $m = 2r$,
$\frac{2}{m} \sum_{j=0}^{r-1} \cos((2j + 1)(\phi - \phi_k))$,
and for odd $m = 2r + 1$,
$\frac{1}{m}\left(\cos(m(\phi - \phi_k)) + 2\sum_{j=0}^{r-1} \cos((2j + 1)(\phi - \phi_k))\right)$.
-/
noncomputable def piAntiperiodicCardinalBasis (m : ℕ) (φ₀ : ℝ) (k : Fin m) (φ : ℝ) : ℝ :=
  if Even m then
    (m : ℝ)⁻¹ *
      (2 * ∑ j ∈ Finset.range (m / 2),
        Real.cos ((2 * (j : ℝ) + 1) * (φ - equispacedNode m φ₀ k)))
  else
    (m : ℝ)⁻¹ * (Real.cos ((m : ℝ) * (φ - equispacedNode m φ₀ k)) +
      2 * ∑ j ∈ Finset.range (m / 2),
        Real.cos ((2 * (j : ℝ) + 1) * (φ - equispacedNode m φ₀ k)))

/-- Definitional unfolding of `Trigonometric.piAntiperiodicCardinalBasis`. -/
theorem piAntiperiodicCardinalBasis_def (m : ℕ) (φ₀ : ℝ) (k : Fin m) (φ : ℝ) :
    piAntiperiodicCardinalBasis m φ₀ k φ =
      if Even m then
        (m : ℝ)⁻¹ *
          (2 * ∑ j ∈ Finset.range (m / 2),
            Real.cos ((2 * (j : ℝ) + 1) * (φ - equispacedNode m φ₀ k)))
      else
        (m : ℝ)⁻¹ * (Real.cos ((m : ℝ) * (φ - equispacedNode m φ₀ k)) +
          2 * ∑ j ∈ Finset.range (m / 2),
            Real.cos ((2 * (j : ℝ) + 1) * (φ - equispacedNode m φ₀ k))) :=
  rfl

/-- Every `piPeriodicCardinalBasis` function is $\pi$-periodic. -/
theorem piPeriodicCardinalBasis_periodic (m : ℕ) (φ₀ : ℝ) (k : Fin m) :
    Function.Periodic (piPeriodicCardinalBasis m φ₀ k) Real.pi := by
  intro φ
  simp only [piPeriodicCardinalBasis_def]
  split_ifs with heven
  · obtain ⟨r, rfl⟩ := heven
    have hm_real : ((r + r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    have hang1 :
        ((r + r : ℕ) : ℝ) * (φ + Real.pi - equispacedNode (r + r) φ₀ k) =
          ((r + r : ℕ) : ℝ) * (φ - equispacedNode (r + r) φ₀ k) + (r : ℤ) * (2 * Real.pi) := by
      rw [hm_real]
      push_cast
      ring
    have hangj : ∀ j : ℕ,
        2 * (j : ℝ) * (φ + Real.pi - equispacedNode (r + r) φ₀ k) =
          2 * (j : ℝ) * (φ - equispacedNode (r + r) φ₀ k) + (j : ℤ) * (2 * Real.pi) := fun j ↦ by
      push_cast; ring
    simp_rw [hang1, Real.cos_add_int_mul_two_pi, hangj, Real.cos_add_int_mul_two_pi]
  · have hangj : ∀ j : ℕ,
        2 * (j : ℝ) * (φ + Real.pi - equispacedNode m φ₀ k) =
          2 * (j : ℝ) * (φ - equispacedNode m φ₀ k) + (j : ℤ) * (2 * Real.pi) := fun j ↦ by
      push_cast; ring
    simp_rw [hangj, Real.cos_add_int_mul_two_pi]

/-- Every `piAntiperiodicCardinalBasis` function is $\pi$-antiperiodic. -/
theorem piAntiperiodicCardinalBasis_antiperiodic (m : ℕ) (φ₀ : ℝ) (k : Fin m) :
    Function.Antiperiodic (piAntiperiodicCardinalBasis m φ₀ k) Real.pi := by
  intro φ
  simp only [piAntiperiodicCardinalBasis_def]
  split_ifs with heven
  · have hcosj : ∀ j : ℕ,
        Real.cos ((2 * (j : ℝ) + 1) * (φ + Real.pi - equispacedNode m φ₀ k)) =
          -Real.cos ((2 * (j : ℝ) + 1) * (φ - equispacedNode m φ₀ k)) := fun j ↦ by
      have hang :
          (2 * (j : ℝ) + 1) * (φ + Real.pi - equispacedNode m φ₀ k) =
            (2 * (j : ℝ) + 1) * (φ - equispacedNode m φ₀ k) +
              (j : ℤ) * (2 * Real.pi) + Real.pi := by
        push_cast; ring
      rw [hang, Real.cos_add_pi, Real.cos_add_int_mul_two_pi]
    simp_rw [hcosj, Finset.sum_neg_distrib, mul_neg]
  · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp heven
    have hcosm :
        Real.cos ((m : ℝ) * (φ + Real.pi - equispacedNode m φ₀ k)) =
          -Real.cos ((m : ℝ) * (φ - equispacedNode m φ₀ k)) := by
      have hm_real : (m : ℝ) = 2 * (r : ℝ) + 1 := by rw [hr]; push_cast; ring
      have hang :
          (m : ℝ) * (φ + Real.pi - equispacedNode m φ₀ k) =
            (m : ℝ) * (φ - equispacedNode m φ₀ k) + (r : ℤ) * (2 * Real.pi) + Real.pi := by
        calc
          (m : ℝ) * (φ + Real.pi - equispacedNode m φ₀ k) =
              (m : ℝ) * (φ - equispacedNode m φ₀ k) + (m : ℝ) * Real.pi := by ring
          _ = (m : ℝ) * (φ - equispacedNode m φ₀ k) + (2 * (r : ℝ) + 1) * Real.pi := by
              rw [hm_real]
          _ = (m : ℝ) * (φ - equispacedNode m φ₀ k) + (r : ℤ) * (2 * Real.pi) + Real.pi := by
              push_cast; ring
      rw [hang, Real.cos_add_pi, Real.cos_add_int_mul_two_pi]
    have hcosj : ∀ j : ℕ,
        Real.cos ((2 * (j : ℝ) + 1) * (φ + Real.pi - equispacedNode m φ₀ k)) =
          -Real.cos ((2 * (j : ℝ) + 1) * (φ - equispacedNode m φ₀ k)) := fun j ↦ by
      have hang :
          (2 * (j : ℝ) + 1) * (φ + Real.pi - equispacedNode m φ₀ k) =
            (2 * (j : ℝ) + 1) * (φ - equispacedNode m φ₀ k) +
              (j : ℤ) * (2 * Real.pi) + Real.pi := by
        push_cast; ring
      rw [hang, Real.cos_add_pi, Real.cos_add_int_mul_two_pi]
    simp_rw [hcosm, hcosj, Finset.sum_neg_distrib, mul_neg]
    ring

/-- The $\pi$-periodic cardinal basis functions form a partition of unity:
$\sum_{k=0}^{m-1} \ell_k^+(\phi) = 1$ for $1 \le m$. -/
theorem sum_piPeriodicCardinalBasis {m : ℕ} (hm : 1 ≤ m) (φ₀ φ : ℝ) :
    ∑ k : Fin m, piPeriodicCardinalBasis m φ₀ k φ = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [piPeriodicCardinalBasis_def]
  split_ifs with heven
  · obtain ⟨r, rfl⟩ := heven
    have hr : 1 ≤ r := by omega
    have hdiv : (r + r) / 2 = r := by omega
    simp_rw [hdiv, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsum1 : ∑ _k : Fin (r + r), (1 : ℝ) = (r + r : ℕ) := by simp
    have hsum2 :
        ∑ k : Fin (r + r), Real.cos (((r + r : ℕ) : ℝ) * (φ - equispacedNode (r + r) φ₀ k)) =
          0 := by
      have hcongr :
          ∑ k : Fin (r + r), Real.cos (((r + r : ℕ) : ℝ) * (φ - equispacedNode (r + r) φ₀ k)) =
            ∑ k : Fin (r + r),
              Real.cos (((r + r : ℕ) : ℝ) * (φ - φ₀) -
                2 * Real.pi * (r : ℝ) * (k : ℝ) / ((r + r : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [equispacedNode_def]
        have hm_real : ((r + r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
        rw [hm_real]
        field_simp
        ring
      rw [hcongr]
      exact sum_cos_sub_two_mul_pi_div hm hr (by omega) (((r + r : ℕ) : ℝ) * (φ - φ₀))
    have hsum3 :
        ∑ k : Fin (r + r),
            2 * ∑ j ∈ Finset.Ico 1 r, Real.cos (2 * (j : ℝ) * (φ - equispacedNode (r + r) φ₀ k)) =
          0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_eq_zero_of_right 2 (Finset.sum_eq_zero fun j hj ↦ ?_)
      rw [Finset.mem_Ico] at hj
      have hcongr :
          ∑ k : Fin (r + r), Real.cos (2 * (j : ℝ) * (φ - equispacedNode (r + r) φ₀ k)) =
            ∑ k : Fin (r + r),
              Real.cos (2 * (j : ℝ) * (φ - φ₀) -
                2 * Real.pi * (j : ℝ) * (k : ℝ) / ((r + r : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [equispacedNode_def]
        field_simp
        ring
      rw [hcongr]
      exact sum_cos_sub_two_mul_pi_div hm hj.1 (by omega) (2 * (j : ℝ) * (φ - φ₀))
    rw [hsum1, hsum2, hsum3, add_zero, add_zero, inv_mul_cancel₀ hm_ne]
  · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp heven
    have hdiv : (2 * r + 1) / 2 = r := by omega
    simp_rw [hdiv, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsum1 : ∑ _k : Fin (2 * r + 1), (1 : ℝ) = (2 * r + 1 : ℕ) := by simp
    have hsum2 :
        ∑ k : Fin (2 * r + 1),
            2 * ∑ j ∈ Finset.Ico 1 (r + 1),
              Real.cos (2 * (j : ℝ) * (φ - equispacedNode (2 * r + 1) φ₀ k)) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_eq_zero_of_right 2 (Finset.sum_eq_zero fun j hj ↦ ?_)
      rw [Finset.mem_Ico] at hj
      have hcongr :
          ∑ k : Fin (2 * r + 1),
              Real.cos (2 * (j : ℝ) * (φ - equispacedNode (2 * r + 1) φ₀ k)) =
            ∑ k : Fin (2 * r + 1),
              Real.cos (2 * (j : ℝ) * (φ - φ₀) -
                2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [equispacedNode_def]
        field_simp
        ring
      rw [hcongr]
      exact sum_cos_sub_two_mul_pi_div hm hj.1 (by omega) (2 * (j : ℝ) * (φ - φ₀))
    rw [hsum1, hsum2, add_zero, inv_mul_cancel₀ hm_ne]

/-- Every `piPeriodicCardinalBasis` function is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_piPeriodicCardinalBasis (m : ℕ) (φ₀ : ℝ) (k : Fin m) :
    ContDiff ℝ ⊤ (piPeriodicCardinalBasis m φ₀ k) := by
  unfold piPeriodicCardinalBasis
  split_ifs
  · refine ContDiff.mul contDiff_const ((contDiff_const.add ?_).add ?_)
    · exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).cos
    · exact ContDiff.mul contDiff_const
        (ContDiff.sum fun _ _ ↦ (contDiff_const.mul (contDiff_id.sub contDiff_const)).cos)
  · refine ContDiff.mul contDiff_const (contDiff_const.add ?_)
    exact ContDiff.mul contDiff_const
      (ContDiff.sum fun _ _ ↦ (contDiff_const.mul (contDiff_id.sub contDiff_const)).cos)

/-- Every `piAntiperiodicCardinalBasis` function is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_piAntiperiodicCardinalBasis (m : ℕ) (φ₀ : ℝ) (k : Fin m) :
    ContDiff ℝ ⊤ (piAntiperiodicCardinalBasis m φ₀ k) := by
  unfold piAntiperiodicCardinalBasis
  split_ifs
  · refine ContDiff.mul contDiff_const (ContDiff.mul contDiff_const ?_)
    exact ContDiff.sum fun _ _ ↦ (contDiff_const.mul (contDiff_id.sub contDiff_const)).cos
  · refine ContDiff.mul contDiff_const (ContDiff.add ?_ ?_)
    · exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).cos
    · exact ContDiff.mul contDiff_const
        (ContDiff.sum fun _ _ ↦ (contDiff_const.mul (contDiff_id.sub contDiff_const)).cos)

/-- Helper identity evaluating `piPeriodicCardinalBasis` and `piAntiperiodicCardinalBasis` whenever
`Real.sin (φ - equispacedNode m φ₀ j) = 0`. -/
private lemma cardinalBasis_at_sin_zero {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) {φ : ℝ} {j : Fin m}
    (hj : Real.sin (φ - equispacedNode m φ₀ j) = 0) (k : Fin m) :
    piPeriodicCardinalBasis m φ₀ k φ = (if k = j then 1 else 0) ∧
      piAntiperiodicCardinalBasis m φ₀ k φ =
        (if k = j then Real.cos (φ - equispacedNode m φ₀ j) else 0) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.mp hj
  have hphi : φ - equispacedNode m φ₀ j = (z : ℝ) * Real.pi := hz.symm
  have hdiff :
      φ - equispacedNode m φ₀ k =
        (z : ℝ) * Real.pi + (equispacedNode m φ₀ j - equispacedNode m φ₀ k) := by
    linarith
  have hdiff_node :
      equispacedNode m φ₀ j - equispacedNode m φ₀ k =
        Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / (m : ℝ) := by
    simp only [equispacedNode_def]
    push_cast
    ring
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte]
    have hcos_2 : ∀ n : ℕ, Real.cos ((2 * (n : ℝ)) * (φ - equispacedNode m φ₀ k)) = 1 := fun n ↦ by
      rw [hphi]
      have harg : (2 * (n : ℝ)) * ((z : ℝ) * Real.pi) = ((n : ℤ) * z : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_int_mul_two_pi]
    have hcos_m_even : ∀ r : ℕ, m = r + r →
        Real.cos ((m : ℝ) * (φ - equispacedNode m φ₀ k)) = 1 := fun r hmr ↦ by
      have hm_real : (m : ℝ) = ((r + r : ℕ) : ℝ) := by rw [hmr]
      rw [hm_real, hphi]
      have harg :
          ((r + r : ℕ) : ℝ) * ((z : ℝ) * Real.pi) = ((r : ℤ) * z : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_int_mul_two_pi]
    have hcos_odd_mul : ∀ n : ℕ,
        Real.cos ((2 * (n : ℝ) + 1) * (φ - equispacedNode m φ₀ k)) =
          Real.cos (φ - equispacedNode m φ₀ k) := fun n ↦ by
      rw [hphi]
      have harg1 :
          (2 * (n : ℝ) + 1) * ((z : ℝ) * Real.pi) =
            ((n : ℤ) * z : ℤ) * (2 * Real.pi) + (z : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg1, add_comm (((n : ℤ) * z : ℤ) * (2 * Real.pi)), Real.cos_add_int_mul_two_pi]
    have hcos_m_odd : ∀ r : ℕ, m = 2 * r + 1 →
        Real.cos ((m : ℝ) * (φ - equispacedNode m φ₀ k)) =
          Real.cos (φ - equispacedNode m φ₀ k) := fun r hmr ↦ by
      have hm_real : (m : ℝ) = 2 * (r : ℝ) + 1 := by rw [hmr]; push_cast; ring
      rw [hm_real]
      exact hcos_odd_mul r
    constructor
    · simp only [piPeriodicCardinalBasis_def]
      split_ifs with heven
      · obtain ⟨r, hr⟩ := heven
        have hdiv : m / 2 = r := by omega
        have hsum :
            ∑ i ∈ Finset.Ico 1 (m / 2),
                Real.cos (2 * (i : ℝ) * (φ - equispacedNode m φ₀ k)) =
              ((r - 1 : ℕ) : ℝ) := by
          rw [hdiv]
          have hcongr :
              ∑ i ∈ Finset.Ico 1 r, Real.cos (2 * (i : ℝ) * (φ - equispacedNode m φ₀ k)) =
                ∑ _i ∈ Finset.Ico 1 r, (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ hcos_2 i
          rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        rw [hcos_m_even r hr, hsum]
        have hr1 : 1 ≤ r := by omega
        have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          simpa using (Nat.cast_sub hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - (1 : ℕ))
        rw [hcast]
        have hm_real : (m : ℝ) = 2 * (r : ℝ) := by rw [hr]; push_cast; ring
        rw [hm_real]
        field_simp
        ring
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp heven
        have hdiv : m / 2 = r := by omega
        have hsum :
            ∑ i ∈ Finset.Ico 1 (m / 2 + 1),
                Real.cos (2 * (i : ℝ) * (φ - equispacedNode m φ₀ k)) =
              (r : ℝ) := by
          rw [hdiv]
          have hcongr :
              ∑ i ∈ Finset.Ico 1 (r + 1), Real.cos (2 * (i : ℝ) * (φ - equispacedNode m φ₀ k)) =
                ∑ _i ∈ Finset.Ico 1 (r + 1), (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ hcos_2 i
          rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          simp
        rw [hsum]
        have hm_real : (m : ℝ) = 2 * (r : ℝ) + 1 := by rw [hr]; push_cast; ring
        rw [hm_real]
        field_simp
        ring
    · simp only [piAntiperiodicCardinalBasis_def]
      split_ifs with heven
      · obtain ⟨r, hr⟩ := heven
        have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hdiv : m / 2 = r := by omega
        have hsum :
            ∑ i ∈ Finset.range (m / 2),
                Real.cos ((2 * (i : ℝ) + 1) * (φ - equispacedNode m φ₀ k)) =
              (r : ℝ) * Real.cos (φ - equispacedNode m φ₀ k) := by
          rw [hdiv]
          have hcongr :
              ∑ i ∈ Finset.range r,
                  Real.cos ((2 * (i : ℝ) + 1) * (φ - equispacedNode m φ₀ k)) =
                ∑ _i ∈ Finset.range r, Real.cos (φ - equispacedNode m φ₀ k) :=
            Finset.sum_congr rfl fun i _ ↦ hcos_odd_mul i
          rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hsum]
        have hm_real : (m : ℝ) = 2 * (r : ℝ) := by rw [hr]; push_cast; ring
        rw [hm_real]
        field_simp
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp heven
        have hdiv : m / 2 = r := by omega
        have hsum :
            ∑ i ∈ Finset.range (m / 2),
                Real.cos ((2 * (i : ℝ) + 1) * (φ - equispacedNode m φ₀ k)) =
              (r : ℝ) * Real.cos (φ - equispacedNode m φ₀ k) := by
          rw [hdiv]
          have hcongr :
              ∑ i ∈ Finset.range r,
                  Real.cos ((2 * (i : ℝ) + 1) * (φ - equispacedNode m φ₀ k)) =
                ∑ _i ∈ Finset.range r, Real.cos (φ - equispacedNode m φ₀ k) :=
            Finset.sum_congr rfl fun i _ ↦ hcos_odd_mul i
          rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hcos_m_odd r hr, hsum]
        have hm_real : (m : ℝ) = 2 * (r : ℝ) + 1 := by rw [hr]; push_cast; ring
        rw [hm_real]
        field_simp
        ring
  · simp only [hkj, ↓reduceIte]
    have hsin_ne : Real.sin (equispacedNode m φ₀ j - equispacedNode m φ₀ k) ≠ 0 :=
      sin_equispacedNode_sub_ne_zero hm φ₀ (Ne.symm hkj)
    have hsin_diff_ne : Real.sin (φ - equispacedNode m φ₀ k) ≠ 0 := by
      rw [hdiff, Real.sin_add, Real.sin_int_mul_pi, zero_mul, zero_add]
      have hcos_ne : Real.cos ((z : ℝ) * Real.pi) ≠ 0 := by
        rw [Real.cos_int_mul_pi]
        exact zpow_ne_zero z (by norm_num : (-1 : ℝ) ≠ 0)
      exact mul_ne_zero hcos_ne hsin_ne
    have hsin_m_zero : Real.sin ((m : ℝ) * (φ - equispacedNode m φ₀ k)) = 0 := by
      rw [hdiff, hdiff_node]
      have hang :
          (m : ℝ) * ((z : ℝ) * Real.pi + Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / (m : ℝ)) =
            (((m : ℤ) * z + ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * Real.pi := by
        have hmul :
            (m : ℝ) * (Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / (m : ℝ)) =
              Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) :=
          mul_div_cancel₀ _ hm_ne
        calc
          (m : ℝ) * ((z : ℝ) * Real.pi + Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / (m : ℝ)) =
              (m : ℝ) * ((z : ℝ) * Real.pi) +
                (m : ℝ) * (Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / (m : ℝ)) := by ring
          _ = (m : ℝ) * ((z : ℝ) * Real.pi) + Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
              rw [hmul]
          _ = (((m : ℤ) * z + ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * Real.pi := by
              push_cast; ring
      rw [hang]
      exact Real.sin_int_mul_pi _
    constructor
    · have hcot_prod :
          Real.sin ((m : ℝ) * (φ - equispacedNode m φ₀ k)) *
              Real.cot (φ - equispacedNode m φ₀ k) = 0 := by
        rw [hsin_m_zero, zero_mul]
      have hsin_inv_prod :
          Real.sin ((m : ℝ) * (φ - equispacedNode m φ₀ k)) *
              (Real.sin (φ - equispacedNode m φ₀ k))⁻¹ = 0 := by
        rw [hsin_m_zero, zero_mul]
      simp only [piPeriodicCardinalBasis_def]
      split_ifs with heven
      · obtain ⟨r, hr⟩ := heven
        have hr1 : 1 ≤ r := by omega
        have hdiv : m / 2 = r := by omega
        have hm_real : (m : ℝ) = 2 * (r : ℝ) := by rw [hr]; push_cast; ring
        rw [hdiv]
        have htele := sin_two_mul_mul_cot hr1 hsin_diff_ne
        rw [← hm_real] at htele
        rw [← htele, hcot_prod, mul_zero]
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp heven
        have hdiv : m / 2 = r := by omega
        have hm_real : (m : ℝ) = 2 * (r : ℝ) + 1 := by rw [hr]; push_cast; ring
        rw [hdiv]
        have htele := sin_two_mul_add_one_mul_sin_inv r hsin_diff_ne
        rw [← hm_real] at htele
        rw [← htele, hsin_inv_prod, mul_zero]
    · have hsin_inv_prod :
          Real.sin ((m : ℝ) * (φ - equispacedNode m φ₀ k)) *
              (Real.sin (φ - equispacedNode m φ₀ k))⁻¹ = 0 := by
        rw [hsin_m_zero, zero_mul]
      have hcot_prod :
          Real.sin ((m : ℝ) * (φ - equispacedNode m φ₀ k)) *
              Real.cot (φ - equispacedNode m φ₀ k) = 0 := by
        rw [hsin_m_zero, zero_mul]
      simp only [piAntiperiodicCardinalBasis_def]
      split_ifs with heven
      · obtain ⟨r, hr⟩ := heven
        have hdiv : m / 2 = r := by omega
        have hm_real : (m : ℝ) = 2 * (r : ℝ) := by rw [hr]; push_cast; ring
        rw [hdiv]
        have htele := sin_two_mul_mul_sin_inv r hsin_diff_ne
        rw [← hm_real] at htele
        rw [← htele, hsin_inv_prod, mul_zero]
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp heven
        have hdiv : m / 2 = r := by omega
        have hm_real : (m : ℝ) = 2 * (r : ℝ) + 1 := by rw [hr]; push_cast; ring
        rw [hdiv]
        have htele := sin_two_mul_add_one_mul_cot r hsin_diff_ne
        rw [← hm_real] at htele
        rw [← htele, hcot_prod, mul_zero]

/-- Off-node barycentric expression for `piPeriodicCardinalBasis` and
`piAntiperiodicCardinalBasis`: when `∀ k, sin (φ - φ_k) ≠ 0`, multiplying by the barycentric
denominator yields `(-1)^k * cot(φ - φ_k)` or `(-1)^k * (sin(φ - φ_k))⁻¹`. -/
private lemma cardinalBasis_off_nodes {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) {φ : ℝ}
    (hφ : ∀ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) ≠ 0) (k : Fin m) :
    (m : ℝ) * piPeriodicCardinalBasis m φ₀ k φ =
        Real.sin ((m : ℝ) * (φ - φ₀)) *
          ((-1 : ℝ) ^ (k : ℕ) *
            (if Even m then Real.cot (φ - equispacedNode m φ₀ k)
             else (Real.sin (φ - equispacedNode m φ₀ k))⁻¹)) ∧
      (m : ℝ) * piAntiperiodicCardinalBasis m φ₀ k φ =
        Real.sin ((m : ℝ) * (φ - φ₀)) *
          ((-1 : ℝ) ^ (k : ℕ) *
            (if Even m then (Real.sin (φ - equispacedNode m φ₀ k))⁻¹
             else Real.cot (φ - equispacedNode m φ₀ k))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_eq :
      Real.sin ((m : ℝ) * (φ - φ₀)) * (-1 : ℝ) ^ (k : ℕ) =
        Real.sin ((m : ℝ) * (φ - equispacedNode m φ₀ k)) := by
    have hang :
        (m : ℝ) * (φ - equispacedNode m φ₀ k) =
          (m : ℝ) * (φ - φ₀) - (k : ℕ) * Real.pi := by
      rw [equispacedNode_def]
      field_simp
      ring
    rw [hang, Real.sin_sub_nat_mul_pi, mul_comm]
  constructor
  · simp only [piPeriodicCardinalBasis_def]
    split_ifs with heven
    · obtain ⟨r, hr⟩ := heven
      have hr1 : 1 ≤ r := by omega
      have hdiv : m / 2 = r := by omega
      have hm_real : (m : ℝ) = 2 * (r : ℝ) := by rw [hr]; push_cast; ring
      rw [hdiv, mul_inv_cancel_left₀ hm_ne]
      have htele := sin_two_mul_mul_cot hr1 (hφ k)
      rw [← hm_real] at htele
      rw [← htele, ← hsin_eq]
      ring
    · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp heven
      have hdiv : m / 2 = r := by omega
      have hm_real : (m : ℝ) = 2 * (r : ℝ) + 1 := by rw [hr]; push_cast; ring
      rw [hdiv, mul_inv_cancel_left₀ hm_ne]
      have htele := sin_two_mul_add_one_mul_sin_inv r (hφ k)
      rw [← hm_real] at htele
      rw [← htele, ← hsin_eq]
      ring
  · simp only [piAntiperiodicCardinalBasis_def]
    split_ifs with heven
    · obtain ⟨r, hr⟩ := heven
      have hdiv : m / 2 = r := by omega
      have hm_real : (m : ℝ) = 2 * (r : ℝ) := by rw [hr]; push_cast; ring
      rw [hdiv, mul_inv_cancel_left₀ hm_ne]
      have htele := sin_two_mul_mul_sin_inv r (hφ k)
      rw [← hm_real] at htele
      rw [← htele, ← hsin_eq]
      ring
    · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp heven
      have hdiv : m / 2 = r := by omega
      have hm_real : (m : ℝ) = 2 * (r : ℝ) + 1 := by rw [hr]; push_cast; ring
      rw [hdiv, mul_inv_cancel_left₀ hm_ne]
      have htele := sin_two_mul_add_one_mul_cot r (hφ k)
      rw [← hm_real] at htele
      rw [← htele, ← hsin_eq]
      ring

end CardinalBasis

section MainTheorems

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Cardinal-basis representation of `Trigonometric.piPeriodicBarycentricEval`**: for `1 ≤ m` and
all $\phi \in \mathbb{R}$,
`piPeriodicBarycentricEval m φ₀ f φ = ∑ k : Fin m, piPeriodicCardinalBasis m φ₀ k φ • f k`. -/
theorem piPeriodicBarycentricEval_eq_sum_cardinalBasis {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ)
    (f : Fin m → E) (φ : ℝ) :
    piPeriodicBarycentricEval m φ₀ f φ =
      ∑ k : Fin m, piPeriodicCardinalBasis m φ₀ k φ • f k := by
  classical
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hex : ∃ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) = 0
  · simp only [piPeriodicBarycentricEval_def, hex, ↓reduceDIte]
    have hchoose : Real.sin (φ - equispacedNode m φ₀ hex.choose) = 0 := hex.choose_spec
    have hsum :
        ∑ k : Fin m, piPeriodicCardinalBasis m φ₀ k φ • f k =
          ∑ k : Fin m, (if k = hex.choose then f hex.choose else (0 : E)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hb := (cardinalBasis_at_sin_zero hm φ₀ hchoose k).1
      rw [hb]
      split_ifs with hkj
      · subst hkj; simp
      · simp
    rw [hsum, Finset.sum_ite_eq']
    simp
  · simp only [piPeriodicBarycentricEval_def, hex, ↓reduceDIte]
    have hφ : ∀ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) ≠ 0 := fun k hk ↦ hex ⟨k, hk⟩
    by_cases heven : Even m
    · simp only [heven, ↓reduceIte]
      have hden := sin_mul_sum_neg_one_pow_mul_cot_of_even hm heven φ₀ hφ
      have hden_ne :
          ∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hden
        exact hm_ne hden.symm
      have hinv :
          (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k))⁻¹ =
            (m : ℝ)⁻¹ * Real.sin ((m : ℝ) * (φ - φ₀)) := by
        apply mul_right_cancel₀ hden_ne
        rw [inv_mul_cancel₀ hden_ne, mul_assoc, hden, inv_mul_cancel₀ hm_ne]
      rw [hinv, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hb := (cardinalBasis_off_nodes hm φ₀ hφ k).1
      simp only [heven, ↓reduceIte] at hb
      have hb' :
          piPeriodicCardinalBasis m φ₀ k φ =
            (m : ℝ)⁻¹ * (Real.sin ((m : ℝ) * (φ - φ₀)) *
              ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k))) := by
        apply mul_left_cancel₀ hm_ne
        rw [hb, mul_inv_cancel_left₀ hm_ne]
      rw [hb', smul_smul, mul_assoc]
    · simp only [heven, ↓reduceIte]
      have hodd : Odd m := Nat.not_even_iff_odd.mp heven
      have hden := sin_mul_sum_neg_one_pow_mul_sin_inv_of_odd hm hodd φ₀ hφ
      have hden_ne :
          ∑ k : Fin m,
              (-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hden
        exact hm_ne hden.symm
      have hinv :
          (∑ k : Fin m,
              (-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹)⁻¹ =
            (m : ℝ)⁻¹ * Real.sin ((m : ℝ) * (φ - φ₀)) := by
        apply mul_right_cancel₀ hden_ne
        rw [inv_mul_cancel₀ hden_ne, mul_assoc, hden, inv_mul_cancel₀ hm_ne]
      rw [hinv, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hb := (cardinalBasis_off_nodes hm φ₀ hφ k).1
      simp only [heven, ↓reduceIte] at hb
      have hb' :
          piPeriodicCardinalBasis m φ₀ k φ =
            (m : ℝ)⁻¹ * (Real.sin ((m : ℝ) * (φ - φ₀)) *
              ((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹)) := by
        apply mul_left_cancel₀ hm_ne
        rw [hb, mul_inv_cancel_left₀ hm_ne]
      rw [hb', smul_smul, mul_assoc]

/-- **Cardinal-basis representation of `Trigonometric.piAntiperiodicBarycentricEval`**: for `1 ≤ m`
and all $\phi \in \mathbb{R}$,
`piAntiperiodicBarycentricEval m φ₀ f φ = ∑ k : Fin m, piAntiperiodicCardinalBasis m φ₀ k φ • f k`.
-/
theorem piAntiperiodicBarycentricEval_eq_sum_cardinalBasis {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ)
    (f : Fin m → E) (φ : ℝ) :
    piAntiperiodicBarycentricEval m φ₀ f φ =
      ∑ k : Fin m, piAntiperiodicCardinalBasis m φ₀ k φ • f k := by
  classical
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hex : ∃ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) = 0
  · simp only [piAntiperiodicBarycentricEval_def, hex, ↓reduceDIte]
    have hchoose : Real.sin (φ - equispacedNode m φ₀ hex.choose) = 0 := hex.choose_spec
    have hsum :
        ∑ k : Fin m, piAntiperiodicCardinalBasis m φ₀ k φ • f k =
          ∑ k : Fin m,
            (if k = hex.choose then
              Real.cos (φ - equispacedNode m φ₀ hex.choose) • f hex.choose
             else (0 : E)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hb := (cardinalBasis_at_sin_zero hm φ₀ hchoose k).2
      rw [hb]
      split_ifs with hkj
      · subst hkj; rfl
      · simp
    rw [hsum, Finset.sum_ite_eq']
    simp
  · simp only [piAntiperiodicBarycentricEval_def, hex, ↓reduceDIte]
    have hφ : ∀ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) ≠ 0 := fun k hk ↦ hex ⟨k, hk⟩
    by_cases heven : Even m
    · simp only [heven, ↓reduceIte]
      have hden := sin_mul_sum_neg_one_pow_mul_cot_of_even hm heven φ₀ hφ
      have hden_ne :
          ∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hden
        exact hm_ne hden.symm
      have hinv :
          (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k))⁻¹ =
            (m : ℝ)⁻¹ * Real.sin ((m : ℝ) * (φ - φ₀)) := by
        apply mul_right_cancel₀ hden_ne
        rw [inv_mul_cancel₀ hden_ne, mul_assoc, hden, inv_mul_cancel₀ hm_ne]
      rw [hinv, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hb := (cardinalBasis_off_nodes hm φ₀ hφ k).2
      simp only [heven, ↓reduceIte] at hb
      have hb' :
          piAntiperiodicCardinalBasis m φ₀ k φ =
            (m : ℝ)⁻¹ * (Real.sin ((m : ℝ) * (φ - φ₀)) *
              ((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹)) := by
        apply mul_left_cancel₀ hm_ne
        rw [hb, mul_inv_cancel_left₀ hm_ne]
      rw [hb', smul_smul, mul_assoc]
    · simp only [heven, ↓reduceIte]
      have hodd : Odd m := Nat.not_even_iff_odd.mp heven
      have hden := sin_mul_sum_neg_one_pow_mul_sin_inv_of_odd hm hodd φ₀ hφ
      have hden_ne :
          ∑ k : Fin m,
              (-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hden
        exact hm_ne hden.symm
      have hinv :
          (∑ k : Fin m,
              (-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹)⁻¹ =
            (m : ℝ)⁻¹ * Real.sin ((m : ℝ) * (φ - φ₀)) := by
        apply mul_right_cancel₀ hden_ne
        rw [inv_mul_cancel₀ hden_ne, mul_assoc, hden, inv_mul_cancel₀ hm_ne]
      rw [hinv, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hb := (cardinalBasis_off_nodes hm φ₀ hφ k).2
      simp only [heven, ↓reduceIte] at hb
      have hb' :
          piAntiperiodicCardinalBasis m φ₀ k φ =
            (m : ℝ)⁻¹ * (Real.sin ((m : ℝ) * (φ - φ₀)) *
              ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k))) := by
        apply mul_left_cancel₀ hm_ne
        rw [hb, mul_inv_cancel_left₀ hm_ne]
      rw [hb', smul_smul, mul_assoc]

/-- Exact interpolation at the nodes: for `1 ≤ m`,
`piPeriodicBarycentricEval m φ₀ f (equispacedNode m φ₀ j) = f j`. -/
@[simp, grind =]
theorem piPeriodicBarycentricEval_node {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) (f : Fin m → E)
    (j : Fin m) :
    piPeriodicBarycentricEval m φ₀ f (equispacedNode m φ₀ j) = f j := by
  rw [piPeriodicBarycentricEval_eq_sum_cardinalBasis hm]
  have hzero : Real.sin (equispacedNode m φ₀ j - equispacedNode m φ₀ j) = 0 := by simp
  have hsum :
      ∑ k : Fin m, piPeriodicCardinalBasis m φ₀ k (equispacedNode m φ₀ j) • f k =
        ∑ k : Fin m, (if k = j then f j else (0 : E)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(cardinalBasis_at_sin_zero hm φ₀ hzero k).1]
    split_ifs with hkj
    · subst hkj; simp
    · simp
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Exact $\pi$-periodicity of `Trigonometric.piPeriodicBarycentricEval` for `1 ≤ m`. -/
theorem piPeriodicBarycentricEval_periodic {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) (f : Fin m → E) :
    Function.Periodic (piPeriodicBarycentricEval m φ₀ f) Real.pi := by
  intro φ
  rw [piPeriodicBarycentricEval_eq_sum_cardinalBasis hm,
    piPeriodicBarycentricEval_eq_sum_cardinalBasis hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [piPeriodicCardinalBasis_periodic m φ₀ k φ]

/-- Constant reproduction for `Trigonometric.piPeriodicBarycentricEval` whenever `1 ≤ m`. -/
theorem piPeriodicBarycentricEval_const {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) (c : E) (φ : ℝ) :
    piPeriodicBarycentricEval m φ₀ (fun _ ↦ c) φ = c := by
  rw [piPeriodicBarycentricEval_eq_sum_cardinalBasis hm, ← Finset.sum_smul,
    sum_piPeriodicCardinalBasis hm, one_smul]

/-- Exact interpolation at the nodes for `Trigonometric.piAntiperiodicBarycentricEval`: for
`1 ≤ m`, `piAntiperiodicBarycentricEval m φ₀ f (equispacedNode m φ₀ j) = f j`. -/
@[simp, grind =]
theorem piAntiperiodicBarycentricEval_node {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) (f : Fin m → E)
    (j : Fin m) :
    piAntiperiodicBarycentricEval m φ₀ f (equispacedNode m φ₀ j) = f j := by
  rw [piAntiperiodicBarycentricEval_eq_sum_cardinalBasis hm]
  have hzero : Real.sin (equispacedNode m φ₀ j - equispacedNode m φ₀ j) = 0 := by simp
  have hsum :
      ∑ k : Fin m, piAntiperiodicCardinalBasis m φ₀ k (equispacedNode m φ₀ j) • f k =
        ∑ k : Fin m, (if k = j then f j else (0 : E)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(cardinalBasis_at_sin_zero hm φ₀ hzero k).2]
    split_ifs with hkj
    · subst hkj; simp
    · simp
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Exact $\pi$-antiperiodicity of `Trigonometric.piAntiperiodicBarycentricEval` for `1 ≤ m`. -/
theorem piAntiperiodicBarycentricEval_add_pi {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) (f : Fin m → E)
    (φ : ℝ) :
    piAntiperiodicBarycentricEval m φ₀ f (φ + Real.pi) =
      -piAntiperiodicBarycentricEval m φ₀ f φ := by
  rw [piAntiperiodicBarycentricEval_eq_sum_cardinalBasis hm,
    piAntiperiodicBarycentricEval_eq_sum_cardinalBasis hm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [piAntiperiodicCardinalBasis_antiperiodic m φ₀ k φ, neg_smul]

/-- Every `piAntiperiodicBarycentricEval` is $2\pi$-periodic when `1 ≤ m`. -/
theorem piAntiperiodicBarycentricEval_periodic {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) (f : Fin m → E) :
    Function.Periodic (piAntiperiodicBarycentricEval m φ₀ f) (2 * Real.pi) := by
  intro φ
  calc
    piAntiperiodicBarycentricEval m φ₀ f (φ + 2 * Real.pi) =
        piAntiperiodicBarycentricEval m φ₀ f ((φ + Real.pi) + Real.pi) := by ring_nf
    _ = -piAntiperiodicBarycentricEval m φ₀ f (φ + Real.pi) :=
        piAntiperiodicBarycentricEval_add_pi hm φ₀ f (φ + Real.pi)
    _ = -(-piAntiperiodicBarycentricEval m φ₀ f φ) := by
        rw [piAntiperiodicBarycentricEval_add_pi hm φ₀ f φ]
    _ = piAntiperiodicBarycentricEval m φ₀ f φ := neg_neg _

/-- Exact $C^\infty$ smoothness of `Trigonometric.piPeriodicBarycentricEval` on $\mathbb{R}$ in any
normed real vector space `E`. -/
theorem contDiff_piPeriodicBarycentricEval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) (f : Fin m → F) :
    ContDiff ℝ ⊤ (piPeriodicBarycentricEval m φ₀ f) := by
  have hfun :
      piPeriodicBarycentricEval m φ₀ f =
        fun φ ↦ ∑ k : Fin m, piPeriodicCardinalBasis m φ₀ k φ • f k :=
    funext (piPeriodicBarycentricEval_eq_sum_cardinalBasis hm φ₀ f)
  rw [hfun]
  exact ContDiff.sum fun k _ ↦ (contDiff_piPeriodicCardinalBasis m φ₀ k).smul contDiff_const

/-- Exact $C^\infty$ smoothness of `Trigonometric.piAntiperiodicBarycentricEval` on $\mathbb{R}$
in any normed real vector space `E`. -/
theorem contDiff_piAntiperiodicBarycentricEval {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) (f : Fin m → F) :
    ContDiff ℝ ⊤ (piAntiperiodicBarycentricEval m φ₀ f) := by
  have hfun :
      piAntiperiodicBarycentricEval m φ₀ f =
        fun φ ↦ ∑ k : Fin m, piAntiperiodicCardinalBasis m φ₀ k φ • f k :=
    funext (piAntiperiodicBarycentricEval_eq_sum_cardinalBasis hm φ₀ f)
  rw [hfun]
  exact ContDiff.sum fun k _ ↦ (contDiff_piAntiperiodicCardinalBasis m φ₀ k).smul contDiff_const

/-- Exact $C^\infty$ smoothness of `Trigonometric.bmcLongitudeEval` on $\mathbb{R}$ in any
normed real vector space `E`. -/
theorem contDiff_bmcLongitudeEval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) (uEven uOdd : Fin m → F) :
    ContDiff ℝ ⊤ (bmcLongitudeEval m φ₀ uEven uOdd) :=
  (contDiff_piPeriodicBarycentricEval hm φ₀ uEven).add
    (contDiff_piAntiperiodicBarycentricEval hm φ₀ uOdd)

/-- Removable-singularity continuity at the nodes for
`Trigonometric.piPeriodicBarycentricEval`. -/
theorem tendsto_piPeriodicBarycentricEval_node {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) (f : Fin m → F) (j : Fin m) :
    Tendsto (piPeriodicBarycentricEval m φ₀ f) (𝓝 (equispacedNode m φ₀ j)) (𝓝 (f j)) := by
  have hcont := (contDiff_piPeriodicBarycentricEval hm φ₀ f).continuous
  simpa only [piPeriodicBarycentricEval_node hm φ₀ f j] using
    hcont.tendsto (equispacedNode m φ₀ j)

/-- Removable-singularity continuity at the nodes for
`Trigonometric.piAntiperiodicBarycentricEval`. -/
theorem tendsto_piAntiperiodicBarycentricEval_node {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) (f : Fin m → F) (j : Fin m) :
    Tendsto (piAntiperiodicBarycentricEval m φ₀ f) (𝓝 (equispacedNode m φ₀ j)) (𝓝 (f j)) := by
  have hcont := (contDiff_piAntiperiodicBarycentricEval hm φ₀ f).continuous
  simpa only [piAntiperiodicBarycentricEval_node hm φ₀ f j] using
    hcont.tendsto (equispacedNode m φ₀ j)

/-- Exact nodal interpolation of `Trigonometric.bmcLongitudeEval` on the $2m$ equispaced
nodes `equispacedTwoPiNode m φ₀`:
for `k < m`, value is `uEven k + uOdd k`; for `k = j + m`, value is `uEven j - uOdd j`. -/
theorem bmcLongitudeEval_node {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) (uEven uOdd : Fin m → E)
    (k : Fin (2 * m)) :
    bmcLongitudeEval m φ₀ uEven uOdd (equispacedTwoPiNode m φ₀ k) =
      if hk : (k : ℕ) < m then uEven ⟨k, hk⟩ + uOdd ⟨k, hk⟩
      else uEven ⟨(k : ℕ) - m, by omega⟩ - uOdd ⟨(k : ℕ) - m, by omega⟩ := by
  by_cases hk : (k : ℕ) < m
  · simp only [hk, ↓reduceDIte, bmcLongitudeEval_def]
    have hnode :
        equispacedTwoPiNode m φ₀ k = equispacedNode m φ₀ ⟨k, hk⟩ := rfl
    rw [hnode, piPeriodicBarycentricEval_node hm, piAntiperiodicBarycentricEval_node hm]
  · simp only [hk, ↓reduceDIte, bmcLongitudeEval_def]
    let j : Fin m := ⟨(k : ℕ) - m, by omega⟩
    have hk_eq : k = ⟨(j : ℕ) + m, by omega⟩ := by
      ext; dsimp [j]; omega
    have hnode :
        equispacedTwoPiNode m φ₀ k = equispacedNode m φ₀ j + Real.pi := by
      rw [hk_eq, equispacedTwoPiNode_add_m]
    rw [hnode, piPeriodicBarycentricEval_periodic hm φ₀ uEven,
      piPeriodicBarycentricEval_node hm, piAntiperiodicBarycentricEval_add_pi hm,
      piAntiperiodicBarycentricEval_node hm, sub_eq_add_neg]

/-- Cotangent-and-cosecant double-angle identity for pairing $k$ and $k + m$ in Henrici's
$2\pi$-periodic barycentric interpolant:
$\cot(x / 2) + \cot((x - \pi)/2) = 2 \cot x$ and
$\cot(x / 2) - \cot((x - \pi)/2) = 2 (\sin x)^{-1}$. -/
private lemma cot_half_add_and_sub {x : ℝ} (hx : Real.sin x ≠ 0) :
    Real.cot (x / 2) + Real.cot ((x - Real.pi) / 2) = 2 * Real.cot x ∧
      Real.cot (x / 2) - Real.cot ((x - Real.pi) / 2) = 2 * (Real.sin x)⁻¹ := by
  have hsin_half : Real.sin (x / 2) ≠ 0 := by
    intro h0
    apply hx
    rw [show x = 2 * (x / 2) by ring, Real.sin_two_mul, h0, mul_zero, zero_mul]
  have hcos_half : Real.cos (x / 2) ≠ 0 := by
    intro h0
    apply hx
    rw [show x = 2 * (x / 2) by ring, Real.sin_two_mul, h0, mul_zero]
  have hcot_shift : Real.cot ((x - Real.pi) / 2) = -Real.tan (x / 2) := by
    have hang : (x - Real.pi) / 2 = x / 2 - Real.pi / 2 := by ring
    rw [hang, Real.cot_eq_cos_div_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
      Real.tan_eq_sin_div_cos, div_neg]
  rw [hcot_shift, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin,
    show x = 2 * (x / 2) by ring, Real.cos_two_mul, Real.sin_two_mul]
  have hsq : Real.sin (x / 2) ^ 2 + Real.cos (x / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x / 2)
  constructor
  · field_simp [hsin_half, hcos_half]
    linarith
  · field_simp [hsin_half, hcos_half]
    linarith

/-- **Henrici-BMC equivalence theorem**: for `1 ≤ m` and arbitrary data `f : Fin (2 * m) → E`,
splitting `f` into its $\pi$-periodic and $\pi$-antiperiodic parts
`uEven k = (1/2) • (f k + f (k + m))` and `uOdd k = (1/2) • (f k - f (k + m))`
makes Henrici's $2\pi$-periodic barycentric interpolant identically equal to
`bmcLongitudeEval m φ₀ uEven uOdd` for every $\phi \in \mathbb{R}$. -/
theorem henriciBarycentricEval_eq_bmcLongitudeEval {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ)
    (f : Fin (2 * m) → E) (φ : ℝ) :
    let uEven : Fin m → E :=
      fun k ↦ (1 / 2 : ℝ) • (f ⟨(k : ℕ), by omega⟩ + f ⟨(k : ℕ) + m, by omega⟩)
    let uOdd : Fin m → E :=
      fun k ↦ (1 / 2 : ℝ) • (f ⟨(k : ℕ), by omega⟩ - f ⟨(k : ℕ) + m, by omega⟩)
    henriciBarycentricEval m φ₀ f φ = bmcLongitudeEval m φ₀ uEven uOdd φ := by
  classical
  intro uEven uOdd
  by_cases hex : ∃ k : Fin (2 * m), Real.sin ((φ - equispacedTwoPiNode m φ₀ k) / 2) = 0
  · simp only [henriciBarycentricEval_def, hex, ↓reduceDIte]
    have hchoose := hex.choose_spec
    have hsin_node :
        ∀ k : Fin m,
          Real.sin (φ - equispacedNode m φ₀ k) =
            2 * Real.sin ((φ - equispacedNode m φ₀ k) / 2) *
              Real.cos ((φ - equispacedNode m φ₀ k) / 2) := fun k ↦ by
      rw [← Real.sin_two_mul]
      congr 1
      ring
    by_cases hklt : (hex.choose : ℕ) < m
    · let j : Fin m := ⟨(hex.choose : ℕ), hklt⟩
      have hsin_j : Real.sin (φ - equispacedNode m φ₀ j) = 0 := by
        rw [hsin_node j]
        have hnode : equispacedNode m φ₀ j = equispacedTwoPiNode m φ₀ hex.choose := rfl
        rw [hnode, hchoose, mul_zero, zero_mul]
      have hcos_j : Real.cos (φ - equispacedNode m φ₀ j) = 1 := by
        have hnode : equispacedNode m φ₀ j = equispacedTwoPiNode m φ₀ hex.choose := rfl
        rw [hnode, show φ - equispacedTwoPiNode m φ₀ hex.choose =
            2 * ((φ - equispacedTwoPiNode m φ₀ hex.choose) / 2) by ring,
          Real.cos_two_mul]
        have hsq := Real.sin_sq_add_cos_sq ((φ - equispacedTwoPiNode m φ₀ hex.choose) / 2)
        rw [hchoose] at hsq
        nlinarith
      have hbmc :
          bmcLongitudeEval m φ₀ uEven uOdd φ =
            uEven j + uOdd j := by
        rw [bmcLongitudeEval_def,
          piPeriodicBarycentricEval_eq_sum_cardinalBasis hm,
          piAntiperiodicBarycentricEval_eq_sum_cardinalBasis hm]
        have hsum1 :
            ∑ k : Fin m, piPeriodicCardinalBasis m φ₀ k φ • uEven k = uEven j := by
          have hcongr :
              ∑ k : Fin m, piPeriodicCardinalBasis m φ₀ k φ • uEven k =
                ∑ k : Fin m, (if k = j then uEven j else (0 : E)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [(cardinalBasis_at_sin_zero hm φ₀ hsin_j k).1]
            split_ifs with hkj
            · subst hkj; simp
            · simp
          rw [hcongr, Finset.sum_ite_eq']
          simp
        have hsum2 :
            ∑ k : Fin m, piAntiperiodicCardinalBasis m φ₀ k φ • uOdd k = uOdd j := by
          have hcongr :
              ∑ k : Fin m, piAntiperiodicCardinalBasis m φ₀ k φ • uOdd k =
                ∑ k : Fin m, (if k = j then uOdd j else (0 : E)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [(cardinalBasis_at_sin_zero hm φ₀ hsin_j k).2, hcos_j]
            split_ifs with hkj
            · subst hkj; simp
            · simp
          rw [hcongr, Finset.sum_ite_eq']
          simp
        rw [hsum1, hsum2]
      rw [hbmc]
      dsimp [uEven, uOdd, j]
      have hk_eq : (⟨(hex.choose : ℕ), by omega⟩ : Fin (2 * m)) = hex.choose := by
        ext; rfl
      rw [← smul_add]
      have hf1 : f ⟨(hex.choose : ℕ), by omega⟩ = f hex.choose := congrArg f hk_eq
      rw [hf1]
      have hadd :
          f hex.choose + f ⟨(hex.choose : ℕ) + m, by omega⟩ +
              (f hex.choose - f ⟨(hex.choose : ℕ) + m, by omega⟩) =
            (2 : ℝ) • f hex.choose := by
        rw [two_smul]
        abel
      rw [hadd, smul_smul]
      norm_num
    · let j : Fin m := ⟨(hex.choose : ℕ) - m, by omega⟩
      have hk_eq : hex.choose = ⟨(j : ℕ) + m, by omega⟩ := by
        ext; dsimp [j]; omega
      have hhalf_zero : Real.sin ((φ - equispacedNode m φ₀ j - Real.pi) / 2) = 0 := by
        have hnode :
            equispacedTwoPiNode m φ₀ hex.choose = equispacedNode m φ₀ j + Real.pi := by
          rw [hk_eq, equispacedTwoPiNode_add_m]
        rw [← hchoose]
        congr 1
        linarith
      have hcos_half : Real.cos ((φ - equispacedNode m φ₀ j) / 2) = 0 := by
        have hang :
            (φ - equispacedNode m φ₀ j - Real.pi) / 2 =
              (φ - equispacedNode m φ₀ j) / 2 - Real.pi / 2 := by ring
        rw [hang, Real.sin_sub_pi_div_two] at hhalf_zero
        linarith
      have hsin_j : Real.sin (φ - equispacedNode m φ₀ j) = 0 := by
        rw [hsin_node j, hcos_half, mul_zero]
      have hcos_j : Real.cos (φ - equispacedNode m φ₀ j) = -1 := by
        rw [show φ - equispacedNode m φ₀ j = 2 * ((φ - equispacedNode m φ₀ j) / 2) by ring,
          Real.cos_two_mul, hcos_half]
        ring
      have hbmc :
          bmcLongitudeEval m φ₀ uEven uOdd φ =
            uEven j - uOdd j := by
        rw [bmcLongitudeEval_def,
          piPeriodicBarycentricEval_eq_sum_cardinalBasis hm,
          piAntiperiodicBarycentricEval_eq_sum_cardinalBasis hm]
        have hsum1 :
            ∑ k : Fin m, piPeriodicCardinalBasis m φ₀ k φ • uEven k = uEven j := by
          have hcongr :
              ∑ k : Fin m, piPeriodicCardinalBasis m φ₀ k φ • uEven k =
                ∑ k : Fin m, (if k = j then uEven j else (0 : E)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [(cardinalBasis_at_sin_zero hm φ₀ hsin_j k).1]
            split_ifs with hkj
            · subst hkj; simp
            · simp
          rw [hcongr, Finset.sum_ite_eq']
          simp
        have hsum2 :
            ∑ k : Fin m, piAntiperiodicCardinalBasis m φ₀ k φ • uOdd k = -uOdd j := by
          have hcongr :
              ∑ k : Fin m, piAntiperiodicCardinalBasis m φ₀ k φ • uOdd k =
                ∑ k : Fin m, (if k = j then -uOdd j else (0 : E)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [(cardinalBasis_at_sin_zero hm φ₀ hsin_j k).2, hcos_j]
            split_ifs with hkj
            · subst hkj; simp
            · simp
          rw [hcongr, Finset.sum_ite_eq']
          simp
        rw [hsum1, hsum2, sub_eq_add_neg]
      rw [hbmc]
      dsimp [uEven, uOdd]
      have hsub :
          (1 / 2 : ℝ) • (f ⟨(j : ℕ), by omega⟩ + f ⟨(j : ℕ) + m, by omega⟩) -
              (1 / 2 : ℝ) • (f ⟨(j : ℕ), by omega⟩ - f ⟨(j : ℕ) + m, by omega⟩) =
            f ⟨(j : ℕ) + m, by omega⟩ := by
        rw [← smul_sub]
        have hdiff :
            f ⟨(j : ℕ), by omega⟩ + f ⟨(j : ℕ) + m, by omega⟩ -
                (f ⟨(j : ℕ), by omega⟩ - f ⟨(j : ℕ) + m, by omega⟩) =
              (2 : ℝ) • f ⟨(j : ℕ) + m, by omega⟩ := by
          rw [two_smul]; abel
        rw [hdiff, smul_smul]
        norm_num
      rw [hsub, ← hk_eq]
  · simp only [henriciBarycentricEval_def, hex, ↓reduceDIte]
    have hsin_pi : ∀ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) ≠ 0 := by
      intro k hk
      rw [show φ - equispacedNode m φ₀ k = 2 * ((φ - equispacedNode m φ₀ k) / 2) by ring,
        Real.sin_two_mul, mul_eq_zero, mul_eq_zero] at hk
      rcases hk with ((h0 | hsin_half) | hcos_half)
      · norm_num at h0
      · exact hex ⟨⟨(k : ℕ), by omega⟩, by simpa only [equispacedTwoPiNode_cast_le] using hsin_half⟩
      · apply hex
        refine ⟨⟨(k : ℕ) + m, by omega⟩, ?_⟩
        rw [equispacedTwoPiNode_add_m]
        have hang :
            (φ - (equispacedNode m φ₀ k + Real.pi)) / 2 =
              (φ - equispacedNode m φ₀ k) / 2 - Real.pi / 2 := by ring
        rw [hang, Real.sin_sub_pi_div_two, hcos_half, neg_zero]
    rw [bmcLongitudeEval_of_forall_sin_ne_zero m φ₀ uEven uOdd hsin_pi]
    have hsplit_sum :
        ∀ g : Fin (2 * m) → ℝ,
          ∑ k : Fin (2 * m), g k =
            ∑ k : Fin m, (g ⟨(k : ℕ), by omega⟩ + g ⟨(k : ℕ) + m, by omega⟩) := by
      intro g
      let g' : Fin (m + m) → ℝ := fun k ↦ g ⟨(k : ℕ), by omega⟩
      have h0 : ∑ k : Fin (2 * m), g k = ∑ k : Fin (m + m), g' k :=
        Fintype.sum_equiv (Fin.castOrderIso (by ring : 2 * m = m + m)).toEquiv g g'
          (fun _ ↦ rfl)
      rw [h0, Fin.sum_univ_add, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change g ⟨(Fin.natAdd m i : ℕ), by omega⟩ = g ⟨(i : ℕ) + m, by omega⟩
      congr 1; ext; simp [Nat.add_comm]
    have hsplit_sum_E :
        ∀ g : Fin (2 * m) → E,
          ∑ k : Fin (2 * m), g k =
            ∑ k : Fin m, (g ⟨(k : ℕ), by omega⟩ + g ⟨(k : ℕ) + m, by omega⟩) := by
      intro g
      let g' : Fin (m + m) → E := fun k ↦ g ⟨(k : ℕ), by omega⟩
      have h0 : ∑ k : Fin (2 * m), g k = ∑ k : Fin (m + m), g' k :=
        Fintype.sum_equiv (Fin.castOrderIso (by ring : 2 * m = m + m)).toEquiv g g'
          (fun _ ↦ rfl)
      rw [h0, Fin.sum_univ_add, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change g ⟨(Fin.natAdd m i : ℕ), by omega⟩ = g ⟨(i : ℕ) + m, by omega⟩
      congr 1; ext; simp [Nat.add_comm]
    have hpair_den :
        ∑ k : Fin (2 * m),
            (-1 : ℝ) ^ (k : ℕ) * Real.cot ((φ - equispacedTwoPiNode m φ₀ k) / 2) =
          2 * ∑ k : Fin m,
            (-1 : ℝ) ^ (k : ℕ) *
              (if Even m then Real.cot (φ - equispacedNode m φ₀ k)
               else (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) := by
      rw [hsplit_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [equispacedTwoPiNode_cast_le, equispacedTwoPiNode_add_m,
        show (φ - (equispacedNode m φ₀ k + Real.pi)) / 2 =
          ((φ - equispacedNode m φ₀ k) - Real.pi) / 2 by ring]
      obtain ⟨hadd, hsub⟩ := cot_half_add_and_sub (hsin_pi k)
      by_cases heven : Even m
      · have hm_pow : (-1 : ℝ) ^ m = 1 := heven.neg_one_pow
        have hpow : (-1 : ℝ) ^ ((k : ℕ) + m) = (-1 : ℝ) ^ (k : ℕ) := by
          rw [pow_add, hm_pow, mul_one]
        simp only [heven, ↓reduceIte]
        rw [hpow, ← mul_add, hadd]
        ring
      · have hm_pow : (-1 : ℝ) ^ m = -1 := (Nat.not_even_iff_odd.mp heven).neg_one_pow
        have hpow : (-1 : ℝ) ^ ((k : ℕ) + m) = -((-1 : ℝ) ^ (k : ℕ)) := by
          rw [pow_add, hm_pow, mul_neg_one]
        simp only [heven, ↓reduceIte]
        rw [hpow, neg_mul, ← sub_eq_add_neg, ← mul_sub, hsub]
        ring
    have hpair_num :
        ∑ k : Fin (2 * m),
            ((-1 : ℝ) ^ (k : ℕ) * Real.cot ((φ - equispacedTwoPiNode m φ₀ k) / 2)) • f k =
          (2 : ℝ) • ∑ k : Fin m,
            (if Even m then
              (((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k)) • uEven k +
                ((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) • uOdd k)
             else
              (((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) • uEven k +
                ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k)) • uOdd k)) := by
      rw [hsplit_sum_E, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [equispacedTwoPiNode_cast_le, equispacedTwoPiNode_add_m,
        show (φ - (equispacedNode m φ₀ k + Real.pi)) / 2 =
          ((φ - equispacedNode m φ₀ k) - Real.pi) / 2 by ring]
      obtain ⟨hadd, hsub⟩ := cot_half_add_and_sub (hsin_pi k)
      let c1 : ℝ := Real.cot ((φ - equispacedNode m φ₀ k) / 2)
      let c2 : ℝ := Real.cot (((φ - equispacedNode m φ₀ k) - Real.pi) / 2)
      let f1 : E := f ⟨(k : ℕ), by omega⟩
      let f2 : E := f ⟨(k : ℕ) + m, by omega⟩
      change ((-1 : ℝ) ^ (k : ℕ) * c1) • f1 + ((-1 : ℝ) ^ ((k : ℕ) + m) * c2) • f2 = _
      dsimp [uEven, uOdd]
      by_cases heven : Even m
      · have hm_pow : (-1 : ℝ) ^ m = 1 := heven.neg_one_pow
        have hpow : (-1 : ℝ) ^ ((k : ℕ) + m) = (-1 : ℝ) ^ (k : ℕ) := by
          rw [pow_add, hm_pow, mul_one]
        simp only [heven, ↓reduceIte]
        rw [hpow, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have h1 :
            (2 : ℝ) * ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k)) * (1 / 2) =
              (-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2) := by
          dsimp [c1, c2]
          rw [show (2 : ℝ) * ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k)) *
              (1 / 2) = (-1 : ℝ) ^ (k : ℕ) * (2 * Real.cot (φ - equispacedNode m φ₀ k)) / 2 by
            ring, ← hadd]
          ring
        have h2 :
            (2 : ℝ) *
                ((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) * (1 / 2) =
              (-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2) := by
          dsimp [c1, c2]
          rw [show (2 : ℝ) * ((-1 : ℝ) ^ (k : ℕ) *
              (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) * (1 / 2) =
              (-1 : ℝ) ^ (k : ℕ) * (2 * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) / 2 by ring,
            ← hsub]
          ring
        rw [h1, h2]
        have hsplit_e :
            ((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • (f1 + f2) +
                ((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • (f1 - f2) =
              ((-1 : ℝ) ^ (k : ℕ) * c1) • f1 + ((-1 : ℝ) ^ (k : ℕ) * c2) • f2 := by
          rw [smul_add, smul_sub]
          have hA :
              ((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • f1 +
                  ((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • f1 =
                ((-1 : ℝ) ^ (k : ℕ) * c1) • f1 := by
            rw [← add_smul]
            congr 1
            ring
          have hB :
              ((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • f2 -
                  ((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • f2 =
                ((-1 : ℝ) ^ (k : ℕ) * c2) • f2 := by
            rw [← sub_smul]
            congr 1
            ring
          calc
            ((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • f1 +
                ((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • f2 +
                (((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • f1 -
                  ((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • f2) =
                (((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • f1 +
                  ((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • f1) +
                  (((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • f2 -
                    ((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • f2) := by abel
            _ = ((-1 : ℝ) ^ (k : ℕ) * c1) • f1 + ((-1 : ℝ) ^ (k : ℕ) * c2) • f2 := by
                rw [hA, hB]
        exact hsplit_e.symm
      · have hm_pow : (-1 : ℝ) ^ m = -1 := (Nat.not_even_iff_odd.mp heven).neg_one_pow
        have hpow : (-1 : ℝ) ^ ((k : ℕ) + m) = -((-1 : ℝ) ^ (k : ℕ)) := by
          rw [pow_add, hm_pow, mul_neg_one]
        simp only [heven, ↓reduceIte]
        rw [hpow, neg_mul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have h1 :
            (2 : ℝ) *
                ((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) * (1 / 2) =
              (-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2) := by
          dsimp [c1, c2]
          rw [show (2 : ℝ) * ((-1 : ℝ) ^ (k : ℕ) *
              (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) * (1 / 2) =
              (-1 : ℝ) ^ (k : ℕ) * (2 * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) / 2 by ring,
            ← hsub]
          ring
        have h2 :
            (2 : ℝ) * ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k)) * (1 / 2) =
              (-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2) := by
          dsimp [c1, c2]
          rw [show (2 : ℝ) * ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k)) *
              (1 / 2) = (-1 : ℝ) ^ (k : ℕ) * (2 * Real.cot (φ - equispacedNode m φ₀ k)) / 2 by
            ring, ← hadd]
          ring
        rw [h1, h2]
        have hsplit_o :
            ((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • (f1 + f2) +
                ((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • (f1 - f2) =
              ((-1 : ℝ) ^ (k : ℕ) * c1) • f1 + (-((-1 : ℝ) ^ (k : ℕ) * c2)) • f2 := by
          rw [smul_add, smul_sub]
          have hA :
              ((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • f1 +
                  ((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • f1 =
                ((-1 : ℝ) ^ (k : ℕ) * c1) • f1 := by
            rw [← add_smul]
            congr 1
            ring
          have hB :
              ((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • f2 -
                  ((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • f2 =
                (-((-1 : ℝ) ^ (k : ℕ) * c2)) • f2 := by
            rw [← sub_smul]
            congr 1
            ring
          calc
            ((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • f1 +
                ((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • f2 +
                (((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • f1 -
                  ((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • f2) =
                (((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • f1 +
                  ((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • f1) +
                  (((-1 : ℝ) ^ (k : ℕ) * ((c1 - c2) / 2)) • f2 -
                    ((-1 : ℝ) ^ (k : ℕ) * ((c1 + c2) / 2)) • f2) := by abel
            _ = ((-1 : ℝ) ^ (k : ℕ) * c1) • f1 + (-((-1 : ℝ) ^ (k : ℕ) * c2)) • f2 := by
                rw [hA, hB]
        exact hsplit_o.symm
    rw [hpair_den, hpair_num]
    by_cases heven : Even m
    · simp only [heven, ↓reduceIte, mul_inv, smul_smul]
      congr 1
      ring
    · simp only [heven, ↓reduceIte, mul_inv, smul_smul]
      congr 1
      ring

/-- Corollary: when `f : Fin (2 * m) → E` is $\pi$-periodic on the nodes
(`f (k + m) = f k`), `henriciBarycentricEval m φ₀ f` reduces identically to
`piPeriodicBarycentricEval m φ₀ (fun k ↦ f k)`. -/
theorem henriciBarycentricEval_eq_piPeriodic_of_periodic {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ)
    (f : Fin (2 * m) → E)
    (hper : ∀ k : Fin m, f ⟨(k : ℕ) + m, by omega⟩ = f ⟨(k : ℕ), by omega⟩) (φ : ℝ) :
    henriciBarycentricEval m φ₀ f φ =
      piPeriodicBarycentricEval m φ₀ (fun k ↦ f ⟨(k : ℕ), by omega⟩) φ := by
  have heq := henriciBarycentricEval_eq_bmcLongitudeEval hm φ₀ f φ
  dsimp only at heq
  have huEven :
      (fun k : Fin m ↦ (1 / 2 : ℝ) • (f ⟨(k : ℕ), by omega⟩ + f ⟨(k : ℕ) + m, by omega⟩)) =
        fun k : Fin m ↦ f ⟨(k : ℕ), by omega⟩ := by
    funext k
    rw [hper k, ← two_smul ℝ, smul_smul]
    norm_num
  have huOdd :
      (fun k : Fin m ↦ (1 / 2 : ℝ) • (f ⟨(k : ℕ), by omega⟩ - f ⟨(k : ℕ) + m, by omega⟩)) =
        0 := by
    funext k
    rw [hper k, sub_self, smul_zero]
    rfl
  rw [heq, bmcLongitudeEval_def, huEven, huOdd,
    piAntiperiodicBarycentricEval_eq_sum_cardinalBasis hm]
  simp

/-- Corollary: when `f : Fin (2 * m) → E` is $\pi$-antiperiodic on the nodes
(`f (k + m) = -f k`), `henriciBarycentricEval m φ₀ f` reduces identically to
`piAntiperiodicBarycentricEval m φ₀ (fun k ↦ f k)`. -/
theorem henriciBarycentricEval_eq_piAntiperiodic_of_antiperiodic {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ)
    (f : Fin (2 * m) → E)
    (hanti : ∀ k : Fin m, f ⟨(k : ℕ) + m, by omega⟩ = -f ⟨(k : ℕ), by omega⟩) (φ : ℝ) :
    henriciBarycentricEval m φ₀ f φ =
      piAntiperiodicBarycentricEval m φ₀ (fun k ↦ f ⟨(k : ℕ), by omega⟩) φ := by
  have heq := henriciBarycentricEval_eq_bmcLongitudeEval hm φ₀ f φ
  dsimp only at heq
  have huEven :
      (fun k : Fin m ↦ (1 / 2 : ℝ) • (f ⟨(k : ℕ), by omega⟩ + f ⟨(k : ℕ) + m, by omega⟩)) =
        0 := by
    funext k
    rw [hanti k, add_neg_cancel, smul_zero]
    rfl
  have huOdd :
      (fun k : Fin m ↦ (1 / 2 : ℝ) • (f ⟨(k : ℕ), by omega⟩ - f ⟨(k : ℕ) + m, by omega⟩)) =
        fun k : Fin m ↦ f ⟨(k : ℕ), by omega⟩ := by
    funext k
    rw [hanti k, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  rw [heq, bmcLongitudeEval_def, huEven, huOdd,
    piPeriodicBarycentricEval_eq_sum_cardinalBasis hm]
  simp

end MainTheorems

end Trigonometric
