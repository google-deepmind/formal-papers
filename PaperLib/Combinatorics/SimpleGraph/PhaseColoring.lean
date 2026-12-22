module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Analysis.Fourier.Fejer

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Root-of-Unity Fejér Phase Kernels and Graph Coloring Penalty Formulations

This module develops the unnormalized trigonometric and complex bivariate Fejér kernels of order
`k` and establishes exact energy characterizations of proper `k`-colorings of finite simple graphs
both via unit-circle complex oscillator phases and via one-hot binary/Ising spin assignments, all
under standard Lean axioms.

Given a finite simple graph `G` and `k ≥ 1`, the bivariate geometric polynomial kernel
`Φ_k(z, w) = ‖∑_{m < k} (z * star w)^m‖²` is smooth on `ℂ × ℂ`, agrees with the rational quotient
`‖(1 - (z * star w)^k) / (1 - z * star w)‖²` off the removable diagonal `z * star w = 1`, reduces
on the unit circle to the trigonometric Fejér quotient `sin²(k θ / 2) / sin²(θ / 2)` (and to `k`
times `TauCeti.fejerKernel`), and vanishes on the unit torus if and only if `z^k = w^k` and
`z ≠ w`. Summing `Φ_k(ψ u, ψ v)` over the edges of `G` yields a nonnegative energy functional
whose zero locus on the continuous unit torus `{ψ : V → ℂ | ∀ v, ‖ψ v‖ = 1}` is nonempty if and
only if `G.Colorable k` (with constant `k`-th powers on each connected component selecting roots of
unity). We likewise formalize the one-hot binary/Ising coloring energy (Lucas 2014) and prove its
exact zero-energy equivalence with `G.Colorable k`.

## Main definitions

- `PaperLib.SimpleGraph.fejerTrigKernel`: unnormalized trigonometric Fejér kernel
  `φ_k(θ) = ‖∑_{m < k} exp(i m θ)‖²`.
- `PaperLib.SimpleGraph.complexFejerKernel`: smooth bivariate complex geometric kernel
  `Φ_k(z, w) = ‖∑_{m < k} (z * star w)^m‖²`.
- `PaperLib.SimpleGraph.discretePhase`: canonical `k`-th root of unity `exp(2π i c / k)` of color
  `c : Fin k`.
- `PaperLib.SimpleGraph.phaseColoringEnergy`: edge-summed complex phase coloring energy on a finite
  simple graph `G`.
- `PaperLib.SimpleGraph.isingColoringEnergy`: one-hot Ising spin penalty Hamiltonian for
  `k`-coloring on `V × Fin k → ℤˣ`.

## Main results

- **Kernel identities & regularity**: `PaperLib.SimpleGraph.fejerTrigKernel_zero_angle`,
  `PaperLib.SimpleGraph.fejerTrigKernel_two_pi_int_mul`,
  `PaperLib.SimpleGraph.fejerTrigKernel_eq_mul_fejerKernel`,
  `PaperLib.SimpleGraph.fejerTrigKernel_eq_norm_div_sq`,
  `PaperLib.SimpleGraph.fejerTrigKernel_eq_sin_sq_div`,
  `PaperLib.SimpleGraph.fejerTrigKernel_two_pi_div_eq_zero_iff`,
  `PaperLib.SimpleGraph.complexFejerKernel_symm`,
  `PaperLib.SimpleGraph.complexFejerKernel_mul_left_of_norm_eq_one`,
  `PaperLib.SimpleGraph.complexFejerKernel_eq_norm_div_sq`,
  `PaperLib.SimpleGraph.contDiff_complexFejerKernel`,
  `PaperLib.SimpleGraph.complexFejerKernel_eq_zero_iff`,
  `PaperLib.SimpleGraph.complexFejerKernel_eq_zero_iff_of_norm_eq_one`.
- **Graph coloring equivalences**:
  `PaperLib.SimpleGraph.phaseColoringEnergy_discretePhase_eq_zero_iff`,
  `PaperLib.SimpleGraph.exists_unit_phaseColoringEnergy_eq_zero_iff_colorable`,
  `PaperLib.SimpleGraph.exists_isingColoringEnergy_eq_zero_iff_colorable`.

## References

* L. Fejér, *Untersuchungen über trigonometrische Reihen*, Math. Ann. 58 (1904), 51–69,
  doi:10.1007/BF01447779.
* A. Lucas, *Ising formulations of many NP problems*, Frontiers in Physics 2 (2014), 5,
  doi:10.3389/fphy.2014.00005.
* Natalia G. Berloff, *Complex matter field universal models with optimal scaling for solving
  combinatorial optimization problems*, arXiv:2201.10595 (2022) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators ComplexConjugate

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

variable {V : Type u}

/-! ### 1. Trigonometric and Bivariate Complex Fejér Kernels -/

/-- The unnormalized trigonometric Fejér kernel `φ_k(θ) = ‖∑_{m < k} exp(i m θ)‖²` of order `k`
at real phase angle `θ`. -/
noncomputable def fejerTrigKernel (k : ℕ) (θ : ℝ) : ℝ :=
  ‖∑ m ∈ Finset.range k, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ^ 2

/-- The smooth bivariate complex geometric kernel `Φ_k(z, w) = ‖∑_{m < k} (z * star w)^m‖²`,
extending the rational quotient `‖(1 - (z * star w)^k) / (1 - z * star w)‖²` continuously across
the diagonal `z * star w = 1`. -/
noncomputable def complexFejerKernel (k : ℕ) (z w : ℂ) : ℝ :=
  ‖∑ m ∈ Finset.range k, (z * star w) ^ m‖ ^ 2

/-- Geometric-polynomial norm-squared representation of `complexFejerKernel`. -/
theorem complexFejerKernel_eq_norm_geom_sum_sq (k : ℕ) (z w : ℂ) :
    complexFejerKernel k z w = ‖∑ m ∈ Finset.range k, (z * star w) ^ m‖ ^ 2 := by
  rfl

@[simp]
theorem fejerTrigKernel_zero_order (θ : ℝ) : fejerTrigKernel 0 θ = 0 := by
  simp [fejerTrigKernel]

@[simp]
theorem complexFejerKernel_zero_order (z w : ℂ) : complexFejerKernel 0 z w = 0 := by
  simp [complexFejerKernel]

@[simp]
theorem fejerTrigKernel_one_order (θ : ℝ) : fejerTrigKernel 1 θ = 1 := by
  simp [fejerTrigKernel]

@[simp]
theorem complexFejerKernel_one_order (z w : ℂ) : complexFejerKernel 1 z w = 1 := by
  simp [complexFejerKernel]

/-- Nonnegativity of `fejerTrigKernel`. -/
theorem fejerTrigKernel_nonneg (k : ℕ) (θ : ℝ) : 0 ≤ fejerTrigKernel k θ :=
  sq_nonneg _

/-- Nonnegativity of `complexFejerKernel`. -/
theorem complexFejerKernel_nonneg (k : ℕ) (z w : ℂ) : 0 ≤ complexFejerKernel k z w :=
  sq_nonneg _

private lemma contDiff_norm_sq_complex : ContDiff ℝ ⊤ (fun z : ℂ ↦ ‖z‖ ^ 2) := by
  have heq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
    ext z
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [heq]
  exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

/-- Smoothness (`C^∞` over `ℝ`) of the bivariate complex Fejér kernel on `ℂ × ℂ`. -/
@[fun_prop]
theorem contDiff_complexFejerKernel (k : ℕ) :
    ContDiff ℝ ⊤ (fun p : ℂ × ℂ ↦ complexFejerKernel k p.1 p.2) := by
  have hsum : ContDiff ℝ ⊤ (fun p : ℂ × ℂ ↦ ∑ m ∈ Finset.range k, (p.1 * star p.2) ^ m) := by
    refine ContDiff.sum fun m _ ↦ ?_
    have hconj : ContDiff ℝ ⊤ (fun p : ℂ × ℂ ↦ star p.2) :=
      Complex.conjCLE.contDiff.comp contDiff_snd
    exact (contDiff_fst.mul hconj).pow m
  exact contDiff_norm_sq_complex.comp hsum

/-- Smoothness (`C^∞` over `ℝ`) of `fejerTrigKernel`. -/
@[fun_prop]
theorem contDiff_fejerTrigKernel (k : ℕ) : ContDiff ℝ ⊤ (fejerTrigKernel k) := by
  have hsum : ContDiff ℝ ⊤
      (fun θ : ℝ ↦ ∑ m ∈ Finset.range k, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) := by
    refine ContDiff.sum fun m _ ↦ ?_
    have hlin : ContDiff ℝ ⊤ (fun θ : ℝ ↦ Complex.I * (m : ℂ) * (Complex.ofRealCLM θ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    exact Complex.contDiff_exp.comp hlin
  exact contDiff_norm_sq_complex.comp hsum

/-- Hermitian symmetry `Φ_k(z, w) = Φ_k(w, z)` for all `z, w ∈ ℂ` (including unequal moduli). -/
theorem complexFejerKernel_symm (k : ℕ) (z w : ℂ) :
    complexFejerKernel k z w = complexFejerKernel k w z := by
  unfold complexFejerKernel
  have hconj :
      star (∑ m ∈ Finset.range k, (z * star w) ^ m) =
        ∑ m ∈ Finset.range k, (w * star z) ^ m := by
    rw [← starRingEnd_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_pow, map_mul, starRingEnd_apply, starRingEnd_apply, star_star, mul_comm]
  rw [← hconj, norm_star]

/-- Global `U(1)` gauge invariance `Φ_k(α z, α w) = Φ_k(z, w)` when `‖α‖ = 1`. -/
theorem complexFejerKernel_mul_left_of_norm_eq_one (k : ℕ) {α : ℂ} (hα : ‖α‖ = 1) (z w : ℂ) :
    complexFejerKernel k (α * z) (α * w) = complexFejerKernel k z w := by
  have hmul : α * star α = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα, one_pow,
      Complex.ofReal_one]
  unfold complexFejerKernel
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner : α * z * star (α * w) = z * star w := by
    calc
      α * z * star (α * w) = (α * star α) * (z * star w) := by
        rw [star_mul']
        ring
      _ = z * star w := by rw [hmul, one_mul]
  rw [hinner]

/-- Evaluation of `complexFejerKernel` on unit-modulus exponentials recovers `fejerTrigKernel` of
the phase difference. -/
theorem complexFejerKernel_exp (k : ℕ) (θ₁ θ₂ : ℝ) :
    complexFejerKernel k (Complex.exp (Complex.I * θ₁)) (Complex.exp (Complex.I * θ₂)) =
      fejerTrigKernel k (θ₁ - θ₂) := by
  unfold complexFejerKernel fejerTrigKernel
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hstar : star (Complex.exp (Complex.I * θ₂)) = Complex.exp (-(Complex.I * θ₂)) := by
    rw [← starRingEnd_apply, ← Complex.exp_conj]
    congr 1
    simp [mul_comm]
  rw [hstar, ← Complex.exp_add, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- At `z * star w = 1`, `complexFejerKernel k z w = k²`. -/
theorem complexFejerKernel_of_mul_star_eq_one (k : ℕ) {z w : ℂ} (h : z * star w = 1) :
    complexFejerKernel k z w = (k : ℝ) ^ 2 := by
  unfold complexFejerKernel
  rw [Finset.sum_congr rfl fun m _ ↦ by rw [h, one_pow]]
  simp

/-- On the unit circle (`‖z‖ = 1`), `complexFejerKernel k z z = k²`. -/
@[simp]
theorem complexFejerKernel_self_of_norm_eq_one (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    complexFejerKernel k z z = (k : ℝ) ^ 2 := by
  apply complexFejerKernel_of_mul_star_eq_one
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

/-- At `θ = 0`, `fejerTrigKernel k 0 = k²`. -/
@[simp]
theorem fejerTrigKernel_zero_angle (k : ℕ) : fejerTrigKernel k 0 = (k : ℝ) ^ 2 := by
  simp [fejerTrigKernel]

/-- At integer multiples of `2π`, `fejerTrigKernel k (2 * π * n) = k²`. -/
theorem fejerTrigKernel_two_pi_int_mul (k : ℕ) (n : ℤ) :
    fejerTrigKernel k (2 * Real.pi * n) = (k : ℝ) ^ 2 := by
  unfold fejerTrigKernel
  have hterm (m : ℕ) :
      Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) = 1 := by
    have hexp :
        Complex.I * (m : ℂ) * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
          ((m : ℤ) * n : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
  simp

/-- Bridge to `TauCeti.fejerKernel`: `fejerTrigKernel k θ` equals `k` times the normalized
`2π`-periodic Fejér kernel of `TauCeti`. -/
theorem fejerTrigKernel_eq_mul_fejerKernel (k : ℕ) (θ : ℝ) :
    fejerTrigKernel k θ =
      (k : ℝ) * TauCeti.fejerKernel (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [TauCeti.fejerKernel_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), one_mul]
    unfold fejerTrigKernel
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [AddCircle.fourier_coe_apply]
    congr 1
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
    push_cast
    field_simp [hpi]

/-- Rational quotient form `Φ_k(z, w) = ‖(1 - (z * star w)^k) / (1 - z * star w)‖²` away from the
removable singularity `z * star w = 1`. -/
theorem complexFejerKernel_eq_norm_div_sq (k : ℕ) {z w : ℂ} (h : z * star w ≠ 1) :
    complexFejerKernel k z w = ‖(1 - (z * star w) ^ k) / (1 - z * star w)‖ ^ 2 := by
  have hsub : 1 - z * star w ≠ 0 := sub_ne_zero.mpr h.symm
  have hgeom :
      (∑ m ∈ Finset.range k, (z * star w) ^ m) =
        (1 - (z * star w) ^ k) / (1 - z * star w) := by
    rw [eq_div_iff hsub]
    linear_combination -geom_sum_mul (z * star w) k
  unfold complexFejerKernel
  rw [hgeom]

/-- Rational quotient form `φ_k(θ) = ‖(1 - exp(i k θ)) / (1 - exp(i θ))‖²` when `exp(i θ) ≠ 1`. -/
theorem fejerTrigKernel_eq_norm_div_sq (k : ℕ) {θ : ℝ} (h : Complex.exp (Complex.I * θ) ≠ 1) :
    fejerTrigKernel k θ =
      ‖(1 - Complex.exp (Complex.I * (k : ℂ) * θ)) / (1 - Complex.exp (Complex.I * θ))‖ ^ 2 := by
  have hexp : fejerTrigKernel k θ = complexFejerKernel k (Complex.exp (Complex.I * θ)) 1 := by
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero] using
      (complexFejerKernel_exp k θ 0).symm
  rw [hexp, complexFejerKernel_eq_norm_div_sq k (by simpa using h)]
  have hmul :
      (Complex.exp (Complex.I * (θ : ℂ)) * star (1 : ℂ)) ^ k =
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
    rw [star_one, mul_one, ← Complex.exp_natCast_mul]
    congr 1
    ring
  rw [hmul, star_one, mul_one]

private lemma norm_one_sub_exp_I_mul_sq (α : ℝ) :
    ‖1 - Complex.exp (Complex.I * (α : ℂ))‖ ^ 2 = 4 * Real.sin (α / 2) ^ 2 := by
  have hexp : Complex.exp (Complex.I * (α : ℂ)) = Complex.exp ((α : ℂ) * Complex.I) := by
    rw [mul_comm]
  rw [hexp, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
    Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
  have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hhalf : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have h2 : α = 2 * (α / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  nlinarith

/-- Trigonometric Fejér quotient identity `φ_k(θ) = sin²(k θ / 2) / sin²(θ / 2)` whenever
`sin(θ / 2) ≠ 0`. -/
theorem fejerTrigKernel_eq_sin_sq_div (k : ℕ) {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    fejerTrigKernel k θ = Real.sin ((k : ℝ) * θ / 2) ^ 2 / Real.sin (θ / 2) ^ 2 := by
  have hden_pos : 0 < ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
    rw [norm_one_sub_exp_I_mul_sq]
    positivity
  have hexp_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at hden_pos
    exact lt_irrefl 0 hden_pos
  rw [fejerTrigKernel_eq_norm_div_sq k hexp_ne, norm_div, div_pow]
  have hnum : Complex.I * (k : ℂ) * (θ : ℂ) = Complex.I * (((k : ℝ) * θ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hnum, norm_one_sub_exp_I_mul_sq, norm_one_sub_exp_I_mul_sq]
  field_simp [hsin]

/-- Exact root-of-unity zero locus of `complexFejerKernel` for `k ≥ 1`:
`Φ_k(z, w) = 0 ↔ (z * star w)^k = 1 ∧ z * star w ≠ 1`. -/
theorem complexFejerKernel_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) {z w : ℂ} :
    complexFejerKernel k z w = 0 ↔ (z * star w) ^ k = 1 ∧ z * star w ≠ 1 := by
  by_cases h1 : z * star w = 1
  · simp only [h1, one_pow, ne_eq, not_true_eq_false, and_false, iff_false]
    rw [complexFejerKernel_of_mul_star_eq_one k h1]
    positivity
  · rw [complexFejerKernel_eq_norm_div_sq k h1, sq_eq_zero_iff, norm_eq_zero,
      div_eq_zero_iff]
    have hsub : 1 - z * star w ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    simp only [hsub, or_false]
    rw [sub_eq_zero, eq_comm]
    exact ⟨fun h ↦ ⟨h, h1⟩, fun h ↦ h.1⟩

/-- When `‖w‖ = 1` and `k ≥ 1`, `Φ_k(z, w) = 0 ↔ z^k = w^k ∧ z ≠ w`. -/
theorem complexFejerKernel_eq_zero_iff_of_norm_eq_one {k : ℕ} (hk : 1 ≤ k) {z w : ℂ}
    (hw : ‖w‖ = 1) :
    complexFejerKernel k z w = 0 ↔ z ^ k = w ^ k ∧ z ≠ w := by
  rw [complexFejerKernel_eq_zero_iff hk]
  have hw_conj : star w * w = 1 := by
    rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow,
      Complex.ofReal_one]
  have heq1 : z * star w = 1 ↔ z = w := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc
        z = z * (star w * w) := by rw [hw_conj, mul_one]
        _ = (z * star w) * w := by ring
        _ = w := by rw [h, one_mul]
    · subst h
      rw [mul_comm]
      exact hw_conj
  have heqk : (z * star w) ^ k = 1 ↔ z ^ k = w ^ k := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc
        z ^ k = z ^ k * (star w * w) ^ k := by rw [hw_conj, one_pow, mul_one]
        _ = (z * star w) ^ k * w ^ k := by ring
        _ = w ^ k := by rw [h, one_mul]
    · calc
        (z * star w) ^ k = z ^ k * (star w) ^ k := mul_pow z (star w) k
        _ = w ^ k * (star w) ^ k := by rw [h]
        _ = (w * star w) ^ k := (mul_pow w (star w) k).symm
        _ = 1 := by rw [mul_comm, hw_conj, one_pow]
  rw [heqk, ne_eq, heq1]

/-- Exact zero locus of `fejerTrigKernel` for `k ≥ 1`:
`φ_k(θ) = 0 ↔ exp(i k θ) = 1 ∧ exp(i θ) ≠ 1`. -/
theorem fejerTrigKernel_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} :
    fejerTrigKernel k θ = 0 ↔
      Complex.exp (Complex.I * (k : ℂ) * θ) = 1 ∧ Complex.exp (Complex.I * θ) ≠ 1 := by
  have hexp : fejerTrigKernel k θ = complexFejerKernel k (Complex.exp (Complex.I * θ)) 1 := by
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero] using
      (complexFejerKernel_exp k θ 0).symm
  rw [hexp, complexFejerKernel_eq_zero_iff hk, star_one, mul_one, ← Complex.exp_natCast_mul]
  have hmul : (k : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * (k : ℂ) * (θ : ℂ) := by ring
  rw [hmul]

/-- At discrete `k`-th root angles `2π j / k` (`j ∈ ℤ`, `k ≥ 1`), `fejerTrigKernel` vanishes if
and only if `k` does not divide `j`, and equals `k²` when `k ∣ j`. -/
theorem fejerTrigKernel_two_pi_div_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    fejerTrigKernel k (2 * Real.pi * j / k) = 0 ↔ ¬ (k : ℤ) ∣ j := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fejerTrigKernel_eq_zero_iff hk]
  have htop : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi * j / k : ℝ) : ℂ)) = 1 := by
    have hcancel :
        Complex.I * (k : ℂ) * ((2 * Real.pi * j / k : ℝ) : ℂ) =
          (j : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hk0]
    rw [hcancel, Complex.exp_int_mul_two_pi_mul_I]
  simp only [htop, true_and, ne_eq]
  refine not_iff_not.mpr ?_
  have harg :
      Complex.I * ((2 * Real.pi * j / k : ℝ) : ℂ) =
        ((j : ℂ) / (k : ℂ)) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
  · have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hdiv : (j : ℂ) / (k : ℂ) = (m : ℂ) := mul_right_cancel₀ hpi hm
    rw [div_eq_iff hk0] at hdiv
    have hj : (j : ℂ) = ((k : ℤ) * m : ℤ) := by
      push_cast
      linear_combination hdiv
    exact_mod_cast hj
  · subst hm
    push_cast
    field_simp [hk0]

/-! ### 2. Complex Phase Coloring Energy on Finite Simple Graphs -/

/-- The canonical discrete `k`-th root of unity `exp(2π i c / k)` representing color `c : Fin k`. -/
noncomputable def discretePhase {k : ℕ} (c : Fin k) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (k : ℂ))

/-- Explicit exponential representation of `discretePhase c`. -/
theorem discretePhase_eq_exp {k : ℕ} (c : Fin k) :
    discretePhase c = Complex.exp (2 * Real.pi * Complex.I * (c.val : ℂ) / (k : ℂ)) := by
  rfl

/-- At color `0 : Fin k`, `discretePhase 0 = 1`. -/
@[simp]
theorem discretePhase_zero {k : ℕ} [NeZero k] : discretePhase (0 : Fin k) = 1 := by
  simp [discretePhase]

/-- Every `discretePhase c` lies on the unit circle `‖discretePhase c‖ = 1`. -/
@[simp]
theorem norm_discretePhase {k : ℕ} (c : Fin k) : ‖discretePhase c‖ = 1 := by
  unfold discretePhase
  have harg :
      2 * Real.pi * Complex.I * (c.val : ℂ) / (k : ℂ) =
        ((2 * Real.pi * c.val / k : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Every `discretePhase c` (`k ≥ 1`) is a `k`-th root of unity. -/
theorem discretePhase_pow {k : ℕ} (hk : 1 ≤ k) (c : Fin k) : (discretePhase c) ^ k = 1 := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold discretePhase
  rw [← Complex.exp_natCast_mul]
  have harg :
      (k : ℂ) * (2 * Real.pi * Complex.I * (c.val : ℂ) / (k : ℂ)) =
        ((c.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hk0]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- Injectivity of `discretePhase : Fin k → ℂ`. -/
theorem discretePhase_injective {k : ℕ} : Function.Injective (discretePhase (k := k)) := by
  intro a b hab
  by_cases hk : k = 0
  · exact Fin.elim0 (hk ▸ a)
  · have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    unfold discretePhase at hab
    rw [Complex.exp_eq_exp_iff_exists_int] at hab
    obtain ⟨m, hm⟩ := hab
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hrel : ((a.val : ℤ) - (b.val : ℤ) : ℂ) = (m * k : ℤ) := by
      have h1 :
          (2 * Real.pi * Complex.I) * (((a.val : ℂ) - (b.val : ℂ)) / (k : ℂ)) =
            (2 * Real.pi * Complex.I) * (m : ℂ) := by
        linear_combination hm
      have h2 := mul_left_cancel₀ hpi h1
      rw [div_eq_iff hk0] at h2
      push_cast
      linear_combination h2
    have hint : (a.val : ℤ) - (b.val : ℤ) = m * k := by exact_mod_cast hrel
    have hab_lt : |(a.val : ℤ) - (b.val : ℤ)| < k := by
      rw [abs_lt]
      have ha : (a.val : ℤ) < k := Int.ofNat_lt.mpr a.isLt
      have hb : (b.val : ℤ) < k := Int.ofNat_lt.mpr b.isLt
      exact ⟨by linarith [ha, hb], by linarith [ha, hb]⟩
    have hm0 : m = 0 := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hne
      have hk_abs : |(k : ℤ)| = (k : ℤ) := abs_of_nonneg (Nat.cast_nonneg k)
      have hge : (k : ℤ) ≤ |m * (k : ℤ)| := by
        rw [abs_mul, hk_abs]
        nlinarith
      rw [← hint] at hge
      linarith
    rw [hm0, zero_mul, sub_eq_zero] at hint
    exact Fin.ext (Int.ofNat.inj hint)

/-- On an undirected edge `e : Sym2 V`, `Sym2.lift` applies `complexFejerKernel k (ψ u) (ψ v)`
unambiguously by Hermitian symmetry. -/
noncomputable def edgePhasePenalty (k : ℕ) (ψ : V → ℂ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ complexFejerKernel k (ψ u) (ψ v),
    fun u v ↦ complexFejerKernel_symm k (ψ u) (ψ v)⟩ e

@[simp]
theorem edgePhasePenalty_mk (k : ℕ) (ψ : V → ℂ) (u v : V) :
    edgePhasePenalty k ψ s(u, v) = complexFejerKernel k (ψ u) (ψ v) := by
  rfl

/-- The complex phase coloring energy `∑_{e ∈ E(G)} Φ_k(ψ u, ψ v)` of a finite simple graph `G`. -/
noncomputable def phaseColoringEnergy [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (ψ : V → ℂ) : ℝ :=
  ∑ e ∈ G.edgeFinset, edgePhasePenalty k ψ e

/-- Nonnegativity of `phaseColoringEnergy` for all complex fields `ψ : V → ℂ`. -/
theorem phaseColoringEnergy_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (ψ : V → ℂ) : 0 ≤ phaseColoringEnergy G k ψ :=
  Finset.sum_nonneg fun e _ ↦
    Sym2.ind (fun u v ↦ by simpa only [edgePhasePenalty_mk] using
      complexFejerKernel_nonneg k (ψ u) (ψ v)) e

/-- Vanishing of `phaseColoringEnergy` is equivalent to edgewise vanishing of
`complexFejerKernel`. -/
theorem phaseColoringEnergy_eq_zero_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (ψ : V → ℂ) :
    phaseColoringEnergy G k ψ = 0 ↔
      ∀ u v : V, G.Adj u v → complexFejerKernel k (ψ u) (ψ v) = 0 := by
  unfold phaseColoringEnergy
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦
    Sym2.ind (fun u v ↦ by simpa only [edgePhasePenalty_mk] using
      complexFejerKernel_nonneg k (ψ u) (ψ v)) e)]
  refine ⟨fun h u v huv ↦ ?_, fun h e he ↦ ?_⟩
  · simpa only [edgePhasePenalty_mk] using h s(u, v) (G.mem_edgeFinset.mpr huv)
  · refine Sym2.ind (fun u v he' ↦ ?_) e he
    simpa only [edgePhasePenalty_mk] using h u v (G.mem_edgeFinset.mp he')

/-- On discrete `k`-th root phases `v ↦ discretePhase (c v)` (`k ≥ 1`), `phaseColoringEnergy`
vanishes if and only if `c : V → Fin k` is a proper vertex coloring of `G`. -/
theorem phaseColoringEnergy_discretePhase_eq_zero_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (c : V → Fin k) :
    phaseColoringEnergy G k (fun v ↦ discretePhase (c v)) = 0 ↔
      ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [phaseColoringEnergy_eq_zero_iff]
  refine ⟨fun h u v huv hceq ↦ ?_, fun h u v huv ↦ ?_⟩
  · have hzero := h u v huv
    rw [complexFejerKernel_eq_zero_iff_of_norm_eq_one hk
      (norm_discretePhase (c v))] at hzero
    exact hzero.2 (congrArg discretePhase hceq)
  · rw [complexFejerKernel_eq_zero_iff_of_norm_eq_one hk
      (norm_discretePhase (c v))]
    refine ⟨?_, fun hph ↦ h huv (discretePhase_injective hph)⟩
    rw [discretePhase_pow hk, discretePhase_pow hk]

private lemma reachable_pow_eq {G : SimpleGraph V} {k : ℕ} {ψ : V → ℂ}
    (hadj : ∀ u v : V, G.Adj u v → ψ u ^ k = ψ v ^ k) {u v : V} (hr : G.Reachable u v) :
    ψ u ^ k = ψ v ^ k := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons a b c hab _ ih => exact (hadj a b hab).trans ih

/-- **Continuous Unit-Torus Characterization of Graph `k`-Colorability**: for every finite simple
graph `G` and `k ≥ 1`, there exists a unit-amplitude complex field `ψ : V → ℂ` (`∀ v, ‖ψ v‖ = 1`)
with `phaseColoringEnergy G k ψ = 0` if and only if `G.Colorable k`. -/
theorem exists_unit_phaseColoringEnergy_eq_zero_iff_colorable [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    (∃ ψ : V → ℂ, (∀ v, ‖ψ v‖ = 1) ∧ phaseColoringEnergy G k ψ = 0) ↔ G.Colorable k := by
  classical
  refine ⟨fun ⟨ψ, hunit, hzero⟩ ↦ ?_, fun ⟨C⟩ ↦ ?_⟩
  · rw [phaseColoringEnergy_eq_zero_iff] at hzero
    have hadj (u v : V) (huv : G.Adj u v) : ψ u ^ k = ψ v ^ k ∧ ψ u ≠ ψ v :=
      (complexFejerKernel_eq_zero_iff_of_norm_eq_one hk (hunit v)).mp (hzero u v huv)
    -- Choose one reference vertex per connected component to factor out global U(1) phases.
    let rep : G.ConnectedComponent → V := fun C ↦ C.exists_rep.choose
    have hrep (C : G.ConnectedComponent) : G.connectedComponentMk (rep C) = C :=
      C.exists_rep.choose_spec
    let relPhase : V → ℂ := fun v ↦ ψ v * star (ψ (rep (G.connectedComponentMk v)))
    have hrel_pow (v : V) : (relPhase v) ^ k = 1 := by
      have hr : G.Reachable (rep (G.connectedComponentMk v)) v :=
        ConnectedComponent.exact (hrep (G.connectedComponentMk v))
      have hpow := reachable_pow_eq (fun a b hab ↦ (hadj a b hab).1) hr
      have hconj :
          ψ (rep (G.connectedComponentMk v)) * star (ψ (rep (G.connectedComponentMk v))) = 1 := by
        rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          hunit (rep (G.connectedComponentMk v)), one_pow, Complex.ofReal_one]
      calc
        (relPhase v) ^ k = ψ v ^ k * (star (ψ (rep (G.connectedComponentMk v)))) ^ k :=
          mul_pow _ _ k
        _ = ψ (rep (G.connectedComponentMk v)) ^ k *
              (star (ψ (rep (G.connectedComponentMk v)))) ^ k := by rw [← hpow]
        _ = (ψ (rep (G.connectedComponentMk v)) *
              star (ψ (rep (G.connectedComponentMk v)))) ^ k := (mul_pow _ _ k).symm
        _ = 1 := by rw [hconj, one_pow]
    -- The `k`-th roots of unity lie in `(X^k - C 1).roots.toFinset`, which has cardinality `≤ k`.
    let P : Polynomial ℂ := Polynomial.X ^ k - Polynomial.C 1
    have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) 1
    let R : Finset ℂ := P.roots.toFinset
    have hmem_R (v : V) : relPhase v ∈ R := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp [P, Polynomial.IsRoot, hrel_pow v]
    have hcard_R : R.card ≤ k := by
      calc
        R.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = k := Polynomial.natDegree_X_pow_sub_C (n := k) (a := (1 : ℂ))
    let col : G.Coloring R := SimpleGraph.Coloring.mk (fun v ↦ ⟨relPhase v, hmem_R v⟩)
      fun {u v} huv heq ↦ by
        have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
          ConnectedComponent.sound ⟨Walk.cons huv Walk.nil⟩
        have hval : relPhase u = relPhase v := Subtype.ext_iff.mp heq
        dsimp only [relPhase] at hval
        rw [hcomp] at hval
        have hstar_ne : star (ψ (rep (G.connectedComponentMk v))) ≠ 0 := by
          rw [star_ne_zero, ← norm_ne_zero_iff, hunit]
          exact one_ne_zero
        exact (hadj u v huv).2 (mul_right_cancel₀ hstar_ne hval)
    have hcol_card : G.Colorable (Fintype.card R) := col.colorable
    rw [Fintype.card_coe] at hcol_card
    exact hcol_card.mono hcard_R
  · refine ⟨fun v ↦ discretePhase (C v), fun v ↦ norm_discretePhase (C v), ?_⟩
    exact (phaseColoringEnergy_discretePhase_eq_zero_iff G hk C).mpr fun u v huv ↦ C.valid huv

/-! ### 3. One-Hot Binary / Ising Graph Coloring Penalty (Lucas 2014) -/

/-- Binary `{0, 1}` occupation `(1 + s) / 2` associated with an Ising spin `s : ℤˣ`. -/
noncomputable def spinIndicator (s : ℤˣ) : ℝ :=
  (1 + ((s : ℤ) : ℝ)) / 2

/-- Spin `+1` has binary occupation indicator `1`. -/
@[simp]
theorem spinIndicator_one : spinIndicator 1 = 1 := by
  norm_num [spinIndicator]

/-- Spin `-1` has binary occupation indicator `0`. -/
@[simp]
theorem spinIndicator_neg_one : spinIndicator (-1) = 0 := by
  norm_num [spinIndicator]

theorem spinIndicator_eq_zero_or_one (s : ℤˣ) :
    spinIndicator s = 0 ∨ spinIndicator s = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num [spinIndicator]

theorem spinIndicator_nonneg (s : ℤˣ) : 0 ≤ spinIndicator s := by
  rcases spinIndicator_eq_zero_or_one s with h | h <;> linarith

private noncomputable def edgeIsingPenalty (k : ℕ) (s : V × Fin k → ℤˣ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ ∑ c : Fin k, spinIndicator (s (u, c)) * spinIndicator (s (v, c)),
    fun u v ↦ Finset.sum_congr rfl fun c _ ↦
      mul_comm (spinIndicator (s (u, c))) (spinIndicator (s (v, c)))⟩ e

private lemma edgeIsingPenalty_nonneg (k : ℕ) (s : V × Fin k → ℤˣ) (e : Sym2 V) :
    0 ≤ edgeIsingPenalty k s e :=
  Sym2.ind (fun u v ↦ by
    simpa only [edgeIsingPenalty, Sym2.lift_mk] using
      Finset.sum_nonneg fun c _ ↦
        mul_nonneg (spinIndicator_nonneg (s (u, c))) (spinIndicator_nonneg (s (v, c)))) e

/-- One-hot Ising graph coloring penalty Hamiltonian (Lucas 2014):
`H_{GC}(s) = ∑_{v ∈ V} (1 - ∑_{c < k} x_{vc})² + ∑_{e ∈ E(G)} ∑_{c < k} x_{uc} x_{vc}`,
where `x_{vc} = (1 + s_{vc}) / 2` for `s : V × Fin k → ℤˣ`. -/
noncomputable def isingColoringEnergy [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (s : V × Fin k → ℤˣ) : ℝ :=
  (∑ v : V, (1 - ∑ c : Fin k, spinIndicator (s (v, c))) ^ 2) +
    ∑ e ∈ G.edgeFinset, edgeIsingPenalty k s e

/-- Nonnegativity of `isingColoringEnergy` across all spin configurations. -/
theorem isingColoringEnergy_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (s : V × Fin k → ℤˣ) : 0 ≤ isingColoringEnergy G k s :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun e _ ↦ edgeIsingPenalty_nonneg k s e)

private lemma sum_spinIndicator_eq_one_iff {k : ℕ} (f : Fin k → ℤˣ) :
    (∑ c : Fin k, spinIndicator (f c)) = 1 ↔ ∃! c : Fin k, spinIndicator (f c) = 1 := by
  classical
  refine ⟨fun hsum ↦ ?_, fun ⟨c₀, hc₀, hunique⟩ ↦ ?_⟩
  · have hex : ∃ c : Fin k, spinIndicator (f c) = 1 := by
      by_contra hall
      push Not at hall
      have hzero : ∀ c : Fin k, spinIndicator (f c) = 0 := fun c ↦ by
        rcases spinIndicator_eq_zero_or_one (f c) with h0 | h1
        · exact h0
        · exact absurd h1 (hall c)
      simp [hzero] at hsum
    obtain ⟨c₀, hc₀⟩ := hex
    refine ⟨c₀, hc₀, fun c₁ hc₁ ↦ ?_⟩
    by_contra hne
    have hne' : c₀ ≠ c₁ := fun h ↦ hne h.symm
    have hge : (2 : ℝ) ≤ ∑ c : Fin k, spinIndicator (f c) := by
      have hsub : ({c₀, c₁} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      calc
        (2 : ℝ) = ∑ c ∈ ({c₀, c₁} : Finset (Fin k)), spinIndicator (f c) := by
          rw [Finset.sum_pair hne', hc₀, hc₁]
          norm_num
        _ ≤ ∑ c : Fin k, spinIndicator (f c) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ ↦ spinIndicator_nonneg (f c)
    linarith
  · rw [Finset.sum_eq_single c₀]
    · exact hc₀
    · intro c _ hne
      rcases spinIndicator_eq_zero_or_one (f c) with h0 | h1
      · exact h0
      · exact absurd (hunique c h1) hne
    · intro hnotmem
      exact absurd (Finset.mem_univ c₀) hnotmem

/-- **Exactness of Lucas's Ising Graph Coloring Penalty**: a zero-energy spin configuration
`s : V × Fin k → ℤˣ` exists if and only if `G.Colorable k`. -/
theorem exists_isingColoringEnergy_eq_zero_iff_colorable [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    (∃ s : V × Fin k → ℤˣ, isingColoringEnergy G k s = 0) ↔ G.Colorable k := by
  classical
  refine ⟨fun ⟨s, hzero⟩ ↦ ?_, fun ⟨C⟩ ↦ ?_⟩
  · unfold isingColoringEnergy at hzero
    have hnonneg1 : 0 ≤ ∑ v : V, (1 - ∑ c : Fin k, spinIndicator (s (v, c))) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnonneg2 : 0 ≤ ∑ e ∈ G.edgeFinset, edgeIsingPenalty k s e :=
      Finset.sum_nonneg fun e _ ↦ edgeIsingPenalty_nonneg k s e
    have h1 : (∑ v : V, (1 - ∑ c : Fin k, spinIndicator (s (v, c))) ^ 2) = 0 := by linarith
    have h2 : (∑ e ∈ G.edgeFinset, edgeIsingPenalty k s e) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h1
    have hone (v : V) : ∃! c : Fin k, spinIndicator (s (v, c)) = 1 := by
      have hv := sq_eq_zero_iff.mp (h1 v (Finset.mem_univ v))
      exact (sum_spinIndicator_eq_one_iff (fun c ↦ s (v, c))).mp (by linarith)
    let colFun : V → Fin k := fun v ↦ (hone v).exists.choose
    have hcolFun (v : V) : spinIndicator (s (v, colFun v)) = 1 :=
      (hone v).exists.choose_spec
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ edgeIsingPenalty_nonneg k s e)] at h2
    refine ⟨SimpleGraph.Coloring.mk colFun fun {u v} huv heq ↦ ?_⟩
    have hedge := h2 s(u, v) (G.mem_edgeFinset.mpr huv)
    simp only [edgeIsingPenalty, Sym2.lift_mk] at hedge
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦
      mul_nonneg (spinIndicator_nonneg _) (spinIndicator_nonneg _))] at hedge
    have hprod := hedge (colFun u) (Finset.mem_univ _)
    rw [hcolFun u, heq, hcolFun v] at hprod
    norm_num at hprod
  · refine ⟨fun p ↦ if p.2 = C p.1 then 1 else -1, ?_⟩
    unfold isingColoringEnergy
    have hspin (v : V) (c : Fin k) :
        spinIndicator (if c = C v then (1 : ℤˣ) else -1) = if c = C v then 1 else 0 := by
      by_cases h : c = C v <;> simp [h, spinIndicator]
    have h1 : (∑ v : V, (1 - ∑ c : Fin k, spinIndicator (if c = C v then 1 else -1)) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      simp [hspin]
    have h2 :
        (∑ e ∈ G.edgeFinset, edgeIsingPenalty k (fun p ↦ if p.2 = C p.1 then 1 else -1) e) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      refine Sym2.ind (fun u v he' ↦ ?_) e he
      have huv : G.Adj u v := G.mem_edgeFinset.mp he'
      simp only [edgeIsingPenalty, Sym2.lift_mk]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [hspin, hspin]
      by_cases hcu : c = C u
      · subst hcu
        have hcv : C u ≠ C v := C.valid huv
        simp [hcv]
      · simp [hcu]
    linarith

end PaperLib.SimpleGraph
