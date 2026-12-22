/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Linear Descent Recurrences and Finite-Average Curvature Aggregation

This module develops two general analytical components under standard Lean axioms inside
`namespace Optimization` for momentum-accelerated first-order optimization:

- **Quadratic Lyapunov diagonalization of second-order linear error recurrences**:
  `Optimization.quadLyapunovC` and `Optimization.quadLyapunovD` diagonalize two-step inequalities
  $e_{k+2} \le (\eta + b) e_{k+1} + b e_k + E$ into one-step Lyapunov contractions
  $e_{k+2} + c e_{k+1} \le d (e_{k+1} + c e_k) + E$ whenever $0 < \eta$ and
  $0 \le b < (1 - \eta)/2$, yielding geometric decay to an $E / (1 - d)$ neighborhood
  (`Optimization.twoStepRecurrence_lyapunov_step`, `Optimization.twoStepRecurrence_unroll`,
  `Optimization.twoStepRecurrence_unroll_zero`), together with threshold sharpness
  `Optimization.quadLyapunovD_eq_one_of_eq_half_one_sub` at $b = (1 - \eta)/2$.
- **Finite-average strong convexity and gradient smoothness**:
  `Optimization.strongConvexOn_finset_avg`, `Optimization.hasLipschitzGrad_finset_avg`,
  `Optimization.pos_inf'_of_forall_pos`, and
  `Optimization.strongConvexOn_le_hasLipschitzGrad_finset_avg` aggregate componentwise
  `StrongConvexOn` and `TauCeti.HasLipschitzGrad` hypotheses across finite empirical averages.

## Main declarations

- `Optimization.quadLyapunovC`, `Optimization.quadLyapunovC_def`, `Optimization.quadLyapunovD`,
  `Optimization.quadLyapunovD_def`
- `Optimization.quadLyapunovC_nonneg`, `Optimization.quadLyapunovC_pos_iff`,
  `Optimization.quadLyapunovD_pos`, `Optimization.quadLyapunovD_lt_one`,
  `Optimization.quadLyapunovD_eq_one_of_eq_half_one_sub`,
  `Optimization.quadLyapunovD_sub_quadLyapunovC`, `Optimization.quadLyapunovD_mul_quadLyapunovC`
- `Optimization.twoStepRecurrence_lyapunov_step`, `Optimization.twoStepRecurrence_unroll`,
  `Optimization.twoStepRecurrence_unroll_zero`
- `Optimization.strongConvexOn_finset_avg`, `Optimization.hasLipschitzGrad_finset_avg`,
  `Optimization.pos_inf'_of_forall_pos`,
  `Optimization.strongConvexOn_le_hasLipschitzGrad_finset_avg`
- `Optimization.quadLyapunov_contraction_witness`, `Optimization.finset_avg_quadratic_witness`

## References

* Ruochen Wu, Xu Du, Mohammadreza Doostmohammadian, Karl H. Johansson, Apostolos I. Rikos,
  *Distributed Optimization with Nesterov Momentum and Finite-Time Quantized Averaging over
  Directed Networks: Extended Version*, arXiv:2604.16906 (2026) (source licensed under CC BY
  4.0).
-/

public section

open scoped RealInnerProductSpace

namespace Optimization

/-! ### Second-order linear descent recurrence and quadratic Lyapunov roots -/

section SecondOrderRecurrence

/-- Smaller quadratic Lyapunov root `(-(η + b) + √((η + b)^2 + 4b)) / 2` coupling consecutive
errors `e k` and `e (k - 1)` in the Lyapunov energy `e k + c * e (k - 1)`. -/
noncomputable def quadLyapunovC (η b : ℝ) : ℝ :=
  (-(η + b) + Real.sqrt ((η + b) ^ 2 + 4 * b)) / 2

/-- Larger quadratic Lyapunov root `((η + b) + √((η + b)^2 + 4b)) / 2` governing the one-step
contraction factor of the second-order linear error recurrence. -/
noncomputable def quadLyapunovD (η b : ℝ) : ℝ :=
  ((η + b) + Real.sqrt ((η + b) ^ 2 + 4 * b)) / 2

/-- Defining formula for `Optimization.quadLyapunovC`. -/
theorem quadLyapunovC_def (η b : ℝ) :
    quadLyapunovC η b = (-(η + b) + Real.sqrt ((η + b) ^ 2 + 4 * b)) / 2 := by
  rfl

/-- Defining formula for `Optimization.quadLyapunovD`. -/
theorem quadLyapunovD_def (η b : ℝ) :
    quadLyapunovD η b = ((η + b) + Real.sqrt ((η + b) ^ 2 + 4 * b)) / 2 := by
  rfl

/-- For `0 ≤ η` and `0 ≤ b`, the coupling root `quadLyapunovC η b` is nonnegative. -/
theorem quadLyapunovC_nonneg {η b : ℝ} (hη : 0 ≤ η) (hb : 0 ≤ b) :
    0 ≤ quadLyapunovC η b := by
  rw [quadLyapunovC_def]
  have hle : η + b ≤ Real.sqrt ((η + b) ^ 2 + 4 * b) := by
    calc
      η + b = Real.sqrt ((η + b) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt ((η + b) ^ 2 + 4 * b) := Real.sqrt_le_sqrt (by linarith)
  linarith

/-- For `0 < η` and `0 ≤ b`, the coupling root `quadLyapunovC η b` is strictly positive if and
only if `0 < b`. -/
theorem quadLyapunovC_pos_iff {η b : ℝ} (hη : 0 < η) (hb : 0 ≤ b) :
    0 < quadLyapunovC η b ↔ 0 < b := by
  rw [quadLyapunovC_def]
  constructor
  · intro hpos
    by_contra! hb0
    have hbeq : b = 0 := le_antisymm hb0 hb
    rw [hbeq, add_zero, mul_zero, add_zero, Real.sqrt_sq hη.le] at hpos
    linarith
  · intro hbpos
    have hlt : η + b < Real.sqrt ((η + b) ^ 2 + 4 * b) := by
      calc
        η + b = Real.sqrt ((η + b) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ < Real.sqrt ((η + b) ^ 2 + 4 * b) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith

/-- For `0 < η` and `0 ≤ b`, the contraction root `quadLyapunovD η b` is strictly positive. -/
theorem quadLyapunovD_pos {η b : ℝ} (hη : 0 < η) (hb : 0 ≤ b) :
    0 < quadLyapunovD η b := by
  rw [quadLyapunovD_def]
  have hsqrt : 0 ≤ Real.sqrt ((η + b) ^ 2 + 4 * b) := Real.sqrt_nonneg _
  linarith

/-- For `0 < η`, `0 ≤ b`, and `b < (1 - η) / 2`, the contraction root `quadLyapunovD η b` is
strictly less than `1`. -/
theorem quadLyapunovD_lt_one {η b : ℝ} (hη : 0 < η) (hb : 0 ≤ b) (hb_lt : b < (1 - η) / 2) :
    quadLyapunovD η b < 1 := by
  rw [quadLyapunovD_def]
  have hsub : 0 < 2 - (η + b) := by linarith
  have hsq : (η + b) ^ 2 + 4 * b < (2 - (η + b)) ^ 2 := by
    have hdiff : (2 - (η + b)) ^ 2 - ((η + b) ^ 2 + 4 * b) = 4 * (1 - (η + 2 * b)) := by ring
    linarith
  have hsqrt : Real.sqrt ((η + b) ^ 2 + 4 * b) < 2 - (η + b) := by
    calc
      Real.sqrt ((η + b) ^ 2 + 4 * b) < Real.sqrt ((2 - (η + b)) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 2 - (η + b) := Real.sqrt_sq hsub.le
  linarith

/-- Boundary sharpness of `b < (1 - η) / 2`: at `b = (1 - η) / 2` with `η ≤ 1`,
`quadLyapunovD η ((1 - η) / 2) = 1`. -/
theorem quadLyapunovD_eq_one_of_eq_half_one_sub {η : ℝ} (hη1 : η ≤ 1) :
    quadLyapunovD η ((1 - η) / 2) = 1 := by
  rw [quadLyapunovD_def]
  have hdisc : (η + (1 - η) / 2) ^ 2 + 4 * ((1 - η) / 2) = (2 - (η + (1 - η) / 2)) ^ 2 := by
    ring
  have hnonneg : 0 ≤ 2 - (η + (1 - η) / 2) := by linarith
  rw [hdisc, Real.sqrt_sq hnonneg]
  ring

/-- Difference identity `quadLyapunovD η b - quadLyapunovC η b = η + b`. -/
theorem quadLyapunovD_sub_quadLyapunovC (η b : ℝ) :
    quadLyapunovD η b - quadLyapunovC η b = η + b := by
  rw [quadLyapunovD_def, quadLyapunovC_def]
  ring

/-- Product identity `quadLyapunovD η b * quadLyapunovC η b = b` whenever `0 ≤ b`. -/
theorem quadLyapunovD_mul_quadLyapunovC {η b : ℝ} (hb : 0 ≤ b) :
    quadLyapunovD η b * quadLyapunovC η b = b := by
  rw [quadLyapunovD_def, quadLyapunovC_def]
  have hsq : Real.sqrt ((η + b) ^ 2 + 4 * b) ^ 2 = (η + b) ^ 2 + 4 * b :=
    Real.sq_sqrt (by positivity)
  calc
    ((η + b + Real.sqrt ((η + b) ^ 2 + 4 * b)) / 2) *
        ((-(η + b) + Real.sqrt ((η + b) ^ 2 + 4 * b)) / 2)
      = (Real.sqrt ((η + b) ^ 2 + 4 * b) ^ 2 - (η + b) ^ 2) / 4 := by ring
    _ = ((η + b) ^ 2 + 4 * b - (η + b) ^ 2) / 4 := by rw [hsq]
    _ = b := by ring

/-- At `b = 0` with `0 ≤ η`, the coupling root `quadLyapunovC η 0` vanishes. -/
@[simp]
theorem quadLyapunovC_zero {η : ℝ} (hη : 0 ≤ η) : quadLyapunovC η 0 = 0 := by
  rw [quadLyapunovC_def, add_zero, mul_zero, add_zero, Real.sqrt_sq hη]
  ring

/-- At `b = 0` with `0 ≤ η`, the contraction root `quadLyapunovD η 0` equals `η`. -/
@[simp]
theorem quadLyapunovD_zero {η : ℝ} (hη : 0 ≤ η) : quadLyapunovD η 0 = η := by
  rw [quadLyapunovD_def, add_zero, mul_zero, add_zero, Real.sqrt_sq hη]
  ring

/-- One-step Lyapunov energy inequality: if `e (k + 2) ≤ (η + b) * e (k + 1) + b * e k + E` for
`0 ≤ b`, then `e (k + 2) + c * e (k + 1) ≤ d * (e (k + 1) + c * e k) + E` with
`c = quadLyapunovC η b` and `d = quadLyapunovD η b`. -/
theorem twoStepRecurrence_lyapunov_step {e : ℕ → ℝ} {η b E : ℝ}
    (hb : 0 ≤ b) (k : ℕ)
    (hrec : e (k + 2) ≤ (η + b) * e (k + 1) + b * e k + E) :
    e (k + 2) + quadLyapunovC η b * e (k + 1) ≤
      quadLyapunovD η b * (e (k + 1) + quadLyapunovC η b * e k) + E := by
  set c := quadLyapunovC η b
  set d := quadLyapunovD η b
  have hsub : d - c = η + b := quadLyapunovD_sub_quadLyapunovC η b
  have hmul : d * c = b := quadLyapunovD_mul_quadLyapunovC hb
  rw [← hsub, ← hmul] at hrec
  linarith

/-- Unrolled geometric Lyapunov bound and `E / (1 - d)` neighborhood convergence for second-order
linear descent recurrences `e (k + 2) ≤ (η + b) * e (k + 1) + b * e k + E` when `0 < η` and
`0 ≤ b < (1 - η) / 2`. -/
theorem twoStepRecurrence_unroll {e : ℕ → ℝ} {η b E : ℝ}
    (hη0 : 0 < η) (hb0 : 0 ≤ b) (hb_lt : b < (1 - η) / 2)
    (he : ∀ k, 0 ≤ e k) (k₀ : ℕ)
    (hrec : ∀ k ≥ k₀, e (k + 2) ≤ (η + b) * e (k + 1) + b * e k + E) :
    let c := quadLyapunovC η b
    let d := quadLyapunovD η b
    let ξ := fun m ↦ e (m + 1) + c * e m + E / (d - 1)
    ∀ m : ℕ,
      ξ (k₀ + m) ≤ d ^ m * ξ k₀ ∧
        e (k₀ + m + 1) ≤ d ^ m * ξ k₀ + E / (1 - d) := by
  intro c d ξ m
  have hc0 : 0 ≤ c := quadLyapunovC_nonneg hη0.le hb0
  have hd0 : 0 < d := quadLyapunovD_pos hη0 hb0
  have hd1 : d < 1 := quadLyapunovD_lt_one hη0 hb0 hb_lt
  have hdne : d - 1 ≠ 0 := sub_ne_zero.2 hd1.ne
  have hξ_bound : ∀ t : ℕ, ξ (k₀ + t) ≤ d ^ t * ξ k₀ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hk_ge : k₀ ≤ k₀ + t := Nat.le_add_right k₀ t
      have hstep := twoStepRecurrence_lyapunov_step hb0 (k₀ + t) (hrec (k₀ + t) hk_ge)
      have hshift : E + E / (d - 1) = d * (E / (d - 1)) := by
        field_simp [hdne]
        ring
      have hξ_eq :
          ξ (k₀ + (t + 1)) = e (k₀ + t + 2) + c * e (k₀ + t + 1) + E / (d - 1) := by
        simp only [ξ, add_assoc]
      have hmuld :
          d * (e (k₀ + t + 1) + c * e (k₀ + t)) + E + E / (d - 1) = d * ξ (k₀ + t) := by
        dsimp only [ξ]
        rw [add_assoc, hshift]
        ring
      have hξ_step : ξ (k₀ + (t + 1)) ≤ d * ξ (k₀ + t) := by
        linarith
      calc
        ξ (k₀ + (t + 1)) ≤ d * ξ (k₀ + t) := hξ_step
        _ ≤ d * (d ^ t * ξ k₀) := mul_le_mul_of_nonneg_left ih hd0.le
        _ = d ^ (t + 1) * ξ k₀ := by ring
  have h1 : ξ (k₀ + m) ≤ d ^ m * ξ k₀ := hξ_bound m
  refine ⟨h1, ?_⟩
  have hce : 0 ≤ c * e (k₀ + m) := mul_nonneg hc0 (he (k₀ + m))
  have hneg : -(E / (d - 1)) = E / (1 - d) := by
    rw [← div_neg, neg_sub]
  calc
    e (k₀ + m + 1) ≤ e (k₀ + m + 1) + c * e (k₀ + m) := le_add_of_nonneg_right hce
    _ = ξ (k₀ + m) - E / (d - 1) := by simp only [ξ]; ring
    _ = ξ (k₀ + m) + E / (1 - d) := by rw [sub_eq_add_neg, hneg]
    _ ≤ d ^ m * ξ k₀ + E / (1 - d) := by linarith [h1]

/-- Homogeneous (`E = 0`) specialization of `Optimization.twoStepRecurrence_unroll`, giving pure
`R`-linear decay `e (k₀ + m + 1) ≤ d ^ m * (e (k₀ + 1) + c * e k₀)`. -/
theorem twoStepRecurrence_unroll_zero {e : ℕ → ℝ} {η b : ℝ}
    (hη0 : 0 < η) (hb0 : 0 ≤ b) (hb_lt : b < (1 - η) / 2)
    (he : ∀ k, 0 ≤ e k) (k₀ : ℕ)
    (hrec : ∀ k ≥ k₀, e (k + 2) ≤ (η + b) * e (k + 1) + b * e k) :
    let c := quadLyapunovC η b
    let d := quadLyapunovD η b
    ∀ m : ℕ,
      e (k₀ + m + 1) ≤ d ^ m * (e (k₀ + 1) + c * e k₀) := by
  intro c d m
  have h := (twoStepRecurrence_unroll (E := 0) hη0 hb0 hb_lt he k₀
    (fun k hk ↦ by simpa using hrec k hk) m).2
  simpa [c, d] using h

end SecondOrderRecurrence

/-! ### Finite-average curvature aggregation -/

section FiniteSumCurvature

/-- Finite-average strong convexity: if each component `f i` (`i ∈ V`, `V` nonempty finite) is
`μ i`-strongly convex on `Set.univ`, then the uniform empirical average
`x ↦ ((1 : ℝ) / Fintype.card V) * ∑ i : V, f i x` is strongly convex on `Set.univ` with modulus
`Finset.univ.inf' Finset.univ_nonempty μ`. -/
theorem strongConvexOn_finset_avg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type*} [Fintype V] [Nonempty V] {f : V → E → ℝ} {μ : V → ℝ}
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) :
    StrongConvexOn Set.univ (Finset.univ.inf' Finset.univ_nonempty μ)
      (fun x ↦ ((1 : ℝ) / Fintype.card V) * ∑ i : V, f i x) := by
  set μMin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomp : ∀ i : V,
      f i (a • x + b • y) ≤ a * f i x + b * f i y - a * b * (μMin / 2 * ‖x - y‖ ^ 2) := by
    intro i
    have hmi : μMin ≤ μ i := Finset.inf'_le μ (Finset.mem_univ i)
    exact ((hf i).mono hmi).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hsum :
      (∑ i : V, f i (a • x + b • y)) ≤
        a * (∑ i : V, f i x) + b * (∑ i : V, f i y) -
          (Fintype.card V : ℝ) * (a * b * (μMin / 2 * ‖x - y‖ ^ 2)) := by
    calc
      (∑ i : V, f i (a • x + b • y))
        ≤ ∑ i : V, (a * f i x + b * f i y - a * b * (μMin / 2 * ‖x - y‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = (∑ i : V, (a * f i x + b * f i y)) -
            ∑ _i : V, (a * b * (μMin / 2 * ‖x - y‖ ^ 2)) :=
          Finset.sum_sub_distrib _ _
      _ = a * (∑ i : V, f i x) + b * (∑ i : V, f i y) -
            (Fintype.card V : ℝ) * (a * b * (μMin / 2 * ‖x - y‖ ^ 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have havg :
      ((1 : ℝ) / Fintype.card V) * (∑ i : V, f i (a • x + b • y)) ≤
        ((1 : ℝ) / Fintype.card V) * (a * (∑ i : V, f i x) + b * (∑ i : V, f i y) -
          (Fintype.card V : ℝ) * (a * b * (μMin / 2 * ‖x - y‖ ^ 2))) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have hrhs :
      ((1 : ℝ) / Fintype.card V) * (a * (∑ i : V, f i x) + b * (∑ i : V, f i y) -
        (Fintype.card V : ℝ) * (a * b * (μMin / 2 * ‖x - y‖ ^ 2))) =
        a • (((1 : ℝ) / Fintype.card V) * ∑ i : V, f i x) +
          b • (((1 : ℝ) / Fintype.card V) * ∑ i : V, f i y) -
          a * b * (μMin / 2 * ‖x - y‖ ^ 2) := by
    simp only [smul_eq_mul]
    field_simp [hn]
  exact havg.trans_eq hrhs

/-- Finite-average gradient smoothness: if each `f i` has `L i`-Lipschitz gradient `g i`, then the
uniform average `x ↦ ((1 : ℝ) / Fintype.card V) * ∑ i : V, f i x` has
`((1 : ℝ) / Fintype.card V) * ∑ i : V, L i`-Lipschitz gradient
`x ↦ ((1 : ℝ) / Fintype.card V) • ∑ i : V, g i x`. -/
theorem hasLipschitzGrad_finset_avg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type*} [Fintype V] {f : V → E → ℝ} {g : V → E → E} {L : V → ℝ}
    (hg : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) :
    TauCeti.HasLipschitzGrad (((1 : ℝ) / Fintype.card V) * ∑ i : V, L i)
      (fun x ↦ ((1 : ℝ) / Fintype.card V) * ∑ i : V, f i x)
      (fun x ↦ ((1 : ℝ) / Fintype.card V) • ∑ i : V, g i x) := by
  set c : ℝ := (1 : ℝ) / Fintype.card V
  have hc : 0 ≤ c := by positivity
  refine ⟨mul_nonneg hc (Finset.sum_nonneg fun i _ ↦ (hg i).nonneg), fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum0 : HasFDerivAt (∑ i : V, f i) (∑ i : V, innerSL ℝ (g i x)) x :=
      HasFDerivAt.sum fun i _ ↦ (hg i).hasFDerivAt x
    have hsum : HasFDerivAt (fun z ↦ ∑ i : V, f i z) (∑ i : V, innerSL ℝ (g i x)) x :=
      hsum0.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ (Finset.sum_apply z _ f).symm)
    have hsmul : HasFDerivAt (fun z ↦ c * ∑ i : V, f i z)
        (c • ∑ i : V, innerSL ℝ (g i x)) x :=
      hsum.const_smul c
    refine hsmul.congr_fderiv ?_
    ext v
    simp
  · calc
      ‖c • ∑ i : V, g i x - c • ∑ i : V, g i y‖
        = ‖c • ∑ i : V, (g i x - g i y)‖ := by
          rw [← smul_sub, ← Finset.sum_sub_distrib]
      _ = ‖c‖ * ‖∑ i : V, (g i x - g i y)‖ := norm_smul c _
      _ = c * ‖∑ i : V, (g i x - g i y)‖ := by rw [Real.norm_of_nonneg hc]
      _ ≤ c * ∑ i : V, ‖g i x - g i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc
      _ ≤ c * ∑ i : V, L i * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ (hg i).lipschitz x y) hc
      _ = (c * ∑ i : V, L i) * ‖x - y‖ := by
          rw [← Finset.sum_mul, mul_assoc]

/-- Positivity of the finite-minimum strong convexity modulus
`Finset.univ.inf' Finset.univ_nonempty μ` when every `μ i` is strictly positive. -/
theorem pos_inf'_of_forall_pos {V : Type*} [Fintype V] [Nonempty V] {μ : V → ℝ}
    (hμ : ∀ i, 0 < μ i) :
    0 < Finset.univ.inf' Finset.univ_nonempty μ :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hμ i

/-- Curvature ordering `μ ≤ L` for finite-average strong convexity modulus
`μ = Finset.univ.inf' Finset.univ_nonempty μ` and average smoothness constant
`L = ((1 : ℝ) / Fintype.card V) * ∑ i : V, L i` on any nontrivial inner product space. -/
theorem strongConvexOn_le_hasLipschitzGrad_finset_avg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {V : Type*} [Fintype V] [Nonempty V]
    {f : V → E → ℝ} {g : V → E → E} {μ L : V → ℝ}
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hg : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) :
    Finset.univ.inf' Finset.univ_nonempty μ ≤ ((1 : ℝ) / Fintype.card V) * ∑ i : V, L i :=
  (strongConvexOn_finset_avg hf).le_of_hasLipschitzGrad (hasLipschitzGrad_finset_avg hg)

end FiniteSumCurvature

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete parameter witness `(η, b) = (1 / 2, 1 / 8)` demonstrating strict positivity of
`quadLyapunovC`, strict contraction `quadLyapunovD < 1`, and geometric decay of
`twoStepRecurrence_unroll`. -/
theorem quadLyapunov_contraction_witness :
    0 < quadLyapunovC (1 / 2) (1 / 8) ∧
      quadLyapunovD (1 / 2) (1 / 8) < 1 ∧
      quadLyapunovD (1 / 2) (1 / 4) = 1 ∧
      ∀ {e : ℕ → ℝ} {E : ℝ}, (∀ k, 0 ≤ e k) →
        (∀ k, e (k + 2) ≤ (1 / 2 + 1 / 8) * e (k + 1) + (1 / 8) * e k + E) →
        ∀ k, e (k + 1) ≤
          quadLyapunovD (1 / 2) (1 / 8) ^ k *
            (e 1 + quadLyapunovC (1 / 2) (1 / 8) * e 0 +
              E / (quadLyapunovD (1 / 2) (1 / 8) - 1)) +
            E / (1 - quadLyapunovD (1 / 2) (1 / 8)) := by
  have hη0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hb0 : (0 : ℝ) ≤ 1 / 8 := by norm_num
  have hb_pos : (0 : ℝ) < 1 / 8 := by norm_num
  have hb_lt : (1 / 8 : ℝ) < (1 - 1 / 2) / 2 := by norm_num
  have hboundary : quadLyapunovD (1 / 2) (1 / 4) = 1 := by
    have h := quadLyapunovD_eq_one_of_eq_half_one_sub (η := 1 / 2) (by norm_num)
    norm_num at h
    exact h
  refine ⟨(quadLyapunovC_pos_iff hη0 hb0).2 hb_pos,
    quadLyapunovD_lt_one hη0 hb0 hb_lt, hboundary, fun {e E} he hrec k ↦ ?_⟩
  have hunroll := (twoStepRecurrence_unroll hη0 hb0 hb_lt he 0 (fun m _ ↦ hrec m) k).2
  simpa using hunroll

/-- Concrete heterogeneous finite-sum quadratic witness on `ℝ` (`f 0 x = x^2 / 2`,
`f 1 x = x^2`) verifying `StrongConvexOn`, `HasLipschitzGrad`, and `0 < μ ≤ L` on the average. -/
theorem finset_avg_quadratic_witness :
    let f : Fin 2 → ℝ → ℝ := fun i x ↦ ((i.val + 1 : ℝ) / 2) * x ^ 2
    let g : Fin 2 → ℝ → ℝ := fun i x ↦ (i.val + 1 : ℝ) * x
    let μ : Fin 2 → ℝ := fun i ↦ (i.val + 1 : ℝ)
    let L : Fin 2 → ℝ := fun i ↦ (i.val + 1 : ℝ)
    0 < Finset.univ.inf' Finset.univ_nonempty μ ∧
      Finset.univ.inf' Finset.univ_nonempty μ ≤
        ((1 : ℝ) / Fintype.card (Fin 2)) * ∑ i : Fin 2, L i ∧
      StrongConvexOn Set.univ (Finset.univ.inf' Finset.univ_nonempty μ)
        (fun x ↦ ((1 : ℝ) / Fintype.card (Fin 2)) * ∑ i : Fin 2, f i x) ∧
      TauCeti.HasLipschitzGrad (((1 : ℝ) / Fintype.card (Fin 2)) * ∑ i : Fin 2, L i)
        (fun x ↦ ((1 : ℝ) / Fintype.card (Fin 2)) * ∑ i : Fin 2, f i x)
        (fun x ↦ ((1 : ℝ) / Fintype.card (Fin 2)) • ∑ i : Fin 2, g i x) := by
  intro f g μ L
  have hf : ∀ i : Fin 2, StrongConvexOn Set.univ (μ i) (f i) := by
    intro i
    rw [strongConvexOn_iff_convex]
    have hzero : (fun x : ℝ ↦ f i x - μ i / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x
      simp [f, μ]
    rw [hzero]
    exact convexOn_const 0 convex_univ
  have hg : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (L i) (f i) (g i) := by
    intro i
    refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hq : HasFDerivAt (fun z : ℝ ↦ ((i.val + 1 : ℝ) / 2) * ‖z‖ ^ 2)
          (((i.val + 1 : ℝ) / 2) • (2 • innerSL ℝ x)) x :=
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul ((i.val + 1 : ℝ) / 2)
      have hfeq : (fun z : ℝ ↦ ((i.val + 1 : ℝ) / 2) * ‖z‖ ^ 2) = f i := by
        ext z
        simp [f]
      rw [hfeq] at hq
      refine hq.congr_fderiv ?_
      ext
      simp [g]
      ring
    · have hnn : 0 ≤ (i.val + 1 : ℝ) := by positivity
      simpa [g, ← mul_sub, norm_mul, Real.norm_of_nonneg hnn] using le_rfl
  exact ⟨pos_inf'_of_forall_pos fun i ↦ by positivity,
    strongConvexOn_le_hasLipschitzGrad_finset_avg hf hg,
    strongConvexOn_finset_avg hf,
    hasLipschitzGrad_finset_avg hg⟩

end Witnesses

end Optimization

end
