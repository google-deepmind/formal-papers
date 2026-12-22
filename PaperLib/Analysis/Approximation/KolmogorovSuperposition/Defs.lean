module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Kolmogorov–Arnold Superposition Operators and Two-Stage Uniform Perturbation

This module defines the two-layer Kolmogorov–Arnold superposition operators on the unit cube
`Fin d → I` (`I := unitInterval = Set.Icc (0 : ℝ) 1`) and on `Fin d → ℝ`, proves the two-stage
Heine–Cantor uniform perturbation theorem for locally uniformly dense univariate function families,
establishes exact Kolmogorov representations under standard Lean axioms in dimensions `d = 0` and
`d = 1` as well as for separable additive and generalized ridge functions in arbitrary dimension
`d : ℕ`, and proves hypothesis-sharpness counterexamples refuting uniform approximation when either
the outer functions are restricted to be affine or the target function is discontinuous.

## Main declarations

* `ContinuousMap.kolmogorovInnerSum`: the continuous inner coordinate sum
  `x ↦ ∑ p : Fin d, φ q p (x p)` in `C(Fin d → I, ℝ)` for `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)`
  and `q : Fin (2 * d + 1)`.
* `ContinuousMap.kolmogorovSuperposition`: the two-layer continuous Kolmogorov superposition
  `∑ q : Fin (2 * d + 1), (Φ q).comp (kolmogorovInnerSum φ q)` in `C(Fin d → I, ℝ)`.
* `ContinuousMap.kolmogorovEval`: the pointwise real-domain Kolmogorov evaluation
  `x ↦ ∑ q : Fin (2 * d + 1), Φ q (∑ p : Fin d, φ q p (x p))` on `Fin d → ℝ`.
* `ContinuousMap.continuous_kolmogorovEval`: continuity of `kolmogorovEval Φ φ` when all `Φ q` and
  `φ q p` are continuous on `ℝ`.
* `ContinuousMap.kolmogorovSuperposition_eq_kolmogorovEval`: bridge identity relating
  `kolmogorovSuperposition Φ φ x` on `Fin d → I` to `kolmogorovEval` via the clamping retraction
  `Set.projIcc (0 : ℝ) 1 zero_le_one`.
* `ContinuousMap.exists_kolmogorovEval_sub_lt_of_dense_Icc`: two-stage Heine–Cantor uniform
  perturbation theorem approximating any continuous Kolmogorov superposition uniformly on
  `[0, 1]^d` using outer and inner functions from any univariate class `S : Set (ℝ → ℝ)` that is
  uniformly dense in continuous functions on every compact interval `[a, b]`.
* `ContinuousMap.exists_kolmogorovSuperposition_zero`,
  `ContinuousMap.exists_kolmogorovSuperposition_one`,
  `ContinuousMap.exists_kolmogorovSuperposition_additive`,
  `ContinuousMap.exists_kolmogorovSuperposition_ridge`: exact Kolmogorov superposition
  representations under standard Lean axioms for `d = 0`, `d = 1`, separable additive functions,
  and generalized ridge functions.
* `ContinuousMap.not_exists_affine_outer_kolmogorovEval_approx_mul_fin2`,
  `ContinuousMap.not_exists_continuous_kolmogorovEval_approx_indicator_zero`:
  hypothesis-sharpness counterexamples under standard Lean axioms demonstrating that affine outer
  functions cannot approximate `x 0 * x 1` within `1 / 4` on `[0, 1]^2` and continuous building
  blocks cannot approximate the point indicator at `0` within `1 / 2` on `[0, 1]^1`.

## References

* Shao-Ting Chiu, Siu Wun Cheung, Ulisses Braga-Neto, Chak Shing Lee, Rui Peng Li,
  *Free-RBF-KAN: Kolmogorov-Arnold Networks with Adaptive Radial Basis Functions for Efficient
  Function Learning*, arXiv:2601.07760 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology unitInterval

namespace ContinuousMap

/-! ### Section 1: Kolmogorov Superposition Operators and Evaluation Bridges -/

/-- The `q`-th **Kolmogorov inner coordinate sum** on the `d`-dimensional unit cube `Fin d → I`,
evaluating `x ↦ ∑ p : Fin d, φ q p (x p)` as a continuous map in `C(Fin d → I, ℝ)`. -/
def kolmogorovInnerSum {d : ℕ} (φ : Fin (2 * d + 1) → Fin d → C(I, ℝ))
    (q : Fin (2 * d + 1)) : C(Fin d → I, ℝ) :=
  ⟨fun x ↦ ∑ p : Fin d, φ q p (x p), by fun_prop⟩

theorem kolmogorovInnerSum_def {d : ℕ} (φ : Fin (2 * d + 1) → Fin d → C(I, ℝ))
    (q : Fin (2 * d + 1)) :
    kolmogorovInnerSum φ q = ⟨fun x ↦ ∑ p : Fin d, φ q p (x p), by fun_prop⟩ := by
  rfl

@[simp, grind =]
theorem kolmogorovInnerSum_apply {d : ℕ} (φ : Fin (2 * d + 1) → Fin d → C(I, ℝ))
    (q : Fin (2 * d + 1)) (x : Fin d → I) :
    kolmogorovInnerSum φ q x = ∑ p : Fin d, φ q p (x p) := by
  rfl

/-- The two-layer **Kolmogorov–Arnold superposition** on the `d`-dimensional unit cube
`Fin d → I`, defined by `∑ q : Fin (2 * d + 1), (Φ q).comp (kolmogorovInnerSum φ q)` in
`C(Fin d → I, ℝ)`. -/
def kolmogorovSuperposition {d : ℕ} (Φ : Fin (2 * d + 1) → C(ℝ, ℝ))
    (φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)) : C(Fin d → I, ℝ) :=
  ∑ q : Fin (2 * d + 1), (Φ q).comp (kolmogorovInnerSum φ q)

theorem kolmogorovSuperposition_def {d : ℕ} (Φ : Fin (2 * d + 1) → C(ℝ, ℝ))
    (φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)) :
    kolmogorovSuperposition Φ φ =
      ∑ q : Fin (2 * d + 1), (Φ q).comp (kolmogorovInnerSum φ q) := by
  rfl

@[simp, grind =]
theorem kolmogorovSuperposition_apply {d : ℕ} (Φ : Fin (2 * d + 1) → C(ℝ, ℝ))
    (φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)) (x : Fin d → I) :
    kolmogorovSuperposition Φ φ x =
      ∑ q : Fin (2 * d + 1), Φ q (∑ p : Fin d, φ q p (x p)) := by
  simp [kolmogorovSuperposition]

/-- Pointwise real-domain **Kolmogorov superposition evaluation** on `Fin d → ℝ`, defined by
`x ↦ ∑ q : Fin (2 * d + 1), Φ q (∑ p : Fin d, φ q p (x p))`. -/
def kolmogorovEval {d : ℕ} (Φ : Fin (2 * d + 1) → ℝ → ℝ)
    (φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ q : Fin (2 * d + 1), Φ q (∑ p : Fin d, φ q p (x p))

theorem kolmogorovEval_def {d : ℕ} (Φ : Fin (2 * d + 1) → ℝ → ℝ)
    (φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ) :
    kolmogorovEval Φ φ =
      fun x ↦ ∑ q : Fin (2 * d + 1), Φ q (∑ p : Fin d, φ q p (x p)) := by
  rfl

@[simp, grind =]
theorem kolmogorovEval_apply {d : ℕ} (Φ : Fin (2 * d + 1) → ℝ → ℝ)
    (φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ) (x : Fin d → ℝ) :
    kolmogorovEval Φ φ x =
      ∑ q : Fin (2 * d + 1), Φ q (∑ p : Fin d, φ q p (x p)) := by
  rfl

/-- If every outer function `Φ q` and inner coordinate function `φ q p` is continuous on `ℝ`, then
`kolmogorovEval Φ φ` is continuous on `Fin d → ℝ`. -/
theorem continuous_kolmogorovEval {d : ℕ} {Φ : Fin (2 * d + 1) → ℝ → ℝ}
    {φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ}
    (hΦ : ∀ q, Continuous (Φ q)) (hφ : ∀ q p, Continuous (φ q p)) :
    Continuous (kolmogorovEval Φ φ) := by
  unfold kolmogorovEval
  fun_prop

/-- Bridge lemma relating `kolmogorovSuperposition Φ φ x` on `x : Fin d → I` to
`kolmogorovEval` on `fun p ↦ (x p : ℝ)` when each `φ q p : C(I, ℝ)` is extended to `ℝ` via the
continuous clamping retraction `Set.projIcc (0 : ℝ) 1 zero_le_one`. -/
theorem kolmogorovSuperposition_eq_kolmogorovEval {d : ℕ}
    (Φ : Fin (2 * d + 1) → C(ℝ, ℝ)) (φ : Fin (2 * d + 1) → Fin d → C(I, ℝ))
    (x : Fin d → I) :
    kolmogorovSuperposition Φ φ x =
      kolmogorovEval (fun q ↦ ⇑(Φ q))
        (fun q p t ↦ φ q p (Set.projIcc (0 : ℝ) 1 zero_le_one t))
        (fun p ↦ (x p : ℝ)) := by
  simp only [kolmogorovSuperposition_apply, kolmogorovEval_apply]
  refine Finset.sum_congr rfl fun q _ ↦ congrArg (Φ q) ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Set.projIcc_val zero_le_one]

/-! ### Section 2: Two-Stage Heine–Cantor Uniform Perturbation Theorem -/

private lemma exists_nonneg_bound_on_unitInterval {d : ℕ}
    {φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ} (hφ : ∀ q p, Continuous (φ q p)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : Fin (2 * d + 1)) (p : Fin d) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 → |φ q p t| ≤ M := by
  have hsingle : ∀ (q : Fin (2 * d + 1)) (p : Fin d),
      ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ q p t| ≤ M := fun q p ↦ by
    simpa [Real.norm_eq_abs] using
      IsCompact.exists_bound_of_continuousOn isCompact_Icc (hφ q p).continuousOn
  choose Mqp hMqp using hsingle
  let M : ℝ := ∑ q : Fin (2 * d + 1), ∑ p : Fin d, max 0 (Mqp q p)
  have hM_nn : 0 ≤ M :=
    Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun p _ ↦ le_max_left 0 (Mqp q p)
  refine ⟨M, hM_nn, fun q p t ht ↦ ?_⟩
  have h1 : |φ q p t| ≤ max 0 (Mqp q p) :=
    (hMqp q p t ht).trans (le_max_right 0 (Mqp q p))
  have h2 : max 0 (Mqp q p) ≤ ∑ p' : Fin d, max 0 (Mqp q p') :=
    Finset.single_le_sum (fun p' _ ↦ le_max_left 0 (Mqp q p')) (Finset.mem_univ p)
  have h3 : ∑ p' : Fin d, max 0 (Mqp q p') ≤ M :=
    Finset.single_le_sum
      (fun q' _ ↦ Finset.sum_nonneg fun p' _ ↦ le_max_left 0 (Mqp q' p'))
      (Finset.mem_univ q)
  exact h1.trans (h2.trans h3)

/-- **Two-stage Heine–Cantor uniform perturbation theorem for Kolmogorov superpositions**:
given continuous outer functions `Φ : Fin (2 * d + 1) → ℝ → ℝ`, continuous inner functions
`φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ`, and a family `S : Set (ℝ → ℝ)` that is uniformly dense in
continuous functions on every compact interval `[a, b]`, for every `ε > 0` there exist outer
approximants `Φ_hat q ∈ S` and inner approximants `φ_hat q p ∈ S` such that
`|kolmogorovEval Φ φ x - kolmogorovEval Φ_hat φ_hat x| < ε` for all `x ∈ [0, 1]^d`. -/
theorem exists_kolmogorovEval_sub_lt_of_dense_Icc {d : ℕ}
    {Φ : Fin (2 * d + 1) → ℝ → ℝ} (hΦ : ∀ q, Continuous (Φ q))
    {φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ} (hφ : ∀ q p, Continuous (φ q p))
    {S : Set (ℝ → ℝ)}
    (hS : ∀ (a b : ℝ) (g : ℝ → ℝ), Continuous g → ∀ ε > 0,
      ∃ h ∈ S, ∀ t ∈ Set.Icc a b, |g t - h t| < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ_hat : Fin (2 * d + 1) → ℝ → ℝ) (φ_hat : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Φ_hat q ∈ S) ∧ (∀ q p, φ_hat q p ∈ S) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        |kolmogorovEval Φ φ x - kolmogorovEval Φ_hat φ_hat x| < ε := by
  obtain ⟨M, hM_nn, hM⟩ := exists_nonneg_bound_on_unitInterval hφ
  let R : ℝ := (d : ℝ) * M + 1
  let K : Set ℝ := Set.Icc (-R) R
  have h2d1_pos : (0 : ℝ) < (2 * d + 1 : ℕ) := by positivity
  let η : ℝ := ε / (2 * (2 * d + 1 : ℕ))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hunif : ∀ q : Fin (2 * d + 1),
      ∃ ρ > 0, ∀ u ∈ K, ∀ v ∈ K, |u - v| < ρ → |Φ q u - Φ q v| < η := fun q ↦ by
    have huc : UniformContinuousOn (Φ q) K :=
      IsCompact.uniformContinuousOn_of_continuous isCompact_Icc (hΦ q).continuousOn
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
    refine ⟨ρ, hρ_pos, fun u hu v hv huv ↦ ?_⟩
    simpa [Real.dist_eq] using hρ u hu v hv (by simpa [Real.dist_eq] using huv)
  choose ρ hρ_pos hρ using hunif
  let ρ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ
  have hρ_min_pos : 0 < ρ_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ ↦ hρ_pos q
  have hρ_min_le (q : Fin (2 * d + 1)) : ρ_min ≤ ρ q :=
    Finset.inf'_le ρ (Finset.mem_univ q)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let δ : ℝ := min (1 / ((d : ℝ) + 1)) (ρ_min / (2 * ((d : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (div_pos one_pos hd1_pos) (div_pos hρ_min_pos (by positivity))
  have hdδ_le_one : (d : ℝ) * δ ≤ 1 := by
    have h1 : δ ≤ 1 / ((d : ℝ) + 1) := min_le_left _ _
    have h2 : (d : ℝ) * δ ≤ (d : ℝ) * (1 / ((d : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    have h3 : (d : ℝ) * (1 / ((d : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one hd1_pos]
      linarith
    exact h2.trans h3
  have hdδ_lt_ρ (q : Fin (2 * d + 1)) : (d : ℝ) * δ < ρ q := by
    have h1 : δ ≤ ρ_min / (2 * ((d : ℝ) + 1)) := min_le_right _ _
    have h2 : (d : ℝ) * δ ≤ (d : ℝ) * (ρ_min / (2 * ((d : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    have h3 : (d : ℝ) * (ρ_min / (2 * ((d : ℝ) + 1))) < ρ_min := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) d, hρ_min_pos]
    exact (h2.trans_lt h3).trans_le (hρ_min_le q)
  have hφ_approx : ∀ (q : Fin (2 * d + 1)) (p : Fin d),
      ∃ h ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ q p t - h t| < δ :=
    fun q p ↦ hS 0 1 (φ q p) (hφ q p) δ hδ_pos
  choose φ_hat hφ_hat_mem hφ_hat_bound using hφ_approx
  have hΦ_approx : ∀ q : Fin (2 * d + 1),
      ∃ h ∈ S, ∀ u ∈ K, |Φ q u - h u| < η :=
    fun q ↦ hS (-R) R (Φ q) (hΦ q) η hη_pos
  choose Φ_hat hΦ_hat_mem hΦ_hat_bound using hΦ_approx
  refine ⟨Φ_hat, φ_hat, hΦ_hat_mem, hφ_hat_mem, fun x hx ↦ ?_⟩
  have hterm : ∀ q : Fin (2 * d + 1),
      |Φ q (∑ p : Fin d, φ q p (x p)) - Φ_hat q (∑ p : Fin d, φ_hat q p (x p))| < 2 * η := by
    intro q
    let y : ℝ := ∑ p : Fin d, φ q p (x p)
    let y_hat : ℝ := ∑ p : Fin d, φ_hat q p (x p)
    have hy_abs : |y| ≤ (d : ℝ) * M := by
      calc |y| ≤ ∑ p : Fin d, |φ q p (x p)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin d, M := Finset.sum_le_sum fun p _ ↦ hM q p (x p) (hx p)
        _ = (d : ℝ) * M := by simp
    have hy_diff : |y - y_hat| ≤ (d : ℝ) * δ := by
      rw [show y - y_hat = ∑ p : Fin d, (φ q p (x p) - φ_hat q p (x p)) by
        dsimp [y, y_hat]; rw [← Finset.sum_sub_distrib]]
      calc |∑ p : Fin d, (φ q p (x p) - φ_hat q p (x p))|
          ≤ ∑ p : Fin d, |φ q p (x p) - φ_hat q p (x p)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin d, δ :=
            Finset.sum_le_sum fun p _ ↦ (hφ_hat_bound q p (x p) (hx p)).le
        _ = (d : ℝ) * δ := by simp
    have hy_mem : y ∈ K := by
      rw [Set.mem_Icc, ← abs_le]
      exact hy_abs.trans (by dsimp [R]; linarith)
    have hy_hat_mem : y_hat ∈ K := by
      rw [Set.mem_Icc, ← abs_le]
      calc |y_hat| = |y - (y - y_hat)| := by ring_nf
        _ ≤ |y| + |y - y_hat| := abs_sub _ _
        _ ≤ (d : ℝ) * M + (d : ℝ) * δ := add_le_add hy_abs hy_diff
        _ ≤ R := by dsimp [R]; linarith
    have h1 : |Φ q y - Φ q y_hat| < η :=
      hρ q y hy_mem y_hat hy_hat_mem (hy_diff.trans_lt (hdδ_lt_ρ q))
    have h2 : |Φ q y_hat - Φ_hat q y_hat| < η :=
      hΦ_hat_bound q y_hat hy_hat_mem
    calc |Φ q y - Φ_hat q y_hat|
        = |(Φ q y - Φ q y_hat) + (Φ q y_hat - Φ_hat q y_hat)| := by ring_nf
      _ ≤ |Φ q y - Φ q y_hat| + |Φ q y_hat - Φ_hat q y_hat| := abs_add_le _ _
      _ < η + η := add_lt_add h1 h2
      _ = 2 * η := by ring
  rw [kolmogorovEval_apply, kolmogorovEval_apply, ← Finset.sum_sub_distrib]
  calc |∑ q : Fin (2 * d + 1),
          (Φ q (∑ p : Fin d, φ q p (x p)) - Φ_hat q (∑ p : Fin d, φ_hat q p (x p)))|
      ≤ ∑ q : Fin (2 * d + 1),
          |Φ q (∑ p : Fin d, φ q p (x p)) - Φ_hat q (∑ p : Fin d, φ_hat q p (x p))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _q : Fin (2 * d + 1), (2 * η) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ ↦ hterm q
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, η]
        field_simp [h2d1_pos.ne']

/-! ### Section 3: Base Cases Under Standard Lean Axioms -/

/-- Exact Kolmogorov superposition representation under standard Lean axioms for any continuous
function `f : C(Fin d → I, ℝ)` of the generalized ridge form
`x ↦ ψ (∑ p : Fin d, g p (x p))`. -/
theorem exists_kolmogorovSuperposition_ridge {d : ℕ} (ψ : C(ℝ, ℝ)) (g : Fin d → C(I, ℝ)) :
    ∃ (Φ : Fin (2 * d + 1) → C(ℝ, ℝ)) (φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)),
      ψ.comp (⟨fun x ↦ ∑ p : Fin d, g p (x p), by fun_prop⟩ : C(Fin d → I, ℝ)) =
        kolmogorovSuperposition Φ φ := by
  refine ⟨fun q ↦ if q = 0 then ψ else 0, fun q p ↦ if q = 0 then g p else 0, ?_⟩
  ext x
  simp only [comp_apply, coe_mk, kolmogorovSuperposition_apply]
  symm
  rw [Finset.sum_eq_single (0 : Fin (2 * d + 1))]
  · simp
  · intro q _ hq
    simp [hq]
  · intro h0
    exact False.elim (h0 (Finset.mem_univ 0))

/-- Exact Kolmogorov superposition representation under standard Lean axioms for any separable
additive continuous function `x ↦ ∑ p : Fin d, g p (x p)` on `Fin d → I`. -/
theorem exists_kolmogorovSuperposition_additive {d : ℕ} (g : Fin d → C(I, ℝ)) :
    ∃ (Φ : Fin (2 * d + 1) → C(ℝ, ℝ)) (φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)),
      (⟨fun x ↦ ∑ p : Fin d, g p (x p), by fun_prop⟩ : C(Fin d → I, ℝ)) =
        kolmogorovSuperposition Φ φ := by
  simpa using exists_kolmogorovSuperposition_ridge (ContinuousMap.id ℝ) g

/-- Exact Kolmogorov superposition representation under standard Lean axioms in dimension
`d = 0`. -/
theorem exists_kolmogorovSuperposition_zero (f : C(Fin 0 → I, ℝ)) :
    ∃ (Φ : Fin (2 * 0 + 1) → C(ℝ, ℝ)) (φ : Fin (2 * 0 + 1) → Fin 0 → C(I, ℝ)),
      f = kolmogorovSuperposition Φ φ := by
  refine ⟨fun _ ↦ ContinuousMap.const ℝ (f Fin.elim0), fun _ p ↦ Fin.elim0 p, ?_⟩
  ext x
  have hx : x = Fin.elim0 := funext fun p ↦ Fin.elim0 p
  subst hx
  simp [kolmogorovSuperposition_apply]

/-- Exact Kolmogorov superposition representation under standard Lean axioms in dimension
`d = 1`. -/
theorem exists_kolmogorovSuperposition_one (f : C(Fin 1 → I, ℝ)) :
    ∃ (Φ : Fin (2 * 1 + 1) → C(ℝ, ℝ)) (φ : Fin (2 * 1 + 1) → Fin 1 → C(I, ℝ)),
      f = kolmogorovSuperposition Φ φ := by
  let ψ : C(ℝ, ℝ) :=
    ⟨fun y ↦ f (fun _ ↦ Set.projIcc (0 : ℝ) 1 zero_le_one y), by fun_prop⟩
  let g : Fin 1 → C(I, ℝ) := fun _ ↦ ⟨fun t ↦ (t : ℝ), continuous_subtypeVal⟩
  obtain ⟨Φ, φ, h⟩ := exists_kolmogorovSuperposition_ridge ψ g
  refine ⟨Φ, φ, ?_⟩
  rw [← h]
  ext x
  simp only [comp_apply, coe_mk, Fin.sum_univ_one, g, ψ]
  congr 1
  ext p
  rw [Subsingleton.elim p 0, Set.projIcc_val zero_le_one]

/-! ### Section 4: Hypothesis-Sharpness Counterexamples Under Standard Lean Axioms -/

/-- **Sharpness of outer nonlinearity (`d = 2`)**: the continuous bivariate product
`x ↦ x 0 * x 1` on `[0, 1]^2` cannot be uniformly approximated within `1 / 4` by any two-layer
Kolmogorov superposition `kolmogorovEval (fun q y ↦ a q * y + b q) φ` with affine outer functions
and arbitrary (even discontinuous) univariate inner functions `φ : Fin 5 → Fin 2 → ℝ → ℝ`. -/
theorem not_exists_affine_outer_kolmogorovEval_approx_mul_fin2 :
    ¬ ∃ (a b : Fin (2 * 2 + 1) → ℝ) (φ : Fin (2 * 2 + 1) → Fin 2 → ℝ → ℝ),
      ∀ x : Fin 2 → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        |x 0 * x 1 - kolmogorovEval (fun q y ↦ a q * y + b q) φ x| < 1 / 4 := by
  rintro ⟨a, b, φ, happrox⟩
  let F : (Fin 2 → ℝ) → ℝ := kolmogorovEval (fun q y ↦ a q * y + b q) φ
  have hmem00 : ∀ p : Fin 2, (![(0 : ℝ), 0] : Fin 2 → ℝ) p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p; fin_cases p <;> simp
  have hmem10 : ∀ p : Fin 2, (![(1 : ℝ), 0] : Fin 2 → ℝ) p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p; fin_cases p <;> simp
  have hmem01 : ∀ p : Fin 2, (![(0 : ℝ), 1] : Fin 2 → ℝ) p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p; fin_cases p <;> simp
  have hmem11 : ∀ p : Fin 2, (![(1 : ℝ), 1] : Fin 2 → ℝ) p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p; fin_cases p <;> simp
  have h00 := happrox ![(0 : ℝ), 0] hmem00
  have h10 := happrox ![(1 : ℝ), 0] hmem10
  have h01 := happrox ![(0 : ℝ), 1] hmem01
  have h11 := happrox ![(1 : ℝ), 1] hmem11
  change |![(0 : ℝ), 0] 0 * ![(0 : ℝ), 0] 1 - F ![(0 : ℝ), 0]| < 1 / 4 at h00
  change |![(1 : ℝ), 0] 0 * ![(1 : ℝ), 0] 1 - F ![(1 : ℝ), 0]| < 1 / 4 at h10
  change |![(0 : ℝ), 1] 0 * ![(0 : ℝ), 1] 1 - F ![(0 : ℝ), 1]| < 1 / 4 at h01
  change |![(1 : ℝ), 1] 0 * ![(1 : ℝ), 1] 1 - F ![(1 : ℝ), 1]| < 1 / 4 at h11
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one] at h00 h10 h01 h11
  have hdiff : F ![(1 : ℝ), 1] - F ![(1 : ℝ), 0] - F ![(0 : ℝ), 1] + F ![(0 : ℝ), 0] = 0 := by
    dsimp [F, kolmogorovEval]
    simp only [Fin.sum_univ_five, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [abs_lt] at h00 h10 h01 h11
  linarith

/-- **Sharpness of target continuity (`d = 1`)**: the discontinuous point-indicator function
`x ↦ if x 0 = 0 then (1 : ℝ) else 0` on `[0, 1]^1` cannot be uniformly approximated within `1 / 2`
by `kolmogorovEval Φ φ` for any continuous outer functions `Φ` and continuous inner functions
`φ`. -/
theorem not_exists_continuous_kolmogorovEval_approx_indicator_zero :
    ¬ ∃ (Φ : Fin (2 * 1 + 1) → ℝ → ℝ) (φ : Fin (2 * 1 + 1) → Fin 1 → ℝ → ℝ),
      (∀ q, Continuous (Φ q)) ∧ (∀ q p, Continuous (φ q p)) ∧
      ∀ x : Fin 1 → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        |(if x 0 = 0 then (1 : ℝ) else 0) - kolmogorovEval Φ φ x| < 1 / 2 := by
  rintro ⟨Φ, φ, hΦ, hφ, happrox⟩
  let G : ℝ → ℝ := fun t ↦ kolmogorovEval Φ φ (fun _ ↦ t)
  have hG_cont : Continuous G :=
    (continuous_kolmogorovEval hΦ hφ).comp (continuous_pi fun _ ↦ continuous_id)
  have h0_mem : ∀ p : Fin 1, (fun _ : Fin 1 ↦ (0 : ℝ)) p ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hG0 : |(1 : ℝ) - G 0| < 1 / 2 := by
    simpa [G] using happrox (fun _ ↦ 0) h0_mem
  have hG0_gt : 1 / 2 < G 0 := by
    rw [abs_lt] at hG0; linarith
  have hGt_lt : ∀ t : ℝ, 0 < t → t ≤ 1 → G t < 1 / 2 := fun t ht0 ht1 ↦ by
    have ht_mem : ∀ p : Fin 1, (fun _ : Fin 1 ↦ t) p ∈ Set.Icc (0 : ℝ) 1 :=
      fun _ ↦ ⟨ht0.le, ht1⟩
    have ht_approx := happrox (fun _ ↦ t) ht_mem
    simp only [ht0.ne', ↓reduceIte, zero_sub, abs_neg] at ht_approx
    exact (le_abs_self (G t)).trans_lt ht_approx
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hG_cont.continuousAt (G 0 - 1 / 2) (sub_pos.mpr hG0_gt)
  let t : ℝ := min (δ / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) zero_lt_one
  have ht_le_one : t ≤ 1 := min_le_right _ _
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hclose := hδ ht_dist
  rw [Real.dist_eq, abs_lt] at hclose
  have hGt_gt : 1 / 2 < G t := by linarith
  exact (lt_irrefl (1 / 2 : ℝ)) (hGt_gt.trans (hGt_lt t ht_pos ht_le_one))

end ContinuousMap
