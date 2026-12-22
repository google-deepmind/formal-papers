module

public import PaperLib.Optimization.Nonconvex.OneDimUnimodal.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.AffineSpace.MidpointZero
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Unimodal Bracketing Search Algorithms

Uniform grid search with two-stage refinement, golden section search, and Fibonacci search for
one-dimensional optimization on compact real intervals:

- **Uniform Grid Search & Two-Stage Refinement**: `PaperLib.Optimization.uniformGridNode`,
  `PaperLib.Optimization.uniformGridMin`, feasibility and attainment
  (`PaperLib.Optimization.uniformGridNode_mem_Icc`,
  `PaperLib.Optimization.exists_isMinOn_uniformGrid`), the `O(n⁻¹)` Lipschitz discretization gap
  (`PaperLib.Optimization.uniformGridMin_sub_le_of_lipschitz`), and two-stage coarse-to-fine
  refinement monotonicity (`PaperLib.Optimization.uniformGridMin_le_of_eq`,
  `PaperLib.Optimization.uniformGridMin_mul_le`,
  `PaperLib.Optimization.uniformGridMin_refined_bracket_le`).
- **Golden Section Search**: the golden reduction ratio `PaperLib.Optimization.goldenTau`,
  golden interior probes (`PaperLib.Optimization.goldenSectionLeft`,
  `PaperLib.Optimization.goldenSectionRight`) with affine representations, strict ordering, and
  single-evaluation reuse identities (`PaperLib.Optimization.goldenSectionRight_goldenSectionRight`,
  `PaperLib.Optimization.goldenSectionLeft_goldenSectionLeft`), minimization and maximization step
  and iterate operators (`PaperLib.Optimization.goldenSectionStep`,
  `PaperLib.Optimization.goldenSectionIter`, `PaperLib.Optimization.goldenSectionStepMax`,
  `PaperLib.Optimization.goldenSectionIterMax`), exact reflection–negation duality, exact `φ⁻ᵏ`
  width contraction, absolute and relative finite termination, strict unimodality bracket
  preservation, general point-in-bracket and midpoint error bounds, convergence of endpoints,
  midpoints, and interior probes, and a non-unimodal sharpness counterexample.
- **Fibonacci Search**: the Fibonacci step, finite schedule, and `ε`-perturbed final midpoint step
  (`PaperLib.Optimization.fibSearchStep`, `PaperLib.Optimization.fibSearchIter`,
  `PaperLib.Optimization.fibSearchFinalStep`), exact `(Nat.fib (N - k) / Nat.fib N) * (b - a)`
  width contraction (`PaperLib.Optimization.fibSearchIter_width`), bracket preservation for
  `k ≤ N - 3` (`PaperLib.Optimization.fibSearchIter_mem_bracket`), and `ε`-perturbed final step
  (`PaperLib.Optimization.fibSearchFinalStep_after_iter`).
- **Concrete Quadratic & Sharpness Witnesses**: explicit iterates on `fun x ↦ (x - 1 / 3) ^ 2`
  over `[0, 1]` for both golden section and Fibonacci search, plus sharpness counterexamples for
  non-unimodal golden section search and for `m = 1` in Fibonacci search.

## Main declarations

- `PaperLib.Optimization.uniformGridNode`, `PaperLib.Optimization.uniformGridNode_mem_Icc`,
  `PaperLib.Optimization.uniformGridMin`, `PaperLib.Optimization.exists_isMinOn_uniformGrid`,
  `PaperLib.Optimization.exists_abs_uniformGridNode_sub_le`,
  `PaperLib.Optimization.uniformGridMin_sub_le_of_lipschitz`,
  `PaperLib.Optimization.uniformGridMin_le_of_eq`, `PaperLib.Optimization.uniformGridMin_mul_le`,
  `PaperLib.Optimization.uniformGridMin_refined_bracket_le`.
- `PaperLib.Optimization.goldenTau`, `PaperLib.Optimization.goldenTau_eq_inv`,
  `PaperLib.Optimization.one_sub_goldenTau_eq_sq`, `PaperLib.Optimization.goldenTau_pos`,
  `PaperLib.Optimization.goldenTau_lt_one`,
  `PaperLib.Optimization.one_sub_goldenTau_lt_goldenTau`,
  `PaperLib.Optimization.goldenSectionLeft`, `PaperLib.Optimization.goldenSectionRight`,
  `PaperLib.Optimization.goldenSectionRight_goldenSectionRight`,
  `PaperLib.Optimization.goldenSectionLeft_goldenSectionLeft`,
  `PaperLib.Optimization.goldenSectionStep`, `PaperLib.Optimization.goldenSectionIter`,
  `PaperLib.Optimization.goldenSectionIter_width`,
  `PaperLib.Optimization.exists_goldenSectionIter_width_lt`,
  `PaperLib.Optimization.exists_goldenSectionIter_relWidth_lt`,
  `PaperLib.Optimization.isStrictUnimodalMinOn_goldenSectionIter`,
  `PaperLib.Optimization.goldenSectionIter_mem_bracket`,
  `PaperLib.Optimization.abs_sub_le_of_mem_goldenSectionIter`,
  `PaperLib.Optimization.abs_midpoint_goldenSectionIter_sub_le`,
  `PaperLib.Optimization.tendsto_of_mem_Icc_goldenSectionIter`,
  `PaperLib.Optimization.tendsto_goldenSectionIter`.
- `PaperLib.Optimization.goldenSectionStepMax`, `PaperLib.Optimization.goldenSectionIterMax`,
  `PaperLib.Optimization.goldenSectionStepMax_eq_neg_swap_goldenSectionStep`,
  `PaperLib.Optimization.goldenSectionIterMax_eq_neg_swap_goldenSectionIter`,
  `PaperLib.Optimization.goldenSectionIterMax_width`,
  `PaperLib.Optimization.exists_goldenSectionIterMax_width_lt`,
  `PaperLib.Optimization.exists_goldenSectionIterMax_relWidth_lt`,
  `PaperLib.Optimization.isStrictUnimodalMaxOn_goldenSectionIterMax`,
  `PaperLib.Optimization.abs_sub_le_of_mem_goldenSectionIterMax`,
  `PaperLib.Optimization.tendsto_goldenSectionLeft_iterMax`,
  `PaperLib.Optimization.tendsto_goldenSectionRight_iterMax`,
  `PaperLib.Optimization.exists_not_mem_goldenSectionStepMax_globalMax`.
- `PaperLib.Optimization.fibSearchStep`, `PaperLib.Optimization.fibSearchIter`,
  `PaperLib.Optimization.fibSearchIter_width`,
  `PaperLib.Optimization.isStrictUnimodalMinOn_fibSearchIter`,
  `PaperLib.Optimization.fibSearchIter_mem_bracket`, `PaperLib.Optimization.fibSearchFinalStep`,
  `PaperLib.Optimization.fibSearchFinalStep_after_iter`.
- `PaperLib.Optimization.goldenSectionIter_quad_one`,
  `PaperLib.Optimization.goldenSectionIter_quad_two`,
  `PaperLib.Optimization.tendsto_midpoint_goldenSectionIter_quad`,
  `PaperLib.Optimization.fibSearchIter_quad_five_one`,
  `PaperLib.Optimization.fibSearchIter_quad_five_two`,
  `PaperLib.Optimization.fibSearchFinalStep_quad_five`.

## References

* Gustavo E. O. Celis, Reza Arefidamghani, Hamidreza Anbarlooei, Daniel O. A. Cruz, *An
  optimization approach to study the phase changing behavior of multi-component mixtures*,
  arXiv:2306.16327 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

section UniformGrid

/-- The `i`-th node `a + i * (b - a) / n` of an `n`-subdivision uniform grid on `[a, b]`. -/
noncomputable def uniformGridNode (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  a + (i : ℝ) * (b - a) / n

/-- Definitional unfolding of `PaperLib.Optimization.uniformGridNode`. -/
theorem uniformGridNode_def (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    uniformGridNode a b n i = a + (i : ℝ) * (b - a) / n := by
  rfl

/-- The initial uniform grid node `i = 0` coincides with the left endpoint `a`. -/
@[simp, grind =]
theorem uniformGridNode_zero (a b : ℝ) (n : ℕ) : uniformGridNode a b n 0 = a := by
  simp [uniformGridNode_def]

/-- When `0 < n`, the final uniform grid node `Fin.last n` coincides with the right endpoint `b`.
-/
theorem uniformGridNode_last (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    uniformGridNode a b n (Fin.last n) = b := by
  rw [uniformGridNode_def, Fin.val_last]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

/-- Every uniform grid node on `[a, b]` lies inside `[a, b]` whenever `a ≤ b` and `0 < n`. -/
theorem uniformGridNode_mem_Icc {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) :
    uniformGridNode a b n i ∈ Set.Icc a b := by
  rw [uniformGridNode_def, Set.mem_Icc]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hi_le : (i : ℝ) ≤ n := Nat.cast_le.mpr (Fin.is_le i)
  have hi_nonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨?_, ?_⟩
  · have hstep : 0 ≤ (i : ℝ) * (b - a) / n := div_nonneg (mul_nonneg hi_nonneg hba) hn_pos.le
    linarith
  · have hdiv : (i : ℝ) * (b - a) / n ≤ (n : ℝ) * (b - a) / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi_le hba) hn_pos.le
    have hfull : (n : ℝ) * (b - a) / n = b - a := mul_div_cancel_left₀ (b - a) hn_pos.ne'
    linarith

/-- Uniform grid nodes are monotone in the index `i` whenever `a ≤ b`. -/
theorem uniformGridNode_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Monotone (uniformGridNode a b n) := by
  intro i j hij
  rw [uniformGridNode_def, uniformGridNode_def]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
  gcongr

/-- Uniform grid nodes are strictly monotone in the index `i` whenever `a < b` and `0 < n`. -/
theorem uniformGridNode_strictMono {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) :
    StrictMono (uniformGridNode a b n) := by
  intro i j hij
  rw [uniformGridNode_def, uniformGridNode_def]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hij' : (i : ℝ) < j := Nat.cast_lt.mpr hij
  gcongr

/-- Minimum of `f : ℝ → ℝ` over the `n + 1` uniform grid nodes on `[a, b]`. -/
noncomputable def uniformGridMin (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ f (uniformGridNode a b n i))

/-- Definitional unfolding of `PaperLib.Optimization.uniformGridMin`. -/
theorem uniformGridMin_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    uniformGridMin f a b n =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (n + 1) ↦ f (uniformGridNode a b n i)) := by
  rfl

/-- The uniform grid minimum bounds `f` at every grid node from below. -/
theorem uniformGridMin_le (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    uniformGridMin f a b n ≤ f (uniformGridNode a b n i) := by
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Attainment of the uniform grid minimum at some grid index `i₀ : Fin (n + 1)`. -/
theorem exists_isMinOn_uniformGrid (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    ∃ i₀ : Fin (n + 1),
      f (uniformGridNode a b n i₀) = uniformGridMin f a b n ∧
        ∀ i : Fin (n + 1), f (uniformGridNode a b n i₀) ≤ f (uniformGridNode a b n i) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (n + 1) ↦ f (uniformGridNode a b n i)) Finset.univ_nonempty
  have hle : uniformGridMin f a b n ≤ f (uniformGridNode a b n i₀) := uniformGridMin_le f a b n i₀
  have hge : f (uniformGridNode a b n i₀) ≤ uniformGridMin f a b n :=
    Finset.le_inf' Finset.univ_nonempty _ (fun j _ ↦ hi₀ j (Finset.mem_univ j))
  exact ⟨i₀, le_antisymm hge hle, fun j ↦ hi₀ j (Finset.mem_univ j)⟩

/-- Every point `x ∈ [a, b]` lies within distance `(b - a) / (2 * n)` of some uniform grid node
when `a ≤ b` and `0 < n`. -/
theorem exists_abs_uniformGridNode_sub_le {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b)
    {n : ℕ} (hn : 0 < n) :
    ∃ i : Fin (n + 1), |uniformGridNode a b n i - x| ≤ (b - a) / (2 * n) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, ?_⟩
    rw [le_antisymm hx.2 hx.1]
    simp [uniformGridNode_zero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hba : 0 < b - a := sub_pos.mpr hlt
    let h : ℝ := (b - a) / n
    have hh_pos : 0 < h := div_pos hba hn_pos
    let t : ℝ := (x - a) / h
    have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le
    have ht_le : t ≤ n := by
      rw [div_le_iff₀ hh_pos]
      linarith [hx.2, mul_div_cancel₀ (b - a) hn_pos.ne']
    let q : ℕ := ⌊t⌋₊
    have hq_le_n : q ≤ n := Nat.floor_le_of_le ht_le
    rcases eq_or_lt_of_le hq_le_n with hqn | hqn
    · refine ⟨Fin.last n, ?_⟩
      have htn : t = n := le_antisymm ht_le (hqn ▸ Nat.floor_le ht_nonneg)
      have hxb : x = b := by
        linarith [(div_eq_iff hh_pos.ne').mp htn, mul_div_cancel₀ (b - a) hn_pos.ne']
      rw [uniformGridNode_last a b hn, hxb, sub_self, abs_zero]
      positivity
    · have hqt_lo : (q : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have hqt_hi : t < (q : ℝ) + 1 := Nat.lt_floor_add_one t
      have hnode : ∀ m : Fin (n + 1), uniformGridNode a b n m - x = ((m : ℝ) - t) * h := by
        intro m
        rw [uniformGridNode_def]
        have hx_eq : x = a + t * h := by
          dsimp [t]; rw [div_mul_cancel₀ _ hh_pos.ne', add_sub_cancel]
        have hm_eq : (m : ℝ) * (b - a) / n = (m : ℝ) * h := by dsimp [h]; ring
        linarith
      have hhalf : h / 2 = (b - a) / (2 * n) := by dsimp [h]; ring
      by_cases hmid : t ≤ (q : ℝ) + 1 / 2
      · refine ⟨⟨q, Nat.lt_succ_of_le hq_le_n⟩, ?_⟩
        rw [hnode, abs_mul, abs_of_pos hh_pos, ← hhalf]
        have habs : |(q : ℝ) - t| ≤ 1 / 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        nlinarith
      · refine ⟨⟨q + 1, Nat.lt_succ_of_le hqn⟩, ?_⟩
        rw [hnode, abs_mul, abs_of_pos hh_pos, ← hhalf]
        have hcast : ((⟨q + 1, Nat.lt_succ_of_le hqn⟩ : Fin (n + 1)) : ℝ) = (q : ℝ) + 1 := by
          norm_cast
        rw [hcast]
        have habs : |(q : ℝ) + 1 - t| ≤ 1 / 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        nlinarith

/-- Lipschitz discretization gap bound for uniform grid search on `[a, b]`: when `a ≤ b`,
`0 < n`, and `f` is `L`-Lipschitz on `[a, b]`, the grid minimum exceeds `f x*` by at most
`L * (b - a) / (2 * n)` for any `x* ∈ [a, b]`. -/
theorem uniformGridMin_sub_le_of_lipschitz {f : ℝ → ℝ} {a b L x₀ : ℝ} (hab : a ≤ b) {n : ℕ}
    (hn : 0 < n) (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x - y|)
    (hx₀ : x₀ ∈ Set.Icc a b) :
    uniformGridMin f a b n - f x₀ ≤ L * (b - a) / (2 * n) := by
  rcases eq_or_lt_of_le hab with h_eq | hlt
  · subst h_eq
    have hx₀a : x₀ = a := le_antisymm hx₀.2 hx₀.1
    subst hx₀a
    have hle := uniformGridMin_le f x₀ x₀ n 0
    rw [uniformGridNode_zero] at hle
    linarith [show L * (x₀ - x₀) / (2 * n) = 0 by ring]
  · have hL_nonneg : 0 ≤ L := by
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hlip_ab := hlip a (Set.left_mem_Icc.mpr hab) b (Set.right_mem_Icc.mpr hab)
      have habs_ab : |a - b| = b - a := abs_sub_comm a b ▸ abs_of_pos hba
      rw [habs_ab] at hlip_ab
      have h0 : 0 ≤ L * (b - a) := (abs_nonneg _).trans hlip_ab
      exact nonneg_of_mul_nonneg_left h0 hba
    obtain ⟨i, hi⟩ := exists_abs_uniformGridNode_sub_le hab hx₀ hn
    have hmin_le : uniformGridMin f a b n ≤ f (uniformGridNode a b n i) :=
      uniformGridMin_le f a b n i
    have hdiff : f (uniformGridNode a b n i) - f x₀ ≤ L * (b - a) / (2 * n) := by
      have h1 : f (uniformGridNode a b n i) - f x₀ ≤ |f (uniformGridNode a b n i) - f x₀| :=
        le_abs_self _
      have h2 : |f (uniformGridNode a b n i) - f x₀| ≤ L * |uniformGridNode a b n i - x₀| :=
        hlip _ (uniformGridNode_mem_Icc hab hn i) _ hx₀
      have h3 : L * |uniformGridNode a b n i - x₀| ≤ L * ((b - a) / (2 * n)) :=
        mul_le_mul_of_nonneg_left hi hL_nonneg
      linarith [show L * ((b - a) / (2 * n)) = L * (b - a) / (2 * n) by ring]
    linarith

/-- Two-stage grid refinement monotonicity: if a coarse grid minimizer coincides with a fine grid
node on `[a', b']`, then the fine grid minimum is at most the coarse grid minimum. -/
theorem uniformGridMin_le_of_eq {f : ℝ → ℝ} {a b a' b' : ℝ} {n m : ℕ}
    {i₀ : Fin (n + 1)} {j₀ : Fin (m + 1)}
    (hi₀ : f (uniformGridNode a b n i₀) = uniformGridMin f a b n)
    (heq : uniformGridNode a' b' m j₀ = uniformGridNode a b n i₀) :
    uniformGridMin f a' b' m ≤ uniformGridMin f a b n := by
  calc
    uniformGridMin f a' b' m ≤ f (uniformGridNode a' b' m j₀) := uniformGridMin_le f a' b' m j₀
    _ = f (uniformGridNode a b n i₀) := by rw [heq]
    _ = uniformGridMin f a b n := hi₀

/-- Uniform `k`-fold subdivision refinement never increases the grid minimum. -/
theorem uniformGridMin_mul_le (f : ℝ → ℝ) (a b : ℝ) {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    uniformGridMin f a b (k * n) ≤ uniformGridMin f a b n := by
  obtain ⟨i₀, hi₀, -⟩ := exists_isMinOn_uniformGrid f a b n
  have hkn : k * i₀.val < k * n + 1 :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_left k (Fin.is_le i₀))
  refine uniformGridMin_le_of_eq hi₀ (j₀ := ⟨k * i₀.val, hkn⟩) ?_
  rw [uniformGridNode_def, uniformGridNode_def]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  field_simp

/-- Two-stage neighbor-bracket refinement: centering an even fine grid `2 * k` on the neighbor
bracket `[x_{i₀ - 1}, x_{i₀ + 1}]` around a coarse minimizer `i₀` preserves the coarse minimizer
as a fine node, guarantees `min_fine ≤ min_coarse`, and shrinks the bracket width to at most
`2 * (b - a) / n`. -/
theorem uniformGridMin_refined_bracket_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) {i₀ : Fin (n + 1)}
    (hi₀ : f (uniformGridNode a b n i₀) = uniformGridMin f a b n) :
    let a' := uniformGridNode a b n ⟨i₀.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i₀.isLt⟩
    let b' := uniformGridNode a b n ⟨min (i₀.val + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    uniformGridMin f a' b' (2 * k) ≤ uniformGridMin f a b n ∧ b' - a' ≤ 2 * (b - a) / n := by
  intro a' b'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hmin_le : uniformGridMin f a' b' (2 * k) ≤ uniformGridMin f a b n := by
    by_cases hi0 : i₀.val = 0
    · refine uniformGridMin_le_of_eq hi₀ (j₀ := 0) ?_
      rw [uniformGridNode_zero]
      dsimp [a']; congr 1; ext; simp [hi0]
    · by_cases hin : i₀.val = n
      · refine uniformGridMin_le_of_eq hi₀ (j₀ := Fin.last (2 * k)) ?_
        rw [uniformGridNode_last a' b' (Nat.mul_pos two_pos hk)]
        dsimp [b']; congr 1; ext; simp [hin]
      · have hi_pos : 0 < i₀.val := Nat.pos_of_ne_zero hi0
        have hi_lt : i₀.val < n := lt_of_le_of_ne (Fin.is_le i₀) hin
        refine uniformGridMin_le_of_eq hi₀ (j₀ := ⟨k, by omega⟩) ?_
        have ha' : a' = a + ((i₀.val : ℝ) - 1) * (b - a) / n := by
          dsimp [a']; rw [uniformGridNode_def]; dsimp only [Fin.val_mk]
          rw [Nat.cast_sub hi_pos, Nat.cast_one]
        have hb' : b' = a + ((i₀.val : ℝ) + 1) * (b - a) / n := by
          dsimp [b']; rw [uniformGridNode_def]; dsimp only [Fin.val_mk]
          rw [Nat.min_eq_left hi_lt]; push_cast; rfl
        rw [uniformGridNode_def, uniformGridNode_def, ha', hb']; dsimp only [Fin.val_mk]
        push_cast; field_simp; ring
  have hwidth : b' - a' ≤ 2 * (b - a) / n := by
    dsimp [a', b']
    rw [uniformGridNode_def, uniformGridNode_def]
    dsimp only [Fin.val_mk]
    have hnat_le : i₀.val - 1 ≤ min (i₀.val + 1) n := by omega
    have hnat_diff : min (i₀.val + 1) n - (i₀.val - 1) ≤ 2 := by omega
    have hdiff : ((min (i₀.val + 1) n : ℕ) : ℝ) - ((i₀.val - 1 : ℕ) : ℝ) ≤ 2 := by
      rw [← Nat.cast_sub hnat_le]; exact_mod_cast hnat_diff
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc
      a + ((min (i₀.val + 1) n : ℕ) : ℝ) * (b - a) / n -
          (a + ((i₀.val - 1 : ℕ) : ℝ) * (b - a) / n)
          = (((min (i₀.val + 1) n : ℕ) : ℝ) - ((i₀.val - 1 : ℕ) : ℝ)) * (b - a) / n := by ring
      _ ≤ 2 * (b - a) / n := by gcongr
  exact ⟨hmin_le, hwidth⟩

end UniformGrid

section GoldenSection

/-- The golden reduction ratio `τ := φ - 1 = (√5 - 1) / 2`. -/
noncomputable def goldenTau : ℝ := Real.goldenRatio - 1

/-- Definitional unfolding of `PaperLib.Optimization.goldenTau`. -/
theorem goldenTau_def : goldenTau = Real.goldenRatio - 1 := by rfl

/-- The golden reduction ratio equals the reciprocal of the golden ratio: `τ = φ⁻¹`. -/
theorem goldenTau_eq_inv : goldenTau = Real.goldenRatio⁻¹ := by
  have hmul : goldenTau * Real.goldenRatio = 1 := by
    rw [goldenTau_def]
    calc
      (Real.goldenRatio - 1) * Real.goldenRatio = Real.goldenRatio ^ 2 - Real.goldenRatio := by
        ring
      _ = (Real.goldenRatio + 1) - Real.goldenRatio := by rw [Real.goldenRatio_sq]
      _ = 1 := by ring
  exact eq_inv_of_mul_eq_one_left hmul

/-- Complement identity for the golden reduction ratio: `1 - τ = τ ^ 2`. -/
theorem one_sub_goldenTau_eq_sq : 1 - goldenTau = goldenTau ^ 2 := by
  rw [goldenTau_def]
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  linear_combination -hsq

/-- Strict positivity `0 < τ`. -/
theorem goldenTau_pos : 0 < goldenTau := by
  rw [goldenTau_def]
  linarith [Real.one_lt_goldenRatio]

/-- Strict upper bound `τ < 1`. -/
theorem goldenTau_lt_one : goldenTau < 1 := by
  rw [goldenTau_def]
  linarith [Real.goldenRatio_lt_two]

/-- Strict positivity `0 < 1 - τ`. -/
theorem one_sub_goldenTau_pos : 0 < 1 - goldenTau :=
  sub_pos.mpr goldenTau_lt_one

/-- Strict ordering `1 - τ < τ` ensuring interior test points `x₁ < x₂` in golden section search.
-/
theorem one_sub_goldenTau_lt_goldenTau : 1 - goldenTau < goldenTau := by
  rw [one_sub_goldenTau_eq_sq, sq]
  exact mul_lt_of_lt_one_left goldenTau_pos goldenTau_lt_one

/-- Left golden interior probe `b - τ * (b - a)` of `[a, b]`. -/
noncomputable def goldenSectionLeft (a b : ℝ) : ℝ :=
  b - goldenTau * (b - a)

/-- Right golden interior probe `a + τ * (b - a)` of `[a, b]`. -/
noncomputable def goldenSectionRight (a b : ℝ) : ℝ :=
  a + goldenTau * (b - a)

/-- Affine representation `goldenSectionLeft a b = b - (b - a) / Real.goldenRatio`. -/
theorem goldenSectionLeft_eq_sub_div (a b : ℝ) :
    goldenSectionLeft a b = b - (b - a) / Real.goldenRatio := by
  rw [goldenSectionLeft, goldenTau_eq_inv, inv_mul_eq_div]

/-- Affine representation `goldenSectionRight a b = a + (b - a) / Real.goldenRatio`. -/
theorem goldenSectionRight_eq_add_div (a b : ℝ) :
    goldenSectionRight a b = a + (b - a) / Real.goldenRatio := by
  rw [goldenSectionRight, goldenTau_eq_inv, inv_mul_eq_div]

/-- Affine representation `goldenSectionLeft a b = a + (b - a) / Real.goldenRatio ^ 2`. -/
theorem goldenSectionLeft_eq_add_div_sq (a b : ℝ) :
    goldenSectionLeft a b = a + (b - a) / Real.goldenRatio ^ 2 := by
  have hid : goldenSectionLeft a b = a + (1 - goldenTau) * (b - a) := by
    rw [goldenSectionLeft]; ring
  rw [hid, one_sub_goldenTau_eq_sq, goldenTau_eq_inv, inv_pow, inv_mul_eq_div]

/-- Weighted-average representation `goldenSectionLeft a b = (b + φ * a) / (1 + φ)`. -/
theorem goldenSectionLeft_eq_div_one_add (a b : ℝ) :
    goldenSectionLeft a b = (b + Real.goldenRatio * a) / (1 + Real.goldenRatio) := by
  rw [goldenSectionLeft_eq_add_div_sq]
  have hphi2 : (1 : ℝ) + Real.goldenRatio = Real.goldenRatio ^ 2 := by
    linarith [Real.goldenRatio_sq]
  have hsq : Real.goldenRatio ^ 2 ≠ 0 := pow_ne_zero 2 Real.goldenRatio_ne_zero
  rw [hphi2]
  apply mul_right_cancel₀ hsq
  rw [add_mul, div_mul_cancel₀ _ hsq, div_mul_cancel₀ _ hsq, Real.goldenRatio_sq]
  ring

/-- Complement representation `goldenSectionRight a b = a + (b - goldenSectionLeft a b)`. -/
theorem goldenSectionRight_eq_add_sub_left (a b : ℝ) :
    goldenSectionRight a b = a + (b - goldenSectionLeft a b) := by
  rw [goldenSectionRight, goldenSectionLeft]; ring

/-- Symmetry of the two golden interior probes around the midpoint of `[a, b]`. -/
theorem goldenSectionLeft_add_goldenSectionRight (a b : ℝ) :
    goldenSectionLeft a b + goldenSectionRight a b = a + b := by
  rw [goldenSectionLeft, goldenSectionRight]; ring

/-- Strict left-endpoint ordering `a < goldenSectionLeft a b` whenever `a < b`. -/
theorem lt_goldenSectionLeft {a b : ℝ} (h : a < b) : a < goldenSectionLeft a b := by
  rw [goldenSectionLeft]
  linarith [mul_pos one_sub_goldenTau_pos (sub_pos.mpr h)]

/-- Strict interior probe ordering `goldenSectionLeft a b < goldenSectionRight a b` when `a < b`.
-/
theorem goldenSectionLeft_lt_goldenSectionRight {a b : ℝ} (h : a < b) :
    goldenSectionLeft a b < goldenSectionRight a b := by
  rw [goldenSectionLeft, goldenSectionRight]
  linarith [mul_pos (sub_pos.mpr one_sub_goldenTau_lt_goldenTau) (sub_pos.mpr h)]

/-- Strict right-endpoint ordering `goldenSectionRight a b < b` whenever `a < b`. -/
theorem goldenSectionRight_lt {a b : ℝ} (h : a < b) : goldenSectionRight a b < b := by
  rw [goldenSectionRight]
  linarith [mul_pos one_sub_goldenTau_pos (sub_pos.mpr h)]

/-- Exact reuse identity on the left golden subbracket: the right probe of `[a, x_R(a, b)]` is
precisely `x_L(a, b)`. -/
theorem goldenSectionRight_goldenSectionRight (a b : ℝ) :
    goldenSectionRight a (goldenSectionRight a b) = goldenSectionLeft a b := by
  rw [goldenSectionRight, goldenSectionRight, goldenSectionLeft]
  have hsq := one_sub_goldenTau_eq_sq
  linear_combination (a - b) * hsq

/-- Exact reuse identity on the right golden subbracket: the left probe of `[x_L(a, b), b]` is
precisely `x_R(a, b)`. -/
theorem goldenSectionLeft_goldenSectionLeft (a b : ℝ) :
    goldenSectionLeft (goldenSectionLeft a b) b = goldenSectionRight a b := by
  rw [goldenSectionLeft, goldenSectionLeft, goldenSectionRight]
  have hsq := one_sub_goldenTau_eq_sq
  linear_combination (b - a) * hsq

/-- Width of the left golden subbracket `[a, goldenSectionRight a b]`. -/
theorem goldenSectionRight_sub_left (a b : ℝ) :
    goldenSectionRight a b - a = (b - a) / Real.goldenRatio := by
  rw [goldenSectionRight_eq_add_div]; ring

/-- Width of the right golden subbracket `[goldenSectionLeft a b, b]`. -/
theorem right_sub_goldenSectionLeft (a b : ℝ) :
    b - goldenSectionLeft a b = (b - a) / Real.goldenRatio := by
  rw [goldenSectionLeft_eq_sub_div]; ring

/-- Reflection identity `goldenSectionLeft (-b) (-a) = -goldenSectionRight a b`. -/
theorem goldenSectionLeft_neg (a b : ℝ) :
    goldenSectionLeft (-b) (-a) = -goldenSectionRight a b := by
  rw [goldenSectionLeft, goldenSectionRight]; ring

/-- Reflection identity `goldenSectionRight (-b) (-a) = -goldenSectionLeft a b`. -/
theorem goldenSectionRight_neg (a b : ℝ) :
    goldenSectionRight (-b) (-a) = -goldenSectionLeft a b := by
  rw [goldenSectionLeft, goldenSectionRight]; ring

/-- One golden section bracket-reduction step on `p = (u, v)`, evaluating `f` at
`x₁ = v - τ * (v - u)` and `x₂ = u + τ * (v - u)`. -/
noncomputable def goldenSectionStep (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let x₁ := goldenSectionLeft p.1 p.2
  let x₂ := goldenSectionRight p.1 p.2
  if f x₁ ≤ f x₂ then (p.1, x₂) else (x₁, p.2)

/-- Definitional unfolding of `PaperLib.Optimization.goldenSectionStep`. -/
theorem goldenSectionStep_def (f : ℝ → ℝ) (p : ℝ × ℝ) :
    goldenSectionStep f p =
      let x₁ := p.2 - goldenTau * (p.2 - p.1)
      let x₂ := p.1 + goldenTau * (p.2 - p.1)
      if f x₁ ≤ f x₂ then (p.1, x₂) else (x₁, p.2) := by
  rfl

/-- Exact single-step width contraction `(step p).2 - (step p).1 = τ * (p.2 - p.1)`. -/
theorem goldenSectionStep_width (f : ℝ → ℝ) (p : ℝ × ℝ) :
    (goldenSectionStep f p).2 - (goldenSectionStep f p).1 = goldenTau * (p.2 - p.1) := by
  rw [goldenSectionStep_def]; dsimp only; split_ifs <;> ring

/-- Endpoint ordering preservation `p.1 ≤ p.2 → (step p).1 ≤ (step p).2`. -/
theorem goldenSectionStep_le {f : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    (goldenSectionStep f p).1 ≤ (goldenSectionStep f p).2 := by
  rw [← sub_nonneg, goldenSectionStep_width]
  exact mul_nonneg goldenTau_pos.le (sub_nonneg.mpr hp)

/-- Strict non-degeneracy preservation `p.1 < p.2 → (step p).1 < (step p).2`. -/
theorem goldenSectionStep_lt {f : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 < p.2) :
    (goldenSectionStep f p).1 < (goldenSectionStep f p).2 := by
  rw [← sub_pos, goldenSectionStep_width]
  exact mul_pos goldenTau_pos (sub_pos.mpr hp)

/-- Left-endpoint monotonicity `p.1 ≤ (step p).1` when `p.1 ≤ p.2`. -/
theorem goldenSectionStep_fst_ge {f : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    p.1 ≤ (goldenSectionStep f p).1 := by
  rw [goldenSectionStep_def]; dsimp only
  split_ifs
  · exact le_rfl
  · linarith [mul_nonneg one_sub_goldenTau_pos.le (sub_nonneg.mpr hp)]

/-- Right-endpoint antitonicity `(step p).2 ≤ p.2` when `p.1 ≤ p.2`. -/
theorem goldenSectionStep_snd_le {f : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    (goldenSectionStep f p).2 ≤ p.2 := by
  rw [goldenSectionStep_def]; dsimp only
  split_ifs
  · linarith [mul_nonneg one_sub_goldenTau_pos.le (sub_nonneg.mpr hp)]
  · exact le_rfl

/-- One golden section step preserves strict unimodality with the same minimizer `x₀`. -/
theorem isStrictUnimodalMinOn_goldenSectionStep {f : ℝ → ℝ} {p : ℝ × ℝ} {x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f p.1 p.2 x₀) :
    IsStrictUnimodalMinOn f (goldenSectionStep f p).1 (goldenSectionStep f p).2 x₀ := by
  rcases eq_or_lt_of_le h.le with hp_eq | hp_lt
  · have hx₀p : x₀ = p.1 := le_antisymm (hp_eq ▸ h.le_right) h.le_left
    rw [goldenSectionStep_def]; dsimp only
    split_ifs <;> simp [← hp_eq, hx₀p, isStrictUnimodalMinOn_self]
  · unfold goldenSectionStep; dsimp only
    have hax₁ : p.1 ≤ goldenSectionLeft p.1 p.2 := (lt_goldenSectionLeft hp_lt).le
    have hx₁₂ : goldenSectionLeft p.1 p.2 < goldenSectionRight p.1 p.2 :=
      goldenSectionLeft_lt_goldenSectionRight hp_lt
    have hx₂b : goldenSectionRight p.1 p.2 ≤ p.2 := (goldenSectionRight_lt hp_lt).le
    by_cases hcmp : f (goldenSectionLeft p.1 p.2) ≤ f (goldenSectionRight p.1 p.2)
    · simp only [hcmp, ↓reduceIte]; exact isStrictUnimodalMinOn_left_of_le h hax₁ hx₁₂ hx₂b hcmp
    · simp only [hcmp, ↓reduceIte]
      exact isStrictUnimodalMinOn_right_of_le h hax₁ hx₁₂ hx₂b (le_of_not_ge hcmp)

/-- `k`-fold iteration of golden section search starting from `[a, b]`. -/
noncomputable def goldenSectionIter (f : ℝ → ℝ) (k : ℕ) (a b : ℝ) : ℝ × ℝ :=
  (goldenSectionStep f)^[k] (a, b)

/-- Definitional unfolding of `PaperLib.Optimization.goldenSectionIter`. -/
theorem goldenSectionIter_def (f : ℝ → ℝ) (k : ℕ) (a b : ℝ) :
    goldenSectionIter f k a b = (goldenSectionStep f)^[k] (a, b) := by
  rfl

/-- Base case `k = 0` of golden section iteration. -/
@[simp, grind =]
theorem goldenSectionIter_zero (f : ℝ → ℝ) (a b : ℝ) : goldenSectionIter f 0 a b = (a, b) := by
  rfl

/-- Recursive step `k + 1` of golden section iteration. -/
@[simp, grind =]
theorem goldenSectionIter_succ (f : ℝ → ℝ) (k : ℕ) (a b : ℝ) :
    goldenSectionIter f (k + 1) a b = goldenSectionStep f (goldenSectionIter f k a b) := by
  exact Function.iterate_succ_apply' _ _ _

/-- Exact geometric width contraction `b_k - a_k = (Real.goldenRatio⁻¹) ^ k * (b - a)`. -/
theorem goldenSectionIter_width (f : ℝ → ℝ) (k : ℕ) (a b : ℝ) :
    (goldenSectionIter f k a b).2 - (goldenSectionIter f k a b).1 =
      (Real.goldenRatio⁻¹) ^ k * (b - a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [goldenSectionIter_succ, goldenSectionStep_width, ih, goldenTau_eq_inv, pow_succ', mul_assoc]

/-- Endpoint ordering `a ≤ b → a_k ≤ b_k` along golden section iteration. -/
theorem goldenSectionIter_le (f : ℝ → ℝ) (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (goldenSectionIter f k a b).1 ≤ (goldenSectionIter f k a b).2 := by
  induction k with
  | zero => simpa using hab
  | succ k ih =>
    rw [goldenSectionIter_succ]
    exact goldenSectionStep_le ih

/-- Strict non-degeneracy `a < b → a_k < b_k` along golden section iteration. -/
theorem goldenSectionIter_lt (f : ℝ → ℝ) (k : ℕ) {a b : ℝ} (hab : a < b) :
    (goldenSectionIter f k a b).1 < (goldenSectionIter f k a b).2 := by
  induction k with
  | zero => simpa using hab
  | succ k ih =>
    rw [goldenSectionIter_succ]
    exact goldenSectionStep_lt ih

/-- The left endpoints of golden section search form a monotone nondecreasing sequence. -/
theorem goldenSectionIter_fst_mono (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    Monotone fun k ↦ (goldenSectionIter f k a b).1 :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [goldenSectionIter_succ]
    exact goldenSectionStep_fst_ge (goldenSectionIter_le f k hab)

/-- The right endpoints of golden section search form an antitone nonincreasing sequence. -/
theorem goldenSectionIter_snd_anti (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    Antitone fun k ↦ (goldenSectionIter f k a b).2 :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [goldenSectionIter_succ]
    exact goldenSectionStep_snd_le (goldenSectionIter_le f k hab)

/-- Every iterate bracket `[a_k, b_k]` is contained in the initial bracket `[a, b]` when `a ≤ b`.
-/
theorem goldenSectionIter_Icc_subset (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    Set.Icc (goldenSectionIter f k a b).1 (goldenSectionIter f k a b).2 ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc (goldenSectionIter_fst_mono f hab (Nat.zero_le k))
    (goldenSectionIter_snd_anti f hab (Nat.zero_le k))

private lemma tendsto_goldenRatio_inv_pow_mul (c : ℝ) :
    Tendsto (fun k : ℕ ↦ (Real.goldenRatio⁻¹) ^ k * c) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) ≤ Real.goldenRatio⁻¹ := inv_nonneg.mpr Real.goldenRatio_pos.le
  have h1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const c

/-- The golden section bracket width converges geometrically to `0`. -/
theorem tendsto_goldenSectionIter_width (f : ℝ → ℝ) (a b : ℝ) :
    Tendsto (fun k ↦ (goldenSectionIter f k a b).2 - (goldenSectionIter f k a b).1)
      atTop (𝓝 0) := by
  simpa only [goldenSectionIter_width] using tendsto_goldenRatio_inv_pow_mul (b - a)

/-- Finite termination of golden section search under an absolute width tolerance `ε > 0`. -/
theorem exists_goldenSectionIter_width_lt (f : ℝ → ℝ) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, (goldenSectionIter f k a b).2 - (goldenSectionIter f k a b).1 < ε :=
  Filter.eventually_atTop.mp ((tendsto_goldenSectionIter_width f a b).eventually (gt_mem_nhds hε))

/-- Finite termination of golden section search under the relative width tolerance
`(b_k - a_k) / b_k < ε` when `0 < a < b` and `0 < ε`. -/
theorem exists_goldenSectionIter_relWidth_lt (f : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N,
      ((goldenSectionIter f k a b).2 - (goldenSectionIter f k a b).1) /
        (goldenSectionIter f k a b).2 < ε := by
  obtain ⟨N, hN⟩ := exists_goldenSectionIter_width_lt f a b (mul_pos hε ha)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hle_right : a ≤ (goldenSectionIter f k a b).2 :=
    (goldenSectionIter_fst_mono f hab.le (Nat.zero_le k)).trans
      (goldenSectionIter_lt f k hab).le
  rw [div_lt_iff₀ (ha.trans_le hle_right)]
  exact (hN k hk).trans_le (mul_le_mul_of_nonneg_left hle_right hε.le)

/-- Strict unimodality invariance across all `k` iterations of golden section search. -/
theorem isStrictUnimodalMinOn_goldenSectionIter {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) (k : ℕ) :
    IsStrictUnimodalMinOn f (goldenSectionIter f k a b).1 (goldenSectionIter f k a b).2 x₀ := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [goldenSectionIter_succ]
    exact isStrictUnimodalMinOn_goldenSectionStep ih

/-- Bracket containment and nestedness for golden section search: for every `k : ℕ`, the unique
minimizer `x₀` lies in `[a_k, b_k]` and `[a_k, b_k] ⊆ [a, b]`. -/
theorem goldenSectionIter_mem_bracket {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) (k : ℕ) :
    x₀ ∈ Set.Icc (goldenSectionIter f k a b).1 (goldenSectionIter f k a b).2 ∧
      Set.Icc (goldenSectionIter f k a b).1 (goldenSectionIter f k a b).2 ⊆ Set.Icc a b :=
  ⟨(isStrictUnimodalMinOn_goldenSectionIter h k).mem_Icc, goldenSectionIter_Icc_subset f h.le k⟩

/-- Quantitative error bound: any point `y` inside the `k`-th golden section bracket satisfies
`|y - x₀| ≤ (Real.goldenRatio⁻¹) ^ k * (b - a)`. -/
theorem abs_sub_le_of_mem_goldenSectionIter {f : ℝ → ℝ} {a b x₀ y : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) (k : ℕ)
    (hy : y ∈ Set.Icc (goldenSectionIter f k a b).1 (goldenSectionIter f k a b).2) :
    |y - x₀| ≤ (Real.goldenRatio⁻¹) ^ k * (b - a) := by
  have hx₀ := (goldenSectionIter_mem_bracket h k).1
  rw [← goldenSectionIter_width f k a b, abs_le]
  constructor <;> linarith [hy.1, hy.2, hx₀.1, hx₀.2]

/-- Left-endpoint error bound `|a_k - x₀| ≤ (Real.goldenRatio⁻¹) ^ k * (b - a)`. -/
theorem abs_fst_goldenSectionIter_sub_le {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) (k : ℕ) :
    |(goldenSectionIter f k a b).1 - x₀| ≤ (Real.goldenRatio⁻¹) ^ k * (b - a) :=
  abs_sub_le_of_mem_goldenSectionIter h k ⟨le_rfl, goldenSectionIter_le f k h.le⟩

/-- Right-endpoint error bound `|b_k - x₀| ≤ (Real.goldenRatio⁻¹) ^ k * (b - a)`. -/
theorem abs_snd_goldenSectionIter_sub_le {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) (k : ℕ) :
    |(goldenSectionIter f k a b).2 - x₀| ≤ (Real.goldenRatio⁻¹) ^ k * (b - a) :=
  abs_sub_le_of_mem_goldenSectionIter h k ⟨goldenSectionIter_le f k h.le, le_rfl⟩

/-- Midpoint error bound `|midpoint ℝ a_k b_k - x₀| ≤ (Real.goldenRatio⁻¹) ^ k * (b - a) / 2`. -/
theorem abs_midpoint_goldenSectionIter_sub_le {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) (k : ℕ) :
    |midpoint ℝ (goldenSectionIter f k a b).1 (goldenSectionIter f k a b).2 - x₀| ≤
      (Real.goldenRatio⁻¹) ^ k * (b - a) / 2 := by
  have hx₀ := (goldenSectionIter_mem_bracket h k).1
  have hmid : midpoint ℝ (goldenSectionIter f k a b).1 (goldenSectionIter f k a b).2 =
      ((goldenSectionIter f k a b).1 + (goldenSectionIter f k a b).2) / 2 := by
    linarith [midpoint_add_self ℝ (goldenSectionIter f k a b).1 (goldenSectionIter f k a b).2]
  rw [hmid, ← goldenSectionIter_width f k a b, abs_sub_le_iff]
  constructor <;> linarith [hx₀.1, hx₀.2]

/-- Any sequence `x k ∈ [a_k, b_k]` inside the golden section brackets converges to `x₀`. -/
theorem tendsto_of_mem_Icc_goldenSectionIter {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) {x : ℕ → ℝ}
    (hx : ∀ k, x k ∈ Set.Icc (goldenSectionIter f k a b).1 (goldenSectionIter f k a b).2) :
    Tendsto x atTop (𝓝 x₀) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun k ↦ abs_sub_le_of_mem_goldenSectionIter h k (hx k))
    (tendsto_goldenRatio_inv_pow_mul (b - a))

/-- Left endpoint of golden section search converges to `x₀`. -/
theorem tendsto_goldenSectionIter_fst {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) :
    Tendsto (fun k ↦ (goldenSectionIter f k a b).1) atTop (𝓝 x₀) :=
  tendsto_of_mem_Icc_goldenSectionIter h fun k ↦ ⟨le_rfl, goldenSectionIter_le f k h.le⟩

/-- Right endpoint of golden section search converges to `x₀`. -/
theorem tendsto_goldenSectionIter_snd {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) :
    Tendsto (fun k ↦ (goldenSectionIter f k a b).2) atTop (𝓝 x₀) :=
  tendsto_of_mem_Icc_goldenSectionIter h fun k ↦ ⟨goldenSectionIter_le f k h.le, le_rfl⟩

/-- Midpoint of golden section search converges to `x₀`. -/
theorem tendsto_midpoint_goldenSectionIter {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) :
    Tendsto (fun k ↦ midpoint ℝ (goldenSectionIter f k a b).1 (goldenSectionIter f k a b).2)
      atTop (𝓝 x₀) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    (tendsto_goldenRatio_inv_pow_mul ((b - a) / 2))
  simpa only [Function.comp_apply, mul_div_assoc] using abs_midpoint_goldenSectionIter_sub_le h k

/-- Joint convergence `(a_k, b_k) → (x₀, x₀)` of the golden section bracket. -/
theorem tendsto_goldenSectionIter {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) :
    Tendsto (fun k ↦ goldenSectionIter f k a b) atTop (𝓝 (x₀, x₀)) :=
  (tendsto_goldenSectionIter_fst h).prodMk_nhds (tendsto_goldenSectionIter_snd h)

/-- One maximization golden section bracket-reduction step on `p = (u, v)`: retain `(u, x₂)` when
`f x₁ > f x₂` and `(x₁, v)` otherwise. -/
noncomputable def goldenSectionStepMax (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let x₁ := goldenSectionLeft p.1 p.2
  let x₂ := goldenSectionRight p.1 p.2
  if f x₁ > f x₂ then (p.1, x₂) else (x₁, p.2)

/-- Branch characterization of `PaperLib.Optimization.goldenSectionStepMax`. -/
theorem goldenSectionStepMax_eq (f : ℝ → ℝ) (p : ℝ × ℝ) :
    goldenSectionStepMax f p =
      if f (goldenSectionLeft p.1 p.2) > f (goldenSectionRight p.1 p.2) then
        (p.1, goldenSectionRight p.1 p.2)
      else
        (goldenSectionLeft p.1 p.2, p.2) := by
  rfl

/-- Exact reflection–negation duality relating `goldenSectionStepMax` to `goldenSectionStep` for
every function `f : ℝ → ℝ` and every bracket `p : ℝ × ℝ` (including ties). -/
theorem goldenSectionStepMax_eq_neg_swap_goldenSectionStep (f : ℝ → ℝ) (p : ℝ × ℝ) :
    goldenSectionStepMax f p =
      (-(goldenSectionStep (fun x ↦ -f (-x)) (-p.2, -p.1)).2,
        -(goldenSectionStep (fun x ↦ -f (-x)) (-p.2, -p.1)).1) := by
  unfold goldenSectionStepMax goldenSectionStep
  dsimp only
  rw [goldenSectionLeft_neg, goldenSectionRight_neg]
  simp only [neg_neg, neg_le_neg_iff]
  by_cases h : f (goldenSectionLeft p.1 p.2) > f (goldenSectionRight p.1 p.2)
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

/-- `k`-fold iteration of maximization golden section search starting from `[a, b]`. -/
noncomputable def goldenSectionIterMax (f : ℝ → ℝ) (k : ℕ) (a b : ℝ) : ℝ × ℝ :=
  (goldenSectionStepMax f)^[k] (a, b)

/-- Base case `k = 0` of maximization golden section iteration. -/
@[simp, grind =]
theorem goldenSectionIterMax_zero (f : ℝ → ℝ) (a b : ℝ) :
    goldenSectionIterMax f 0 a b = (a, b) := by
  rfl

/-- Recursive step `k + 1` of maximization golden section iteration. -/
@[simp, grind =]
theorem goldenSectionIterMax_succ (f : ℝ → ℝ) (k : ℕ) (a b : ℝ) :
    goldenSectionIterMax f (k + 1) a b =
      goldenSectionStepMax f (goldenSectionIterMax f k a b) :=
  Function.iterate_succ_apply' _ _ _

/-- Exact reflection–negation duality relating `goldenSectionIterMax` to `goldenSectionIter` across
all iterations `k : ℕ`. -/
theorem goldenSectionIterMax_eq_neg_swap_goldenSectionIter (f : ℝ → ℝ) (k : ℕ) (a b : ℝ) :
    goldenSectionIterMax f k a b =
      (-(goldenSectionIter (fun x ↦ -f (-x)) k (-b) (-a)).2,
        -(goldenSectionIter (fun x ↦ -f (-x)) k (-b) (-a)).1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [goldenSectionIterMax_succ, ih, goldenSectionStepMax_eq_neg_swap_goldenSectionStep]
    simp [goldenSectionIter_succ]

/-- Single-step width contraction for maximization golden section search. -/
theorem goldenSectionStepMax_width (f : ℝ → ℝ) (p : ℝ × ℝ) :
    (goldenSectionStepMax f p).2 - (goldenSectionStepMax f p).1 =
      (p.2 - p.1) / Real.goldenRatio := by
  rw [goldenSectionStepMax_eq_neg_swap_goldenSectionStep]
  have hw := goldenSectionStep_width (fun x ↦ -f (-x)) (-p.2, -p.1)
  rw [goldenTau_eq_inv, inv_mul_eq_div] at hw
  dsimp only at hw ⊢
  rw [show -p.1 - -p.2 = p.2 - p.1 by ring] at hw
  linarith

/-- Exact geometric width contraction for maximization golden section search. -/
theorem goldenSectionIterMax_width (f : ℝ → ℝ) (k : ℕ) (a b : ℝ) :
    (goldenSectionIterMax f k a b).2 - (goldenSectionIterMax f k a b).1 =
      (b - a) / Real.goldenRatio ^ k := by
  rw [goldenSectionIterMax_eq_neg_swap_goldenSectionIter]
  have hw := goldenSectionIter_width (fun x ↦ -f (-x)) k (-b) (-a)
  rw [inv_pow, inv_mul_eq_div] at hw
  dsimp only
  rw [show -a - -b = b - a by ring] at hw
  linarith

/-- Strict non-degeneracy preservation for one maximization golden section step. -/
theorem goldenSectionStepMax_lt {f : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 < p.2) :
    (goldenSectionStepMax f p).1 < (goldenSectionStepMax f p).2 := by
  rw [goldenSectionStepMax_eq_neg_swap_goldenSectionStep]
  exact neg_lt_neg (goldenSectionStep_lt (p := (-p.2, -p.1)) (neg_lt_neg hp))

/-- Left-endpoint monotonicity for one maximization golden section step. -/
theorem goldenSectionStepMax_fst_ge {f : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    p.1 ≤ (goldenSectionStepMax f p).1 := by
  rw [goldenSectionStepMax_eq_neg_swap_goldenSectionStep]
  simpa using neg_le_neg
    (goldenSectionStep_snd_le (f := fun x ↦ -f (-x)) (p := (-p.2, -p.1)) (neg_le_neg hp))

/-- Right-endpoint antitonicity for one maximization golden section step. -/
theorem goldenSectionStepMax_snd_le {f : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    (goldenSectionStepMax f p).2 ≤ p.2 := by
  rw [goldenSectionStepMax_eq_neg_swap_goldenSectionStep]
  simpa using neg_le_neg
    (goldenSectionStep_fst_ge (f := fun x ↦ -f (-x)) (p := (-p.2, -p.1)) (neg_le_neg hp))

/-- Strict non-degeneracy preservation across all iterations of maximization golden section search.
-/
theorem goldenSectionIterMax_lt (f : ℝ → ℝ) (k : ℕ) {a b : ℝ} (hab : a < b) :
    (goldenSectionIterMax f k a b).1 < (goldenSectionIterMax f k a b).2 := by
  rw [goldenSectionIterMax_eq_neg_swap_goldenSectionIter]
  exact neg_lt_neg (goldenSectionIter_lt (fun x ↦ -f (-x)) k (neg_lt_neg hab))

/-- The left endpoints of maximization golden section search are monotone nondecreasing. -/
theorem goldenSectionIterMax_fst_mono (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    Monotone fun k ↦ (goldenSectionIterMax f k a b).1 := fun _ _ hkl ↦ by
  simp only [goldenSectionIterMax_eq_neg_swap_goldenSectionIter]
  exact neg_le_neg (goldenSectionIter_snd_anti (fun x ↦ -f (-x)) (neg_le_neg hab) hkl)

/-- The right endpoints of maximization golden section search are antitone nonincreasing. -/
theorem goldenSectionIterMax_snd_anti (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    Antitone fun k ↦ (goldenSectionIterMax f k a b).2 := fun _ _ hkl ↦ by
  simp only [goldenSectionIterMax_eq_neg_swap_goldenSectionIter]
  exact neg_le_neg (goldenSectionIter_fst_mono (fun x ↦ -f (-x)) (neg_le_neg hab) hkl)

/-- Every iterate bracket of maximization golden section search lies inside `[a, b]`. -/
theorem goldenSectionIterMax_Icc_subset (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    Set.Icc (goldenSectionIterMax f k a b).1 (goldenSectionIterMax f k a b).2 ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc (goldenSectionIterMax_fst_mono f hab (Nat.zero_le k))
    (goldenSectionIterMax_snd_anti f hab (Nat.zero_le k))

/-- The maximization golden section bracket width converges geometrically to `0`. -/
theorem tendsto_goldenSectionIterMax_width (f : ℝ → ℝ) (a b : ℝ) :
    Tendsto (fun k ↦ (goldenSectionIterMax f k a b).2 - (goldenSectionIterMax f k a b).1)
      atTop (𝓝 0) := by
  have hrew : (fun k ↦ (goldenSectionIterMax f k a b).2 - (goldenSectionIterMax f k a b).1) =
      fun k ↦ (Real.goldenRatio⁻¹) ^ k * (b - a) := by
    ext k; rw [goldenSectionIterMax_width, inv_pow, inv_mul_eq_div]
  rw [hrew]
  exact tendsto_goldenRatio_inv_pow_mul (b - a)

/-- Finite termination of maximization golden section search under absolute width tolerance
`ε > 0`. -/
theorem exists_goldenSectionIterMax_width_lt (f : ℝ → ℝ) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N,
      (goldenSectionIterMax f k a b).2 - (goldenSectionIterMax f k a b).1 < ε :=
  Filter.eventually_atTop.mp
    ((tendsto_goldenSectionIterMax_width f a b).eventually (gt_mem_nhds hε))

/-- Finite termination of maximization golden section search under relative width tolerance
`(b_k - a_k) / b_k < ε` when `0 < a < b` and `0 < ε`. -/
theorem exists_goldenSectionIterMax_relWidth_lt (f : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N,
      ((goldenSectionIterMax f k a b).2 - (goldenSectionIterMax f k a b).1) /
        (goldenSectionIterMax f k a b).2 < ε := by
  obtain ⟨N, hN⟩ := exists_goldenSectionIterMax_width_lt f a b (mul_pos hε ha)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hle_right : a ≤ (goldenSectionIterMax f k a b).2 :=
    (goldenSectionIterMax_fst_mono f hab.le (Nat.zero_le k)).trans
      (goldenSectionIterMax_lt f k hab).le
  rw [div_lt_iff₀ (ha.trans_le hle_right)]
  exact (hN k hk).trans_le (mul_le_mul_of_nonneg_left hle_right hε.le)

/-- One maximization golden section step preserves strict unimodal maximization with mode `x₀`. -/
theorem isStrictUnimodalMaxOn_goldenSectionStepMax {f : ℝ → ℝ} {p : ℝ × ℝ} {x₀ : ℝ}
    (h : IsStrictUnimodalMaxOn f p.1 p.2 x₀) :
    IsStrictUnimodalMaxOn f (goldenSectionStepMax f p).1 (goldenSectionStepMax f p).2 x₀ := by
  rw [isStrictUnimodalMaxOn_iff_isStrictUnimodalMinOn_neg_comp_neg] at h ⊢
  rw [goldenSectionStepMax_eq_neg_swap_goldenSectionStep]
  simpa only [neg_neg] using isStrictUnimodalMinOn_goldenSectionStep h

/-- Strict unimodal maximization invariance across all `k` iterations of maximization golden
section search. -/
theorem isStrictUnimodalMaxOn_goldenSectionIterMax {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMaxOn f a b x₀) (k : ℕ) :
    IsStrictUnimodalMaxOn f (goldenSectionIterMax f k a b).1 (goldenSectionIterMax f k a b).2
      x₀ := by
  rw [isStrictUnimodalMaxOn_iff_isStrictUnimodalMinOn_neg_comp_neg] at h ⊢
  rw [goldenSectionIterMax_eq_neg_swap_goldenSectionIter]
  simpa only [neg_neg] using isStrictUnimodalMinOn_goldenSectionIter h k

/-- Bracket containment and nestedness for maximization golden section search. -/
theorem goldenSectionIterMax_mem_bracket {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMaxOn f a b x₀) (k : ℕ) :
    x₀ ∈ Set.Icc (goldenSectionIterMax f k a b).1 (goldenSectionIterMax f k a b).2 ∧
      Set.Icc (goldenSectionIterMax f k a b).1 (goldenSectionIterMax f k a b).2 ⊆ Set.Icc a b :=
  ⟨(isStrictUnimodalMaxOn_goldenSectionIterMax h k).mem_Icc,
    goldenSectionIterMax_Icc_subset f h.le k⟩

/-- Quantitative error bound for maximization golden section search: any `y ∈ [a_k, b_k]` satisfies
`|y - x₀| ≤ (b - a) / Real.goldenRatio ^ k`. -/
theorem abs_sub_le_of_mem_goldenSectionIterMax {f : ℝ → ℝ} {a b x₀ y : ℝ}
    (h : IsStrictUnimodalMaxOn f a b x₀) (k : ℕ)
    (hy : y ∈ Set.Icc (goldenSectionIterMax f k a b).1 (goldenSectionIterMax f k a b).2) :
    |y - x₀| ≤ (b - a) / Real.goldenRatio ^ k := by
  have hx₀ := (goldenSectionIterMax_mem_bracket h k).1
  rw [← goldenSectionIterMax_width f k a b, abs_le]
  constructor <;> linarith [hy.1, hy.2, hx₀.1, hx₀.2]

/-- Convergence of any sequence `x k ∈ [a_k, b_k]` inside the maximization golden section brackets
to the mode `x₀`. -/
theorem tendsto_of_mem_Icc_goldenSectionIterMax {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMaxOn f a b x₀) {x : ℕ → ℝ}
    (hx : ∀ k, x k ∈ Set.Icc (goldenSectionIterMax f k a b).1 (goldenSectionIterMax f k a b).2) :
    Tendsto x atTop (𝓝 x₀) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    (tendsto_goldenRatio_inv_pow_mul (b - a))
  simpa only [Function.comp_apply, inv_pow, inv_mul_eq_div] using
    abs_sub_le_of_mem_goldenSectionIterMax h k (hx k)

/-- Left endpoints of maximization golden section search converge to the mode `x₀`. -/
theorem tendsto_goldenSectionIterMax_fst {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMaxOn f a b x₀) :
    Tendsto (fun k ↦ (goldenSectionIterMax f k a b).1) atTop (𝓝 x₀) :=
  tendsto_of_mem_Icc_goldenSectionIterMax h fun k ↦
    ⟨le_rfl, (isStrictUnimodalMaxOn_goldenSectionIterMax h k).le⟩

/-- Right endpoints of maximization golden section search converge to the mode `x₀`. -/
theorem tendsto_goldenSectionIterMax_snd {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMaxOn f a b x₀) :
    Tendsto (fun k ↦ (goldenSectionIterMax f k a b).2) atTop (𝓝 x₀) :=
  tendsto_of_mem_Icc_goldenSectionIterMax h fun k ↦
    ⟨(isStrictUnimodalMaxOn_goldenSectionIterMax h k).le, le_rfl⟩

/-- Left golden interior probes of maximization golden section search converge to the mode `x₀`. -/
theorem tendsto_goldenSectionLeft_iterMax {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMaxOn f a b x₀) :
    Tendsto (fun k ↦ goldenSectionLeft (goldenSectionIterMax f k a b).1
      (goldenSectionIterMax f k a b).2) atTop (𝓝 x₀) :=
  tendsto_of_mem_Icc_goldenSectionIterMax h fun k ↦ by
    have hle : (goldenSectionIterMax f k a b).1 ≤ (goldenSectionIterMax f k a b).2 :=
      (isStrictUnimodalMaxOn_goldenSectionIterMax h k).le
    rw [Set.mem_Icc, goldenSectionLeft]
    exact ⟨by linarith [mul_nonneg one_sub_goldenTau_pos.le (sub_nonneg.mpr hle)],
      by linarith [mul_nonneg goldenTau_pos.le (sub_nonneg.mpr hle)]⟩

/-- Right golden interior probes of maximization golden section search converge to the mode `x₀`.
-/
theorem tendsto_goldenSectionRight_iterMax {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMaxOn f a b x₀) :
    Tendsto (fun k ↦ goldenSectionRight (goldenSectionIterMax f k a b).1
      (goldenSectionIterMax f k a b).2) atTop (𝓝 x₀) :=
  tendsto_of_mem_Icc_goldenSectionIterMax h fun k ↦ by
    have hle : (goldenSectionIterMax f k a b).1 ≤ (goldenSectionIterMax f k a b).2 :=
      (isStrictUnimodalMaxOn_goldenSectionIterMax h k).le
    rw [Set.mem_Icc, goldenSectionRight]
    exact ⟨by linarith [mul_nonneg goldenTau_pos.le (sub_nonneg.mpr hle)],
      by linarith [mul_nonneg one_sub_goldenTau_pos.le (sub_nonneg.mpr hle)]⟩

/-- Sharpness counterexample: without unimodality, there exist a function `f` and a non-degenerate
interval `[a, b]` whose global maximizer is discarded by one maximization golden section step. -/
theorem exists_not_mem_goldenSectionStepMax_globalMax :
    ∃ (f : ℝ → ℝ) (a b x₀ : ℝ),
      a < b ∧ IsMaxOn f (Set.Icc a b) x₀ ∧ x₀ ∈ Set.Icc a b ∧
      x₀ ∉ Set.Icc (goldenSectionStepMax f (a, b)).1 (goldenSectionStepMax f (a, b)).2 := by
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 10 else if x = goldenSectionRight 0 1 then 1 else 0
  refine ⟨f, 0, 1, 0, zero_lt_one, ?_, ⟨le_rfl, zero_le_one⟩, ?_⟩
  · intro y _
    change f y ≤ f 0
    have h0 : f 0 = 10 := by simp [f]
    rw [h0]; dsimp only [f]; split_ifs <;> norm_num
  · have hL_ne0 : goldenSectionLeft 0 1 ≠ 0 := (lt_goldenSectionLeft zero_lt_one).ne'
    have hR_ne0 : goldenSectionRight 0 1 ≠ 0 :=
      ((lt_goldenSectionLeft zero_lt_one).trans
        (goldenSectionLeft_lt_goldenSectionRight zero_lt_one)).ne'
    have hLR : goldenSectionLeft 0 1 ≠ goldenSectionRight 0 1 :=
      (goldenSectionLeft_lt_goldenSectionRight zero_lt_one).ne
    have hstep : goldenSectionStepMax f (0, 1) = (goldenSectionLeft 0 1, 1) := by
      unfold goldenSectionStepMax
      dsimp only
      rw [ite_eq_right]
      intro hgt
      simp [f, hL_ne0, hR_ne0, hLR] at hgt
      linarith
    rw [hstep]
    simp only [Set.mem_Icc, not_and_or, not_le]
    exact Or.inl (lt_goldenSectionLeft zero_lt_one)

end GoldenSection

section FibonacciSearch

/-- One Fibonacci bracket-reduction step at index `m : ℕ` on `p = (u, v)`, evaluating `f` at
`x₁ = u + (F_m / F_{m + 2}) * (v - u)` and `x₂ = u + (F_{m + 1} / F_{m + 2}) * (v - u)`. -/
noncomputable def fibSearchStep (f : ℝ → ℝ) (m : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let x₁ := p.1 + (Nat.fib m : ℝ) / Nat.fib (m + 2) * (p.2 - p.1)
  let x₂ := p.1 + (Nat.fib (m + 1) : ℝ) / Nat.fib (m + 2) * (p.2 - p.1)
  if f x₁ ≤ f x₂ then (p.1, x₂) else (x₁, p.2)

/-- Definitional unfolding of `PaperLib.Optimization.fibSearchStep`. -/
theorem fibSearchStep_def (f : ℝ → ℝ) (m : ℕ) (p : ℝ × ℝ) :
    fibSearchStep f m p =
      let x₁ := p.1 + (Nat.fib m : ℝ) / Nat.fib (m + 2) * (p.2 - p.1)
      let x₂ := p.1 + (Nat.fib (m + 1) : ℝ) / Nat.fib (m + 2) * (p.2 - p.1)
      if f x₁ ≤ f x₂ then (p.1, x₂) else (x₁, p.2) := by
  rfl

/-- Single-step width law `(fibSearchStep f m p).2 - (fibSearchStep f m p).1 =
(F_{m + 1} / F_{m + 2}) * (p.2 - p.1)`. -/
theorem fibSearchStep_width (f : ℝ → ℝ) (m : ℕ) (p : ℝ × ℝ) :
    (fibSearchStep f m p).2 - (fibSearchStep f m p).1 =
      (Nat.fib (m + 1) : ℝ) / Nat.fib (m + 2) * (p.2 - p.1) := by
  rw [fibSearchStep_def]
  dsimp only
  have hfib_pos : (0 : ℝ) < Nat.fib (m + 2) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos _))
  have hrec : (Nat.fib (m + 2) : ℝ) = Nat.fib m + Nat.fib (m + 1) := by
    exact_mod_cast Nat.fib_add_two (n := m)
  split_ifs
  · ring
  · field_simp [hfib_pos.ne']
    rw [hrec]
    ring

/-- Whenever `2 ≤ m`, one Fibonacci search step preserves strict unimodality with the same
minimizer `x₀`. -/
theorem isStrictUnimodalMinOn_fibSearchStep {f : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m) {p : ℝ × ℝ}
    {x₀ : ℝ} (h : IsStrictUnimodalMinOn f p.1 p.2 x₀) :
    IsStrictUnimodalMinOn f (fibSearchStep f m p).1 (fibSearchStep f m p).2 x₀ := by
  rcases eq_or_lt_of_le h.le with hp_eq | hp_lt
  · have hx₀p : x₀ = p.1 := le_antisymm (hp_eq ▸ h.le_right) h.le_left
    rw [fibSearchStep_def]; dsimp only
    split_ifs <;> simp [← hp_eq, hx₀p, isStrictUnimodalMinOn_self]
  · rw [fibSearchStep_def]; dsimp only
    set r₁ : ℝ := (Nat.fib m : ℝ) / Nat.fib (m + 2)
    set r₂ : ℝ := (Nat.fib (m + 1) : ℝ) / Nat.fib (m + 2)
    have hfib2_pos : (0 : ℝ) < Nat.fib (m + 2) :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos _))
    have hfib_m_pos : (0 : ℝ) < Nat.fib m :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (lt_of_lt_of_le two_pos hm))
    have hr₁_nonneg : 0 ≤ r₁ := div_nonneg hfib_m_pos.le hfib2_pos.le
    have hr₁₂ : r₁ < r₂ := div_lt_div_of_pos_right
      (Nat.cast_lt.mpr (Nat.fib_lt_fib_succ hm)) hfib2_pos
    have hr₂_le : r₂ ≤ 1 := (div_le_one hfib2_pos).mpr
      (Nat.cast_le.mpr (Nat.fib_le_fib_succ))
    have hax₁ : p.1 ≤ p.1 + r₁ * (p.2 - p.1) := by nlinarith
    have hx₁₂ : p.1 + r₁ * (p.2 - p.1) < p.1 + r₂ * (p.2 - p.1) := by nlinarith
    have hx₂b : p.1 + r₂ * (p.2 - p.1) ≤ p.2 := by nlinarith
    by_cases hcmp : f (p.1 + r₁ * (p.2 - p.1)) ≤ f (p.1 + r₂ * (p.2 - p.1))
    · simp only [hcmp, ↓reduceIte]; exact isStrictUnimodalMinOn_left_of_le h hax₁ hx₁₂ hx₂b hcmp
    · simp only [hcmp, ↓reduceIte]
      exact isStrictUnimodalMinOn_right_of_le h hax₁ hx₁₂ hx₂b (le_of_not_ge hcmp)

/-- Scheduled Fibonacci search iteration with budget `N : ℕ` after `k : ℕ` steps starting from
`[a, b]`, using index `m = N - 2 - j` at step `j`. -/
noncomputable def fibSearchIter (f : ℝ → ℝ) (N : ℕ) : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, a, b => (a, b)
  | k + 1, a, b => fibSearchStep f (N - 2 - k) (fibSearchIter f N k a b)

/-- Base case `k = 0` of the Fibonacci search schedule. -/
@[simp, grind =]
theorem fibSearchIter_zero (f : ℝ → ℝ) (N : ℕ) (a b : ℝ) :
    fibSearchIter f N 0 a b = (a, b) := by
  rfl

/-- Recursive step `k + 1` of the Fibonacci search schedule. -/
@[simp, grind =]
theorem fibSearchIter_succ (f : ℝ → ℝ) (N k : ℕ) (a b : ℝ) :
    fibSearchIter f N (k + 1) a b = fibSearchStep f (N - 2 - k) (fibSearchIter f N k a b) := by
  rfl

/-- Exact Fibonacci width formula `(b_k - a_k) = (F_{N - k} / F_N) * (b - a)` for `2 ≤ N` and
`k ≤ N - 2`. -/
theorem fibSearchIter_width (f : ℝ → ℝ) {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N - 2) (a b : ℝ) :
    (fibSearchIter f N k a b).2 - (fibSearchIter f N k a b).1 =
      (Nat.fib (N - k) : ℝ) / Nat.fib N * (b - a) := by
  induction k with
  | zero =>
    have hfibN : (Nat.fib N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (lt_of_lt_of_le two_pos hN)).ne'
    simp [div_self hfibN]
  | succ k ih =>
    have hk_le : k ≤ N - 2 := Nat.le_of_succ_le hk
    rw [fibSearchIter_succ, fibSearchStep_width, ih hk_le]
    have hm1 : N - 2 - k + 1 = N - (k + 1) := by omega
    have hm2 : N - 2 - k + 2 = N - k := by omega
    rw [hm1, hm2]
    have hfib_nk : (Nat.fib (N - k) : ℝ) ≠ 0 := by
      have hpos : 0 < N - k := by omega
      exact Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr hpos).ne'
    field_simp [hfib_nk]

/-- Bracket preservation and strict unimodality invariance for the Fibonacci schedule across all
steps `k ≤ N - 3` (`3 ≤ N`). -/
theorem isStrictUnimodalMinOn_fibSearchIter {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) {N k : ℕ} (hN : 3 ≤ N) (hk : k ≤ N - 3) :
    IsStrictUnimodalMinOn f (fibSearchIter f N k a b).1 (fibSearchIter f N k a b).2 x₀ := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hk_le : k ≤ N - 3 := Nat.le_of_succ_le hk
    have hm : 2 ≤ N - 2 - k := by omega
    rw [fibSearchIter_succ]
    exact isStrictUnimodalMinOn_fibSearchStep hm (ih hk_le)

private lemma fibSearchStep_subset_Icc {f : ℝ → ℝ} {m : ℕ} {p : ℝ × ℝ}
    (hp : p.1 ≤ p.2) :
    Set.Icc (fibSearchStep f m p).1 (fibSearchStep f m p).2 ⊆ Set.Icc p.1 p.2 := by
  rw [fibSearchStep_def]; dsimp only
  have hfib2_pos : (0 : ℝ) < Nat.fib (m + 2) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos _))
  have hr₁_nonneg : 0 ≤ (Nat.fib m : ℝ) / Nat.fib (m + 2) :=
    div_nonneg (Nat.cast_nonneg _) hfib2_pos.le
  have hr₂_le : (Nat.fib (m + 1) : ℝ) / Nat.fib (m + 2) ≤ 1 :=
    (div_le_one hfib2_pos).mpr (Nat.cast_le.mpr Nat.fib_le_fib_succ)
  split_ifs <;> refine Set.Icc_subset_Icc ?_ ?_
  · exact le_rfl
  · linarith [mul_nonneg (sub_nonneg.mpr hr₂_le) (sub_nonneg.mpr hp)]
  · linarith [mul_nonneg hr₁_nonneg (sub_nonneg.mpr hp)]
  · exact le_rfl

/-- For `3 ≤ N` and `k ≤ N - 3`, the Fibonacci bracket contains `x₀` and stays inside `[a, b]`.
-/
theorem fibSearchIter_mem_bracket {f : ℝ → ℝ} {a b x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) {N k : ℕ} (hN : 3 ≤ N) (hk : k ≤ N - 3) :
    x₀ ∈ Set.Icc (fibSearchIter f N k a b).1 (fibSearchIter f N k a b).2 ∧
      Set.Icc (fibSearchIter f N k a b).1 (fibSearchIter f N k a b).2 ⊆ Set.Icc a b := by
  refine ⟨(isStrictUnimodalMinOn_fibSearchIter h hN hk).mem_Icc, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ N - 3 := Nat.le_of_succ_le hk
    have hsub := ih hk_le
    have hk_uni := isStrictUnimodalMinOn_fibSearchIter h hN hk_le
    rw [fibSearchIter_succ]
    exact (fibSearchStep_subset_Icc hk_uni.le).trans hsub

/-- Final `ε`-perturbed midpoint step for Fibonacci search, evaluating at `midpoint - ε` and
`midpoint + ε` to break the `F₁ = F₂ = 1` tie. -/
noncomputable def fibSearchFinalStep (f : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let mid := midpoint ℝ p.1 p.2
  if f (mid - ε) ≤ f (mid + ε) then (p.1, mid + ε) else (mid - ε, p.2)

/-- Definitional unfolding of `PaperLib.Optimization.fibSearchFinalStep`. -/
theorem fibSearchFinalStep_def (f : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    fibSearchFinalStep f ε p =
      let mid := midpoint ℝ p.1 p.2
      if f (mid - ε) ≤ f (mid + ε) then (p.1, mid + ε) else (mid - ε, p.2) := by
  rfl

/-- Width of the `ε`-perturbed final midpoint step: `(p.2 - p.1) / 2 + ε`. -/
theorem fibSearchFinalStep_width (f : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    (fibSearchFinalStep f ε p).2 - (fibSearchFinalStep f ε p).1 = (p.2 - p.1) / 2 + ε := by
  rw [fibSearchFinalStep_def]
  dsimp only
  have hmid : midpoint ℝ p.1 p.2 = (p.1 + p.2) / 2 := by
    linarith [midpoint_add_self ℝ p.1 p.2]
  rw [hmid]
  split_ifs <;> ring

/-- When `0 < ε < (p.2 - p.1) / 2`, the final midpoint step preserves strict unimodality with
minimizer `x₀` inside `[p.1, p.2]`. -/
theorem isStrictUnimodalMinOn_fibSearchFinalStep {f : ℝ → ℝ} {ε : ℝ} {p : ℝ × ℝ} {x₀ : ℝ}
    (h : IsStrictUnimodalMinOn f p.1 p.2 x₀) (hε_pos : 0 < ε) (hε_lt : ε < (p.2 - p.1) / 2) :
    IsStrictUnimodalMinOn f (fibSearchFinalStep f ε p).1 (fibSearchFinalStep f ε p).2 x₀ := by
  rw [fibSearchFinalStep_def]
  dsimp only
  have hmid : midpoint ℝ p.1 p.2 = (p.1 + p.2) / 2 := by
    linarith [midpoint_add_self ℝ p.1 p.2]
  set mid := midpoint ℝ p.1 p.2
  have hax₁ : p.1 ≤ mid - ε := by linarith
  have hx₁₂ : mid - ε < mid + ε := by linarith
  have hx₂b : mid + ε ≤ p.2 := by linarith
  by_cases hcmp : f (mid - ε) ≤ f (mid + ε)
  · simp only [hcmp, ↓reduceIte]
    exact isStrictUnimodalMinOn_left_of_le h hax₁ hx₁₂ hx₂b hcmp
  · simp only [hcmp, ↓reduceIte]
    exact isStrictUnimodalMinOn_right_of_le h hax₁ hx₁₂ hx₂b (le_of_not_ge hcmp)

/-- Combining `N - 3` unperturbed Fibonacci steps (`3 ≤ N`) with one `ε`-perturbed midpoint step
(`0 < ε < (b - a) / F_N`) preserves strict unimodality with minimizer `x₀` and achieves final
width `(b - a) / Nat.fib N + ε`. -/
theorem fibSearchFinalStep_after_iter {f : ℝ → ℝ} {a b x₀ ε : ℝ}
    (h : IsStrictUnimodalMinOn f a b x₀) {N : ℕ} (hN : 3 ≤ N) (hε_pos : 0 < ε)
    (hε_lt : ε < (b - a) / Nat.fib N) :
    let q := fibSearchFinalStep f ε (fibSearchIter f N (N - 3) a b)
    IsStrictUnimodalMinOn f q.1 q.2 x₀ ∧ q.2 - q.1 = (b - a) / Nat.fib N + ε := by
  have hk_uni := isStrictUnimodalMinOn_fibSearchIter h hN (le_rfl (a := N - 3))
  have hk_width := fibSearchIter_width f (k := N - 3) (Nat.le_trans (by decide) hN)
    (Nat.sub_le_sub_left (by decide) N) a b
  have hN_sub : N - (N - 3) = 3 := by omega
  rw [hN_sub, show Nat.fib 3 = 2 by decide] at hk_width
  have hwidth_div : ((fibSearchIter f N (N - 3) a b).2 -
      (fibSearchIter f N (N - 3) a b).1) / 2 = (b - a) / Nat.fib N := by
    rw [hk_width]
    ring
  have hfin_uni : IsStrictUnimodalMinOn f
      (fibSearchFinalStep f ε (fibSearchIter f N (N - 3) a b)).1
      (fibSearchFinalStep f ε (fibSearchIter f N (N - 3) a b)).2 x₀ :=
    isStrictUnimodalMinOn_fibSearchFinalStep hk_uni hε_pos (hwidth_div ▸ hε_lt)
  have hfin_width := fibSearchFinalStep_width f ε (fibSearchIter f N (N - 3) a b)
  rw [hwidth_div] at hfin_width
  exact ⟨hfin_uni, hfin_width⟩

end FibonacciSearch

section SearchWitnesses

private lemma two_lt_sqrt_five : (2 : ℝ) < √5 := by
  have hsq : (2 : ℝ) ^ 2 < (√5) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma three_mul_sqrt_five_lt_seven : 3 * √5 < 7 := by
  have hsq : (3 * √5) ^ 2 < 7 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma goldenTau_gt_third : 1 / 3 < goldenTau := by
  rw [goldenTau_def, Real.goldenRatio]
  linarith [two_lt_sqrt_five]

private lemma one_sub_goldenTau_gt_third : 1 / 3 < 1 - goldenTau := by
  rw [goldenTau_def, Real.goldenRatio]
  linarith [three_mul_sqrt_five_lt_seven]

/-- Golden section witness on `fun x ↦ (x - 1 / 3) ^ 2` over `[0, 1]`: step 1 evaluates
`x₁ = 1 - τ > 1 / 3` and `x₂ = τ`, returning `(0, τ)`. -/
theorem goldenSectionIter_quad_one :
    goldenSectionIter (fun x : ℝ ↦ (x - 1 / 3) ^ 2) 1 0 1 = (0, goldenTau) := by
  rw [goldenSectionIter_succ, goldenSectionIter_zero, goldenSectionStep_def]
  dsimp only
  simp only [sub_zero, mul_one, zero_add]
  have hcmp : ((1 - goldenTau) - 1 / 3) ^ 2 ≤ (goldenTau - 1 / 3) ^ 2 := by
    have h1 : 0 ≤ (1 - goldenTau) - 1 / 3 := sub_nonneg.mpr one_sub_goldenTau_gt_third.le
    have h2 : (1 - goldenTau) - 1 / 3 ≤ goldenTau - 1 / 3 := by
      linarith [one_sub_goldenTau_lt_goldenTau]
    nlinarith
  simp only [hcmp, ↓reduceIte]

/-- Golden section witness on `fun x ↦ (x - 1 / 3) ^ 2` over `[0, 1]`: step 2 returns
`(2 * goldenTau - 1, goldenTau)` containing `1 / 3`. -/
theorem goldenSectionIter_quad_two :
    goldenSectionIter (fun x : ℝ ↦ (x - 1 / 3) ^ 2) 2 0 1 = (2 * goldenTau - 1, goldenTau) := by
  change goldenSectionIter (fun x : ℝ ↦ (x - 1 / 3) ^ 2) (1 + 1) 0 1 =
    (2 * goldenTau - 1, goldenTau)
  rw [goldenSectionIter_succ, goldenSectionIter_quad_one, goldenSectionStep_def]
  dsimp only
  have hx₁ : goldenTau - goldenTau * (goldenTau - 0) = 2 * goldenTau - 1 := by
    have hsq := one_sub_goldenTau_eq_sq
    linarith [show goldenTau * (goldenTau - 0) = goldenTau ^ 2 by ring]
  have hx₂ : 0 + goldenTau * (goldenTau - 0) = 1 - goldenTau := by
    have hsq := one_sub_goldenTau_eq_sq
    linarith [show goldenTau * (goldenTau - 0) = goldenTau ^ 2 by ring]
  rw [hx₁, hx₂]
  have hlt : (1 - goldenTau - 1 / 3) ^ 2 < (2 * goldenTau - 1 - 1 / 3) ^ 2 := by
    have hpos1 : 0 < 1 - goldenTau - 1 / 3 := sub_pos.mpr one_sub_goldenTau_gt_third
    have hpos2 : 0 < 1 / 3 - (2 * goldenTau - 1) := by
      rw [goldenTau_def, Real.goldenRatio]
      linarith [three_mul_sqrt_five_lt_seven]
    have hgap : (1 - goldenTau - 1 / 3) < (1 / 3 - (2 * goldenTau - 1)) := by
      rw [goldenTau_def, Real.goldenRatio]
      linarith [three_mul_sqrt_five_lt_seven]
    nlinarith
  simp only [not_le_of_gt hlt, ↓reduceIte]

/-- All golden section iterates on `fun x ↦ (x - 1 / 3) ^ 2` over `[0, 1]` bracket `1 / 3` and
their midpoints converge to `1 / 3`. -/
theorem tendsto_midpoint_goldenSectionIter_quad :
    (∀ k : ℕ, (1 / 3 : ℝ) ∈ Set.Icc
      (goldenSectionIter (fun x : ℝ ↦ (x - 1 / 3) ^ 2) k 0 1).1
      (goldenSectionIter (fun x : ℝ ↦ (x - 1 / 3) ^ 2) k 0 1).2) ∧
      Tendsto (fun k ↦ midpoint ℝ
        (goldenSectionIter (fun x : ℝ ↦ (x - 1 / 3) ^ 2) k 0 1).1
        (goldenSectionIter (fun x : ℝ ↦ (x - 1 / 3) ^ 2) k 0 1).2) atTop (𝓝 (1 / 3)) := by
  have hunim : IsStrictUnimodalMinOn (fun x : ℝ ↦ (x - 1 / 3) ^ 2) 0 1 (1 / 3) :=
    isStrictUnimodalMinOn_sub_sq ⟨by norm_num, by norm_num⟩
  exact ⟨fun k ↦ (goldenSectionIter_mem_bracket hunim k).1,
    tendsto_midpoint_goldenSectionIter hunim⟩

/-- Fibonacci search witness (`N = 5`, `k = 1`) on `fun x ↦ (x - 1 / 3) ^ 2` over `[0, 1]`:
step 1 evaluates `2 / 5` and `3 / 5`, returning `(0, 3 / 5)`. -/
theorem fibSearchIter_quad_five_one :
    fibSearchIter (fun x : ℝ ↦ (x - 1 / 3) ^ 2) 5 1 0 1 = (0, 3 / 5) := by
  rw [fibSearchIter_succ, fibSearchIter_zero, fibSearchStep_def]
  dsimp only
  rw [show Nat.fib (5 - 2 - 0) = 2 by decide, show Nat.fib (5 - 2 - 0 + 1) = 3 by decide,
    show Nat.fib (5 - 2 - 0 + 2) = 5 by decide]
  norm_num

/-- Fibonacci search witness (`N = 5`, `k = 2`) on `fun x ↦ (x - 1 / 3) ^ 2` over `[0, 1]`:
step 2 evaluates `1 / 5` and `2 / 5`, returning `(1 / 5, 3 / 5)` containing `1 / 3`. -/
theorem fibSearchIter_quad_five_two :
    fibSearchIter (fun x : ℝ ↦ (x - 1 / 3) ^ 2) 5 2 0 1 = (1 / 5, 3 / 5) := by
  change fibSearchIter (fun x : ℝ ↦ (x - 1 / 3) ^ 2) 5 (1 + 1) 0 1 = (1 / 5, 3 / 5)
  rw [fibSearchIter_succ, fibSearchIter_quad_five_one, fibSearchStep_def]
  dsimp only
  rw [show Nat.fib (5 - 2 - 1) = 1 by decide, show Nat.fib (5 - 2 - 1 + 1) = 2 by decide,
    show Nat.fib (5 - 2 - 1 + 2) = 3 by decide]
  norm_num

/-- Applying the final `ε = 1 / 20` midpoint step after `fibSearchIter ... 5 2 0 1` returns
`(1 / 5, 9 / 20)` containing `1 / 3` with width `1 / 4`. -/
theorem fibSearchFinalStep_quad_five :
    let q := fibSearchFinalStep (fun x : ℝ ↦ (x - 1 / 3) ^ 2) (1 / 20)
      (fibSearchIter (fun x : ℝ ↦ (x - 1 / 3) ^ 2) 5 2 0 1)
    q = (1 / 5, 9 / 20) ∧ (1 / 3 : ℝ) ∈ Set.Icc q.1 q.2 := by
  rw [fibSearchIter_quad_five_two, fibSearchFinalStep_def]
  dsimp only
  have hmid : midpoint ℝ (1 / 5 : ℝ) (3 / 5) = 2 / 5 := by
    linarith [midpoint_add_self ℝ (1 / 5 : ℝ) (3 / 5)]
  rw [hmid]
  norm_num

/-- Sharpness of `2 ≤ m` in Fibonacci search: when `m = 1`, `F₁ = F₂ = 1` forces `x₁ = x₂`, so
`fibSearchStep (fun x ↦ (x - 9 / 10) ^ 2) 1 (1 / 3, 1)` returns `(1 / 3, 2 / 3)` and loses the
unique minimizer `9 / 10`. -/
private theorem not_mem_fibSearchStep_one_witness :
    IsStrictUnimodalMinOn (fun x : ℝ ↦ (x - 9 / 10) ^ 2) (1 / 3) 1 (9 / 10) ∧
      (9 / 10 : ℝ) ∉ Set.Icc
        (fibSearchStep (fun x : ℝ ↦ (x - 9 / 10) ^ 2) 1 (1 / 3, 1)).1
        (fibSearchStep (fun x : ℝ ↦ (x - 9 / 10) ^ 2) 1 (1 / 3, 1)).2 := by
  refine ⟨isStrictUnimodalMinOn_sub_sq ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [fibSearchStep_def]
  dsimp only
  rw [show Nat.fib 1 = 1 by decide, show Nat.fib (1 + 1) = 1 by decide,
    show Nat.fib (1 + 2) = 2 by decide]
  norm_num

end SearchWitnesses

end PaperLib.Optimization
