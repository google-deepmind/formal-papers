module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.MeasureTheory.Integral.Circle.Integral
import TauCeti.Order.Interval.Finite

/-!
# Weak Riemann and Contour Integrals in Quasi-Complete Locally Convex Spaces

For a continuous function `g : ℝ → E` on a closed interval `[[a, b]]` taking values in a
quasi-complete Hausdorff locally convex complex topological vector space `E`, dyadic Riemann sums
form a Cauchy sequence inside the compact closed absolutely convex hull of `g '' [[a, b]]` scaled
by `|b - a|`. Its limit is the unique weak integral `lcsIntervalIntegral g a b : E` characterized by
`ℓ (lcsIntervalIntegral g a b) = ∫ t in a..b, ℓ (g t)` for every `ℓ : StrongDual ℂ E`.

For a piecewise-`C¹` curve `γ : ℝ → ℂ` on `[[a, b]]` and a function `f : ℂ → E` continuous on
`γ '' [[a, b]]`, gluing across the finitely many breakpoints of `γ` yields the vector-valued
contour integral `lcsContourIntegral f γ a b : E`, together with its circle specialization
`lcsCircleIntegral f c R : E`.

## Main definitions

* `LocallyConvex.lcsIntervalIntegral`: weak Riemann integral of `g : ℝ → E` over `a..b`.
* `LocallyConvex.lcsContourIntegral`: contour integral of `f : ℂ → E` along a piecewise-`C¹`
  curve `γ` on `a..b`.
* `LocallyConvex.lcsCircleIntegral`: contour integral of `f : ℂ → E` along `circleMap c R` on
  `0..2π`.

## Main results

* `LocallyConvex.separatingDual_complex`: every Hausdorff locally convex complex vector space has a
  separating continuous complex dual.
* `LocallyConvex.quasiCompleteSpace_real_of_complex`: quasi-completeness over `ℂ` implies
  quasi-completeness over `ℝ`.
* `LocallyConvex.exists_weak_intervalIntegral`, `LocallyConvex.map_lcsIntervalIntegral`:
  existence, uniqueness, and weak characterization of `lcsIntervalIntegral`.
* `LocallyConvex.seminorm_lcsIntervalIntegral_le`: seminorm bound for `lcsIntervalIntegral`.
* `LocallyConvex.exists_weak_contourIntegral`, `LocallyConvex.map_lcsContourIntegral`:
  existence, uniqueness, and weak characterization of `lcsContourIntegral`.
* `LocallyConvex.lcsContourIntegral_add`, `LocallyConvex.lcsContourIntegral_const_smul`,
  `LocallyConvex.map_lcsContourIntegral_clm`: linearity and commutation with continuous `ℂ`-linear
  operators.
* `LocallyConvex.lcsIntervalIntegral_eq_intervalIntegral`,
  `LocallyConvex.lcsCircleIntegral_eq_circleIntegral`: agreement with Bochner interval and circle
  integrals on complex Banach spaces.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexOrder Interval Pointwise Real Uniformity

namespace LocallyConvex

/-! ### Duality, real quasi-completeness, and seminorm topology helpers -/

section BasicProperties

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]

/-- Every Hausdorff locally convex complex vector space has a separating continuous complex dual. -/
theorem separatingDual_complex [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E] :
    SeparatingDual ℂ E :=
  TauCeti.instSeparatingDualOfLocallyConvexSpace

/-- Every locally convex complex vector space is polynormable over `ℂ`. -/
theorem polynormableSpace_complex [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] :
    PolynormableSpace ℂ E := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have : LocallyConvexSpace ℂ E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  infer_instance

/-- In a complex topological vector space, quasi-completeness over `ℂ` implies quasi-completeness
over `ℝ` because every real von Neumann bounded set is complex von Neumann bounded. -/
theorem quasiCompleteSpace_real_of_complex [UniformSpace E] [ContinuousSMul ℂ E]
    [QuasiCompleteSpace ℂ E] :
    QuasiCompleteSpace ℝ E :=
  ⟨fun _ hs hcl ↦ QuasiCompleteSpace.quasiComplete (hs.extend_scalars ℂ) hcl⟩

/-- Two vectors in a Hausdorff locally convex complex vector space coincide if and only if they
agree under all continuous complex linear functionals. -/
theorem eq_iff_forall_strongDual [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E] {x y : E} :
    x = y ↔ ∀ ℓ : StrongDual ℂ E, ℓ x = ℓ y :=
  SeparatingDual.eq_iff_forall_dual_eq

end BasicProperties

/-! ### Weak interval integral via dyadic Riemann sums -/

section IntervalIntegral

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E]

/-- The `n`-th left-endpoint dyadic Riemann sum of `g : ℝ → E` on `[a, b]`. -/
private def dyadicRiemannSum (g : ℝ → E) (a b : ℝ) (n : ℕ) : E :=
  (((b - a) / (2 : ℝ) ^ n) : ℝ) •
    ∑ j ∈ Finset.range (2 ^ n), g (a + ((j : ℝ) / (2 : ℝ) ^ n) * (b - a))

omit [Module ℂ E] [IsScalarTower ℝ ℂ E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E] in
/-- A dyadic Riemann sum of `g` on `[a, b]` lies in `(b - a) • closedAbsConvexHull ℝ (g '' Icc a b)`
whenever `a ≤ b`. -/
private lemma dyadicRiemannSum_mem_smul_closedAbsConvexHull
    {g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    dyadicRiemannSum g a b n ∈ (b - a) • closedAbsConvexHull ℝ (g '' Icc a b) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcard : ((Finset.range (2 ^ n)).card : ℝ) = (2 : ℝ) ^ n := by simp
  have hconv : Convex ℝ (closedAbsConvexHull ℝ (g '' Icc a b)) :=
    (absConvex_convexClosedHull (𝕜 := ℝ) (s := g '' Icc a b)).2
  have hmem :
      ((2 : ℝ) ^ n)⁻¹ •
        ∑ j ∈ Finset.range (2 ^ n), g (a + ((j : ℝ) / (2 : ℝ) ^ n) * (b - a)) ∈
        closedAbsConvexHull ℝ (g '' Icc a b) := by
    rw [Finset.smul_sum]
    refine hconv.sum_mem (fun _ _ ↦ inv_nonneg.2 h2pos.le) ?_ ?_
    · rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ h2pos.ne']
    · intro j hj
      rw [Finset.mem_range] at hj
      have hj0 : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n := by positivity
      have hj1 : (j : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
        rw [div_le_one h2pos]
        exact_mod_cast hj.le
      refine subset_closedAbsConvexHull (𝕜 := ℝ) ⟨_, ⟨?_, ?_⟩, rfl⟩
      · linarith [mul_nonneg hj0 (sub_nonneg.2 hab)]
      · nlinarith [sub_nonneg.2 hab]
  refine ⟨_, hmem, ?_⟩
  dsimp only
  rw [dyadicRiemannSum, smul_smul, div_eq_mul_inv]

omit [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T2Space E] in
/-- Applying a continuous `ℂ`-linear functional commutes with dyadic Riemann sums. -/
private lemma map_dyadicRiemannSum (ℓ : StrongDual ℂ E) (g : ℝ → E) (a b : ℝ) (n : ℕ) :
    ℓ (dyadicRiemannSum g a b n) = dyadicRiemannSum (fun t ↦ ℓ (g t)) a b n := by
  simp only [dyadicRiemannSum]
  rw [← algebraMap_smul ℂ (((b - a) / (2 : ℝ) ^ n) : ℝ), map_smul, map_sum, algebraMap_smul]

/-- For a scalar continuous function `φ : ℝ → ℂ` on `[a, b]`, its dyadic Riemann sums converge to
the Bochner interval integral `∫ t in a..b, φ t`. -/
private lemma tendsto_dyadicRiemannSum_complex {φ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) :
    Tendsto (dyadicRiemannSum φ a b) atTop (𝓝 (∫ t in a..b, φ t)) := by
  have huc : UniformContinuousOn φ (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, fun n _ ↦ ?_⟩
    simp [dyadicRiemannSum, hε]
  have hba : 0 < b - a := sub_pos.2 hlt
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_bound⟩ := huc ((ε / 2) / (b - a)) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (b - a) / (2 : ℝ) ^ N < δ := by
    have hlim : Tendsto (fun n : ℕ ↦ (b - a) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := b - a)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1))
    exact ((tendsto_order.1 hlim).2 δ hδ).exists
  refine ⟨N, fun n hn ↦ ?_⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hstep_lt : (b - a) / (2 : ℝ) ^ n < δ := by
    refine lt_of_le_of_lt ?_ hN
    gcongr
    norm_num
  let x : ℕ → ℝ := fun j ↦ a + ((j : ℝ) / (2 : ℝ) ^ n) * (b - a)
  have hx_mem : ∀ j ≤ 2 ^ n, x j ∈ Icc a b := fun j hj ↦ by
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n := by positivity
    have hj1 : (j : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one h2pos]
      exact_mod_cast hj
    exact ⟨by dsimp [x]; nlinarith, by dsimp [x]; nlinarith⟩
  have hx_step : ∀ j, x (j + 1) - x j = (b - a) / (2 : ℝ) ^ n := fun j ↦ by
    simp only [x, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hx_le : ∀ j, x j ≤ x (j + 1) := fun j ↦ by
    linarith [hx_step j, div_nonneg hba.le h2pos.le]
  have hint_sub : ∀ j < 2 ^ n, IntervalIntegrable φ volume (x j) (x (j + 1)) := fun j hj ↦ by
    refine (hφ.mono ?_).intervalIntegrable
    rw [uIcc_of_le (hx_le j)]
    exact Icc_subset_Icc (hx_mem j hj.le).1 (hx_mem (j + 1) hj).2
  have hsplit : ∫ t in a..b, φ t = ∑ j ∈ Finset.range (2 ^ n), ∫ t in x j..x (j + 1), φ t := by
    have h0 : x 0 = a := by simp [x]
    have h1 : x (2 ^ n) = b := by
      simp only [x, Nat.cast_pow, Nat.cast_ofNat, div_self h2pos.ne', one_mul, add_sub_cancel]
    rw [← h0, ← h1]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_sub).symm
  have hsum_eq :
      dyadicRiemannSum φ a b n =
        ∑ j ∈ Finset.range (2 ^ n), ∫ _ in x j..x (j + 1), φ (x j) := by
    rw [dyadicRiemannSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const, hx_step j]
  rw [dist_eq_norm, hsum_eq, hsplit, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (2 ^ n),
      ‖(∫ _ in x j..x (j + 1), φ (x j)) - ∫ t in x j..x (j + 1), φ t‖ ≤
        ((ε / 2) / (b - a)) * ((b - a) / (2 : ℝ) ^ n) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub j hj)]
    have hle : ∀ t ∈ Icc (x j) (x (j + 1)), ‖φ (x j) - φ t‖ ≤ (ε / 2) / (b - a) := by
      intro t ht
      have ht_mem : t ∈ Icc a b := ⟨(hx_mem j hj.le).1.trans ht.1, ht.2.trans (hx_mem (j + 1) hj).2⟩
      have hdist : dist (x j) t < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ht.1)]
        linarith [ht.2, hx_step j]
      rw [← dist_eq_norm]
      exact (hδ_bound (x j) (hx_mem j hj.le) t ht_mem hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x j) (b := x (j + 1))
      (f := fun t ↦ φ (x j) - φ t) (C := (ε / 2) / (b - a)) (fun t ht ↦ by
        rw [uIoc_of_le (hx_le j)] at ht
        exact hle t ⟨ht.1.le, ht.2⟩)
    rwa [abs_of_nonneg (sub_nonneg.2 (hx_le j)), hx_step j] at hnorm
  calc
    ‖∑ j ∈ Finset.range (2 ^ n),
        ((∫ _ in x j..x (j + 1), φ (x j)) - ∫ t in x j..x (j + 1), φ t)‖
      ≤ ∑ j ∈ Finset.range (2 ^ n),
          ‖(∫ _ in x j..x (j + 1), φ (x j)) - ∫ t in x j..x (j + 1), φ t‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range (2 ^ n), ((ε / 2) / (b - a)) * ((b - a) / (2 : ℝ) ^ n) :=
        Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
    _ < ε := half_lt_self hε

/-- Splitting a sum over `Finset.range (m * q)` into blocks of length `q` via division by `q`. -/
private lemma sum_range_mul_div {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m q : ℕ) (hq : 0 < q) :
    ∑ i ∈ Finset.range (m * q), f (i / q) = q • ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, smul_add]
    congr 1
    have hconst : ∀ r ∈ Finset.range q, f ((m * q + r) / q) = f m := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [Nat.mul_comm m q, Nat.mul_add_div hq, Nat.div_eq_of_lt hr, add_zero]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T2Space E] in
private lemma seminorm_sum_le {ι : Type*} (p : Seminorm ℂ E) (s : Finset ι) (f : ι → E) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add_right ih _)

omit [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E] in
/-- Refinement difference between dyadic Riemann sums `dyadicRiemannSum g a b n` and
`dyadicRiemannSum g a b (n + k)` for a continuous seminorm `p`. -/
private lemma seminorm_dyadicRiemannSum_sub_le {g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (p : Seminorm ℂ E) (n k : ℕ) {M : ℝ}
    (hdiff : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → |s - t| ≤ (b - a) / (2 : ℝ) ^ n →
      p (g s - g t) ≤ M) :
    p (dyadicRiemannSum g a b (n + k) - dyadicRiemannSum g a b n) ≤ (b - a) * M := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2nk : (0 : ℝ) < (2 : ℝ) ^ (n + k) := by positivity
  have hcoarse :
      dyadicRiemannSum g a b n =
        (((b - a) / (2 : ℝ) ^ (n + k)) : ℝ) •
          ∑ i ∈ Finset.range (2 ^ (n + k)),
            g (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a)) := by
    have hblock :
        ∑ i ∈ Finset.range (2 ^ (n + k)),
            g (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a)) =
          (2 ^ k) • ∑ j ∈ Finset.range (2 ^ n), g (a + ((j : ℝ) / (2 : ℝ) ^ n) * (b - a)) := by
      rw [Nat.pow_add]
      exact sum_range_mul_div (fun j ↦ g (a + ((j : ℝ) / (2 : ℝ) ^ n) * (b - a)))
        (2 ^ n) (2 ^ k) (Nat.two_pow_pos k)
    rw [hblock, dyadicRiemannSum, ← Nat.cast_smul_eq_nsmul ℝ (2 ^ k), smul_smul]
    congr 1
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]
    field_simp
  rw [hcoarse, dyadicRiemannSum, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [← algebraMap_smul ℂ (((b - a) / (2 : ℝ) ^ (n + k)) : ℝ), map_smul_eq_mul,
    Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.2 hab) h2nk.le)]
  have hsum_le :
      p (∑ i ∈ Finset.range (2 ^ (n + k)),
          (g (a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a)) -
            g (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a)))) ≤
        ((2 : ℝ) ^ (n + k)) * M := by
    calc
      p (∑ i ∈ Finset.range (2 ^ (n + k)),
          (g (a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a)) -
            g (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a))))
        ≤ ∑ i ∈ Finset.range (2 ^ (n + k)),
            p (g (a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a)) -
              g (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a))) :=
          seminorm_sum_le p _ _
      _ ≤ ∑ _ ∈ Finset.range (2 ^ (n + k)), M := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hi0 : (0 : ℝ) ≤ (i : ℝ) / (2 : ℝ) ^ (n + k) := by positivity
          have hi1 : (i : ℝ) / (2 : ℝ) ^ (n + k) ≤ 1 := by
            rw [div_le_one h2nk]
            exact_mod_cast hi.le
          have hq_lt : i / 2 ^ k < 2 ^ n := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add]
            exact hi
          have hq0 : (0 : ℝ) ≤ ((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n := by positivity
          have hq1 : ((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
            rw [div_le_one h2n]
            exact_mod_cast hq_lt.le
          have hs_mem : a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a) ∈ Icc a b :=
            ⟨by nlinarith [sub_nonneg.2 hab], by nlinarith [sub_nonneg.2 hab]⟩
          have ht_mem : a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a) ∈ Icc a b :=
            ⟨by nlinarith [sub_nonneg.2 hab], by nlinarith [sub_nonneg.2 hab]⟩
          have hrem : (i % 2 ^ k : ℕ) < 2 ^ k := Nat.mod_lt i (Nat.two_pow_pos k)
          have hdiv_mod :
              (i : ℝ) = ((2 ^ k : ℕ) : ℝ) * ((i / 2 ^ k : ℕ) : ℝ) + (i % 2 ^ k : ℕ) := by
            exact_mod_cast (Nat.div_add_mod i (2 ^ k)).symm
          have hsub_eq :
              (a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a)) -
                (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a)) =
                (((i % 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a) := by
            rw [hdiv_mod, Nat.cast_pow, Nat.cast_ofNat, pow_add]
            field_simp
            ring
          have hdist :
              |(a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a)) -
                (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a))| ≤
                (b - a) / (2 : ℝ) ^ n := by
            rw [hsub_eq, abs_of_nonneg (by positivity), pow_add]
            have hr_le : ((i % 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
              rw [div_le_one h2k]
              exact_mod_cast hrem.le
            calc
              ((i % 2 ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ n * (2 : ℝ) ^ k) * (b - a)
                = (((i % 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k) * ((b - a) / (2 : ℝ) ^ n) := by
                  ring
              _ ≤ 1 * ((b - a) / (2 : ℝ) ^ n) :=
                  mul_le_mul_of_nonneg_right hr_le (div_nonneg (sub_nonneg.2 hab) h2n.le)
              _ = (b - a) / (2 : ℝ) ^ n := one_mul _
          exact hdiff _ _ hs_mem ht_mem hdist
      _ = ((2 : ℝ) ^ (n + k)) * M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (b - a) / (2 : ℝ) ^ (n + k) *
        p (∑ i ∈ Finset.range (2 ^ (n + k)),
          (g (a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a)) -
            g (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a))))
      ≤ (b - a) / (2 : ℝ) ^ (n + k) * (((2 : ℝ) ^ (n + k)) * M) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg (sub_nonneg.2 hab) h2nk.le)
    _ = (b - a) * M := by field_simp

omit [T2Space E] in
/-- The sequence of dyadic Riemann sums of a continuous `E`-valued function on `[a, b]` is Cauchy
in `E`. -/
private lemma cauchySeq_dyadicRiemannSum {g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    CauchySeq (dyadicRiemannSum g a b) := by
  have : PolynormableSpace ℂ E := polynormableSpace_complex
  have hws : WithSeminorms (fun p : {p : Seminorm ℂ E // Continuous p} ↦ p.val) :=
    PolynormableSpace.withSeminorms ℂ E
  have huc : UniformContinuousOn g (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [cauchySeq_iff]
  intro U hU
  rw [uniformity_eq_comap_nhds_zero E] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨W, hW_basis, hWV⟩ := hws.hasBasis.mem_iff.1 hV
  rw [SeminormFamily.basisSets_iff] at hW_basis
  obtain ⟨s, r, hr, rfl⟩ := hW_basis
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, fun m _ n _ ↦ hVU ?_⟩
    simp [dyadicRiemannSum, mem_of_mem_nhds hV]
  have hba : 0 < b - a := sub_pos.2 hlt
  let P : Seminorm ℂ E := s.sup (fun p : {p : Seminorm ℂ E // Continuous p} ↦ p.val)
  have hP_ball : P.ball 0 (r / (3 * (b - a))) ∈ 𝓝 (0 : E) := by
    refine hws.hasBasis.mem_of_mem ?_
    rw [SeminormFamily.basisSets_iff]
    exact ⟨s, r / (3 * (b - a)), by positivity, rfl⟩
  have hP_ent : {q : E × E | q.2 - q.1 ∈ P.ball 0 (r / (3 * (b - a)))} ∈ 𝓤 E := by
    rw [uniformity_eq_comap_nhds_zero E]
    exact ⟨P.ball 0 (r / (3 * (b - a))), hP_ball, fun _ h ↦ h⟩
  have hpre : ∀ᶠ x : ℝ × ℝ in 𝓤 ℝ ⊓ 𝓟 (Icc a b ×ˢ Icc a b),
      (g x.1, g x.2) ∈ {q : E × E | q.2 - q.1 ∈ P.ball 0 (r / (3 * (b - a)))} := huc hP_ent
  rw [Filter.eventually_inf_principal, Filter.eventually_iff,
    Metric.uniformity_basis_dist.mem_iff] at hpre
  obtain ⟨δ, hδ, hδ_uc⟩ := hpre
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (b - a) / (2 : ℝ) ^ N < δ := by
    have hlim : Tendsto (fun n : ℕ ↦ (b - a) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := b - a)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1))
    exact ((tendsto_order.1 hlim).2 δ hδ).exists
  refine ⟨N, fun m hm n hn ↦ hVU (hWV ?_)⟩
  simp only [id_eq]
  rw [Seminorm.mem_ball_zero]
  change P (dyadicRiemannSum g a b n - dyadicRiemannSum g a b m) < r
  have hdiff : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → |s - t| ≤ (b - a) / (2 : ℝ) ^ N →
      P (g s - g t) ≤ r / (3 * (b - a)) := by
    intro s t hs ht hst
    have hdist : dist t s < δ := by
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_le_of_lt hst hN
    have hmem : (g t, g s) ∈ {q : E × E | q.2 - q.1 ∈ P.ball 0 (r / (3 * (b - a)))} :=
      hδ_uc (a := (t, s)) hdist ⟨ht, hs⟩
    exact le_of_lt ((Seminorm.mem_ball_zero P).1 hmem)
  have hmN : P (dyadicRiemannSum g a b m - dyadicRiemannSum g a b N) ≤ r / 3 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    calc
      P (dyadicRiemannSum g a b (N + k) - dyadicRiemannSum g a b N)
        ≤ (b - a) * (r / (3 * (b - a))) :=
          seminorm_dyadicRiemannSum_sub_le hab P N k hdiff
      _ = r / 3 := by field_simp
  have hnN : P (dyadicRiemannSum g a b n - dyadicRiemannSum g a b N) ≤ r / 3 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc
      P (dyadicRiemannSum g a b (N + k) - dyadicRiemannSum g a b N)
        ≤ (b - a) * (r / (3 * (b - a))) :=
          seminorm_dyadicRiemannSum_sub_le hab P N k hdiff
      _ = r / 3 := by field_simp
  have htri :
      P (dyadicRiemannSum g a b n - dyadicRiemannSum g a b m) ≤
        P (dyadicRiemannSum g a b n - dyadicRiemannSum g a b N) +
          P (dyadicRiemannSum g a b m - dyadicRiemannSum g a b N) := by
    have hdecomp :
        dyadicRiemannSum g a b n - dyadicRiemannSum g a b m =
          (dyadicRiemannSum g a b n - dyadicRiemannSum g a b N) -
            (dyadicRiemannSum g a b m - dyadicRiemannSum g a b N) := by abel
    rw [hdecomp]
    exact map_sub_le_add P _ _
  linarith [htri, hmN, hnN]

omit [T2Space E] in
/-- Existence of the weak interval integral of a continuous `E`-valued function on `[a, b]` when
`a ≤ b` and `E` is quasi-complete. -/
private lemma exists_weak_intervalIntegral_of_le [QuasiCompleteSpace ℂ E] {g : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    ∃ I : E, ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in a..b, ℓ (g t) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have : QuasiCompleteSpace ℝ E := quasiCompleteSpace_real_of_complex
  have hcomp_img : IsCompact (g '' Icc a b) := isCompact_Icc.image_of_continuousOn hg
  have hcomp_hull : IsCompact (closedAbsConvexHull ℝ (g '' Icc a b)) :=
    isCompact_closedAbsConvexHull_of_totallyBounded hcomp_img.totallyBounded
  have hcomp_scaled : IsCompact ((b - a) • closedAbsConvexHull ℝ (g '' Icc a b)) :=
    hcomp_hull.image (continuous_const_smul (b - a))
  have hcauchy : CauchySeq (dyadicRiemannSum g a b) := cauchySeq_dyadicRiemannSum hab hg
  have hmem_le : Filter.map (dyadicRiemannSum g a b) atTop ≤
      𝓟 ((b - a) • closedAbsConvexHull ℝ (g '' Icc a b)) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun n ↦
      dyadicRiemannSum_mem_smul_closedAbsConvexHull hab n
  obtain ⟨I, _, hI⟩ := hcomp_scaled.isComplete _ hcauchy hmem_le
  refine ⟨I, fun ℓ ↦ ?_⟩
  have h1 : Tendsto (fun n ↦ ℓ (dyadicRiemannSum g a b n)) atTop (𝓝 (ℓ I)) :=
    (ℓ.continuous.tendsto I).comp hI
  have h2 : Tendsto (fun n ↦ ℓ (dyadicRiemannSum g a b n)) atTop (𝓝 (∫ t in a..b, ℓ (g t))) := by
    simp_rw [map_dyadicRiemannSum]
    exact tendsto_dyadicRiemannSum_complex hab (ℓ.continuous.comp_continuousOn hg)
  exact tendsto_nhds_unique h1 h2

omit [T2Space E] in
/-- Existence of the weak interval integral of a continuous `E`-valued function on `uIcc a b` in a
quasi-complete Hausdorff locally convex complex vector space. -/
theorem exists_weak_intervalIntegral [QuasiCompleteSpace ℂ E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) :
    ∃ I : E, ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in a..b, ℓ (g t) := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hg
    exact exists_weak_intervalIntegral_of_le hab hg
  · rw [uIcc_of_ge hba] at hg
    obtain ⟨I, hI⟩ := exists_weak_intervalIntegral_of_le hba hg
    refine ⟨-I, fun ℓ ↦ ?_⟩
    rw [map_neg, hI ℓ, intervalIntegral.integral_symm, neg_neg]

/-- The weak Riemann interval integral of `g : ℝ → E` over `a..b`. Whenever a weak integral exists
(in particular for every function continuous on `[[a, b]]` into a quasi-complete Hausdorff locally
convex complex space), it is the unique vector `I : E` satisfying `ℓ I = ∫ t in a..b, ℓ (g t)` for
all `ℓ : StrongDual ℂ E`; otherwise it defaults to `0`. -/
def lcsIntervalIntegral (g : ℝ → E) (a b : ℝ) : E :=
  by
    classical
    exact if h : ∃ I : E, ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in a..b, ℓ (g t) then h.choose else 0

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E] in
/-- Characteristic weak identity of `lcsIntervalIntegral` whenever a weak integral exists. -/
theorem map_lcsIntervalIntegral_of_exists {g : ℝ → E} {a b : ℝ}
    (h : ∃ I : E, ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in a..b, ℓ (g t)) (ℓ : StrongDual ℂ E) :
    ℓ (lcsIntervalIntegral g a b) = ∫ t in a..b, ℓ (g t) := by
  classical
  rw [lcsIntervalIntegral, dite_eq_left h]
  exact h.choose_spec ℓ

/-- Uniqueness of the weak interval integral: any vector `I` satisfying the weak characterization
equals `lcsIntervalIntegral g a b`. -/
theorem eq_lcsIntervalIntegral_of_forall_dual {g : ℝ → E} {a b : ℝ} {I : E}
    (hI : ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in a..b, ℓ (g t)) :
    I = lcsIntervalIntegral g a b := by
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [hI ℓ, map_lcsIntervalIntegral_of_exists ⟨I, hI⟩ ℓ]

omit [T2Space E] in
/-- For a continuous function `g : ℝ → E` on `[[a, b]]` into a quasi-complete Hausdorff locally
convex complex space, every continuous `ℂ`-linear functional commutes with `lcsIntervalIntegral`. -/
theorem map_lcsIntervalIntegral [QuasiCompleteSpace ℂ E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) (ℓ : StrongDual ℂ E) :
    ℓ (lcsIntervalIntegral g a b) = ∫ t in a..b, ℓ (g t) :=
  map_lcsIntervalIntegral_of_exists (exists_weak_intervalIntegral hg) ℓ

/-- The weak interval integral of the zero function is `0`. -/
@[simp]
theorem lcsIntervalIntegral_zero (a b : ℝ) :
    lcsIntervalIntegral (fun _ : ℝ ↦ (0 : E)) a b = 0 :=
  (eq_lcsIntervalIntegral_of_forall_dual fun ℓ ↦ by simp).symm

/-- The weak interval integral over a degenerate interval `a..a` is `0`. -/
@[simp]
theorem lcsIntervalIntegral_same (g : ℝ → E) (a : ℝ) :
    lcsIntervalIntegral g a a = 0 :=
  (eq_lcsIntervalIntegral_of_forall_dual fun ℓ ↦ by simp).symm

/-- Endpoint reversal negates `lcsIntervalIntegral`. -/
theorem lcsIntervalIntegral_symm [QuasiCompleteSpace ℂ E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) :
    lcsIntervalIntegral g b a = -lcsIntervalIntegral g a b := by
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsIntervalIntegral (uIcc_comm a b ▸ hg), map_neg, map_lcsIntervalIntegral hg,
    intervalIntegral.integral_symm]

/-- Additivity of `lcsIntervalIntegral` on continuous integrands. -/
theorem lcsIntervalIntegral_add [QuasiCompleteSpace ℂ E] {g₁ g₂ : ℝ → E} {a b : ℝ}
    (hg₁ : ContinuousOn g₁ (uIcc a b)) (hg₂ : ContinuousOn g₂ (uIcc a b)) :
    lcsIntervalIntegral (fun t ↦ g₁ t + g₂ t) a b =
      lcsIntervalIntegral g₁ a b + lcsIntervalIntegral g₂ a b := by
  have hadd : ContinuousOn (fun t ↦ g₁ t + g₂ t) (uIcc a b) := hg₁.add hg₂
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsIntervalIntegral hadd, map_add, map_lcsIntervalIntegral hg₁,
    map_lcsIntervalIntegral hg₂]
  simp_rw [map_add]
  exact intervalIntegral.integral_add
    (ℓ.continuous.comp_continuousOn hg₁).intervalIntegrable
    (ℓ.continuous.comp_continuousOn hg₂).intervalIntegrable

/-- Complex scalar homogeneity of `lcsIntervalIntegral`. -/
theorem lcsIntervalIntegral_const_smul [QuasiCompleteSpace ℂ E] (c : ℂ) {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) :
    lcsIntervalIntegral (fun t ↦ c • g t) a b = c • lcsIntervalIntegral g a b := by
  have hsmul : ContinuousOn (fun t ↦ c • g t) (uIcc a b) := hg.const_smul c
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsIntervalIntegral hsmul, map_smul, map_lcsIntervalIntegral hg]
  simp_rw [map_smul]
  exact intervalIntegral.integral_const_mul c (fun t ↦ ℓ (g t))

/-- Congruence of `lcsIntervalIntegral` for continuous functions agreeing on `[[a, b]]`. -/
theorem lcsIntervalIntegral_congr [QuasiCompleteSpace ℂ E] {g₁ g₂ : ℝ → E} {a b : ℝ}
    (hg₁ : ContinuousOn g₁ (uIcc a b)) (heq : EqOn g₁ g₂ (uIcc a b)) :
    lcsIntervalIntegral g₁ a b = lcsIntervalIntegral g₂ a b := by
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsIntervalIntegral hg₁, map_lcsIntervalIntegral (hg₁.congr heq.symm)]
  exact intervalIntegral.integral_congr fun t ht ↦ congrArg ℓ (heq ht)

/-- Seminorm bound for `lcsIntervalIntegral`: if `p (g t) ≤ C` on `[[a, b]]` for a continuous
seminorm `p`, then `p (lcsIntervalIntegral g a b) ≤ C * |b - a|`. -/
theorem seminorm_lcsIntervalIntegral_le [QuasiCompleteSpace ℂ E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) (p : Seminorm ℂ E) (hp : Continuous p) {C : ℝ}
    (hbound : ∀ t ∈ uIcc a b, p (g t) ≤ C) :
    p (lcsIntervalIntegral g a b) ≤ C * |b - a| := by
  have hle : ∀ {a b : ℝ}, a ≤ b → ContinuousOn g (Icc a b) → (∀ t ∈ Icc a b, p (g t) ≤ C) →
      p (lcsIntervalIntegral g a b) ≤ C * (b - a) := by
    intro a b hab hg' hb'
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
    have : QuasiCompleteSpace ℝ E := quasiCompleteSpace_real_of_complex
    have hcomp_hull : IsCompact (closedAbsConvexHull ℝ (g '' Icc a b)) :=
      isCompact_closedAbsConvexHull_of_totallyBounded
        (isCompact_Icc.image_of_continuousOn hg').totallyBounded
    have hcomp_scaled : IsCompact ((b - a) • closedAbsConvexHull ℝ (g '' Icc a b)) :=
      hcomp_hull.image (continuous_const_smul (b - a))
    have hmem_le : Filter.map (dyadicRiemannSum g a b) atTop ≤
        𝓟 ((b - a) • closedAbsConvexHull ℝ (g '' Icc a b)) := by
      rw [Filter.le_principal_iff, Filter.mem_map]
      exact Filter.Eventually.of_forall fun n ↦
        dyadicRiemannSum_mem_smul_closedAbsConvexHull hab n
    obtain ⟨I, _, hI⟩ := hcomp_scaled.isComplete _ (cauchySeq_dyadicRiemannSum hab hg') hmem_le
    have hIeq : I = lcsIntervalIntegral g a b := by
      refine eq_lcsIntervalIntegral_of_forall_dual fun ℓ ↦ ?_
      have h1 : Tendsto (fun n ↦ ℓ (dyadicRiemannSum g a b n)) atTop (𝓝 (ℓ I)) :=
        (ℓ.continuous.tendsto I).comp hI
      have h2 :
          Tendsto (fun n ↦ ℓ (dyadicRiemannSum g a b n)) atTop (𝓝 (∫ t in a..b, ℓ (g t))) := by
        simp_rw [map_dyadicRiemannSum]
        exact tendsto_dyadicRiemannSum_complex hab (ℓ.continuous.comp_continuousOn hg')
      exact tendsto_nhds_unique h1 h2
    rw [← hIeq]
    refine le_of_tendsto ((hp.tendsto I).comp hI) (.of_forall fun n ↦ ?_)
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    dsimp only [Function.comp_apply, dyadicRiemannSum]
    rw [← algebraMap_smul ℂ (((b - a) / (2 : ℝ) ^ n) : ℝ), map_smul_eq_mul,
      Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sub_nonneg.2 hab) h2n.le)]
    calc
      (b - a) / (2 : ℝ) ^ n *
          p (∑ j ∈ Finset.range (2 ^ n), g (a + ((j : ℝ) / (2 : ℝ) ^ n) * (b - a)))
        ≤ (b - a) / (2 : ℝ) ^ n *
            ∑ j ∈ Finset.range (2 ^ n), p (g (a + ((j : ℝ) / (2 : ℝ) ^ n) * (b - a))) :=
          mul_le_mul_of_nonneg_left (seminorm_sum_le p _ _)
            (div_nonneg (sub_nonneg.2 hab) h2n.le)
      _ ≤ (b - a) / (2 : ℝ) ^ n * ∑ _ ∈ Finset.range (2 ^ n), C := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_)
            (div_nonneg (sub_nonneg.2 hab) h2n.le)
          rw [Finset.mem_range] at hj
          have hj0 : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n := by positivity
          have hj1 : (j : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
            rw [div_le_one h2n]
            exact_mod_cast hj.le
          exact hb' _ ⟨by nlinarith [sub_nonneg.2 hab], by nlinarith [sub_nonneg.2 hab]⟩
      _ = C * (b - a) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hg hbound
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    exact hle hab hg hbound
  · rw [uIcc_of_ge hba] at hg hbound
    rw [abs_of_nonpos (sub_nonpos.2 hba), neg_sub]
    have hsym : lcsIntervalIntegral g a b = -lcsIntervalIntegral g b a :=
      lcsIntervalIntegral_symm (uIcc_of_le hba ▸ hg)
    rw [hsym, map_neg_eq_map]
    exact hle hba hg hbound

omit [T2Space E] in
/-- Commutation of `lcsIntervalIntegral` with continuous `ℂ`-linear maps between quasi-complete
Hausdorff locally convex complex spaces. -/
theorem map_lcsIntervalIntegral_clm {E₂ : Type*} [AddCommGroup E₂] [Module ℂ E₂] [Module ℝ E₂]
    [IsScalarTower ℝ ℂ E₂] [UniformSpace E₂] [IsUniformAddGroup E₂] [ContinuousSMul ℂ E₂]
    [LocallyConvexSpace ℝ E₂] [T2Space E₂] [QuasiCompleteSpace ℂ E] [QuasiCompleteSpace ℂ E₂]
    (T : E →L[ℂ] E₂) {g : ℝ → E} {a b : ℝ} (hg : ContinuousOn g (uIcc a b)) :
    T (lcsIntervalIntegral g a b) = lcsIntervalIntegral (fun t ↦ T (g t)) a b := by
  have hTg : ContinuousOn (fun t ↦ T (g t)) (uIcc a b) := T.continuous.comp_continuousOn hg
  rw [eq_iff_forall_strongDual]
  intro ℓ
  change (ℓ.comp T) (lcsIntervalIntegral g a b) = ℓ (lcsIntervalIntegral (fun t ↦ T (g t)) a b)
  rw [map_lcsIntervalIntegral hg (ℓ.comp T), map_lcsIntervalIntegral hTg ℓ]
  rfl

/-- On a complex Banach space, `lcsIntervalIntegral` coincides with Mathlib's Bochner
`intervalIntegral`. -/
theorem lcsIntervalIntegral_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {g : ℝ → F} {a b : ℝ} (hg : ContinuousOn g (uIcc a b)) :
    lcsIntervalIntegral g a b = ∫ t in a..b, g t := by
  symm
  refine eq_lcsIntervalIntegral_of_forall_dual fun ℓ ↦ ?_
  exact (ℓ.intervalIntegral_comp_comm hg.intervalIntegrable).symm

end IntervalIntegral

/-! ### Vector-valued contour and circle integrals -/

section ContourIntegral

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E]

omit [T2Space E] in
/-- Existence of the weak contour integral along a `C¹` piece `[c, d]` of a curve `γ`. -/
private lemma exists_weak_contourIntegral_of_contDiffOn [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {γ : ℝ → ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hγ : ContDiffOn ℝ 1 γ (Icc c d)) (hf : ContinuousOn f (γ '' Icc c d)) :
    ∃ I : E, ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in c..d, deriv γ t • ℓ (f (γ t)) := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · exact ⟨0, fun ℓ ↦ by simp⟩
  have hγ_cont : ContinuousOn γ (Icc c d) := hγ.continuousOn
  have hd_cont : ContinuousOn (derivWithin γ (Icc c d)) (Icc c d) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hint_cont : ContinuousOn (fun t ↦ derivWithin γ (Icc c d) t • f (γ t)) (uIcc c d) := by
    rw [uIcc_of_le hcd]
    exact hd_cont.smul (hf.comp hγ_cont (mapsTo_image γ (Icc c d)))
  obtain ⟨I, hI⟩ := exists_weak_intervalIntegral hint_cont
  refine ⟨I, fun ℓ ↦ ?_⟩
  rw [hI ℓ]
  have hne : ∀ᵐ t ∂volume, t ≠ d := by
    rw [ae_iff]
    simp
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hne] with t htd ht
  rw [uIoc_of_le hcd] at ht
  have ht_oo : t ∈ Ioo c d := ⟨ht.1, lt_of_le_of_ne ht.2 htd⟩
  have hdw : derivWithin γ (Icc c d) t = deriv γ t :=
    derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2)
  rw [map_smul, hdw]

omit [T2Space E] in
/-- Existence of the weak contour integral of a continuous `E`-valued function along a
piecewise-`C¹` curve `γ` on `[[a, b]]`. -/
theorem exists_weak_contourIntegral [QuasiCompleteSpace ℂ E] {f : ℂ → E} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hf : ContinuousOn f (γ '' uIcc a b)) :
    ∃ I : E, ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in a..b, deriv γ t • ℓ (f (γ t)) := by
  have hle : ∀ {c d : ℝ}, c ≤ d → TauCeti.IsPiecewiseC1On γ c d → ContinuousOn f (γ '' Icc c d) →
      ∃ I : E, ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in c..d, deriv γ t • ℓ (f (γ t)) := by
    intro c d hcd hγcd hfcd
    obtain ⟨p, -, hC1⟩ := hγcd.exists_breakpoints
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p) (s := Icc c d)
      (Q := fun u v ↦ ∃ I : E, ∀ ℓ : StrongDual ℂ E,
        ℓ I = ∫ t in u..v, deriv γ t • ℓ (f (γ t)))
      (fun u v huv hsub hdisj ↦ ?_)
      (fun u m v hum hmv hsub ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ ↦ ?_) hcd Subset.rfl
    · have hC1' : ContDiffOn ℝ 1 γ (Icc u v) :=
        hC1 u v (uIcc_of_le hcd ▸ hsub) hdisj
      exact exists_weak_contourIntegral_of_contDiffOn huv hC1' (hfcd.mono (image_mono hsub))
    · refine ⟨I₁ + I₂, fun ℓ ↦ ?_⟩
      rw [map_add, hI₁ ℓ, hI₂ ℓ]
      have hγ_um : TauCeti.IsPiecewiseC1On γ u m :=
        hγcd.mono (by
          rw [uIcc_of_le hum, uIcc_of_le hcd]
          exact (Icc_subset_Icc_right hmv).trans hsub)
      have hγ_mv : TauCeti.IsPiecewiseC1On γ m v :=
        hγcd.mono (by
          rw [uIcc_of_le hmv, uIcc_of_le hcd]
          exact (Icc_subset_Icc_left hum).trans hsub)
      have hint₁ : IntervalIntegrable (fun t ↦ deriv γ t • ℓ (f (γ t))) volume u m := by
        have hf_um : ContinuousOn (fun t ↦ ℓ (f (γ t))) (uIcc u m) := by
          rw [uIcc_of_le hum]
          exact (ℓ.continuous.comp_continuousOn
            (hfcd.mono (image_mono ((Icc_subset_Icc_right hmv).trans hsub)))).comp
            (uIcc_of_le hum ▸ hγ_um.continuousOn) (mapsTo_image γ (Icc u m))
        simpa only [smul_eq_mul, mul_comm] using
          hγ_um.intervalIntegrable_deriv.mul_continuousOn hf_um
      have hint₂ : IntervalIntegrable (fun t ↦ deriv γ t • ℓ (f (γ t))) volume m v := by
        have hf_mv : ContinuousOn (fun t ↦ ℓ (f (γ t))) (uIcc m v) := by
          rw [uIcc_of_le hmv]
          exact (ℓ.continuous.comp_continuousOn
            (hfcd.mono (image_mono ((Icc_subset_Icc_left hum).trans hsub)))).comp
            (uIcc_of_le hmv ▸ hγ_mv.continuousOn) (mapsTo_image γ (Icc m v))
        simpa only [smul_eq_mul, mul_comm] using
          hγ_mv.intervalIntegrable_deriv.mul_continuousOn hf_mv
      exact intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hf
    exact hle hab hγ hf
  · rw [uIcc_of_ge hba] at hf
    obtain ⟨I, hI⟩ := hle hba hγ.symm hf
    refine ⟨-I, fun ℓ ↦ ?_⟩
    rw [map_neg, hI ℓ, intervalIntegral.integral_symm, neg_neg]

/-- The vector-valued contour integral `∫_γ f(z) dz` along a curve `γ : ℝ → ℂ` on `a..b`,
defined as the unique vector `I : E` satisfying `ℓ I = ∫ t in a..b, deriv γ t • ℓ (f (γ t))` for
every continuous complex linear functional `ℓ : StrongDual ℂ E` whenever such a vector exists, and
`0` otherwise. -/
def lcsContourIntegral (f : ℂ → E) (γ : ℝ → ℂ) (a b : ℝ) : E :=
  by
    classical
    exact if h : ∃ I : E, ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in a..b, deriv γ t • ℓ (f (γ t)) then
      h.choose else 0

/-- The vector-valued circle integral `∮_{C(c, R)} f(z) dz` along `circleMap c R` on `0..2π`. -/
def lcsCircleIntegral (f : ℂ → E) (c : ℂ) (R : ℝ) : E :=
  lcsContourIntegral f (circleMap c R) 0 (2 * Real.pi)

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E] in
/-- Characteristic weak identity for `lcsContourIntegral` whenever the weak contour integral
exists. -/
theorem map_lcsContourIntegral_of_exists {f : ℂ → E} {γ : ℝ → ℂ} {a b : ℝ}
    (h : ∃ I : E, ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in a..b, deriv γ t • ℓ (f (γ t)))
    (ℓ : StrongDual ℂ E) :
    ℓ (lcsContourIntegral f γ a b) = ∫ t in a..b, deriv γ t • ℓ (f (γ t)) := by
  classical
  rw [lcsContourIntegral, dite_eq_left h]
  exact h.choose_spec ℓ

/-- Uniqueness of `lcsContourIntegral` via the continuous dual. -/
theorem eq_lcsContourIntegral_of_forall_dual {f : ℂ → E} {γ : ℝ → ℂ} {a b : ℝ} {I : E}
    (hI : ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in a..b, deriv γ t • ℓ (f (γ t))) :
    I = lcsContourIntegral f γ a b := by
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [hI ℓ, map_lcsContourIntegral_of_exists ⟨I, hI⟩ ℓ]

omit [T2Space E] in
/-- Weak characterization of `lcsContourIntegral` for a continuous function along a piecewise-`C¹`
curve in a quasi-complete Hausdorff locally convex complex space. -/
theorem map_lcsContourIntegral [QuasiCompleteSpace ℂ E] {f : ℂ → E} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hf : ContinuousOn f (γ '' uIcc a b))
    (ℓ : StrongDual ℂ E) :
    ℓ (lcsContourIntegral f γ a b) = ∫ t in a..b, deriv γ t • ℓ (f (γ t)) :=
  map_lcsContourIntegral_of_exists (exists_weak_contourIntegral hγ hf) ℓ

/-- The contour integral of the zero function is `0`. -/
@[simp]
theorem lcsContourIntegral_zero (γ : ℝ → ℂ) (a b : ℝ) :
    lcsContourIntegral (fun _ : ℂ ↦ (0 : E)) γ a b = 0 :=
  (eq_lcsContourIntegral_of_forall_dual fun ℓ ↦ by simp).symm

/-- The contour integral over a degenerate parameter interval `a..a` is `0`. -/
@[simp]
theorem lcsContourIntegral_same (f : ℂ → E) (γ : ℝ → ℂ) (a : ℝ) :
    lcsContourIntegral f γ a a = 0 :=
  (eq_lcsContourIntegral_of_forall_dual fun ℓ ↦ by simp).symm

/-- The circle integral of the zero function is `0`. -/
@[simp]
theorem lcsCircleIntegral_zero (c : ℂ) (R : ℝ) :
    lcsCircleIntegral (fun _ : ℂ ↦ (0 : E)) c R = 0 :=
  lcsContourIntegral_zero (circleMap c R) 0 (2 * Real.pi)

/-- Additivity of `lcsContourIntegral`. -/
theorem lcsContourIntegral_add [QuasiCompleteSpace ℂ E] {f₁ f₂ : ℂ → E} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hf₁ : ContinuousOn f₁ (γ '' uIcc a b))
    (hf₂ : ContinuousOn f₂ (γ '' uIcc a b)) :
    lcsContourIntegral (fun z ↦ f₁ z + f₂ z) γ a b =
      lcsContourIntegral f₁ γ a b + lcsContourIntegral f₂ γ a b := by
  have hadd : ContinuousOn (fun z ↦ f₁ z + f₂ z) (γ '' uIcc a b) := hf₁.add hf₂
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsContourIntegral hγ hadd, map_add, map_lcsContourIntegral hγ hf₁,
    map_lcsContourIntegral hγ hf₂]
  have hint₁ : IntervalIntegrable (fun t ↦ deriv γ t • ℓ (f₁ (γ t))) volume a b := by
    have hcont : ContinuousOn (fun t ↦ ℓ (f₁ (γ t))) (uIcc a b) :=
      (ℓ.continuous.comp_continuousOn hf₁).comp hγ.continuousOn (mapsTo_image γ _)
    simpa only [smul_eq_mul, mul_comm] using hγ.intervalIntegrable_deriv.mul_continuousOn hcont
  have hint₂ : IntervalIntegrable (fun t ↦ deriv γ t • ℓ (f₂ (γ t))) volume a b := by
    have hcont : ContinuousOn (fun t ↦ ℓ (f₂ (γ t))) (uIcc a b) :=
      (ℓ.continuous.comp_continuousOn hf₂).comp hγ.continuousOn (mapsTo_image γ _)
    simpa only [smul_eq_mul, mul_comm] using hγ.intervalIntegrable_deriv.mul_continuousOn hcont
  simp_rw [map_add, smul_add]
  exact intervalIntegral.integral_add hint₁ hint₂

/-- Scalar homogeneity of `lcsContourIntegral`. -/
theorem lcsContourIntegral_const_smul [QuasiCompleteSpace ℂ E] (c : ℂ) {f : ℂ → E} {γ : ℝ → ℂ}
    {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) (hf : ContinuousOn f (γ '' uIcc a b)) :
    lcsContourIntegral (fun z ↦ c • f z) γ a b = c • lcsContourIntegral f γ a b := by
  have hsmul : ContinuousOn (fun z ↦ c • f z) (γ '' uIcc a b) := hf.const_smul c
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsContourIntegral hγ hsmul, map_smul, map_lcsContourIntegral hγ hf]
  simp_rw [map_smul, smul_eq_mul]
  calc
    ∫ t in a..b, deriv γ t * (c * ℓ (f (γ t)))
      = ∫ t in a..b, c * (deriv γ t * ℓ (f (γ t))) := by
        refine intervalIntegral.integral_congr fun t _ ↦ by ring
    _ = c * ∫ t in a..b, deriv γ t * ℓ (f (γ t)) :=
        intervalIntegral.integral_const_mul c _

/-- Congruence of `lcsContourIntegral` for continuous functions agreeing on the curve trace. -/
theorem lcsContourIntegral_congr [QuasiCompleteSpace ℂ E] {f₁ f₂ : ℂ → E} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hf₁ : ContinuousOn f₁ (γ '' uIcc a b))
    (heq : EqOn f₁ f₂ (γ '' uIcc a b)) :
    lcsContourIntegral f₁ γ a b = lcsContourIntegral f₂ γ a b := by
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsContourIntegral hγ hf₁, map_lcsContourIntegral hγ (hf₁.congr heq.symm)]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [heq (mem_image_of_mem γ ht)]

omit [T2Space E] in
/-- Commutation of `lcsContourIntegral` with continuous `ℂ`-linear maps between quasi-complete
Hausdorff locally convex complex spaces. -/
theorem map_lcsContourIntegral_clm {E₂ : Type*} [AddCommGroup E₂] [Module ℂ E₂] [Module ℝ E₂]
    [IsScalarTower ℝ ℂ E₂] [UniformSpace E₂] [IsUniformAddGroup E₂] [ContinuousSMul ℂ E₂]
    [LocallyConvexSpace ℝ E₂] [T2Space E₂] [QuasiCompleteSpace ℂ E] [QuasiCompleteSpace ℂ E₂]
    (T : E →L[ℂ] E₂) {f : ℂ → E} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hf : ContinuousOn f (γ '' uIcc a b)) :
    T (lcsContourIntegral f γ a b) = lcsContourIntegral (fun z ↦ T (f z)) γ a b := by
  have hTf : ContinuousOn (fun z ↦ T (f z)) (γ '' uIcc a b) := T.continuous.comp_continuousOn hf
  rw [eq_iff_forall_strongDual]
  intro ℓ
  change (ℓ.comp T) (lcsContourIntegral f γ a b) =
    ℓ (lcsContourIntegral (fun z ↦ T (f z)) γ a b)
  rw [map_lcsContourIntegral hγ hf (ℓ.comp T), map_lcsContourIntegral hγ hTf ℓ]
  rfl

/-- `circleMap c R` is piecewise `C¹` on `[0, 2π]`. -/
theorem isPiecewiseC1On_circleMap (c : ℂ) (R : ℝ) :
    TauCeti.IsPiecewiseC1On (circleMap c R) 0 (2 * Real.pi) := by
  refine .of_contDiffOn ?_
  have hcd : ContDiff ℝ 1 (circleMap c R) := by
    have hrew :
        circleMap c R = fun θ : ℝ ↦ c + (R : ℂ) * Complex.exp (Complex.ofRealCLM θ * I) := by
      ext θ; simp [circleMap]
    rw [hrew]
    have hexp : ContDiff ℝ 1 Complex.exp :=
      (Complex.contDiff_exp (𝕜 := ℂ) (n := 1)).restrict_scalars ℝ
    exact contDiff_const.add (contDiff_const.mul
      (hexp.comp ((Complex.ofRealCLM.contDiff).mul contDiff_const)))
  exact hcd.contDiffOn

/-- For `f` continuous on `Metric.sphere c |R|`, `lcsCircleIntegral f c R` equals
`lcsIntervalIntegral (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ)) 0 (2 * π)`. -/
theorem lcsCircleIntegral_eq_lcsIntervalIntegral [QuasiCompleteSpace ℂ E] {f : ℂ → E} {c : ℂ}
    {R : ℝ} (hf : ContinuousOn f (Metric.sphere c |R|)) :
    lcsCircleIntegral f c R =
      lcsIntervalIntegral (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
        0 (2 * Real.pi) := by
  have himg : circleMap c R '' uIcc 0 (2 * Real.pi) ⊆ Metric.sphere c |R| := by
    rintro _ ⟨θ, _, rfl⟩
    exact circleMap_mem_sphere' c R θ
  have hf_img : ContinuousOn f (circleMap c R '' uIcc 0 (2 * Real.pi)) := hf.mono himg
  have hd_cont : Continuous (deriv (circleMap c R)) := by
    have hfun : deriv (circleMap c R) = fun θ ↦ circleMap 0 R θ * Complex.I :=
      funext (deriv_circleMap c R)
    rw [hfun]
    fun_prop
  have hint_cont :
      ContinuousOn (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
        (uIcc 0 (2 * Real.pi)) :=
    hd_cont.continuousOn.smul (hf.comp (continuous_circleMap c R).continuousOn fun θ _ ↦
      circleMap_mem_sphere' c R θ)
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [lcsCircleIntegral, map_lcsContourIntegral (isPiecewiseC1On_circleMap c R) hf_img ℓ,
    map_lcsIntervalIntegral hint_cont ℓ]
  simp_rw [map_smul]

omit [T2Space E] in
/-- Weak characterization of `lcsCircleIntegral` in terms of Mathlib's scalar `circleIntegral`. -/
theorem map_lcsCircleIntegral [QuasiCompleteSpace ℂ E] {f : ℂ → E} {c : ℂ} {R : ℝ}
    (hf : ContinuousOn f (Metric.sphere c |R|)) (ℓ : StrongDual ℂ E) :
    ℓ (lcsCircleIntegral f c R) = ∮ z in C(c, R), ℓ (f z) := by
  have himg : circleMap c R '' uIcc 0 (2 * Real.pi) ⊆ Metric.sphere c |R| := by
    rintro _ ⟨θ, _, rfl⟩
    exact circleMap_mem_sphere' c R θ
  rw [lcsCircleIntegral, map_lcsContourIntegral (isPiecewiseC1On_circleMap c R) (hf.mono himg) ℓ,
    circleIntegral]

/-- Seminorm bound for `lcsCircleIntegral`: if `p (f z) ≤ M` on `Metric.sphere c |R|`, then
`p (lcsCircleIntegral f c R) ≤ 2 * π * |R| * M`. -/
theorem seminorm_lcsCircleIntegral_le [QuasiCompleteSpace ℂ E] {f : ℂ → E} {c : ℂ} {R : ℝ}
    (hf : ContinuousOn f (Metric.sphere c |R|)) (p : Seminorm ℂ E) (hp : Continuous p) {M : ℝ}
    (hbound : ∀ z ∈ Metric.sphere c |R|, p (f z) ≤ M) :
    p (lcsCircleIntegral f c R) ≤ 2 * Real.pi * |R| * M := by
  rw [lcsCircleIntegral_eq_lcsIntervalIntegral hf]
  have hd_cont : Continuous (deriv (circleMap c R)) := by
    have hfun : deriv (circleMap c R) = fun θ ↦ circleMap 0 R θ * Complex.I :=
      funext (deriv_circleMap c R)
    rw [hfun]
    fun_prop
  have hint_cont :
      ContinuousOn (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
        (uIcc 0 (2 * Real.pi)) :=
    hd_cont.continuousOn.smul (hf.comp (continuous_circleMap c R).continuousOn fun θ _ ↦
      circleMap_mem_sphere' c R θ)
  have hle := seminorm_lcsIntervalIntegral_le hint_cont p hp (C := |R| * M)
    (fun θ _ ↦ by
      rw [map_smul_eq_mul, deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero]
      exact mul_le_mul_of_nonneg_left (hbound _ (circleMap_mem_sphere' c R θ)) (abs_nonneg R))
  rw [sub_zero, abs_of_nonneg Real.two_pi_pos.le] at hle
  linarith

omit [T2Space E] in
/-- Commutation of `lcsCircleIntegral` with continuous `ℂ`-linear maps. -/
theorem map_lcsCircleIntegral_clm {E₂ : Type*} [AddCommGroup E₂] [Module ℂ E₂] [Module ℝ E₂]
    [IsScalarTower ℝ ℂ E₂] [UniformSpace E₂] [IsUniformAddGroup E₂] [ContinuousSMul ℂ E₂]
    [LocallyConvexSpace ℝ E₂] [T2Space E₂] [QuasiCompleteSpace ℂ E] [QuasiCompleteSpace ℂ E₂]
    (T : E →L[ℂ] E₂) {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : ContinuousOn f (Metric.sphere c |R|)) :
    T (lcsCircleIntegral f c R) = lcsCircleIntegral (fun z ↦ T (f z)) c R := by
  have himg : circleMap c R '' uIcc 0 (2 * Real.pi) ⊆ Metric.sphere c |R| := by
    rintro _ ⟨θ, _, rfl⟩
    exact circleMap_mem_sphere' c R θ
  exact map_lcsContourIntegral_clm T (isPiecewiseC1On_circleMap c R) (hf.mono himg)

/-- On a complex Banach space, `lcsCircleIntegral` coincides with Mathlib's `circleIntegral`. -/
theorem lcsCircleIntegral_eq_circleIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℂ → F} {c : ℂ} {R : ℝ} (hf : ContinuousOn f (Metric.sphere c |R|)) :
    lcsCircleIntegral f c R = ∮ z in C(c, R), f z := by
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsCircleIntegral hf ℓ]
  exact ℓ.circleIntegral_comp_comm (hf.circleIntegrable' (c := c) (R := R))

end ContourIntegral

end LocallyConvex
