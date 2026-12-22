module

public import PaperLib.Analysis.Approximation.ContinuityModulus

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal

/-!
# Stein--Whitney Smooth Extension for $\omega$-Lipschitz Functions

This module proves the quantitative Stein--Whitney smooth extension theorems on closed subsets
and compact subsets of `EuclideanSpace ℝ (Fin d)` for functions with a concave modulus of
continuity `ω`.

## Main declarations

* `Metric.exists_contDiffOn_compl_extension_of_isModulusLipschitzOn`: unclipped Stein--Whitney
  smooth extension on closed nonempty subsets `K ⊆ EuclideanSpace ℝ (Fin d)` with dimensional
  constants `(C_lip, C_deriv)`.
* `Metric.exists_hasCompactSupport_contDiffOn_compl_extension_sub`: compactly supported anchored
  Stein--Whitney smooth extension into a bounded open neighborhood `U ⊇ K` with
  `(K, U)`-dependent constants `(C_lip, C_deriv)` independent of `ω`, `f`, and `x₀`.

## References

* Nikolai A. Shirokov, Andrei V. Vasin, *On harmonic approximation of Lipschitz functions on
  compacts in $\mathbb{R}^d$*, arXiv:2508.02798 (2025) (source licensed under CC BY 4.0).
-/

namespace Metric

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped NNReal

/-! ### 1. Auxiliary Calculus, Metric, and Euclidean Bounds -/

private lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (k : ℕ) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  obtain ⟨s, hs_mem, hs_open, hxs⟩ := _root_.eventually_nhds_iff.mp h
  rw [← iteratedFDerivWithin_of_isOpen k hs_open hxs,
    ← iteratedFDerivWithin_of_isOpen k hs_open hxs]
  exact iteratedFDerivWithin_congr (fun y hy ↦ hs_mem y hy) hxs k

private lemma norm_fderiv_eq_norm_iteratedFDeriv_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]

private lemma abs_infDist_sub_infDist_le {α : Type*} [PseudoMetricSpace α]
    (s : Set α) (x y : α) : |infDist x s - infDist y s| ≤ dist x y := by
  rw [abs_le]
  constructor
  · linarith [infDist_le_infDist_add_dist (s := s) (x := y) (y := x), dist_comm x y]
  · linarith [infDist_le_infDist_add_dist (s := s) (x := x) (y := y)]

private lemma norm_le_sqrt_card_mul_of_forall_coord_le {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ i : Fin d, |u.ofLp i| ≤ C) :
    ‖u‖ ≤ Real.sqrt d * C := by
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt d * C) ^ 2 := by
    calc
      ‖u‖ ^ 2 = ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq u
      _ = ∑ i : Fin d, |u.ofLp i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin d, C ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
      _ = (d : ℝ) * C ^ 2 := by simp
      _ = (Real.sqrt d * C) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg d) hC)] at hsqrt

private lemma dyadic_floor_bounds {t : ℝ} (ht : 0 < t) :
    (2 : ℝ) ^ ⌊Real.logb 2 t⌋ ≤ t ∧ t < 2 * (2 : ℝ) ^ ⌊Real.logb 2 t⌋ := by
  set j : ℤ := ⌊Real.logb 2 t⌋
  have hj_le : (j : ℝ) ≤ Real.logb 2 t := Int.floor_le _
  have hlt_j1 : Real.logb 2 t < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hrpow : (2 : ℝ) ^ Real.logb 2 t = t := Real.rpow_logb zero_lt_two (by norm_num) ht
  constructor
  · rw [← Real.rpow_intCast 2 j, ← hrpow]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hj_le
  · rw [← hrpow, ← Real.rpow_intCast 2 j]
    calc
      (2 : ℝ) ^ Real.logb 2 t < (2 : ℝ) ^ ((j : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt_j1
      _ = 2 * (2 : ℝ) ^ (j : ℝ) := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm]

/-! ### 2. Base Radial Bump and Dyadic Whitney Cells -/

private lemma sqrt_dim_pos (d : ℕ) [NeZero d] : 0 < Real.sqrt d :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))

private def whitneyBaseBump (d : ℕ) [NeZero d] :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨Real.sqrt d / 2, Real.sqrt d, half_pos (sqrt_dim_pos d), half_lt_self (sqrt_dim_pos d)⟩

private def whitneyBumpBound (d : ℕ) [NeZero d] (i : ℕ) : ℝ :=
  max 1 (Classical.choose
    (((whitneyBaseBump d).contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (by simp)
      |>.bounded_above_of_compact_support ((whitneyBaseBump d).hasCompactSupport.iteratedFDeriv i)))

private lemma one_le_whitneyBumpBound (d : ℕ) [NeZero d] (i : ℕ) :
    1 ≤ whitneyBumpBound d i :=
  le_max_left _ _

private lemma norm_iteratedFDeriv_whitneyBaseBump_le (d : ℕ) [NeZero d] (i : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ i (whitneyBaseBump d) u‖ ≤ whitneyBumpBound d i := by
  have hspec := Classical.choose_spec
    (((whitneyBaseBump d).contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (by simp)
      |>.bounded_above_of_compact_support ((whitneyBaseBump d).hasCompactSupport.iteratedFDeriv i))
  exact (hspec u).trans (le_max_right _ _)

private def whitneyCenter (d : ℕ) (j : ℤ) (a : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ((a i : ℝ) + 1 / 2) * (2 : ℝ) ^ j

private def whitneyWeight (d : ℕ) [NeZero d] (j : ℤ) (a : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  whitneyBaseBump d ((2 : ℝ) ^ (-j) • (x - whitneyCenter d j a))

private lemma whitneyWeight_nonneg (d : ℕ) [NeZero d] (j : ℤ) (a : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ whitneyWeight d j a x :=
  (whitneyBaseBump d).nonneg

private lemma whitneyWeight_le_one (d : ℕ) [NeZero d] (j : ℤ) (a : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : whitneyWeight d j a x ≤ 1 :=
  (whitneyBaseBump d).le_one

private lemma whitneyWeight_contDiff (d : ℕ) [NeZero d] (j : ℤ) (a : Fin d → ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyWeight d j a) :=
  ((whitneyBaseBump d).contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_id.sub contDiff_const).const_smul ((2 : ℝ) ^ (-j)))

private lemma dist_lt_of_whitneyWeight_ne_zero {d : ℕ} [NeZero d] {j : ℤ} {a : Fin d → ℤ}
    {y : EuclideanSpace ℝ (Fin d)} (hy : whitneyWeight d j a y ≠ 0) :
    dist y (whitneyCenter d j a) < Real.sqrt d * (2 : ℝ) ^ j := by
  have hsupp : (2 : ℝ) ^ (-j) • (y - whitneyCenter d j a) ∈
      Function.support (whitneyBaseBump d) := hy
  rw [(whitneyBaseBump d).support_eq, mem_ball_zero_iff] at hsupp
  have h2neg : 0 < (2 : ℝ) ^ (-j) := zpow_pos zero_lt_two (-j)
  have hnorm : (2 : ℝ) ^ (-j) * dist y (whitneyCenter d j a) < Real.sqrt d := by
    simpa [whitneyBaseBump, norm_smul, abs_of_pos h2neg, dist_eq_norm] using hsupp
  have h2j : 0 < (2 : ℝ) ^ j := zpow_pos zero_lt_two j
  calc
    dist y (whitneyCenter d j a)
        = (2 : ℝ) ^ j * ((2 : ℝ) ^ (-j) * dist y (whitneyCenter d j a)) := by
      rw [← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_mul]
    _ < (2 : ℝ) ^ j * Real.sqrt d := mul_lt_mul_of_pos_left hnorm h2j
    _ = Real.sqrt d * (2 : ℝ) ^ j := mul_comm _ _

private lemma whitneyWeight_eq_one_and_dist_le_of_coord {d : ℕ} [NeZero d] {j : ℤ}
    {a : Fin d → ℤ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : ∀ i : Fin d, |y.ofLp i * (2 : ℝ) ^ (-j) - ((a i : ℝ) + 1 / 2)| ≤ 1 / 2) :
    whitneyWeight d j a y = 1 ∧
      dist y (whitneyCenter d j a) ≤ Real.sqrt d / 2 * (2 : ℝ) ^ j := by
  set u : EuclideanSpace ℝ (Fin d) := (2 : ℝ) ^ (-j) • (y - whitneyCenter d j a)
  have hu_coord : ∀ i : Fin d, |u.ofLp i| ≤ 1 / 2 := fun i ↦ by
    have hmul : (2 : ℝ) ^ (-j) * (y.ofLp i - ((a i : ℝ) + 1 / 2) * (2 : ℝ) ^ j) =
        y.ofLp i * (2 : ℝ) ^ (-j) - ((a i : ℝ) + 1 / 2) := by
      rw [mul_sub, mul_comm ((2 : ℝ) ^ (-j)) (y.ofLp i)]
      congr 1
      calc
        (2 : ℝ) ^ (-j) * (((a i : ℝ) + 1 / 2) * (2 : ℝ) ^ j)
            = ((a i : ℝ) + 1 / 2) * ((2 : ℝ) ^ (-j) * (2 : ℝ) ^ j) := by ring
        _ = (a i : ℝ) + 1 / 2 := by
          rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one]
    have hval : u.ofLp i = (2 : ℝ) ^ (-j) * (y.ofLp i - ((a i : ℝ) + 1 / 2) * (2 : ℝ) ^ j) := by
      simp [u, whitneyCenter]
    rw [hval, hmul]
    exact hy i
  have hu_norm : ‖u‖ ≤ Real.sqrt d / 2 := by
    simpa [div_eq_mul_inv] using
      norm_le_sqrt_card_mul_of_forall_coord_le u (by norm_num) hu_coord
  have hmem : u ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (whitneyBaseBump d).rIn := by
    simpa [whitneyBaseBump, mem_closedBall_zero_iff] using hu_norm
  refine ⟨(whitneyBaseBump d).one_of_mem_closedBall hmem, ?_⟩
  have h2j : 0 < (2 : ℝ) ^ j := zpow_pos zero_lt_two j
  have h2neg : 0 < (2 : ℝ) ^ (-j) := zpow_pos zero_lt_two (-j)
  have hdist : dist y (whitneyCenter d j a) = (2 : ℝ) ^ j * ‖u‖ := by
    have hnorm_u : ‖u‖ = (2 : ℝ) ^ (-j) * dist y (whitneyCenter d j a) := by
      simp [u, norm_smul, dist_eq_norm]
    rw [hnorm_u, ← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_mul]
  rw [hdist]
  calc
    (2 : ℝ) ^ j * ‖u‖ ≤ (2 : ℝ) ^ j * (Real.sqrt d / 2) :=
      mul_le_mul_of_nonneg_left hu_norm h2j.le
    _ = Real.sqrt d / 2 * (2 : ℝ) ^ j := mul_comm _ _

private lemma norm_iteratedFDeriv_whitneyWeight_comp_add_smul_le {d : ℕ} [NeZero d]
    (j : ℤ) (a : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) {dx : ℝ} (hdx0 : 0 ≤ dx)
    (hdx : dx * (2 : ℝ) ^ (-j) ≤ 16 * Real.sqrt d) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun z ↦ whitneyWeight d j a (x + dx • z)) 0‖ ≤
      (16 * Real.sqrt d) ^ i * whitneyBumpBound d i := by
  set u₀ : EuclideanSpace ℝ (Fin d) := (2 : ℝ) ^ (-j) • (x - whitneyCenter d j a)
  set α : ℝ := dx * (2 : ℝ) ^ (-j)
  have hα0 : 0 ≤ α := mul_nonneg hdx0 (zpow_pos zero_lt_two (-j)).le
  have hfn : (fun z ↦ whitneyWeight d j a (x + dx • z)) =
      fun z ↦ (fun v ↦ whitneyBaseBump d (u₀ + v)) (α • z) := by
    ext z
    simp only [whitneyWeight, u₀, α]
    congr 1
    rw [add_sub_right_comm, smul_add, smul_smul, mul_comm ((2 : ℝ) ^ (-j)) dx]
  rw [hfn, TauCeti.norm_iteratedFDeriv_comp_const_smul
      (fun v ↦ (whitneyBaseBump d : EuclideanSpace ℝ (Fin d) → ℝ) (u₀ + v)) α 0 i,
    iteratedFDeriv_comp_add_left (f := (whitneyBaseBump d : EuclideanSpace ℝ (Fin d) → ℝ))]
  rw [Real.norm_of_nonneg hα0]
  exact mul_le_mul (pow_le_pow_left₀ hα0 hdx i)
    (norm_iteratedFDeriv_whitneyBaseBump_le d i _) (norm_nonneg _) (by positivity)

/-! ### 3. Whitney Cover and Local Finite Support -/

private def IsWhitneyCell (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (a : Fin d → ℤ) : Prop :=
  4 * Real.sqrt d * (2 : ℝ) ^ j ≤ infDist (whitneyCenter d j a) K ∧
    infDist (whitneyCenter d j a) K < 11 * Real.sqrt d * (2 : ℝ) ^ j

private lemma exists_isWhitneyCell_whitneyWeight_eq_one {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ K) :
    ∃ j : ℤ, ∃ a : Fin d → ℤ, IsWhitneyCell d K j a ∧ whitneyWeight d j a y = 1 := by
  have hs_pos : 0 < Real.sqrt d := sqrt_dim_pos d
  have hdy : 0 < infDist y K := (hK_closed.notMem_iff_infDist_pos hK_ne).mp hy
  have ht : 0 < infDist y K / (5 * Real.sqrt d) := div_pos hdy (by positivity)
  set j : ℤ := ⌊Real.logb 2 (infDist y K / (5 * Real.sqrt d))⌋
  obtain ⟨hj_lo, hj_hi⟩ := dyadic_floor_bounds ht
  have h5_lo : 5 * Real.sqrt d * (2 : ℝ) ^ j ≤ infDist y K := by
    calc
      5 * Real.sqrt d * (2 : ℝ) ^ j
          ≤ 5 * Real.sqrt d * (infDist y K / (5 * Real.sqrt d)) :=
        mul_le_mul_of_nonneg_left hj_lo (by positivity)
      _ = infDist y K := mul_div_cancel₀ _ (by positivity)
  have h10_hi : infDist y K < 10 * Real.sqrt d * (2 : ℝ) ^ j := by
    have h := mul_lt_mul_of_pos_left hj_hi (by positivity : 0 < 5 * Real.sqrt d)
    rw [mul_div_cancel₀ _ (by positivity)] at h
    linarith
  set a : Fin d → ℤ := fun i ↦ ⌊y.ofLp i * (2 : ℝ) ^ (-j)⌋
  have ha_coord : ∀ i : Fin d,
      |y.ofLp i * (2 : ℝ) ^ (-j) - ((a i : ℝ) + 1 / 2)| ≤ 1 / 2 := fun i ↦ by
    have h1 : (a i : ℝ) ≤ y.ofLp i * (2 : ℝ) ^ (-j) := Int.floor_le _
    have h2 : y.ofLp i * (2 : ℝ) ^ (-j) < (a i : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨hw1, hdist⟩ := whitneyWeight_eq_one_and_dist_le_of_coord ha_coord
  have hinf := abs_infDist_sub_infDist_le K y (whitneyCenter d j a)
  rw [abs_le] at hinf
  refine ⟨j, a, ⟨?_, ?_⟩, hw1⟩
  · linarith [hinf.2]
  · linarith [hinf.1]

private def whitneyBoxHalfWidth (d : ℕ) : ℤ := ⌈5 * Real.sqrt d⌉ + 1

private lemma whitneyBoxHalfWidth_pos (d : ℕ) : 0 < whitneyBoxHalfWidth d := by
  have h1 : (0 : ℤ) ≤ ⌈5 * Real.sqrt d⌉ := Int.ceil_nonneg (by positivity)
  unfold whitneyBoxHalfWidth; omega

private def whitneyCellCardBound (d : ℕ) : ℕ :=
  3 * (2 * (whitneyBoxHalfWidth d).toNat + 1) ^ d

private lemma one_le_whitneyCellCardBound (d : ℕ) : 1 ≤ whitneyCellCardBound d := by
  have hpow : 1 ≤ (2 * (whitneyBoxHalfWidth d).toNat + 1) ^ d := Nat.one_le_pow d _ (by omega)
  unfold whitneyCellCardBound; omega

private def whitneyLocalCells (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Finset (ℤ × (Fin d → ℤ)) :=
  let j₀ : ℤ := ⌊Real.logb 2 (infDist x K / (16 * Real.sqrt d))⌋
  let M : ℤ := whitneyBoxHalfWidth d
  (Finset.Icc (j₀ + 1) (j₀ + 3)).biUnion fun j ↦
    (Fintype.piFinset fun i : Fin d ↦
      Finset.Icc (⌊x.ofLp i * (2 : ℝ) ^ (-j)⌋ - M)
        (⌊x.ofLp i * (2 : ℝ) ^ (-j)⌋ + M)).map
      ⟨fun a ↦ (j, a), fun _ _ h ↦ by simpa using h⟩

private def whitneyLocalActiveCells (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Finset (ℤ × (Fin d → ℤ)) := by
  classical
  exact (whitneyLocalCells d K x).filter fun c ↦ IsWhitneyCell d K c.1 c.2

private lemma mem_whitneyLocalActiveCells_iff (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (c : ℤ × (Fin d → ℤ)) :
    c ∈ whitneyLocalActiveCells d K x ↔
      c ∈ whitneyLocalCells d K x ∧ IsWhitneyCell d K c.1 c.2 := by
  classical
  unfold whitneyLocalActiveCells
  exact Finset.mem_filter

private lemma card_whitneyLocalActiveCells_le (d : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    (whitneyLocalActiveCells d K x).card ≤ whitneyCellCardBound d := by
  classical
  unfold whitneyLocalActiveCells
  refine (Finset.card_filter_le _ _).trans ?_
  unfold whitneyLocalCells whitneyCellCardBound
  set j₀ : ℤ := ⌊Real.logb 2 (infDist x K / (16 * Real.sqrt d))⌋
  set M : ℤ := whitneyBoxHalfWidth d
  have hM0 : 0 ≤ M := (whitneyBoxHalfWidth_pos d).le
  have hinterval : ∀ k : ℤ, (Finset.Icc (k - M) (k + M)).card = 2 * M.toNat + 1 := fun k ↦ by
    rw [Int.card_Icc]; omega
  have hinner : ∀ j : ℤ,
      ((Fintype.piFinset fun i : Fin d ↦
          Finset.Icc (⌊x.ofLp i * (2 : ℝ) ^ (-j)⌋ - M)
            (⌊x.ofLp i * (2 : ℝ) ^ (-j)⌋ + M)).map
        ⟨fun a ↦ (j, a), fun _ _ h ↦ by simpa using h⟩).card =
      (2 * M.toNat + 1) ^ d := fun j ↦ by
    rw [Finset.card_map, Fintype.card_piFinset]; simp [hinterval]
  refine Finset.card_biUnion_le.trans ?_
  simp_rw [hinner, Finset.sum_const, smul_eq_mul]
  have hcard_j : (Finset.Icc (j₀ + 1) (j₀ + 3)).card = 3 := by rw [Int.card_Icc]; omega
  rw [hcard_j]

private lemma mem_whitneyLocalActiveCells_of_ne_zero {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∉ K) (hy : y ∈ ball x (infDist x K / 4))
    {j : ℤ} {a : Fin d → ℤ} (hc : IsWhitneyCell d K j a) (hw : whitneyWeight d j a y ≠ 0) :
    (j, a) ∈ whitneyLocalActiveCells d K x := by
  have hs_pos : 0 < Real.sqrt d := sqrt_dim_pos d
  have hdx : 0 < infDist x K := (hK_closed.notMem_iff_infDist_pos hK_ne).mp hx
  have hxy : dist y x < infDist x K / 4 := mem_ball.mp hy
  have hdy_inf := abs_infDist_sub_infDist_le K x y
  rw [abs_le] at hdy_inf
  have hdy_lo : 3 / 4 * infDist x K < infDist y K := by rw [dist_comm] at hxy; linarith
  have hdy_hi : infDist y K < 5 / 4 * infDist x K := by rw [dist_comm] at hxy; linarith
  have hdist_yc : dist y (whitneyCenter d j a) < Real.sqrt d * (2 : ℝ) ^ j :=
    dist_lt_of_whitneyWeight_ne_zero hw
  have hinf_yc := abs_infDist_sub_infDist_le K y (whitneyCenter d j a)
  rw [abs_le] at hinf_yc
  have h_upper : infDist x K < 16 * Real.sqrt d * (2 : ℝ) ^ j := by linarith [hc.2, hinf_yc.1]
  have h_lower : 3 * Real.sqrt d * (2 : ℝ) ^ j < 5 / 4 * infDist x K := by
    linarith [hc.1, hinf_yc.2]
  have ht : 0 < infDist x K / (16 * Real.sqrt d) := div_pos hdx (by positivity)
  set j₀ : ℤ := ⌊Real.logb 2 (infDist x K / (16 * Real.sqrt d))⌋
  obtain ⟨hj₀_lo, hj₀_hi⟩ := dyadic_floor_bounds ht
  have hj_lo : j₀ + 1 ≤ j := by
    have hpow : (2 : ℝ) ^ j₀ < (2 : ℝ) ^ j := by
      calc
        (2 : ℝ) ^ j₀ ≤ infDist x K / (16 * Real.sqrt d) := hj₀_lo
        _ < (2 : ℝ) ^ j := by rw [div_lt_iff₀ (by positivity)]; linarith
    have hlt : j₀ < j := by
      by_contra! hle; exact hpow.not_ge (zpow_le_zpow_right₀ one_le_two hle)
    omega
  have hj_hi : j ≤ j₀ + 3 := by
    have hpow : (2 : ℝ) ^ j < (2 : ℝ) ^ (j₀ + 4) := by
      have h1 : (2 : ℝ) ^ j < 5 / 12 * (infDist x K / Real.sqrt d) := by
        rw [mul_div_assoc', lt_div_iff₀ hs_pos]; linarith
      have h2 : infDist x K / Real.sqrt d < 32 * (2 : ℝ) ^ j₀ := by
        rw [div_lt_iff₀ hs_pos]
        calc
          infDist x K = 16 * (infDist x K / (16 * Real.sqrt d)) * Real.sqrt d := by
            field_simp [hs_pos.ne']
          _ < 16 * (2 * (2 : ℝ) ^ j₀) * Real.sqrt d := by nlinarith [hs_pos]
          _ = 32 * (2 : ℝ) ^ j₀ * Real.sqrt d := by ring
      have h3 : (2 : ℝ) ^ j < 16 * (2 : ℝ) ^ j₀ := by
        have hpos : 0 < (2 : ℝ) ^ j₀ := zpow_pos zero_lt_two j₀; nlinarith
      have h16 : (16 : ℝ) * (2 : ℝ) ^ j₀ = (2 : ℝ) ^ (j₀ + 4) := by
        rw [zpow_add₀ two_ne_zero]; norm_num; ring
      linarith
    have hlt : j < j₀ + 4 := by
      by_contra! hle; exact hpow.not_ge (zpow_le_zpow_right₀ one_le_two hle)
    omega
  have hdist_xc : dist x (whitneyCenter d j a) < 5 * Real.sqrt d * (2 : ℝ) ^ j := by
    calc
      dist x (whitneyCenter d j a) ≤ dist x y + dist y (whitneyCenter d j a) := dist_triangle _ _ _
      _ = dist y x + dist y (whitneyCenter d j a) := by rw [dist_comm]
      _ < infDist x K / 4 + Real.sqrt d * (2 : ℝ) ^ j := add_lt_add hxy hdist_yc
      _ < 4 * Real.sqrt d * (2 : ℝ) ^ j + Real.sqrt d * (2 : ℝ) ^ j := by linarith
      _ = 5 * Real.sqrt d * (2 : ℝ) ^ j := by ring
  rw [mem_whitneyLocalActiveCells_iff]
  refine ⟨?_, hc⟩
  rw [whitneyLocalCells, Finset.mem_biUnion]
  refine ⟨j, Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩, Finset.mem_map.mpr ?_⟩
  refine ⟨a, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, rfl⟩
  have hcoord_abs : |x.ofLp i - (whitneyCenter d j a).ofLp i| < 5 * Real.sqrt d * (2 : ℝ) ^ j :=
    (by simpa [Real.norm_eq_abs, dist_eq_norm] using
      PiLp.norm_apply_le (x - whitneyCenter d j a) i :
      |x.ofLp i - (whitneyCenter d j a).ofLp i| ≤ dist x (whitneyCenter d j a)).trans_lt hdist_xc
  have h2neg : 0 < (2 : ℝ) ^ (-j) := zpow_pos zero_lt_two (-j)
  have hscaled : |x.ofLp i * (2 : ℝ) ^ (-j) - ((a i : ℝ) + 1 / 2)| < 5 * Real.sqrt d := by
    have heq : (x.ofLp i - (whitneyCenter d j a).ofLp i) * (2 : ℝ) ^ (-j) =
        x.ofLp i * (2 : ℝ) ^ (-j) - ((a i : ℝ) + 1 / 2) := by
      simp only [whitneyCenter, PiLp.toLp_apply]
      rw [sub_mul]
      congr 1
      calc
        ((a i : ℝ) + 1 / 2) * (2 : ℝ) ^ j * (2 : ℝ) ^ (-j)
            = ((a i : ℝ) + 1 / 2) * ((2 : ℝ) ^ j * (2 : ℝ) ^ (-j)) := by ring
        _ = (a i : ℝ) + 1 / 2 := by
          rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, mul_one]
    have hmul : |x.ofLp i - (whitneyCenter d j a).ofLp i| * |(2 : ℝ) ^ (-j)| <
        5 * Real.sqrt d * (2 : ℝ) ^ j * (2 : ℝ) ^ (-j) := by
      rw [abs_of_pos h2neg]; exact mul_lt_mul_of_pos_right hcoord_abs h2neg
    have hrhs : 5 * Real.sqrt d * (2 : ℝ) ^ j * (2 : ℝ) ^ (-j) = 5 * Real.sqrt d := by
      rw [mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, mul_one]
    rw [← abs_mul, heq] at hmul; exact hmul.trans_eq hrhs
  set M : ℤ := whitneyBoxHalfWidth d
  have hM : 5 * Real.sqrt d + 1 ≤ (M : ℝ) := by
    have hceil : 5 * Real.sqrt d ≤ (⌈5 * Real.sqrt d⌉ : ℝ) := Int.le_ceil _
    simp only [M, whitneyBoxHalfWidth, Int.cast_add, Int.cast_one]; linarith
  set k : ℤ := ⌊x.ofLp i * (2 : ℝ) ^ (-j)⌋
  have hk_lo : (k : ℝ) ≤ x.ofLp i * (2 : ℝ) ^ (-j) := Int.floor_le _
  have hk_hi : x.ofLp i * (2 : ℝ) ^ (-j) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_lt] at hscaled
  have h_lo_real : ((k - M - 1 : ℤ) : ℝ) < (a i : ℝ) := by
    push_cast; linarith [hscaled.1, hk_lo, hM]
  have h_hi_real : (a i : ℝ) < ((k + M + 1 : ℤ) : ℝ) := by
    push_cast; linarith [hscaled.2, hk_hi, hM]
  have h_lo_int := Int.cast_lt.mp h_lo_real
  have h_hi_int := Int.cast_lt.mp h_hi_real
  omega

private lemma whitneyLocalActiveCells_bounds {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ K) {j : ℤ} {a : Fin d → ℤ}
    (hc : (j, a) ∈ whitneyLocalActiveCells d K x) :
    infDist x K * (2 : ℝ) ^ (-j) ≤ 16 * Real.sqrt d ∧
      (2 : ℝ) ^ j ≤ infDist x K / (2 * Real.sqrt d) ∧
      dist x (whitneyCenter d j a) ≤ ((whitneyBoxHalfWidth d : ℝ) + 1 / 2) / 2 * infDist x K ∧
      infDist (whitneyCenter d j a) K < 11 / 2 * infDist x K := by
  have hs_pos : 0 < Real.sqrt d := sqrt_dim_pos d
  have hdx : 0 < infDist x K := (hK_closed.notMem_iff_infDist_pos hK_ne).mp hx
  have ht : 0 < infDist x K / (16 * Real.sqrt d) := div_pos hdx (by positivity)
  set j₀ : ℤ := ⌊Real.logb 2 (infDist x K / (16 * Real.sqrt d))⌋
  obtain ⟨hj₀_lo, hj₀_hi⟩ := dyadic_floor_bounds ht
  rw [mem_whitneyLocalActiveCells_iff, whitneyLocalCells, Finset.mem_biUnion] at hc
  obtain ⟨⟨j', hj', ha'⟩, hc_cell⟩ := hc
  rw [Finset.mem_map] at ha'
  obtain ⟨a', ha'_mem, ha_eq⟩ := ha'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha_eq
  rw [Finset.mem_Icc] at hj'
  have h2j_lo : infDist x K / (16 * Real.sqrt d) ≤ (2 : ℝ) ^ j' := by
    have h1 : 2 * (2 : ℝ) ^ j₀ = (2 : ℝ) ^ (j₀ + 1) := by
      rw [zpow_add₀ two_ne_zero, zpow_one, mul_comm]
    have h2 : (2 : ℝ) ^ (j₀ + 1) ≤ (2 : ℝ) ^ j' := zpow_le_zpow_right₀ one_le_two hj'.1
    linarith
  have h2j_hi : (2 : ℝ) ^ j' ≤ infDist x K / (2 * Real.sqrt d) := by
    have h1 : (2 : ℝ) ^ j' ≤ (2 : ℝ) ^ (j₀ + 3) := zpow_le_zpow_right₀ one_le_two hj'.2
    have h2 : (2 : ℝ) ^ (j₀ + 3) = 8 * (2 : ℝ) ^ j₀ := by
      rw [zpow_add₀ two_ne_zero]
      norm_num
      ring
    calc
      (2 : ℝ) ^ j' ≤ 8 * (2 : ℝ) ^ j₀ := by linarith
      _ ≤ 8 * (infDist x K / (16 * Real.sqrt d)) := by linarith
      _ = infDist x K / (2 * Real.sqrt d) := by ring
  have hscale : infDist x K * (2 : ℝ) ^ (-j') ≤ 16 * Real.sqrt d := by
    have h2neg : 0 < (2 : ℝ) ^ (-j') := zpow_pos zero_lt_two (-j')
    calc
      infDist x K * (2 : ℝ) ^ (-j')
          = (16 * Real.sqrt d) * (infDist x K / (16 * Real.sqrt d)) * (2 : ℝ) ^ (-j') := by
        field_simp [hs_pos.ne']
      _ ≤ (16 * Real.sqrt d) * (2 : ℝ) ^ j' * (2 : ℝ) ^ (-j') := by gcongr
      _ = 16 * Real.sqrt d := by
        rw [mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, mul_one]
  set M : ℤ := whitneyBoxHalfWidth d
  have hM0 : (0 : ℝ) ≤ M := by exact_mod_cast (whitneyBoxHalfWidth_pos d).le
  have h2j_pos : 0 < (2 : ℝ) ^ j' := zpow_pos zero_lt_two j'
  have hcoord : ∀ i : Fin d,
      |(x - whitneyCenter d j' a').ofLp i| ≤ ((M : ℝ) + 1 / 2) * (2 : ℝ) ^ j' := fun i ↦ by
    have ha_i := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha'_mem i)
    set k : ℤ := ⌊x.ofLp i * (2 : ℝ) ^ (-j')⌋
    have hk_lo : (k : ℝ) ≤ x.ofLp i * (2 : ℝ) ^ (-j') := Int.floor_le _
    have hk_hi : x.ofLp i * (2 : ℝ) ^ (-j') < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have ha_lo : (k : ℝ) - M ≤ a' i := by exact_mod_cast ha_i.1
    have ha_hi : (a' i : ℝ) ≤ k + M := by exact_mod_cast ha_i.2
    have hscaled : |x.ofLp i * (2 : ℝ) ^ (-j') - ((a' i : ℝ) + 1 / 2)| ≤ (M : ℝ) + 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    have heq : (x - whitneyCenter d j' a').ofLp i =
        (x.ofLp i * (2 : ℝ) ^ (-j') - ((a' i : ℝ) + 1 / 2)) * (2 : ℝ) ^ j' := by
      simp only [PiLp.sub_apply, whitneyCenter]
      rw [sub_mul, mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one]
    rw [heq, abs_mul, abs_of_pos h2j_pos]
    exact mul_le_mul_of_nonneg_right hscaled h2j_pos.le
  have hdist_xc : dist x (whitneyCenter d j' a') ≤ ((M : ℝ) + 1 / 2) / 2 * infDist x K := by
    calc
      dist x (whitneyCenter d j' a') = ‖x - whitneyCenter d j' a'‖ := dist_eq_norm _ _
      _ ≤ Real.sqrt d * (((M : ℝ) + 1 / 2) * (2 : ℝ) ^ j') :=
        norm_le_sqrt_card_mul_of_forall_coord_le _ (by positivity) hcoord
      _ ≤ Real.sqrt d * (((M : ℝ) + 1 / 2) * (infDist x K / (2 * Real.sqrt d))) := by gcongr
      _ = ((M : ℝ) + 1 / 2) / 2 * infDist x K := by field_simp [hs_pos.ne']
  have hinf_c : infDist (whitneyCenter d j' a') K < 11 / 2 * infDist x K := by
    calc
      infDist (whitneyCenter d j' a') K < 11 * Real.sqrt d * (2 : ℝ) ^ j' := hc_cell.2
      _ ≤ 11 * Real.sqrt d * (infDist x K / (2 * Real.sqrt d)) := by gcongr
      _ = 11 / 2 * infDist x K := by field_simp [hs_pos.ne']
  exact ⟨hscale, h2j_hi, hdist_xc, hinf_c⟩

/-! ### 4. Unclipped Whitney Extension, Smoothness, and Derivative Bounds -/

private def whitneyDistConst (d : ℕ) : ℝ := ((whitneyBoxHalfWidth d : ℝ) + 14) / 2

private lemma one_le_whitneyDistConst (d : ℕ) : 1 ≤ whitneyDistConst d := by
  have h0 : (0 : ℝ) < whitneyBoxHalfWidth d := Int.cast_pos.mpr (whitneyBoxHalfWidth_pos d)
  unfold whitneyDistConst; linarith

private def whitneyClosest {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK_closed : IsClosed K) (hK_ne : K.Nonempty) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (hK_closed.exists_infDist_eq_dist hK_ne z).choose

private lemma whitneyClosest_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_closed : IsClosed K) (hK_ne : K.Nonempty) (z : EuclideanSpace ℝ (Fin d)) :
    whitneyClosest K hK_closed hK_ne z ∈ K :=
  (hK_closed.exists_infDist_eq_dist hK_ne z).choose_spec.1

private lemma dist_whitneyClosest {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_closed : IsClosed K) (hK_ne : K.Nonempty) (z : EuclideanSpace ℝ (Fin d)) :
    dist z (whitneyClosest K hK_closed hK_ne z) = infDist z K :=
  (hK_closed.exists_infDist_eq_dist hK_ne z).choose_spec.2.symm

private lemma dist_whitneyClosest_cell_le {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ K) {j : ℤ} {a : Fin d → ℤ}
    (hc : (j, a) ∈ whitneyLocalActiveCells d K x) :
    dist (whitneyClosest K hK_closed hK_ne (whitneyCenter d j a))
      (whitneyClosest K hK_closed hK_ne x) ≤ whitneyDistConst d * infDist x K := by
  obtain ⟨-, -, hdist_xc, hinf_c⟩ := whitneyLocalActiveCells_bounds hK_closed hK_ne hx hc
  set c := whitneyCenter d j a
  set p_c := whitneyClosest K hK_closed hK_ne c
  set p_x := whitneyClosest K hK_closed hK_ne x
  calc
    dist p_c p_x ≤ dist p_c c + dist c x + dist x p_x := dist_triangle4 _ _ _ _
    _ = infDist c K + dist x c + infDist x K := by
      rw [dist_comm p_c c, dist_comm c x,
        dist_whitneyClosest hK_closed hK_ne c, dist_whitneyClosest hK_closed hK_ne x]
    _ ≤ 11 / 2 * infDist x K + ((whitneyBoxHalfWidth d : ℝ) + 1 / 2) / 2 * infDist x K +
        infDist x K := by linarith
    _ ≤ whitneyDistConst d * infDist x K := by
      unfold whitneyDistConst; linarith [infDist_nonneg (x := x) (s := K)]

private def whitneyDenom (d : ℕ) [NeZero d] (K : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact ∑' c : ℤ × (Fin d → ℤ),
    if IsWhitneyCell d K c.1 c.2 then whitneyWeight d c.1 c.2 y else 0

private def whitneyNum (d : ℕ) [NeZero d] (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact ∑' c : ℤ × (Fin d → ℤ),
    if IsWhitneyCell d K c.1 c.2 then
      whitneyWeight d c.1 c.2 y *
        f (whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2))
    else 0

private def whitneyExt (d : ℕ) [NeZero d] (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if y ∈ K then f y else whitneyNum d K hK_closed hK_ne f y / whitneyDenom d K y

private lemma notMem_of_mem_ball_infDist {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    {x y : E} (hx : x ∉ K) (hy : y ∈ ball x (infDist x K / 4)) : y ∉ K := by
  have hdx : 0 < infDist x K := (hK_closed.notMem_iff_infDist_pos hK_ne).mp hx
  intro hyK
  have hle : infDist x K ≤ dist x y := infDist_le_dist_of_mem hyK
  have hlt : dist x y < infDist x K / 4 := by rw [dist_comm]; exact mem_ball.mp hy
  linarith

private lemma whitneyDenom_eq_sum_and_one_le {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∉ K) (hy : y ∈ ball x (infDist x K / 4)) :
    whitneyDenom d K y =
        ∑ c ∈ whitneyLocalActiveCells d K x, whitneyWeight d c.1 c.2 y ∧
      1 ≤ whitneyDenom d K y := by
  classical
  have hyK : y ∉ K := notMem_of_mem_ball_infDist hK_closed hK_ne hx hy
  have htsum : whitneyDenom d K y =
      ∑ c ∈ whitneyLocalActiveCells d K x, whitneyWeight d c.1 c.2 y := by
    unfold whitneyDenom
    rw [tsum_eq_sum (s := whitneyLocalActiveCells d K x)]
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [mem_whitneyLocalActiveCells_iff] at hc; simp [hc.2]
    · intro c hc
      split_ifs with hcell
      · by_contra hw
        exact hc (mem_whitneyLocalActiveCells_of_ne_zero hK_closed hK_ne hx hy hcell hw)
      · rfl
  obtain ⟨j₀, a₀, hc₀, hw₀⟩ :=
    exists_isWhitneyCell_whitneyWeight_eq_one hK_closed hK_ne hyK
  have hmem₀ : (j₀, a₀) ∈ whitneyLocalActiveCells d K x :=
    mem_whitneyLocalActiveCells_of_ne_zero hK_closed hK_ne hx hy hc₀ (by simp [hw₀])
  have hle : 1 ≤ ∑ c ∈ whitneyLocalActiveCells d K x, whitneyWeight d c.1 c.2 y := by
    calc
      (1 : ℝ) = whitneyWeight d j₀ a₀ y := hw₀.symm
      _ ≤ ∑ c ∈ whitneyLocalActiveCells d K x, whitneyWeight d c.1 c.2 y :=
        Finset.single_le_sum (fun c _ ↦ whitneyWeight_nonneg d c.1 c.2 y) hmem₀
  exact ⟨htsum, htsum ▸ hle⟩

private lemma whitneyNum_eq_sum {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ K) (hy : y ∈ ball x (infDist x K / 4)) :
    whitneyNum d K hK_closed hK_ne f y =
      ∑ c ∈ whitneyLocalActiveCells d K x,
        whitneyWeight d c.1 c.2 y *
          f (whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2)) := by
  classical
  unfold whitneyNum
  rw [tsum_eq_sum (s := whitneyLocalActiveCells d K x)]
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [mem_whitneyLocalActiveCells_iff] at hc; simp [hc.2]
  · intro c hc
    split_ifs with hcell
    · by_cases hw : whitneyWeight d c.1 c.2 y = 0
      · simp [hw]
      · exact False.elim
          (hc (mem_whitneyLocalActiveCells_of_ne_zero hK_closed hK_ne hx hy hcell hw))
    · rfl

private lemma whitneyExt_eq_of_mem {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) :
    whitneyExt d K hK_closed hK_ne f x = f x := by
  classical
  simp [whitneyExt, hx]

private lemma whitneyExt_contDiffOn_compl {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (whitneyExt d K hK_closed hK_ne f) Kᶜ := by
  classical
  have h_at : ∀ x ∉ K, ContDiffAt ℝ (⊤ : ℕ∞) (whitneyExt d K hK_closed hK_ne f) x := by
    intro x hx
    have hdx : 0 < infDist x K := (hK_closed.notMem_iff_infDist_pos hK_ne).mp hx
    set s := whitneyLocalActiveCells d K x
    let numLoc : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      ∑ c ∈ s, whitneyWeight d c.1 c.2 y *
        f (whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2))
    let denLoc : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      ∑ c ∈ s, whitneyWeight d c.1 c.2 y
    have hnum_smooth : ContDiff ℝ (⊤ : ℕ∞) numLoc :=
      ContDiff.sum fun c _ ↦ (whitneyWeight_contDiff d c.1 c.2).mul contDiff_const
    have hden_smooth : ContDiff ℝ (⊤ : ℕ∞) denLoc :=
      ContDiff.sum fun c _ ↦ whitneyWeight_contDiff d c.1 c.2
    have hquot_on : ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ numLoc y / denLoc y)
        (ball x (infDist x K / 4)) := by
      refine hnum_smooth.contDiffOn.div hden_smooth.contDiffOn fun y hy ↦ ?_
      have hden := whitneyDenom_eq_sum_and_one_le hK_closed hK_ne hx hy
      have h1 : 1 ≤ denLoc y := by simpa [denLoc, s, hden.1] using hden.2
      linarith
    have heq_on : Set.EqOn (whitneyExt d K hK_closed hK_ne f)
        (fun y ↦ numLoc y / denLoc y) (ball x (infDist x K / 4)) := by
      intro y hy
      have hyK : y ∉ K := notMem_of_mem_ball_infDist hK_closed hK_ne hx hy
      have hden_eq := (whitneyDenom_eq_sum_and_one_le hK_closed hK_ne hx hy).1
      have hnum_eq := whitneyNum_eq_sum hK_closed hK_ne f hx hy
      rw [whitneyExt, ite_eq_right_iff.mpr fun h ↦ absurd h hyK, hnum_eq, hden_eq]
    have h_on : ContDiffOn ℝ (⊤ : ℕ∞) (whitneyExt d K hK_closed hK_ne f)
        (ball x (infDist x K / 4)) :=
      hquot_on.congr heq_on
    exact h_on.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  exact fun x hx ↦ (h_at x hx).contDiffWithinAt

private def whitneyBumpMaxBound (d : ℕ) [NeZero d] (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ (whitneyBumpBound d)

private lemma one_le_whitneyBumpMaxBound (d : ℕ) [NeZero d] (k : ℕ) :
    1 ≤ whitneyBumpMaxBound d k :=
  (one_le_whitneyBumpBound d 0).trans
    (Finset.le_sup' (whitneyBumpBound d) (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

private lemma whitneyBumpBound_le_max (d : ℕ) [NeZero d] {i k : ℕ} (hi : i ≤ k) :
    whitneyBumpBound d i ≤ whitneyBumpMaxBound d k :=
  Finset.le_sup' (whitneyBumpBound d) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

private def whitneyPhiBound (d : ℕ) [NeZero d] (k : ℕ) : ℝ :=
  (whitneyCellCardBound d : ℝ) * (16 * Real.sqrt d) ^ k * whitneyBumpMaxBound d k

private lemma one_le_whitneyPhiBound (d : ℕ) [NeZero d] (k : ℕ) :
    1 ≤ whitneyPhiBound d k := by
  have h1 : (1 : ℝ) ≤ whitneyCellCardBound d := by exact_mod_cast one_le_whitneyCellCardBound d
  have h2 : (1 : ℝ) ≤ 16 * Real.sqrt d := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos d)
    have hsq : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd1
    linarith
  have h2k : 1 ≤ (16 * Real.sqrt d) ^ k := one_le_pow₀ h2
  have h3 : 1 ≤ whitneyBumpMaxBound d k := one_le_whitneyBumpMaxBound d k
  unfold whitneyPhiBound
  calc
    (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ (whitneyCellCardBound d : ℝ) * (16 * Real.sqrt d) ^ k * whitneyBumpMaxBound d k := by
      gcongr

private def whitneyDerivConst (d : ℕ) [NeZero d] (k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * whitneyDistConst d * (k.factorial : ℝ) ^ 2 * whitneyPhiBound d k ^ (k + 1)

private lemma whitneyDerivConst_pos (d : ℕ) [NeZero d] (k : ℕ) :
    0 < whitneyDerivConst d k := by
  have hdist : 0 < whitneyDistConst d := by linarith [one_le_whitneyDistConst d]
  have hphi : 0 < whitneyPhiBound d k := by linarith [one_le_whitneyPhiBound d k]
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  unfold whitneyDerivConst; positivity

private lemma norm_iteratedFDeriv_whitneyExt_le {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    {ω : ℝ → ℝ} (hω : Real.IsContinuityModulus ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsModulusLipschitzOn ω f K)
    {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ K) :
    ‖iteratedFDeriv ℝ k (whitneyExt d K hK_closed hK_ne f) x‖ ≤
      whitneyDerivConst d k * modulusLipSeminormOn ω f K *
        (ω (infDist x K) / infDist x K ^ k) := by
  set dx : ℝ := infDist x K
  have hdx : 0 < dx := (hK_closed.notMem_iff_infDist_pos hK_ne).mp hx
  set L : ℝ := modulusLipSeminormOn ω f K
  have hL : 0 ≤ L := modulusLipSeminormOn_nonneg ω f K
  set s := whitneyLocalActiveCells d K x
  set p_x := whitneyClosest K hK_closed hK_ne x
  have hp_x_mem : p_x ∈ K := whitneyClosest_mem hK_closed hK_ne x
  let wSc : ℤ × (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ := fun c z ↦
    whitneyWeight d c.1 c.2 (x + dx • z)
  let phiSc : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∑ c ∈ s, wSc c z
  let numSc : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ∑ c ∈ s, wSc c z * (f (whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2)) - f p_x)
  have hwSc_smooth : ∀ c : ℤ × (Fin d → ℤ), ContDiff ℝ (⊤ : ℕ∞) (wSc c) := fun c ↦
    (whitneyWeight_contDiff d c.1 c.2).comp (contDiff_const.add (contDiff_id.const_smul dx))
  have hphi_smooth : ContDiff ℝ (⊤ : ℕ∞) phiSc :=
    ContDiff.sum fun c _ ↦ hwSc_smooth c
  have hnum_smooth : ContDiff ℝ (⊤ : ℕ∞) numSc :=
    ContDiff.sum fun c _ ↦ (hwSc_smooth c).mul contDiff_const
  have hmap_ball : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4),
      x + dx • z ∈ ball x (dx / 4) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hdx.le]
    nlinarith
  have hphi_ge_one : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4), 1 ≤ phiSc z := fun z hz ↦ by
    have hden := whitneyDenom_eq_sum_and_one_le hK_closed hK_ne hx (hmap_ball z hz)
    simpa [phiSc, wSc, s, hden.1] using hden.2
  have heq_ball : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4),
      whitneyExt d K hK_closed hK_ne f (x + dx • z) - f p_x = numSc z * (phiSc z)⁻¹ := by
    intro z hz
    have hy := hmap_ball z hz
    have hyK : x + dx • z ∉ K := notMem_of_mem_ball_infDist hK_closed hK_ne hx hy
    have hden := whitneyDenom_eq_sum_and_one_le hK_closed hK_ne hx hy
    have hnum := whitneyNum_eq_sum hK_closed hK_ne f hx hy
    have hphi_pos : phiSc z ≠ 0 := by linarith [hphi_ge_one z hz]
    have hsplit : numSc z =
        ∑ c ∈ s, wSc c z * f (whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2)) -
        phiSc z * f p_x := by
      simp only [numSc, phiSc, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    have hnum_eq : whitneyNum d K hK_closed hK_ne f (x + dx • z) =
        numSc z + phiSc z * f p_x := by
      rw [hsplit]
      simpa [wSc, s] using hnum
    have hden_eq : whitneyDenom d K (x + dx • z) = phiSc z := by
      simpa [phiSc, wSc, s] using hden.1
    classical
    rw [whitneyExt, ite_eq_right_iff.mpr fun h ↦ absurd h hyK, hnum_eq, hden_eq]
    field_simp [hphi_pos]; ring
  have h16 : (1 : ℝ) ≤ 16 * Real.sqrt d := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos d)
    have hsq : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd1
    linarith
  have hbm0 : 0 ≤ whitneyBumpMaxBound d k := by linarith [one_le_whitneyBumpMaxBound d k]
  have hwSc_bound : ∀ c ∈ s, ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (wSc c) 0‖ ≤ (16 * Real.sqrt d) ^ k * whitneyBumpMaxBound d k := by
    intro c hc i hi
    have hscale := (whitneyLocalActiveCells_bounds hK_closed hK_ne hx hc).1
    have h1 := norm_iteratedFDeriv_whitneyWeight_comp_add_smul_le c.1 c.2 x hdx.le hscale i
    have hpow : (16 * Real.sqrt d) ^ i ≤ (16 * Real.sqrt d) ^ k := pow_le_pow_right₀ h16 hi
    have hb : whitneyBumpBound d i ≤ whitneyBumpMaxBound d k := whitneyBumpBound_le_max d hi
    calc
      ‖iteratedFDeriv ℝ i (wSc c) 0‖ ≤ (16 * Real.sqrt d) ^ i * whitneyBumpBound d i := h1
      _ ≤ (16 * Real.sqrt d) ^ k * whitneyBumpMaxBound d k := by
        gcongr; exact (one_le_whitneyBumpBound d i).trans' (by linarith)
  have hs_card : (s.card : ℝ) ≤ whitneyCellCardBound d := by
    exact_mod_cast card_whitneyLocalActiveCells_le d K x
  have hphi_deriv : ∀ i ≤ k, ‖iteratedFDeriv ℝ i phiSc 0‖ ≤ whitneyPhiBound d k := by
    intro i hi
    have hsum_eq : iteratedFDeriv ℝ i phiSc = ∑ c ∈ s, iteratedFDeriv ℝ i (wSc c) := by
      simpa [phiSc] using iteratedFDeriv_sum (u := s) (f := wSc) (i := i)
        fun c _ ↦ (hwSc_smooth c).of_le (by simp)
    rw [hsum_eq, Finset.sum_apply]
    calc
      ‖∑ c ∈ s, iteratedFDeriv ℝ i (wSc c) 0‖
          ≤ ∑ c ∈ s, ‖iteratedFDeriv ℝ i (wSc c) 0‖ := norm_sum_le _ _
      _ ≤ ∑ _c ∈ s, ((16 * Real.sqrt d) ^ k * whitneyBumpMaxBound d k) :=
        Finset.sum_le_sum fun c hc ↦ hwSc_bound c hc i hi
      _ = (s.card : ℝ) * ((16 * Real.sqrt d) ^ k * whitneyBumpMaxBound d k) := by simp
      _ ≤ (whitneyCellCardBound d : ℝ) * (16 * Real.sqrt d) ^ k * whitneyBumpMaxBound d k := by
        rw [← mul_assoc]; gcongr
  have hCΦ_one : 1 ≤ whitneyPhiBound d k := one_le_whitneyPhiBound d k
  have hinv_deriv : ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (fun z ↦ (phiSc z)⁻¹) 0‖ ≤
        (k.factorial : ℝ) ^ 2 * whitneyPhiBound d k ^ k := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have hphi0 : 1 ≤ phiSc 0 := hphi_ge_one 0 (mem_ball_self (by norm_num))
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
      have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by
        have hk1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
        nlinarith
      exact (inv_le_one_of_one_le₀ hphi0).trans
        (one_le_mul_of_one_le_of_one_le hfac1 (one_le_pow₀ hCΦ_one))
    · have hrec := TauCeti.norm_iteratedFDeriv_inv_comp_le (k := j)
        (hp := hphi_smooth.of_le (by simp)) (x := (0 : EuclideanSpace ℝ (Fin d)))
        (ε := 1) (C := whitneyPhiBound d k) zero_lt_one le_rfl
        ((hphi_ge_one 0 (mem_ball_self (by norm_num))).trans (Real.le_norm_self _)) hCΦ_one
        fun i _ hi_le ↦ hphi_deriv i (hi_le.trans hj)
      rw [one_pow, div_one] at hrec
      have hfac : (j.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hj
      have hpow : whitneyPhiBound d k ^ j ≤ whitneyPhiBound d k ^ k :=
        pow_le_pow_right₀ hCΦ_one hj
      exact hrec.trans (by gcongr)
  have hdiff_f : ∀ c ∈ s,
      |f (whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2)) - f p_x| ≤
        whitneyDistConst d * L * ω dx := fun c hc ↦ by
    set p_c := whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2)
    have hp_c_mem : p_c ∈ K := whitneyClosest_mem hK_closed hK_ne _
    have hdist_p : dist p_c p_x ≤ whitneyDistConst d * dx :=
      dist_whitneyClosest_cell_le hK_closed hK_ne hx hc
    have hf_le : |f p_c - f p_x| ≤ L * ω (dist p_c p_x) := by
      simpa only [Real.dist_eq] using dist_le_modulusLipSeminormOn_mul hf hp_c_mem hp_x_mem
    have hω_le : ω (dist p_c p_x) ≤ whitneyDistConst d * ω dx :=
      (hω.monotoneOn dist_nonneg
        (mul_nonneg (by linarith [one_le_whitneyDistConst d]) hdx.le) hdist_p).trans
        (hω.le_mul_of_one_le (one_le_whitneyDistConst d) hdx.le)
    calc
      |f p_c - f p_x| ≤ L * ω (dist p_c p_x) := hf_le
      _ ≤ L * (whitneyDistConst d * ω dx) := mul_le_mul_of_nonneg_left hω_le hL
      _ = whitneyDistConst d * L * ω dx := by ring
  have hnum_deriv : ∀ i ≤ k, ‖iteratedFDeriv ℝ i numSc 0‖ ≤
      whitneyPhiBound d k * (whitneyDistConst d * L * ω dx) := by
    intro i hi
    let term : ℤ × (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ := fun c z ↦
      (f (whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2)) - f p_x) * wSc c z
    have hnum_eq : numSc = fun z ↦ ∑ c ∈ s, term c z := by
      ext z; simp only [numSc, term, mul_comm]
    have hterm_smooth : ∀ c ∈ s, ContDiff ℝ (i : ℕ∞) (term c) := fun c _ ↦
      contDiff_const.mul ((hwSc_smooth c).of_le (by simp))
    have hsum_eq : iteratedFDeriv ℝ i numSc = ∑ c ∈ s, iteratedFDeriv ℝ i (term c) := by
      rw [hnum_eq]
      exact iteratedFDeriv_sum (u := s) (f := term) (i := i)
        fun c hc ↦ (hterm_smooth c hc).of_le (by simp)
    rw [hsum_eq, Finset.sum_apply]
    have hterm_norm : ∀ c ∈ s, ‖iteratedFDeriv ℝ i (term c) 0‖ ≤
        (whitneyDistConst d * L * ω dx) * ((16 * Real.sqrt d) ^ k * whitneyBumpMaxBound d k) := by
      intro c hc
      have hterm_smul : term c = fun z ↦
          (f (whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2)) - f p_x) • wSc c z := rfl
      rw [hterm_smul, iteratedFDeriv_const_smul_apply' ((hwSc_smooth c).contDiffAt.of_le (by simp)),
        norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hdiff_f c hc) (hwSc_bound c hc i hi) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by linarith [one_le_whitneyDistConst d]) hL)
          (hω.nonneg hdx.le))
    calc
      ‖∑ c ∈ s, iteratedFDeriv ℝ i (term c) 0‖
          ≤ ∑ c ∈ s, ‖iteratedFDeriv ℝ i (term c) 0‖ := norm_sum_le _ _
      _ ≤ ∑ _c ∈ s, (whitneyDistConst d * L * ω dx) *
          ((16 * Real.sqrt d) ^ k * whitneyBumpMaxBound d k) := Finset.sum_le_sum hterm_norm
      _ = (s.card : ℝ) * ((whitneyDistConst d * L * ω dx) *
          ((16 * Real.sqrt d) ^ k * whitneyBumpMaxBound d k)) := by simp
      _ ≤ (whitneyCellCardBound d : ℝ) * ((whitneyDistConst d * L * ω dx) *
          ((16 * Real.sqrt d) ^ k * whitneyBumpMaxBound d k)) := by
        gcongr
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith [one_le_whitneyDistConst d]) hL)
          (hω.nonneg hdx.le)) (by positivity)
      _ = whitneyPhiBound d k * (whitneyDistConst d * L * ω dx) := by
        unfold whitneyPhiBound; ring
  have hinv_on : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ (phiSc z)⁻¹)
      (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) :=
    hphi_smooth.contDiffOn.inv fun z hz ↦ by linarith [hphi_ge_one z hz]
  have hprod_bound : ‖iteratedFDeriv ℝ k (fun z ↦ numSc z * (phiSc z)⁻¹) 0‖ ≤
      whitneyDerivConst d k * L * ω dx := by
    have h0mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4) :=
      mem_ball_self (by norm_num)
    have hmul := norm_iteratedFDerivWithin_mul_le hnum_smooth.contDiffOn hinv_on
      isOpen_ball.uniqueDiffOn h0mem (n := k) (by simp)
    rw [iteratedFDerivWithin_of_isOpen k isOpen_ball h0mem] at hmul
    calc
      ‖iteratedFDeriv ℝ k (fun z ↦ numSc z * (phiSc z)⁻¹) 0‖
          ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i numSc (ball 0 (1 / 4)) 0‖ *
              ‖iteratedFDerivWithin ℝ (k - i) (fun z ↦ (phiSc z)⁻¹) (ball 0 (1 / 4)) 0‖ := hmul
      _ = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i numSc 0‖ *
              ‖iteratedFDeriv ℝ (k - i) (fun z ↦ (phiSc z)⁻¹) 0‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iteratedFDerivWithin_of_isOpen i isOpen_ball h0mem,
          iteratedFDerivWithin_of_isOpen (k - i) isOpen_ball h0mem]
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              (whitneyPhiBound d k * (whitneyDistConst d * L * ω dx)) *
              ((k.factorial : ℝ) ^ 2 * whitneyPhiBound d k ^ k) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hnn : 0 ≤ (k.choose i : ℝ) * (whitneyPhiBound d k * (whitneyDistConst d * L * ω dx)) :=
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith)
            (mul_nonneg (mul_nonneg (by linarith [one_le_whitneyDistConst d]) hL)
              (hω.nonneg hdx.le)))
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hnum_deriv i hik) (Nat.cast_nonneg _))
          (hinv_deriv (k - i) (Nat.sub_le k i)) (norm_nonneg _) hnn
      _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) *
            ((whitneyPhiBound d k * (whitneyDistConst d * L * ω dx)) *
              ((k.factorial : ℝ) ^ 2 * whitneyPhiBound d k ^ k)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = whitneyDerivConst d k * L * ω dx := by
        have hbin : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [hbin]; unfold whitneyDerivConst; ring
  have hev : (fun z ↦ whitneyExt d K hK_closed hK_ne f (x + dx • z) - f p_x) =ᶠ[𝓝 0]
      fun z ↦ numSc z * (phiSc z)⁻¹ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by norm_num))) heq_ball
  have hsub_eq :
      iteratedFDeriv ℝ k (fun z ↦ whitneyExt d K hK_closed hK_ne f (x + dx • z) - f p_x) 0 =
        iteratedFDeriv ℝ k (fun z ↦ whitneyExt d K hK_closed hK_ne f (x + dx • z)) 0 := by
    have h0mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4) :=
      mem_ball_self (by norm_num)
    have hcomp_on : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z ↦ whitneyExt d K hK_closed hK_ne f (x + dx • z))
        (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) := by
      have hmaps : MapsTo (fun z : EuclideanSpace ℝ (Fin d) ↦ x + dx • z)
          (ball 0 (1 / 4)) Kᶜ := fun z hz ↦
        notMem_of_mem_ball_infDist hK_closed hK_ne hx (hmap_ball z hz)
      exact (whitneyExt_contDiffOn_compl hK_closed hK_ne f).comp
        (contDiff_const.add (contDiff_id.const_smul dx)).contDiffOn hmaps
    rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball h0mem,
      ← iteratedFDerivWithin_of_isOpen k isOpen_ball h0mem,
      fun_iteratedFDerivWithin_sub_apply ((hcomp_on.of_le (by simp)).contDiffWithinAt h0mem)
        ((contDiffOn_const (c := f p_x)).contDiffWithinAt h0mem)
        isOpen_ball.uniqueDiffOn h0mem,
      iteratedFDerivWithin_const_of_ne (by omega : k ≠ 0), Pi.zero_apply, sub_zero]
  have hrescaled : ‖iteratedFDeriv ℝ k (fun z ↦ whitneyExt d K hK_closed hK_ne f (x + dx • z)) 0‖ =
      dx ^ k * ‖iteratedFDeriv ℝ k (whitneyExt d K hK_closed hK_ne f) x‖ := by
    have hfn : (fun z ↦ whitneyExt d K hK_closed hK_ne f (x + dx • z)) =
        fun z ↦ (fun v ↦ whitneyExt d K hK_closed hK_ne f (x + v)) (dx • z) := rfl
    rw [hfn, TauCeti.norm_iteratedFDeriv_comp_const_smul
        (fun v ↦ whitneyExt d K hK_closed hK_ne f (x + v)) dx 0 k,
      iteratedFDeriv_comp_add_left (f := whitneyExt d K hK_closed hK_ne f)]
    simp [Real.norm_of_nonneg hdx.le]
  have hmul_le : dx ^ k * ‖iteratedFDeriv ℝ k (whitneyExt d K hK_closed hK_ne f) x‖ ≤
      whitneyDerivConst d k * L * ω dx := by
    calc
      dx ^ k * ‖iteratedFDeriv ℝ k (whitneyExt d K hK_closed hK_ne f) x‖
          = ‖iteratedFDeriv ℝ k (fun z ↦ whitneyExt d K hK_closed hK_ne f (x + dx • z)) 0‖ :=
        hrescaled.symm
      _ = ‖iteratedFDeriv ℝ k (fun z ↦ numSc z * (phiSc z)⁻¹) 0‖ := by
        rw [← hsub_eq, iteratedFDeriv_eq_of_eventuallyEq hev k]
      _ ≤ whitneyDerivConst d k * L * ω dx := hprod_bound
  have hdxk : 0 < dx ^ k := pow_pos hdx k
  rw [← le_div_iff₀' hdxk] at hmul_le
  exact hmul_le.trans_eq (by ring)

private lemma abs_whitneyExt_sub_whitneyClosest_le {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    {ω : ℝ → ℝ} (hω : Real.IsContinuityModulus ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsModulusLipschitzOn ω f K)
    (x : EuclideanSpace ℝ (Fin d)) :
    |whitneyExt d K hK_closed hK_ne f x - f (whitneyClosest K hK_closed hK_ne x)| ≤
      whitneyDistConst d * modulusLipSeminormOn ω f K * ω (infDist x K) := by
  set L : ℝ := modulusLipSeminormOn ω f K
  have hL : 0 ≤ L := modulusLipSeminormOn_nonneg ω f K
  by_cases hx : x ∈ K
  · have hinf0 : infDist x K = 0 := (hK_closed.mem_iff_infDist_zero hK_ne).mp hx
    have hpx : whitneyClosest K hK_closed hK_ne x = x := by
      have hd := dist_whitneyClosest hK_closed hK_ne x
      rw [hinf0] at hd
      exact (dist_eq_zero.mp hd).symm
    rw [whitneyExt_eq_of_mem hK_closed hK_ne f hx, hpx, hinf0, hω.map_zero, sub_self, abs_zero,
      mul_zero]
  · have hdx : 0 < infDist x K := (hK_closed.notMem_iff_infDist_pos hK_ne).mp hx
    have hx_ball : x ∈ ball x (infDist x K / 4) := mem_ball_self (by positivity)
    have hden := whitneyDenom_eq_sum_and_one_le hK_closed hK_ne hx hx_ball
    have hnum := whitneyNum_eq_sum hK_closed hK_ne f hx hx_ball
    set s := whitneyLocalActiveCells d K x
    set p_x := whitneyClosest K hK_closed hK_ne x
    have hp_x_mem : p_x ∈ K := whitneyClosest_mem hK_closed hK_ne x
    have hden_pos : 0 < whitneyDenom d K x := lt_of_lt_of_le zero_lt_one hden.2
    have hsplit : whitneyExt d K hK_closed hK_ne f x - f p_x =
        (∑ c ∈ s, whitneyWeight d c.1 c.2 x *
          (f (whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2)) - f p_x)) /
        whitneyDenom d K x := by
      classical
      rw [whitneyExt, ite_eq_right_iff.mpr fun h ↦ absurd h hx, hnum]
      field_simp [hden_pos.ne']
      simp only [hden.1, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm : ∀ c ∈ s,
        |whitneyWeight d c.1 c.2 x *
          (f (whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2)) - f p_x)| ≤
          whitneyWeight d c.1 c.2 x * (whitneyDistConst d * L * ω (infDist x K)) := by
      intro c hc
      set p_c := whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2)
      have hp_c_mem : p_c ∈ K := whitneyClosest_mem hK_closed hK_ne _
      have hdist_p : dist p_c p_x ≤ whitneyDistConst d * infDist x K :=
        dist_whitneyClosest_cell_le hK_closed hK_ne hx hc
      have hf_le : |f p_c - f p_x| ≤ L * ω (dist p_c p_x) := by
        simpa only [Real.dist_eq] using dist_le_modulusLipSeminormOn_mul hf hp_c_mem hp_x_mem
      have hω_le : ω (dist p_c p_x) ≤ whitneyDistConst d * ω (infDist x K) :=
        (hω.monotoneOn dist_nonneg
          (mul_nonneg (by linarith [one_le_whitneyDistConst d]) hdx.le) hdist_p).trans
          (hω.le_mul_of_one_le (one_le_whitneyDistConst d) hdx.le)
      rw [abs_mul, abs_of_nonneg (whitneyWeight_nonneg d c.1 c.2 x)]
      exact mul_le_mul_of_nonneg_left
        (hf_le.trans ((mul_le_mul_of_nonneg_left hω_le hL).trans_eq (by ring)))
        (whitneyWeight_nonneg d c.1 c.2 x)
    rw [hsplit, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc
      |∑ c ∈ s, whitneyWeight d c.1 c.2 x *
          (f (whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2)) - f p_x)|
          ≤ ∑ c ∈ s, |whitneyWeight d c.1 c.2 x *
              (f (whitneyClosest K hK_closed hK_ne (whitneyCenter d c.1 c.2)) - f p_x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ s, whitneyWeight d c.1 c.2 x * (whitneyDistConst d * L * ω (infDist x K)) :=
        Finset.sum_le_sum hterm
      _ = whitneyDistConst d * L * ω (infDist x K) * whitneyDenom d K x := by
        rw [← Finset.sum_mul, ← hden.1, mul_comm]

private lemma dist_whitneyExt_le {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    {ω : ℝ → ℝ} (hω : Real.IsContinuityModulus ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsModulusLipschitzOn ω f K)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist (whitneyExt d K hK_closed hK_ne f x) (whitneyExt d K hK_closed hK_ne f y) ≤
      max (9 * whitneyDistConst d + 10) (whitneyDerivConst d 1) *
        modulusLipSeminormOn ω f K * ω (dist x y) := by
  set g := whitneyExt d K hK_closed hK_ne f
  set L : ℝ := modulusLipSeminormOn ω f K
  set C_dist := whitneyDistConst d
  set C_lip := max (9 * C_dist + 10) (whitneyDerivConst d 1)
  have hL : 0 ≤ L := modulusLipSeminormOn_nonneg ω f K
  have hC_dist : 1 ≤ C_dist := one_le_whitneyDistConst d
  have hC_lip_ge_one : 1 ≤ C_lip := le_max_of_le_left (by linarith)
  have h_mem_compl : ∀ u ∈ K, ∀ v ∉ K,
      dist (g u) (g v) ≤ (2 + C_dist) * L * ω (dist u v) := by
    intro u hu v _
    set p_v := whitneyClosest K hK_closed hK_ne v
    have hp_v_mem : p_v ∈ K := whitneyClosest_mem hK_closed hK_ne v
    have hinf_v : infDist v K ≤ dist u v := by rw [dist_comm]; exact infDist_le_dist_of_mem hu
    have hdist_upv : dist u p_v ≤ 2 * dist u v := by
      calc
        dist u p_v ≤ dist u v + dist v p_v := dist_triangle _ _ _
        _ = dist u v + infDist v K := by rw [dist_whitneyClosest hK_closed hK_ne v]
        _ ≤ 2 * dist u v := by linarith
    have hf_upv : |f u - f p_v| ≤ L * ω (dist u p_v) := by
      simpa only [Real.dist_eq] using dist_le_modulusLipSeminormOn_mul hf hu hp_v_mem
    have hω_upv : ω (dist u p_v) ≤ 2 * ω (dist u v) :=
      (hω.monotoneOn dist_nonneg (mul_nonneg zero_le_two dist_nonneg) hdist_upv).trans
        (hω.le_mul_of_one_le one_le_two dist_nonneg)
    have hω_v : ω (infDist v K) ≤ ω (dist u v) :=
      hω.monotoneOn infDist_nonneg dist_nonneg hinf_v
    have hgv := (abs_whitneyExt_sub_whitneyClosest_le hK_closed hK_ne hω hf v).trans
      (mul_le_mul_of_nonneg_left hω_v (mul_nonneg (by linarith) hL))
    have hupv' : |f u - f p_v| ≤ L * (2 * ω (dist u v)) :=
      hf_upv.trans (mul_le_mul_of_nonneg_left hω_upv hL)
    have hgu_eq : g u = f u := whitneyExt_eq_of_mem hK_closed hK_ne f hu
    rw [Real.dist_eq, hgu_eq]
    have hsub : f u - g v = (f u - f p_v) - (g v - f p_v) := by ring
    rw [hsub]
    linarith [abs_sub (f u - f p_v) (g v - f p_v)]
  have h_compl_le : ∀ u v, u ∉ K → v ∉ K → infDist u K ≤ infDist v K →
      dist (g u) (g v) ≤ C_lip * L * ω (dist u v) := by
    intro u v hu hv huv
    have hdu : 0 < infDist u K := (hK_closed.notMem_iff_infDist_pos hK_ne).mp hu
    rcases le_or_gt (infDist u K / 4) (dist u v) with hfar | hnear
    · set p_u := whitneyClosest K hK_closed hK_ne u
      set p_v := whitneyClosest K hK_closed hK_ne v
      have hp_u_mem : p_u ∈ K := whitneyClosest_mem hK_closed hK_ne u
      have hp_v_mem : p_v ∈ K := whitneyClosest_mem hK_closed hK_ne v
      have hdu_le : infDist u K ≤ 4 * dist u v := by linarith
      have hdv_le : infDist v K ≤ 5 * dist u v := by
        have h1 : infDist v K ≤ infDist u K + dist u v := by
          simpa only [dist_comm] using infDist_le_infDist_add_dist (s := K) (x := v) (y := u)
        linarith
      have hdist_p : dist p_u p_v ≤ 10 * dist u v := by
        calc
          dist p_u p_v ≤ dist p_u u + dist u v + dist v p_v := dist_triangle4 _ _ _ _
          _ = infDist u K + dist u v + infDist v K := by
            rw [dist_comm p_u u, dist_whitneyClosest hK_closed hK_ne u,
              dist_whitneyClosest hK_closed hK_ne v]
          _ ≤ 10 * dist u v := by linarith
      have hf_p : |f p_u - f p_v| ≤ L * ω (dist p_u p_v) := by
        simpa only [Real.dist_eq] using dist_le_modulusLipSeminormOn_mul hf hp_u_mem hp_v_mem
      have hω_u : ω (infDist u K) ≤ 4 * ω (dist u v) :=
        (hω.monotoneOn infDist_nonneg (mul_nonneg (by norm_num) dist_nonneg) hdu_le).trans
          (hω.le_mul_of_one_le (by norm_num) dist_nonneg)
      have hω_v : ω (infDist v K) ≤ 5 * ω (dist u v) :=
        (hω.monotoneOn infDist_nonneg (mul_nonneg (by norm_num) dist_nonneg) hdv_le).trans
          (hω.le_mul_of_one_le (by norm_num) dist_nonneg)
      have hω_p : ω (dist p_u p_v) ≤ 10 * ω (dist u v) :=
        (hω.monotoneOn dist_nonneg (mul_nonneg (by norm_num) dist_nonneg) hdist_p).trans
          (hω.le_mul_of_one_le (by norm_num) dist_nonneg)
      have hgu := (abs_whitneyExt_sub_whitneyClosest_le hK_closed hK_ne hω hf u).trans
        (mul_le_mul_of_nonneg_left hω_u (mul_nonneg (by linarith) hL))
      have hgv := (abs_whitneyExt_sub_whitneyClosest_le hK_closed hK_ne hω hf v).trans
        (mul_le_mul_of_nonneg_left hω_v (mul_nonneg (by linarith) hL))
      have hfp := hf_p.trans (mul_le_mul_of_nonneg_left hω_p hL)
      have h9 : (9 * C_dist + 10) * L * ω (dist u v) ≤ C_lip * L * ω (dist u v) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hL) (hω.nonneg dist_nonneg)
      have hsub : g u - g v = (g u - f p_u) + (f p_u - f p_v) - (g v - f p_v) := by ring
      rw [Real.dist_eq, hsub]
      linarith [abs_sub ((g u - f p_u) + (f p_u - f p_v)) (g v - f p_v),
        abs_add_le (g u - f p_u) (f p_u - f p_v)]
    · rcases eq_or_ne u v with rfl | huv_ne
      · simp [hω.map_zero]
      have huv_pos : 0 < dist u v := dist_pos.mpr huv_ne
      have hball_sub : ball u (infDist u K / 4) ⊆ Kᶜ := fun z hz ↦
        notMem_of_mem_ball_infDist hK_closed hK_ne hu hz
      have hdiff : DifferentiableOn ℝ g (ball u (infDist u K / 4)) :=
        ((whitneyExt_contDiffOn_compl hK_closed hK_ne f).differentiableOn (by simp)).mono hball_sub
      have hderiv : ∀ z ∈ ball u (infDist u K / 4),
          ‖fderivWithin ℝ g (ball u (infDist u K / 4)) z‖ ≤
            whitneyDerivConst d 1 * L * (ω (dist u v) / dist u v) := fun z hz ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hz, norm_fderiv_eq_norm_iteratedFDeriv_one]
        have hk1 := norm_iteratedFDeriv_whitneyExt_le hK_closed hK_ne hω hf le_rfl (hball_sub hz)
        have hdz_inf := abs_infDist_sub_infDist_le K u z
        rw [abs_le] at hdz_inf
        have hzu : dist u z < infDist u K / 4 := by rw [dist_comm]; exact mem_ball.mp hz
        have hdz_gt : dist u v < infDist z K := by linarith
        have hsec : ω (infDist z K) / infDist z K ^ 1 ≤ ω (dist u v) / dist u v := by
          rw [pow_one]; exact hω.div_le_div_of_le huv_pos hdz_gt.le
        exact hk1.trans (mul_le_mul_of_nonneg_left hsec
          (mul_nonneg (whitneyDerivConst_pos d 1).le hL))
      have hu_ball : u ∈ ball u (infDist u K / 4) := mem_ball_self (by positivity)
      have hv_ball : v ∈ ball u (infDist u K / 4) := by rw [mem_ball, dist_comm]; exact hnear
      have hmv := (convex_ball u (infDist u K / 4)).norm_image_sub_le_of_norm_fderivWithin_le
        hdiff hderiv hu_ball hv_ball
      rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm (g v) (g u),
        ← dist_eq_norm v u, dist_comm v u] at hmv
      have hmv' : dist (g u) (g v) ≤ whitneyDerivConst d 1 * L * ω (dist u v) := by
        calc
          dist (g u) (g v) ≤ whitneyDerivConst d 1 * L * (ω (dist u v) / dist u v) * dist u v :=
            hmv
          _ = whitneyDerivConst d 1 * L * ω (dist u v) := by field_simp [huv_pos.ne']
      exact hmv'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hL) (hω.nonneg dist_nonneg))
  by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
  · have hgx : g x = f x := whitneyExt_eq_of_mem hK_closed hK_ne f hx
    have hgy : g y = f y := whitneyExt_eq_of_mem hK_closed hK_ne f hy
    rw [Real.dist_eq, hgx, hgy, ← Real.dist_eq]
    refine (dist_le_modulusLipSeminormOn_mul hf hx hy).trans ?_
    calc
      L * ω (dist x y) = 1 * L * ω (dist x y) := by ring
      _ ≤ C_lip * L * ω (dist x y) := by gcongr; exact hω.nonneg dist_nonneg
  · exact (h_mem_compl x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) hL)
      (hω.nonneg dist_nonneg))
  · rw [dist_comm (g x) (g y), dist_comm x y]
    exact (h_mem_compl y hy x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) hL)
      (hω.nonneg dist_nonneg))
  · rcases le_total (infDist x K) (infDist y K) with hxy | hyx
    · exact h_compl_le x y hx hy hxy
    · rw [dist_comm (g x) (g y), dist_comm x y]
      exact h_compl_le y x hy hx hyx

/-! ### 5. Main Whitney Smooth Extension Theorems -/

/-- Unclipped Stein--Whitney smooth extension for `ω`-Lipschitz functions on closed nonempty
subsets `K ⊆ EuclideanSpace ℝ (Fin d)` with dimensional constants `(C_lip, C_deriv)`. -/
theorem exists_contDiffOn_compl_extension_of_isModulusLipschitzOn (d : ℕ) :
    ∃ C_lip : ℝ, 0 < C_lip ∧ ∃ C_deriv : ℕ → ℝ, (∀ k : ℕ, 0 < C_deriv k) ∧
      ∀ (K : Set (EuclideanSpace ℝ (Fin d))), IsClosed K → K.Nonempty →
      ∀ (ω : ℝ → ℝ), Real.IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), IsModulusLipschitzOn ω f K →
        ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
          (∀ x ∈ K, g x = f x) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) g Kᶜ ∧
          IsModulusLipschitz ω g ∧
          modulusLipSeminorm ω g ≤ C_lip * modulusLipSeminormOn ω f K ∧
          (∀ k : ℕ, 1 ≤ k → ∀ x ∉ K,
            ‖iteratedFDeriv ℝ k g x‖ ≤
              C_deriv k * modulusLipSeminormOn ω f K *
                (ω (infDist x K) / infDist x K ^ k)) := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨1, zero_lt_one, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun K _ hK_ne ω _ f _ ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have hK_univ : ∀ x : EuclideanSpace ℝ (Fin 0), x ∈ K := fun x ↦ by
      rwa [Subsingleton.elim x x₀]
    refine ⟨fun _ ↦ f x₀, fun x _ ↦ by rw [Subsingleton.elim x x₀],
      fun x hx ↦ False.elim (hx (hK_univ x)), isModulusLipschitz_const ω (f x₀), ?_,
      fun k _ x hx ↦ False.elim (hx (hK_univ x))⟩
    rw [modulusLipSeminorm_const]
    exact mul_nonneg zero_le_one (modulusLipSeminormOn_nonneg ω f K)
  · have : NeZero d := ⟨hd⟩
    set C_lip : ℝ := max (9 * whitneyDistConst d + 10) (whitneyDerivConst d 1)
    have hC_lip : 0 < C_lip := lt_of_lt_of_le zero_lt_one (le_max_of_le_left (by
      linarith [one_le_whitneyDistConst d]))
    refine ⟨C_lip, hC_lip, whitneyDerivConst d, whitneyDerivConst_pos d,
        fun K hK_closed hK_ne ω hω f hf ↦ ?_⟩
    refine ⟨whitneyExt d K hK_closed hK_ne f,
      fun x hx ↦ whitneyExt_eq_of_mem hK_closed hK_ne f hx,
      whitneyExt_contDiffOn_compl hK_closed hK_ne f,
      ⟨C_lip * modulusLipSeminormOn ω f K,
        mul_nonneg hC_lip.le (modulusLipSeminormOn_nonneg ω f K),
        fun x _ y _ ↦ dist_whitneyExt_le hK_closed hK_ne hω hf x y⟩,
      modulusLipSeminorm_le_of_forall
        (mul_nonneg hC_lip.le (modulusLipSeminormOn_nonneg ω f K))
        (dist_whitneyExt_le hK_closed hK_ne hω hf),
      fun k hk x hx ↦ norm_iteratedFDeriv_whitneyExt_le hK_closed hK_ne hω hf hk hx⟩

/-- Compactly supported anchored Stein--Whitney smooth extension into a bounded open
neighborhood `U ⊇ K` with `(K, U)`-dependent constants `(C_lip, C_deriv)` independent of
`ω`, `f`, and `x₀`. -/
theorem exists_hasCompactSupport_contDiffOn_compl_extension_sub {d : ℕ}
    {K U : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hKU : K ⊆ U) :
    ∃ C_lip : ℝ, 0 < C_lip ∧ ∃ C_deriv : ℕ → ℝ, (∀ k : ℕ, 0 < C_deriv k) ∧
      ∀ (ω : ℝ → ℝ), Real.IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), IsModulusLipschitzOn ω f K →
      ∀ x₀ ∈ K, ∃ f_ext : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ x ∈ K, f_ext x = f x - f x₀) ∧
        HasCompactSupport f_ext ∧
        tsupport f_ext ⊆ U ∧
        ContDiffOn ℝ (⊤ : ℕ∞) f_ext Kᶜ ∧
        IsModulusLipschitz ω f_ext ∧
        modulusLipSeminorm ω f_ext ≤ C_lip * modulusLipSeminormOn ω f K ∧
        (∀ k : ℕ, 1 ≤ k → ∀ x ∉ K,
          ‖iteratedFDeriv ℝ k f_ext x‖ ≤
            C_deriv k * modulusLipSeminormOn ω f K *
              (ω (infDist x K) / infDist x K ^ k)) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ ↦ 1, fun _ ↦ zero_lt_one,
      fun _ _ _ _ x₀ hx₀ ↦ False.elim hx₀⟩
  obtain ⟨C_lip₀, hC_lip₀, C_deriv₀, hC_deriv₀, hext₀⟩ :=
    exists_contDiffOn_compl_extension_of_isModulusLipschitzOn d
  obtain ⟨χ, M_χ, hχ_smooth, hχ_range, hχ_one, hχ_cpt, hχ_ts, hMχ0, -, hgradχM⟩ :=
    hK.exists_contDiff_cutoff_with_bounds hU hKU
  obtain ⟨r_χ, hr_χ, hr_thick⟩ := hK.exists_thickening_subset_open isOpen_interior hχ_one
  let R_U : ℝ := max 1 (diam U)
  have hR_U : 1 ≤ R_U := le_max_left _ _
  have hR_U_pos : 0 < R_U := by linarith
  have hχ_lip : ∀ x y : EuclideanSpace ℝ (Fin d), |χ x - χ y| ≤ M_χ * dist x y := fun x y ↦ by
    have hfderiv : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin d))),
        ‖fderivWithin ℝ χ univ z‖ ≤ M_χ := fun z _ ↦ by
      rw [fderivWithin_univ]
      have hgr := hgradχM z
      rwa [_root_.gradient, LinearIsometryEquiv.norm_map] at hgr
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderivWithin_le
      (hχ_smooth.differentiable (by simp)).differentiableOn hfderiv (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs, dist_eq_norm, dist_comm] using hmv
  have hχ_diff_one : ∀ x y : EuclideanSpace ℝ (Fin d), |χ x - χ y| ≤ 1 := fun x y ↦ by
    have hx := hχ_range (mem_range_self x)
    have hy := hχ_range (mem_range_self y)
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hχ_abs_one : ∀ x, |χ x| ≤ 1 := fun x ↦ by
    have hx := hχ_range (mem_range_self x)
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  let M_deriv : ℕ → ℝ := fun i ↦
    max 0 (Classical.choose
      ((hχ_smooth.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
        (hχ_cpt.iteratedFDeriv i)))
  have hM_deriv_nonneg : ∀ i, 0 ≤ M_deriv i := fun i ↦ le_max_left _ _
  have hM_deriv_le : ∀ i y, ‖iteratedFDeriv ℝ i χ y‖ ≤ M_deriv i := fun i y ↦ by
    have hspec := Classical.choose_spec
      ((hχ_smooth.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
        (hχ_cpt.iteratedFDeriv i))
    exact (hspec y).trans (le_max_right _ _)
  let C_lip : ℝ := (1 + max 1 (M_χ * R_U)) * C_lip₀
  have hC_lip : 0 < C_lip := mul_pos (by positivity) hC_lip₀
  let C_deriv : ℕ → ℝ := fun k ↦
    max (C_deriv₀ k)
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M_deriv i *
        (if i < k then C_deriv₀ (k - i) * R_U ^ i else C_lip₀ * max 1 (R_U / r_χ) * R_U ^ k))
  have hC_deriv : ∀ k, 0 < C_deriv k := fun k ↦ lt_of_lt_of_le (hC_deriv₀ k) (le_max_left _ _)
  refine ⟨C_lip, hC_lip, C_deriv, hC_deriv, fun ω hω f hf x₀ hx₀ ↦ ?_⟩
  let f_sub : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y - f x₀
  have hf_sub : IsModulusLipschitzOn ω f_sub K := by
    obtain ⟨C, hC₀, hC⟩ := hf
    exact ⟨C, hC₀, fun x hx y hy ↦ by
      simpa only [f_sub, Real.dist_eq, sub_sub_sub_cancel_right] using hC x hx y hy⟩
  have hsem_eq : modulusLipSeminormOn ω f_sub K = modulusLipSeminormOn ω f K := by
    simp only [modulusLipSeminormOn_def, f_sub, Real.dist_eq, sub_sub_sub_cancel_right]
  obtain ⟨g, hg_eq, hg_smooth, hg_lip, hg_sem, hg_deriv⟩ :=
    hext₀ K hK.isClosed hK_ne ω hω f_sub hf_sub
  rw [hsem_eq] at hg_sem hg_deriv
  set L : ℝ := modulusLipSeminormOn ω f K
  have hL : 0 ≤ L := modulusLipSeminormOn_nonneg ω f K
  let f_ext : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * g y
  have hg_x₀ : g x₀ = 0 := by simp [hg_eq x₀ hx₀, f_sub]
  have hg_bdd_U : ∀ y ∈ U, |g y| ≤ C_lip₀ * L * ω R_U := fun y hy ↦ by
    have hdist : dist y x₀ ≤ R_U :=
      (dist_le_diam_of_mem hU_bdd hy (hKU hx₀)).trans (le_max_right 1 (diam U))
    have hω_le : ω (dist y x₀) ≤ ω R_U := hω.monotoneOn dist_nonneg hR_U_pos.le hdist
    have hdy : dist (g y) (g x₀) ≤ modulusLipSeminorm ω g * ω (dist y x₀) :=
      dist_le_modulusLipSeminorm_mul hg_lip y x₀
    rw [hg_x₀, Real.dist_eq, sub_zero] at hdy
    exact hdy.trans (mul_le_mul hg_sem hω_le (hω.nonneg dist_nonneg)
      (mul_nonneg hC_lip₀.le hL))
  have hf_ext_lip_pair : ∀ x y : EuclideanSpace ℝ (Fin d),
      dist (f_ext x) (f_ext y) ≤ C_lip * L * ω (dist x y) := by
    have hbound_right : ∀ u v : EuclideanSpace ℝ (Fin d), v ∈ tsupport χ →
        dist (f_ext u) (f_ext v) ≤ C_lip * L * ω (dist u v) := fun u v hv ↦ by
      have hχ_prod : |χ u - χ v| * ω R_U ≤ max 1 (M_χ * R_U) * ω (dist u v) := by
        rcases le_or_gt (dist u v) R_U with hle | hgt
        · rcases eq_or_lt_of_le (dist_nonneg (x := u) (y := v)) with h0 | hpos
          · have h0' : u = v := dist_eq_zero.mp h0.symm
            simp [h0', hω.map_zero]
          · calc
              |χ u - χ v| * ω R_U ≤ (M_χ * dist u v) * ω R_U :=
                mul_le_mul_of_nonneg_right (hχ_lip u v) (hω.nonneg hR_U_pos.le)
              _ = M_χ * (dist u v * ω R_U) := by ring
              _ ≤ M_χ * (R_U * ω (dist u v)) :=
                mul_le_mul_of_nonneg_left (hω.le_div_mul hpos hle) hMχ0
              _ = (M_χ * R_U) * ω (dist u v) := by ring
              _ ≤ max 1 (M_χ * R_U) * ω (dist u v) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (hω.nonneg dist_nonneg)
        · calc
            |χ u - χ v| * ω R_U ≤ 1 * ω R_U :=
              mul_le_mul_of_nonneg_right (hχ_diff_one u v) (hω.nonneg hR_U_pos.le)
            _ ≤ 1 * ω (dist u v) :=
              mul_le_mul_of_nonneg_left (hω.monotoneOn hR_U_pos.le dist_nonneg hgt.le) zero_le_one
            _ ≤ max 1 (M_χ * R_U) * ω (dist u v) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (hω.nonneg dist_nonneg)
      have hguv : |g u - g v| ≤ C_lip₀ * L * ω (dist u v) := by
        have h1 := dist_le_modulusLipSeminorm_mul hg_lip u v
        rw [Real.dist_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hg_sem (hω.nonneg dist_nonneg))
      have hgv : |g v| ≤ C_lip₀ * L * ω R_U := hg_bdd_U v (hχ_ts hv)
      have hsplit : f_ext u - f_ext v = χ u * (g u - g v) + (χ u - χ v) * g v := by
        dsimp only [f_ext]; ring
      rw [Real.dist_eq, hsplit]
      calc
        |χ u * (g u - g v) + (χ u - χ v) * g v|
            ≤ |χ u| * |g u - g v| + |χ u - χ v| * |g v| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ 1 * (C_lip₀ * L * ω (dist u v)) + |χ u - χ v| * (C_lip₀ * L * ω R_U) :=
          add_le_add (mul_le_mul (hχ_abs_one u) hguv (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hgv (abs_nonneg _))
        _ = C_lip₀ * L * ω (dist u v) + C_lip₀ * L * (|χ u - χ v| * ω R_U) := by ring
        _ ≤ C_lip₀ * L * ω (dist u v) + C_lip₀ * L * (max 1 (M_χ * R_U) * ω (dist u v)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hχ_prod (mul_nonneg hC_lip₀.le hL))
        _ = C_lip * L * ω (dist u v) := by dsimp only [C_lip]; ring
    intro x y
    by_cases hy : y ∈ tsupport χ
    · exact hbound_right x y hy
    · by_cases hx : x ∈ tsupport χ
      · rw [dist_comm (f_ext x) (f_ext y), dist_comm x y]; exact hbound_right y x hx
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hχy : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp only [f_ext, hχx, hχy, zero_mul, dist_self]
        exact mul_nonneg (mul_nonneg hC_lip.le hL) (hω.nonneg dist_nonneg)
  refine ⟨f_ext, fun x hx ↦ ?_, ?_, ?_, ?_, ?_, ?_, fun k hk x hx ↦ ?_⟩
  · have hχ1 : χ x = 1 := interior_subset (hχ_one hx)
    simp only [f_ext, hχ1, one_mul, hg_eq x hx, f_sub]
  · exact HasCompactSupport.of_support_subset_isCompact hχ_cpt
      ((support_mul_subset_left χ g).trans subset_closure)
  · exact (closure_minimal ((support_mul_subset_left χ g).trans subset_closure)
      (isClosed_tsupport χ)).trans hχ_ts
  · exact hχ_smooth.contDiffOn.mul hg_smooth
  · exact ⟨C_lip * L, mul_nonneg hC_lip.le hL, fun x _ y _ ↦ hf_ext_lip_pair x y⟩
  · exact modulusLipSeminorm_le_of_forall (mul_nonneg hC_lip.le hL) hf_ext_lip_pair
  · set dx : ℝ := infDist x K
    have hdx : 0 < dx := (hK.isClosed.notMem_iff_infDist_pos hK_ne).mp hx
    have hdxk : 0 < dx ^ k := pow_pos hdx k
    have hrhs_nn : 0 ≤ C_deriv k * L * (ω dx / dx ^ k) :=
      mul_nonneg (mul_nonneg (hC_deriv k).le hL) (div_nonneg (hω.nonneg hdx.le) hdxk.le)
    by_cases hx_supp : x ∉ tsupport χ
    · have hev : f_ext =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx_supp] with y hy
        simp [f_ext, hy]
      have h0 : iteratedFDeriv ℝ k (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
        rw [show (0 : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ 0 from rfl,
          iteratedFDeriv_const_of_ne (by omega : k ≠ 0), Pi.zero_apply]
      rw [iteratedFDeriv_eq_of_eventuallyEq hev k, h0, norm_zero]
      exact hrhs_nn
    · have hx_ts : x ∈ tsupport χ := not_not.mp hx_supp
      rcases lt_or_ge dx r_χ with hlt | hge
      · have hx_thick : x ∈ thickening r_χ K := by
          rw [mem_thickening_iff]
          exact ⟨whitneyClosest K hK.isClosed hK_ne x,
            whitneyClosest_mem hK.isClosed hK_ne x,
            by rwa [dist_whitneyClosest hK.isClosed hK_ne x]⟩
        have hev : f_ext =ᶠ[𝓝 x] g := by
          filter_upwards [isOpen_interior.mem_nhds (hr_thick hx_thick)] with y hy
          have hy1 : χ y = 1 := interior_subset hy
          simp [f_ext, hy1]
        rw [iteratedFDeriv_eq_of_eventuallyEq hev k]
        exact (hg_deriv k hk x hx).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hL) (div_nonneg (hω.nonneg hdx.le) hdxk.le))
      · have hx_U : x ∈ U := hχ_ts hx_ts
        have hdx_le_RU : dx ≤ R_U := by
          calc
            dx ≤ dist x x₀ := infDist_le_dist_of_mem hx₀
            _ ≤ diam U := dist_le_diam_of_mem hU_bdd hx_U (hKU hx₀)
            _ ≤ R_U := le_max_right 1 (diam U)
        have hω_RU : ω R_U ≤ max 1 (R_U / r_χ) * ω dx := by
          have h1 : R_U ≤ max 1 (R_U / r_χ) * dx := by
            calc
              R_U = (R_U / r_χ) * r_χ := by field_simp [hr_χ.ne']
              _ ≤ max 1 (R_U / r_χ) * dx :=
                mul_le_mul (le_max_right _ _) hge hr_χ.le (le_trans zero_le_one (le_max_left _ _))
          exact (hω.monotoneOn hR_U_pos.le
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hdx.le) h1).trans
            (hω.le_mul_of_one_le (le_max_left _ _) hdx.le)
        have hg_le_RU : |g x| ≤ C_lip₀ * max 1 (R_U / r_χ) * ω dx * L :=
          (hg_bdd_U x hx_U).trans
            ((mul_le_mul_of_nonneg_left hω_RU (mul_nonneg hC_lip₀.le hL)).trans_eq (by ring))
        have hxK_compl : x ∈ Kᶜ := hx
        have hmul := norm_iteratedFDerivWithin_mul_le (s := Kᶜ) hχ_smooth.contDiffOn hg_smooth
          hK.isClosed.isOpen_compl.uniqueDiffOn hxK_compl (n := k) (by simp)
        rw [iteratedFDerivWithin_of_isOpen k hK.isClosed.isOpen_compl hxK_compl] at hmul
        have hterm_le : ∀ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i χ Kᶜ x‖ *
              ‖iteratedFDerivWithin ℝ (k - i) g Kᶜ x‖ ≤
            (k.choose i : ℝ) * M_deriv i *
              (if i < k then C_deriv₀ (k - i) * R_U ^ i
                else C_lip₀ * max 1 (R_U / r_χ) * R_U ^ k) *
              (L * (ω dx / dx ^ k)) := fun i hi ↦ by
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [iteratedFDerivWithin_of_isOpen i hK.isClosed.isOpen_compl hxK_compl,
            iteratedFDerivWithin_of_isOpen (k - i) hK.isClosed.isOpen_compl hxK_compl]
          have hχ_i : ‖iteratedFDeriv ℝ i χ x‖ ≤ M_deriv i := hM_deriv_le i x
          have hfac_nn : 0 ≤ L * (ω dx / dx ^ k) :=
            mul_nonneg hL (div_nonneg (hω.nonneg hdx.le) hdxk.le)
          have hg_i : ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
              (if i < k then C_deriv₀ (k - i) * R_U ^ i
                else C_lip₀ * max 1 (R_U / r_χ) * R_U ^ k) * (L * (ω dx / dx ^ k)) := by
            rcases lt_or_eq_of_le hik with hlt_ik | hik_eq
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt_ik h]
              have hki : 1 ≤ k - i := by omega
              have hgi := hg_deriv (k - i) hki x hx
              have hpow_le : dx ^ i ≤ R_U ^ i := pow_le_pow_left₀ hdx.le hdx_le_RU i
              have hpow_eq : dx ^ (k - i) * dx ^ i = dx ^ k := by
                rw [← pow_add, Nat.sub_add_cancel hik]
              calc
                ‖iteratedFDeriv ℝ (k - i) g x‖
                    ≤ C_deriv₀ (k - i) * L * (ω dx / dx ^ (k - i)) := hgi
                _ = C_deriv₀ (k - i) * dx ^ i * (L * (ω dx / dx ^ k)) := by
                  rw [← hpow_eq]; field_simp [hdx.ne']
                _ ≤ C_deriv₀ (k - i) * R_U ^ i * (L * (ω dx / dx ^ k)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow_le (hC_deriv₀ _).le) hfac_nn
            · rw [hik_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl k),
                Nat.sub_self, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
              have hpow_le : dx ^ k ≤ R_U ^ k := pow_le_pow_left₀ hdx.le hdx_le_RU k
              have hconst_nn : 0 ≤ C_lip₀ * max 1 (R_U / r_χ) :=
                mul_nonneg hC_lip₀.le (le_trans zero_le_one (le_max_left _ _))
              calc
                |g x| ≤ C_lip₀ * max 1 (R_U / r_χ) * ω dx * L := hg_le_RU
                _ = C_lip₀ * max 1 (R_U / r_χ) * dx ^ k * (L * (ω dx / dx ^ k)) := by
                  field_simp [hdx.ne']
                _ ≤ C_lip₀ * max 1 (R_U / r_χ) * R_U ^ k * (L * (ω dx / dx ^ k)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hconst_nn) hfac_nn
          have hnn : 0 ≤ (if i < k then C_deriv₀ (k - i) * R_U ^ i
              else C_lip₀ * max 1 (R_U / r_χ) * R_U ^ k) * (L * (ω dx / dx ^ k)) := by
            split_ifs
            · exact mul_nonneg (mul_nonneg (hC_deriv₀ _).le (pow_nonneg hR_U_pos.le _))
                (mul_nonneg hL (div_nonneg (hω.nonneg hdx.le) hdxk.le))
            · exact mul_nonneg
                (mul_nonneg (mul_nonneg hC_lip₀.le (le_trans zero_le_one (le_max_left _ _)))
                  (pow_nonneg hR_U_pos.le _))
                (mul_nonneg hL (div_nonneg (hω.nonneg hdx.le) hdxk.le))
          calc
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
                ≤ (k.choose i : ℝ) * M_deriv i *
                    ((if i < k then C_deriv₀ (k - i) * R_U ^ i
                      else C_lip₀ * max 1 (R_U / r_χ) * R_U ^ k) *
                      (L * (ω dx / dx ^ k))) := by gcongr
            _ = _ := by ring
        calc
          ‖iteratedFDeriv ℝ k f_ext x‖
              ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
                  ‖iteratedFDerivWithin ℝ i χ Kᶜ x‖ *
                  ‖iteratedFDerivWithin ℝ (k - i) g Kᶜ x‖ := hmul
          _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M_deriv i *
                  (if i < k then C_deriv₀ (k - i) * R_U ^ i
                    else C_lip₀ * max 1 (R_U / r_χ) * R_U ^ k) *
                  (L * (ω dx / dx ^ k)) := Finset.sum_le_sum hterm_le
          _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M_deriv i *
                  (if i < k then C_deriv₀ (k - i) * R_U ^ i
                    else C_lip₀ * max 1 (R_U / r_χ) * R_U ^ k)) *
                  (L * (ω dx / dx ^ k)) := by rw [← Finset.sum_mul]
          _ ≤ C_deriv k * (L * (ω dx / dx ^ k)) := by
            gcongr
            · exact mul_nonneg hL (div_nonneg (hω.nonneg hdx.le) hdxk.le)
            · exact le_max_right _ _
          _ = C_deriv k * L * (ω dx / dx ^ k) := by ring

end

end

end Metric
