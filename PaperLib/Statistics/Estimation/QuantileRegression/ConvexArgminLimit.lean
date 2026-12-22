/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pollard's Convexity Lemma and the Hjort--Pollard Convex Argmin Limit Theorem

This module develops finite-dimensional convex-analytic and probabilistic argmin asymptotics
underlying quantile regression and convex $M$-estimation in `PaperLib.Statistics`:

## Main results

1. **Deterministic Cubical-Grid Convex Uniform Bounds**
   (`PaperLib.Statistics.convex_uniform_bound_of_finset`,
   `PaperLib.Statistics.exists_finset_convex_uniform_bound`,
   `PaperLib.Statistics.convex_tendsto_uniform_on_closedBall`): uniform control of convex
   functions on closed Euclidean balls from finite-grid deviations, and Rockafellar's
   pointwise-to-uniform convergence theorem.
2. **Pollard's Convexity Lemma**
   (`PaperLib.Statistics.convex_tendstoInMeasure_uniform_on_closedBall`,
   `PaperLib.Statistics.convex_quadratic_lan_uniform_on_closedBall`,
   `PaperLib.Statistics.convex_lan_eval_at_tight`): pointwise-in-probability convergence of
   convex random functions to a continuous limit implies uniform-in-probability convergence on
   closed balls, with quadratic LAN and tight-sequence evaluation corollaries.
3. **Hjort--Pollard Convex Argmin Representation Theorem**
   (`PaperLib.Statistics.norm_sub_le_of_convex_quadratic_approx`,
   `PaperLib.Statistics.convex_argmin_tendstoInMeasure`,
   `PaperLib.Statistics.convex_argmin_tendstoInMeasure_exact`): deterministic radial convexity
   bound and Bahadur--Kiefer convergence $\hat{\delta}_n - A^{-1} W_n \to_P 0$ plus LAN
   evaluation at $\hat{\delta}_n$ for $o_P(1)$-approximate minimizers.
4. **Internal Non-Vacuity Check**: a `private` two-dimensional non-diagonal positive-definite
   Gaussian witness verifying joint satisfiability of the exact-minimizer hypotheses.

All theorems in this module are proved under standard Lean axioms.

## References

* D. Pollard, *Asymptotics for Least Absolute Deviation Regression Estimators*, Econometric
  Theory (1991), `doi:10.1017/s0266466600004394`.
* N. L. Hjort and D. Pollard, *Asymptotics for minimisers of convex processes* (2011),
  `doi:10.48550/arxiv.1107.3806`.
* R. Koenker, *Quantile Regression*, Cambridge University Press (2005),
  `doi:10.1017/cbo9780511754098`.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998),
  `doi:10.1017/cbo9780511802256`.
* Michele Lambardi di San Miniato, *Bias-reduced estimation of mean absolute deviation around
  the median*, arXiv:2210.03622 (2022) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace PaperLib.Statistics

public section

/-! ### Part 1: Deterministic Cubical-Grid Convex Uniform Bounds -/

/-- If a finite set `G` provides local convex-hull coverings on `[-M - 1, M + 1]^p` and nearby
reflection centers for every point in the closed ball `‖x‖ ≤ M`, then any convex function `f`
within `δ` of `g` on `G` stays within `3 * δ + 4 * η` of `g` uniformly on `‖x‖ ≤ M`. -/
theorem convex_uniform_bound_of_finset {p : ℕ}
    {f g : EuclideanSpace ℝ (Fin p) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {G : Finset (EuclideanSpace ℝ (Fin p))} {M η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hcover : ∀ x : EuclideanSpace ℝ (Fin p), (∀ i, |x i| ≤ M + 1) →
      ∃ w : EuclideanSpace ℝ (Fin p) → ℝ,
        (∀ v ∈ G, 0 ≤ w v) ∧ (∑ v ∈ G, w v = 1) ∧
        (∑ v ∈ G, w v • v = x) ∧ (∀ v ∈ G, w v ≠ 0 → |g v - g x| ≤ η))
    (hrefl : ∀ x : EuclideanSpace ℝ (Fin p), ‖x‖ ≤ M →
      ∃ v₀ ∈ G, (∀ i, |(2 • v₀ - x) i| ≤ M + 1) ∧
        |g v₀ - g x| ≤ η ∧ |g (2 • v₀ - x) - g x| ≤ η)
    (hG : ∀ v ∈ G, |f v - g v| ≤ δ) :
    ∀ x : EuclideanSpace ℝ (Fin p), ‖x‖ ≤ M → |f x - g x| ≤ 3 * δ + 4 * η := by
  have hupper : ∀ y : EuclideanSpace ℝ (Fin p), (∀ i, |y i| ≤ M + 1) → f y ≤ g y + η + δ := by
    intro y hy
    obtain ⟨w, hw0, hw1, hwx, hwg⟩ := hcover y hy
    have hconv := hf.map_sum_le hw0 hw1 (fun v _ ↦ Set.mem_univ v)
    rw [hwx] at hconv
    have hterm : ∀ v ∈ G, w v • f v ≤ w v * (g y + η + δ) := fun v hv ↦ by
      by_cases hwv : w v = 0
      · simp [hwv]
      · have hle : f v ≤ g y + η + δ := by
          linarith [(abs_le.mp (hG v hv)).2, (abs_le.mp (hwg v hv hwv)).2]
        simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left hle (hw0 v hv)
    calc f y ≤ ∑ v ∈ G, w v • f v := hconv
      _ ≤ ∑ v ∈ G, w v * (g y + η + δ) := Finset.sum_le_sum hterm
      _ = g y + η + δ := by rw [← Finset.sum_mul, hw1, one_mul]
  intro x hx
  have hfx_le : f x ≤ g x + η + δ := hupper x fun i ↦
    le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) (by linarith)
  obtain ⟨v₀, hv₀G, hybox, hgv₀, hgy⟩ := hrefl x hx
  set y : EuclideanSpace ℝ (Fin p) := 2 • v₀ - x
  have hfy_le : f y ≤ g y + η + δ := hupper y hybox
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = v₀ := by ext i; simp [y]; ring
  have hfv₀_le : f v₀ ≤ (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y := by
    have h := hf.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [hmid] at h; simpa [smul_eq_mul] using h
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hgv₀).1, (abs_le.mp hgy).2, (abs_le.mp (hG v₀ hv₀G)).1]

private lemma norm_le_of_coord_abs_le {p : ℕ} {x : EuclideanSpace ℝ (Fin p)} {s : ℝ}
    (hs : 0 ≤ s) (hx : ∀ i : Fin p, |x i| ≤ s) : ‖x‖ ≤ ((p : ℝ) + 1) * s := by
  have hsq : ‖x‖ ^ 2 ≤ (((p : ℝ) + 1) * s) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin p, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin p, s ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x i), hx i]) (hx i)
      _ = (p : ℝ) * s ^ 2 := by simp
      _ ≤ (((p : ℝ) + 1) * s) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) p]) (sq_nonneg s)
  nlinarith [norm_nonneg x, mul_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1) hs]

private lemma multilinear_box_convex_comb {p : ℕ} (a b t : Fin p → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (corner : (Fin p → Bool) → EuclideanSpace ℝ (Fin p))
    (hcorner : ∀ c i, (corner c) i = if c i then b i else a i) :
    let w : (Fin p → Bool) → ℝ := fun c ↦ ∏ i : Fin p, if c i then t i else 1 - t i
    (∀ c, 0 ≤ w c) ∧ (∑ c : Fin p → Bool, w c = 1) ∧
      ∀ j : Fin p, (∑ c : Fin p → Bool, w c • corner c) j = (1 - t j) * a j + t j * b j := by
  intro w
  refine ⟨fun c ↦ Finset.prod_nonneg fun i _ ↦ ?_, ?_, ?_⟩
  · cases c i <;> simp [ht0 i, sub_nonneg.mpr (ht1 i)]
  · calc ∑ c : Fin p → Bool, ∏ i : Fin p, (if c i = true then t i else 1 - t i)
        = ∏ i : Fin p, ∑ q : Bool, (if q = true then t i else 1 - t i) :=
          (Fintype.prod_sum fun i q ↦ if q = true then t i else 1 - t i).symm
      _ = 1 := Finset.prod_eq_one fun i _ ↦ by simp
  · intro j
    have hcoord : (∑ c : Fin p → Bool, w c • corner c) j =
        ∑ c : Fin p → Bool, w c * (corner c) j := by
      change (WithLp.ofLp (∑ c : Fin p → Bool, w c • corner c)) j = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    rw [hcoord]
    let gfun : Fin p → Bool → ℝ := fun i q ↦
      if i = j then (if q = true then t i else 1 - t i) * (if q = true then b i else a i)
      else (if q = true then t i else 1 - t i)
    have hrew : ∀ c : Fin p → Bool, w c * (corner c) j = ∏ i : Fin p, gfun i (c i) := fun c ↦ by
      rw [hcorner c j]; simp only [w]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ gfun i (c i)) (Finset.mem_univ j)]
      have herase : ∏ i ∈ Finset.univ.erase j, gfun i (c i) =
          ∏ i ∈ Finset.univ.erase j, (if c i = true then t i else 1 - t i) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [gfun, Finset.ne_of_mem_erase hi]
      rw [herase]; simp only [gfun, ↓reduceIte]; ring
    simp_rw [hrew]
    rw [(Fintype.prod_sum gfun).symm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hother : ∏ i ∈ Finset.univ.erase j, ∑ q : Bool, gfun i q = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [gfun, Finset.ne_of_mem_erase hi]
    rw [hother, mul_one]; simp [gfun]; ring

/-- Given a continuous function `g : EuclideanSpace ℝ (Fin p) → ℝ`, radius `M ≥ 0`, and tolerance
`ε > 0`, there exist a finite grid `G` and tolerance `δ > 0` (depending only on `p, g, M, ε`) such
that every convex function `f` agreeing with `g` within `δ` on `G` agrees with `g` within `ε`
uniformly on the closed ball `‖x‖ ≤ M`. -/
theorem exists_finset_convex_uniform_bound {p : ℕ}
    {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : Continuous g)
    {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Finset (EuclideanSpace ℝ (Fin p))) (δ : ℝ), 0 < δ ∧
      ∀ {f : EuclideanSpace ℝ (Fin p) → ℝ}, ConvexOn ℝ Set.univ f →
        (∀ v ∈ G, |f v - g v| ≤ δ) →
        ∀ x : EuclideanSpace ℝ (Fin p), ‖x‖ ≤ M → |f x - g x| ≤ ε := by
  set R : ℝ := M + 2; have hR_pos : 0 < R := by linarith
  set K : Set (EuclideanSpace ℝ (Fin p)) := Metric.closedBall 0 (((p : ℝ) + 1) * R)
  have hK_unif := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p))
    (((p : ℝ) + 1) * R)).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp hK_unif (ε / 8) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * R) (((p : ℝ) + 1) * (2 * R) / ρ + 1))
  have hN_gt_2R : 2 * R < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN_gt_ρ : ((p : ℝ) + 1) * (2 * R) / ρ + 1 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hN_pos_real : (0 : ℝ) < N := by linarith
  have hN_pos : 0 < N := by exact_mod_cast hN_pos_real
  set h : ℝ := R / N; have hh_pos : 0 < h := div_pos hR_pos hN_pos_real
  have h2Nh : (2 * N : ℝ) * h = 2 * R := by simp only [h]; field_simp
  have h2h_le_one : 2 * h ≤ 1 := by
    rw [show 2 * h = (2 * R) / N by ring]; exact (div_le_one hN_pos_real).mpr hN_gt_2R.le
  have h2h_lt_ρ : ((p : ℝ) + 1) * (2 * h) < ρ := by
    have h2 : ((p : ℝ) + 1) * (2 * R) < (N : ℝ) * ρ := (div_lt_iff₀ hρ_pos).mp (by linarith)
    rw [show ((p : ℝ) + 1) * (2 * h) = (((p : ℝ) + 1) * (2 * R)) / (N : ℝ) by simp only [h]; ring,
      div_lt_iff₀ hN_pos_real]; linarith
  let gridPt : (Fin p → Fin (2 * N + 1)) → EuclideanSpace ℝ (Fin p) :=
    fun k ↦ (EuclideanSpace.equiv (Fin p) ℝ).symm (fun i ↦ -R + (k i : ℝ) * h)
  let G : Finset (EuclideanSpace ℝ (Fin p)) := Finset.univ.image gridPt
  have hgridR : ∀ k i, |(gridPt k) i| ≤ R := fun k i ↦ by
    change |-R + ((k i : ℕ) : ℝ) * h| ≤ R
    have hk : ((k i : ℕ) : ℝ) ≤ (2 * N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (k i).isLt
    rw [abs_le]
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (k i : ℕ), hh_pos],
      by nlinarith [mul_le_mul_of_nonneg_right hk hh_pos.le]⟩
  have hg_close : ∀ x y : EuclideanSpace ℝ (Fin p),
      (∀ i, |x i| ≤ R) → (∀ i, |y i| ≤ R) → (∀ i, |x i - y i| ≤ 2 * h) →
      |g x - g y| ≤ ε / 8 := fun x y hx hy hxy ↦ by
    have hmem : ∀ z : EuclideanSpace ℝ (Fin p), (∀ i, |z i| ≤ R) → z ∈ K := fun z hz ↦ by
      simpa [K, Metric.mem_closedBall, dist_zero_right] using norm_le_of_coord_abs_le hR_pos.le hz
    have hdist : dist x y < ρ := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt
        (norm_le_of_coord_abs_le (by positivity) fun i ↦ by simpa using hxy i) h2h_lt_ρ
    exact le_of_lt (by simpa [Real.dist_eq] using hρ x (hmem x hx) y (hmem y hy) hdist)
  have hcell : ∀ x : EuclideanSpace ℝ (Fin p), (∀ i, |x i| ≤ R) →
      ∃ m : Fin p → ℕ, (∀ i, m i + 1 < 2 * N + 1) ∧
        ∀ i, -R + (m i : ℝ) * h ≤ x i ∧ x i ≤ -R + ((m i + 1 : ℕ) : ℝ) * h := fun x hx ↦ by
    refine ⟨fun i ↦ min (Nat.floor ((x i + R) / h)) (2 * N - 1), fun i ↦ by
      dsimp only; have := min_le_right (Nat.floor ((x i + R) / h)) (2 * N - 1); omega, fun i ↦ ?_⟩
    dsimp only; set u : ℝ := (x i + R) / h
    have hu0 : 0 ≤ u := div_nonneg (by linarith [(abs_le.mp (hx i)).1]) hh_pos.le
    have hu2N : u ≤ (2 * N : ℝ) := (div_le_iff₀ hh_pos).mpr (by linarith [(abs_le.mp (hx i)).2])
    by_cases hfl : Nat.floor u ≤ 2 * N - 1
    · rw [min_eq_left hfl]
      have h1' := (le_div_iff₀ hh_pos).mp (Nat.floor_le hu0)
      have h2' := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one u)
      push_cast; constructor <;> linarith
    · push Not at hfl; rw [min_eq_right hfl.le]
      have hu_eq : u = (2 * N : ℝ) :=
        le_antisymm hu2N (le_trans (by exact_mod_cast (by omega : 2 * N ≤ Nat.floor u))
          (Nat.floor_le hu0))
      have hsub : (2 * N - 1 : ℕ) + 1 = 2 * N := by omega
      have hx_eq : x i = R := by linarith [(div_eq_iff hh_pos.ne').mp hu_eq]
      have hcast1 : ((2 * N - 1 : ℕ) : ℝ) + 1 = (2 * N : ℝ) := by exact_mod_cast hsub
      have hprev : ((2 * N - 1 : ℕ) : ℝ) * h = 2 * R - h := by nlinarith
      rw [hsub]; push_cast; constructor <;> linarith
  refine ⟨G, ε / 8, by positivity, fun {f} hf hG x hx ↦ ?_⟩
  have hbound := convex_uniform_bound_of_finset hf (by positivity : (0 : ℝ) ≤ ε / 8)
    (by positivity : (0 : ℝ) ≤ ε / 8) (M := M) (G := G) (g := g) ?_ ?_ hG x hx
  · linarith
  · intro y hy
    have hyR : ∀ i, |y i| ≤ R := fun i ↦ by linarith [hy i]
    obtain ⟨m, hm_lt, hm_box⟩ := hcell y hyR
    let a : Fin p → ℝ := fun i ↦ -R + (m i : ℝ) * h
    let b : Fin p → ℝ := fun i ↦ -R + ((m i + 1 : ℕ) : ℝ) * h
    let t : Fin p → ℝ := fun i ↦ (y i - a i) / h
    have hba : ∀ i, b i - a i = h := fun i ↦ by simp only [a, b]; push_cast; ring
    have ht0 : ∀ i, 0 ≤ t i := fun i ↦ div_nonneg (by linarith [(hm_box i).1]) hh_pos.le
    have ht1 : ∀ i, t i ≤ 1 := fun i ↦ (div_le_one hh_pos).mpr (by linarith [(hm_box i).2, hba i])
    let cIdx : (Fin p → Bool) → (Fin p → Fin (2 * N + 1)) :=
      fun c i ↦ if c i then ⟨m i + 1, hm_lt i⟩ else ⟨m i, Nat.lt_of_succ_lt (hm_lt i)⟩
    let corner : (Fin p → Bool) → EuclideanSpace ℝ (Fin p) := fun c ↦ gridPt (cIdx c)
    have hca : ∀ c i, (corner c) i = if c i then b i else a i := fun c i ↦ by
      change -R + ((cIdx c i : ℕ) : ℝ) * h = _; cases hc : c i <;> simp [cIdx, hc, a, b]
    have hcm : ∀ c, corner c ∈ G := fun c ↦ Finset.mem_image.mpr ⟨cIdx c, Finset.mem_univ _, rfl⟩
    have hcomb := multilinear_box_convex_comb a b t ht0 ht1 corner hca
    set wC : (Fin p → Bool) → ℝ := fun c ↦ ∏ i : Fin p, if c i then t i else 1 - t i
    refine ⟨fun v ↦ ∑ c ∈ Finset.univ.filter (fun c ↦ corner c = v), wC c,
      fun _ _ ↦ Finset.sum_nonneg fun c _ ↦ hcomb.1 c,
      by rw [Finset.sum_fiberwise_of_maps_to (fun c _ ↦ hcm c)]; exact hcomb.2.1, ?_, ?_⟩
    · have hsum : ∑ v ∈ G, (∑ c ∈ Finset.univ.filter (fun c ↦ corner c = v), wC c) • v =
          ∑ c : Fin p → Bool, wC c • corner c := by
        calc _ = ∑ v ∈ G, ∑ c ∈ Finset.univ.filter (fun c ↦ corner c = v), wC c • corner c :=
              Finset.sum_congr rfl fun v _ ↦ by
                rw [Finset.sum_smul]
                exact Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
          _ = _ := Finset.sum_fiberwise_of_maps_to (fun c _ ↦ hcm c) _
      rw [hsum]; ext j; rw [hcomb.2.2 j]
      have : (1 - t j) * a j + t j * b j = a j + t j * (b j - a j) := by ring
      rw [this, hba j]; simp only [t]; field_simp [hh_pos.ne']; ring
    · intro v _ hwv
      obtain ⟨c, hc⟩ : (Finset.univ.filter (fun c ↦ corner c = v)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hwv
      rw [← (Finset.mem_filter.mp hc).2]
      refine hg_close (corner c) y (hgridR (cIdx c)) hyR fun i ↦ ?_
      rw [hca c i]
      cases c i
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [abs_le]
        constructor <;> linarith [(hm_box i).1, (hm_box i).2, hba i, hh_pos]
      · simp only [↓reduceIte]; rw [abs_le]
        constructor <;> linarith [(hm_box i).1, (hm_box i).2, hba i, hh_pos]
  · intro y hy
    have hyM : ∀ i, |y i| ≤ M := fun i ↦
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i) hy
    have hyR : ∀ i, |y i| ≤ R := fun i ↦ by linarith [hyM i]
    obtain ⟨m, hm_lt, hm_box⟩ := hcell y hyR
    let k₀ : Fin p → Fin (2 * N + 1) := fun i ↦ ⟨m i, Nat.lt_of_succ_lt (hm_lt i)⟩
    let v₀ : EuclideanSpace ℝ (Fin p) := gridPt k₀
    have hv₀_close : ∀ i, |v₀ i - y i| ≤ h := fun i ↦ by
      have h1 : v₀ i ≤ y i := (hm_box i).1
      have h2 : y i ≤ v₀ i + h := by
        have := (hm_box i).2; change y i ≤ -R + ((m i + 1 : ℕ) : ℝ) * h at this
        change y i ≤ (-R + (m i : ℝ) * h) + h; push_cast at this; linarith
      rw [abs_le]; constructor <;> linarith
    have hrefl_close : ∀ i, |(2 • v₀ - y) i - y i| ≤ 2 * h := fun i ↦ by
      rw [show (2 • v₀ - y) i - y i = 2 * (v₀ i - y i) by simp; ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hv₀_close i]
    have hrefl_box : ∀ i, |(2 • v₀ - y) i| ≤ M + 1 := fun i ↦ by
      have htri := abs_add_le ((2 • v₀ - y) i - y i) (y i)
      rw [sub_add_cancel] at htri; linarith [hrefl_close i, hyM i, h2h_le_one]
    refine ⟨v₀, Finset.mem_image.mpr ⟨k₀, Finset.mem_univ _, rfl⟩, hrefl_box,
      hg_close v₀ y (hgridR k₀) hyR (fun i ↦ by linarith [hv₀_close i, hh_pos]),
      hg_close (2 • v₀ - y) y (fun i ↦ by linarith [hrefl_box i]) hyR hrefl_close⟩

/-- Rockafellar's deterministic convexity theorem: pointwise convergence of convex functions on
`EuclideanSpace ℝ (Fin p)` to a continuous limit implies uniform convergence on closed balls. -/
theorem convex_tendsto_uniform_on_closedBall {p : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin p) → ℝ} {g : EuclideanSpace ℝ (Fin p) → ℝ}
    (hconv : ∀ n, ConvexOn ℝ Set.univ (f n)) (hg : Continuous g)
    (hpt : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : EuclideanSpace ℝ (Fin p), ‖x‖ ≤ M → |f n x - g x| ≤ ε := by
  obtain ⟨G, δ, hδ, hG⟩ := exists_finset_convex_uniform_bound hg hM hε
  have hev : ∀ v ∈ G, ∀ᶠ n in atTop, |f n v - g v| ≤ δ := fun v _ ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpt v) δ hδ
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ le_of_lt (by simpa [Real.dist_eq] using hN n hn)⟩
  filter_upwards [(Filter.eventually_all_finset G).mpr hev] with n hn
  exact hG (hconv n) hn

/-! ### Part 2: Pollard's Convexity Lemma -/

/-- **Pollard's Convexity Lemma**: pointwise convergence in probability of convex random functions
on `EuclideanSpace ℝ (Fin p)` to a continuous deterministic limit `g` implies uniform convergence
in probability on every closed ball `‖x‖ ≤ M`. -/
theorem convex_tendstoInMeasure_uniform_on_closedBall
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {p : ℕ}
    {F : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ} {g : EuclideanSpace ℝ (Fin p) → ℝ}
    (hconv : ∀ n ω, ConvexOn ℝ Set.univ (F n ω)) (hg : Continuous g)
    (hpt : ∀ x, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε < |F n ω x - g x|}) atTop (𝓝 0))
    {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ∃ x, ‖x‖ ≤ M ∧ ε < |F n ω x - g x|}) atTop (𝓝 0) := by
  obtain ⟨G, δ, hδ, hG⟩ := exists_finset_convex_uniform_bound hg hM hε
  have hsum : Tendsto (fun n ↦ ∑ v ∈ G, P.real {ω | δ < |F n ω v - g v|}) atTop (𝓝 0) := by
    clear hG
    induction G using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      simp only [Finset.sum_cons]; simpa only [zero_add] using (hpt a δ hδ).add ih
  refine squeeze_zero (g := fun n ↦ ∑ v ∈ G, P.real {ω | δ < |F n ω v - g v|})
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  have hsub : {ω | ∃ x, ‖x‖ ≤ M ∧ ε < |F n ω x - g x|} ⊆
      ⋃ v ∈ G, {ω | δ < |F n ω v - g v|} := by
    intro ω ⟨x, hxM, hxε⟩; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra hnone; push Not at hnone; linarith [hG (hconv n ω) hnone x hxM]
  exact le_trans (measureReal_mono hsub (measure_ne_top P _)) (measureReal_biUnion_finset_le G _)

private lemma convexOn_inner_right {p : ℕ} (w : EuclideanSpace ℝ (Fin p)) :
    ConvexOn ℝ Set.univ (fun δ : EuclideanSpace ℝ (Fin p) ↦ ⟪δ, w⟫_ℝ) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [inner_add_left, real_inner_smul_left, smul_eq_mul, le_refl]⟩

/-- Pollard's Convexity Lemma for locally asymptotically quadratic convex objectives: pointwise
convergence in probability of `Z_n(δ)` to `-⟪δ, W_n⟫ + (1/2) ⟪δ, A δ⟫` implies uniform convergence
in probability on every closed ball `‖δ‖ ≤ M`. -/
theorem convex_quadratic_lan_uniform_on_closedBall
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {p : ℕ}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {A : Matrix (Fin p) (Fin p) ℝ}
    (hconv : ∀ n ω, ConvexOn ℝ Set.univ (Z n ω))
    (hpt : ∀ δ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω |
        ε < |Z n ω δ - (-⟪δ, W n ω⟫_ℝ + (1 / 2) * ⟪δ, A.toEuclideanLin δ⟫_ℝ)|})
        atTop (𝓝 0))
    {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ∃ δ, ‖δ‖ ≤ M ∧
      ε < |Z n ω δ - (-⟪δ, W n ω⟫_ℝ + (1 / 2) * ⟪δ, A.toEuclideanLin δ⟫_ℝ)|})
      atTop (𝓝 0) := by
  let F : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ := fun n ω δ ↦ Z n ω δ + ⟪δ, W n ω⟫_ℝ
  let g : EuclideanSpace ℝ (Fin p) → ℝ := fun δ ↦ (1 / 2 : ℝ) * ⟪δ, A.toEuclideanLin δ⟫_ℝ
  have hg : Continuous g := continuous_const.mul
    (continuous_id.inner (LinearMap.continuous_of_finiteDimensional A.toEuclideanLin))
  have hdiff : ∀ n ω δ,
      F n ω δ - g δ = Z n ω δ - (-⟪δ, W n ω⟫_ℝ + (1 / 2) * ⟪δ, A.toEuclideanLin δ⟫_ℝ) :=
    fun _ _ _ ↦ by simp only [F, g]; ring
  have hres := convex_tendstoInMeasure_uniform_on_closedBall (P := P) (F := F) (g := g)
    (fun n ω ↦ (hconv n ω).add (convexOn_inner_right (W n ω))) hg
    (fun δ η hη ↦ by simpa only [hdiff] using hpt δ η hη) hM hε
  simpa only [hdiff] using hres

private lemma tendsto_zero_of_nonneg_eventually_le {u : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n)
    (hle : ∀ γ : ℝ, 0 < γ → ∀ᶠ n in atTop, u n ≤ γ) : Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro γ hγ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hle (γ / 2) (by positivity))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu0 n)]; linarith [hN n hn]

private lemma eventually_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Set Ω} (ht : Tendsto (fun n ↦ P.real (E n)) atTop (𝓝 0)) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n in atTop, P.real (E n) ≤ γ := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht γ hγ
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt; exact hlt.le

/-- Evaluating a locally asymptotically quadratic convex process along any tight sequence `θ_n`
yields convergence in probability of the quadratic approximation error to `0`. -/
theorem convex_lan_eval_at_tight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {p : ℕ}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {A : Matrix (Fin p) (Fin p) ℝ}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hconv : ∀ n ω, ConvexOn ℝ Set.univ (Z n ω))
    (hpt : ∀ δ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω |
        ε < |Z n ω δ - (-⟪δ, W n ω⟫_ℝ + (1 / 2) * ⟪δ, A.toEuclideanLin δ⟫_ℝ)|})
        atTop (𝓝 0))
    (hθ : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.real {ω | M < ‖θ n ω‖} ≤ γ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω |
      ε < |Z n ω (θ n ω) -
        (-⟪θ n ω, W n ω⟫_ℝ + (1 / 2) * ⟪θ n ω, A.toEuclideanLin (θ n ω)⟫_ℝ)|})
      atTop (𝓝 0) := by
  refine tendsto_zero_of_nonneg_eventually_le (fun _ ↦ measureReal_nonneg) fun γ hγ ↦ ?_
  obtain ⟨M, hM, hM_ev⟩ := hθ (γ / 2) (by positivity)
  have hunif_ev := eventually_measureReal_le
    (convex_quadratic_lan_uniform_on_closedBall hconv hpt hM.le hε) (by positivity : 0 < γ / 2)
  filter_upwards [hM_ev, hunif_ev] with n h1 h2
  have hsub :
      {ω | ε < |Z n ω (θ n ω) -
        (-⟪θ n ω, W n ω⟫_ℝ + (1 / 2) * ⟪θ n ω, A.toEuclideanLin (θ n ω)⟫_ℝ)|} ⊆
      {ω | M < ‖θ n ω‖} ∪ {ω | ∃ δ, ‖δ‖ ≤ M ∧
        ε < |Z n ω δ - (-⟪δ, W n ω⟫_ℝ + (1 / 2) * ⟪δ, A.toEuclideanLin δ⟫_ℝ)|} := fun ω hω ↦
    if hnorm : M < ‖θ n ω‖ then Or.inl hnorm else Or.inr ⟨θ n ω, le_of_not_gt hnorm, hω⟩
  linarith [measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P) {ω | M < ‖θ n ω‖}
    {ω | ∃ δ, ‖δ‖ ≤ M ∧ ε < |Z n ω δ - (-⟪δ, W n ω⟫_ℝ + (1 / 2) * ⟪δ, A.toEuclideanLin δ⟫_ℝ)|}]

/-! ### Part 3: Hjort--Pollard Convex Argmin Representation Theorem -/

private lemma posDef_toEuclideanLin_inv_mul {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (w : EuclideanSpace ℝ (Fin p)) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin w) = w := by
  have hmul : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  ext i; change (A.mulVec (A⁻¹.mulVec w.ofLp)) i = w.ofLp i
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

private lemma posDef_inner_symm {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  have hadj : A.toEuclideanLin.adjoint = A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.isHermitian.eq]
  calc ⟪u, A.toEuclideanLin v⟫_ℝ
      = ⟪A.toEuclideanLin.adjoint u, v⟫_ℝ :=
        (LinearMap.adjoint_inner_left A.toEuclideanLin v u).symm
    _ = ⟪A.toEuclideanLin u, v⟫_ℝ := by rw [hadj]

private lemma posDef_inner_pos {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ (Fin p)} (hv : v ≠ 0) : 0 < ⟪v, A.toEuclideanLin v⟫_ℝ := by
  have hEq : ⟪v, A.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ A.mulVec v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [hEq]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 fun h0 ↦ hv (by ext i; exact congr_fun h0 i)

private lemma posDef_inner_nonneg {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ (Fin p)) : 0 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ :=
  if hv : v = 0 then by simp [hv] else (posDef_inner_pos hA hv).le

private lemma quadratic_sub_argmin {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (w δ : EuclideanSpace ℝ (Fin p)) :
    let δStar := A⁻¹.toEuclideanLin w
    let Q := fun u : EuclideanSpace ℝ (Fin p) ↦
      -⟪u, w⟫_ℝ + (1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ
    Q δ - Q δStar = (1 / 2 : ℝ) * ⟪δ - δStar, A.toEuclideanLin (δ - δStar)⟫_ℝ := by
  intro δStar Q; set d := δ - δStar
  have hδ : δ = δStar + d := by simp [d]
  have hAstar : A.toEuclideanLin δStar = w := posDef_toEuclideanLin_inv_mul hA w
  have hsymm : ⟪δStar, A.toEuclideanLin d⟫_ℝ = ⟪d, w⟫_ℝ := by
    rw [posDef_inner_symm hA, hAstar, real_inner_comm]
  have h1 : ⟪δ, w⟫_ℝ = ⟪δStar, w⟫_ℝ + ⟪d, w⟫_ℝ := by rw [hδ, inner_add_left]
  have h2 : ⟪δ, A.toEuclideanLin δ⟫_ℝ =
      ⟪δStar, w⟫_ℝ + 2 * ⟪d, w⟫_ℝ + ⟪d, A.toEuclideanLin d⟫_ℝ := by
    rw [hδ, map_add, inner_add_left, inner_add_right, inner_add_right, hAstar, hsymm]; ring
  simp only [Q]; rw [h1, h2, hAstar]; ring

private lemma posDef_exists_coercivity {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ v : EuclideanSpace ℝ (Fin p),
      lam * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨1, by norm_num, fun v ↦ by simp [Subsingleton.elim v 0]⟩
  · have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1).Nonempty :=
      ⟨EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ), by simp [PiLp.norm_single]⟩
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin p) ↦ ⟪v, A.toEuclideanLin v⟫_ℝ) :=
      continuous_id.inner (LinearMap.continuous_of_finiteDimensional A.toEuclideanLin)
    obtain ⟨v₀, hv₀S, hv₀min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).exists_isMinOn
      hS_ne hcont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      have : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere] using hv₀S
      rw [h0, norm_zero] at this; norm_num at this
    refine ⟨⟪v₀, A.toEuclideanLin v₀⟫_ℝ, posDef_inner_pos hA hv₀_ne, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set u : EuclideanSpace ℝ (Fin p) := ‖v‖⁻¹ • v
      have hle : ⟪v₀, A.toEuclideanLin v₀⟫_ℝ ≤ (‖v‖ ^ 2)⁻¹ * ⟪v, A.toEuclideanLin v⟫_ℝ := by
        calc ⟪v₀, A.toEuclideanLin v₀⟫_ℝ ≤ ⟪u, A.toEuclideanLin u⟫_ℝ :=
              hv₀min (by simp [u, norm_smul, hvn.ne'])
          _ = (‖v‖ ^ 2)⁻¹ * ⟪v, A.toEuclideanLin v⟫_ℝ := by
              simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hvn
      have hmul := mul_le_mul_of_nonneg_right hle hsq_pos.le
      have : (‖v‖ ^ 2)⁻¹ * ⟪v, A.toEuclideanLin v⟫_ℝ * ‖v‖ ^ 2 = ⟪v, A.toEuclideanLin v⟫_ℝ := by
        field_simp [hsq_pos.ne']
      linarith

/-- Deterministic radial convexity bound around the minimizer `δStar = A⁻¹ w` of the strictly
convex quadratic form `Q(δ) = -⟪δ, w⟫ + (1/2) ⟪δ, A δ⟫`. If a convex function `Z` satisfies
`Z(δHat) ≤ Z(δStar) + r` (`r ≥ 0`) and approximates `Q` closely enough on the sphere
`‖δ - δStar‖ = η` and at `δStar`, then `‖δHat - δStar‖ ≤ η`. -/
theorem norm_sub_le_of_convex_quadratic_approx {p : ℕ}
    {Z : EuclideanSpace ℝ (Fin p) → ℝ} (hZ : ConvexOn ℝ Set.univ Z)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    {w δHat : EuclideanSpace ℝ (Fin p)} {η lam r : ℝ} (hη : 0 < η) (hr : 0 ≤ r)
    (hlam : ∀ v : EuclideanSpace ℝ (Fin p), lam * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ)
    (hmin : Z δHat ≤ Z (A⁻¹.toEuclideanLin w) + r)
    (happrox : ∀ δ : EuclideanSpace ℝ (Fin p), ‖δ - A⁻¹.toEuclideanLin w‖ = η →
      |Z δ - (-⟪δ, w⟫_ℝ + (1 / 2) * ⟪δ, A.toEuclideanLin δ⟫_ℝ)| +
      |Z (A⁻¹.toEuclideanLin w) -
        (-⟪A⁻¹.toEuclideanLin w, w⟫_ℝ +
          (1 / 2) * ⟪A⁻¹.toEuclideanLin w, A.toEuclideanLin (A⁻¹.toEuclideanLin w)⟫_ℝ)| + r <
        (1 / 2) * lam * η ^ 2) :
    ‖δHat - A⁻¹.toEuclideanLin w‖ ≤ η := by
  set δStar : EuclideanSpace ℝ (Fin p) := A⁻¹.toEuclideanLin w
  set Q : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun u ↦ -⟪u, w⟫_ℝ + (1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ
  by_contra hgt; push Not at hgt
  set dnorm : ℝ := ‖δHat - δStar‖
  have hdnorm_pos : 0 < dnorm := lt_trans hη hgt
  set t : ℝ := η / dnorm
  have ht_pos : 0 < t := div_pos hη hdnorm_pos
  have ht_lt_one : t < 1 := (div_lt_one hdnorm_pos).mpr hgt
  set δ : EuclideanSpace ℝ (Fin p) := (1 - t) • δStar + t • δHat
  have hδ_norm : ‖δ - δStar‖ = η := by
    have hsub : δ - δStar = t • (δHat - δStar) := by simp only [δ]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact div_mul_cancel₀ η hdnorm_pos.ne'
  have hZδ_le : Z δ ≤ Z δStar + r := by
    have hconv := hZ.2 (Set.mem_univ δStar) (Set.mem_univ δHat)
      (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
    have htr : t * r ≤ r := mul_le_of_le_one_left hr ht_lt_one.le
    have htmin : t * Z δHat ≤ t * (Z δStar + r) := mul_le_mul_of_nonneg_left hmin ht_pos.le
    simp only [smul_eq_mul] at hconv; linarith
  have hQlow : (1 / 2 : ℝ) * lam * η ^ 2 ≤ Q δ - Q δStar := by
    rw [quadratic_sub_argmin hA w δ, ← hδ_norm]; linarith [hlam (δ - δStar)]
  linarith [neg_le_abs (Z δ - Q δ), le_abs_self (Z δStar - Q δStar), happrox δ hδ_norm]

/-- **Hjort--Pollard Convex Argmin Representation Theorem**: if convex random functions `Z_n`
satisfy pointwise quadratic LAN with tight linear term `W_n` and positive-definite Hessian `A`,
and `δHat_n` is an `o_P(1)`-approximate minimizer relative to `A⁻¹ W_n`, then:
1. `δHat_n - A⁻¹ W_n →_P 0` (Bahadur--Kiefer representation), and
2. the quadratic LAN approximation error at `δHat_n` converges to `0` in probability. -/
theorem convex_argmin_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {p : ℕ}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {A : Matrix (Fin p) (Fin p) ℝ}
    {δHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {r : ℕ → Ω → ℝ}
    (hconv : ∀ n ω, ConvexOn ℝ Set.univ (Z n ω))
    (hW : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.real {ω | M < ‖W n ω‖} ≤ γ)
    (hA : A.PosDef) (hr_nonneg : ∀ n ω, 0 ≤ r n ω)
    (hr_lim : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε < r n ω}) atTop (𝓝 0))
    (hmin : ∀ n ω, Z n ω (δHat n ω) ≤ Z n ω (A⁻¹.toEuclideanLin (W n ω)) + r n ω)
    (hpt : ∀ δ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω |
        ε < |Z n ω δ - (-⟪δ, W n ω⟫_ℝ + (1 / 2) * ⟪δ, A.toEuclideanLin δ⟫_ℝ)|})
        atTop (𝓝 0)) :
    (∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ P.real {ω | η < ‖δHat n ω - A⁻¹.toEuclideanLin (W n ω)‖}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω |
        ε < |Z n ω (δHat n ω) -
          (-⟪δHat n ω, W n ω⟫_ℝ +
            (1 / 2) * ⟪δHat n ω, A.toEuclideanLin (δHat n ω)⟫_ℝ)|}) atTop (𝓝 0)) := by
  obtain ⟨lam, hlam_pos, hlam⟩ := posDef_exists_coercivity hA
  let Tinv := A⁻¹.toEuclideanLin.toContinuousLinearMap
  set C : ℝ := ‖Tinv‖
  have hC_nonneg : 0 ≤ C := norm_nonneg Tinv
  have hTinv : ∀ w : EuclideanSpace ℝ (Fin p), ‖A⁻¹.toEuclideanLin w‖ ≤ C * ‖w‖ := Tinv.le_opNorm
  have hbahadur : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ P.real {ω | η < ‖δHat n ω - A⁻¹.toEuclideanLin (W n ω)‖}) atTop (𝓝 0) := by
    intro η hη
    refine tendsto_zero_of_nonneg_eventually_le (fun _ ↦ measureReal_nonneg) fun γ hγ ↦ ?_
    obtain ⟨M₀, hM₀, hM₀_ev⟩ := hW (γ / 3) (by positivity)
    set M : ℝ := C * M₀ + η
    set c₀ : ℝ := (1 / 2 : ℝ) * lam * η ^ 2
    have hc₀_pos : 0 < c₀ := by positivity
    set ε₀ : ℝ := c₀ / 4
    have hε₀_pos : 0 < ε₀ := by positivity
    have hunif_ev := eventually_measureReal_le
      (convex_quadratic_lan_uniform_on_closedBall hconv hpt (by positivity : 0 ≤ M) hε₀_pos)
      (by positivity : 0 < γ / 3)
    have hr_ev := eventually_measureReal_le (hr_lim ε₀ hε₀_pos) (by positivity : 0 < γ / 3)
    filter_upwards [hM₀_ev, hunif_ev, hr_ev] with n h1 h2 h3
    set E₁ : Set Ω := {ω | M₀ < ‖W n ω‖}
    set E₂ : Set Ω := {ω | ∃ δ, ‖δ‖ ≤ M ∧
      ε₀ < |Z n ω δ - (-⟪δ, W n ω⟫_ℝ + (1 / 2) * ⟪δ, A.toEuclideanLin δ⟫_ℝ)|}
    set E₃ : Set Ω := {ω | ε₀ < r n ω}
    have hsub : {ω | η < ‖δHat n ω - A⁻¹.toEuclideanLin (W n ω)‖} ⊆ (E₁ ∪ E₂) ∪ E₃ := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, not_or, E₁, E₂, E₃, Set.mem_ofPred_eq, not_lt, not_exists,
        not_and] at hnot
      obtain ⟨⟨hWle, hQle⟩, hrle⟩ := hnot
      have hstar_le : ‖A⁻¹.toEuclideanLin (W n ω)‖ ≤ C * M₀ :=
        le_trans (hTinv (W n ω)) (mul_le_mul_of_nonneg_left hWle hC_nonneg)
      have hnorm_le := norm_sub_le_of_convex_quadratic_approx (hconv n ω) hA hη (hr_nonneg n ω)
        hlam (hmin n ω) fun δ hδη ↦ ?_
      · exact not_lt_of_ge hnorm_le hω
      · have htri : ‖δ‖ ≤ ‖δ - A⁻¹.toEuclideanLin (W n ω)‖ + ‖A⁻¹.toEuclideanLin (W n ω)‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (δ - A⁻¹.toEuclideanLin (W n ω)) (A⁻¹.toEuclideanLin (W n ω))
        have h1' := hQle δ (by linarith)
        have h2' := hQle (A⁻¹.toEuclideanLin (W n ω)) (by linarith)
        have h3ε : 3 * ε₀ < (1 / 2 : ℝ) * lam * η ^ 2 := by simp only [ε₀, c₀] at *; linarith
        linarith
    linarith [measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P) E₁ E₂,
      measureReal_union_le (μ := P) (E₁ ∪ E₂) E₃]
  refine ⟨hbahadur, fun ε hε ↦ convex_lan_eval_at_tight hconv hpt ?_ hε⟩
  intro γ hγ
  obtain ⟨M₀, hM₀, hM₀_ev⟩ := hW (γ / 2) (by positivity)
  have hdiff_ev := eventually_measureReal_le (hbahadur 1 one_pos) (by positivity : 0 < γ / 2)
  refine ⟨C * M₀ + 1, by positivity, ?_⟩
  filter_upwards [hM₀_ev, hdiff_ev] with n h1 h2
  have hsub : {ω | C * M₀ + 1 < ‖δHat n ω‖} ⊆
      {ω | M₀ < ‖W n ω‖} ∪ {ω | (1 : ℝ) < ‖δHat n ω - A⁻¹.toEuclideanLin (W n ω)‖} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hnot
    have htri : ‖δHat n ω‖ ≤ ‖δHat n ω - A⁻¹.toEuclideanLin (W n ω)‖ +
        ‖A⁻¹.toEuclideanLin (W n ω)‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (δHat n ω - A⁻¹.toEuclideanLin (W n ω)) (A⁻¹.toEuclideanLin (W n ω))
    have hstar : ‖A⁻¹.toEuclideanLin (W n ω)‖ ≤ C * M₀ :=
      le_trans (hTinv (W n ω)) (mul_le_mul_of_nonneg_left hnot.1 hC_nonneg)
    exact not_lt_of_ge (by linarith : ‖δHat n ω‖ ≤ C * M₀ + 1) hω
  linarith [measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P) {ω | M₀ < ‖W n ω‖}
    {ω | (1 : ℝ) < ‖δHat n ω - A⁻¹.toEuclideanLin (W n ω)‖}]

/-- Exact-minimizer specialization of the Hjort--Pollard Convex Argmin Representation Theorem
(`r = 0`). -/
theorem convex_argmin_tendstoInMeasure_exact
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {p : ℕ}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ}
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {A : Matrix (Fin p) (Fin p) ℝ}
    {δHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hconv : ∀ n ω, ConvexOn ℝ Set.univ (Z n ω))
    (hW : ∀ γ : ℝ, 0 < γ → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.real {ω | M < ‖W n ω‖} ≤ γ)
    (hA : A.PosDef)
    (hmin : ∀ n ω, Z n ω (δHat n ω) ≤ Z n ω (A⁻¹.toEuclideanLin (W n ω)))
    (hpt : ∀ δ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω |
        ε < |Z n ω δ - (-⟪δ, W n ω⟫_ℝ + (1 / 2) * ⟪δ, A.toEuclideanLin δ⟫_ℝ)|})
        atTop (𝓝 0)) :
    (∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ P.real {ω | η < ‖δHat n ω - A⁻¹.toEuclideanLin (W n ω)‖}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω |
        ε < |Z n ω (δHat n ω) -
          (-⟪δHat n ω, W n ω⟫_ℝ +
            (1 / 2) * ⟪δHat n ω, A.toEuclideanLin (δHat n ω)⟫_ℝ)|}) atTop (𝓝 0)) := by
  refine convex_argmin_tendstoInMeasure (r := fun _ _ ↦ 0) hconv hW hA
    (fun _ _ ↦ le_refl 0) (fun ε hε ↦ ?_) (fun n ω ↦ by simpa using hmin n ω) hpt
  simp only [hε.not_gt, Set.ofPred_false, measureReal_empty, tendsto_const_nhds]

/-! ### Part 4: Non-Vacuity Witness -/

private lemma posDef_witness_matrix : (!![(2 : ℝ), 1; 1, 2]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hdot : star x ⬝ᵥ (!![(2 : ℝ), 1; 1, 2]).mulVec x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hdot]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i
    · exact h.1
    · exact h.2
  rcases hne with _ | _ <;> positivity

private lemma convexOn_quadratic_of_posDef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    ConvexOn ℝ Set.univ (fun δ : EuclideanSpace ℝ (Fin p) ↦ ⟪δ, A.toEuclideanLin δ⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsymm : ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
    rw [posDef_inner_symm hA, real_inner_comm]
  have hdiff :
      a * ⟪x, A.toEuclideanLin x⟫_ℝ + b * ⟪y, A.toEuclideanLin y⟫_ℝ -
        ⟪a • x + b • y, A.toEuclideanLin (a • x + b • y)⟫_ℝ =
      a * b * ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ := by
    have ha_eq : a = 1 - b := by linarith
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsymm, ha_eq]; ring
  simp only [smul_eq_mul]
  linarith [mul_nonneg (mul_nonneg ha hb) (posDef_inner_nonneg hA (x - y))]

/-- Non-vacuity witness on `(ℝ, gaussianReal 0 1)` in dimension `p = 2` with the non-diagonal
positive-definite matrix `A = !![2, 1; 1, 2]`, Gaussian random linear tilt `W_n`, and strictly
perturbed convex objectives `Z_n` whose exact minimizers `δHat_n` satisfy all hypotheses of
`convex_argmin_tendstoInMeasure_exact`. -/
private theorem exists_convex_argmin_limit_witness :
    ∃ (Z : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (W : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (δHat : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)),
      let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
      (∀ n ω, ConvexOn ℝ Set.univ (Z n ω)) ∧
      (∀ γ : ℝ, 0 < γ → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.real {ω | M < ‖W n ω‖} ≤ γ) ∧
      A.PosDef ∧ A 0 1 ≠ 0 ∧ (∀ n ω δ, Z n ω (δHat n ω) ≤ Z n ω δ) ∧
      (∀ δ, ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ P.real {ω |
          ε < |Z n ω δ - (-⟪δ, W n ω⟫_ℝ + (1 / 2) * ⟪δ, A.toEuclideanLin δ⟫_ℝ)|})
          atTop (𝓝 0)) := by
  let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 2]
  have hA : A.PosDef := posDef_witness_matrix
  let c : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by positivity
  let W : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ ω ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ω, -ω]
  let Z : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n ω δ ↦ -⟪δ, W n ω⟫_ℝ + ((1 + c n) / 2) * ⟪δ, A.toEuclideanLin δ⟫_ℝ
  let δHat : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ (1 + c n)⁻¹ • A⁻¹.toEuclideanLin (W n ω)
  refine ⟨Z, W, A, δHat, ?_, ?_, hA, by simp [A], ?_, ?_⟩
  · intro n ω
    have hlin : ConvexOn ℝ Set.univ (fun δ : EuclideanSpace ℝ (Fin 2) ↦ -⟪δ, W n ω⟫_ℝ) := by
      simpa [inner_neg_right] using convexOn_inner_right (-(W n ω))
    exact hlin.add (by simpa [smul_eq_mul] using
      (convexOn_quadratic_of_posDef hA).smul (by linarith [hc_pos n]))
  · intro γ hγ
    have hInter : ⋂ k : ℕ, {ω : ℝ | (k : ℝ) < |ω|} = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_lt]; exact exists_nat_ge |ω|
    have htend : Tendsto (fun k : ℕ ↦ P {ω : ℝ | (k : ℝ) < |ω|}) atTop (𝓝 0) := by
      have h := MeasureTheory.tendsto_measure_iInter_atTop
        (s := fun k : ℕ ↦ {ω : ℝ | (k : ℝ) < |ω|})
        (fun k ↦ (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet)
        (fun _ _ hij ω hω ↦ by
          simp only [Set.mem_ofPred_eq] at hω ⊢; exact lt_of_le_of_lt (Nat.cast_le.mpr hij) hω)
        ⟨0, measure_ne_top P _⟩
      rw [hInter, measure_empty] at h; exact h
    have htend_real : Tendsto (fun k : ℕ ↦ P.real {ω : ℝ | (k : ℝ) < |ω|}) atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp htend
      rw [ENNReal.toReal_zero] at h; exact h
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend_real γ hγ
    have hK_le : P.real {ω : ℝ | (K : ℝ) < |ω|} ≤ γ := by
      have hlt := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt; exact hlt.le
    refine ⟨2 * ((K : ℝ) + 1), by positivity, Eventually.of_forall fun n ↦
      le_trans (measureReal_mono fun ω hω ↦ ?_) hK_le⟩
    have hWnorm : ‖W n ω‖ ≤ 2 * |ω| := by
      have hsq : ‖W n ω‖ ^ 2 ≤ (2 * |ω|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [W, Fin.sum_univ_two, Real.norm_eq_abs]
        nlinarith [sq_abs ω, sq_nonneg ω]
      nlinarith [norm_nonneg (W n ω), abs_nonneg ω]
    simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  · intro n ω δ
    have h1c : 0 < 1 + c n := by linarith [hc_pos n]
    have hscale : ∀ u : EuclideanSpace ℝ (Fin 2), Z n ω u = (1 + c n) *
        (-⟪u, (1 + c n)⁻¹ • W n ω⟫_ℝ + (1 / 2 : ℝ) * ⟪u, A.toEuclideanLin u⟫_ℝ) := fun u ↦ by
      simp only [Z, real_inner_smul_right]; field_simp [h1c.ne']
    rw [hscale (δHat n ω), hscale δ]
    refine mul_le_mul_of_nonneg_left ?_ h1c.le
    have hdiff := quadratic_sub_argmin hA ((1 + c n)⁻¹ • W n ω) δ
    rw [show A⁻¹.toEuclideanLin ((1 + c n)⁻¹ • W n ω) = δHat n ω by simp [δHat, map_smul]] at hdiff
    linarith [posDef_inner_nonneg hA (δ - δHat n ω)]
  · intro δ ε hε
    set q : ℝ := (1 / 2 : ℝ) * |⟪δ, A.toEuclideanLin δ⟫_ℝ|
    obtain ⟨N, hN⟩ := exists_nat_gt (q / ε)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hsmall : c n * q ≤ ε := by
      have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      have hqlt : q < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp (by linarith)
      simp only [c]; rw [one_div, inv_mul_eq_div]
      exact le_of_lt ((div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith))
    have hempty : {ω : ℝ | ε < |Z n ω δ - (-⟪δ, W n ω⟫_ℝ +
        (1 / 2) * ⟪δ, A.toEuclideanLin δ⟫_ℝ)|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, Z] at hω
      have hrew : -⟪δ, W n ω⟫_ℝ + (1 + c n) / 2 * ⟪δ, A.toEuclideanLin δ⟫_ℝ -
          (-⟪δ, W n ω⟫_ℝ + 1 / 2 * ⟪δ, A.toEuclideanLin δ⟫_ℝ) =
          c n * ((1 / 2 : ℝ) * ⟪δ, A.toEuclideanLin δ⟫_ℝ) := by ring
      rw [hrew, abs_mul, abs_of_pos (hc_pos n), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hω
      simp only [q] at hsmall; linarith
    rw [hempty, measureReal_empty]

end

end PaperLib.Statistics
