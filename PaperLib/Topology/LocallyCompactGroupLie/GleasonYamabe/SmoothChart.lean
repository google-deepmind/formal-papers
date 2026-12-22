/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Integral
import TauCeti.Analysis.ODE.SmoothParameter

/-!
# Smooth Lie Group Structure from Local Exponential Charts and Quadratic BCH Estimates

This module upgrades a Hausdorff topological group `G` equipped with a continuous one-parameter
exponential map `exp : 𝔤 → G` (from a finite-dimensional real normed space `𝔤`), a right-invariant
length function `len` satisfying local bi-Lipschitz and quadratic Baker–Campbell–Hausdorff bounds,
and a linear adjoint action `Ad` with `Ad (exp Z) = NormedSpace.exp (ad Z)` into a genuine
finite-dimensional smooth real Lie group (`TopologicalGroup.IsFiniteDimRealLieGroup G`).

## Method

1. Using the algebraic identity `(a * b) ^ n * a⁻¹ ^ n = ∏ k, a^(k+1) * b * a^-(k+1)` together
   with the quadratic BCH bound and Riemann sums for `oneSubExpNegDivSelf ℝ (-ad Z)`, we prove
   that `len (exp (Z + W) * (exp Z)⁻¹ * (exp (Φ(Z) W))⁻¹) ≤ C * (exp ‖ad Z‖ * ‖W‖)^2` where
   `Φ(Z) = oneSubExpNegDivSelf ℝ (-ad Z)`.
2. For small `X, Y ∈ 𝔤`, the curve `F(t) = log (exp (t • X) * exp Y)` therefore solves the smooth
   autonomous ODE `F'(t) = Φ(F(t))⁻¹ X` with `F(0) = Y`.
3. Applying `ODE.exists_contDiffOn_picard_solution` (`n = ∞`) and Gronwall uniqueness
   (`ODE_solution_unique_of_mem_Icc_right`), we conclude that local group multiplication
   `μ(X, Y) = log (exp X * exp Y)` is `C^∞` at `(0, 0)`.
4. Left-translated exponential charts `φ_g(x) = log (g⁻¹ * x)` then form a `C^∞` atlas making `G`
   a `LieGroup 𝓘(ℝ, 𝔤) ∞ G`, and `isFiniteDimRealLieGroup_of_lieGroup` yields
   `IsFiniteDimRealLieGroup G`.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise Topology

namespace TopologicalGroup

/-- Metric-and-exponential chart package on a Hausdorff topological group `G` modeled on a
finite-dimensional real normed space `𝔤`. -/
structure ExpChart (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (𝔤 : Type*) [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] where
  /-- Right-invariant length function `g ↦ d(g, 1)`. -/
  len : G → ℝ
  len_nonneg : ∀ g, 0 ≤ len g
  len_one : len 1 = 0
  len_inv : ∀ g, len g⁻¹ = len g
  len_mul_le : ∀ g h, len (g * h) ≤ len g + len h
  tendsto_len_nhds_one : ∀ U ∈ 𝓝 (1 : G), ∃ δ > 0, ∀ g, len g < δ → g ∈ U
  continuous_len : Continuous len
  /-- Continuous exponential map whose rays are one-parameter subgroups. -/
  exp : 𝔤 → G
  continuous_exp : Continuous exp
  exp_zero : exp 0 = 1
  exp_add_smul : ∀ (s t : ℝ) (X : 𝔤), exp ((s + t) • X) = exp (s • X) * exp (t • X)
  /-- Adjoint action on `𝔤`. -/
  Ad : G → (𝔤 →L[ℝ] 𝔤)
  /-- Infinitesimal adjoint representation `ad : 𝔤 →L[ℝ] (𝔤 →L[ℝ] 𝔤)`. -/
  ad : 𝔤 →L[ℝ] (𝔤 →L[ℝ] 𝔤)
  conj_exp : ∀ (g : G) (X : 𝔤), g * exp X * g⁻¹ = exp (Ad g X)
  Ad_exp : ∀ Z : 𝔤, Ad (exp Z) = NormedSpace.exp (ad Z)
  /-- Local homeomorphism radius `R > 0`. -/
  R : ℝ
  hR_pos : 0 < R
  /-- Local inverse logarithm map `log : G → 𝔤` on `V`. -/
  log : G → 𝔤
  /-- Open identity neighborhood on which `log` inverts `exp`. -/
  V : Set G
  isOpen_V : IsOpen V
  one_mem_V : (1 : G) ∈ V
  continuousOn_log : ContinuousOn log V
  mapsTo_exp : Set.MapsTo exp (Metric.ball 0 R) V
  mapsTo_log : Set.MapsTo log V (Metric.ball 0 R)
  log_exp : ∀ X ∈ Metric.ball (0 : 𝔤) R, log (exp X) = X
  exp_log : ∀ g ∈ V, exp (log g) = g
  /-- Lower local bi-Lipschitz constant between `len (exp X)` and `‖X‖`. -/
  c₁ : ℝ
  hc₁_pos : 0 < c₁
  /-- Upper local bi-Lipschitz constant between `len (exp X)` and `‖X‖`. -/
  c₂ : ℝ
  hc₂_pos : 0 < c₂
  len_exp_lower : ∀ X ∈ Metric.ball (0 : 𝔤) R, c₁ * ‖X‖ ≤ len (exp X)
  len_exp_upper : ∀ X ∈ Metric.ball (0 : 𝔤) R, len (exp X) ≤ c₂ * ‖X‖
  /-- Quadratic BCH error estimate in `len`. -/
  C : ℝ
  hC_nonneg : 0 ≤ C
  bch_quad : ∀ A ∈ Metric.ball (0 : 𝔤) R, ∀ B ∈ Metric.ball (0 : 𝔤) R,
    len (exp A * exp B * (exp (A + B))⁻¹) ≤ C * ‖A‖ * ‖B‖

section Helpers

private def finProd {G : Type*} [Monoid G] : ∀ {n : ℕ}, (Fin n → G) → G
  | 0, _ => 1
  | _ + 1, f => finProd (fun i ↦ f i.castSucc) * f (Fin.last _)

private theorem finProd_conj_eq_mul_pow_mul_inv_pow {G : Type*} [Group G] (a b : G) :
    ∀ n : ℕ, finProd (fun k : Fin n ↦ a ^ (k.val + 1) * b * (a ^ (k.val + 1))⁻¹) =
      (a * b) ^ n * a⁻¹ ^ n
  | 0 => by simp [finProd]
  | n + 1 => by
      change finProd (fun k : Fin n ↦ a ^ (k.val + 1) * b * (a ^ (k.val + 1))⁻¹) *
        (a ^ (n + 1) * b * (a ^ (n + 1))⁻¹) = (a * b) ^ (n + 1) * a⁻¹ ^ (n + 1)
      rw [finProd_conj_eq_mul_pow_mul_inv_pow a b n, pow_succ (a * b) n, pow_succ a⁻¹ n,
        ← inv_pow]
      group

private theorem finProd_conj_zero_eq_mul_pow_mul_inv_pow {G : Type*} [Group G] (u c : G) :
    ∀ n : ℕ, finProd (fun k : Fin n ↦ c ^ k.val * u * (c ^ k.val)⁻¹) = (u * c) ^ n * c⁻¹ ^ n
  | 0 => by simp [finProd]
  | n + 1 => by
      change finProd (fun k : Fin n ↦ c ^ k.val * u * (c ^ k.val)⁻¹) *
        (c ^ n * u * (c ^ n)⁻¹) = (u * c) ^ (n + 1) * c⁻¹ ^ (n + 1)
      rw [finProd_conj_zero_eq_mul_pow_mul_inv_pow u c n, pow_succ (u * c) n, pow_succ c⁻¹ n,
        ← inv_pow]
      group

private theorem len_finProd_le {G : Type*} [Group G] (len : G → ℝ)
    (h0 : len 1 = 0) (hmul : ∀ x y, len (x * y) ≤ len x + len y) :
    ∀ {n : ℕ} (f : Fin n → G), len (finProd f) ≤ ∑ i : Fin n, len (f i)
  | 0, _ => by simp [finProd, h0]
  | n + 1, f => by
      rw [finProd, Fin.sum_univ_castSucc]
      exact (hmul _ _).trans (by gcongr; exact len_finProd_le len h0 hmul _)

private theorem tendsto_riemannSum_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : ℝ → E) (hg : Continuous g) :
    Tendsto (fun n : ℕ ↦ ∑ k : Fin n, ((n : ℝ)⁻¹ • g (((k.val + 1 : ℕ) : ℝ) / n)))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, g t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn g (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_bound⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_max_right N 1) hn
    exact_mod_cast this
  have hstep_lt : (n : ℝ)⁻¹ < δ := by
    have h1 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
    rw [inv_eq_one_div]
    exact (div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hδ).mp h1 |> fun h ↦ by linarith)
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / n
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = 1 := by simp [a, div_self hn_pos.ne']
  have hint_split : ∫ t in (0 : ℝ)..1, g t =
      ∑ k : Fin n, ∫ t in a k.val..a (k.val + 1), g t := by
    rw [← ha0, ← han, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in a k..a (k + 1), g t)]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hg.intervalIntegrable _ _)).symm
  have hterm_eq : ∀ k : Fin n,
      (n : ℝ)⁻¹ • g (a (k.val + 1)) = ∫ _t in a k.val..a (k.val + 1), g (a (k.val + 1)) := by
    intro k
    rw [intervalIntegral.integral_const]
    congr 1
    simp only [a, Nat.cast_add, Nat.cast_one]
    field_simp [hn_pos.ne']
    ring
  rw [dist_eq_norm, hint_split]
  have hdiff : (∑ k : Fin n, (n : ℝ)⁻¹ • g (((k.val + 1 : ℕ) : ℝ) / n)) -
      ∑ k : Fin n, ∫ t in a k.val..a (k.val + 1), g t =
      ∑ k : Fin n, ∫ t in a k.val..a (k.val + 1), (g (a (k.val + 1)) - g t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (n : ℝ)⁻¹ • g (a (k.val + 1)) - ∫ t in a k.val..a (k.val + 1), g t = _
    rw [hterm_eq k, ← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
  rw [hdiff]
  have hle : ‖∑ k : Fin n, ∫ t in a k.val..a (k.val + 1), (g (a (k.val + 1)) - g t)‖ ≤
      ∑ k : Fin n, (ε / 2) * (n : ℝ)⁻¹ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hsub_le : a k.val ≤ a (k.val + 1) := by
      simp only [a]
      gcongr
      exact Nat.le_succ k.val
    have hbound : ∀ t ∈ Set.uIoc (a k.val) (a (k.val + 1)),
        ‖g (a (k.val + 1)) - g t‖ ≤ ε / 2 := by
      intro t ht
      rw [Set.uIoc_of_le hsub_le] at ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨le_trans (by positivity) ht.1.le, le_trans ht.2 ?_⟩
        simp only [a]
        exact (div_le_one hn_pos).mpr (by exact_mod_cast k.isLt)
      have hak_mem : a (k.val + 1) ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        simp only [a]
        exact (div_le_one hn_pos).mpr (by exact_mod_cast k.isLt)
      have hdist : dist (a (k.val + 1)) t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        have hlen : a (k.val + 1) - a k.val = (n : ℝ)⁻¹ := by
          simp only [a, Nat.cast_add, Nat.cast_one]
          field_simp [hn_pos.ne']
          ring
        linarith [ht.1]
      simpa [dist_eq_norm] using (hδ_bound _ hak_mem _ ht_mem hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hlen : |a (k.val + 1) - a k.val| = (n : ℝ)⁻¹ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hsub_le)]
      simp only [a, Nat.cast_add, Nat.cast_one]
      field_simp [hn_pos.ne']
      ring
    rwa [hlen] at hnorm
  calc ‖∑ k : Fin n, ∫ t in a k.val..a (k.val + 1), (g (a (k.val + 1)) - g t)‖
      ≤ ∑ _k : Fin n, (ε / 2) * (n : ℝ)⁻¹ := hle
    _ = (n : ℝ) * ((ε / 2) * (n : ℝ)⁻¹) := by simp
    _ = ε / 2 := by field_simp [hn_pos.ne']
    _ < ε := half_lt_self hε

private theorem contDiff_oneSubExpNegDivSelf {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] : ContDiff ℝ ∞ (oneSubExpNegDivSelf ℝ : A → A) := by
  let c : ℕ → ℝ := fun n ↦ ((n + 1).factorial⁻¹ : ℝ)
  have hrad : (FormalMultilinearSeries.ofScalars A c).radius = ⊤ := by
    refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto A c
      (Eventually.of_forall fun n ↦ by positivity) ?_
    have heq : (fun n : ℕ ↦ ‖c (n + 1)‖ / ‖c n‖) = fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹ := by
      ext n
      simp only [c, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul, mul_inv,
        div_eq_mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    rw [heq]
    exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
  have hps : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum c : A → A)
      (FormalMultilinearSeries.ofScalars A c) 0 ⊤ := by
    rw [← hrad]
    exact (FormalMultilinearSeries.ofScalars A c).hasFPowerSeriesOnBall
      (by simp [hrad])
  have hcd_sum : ContDiff ℝ ∞ (FormalMultilinearSeries.ofScalarsSum c : A → A) := by
    rw [← contDiffOn_univ]
    have hball : Metric.eball (0 : A) ⊤ = Set.univ := by simp
    simpa [hball] using hps.analyticOnNhd.contDiffOn (n := ∞)
  have heq : (oneSubExpNegDivSelf ℝ : A → A) =
      (FormalMultilinearSeries.ofScalarsSum c : A → A) ∘ fun a ↦ -a := by
    ext a
    rw [Function.comp_apply, oneSubExpNegDivSelf_eq_tsum]
    exact (FormalMultilinearSeries.ofScalars_sum_eq c (-a)).symm
  rw [heq]
  exact hcd_sum.comp contDiff_neg

private theorem exists_exp_smul_bound {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (a : A) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖NormedSpace.exp (t • a)‖ ≤ M := by
  have hcont : Continuous (fun t : ℝ ↦ ‖NormedSpace.exp (t • a)‖) :=
    continuous_norm.comp
      ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 0)).continuous.comp
        (continuous_id.smul continuous_const))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1), fun t ht ↦ ?_⟩
  have h1 := hM₀ t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
  exact h1.trans (le_max_left M₀ 1)

end Helpers

section SmoothChartProof

variable {G 𝔤 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

namespace ExpChart

variable (D : ExpChart G 𝔤)

private theorem log_one : D.log 1 = 0 := by
  simpa [D.exp_zero] using D.log_exp 0 (Metric.mem_ball_self D.hR_pos)

private theorem exp_neg (X : 𝔤) : D.exp (-X) = (D.exp X)⁻¹ := by
  have h : D.exp (-X) * D.exp X = 1 := by
    have h1 := D.exp_add_smul (-1) 1 X
    simp [D.exp_zero] at h1
    exact h1.symm
  exact eq_inv_of_mul_eq_one_left h

private theorem exp_nsmul (X : 𝔤) : ∀ n : ℕ, D.exp ((n : ℝ) • X) = (D.exp X) ^ n
  | 0 => by simp [D.exp_zero]
  | n + 1 => by
      rw [Nat.cast_add, Nat.cast_one, D.exp_add_smul, one_smul, exp_nsmul X n, pow_succ]

private theorem len_prod_exp_mul_inv_exp_sum_le :
    ∀ {n : ℕ} (X : Fin n → 𝔤), (∑ i : Fin n, ‖X i‖) < D.R →
      D.len (finProd (fun i : Fin n ↦ D.exp (X i)) * (D.exp (∑ i : Fin n, X i))⁻¹) ≤
        D.C * (∑ i : Fin n, ‖X i‖) ^ 2
  | 0, _, _ => by simp [finProd, D.exp_zero, D.len_one]
  | n + 1, X, hsum => by
      let X' : Fin n → 𝔤 := fun i ↦ X i.castSucc
      have hsum_split : ∑ i : Fin (n + 1), ‖X i‖ = (∑ i : Fin n, ‖X' i‖) + ‖X (Fin.last n)‖ :=
        Fin.sum_univ_castSucc _
      have hsum' : (∑ i : Fin n, ‖X' i‖) < D.R := by
        linarith [hsum_split, norm_nonneg (X (Fin.last n))]
      have hlast : ‖X (Fin.last n)‖ < D.R := by
        have hnn : 0 ≤ ∑ i : Fin n, ‖X' i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith [hsum_split]
      have hS_norm : ‖∑ i : Fin n, X' i‖ < D.R :=
        (norm_sum_le _ _).trans_lt hsum'
      have hIH := len_prod_exp_mul_inv_exp_sum_le X' hsum'
      have hquad := D.bch_quad (∑ i : Fin n, X' i)
        (by simpa [Metric.mem_ball, dist_zero_right] using hS_norm)
        (X (Fin.last n)) (by simpa [Metric.mem_ball, dist_zero_right] using hlast)
      have hprod : finProd (fun i : Fin (n + 1) ↦ D.exp (X i)) *
            (D.exp (∑ i : Fin (n + 1), X i))⁻¹ =
          (finProd (fun i : Fin n ↦ D.exp (X' i)) * (D.exp (∑ i : Fin n, X' i))⁻¹) *
            (D.exp (∑ i : Fin n, X' i) * D.exp (X (Fin.last n)) *
              (D.exp ((∑ i : Fin n, X' i) + X (Fin.last n)))⁻¹) := by
        rw [finProd, Fin.sum_univ_castSucc]
        change (finProd (fun i : Fin n ↦ D.exp (X' i)) * D.exp (X (Fin.last n))) *
          (D.exp ((∑ i : Fin n, X' i) + X (Fin.last n)))⁻¹ = _
        group
      rw [hprod, hsum_split]
      have h1 := (D.len_mul_le _ _).trans (add_le_add hIH hquad)
      have h2 : ‖∑ i : Fin n, X' i‖ ≤ ∑ i : Fin n, ‖X' i‖ := norm_sum_le _ _
      have ha : 0 ≤ ∑ i : Fin n, ‖X' i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hb : 0 ≤ ‖X (Fin.last n)‖ := norm_nonneg _
      have hC := D.hC_nonneg
      calc D.len _
          ≤ D.C * (∑ i : Fin n, ‖X' i‖) ^ 2 + D.C * ‖∑ i : Fin n, X' i‖ * ‖X (Fin.last n)‖ := h1
        _ ≤ D.C * (∑ i : Fin n, ‖X' i‖) ^ 2 +
              D.C * (∑ i : Fin n, ‖X' i‖) * ‖X (Fin.last n)‖ := by gcongr
        _ ≤ D.C * ((∑ i : Fin n, ‖X' i‖) + ‖X (Fin.last n)‖) ^ 2 := by
              nlinarith [mul_nonneg hC ha, mul_nonneg hC hb, mul_nonneg ha hb,
                mul_nonneg hC (mul_nonneg ha hb), mul_nonneg hC (sq_nonneg ‖X (Fin.last n)‖)]

private noncomputable def Φ (Z : 𝔤) : 𝔤 →L[ℝ] 𝔤 :=
  oneSubExpNegDivSelf ℝ (-D.ad Z)

private theorem tendsto_exp_add_approx (Z W : 𝔤) :
    Tendsto (fun n : ℕ ↦ (D.exp ((n : ℝ)⁻¹ • Z) * D.exp ((n : ℝ)⁻¹ • W)) ^ n)
      atTop (𝓝 (D.exp (Z + W))) := by
  have _ : CompleteSpace 𝔤 := FiniteDimensional.completeSpace ℝ 𝔤
  have hnorm_smul : ∀ V : 𝔤, Tendsto (fun n : ℕ ↦ ‖(n : ℝ)⁻¹ • V‖) atTop (𝓝 0) := fun V ↦ by
    have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).norm.mul_const ‖V‖
    simpa only [norm_smul, norm_zero, zero_mul] using h
  have hlen_zero : Tendsto (fun n : ℕ ↦
      D.len ((D.exp ((n : ℝ)⁻¹ • Z) * D.exp ((n : ℝ)⁻¹ • W)) ^ n * (D.exp (Z + W))⁻¹))
      atTop (𝓝 0) := by
    obtain ⟨δ, hδ_pos, hδ_V⟩ := D.tendsto_len_nhds_one D.V (D.isOpen_V.mem_nhds D.one_mem_V)
    obtain ⟨E, hE_pos, hE_bound⟩ := exists_exp_smul_bound (D.ad (Z + W))
    let M : ℝ := (D.c₂ / D.c₁) * E * D.C * ‖Z‖ * ‖W‖
    have hM_nonneg : 0 ≤ M := by
      have := D.hc₁_pos; have := D.hc₂_pos; have := D.hC_nonneg
      positivity
    have hbound : ∀ᶠ n : ℕ in atTop,
        D.len ((D.exp ((n : ℝ)⁻¹ • Z) * D.exp ((n : ℝ)⁻¹ • W)) ^ n * (D.exp (Z + W))⁻¹) ≤
          M / (n : ℝ) := by
      have h1 : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ)⁻¹ • Z‖ < D.R :=
        (hnorm_smul Z).eventually (Iio_mem_nhds D.hR_pos)
      have h2 : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ)⁻¹ • W‖ < D.R :=
        (hnorm_smul W).eventually (Iio_mem_nhds D.hR_pos)
      have h3 : ∀ᶠ n : ℕ in atTop, D.C * ‖(n : ℝ)⁻¹ • Z‖ * ‖(n : ℝ)⁻¹ • W‖ < δ := by
        have ht : Tendsto (fun n : ℕ ↦ D.C * ‖(n : ℝ)⁻¹ • Z‖ * ‖(n : ℝ)⁻¹ • W‖) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds.mul (hnorm_smul Z)).mul (hnorm_smul W))
        exact ht.eventually (Iio_mem_nhds hδ_pos)
      have h4 : ∀ᶠ n : ℕ in atTop,
          E * (D.C * ‖(n : ℝ)⁻¹ • Z‖ * ‖(n : ℝ)⁻¹ • W‖ / D.c₁) < D.R := by
        have ht : Tendsto (fun n : ℕ ↦ E *
            (D.C * ‖(n : ℝ)⁻¹ • Z‖ * ‖(n : ℝ)⁻¹ • W‖ / D.c₁)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul
            (((tendsto_const_nhds.mul (hnorm_smul Z)).mul (hnorm_smul W)).div_const D.c₁))
        exact ht.eventually (Iio_mem_nhds D.hR_pos)
      filter_upwards [eventually_ge_atTop 1, h1, h2, h3, h4] with n hn hZ hW hδn hRn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      let a := D.exp ((n : ℝ)⁻¹ • Z)
      let b := D.exp ((n : ℝ)⁻¹ • W)
      let c := D.exp ((n : ℝ)⁻¹ • (Z + W))
      let u := a * b * c⁻¹
      have hcn : c ^ n = D.exp (Z + W) := by
        rw [← D.exp_nsmul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      have hab_eq : a * b = u * c := by simp [u]
      have hprod_eq : (a * b) ^ n * (D.exp (Z + W))⁻¹ =
          finProd (fun k : Fin n ↦ c ^ k.val * u * (c ^ k.val)⁻¹) := by
        rw [hab_eq, ← hcn, ← inv_pow, finProd_conj_zero_eq_mul_pow_mul_inv_pow]
      have hu_len : D.len u ≤ D.C * ‖(n : ℝ)⁻¹ • Z‖ * ‖(n : ℝ)⁻¹ • W‖ := by
        have h := D.bch_quad ((n : ℝ)⁻¹ • Z) (by simpa [Metric.mem_ball, dist_zero_right] using hZ)
          ((n : ℝ)⁻¹ • W) (by simpa [Metric.mem_ball, dist_zero_right] using hW)
        simpa [u, a, b, c, smul_add] using h
      have hu_V : u ∈ D.V := hδ_V u (hu_len.trans_lt hδn)
      let Y := D.log u
      have hY_ball : Y ∈ Metric.ball (0 : 𝔤) D.R := D.mapsTo_log hu_V
      have hY_exp : D.exp Y = u := D.exp_log u hu_V
      have hY_norm : ‖Y‖ ≤ D.C * ‖(n : ℝ)⁻¹ • Z‖ * ‖(n : ℝ)⁻¹ • W‖ / D.c₁ := by
        rw [le_div_iff₀ D.hc₁_pos, mul_comm]
        exact (D.len_exp_lower Y hY_ball).trans (by rwa [hY_exp])
      rw [hprod_eq]
      refine (len_finProd_le D.len D.len_one D.len_mul_le _).trans ?_
      have hterm : ∀ k : Fin n, D.len (c ^ k.val * u * (c ^ k.val)⁻¹) ≤ M / (n : ℝ) ^ 2 := by
        intro k
        have hck : c ^ k.val = D.exp (((k.val : ℝ) / n) • (Z + W)) := by
          rw [← D.exp_nsmul, smul_smul, div_eq_mul_inv]
        let Yk : 𝔤 := (NormedSpace.exp ((((k.val : ℝ) / n) • D.ad (Z + W)))) Y
        have hconj : c ^ k.val * u * (c ^ k.val)⁻¹ = D.exp Yk := by
          rw [hck, ← hY_exp, D.conj_exp, D.Ad_exp, map_smul]
        have hk_mem : (k.val : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast k.isLt.le)⟩
        have hYk_norm : ‖Yk‖ ≤ E * ‖Y‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hE_bound _ hk_mem) (norm_nonneg _))
        have hYk_ball : Yk ∈ Metric.ball (0 : 𝔤) D.R := by
          rw [Metric.mem_ball, dist_zero_right]
          exact (hYk_norm.trans (mul_le_mul_of_nonneg_left hY_norm hE_pos.le)).trans_lt hRn
        rw [hconj]
        refine (D.len_exp_upper Yk hYk_ball).trans ?_
        calc D.c₂ * ‖Yk‖
            ≤ D.c₂ * (E * ‖Y‖) :=
              mul_le_mul_of_nonneg_left hYk_norm D.hc₂_pos.le
          _ ≤ D.c₂ * (E * (D.C * ‖(n : ℝ)⁻¹ • Z‖ * ‖(n : ℝ)⁻¹ • W‖ / D.c₁)) := by
              have := D.hc₂_pos; gcongr
          _ = M / (n : ℝ) ^ 2 := by
              simp only [M, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
              field_simp [D.hc₁_pos.ne', hn_pos.ne']
      calc ∑ k : Fin n, D.len (c ^ k.val * u * (c ^ k.val)⁻¹)
          ≤ ∑ _k : Fin n, M / (n : ℝ) ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (n : ℝ) * (M / (n : ℝ) ^ 2) := by simp
        _ = M / (n : ℝ) := by field_simp [hn_pos.ne']
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ D.len_nonneg _) hbound ?_
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)))
  rw [Metric.tendsto_nhds] at hlen_zero
  rw [tendsto_nhds]
  intro U hU_open hmem
  have h1U : (fun x : G ↦ x * D.exp (Z + W)) ⁻¹' U ∈ 𝓝 (1 : G) :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hU_open.mem_nhds hmem)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := D.tendsto_len_nhds_one _ h1U
  filter_upwards [hlen_zero δ hδ_pos] with n hn
  have hlt : D.len ((D.exp ((n : ℝ)⁻¹ • Z) * D.exp ((n : ℝ)⁻¹ • W)) ^ n *
      (D.exp (Z + W))⁻¹) < δ := by
    simpa [Real.dist_eq, abs_of_nonneg (D.len_nonneg _)] using hn
  have hmem' := hδ_sub _ hlt
  simpa using hmem'

private theorem exp_add_mul_inv_approx (Z W : 𝔤) {E : ℝ}
    (hE_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖NormedSpace.exp (t • D.ad Z)‖ ≤ E)
    (hW : E * ‖W‖ < D.R) :
    D.len ((D.exp (Z + W) * (D.exp Z)⁻¹) * (D.exp (D.Φ Z W))⁻¹) ≤
      D.C * (E * ‖W‖) ^ 2 := by
  have _ : CompleteSpace 𝔤 := FiniteDimensional.completeSpace ℝ 𝔤
  let g : ℝ → 𝔤 := fun t ↦ (NormedSpace.exp (t • D.ad Z)) W
  have hexp_cont : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • D.ad Z)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 0)).continuous.comp
      (continuous_id.smul continuous_const)
  have hg_cont : Continuous g :=
    (ContinuousLinearMap.apply ℝ 𝔤 W).continuous.comp hexp_cont
  have hRiem : Tendsto (fun n : ℕ ↦ ∑ k : Fin n,
      ((n : ℝ)⁻¹ • (NormedSpace.exp ((((k.val + 1 : ℕ) : ℝ) / n) • D.ad Z)) W))
      atTop (𝓝 (D.Φ Z W)) := by
    have hint_eq : ∫ t in (0 : ℝ)..1, g t = D.Φ Z W := by
      have h1 : oneSubExpNegDivSelf ℝ (-D.ad Z) =
          ∫ t in (0 : ℝ)..1, NormedSpace.exp (t • D.ad Z) := by
        simpa [neg_neg] using oneSubExpNegDivSelf_eq_integral_exp (-D.ad Z)
      have h2 : ∫ t in (0 : ℝ)..1, (NormedSpace.exp (t • D.ad Z)) W =
          (ContinuousLinearMap.apply ℝ 𝔤 W)
            (∫ t in (0 : ℝ)..1, NormedSpace.exp (t • D.ad Z)) :=
        (ContinuousLinearMap.apply ℝ 𝔤 W).intervalIntegral_comp_comm
          (hexp_cont.intervalIntegrable 0 1)
      simpa [Φ, g, h1] using h2
    rw [← hint_eq]
    exact tendsto_riemannSum_right g hg_cont
  have hLHS_tendsto : Tendsto (fun n : ℕ ↦
      D.len (((D.exp ((n : ℝ)⁻¹ • Z) * D.exp ((n : ℝ)⁻¹ • W)) ^ n * (D.exp Z)⁻¹) *
        (D.exp (∑ k : Fin n,
          ((n : ℝ)⁻¹ • (NormedSpace.exp
            ((((k.val + 1 : ℕ) : ℝ) / n) • D.ad Z)) W)))⁻¹))
      atTop (𝓝 (D.len ((D.exp (Z + W) * (D.exp Z)⁻¹) * (D.exp (D.Φ Z W))⁻¹))) := by
    refine D.continuous_len.continuousAt.tendsto.comp ?_
    refine ((D.tendsto_exp_add_approx Z W).mul tendsto_const_nhds).mul ?_
    exact (D.continuous_exp.continuousAt.tendsto.comp hRiem).inv
  refine le_of_tendsto hLHS_tendsto ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let a := D.exp ((n : ℝ)⁻¹ • Z)
  let b := D.exp ((n : ℝ)⁻¹ • W)
  let X : Fin n → 𝔤 := fun k ↦
    (n : ℝ)⁻¹ • (NormedSpace.exp ((((k.val + 1 : ℕ) : ℝ) / n) • D.ad Z)) W
  have hX_exp : ∀ k : Fin n, D.exp (X k) = a ^ (k.val + 1) * b * (a ^ (k.val + 1))⁻¹ := by
    intro k
    have hak : a ^ (k.val + 1) = D.exp ((((k.val + 1 : ℕ) : ℝ) / n) • Z) := by
      rw [← D.exp_nsmul, smul_smul, div_eq_mul_inv]
    rw [hak, D.conj_exp, D.Ad_exp, map_smul, map_smul]
  have hprod_eq : finProd (fun k : Fin n ↦ D.exp (X k)) = (a * b) ^ n * (D.exp Z)⁻¹ := by
    have han : a ^ n = D.exp Z := by
      rw [← D.exp_nsmul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    simp_rw [hX_exp]
    rw [finProd_conj_eq_mul_pow_mul_inv_pow, inv_pow, han]
  have hsum_le : ∑ k : Fin n, ‖X k‖ ≤ E * ‖W‖ := by
    have hterm : ∀ k : Fin n, ‖X k‖ ≤ (n : ℝ)⁻¹ * (E * ‖W‖) := by
      intro k
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have hk_mem : ((k.val + 1 : ℕ) : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast k.isLt)⟩
      exact mul_le_mul_of_nonneg_right (hE_bound _ hk_mem) (norm_nonneg _)
    calc ∑ k : Fin n, ‖X k‖
        ≤ ∑ _k : Fin n, (n : ℝ)⁻¹ * (E * ‖W‖) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (n : ℝ) * ((n : ℝ)⁻¹ * (E * ‖W‖)) := by simp
      _ = E * ‖W‖ := by field_simp [hn_pos.ne']
  have hsum_lt : ∑ k : Fin n, ‖X k‖ < D.R := hsum_le.trans_lt hW
  rw [← hprod_eq]
  refine (len_prod_exp_mul_inv_exp_sum_le D X hsum_lt).trans ?_
  have hnn : 0 ≤ ∑ k : Fin n, ‖X k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC := D.hC_nonneg
  gcongr

private theorem hasDerivAt_log_mul_curve {X Y : 𝔤} {t : ℝ}
    (htV : ∀ᶠ s in 𝓝 t, D.exp (s • X) * D.exp Y ∈ D.V)
    (hZ_small : ‖-D.ad (D.log (D.exp (t • X) * D.exp Y))‖ < Real.log 2) :
    HasDerivAt (fun s : ℝ ↦ D.log (D.exp (s • X) * D.exp Y))
      (Ring.inverse (D.Φ (D.log (D.exp (t • X) * D.exp Y))) X) t := by
  have _ : CompleteSpace 𝔤 := FiniteDimensional.completeSpace ℝ 𝔤
  let F : ℝ → 𝔤 := fun s ↦ D.log (D.exp (s • X) * D.exp Y)
  let Z : 𝔤 := F t
  obtain ⟨E, _, hE_bound⟩ := exists_exp_smul_bound (D.ad Z)
  have hunit : IsUnit (D.Φ Z) := isUnit_oneSubExpNegDivSelf hZ_small
  let Φinv : 𝔤 →L[ℝ] 𝔤 := Ring.inverse (D.Φ Z)
  have hΦ_left : Φinv.comp (D.Φ Z) = ContinuousLinearMap.id ℝ 𝔤 := by
    change Ring.inverse (D.Φ Z) * D.Φ Z = 1
    exact Ring.inverse_mul_cancel _ hunit
  have hΦ_apply : ∀ w : 𝔤, Φinv (D.Φ Z w) = w := fun w ↦ by
    have h := congrArg (fun T : 𝔤 →L[ℝ] 𝔤 ↦ T w) hΦ_left
    simpa using h
  let v : 𝔤 := Φinv X
  have hF_cont : ContinuousAt F t := by
    have hcur : ContinuousAt (fun s : ℝ ↦ D.exp (s • X) * D.exp Y) t :=
      ((D.continuous_exp.comp (continuous_id.smul continuous_const)).mul
        continuous_const).continuousAt
    exact (D.continuousOn_log.continuousAt
      (D.isOpen_V.mem_nhds htV.self_of_nhds)).comp (f := fun s ↦ D.exp (s • X) * D.exp Y) hcur
  have hadd : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 t) := by
    have h := (tendsto_const_nhds (x := t) (f := 𝓝 (0 : ℝ))).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    simpa only [id_eq, add_zero] using h
  have hW_zero : Tendsto (fun h : ℝ ↦ F (t + h) - Z) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ ↦ F (t + h)) (𝓝 0) (𝓝 Z) := hF_cont.tendsto.comp hadd
    simpa only [sub_self] using h1.sub (tendsto_const_nhds (x := Z))
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let K₁ : ℝ := ‖Φinv‖ / D.c₁
  let K₂ : ℝ := D.C * E ^ 2
  let K₃ : ℝ := D.C * ‖X‖ * ‖D.Φ Z‖
  have hK₁_nn : 0 ≤ K₁ := div_nonneg (norm_nonneg _) D.hc₁_pos.le
  have hK₂_nn : 0 ≤ K₂ := mul_nonneg D.hC_nonneg (sq_nonneg _)
  have hK₃_nn : 0 ≤ K₃ := by have := D.hC_nonneg; positivity
  let K : ℝ := K₁ * (K₂ + K₃)
  have hK_nn : 0 ≤ K := mul_nonneg hK₁_nn (add_nonneg hK₂_nn hK₃_nn)
  have hev_V : ∀ᶠ h in 𝓝 (0 : ℝ), D.exp ((t + h) • X) * D.exp Y ∈ D.V :=
    hadd.eventually htV
  have hev_W1 : ∀ᶠ h in 𝓝 (0 : ℝ), E * ‖F (t + h) - Z‖ < D.R := by
    have ht : Tendsto (fun h : ℝ ↦ E * ‖F (t + h) - Z‖) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := E)).mul hW_zero.norm
    exact ht.eventually (Iio_mem_nhds D.hR_pos)
  have hev_hX : ∀ᶠ h in 𝓝 (0 : ℝ), ‖h • X‖ < D.R := by
    have ht : Tendsto (fun h : ℝ ↦ ‖h • X‖) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, norm_smul, norm_zero, zero_mul] using
        (tendsto_id (x := 𝓝 (0 : ℝ))).norm.mul_const ‖X‖
    exact ht.eventually (Iio_mem_nhds D.hR_pos)
  have hev_ΦW : ∀ᶠ h in 𝓝 (0 : ℝ), ‖-D.Φ Z (F (t + h) - Z)‖ < D.R := by
    have hΦ0 : Tendsto (fun h : ℝ ↦ D.Φ Z (F (t + h) - Z)) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        ((D.Φ Z).continuous.tendsto 0).comp hW_zero
    have ht : Tendsto (fun h : ℝ ↦ ‖-D.Φ Z (F (t + h) - Z)‖) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero, norm_zero] using hΦ0.neg.norm
    exact ht.eventually (Iio_mem_nhds D.hR_pos)
  have hev_diff : ∀ᶠ h in 𝓝 (0 : ℝ), ‖h • X - D.Φ Z (F (t + h) - Z)‖ < D.R := by
    have ht : Tendsto (fun h : ℝ ↦ ‖h • X - D.Φ Z (F (t + h) - Z)‖) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : ℝ ↦ h • X) (𝓝 0) (𝓝 0) := by
        simpa only [id_eq, zero_smul] using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const X
      have h2 : Tendsto (fun h : ℝ ↦ D.Φ Z (F (t + h) - Z)) (𝓝 0) (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using
          ((D.Φ Z).continuous.tendsto 0).comp hW_zero
      simpa only [sub_self, norm_zero] using (h1.sub h2).norm
    exact ht.eventually (Iio_mem_nhds D.hR_pos)
  have hev_half : ∀ᶠ h in 𝓝 (0 : ℝ), K * (‖F (t + h) - Z‖ + |h|) ≤ 1 / 2 := by
    have ht : Tendsto (fun h : ℝ ↦ K * (‖F (t + h) - Z‖ + |h|)) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero, add_zero, abs_zero, mul_zero] using
        (tendsto_const_nhds (x := K)).mul
          (hW_zero.norm.add (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto)
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_eps : ∀ᶠ h in 𝓝 (0 : ℝ),
      K * (4 * ‖v‖ ^ 2 + 2 * ‖v‖) * |h| ≤ ε := by
    have ht : Tendsto (fun h : ℝ ↦ K * (4 * ‖v‖ ^ 2 + 2 * ‖v‖) * |h|) (𝓝 0) (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using
        (tendsto_const_nhds (x := K * (4 * ‖v‖ ^ 2 + 2 * ‖v‖))).mul
          (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
    exact ht.eventually (Iic_mem_nhds hε)
  filter_upwards [hev_V, hev_W1, hev_hX, hev_ΦW, hev_diff, hev_half, hev_eps] with
    h hVh hW1 hhX hΦW hdiff hhalf heps
  let W : 𝔤 := F (t + h) - Z
  have hZW : Z + W = F (t + h) := add_sub_cancel Z (F (t + h))
  have hexp_eq : D.exp (Z + W) * (D.exp Z)⁻¹ = D.exp (h • X) := by
    rw [hZW, D.exp_log _ hVh, D.exp_log _ htV.self_of_nhds]
    have h1 : D.exp ((t + h) • X) = D.exp (h • X) * D.exp (t • X) := by
      rw [add_comm t h, D.exp_add_smul]
    rw [h1]
    group
  have hstep1 : D.len (D.exp (h • X) * (D.exp (D.Φ Z W))⁻¹) ≤ K₂ * ‖W‖ ^ 2 := by
    rw [← hexp_eq]
    have h1 := D.exp_add_mul_inv_approx Z W hE_bound hW1
    simpa [K₂, mul_pow, mul_assoc] using h1
  have hstep2 : D.len (D.exp (h • X) * (D.exp (D.Φ Z W))⁻¹ *
      (D.exp (h • X - D.Φ Z W))⁻¹) ≤ K₃ * |h| * ‖W‖ := by
    have hbch := D.bch_quad (h • X) (by simpa only [Metric.mem_ball, dist_zero_right] using hhX)
      (-D.Φ Z W) (by simpa only [Metric.mem_ball, dist_zero_right] using hΦW)
    rw [D.exp_neg, ← sub_eq_add_neg] at hbch
    refine hbch.trans ?_
    have h1 : ‖h • X‖ = |h| * ‖X‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : ‖-D.Φ Z W‖ ≤ ‖D.Φ Z‖ * ‖W‖ := by
      rw [norm_neg]
      exact ContinuousLinearMap.le_opNorm _ _
    rw [h1]
    have hC := D.hC_nonneg
    calc D.C * (|h| * ‖X‖) * ‖-D.Φ Z W‖
        ≤ D.C * (|h| * ‖X‖) * (‖D.Φ Z‖ * ‖W‖) := by gcongr
      _ = K₃ * |h| * ‖W‖ := by simp only [K₃]; ring
  have hstep3 : D.len (D.exp (h • X - D.Φ Z W)) ≤ K₂ * ‖W‖ ^ 2 + K₃ * |h| * ‖W‖ := by
    have hsplit : D.exp (h • X - D.Φ Z W) =
        (D.exp (h • X) * (D.exp (D.Φ Z W))⁻¹ * (D.exp (h • X - D.Φ Z W))⁻¹)⁻¹ *
          (D.exp (h • X) * (D.exp (D.Φ Z W))⁻¹) := by group
    rw [hsplit]
    refine (D.len_mul_le _ _).trans ?_
    rw [D.len_inv]
    linarith [hstep1, hstep2]
  have hstep4 : ‖h • X - D.Φ Z W‖ ≤ (K₂ * ‖W‖ ^ 2 + K₃ * |h| * ‖W‖) / D.c₁ := by
    rw [le_div_iff₀ D.hc₁_pos, mul_comm]
    exact (D.len_exp_lower _
      (by simpa only [Metric.mem_ball, dist_zero_right] using hdiff)).trans hstep3
  have hmain : ‖W - h • v‖ ≤ K * (‖W‖ ^ 2 + |h| * ‖W‖) := by
    have hrew : W - h • v = Φinv (-(h • X - D.Φ Z W)) := by
      rw [map_neg, map_sub, map_smul, hΦ_apply]
      abel
    rw [hrew, map_neg, norm_neg]
    calc ‖Φinv (h • X - D.Φ Z W)‖
        ≤ ‖Φinv‖ * ‖h • X - D.Φ Z W‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖Φinv‖ * ((K₂ * ‖W‖ ^ 2 + K₃ * |h| * ‖W‖) / D.c₁) :=
          mul_le_mul_of_nonneg_left hstep4 (norm_nonneg _)
      _ = K₁ * (K₂ * ‖W‖ ^ 2 + K₃ * |h| * ‖W‖) := by simp only [K₁]; ring
      _ ≤ K * (‖W‖ ^ 2 + |h| * ‖W‖) := by
          simp only [K]
          nlinarith [mul_nonneg hK₁_nn (mul_nonneg hK₃_nn (sq_nonneg ‖W‖)),
            mul_nonneg hK₁_nn (mul_nonneg hK₂_nn (mul_nonneg (abs_nonneg h) (norm_nonneg W)))]
  have hW_le : ‖W‖ ≤ 2 * |h| * ‖v‖ := by
    have htri : ‖W‖ ≤ ‖h • v‖ + ‖W - h • v‖ := norm_le_insert' W (h • v)
    have hhv : ‖h • v‖ = |h| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hfac : K * (‖W‖ ^ 2 + |h| * ‖W‖) = (K * (‖W‖ + |h|)) * ‖W‖ := by ring
    have hhalf' : (K * (‖W‖ + |h|)) * ‖W‖ ≤ (1 / 2) * ‖W‖ :=
      mul_le_mul_of_nonneg_right hhalf (norm_nonneg W)
    linarith [htri, hhv, hmain, hfac, hhalf']
  have hfinal : ‖W - h • v‖ ≤ ε * |h| := by
    have h1 : ‖W‖ ^ 2 + |h| * ‖W‖ ≤ (4 * ‖v‖ ^ 2 + 2 * ‖v‖) * |h| ^ 2 := by
      have hsq : ‖W‖ ^ 2 ≤ (2 * |h| * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hW_le 2
      have hmul : |h| * ‖W‖ ≤ |h| * (2 * |h| * ‖v‖) :=
        mul_le_mul_of_nonneg_left hW_le (abs_nonneg h)
      nlinarith
    calc ‖W - h • v‖
        ≤ K * (‖W‖ ^ 2 + |h| * ‖W‖) := hmain
      _ ≤ K * ((4 * ‖v‖ ^ 2 + 2 * ‖v‖) * |h| ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hK_nn
      _ = (K * (4 * ‖v‖ ^ 2 + 2 * ‖v‖) * |h|) * |h| := by ring
      _ ≤ ε * |h| := mul_le_mul_of_nonneg_right heps (abs_nonneg h)
  simpa [W, F, Z, v, Real.norm_eq_abs] using hfinal

private theorem exists_contDiffOn_localMul :
    ∃ U : Set (𝔤 × 𝔤), IsOpen U ∧ ((0 : 𝔤), (0 : 𝔤)) ∈ U ∧
      ContDiffOn ℝ ∞ (fun p : 𝔤 × 𝔤 ↦ D.log (D.exp p.1 * D.exp p.2)) U := by
  have _ : CompleteSpace 𝔤 := FiniteDimensional.completeSpace ℝ 𝔤
  let s : Set ((𝔤 × 𝔤) × 𝔤) := {q | ‖-D.ad (q.1.2 + q.2)‖ < Real.log 2}
  have hs_open : IsOpen s := isOpen_lt
    ((continuous_norm.comp (continuous_neg.comp
      (D.ad.continuous.comp ((continuous_snd.comp continuous_fst).add continuous_snd)))))
    continuous_const
  have hbase : (((0 : 𝔤), (0 : 𝔤)), (0 : 𝔤)) ∈ s := by
    simp [s, Real.log_pos one_lt_two]
  let f : (𝔤 × 𝔤) × 𝔤 → 𝔤 := fun q ↦ Ring.inverse (D.Φ (q.1.2 + q.2)) q.1.1
  have hf_smooth : ContDiffOn ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) f s := by
    intro q hq
    have hunit : IsUnit (D.Φ (q.1.2 + q.2)) := isUnit_oneSubExpNegDivSelf hq
    have hΦ_cd : ContDiffAt ℝ ∞ (fun r : (𝔤 × 𝔤) × 𝔤 ↦ D.Φ (r.1.2 + r.2)) q := by
      have harg : ContDiffAt ℝ ∞ (fun r : (𝔤 × 𝔤) × 𝔤 ↦ -D.ad (r.1.2 + r.2)) q :=
        (D.ad.contDiff.comp ((contDiff_snd.comp contDiff_fst).add contDiff_snd)).neg.contDiffAt
      exact contDiff_oneSubExpNegDivSelf.contDiffAt.comp q harg
    have hinv_at : ContDiffAt ℝ ∞ (Ring.inverse : (𝔤 →L[ℝ] 𝔤) → (𝔤 →L[ℝ] 𝔤))
        (D.Φ (q.1.2 + q.2)) := by
      simpa [hunit.unit_spec] using contDiffAt_ringInverse ℝ hunit.unit
    have hinv_cd : ContDiffAt ℝ ∞ (fun r : (𝔤 × 𝔤) × 𝔤 ↦ Ring.inverse (D.Φ (r.1.2 + r.2))) q :=
      ContDiffAt.comp (g := Ring.inverse) (f := fun r : (𝔤 × 𝔤) × 𝔤 ↦ D.Φ (r.1.2 + r.2))
        q hinv_at hΦ_cd
    have hf_at : ContDiffAt ℝ ∞ f q :=
      hinv_cd.clm_apply (contDiff_fst.comp contDiff_fst).contDiffAt
    exact (by simpa using hf_at : ContDiffAt ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) f q).contDiffWithinAt
  have hzero : ∀ᶠ u in 𝓝 (0 : 𝔤), f ((0, 0), u) = 0 :=
    Eventually.of_forall fun _ ↦ by simp [f]
  obtain ⟨γ, U, hU_open, h0U, hγ_cd, hγ_base, hγ_prop⟩ :=
    ODE.exists_contDiffOn_picard_solution (n := (⊤ : ℕ∞)) f ((0 : 𝔤), (0 : 𝔤)) (0 : 𝔤)
      hs_open hbase hf_smooth hzero
  have hγ_cd_inf : ContDiffOn ℝ ∞ γ U := by
    simpa using hγ_cd
  have hγ_at : ContDiffAt ℝ ∞ γ (0, 0) := hγ_cd_inf.contDiffAt (hU_open.mem_nhds h0U)
  have hf_at1 : ContDiffAt ℝ 1 f (((0 : 𝔤), (0 : 𝔤)), (0 : 𝔤)) :=
    (hf_smooth.contDiffAt (hs_open.mem_nhds hbase)).of_le (by simp)
  obtain ⟨K, S, P, hS_nhds, hP_nhds, hLip, hγ_in_S⟩ :=
    TauCeti.ODE.exists_lipschitzOnWith_eventually_path_mem hf_at1 hγ_at.continuousAt hγ_base
  have hcurve_V : ∀ᶠ p : 𝔤 × 𝔤 in 𝓝 (0, 0),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, D.exp (t • p.1) * D.exp p.2 ∈ D.V := by
    let Φcur : (𝔤 × 𝔤) × ℝ → G := fun q ↦ D.exp (q.2 • q.1.1) * D.exp q.1.2
    have hΦ_cont : Continuous Φcur :=
      (D.continuous_exp.comp (continuous_snd.smul (continuous_fst.comp continuous_fst))).mul
        (D.continuous_exp.comp (continuous_snd.comp continuous_fst))
    have hpre : IsOpen (Φcur ⁻¹' D.V) := D.isOpen_V.preimage hΦ_cont
    have hsub : {((0 : 𝔤), (0 : 𝔤))} ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Φcur ⁻¹' D.V := by
      rintro ⟨⟨x, y⟩, t⟩ ⟨hxy, _⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hxy
      simpa [Φcur, hxy.1, hxy.2, D.exp_zero] using D.one_mem_V
    obtain ⟨W, V', hW_open, _, h0W, hIccV', hW_sub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hpre hsub
    filter_upwards [hW_open.mem_nhds (h0W rfl)] with p hp t ht
    exact @hW_sub (p, t) ⟨hp, hIccV' ht⟩
  have hcurve_small : ∀ᶠ p : 𝔤 × 𝔤 in 𝓝 (0, 0),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        D.log (D.exp (t • p.1) * D.exp p.2) - p.2 ∈ S ∧
        ‖-D.ad (D.log (D.exp (t • p.1) * D.exp p.2))‖ < Real.log 2 := by
    let Gcur : (𝔤 × 𝔤) × ℝ → 𝔤 × 𝔤 :=
      fun q ↦ (D.log (D.exp (q.2 • q.1.1) * D.exp q.1.2) - q.1.2,
               D.log (D.exp (q.2 • q.1.1) * D.exp q.1.2))
    let T : Set (𝔤 × 𝔤) := S ×ˢ {Z : 𝔤 | ‖-D.ad Z‖ < Real.log 2}
    have hT_nhds : T ∈ 𝓝 ((0 : 𝔤), (0 : 𝔤)) :=
      prod_mem_nhds hS_nhds ((isOpen_lt (continuous_norm.comp (continuous_neg.comp D.ad.continuous))
        continuous_const).mem_nhds (by simp [Real.log_pos one_lt_two]))
    obtain ⟨O, hOT, hO_open, h0O⟩ := mem_nhds_iff.mp hT_nhds
    have hG_at : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousAt Gcur (((0 : 𝔤), (0 : 𝔤)), t) := by
      intro t _
      have harg_cont : ContinuousAt (fun q : (𝔤 × 𝔤) × ℝ ↦ D.exp (q.2 • q.1.1) * D.exp q.1.2)
          (((0 : 𝔤), (0 : 𝔤)), t) :=
        ((D.continuous_exp.comp (continuous_snd.smul (continuous_fst.comp continuous_fst))).mul
          (D.continuous_exp.comp (continuous_snd.comp continuous_fst))).continuousAt
      have hval : D.exp (t • (0 : 𝔤)) * D.exp (0 : 𝔤) = 1 := by simp [D.exp_zero]
      have hlog_at : ContinuousAt (fun q : (𝔤 × 𝔤) × ℝ ↦ D.log (D.exp (q.2 • q.1.1) * D.exp q.1.2))
          (((0 : 𝔤), (0 : 𝔤)), t) :=
        (D.continuousOn_log.continuousAt (D.isOpen_V.mem_nhds (hval ▸ D.one_mem_V))).comp
          (f := fun q : (𝔤 × 𝔤) × ℝ ↦ D.exp (q.2 • q.1.1) * D.exp q.1.2) harg_cont
      exact (hlog_at.sub (continuous_snd.comp continuous_fst).continuousAt).prodMk hlog_at
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ (A : Set (𝔤 × 𝔤)) (B : Set ℝ),
        IsOpen A ∧ ((0 : 𝔤), (0 : 𝔤)) ∈ A ∧ IsOpen B ∧ t ∈ B ∧
        ∀ p ∈ A, ∀ r ∈ B, Gcur (p, r) ∈ O := by
      intro t ht
      have h0val : Gcur (((0 : 𝔤), (0 : 𝔤)), t) = (0, 0) := by
        simp [Gcur, D.exp_zero, D.log_one]
      have hpre := (hG_at t ht).preimage_mem_nhds (h0val ▸ hO_open.mem_nhds h0O)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
      obtain ⟨A₀, hA₀, B₀, hB₀, hAB⟩ := hpre
      obtain ⟨A, hAA₀, hA_open, h0A⟩ := mem_nhds_iff.mp hA₀
      obtain ⟨B, hBB₀, hB_open, htB⟩ := mem_nhds_iff.mp hB₀
      exact ⟨A, B, hA_open, h0A, hB_open, htB, fun p hp r hr ↦ hAB ⟨hAA₀ hp, hBB₀ hr⟩⟩
    choose A B hA_open h0A hB_open htB hAB using hpt
    obtain ⟨fin, hfin⟩ := isCompact_Icc.elim_finite_subcover
      (fun t : Set.Icc (0 : ℝ) 1 ↦ B t.val t.property) (fun t ↦ hB_open t.val t.property)
      (fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, htB t ht⟩)
    filter_upwards [(Filter.biInter_mem fin.finite_toSet).mpr
      fun t _ ↦ (hA_open t.val t.property).mem_nhds (h0A t.val t.property)] with p hp r hr
    obtain ⟨t, htfin, hrt⟩ := Set.mem_iUnion₂.mp (hfin hr)
    exact hOT (hAB t.val t.property p (Set.mem_iInter₂.mp hp t htfin) r hrt)
  have hev_open_V : ∀ᶠ p : 𝔤 × 𝔤 in 𝓝 (0, 0),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, D.exp (s • p.1) * D.exp p.2 ∈ D.V := by
    filter_upwards [hcurve_V] with p hp t ht
    have hcont : ContinuousAt (fun s : ℝ ↦ D.exp (s • p.1) * D.exp p.2) t :=
      ((D.continuous_exp.comp (continuous_id.smul continuous_const)).mul
        continuous_const).continuousAt
    exact hcont.preimage_mem_nhds (D.isOpen_V.mem_nhds (hp t ht))
  have hp2_ball : ∀ᶠ p : 𝔤 × 𝔤 in 𝓝 (0, 0), p.2 ∈ Metric.ball (0 : 𝔤) D.R :=
    continuous_snd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds 0 D.hR_pos)
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have heq_ev : (fun p : 𝔤 × 𝔤 ↦ D.log (D.exp p.1 * D.exp p.2)) =ᶠ[𝓝 (0, 0)]
      fun p : 𝔤 × 𝔤 ↦ p.2 + γ p t1 := by
    filter_upwards [hU_open.mem_nhds h0U, hP_nhds, hγ_in_S, hcurve_V, hcurve_small,
      hev_open_V, hp2_ball] with p hpU hpP hγS hpV hpSmall hpOpenV hY_ball
    let u₁ : ℝ → 𝔤 := fun t ↦ γ p (Set.projIcc 0 1 zero_le_one t)
    let u₂ : ℝ → 𝔤 := fun t ↦ D.log (D.exp (t • p.1) * D.exp p.2) - p.2
    have hu₁_cont : ContinuousOn u₁ (Set.Icc 0 1) :=
      ((γ p).continuous.comp continuous_projIcc).continuousOn
    have hu₂_cont : ContinuousOn u₂ (Set.Icc 0 1) := by
      have hcur : ContinuousOn (fun t : ℝ ↦ D.exp (t • p.1) * D.exp p.2) (Set.Icc 0 1) :=
        ((D.continuous_exp.comp (continuous_id.smul continuous_const)).mul
          continuous_const).continuousOn
      exact (D.continuousOn_log.comp hcur fun t ht ↦ hpV t ht).sub continuousOn_const
    have hu₁_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt u₁ (f (p, u₁ t)) (Set.Ici t) t := (hγ_prop p hpU).2.2.2
    have hu₂_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt u₂ (f (p, u₂ t)) (Set.Ici t) t := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have hd := D.hasDerivAt_log_mul_curve (hpOpenV t ht_icc) (hpSmall t ht_icc).2
      have hrew : p.2 + u₂ t = D.log (D.exp (t • p.1) * D.exp p.2) := by
        simp [u₂]
      have hd' : HasDerivAt u₂ (f (p, u₂ t)) t := by
        simpa [u₂, f, hrew] using hd.sub_const p.2
      exact hd'.hasDerivWithinAt
    have hu₁_zero : u₁ 0 = 0 := by
      have h0 := (hγ_prop p hpU).2.1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩
      simp only [intervalIntegral.integral_same, add_zero] at h0
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ :=
        Subtype.ext (by simp)
      change γ p (Set.projIcc 0 1 zero_le_one 0) = 0
      rw [hproj]
      exact h0
    have hu₂_zero : u₂ 0 = 0 := by
      simp [u₂, D.exp_zero, D.log_exp p.2 hY_ball]
    have huniq := ODE_solution_unique_of_mem_Icc_right (a := (0 : ℝ)) (b := 1)
      (v := fun _ u ↦ f (p, u)) (s := fun _ ↦ S) (K := K)
      (fun _ _ ↦ hLip p hpP)
      hu₁_cont hu₁_deriv (fun t _ ↦ hγS (Set.projIcc 0 1 zero_le_one t))
      hu₂_cont hu₂_deriv (fun t ht ↦ (hpSmall t ⟨ht.1, ht.2.le⟩).1)
      (hu₁_zero.trans hu₂_zero.symm)
    have h1 := huniq ⟨zero_le_one, le_rfl⟩
    have hproj1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = t1 := Subtype.ext (by simp [t1])
    simp only [u₁, u₂, hproj1, one_smul] at h1
    exact eq_add_of_sub_eq' h1.symm
  obtain ⟨W, hW_sub, hW_open, h0W⟩ := mem_nhds_iff.mp heq_ev
  refine ⟨U ∩ W, hU_open.inter hW_open, ⟨h0U, h0W⟩, ?_⟩
  let ev : C(Set.Icc (0 : ℝ) 1, 𝔤) →L[ℝ] 𝔤 := ContinuousMap.evalCLM ℝ t1
  have hcd_rhs : ContDiffOn ℝ ∞ (fun p : 𝔤 × 𝔤 ↦ p.2 + γ p t1) (U ∩ W) :=
    contDiffOn_snd.add (ev.contDiff.comp_contDiffOn (hγ_cd_inf.mono Set.inter_subset_left))
  exact hcd_rhs.congr fun p hp ↦ hW_sub hp.2

/-- **Smooth Lie group upgrade**: any Hausdorff topological group carrying a `ExpChart`
package on a finite-dimensional real normed space `𝔤` is a finite-dimensional smooth real Lie
group (`IsFiniteDimRealLieGroup G`). -/
theorem isFiniteDimRealLieGroup (D : ExpChart G 𝔤) :
    IsFiniteDimRealLieGroup G := by
  let μ : 𝔤 × 𝔤 → 𝔤 := fun p ↦ D.log (D.exp p.1 * D.exp p.2)
  obtain ⟨Uμ, hUμ_open, h0Uμ, hμ_cd⟩ := D.exists_contDiffOn_localMul
  have hUμ_nhds : Uμ ∈ 𝓝 ((0 : 𝔤), (0 : 𝔤)) := hUμ_open.mem_nhds h0Uμ
  have hmul_V : (fun p : 𝔤 × 𝔤 ↦ D.exp p.1 * D.exp p.2) ⁻¹' D.V ∈ 𝓝 ((0 : 𝔤), (0 : 𝔤)) :=
    ((D.continuous_exp.comp continuous_fst).mul
      (D.continuous_exp.comp continuous_snd)).continuousAt.preimage_mem_nhds
        (by simpa [D.exp_zero] using D.isOpen_V.mem_nhds D.one_mem_V)
  have hboth : Uμ ∩ ((fun p : 𝔤 × 𝔤 ↦ D.exp p.1 * D.exp p.2) ⁻¹' D.V) ∩
      (Metric.ball (0 : 𝔤) D.R ×ˢ Metric.ball (0 : 𝔤) D.R) ∈ 𝓝 ((0 : 𝔤), (0 : 𝔤)) :=
    Filter.inter_mem (Filter.inter_mem hUμ_nhds hmul_V)
      (prod_mem_nhds (Metric.ball_mem_nhds 0 D.hR_pos) (Metric.ball_mem_nhds 0 D.hR_pos))
  rw [Metric.mem_nhds_iff] at hboth
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hboth
  let r : ℝ := ρ / 2
  have hr_pos : 0 < r := half_pos hρ_pos
  have hr_lt_ρ : r < ρ := half_lt_self hρ_pos
  have hball_sub_R : Metric.ball (0 : 𝔤) ρ ⊆ Metric.ball (0 : 𝔤) D.R := fun X hX ↦ by
    have hp : (X, (0 : 𝔤)) ∈ Metric.ball ((0 : 𝔤), (0 : 𝔤)) ρ := by
      simpa [Prod.dist_eq, hρ_pos] using hX
    exact (hρ_sub hp).2.1
  have hμ_cd_ball : ContDiffOn ℝ ∞ μ (Metric.ball (0 : 𝔤) ρ ×ˢ Metric.ball (0 : 𝔤) ρ) := by
    refine hμ_cd.mono fun p hp ↦ (hρ_sub ?_).1.1
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hp.1, hp.2⟩
  have hμ_exp : ∀ A ∈ Metric.ball (0 : 𝔤) ρ, ∀ B ∈ Metric.ball (0 : 𝔤) ρ,
      D.exp (μ (A, B)) = D.exp A * D.exp B := fun A hA B hB ↦ by
    have hp : (A, B) ∈ Metric.ball ((0 : 𝔤), (0 : 𝔤)) ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hA, hB⟩
    exact D.exp_log _ (hρ_sub hp).1.2
  -- Build the base open partial homeomorphism `e₀` with target `ball 0 r`.
  let U₀ : Set G := D.exp '' Metric.ball (0 : 𝔤) r
  have hU₀_sub_V : U₀ ⊆ D.V := by
    rintro _ ⟨X, hX, rfl⟩
    exact D.mapsTo_exp (hball_sub_R (Metric.ball_subset_ball hr_lt_ρ.le hX))
  have hU₀_eq : U₀ = D.V ∩ D.log ⁻¹' Metric.ball (0 : 𝔤) r := by
    ext g
    constructor
    · rintro ⟨X, hX, rfl⟩
      have hXR : X ∈ Metric.ball (0 : 𝔤) D.R :=
        hball_sub_R (Metric.ball_subset_ball hr_lt_ρ.le hX)
      exact ⟨D.mapsTo_exp hXR, by simpa [D.log_exp X hXR] using hX⟩
    · rintro ⟨hgV, hgB⟩
      exact ⟨D.log g, hgB, D.exp_log g hgV⟩
  have hU₀_open : IsOpen U₀ := by
    rw [hU₀_eq]
    exact D.continuousOn_log.isOpen_inter_preimage D.isOpen_V Metric.isOpen_ball
  let e₀ : OpenPartialHomeomorph G 𝔤 :=
    { toFun := D.log
      invFun := D.exp
      source := U₀
      target := Metric.ball (0 : 𝔤) r
      map_source' := fun g hg ↦ by
        rw [hU₀_eq] at hg
        exact hg.2
      map_target' := fun X hX ↦ ⟨X, hX, rfl⟩
      left_inv' := fun g hg ↦ D.exp_log g (hU₀_sub_V hg)
      right_inv' := fun X hX ↦
        D.log_exp X (hball_sub_R (Metric.ball_subset_ball hr_lt_ρ.le hX))
      open_source := hU₀_open
      open_target := Metric.isOpen_ball
      continuousOn_toFun := D.continuousOn_log.mono hU₀_sub_V
      continuousOn_invFun := D.continuous_exp.continuousOn }
  let φ : G → OpenPartialHomeomorph G 𝔤 := fun g ↦
    (Homeomorph.mulLeft g⁻¹).transOpenPartialHomeomorph e₀
  let cs : ChartedSpace 𝔤 G :=
    { atlas := Set.range φ
      chartAt := φ
      mem_chart_source := fun g ↦ by
        change g⁻¹ * g ∈ U₀
        rw [inv_mul_cancel]
        exact ⟨0, Metric.mem_ball_self hr_pos, D.exp_zero⟩
      chart_mem_atlas := fun g ↦ ⟨g, rfl⟩ }
  let _ : ChartedSpace 𝔤 G := cs
  have hφ_apply : ∀ g x, φ g x = D.log (g⁻¹ * x) := fun g x ↦ by
    simp [φ, e₀]
  have hφ_symm : ∀ g X, (φ g).symm X = g * D.exp X := fun g X ↦ by
    simp [φ, Homeomorph.mulLeft_symm]
    rfl
  have htrans_smooth : ∀ g₁ g₂ : G,
      ContDiffOn ℝ ∞ ((φ g₁).symm ≫ₕ φ g₂) ((φ g₁).symm ≫ₕ φ g₂).source := by
    intro g₁ g₂ X₀ hX₀
    have hX₀_r : X₀ ∈ Metric.ball (0 : 𝔤) r := hX₀.1
    have hY₀_mem : g₁ * D.exp X₀ ∈ (φ g₂).source := by
      simpa [hφ_symm] using hX₀.2
    let Y₀ : 𝔤 := φ g₂ (g₁ * D.exp X₀)
    have hY₀_r : Y₀ ∈ Metric.ball (0 : 𝔤) r := (φ g₂).map_source hY₀_mem
    have hg_eq : g₂⁻¹ * g₁ * D.exp X₀ = D.exp Y₀ := by
      have h := (φ g₂).left_inv hY₀_mem
      have h' : g₂ * D.exp Y₀ = g₁ * D.exp X₀ := by simpa [hφ_symm, Y₀] using h
      calc g₂⁻¹ * g₁ * D.exp X₀ = g₂⁻¹ * (g₁ * D.exp X₀) := by group
        _ = g₂⁻¹ * (g₂ * D.exp Y₀) := by rw [← h']
        _ = D.exp Y₀ := by group
    have hnegX₀_ρ : -X₀ ∈ Metric.ball (0 : 𝔤) ρ := by
      have h1 : ‖X₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hX₀_r
      simpa [Metric.mem_ball, dist_zero_right] using h1.trans hr_lt_ρ
    have hY₀_ρ : Y₀ ∈ Metric.ball (0 : 𝔤) ρ := Metric.ball_subset_ball hr_lt_ρ.le hY₀_r
    let ψ : 𝔤 → 𝔤 := fun X ↦ μ (Y₀, μ (-X₀, X))
    have hμ1_at : ContDiffAt ℝ ∞ (fun X : 𝔤 ↦ μ (-X₀, X)) X₀ :=
      ContDiffAt.comp (g := μ) (f := fun X : 𝔤 ↦ (-X₀, X)) X₀
        (hμ_cd_ball.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          ⟨hnegX₀_ρ, Metric.ball_subset_ball hr_lt_ρ.le hX₀_r⟩))
        (contDiffAt_const.prodMk contDiffAt_id)
    have hμ1_val : μ (-X₀, X₀) = 0 := by
      change D.log (D.exp (-X₀) * D.exp X₀) = 0
      rw [D.exp_neg, inv_mul_cancel]
      exact D.log_one
    have hψ_at : ContDiffAt ℝ ∞ ψ X₀ := by
      have hmem : (Y₀, μ (-X₀, X₀)) ∈ Metric.ball (0 : 𝔤) ρ ×ˢ Metric.ball (0 : 𝔤) ρ :=
        ⟨hY₀_ρ, hμ1_val.symm ▸ Metric.mem_ball_self hρ_pos⟩
      exact ContDiffAt.comp (g := μ) (f := fun X : 𝔤 ↦ (Y₀, μ (-X₀, X))) X₀
        (hμ_cd_ball.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem))
        (contDiffAt_const.prodMk hμ1_at)
    have hψ_eq : ((φ g₁).symm ≫ₕ φ g₂) =ᶠ[𝓝 X₀] ψ := by
      have hopen : ((φ g₁).symm ≫ₕ φ g₂).source ∈ 𝓝 X₀ :=
        ((φ g₁).symm ≫ₕ φ g₂).open_source.mem_nhds hX₀
      have hX_ρ : Metric.ball (0 : 𝔤) ρ ∈ 𝓝 X₀ :=
        Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hr_lt_ρ.le hX₀_r)
      have hU_ρ : ∀ᶠ X in 𝓝 X₀, μ (-X₀, X) ∈ Metric.ball (0 : 𝔤) ρ :=
        hμ1_at.continuousAt.preimage_mem_nhds
          (by simpa [hμ1_val] using Metric.ball_mem_nhds 0 hρ_pos)
      have hψ_R : ∀ᶠ X in 𝓝 X₀, ψ X ∈ Metric.ball (0 : 𝔤) D.R := by
        have hψ0 : ψ X₀ = Y₀ := by
          simp only [ψ, hμ1_val]
          change D.log (D.exp Y₀ * D.exp 0) = Y₀
          rw [D.exp_zero, mul_one]
          exact D.log_exp Y₀ (hball_sub_R hY₀_ρ)
        exact hψ_at.continuousAt.preimage_mem_nhds
          (hψ0 ▸ Metric.isOpen_ball.mem_nhds (hball_sub_R hY₀_ρ))
      filter_upwards [hopen, hX_ρ, hU_ρ, hψ_R] with X _ hXρ hUρ hψR
      simp only [OpenPartialHomeomorph.trans_apply, hφ_apply, hφ_symm]
      have hprod_eq : g₂⁻¹ * (g₁ * D.exp X) = D.exp (ψ X) := by
        rw [hμ_exp Y₀ hY₀_ρ (μ (-X₀, X)) hUρ, hμ_exp (-X₀) hnegX₀_ρ X hXρ,
          D.exp_neg, ← hg_eq]
        group
      rw [hprod_eq, D.log_exp _ hψR]
    exact (hψ_at.congr_of_eventuallyEq hψ_eq).contDiffWithinAt
  have _ : HasGroupoid G (contDiffGroupoid ∞ 𝓘(ℝ, 𝔤)) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ ↦ ?_⟩
    obtain ⟨g₁, rfl⟩ := he₁
    obtain ⟨g₂, rfl⟩ := he₂
    simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
    exact ⟨htrans_smooth g₁ g₂, htrans_smooth g₂ g₁⟩
  have hman : IsManifold 𝓘(ℝ, 𝔤) ∞ G := IsManifold.mk' 𝓘(ℝ, 𝔤) ∞ G
  have hmul : ContMDiff (𝓘(ℝ, 𝔤).prod 𝓘(ℝ, 𝔤)) 𝓘(ℝ, 𝔤) ∞ (fun p : G × G ↦ p.1 * p.2) := by
    rintro ⟨g₁, g₂⟩
    rw [contMDiffAt_iff]
    refine ⟨(continuous_fst.mul continuous_snd).continuousAt, ?_⟩
    have hlin : ContDiffAt ℝ ∞ (fun p : 𝔤 × 𝔤 ↦ (D.Ad g₂⁻¹ p.1, p.2)) (0, 0) :=
      ((D.Ad g₂⁻¹).contDiff.comp contDiff_fst).prodMk contDiff_snd |>.contDiffAt
    have hcomp : ContDiffAt ℝ ∞ (fun p : 𝔤 × 𝔤 ↦ μ (D.Ad g₂⁻¹ p.1, p.2)) (0, 0) := by
      have hmem :
          (D.Ad g₂⁻¹ (0 : 𝔤), (0 : 𝔤)) ∈ Metric.ball (0 : 𝔤) ρ ×ˢ Metric.ball (0 : 𝔤) ρ := by
        simp [hρ_pos]
      exact ContDiffAt.comp (g := μ) (f := fun p : 𝔤 × 𝔤 ↦ (D.Ad g₂⁻¹ p.1, p.2)) (0, 0)
        (hμ_cd_ball.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem)) hlin
    have hchart0 : (extChartAt (𝓘(ℝ, 𝔤).prod 𝓘(ℝ, 𝔤)) (g₁, g₂)) (g₁, g₂) = (0, 0) := by
      change (D.log (g₁⁻¹ * g₁), D.log (g₂⁻¹ * g₂)) = (0, 0)
      simp [D.log_one]
    rw [hchart0]
    refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
    have h1 : ∀ᶠ p : 𝔤 × 𝔤 in 𝓝 (0, 0), D.Ad g₂⁻¹ p.1 ∈ Metric.ball (0 : 𝔤) ρ :=
      ((D.Ad g₂⁻¹).continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds 0 hρ_pos)
    have h2 : ∀ᶠ p : 𝔤 × 𝔤 in 𝓝 (0, 0), p.2 ∈ Metric.ball (0 : 𝔤) ρ :=
      continuous_snd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds 0 hρ_pos)
    have h3 : ∀ᶠ p : 𝔤 × 𝔤 in 𝓝 (0, 0), μ (D.Ad g₂⁻¹ p.1, p.2) ∈ Metric.ball (0 : 𝔤) D.R :=
      hcomp.continuousAt.preimage_mem_nhds
        (by
          have hμ0 : μ (0, 0) = 0 := by
            change D.log (D.exp 0 * D.exp 0) = 0
            simp [D.exp_zero, D.log_one]
          simpa [hμ0] using Metric.ball_mem_nhds 0 D.hR_pos)
    filter_upwards [h1, h2, h3] with ⟨X, Y⟩ hX hY hμR
    have hlhs :
        (extChartAt 𝓘(ℝ, 𝔤) (g₁ * g₂) ∘ (fun p : G × G ↦ p.1 * p.2) ∘
          (extChartAt (𝓘(ℝ, 𝔤).prod 𝓘(ℝ, 𝔤)) (g₁, g₂)).symm) (X, Y) =
        D.log ((g₁ * g₂)⁻¹ * ((g₁ * D.exp X) * (g₂ * D.exp Y))) := by
      simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, id_eq]
      change φ (g₁ * g₂) ((φ g₁).symm X * (φ g₂).symm Y) = _
      rw [hφ_apply, hφ_symm, hφ_symm]
    rw [hlhs]
    have hmul_eq : (g₁ * g₂)⁻¹ * ((g₁ * D.exp X) * (g₂ * D.exp Y)) =
        D.exp (μ (D.Ad g₂⁻¹ X, Y)) := by
      rw [hμ_exp _ hX _ hY, ← D.conj_exp]
      group
    rw [hmul_eq, D.log_exp _ hμR]
  have hinv : ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, 𝔤) ∞ (fun g : G ↦ g⁻¹) := by
    intro g
    rw [contMDiffAt_iff]
    refine ⟨continuous_inv.continuousAt, ?_⟩
    have hlin : ContDiffAt ℝ ∞ (fun X : 𝔤 ↦ -(D.Ad g X)) 0 :=
      (D.Ad g).contDiff.neg.contDiffAt
    have hchart0 : extChartAt 𝓘(ℝ, 𝔤) g g = 0 := by
      change D.log (g⁻¹ * g) = 0
      simp [D.log_one]
    rw [hchart0]
    refine (hlin.congr_of_eventuallyEq ?_).contDiffWithinAt
    have h1 : ∀ᶠ X : 𝔤 in 𝓝 0, -(D.Ad g X) ∈ Metric.ball (0 : 𝔤) D.R :=
      (D.Ad g).continuous.neg.continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds 0 D.hR_pos)
    filter_upwards [h1] with X hXR
    have hlhs :
        (extChartAt 𝓘(ℝ, 𝔤) g⁻¹ ∘ (fun g : G ↦ g⁻¹) ∘ (extChartAt 𝓘(ℝ, 𝔤) g).symm) X =
        D.log ((g⁻¹)⁻¹ * (g * D.exp X)⁻¹) := by
      simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, id_eq]
      change φ g⁻¹ ((φ g).symm X)⁻¹ = _
      rw [hφ_apply, hφ_symm]
    rw [hlhs]
    have hinv_eq : (g⁻¹)⁻¹ * (g * D.exp X)⁻¹ = D.exp (-(D.Ad g X)) := by
      rw [D.exp_neg, ← D.conj_exp]
      group
    rw [hinv_eq, D.log_exp _ hXR]
  have _ : LieGroup 𝓘(ℝ, 𝔤) ∞ G :=
    { hman with contMDiff_mul := hmul, contMDiff_inv := hinv }
  exact isFiniteDimRealLieGroup_of_lieGroup (E := 𝔤)

end ExpChart

end SmoothChartProof

end TopologicalGroup
