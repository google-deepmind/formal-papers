/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.GrigoryanStoppedDynkin
public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.GrigoryanCaccioppoli

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak

/-!
# Discrete Backward Gaussian-Weighted Caccioppoli Estimates and Non-Explosion

Establishes the discrete Gaussian-weighted annular Caccioppoli recurrence for the resolvent
complements `u_j = 1 - w_j` solving `u_j - u_{j - 1} = (h / 2) Δ_M u_j`, combines iterative dyadic
energy decay with the local De Giorgi subharmonic estimate and stopped Poisson–Dynkin bound, and
proves almost-sure non-explosion of Riemannian Brownian motion in positive dimension under
Grigor'yan's volume-growth integral divergence.

## Main declarations

* `PaperLib.ProbabilityTheory.annular_resolvent_block_bound`: discrete Gaussian-weighted annular
  `L²` Caccioppoli inequality across `m` implicit Euler resolvent steps.
* `PaperLib.ProbabilityTheory.ae_explosionTime_eq_top_of_grigoryan_pos_dim`: almost-sure infinite
  explosion time in positive dimension under Grigor'yan's volume-growth criterion at `y`.

## References

* Karen Habermann, Emmanuel Hartman, *Brownian motion on spaces of discrete regular curves*,
  arXiv:2510.24593 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace
  Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Iterative Annular Volume-Energy Decay Recurrence -/

section IterativeDecay

private lemma nat_add_one_le_four_pow (n : ℕ) : (n : ℝ) + 1 ≤ (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    push_cast; rw [pow_succ]
    linarith [show (1 : ℝ) ≤ (4 : ℝ) ^ k from one_le_pow₀ (by norm_num)]

private lemma iterative_resolvent_energy_decay
    {V : ℝ → ℝ} {a T C c : ℝ} (ha : 0 < a) (hmono : MonotoneOn V (Ici a))
    (hpos : ∀ r ≥ a, 0 < V r)
    (htend : Tendsto (fun R : ℝ ↦ ∫ r in a..R, r / max (Real.log (V r)) 1) atTop atTop)
    (hT : 0 < T) (hC : 0 ≤ C) (hc : 0 < c)
    {J : ℕ → ℕ → ℝ} (hJ0 : ∀ N, 0 ≤ J N 0)
    (hJinit : Tendsto (fun N : ℕ ↦ J N N) atTop (𝓝 0))
    (hstep : ∀ N : ℕ, 1 ≤ N → ∀ n < N,
      let S := ∑ j ∈ Finset.range N, grigoryanTimeStep V a (j + 1)
      let τ := (T / S) * grigoryanTimeStep V a (n + 1)
      J N n ≤ J N (n + 1) +
        C * (τ / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
          Real.exp (-((a * 2 ^ n) ^ 2) / (c * τ))) :
    Tendsto (fun N : ℕ ↦ J N 0) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun N ↦ ∑ j ∈ Finset.range N, grigoryanTimeStep V a (j + 1)
  let α : ℕ → ℝ := fun N ↦ T / S N
  let d : ℝ := a ^ 2 / (2 * c * T)
  have hd_pos : 0 < d := by positivity
  let r : ℝ := Real.exp (-d)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let G : ℝ := r / (1 - r)
  have hG_nonneg : 0 ≤ G := div_nonneg hr_pos.le (sub_pos.mpr hr_lt).le
  have hS_pos : ∀ N ≥ 1, 0 < S N := fun N hN ↦
    Finset.sum_pos' (fun j _ ↦ (grigoryanTimeStep_pos ha (j + 1)).le)
      ⟨0, Finset.mem_range.mpr hN, grigoryanTimeStep_pos ha 1⟩
  have hS_tend : Tendsto S atTop atTop := by
    have htot := (tendsto_sum_grigoryanTimeStep_atTop ha hmono hpos htend).2.1
    have hshift := htot.comp (tendsto_add_atTop_nat 1)
    rw [show S = fun N ↦ (∑ j ∈ Finset.range (N + 1), grigoryanTimeStep V a j) -
        grigoryanTimeStep V a 0 from funext fun N ↦ by
      dsimp only [S]; rw [Finset.sum_range_succ']; ring]
    exact tendsto_atTop_add_const_right atTop (-grigoryanTimeStep V a 0) hshift
  have hα_tend : Tendsto α atTop (𝓝 0) := by
    simpa [α, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hS_tend).const_mul T
  have hα_small : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ α N ≤ 1 / (16 * c) :=
    (eventually_ge_atTop 1).and
      (hα_tend.eventually_le_const (by positivity : (0 : ℝ) < 1 / (16 * c)))
  have hstep_bound :
      ∀ N : ℕ, 1 ≤ N → α N ≤ 1 / (16 * c) →
        J N 0 ≤ J N N + (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N))) := by
    intro N hN1 hα_le
    have hSN_pos : 0 < S N := hS_pos N hN1
    have hα_pos : 0 < α N := div_pos hT hSN_pos
    have hterm_bound : ∀ n ∈ Finset.range N,
        let τ := α N * grigoryanTimeStep V a (n + 1)
        C * (τ / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
          Real.exp (-((a * 2 ^ n) ^ 2) / (c * τ)) ≤
          (4 * C * α N * Real.exp (-(1 / (16 * c * α N)))) * r ^ (n + 1) := by
      intro n hn
      have hτ_le_T : α N * grigoryanTimeStep V a (n + 1) ≤ T := by
        calc α N * grigoryanTimeStep V a (n + 1) ≤ α N * S N :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun j _ ↦ (grigoryanTimeStep_pos ha (j + 1)).le) hn)
                hα_pos.le
          _ = T := by dsimp only [α]; field_simp [hSN_pos.ne']
      let L : ℝ := max (Real.log (V (a * 2 ^ (n + 1)))) 1
      have hL_ge : 1 ≤ L := le_max_right _ 1
      have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge
      have hV_pos : 0 < V (a * 2 ^ (n + 1)) :=
        hpos _ (le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num)))
      have hdt_pos : 0 < grigoryanTimeStep V a (n + 1) := grigoryanTimeStep_pos ha (n + 1)
      have hdt_eq : grigoryanTimeStep V a (n + 1) = 4 * (a * 2 ^ n) ^ 2 / L := by
        rw [grigoryanTimeStep_apply, show (a * 2 ^ (n + 1)) ^ 2 = 4 * (a * 2 ^ n) ^ 2 by
          rw [pow_succ]; ring]
      have hratio_le : α N * grigoryanTimeStep V a (n + 1) / (a * 2 ^ n) ^ 2 ≤ 4 * α N := by
        rw [hdt_eq, show α N * (4 * (a * 2 ^ n) ^ 2 / L) / (a * 2 ^ n) ^ 2 = 4 * α N / L by
          field_simp [ha.ne']]
        exact div_le_self (by positivity) hL_ge
      have h2 : L / (8 * c * α N) =
          (a * 2 ^ n) ^ 2 / (2 * c * (α N * grigoryanTimeStep V a (n + 1))) := by
        rw [hdt_eq]; field_simp [ha.ne', hα_pos.ne', hL_pos.ne', hc.ne']; ring
      have h3 : d * (4 : ℝ) ^ n = (a * 2 ^ n) ^ 2 / (2 * c * T) := by
        dsimp only [d]
        rw [mul_pow, ← pow_mul, show (2 : ℝ) ^ (n * 2) = (4 : ℝ) ^ n by
          rw [mul_comm, pow_mul]; norm_num]
        ring
      have hinv2 : (a * 2 ^ n) ^ 2 / (2 * c * T) ≤
          (a * 2 ^ n) ^ 2 / (2 * c * (α N * grigoryanTimeStep V a (n + 1))) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hτ_le_T (by positivity))
      have h1 : (a * 2 ^ n) ^ 2 / (c * (α N * grigoryanTimeStep V a (n + 1))) =
          (a * 2 ^ n) ^ 2 / (2 * c * (α N * grigoryanTimeStep V a (n + 1))) +
            (a * 2 ^ n) ^ 2 / (2 * c * (α N * grigoryanTimeStep V a (n + 1))) := by ring
      have hneg_arg : -((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1))) =
          -((a * 2 ^ n) ^ 2 / (c * (α N * grigoryanTimeStep V a (n + 1)))) := by ring
      have hexp_arg : -((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1))) ≤
          -(L / (8 * c * α N)) - d * (4 : ℝ) ^ n := by linarith
      have h16 : 2 ≤ 1 / (8 * c * α N) := by
        have hmul : α N * (16 * c) ≤ 1 := by
          calc α N * (16 * c) ≤ (1 / (16 * c)) * (16 * c) :=
                mul_le_mul_of_nonneg_right hα_le (by positivity)
            _ = 1 := by field_simp [hc.ne']
        rw [le_div_iff₀ (by positivity : 0 < 8 * c * α N)]; linarith
      have h_arg_tot : Real.log (V (a * 2 ^ (n + 1))) +
            (-((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1)))) ≤
          -(1 / (16 * c * α N)) + (n + 1 : ℕ) * (-d) := by
        have hlog_le : Real.log (V (a * 2 ^ (n + 1))) ≤ L := le_max_left _ 1
        have hL_two : L ≤ L / (16 * c * α N) := by
          calc L = L * 1 := (mul_one L).symm
            _ ≤ L * (1 / (16 * c * α N)) := mul_le_mul_of_nonneg_left (by
                have : 1 / (16 * c * α N) = (1 / 2) * (1 / (8 * c * α N)) := by ring
                linarith) hL_pos.le
            _ = L / (16 * c * α N) := by ring
        have hL_16 : 1 / (16 * c * α N) ≤ L / (16 * c * α N) :=
          div_le_div_of_nonneg_right hL_ge (by positivity)
        have hL_split : L / (8 * c * α N) = L / (16 * c * α N) + L / (16 * c * α N) := by ring
        have hdn : d * ((n : ℝ) + 1) ≤ d * (4 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (nat_add_one_le_four_pow n) hd_pos.le
        push_cast; linarith
      have hexp_split : V (a * 2 ^ (n + 1)) *
            Real.exp (-((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1)))) ≤
          Real.exp (-(1 / (16 * c * α N))) * r ^ (n + 1) := by
        rw [← Real.exp_log hV_pos, ← Real.exp_add]
        calc Real.exp (Real.log (V (a * 2 ^ (n + 1))) +
              (-((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1)))))
            ≤ Real.exp (-(1 / (16 * c * α N)) + (n + 1 : ℕ) * (-d)) :=
              Real.exp_le_exp.mpr h_arg_tot
          _ = Real.exp (-(1 / (16 * c * α N))) * r ^ (n + 1) := by
              rw [Real.exp_add, Real.exp_natCast_mul]
      calc C * ((α N * grigoryanTimeStep V a (n + 1)) / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
            Real.exp (-((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1))))
          = C * ((α N * grigoryanTimeStep V a (n + 1)) / (a * 2 ^ n) ^ 2) *
              (V (a * 2 ^ (n + 1)) *
                Real.exp (-((a * 2 ^ n) ^ 2) / (c * (α N * grigoryanTimeStep V a (n + 1))))) := by
              ring
        _ ≤ (C * (4 * α N)) * (Real.exp (-(1 / (16 * c * α N))) * r ^ (n + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hratio_le hC) hexp_split
                (by positivity) (by positivity)
        _ = (4 * C * α N * Real.exp (-(1 / (16 * c * α N)))) * r ^ (n + 1) := by ring
    have htele : ∀ k : ℕ, k ≤ N → J N 0 ≤ J N k +
        ∑ n ∈ Finset.range k,
          (let τ := α N * grigoryanTimeStep V a (n + 1)
          C * (τ / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
            Real.exp (-((a * 2 ^ n) ^ 2) / (c * τ))) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h2 := hstep N hN1 k hk
        dsimp only at h2; rw [Finset.sum_range_succ]; linarith [ih (Nat.le_of_succ_le hk)]
    have hsum_r : ∑ n ∈ Finset.range N, r ^ (n + 1) ≤ G := by
      rw [show (∑ n ∈ Finset.range N, r ^ (n + 1)) = r * ∑ n ∈ Finset.range N, r ^ n by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      have hgeom : ∑ n ∈ Finset.range N, r ^ n ≤ (1 - r)⁻¹ := by
        rw [geom_sum_eq hr_lt.ne, show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
          have : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt.ne
          have : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
          field_simp; ring, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hr_lt).le)
          (sub_le_self 1 (pow_nonneg hr_pos.le N))
      calc r * ∑ n ∈ Finset.range N, r ^ n ≤ r * (1 - r)⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom hr_pos.le
        _ = G := by dsimp only [G]; rw [div_eq_mul_inv]
    have hsum_terms : ∑ n ∈ Finset.range N,
        (let τ := α N * grigoryanTimeStep V a (n + 1)
        C * (τ / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
          Real.exp (-((a * 2 ^ n) ^ 2) / (c * τ))) ≤
          (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N))) := by
      calc ∑ n ∈ Finset.range N,
            (let τ := α N * grigoryanTimeStep V a (n + 1)
            C * (τ / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
              Real.exp (-((a * 2 ^ n) ^ 2) / (c * τ)))
          ≤ ∑ n ∈ Finset.range N,
              (4 * C * α N * Real.exp (-(1 / (16 * c * α N)))) * r ^ (n + 1) :=
                Finset.sum_le_sum hterm_bound
        _ = (4 * C * α N * Real.exp (-(1 / (16 * c * α N)))) *
              ∑ n ∈ Finset.range N, r ^ (n + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ (4 * C * α N * Real.exp (-(1 / (16 * c * α N)))) * G :=
              mul_le_mul_of_nonneg_left hsum_r (by positivity)
        _ = (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N))) := by ring
    linarith [htele N le_rfl]
  have hbound_ev : (fun N : ℕ ↦ J N 0) ≤ᶠ[atTop]
      fun N : ℕ ↦ J N N + (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N))) :=
    hα_small.mono fun N ⟨hN1, hα_le⟩ ↦ hstep_bound N hN1 hα_le
  have hexp_ev : (fun N : ℕ ↦ (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N)))) ≤ᶠ[atTop]
      fun N : ℕ ↦ (64 * C * G * c) * α N ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hα_pos : 0 < α N := div_pos hT (hS_pos N hN1)
    have hinv : Real.exp (-(1 / (16 * c * α N))) ≤ 16 * c * α N := by
      have h1 : 1 / (16 * c * α N) ≤ Real.exp (1 / (16 * c * α N)) := by
        linarith [Real.add_one_le_exp (1 / (16 * c * α N))]
      rw [Real.exp_neg]
      calc (Real.exp (1 / (16 * c * α N)))⁻¹ ≤ (1 / (16 * c * α N))⁻¹ :=
            inv_anti₀ (by positivity) h1
        _ = 16 * c * α N := by field_simp [hc.ne', hα_pos.ne']
    calc (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N)))
        ≤ (4 * C * G) * α N * (16 * c * α N) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (64 * C * G * c) * α N ^ 2 := by ring
  have herr_tend :
      Tendsto (fun N : ℕ ↦ (4 * C * G) * α N * Real.exp (-(1 / (16 * c * α N)))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hα_tend.pow 2).const_mul (64 * C * G * c))
      (hα_small.mono fun N ⟨hN1, _⟩ ↦ by
        have hα_pos : 0 < α N := div_pos hT (hS_pos N hN1); positivity)
      hexp_ev
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hJinit.add herr_tend) (Eventually.of_forall hJ0) hbound_ev

end IterativeDecay

/-! ### 2. Discrete Gaussian-Weighted Caccioppoli Inequality -/

section DiscreteCaccioppoli

private lemma mgradient_comp_scalar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {g : M → ℝ} {φ φ' : ℝ → ℝ} (hg : MDifferentiable I 𝓘(ℝ) g)
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (x : M) :
    mgradient I (fun y ↦ φ (g y)) x = φ' (g x) • mgradient I g x := by
  apply (eq_mgradient_iff.mpr fun v ↦ ?_).symm
  change inner ℝ (φ' (g x) • mgradient I g x) v = mvfderiv I (φ ∘ g) x v
  rw [real_inner_smul_left, inner_mgradient,
    TauCeti.mvfderiv_scalar_comp (hg x) (hφ (g x)).differentiableAt,
    (hφ (g x)).deriv, smul_apply, smul_eq_mul]

private lemma gaussian_caccioppoli_pointwise
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {h η u_c u_p ξ_c ξ_p : ℝ} {g_η g_ξ g_u : F}
    (hh : 0 < h) (hξ_le : ξ_c ≤ ξ_p) (hξ_diff1 : 2 * (ξ_p - ξ_c) ≤ 1)
    (hg_ξ : 4 * h * ‖g_ξ‖ ^ 2 ≤ ξ_p - ξ_c) :
    let E_c := Real.exp (2 * ξ_c)
    let E_p := Real.exp (2 * ξ_p)
    let g_Φ : F := (η ^ 2 * E_c) • g_u + (2 * η ^ 2 * E_c * u_c) • g_ξ +
      (2 * η * E_c * u_c) • g_η
    η ^ 2 * E_c * u_c ^ 2 - η ^ 2 * E_p * u_p ^ 2 ≤
      2 * η ^ 2 * E_c * u_c * (u_c - u_p) + h * ⟪g_Φ, g_u⟫_ℝ +
        2 * h * E_c * u_c ^ 2 * ‖g_η‖ ^ 2 := by
  intro E_c E_p g_Φ
  let t : ℝ := 2 * (ξ_p - ξ_c)
  have ht_nn : 0 ≤ t := by dsimp only [t]; linarith
  have hE_c_pos : 0 < E_c := Real.exp_pos _
  have hexp_t : 1 - Real.exp (-t) ≥ ξ_p - ξ_c := by
    have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hprod : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have h2 : (1 + t) * Real.exp (-t) ≤ (1 + t) * (1 - t / 2) := by
      have hmul : (1 + t) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      have hquad : 1 ≤ (1 + t) * (1 - t / 2) := by nlinarith [ht_nn, hξ_diff1]
      linarith
    have hle : Real.exp (-t) ≤ 1 - t / 2 :=
      le_of_mul_le_mul_left h2 (by linarith)
    dsimp only [t] at hle; linarith
  have hE_p_eq : E_p = E_c * Real.exp t := by
    dsimp only [E_p, E_c, t]; rw [← Real.exp_add]; congr 1; ring
  have hcs_time : 2 * u_c * u_p ≤ Real.exp (-t) * u_c ^ 2 + Real.exp t * u_p ^ 2 := by
    have hsq : 0 ≤ (Real.exp (-t / 2) * u_c - Real.exp (t / 2) * u_p) ^ 2 := sq_nonneg _
    have he1 : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have he2 : Real.exp (t / 2) ^ 2 = Real.exp t := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have he3 : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
      rw [← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
    have hexp_sq : (Real.exp (-t / 2) * u_c - Real.exp (t / 2) * u_p) ^ 2 =
        Real.exp (-t) * u_c ^ 2 - 2 * u_c * u_p + Real.exp t * u_p ^ 2 := by
      calc (Real.exp (-t / 2) * u_c - Real.exp (t / 2) * u_p) ^ 2
          = Real.exp (-t / 2) ^ 2 * u_c ^ 2 -
              2 * (Real.exp (-t / 2) * Real.exp (t / 2)) * u_c * u_p +
              Real.exp (t / 2) ^ 2 * u_p ^ 2 := by ring
        _ = Real.exp (-t) * u_c ^ 2 - 2 * u_c * u_p + Real.exp t * u_p ^ 2 := by
            rw [he1, he2, he3]; ring
    linarith [hsq, hexp_sq]
  have htime_part : η ^ 2 * E_c * u_c ^ 2 - η ^ 2 * E_p * u_p ^ 2 +
      (ξ_p - ξ_c) * η ^ 2 * E_c * u_c ^ 2 ≤ 2 * η ^ 2 * E_c * u_c * (u_c - u_p) := by
    rw [hE_p_eq]
    have hmul1 : η ^ 2 * E_c * (2 * u_c * u_p) ≤
        η ^ 2 * E_c * (Real.exp (-t) * u_c ^ 2 + Real.exp t * u_p ^ 2) :=
      mul_le_mul_of_nonneg_left hcs_time (mul_nonneg (sq_nonneg η) hE_c_pos.le)
    have hmul2 : (ξ_p - ξ_c) * (η ^ 2 * E_c * u_c ^ 2) ≤
        (1 - Real.exp (-t)) * (η ^ 2 * E_c * u_c ^ 2) :=
      mul_le_mul_of_nonneg_right hexp_t
        (mul_nonneg (mul_nonneg (sq_nonneg η) hE_c_pos.le) (sq_nonneg u_c))
    nlinarith
  have hsq1 : 0 ≤ ‖η • g_u + (2 * η * u_c) • g_ξ‖ ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ‖η • g_u + (2 * u_c) • g_η‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    inner_smul_left, inner_smul_right, conj_trivial] at hsq1 hsq2
  have hsq1' : 0 ≤ η ^ 2 * ‖g_u‖ ^ 2 + 4 * η ^ 2 * u_c ^ 2 * ‖g_ξ‖ ^ 2 +
      4 * η ^ 2 * u_c * ⟪g_ξ, g_u⟫_ℝ := by
    rw [real_inner_comm] at hsq1
    nlinarith [hsq1, sq_abs η, sq_abs (2 * η * u_c)]
  have hsq2' : 0 ≤ η ^ 2 * ‖g_u‖ ^ 2 + 4 * u_c ^ 2 * ‖g_η‖ ^ 2 +
      4 * η * u_c * ⟪g_η, g_u⟫_ℝ := by
    rw [real_inner_comm] at hsq2
    nlinarith [hsq2, sq_abs η, sq_abs (2 * u_c)]
  have hinner_exp : ⟪g_Φ, g_u⟫_ℝ =
      E_c * (η ^ 2 * ‖g_u‖ ^ 2 + 2 * η ^ 2 * u_c * ⟪g_ξ, g_u⟫_ℝ +
        2 * η * u_c * ⟪g_η, g_u⟫_ℝ) := by
    dsimp only [g_Φ]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hgrad_part : -2 * h * η ^ 2 * E_c * u_c ^ 2 * ‖g_ξ‖ ^ 2 -
      2 * h * E_c * u_c ^ 2 * ‖g_η‖ ^ 2 ≤ h * ⟪g_Φ, g_u⟫_ℝ := by
    rw [hinner_exp]
    have hm1 := mul_nonneg (mul_nonneg (half_pos hh).le hE_c_pos.le) hsq1'
    have hm2 := mul_nonneg (mul_nonneg (half_pos hh).le hE_c_pos.le) hsq2'
    linarith
  have habsorb : 2 * h * η ^ 2 * E_c * u_c ^ 2 * ‖g_ξ‖ ^ 2 ≤
      (ξ_p - ξ_c) * η ^ 2 * E_c * u_c ^ 2 := by
    have h24 : 2 * h * ‖g_ξ‖ ^ 2 ≤ ξ_p - ξ_c :=
      le_trans (by nlinarith [hh.le, sq_nonneg ‖g_ξ‖]) hg_ξ
    have hnn : 0 ≤ η ^ 2 * E_c * u_c ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg η) hE_c_pos.le) (sq_nonneg u_c)
    nlinarith
  linarith [htime_part, hgrad_part, habsorb]

private lemma annular_resolvent_single_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {y : M} {D h δ s_c : ℝ} (hD : 0 < D) (hh : 0 < h) (hδ_pos : 0 < δ) (hh_le_δ : h ≤ δ)
    (hsmall : 2 * D ^ 2 * h ≤ 512 * δ ^ 2) (hs_c_ge : δ ≤ s_c) (hs_c_le : s_c ≤ 2 * δ)
    {ζ η u_c u_p : M → ℝ}
    (hζ_cd : ContMDiff I 𝓘(ℝ) ∞ ζ) (hζ_01 : ∀ x : M, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hζ_supp : tsupport ζ ⊆ ball y (3 * D / 2)) (hζ_grad' : ∀ z : M, ‖mgradient I ζ z‖ ≤ 4 / D)
    (hη_cd : ContMDiff I 𝓘(ℝ) ∞ η) (hη_comp : HasCompactSupport η)
    (hη_one : ∀ x ∈ closedBall y (3 * D / 2), η x = 1)
    (hη_supp : tsupport η ⊆ ball y (2 * D)) (hη_grad' : ∀ z : M, ‖mgradient I η z‖ ≤ 4 / D)
    (hu_c_cd : ContMDiff I 𝓘(ℝ) ∞ u_c) (hu_p_cd : ContMDiff I 𝓘(ℝ) ∞ u_p)
    (hu_c_01 : ∀ z ∈ ball y (2 * D), 0 ≤ u_c z ∧ u_c z ≤ 1)
    (hu_pde_supp :
      let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∀ z ∈ tsupport η, u_c z - u_p z = (h / 2) * laplaceBeltrami I u_c z) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let ξ_c : M → ℝ := fun z ↦ -(D ^ 2 * (1 - ζ z) ^ 2) / (512 * s_c)
    let ξ_p : M → ℝ := fun z ↦ -(D ^ 2 * (1 - ζ z) ^ 2) / (512 * (s_c + h))
    ∫ z, (η z) ^ 2 * Real.exp (2 * ξ_c z) * (u_c z) ^ 2 ∂riemannianVolume I M ≤
      ∫ z, (η z) ^ 2 * Real.exp (2 * ξ_p z) * (u_p z) ^ 2 ∂riemannianVolume I M +
        32 * (h / D ^ 2) * geodesicBallVolume I y (2 * D) *
          Real.exp (-(D ^ 2) / (512 * δ)) := by
  dsimp only
  let _ : ProperSpace M := properSpace_of_completeSpace I
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let s_p : ℝ := s_c + h
  have hs_c_pos : 0 < s_c := hδ_pos.trans_le hs_c_ge
  have hs_p_pos : 0 < s_p := by dsimp only [s_p]; linarith
  let ξ_c : M → ℝ := fun z ↦ -(D ^ 2 * (1 - ζ z) ^ 2) / (512 * s_c)
  let ξ_p : M → ℝ := fun z ↦ -(D ^ 2 * (1 - ζ z) ^ 2) / (512 * s_p)
  have hξ_c_cd : ContMDiff I 𝓘(ℝ) ∞ ξ_c :=
    ((contMDiff_const.mul ((contMDiff_const.sub hζ_cd).pow 2)).neg).div_const (512 * s_c)
  have hξ_p_cd : ContMDiff I 𝓘(ℝ) ∞ ξ_p :=
    ((contMDiff_const.mul ((contMDiff_const.sub hζ_cd).pow 2)).neg).div_const (512 * s_p)
  have hexp_c_cd : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ Real.exp (2 * ξ_c z)) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hξ_c_cd)
  have hexp_p_cd : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ Real.exp (2 * ξ_p z)) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hξ_p_cd)
  let Φ : M → ℝ := fun z ↦ (η z) ^ 2 * Real.exp (2 * ξ_c z) * u_c z
  have hΦ_cd : ContMDiff I 𝓘(ℝ) ∞ Φ := ((hη_cd.pow 2).mul hexp_c_cd).mul hu_c_cd
  have hΦ_comp : HasCompactSupport Φ :=
    HasCompactSupport.intro hη_comp fun z hz ↦ by
      dsimp only [Φ]; rw [image_eq_zero_of_notMem_tsupport hz]; ring
  have hgreen := integral_mul_laplaceBeltrami (hΦ_cd.of_le (by simp)) hΦ_comp
    (hu_c_cd.of_le (by simp))
  have hmgrad_η2 : ∀ z : M, mgradient I (fun x ↦ (η x) ^ 2) z = (2 * η z) • mgradient I η z :=
    fun z ↦ mgradient_comp_scalar (hη_cd.of_le (by simp) |>.mdifferentiable one_ne_zero)
      (fun t ↦ by simpa using hasDerivAt_pow 2 t) z
  have hmgrad_exp : ∀ z : M, mgradient I (fun x ↦ Real.exp (2 * ξ_c x)) z =
      (2 * Real.exp (2 * ξ_c z)) • mgradient I ξ_c z := fun z ↦
    mgradient_comp_scalar (φ := fun t : ℝ ↦ Real.exp (2 * t))
      (φ' := fun t : ℝ ↦ 2 * Real.exp (2 * t))
      (hξ_c_cd.of_le (by simp) |>.mdifferentiable one_ne_zero)
      (fun t ↦ by
        refine (((hasDerivAt_id t).const_mul 2).exp).congr_deriv ?_
        dsimp only [id]; ring) z
  have hmgrad_ξ : ∀ z : M, mgradient I ξ_c z =
      (2 * D ^ 2 * (1 - ζ z) / (512 * s_c)) • mgradient I ζ z := fun z ↦
    mgradient_comp_scalar
      (φ := fun t : ℝ ↦ -(D ^ 2 * (1 - t) ^ 2) / (512 * s_c))
      (φ' := fun t : ℝ ↦ 2 * D ^ 2 * (1 - t) / (512 * s_c))
      (hζ_cd.of_le (by simp) |>.mdifferentiable one_ne_zero)
      (fun t ↦ by
        have hd1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_of_eventuallyEq
            (.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
        have hd2 := (((hd1.pow 2).const_mul (D ^ 2)).neg.div_const
            (512 * s_c)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
        refine hd2.congr_deriv ?_
        ring) z
  have hmgrad_Φ : ∀ z : M, mgradient I Φ z =
      ((η z) ^ 2 * Real.exp (2 * ξ_c z)) • mgradient I u_c z +
        (2 * (η z) ^ 2 * Real.exp (2 * ξ_c z) * u_c z) • mgradient I ξ_c z +
        (2 * η z * Real.exp (2 * ξ_c z) * u_c z) • mgradient I η z := by
    intro z
    have hmd_η2 : MDifferentiable I 𝓘(ℝ) (fun x ↦ (η x) ^ 2) :=
      ((hη_cd.pow 2).of_le (by simp)).mdifferentiable one_ne_zero
    have hmd_exp : MDifferentiable I 𝓘(ℝ) (fun x ↦ Real.exp (2 * ξ_c x)) :=
      (hexp_c_cd.of_le (by simp)).mdifferentiable one_ne_zero
    have hmd_u : MDifferentiable I 𝓘(ℝ) u_c :=
      (hu_c_cd.of_le (by simp)).mdifferentiable one_ne_zero
    have h1 := congrFun (mgradient_mul (hmd_η2.mul hmd_exp) hmd_u) z
    have h2 := congrFun (mgradient_mul hmd_η2 hmd_exp) z
    change mgradient I
        (((fun x ↦ (η x) ^ 2) * fun x ↦ Real.exp (2 * ξ_c x)) * u_c) z = _
    rw [h1, h2, hmgrad_η2 z, hmgrad_exp z]
    dsimp only [Pi.mul_apply]
    simp only [smul_add, smul_smul]
    rw [show u_c z * (η z ^ 2 * (2 * Real.exp (2 * ξ_c z))) =
        2 * η z ^ 2 * Real.exp (2 * ξ_c z) * u_c z by ring,
      show u_c z * (Real.exp (2 * ξ_c z) * (2 * η z)) =
        2 * η z * Real.exp (2 * ξ_c z) * u_c z by ring]
    abel
  have hint_a : Integrable (fun z ↦ 2 * (η z) ^ 2 * Real.exp (2 * ξ_c z) *
      u_c z * (u_c z - u_p z)) (riemannianVolume I M) :=
    (((((continuous_const.mul (hη_cd.continuous.pow 2)).mul
      hexp_c_cd.continuous).mul hu_c_cd.continuous).mul
      (hu_c_cd.continuous.sub hu_p_cd.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hη_comp fun z hz ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply, image_eq_zero_of_notMem_tsupport hz]; ring))
  have hint_b : Integrable (fun z ↦ h * ⟪mgradient I Φ z, mgradient I u_c z⟫_ℝ)
      (riemannianVolume I M) :=
    (continuous_const.mul (continuous_inner_mgradient (hΦ_cd.of_le (by simp))
      (hu_c_cd.of_le (by simp)))).integrable_of_hasCompactSupport
      ((hΦ_comp.inner_mgradient (I := I) (mgradient I u_c)).mul_left)
  have hpde_zero : ∫ z, (2 * (η z) ^ 2 * Real.exp (2 * ξ_c z) * u_c z * (u_c z - u_p z) +
      h * ⟪mgradient I Φ z, mgradient I u_c z⟫_ℝ) ∂riemannianVolume I M = 0 := by
    rw [integral_add hint_a hint_b, integral_const_mul]
    have ha_eq : ∫ z, 2 * (η z) ^ 2 * Real.exp (2 * ξ_c z) * u_c z * (u_c z - u_p z)
          ∂riemannianVolume I M =
        h * ∫ z, Φ z * laplaceBeltrami I u_c z ∂riemannianVolume I M := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only [Φ]
      by_cases hzs : z ∈ tsupport η
      · rw [hu_pde_supp z hzs]; ring
      · rw [image_eq_zero_of_notMem_tsupport hzs]; ring
    rw [ha_eq]
    nlinarith [hgreen]
  have hint_Wc : Integrable (fun z ↦ (η z) ^ 2 * Real.exp (2 * ξ_c z) * (u_c z) ^ 2)
      (riemannianVolume I M) :=
    (((hη_cd.continuous.pow 2).mul hexp_c_cd.continuous).mul
      (hu_c_cd.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hη_comp fun z hz ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply, image_eq_zero_of_notMem_tsupport hz]; ring)
  have hint_Wp : Integrable (fun z ↦ (η z) ^ 2 * Real.exp (2 * ξ_p z) * (u_p z) ^ 2)
      (riemannianVolume I M) :=
    (((hη_cd.continuous.pow 2).mul hexp_p_cd.continuous).mul
      (hu_p_cd.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hη_comp fun z hz ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply, image_eq_zero_of_notMem_tsupport hz]; ring)
  have hint_err : Integrable (fun z ↦ 2 * h * Real.exp (2 * ξ_c z) * (u_c z) ^ 2 *
      ‖mgradient I η z‖ ^ 2) (riemannianVolume I M) :=
    ((((continuous_const.mul hexp_c_cd.continuous).mul (hu_c_cd.continuous.pow 2)).mul
      (continuous_norm_sq_mgradient (hη_cd.of_le (by simp)))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hη_comp fun z hz ↦ by
        simp only [Pi.mul_apply]
        rw [mgradient_eq_zero_of_notMem_tsupport_domain hz]; simp))
  have hint_pde : Integrable (fun z ↦ 2 * (η z) ^ 2 * Real.exp (2 * ξ_c z) *
      u_c z * (u_c z - u_p z) +
      h * ⟪mgradient I Φ z, mgradient I u_c z⟫_ℝ) (riemannianVolume I M) :=
    hint_a.add hint_b
  have hint_rhs : Integrable (fun z ↦
      (2 * (η z) ^ 2 * Real.exp (2 * ξ_c z) * u_c z * (u_c z - u_p z) +
        h * ⟪mgradient I Φ z, mgradient I u_c z⟫_ℝ) +
      2 * h * Real.exp (2 * ξ_c z) * (u_c z) ^ 2 * ‖mgradient I η z‖ ^ 2)
      (riemannianVolume I M) := hint_pde.add hint_err
  have hpw_step : ∀ z : M,
      (η z) ^ 2 * Real.exp (2 * ξ_c z) * (u_c z) ^ 2 -
        (η z) ^ 2 * Real.exp (2 * ξ_p z) * (u_p z) ^ 2 ≤
      (2 * (η z) ^ 2 * Real.exp (2 * ξ_c z) * u_c z * (u_c z - u_p z) +
        h * ⟪mgradient I Φ z, mgradient I u_c z⟫_ℝ) +
      2 * h * Real.exp (2 * ξ_c z) * (u_c z) ^ 2 * ‖mgradient I η z‖ ^ 2 := by
    intro z
    have hξ_diff_eq : ξ_p z - ξ_c z =
        D ^ 2 * (1 - ζ z) ^ 2 * h / (512 * s_c * s_p) := by
      dsimp only [ξ_c, ξ_p, s_p]
      field_simp [hs_c_pos.ne', hs_p_pos.ne']; ring
    have hξ_le : ξ_c z ≤ ξ_p z := by
      have hnn : 0 ≤ D ^ 2 * (1 - ζ z) ^ 2 * h / (512 * s_c * s_p) := by positivity
      linarith [hξ_diff_eq]
    have h1ζ_01 : 0 ≤ 1 - ζ z ∧ 1 - ζ z ≤ 1 :=
      ⟨by linarith [(hζ_01 z).2], by linarith [(hζ_01 z).1]⟩
    have hξ_diff1 : 2 * (ξ_p z - ξ_c z) ≤ 1 := by
      rw [hξ_diff_eq, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h1ζ_sq : (1 - ζ z) ^ 2 ≤ 1 := by nlinarith [h1ζ_01.1, h1ζ_01.2]
      have hs_prod_ge : δ ^ 2 ≤ s_c * s_p := by
        have hp_ge : δ ≤ s_p := by dsimp only [s_p]; linarith
        nlinarith [hδ_pos]
      calc 2 * (D ^ 2 * (1 - ζ z) ^ 2 * h) ≤ 2 * (D ^ 2 * 1 * h) := by gcongr
        _ = 2 * D ^ 2 * h := by ring
        _ ≤ 512 * δ ^ 2 := hsmall
        _ ≤ 1 * (512 * s_c * s_p) := by linarith
    have hg_ξ_le : 4 * h * ‖mgradient I ξ_c z‖ ^ 2 ≤ ξ_p z - ξ_c z := by
      have hnum_nn : 0 ≤ 2 * D ^ 2 * (1 - ζ z) / (512 * s_c) :=
        div_nonneg (mul_nonneg (by positivity) h1ζ_01.1) (by positivity)
      have h8_nn : 0 ≤ 8 * D * (1 - ζ z) / (512 * s_c) :=
        div_nonneg (mul_nonneg (by positivity) h1ζ_01.1) (by positivity)
      have hn_le : ‖mgradient I ξ_c z‖ ≤ 8 * D * (1 - ζ z) / (512 * s_c) := by
        rw [hmgrad_ξ z, norm_smul, Real.norm_of_nonneg hnum_nn]
        calc (2 * D ^ 2 * (1 - ζ z) / (512 * s_c)) * ‖mgradient I ζ z‖
            ≤ (2 * D ^ 2 * (1 - ζ z) / (512 * s_c)) * (4 / D) :=
              mul_le_mul_of_nonneg_left (hζ_grad' z) hnum_nn
          _ = 8 * D * (1 - ζ z) / (512 * s_c) := by
              field_simp [hD.ne', hs_c_pos.ne']; ring
      have hsq_le : 4 * h * ‖mgradient I ξ_c z‖ ^ 2 ≤
          D ^ 2 * (1 - ζ z) ^ 2 * h / (2 * 512 * s_c ^ 2) := by
        calc 4 * h * ‖mgradient I ξ_c z‖ ^ 2
            ≤ 4 * h * (8 * D * (1 - ζ z) / (512 * s_c)) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (sq_le_sq' (by linarith [norm_nonneg (mgradient I ξ_c z), h8_nn]) hn_le)
                (by positivity)
          _ = D ^ 2 * (1 - ζ z) ^ 2 * h / (2 * 512 * s_c ^ 2) := by
              field_simp [hs_c_pos.ne']; ring
      have hs_p_le : s_p ≤ 2 * s_c := by
        have hc_ge : h ≤ s_c := hh_le_δ.trans hs_c_ge
        dsimp only [s_p]; linarith
      rw [hξ_diff_eq]
      exact hsq_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [hs_c_pos, hs_p_le]))
    have hgp := gaussian_caccioppoli_pointwise (F := TangentSpace I z) hh hξ_le hξ_diff1 hg_ξ_le
      (η := η z) (u_c := u_c z) (u_p := u_p z)
      (g_η := mgradient I η z) (g_u := mgradient I u_c z)
    dsimp only at hgp
    rw [← hmgrad_Φ z] at hgp
    linarith
  have hint_lhs_diff : Integrable (fun z ↦
      (η z) ^ 2 * Real.exp (2 * ξ_c z) * (u_c z) ^ 2 -
        (η z) ^ 2 * Real.exp (2 * ξ_p z) * (u_p z) ^ 2)
      (riemannianVolume I M) := hint_Wc.sub hint_Wp
  have hint_ineq := integral_mono hint_lhs_diff hint_rhs hpw_step
  rw [integral_sub hint_Wc hint_Wp, integral_add hint_pde hint_err, hpde_zero, zero_add]
    at hint_ineq
  have herr_bound : ∫ z, 2 * h * Real.exp (2 * ξ_c z) * (u_c z) ^ 2 *
        ‖mgradient I η z‖ ^ 2 ∂riemannianVolume I M ≤
      32 * (h / D ^ 2) * geodesicBallVolume I y (2 * D) *
        Real.exp (-(D ^ 2) / (512 * δ)) := by
    have hset_err : ∫ z in ball y (2 * D),
          2 * h * Real.exp (2 * ξ_c z) * (u_c z) ^ 2 *
            ‖mgradient I η z‖ ^ 2 ∂riemannianVolume I M =
        ∫ z, 2 * h * Real.exp (2 * ξ_c z) * (u_c z) ^ 2 *
          ‖mgradient I η z‖ ^ 2 ∂riemannianVolume I M :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        rw [mgradient_eq_zero_of_notMem_tsupport_domain fun hm ↦ hz (hη_supp hm)]; simp
    rw [← hset_err]
    have hball_fin : riemannianVolume I M (ball y (2 * D)) ≠ ⊤ :=
      (riemannianVolume_ball_lt_top_of_properSpace I y (2 * D)).ne
    let C_err : ℝ := 32 * (h / D ^ 2) * Real.exp (-(D ^ 2) / (512 * δ))
    calc ∫ z in ball y (2 * D),
            2 * h * Real.exp (2 * ξ_c z) * (u_c z) ^ 2 *
              ‖mgradient I η z‖ ^ 2 ∂riemannianVolume I M
        ≤ ∫ _ in ball y (2 * D), C_err ∂riemannianVolume I M := by
          refine setIntegral_mono_on hint_err.integrableOn
            (integrableOn_const (hs := hball_fin)) isOpen_ball.measurableSet fun z hz_2D ↦ ?_
          by_cases hz_in : z ∈ ball y (3 * D / 2)
          · have hev_one : η =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_in) fun z' hz' ↦
                hη_one z' (ball_subset_closedBall hz')
            have hg0 : mgradient I η z = 0 :=
              mgradient_eq_zero_iff.mpr (hev_one.mvfderiv_eq.trans (mvfderiv_const (1 : ℝ)))
            rw [hg0, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
          · have hζ0 : ζ z = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦ hz_in (hζ_supp hm)
            have hξ_arg : 2 * ξ_c z ≤ -(D ^ 2) / (512 * δ) := by
              dsimp only [ξ_c]
              rw [hζ0, sub_zero, one_pow, mul_one, neg_div, neg_div]
              have hpos1 : (D ^ 2) / (512 * (2 * δ)) ≤ D ^ 2 / (512 * s_c) :=
                div_le_div_of_nonneg_left (sq_nonneg D) (by positivity) (by linarith)
              have hrew : 2 * -(D ^ 2 / (512 * (2 * δ))) = -(D ^ 2 / (512 * δ)) := by
                field_simp [hδ_pos.ne']
              linarith
            have hexp_le : Real.exp (2 * ξ_c z) ≤
                Real.exp (-(D ^ 2) / (512 * δ)) := Real.exp_le_exp.mpr hξ_arg
            have hu_sq_le : (u_c z) ^ 2 ≤ 1 := by
              nlinarith [(hu_c_01 z hz_2D).1, (hu_c_01 z hz_2D).2]
            have hgη_sq_le : ‖mgradient I η z‖ ^ 2 ≤ 16 / D ^ 2 := by
              calc ‖mgradient I η z‖ ^ 2 ≤ (4 / D) ^ 2 :=
                    sq_le_sq' (by linarith [norm_nonneg (mgradient I η z),
                      show 0 ≤ 4 / D by positivity]) (hη_grad' z)
                _ = 16 / D ^ 2 := by ring
            calc 2 * h * Real.exp (2 * ξ_c z) * (u_c z) ^ 2 * ‖mgradient I η z‖ ^ 2
                ≤ 2 * h * Real.exp (-(D ^ 2) / (512 * δ)) * 1 * (16 / D ^ 2) := by gcongr
              _ = C_err := by dsimp only [C_err]; ring
      _ = 32 * (h / D ^ 2) * geodesicBallVolume I y (2 * D) *
            Real.exp (-(D ^ 2) / (512 * δ)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real,
            ← geodesicBallVolume_eq_toReal_riemannianVolume]
          dsimp only [C_err]; ring
  linarith [hint_ineq, herr_bound]

/-- **Annular discrete Gaussian-weighted Caccioppoli bound**: if `(u j)` are smooth in `[0, 1]` on
`Ω_dom ⊇ closedBall y (2 * D)` solving `u j - u (j - 1) = (h / 2) Δ_M (u j)` for
`I₁ < j ≤ I₁ + m` (`m ≥ 1`, `δ = m * h`, `2 * D ^ 2 * h ≤ 512 * δ ^ 2`), then the `L²` energy on
`B(y, D)` at step `I₁ + m` is bounded by the `L²` energy on `B(y, 2 * D)` at step `I₁` plus
`32 * (δ / D ^ 2) * V(y, 2 * D) * exp(-D ^ 2 / (512 * δ))`. -/
theorem annular_resolvent_block_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {y : M} {D h : ℝ} (hD : 0 < D) (hh : 0 < h)
    {Ω_dom : Opens M} (hball_sub : closedBall y (2 * D) ⊆ (Ω_dom : Set M))
    {u : ℕ → M → ℝ} {I₁ m : ℕ} (hm : 1 ≤ m)
    (hsmall : 2 * D ^ 2 * h ≤ 512 * ((m : ℝ) * h) ^ 2)
    (hu_cd : ∀ j : ℕ, I₁ ≤ j → j ≤ I₁ + m → ContMDiffOn I 𝓘(ℝ) ∞ (u j) Ω_dom)
    (hu_01 : ∀ j : ℕ, I₁ ≤ j → j ≤ I₁ + m → ∀ x ∈ (Ω_dom : Set M), 0 ≤ u j x ∧ u j x ≤ 1)
    (hu_pde : ∀ j : ℕ, I₁ + 1 ≤ j → j ≤ I₁ + m →
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∀ x ∈ (Ω_dom : Set M), u j x - u (j - 1) x = (h / 2) * laplaceBeltrami I (u j) x) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let δ : ℝ := (m : ℝ) * h
    ∫ z in ball y D, (u (I₁ + m) z) ^ 2 ∂riemannianVolume I M ≤
      ∫ z in ball y (2 * D), (u I₁ z) ^ 2 ∂riemannianVolume I M +
        32 * (δ / D ^ 2) * geodesicBallVolume I y (2 * D) *
          Real.exp (-(D ^ 2) / (512 * δ)) := by
  dsimp only
  let _ : ProperSpace M := properSpace_of_completeSpace I
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let δ : ℝ := (m : ℝ) * h
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hδ_pos : 0 < δ := mul_pos hm_pos hh
  have hh_le_δ : h ≤ δ := by
    dsimp only [δ]
    nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
  obtain ⟨ζ, hζ_cd, _, hζ_01, hζ_one, hζ_supp, hζ_grad⟩ :=
    exists_smooth_radial_bump_ball (I := I) y (r₁ := D) (r₂ := 3 * D / 2) (by linarith)
  obtain ⟨η, hη_cd, hη_comp, hη_01, hη_one, hη_supp, hη_grad⟩ :=
    exists_smooth_radial_bump_ball (I := I) y (r₁ := 3 * D / 2) (r₂ := 2 * D) (by linarith)
  have hζ_grad' : ∀ z : M, ‖mgradient I ζ z‖ ≤ 4 / D := fun z ↦
    (hζ_grad z).trans_eq (by field_simp [hD.ne']; ring)
  have hη_grad' : ∀ z : M, ‖mgradient I η z‖ ≤ 4 / D := fun z ↦
    (hη_grad z).trans_eq (by field_simp [hD.ne']; ring)
  obtain ⟨V_loc, χ_loc, hV_open, hball_V, hclV_Ω, _, hχ_one, _⟩ :=
    exists_smooth_cutoff_on_domain (I := I) (isCompact_closedBall y (2 * D)) hball_sub
  have hV_sub_Ω : V_loc ⊆ (Ω_dom : Set M) := subset_closure.trans hclV_Ω
  let u_cut : ℕ → M → ℝ := fun j ↦ cutoffMulExtend (Ω_dom : Set M) χ_loc (u j)
  have hu_cut_cd : ∀ j : ℕ, I₁ ≤ j → j ≤ I₁ + m → ContMDiff I 𝓘(ℝ) ∞ (u_cut j) :=
    fun j hj1 hj2 ↦ contMDiff_cutoffMulExtend Ω_dom.isOpen (hu_cd j hj1 hj2)
      χ_loc.contMDiff χ_loc.tsupport_subset
  have hu_cut_eq : ∀ j : ℕ, ∀ z ∈ V_loc, u_cut j z = u j z := fun j z hzV ↦ by
    dsimp only [u_cut]
    rw [cutoffMulExtend_of_mem (hV_sub_Ω hzV), hχ_one z hzV, one_mul]
  have hu_cut_Δ : ∀ j : ℕ, I₁ ≤ j → j ≤ I₁ + m → ∀ z ∈ V_loc,
      laplaceBeltrami I (u_cut j) z = laplaceBeltrami I (u j) z := fun j hj1 hj2 z hzV ↦
    laplaceBeltrami_congr_nhds ((hu_cut_cd j hj1 hj2).contMDiffAt.of_le (by simp))
      (Filter.eventually_of_mem (hV_open.mem_nhds hzV) (hu_cut_eq j))
  let s_rem : ℕ → ℝ := fun k ↦ ((m - k : ℕ) : ℝ) * h + δ
  let ξ_step : ℕ → M → ℝ := fun k z ↦ -(D ^ 2 * (1 - ζ z) ^ 2) / (512 * s_rem k)
  let W_energy : ℕ → ℝ := fun k ↦
    ∫ z, (η z) ^ 2 * Real.exp (2 * ξ_step k z) * (u_cut (I₁ + k) z) ^ 2 ∂riemannianVolume I M
  have hs_bounds : ∀ k ≤ m, δ ≤ s_rem k ∧ s_rem k ≤ 2 * δ := fun k hk ↦ by
    dsimp only [s_rem, δ]
    have hmk : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m k
    have hmk0 : (0 : ℝ) ≤ ((m - k : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨by nlinarith, by nlinarith⟩
  have hsingle : ∀ k : ℕ, k < m →
      W_energy (k + 1) ≤ W_energy k +
        32 * (h / D ^ 2) * geodesicBallVolume I y (2 * D) *
          Real.exp (-(D ^ 2) / (512 * δ)) := by
    intro k hk
    let j := I₁ + (k + 1)
    have hj_lo : I₁ + 1 ≤ j := by omega
    have hj_hi : j ≤ I₁ + m := by omega
    have hs_p_eq : s_rem k = s_rem (k + 1) + h := by
      dsimp only [s_rem]
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one]; ring
    have hstep_k := annular_resolvent_single_step (I := I) (y := y) hD hh hδ_pos hh_le_δ hsmall
      (hs_bounds (k + 1) (by omega)).1 (hs_bounds (k + 1) (by omega)).2
      hζ_cd hζ_01 hζ_supp hζ_grad' hη_cd hη_comp hη_one hη_supp hη_grad'
      (hu_cut_cd j (by omega) hj_hi) (hu_cut_cd (I₁ + k) le_self_add (by omega))
      (fun z hz_2D ↦ by
        rw [hu_cut_eq j z (hball_V (ball_subset_closedBall hz_2D))]
        exact hu_01 j (by omega) hj_hi z (hball_sub (ball_subset_closedBall hz_2D)))
      (fun z hzs ↦ by
        have hz_ball : z ∈ closedBall y (2 * D) := ball_subset_closedBall (hη_supp hzs)
        have hzV : z ∈ V_loc := hball_V hz_ball
        have hzΩ : z ∈ (Ω_dom : Set M) := hball_sub hz_ball
        have hj_sub : j - 1 = I₁ + k := by omega
        rw [hu_cut_eq j z hzV, hu_cut_eq (I₁ + k) z hzV, ← hj_sub,
          hu_pde j hj_lo hj_hi z hzΩ, ← hu_cut_Δ j (by omega) hj_hi z hzV])
    dsimp only at hstep_k
    rw [← hs_p_eq] at hstep_k
    exact hstep_k
  have hexp_cont : ∀ l : ℕ, Continuous (fun z ↦ Real.exp (2 * ξ_step l z)) := fun l ↦
    Real.continuous_exp.comp (continuous_const.mul
      (((continuous_const.mul ((continuous_const.sub hζ_cd.continuous).pow 2)).neg).div_const
        (512 * s_rem l)))
  have htele : ∀ l ≤ m, W_energy l ≤ W_energy 0 +
      (l : ℝ) * (32 * (h / D ^ 2) * geodesicBallVolume I y (2 * D) *
        Real.exp (-(D ^ 2) / (512 * δ))) := by
    intro l hl
    induction l with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hl
      push_cast
      linarith [ih hk_lt.le, hsingle k hk_lt]
  have hWm_lower : ∫ z in ball y D, (u (I₁ + m) z) ^ 2 ∂riemannianVolume I M ≤ W_energy m := by
    have hint_Wm : Integrable (fun z ↦ (η z) ^ 2 * Real.exp (2 * ξ_step m z) *
        (u_cut (I₁ + m) z) ^ 2) (riemannianVolume I M) :=
      (((hη_cd.continuous.pow 2).mul (hexp_cont m)).mul
        ((hu_cut_cd (I₁ + m) le_self_add le_rfl).continuous.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hη_comp fun z hz ↦ by
          simp only [Pi.mul_apply, Pi.pow_apply, image_eq_zero_of_notMem_tsupport hz]; ring)
    have hset_le : ∫ z in ball y D,
          (η z) ^ 2 * Real.exp (2 * ξ_step m z) * (u_cut (I₁ + m) z) ^ 2 ∂riemannianVolume I M ≤
        W_energy m :=
      setIntegral_le_integral hint_Wm (.of_forall fun z ↦ by
        dsimp only; rw [Pi.zero_apply]; positivity)
    refine le_trans (le_of_eq ?_) hset_le
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hzD ↦ ?_
    have hz_clD : z ∈ closedBall y D := ball_subset_closedBall hzD
    have hz_cl32 : z ∈ closedBall y (3 * D / 2) :=
      closedBall_subset_closedBall (by linarith) hz_clD
    have hzV : z ∈ V_loc :=
      hball_V (closedBall_subset_closedBall (by linarith) hz_clD)
    dsimp only [ξ_step]
    rw [hη_one z hz_cl32, hζ_one z hz_clD, hu_cut_eq (I₁ + m) z hzV]
    simp
  have hW0_upper : W_energy 0 ≤ ∫ z in ball y (2 * D), (u I₁ z) ^ 2 ∂riemannianVolume I M := by
    dsimp only [W_energy]; simp only [Nat.add_zero]
    have hset_W0 : ∫ z in ball y (2 * D),
          (η z) ^ 2 * Real.exp (2 * ξ_step 0 z) * (u_cut I₁ z) ^ 2 ∂riemannianVolume I M =
        ∫ z, (η z) ^ 2 * Real.exp (2 * ξ_step 0 z) * (u_cut I₁ z) ^ 2 ∂riemannianVolume I M :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hη_supp hm)]; ring
    rw [← hset_W0]
    have hint_W0 : IntegrableOn (fun z ↦ (η z) ^ 2 * Real.exp (2 * ξ_step 0 z) *
        (u_cut I₁ z) ^ 2) (ball y (2 * D)) (riemannianVolume I M) :=
      ((((hη_cd.continuous.pow 2).mul (hexp_cont 0)).mul
        ((hu_cut_cd I₁ le_rfl (by omega)).continuous.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hη_comp fun z hz ↦ by
          simp only [Pi.mul_apply, Pi.pow_apply, image_eq_zero_of_notMem_tsupport hz];
          ring)).integrableOn
    have hint_uI1 : IntegrableOn (fun z ↦ (u I₁ z) ^ 2)
        (ball y (2 * D)) (riemannianVolume I M) := by
      refine ((hu_cut_cd I₁ le_rfl (by omega)).continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall y (2 * D)) |>.mono_set ball_subset_closedBall |>.congr_fun
        (fun z hz ↦ ?_) isOpen_ball.measurableSet
      dsimp only [Pi.pow_apply]; rw [hu_cut_eq I₁ z (hball_V (ball_subset_closedBall hz))]
    refine setIntegral_mono_on hint_W0 hint_uI1 isOpen_ball.measurableSet fun z hz2D ↦ ?_
    have hzV : z ∈ V_loc := hball_V (ball_subset_closedBall hz2D)
    have hη_sq_le : (η z) ^ 2 ≤ 1 := by nlinarith [(hη_01 z).1, (hη_01 z).2]
    have hs0_pos : 0 < s_rem 0 := hδ_pos.trans_le (hs_bounds 0 (Nat.zero_le m)).1
    have hξ0_nonpos : 2 * ξ_step 0 z ≤ 0 := by
      dsimp only [ξ_step]
      have : 0 ≤ D ^ 2 * (1 - ζ z) ^ 2 / (512 * s_rem 0) := by positivity
      linarith [show -(D ^ 2 * (1 - ζ z) ^ 2) / (512 * s_rem 0) =
        -(D ^ 2 * (1 - ζ z) ^ 2 / (512 * s_rem 0)) by ring]
    have hexp_le1 : Real.exp (2 * ξ_step 0 z) ≤ 1 := Real.exp_le_one_iff.mpr hξ0_nonpos
    rw [hu_cut_eq I₁ z hzV]
    calc (η z) ^ 2 * Real.exp (2 * ξ_step 0 z) * (u I₁ z) ^ 2
        ≤ 1 * 1 * (u I₁ z) ^ 2 := by gcongr
      _ = (u I₁ z) ^ 2 := by ring
  have htot := htele m le_rfl
  have hm_rew : (m : ℝ) * (32 * (h / D ^ 2) * geodesicBallVolume I y (2 * D) *
        Real.exp (-(D ^ 2) / (512 * δ))) =
      32 * (δ / D ^ 2) * geodesicBallVolume I y (2 * D) *
        Real.exp (-(D ^ 2) / (512 * δ)) := by
    dsimp only [δ]; ring
  linarith [hWm_lower, hW0_upper, htot, hm_rew]

end DiscreteCaccioppoli

/-! ### 3. Grigor'yan Non-Explosion in Positive Dimension -/

section PositiveDimensionNonExplosion

/-- **Grigor'yan non-explosion in positive dimension**: on a complete, smooth boundaryless Lindelöf
Riemannian manifold of dimension `≥ 1`, if `∫_a^R r / max(log V(y, r), 1) dr → +∞`, then every
exploding Riemannian Brownian motion started at `y` has almost surely infinite explosion time. -/
theorem ae_explosionTime_eq_top_of_grigoryan_pos_dim
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hd : 1 ≤ Module.finrank ℝ E)
    {y : M} {a : ℝ} (ha : 0 < a)
    (hvol : Tendsto
      (fun R : ℝ ↦ ∫ r in a..R, r / max (Real.log (geodesicBallVolume I y r)) 1)
      atTop atTop) :
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    ∀ {Ω_prob : Type*} {mΩ : MeasurableSpace Ω_prob} {P : Measure Ω_prob}
      {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω_prob → OnePoint M},
      IsExplodingRiemannianBrownianMotion I y ℱ X P →
      ∀ᵐ om ∂P, explosionTime X om = ⊤ := by
  dsimp only
  intro Ω_prob mΩ P ℱ X hX
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : ProperSpace M := properSpace_of_completeSpace I
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hP : IsProbabilityMeasure P := (isExplodingRiemannianBrownianMotion_iff.mp hX).1
  refine ae_explosionTime_eq_top_of_measure_eq_infty_zero hX fun T_nn ↦ ?_
  by_cases hT0 : (T_nn : ℝ) ≤ 0
  · have hT_eq0 : T_nn = 0 := by ext; exact le_antisymm hT0 T_nn.coe_nonneg
    rw [hT_eq0]
    have h0_ae := (isExplodingRiemannianBrownianMotion_iff.mp hX).2.1
    refine measure_mono_null (fun om (hom : X 0 om = OnePoint.infty) ↦ ?_) h0_ae
    intro hy; exact OnePoint.coe_ne_infty y (hy.symm.trans hom)
  · have hT : 0 < (T_nn : ℝ) := not_le.mp hT0
    let T : ℝ := (T_nn : ℝ)
    have hT_nn_eq : (⟨T, hT.le⟩ : ℝ≥0) = T_nn := by ext; rfl
    let V : ℝ → ℝ := geodesicBallVolume I y
    have hV_mono : MonotoneOn V (Ici a) :=
      (geodesicBallVolume_mono_of_properSpace I y).monotoneOn (Ici a)
    have hV_pos : ∀ r ≥ a, 0 < V r := fun r hr ↦ geodesicBallVolume_pos I (ha.trans_le hr)
    obtain ⟨C_sub, hC_sub_pos, hsub_est⟩ :=
      exists_subharmonic_sq_le_mul_integral_ball (I := I) hd y ha
    let S_fn : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, grigoryanTimeStep V a (k + 1)
    let τ_fn : ℕ → ℕ → ℝ := fun N n ↦ (T / S_fn N) * grigoryanTimeStep V a (n + 1)
    let B_max : ℕ → ℝ := fun N ↦
      max (max (32 / T) ((N : ℝ) / T))
        (∑ n ∈ Finset.range N,
          (1 / τ_fn N n + 4 * (a * 2 ^ n) ^ 2 / (512 * (τ_fn N n) ^ 2)))
    let L_nat : ℕ → ℕ := fun N ↦ ⌈B_max N⌉₊ + 1
    let m_step : ℕ → ℕ → ℕ := fun N n ↦ ⌈(L_nat N : ℝ) * τ_fn N n⌉₊
    let K_tot : ℕ → ℕ := fun N ↦ if N = 0 then 32 else ∑ n ∈ Finset.range N, m_step N n
    let h_step : ℕ → ℝ := fun N ↦ 2 * T / (K_tot N : ℝ)
    let R_dom : ℕ → ℝ := fun N ↦ a * 2 ^ (N + 1)
    have hR_pos : ∀ N : ℕ, 0 < R_dom N := fun N ↦ by dsimp only [R_dom]; positivity
    have hK_pos_all : ∀ N : ℕ, 32 ≤ K_tot N := fun N ↦ by
      by_cases hN0 : N = 0
      · simp [K_tot, hN0]
      · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
        have hS_pos : 0 < S_fn N := Finset.sum_pos'
          (fun k _ ↦ (grigoryanTimeStep_pos ha (k + 1)).le)
          ⟨0, Finset.mem_range.mpr hN1, grigoryanTimeStep_pos ha 1⟩
        have hsum_τ : ∑ n ∈ Finset.range N, τ_fn N n = T := by
          dsimp only [τ_fn]; rw [← Finset.mul_sum]; change (T / S_fn N) * S_fn N = T
          field_simp [hS_pos.ne']
        have hL_ge32 : 32 / T ≤ (L_nat N : ℝ) := by
          have h1 : 32 / T ≤ B_max N := (le_max_left _ _).trans (le_max_left _ _)
          have h2 : B_max N ≤ (L_nat N : ℝ) := by
            dsimp only [L_nat]; push_cast; linarith [Nat.le_ceil (B_max N)]
          exact h1.trans h2
        have h32_le : (32 : ℝ) ≤ (K_tot N : ℝ) := by
          dsimp only [K_tot]; rw [ite_eq_right hN0, Nat.cast_sum]
          calc (32 : ℝ) ≤ (L_nat N : ℝ) * T := (div_le_iff₀ hT).mp hL_ge32
            _ = ∑ n ∈ Finset.range N, (L_nat N : ℝ) * τ_fn N n := by
                rw [← Finset.mul_sum, hsum_τ]
            _ ≤ ∑ n ∈ Finset.range N, (m_step N n : ℝ) :=
                Finset.sum_le_sum fun n _ ↦ Nat.le_ceil _
        exact_mod_cast h32_le
    have hh_pos_all : ∀ N : ℕ, 0 < h_step N := fun N ↦ by
      dsimp only [h_step]
      exact div_pos (by linarith) (by exact_mod_cast (by have := hK_pos_all N; omega : 0 < K_tot N))
    choose Ω_N w_N hΩ_geom hw_zero_out hw_pde hw_mono hw_front using
      fun N : ℕ ↦ exists_grigoryanResolventChain (I := I) y (hR_pos N) (hh_pos_all N)
    let I_idx : ℕ → ℕ → ℕ := fun N k ↦ ∑ i ∈ Finset.Ico k N, m_step N i
    let u_N : ℕ → ℕ → M → ℝ := fun N j x ↦ 1 - w_N N j x
    let J_seq : ℕ → ℕ → ℝ := fun N k ↦
      if N = 0 then 0
      else ∫ z in ball y (a * 2 ^ k), (u_N N (I_idx N k) z) ^ 2 ∂riemannianVolume I M
    have hJ0_nn : ∀ N : ℕ, 0 ≤ J_seq N 0 := fun N ↦ by
      dsimp only [J_seq]; split_ifs
      · exact le_rfl
      · exact setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
    have hJN_zero : ∀ N : ℕ, J_seq N N = 0 := fun N ↦ by
      dsimp only [J_seq]; split_ifs with hN0
      · rfl
      · have hIN : I_idx N N = 0 := by simp [I_idx]
        rw [hIN]
        refine (setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) isOpen_ball.measurableSet
          fun z _ ↦ ?_).trans (integral_zero M ℝ)
        simp [u_N, (hw_zero_out N).1 z]
    have hJ_step : ∀ N : ℕ, 1 ≤ N → ∀ n < N,
        let S := ∑ j ∈ Finset.range N, grigoryanTimeStep V a (j + 1)
        let τ := (T / S) * grigoryanTimeStep V a (n + 1)
        J_seq N n ≤ J_seq N (n + 1) +
          128 * (τ / (a * 2 ^ n) ^ 2) * V (a * 2 ^ (n + 1)) *
            Real.exp (-((a * 2 ^ n) ^ 2) / (2048 * τ)) := by
      intro N hN1 n hn
      dsimp only
      have hN0 : N ≠ 0 := by omega
      have hS_pos : 0 < S_fn N := Finset.sum_pos'
        (fun k _ ↦ (grigoryanTimeStep_pos ha (k + 1)).le)
        ⟨0, Finset.mem_range.mpr hN1, grigoryanTimeStep_pos ha 1⟩
      have hτ_pos : ∀ i : ℕ, 0 < τ_fn N i :=
        fun i ↦ mul_pos (div_pos hT hS_pos) (grigoryanTimeStep_pos ha (i + 1))
      have hB_le_L : B_max N ≤ (L_nat N : ℝ) := by
        dsimp only [L_nat]; push_cast; linarith [Nat.le_ceil (B_max N)]
      have hL_pos : 0 < (L_nat N : ℝ) := by dsimp only [L_nat]; positivity
      have hN_T_le_L : (N : ℝ) / T ≤ (L_nat N : ℝ) :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hB_le_L
      have hterm_le_L : ∀ i ∈ Finset.range N,
          1 / τ_fn N i + 4 * (a * 2 ^ i) ^ 2 / (512 * (τ_fn N i) ^ 2) ≤ (L_nat N : ℝ) := by
        intro i hi
        refine (le_trans ?_ (le_max_right _ _)).trans hB_le_L
        exact Finset.single_le_sum
          (f := fun k : ℕ ↦ 1 / τ_fn N k + 4 * (a * 2 ^ k) ^ 2 / (512 * (τ_fn N k) ^ 2))
          (fun k _ ↦ by have := hτ_pos k; positivity) hi
      have hsum_τ : ∑ i ∈ Finset.range N, τ_fn N i = T := by
        dsimp only [τ_fn]; rw [← Finset.mul_sum]; change (T / S_fn N) * S_fn N = T
        field_simp [hS_pos.ne']
      have hK_bounds : (L_nat N : ℝ) * T ≤ (K_tot N : ℝ) ∧
          (K_tot N : ℝ) ≤ 2 * (L_nat N : ℝ) * T := by
        dsimp only [K_tot]; rw [ite_eq_right hN0, Nat.cast_sum]
        refine ⟨?_, ?_⟩
        · calc (L_nat N : ℝ) * T = ∑ i ∈ Finset.range N, (L_nat N : ℝ) * τ_fn N i := by
                rw [← Finset.mul_sum, hsum_τ]
            _ ≤ ∑ i ∈ Finset.range N, (m_step N i : ℝ) :=
                Finset.sum_le_sum fun i _ ↦ Nat.le_ceil _
        · calc ∑ i ∈ Finset.range N, (m_step N i : ℝ)
              ≤ ∑ i ∈ Finset.range N, ((L_nat N : ℝ) * τ_fn N i + 1) :=
                Finset.sum_le_sum fun i _ ↦
                  (Nat.ceil_lt_add_one (by have := hτ_pos i; positivity)).le
            _ = (L_nat N : ℝ) * T + (N : ℝ) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_τ, Finset.sum_const,
                  Finset.card_range, nsmul_eq_mul, mul_one]
            _ ≤ 2 * (L_nat N : ℝ) * T := by
                have hNT : (N : ℝ) ≤ (L_nat N : ℝ) * T := (div_le_iff₀ hT).mp hN_T_le_L
                linarith
      have hh_bounds : 1 / (L_nat N : ℝ) ≤ h_step N ∧ h_step N ≤ 2 / (L_nat N : ℝ) := by
        dsimp only [h_step]
        have hK_pos' : 0 < (K_tot N : ℝ) := lt_of_lt_of_le (mul_pos hL_pos hT) hK_bounds.1
        refine ⟨(div_le_div_iff₀ hL_pos hK_pos').mpr (by linarith [hK_bounds.2]),
          (div_le_div_iff₀ hK_pos' hL_pos).mpr (by linarith [hK_bounds.1])⟩
      have hn_mem : n ∈ Finset.range N := Finset.mem_range.mpr hn
      have h1_le_Lτ : 1 ≤ (L_nat N : ℝ) * τ_fn N n := by
        have h1 : 1 / τ_fn N n ≤ (L_nat N : ℝ) := by
          have h := hterm_le_L n hn_mem
          have hnn : 0 ≤ 4 * (a * 2 ^ n) ^ 2 / (512 * (τ_fn N n) ^ 2) := by
            have := hτ_pos n; positivity
          linarith
        exact (div_le_iff₀ (hτ_pos n)).mp h1
      have hm_ge1 : 1 ≤ m_step N n :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (zero_lt_one.trans_le h1_le_Lτ)).ne'
      have hm_bounds : (L_nat N : ℝ) * τ_fn N n ≤ (m_step N n : ℝ) ∧
          (m_step N n : ℝ) ≤ 2 * (L_nat N : ℝ) * τ_fn N n :=
        ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩
      let δ_n : ℝ := (m_step N n : ℝ) * h_step N
      have hδ_bounds : τ_fn N n ≤ δ_n ∧ δ_n ≤ 4 * τ_fn N n := by
        dsimp only [δ_n]
        refine ⟨?_, ?_⟩
        · calc τ_fn N n = ((L_nat N : ℝ) * τ_fn N n) * (1 / (L_nat N : ℝ)) := by
                field_simp [hL_pos.ne']
            _ ≤ (m_step N n : ℝ) * h_step N :=
                mul_le_mul hm_bounds.1 hh_bounds.1 (by positivity) (Nat.cast_nonneg _)
        · calc (m_step N n : ℝ) * h_step N
              ≤ (2 * (L_nat N : ℝ) * τ_fn N n) * (2 / (L_nat N : ℝ)) :=
                mul_le_mul hm_bounds.2 hh_bounds.2 (hh_pos_all N).le
                  (by have := hτ_pos n; positivity)
            _ = 4 * τ_fn N n := by field_simp [hL_pos.ne']; ring
      let D_n : ℝ := a * 2 ^ n
      have hDn_pos : 0 < D_n := by dsimp only [D_n]; positivity
      have hsmall_n : 2 * D_n ^ 2 * h_step N ≤ 512 * δ_n ^ 2 := by
        have h4 : 4 * D_n ^ 2 / (512 * (τ_fn N n) ^ 2) ≤ (L_nat N : ℝ) := by
          have h := hterm_le_L n hn_mem
          have hnn : 0 ≤ 1 / τ_fn N n := (one_div_pos.mpr (hτ_pos n)).le
          dsimp only [D_n]; linarith
        have h4' : 4 * D_n ^ 2 / (L_nat N : ℝ) ≤ 512 * (τ_fn N n) ^ 2 := by
          rw [div_le_iff₀ hL_pos]
          have hpos_den : 0 < 512 * (τ_fn N n) ^ 2 := by have := hτ_pos n; positivity
          have := (div_le_iff₀ hpos_den).mp h4
          linarith
        have hτ_sq : (τ_fn N n) ^ 2 ≤ δ_n ^ 2 :=
          sq_le_sq' (by linarith [hτ_pos n, hδ_bounds.1]) hδ_bounds.1
        calc 2 * D_n ^ 2 * h_step N ≤ 2 * D_n ^ 2 * (2 / (L_nat N : ℝ)) :=
              mul_le_mul_of_nonneg_left hh_bounds.2 (by positivity)
          _ = 4 * D_n ^ 2 / (L_nat N : ℝ) := by ring
          _ ≤ 512 * (τ_fn N n) ^ 2 := h4'
          _ ≤ 512 * δ_n ^ 2 := by linarith
      have hI_rel : I_idx N n = I_idx N (n + 1) + m_step N n := by
        dsimp only [I_idx]
        have hIco_one : Finset.Ico n (n + 1) = {n} := by ext k; simp
        rw [← Finset.sum_Ico_consecutive _ (Nat.le_succ n) hn, hIco_one, Finset.sum_singleton,
          add_comm]
      have hball_2D_sub : closedBall y (2 * D_n) ⊆ (Ω_N N : Set M) := by
        refine (closedBall_subset_closedBall ?_).trans (hΩ_geom N).1
        dsimp only [D_n, R_dom]
        have hpow : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (N + 1) :=
          pow_le_pow_right₀ one_le_two (by omega)
        calc 2 * (a * 2 ^ n) = a * 2 ^ (n + 1) := by rw [pow_succ]; ring
          _ ≤ a * 2 ^ (N + 1) := mul_le_mul_of_nonneg_left hpow ha.le
      have hu_cd_block : ∀ j : ℕ, I_idx N (n + 1) ≤ j → j ≤ I_idx N (n + 1) + m_step N n →
          ContMDiffOn I 𝓘(ℝ) ∞ (u_N N j) (Ω_N N) := fun j _ _ ↦ by
        by_cases hj0 : j = 0
        · subst hj0
          exact (contMDiffOn_const (c := (0 : ℝ))).congr fun x _ ↦ by
            simp [u_N, (hw_zero_out N).1 x]
        · exact contMDiffOn_const.sub ((hw_pde N j (Nat.one_le_iff_ne_zero.mpr hj0)).1)
      have hu_01_block : ∀ j : ℕ, I_idx N (n + 1) ≤ j → j ≤ I_idx N (n + 1) + m_step N n →
          ∀ x ∈ (Ω_N N : Set M), 0 ≤ u_N N j x ∧ u_N N j x ≤ 1 := fun j _ _ x hx ↦ by
        dsimp only [u_N]
        exact ⟨sub_nonneg.mpr (hw_mono N j x hx).2.1, sub_le_self 1 (hw_mono N j x hx).1⟩
      have hu_pde_block : ∀ j : ℕ, I_idx N (n + 1) + 1 ≤ j →
          j ≤ I_idx N (n + 1) + m_step N n →
          ∀ x ∈ (Ω_N N : Set M),
            u_N N j x - u_N N (j - 1) x =
              (h_step N / 2) * laplaceBeltrami I (u_N N j) x := by
        intro j hj1 _ x hx
        have hj_ge1 : 1 ≤ j := by omega
        obtain ⟨V0, χ0, hV0_open, hx_V0, hclV0_Ω, _, hχ0_one, _⟩ :=
          exists_smooth_cutoff_on_domain (I := I) isCompact_singleton (singleton_subset_iff.mpr hx)
        let w_loc := cutoffMulExtend (Ω_N N : Set M) χ0 (w_N N j)
        have hw_loc_cd : ContMDiff I 𝓘(ℝ) ∞ w_loc :=
          contMDiff_cutoffMulExtend (Ω_N N).isOpen (hw_pde N j hj_ge1).1 χ0.contMDiff
            χ0.tsupport_subset
        have hw_ev : w_loc =ᶠ[𝓝 x] w_N N j := by
          filter_upwards [hV0_open.mem_nhds (hx_V0 (mem_singleton x))] with z hz
          dsimp only [w_loc]
          rw [cutoffMulExtend_of_mem (hclV0_Ω (subset_closure hz)), hχ0_one z hz, one_mul]
        have hu_ev : (fun z ↦ 1 - w_loc z) =ᶠ[𝓝 x] u_N N j :=
          hw_ev.mono fun z hz ↦ by dsimp only [u_N]; rw [hz]
        have hΔ_u : laplaceBeltrami I (u_N N j) x = -laplaceBeltrami I (w_N N j) x := by
          rw [← laplaceBeltrami_congr_nhds
              ((contMDiff_const.sub hw_loc_cd).contMDiffAt.of_le (by simp)) hu_ev,
            show (fun z ↦ 1 - w_loc z) = (fun _ : M ↦ (1 : ℝ)) - w_loc from rfl,
            TauCeti.Manifold.laplaceBeltrami_sub I contMDiff_const (hw_loc_cd.of_le (by simp)) x,
            TauCeti.Manifold.laplaceBeltrami_const, zero_sub,
            laplaceBeltrami_congr_nhds (hw_loc_cd.contMDiffAt.of_le (by simp)) hw_ev]
        have hpde_w := (hw_pde N j hj_ge1).2 x hx
        dsimp only [u_N]
        rw [hΔ_u]; linarith
      have hblock := annular_resolvent_block_bound (I := I) hDn_pos (hh_pos_all N) hball_2D_sub
        hm_ge1 hsmall_n hu_cd_block hu_01_block hu_pde_block
      dsimp only at hblock
      rw [← hI_rel] at hblock
      have h2Dn : 2 * D_n = a * 2 ^ (n + 1) := by dsimp only [D_n]; rw [pow_succ]; ring
      rw [h2Dn] at hblock
      have hexp_mono : Real.exp (-(D_n ^ 2) / (512 * δ_n)) ≤
          Real.exp (-(D_n ^ 2) / (2048 * τ_fn N n)) := by
        refine Real.exp_le_exp.mpr ?_
        have hle_pos : D_n ^ 2 / (2048 * τ_fn N n) ≤ D_n ^ 2 / (512 * δ_n) :=
          div_le_div_of_nonneg_left (sq_nonneg D_n)
            (mul_pos (by norm_num) (lt_of_lt_of_le (hτ_pos n) hδ_bounds.1))
            (by linarith [hδ_bounds.2])
        linarith [show -(D_n ^ 2) / (512 * δ_n) = -(D_n ^ 2 / (512 * δ_n)) by ring,
          show -(D_n ^ 2) / (2048 * τ_fn N n) = -(D_n ^ 2 / (2048 * τ_fn N n)) by ring]
      have hV2_nn : 0 ≤ V (a * 2 ^ (n + 1)) := geodesicBallVolume_nonneg I y _
      have herr_mono : 32 * (δ_n / D_n ^ 2) * V (a * 2 ^ (n + 1)) *
            Real.exp (-(D_n ^ 2) / (512 * δ_n)) ≤
          128 * (τ_fn N n / D_n ^ 2) * V (a * 2 ^ (n + 1)) *
            Real.exp (-(D_n ^ 2) / (2048 * τ_fn N n)) := by
        have h1 : 32 * (δ_n / D_n ^ 2) ≤ 128 * (τ_fn N n / D_n ^ 2) := by
          have : δ_n / D_n ^ 2 ≤ (4 * τ_fn N n) / D_n ^ 2 :=
            div_le_div_of_nonneg_right hδ_bounds.2 (sq_nonneg D_n)
          linarith [show 32 * ((4 * τ_fn N n) / D_n ^ 2) = 128 * (τ_fn N n / D_n ^ 2) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hV2_nn) hexp_mono
          (Real.exp_nonneg _) (by have := hτ_pos n; positivity)
      dsimp only [J_seq]; rw [ite_eq_right hN0, ite_eq_right hN0]
      dsimp only [V, τ_fn, S_fn, D_n, δ_n] at herr_mono hblock ⊢
      linarith [hblock, herr_mono]
    have hJ0_tend : Tendsto (fun N : ℕ ↦ J_seq N 0) atTop (𝓝 0) :=
      iterative_resolvent_energy_decay ha hV_mono hV_pos hvol hT (by norm_num) (by norm_num)
        hJ0_nn (by simp only [hJN_zero]; exact tendsto_const_nhds) hJ_step
    let p_inf : ℝ := (P {om | X T_nn om = OnePoint.infty}).toReal
    have hp_sq_le : ∀ N : ℕ, 1 ≤ N → p_inf ^ 2 ≤ 4 * C_sub * J_seq N 0 := by
      intro N hN1
      have hN0 : N ≠ 0 := by omega
      have hI0_eq : I_idx N 0 = K_tot N := by
        have hIco_N : Finset.Ico 0 N = Finset.range N := by ext k; simp
        dsimp only [I_idx, K_tot]; rw [ite_eq_right hN0, hIco_N]
      have hy_Ω : y ∈ (Ω_N N : Set M) :=
        (hΩ_geom N).1 (mem_closedBall_self (hR_pos N).le)
      have hK_ge32 : 32 ≤ K_tot N := hK_pos_all N
      have hp_le := prob_infty_le_two_mul_one_sub_resolvent (I := I) hT hK_ge32 hy_Ω
        (hΩ_geom N).2.2 (hw_zero_out N).1
        (fun j hj ↦ ⟨(hw_pde N j hj).1, fun x hx ↦ (hw_pde N j hj).2 x hx⟩)
        (hw_mono N) (fun j hp ↦ hw_front N 1 le_rfl j hp) hX
      rw [hT_nn_eq] at hp_le
      have hp_nn : 0 ≤ p_inf := ENNReal.toReal_nonneg
      have hball_a_sub : ball y a ⊆ (Ω_N N : Set M) := by
        refine ball_subset_closedBall.trans ((closedBall_subset_closedBall ?_).trans (hΩ_geom N).1)
        dsimp only [R_dom]
        exact le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num))
      have hKN_ge1 : 1 ≤ K_tot N := by omega
      have huK_cd : ContMDiffOn I 𝓘(ℝ) ∞ (u_N N (K_tot N)) (ball y a) :=
        (contMDiffOn_const.sub (hw_pde N (K_tot N) hKN_ge1).1).mono hball_a_sub
      have huK_int : IntegrableOn (fun z ↦ (u_N N (K_tot N) z) ^ 2) (ball y a)
          (riemannianVolume I M) := by
        have hcl_sub : closedBall y a ⊆ (Ω_N N : Set M) := by
          refine (closedBall_subset_closedBall ?_).trans (hΩ_geom N).1
          dsimp only [R_dom]
          exact le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num))
        exact (((contMDiffOn_const.sub (hw_pde N (K_tot N) hKN_ge1).1).continuousOn.mono
          hcl_sub).pow 2).integrableOn_compact (isCompact_closedBall y a)
          |>.mono_set ball_subset_closedBall
      have huK_sub : ∀ z ∈ ball y a,
          0 ≤ u_N N (K_tot N) z ∧ 0 ≤ laplaceBeltrami I (u_N N (K_tot N)) z := by
        intro z hz
        have hzΩ : z ∈ (Ω_N N : Set M) := hball_a_sub hz
        refine ⟨sub_nonneg.mpr (hw_mono N (K_tot N) z hzΩ).2.1, ?_⟩
        obtain ⟨V0, χ0, hV0_open, hz_V0, hclV0_Ω, _, hχ0_one, _⟩ :=
          exists_smooth_cutoff_on_domain (I := I) isCompact_singleton (singleton_subset_iff.mpr hzΩ)
        let w_loc := cutoffMulExtend (Ω_N N : Set M) χ0 (w_N N (K_tot N))
        have hw_loc_cd : ContMDiff I 𝓘(ℝ) ∞ w_loc :=
          contMDiff_cutoffMulExtend (Ω_N N).isOpen (hw_pde N (K_tot N) hKN_ge1).1 χ0.contMDiff
            χ0.tsupport_subset
        have hw_ev : w_loc =ᶠ[𝓝 z] w_N N (K_tot N) := by
          filter_upwards [hV0_open.mem_nhds (hz_V0 (mem_singleton z))] with z' hz'
          dsimp only [w_loc]
          rw [cutoffMulExtend_of_mem (hclV0_Ω (subset_closure hz')), hχ0_one z' hz', one_mul]
        have hu_ev : (fun z' ↦ 1 - w_loc z') =ᶠ[𝓝 z] u_N N (K_tot N) :=
          hw_ev.mono fun z' hz' ↦ by dsimp only [u_N]; rw [hz']
        have hΔ_u : laplaceBeltrami I (u_N N (K_tot N)) z =
            -laplaceBeltrami I (w_N N (K_tot N)) z := by
          rw [← laplaceBeltrami_congr_nhds
              ((contMDiff_const.sub hw_loc_cd).contMDiffAt.of_le (by simp)) hu_ev,
            show (fun z' ↦ 1 - w_loc z') = (fun _ : M ↦ (1 : ℝ)) - w_loc from rfl,
            TauCeti.Manifold.laplaceBeltrami_sub I contMDiff_const (hw_loc_cd.of_le (by simp)) z,
            TauCeti.Manifold.laplaceBeltrami_const, zero_sub,
            laplaceBeltrami_congr_nhds (hw_loc_cd.contMDiffAt.of_le (by simp)) hw_ev]
        have hpde_z := (hw_pde N (K_tot N) hKN_ge1).2 z hzΩ
        have hmono_z : w_N N (K_tot N) z ≤ w_N N (K_tot N - 1) z := by
          by_cases hK1 : K_tot N = 1
          · rw [hK1, Nat.sub_self, (hw_zero_out N).1 z]
            exact (hw_mono N 1 z hzΩ).2.1
          · have hsub1 : K_tot N = (K_tot N - 1) + 1 := by omega
            conv_lhs => rw [hsub1]
            exact (hw_mono N (K_tot N - 1) z hzΩ).2.2
        have hh_pos' := hh_pos_all N
        rw [hΔ_u]
        have hmul_nn : 0 ≤ (h_step N / 2) * (-laplaceBeltrami I (w_N N (K_tot N)) z) := by
          linarith
        exact nonneg_of_mul_nonneg_right hmul_nn (half_pos hh_pos')
      have hsub_y := hsub_est (u_N N (K_tot N)) huK_cd huK_int huK_sub
      have hJ0_eq : J_seq N 0 =
          ∫ z in ball y a, (u_N N (K_tot N) z) ^ 2 ∂riemannianVolume I M := by
        dsimp only [J_seq]; rw [ite_eq_right hN0, pow_zero, mul_one, hI0_eq]
      calc p_inf ^ 2 ≤ (2 * (1 - w_N N (K_tot N) y)) ^ 2 :=
            sq_le_sq' (by linarith [hp_nn, (hw_mono N (K_tot N) y hy_Ω).2.1]) hp_le
        _ = 4 * (u_N N (K_tot N) y) ^ 2 := by dsimp only [u_N]; ring
        _ ≤ 4 * (C_sub * ∫ z in ball y a, (u_N N (K_tot N) z) ^ 2 ∂riemannianVolume I M) :=
            mul_le_mul_of_nonneg_left hsub_y (by norm_num)
        _ = 4 * C_sub * J_seq N 0 := by rw [hJ0_eq]; ring
    have hp_sq_zero : p_inf ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa using hJ0_tend.const_mul (4 * C_sub))
        ((eventually_ge_atTop 1).mono hp_sq_le)
    have hp_zero : p_inf = 0 := sq_eq_zero_iff.mp (le_antisymm hp_sq_zero (sq_nonneg _))
    have hne_top : P {om | X T_nn om = OnePoint.infty} ≠ ⊤ :=
      ((measure_mono (subset_univ _)).trans_lt (measure_lt_top P univ)).ne
    exact (ENNReal.toReal_eq_zero_iff _).mp hp_zero |>.resolve_right hne_top

end PositiveDimensionNonExplosion

end PaperLib.ProbabilityTheory

end
end
