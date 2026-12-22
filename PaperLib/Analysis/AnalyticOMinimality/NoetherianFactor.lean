/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Analysis.AnalyticOMinimality.UniformWeierstrass
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.Germ
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.MeasureTheory.Integral.Torus.ContinuousMap

/-!
# Local Noetherian Factorization of Real Analytic Functions

Proves the real-analytic Noetherian factorization theorem (`Real.exists_noetherian_factorization`),
which expresses any real-analytic germ $f(x, y)$ at $(0, 0) \in \mathbb{R}^n \times \mathbb{R}^k$
as a finite sum $\sum_{l=1}^L c_l(x)\, h_l(x, y)$ where the analytic functions $y \mapsto h_l(0, y)$
are $\mathbb{R}$-linearly independent as germs at $0$.

The proof combines complexification, polydisc Cauchy-Taylor expansion, uniform sup-norm submodule
division (`Real.exists_uniform_submodule_division`), and Osgood's lemma for uniformly convergent
holomorphic series.

## Main declarations

* `Real.exists_noetherian_factorization`: local Noetherian factorization of a real analytic
  function $f(x, y)$ near $(0, 0)$ into a finite sum $\sum_l c_l(x)\, h_l(x, y)$ with linearly
  independent fiber germs $y \mapsto h_l(0, y)$.
-/

public section

namespace Real

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators

section PolydiscTaylor

private theorem summable_fin_pi_geom :
    ∀ {k : ℕ} (r : Fin k → ℝ), (∀ j, 0 ≤ r j) → (∀ j, r j < 1) →
      Summable (fun β : Fin k → ℕ ↦ ∏ j : Fin k, r j ^ β j) := by
  intro k
  induction k with
  | zero =>
    intro r _ _
    exact Summable.of_finite
  | succ k ih =>
    intro r hr0 hr1
    have h0 : Summable (fun m : ℕ ↦ r 0 ^ m) :=
      summable_geometric_of_lt_one (hr0 0) (hr1 0)
    have htail : Summable (fun β : Fin k → ℕ ↦ ∏ j : Fin k, r j.succ ^ β j) :=
      ih (r ∘ Fin.succ) (fun j ↦ hr0 j.succ) (fun j ↦ hr1 j.succ)
    have hprod : Summable (fun p : ℕ × (Fin k → ℕ) ↦ r 0 ^ p.1 * ∏ j : Fin k, r j.succ ^ p.2 j) :=
      Summable.mul_of_nonneg h0 htail (fun m ↦ pow_nonneg (hr0 0) m)
        (fun β ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hr0 j.succ) _)
    let e : (Fin (k + 1) → ℕ) ≃ (ℕ × (Fin k → ℕ)) :=
      { toFun := fun β ↦ (β 0, fun j ↦ β j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun β ↦ Fin.cons_self_tail β
        right_inv := fun ⟨m, γ⟩ ↦ Prod.ext rfl (by ext j; simp) }
    have heq : (fun β : Fin (k + 1) → ℕ ↦ ∏ j, r j ^ β j) =
        (fun p : ℕ × (Fin k → ℕ) ↦ r 0 ^ p.1 * ∏ j : Fin k, r j.succ ^ p.2 j) ∘ e := by
      ext β; exact Fin.prod_univ_succ _
    rw [heq]
    exact e.summable_iff.2 hprod

private theorem hasSum_fin_pi_geom :
    ∀ {k : ℕ} (u : Fin k → ℂ), (∀ j, ‖u j‖ < 1) →
      HasSum (fun β : Fin k → ℕ ↦ ∏ j : Fin k, u j ^ β j) (∏ j : Fin k, (1 - u j)⁻¹) := by
  intro k
  induction k with
  | zero =>
    intro u _
    have h0 : HasSum (fun _ : Unit ↦ (1 : ℂ)) 1 := by simp
    let e : (Fin 0 → ℕ) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ Fin.elim0
        left_inv := fun β ↦ funext fun j ↦ j.elim0
        right_inv := fun () ↦ rfl }
    have heq : (fun β : Fin 0 → ℕ ↦ ∏ j : Fin 0, u j ^ β j) =
        (fun _ : Unit ↦ (1 : ℂ)) ∘ e := by
      ext β; simp
    rw [heq, Finset.univ_eq_empty, Finset.prod_empty]
    exact e.hasSum_iff.2 h0
  | succ k ih =>
    intro u hu
    have h0 : HasSum (fun m : ℕ ↦ u 0 ^ m) (1 - u 0)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hu 0)
    have htail : HasSum (fun γ : Fin k → ℕ ↦ ∏ j : Fin k, u j.succ ^ γ j)
        (∏ j : Fin k, (1 - u j.succ)⁻¹) :=
      ih (u ∘ Fin.succ) (fun j ↦ hu j.succ)
    have h0_norm : Summable (fun m : ℕ ↦ ‖u 0 ^ m‖) := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hu 0)
    have htail_norm : Summable (fun γ : Fin k → ℕ ↦ ‖∏ j : Fin k, u j.succ ^ γ j‖) := by
      simpa only [norm_prod, norm_pow] using
        summable_fin_pi_geom (fun j ↦ ‖u j.succ‖) (fun _ ↦ norm_nonneg _) (fun j ↦ hu j.succ)
    have hprod_norm : Summable (fun p : ℕ × (Fin k → ℕ) ↦
        ‖u 0 ^ p.1 * ∏ j : Fin k, u j.succ ^ p.2 j‖) := by
      simpa only [norm_mul] using
        Summable.mul_of_nonneg h0_norm htail_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hprod := HasSum.mul h0 htail hprod_norm.of_norm
    let e : (Fin (k + 1) → ℕ) ≃ (ℕ × (Fin k → ℕ)) :=
      { toFun := fun β ↦ (β 0, fun j ↦ β j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun β ↦ Fin.cons_self_tail β
        right_inv := fun ⟨m, γ⟩ ↦ Prod.ext rfl (by ext j; simp) }
    have heq : (fun β : Fin (k + 1) → ℕ ↦ ∏ j, u j ^ β j) =
        (fun p : ℕ × (Fin k → ℕ) ↦ u 0 ^ p.1 * ∏ j : Fin k, u j.succ ^ p.2 j) ∘ e := by
      ext β; exact Fin.prod_univ_succ _
    rw [Fin.prod_univ_succ, heq]
    exact e.hasSum_iff.2 hprod

private theorem torusIntegral_finset_prod :
    ∀ {k : ℕ} {R : Fin k → ℝ}, (∀ j, 0 ≤ R j) → ∀ {g : Fin k → ℂ → ℂ},
      (∀ j, ContinuousOn (g j) (sphere 0 (R j))) →
      (∯ ζ in T(0, R), ∏ j : Fin k, g j (ζ j)) = ∏ j : Fin k, ∮ ζ in C(0, R j), g j ζ
  | 0, _, _, _, _ => by simp [torusIntegral_dim0]
  | k + 1, R, hR, g, hg => by
    have hint : TorusIntegrable (fun ζ : Fin (k + 1) → ℂ ↦ ∏ j, g j (ζ j)) 0 R := by
      refine Continuous.integrableOn_Icc (continuous_finsetProd _ fun j _ ↦ ?_)
      exact (hg j).comp_continuous ((continuous_apply j).comp (TauCeti.continuous_torusMap 0 R))
        fun θ ↦ TauCeti.torusMap_mem_pi_sphere hR θ j trivial
    have hz0 : ((0 : Fin (k + 1) → ℂ) 0) = 0 := rfl
    have hz_succ : ((0 : Fin (k + 1) → ℂ) ∘ Fin.succ) = (0 : Fin k → ℂ) := rfl
    rw [torusIntegral_succ hint, Fin.prod_univ_succ, hz0, hz_succ]
    have hinner : ∀ x ∈ sphere (0 : ℂ) (R 0),
        (∯ y in T((0 : Fin k → ℂ), R ∘ Fin.succ),
          ∏ j : Fin (k + 1), g j ((Fin.cons x y : Fin (k + 1) → ℂ) j)) =
          g 0 x * ∏ j : Fin k, ∮ ζ in C(0, R j.succ), g j.succ ζ := fun x _ ↦ by
      simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [torusIntegral_const_mul,
        torusIntegral_finset_prod (R := R ∘ Fin.succ) (fun j ↦ hR j.succ) (fun j ↦ hg j.succ)]
      rfl
    rw [circleIntegral.integral_congr (hR 0) hinner]
    simpa only [smul_eq_mul] using circleIntegral.integral_smul_const (g 0)
      (∏ j : Fin k, ∮ ζ in C(0, R j.succ), g j.succ ζ) 0 (R 0)

private theorem eq_zero_of_tsum_monomial_eq_zero {k : ℕ} {a : (Fin k → ℕ) → ℂ} {r : ℝ}
    (hr : 0 < r) (hsum : Summable (fun β : Fin k → ℕ ↦ ‖a β‖ * r ^ (∑ j, β j)))
    (h0 : ∀ w ∈ ball (0 : Fin k → ℂ) r, (∑' β : Fin k → ℕ, a β * ∏ j, w j ^ β j) = 0)
    (β₀ : Fin k → ℕ) : a β₀ = 0 := by
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hρ_lt : ρ < r := half_lt_self hr
  let T := (j : Fin k) → sphere (0 : ℂ) |ρ|
  let term (β : Fin k → ℕ) : C(T, ℂ) :=
    ⟨fun ζ ↦ a β * (∏ j, (ζ j : ℂ) ^ (β₀ j + 1))⁻¹ * (∏ j, (ζ j : ℂ) ^ β j), by
      refine (continuous_const.mul ?_).mul
        (continuous_finsetProd _ fun j _ ↦
          (continuous_subtypeVal.comp (continuous_apply j)).pow _)
      have hc := TauCeti.continuous_inv_prod_sub_pow (c := 0) (R := fun _ ↦ ρ)
        (fun _ ↦ hρ.ne') β₀
      simpa only [Pi.zero_apply, sub_zero] using hc⟩
  have hnorm_term : ∀ β,
      ‖term β‖ ≤ ρ ^ (-(k : ℤ) - (∑ j, β₀ j : ℤ)) * (‖a β‖ * r ^ (∑ j, β j)) := by
    intro β
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro ζ
    have hζn : ∀ j, ‖(ζ j : ℂ)‖ = ρ := fun j ↦
      (mem_sphere_zero_iff_norm.1 (ζ j).property).trans (abs_of_pos hρ)
    simp only [term, ContinuousMap.coe_mk, norm_mul, norm_inv, norm_prod, norm_pow, hζn]
    have h1 : (∏ j : Fin k, ρ ^ (β₀ j + 1))⁻¹ = ρ ^ (-(k : ℤ) - (∑ j, β₀ j : ℤ)) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← zpow_natCast, ← zpow_neg]
      congr 1; push_cast; ring
    have h2 : ∏ j : Fin k, ρ ^ β j ≤ r ^ (∑ j, β j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg hρ.le _)
        (fun j _ ↦ pow_le_pow_left₀ hρ.le hρ_lt.le _)
    rw [h1]
    calc ‖a β‖ * ρ ^ (-(k : ℤ) - (∑ j, β₀ j : ℤ)) * ∏ j : Fin k, ρ ^ β j
        = ρ ^ (-(k : ℤ) - (∑ j, β₀ j : ℤ)) * (‖a β‖ * ∏ j : Fin k, ρ ^ β j) := by ring
      _ ≤ ρ ^ (-(k : ℤ) - (∑ j, β₀ j : ℤ)) * (‖a β‖ * r ^ (∑ j, β j)) := by gcongr
  have hsumm_term : Summable term :=
    Summable.of_norm_bounded (hsum.mul_left _) hnorm_term
  have hsum_zero : HasSum term 0 := by
    convert hsumm_term.hasSum
    ext ζ
    have hζ_ball : (fun j ↦ (ζ j : ℂ)) ∈ ball (0 : Fin k → ℂ) r := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
      intro j
      have hζn : ‖(ζ j : ℂ)‖ = ρ :=
        (mem_sphere_zero_iff_norm.1 (ζ j).property).trans (abs_of_pos hρ)
      linarith
    have hval := (ContinuousMap.evalCLM ℂ ζ).hasSum hsumm_term.hasSum
    have heval_eq : ∑' β : Fin k → ℕ, term β ζ =
        (∏ j, (ζ j : ℂ) ^ (β₀ j + 1))⁻¹ * ∑' β : Fin k → ℕ, a β * ∏ j, (ζ j : ℂ) ^ β j := by
      rw [← tsum_mul_left]
      congr 1; ext β; simp [term]; ring
    have hts := hval.tsum_eq
    simp only [ContinuousMap.evalCLM_apply] at hts
    rw [zero_apply, ← hts, heval_eq, h0 _ hζ_ball, mul_zero]
  have hI0 := (TauCeti.torusIntegralCLM (E := ℂ) 0 (fun _ ↦ ρ)).hasSum hsum_zero
  rw [map_zero] at hI0
  have heval_int : ∀ β : Fin k → ℕ, TauCeti.torusIntegralCLM 0 (fun _ ↦ ρ) (term β) =
      if β = β₀ then a β₀ * (2 * π * I) ^ k else 0 := by
    intro β
    rw [TauCeti.torusIntegralCLM_eq_torusIntegral 0 (fun _ ↦ ρ) (term β)
      (fun ζ ↦ a β * ∏ j : Fin k, (ζ j) ^ ((β j : ℤ) - ((β₀ j + 1 : ℕ) : ℤ))) (fun ζ ↦ by
        simp only [term, ContinuousMap.coe_mk, mul_assoc]
        congr 1
        rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hζ0 : (ζ j : ℂ) ≠ 0 := by
          have hm : (ζ j : ℂ) ∈ sphere (0 : ℂ) |ρ| := (ζ j).property
          have h := (mem_sphere_zero_iff_norm.1 hm).trans (abs_of_pos hρ)
          exact norm_ne_zero_iff.1 (h.symm ▸ hρ.ne')
        rw [zpow_sub₀ hζ0, zpow_natCast, zpow_natCast]; ring)]
    rw [torusIntegral_const_mul,
      torusIntegral_finset_prod (R := fun _ ↦ ρ)
        (g := fun j z ↦ z ^ ((β j : ℤ) - ((β₀ j + 1 : ℕ) : ℤ))) (fun _ ↦ hρ.le) (fun j ↦ by
      refine ContinuousOn.zpow₀ continuousOn_id _ fun ζ hζ ↦ Or.inl ?_
      exact norm_ne_zero_iff.1 ((mem_sphere_zero_iff_norm.1 hζ).symm ▸ hρ.ne'))]
    by_cases hβ : β = β₀
    · subst β
      simp only [↓reduceIte]
      congr 1
      have hprod1 : ∏ _j : Fin k, (2 * π * I) = (2 * π * I) ^ k := by simp
      rw [← hprod1]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hexp : ((β₀ j : ℤ) - ((β₀ j + 1 : ℕ) : ℤ)) = -1 := by push_cast; ring
      have h1 : ∀ ζ : ℂ, ζ ^ ((β₀ j : ℤ) - ((β₀ j + 1 : ℕ) : ℤ)) = (ζ - 0)⁻¹ := fun ζ ↦ by
        rw [hexp, sub_zero, zpow_neg_one]
      simp_rw [h1]
      exact circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hρ)
    · simp only [hβ, ↓reduceIte]
      have ⟨j₀, hj₀⟩ : ∃ j₀, β j₀ ≠ β₀ j₀ := by
        by_contra! hall; exact hβ (funext hall)
      have hzero : ∮ ζ in C(0, ρ), ζ ^ ((β j₀ : ℤ) - ((β₀ j₀ + 1 : ℕ) : ℤ)) = 0 := by
        have hne : ((β j₀ : ℤ) - ((β₀ j₀ + 1 : ℕ) : ℤ)) ≠ -1 := by
          intro h; apply hj₀; omega
        simpa only [sub_zero] using circleIntegral.integral_sub_zpow_of_ne hne 0 0 ρ
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, mul_zero]
  have hsingle : HasSum (fun β ↦ if β = β₀ then a β₀ * (2 * π * I) ^ k else 0)
      (a β₀ * (2 * π * I) ^ k) := hasSum_ite_eq β₀ _
  have hcomb : HasSum (fun β ↦ if β = β₀ then a β₀ * (2 * π * I) ^ k else 0) 0 := by
    convert hI0 using 1; ext β; exact (heval_int β).symm
  have hprod0 : a β₀ * (2 * π * I) ^ k = 0 := hsingle.unique hcomb
  exact (mul_eq_zero.1 hprod0).resolve_right (pow_ne_zero k two_pi_I_ne_zero)

private noncomputable def prodFinEquiv (n k : ℕ) :
    ((Fin n → ℂ) × (Fin k → ℂ)) ≃L[ℂ] (Fin (n + k) → ℂ) :=
  { toFun := fun p ↦ Fin.append p.1 p.2
    invFun := fun z ↦ (fun i ↦ z (Fin.castAdd k i), fun j ↦ z (Fin.natAdd n j))
    left_inv := fun ⟨x, y⟩ ↦ Prod.ext (by ext i; simp [Fin.append_left])
      (by ext j; simp [Fin.append_right])
    right_inv := fun z ↦ by
      ext i
      refine Fin.addCases (fun a ↦ by simp [Fin.append_left])
        (fun b ↦ by simp [Fin.append_right]) i
    map_add' := fun u v ↦ by
      ext i
      refine Fin.addCases (fun a ↦ by simp [Fin.append_left])
        (fun b ↦ by simp [Fin.append_right]) i
    map_smul' := fun c u ↦ by
      ext i
      refine Fin.addCases (fun a ↦ by simp [Fin.append_left])
        (fun b ↦ by simp [Fin.append_right]) i
    continuous_toFun := continuous_pi fun i ↦
      Fin.addCases
        (fun a ↦ by simpa [Fin.append_left, Function.comp_def] using
          (continuous_apply a).comp continuous_fst)
        (fun b ↦ by simpa [Fin.append_right, Function.comp_def] using
          (continuous_apply b).comp continuous_snd) i
    continuous_invFun := (continuous_pi fun i ↦ continuous_apply _).prodMk
      (continuous_pi fun j ↦ continuous_apply _) }

private theorem analyticOnNhd_tsum_prod {n k : ℕ} {ι : Type*}
    {r₁ r₂ : ℝ} {t : ι → (Fin n → ℂ) × (Fin k → ℂ) → ℂ} {u : ι → ℝ}
    (hu : Summable u)
    (ht_an : ∀ a, AnalyticOnNhd ℂ (t a) (ball 0 r₁ ×ˢ ball 0 r₂))
    (ht_le : ∀ a, ∀ p ∈ ball (0 : Fin n → ℂ) r₁ ×ˢ ball (0 : Fin k → ℂ) r₂, ‖t a p‖ ≤ u a) :
    AnalyticOnNhd ℂ (fun p ↦ ∑' a, t a p) (ball 0 r₁ ×ˢ ball 0 r₂) := by
  let e := prodFinEquiv n k
  let U : Set (Fin (n + k) → ℂ) := e.symm ⁻¹' (ball 0 r₁ ×ˢ ball 0 r₂)
  have hU_open : IsOpen U :=
    (isOpen_ball.prod isOpen_ball).preimage e.symm.continuous
  let s : ι → (Fin (n + k) → ℂ) → ℂ := fun a z ↦ t a (e.symm z)
  have hs_cont : ContinuousOn (fun z ↦ ∑' a, s a z) U :=
    continuousOn_tsum (fun a ↦ (ht_an a).continuousOn.comp e.symm.continuous.continuousOn
      (mapsTo_preimage _ _)) hu (fun a z hz ↦ ht_le a _ hz)
  have hs_an : AnalyticOnNhd ℂ (fun z ↦ ∑' a, s a z) U := by
    refine hs_cont.analyticOnNhd_of_differentiableAt_update hU_open fun z hz i ↦ ?_
    let V : Set ℂ := {w : ℂ | Function.update z i w ∈ U}
    have hV_open : IsOpen V :=
      hU_open.preimage (continuous_const.update i continuous_id)
    have hzi : z i ∈ V := by simpa [V] using hz
    have hdiff : DifferentiableOn ℂ (fun w ↦ ∑' a, s a (Function.update z i w)) V := by
      refine Complex.differentiableOn_tsum_of_summable_norm hu (fun a w hw ↦ ?_) hV_open
        (fun a w hw ↦ ht_le a _ hw)
      have hupd : AnalyticAt ℂ (fun w ↦ Function.update z i w) w := by
        have heq : (fun w ↦ Function.update z i w) =
            fun w ↦ Function.update z i 0 + w • Pi.single i 1 := by
          ext w j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [heq]
        exact analyticAt_const.fun_add (analyticAt_id.smul analyticAt_const)
      have hcomp1 : AnalyticAt ℂ (fun w ↦ e.symm (Function.update z i w)) w :=
        (e.symm.analyticAt (Function.update z i w)).comp hupd
      exact ((ht_an a _ hw).comp_of_eq hcomp1 rfl).differentiableAt.differentiableWithinAt
    exact (hdiff (z i) hzi).differentiableAt (hV_open.mem_nhds hzi)
  intro p hp
  have hep : e p ∈ U := by simpa [U] using hp
  have hcomp := (hs_an (e p) hep).comp (e.analyticAt p)
  exact hcomp.congr (Eventually.of_forall fun q ↦ by simp [s])

end PolydiscTaylor

section MainFactorization

private noncomputable def prodFinEquivReal (n k : ℕ) :
    ((Fin n → ℝ) × (Fin k → ℝ)) ≃L[ℝ] (Fin (n + k) → ℝ) :=
  { toFun := fun p ↦ Fin.append p.1 p.2
    invFun := fun z ↦ (fun i ↦ z (Fin.castAdd k i), fun j ↦ z (Fin.natAdd n j))
    left_inv := fun ⟨x, y⟩ ↦ Prod.ext (by ext i; simp [Fin.append_left])
      (by ext j; simp [Fin.append_right])
    right_inv := fun z ↦ by
      ext i
      refine Fin.addCases (fun a ↦ by simp [Fin.append_left])
        (fun b ↦ by simp [Fin.append_right]) i
    map_add' := fun u v ↦ by
      ext i
      refine Fin.addCases (fun a ↦ by simp [Fin.append_left])
        (fun b ↦ by simp [Fin.append_right]) i
    map_smul' := fun c u ↦ by
      ext i
      refine Fin.addCases (fun a ↦ by simp [Fin.append_left])
        (fun b ↦ by simp [Fin.append_right]) i
    continuous_toFun := continuous_pi fun i ↦
      Fin.addCases
        (fun a ↦ by simpa [Fin.append_left, Function.comp_def] using
          (continuous_apply a).comp continuous_fst)
        (fun b ↦ by simpa [Fin.append_right, Function.comp_def] using
          (continuous_apply b).comp continuous_snd) i
    continuous_invFun := (continuous_pi fun i ↦ continuous_apply _).prodMk
      (continuous_pi fun j ↦ continuous_apply _) }

private lemma analyticAt_snd_apply {n k : ℕ} (j : Fin k) (p : (Fin n → ℂ) × (Fin k → ℂ)) :
    AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin k → ℂ) ↦ q.2 j) p :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) j).analyticAt p.2).comp
    analyticAt_snd

private lemma analyticAt_fst_comp {n k : ℕ} {g : (Fin n → ℂ) → ℂ}
    {p : (Fin n → ℂ) × (Fin k → ℂ)} (hg : AnalyticAt ℂ g p.1) :
    AnalyticAt ℂ (fun q : (Fin n → ℂ) × (Fin k → ℂ) ↦ g q.1) p :=
  hg.comp analyticAt_fst

/-- **Local Noetherian factorization of real analytic functions.** Every real analytic function
$f(x, y)$ at $(0, 0) \in \mathbb{R}^n \times \mathbb{R}^k$ admits a finite factorization
$f(x, y) = \sum_{l=1}^L c_l(x)\, h_l(x, y)$ on a product of closed balls around $0$, with each
$c_l$ and $h_l$ real analytic there and the fiber germs $y \mapsto h_l(0, y)$ linearly independent
over $\mathbb{R}$ at $0$. -/
theorem exists_noetherian_factorization {n k : ℕ} {f : (Fin n → ℝ) × (Fin k → ℝ) → ℝ}
    (hf : AnalyticAt ℝ f (0, 0)) :
    ∃ (L : ℕ) (ε₀ δ₀ : ℝ), 0 < ε₀ ∧ 0 < δ₀ ∧
      ∃ (c : Fin L → (Fin n → ℝ) → ℝ) (h : Fin L → (Fin n → ℝ) × (Fin k → ℝ) → ℝ),
        (∀ l, AnalyticOnNhd ℝ (c l) (closedBall 0 ε₀)) ∧
        (∀ l, AnalyticOnNhd ℝ (h l) (closedBall 0 ε₀ ×ˢ closedBall 0 δ₀)) ∧
        (∀ x ∈ closedBall (0 : Fin n → ℝ) ε₀, ∀ y ∈ closedBall (0 : Fin k → ℝ) δ₀,
          f (x, y) = ∑ l : Fin L, c l x * h l (x, y)) ∧
        (∀ w : Fin L → ℝ, (∃ l, w l ≠ 0) →
          ¬ (fun y ↦ ∑ l : Fin L, w l * h l (0, y)) =ᶠ[𝓝 (0 : Fin k → ℝ)] 0) := by
  classical
  let eR := prodFinEquivReal n k
  let eC := prodFinEquiv n k
  have hf_flat : AnalyticAt ℝ (f ∘ eR.symm) 0 :=
    hf.comp_of_eq (eR.symm.analyticAt 0) (map_zero eR.symm)
  obtain ⟨ρ, hρ, F_flat, hF_flat_an, hF_flat_real, hF_flat_star⟩ :=
    hf_flat.exists_complexification
  let F : (Fin n → ℂ) × (Fin k → ℂ) → ℂ := fun p ↦ F_flat (eC p)
  have heC_norm : ∀ p : (Fin n → ℂ) × (Fin k → ℂ), ‖eC p‖ = ‖p‖ := fun ⟨z, w⟩ ↦ by
    rw [Prod.norm_def]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg z))]
      intro i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · simp only [eC, prodFinEquiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left]
        exact (norm_le_pi_norm z a).trans (le_max_left _ _)
      · simp only [eC, prodFinEquiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right]
        exact (norm_le_pi_norm w b).trans (le_max_right _ _)
    · refine max_le ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro a
        simpa [eC, prodFinEquiv, Fin.append_left] using
          norm_le_pi_norm (eC (z, w)) (Fin.castAdd k a)
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro b
        simpa [eC, prodFinEquiv, Fin.append_right] using
          norm_le_pi_norm (eC (z, w)) (Fin.natAdd n b)
  have hF_an : AnalyticOnNhd ℂ F (ball 0 ρ ×ˢ ball 0 ρ) := fun ⟨z, w⟩ ⟨hz, hw⟩ ↦ by
    have hmem : eC (z, w) ∈ ball (fun _ : Fin (n + k) ↦ ((0 : ℝ) : ℂ)) ρ := by
      simp only [Complex.ofReal_zero]
      change eC (z, w) ∈ ball (0 : Fin (n + k) → ℂ) ρ
      rw [mem_ball_zero_iff, heC_norm, Prod.norm_def]
      exact max_lt (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 hw)
    exact (hF_flat_an _ hmem).comp (eC.analyticAt (z, w))
  have hF_real : ∀ x ∈ ball (0 : Fin n → ℝ) ρ, ∀ y ∈ ball (0 : Fin k → ℝ) ρ,
      F (fun i ↦ (x i : ℂ), fun j ↦ (y j : ℂ)) = (f (x, y) : ℂ) := by
    intro x hx y hy
    have hmem : eR (x, y) ∈ ball (0 : Fin (n + k) → ℝ) ρ := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hρ]
      intro i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · simp only [eR, prodFinEquivReal, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left]
        exact (norm_le_pi_norm x a).trans_lt (mem_ball_zero_iff.1 hx)
      · simp only [eR, prodFinEquivReal, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right]
        exact (norm_le_pi_norm y b).trans_lt (mem_ball_zero_iff.1 hy)
    have heq : eC (fun i ↦ (x i : ℂ), fun j ↦ (y j : ℂ)) = fun i ↦ (eR (x, y) i : ℂ) := by
      ext i
      refine Fin.addCases (fun a ↦ by simp [eC, eR, prodFinEquiv, prodFinEquivReal])
        (fun b ↦ by simp [eC, eR, prodFinEquiv, prodFinEquivReal]) i
    simp only [F, heq, hF_flat_real _ hmem, Function.comp_apply, eR.symm_apply_apply]
  have hF_star : ∀ z w, F (star z, star w) = star (F (z, w)) := fun z w ↦ by
    have heq : eC (star z, star w) = star (eC (z, w)) := by
      ext i
      refine Fin.addCases (fun a ↦ by simp [eC, prodFinEquiv])
        (fun b ↦ by simp [eC, prodFinEquiv]) i
    simp [F, heq, hF_flat_star]
  let R : ℝ := ρ / 2
  have hR : 0 < R := half_pos hρ
  have hR_lt : R < ρ := half_lt_self hρ
  have hcb_sub : closedBall (0 : Fin n → ℂ) R ×ˢ closedBall (0 : Fin k → ℂ) R ⊆
      ball 0 ρ ×ˢ ball 0 ρ :=
    Set.prod_mono (closedBall_subset_ball hR_lt) (closedBall_subset_ball hR_lt)
  obtain ⟨M_F, hM_F⟩ :=
    ((isCompact_closedBall (0 : Fin n → ℂ) R).prod
      (isCompact_closedBall (0 : Fin k → ℂ) R)).exists_bound_of_continuousOn
      ((hF_an.mono hcb_sub).continuousOn)
  let M : ℝ := max M_F 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM_le : ∀ z ∈ closedBall (0 : Fin n → ℂ) R, ∀ w ∈ closedBall (0 : Fin k → ℂ) R,
      ‖F (z, w)‖ ≤ M := fun z hz w hw ↦ (hM_F (z, w) ⟨hz, hw⟩).trans (le_max_left _ _)
  let c_coeff : (Fin k → ℕ) → (Fin n → ℂ) → ℂ := fun β z ↦
    (2 * π * I)⁻¹ ^ k *
      ∯ ζ in T(0, fun _ : Fin k ↦ R), (∏ j, ζ j ^ (β j + 1))⁻¹ * F (z, ζ)
  have hc_an : ∀ β, AnalyticOnNhd ℂ (c_coeff β) (ball 0 R) := fun β z₀ hz₀ ↦ by
    refine analyticAt_const.fun_mul ?_
    let K : Set (Fin k → ℂ) := univ.pi fun _ : Fin k ↦ sphere (0 : ℂ) R
    have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_sphere 0 R
    let g_wt : (Fin k → ℝ) → ℂ := fun θ ↦ ∏ j : Fin k, (R : ℂ) * Complex.exp (θ j * I) * I
    have hg_int : Integrable g_wt (volume.restrict (Icc (0 : Fin k → ℝ) (fun _ ↦ 2 * π))) := by
      refine Continuous.integrableOn_Icc ?_
      exact continuous_finsetProd _ fun j _ ↦ by fun_prop
    have hf_an_K : ∀ y ∈ K, AnalyticAt ℂ
        (fun p : (Fin n → ℂ) × (Fin k → ℂ) ↦ (∏ j, p.2 j ^ (β j + 1))⁻¹ * F p) (z₀, y) := by
      intro y hy
      have hy_cb : y ∈ closedBall (0 : Fin k → ℂ) R := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR.le]
        intro j
        exact (mem_sphere_zero_iff_norm.1 (hy j trivial)).le
      have hprod_ne : ∏ j : Fin k, y j ^ (β j + 1) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ <|
          norm_ne_zero_iff.1 ((mem_sphere_zero_iff_norm.1 (hy j trivial)).symm ▸ hR.ne')
      have hinv : AnalyticAt ℂ (fun p : (Fin n → ℂ) × (Fin k → ℂ) ↦
          (∏ j, p.2 j ^ (β j + 1))⁻¹) (z₀, y) :=
        (Finset.analyticAt_fun_prod _ fun j _ ↦
          (analyticAt_snd_apply j (z₀, y)).fun_pow (β j + 1)).inv hprod_ne
      exact hinv.fun_mul (hF_an (z₀, y) ⟨ball_subset_ball hR_lt.le hz₀,
        closedBall_subset_ball hR_lt hy_cb⟩)
    simpa only [torusIntegral, smul_eq_mul] using TauCeti.analyticAt_integral_smul
      (μ := volume.restrict (Icc (0 : Fin k → ℝ) (fun _ ↦ 2 * π)))
      hK_comp (TauCeti.continuous_torusMap 0 (fun _ ↦ R))
      (TauCeti.torusMap_mem_pi_sphere (fun _ ↦ hR.le)) hf_an_K hg_int
  have hc_le : ∀ β, ∀ z ∈ ball (0 : Fin n → ℂ) R,
      ‖c_coeff β z‖ ≤ M * (1 / R) ^ (∑ j, β j) := by
    intro β z hz
    simp only [c_coeff, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hbd : ∀ θ : Fin k → ℝ,
        ‖(∏ j, torusMap 0 (fun _ ↦ R) θ j ^ (β j + 1))⁻¹ *
          F (z, torusMap 0 (fun _ ↦ R) θ)‖ ≤ (R ^ (∑ j, β j) * R ^ k)⁻¹ * M := by
      intro θ
      have htn : ∀ j, ‖torusMap 0 (fun _ ↦ R) θ j‖ = R := fun j ↦ by
        simpa [sub_zero] using TauCeti.norm_torusMap_apply_sub_center (c := 0) θ j hR.le
      have hmem : torusMap 0 (fun _ ↦ R) θ ∈ closedBall (0 : Fin k → ℂ) R := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR.le]
        intro j; exact (htn j).le
      rw [norm_mul, norm_inv, norm_prod]
      have hprod_eq : ∏ j : Fin k, ‖torusMap 0 (fun _ ↦ R) θ j ^ (β j + 1)‖ =
          R ^ (∑ j, β j) * R ^ k := by
        simp_rw [norm_pow, htn]
        rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, pow_add]
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_left (hM_le z (ball_subset_closedBall hz) _ hmem) (by positivity)
    have hI := norm_torusIntegral_le_of_norm_le_const
      (f := fun ζ : Fin k → ℂ ↦ (∏ j, ζ j ^ (β j + 1))⁻¹ * F (z, ζ)) hbd
    calc ((2 * π)⁻¹) ^ k * ‖∯ ζ in T(0, fun _ : Fin k ↦ R),
            (∏ j, ζ j ^ (β j + 1))⁻¹ * F (z, ζ)‖
        ≤ ((2 * π)⁻¹) ^ k *
            ((2 * π) ^ k * (∏ _j : Fin k, |R|) * ((R ^ (∑ j, β j) * R ^ k)⁻¹ * M)) := by gcongr
      _ = M * (1 / R) ^ (∑ j, β j) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_of_pos hR,
            one_div, inv_pow]
          have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
          field_simp [h2pi, hR.ne']
  have hF_taylor : ∀ z ∈ ball (0 : Fin n → ℂ) R, ∀ w ∈ ball (0 : Fin k → ℂ) R,
      HasSum (fun β : Fin k → ℕ ↦ c_coeff β z * ∏ j, w j ^ β j) (F (z, w)) := by
    intro z hz w hw
    have hwj : ∀ j, ‖w j‖ < R := fun j ↦
      (norm_le_pi_norm w j).trans_lt (mem_ball_zero_iff.1 hw)
    let T := (j : Fin k) → sphere (0 : ℂ) |R|
    let a_fn (β : Fin k → ℕ) : C(T, ℂ) :=
      ⟨fun ζ ↦ (∏ j, w j ^ β j) * (∏ j, (ζ j : ℂ) ^ (β j + 1))⁻¹ * F (z, fun j ↦ ζ j), by
        refine (continuous_const.mul ?_).mul ?_
        · have hc := TauCeti.continuous_inv_prod_sub_pow (c := 0) (R := fun _ ↦ R)
            (fun _ ↦ hR.ne') β
          simpa only [Pi.zero_apply, sub_zero] using hc
        · exact ((hF_an.mono hcb_sub).continuousOn).comp_continuous
            (continuous_const.prodMk (continuous_pi fun j ↦
              continuous_subtypeVal.comp (continuous_apply j)))
            fun ζ ↦ ⟨ball_subset_closedBall hz, by
              rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR.le]
              intro j
              exact ((mem_sphere_zero_iff_norm.1 (ζ j).property).trans (abs_of_pos hR)).le⟩⟩
    have ha_norm : ∀ β, ‖a_fn β‖ ≤ (M / R ^ k) * ∏ j : Fin k, (‖w j‖ / R) ^ β j := by
      intro β
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro ζ
      have hζn : ∀ j, ‖(ζ j : ℂ)‖ = R := fun j ↦
        (mem_sphere_zero_iff_norm.1 (ζ j).property).trans (abs_of_pos hR)
      have hζ_cb : (fun j ↦ (ζ j : ℂ)) ∈ closedBall (0 : Fin k → ℂ) R := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR.le]
        intro j; exact (hζn j).le
      simp only [a_fn, ContinuousMap.coe_mk, norm_mul, norm_inv, norm_prod, norm_pow, hζn]
      have hprod_rw : (∏ j : Fin k, ‖w j‖ ^ β j) * (∏ j : Fin k, R ^ (β j + 1))⁻¹ =
          (1 / R ^ k) * ∏ j : Fin k, (‖w j‖ / R) ^ β j := by
        simp_rw [pow_succ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, div_pow, Finset.prod_div_distrib]
        field_simp [hR.ne']
      rw [hprod_rw]
      calc (1 / R ^ k) * (∏ j : Fin k, (‖w j‖ / R) ^ β j) * ‖F (z, fun j ↦ (ζ j : ℂ))‖
          ≤ (1 / R ^ k) * (∏ j : Fin k, (‖w j‖ / R) ^ β j) * M := by
            gcongr; exact hM_le z (ball_subset_closedBall hz) _ hζ_cb
        _ = (M / R ^ k) * ∏ j : Fin k, (‖w j‖ / R) ^ β j := by ring
    have ha_summ : Summable a_fn :=
      Summable.of_norm_bounded ((summable_fin_pi_geom (fun j ↦ ‖w j‖ / R)
        (fun j ↦ div_nonneg (norm_nonneg _) hR.le)
        (fun j ↦ (div_lt_one hR).2 (hwj j))).mul_left _) ha_norm
    let target : C(T, ℂ) :=
      ⟨fun ζ ↦ (∏ j, ((ζ j : ℂ) - w j))⁻¹ * F (z, fun j ↦ ζ j), by
        refine (Continuous.inv₀ (continuous_finsetProd _ fun j _ ↦
          (continuous_subtypeVal.comp (continuous_apply j)).sub continuous_const)
            fun ζ ↦ ?_).mul ?_
        · exact Finset.prod_ne_zero_iff.2 fun j _ ↦ sub_ne_zero.2 fun h ↦ by
            change (ζ j : ℂ) = w j at h
            have h1 : ‖(ζ j : ℂ)‖ = R :=
              (mem_sphere_zero_iff_norm.1 (ζ j).property).trans (abs_of_pos hR)
            linarith [hwj j, h ▸ h1]
        · exact ((hF_an.mono hcb_sub).continuousOn).comp_continuous
            (continuous_const.prodMk (continuous_pi fun j ↦
              continuous_subtypeVal.comp (continuous_apply j)))
            fun ζ ↦ ⟨ball_subset_closedBall hz, by
              rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR.le]
              intro j
              exact ((mem_sphere_zero_iff_norm.1 (ζ j).property).trans (abs_of_pos hR)).le⟩⟩
    have ha_hasSum : HasSum a_fn target := by
      convert ha_summ.hasSum
      ext ζ
      have hζn : ∀ j, ‖(ζ j : ℂ)‖ = R := fun j ↦
        (mem_sphere_zero_iff_norm.1 (ζ j).property).trans (abs_of_pos hR)
      have hζ0 : ∀ j, (ζ j : ℂ) ≠ 0 := fun j ↦ norm_ne_zero_iff.1 ((hζn j).symm ▸ hR.ne')
      have hgeom := hasSum_fin_pi_geom (fun j ↦ w j / (ζ j : ℂ)) fun j ↦ by
        rw [norm_div, hζn]; exact (div_lt_one hR).2 (hwj j)
      have hgeom' := (hgeom.mul_left ((∏ j, (ζ j : ℂ))⁻¹)).mul_right (F (z, fun j ↦ (ζ j : ℂ)))
      have hpt : HasSum (fun β ↦ a_fn β ζ) (target ζ) := by
        convert hgeom' using 1
        · ext β
          simp only [a_fn, ContinuousMap.coe_mk]
          congr 1
          simp_rw [div_pow, Finset.prod_div_distrib, pow_succ, Finset.prod_mul_distrib]
          field_simp [Finset.prod_ne_zero_iff.2 fun j _ ↦ hζ0 j,
            Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero (β j) (hζ0 j)]
        · simp only [target, ContinuousMap.coe_mk]
          congr 1
          rw [← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          field_simp [hζ0 j]
      have hev := (ContinuousMap.evalCLM ℂ ζ).hasSum ha_summ.hasSum
      exact hpt.unique (by simpa [ContinuousMap.evalCLM_apply] using hev)
    let L_int : C(T, ℂ) →L[ℂ] ℂ :=
      ((2 * π * I)⁻¹ ^ k) • TauCeti.torusIntegralCLM (E := ℂ) 0 (fun _ ↦ R)
    have hL_sum := L_int.hasSum ha_hasSum
    have hL_target : L_int target = F (z, w) := by
      simp only [L_int, smul_apply, smul_eq_mul]
      rw [TauCeti.torusIntegralCLM_eq_torusIntegral 0 (fun _ ↦ R) target
        (fun ζ ↦ (∏ j, (ζ j - w j))⁻¹ • F (z, ζ)) (fun _ ↦ rfl)]
      have hdiff : DifferentiableOn ℂ (fun ζ ↦ F (z, ζ))
          (univ.pi fun _ : Fin k ↦ closedBall (0 : ℂ) R) := by
        have hpi : (univ.pi fun _ : Fin k ↦ closedBall (0 : ℂ) R) =
            closedBall (0 : Fin k → ℂ) R := (closedBall_pi 0 hR.le).symm
        rw [hpi]
        exact fun ζ hζ ↦ ((hF_an (z, ζ) ⟨ball_subset_ball hR_lt.le hz,
          closedBall_subset_ball hR_lt hζ⟩).curry_right).differentiableAt.differentiableWithinAt
      have hw_pi : w ∈ univ.pi fun _ : Fin k ↦ ball (0 : ℂ) R :=
        fun j _ ↦ mem_ball_zero_iff.2 (hwj j)
      change (2 * π * I)⁻¹ ^ k *
        (∯ z_1 in T(fun _ : Fin k ↦ (0 : ℂ), fun _ : Fin k ↦ R),
          (∏ j, (z_1 j - w j))⁻¹ • F (z, z_1)) = F (z, w)
      rw [hdiff.torusIntegral_prod_sub_inv_smul hw_pi, smul_eq_mul, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ two_pi_I_ne_zero, one_pow, one_mul]
    rw [hL_target] at hL_sum
    convert hL_sum using 1
    ext β
    simp only [L_int, smul_apply, smul_eq_mul, c_coeff]
    rw [TauCeti.torusIntegralCLM_eq_torusIntegral 0 (fun _ ↦ R) (a_fn β)
      (fun ζ ↦ (∏ j, w j ^ β j) * ((∏ j, ζ j ^ (β j + 1))⁻¹ * F (z, ζ)))
      (fun ζ ↦ by simp [a_fn, mul_assoc]), torusIntegral_const_mul]
    ring
  have hc_real : ∀ β, ∀ x ∈ ball (0 : Fin n → ℝ) R,
      (c_coeff β (fun i ↦ (x i : ℂ))).im = 0 := by
    intro β x hx
    have hxC : (fun i ↦ (x i : ℂ)) ∈ ball (0 : Fin n → ℂ) R := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hR]
      intro i; simpa using (norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.1 hx)
    have hdiff_sum : Summable (fun γ : Fin k → ℕ ↦
        ‖c_coeff γ (fun i ↦ (x i : ℂ)) - star (c_coeff γ (fun i ↦ (x i : ℂ)))‖ *
          (R / 2) ^ (∑ j, γ j)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun γ ↦ ?_)
        ((summable_fin_pi_geom (fun _ : Fin k ↦ (1 / 2 : ℝ))
          (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)).mul_left (2 * M))
      have h1 : ‖c_coeff γ (fun i ↦ (x i : ℂ)) - star (c_coeff γ (fun i ↦ (x i : ℂ)))‖ ≤
          2 * (M * (1 / R) ^ (∑ j, γ j)) := by
        calc _ ≤ ‖c_coeff γ (fun i ↦ (x i : ℂ))‖ + ‖star (c_coeff γ (fun i ↦ (x i : ℂ)))‖ :=
              norm_sub_le _ _
          _ = 2 * ‖c_coeff γ (fun i ↦ (x i : ℂ))‖ := by rw [norm_star]; ring
          _ ≤ 2 * (M * (1 / R) ^ (∑ j, γ j)) := by gcongr; exact hc_le γ _ hxC
      calc ‖c_coeff γ (fun i ↦ (x i : ℂ)) - star (c_coeff γ (fun i ↦ (x i : ℂ)))‖ *
            (R / 2) ^ (∑ j, γ j)
          ≤ 2 * (M * (1 / R) ^ (∑ j, γ j)) * (R / 2) ^ (∑ j, γ j) := by gcongr
        _ = 2 * M * ((1 / R) * (R / 2)) ^ (∑ j, γ j) := by rw [mul_pow]; ring
        _ = 2 * M * ∏ j : Fin k, (1 / 2 : ℝ) ^ γ j := by
            rw [Finset.prod_pow_eq_pow_sum]
            have : (1 / R) * (R / 2) = (1 / 2 : ℝ) := by field_simp [hR.ne']
            rw [this]
    have hdiff_zero : ∀ w ∈ ball (0 : Fin k → ℂ) (R / 2),
        (∑' γ : Fin k → ℕ,
          (c_coeff γ (fun i ↦ (x i : ℂ)) - star (c_coeff γ (fun i ↦ (x i : ℂ)))) *
            ∏ j, w j ^ γ j) = 0 := by
      intro w hw
      have hwR : w ∈ ball (0 : Fin k → ℂ) R := ball_subset_ball (half_le_self hR.le) hw
      have hwsR : star w ∈ ball (0 : Fin k → ℂ) R := by
        simpa [mem_ball_zero_iff, norm_star] using hwR
      have hs1 := hF_taylor _ hxC w hwR
      have hs2 := (hF_taylor _ hxC (star w) hwsR).star
      have hstar_x : star (fun i ↦ (x i : ℂ)) = fun i ↦ (x i : ℂ) := by ext i; simp
      have hF_eq : star (F (fun i ↦ (x i : ℂ), star w)) = F (fun i ↦ (x i : ℂ), w) := by
        rw [← hF_star, hstar_x, star_star]
      rw [hF_eq] at hs2
      have hsub := hs1.sub hs2
      rw [sub_self] at hsub
      convert hsub.tsum_eq using 1
      congr 1; ext γ
      simp only [star_mul', star_prod, star_pow, Pi.star_apply, star_star]
      ring
    have heq := eq_zero_of_tsum_monomial_eq_zero (half_pos hR) hdiff_sum hdiff_zero β
    exact Complex.conj_eq_iff_im.1 (sub_eq_zero.1 heq).symm
  let c_germ : (Fin k → ℕ) → (Fin 1 → TauCeti.analyticGerms ℂ (0 : Fin n → ℂ)) := fun β _ ↦
    TauCeti.analyticGerms.ofAnalyticAt (c_coeff β) (hc_an β 0 (mem_ball_self hR))
  let M_ideal : Submodule (TauCeti.analyticGerms ℂ (0 : Fin n → ℂ))
      (Fin 1 → TauCeti.analyticGerms ℂ (0 : Fin n → ℂ)) :=
    Submodule.span _ (Set.range c_germ)
  obtain ⟨m, g, r₀, hr₀, hg_an, hg_mem, hg_div⟩ :=
    exists_uniform_submodule_division n 1 M_ideal
  have hspan : ∀ j : Fin m, ∃ α : (Fin k → ℕ) →₀ TauCeti.analyticGerms ℂ (0 : Fin n → ℂ),
      Finsupp.linearCombination (TauCeti.analyticGerms ℂ (0 : Fin n → ℂ)) c_germ α =
        (fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (g j i) (hg_an j i 0 (mem_ball_self hr₀))) :=
    fun j ↦ Finsupp.mem_span_range_iff_exists_finsupp.1 (hg_mem j)
  choose α hα using hspan
  let S : Finset (Fin k → ℕ) := Finset.univ.biUnion fun j : Fin m ↦ (α j).support
  let L : ℕ := S.card
  let β_idx : Fin L → (Fin k → ℕ) := fun l ↦ (S.equivFin.symm l).val
  have hβ_inj : Function.Injective β_idx := fun l₁ l₂ h ↦
    S.equivFin.symm.injective (Subtype.ext h)
  choose A hA_at hA_eq using fun (j : Fin m) (l : Fin L) ↦
    TauCeti.analyticGerms.exists_ofAnalyticAt (α j (β_idx l))
  have hA_nhd : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      (∀ j l, AnalyticAt ℂ (A j l) z) ∧
      (∀ j, g j 0 z = ∑ l : Fin L, A j l z * c_coeff (β_idx l) z) := by
    refine (Filter.eventually_all.2 fun j ↦ Filter.eventually_all.2 fun l ↦
      (hA_at j l).eventually_analyticAt).and (Filter.eventually_all.2 fun j ↦ ?_)
    have hgj : TauCeti.analyticGerms.ofAnalyticAt (g j 0) (hg_an j 0 0 (mem_ball_self hr₀)) =
        ∑ l : Fin L, α j (β_idx l) * c_germ (β_idx l) 0 := by
      have h1 := congrFun (hα j).symm 0
      rw [h1, Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsub : (α j).support ⊆ S :=
        Finset.subset_biUnion_of_mem (u := fun j : Fin m ↦ (α j).support) (Finset.mem_univ j)
      rw [Finset.sum_subset hsub (fun β _ hβ ↦ by simp [Finsupp.notMem_support_iff.1 hβ])]
      rw [← Finset.sum_coe_sort S]
      exact (Equiv.sum_comp S.equivFin.symm _).symm
    have hrhs : ∑ l : Fin L, α j (β_idx l) * c_germ (β_idx l) 0 =
        TauCeti.analyticGerms.ofAnalyticAt (fun z ↦ ∑ l : Fin L, A j l z * c_coeff (β_idx l) z)
          (Finset.analyticAt_fun_sum _ fun l _ ↦
            (hA_at j l).fun_mul (hc_an (β_idx l) 0 (mem_ball_self hR))) := by
      have hgen : ∀ s : Finset (Fin L),
          ∑ l ∈ s, α j (β_idx l) * c_germ (β_idx l) 0 =
            TauCeti.analyticGerms.ofAnalyticAt
              (fun z ↦ ∑ l ∈ s, A j l z * c_coeff (β_idx l) z)
              (Finset.analyticAt_fun_sum s fun l _ ↦
                (hA_at j l).fun_mul (hc_an (β_idx l) 0 (mem_ball_self hR))) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty, ← TauCeti.analyticGerms.ofAnalyticAt_zero]
          exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ by simp)
        | @insert l s hl ih =>
          rw [Finset.sum_insert hl, ih, ← hA_eq j l]
          simp only [c_germ]
          rw [← TauCeti.analyticGerms.ofAnalyticAt_mul, ← TauCeti.analyticGerms.ofAnalyticAt_add]
          exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun z ↦ by
            simp [Finset.sum_insert hl])
      exact hgen Finset.univ
    rw [hrhs] at hgj
    exact TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.1 hgj
  obtain ⟨r_A, hr_A, hball_A⟩ := Metric.mem_nhds_iff.1 hA_nhd
  obtain ⟨r', C_div, hr', hr'_R, hr'_r₀, hC_div, hdiv_M⟩ := hg_div R hR
  let r_x : ℝ := min r' (r_A / 2)
  have hr_x : 0 < r_x := lt_min hr' (half_pos hr_A)
  have hr_x_r' : r_x ≤ r' := min_le_left _ _
  have hr_x_R : r_x ≤ R := hr_x_r'.trans hr'_R
  have hr_x_rA : r_x < r_A := (min_le_right _ _).trans_lt (half_lt_self hr_A)
  have hA_an_cb : ∀ j l, AnalyticOnNhd ℂ (A j l) (closedBall 0 r_x) := fun j l z hz ↦
    (hball_A ((mem_closedBall.1 hz).trans_lt hr_x_rA)).1 j l
  have hA_eq_b : ∀ j, ∀ z ∈ ball (0 : Fin n → ℂ) r_x,
      g j 0 z = ∑ l : Fin L, A j l z * c_coeff (β_idx l) z := fun j z hz ↦
    (hball_A ((mem_ball.1 hz).trans hr_x_rA)).2 j
  have hMA_ex : ∃ M_A : ℝ, 0 ≤ M_A ∧
      ∀ j : Fin m, ∀ l : Fin L, ∀ z ∈ closedBall (0 : Fin n → ℂ) r_x, ‖A j l z‖ ≤ M_A := by
    have hcomp : IsCompact (closedBall (0 : Fin n → ℂ) r_x) := isCompact_closedBall 0 r_x
    choose B hB using fun (p : Fin m × Fin L) ↦
      hcomp.exists_bound_of_continuousOn (hA_an_cb p.1 p.2).continuousOn
    refine ⟨Finset.univ.sum fun p : Fin m × Fin L ↦ max (B p) 0,
      Finset.sum_nonneg fun p _ ↦ le_max_right _ _, fun j l z hz ↦ ?_⟩
    exact (hB (j, l) z hz).trans <| (le_max_left _ _).trans <|
      Finset.single_le_sum (fun p _ ↦ le_max_right _ _) (Finset.mem_univ (j, l))
  obtain ⟨M_A, hM_A0, hM_A_le⟩ := hMA_ex
  have hdiv_each : ∀ β : Fin k → ℕ, ∃ q : Fin m → (Fin n → ℂ) → ℂ,
      (∀ j, AnalyticOnNhd ℂ (q j) (ball 0 r')) ∧
      (∀ j, ∀ z ∈ ball (0 : Fin n → ℂ) r',
        ‖q j z‖ ≤ C_div * (M * (1 / R) ^ (∑ j, β j))) ∧
      (∀ z ∈ ball (0 : Fin n → ℂ) r',
        c_coeff β z = ∑ j : Fin m, q j z * g j 0 z) := by
    intro β
    obtain ⟨q, hq_an, hq_le, hq_eq⟩ := hdiv_M (fun _ ↦ c_coeff β)
      (M * (1 / R) ^ (∑ j, β j)) (by positivity) (fun _ ↦ hc_an β)
      (fun _ z hz ↦ hc_le β z hz) (Submodule.subset_span ⟨β, rfl⟩)
    exact ⟨q, hq_an, hq_le, fun z hz ↦ hq_eq 0 z hz⟩
  choose q_div hq_an hq_le hq_eq using hdiv_each
  let d_coeff : (Fin k → ℕ) → Fin L → (Fin n → ℂ) → ℂ := fun β l z ↦
    if h : ∃ l' : Fin L, β_idx l' = β then
      if h.choose = l then 1 else 0
    else
      ∑ j : Fin m, q_div β j z * A j l z
  have hd_an : ∀ β l, AnalyticOnNhd ℂ (d_coeff β l) (ball 0 r_x) := fun β l ↦ by
    simp only [d_coeff]
    split_ifs
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const
    · refine Finset.analyticOnNhd_fun_sum _ fun j _ ↦
        ((hq_an β j).mono (ball_subset_ball hr_x_r')).mul
          ((hA_an_cb j l).mono ball_subset_closedBall)
  let K_ov : ℝ := (m : ℝ) * C_div * M_A * M + ∑ l' : Fin L, R ^ (∑ j, β_idx l' j) + 1
  have hK_ov : 0 < K_ov := by positivity
  have hd_le : ∀ β l, ∀ z ∈ ball (0 : Fin n → ℂ) r_x,
      ‖d_coeff β l z‖ ≤ K_ov * (1 / R) ^ (∑ j, β j) := by
    intro β l z hz
    simp only [d_coeff]
    split_ifs with hex hch
    · rw [norm_one]
      have hl' := hex.choose_spec
      have hle_sum : R ^ (∑ j, β j) ≤ ∑ l' : Fin L, R ^ (∑ j, β_idx l' j) := by
        rw [← hl']
        exact Finset.single_le_sum (f := fun l' : Fin L ↦ R ^ (∑ j, β_idx l' j))
          (fun l' _ ↦ pow_nonneg hR.le _) (Finset.mem_univ hex.choose)
      have h1 : R ^ (∑ j, β j) ≤ K_ov := by
        have hpos1 : 0 ≤ (m : ℝ) * C_div * M_A * M := by positivity
        linarith
      calc (1 : ℝ) = R ^ (∑ j, β j) * (1 / R) ^ (∑ j, β j) := by
              rw [← mul_pow, mul_one_div_cancel hR.ne', one_pow]
        _ ≤ K_ov * (1 / R) ^ (∑ j, β j) := by gcongr
    · rw [norm_zero]; positivity
    · calc ‖∑ j : Fin m, q_div β j z * A j l z‖
          ≤ ∑ j : Fin m, ‖q_div β j z * A j l z‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin m, (C_div * (M * (1 / R) ^ (∑ j, β j))) * M_A := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul (hq_le β j z (ball_subset_ball hr_x_r' hz))
              (hM_A_le j l z (ball_subset_closedBall hz)) (norm_nonneg _) (by positivity)
        _ = ((m : ℝ) * C_div * M_A * M) * (1 / R) ^ (∑ j, β j) := by simp; ring
        _ ≤ K_ov * (1 / R) ^ (∑ j, β j) := by
            gcongr
            have : 0 ≤ ∑ l' : Fin L, R ^ (∑ j, β_idx l' j) :=
              Finset.sum_nonneg fun l' _ ↦ pow_nonneg hR.le _
            linarith
  have hd_fac : ∀ β, ∀ z ∈ ball (0 : Fin n → ℂ) r_x,
      c_coeff β z = ∑ l : Fin L, c_coeff (β_idx l) z * d_coeff β l z := by
    intro β z hz
    by_cases hex : ∃ l' : Fin L, β_idx l' = β
    · have hch : β_idx hex.choose = β := hex.choose_spec
      simp only [d_coeff, dite_eq_left hex]
      rw [Finset.sum_eq_single hex.choose]
      · simp [hch]
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [d_coeff, dite_eq_right hex]
      rw [hq_eq β z (ball_subset_ball hr_x_r' hz)]
      simp_rw [hA_eq_b _ z hz, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hd_delta : ∀ l' l : Fin L, d_coeff (β_idx l') l 0 = if l' = l then 1 else 0 := by
    intro l' l
    have hex : ∃ l'' : Fin L, β_idx l'' = β_idx l' := ⟨l', rfl⟩
    have hch : hex.choose = l' := hβ_inj hex.choose_spec
    simp only [d_coeff, dite_eq_left hex, hch]
  let H : Fin L → (Fin n → ℂ) × (Fin k → ℂ) → ℂ := fun l p ↦
    ∑' β : Fin k → ℕ, d_coeff β l p.1 * ∏ j : Fin k, p.2 j ^ β j
  have hH_bound : ∀ l β, ∀ p ∈ ball (0 : Fin n → ℂ) r_x ×ˢ ball (0 : Fin k → ℂ) (R / 2),
      ‖d_coeff β l p.1 * ∏ j : Fin k, p.2 j ^ β j‖ ≤
        K_ov * ∏ j : Fin k, (1 / 2 : ℝ) ^ β j := by
    intro l β ⟨z, w⟩ ⟨hz, hw⟩
    rw [norm_mul, norm_prod]
    have hwn : ∀ j, ‖w j‖ ≤ R / 2 := fun j ↦
      ((norm_le_pi_norm w j).trans_lt (mem_ball_zero_iff.1 hw)).le
    have hprod_le : ∏ j : Fin k, ‖w j ^ β j‖ ≤ (R / 2) ^ (∑ j, β j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hwn j) _
    calc ‖d_coeff β l z‖ * ∏ j : Fin k, ‖w j ^ β j‖
        ≤ (K_ov * (1 / R) ^ (∑ j, β j)) * (R / 2) ^ (∑ j, β j) :=
          mul_le_mul (hd_le β l z hz) hprod_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (by positivity)
      _ = K_ov * ((1 / R) * (R / 2)) ^ (∑ j, β j) := by rw [mul_pow]; ring
      _ = K_ov * ∏ j : Fin k, (1 / 2 : ℝ) ^ β j := by
          rw [Finset.prod_pow_eq_pow_sum]
          have : (1 / R) * (R / 2) = (1 / 2 : ℝ) := by field_simp [hR.ne']
          rw [this]
  have hgeom_half : Summable (fun β : Fin k → ℕ ↦ K_ov * ∏ j : Fin k, (1 / 2 : ℝ) ^ β j) :=
    (summable_fin_pi_geom (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num)).mul_left K_ov
  have hH_an : ∀ l, AnalyticOnNhd ℂ (H l) (ball 0 r_x ×ˢ ball 0 (R / 2)) := fun l ↦
    analyticOnNhd_tsum_prod hgeom_half
      (fun β ⟨z, w⟩ ⟨hz, _⟩ ↦
        (analyticAt_fst_comp (hd_an β l z hz)).fun_mul
          (Finset.analyticAt_fun_prod _ fun j _ ↦
            (analyticAt_snd_apply j (z, w)).fun_pow (β j)))
      (hH_bound l)
  have hF_fac : ∀ z ∈ ball (0 : Fin n → ℂ) r_x, ∀ w ∈ ball (0 : Fin k → ℂ) (R / 2),
      F (z, w) = ∑ l : Fin L, c_coeff (β_idx l) z * H l (z, w) := by
    intro z hz w hw
    have hsF := hF_taylor z (ball_subset_ball hr_x_R hz) w
      (ball_subset_ball (half_le_self hR.le) hw)
    have hsH : ∀ l, HasSum (fun β : Fin k → ℕ ↦ d_coeff β l z * ∏ j, w j ^ β j) (H l (z, w)) :=
      fun l ↦ (Summable.of_norm_bounded hgeom_half (fun β ↦ hH_bound l β (z, w) ⟨hz, hw⟩)).hasSum
    have hs_sum : HasSum
        (fun β : Fin k → ℕ ↦ ∑ l : Fin L, c_coeff (β_idx l) z * (d_coeff β l z * ∏ j, w j ^ β j))
        (∑ l : Fin L, c_coeff (β_idx l) z * H l (z, w)) :=
      hasSum_sum fun l _ ↦ (hsH l).mul_left (c_coeff (β_idx l) z)
    refine hsF.unique ?_
    convert hs_sum using 1
    ext β
    rw [hd_fac β z hz, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  let ε₀ : ℝ := r_x / 2
  let δ₀ : ℝ := R / 4
  have hε₀ : 0 < ε₀ := half_pos hr_x
  have hδ₀ : 0 < δ₀ := by positivity
  let c_real : Fin L → (Fin n → ℝ) → ℝ := fun l x ↦ (c_coeff (β_idx l) (fun i ↦ (x i : ℂ))).re
  let h_real : Fin L → (Fin n → ℝ) × (Fin k → ℝ) → ℝ := fun l p ↦
    (H l (fun i ↦ (p.1 i : ℂ), fun j ↦ (p.2 j : ℂ))).re
  let toC_n : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM
  let toC_k : (Fin k → ℝ) →L[ℝ] (Fin k → ℂ) :=
    ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM
  have hc_real_an : ∀ l, AnalyticOnNhd ℝ (c_real l) (closedBall 0 ε₀) := fun l x hx ↦ by
    have hxC : toC_n x ∈ ball (0 : Fin n → ℂ) R := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hR]
      intro i
      have h1 : ‖x i‖ ≤ ε₀ := (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx)
      have : ε₀ < R := (half_lt_self hr_x).trans_le hr_x_R
      simpa [toC_n] using h1.trans_lt this
    exact (Complex.reCLM.analyticAt _).comp
      (((hc_an (β_idx l) _ hxC).restrictScalars (𝕜 := ℝ)).comp (toC_n.analyticAt x))
  have hh_real_an : ∀ l, AnalyticOnNhd ℝ (h_real l) (closedBall 0 ε₀ ×ˢ closedBall 0 δ₀) := by
    intro l ⟨x, y⟩ ⟨hx, hy⟩
    have hxC : toC_n x ∈ ball (0 : Fin n → ℂ) r_x := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr_x]
      intro i
      have h1 : ‖x i‖ ≤ ε₀ := (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx)
      simpa [toC_n] using h1.trans_lt (half_lt_self hr_x)
    have hyC : toC_k y ∈ ball (0 : Fin k → ℂ) (R / 2) := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff (half_pos hR)]
      intro j
      have h1 : ‖y j‖ ≤ δ₀ := (norm_le_pi_norm y j).trans (mem_closedBall_zero_iff.1 hy)
      have : δ₀ < R / 2 := by dsimp only [δ₀]; linarith
      simpa [toC_k] using h1.trans_lt this
    exact (Complex.reCLM.analyticAt _).comp
      (((hH_an l (toC_n x, toC_k y) ⟨hxC, hyC⟩).restrictScalars (𝕜 := ℝ)).comp_of_eq
        ((toC_n.prodMap toC_k).analyticAt (x, y)) rfl)
  have hfac_real : ∀ x ∈ closedBall (0 : Fin n → ℝ) ε₀, ∀ y ∈ closedBall (0 : Fin k → ℝ) δ₀,
      f (x, y) = ∑ l : Fin L, c_real l x * h_real l (x, y) := by
    intro x hx y hy
    have hx_rx : x ∈ ball (0 : Fin n → ℝ) r_x :=
      closedBall_subset_ball (half_lt_self hr_x) hx
    have hx_R : x ∈ ball (0 : Fin n → ℝ) R := ball_subset_ball hr_x_R hx_rx
    have hx_ρ : x ∈ ball (0 : Fin n → ℝ) ρ := ball_subset_ball hR_lt.le hx_R
    have hy_R2 : y ∈ ball (0 : Fin k → ℝ) (R / 2) :=
      closedBall_subset_ball (by dsimp only [δ₀]; linarith) hy
    have hy_ρ : y ∈ ball (0 : Fin k → ℝ) ρ :=
      ball_subset_ball ((half_le_self hR.le).trans hR_lt.le) hy_R2
    have hxC : (fun i ↦ (x i : ℂ)) ∈ ball (0 : Fin n → ℂ) r_x := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr_x]
      intro i; simpa using (norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.1 hx_rx)
    have hyC : (fun j ↦ (y j : ℂ)) ∈ ball (0 : Fin k → ℂ) (R / 2) := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff (half_pos hR)]
      intro j; simpa using (norm_le_pi_norm y j).trans_lt (mem_ball_zero_iff.1 hy_R2)
    have hre := congrArg Complex.re (hF_fac _ hxC _ hyC)
    rw [hF_real x hx_ρ y hy_ρ, Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Complex.mul_re, hc_real (β_idx l) x hx_R, zero_mul, sub_zero]
  have hlin_ind : ∀ w : Fin L → ℝ, (∃ l, w l ≠ 0) →
      ¬ (fun y ↦ ∑ l : Fin L, w l * h_real l (0, y)) =ᶠ[𝓝 (0 : Fin k → ℝ)] 0 := by
    intro w ⟨l₀, hl₀⟩ hzero
    let a_lin : (Fin k → ℕ) → ℂ := fun β ↦
      ((∑ l : Fin L, w l * (d_coeff β l 0).re : ℝ) : ℂ)
    let M_w : ℝ := ∑ l : Fin L, |w l|
    have hM_w : 0 ≤ M_w := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have ha_le : ∀ β, ‖a_lin β‖ ≤ M_w * K_ov * (1 / R) ^ (∑ j, β j) := fun β ↦ by
      simp only [a_lin, Complex.norm_real, Real.norm_eq_abs]
      calc |∑ l : Fin L, w l * (d_coeff β l 0).re|
          ≤ ∑ l : Fin L, |w l * (d_coeff β l 0).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : Fin L, |w l| * (K_ov * (1 / R) ^ (∑ j, β j)) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              ((Complex.abs_re_le_norm _).trans (hd_le β l 0 (mem_ball_self hr_x)))
              (abs_nonneg _)
        _ = M_w * K_ov * (1 / R) ^ (∑ j, β j) := by
            rw [← Finset.sum_mul]; ring
    have ha_summ : Summable (fun β : Fin k → ℕ ↦ ‖a_lin β‖ * (R / 2) ^ (∑ j, β j)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun β ↦ ?_)
        ((summable_fin_pi_geom (fun _ : Fin k ↦ (1 / 2 : ℝ))
          (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)).mul_left (M_w * K_ov))
      calc ‖a_lin β‖ * (R / 2) ^ (∑ j, β j)
          ≤ (M_w * K_ov * (1 / R) ^ (∑ j, β j)) * (R / 2) ^ (∑ j, β j) := by gcongr; exact ha_le β
        _ = M_w * K_ov * ((1 / R) * (R / 2)) ^ (∑ j, β j) := by rw [mul_pow]; ring
        _ = M_w * K_ov * ∏ j : Fin k, (1 / 2 : ℝ) ^ β j := by
            rw [Finset.prod_pow_eq_pow_sum]
            have : (1 / R) * (R / 2) = (1 / 2 : ℝ) := by field_simp [hR.ne']
            rw [this]
    let G : (Fin k → ℂ) → ℂ := fun z ↦ ∑' β : Fin k → ℕ, a_lin β * ∏ j : Fin k, z j ^ β j
    have hG_an : AnalyticOnNhd ℂ G (ball 0 (R / 2)) := by
      have hprod := analyticOnNhd_tsum_prod (n := 0) (k := k) (r₁ := 1) (r₂ := R / 2)
        (t := fun β p ↦ a_lin β * ∏ j : Fin k, p.2 j ^ β j)
        (u := fun β ↦ M_w * K_ov * ∏ j : Fin k, (1 / 2 : ℝ) ^ β j)
        ((summable_fin_pi_geom (fun _ : Fin k ↦ (1 / 2 : ℝ))
          (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)).mul_left (M_w * K_ov))
        (fun β ⟨z₁, z⟩ _ ↦ analyticAt_const.fun_mul
          (Finset.analyticAt_fun_prod _ fun j _ ↦
            (analyticAt_snd_apply j (z₁, z)).fun_pow (β j)))
        (fun β ⟨_, z⟩ ⟨_, hz⟩ ↦ by
          rw [norm_mul, norm_prod]
          have hzn : ∀ j, ‖z j‖ ≤ R / 2 := fun j ↦
            ((norm_le_pi_norm z j).trans_lt (mem_ball_zero_iff.1 hz)).le
          have hprod_le : ∏ j : Fin k, ‖z j ^ β j‖ ≤ (R / 2) ^ (∑ j, β j) := by
            rw [← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hzn j) _
          calc ‖a_lin β‖ * ∏ j : Fin k, ‖z j ^ β j‖
              ≤ (M_w * K_ov * (1 / R) ^ (∑ j, β j)) * (R / 2) ^ (∑ j, β j) :=
                mul_le_mul (ha_le β) hprod_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                  (by positivity)
            _ = M_w * K_ov * ((1 / R) * (R / 2)) ^ (∑ j, β j) := by rw [mul_pow]; ring
            _ = M_w * K_ov * ∏ j : Fin k, (1 / 2 : ℝ) ^ β j := by
                rw [Finset.prod_pow_eq_pow_sum]
                have : (1 / R) * (R / 2) = (1 / 2 : ℝ) := by field_simp [hR.ne']
                rw [this])
      intro z hz
      exact (hprod (0, z) ⟨mem_ball_self zero_lt_one, hz⟩).comp
        (analyticAt_const.prod analyticAt_id)
    have hG_real_zero : ∀ᶠ y in 𝓝 (0 : Fin k → ℝ), G (fun j ↦ (y j : ℂ)) = 0 := by
      filter_upwards [hzero, ball_mem_nhds (0 : Fin k → ℝ) (half_pos hR)] with y hy hyb
      have hyC : (fun j ↦ (y j : ℂ)) ∈ ball (0 : Fin k → ℂ) (R / 2) := by
        rw [mem_ball_zero_iff, pi_norm_lt_iff (half_pos hR)]
        intro j; simpa using (norm_le_pi_norm y j).trans_lt (mem_ball_zero_iff.1 hyb)
      have hsH : ∀ l, HasSum
          (fun β : Fin k → ℕ ↦ (d_coeff β l 0).re * ∏ j : Fin k, y j ^ β j)
          (h_real l (0, y)) := fun l ↦ by
        have hC := (Summable.of_norm_bounded hgeom_half
          (fun β ↦ hH_bound l β (0, fun j ↦ (y j : ℂ)) ⟨mem_ball_self hr_x, hyC⟩)).hasSum
        have hre := Complex.reCLM.hasSum hC
        convert hre using 1
        · ext β
          have hprodR : (∏ j : Fin k, (y j : ℂ) ^ β j) = ((∏ j : Fin k, y j ^ β j : ℝ) : ℂ) := by
            push_cast; rfl
          simp only [Complex.reCLM_apply, hprodR, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
        · simp [h_real, H, Pi.zero_def]
      have hs_lin := hasSum_sum fun l (_ : l ∈ Finset.univ) ↦ (hsH l).mul_left (w l)
      have hs_linC := Complex.ofRealCLM.hasSum hs_lin
      have hG_eq : G (fun j ↦ (y j : ℂ)) = ((∑ l : Fin L, w l * h_real l (0, y) : ℝ) : ℂ) := by
        symm
        refine hs_linC.tsum_eq.symm.trans ?_
        congr 1; ext β
        simp only [a_lin, Complex.ofRealCLM_apply]
        push_cast
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hG_eq, hy, Pi.zero_apply, Complex.ofReal_zero]
    have hG_ev0 : G =ᶠ[𝓝 (0 : Fin k → ℂ)] 0 :=
      (hG_an 0 (mem_ball_self (half_pos hR))).eventually_eq_zero_of_eventually_real
        (by convert hG_real_zero using 2)
    have hG_all0 : ∀ z ∈ ball (0 : Fin k → ℂ) (R / 2), G z = 0 := fun z hz ↦
      hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 (R / 2)).isPreconnected (mem_ball_self (half_pos hR)) hG_ev0 hz
    have ha0 := eq_zero_of_tsum_monomial_eq_zero (half_pos hR) ha_summ hG_all0 (β_idx l₀)
    have hreal0 : ∑ l : Fin L, w l * (d_coeff (β_idx l₀) l 0).re = 0 :=
      Complex.ofReal_eq_zero.1 ha0
    have hsum_l₀ : ∑ l : Fin L, w l * (d_coeff (β_idx l₀) l 0).re = w l₀ := by
      rw [Finset.sum_eq_single l₀]
      · simp [hd_delta]
      · intro l _ hl; simp [hd_delta, Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hl₀ (hsum_l₀ ▸ hreal0)
  exact ⟨L, ε₀, δ₀, hε₀, hδ₀, c_real, h_real, hc_real_an, hh_real_an, hfac_real, hlin_ind⟩

end MainFactorization

end Real
