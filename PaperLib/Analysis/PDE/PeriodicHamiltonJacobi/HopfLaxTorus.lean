/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.PeriodicHamiltonJacobi.TorusSemiconcave
public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential.Basic
import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
import TauCeti.Data.EReal.Operations

/-!
# Hopf–Lax Semigroup, Dual Coercivity, and Periodic Hamilton–Jacobi Uniqueness

Reusable evolutionary Hamilton–Jacobi theory on `EuclideanSpace ℝ (Fin d)` and `UnitAddTorus`
covers (`Dynamics.IsLatticePeriodic`), developing the Legendre–Fenchel dual Lagrangian, the convex
Hopf–Lax semigroup `Dynamics.hopfLaxConvex`, Crandall–Lions comparison on `[0, T] × ℝ^d`, and
viscosity uniqueness:

1. **Convex coercive dual Lagrangian API**: global minimum attainment, finiteness at `0` under
   coercivity, uniform linear lower bounds (valid in all dimensions `d : ℕ`, including `d = 0`),
   superlinear coercivity of $H^*$, Fenchel–Moreau biconjugation $H^{**} = H$, and nonempty dual
   domain via subdifferential existence at `0`.
2. **Hopf–Lax semigroup `Dynamics.hopfLaxConvex`**: compact attainment in `closedBall 0 R`,
   preservation of `ℤ^d`-periodicity, spatial Lipschitz regularity, periodic semiconcavity
   (`IsPeriodicSemiConcaveDiff` and `IsPeriodicSemiConcaveInterp`), dynamic programming semigroup
   law, uniform temporal Lipschitz regularity, joint continuity on `[0, ∞) × ℝ^d`, and
   `TauCeti.PDE.IsEvolutiveHJSolutionOn` verification on `(0, T) × ℝ^d`.
3. **Periodic Crandall–Lions comparison & uniqueness**: comparison principle for separable
   periodic Hamiltonians $H_0(p) - V(x)$ on `[0, T] × ℝ^d`, viscosity uniqueness, and
   identification of periodic viscosity solutions with `hopfLaxConvex`.
4. **Non-vacuity & sharpness witnesses**: quadratic Hamiltonian with `Dynamics.periodicCosWitness`,
   failure of coercivity and finiteness of $H^*(0)$ for $p \mapsto p_0$, and failure of comparison
   without initial ordering.

## Main declarations

- **Dual Lagrangian API**: `Dynamics.fenchelConjugate_innerₗ_coe_ne_bot`,
  `Dynamics.exists_isMinOn_univ_of_convexOn_cocompact`,
  `Dynamics.fenchelConjugate_innerₗ_zero_ne_top`,
  `Dynamics.exists_linear_le_fenchelConjugate_innerₗ`,
  `Dynamics.exists_linear_le_toReal_fenchelConjugate_innerₗ`,
  `Dynamics.eventually_mul_norm_le_fenchelConjugate_innerₗ`,
  `Dynamics.tendsto_fenchelConjugate_innerₗ_cocompact_atTop`,
  `Dynamics.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ_coe`,
  `Dynamics.exists_fenchelConjugate_innerₗ_toReal_eq_neg_zero`.
- **Hopf–Lax operator**: `Dynamics.hopfLaxConvex`, `Dynamics.hopfLaxConvex_def`,
  `Dynamics.hopfLaxConvex_of_pos`, `Dynamics.hopfLaxConvex_of_nonpos`,
  `Dynamics.hopfLaxConvex_zero`, `Dynamics.hopfLaxConvex_le_add`,
  `Dynamics.exists_mem_closedBall_hopfLaxConvex_eq`,
  `Dynamics.IsLatticePeriodic.hopfLaxConvex`, `LipschitzWith.hopfLaxConvex`,
  `Dynamics.IsPeriodicSemiConcaveDiff.hopfLaxConvex`,
  `Dynamics.IsPeriodicSemiConcaveInterp.hopfLaxConvex`, `Dynamics.hopfLaxConvex_add`,
  `Dynamics.abs_hopfLaxConvex_sub_time_le`, `Dynamics.continuousOn_hopfLaxConvex`,
  `Dynamics.isEvolutiveHJSolutionOn_hopfLaxConvex_Ioi`,
  `Dynamics.isEvolutiveHJSolutionOn_hopfLaxConvex`.
- **Periodic Crandall–Lions comparison & uniqueness**:
  `Dynamics.le_of_isEvolutiveHJSubsolutionOn_of_isEvolutiveHJSupersolutionOn_periodic`,
  `Dynamics.eq_of_isEvolutiveHJSolutionOn_periodic`,
  `Dynamics.eq_hopfLaxConvex_of_isEvolutiveHJSolutionOn`.
- **Witnesses**: `Dynamics.hopfLaxConvex_quadratic_periodicCosWitness`,
  `Dynamics.not_tendsto_cocompact_coord_zero_fin1`,
  `Dynamics.not_le_of_isEvolutiveHJSolutionOn_without_init_fin1`.

## References

* Alessio Basti, Fabio Camilli, *$L^p$ Estimates for Numerical Approximation of Convex
  Hamilton-Jacobi Equations*, arXiv:2512.24051 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient NNReal RealInnerProductSpace

namespace Dynamics

/-! ### Convex coercive dual Lagrangian API -/

section DualLagrangian

variable {d : ℕ}

private lemma continuous_of_convexOn_univ {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H) : Continuous H :=
  continuousOn_univ.mp (hH_conv.continuousOn isOpen_univ)

private lemma convex_epigraph_coe_of_convexOn {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (H p.1 : EReal) ≤ p.2} := by
  simpa only [mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hH_conv

/-- The Legendre–Fenchel conjugate of any real-valued Hamiltonian never takes `⊥`. -/
theorem fenchelConjugate_innerₗ_coe_ne_bot (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun p ↦ (H p : EReal)) q ≠ ⊥ :=
  TauCeti.fenchelConjugate_ne_bot (innerₗ _) (x := 0) (EReal.coe_ne_top (H 0)) q

/-- A convex coercive Hamiltonian on `EuclideanSpace ℝ (Fin d)` attains a global minimum. -/
theorem exists_isMinOn_univ_of_convexOn_cocompact {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H)
    (hH_coerc : Tendsto H (cocompact (EuclideanSpace ℝ (Fin d))) atTop) :
    ∃ p₀ : EuclideanSpace ℝ (Fin d), IsMinOn H Set.univ p₀ := by
  obtain ⟨p₀, hp₀⟩ := (continuous_of_convexOn_univ hH_conv).exists_forall_le hH_coerc
  exact ⟨p₀, fun p _ ↦ hp₀ p⟩

/-- If `H` is continuous and coercive at infinity, its Fenchel conjugate is finite at `0`. -/
theorem fenchelConjugate_innerₗ_zero_ne_top {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : Continuous H)
    (hH_coerc : Tendsto H (cocompact (EuclideanSpace ℝ (Fin d))) atTop) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun p ↦ (H p : EReal)) 0 ≠ ⊤ := by
  obtain ⟨p₀, hp₀⟩ := hH_cont.exists_forall_le hH_coerc
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (-H p₀))
    (TauCeti.fenchelConjugate_le (innerₗ _) fun p ↦ ?_)
  simp only [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub, ← EReal.coe_neg,
    EReal.coe_le_coe_iff]
  exact neg_le_neg (hp₀ p)

/-- **Uniform linear lower bound on $H^*$** (valid for every dimension `d : ℕ`, including
`d = 0`): for every `R ≥ 0`, there exists `M : ℝ` such that `R * ‖q‖ - M ≤ H^* q` everywhere. -/
theorem exists_linear_le_fenchelConjugate_innerₗ {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : Continuous H) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ q : EuclideanSpace ℝ (Fin d),
      ((R * ‖q‖ - M : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun p ↦ (H p : EReal)) q := by
  obtain ⟨p₀, -, hp₀_max⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR⟩ hH_cont.continuousOn
  refine ⟨H p₀, fun q ↦ ?_⟩
  by_cases hq : q = 0
  · subst hq
    have h0 : H 0 ≤ H p₀ := hp₀_max (mem_closedBall_self hR)
    have hsub := TauCeti.sub_le_fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin d))) (fun p ↦ (H p : EReal)) 0 0
    simp only [innerₗ_apply_apply, inner_zero_left, ← EReal.coe_sub] at hsub
    exact (EReal.coe_le_coe_iff.mpr (by rw [norm_zero, mul_zero]; linarith)).trans hsub
  · set p : EuclideanSpace ℝ (Fin d) := (R / ‖q‖) • q
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hp_mem : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg hR hq_pos.le),
        div_mul_cancel₀ _ hq_pos.ne']
    have hHp : H p ≤ H p₀ := hp₀_max hp_mem
    have hin : inner ℝ p q = R * ‖q‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ hq_pos.ne']
    have hsub := TauCeti.sub_le_fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin d))) (fun p' ↦ (H p' : EReal)) p q
    rw [innerₗ_apply_apply, ← EReal.coe_sub, hin] at hsub
    exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans hsub

/-- Real-valued linear lower bound on $H^*$ over its effective domain `{q | H^* q ≠ ⊤}`. -/
theorem exists_linear_le_toReal_fenchelConjugate_innerₗ {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : Continuous H) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ q : EuclideanSpace ℝ (Fin d),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun p ↦ (H p : EReal)) q ≠ ⊤ →
        R * ‖q‖ - M ≤ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun p ↦ (H p : EReal)) q).toReal := by
  obtain ⟨M, hM⟩ := exists_linear_le_fenchelConjugate_innerₗ hH_cont hR
  refine ⟨M, fun q hq ↦ ?_⟩
  have hle := hM q
  rwa [← EReal.coe_toReal hq (fenchelConjugate_innerₗ_coe_ne_bot H q), EReal.coe_le_coe_iff] at hle

/-- Superlinear growth of $H^*$: for every `R : ℝ`, `((R * ‖q‖ : ℝ) : EReal) ≤ H^* q`
eventually along `cocompact (EuclideanSpace ℝ (Fin d))`. -/
theorem eventually_mul_norm_le_fenchelConjugate_innerₗ {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : Continuous H) (R : ℝ) :
    ∀ᶠ q : EuclideanSpace ℝ (Fin d) in cocompact (EuclideanSpace ℝ (Fin d)),
      ((R * ‖q‖ : ℝ) : EReal) ≤ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun p ↦ (H p : EReal)) q := by
  obtain ⟨M, hM⟩ := exists_linear_le_fenchelConjugate_innerₗ hH_cont
    (show (0 : ℝ) ≤ max R 0 + 1 by positivity)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (max M 0)] with q hq
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (hM q)
  nlinarith [le_max_left R 0, (le_max_left M 0).trans hq, norm_nonneg q]

/-- Coercivity of $H^*$ in `EReal`: `H^* q → ⊤` along `cocompact (EuclideanSpace ℝ (Fin d))`. -/
theorem tendsto_fenchelConjugate_innerₗ_cocompact_atTop {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : Continuous H) :
    Tendsto (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun p ↦ (H p : EReal)))
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]; intro r
  filter_upwards [eventually_mul_norm_le_fenchelConjugate_innerₗ hH_cont 1,
    tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with q hq hqr
  rw [one_mul] at hq; exact (EReal.coe_lt_coe_iff.mpr hqr).trans_le hq

/-- **Fenchel–Moreau biconjugation** on `EuclideanSpace ℝ (Fin d)` for convex finite Hamiltonians:
$H^{**} = H$. -/
theorem fenchelConjugate_innerₗ_fenchelConjugate_innerₗ_coe {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun p ↦ (H p : EReal))) =
      fun p ↦ (H p : EReal) :=
  TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_coe_of_convexOn hH_conv)
    (EReal.continuous_coe_iff.mpr (continuous_of_convexOn_univ hH_conv)).lowerSemicontinuous
    fun _ ↦ EReal.coe_ne_bot _

/-- Existence of a dual point `q₀` in the effective domain of $H^*$ realizing `(H^* q₀).toReal =
-H 0` via subdifferential nonemptiness at `0`. -/
theorem exists_fenchelConjugate_innerₗ_toReal_eq_neg_zero {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H) :
    ∃ q₀ : EuclideanSpace ℝ (Fin d),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun p ↦ (H p : EReal)) q₀ ≠ ⊤ ∧
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun p ↦ (H p : EReal)) q₀).toReal = -H 0 := by
  obtain ⟨q₀, hq₀⟩ := TauCeti.nonempty_subdifferential_of_mem_intrinsicInterior
    (f := fun p ↦ (H p : EReal)) (x := 0)
    (convex_epigraph_coe_of_convexOn hH_conv) (EReal.coe_ne_bot (H 0))
    (by simp [EReal.coe_ne_top])
  refine ⟨q₀, TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ _) hq₀, ?_⟩
  have heq := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ _) hq₀
  simp only [innerₗ_apply_apply, inner_zero_left, EReal.coe_zero, zero_sub, ← EReal.coe_neg] at heq
  rw [heq, EReal.toReal_coe]

end DualLagrangian

/-! ### Hopf–Lax semigroup operator `Dynamics.hopfLaxConvex` -/

section HopfLax

variable {d : ℕ}

/-- **Convex Hopf–Lax operator** for a Hamiltonian `H` and datum `g` on `EuclideanSpace ℝ (Fin d)`:
`hopfLaxConvex H g t x = inf_{H^* q < ∞} (g (x - t • q) + t * (H^* q).toReal)` for `0 < t`, and
`g x` for `t ≤ 0`. -/
def hopfLaxConvex (H g : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then
    sInf {r : ℝ | ∃ q : EuclideanSpace ℝ (Fin d),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun p ↦ (H p : EReal)) q ≠ ⊤ ∧
      r = g (x - t • q) + t * (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun p ↦ (H p : EReal)) q).toReal}
  else g x

lemma hopfLaxConvex_def (H g : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hopfLaxConvex H g t x =
      if 0 < t then
        sInf {r : ℝ | ∃ q : EuclideanSpace ℝ (Fin d),
          TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
              (fun p ↦ (H p : EReal)) q ≠ ⊤ ∧
            r = g (x - t • q) + t * (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
              (fun p ↦ (H p : EReal)) q).toReal}
      else g x := rfl

lemma hopfLaxConvex_of_pos (H g : EuclideanSpace ℝ (Fin d) → ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    hopfLaxConvex H g t x =
      sInf {r : ℝ | ∃ q : EuclideanSpace ℝ (Fin d),
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
            (fun p ↦ (H p : EReal)) q ≠ ⊤ ∧
          r = g (x - t • q) + t * (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
            (fun p ↦ (H p : EReal)) q).toReal} :=
  ite_eq_left ht

lemma hopfLaxConvex_of_nonpos (H g : EuclideanSpace ℝ (Fin d) → ℝ) {t : ℝ} (ht : t ≤ 0)
    (x : EuclideanSpace ℝ (Fin d)) : hopfLaxConvex H g t x = g x :=
  ite_eq_right (not_lt.mpr ht)

@[simp, grind =]
lemma hopfLaxConvex_zero (H g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hopfLaxConvex H g 0 x = g x :=
  hopfLaxConvex_of_nonpos H g le_rfl x

private lemma lip_step_le {g : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {t : ℝ} (ht : 0 ≤ t) (x q : EuclideanSpace ℝ (Fin d)) :
    |g (x - t • q) - g x| ≤ (K : ℝ) * t * ‖q‖ := by
  have hd := hg.dist_le_mul (x - t • q) x
  rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg ht] at hd
  linarith

private lemma bddBelow_hopfLaxSet {H g : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hH_cont : Continuous H) (hg : LipschitzWith K g) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow {r : ℝ | ∃ q : EuclideanSpace ℝ (Fin d),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun p ↦ (H p : EReal)) q ≠ ⊤ ∧
      r = g (x - t • q) + t * (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun p ↦ (H p : EReal)) q).toReal} := by
  obtain ⟨M, hM⟩ := exists_linear_le_toReal_fenchelConjugate_innerₗ hH_cont K.coe_nonneg
  refine ⟨g x - t * M, fun r ⟨q, hq, hr⟩ ↦ ?_⟩
  subst hr; linarith [(abs_le.mp (lip_step_le hg ht x q)).1, mul_le_mul_of_nonneg_left (hM q hq) ht]

/-- Upper bound on `hopfLaxConvex` by evaluating at any dual velocity `q` in the effective
domain of $H^*$. -/
theorem hopfLaxConvex_le_add {H g : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hH_cont : Continuous H) (hg : LipschitzWith K g) {t : ℝ} (ht : 0 ≤ t)
    (x q : EuclideanSpace ℝ (Fin d))
    (hq : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    hopfLaxConvex H g t x ≤ g (x - t • q) + t *
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun p ↦ (H p : EReal)) q).toReal := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · rw [hopfLaxConvex_of_pos H g hpos]
    exact csInf_le (bddBelow_hopfLaxSet hH_cont hg hpos.le x) ⟨q, hq, rfl⟩

private lemma exists_mem_closedBall_hopfLaxConvex_eq_uniform {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H) (K : ℝ≥0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ), LipschitzWith K g →
      ∀ (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}, 0 < t →
        ∃ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
              (fun p ↦ (H p : EReal)) q ≠ ⊤ ∧
            hopfLaxConvex H g t x = g (x - t • q) + t *
              (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
                (fun p ↦ (H p : EReal)) q).toReal := by
  have hH_cont := continuous_of_convexOn_univ hH_conv
  obtain ⟨q₀, hq₀_ne, hq₀_val⟩ := exists_fenchelConjugate_innerₗ_toReal_eq_neg_zero hH_conv
  obtain ⟨M, hM⟩ := exists_linear_le_toReal_fenchelConjugate_innerₗ hH_cont
    (show (0 : ℝ) ≤ (K : ℝ) + 1 by positivity)
  set R : ℝ := max ‖q₀‖ (M + (K : ℝ) * ‖q₀‖ - H 0)
  refine ⟨R, (norm_nonneg q₀).trans (le_max_left _ _), fun g hg x t ht ↦ ?_⟩
  let Hstar := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun p ↦ (H p : EReal))
  let φ : EuclideanSpace ℝ (Fin d) → EReal :=
    fun q ↦ (g (x - t • q) : EReal) + (t : EReal) * Hstar q
  have hφ_lsc : LowerSemicontinuous φ := by
    have hc1 : Continuous fun q : EuclideanSpace ℝ (Fin d) ↦ (g (x - t • q) : EReal) :=
      EReal.continuous_coe_iff.mpr (hg.continuous.comp (continuous_const.sub
        (continuous_id.const_smul t)))
    have hmul : Continuous fun y : EReal ↦ (t : EReal) * y :=
      continuous_iff_continuousAt.mpr fun y ↦
        (EReal.continuousAt_mul (p := ((t : EReal), y))
          (Or.inl (EReal.coe_ne_zero.mpr ht.ne')) (Or.inl (EReal.coe_ne_zero.mpr ht.ne'))
          (Or.inl (EReal.coe_ne_bot t)) (Or.inl (EReal.coe_ne_top t))).comp
          (continuousAt_const.prodMk continuousAt_id)
    have hlsc2 := hmul.comp_lowerSemicontinuous
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (fun p ↦ (H p : EReal)))
      fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr ht.le)
    exact hc1.lowerSemicontinuous.add' hlsc2 fun _ ↦ EReal.continuousAt_add
      (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  have hq₀_ball : q₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    mem_closedBall_zero_iff.mpr (le_max_left _ _)
  obtain ⟨q, hq_ball, hq_min⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨q₀, hq₀_ball⟩ (isCompact_closedBall 0 R) (hφ_lsc.lowerSemicontinuousOn _)
  have hmin_le := isMinOn_iff.mp hq_min
  have hφ_coe : ∀ q', Hstar q' ≠ ⊤ →
      φ q' = ((g (x - t • q') + t * (Hstar q').toReal : ℝ) : EReal) := fun q' hq' ↦ by
    dsimp only [φ]
    conv_lhs => rw [← EReal.coe_toReal hq' (fenchelConjugate_innerₗ_coe_ne_bot H q')]
    rw [← EReal.coe_mul, ← EReal.coe_add]
  have hq_le_q₀ : φ q ≤ φ q₀ := hmin_le q₀ hq₀_ball
  have hq_ne_top : Hstar q ≠ ⊤ := fun htop ↦ by
    have htop' : φ q = ⊤ := by simp only [φ, htop, EReal.coe_mul_top_of_pos ht, EReal.coe_add_top]
    rw [htop', hφ_coe q₀ hq₀_ne, top_le_iff] at hq_le_q₀; exact EReal.coe_ne_top _ hq_le_q₀
  refine ⟨q, hq_ball, hq_ne_top, ?_⟩
  rw [hopfLaxConvex_of_pos H g ht]
  refine le_antisymm (csInf_le (bddBelow_hopfLaxSet hH_cont hg ht.le x) ⟨q, hq_ne_top, rfl⟩)
    (le_csInf ⟨_, ⟨q, hq_ne_top, rfl⟩⟩ ?_)
  rintro r ⟨q', hq', rfl⟩
  by_cases hq'_ball : q' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  · have hle : φ q ≤ φ q' := hmin_le q' hq'_ball
    rwa [hφ_coe q hq_ne_top, hφ_coe q' hq', EReal.coe_le_coe_iff] at hle
  · rw [mem_closedBall, dist_zero_right, not_le] at hq'_ball
    have hq_le_real : g (x - t • q) + t * (Hstar q).toReal ≤
        g (x - t • q₀) + t * (Hstar q₀).toReal := by
      rwa [hφ_coe q hq_ne_top, hφ_coe q₀ hq₀_ne, EReal.coe_le_coe_iff] at hq_le_q₀
    have hq₀_val' : (Hstar q₀).toReal = -H 0 := hq₀_val
    nlinarith [(abs_le.mp (lip_step_le hg ht.le x q')).1,
      (abs_le.mp (lip_step_le hg ht.le x q₀)).2, mul_le_mul_of_nonneg_left (hM q' hq') ht.le,
      (le_max_right ‖q₀‖ (M + (K : ℝ) * ‖q₀‖ - H 0)).trans_lt hq'_ball]

/-- **Compact attainment for the convex Hopf–Lax infimum**: there exists a radius `R ≥ 0`
(independent of `x` and `t > 0`) such that the infimum defining `hopfLaxConvex H g t x` is
attained at some `q ∈ closedBall 0 R` in the effective domain of $H^*$. -/
theorem exists_mem_closedBall_hopfLaxConvex_eq {H g : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hH_conv : ConvexOn ℝ Set.univ H) (hg : LipschitzWith K g) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}, 0 < t →
      ∃ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
            (fun p ↦ (H p : EReal)) q ≠ ⊤ ∧
          hopfLaxConvex H g t x = g (x - t • q) + t *
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
              (fun p ↦ (H p : EReal)) q).toReal := by
  obtain ⟨R, hR, hunif⟩ := exists_mem_closedBall_hopfLaxConvex_eq_uniform hH_conv K
  exact ⟨R, hR, fun x t ht ↦ hunif g hg x ht⟩

/-- `Dynamics.hopfLaxConvex` preserves `ℤ^d`-lattice periodicity. -/
theorem IsLatticePeriodic.hopfLaxConvex (H : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsLatticePeriodic g) (t : ℝ) :
    IsLatticePeriodic (hopfLaxConvex H g t) := fun x k ↦ by
  by_cases ht : 0 < t
  · simp only [hopfLaxConvex_of_pos H g ht, intShift_def]
    congr 1; ext r; refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
    rw [show (x + intLatticeVec k) - t • q = intShift k (x - t • q) by rw [intShift_def]; abel,
      hg (x - t • q) k]
  · simp only [hopfLaxConvex_of_nonpos H g (not_lt.mp ht), hg x k]

/-- `Dynamics.hopfLaxConvex` preserves the global spatial Lipschitz constant `K` for all `t`. -/
theorem _root_.LipschitzWith.hopfLaxConvex {H g : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hH_conv : ConvexOn ℝ Set.univ H) (t : ℝ) :
    LipschitzWith K (Dynamics.hopfLaxConvex H g t) := by
  by_cases ht : 0 < t
  · have hH_cont := Dynamics.continuous_of_convexOn_univ hH_conv
    obtain ⟨R, _, hreach⟩ := Dynamics.exists_mem_closedBall_hopfLaxConvex_eq hH_conv hg
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hside : ∀ a b : EuclideanSpace ℝ (Fin d),
        Dynamics.hopfLaxConvex H g t a - Dynamics.hopfLaxConvex H g t b ≤
          (K : ℝ) * dist a b := fun a b ↦ by
      obtain ⟨q, _, hq, hqb⟩ := hreach b ht
      have hqa := Dynamics.hopfLaxConvex_le_add hH_cont hg ht.le a q hq
      have hd := hg.dist_le_mul (a - t • q) (b - t • q)
      rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm] at hd
      linarith [le_abs_self (g (a - t • q) - g (b - t • q))]
    have h1 := hside x y; have h2 := dist_comm y x ▸ hside y x
    rw [Real.dist_eq]; exact abs_le.mpr ⟨by linarith, h1⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa only [Dynamics.hopfLaxConvex_of_nonpos H g (not_lt.mp ht)] using hg.dist_le_mul x y

/-- `Dynamics.hopfLaxConvex` preserves second-difference periodic semiconcavity. -/
theorem IsPeriodicSemiConcaveDiff.hopfLaxConvex {C : ℝ} {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsPeriodicSemiConcaveDiff C g) (hg_cont : Continuous g)
    (hH_conv : ConvexOn ℝ Set.univ H) (t : ℝ) :
    IsPeriodicSemiConcaveDiff C (hopfLaxConvex H g t) := by
  refine ⟨hg.1.hopfLaxConvex H t, fun x y ↦ ?_⟩
  by_cases ht : 0 < t
  · have hH_cont := continuous_of_convexOn_univ hH_conv
    have hg_lip := lipschitzWith_of_isPeriodicSemiConcaveDiff hg_cont hg
    obtain ⟨R, _, hreach⟩ := exists_mem_closedBall_hopfLaxConvex_eq hH_conv hg_lip
    obtain ⟨q, _, hq, hqx⟩ := hreach x ht
    have hplus := hopfLaxConvex_le_add hH_cont hg_lip ht.le (x + y) q hq
    have hminus := hopfLaxConvex_le_add hH_cont hg_lip ht.le (x - y) q hq
    rw [show (x + y) - t • q = (x - t • q) + y by abel] at hplus
    rw [show (x - y) - t • q = (x - t • q) - y by abel] at hminus
    linarith [hg.2 (x - t • q) y]
  · simpa only [hopfLaxConvex_of_nonpos H g (not_lt.mp ht)] using hg.2 x y

/-- `Dynamics.hopfLaxConvex` preserves interpolation periodic semiconcavity. -/
theorem IsPeriodicSemiConcaveInterp.hopfLaxConvex {C : ℝ} {H g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsPeriodicSemiConcaveInterp C g) (hH_conv : ConvexOn ℝ Set.univ H) (t : ℝ) :
    IsPeriodicSemiConcaveInterp C (hopfLaxConvex H g t) := by
  refine ⟨hg.1.hopfLaxConvex H t, fun x₁ x₂ lam hlam ↦ ?_⟩
  by_cases ht : 0 < t
  · have hH_cont := continuous_of_convexOn_univ hH_conv
    have hg_lip := lipschitzWith_of_isPeriodicSemiConcaveInterp hg
    obtain ⟨R, _, hreach⟩ := exists_mem_closedBall_hopfLaxConvex_eq hH_conv hg_lip
    obtain ⟨q, _, hq, hqm⟩ := hreach (lam • x₁ + (1 - lam) • x₂) ht
    have h1 := hopfLaxConvex_le_add hH_cont hg_lip ht.le x₁ q hq
    have h2 := hopfLaxConvex_le_add hH_cont hg_lip ht.le x₂ q hq
    have hcomb : lam • (x₁ - t • q) + (1 - lam) • (x₂ - t • q) =
        (lam • x₁ + (1 - lam) • x₂) - t • q := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, add_sub_cancel, one_smul]
    have hinterp := hg.2 (x₁ - t • q) (x₂ - t • q) lam hlam
    rw [hcomb, show ‖(x₁ - t • q) - (x₂ - t • q)‖ = ‖x₁ - x₂‖ by rw [sub_sub_sub_cancel_right]]
      at hinterp
    nlinarith [hlam.1.le, sub_nonneg.mpr hlam.2.le]
  · simpa only [hopfLaxConvex_of_nonpos H g (not_lt.mp ht)] using hg.2 x₁ x₂ lam hlam

/-- **Semigroup dynamic programming law** for `Dynamics.hopfLaxConvex` when `0 ≤ t, 0 ≤ s`. -/
theorem hopfLaxConvex_add {H g : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hH_conv : ConvexOn ℝ Set.univ H) (hg : LipschitzWith K g)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin d)) :
    hopfLaxConvex H g (t + s) x = hopfLaxConvex H (hopfLaxConvex H g s) t x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp only [add_zero]; congr 1; funext y; exact (hopfLaxConvex_zero H g y).symm
  have hH_cont := continuous_of_convexOn_univ hH_conv
  have hts_pos : 0 < t + s := add_pos ht_pos hs_pos
  have hus_lip : LipschitzWith K (hopfLaxConvex H g s) := hg.hopfLaxConvex hH_conv s
  obtain ⟨q₀, hq₀, _⟩ := exists_fenchelConjugate_innerₗ_toReal_eq_neg_zero hH_conv
  let Hstar := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun p ↦ (H p : EReal))
  apply le_antisymm
  · rw [hopfLaxConvex_of_pos H (hopfLaxConvex H g s) ht_pos]
    refine le_csInf ⟨_, ⟨q₀, hq₀, rfl⟩⟩ fun r₂ ⟨q₁, hq₁, hr₂⟩ ↦ ?_
    subst hr₂; rw [← sub_le_iff_le_add, hopfLaxConvex_of_pos H g hs_pos]
    refine le_csInf ⟨_, ⟨q₀, hq₀, rfl⟩⟩ fun r₁ ⟨q₂, hq₂, hr₁⟩ ↦ ?_
    subst hr₁
    set a : ℝ := t / (t + s); set b : ℝ := s / (t + s)
    have ha : 0 ≤ a := div_nonneg ht_pos.le hts_pos.le
    have hb : 0 ≤ b := div_nonneg hs_pos.le hts_pos.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp [hts_pos.ne']
    set q : EuclideanSpace ℝ (Fin d) := a • q₁ + b • q₂
    have hepi := TauCeti.convex_epigraph_fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin d))) (fun p ↦ (H p : EReal))
    have hcomb := @hepi (q₁, (Hstar q₁).toReal) (EReal.le_coe_toReal hq₁)
      (q₂, (Hstar q₂).toReal) (EReal.le_coe_toReal hq₂) a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hcomb
    have hq_ne : Hstar q ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
    have hq_toReal : (Hstar q).toReal ≤ a * (Hstar q₁).toReal + b * (Hstar q₂).toReal := by
      change Hstar q ≤ _ at hcomb
      rwa [← EReal.coe_toReal hq_ne (fenchelConjugate_innerₗ_coe_ne_bot H q),
        EReal.coe_le_coe_iff] at hcomb
    have hmul : (t + s) * (Hstar q).toReal ≤ t * (Hstar q₁).toReal + s * (Hstar q₂).toReal := by
      have := mul_le_mul_of_nonneg_left hq_toReal hts_pos.le
      simp only [a, b, mul_add] at this
      rwa [← mul_assoc, mul_div_cancel₀ _ hts_pos.ne',
        ← mul_assoc, mul_div_cancel₀ _ hts_pos.ne'] at this
    have hx_eq : x - (t + s) • q = (x - t • q₁) - s • q₂ := by
      have hts_q : (t + s) • q = t • q₁ + s • q₂ := by
        simp only [q, smul_add, smul_smul, a, b]
        rw [mul_div_cancel₀ _ hts_pos.ne', mul_div_cancel₀ _ hts_pos.ne']
      rw [hts_q, sub_add_eq_sub_sub]
    have hle := hopfLaxConvex_le_add hH_cont hg hts_pos.le x q hq_ne
    rw [hx_eq] at hle; linarith
  · rw [hopfLaxConvex_of_pos H g hts_pos]
    refine le_csInf ⟨_, ⟨q₀, hq₀, rfl⟩⟩ fun r ⟨q, hq, hr⟩ ↦ ?_
    subst hr
    have h1 := hopfLaxConvex_le_add hH_cont hus_lip ht_pos.le x q hq
    have h2 := hopfLaxConvex_le_add hH_cont hg hs_pos.le (x - t • q) q hq
    rw [sub_sub, ← add_smul] at h2; linarith

private lemma abs_hopfLaxConvex_sub_self_le {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H) (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ), LipschitzWith K g →
      ∀ {h : ℝ}, 0 ≤ h → ∀ x : EuclideanSpace ℝ (Fin d),
        |hopfLaxConvex H g h x - g x| ≤ C * h := by
  have hH_cont := continuous_of_convexOn_univ hH_conv
  obtain ⟨q₀, hq₀_ne, hq₀_val⟩ := exists_fenchelConjugate_innerₗ_toReal_eq_neg_zero hH_conv
  obtain ⟨M, hM⟩ := exists_linear_le_toReal_fenchelConjugate_innerₗ hH_cont K.coe_nonneg
  set C : ℝ := max 0 (max ((K : ℝ) * ‖q₀‖ - H 0) M)
  refine ⟨C, le_max_left _ _, fun g hg h hh x ↦ ?_⟩
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp
  have hup : hopfLaxConvex H g h x - g x ≤ C * h := by
    have h1 := hopfLaxConvex_le_add hH_cont hg hh x q₀ hq₀_ne
    rw [hq₀_val] at h1
    nlinarith [(abs_le.mp (lip_step_le hg hh x q₀)).2,
      (le_max_left ((K : ℝ) * ‖q₀‖ - H 0) M).trans (le_max_right 0 _)]
  have hlow : g x - C * h ≤ hopfLaxConvex H g h x := by
    rw [hopfLaxConvex_of_pos H g hh_pos]
    refine le_csInf ⟨_, ⟨q₀, hq₀_ne, rfl⟩⟩ fun r ⟨q, hq, hr⟩ ↦ ?_
    subst hr
    nlinarith [(abs_le.mp (lip_step_le hg hh x q)).1, mul_le_mul_of_nonneg_left (hM q hq) hh,
      (le_max_right ((K : ℝ) * ‖q₀‖ - H 0) M).trans (le_max_right 0 _)]
  exact abs_le.mpr ⟨by linarith, hup⟩

/-- **Uniform temporal Lipschitz bound** for `Dynamics.hopfLaxConvex` on `[0, ∞) × ℝ^d`. -/
theorem abs_hopfLaxConvex_sub_time_le {H g : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hH_conv : ConvexOn ℝ Set.univ H) (hg : LipschitzWith K g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x : EuclideanSpace ℝ (Fin d),
      |hopfLaxConvex H g t x - hopfLaxConvex H g s x| ≤ C * |t - s| := by
  obtain ⟨C, hC, hstep⟩ := abs_hopfLaxConvex_sub_self_le hH_conv K
  refine ⟨C, hC, fun t ht s hs x ↦ ?_⟩
  rcases le_total s t with hst | hts
  · have heq := sub_add_cancel t s ▸ hopfLaxConvex_add hH_conv hg (sub_nonneg.mpr hst) hs x
    rw [heq, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hstep (hopfLaxConvex H g s) (hg.hopfLaxConvex hH_conv s) (sub_nonneg.mpr hst) x
  · have heq := sub_add_cancel s t ▸ hopfLaxConvex_add hH_conv hg (sub_nonneg.mpr hts) ht x
    rw [abs_sub_comm (hopfLaxConvex H g t x), heq, abs_sub_comm t s,
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hstep (hopfLaxConvex H g t) (hg.hopfLaxConvex hH_conv t) (sub_nonneg.mpr hts) x

/-- Joint space-time continuity of `Dynamics.hopfLaxConvex` on `Set.Ici 0 ×ˢ Set.univ`. -/
theorem continuousOn_hopfLaxConvex {H g : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hH_conv : ConvexOn ℝ Set.univ H) (hg : LipschitzWith K g) :
    ContinuousOn (Function.uncurry (hopfLaxConvex H g)) (Set.Ici 0 ×ˢ Set.univ) := by
  obtain ⟨C, hC, htime⟩ := abs_hopfLaxConvex_sub_time_le hH_conv hg
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (C + K))
    fun p hp q hq ↦ ?_).continuousOn
  rw [Real.coe_toNNReal _ (by positivity), Function.uncurry_apply_pair,
    Function.uncurry_apply_pair, Real.dist_eq]
  have hd_t : |p.1 - q.1| ≤ dist p q := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hd_x : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  have ht := (htime hp.1 hq.1 p.2).trans (mul_le_mul_of_nonneg_left hd_t hC)
  have hx := ((Real.dist_eq _ _).symm ▸ (hg.hopfLaxConvex hH_conv q.1).dist_le_mul p.2 q.2).trans
    (mul_le_mul_of_nonneg_left hd_x K.coe_nonneg)
  linarith [abs_sub_le (hopfLaxConvex H g p.1 p.2) (hopfLaxConvex H g q.1 p.2)
    (hopfLaxConvex H g q.1 q.2)]

private lemma fderiv_prod_apply_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) (a : ℝ) (v : E) :
    fderiv ℝ (Function.uncurry φ) (t₀, x₀) (a, v) =
      a * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, v⟫_ℝ := by
  set Φ := Function.uncurry φ
  have hdiff : DifferentiableAt ℝ Φ (t₀, x₀) := hφ.differentiableAt one_ne_zero
  have hd : deriv (fun t ↦ φ t x₀) t₀ = fderiv ℝ Φ (t₀, x₀) (1, 0) := by
    have hline : HasDerivAt (fun t : ℝ ↦ (t, x₀)) (1, 0) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t₀ hline).deriv
  have hg : ⟪gradient (φ t₀) x₀, v⟫_ℝ = fderiv ℝ Φ (t₀, x₀) (0, v) := by
    have hinr : HasFDerivAt (fun x : E ↦ (t₀, x)) (ContinuousLinearMap.inr ℝ ℝ E) x₀ :=
      (hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    change fderiv ℝ (Φ ∘ Prod.mk t₀) x₀ v = _
    rw [(hdiff.hasFDerivAt.comp x₀ hinr).fderiv]; rfl
  rw [show ((a, v) : ℝ × E) = a • ((1 : ℝ), (0 : E)) + ((0 : ℝ), v) by ext <;> simp,
    map_add, map_smul, smul_eq_mul, hd, hg]

/-- `Dynamics.hopfLaxConvex H g` is an evolutionary Hamilton–Jacobi viscosity solution on
`Set.Ioi 0 ×ˢ Set.univ` whenever `H` is convex and `g` is Lipschitz. -/
theorem isEvolutiveHJSolutionOn_hopfLaxConvex_Ioi {H g : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hH_conv : ConvexOn ℝ Set.univ H) (hg : LipschitzWith K g) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioi 0) Set.univ
      (hopfLaxConvex H g) := by
  have hH_cont := continuous_of_convexOn_univ hH_conv
  let u := hopfLaxConvex H g
  rw [TauCeti.PDE.isEvolutiveHJSolutionOn_iff, TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff,
    TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff]
  refine ⟨fun t₀ x₀ φ hφ ht ↦ ?_, fun t₀ x₀ φ hφ ht ↦ ?_⟩
  · rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht; rcases ht with ⟨ht₀, _, heq, hle⟩
    rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)] at hle
    have hbi := congrFun (fenchelConjugate_innerₗ_fenchelConjugate_innerₗ_coe hH_conv)
      (gradient (φ t₀) x₀)
    have h_ereal : (H (gradient (φ t₀) x₀) : EReal) ≤
        ((-deriv (fun t ↦ φ t x₀) t₀ : ℝ) : EReal) := by
      rw [← hbi]; refine TauCeti.fenchelConjugate_le (innerₗ _) fun q ↦ ?_
      by_cases hq : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun p ↦ (H p : EReal)) q = ⊤
      · rw [hq, EReal.sub_top]; exact bot_le
      rw [← EReal.coe_toReal hq (fenchelConjugate_innerₗ_coe_ne_bot H q),
        innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      set γ : ℝ → ℝ × EuclideanSpace ℝ (Fin d) := fun h ↦ (t₀ - h, x₀ - h • q)
      have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (t₀, x₀)) := by
        have hc : Continuous γ := (continuous_const.sub continuous_id).prodMk
          (continuous_const.sub (continuous_id.smul continuous_const))
        simpa [γ] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), (φ t₀ x₀ - φ (t₀ - h) (x₀ - h • q)) / h ≤
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
            (fun p ↦ (H p : EReal)) q).toReal := by
        filter_upwards [self_mem_nhdsWithin, hγ_tend.eventually hle,
          Ioo_mem_nhdsGT ht₀] with h hh hφu hhIoo
        have hsemi : u t₀ x₀ = hopfLaxConvex H (u (t₀ - h)) h x₀ := by
          have h1 := hopfLaxConvex_add hH_conv hg hh.le (sub_nonneg.mpr hhIoo.2.le) x₀
          rwa [add_sub_cancel] at h1
        have hact := hopfLaxConvex_le_add hH_cont (hg.hopfLaxConvex hH_conv (t₀ - h)) hh.le x₀ q hq
        rw [← hsemi] at hact
        have heq_u : u t₀ x₀ = φ t₀ x₀ := heq
        have hφ_le : u (t₀ - h) (x₀ - h • q) ≤ φ (t₀ - h) (x₀ - h • q) := hφu
        exact (div_le_iff₀ hh).mpr (by linarith only [hact, heq_u, hφ_le])
      have hslope : Tendsto (fun h : ℝ ↦ (φ t₀ x₀ - φ (t₀ - h) (x₀ - h • q)) / h)
          (𝓝[>] (0 : ℝ)) (𝓝 (deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, q⟫_ℝ)) := by
        have hγ_d : HasDerivAt γ ((-1 : ℝ), -q) 0 := ((hasDerivAt_id 0).const_sub t₀).prodMk
          ((((hasDerivAt_id (0 : ℝ)).smul_const q).const_sub x₀).congr_deriv (by rw [one_smul]))
        have hΦ0 : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (t₀, x₀))
            (γ 0) := by simpa [γ] using (hφ.differentiableAt one_ne_zero).hasFDerivAt
        have hcomp := (hΦ0.comp_hasDerivAt (0 : ℝ) hγ_d).const_sub (φ t₀ x₀)
        rw [show -fderiv ℝ (Function.uncurry φ) (t₀, x₀) (-1, -q) =
            deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, q⟫_ℝ by
          rw [show ((-1 : ℝ), -q) = -((1 : ℝ), q) from by ext <;> simp, map_neg, neg_neg,
            fderiv_prod_apply_line hφ 1 q, one_mul]] at hcomp
        exact ((hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
          (nhdsGT_le_nhdsNE 0)).congr' (Eventually.of_forall fun h ↦ by
            simp only [γ, zero_add, zero_smul, sub_zero, Function.comp_def,
              Function.uncurry_apply_pair, sub_self, smul_eq_mul, inv_mul_eq_div])
      have hlim := le_of_tendsto hslope hev
      rw [real_inner_comm] at hlim; linarith only [hlim]
    rw [EReal.coe_le_coe_iff] at h_ereal; linarith only [h_ereal]
  · rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at ht; rcases ht with ⟨ht₀, _, heq, hge⟩
    rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)] at hge
    obtain ⟨R, hR, hunif⟩ := exists_mem_closedBall_hopfLaxConvex_eq_uniform hH_conv K
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' : 0 < ε / (R + 1) := div_pos hε (by positivity)
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
      (hge.and ((hasFDerivAt_iff_isLittleO.mp
        (hφ.differentiableAt one_ne_zero).hasFDerivAt).bound hε'))
    set h : ℝ := min (t₀ / 2) (r₁ / (2 * (R + 1)))
    have hh_pos : 0 < h := lt_min (half_pos ht₀) (div_pos hr₁ (by positivity))
    have hh_lt : h < t₀ := (min_le_left _ _).trans_lt (half_lt_self ht₀)
    obtain ⟨q, hq_ball, hq_ne, hq_eq⟩ := hunif (u (t₀ - h)) (hg.hopfLaxConvex hH_conv (t₀ - h))
      x₀ hh_pos
    have hq_norm : ‖q‖ ≤ R := mem_closedBall_zero_iff.mp hq_ball
    have hpt_norm : ‖(-(h : ℝ), -(h • q))‖ ≤ h * (R + 1) := by
      rw [Prod.norm_def, Real.norm_eq_abs, abs_neg, abs_of_pos hh_pos, norm_neg, norm_smul,
        Real.norm_of_nonneg hh_pos.le]
      exact max_le (le_mul_of_one_le_right hh_pos.le (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) hh_pos.le)
    have hpt_ball : dist (t₀ - h, x₀ - h • q) (t₀, x₀) < r₁ := by
      rw [dist_eq_norm, show (t₀ - h, x₀ - h • q) - (t₀, x₀) = (-h, -(h • q)) from by
        ext <;> simp [sub_eq_add_neg]]
      calc ‖(-h, -(h • q))‖ ≤ h * (R + 1) := hpt_norm
        _ ≤ (r₁ / (2 * (R + 1))) * (R + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = r₁ / 2 := by field_simp
        _ < r₁ := half_lt_self hr₁
    obtain ⟨hφu, hlin_err⟩ := hball₁ hpt_ball
    have hsemi : u t₀ x₀ = hopfLaxConvex H (u (t₀ - h)) h x₀ := by
      have h1 := hopfLaxConvex_add hH_conv hg hh_pos.le (sub_nonneg.mpr hh_lt.le) x₀
      rwa [add_sub_cancel] at h1
    rw [← hsemi] at hq_eq
    have hfy : ⟪gradient (φ t₀) x₀, q⟫_ℝ - H (gradient (φ t₀) x₀) ≤
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun p ↦ (H p : EReal)) q).toReal := by
      have h1 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ _)
        (f := fun p ↦ (H p : EReal)) (EReal.coe_ne_top (H (gradient (φ t₀) x₀))) hq_ne
      simp only [innerₗ_apply_apply, EReal.toReal_coe] at h1; linarith
    have hlin : fderiv ℝ (Function.uncurry φ) (t₀, x₀) (-h, -(h • q)) =
        -(h * deriv (fun t ↦ φ t x₀) t₀ + h * ⟪gradient (φ t₀) x₀, q⟫_ℝ) := by
      rw [show ((-h : ℝ), -(h • q)) = -(h, h • q) from by ext <;> simp, map_neg,
        fderiv_prod_apply_line hφ h (h • q), real_inner_smul_right]
    rw [Real.norm_eq_abs, show (t₀ - h, x₀ - h • q) - (t₀, x₀) = (-h, -(h • q)) from by
      ext <;> simp [sub_eq_add_neg], hlin] at hlin_err
    have h1 := (abs_le.mp hlin_err).1
    have h2 : (ε / (R + 1)) * ‖(-h, -(h • q))‖ ≤ ε * h :=
      (mul_le_mul_of_nonneg_left hpt_norm hε'.le).trans_eq (by field_simp)
    have hcomb : -(ε * h) ≤ h * deriv (fun t ↦ φ t x₀) t₀ + h * H (gradient (φ t₀) x₀) := by
      have hφ_sub : φ (t₀ - h) (x₀ - h • q) ≤ u (t₀ - h) (x₀ - h • q) := hφu
      have h_fy_mul := mul_le_mul_of_nonneg_left hfy hh_pos.le
      dsimp only [Function.uncurry_apply_pair] at h1; linarith
    linarith [le_of_mul_le_mul_left (a := h) (by linarith :
      h * (-ε) ≤ h * (deriv (fun t ↦ φ t x₀) t₀ + H (gradient (φ t₀) x₀))) hh_pos]

/-- `Dynamics.hopfLaxConvex H g` is an evolutionary Hamilton–Jacobi viscosity solution on
`Set.Ioo 0 T ×ˢ Set.univ` for convex `H` and Lipschitz `g`. -/
theorem isEvolutiveHJSolutionOn_hopfLaxConvex {H g : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hH_conv : ConvexOn ℝ Set.univ H) (hg : LipschitzWith K g) (T : ℝ) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ
      (hopfLaxConvex H g) :=
  (isEvolutiveHJSolutionOn_hopfLaxConvex_Ioi hH_conv hg).mono
    (isOpen_Ioo.prod isOpen_univ) (fun _ h ↦ h.1) Subset.rfl

end HopfLax

/-! ### Periodic Crandall–Lions comparison principle and uniqueness -/

section Comparison

variable {d : ℕ}

private lemma exists_bound_on_Icc_of_isLatticePeriodic
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_per : ∀ t ∈ Set.Icc 0 T, IsLatticePeriodic (u t)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), |u t x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (Real.sqrt d))).exists_bound_of_continuousOn
      (hu_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  refine ⟨max M 0, le_max_right M 0, fun t ht x ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_intShift_mem_fundamentalCube x
  have hbd := hM (t, intShift k x) ⟨ht, mem_closedBall_zero_iff.mpr
    (norm_le_sqrt_of_mem_fundamentalCube hk)⟩
  rw [Function.uncurry_apply_pair, hu_per t ht x k, Real.norm_eq_abs] at hbd
  exact hbd.trans (le_max_left M 0)

private lemma uniformContinuous_Icc_of_isLatticePeriodic
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_per : ∀ t ∈ Set.Icc 0 T, IsLatticePeriodic (u t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃t₁ : ℝ⦄, t₁ ∈ Set.Icc 0 T → ∀ ⦃t₂ : ℝ⦄, t₂ ∈ Set.Icc 0 T →
      ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), |t₁ - t₂| < δ → ‖x₁ - x₂‖ < δ →
        |u t₁ x₁ - u t₂ x₂| < ε := by
  have huc := (isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (Real.sqrt d + 1))).uniformContinuousOn_of_continuous
      (hu_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨δ', hδ', hmod⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min 1 δ', lt_min zero_lt_one hδ', fun t₁ ht₁ t₂ ht₂ x₁ x₂ hdt hdx ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_intShift_mem_fundamentalCube x₁
  have hn₂ : ‖intShift k x₂‖ ≤ Real.sqrt d + 1 := by
    have htri : ‖intShift k x₂‖ ≤ ‖intShift k x₁‖ + ‖intShift k x₂ - intShift k x₁‖ := by
      simpa using norm_add_le (intShift k x₁) (intShift k x₂ - intShift k x₁)
    rw [norm_intShift_sub_intShift, norm_sub_rev] at htri
    linarith [norm_le_sqrt_of_mem_fundamentalCube hk, hdx.trans_le (min_le_left (1 : ℝ) δ')]
  have hdist : dist (t₁, intShift k x₁) (t₂, intShift k x₂) < δ' := by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, norm_intShift_sub_intShift]
    exact max_lt (hdt.trans_le (min_le_right 1 δ')) (hdx.trans_le (min_le_right 1 δ'))
  have hres := hmod (t₁, intShift k x₁) ⟨ht₁, mem_closedBall_zero_iff.mpr
    ((norm_le_sqrt_of_mem_fundamentalCube hk).trans (by linarith))⟩
    (t₂, intShift k x₂) ⟨ht₂, mem_closedBall_zero_iff.mpr hn₂⟩ hdist
  simpa only [Function.uncurry_apply_pair, Real.dist_eq, hu_per t₁ ht₁ x₁ k,
    hu_per t₂ ht₂ x₂ k] using hres

private def doubledTestFn (c a b e σ T s₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c + a * (‖x - y₀‖ ^ 2 + (t - s₀) ^ 2) + b * (σ / (T - t)) + e * ‖x‖ ^ 2

private lemma doubledTestFn_calculus {c a b e σ T s₀ t_hat : ℝ}
    {y₀ x_hat : EuclideanSpace ℝ (Fin d)} (ht_lt : t_hat < T) :
    ContDiffAt ℝ 1 (Function.uncurry (doubledTestFn c a b e σ T s₀ y₀)) (t_hat, x_hat) ∧
      deriv (fun t ↦ doubledTestFn c a b e σ T s₀ y₀ t x_hat) t_hat =
        2 * a * (t_hat - s₀) + b * (σ / (T - t_hat) ^ 2) ∧
      gradient (doubledTestFn c a b e σ T s₀ y₀ t_hat) x_hat =
        (2 * a) • (x_hat - y₀) + (2 * e) • x_hat := by
  have hT_ne : T - t_hat ≠ 0 := sub_ne_zero.mpr ht_lt.ne'
  refine ⟨?_, ?_, ?_⟩
  · have hcd1 : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        c + a * (‖q.2 - y₀‖ ^ 2 + (q.1 - s₀) ^ 2)) (t_hat, x_hat) :=
      (contDiff_const.add (contDiff_const.mul (((contDiff_norm_sq ℝ).comp
        (contDiff_snd.sub contDiff_const)).add
        ((contDiff_fst.sub contDiff_const).pow 2)))).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        b * (σ / (T - q.1))) (t_hat, x_hat) :=
      contDiffAt_const.mul ((contDiffAt_const.div (contDiffAt_const.sub contDiff_fst.contDiffAt)
        hT_ne).of_le le_top)
    exact (hcd1.add hcd2).add
      ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)).contDiffAt.of_le le_top)
  · have h1 : HasDerivAt (fun t ↦ c + a * (‖x_hat - y₀‖ ^ 2 + (t - s₀) ^ 2))
        (2 * a * (t_hat - s₀)) t_hat :=
      ((((hasDerivAt_id t_hat).sub_const s₀).pow 2).const_add (‖x_hat - y₀‖ ^ 2)
        |>.const_mul a |>.const_add c).congr_deriv (by dsimp only [id_eq]; ring)
    have h2 : HasDerivAt (fun t ↦ b * (σ / (T - t))) (b * (σ / (T - t_hat) ^ 2)) t_hat :=
      (((hasDerivAt_const t_hat σ).div ((hasDerivAt_id t_hat).const_sub T)
        hT_ne).congr_deriv (by dsimp only [id_eq]; ring)).const_mul b
    exact ((h1.add h2).add_const (e * ‖x_hat‖ ^ 2)).deriv
  · have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦
        c + a * (‖x - y₀‖ ^ 2 + (t_hat - s₀) ^ 2) + b * (σ / (T - t_hat)))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ((2 * a) • (x_hat - y₀)))
        x_hat := by
      have hf := ((((TauCeti.hasGradientAt_norm_sq_sub y₀ x_hat).hasFDerivAt.add_const
        ((t_hat - s₀) ^ 2)).const_mul a).const_add c).add_const (b * (σ / (T - t_hat)))
      refine hf.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_left, smul_eq_mul]; ring
    have hg : HasGradientAt (fun x : EuclideanSpace ℝ (Fin d) ↦ e * ‖x‖ ^ 2)
        ((2 * e) • x_hat) x_hat := by
      simpa only [show (2 * e) / 2 = e by ring, add_zero] using
        TauCeti.hasGradientAt_mul_norm_sq_add (2 * e) 0 x_hat
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (by rw [map_add]; exact h1.add hg.hasFDerivAt)).gradient

private lemma norm_two_smul_lt_min_of_sq_le {η M δH : ℝ} (hη_pos : 0 < η) (hM_nn : 0 ≤ M)
    (hδH_pos : 0 < δH) (hη_small1 : η ≤ 1 / (16 * (M + 1)))
    (hη_small2 : η ≤ δH ^ 2 / (16 * (M + 1))) {z : EuclideanSpace ℝ (Fin d)}
    (hz : η * ‖z‖ ^ 2 ≤ M) : ‖(2 * η) • z‖ < min 1 (δH / 2) := by
  have hsq_le : (2 * η * ‖z‖) ^ 2 ≤ 4 * M * η :=
    calc (2 * η * ‖z‖) ^ 2 = (4 * η) * (η * ‖z‖ ^ 2) := by ring
      _ ≤ (4 * η) * M := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = 4 * M * η := by ring
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine lt_min (abs_lt_of_sq_lt_sq' ?_ zero_le_one).2 (abs_lt_of_sq_lt_sq' ?_ (by positivity)).2
  · calc (2 * η * ‖z‖) ^ 2 ≤ 4 * M * (1 / (16 * (M + 1))) :=
          hsq_le.trans (mul_le_mul_of_nonneg_left hη_small1 (by positivity))
      _ = 4 * M / (16 * (M + 1)) := by ring
      _ < 1 ^ 2 := by rw [one_pow, div_lt_one (by positivity)]; linarith
  · calc (2 * η * ‖z‖) ^ 2 ≤ 4 * M * (δH ^ 2 / (16 * (M + 1))) :=
          hsq_le.trans (mul_le_mul_of_nonneg_left hη_small2 (by positivity))
      _ = (4 * M / (4 * (M + 1))) * (δH / 2) ^ 2 := by field_simp; ring
      _ < 1 * (δH / 2) ^ 2 := mul_lt_mul_of_pos_right
          ((div_lt_one (by positivity)).mpr (by linarith)) (sq_pos_of_pos (half_pos hδH_pos))
      _ = (δH / 2) ^ 2 := one_mul _

private lemma contradiction_of_interior_doubled_max
    {H₀ V : EuclideanSpace ℝ (Fin d) → ℝ} {T T' R_sp ε σ η t_hat s_hat : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {x_hat y_hat : EuclideanSpace ℝ (Fin d)}
    (hε_pos : 0 < ε) (hσ_pos : 0 < σ) (hη_pos : 0 < η)
    (ht_pos : 0 < t_hat) (ht_lt_T' : t_hat < T') (hs_pos : 0 < s_hat) (hs_lt_T' : s_hat < T')
    (hT'_lt_T : T' < T) (hx_lt_R : ‖x_hat‖ < R_sp) (hy_lt_R : ‖y_hat‖ < R_sp)
    {M δH : ℝ} (hM_nn : 0 ≤ M) (hδH_pos : 0 < δH)
    (hmod_H : ∀ p₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (2 * M / ε) + 1),
      ∀ p₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (2 * M / ε) + 1),
        dist p₁ p₂ < δH → dist (H₀ p₁) (H₀ p₂) < σ / (2 * T ^ 2))
    (hV_diff : |V x_hat - V y_hat| < σ / (2 * T ^ 2))
    (hxy_sq : ‖x_hat - y_hat‖ ^ 2 ≤ 2 * M * ε)
    (hη_x : η * ‖x_hat‖ ^ 2 ≤ M) (hη_y : η * ‖y_hat‖ ^ 2 ≤ M)
    (hη_small1 : η ≤ 1 / (16 * (M + 1))) (hη_small2 : η ≤ δH ^ 2 / (16 * (M + 1)))
    (hu_sub : TauCeti.PDE.IsEvolutiveHJSubsolutionOn (fun x p ↦ H₀ p - V x)
      (Set.Ioo 0 T) Set.univ u)
    (hv_sup : TauCeti.PDE.IsEvolutiveHJSupersolutionOn (fun x p ↦ H₀ p - V x)
      (Set.Ioo 0 T) Set.univ v)
    (hmax_u : ∀ t ∈ Set.Ioo 0 T', ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R_sp,
      u t x - (1 / (2 * ε)) * (‖x - y_hat‖ ^ 2 + (t - s_hat) ^ 2) - σ / (T - t) - η * ‖x‖ ^ 2 ≤
        u t_hat x_hat - (1 / (2 * ε)) * (‖x_hat - y_hat‖ ^ 2 + (t_hat - s_hat) ^ 2) -
          σ / (T - t_hat) - η * ‖x_hat‖ ^ 2)
    (hmax_v : ∀ s ∈ Set.Ioo 0 T', ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R_sp,
      v s_hat y_hat + (1 / (2 * ε)) * (‖x_hat - y_hat‖ ^ 2 + (t_hat - s_hat) ^ 2) +
        σ / (T - s_hat) + η * ‖y_hat‖ ^ 2 ≤
        v s y + (1 / (2 * ε)) * (‖x_hat - y‖ ^ 2 + (t_hat - s) ^ 2) +
          σ / (T - s) + η * ‖y‖ ^ 2) : False := by
  let c_φ := u t_hat x_hat - (1 / (2 * ε)) * (‖x_hat - y_hat‖ ^ 2 + (t_hat - s_hat) ^ 2) -
    σ / (T - t_hat) - η * ‖x_hat‖ ^ 2
  obtain ⟨hφ_cd, hφ_dt, hφ_grad⟩ := doubledTestFn_calculus (c := c_φ) (a := 1 / (2 * ε)) (b := 1)
    (e := η) (σ := σ) (T := T) (s₀ := s_hat) (y₀ := y_hat) (x_hat := x_hat)
    (ht_lt_T'.trans hT'_lt_T)
  have hφ_touch : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioo 0 T) Set.univ u
      (doubledTestFn c_φ (1 / (2 * ε)) 1 η σ T s_hat y_hat) t_hat x_hat := by
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    refine ⟨⟨ht_pos, ht_lt_T'.trans hT'_lt_T⟩, trivial,
      by simp only [doubledTestFn, c_φ]; ring, ?_⟩
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioo.prod isOpen_ball).mem_nhds
      ⟨⟨ht_pos, ht_lt_T'⟩, mem_ball_zero_iff.mpr hx_lt_R⟩)] with q hq
    have hq_le := hmax_u q.1 hq.1 q.2 hq.2
    simp only [doubledTestFn, c_φ]; linarith only [hq_le]
  let c_ψ := v s_hat y_hat + (1 / (2 * ε)) * (‖x_hat - y_hat‖ ^ 2 + (t_hat - s_hat) ^ 2) +
    σ / (T - s_hat) + η * ‖y_hat‖ ^ 2
  obtain ⟨hψ_cd, hψ_ds, hψ_grad⟩ := doubledTestFn_calculus (c := c_ψ) (a := -(1 / (2 * ε)))
    (b := -1) (e := -η) (σ := σ) (T := T) (s₀ := t_hat) (y₀ := x_hat) (x_hat := y_hat)
    (hs_lt_T'.trans hT'_lt_T)
  have hψ_touch : TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioo 0 T) Set.univ v
      (doubledTestFn c_ψ (-(1 / (2 * ε))) (-1) (-η) σ T t_hat x_hat) s_hat y_hat := by
    rw [TauCeti.PDE.touchesEvoFromBelowOn_iff]
    refine ⟨⟨hs_pos, hs_lt_T'.trans hT'_lt_T⟩, trivial,
      by simp only [doubledTestFn, c_ψ]; rw [norm_sub_rev y_hat x_hat]; ring, ?_⟩
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioo.prod isOpen_ball).mem_nhds
      ⟨⟨hs_pos, hs_lt_T'⟩, mem_ball_zero_iff.mpr hy_lt_R⟩)] with q hq
    have hq_le := hmax_v q.1 hq.1 q.2 hq.2
    simp only [doubledTestFn, c_ψ, norm_sub_rev q.2 x_hat]; linarith only [hq_le]
  have hsub_ineq := (TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff.mp hu_sub) t_hat x_hat _
    hφ_cd hφ_touch
  have hsup_ineq := (TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff.mp hv_sup) s_hat y_hat _
    hψ_cd hψ_touch
  rw [hφ_dt, hφ_grad] at hsub_ineq; rw [hψ_ds, hψ_grad] at hsup_ineq
  have hσ_lb : 2 * (σ / T ^ 2) ≤ σ / (T - t_hat) ^ 2 + σ / (T - s_hat) ^ 2 := by
    have ht_lt := ht_lt_T'.trans hT'_lt_T; have hs_lt := hs_lt_T'.trans hT'_lt_T
    have h1 := div_le_div_of_nonneg_left hσ_pos.le (sq_pos_of_pos (sub_pos.mpr ht_lt))
      (pow_le_pow_left₀ (sub_nonneg.mpr ht_lt.le) (sub_le_self T ht_pos.le) 2)
    have h2 := div_le_div_of_nonneg_left hσ_pos.le (sq_pos_of_pos (sub_pos.mpr hs_lt))
      (pow_le_pow_left₀ (sub_nonneg.mpr hs_lt.le) (sub_le_self T hs_pos.le) 2)
    linarith only [h1, h2]
  let p_mid : EuclideanSpace ℝ (Fin d) := (1 / ε) • (x_hat - y_hat)
  let p_u : EuclideanSpace ℝ (Fin d) := p_mid + (2 * η) • x_hat
  let p_v : EuclideanSpace ℝ (Fin d) := p_mid - (2 * η) • y_hat
  have hp_mid_bd : ‖p_mid‖ ≤ Real.sqrt (2 * M / ε) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div,
      show ε⁻¹ * ‖x_hat - y_hat‖ = Real.sqrt (‖x_hat - y_hat‖ ^ 2 / ε ^ 2) by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε_pos.le]
        ring]
    refine Real.sqrt_le_sqrt ((div_le_div_iff₀ (sq_pos_of_pos hε_pos) hε_pos).mpr ?_)
    calc ‖x_hat - y_hat‖ ^ 2 * ε ≤ (2 * M * ε) * ε := mul_le_mul_of_nonneg_right hxy_sq hε_pos.le
      _ = 2 * M * ε ^ 2 := by ring
  have h2ηx := norm_two_smul_lt_min_of_sq_le hη_pos hM_nn hδH_pos hη_small1 hη_small2 hη_x
  have h2ηy := norm_two_smul_lt_min_of_sq_le hη_pos hM_nn hδH_pos hη_small1 hη_small2 hη_y
  have hp_u_mem : p_u ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (2 * M / ε) + 1) :=
    mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans
      (add_le_add hp_mid_bd (h2ηx.le.trans (min_le_left _ _))))
  have hp_v_mem : p_v ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (2 * M / ε) + 1) :=
    mem_closedBall_zero_iff.mpr ((norm_sub_le _ _).trans
      (add_le_add hp_mid_bd (h2ηy.le.trans (min_le_left _ _))))
  have hp_uv_dist : dist p_v p_u < δH := by
    rw [dist_eq_norm, show p_v - p_u = -((2 * η) • x_hat + (2 * η) • y_hat) by
      dsimp only [p_u, p_v]; abel, norm_neg]
    exact (norm_add_le _ _).trans_lt ((add_lt_add (h2ηx.trans_le (min_le_right _ _))
      (h2ηy.trans_le (min_le_right _ _))).trans_eq (add_halves δH))
  have hH_diff : |H₀ p_v - H₀ p_u| < σ / (2 * T ^ 2) := by
    simpa only [Real.dist_eq] using hmod_H p_v hp_v_mem p_u hp_u_mem hp_uv_dist
  have hφ_g : (2 * (1 / (2 * ε))) • (x_hat - y_hat) + (2 * η) • x_hat = p_u := by
    dsimp only [p_u, p_mid]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
  have hψ_g : (2 * -(1 / (2 * ε))) • (y_hat - x_hat) + (2 * -η) • y_hat = p_v := by
    dsimp only [p_v, p_mid]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
  rw [hφ_g, show 2 * (1 / (2 * ε)) * (t_hat - s_hat) = (t_hat - s_hat) / ε by field_simp,
    one_mul] at hsub_ineq
  rw [hψ_g, show 2 * -(1 / (2 * ε)) * (s_hat - t_hat) = (t_hat - s_hat) / ε by field_simp; ring,
    neg_one_mul] at hsup_ineq
  have hsub_ineq' : (t_hat - s_hat) / ε + σ / (T - t_hat) ^ 2 + (H₀ p_u - V x_hat) ≤ 0 := hsub_ineq
  have hsup_ineq' : 0 ≤ (t_hat - s_hat) / ε + -(σ / (T - s_hat) ^ 2) + (H₀ p_v - V y_hat) :=
    hsup_ineq
  have h_pos_div : 0 < σ / T ^ 2 := div_pos hσ_pos (sq_pos_of_pos
    (lt_of_lt_of_le ht_pos (ht_lt_T'.trans hT'_lt_T).le))
  have h_half : σ / (2 * T ^ 2) + σ / (2 * T ^ 2) = σ / T ^ 2 := by ring
  linarith only [hsub_ineq', hsup_ineq', hσ_lb, (abs_lt.mp hH_diff).2, (abs_lt.mp hV_diff).2,
    h_pos_div, h_half]

private lemma exists_doubled_maximizer {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {T T' R_sp ε σ η t₁ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (ht₁_pos : 0 < t₁) (ht₁_lt_T' : t₁ < T') (hT'_lt_T : T' < T) (hx₀_le : ‖x₀‖ ≤ R_sp) :
    ∃ (t_hat s_hat : ℝ) (x_hat y_hat : EuclideanSpace ℝ (Fin d)),
      t_hat ∈ Set.Icc 0 T' ∧ s_hat ∈ Set.Icc 0 T' ∧ ‖x_hat‖ ≤ R_sp ∧ ‖y_hat‖ ≤ R_sp ∧
      u t₁ x₀ - v t₁ x₀ - 2 * (σ / (T - t₁)) - η * (2 * ‖x₀‖ ^ 2) ≤
        u t_hat x_hat - v s_hat y_hat -
          (1 / (2 * ε)) * (‖x_hat - y_hat‖ ^ 2 + (t_hat - s_hat) ^ 2) -
          σ / (T - t_hat) - σ / (T - s_hat) - η * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2) ∧
      (∀ t ∈ Set.Icc 0 T', ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R_sp →
        ∀ s ∈ Set.Icc 0 T', ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ R_sp →
          u t x - v s y - (1 / (2 * ε)) * (‖x - y‖ ^ 2 + (t - s) ^ 2) -
            σ / (T - t) - σ / (T - s) - η * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤
          u t_hat x_hat - v s_hat y_hat -
            (1 / (2 * ε)) * (‖x_hat - y_hat‖ ^ 2 + (t_hat - s_hat) ^ 2) -
            σ / (T - t_hat) - σ / (T - s_hat) - η * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2)) := by
  let Φ : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ := fun p ↦
    u p.1.1 p.1.2 - v p.2.1 p.2.2 -
      (1 / (2 * ε)) * (‖p.1.2 - p.2.2‖ ^ 2 + (p.1.1 - p.2.1) ^ 2) -
      σ / (T - p.1.1) - σ / (T - p.2.1) - η * (‖p.1.2‖ ^ 2 + ‖p.2.2‖ ^ 2)
  let Kdom : Set ((ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d))) :=
    (Set.Icc 0 T' ×ˢ closedBall 0 R_sp) ×ˢ (Set.Icc 0 T' ×ˢ closedBall 0 R_sp)
  have hp₁_mem : ((t₁, x₀), (t₁, x₀)) ∈ Kdom :=
    ⟨⟨⟨ht₁_pos.le, ht₁_lt_T'.le⟩, mem_closedBall_zero_iff.mpr hx₀_le⟩,
     ⟨⟨ht₁_pos.le, ht₁_lt_T'.le⟩, mem_closedBall_zero_iff.mpr hx₀_le⟩⟩
  have hΦ_cont : ContinuousOn Φ Kdom := by
    have hsub₁ : MapsTo Prod.fst Kdom (Set.Icc 0 T ×ˢ Set.univ) :=
      fun p hp ↦ ⟨⟨hp.1.1.1, hp.1.1.2.trans hT'_lt_T.le⟩, trivial⟩
    have hsub₂ : MapsTo Prod.snd Kdom (Set.Icc 0 T ×ˢ Set.univ) :=
      fun p hp ↦ ⟨⟨hp.2.1.1, hp.2.1.2.trans hT'_lt_T.le⟩, trivial⟩
    have hdiv₁ : ContinuousOn (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) ↦ σ / (T - p.1.1)) Kdom :=
      continuousOn_const.div
        (continuousOn_const.sub (continuous_fst.comp continuous_fst).continuousOn)
        fun p hp ↦ sub_ne_zero.mpr (hp.1.1.2.trans_lt hT'_lt_T).ne'
    have hdiv₂ : ContinuousOn (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin d)) ↦ σ / (T - p.2.1)) Kdom :=
      continuousOn_const.div
        (continuousOn_const.sub (continuous_fst.comp continuous_snd).continuousOn)
        fun p hp ↦ sub_ne_zero.mpr (hp.2.1.2.trans_lt hT'_lt_T).ne'
    exact (((((hu_cont.comp continuousOn_fst hsub₁).sub
      (hv_cont.comp continuousOn_snd hsub₂)).sub (by fun_prop)).sub hdiv₁).sub hdiv₂).sub
      (by fun_prop)
  obtain ⟨⟨⟨t_hat, x_hat⟩, ⟨s_hat, y_hat⟩⟩, hhat_mem, hhat_max⟩ :=
    ((isCompact_Icc.prod (isCompact_closedBall 0 R_sp)).prod
      (isCompact_Icc.prod (isCompact_closedBall 0 R_sp))).exists_isMaxOn ⟨_, hp₁_mem⟩ hΦ_cont
  have hmax_le := isMaxOn_iff.mp hhat_max
  refine ⟨t_hat, s_hat, x_hat, y_hat, hhat_mem.1.1, hhat_mem.2.1,
    mem_closedBall_zero_iff.mp hhat_mem.1.2, mem_closedBall_zero_iff.mp hhat_mem.2.2, ?_,
    fun t ht x hx s hs y hy ↦ hmax_le ((t, x), (s, y))
      ⟨⟨ht, mem_closedBall_zero_iff.mpr hx⟩, ⟨hs, mem_closedBall_zero_iff.mpr hy⟩⟩⟩
  have h1 : Φ ((t₁, x₀), (t₁, x₀)) ≤ Φ ((t_hat, x_hat), (s_hat, y_hat)) :=
    hmax_le ((t₁, x₀), (t₁, x₀)) hp₁_mem
  dsimp only [Φ] at h1
  rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_self, zero_pow two_ne_zero, add_zero,
    mul_zero, sub_zero, ← two_mul] at h1
  linarith only [h1]

private lemma exists_Ioo_gap_of_Icc {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u 0 x ≤ v 0 x)
    (hnot : ¬ ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), u t x ≤ v t x) :
    ∃ (t₁ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)), 0 < t₁ ∧ t₁ < T ∧ 0 < u t₁ x₀ - v t₁ x₀ := by
  push Not at hnot; rcases hnot with ⟨t₀, ht₀, x₀, hgt⟩
  by_cases ht₀_lt : t₀ < T
  · exact ⟨t₀, x₀, lt_of_le_of_ne ht₀.1 fun h0 ↦ (hinit x₀).not_gt (h0 ▸ hgt), ht₀_lt,
      sub_pos.mpr hgt⟩
  · have hgt_T : 0 < u T x₀ - v T x₀ := le_antisymm ht₀.2 (not_lt.mp ht₀_lt) ▸ sub_pos.mpr hgt
    have hc_line : ContinuousOn (fun t : ℝ ↦ u t x₀ - v t x₀) (Set.Icc 0 T) :=
      (hu_cont.sub hv_cont).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, trivial⟩
    have hev : ∀ᶠ t in 𝓝[Set.Icc 0 T] T, 0 < u t x₀ - v t x₀ :=
      (hc_line.continuousWithinAt ⟨hT.le, le_rfl⟩).tendsto.eventually (Ioi_mem_nhds hgt_T)
    obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    set t₁ : ℝ := max (T / 2) (T - r / 2)
    have ht₁_mem : t₁ ∈ Set.Icc 0 T :=
      ⟨le_max_of_le_left (by positivity), max_le (by linarith) (by linarith)⟩
    have ht₁_dist : dist t₁ T < r := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht₁_mem.2), neg_sub]
      linarith [le_max_right (T / 2) (T - r / 2)]
    exact ⟨t₁, x₀, lt_of_lt_of_le (half_pos hT) (le_max_left _ _),
      max_lt (half_lt_self hT) (by linarith), hr_ball ht₁_dist ht₁_mem⟩

/-- **Periodic Crandall–Lions comparison principle** for evolutionary Hamilton–Jacobi equations
with separable periodic Hamiltonian `H₀ p - V x` on `[0, T] × ℝ^d`. -/
theorem le_of_isEvolutiveHJSubsolutionOn_of_isEvolutiveHJSupersolutionOn_periodic
    {H₀ V : EuclideanSpace ℝ (Fin d) → ℝ} (hH₀ : Continuous H₀) (hV_cont : Continuous V)
    (hV_per : IsLatticePeriodic V) {T : ℝ} (hT : 0 < T)
    {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_per : ∀ t ∈ Set.Icc 0 T, IsLatticePeriodic (u t))
    (hv_per : ∀ t ∈ Set.Icc 0 T, IsLatticePeriodic (v t))
    (hu_sub : TauCeti.PDE.IsEvolutiveHJSubsolutionOn (fun x p ↦ H₀ p - V x)
      (Set.Ioo 0 T) Set.univ u)
    (hv_sup : TauCeti.PDE.IsEvolutiveHJSupersolutionOn (fun x p ↦ H₀ p - V x)
      (Set.Ioo 0 T) Set.univ v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u 0 x ≤ v 0 x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), u t x ≤ v t x := by
  by_contra hnot
  obtain ⟨t₁, x₀, ht₁_pos, ht₁_lt, ht₁_gt⟩ := exists_Ioo_gap_of_Icc hT hu_cont hv_cont hinit hnot
  obtain ⟨θ₀, hθ₀_pos, hθ₀_eq⟩ : ∃ θ₀ > 0, u t₁ x₀ - v t₁ x₀ = θ₀ := ⟨_, ht₁_gt, rfl⟩
  obtain ⟨σ, hσ_pos, hσ_eq⟩ : ∃ σ > 0, σ / (T - t₁) = θ₀ / 8 :=
    ⟨θ₀ * (T - t₁) / 8, by positivity, by field_simp [(sub_pos.mpr ht₁_lt).ne']⟩
  obtain ⟨Mu, hMu_nn, hMu⟩ := exists_bound_on_Icc_of_isLatticePeriodic hu_cont hu_per
  obtain ⟨Mv, hMv_nn, hMv⟩ := exists_bound_on_Icc_of_isLatticePeriodic hv_cont hv_per
  obtain ⟨M, hM_nn, hM_eq⟩ : ∃ M ≥ 0, Mu + Mv = M := ⟨Mu + Mv, add_nonneg hMu_nn hMv_nn, rfl⟩
  obtain ⟨δu, hδu_pos, huc_u⟩ :=
    uniformContinuous_Icc_of_isLatticePeriodic hu_cont hu_per (show 0 < θ₀ / 4 by positivity)
  obtain ⟨δv, hδv_pos, huc_v⟩ :=
    uniformContinuous_Icc_of_isLatticePeriodic hv_cont hv_per (show 0 < θ₀ / 4 by positivity)
  obtain ⟨δV, hδV_pos, hmod_V⟩ := Metric.uniformContinuous_iff.mp
    (hV_per.uniformContinuous_of_continuous hV_cont) (σ / (2 * T ^ 2)) (by positivity)
  obtain ⟨δmin, hδmin_pos, hδ_u, hδ_v, hδ_V⟩ :
      ∃ δmin > 0, δmin ≤ δu ∧ δmin ≤ δv ∧ δmin ≤ δV :=
    ⟨min (min δu δv) δV, lt_min (lt_min hδu_pos hδv_pos) hδV_pos,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨ε, hε_pos, hε_bd⟩ : ∃ ε > 0, Real.sqrt (2 * M * ε) < δmin := by
    refine ⟨δmin ^ 2 / (2 * (M + 1) + 2), by positivity, (Real.sqrt_lt' hδmin_pos).mpr ?_⟩
    calc 2 * M * (δmin ^ 2 / (2 * (M + 1) + 2))
        = (2 * M / (2 * (M + 1) + 2)) * δmin ^ 2 := by ring
      _ < 1 * δmin ^ 2 := mul_lt_mul_of_pos_right
          ((div_lt_one (by positivity)).mpr (by linarith only [hM_nn])) (sq_pos_of_pos hδmin_pos)
      _ = δmin ^ 2 := one_mul _
  obtain ⟨δH, hδH_pos, hmod_H⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      (Real.sqrt (2 * M / ε) + 1)).uniformContinuousOn_of_continuous hH₀.continuousOn)
    (σ / (2 * T ^ 2)) (by positivity)
  obtain ⟨η, hη_pos, hη_x₀, hη_s1, hη_s2⟩ :
      ∃ η > 0, η * (2 * ‖x₀‖ ^ 2) ≤ θ₀ / 4 ∧
        η ≤ 1 / (16 * (M + 1)) ∧ η ≤ δH ^ 2 / (16 * (M + 1)) := by
    refine ⟨min (θ₀ / (8 * (‖x₀‖ ^ 2 + 1))) (min (1 / (16 * (M + 1))) (δH ^ 2 / (16 * (M + 1)))),
      lt_min (by positivity) (lt_min (by positivity) (by positivity)), ?_,
      (min_le_left _ _).trans' (min_le_right _ _), (min_le_right _ _).trans' (min_le_right _ _)⟩
    calc min (θ₀ / (8 * (‖x₀‖ ^ 2 + 1))) (min (1 / (16 * (M + 1))) (δH ^ 2 / (16 * (M + 1)))) *
          (2 * ‖x₀‖ ^ 2) ≤ (θ₀ / (8 * (‖x₀‖ ^ 2 + 1))) * (2 * (‖x₀‖ ^ 2 + 1)) :=
          mul_le_mul (min_le_left _ _) (by linarith only) (by positivity) (by positivity)
      _ = θ₀ / 4 := by field_simp; ring
  obtain ⟨T', ht₁_lt_T', hT'_lt_T, hbig_T'⟩ :
      ∃ T' : ℝ, t₁ < T' ∧ T' < T ∧ M + 1 < σ / (T - T') := by
    let δ_T : ℝ := min ((T - t₁) / 2) (σ / (2 * (M + 1)))
    have hδT_pos : 0 < δ_T := lt_min (by linarith only [ht₁_lt]) (by positivity)
    refine ⟨T - δ_T, by linarith [min_le_left ((T - t₁) / 2) (σ / (2 * (M + 1)))],
      by linarith only [hδT_pos], ?_⟩
    rw [sub_sub_cancel]
    have h1 := div_le_div_of_nonneg_left hσ_pos.le hδT_pos (min_le_right ((T - t₁) / 2) _)
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hσ_pos.ne'] at h1; linarith only [h1, hM_nn]
  obtain ⟨R_sp, hx₀_Rsp, hnorm_Rsp⟩ :
      ∃ R_sp : ℝ, ‖x₀‖ ≤ R_sp ∧ ∀ z : EuclideanSpace ℝ (Fin d), η * ‖z‖ ^ 2 ≤ M → ‖z‖ < R_sp := by
    refine ⟨max (‖x₀‖ + 1) (Real.sqrt ((M + 1) / η) + 1),
      (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _), fun z hz ↦ ?_⟩
    have hsq : ‖z‖ ^ 2 ≤ M / η := (le_div_iff₀ hη_pos).mpr (by rw [mul_comm]; exact hz)
    exact (Real.le_sqrt_of_sq_le (hsq.trans (div_le_div_of_nonneg_right (by linarith only)
      hη_pos.le))).trans_lt (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
  obtain ⟨t_hat, s_hat, x_hat, y_hat, ht_mem, hs_mem, _, _, hΦ_ge0, hhat_max⟩ :=
    exists_doubled_maximizer (ε := ε) (σ := σ) (η := η) hu_cont hv_cont ht₁_pos ht₁_lt_T'
      hT'_lt_T hx₀_Rsp
  have hΦ_ge : θ₀ / 2 ≤ u t_hat x_hat - v s_hat y_hat -
      (1 / (2 * ε)) * (‖x_hat - y_hat‖ ^ 2 + (t_hat - s_hat) ^ 2) -
      σ / (T - t_hat) - σ / (T - s_hat) - η * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2) := by
    linarith only [hΦ_ge0, hθ₀_eq, hσ_eq, hη_x₀]
  have ht_icc : t_hat ∈ Set.Icc 0 T := ⟨ht_mem.1, ht_mem.2.trans hT'_lt_T.le⟩
  have hs_icc : s_hat ∈ Set.Icc 0 T := ⟨hs_mem.1, hs_mem.2.trans hT'_lt_T.le⟩
  have huv_bd : u t_hat x_hat - v s_hat y_hat ≤ M := by
    linarith only [(abs_le.mp (hMu t_hat ht_icc x_hat)).2,
      (abs_le.mp (hMv s_hat hs_icc y_hat)).1, hM_eq]
  have hσt_nn : 0 ≤ σ / (T - t_hat) := div_nonneg hσ_pos.le (sub_nonneg.mpr ht_icc.2)
  have hσs_nn : 0 ≤ σ / (T - s_hat) := div_nonneg hσ_pos.le (sub_nonneg.mpr hs_icc.2)
  have hquad_nn : 0 ≤ (1 / (2 * ε)) * (‖x_hat - y_hat‖ ^ 2 + (t_hat - s_hat) ^ 2) := by positivity
  have hηx_nn : 0 ≤ η * ‖x_hat‖ ^ 2 := mul_nonneg hη_pos.le (sq_nonneg _)
  have hηy_nn : 0 ≤ η * ‖y_hat‖ ^ 2 := mul_nonneg hη_pos.le (sq_nonneg _)
  have hdistrib_hat : η * (‖x_hat‖ ^ 2 + ‖y_hat‖ ^ 2) = η * ‖x_hat‖ ^ 2 + η * ‖y_hat‖ ^ 2 :=
    mul_add _ _ _
  have hpen_le : (1 / (2 * ε)) * (‖x_hat - y_hat‖ ^ 2 + (t_hat - s_hat) ^ 2) +
      σ / (T - t_hat) + σ / (T - s_hat) + (η * ‖x_hat‖ ^ 2 + η * ‖y_hat‖ ^ 2) ≤ M := by
    linarith only [hΦ_ge, hθ₀_pos, huv_bd, hdistrib_hat]
  have hxy_ts_sq : ‖x_hat - y_hat‖ ^ 2 + (t_hat - s_hat) ^ 2 ≤ 2 * M * ε := by
    have h1 : (1 / (2 * ε)) * (‖x_hat - y_hat‖ ^ 2 + (t_hat - s_hat) ^ 2) ≤ M := by
      linarith only [hpen_le, hσt_nn, hσs_nn, hηx_nn, hηy_nn]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ε)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h2; linarith only [h2]
  have hxy_sq : ‖x_hat - y_hat‖ ^ 2 ≤ 2 * M * ε := by
    linarith only [hxy_ts_sq, sq_nonneg (t_hat - s_hat)]
  have hts_sq : (t_hat - s_hat) ^ 2 ≤ 2 * M * ε := by
    linarith only [hxy_ts_sq, sq_nonneg ‖x_hat - y_hat‖]
  have hxy_norm : ‖x_hat - y_hat‖ < δmin := (Real.le_sqrt_of_sq_le hxy_sq).trans_lt hε_bd
  have hts_abs : |t_hat - s_hat| < δmin := by
    rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hts_sq).trans_lt hε_bd
  have ht_lt_T' : t_hat < T' := lt_of_le_of_ne ht_mem.2 fun h ↦ by
    rw [← h] at hbig_T'; linarith only [hpen_le, hbig_T', hquad_nn, hσs_nn, hηx_nn, hηy_nn]
  have hs_lt_T' : s_hat < T' := lt_of_le_of_ne hs_mem.2 fun h ↦ by
    rw [← h] at hbig_T'; linarith only [hpen_le, hbig_T', hquad_nn, hσt_nn, hηx_nn, hηy_nn]
  have hη_x : η * ‖x_hat‖ ^ 2 ≤ M := by linarith only [hpen_le, hquad_nn, hσt_nn, hσs_nn, hηy_nn]
  have hη_y : η * ‖y_hat‖ ^ 2 ≤ M := by linarith only [hpen_le, hquad_nn, hσt_nn, hσs_nn, hηx_nn]
  have huv_ge : θ₀ / 2 ≤ u t_hat x_hat - v s_hat y_hat := by
    linarith only [hΦ_ge, hquad_nn, hσt_nn, hσs_nn, hηx_nn, hηy_nn, hdistrib_hat]
  have ht_pos : 0 < t_hat := by
    by_contra hnot; have heq : t_hat = 0 := le_antisymm (not_lt.mp hnot) ht_mem.1
    have hv_diff := huc_v ⟨le_rfl, hT.le⟩ hs_icc x_hat y_hat
      (by simpa [heq] using hts_abs.trans_le hδ_v) (hxy_norm.trans_le hδ_v)
    rw [heq] at huv_ge; linarith only [huv_ge, hinit x_hat, (abs_lt.mp hv_diff).2, hθ₀_pos]
  have hs_pos : 0 < s_hat := by
    by_contra hnot; have heq : s_hat = 0 := le_antisymm (not_lt.mp hnot) hs_mem.1
    have hu_diff := huc_u ht_icc ⟨le_rfl, hT.le⟩ x_hat y_hat
      (by simpa [heq] using hts_abs.trans_le hδ_u) (hxy_norm.trans_le hδ_u)
    rw [heq] at huv_ge; linarith only [huv_ge, hinit y_hat, (abs_lt.mp hu_diff).2, hθ₀_pos]
  have hV_diff : |V x_hat - V y_hat| < σ / (2 * T ^ 2) := by
    simpa only [Real.dist_eq] using hmod_V (by rw [dist_eq_norm]; exact hxy_norm.trans_le hδ_V)
  exact contradiction_of_interior_doubled_max hε_pos hσ_pos hη_pos ht_pos ht_lt_T' hs_pos
    hs_lt_T' hT'_lt_T (hnorm_Rsp x_hat hη_x) (hnorm_Rsp y_hat hη_y) hM_nn hδH_pos hmod_H hV_diff
    hxy_sq hη_x hη_y hη_s1 hη_s2 hu_sub hv_sup
    (fun t ht x hx ↦ by
      have h := hhat_max t (Ioo_subset_Icc_self ht) x (mem_ball_zero_iff.mp hx).le
        s_hat hs_mem y_hat (hnorm_Rsp y_hat hη_y).le
      linarith only [h, mul_add η (‖x‖ ^ 2) (‖y_hat‖ ^ 2), hdistrib_hat])
    (fun s hs y hy ↦ by
      have h := hhat_max t_hat ht_mem x_hat (hnorm_Rsp x_hat hη_x).le
        s (Ioo_subset_Icc_self hs) y (mem_ball_zero_iff.mp hy).le
      linarith only [h, mul_add η (‖x_hat‖ ^ 2) (‖y‖ ^ 2), hdistrib_hat])

/-- **Uniqueness of periodic evolutionary Hamilton–Jacobi viscosity solutions**: any two
continuous periodic viscosity solutions of `∂ₜ u + H₀(∇u) - V(x) = 0` on `(0, T) × ℝ^d` with
the same initial datum agree on `[0, T] × ℝ^d`. -/
theorem eq_of_isEvolutiveHJSolutionOn_periodic
    {H₀ V : EuclideanSpace ℝ (Fin d) → ℝ} (hH₀ : Continuous H₀) (hV_cont : Continuous V)
    (hV_per : IsLatticePeriodic V) {T : ℝ} (hT : 0 < T)
    {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_per : ∀ t ∈ Set.Icc 0 T, IsLatticePeriodic (u t))
    (hv_per : ∀ t ∈ Set.Icc 0 T, IsLatticePeriodic (v t))
    (hu_sol : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun x p ↦ H₀ p - V x)
      (Set.Ioo 0 T) Set.univ u)
    (hv_sol : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun x p ↦ H₀ p - V x)
      (Set.Ioo 0 T) Set.univ v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u 0 x = v 0 x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), u t x = v t x := fun t ht x ↦ by
  rw [TauCeti.PDE.isEvolutiveHJSolutionOn_iff] at hu_sol hv_sol
  exact le_antisymm
    (le_of_isEvolutiveHJSubsolutionOn_of_isEvolutiveHJSupersolutionOn_periodic hH₀ hV_cont hV_per hT
      hu_cont hv_cont hu_per hv_per hu_sol.1 hv_sol.2 (fun y ↦ (hinit y).le) t ht x)
    (le_of_isEvolutiveHJSubsolutionOn_of_isEvolutiveHJSupersolutionOn_periodic hH₀ hV_cont hV_per hT
      hv_cont hu_cont hv_per hu_per hv_sol.1 hu_sol.2 (fun y ↦ (hinit y).ge) t ht x)

/-- **Hopf–Lax identification theorem**: for convex `H` and Lipschitz periodic `g`, any continuous
periodic viscosity solution of `∂ₜ u + H(∇u) = 0` on `(0, T) × ℝ^d` with initial datum `g`
coincides with `hopfLaxConvex H g` on `[0, T] × ℝ^d`. -/
theorem eq_hopfLaxConvex_of_isEvolutiveHJSolutionOn
    {H g : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hH_conv : ConvexOn ℝ Set.univ H) (hg_per : IsLatticePeriodic g) (hg_lip : LipschitzWith K g)
    {T : ℝ} (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_per : ∀ t ∈ Set.Icc 0 T, IsLatticePeriodic (u t))
    (hu_sol : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioo 0 T) Set.univ u)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u 0 x = g x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), u t x = hopfLaxConvex H g t x := by
  have hl_cont : ContinuousOn (Function.uncurry (hopfLaxConvex H g)) (Set.Icc 0 T ×ˢ Set.univ) :=
    (continuousOn_hopfLaxConvex hH_conv hg_lip).mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl)
  exact eq_of_isEvolutiveHJSolutionOn_periodic (continuous_of_convexOn_univ hH_conv)
    continuous_const (isLatticePeriodic_const 0) hT hu_cont hl_cont hu_per
    (fun t _ ↦ hg_per.hopfLaxConvex H t)
    (hu_sol.congr (fun _ _ _ ↦ by ring) (fun _ _ _ _ ↦ rfl))
    ((isEvolutiveHJSolutionOn_hopfLaxConvex hH_conv hg_lip T).congr
      (fun _ _ _ ↦ by ring) (fun _ _ _ _ ↦ rfl))
    (fun x ↦ (hinit x).trans (hopfLaxConvex_zero H g x).symm)

end Comparison

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma convexOn_half_norm_sq {d : ℕ} :
    ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have h1 := norm_add_sq_real (a • p) (b • q); have h2 := norm_sub_sq_real p q
  simp only [norm_smul, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    mul_pow] at h1
  have hsub : b = 1 - a := eq_sub_of_add_eq' hab; subst hsub; simp only [smul_eq_mul]
  nlinarith [mul_nonneg ha hb, sq_nonneg ‖p - q‖]

/-- **Positive witness**: for the quadratic Hamiltonian `p ↦ (1 / 2) * ‖p‖ ^ 2` and initial datum
`Dynamics.periodicCosWitness`, `hopfLaxConvex` is nontrivial, preserves lattice periodicity,
spatial Lipschitz regularity, and `IsPeriodicSemiConcaveInterp (1 / 2)`, and solves the
evolutionary Hamilton–Jacobi equation in the viscosity sense on `(0, 1) × ℝ^1`. -/
theorem hopfLaxConvex_quadratic_periodicCosWitness :
    let H : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
    let u := hopfLaxConvex H periodicCosWitness
    (∀ t : ℝ, IsLatticePeriodic (u t)) ∧
      (∀ t : ℝ, LipschitzWith (Real.toNNReal (1 / 2)) (u t)) ∧
      (∀ t : ℝ, IsPeriodicSemiConcaveInterp (1 / 2) (u t)) ∧
      TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioo 0 1) Set.univ u ∧ u ≠ 0 := by
  intro H u
  have hg_lip : LipschitzWith (Real.toNNReal (1 / 2)) periodicCosWitness := by
    simpa using
      lipschitzWith_of_isPeriodicSemiConcaveInterp isPeriodicSemiConcaveInterp_periodicCosWitness
  refine ⟨fun t ↦ isLatticePeriodic_periodicCosWitness.hopfLaxConvex H t,
    fun t ↦ hg_lip.hopfLaxConvex convexOn_half_norm_sq t,
    fun t ↦ isPeriodicSemiConcaveInterp_periodicCosWitness.hopfLaxConvex convexOn_half_norm_sq t,
    isEvolutiveHJSolutionOn_hopfLaxConvex convexOn_half_norm_sq hg_lip 1, fun h0 ↦ ?_⟩
  have h00 := congrFun (congrFun h0 0) 0
  simp only [u, hopfLaxConvex_zero, periodicCosWitness_apply, Pi.zero_apply] at h00
  norm_num [Real.pi_ne_zero] at h00

/-- **Negative coercivity sharpness witness**: the linear Hamiltonian `p ↦ p 0` on
`EuclideanSpace ℝ (Fin 1)` is continuous and convex on `Set.univ`, yet fails cocompact coercivity
and has `H^* 0 = ⊤`. -/
theorem not_tendsto_cocompact_coord_zero_fin1 :
    let H : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ p 0
    Continuous H ∧ ConvexOn ℝ Set.univ H ∧
      ¬ Tendsto H (cocompact (EuclideanSpace ℝ (Fin 1))) atTop ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun p ↦ (H p : EReal)) 0 = ⊤ := by
  intro H
  have hcont : Continuous H := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hconv : ConvexOn ℝ Set.univ H :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap.convexOn convex_univ
  have htop : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun p ↦ (H p : EReal)) 0 = ⊤ := by
    rw [eq_top_iff, ← not_lt]; intro hlt; rw [lt_top_iff_ne_top] at hlt
    set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    obtain ⟨n, hn⟩ := exists_nat_gt (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun p ↦ (H p : EReal)) 0).toReal
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun p ↦ (H p : EReal)) ((-(n : ℝ)) • e) 0
    have he0 : H ((-(n : ℝ)) • e) = -(n : ℝ) := by simp [H, e, EuclideanSpace.single]
    rw [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub, he0, ← EReal.coe_neg,
      neg_neg, ← EReal.coe_toReal hlt (fenchelConjugate_innerₗ_coe_ne_bot H 0),
      EReal.coe_le_coe_iff] at hsub
    linarith
  exact ⟨hcont, hconv, fun hc ↦ fenchelConjugate_innerₗ_zero_ne_top hcont hc htop, htop⟩

/-- **Negative comparison sharpness witness**: without the initial ordering hypothesis
`∀ x, u 0 x ≤ v 0 x`, comparison fails even for smooth lattice-periodic constant viscosity
solutions `u ≡ 1` and `v ≡ 0` of `∂ₜ u + (1 / 2) * ‖∇u‖ ^ 2 = 0` on `(0, 1) × ℝ^1`. -/
theorem not_le_of_isEvolutiveHJSolutionOn_without_init_fin1 :
    let H₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
    let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    ContinuousOn (Function.uncurry u) (Set.Icc 0 1 ×ˢ Set.univ) ∧
      ContinuousOn (Function.uncurry v) (Set.Icc 0 1 ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsLatticePeriodic (u t) ∧ IsLatticePeriodic (v t)) ∧
      TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ H₀ p) (Set.Ioo 0 1) Set.univ u ∧
      TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ H₀ p) (Set.Ioo 0 1) Set.univ v ∧
      ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1), u t x ≤ v t x) := by
  intro H₀ u v
  have hconst_sol : ∀ c : ℝ, TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ H₀ p)
      (Set.Ioo 0 1) Set.univ (fun _ _ ↦ c) := fun c ↦ by
    rw [TauCeti.PDE.isEvolutiveHJSolutionOn_iff_classical (isOpen_Ioo.prod isOpen_univ)
      (contDiffOn_const : ContDiffOn ℝ 1 (Function.uncurry fun _ _ ↦ c) _)]
    intro t₀ _ x₀ _; simp [H₀, deriv_const]
  refine ⟨continuousOn_const, continuousOn_const,
    fun _ _ ↦ ⟨isLatticePeriodic_const 1, isLatticePeriodic_const 0⟩,
    hconst_sol 1, hconst_sol 0, fun h ↦ ?_⟩
  have h1 := h 0 ⟨le_rfl, zero_le_one⟩ 0; norm_num [u, v] at h1

end Witnesses

end Dynamics
