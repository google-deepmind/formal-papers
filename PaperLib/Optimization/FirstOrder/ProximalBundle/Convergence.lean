/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Real.LasryLions
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Global Convergence and Complexity of the General Proximal Bundle Method

This module formalizes the global iteration complexity of the general proximal bundle method
for nonsmooth convex Lipschitz minimization on a real inner product space, following the
three-condition cutting-plane framework (minorant, exact subgradient cut, and model subgradient
cut) and the two-phase null-step gap analysis of Díaz and Grimmer (2023), expressed directly over
the canonical quadratic inf-envelope `TauCeti.quadInfEnvelope` (bridged to
`TauCeti.moreauEnvelope` and `TauCeti.moreauYosida` in `PaperLib.Analysis.Real.LasryLions`).

## Main definitions

- `PaperLib.Optimization.IsProximalBundleSeq`: predicate characterizing a proximal bundle sequence
  `(y, z, model)` with proximal parameter `t` and descent factor `β` satisfying the subproblem
  optimality condition, descent/null-step update, minorant condition, exact subgradient lower
  bound, and model subgradient lower bound.

## Main results

- `PaperLib.Optimization.proximal_subproblem_subgradient`: first-order subgradient optimality
  $\frac{1}{t}(y - z^\star) \in \partial \phi(z^\star)$ for convex proximal minimization.
- `PaperLib.Optimization.norm_subgrad_le_of_lipschitz`,
  `PaperLib.Optimization.norm_model_subgrad_le_of_minorant_lipschitz`: uniform norm bound
  $\lVert s \rVert \le M$ for exact subgradients and for subgradients of convex minorants of an
  $M$-Lipschitz function.
- `PaperLib.Optimization.min_le_sub_quadInfEnvelope`: convex Moreau-gap lower bound in terms of
  `TauCeti.quadInfEnvelope`.
- `PaperLib.Optimization.IsProximalBundleSeq.antitone_obj`: monotonicity $F(y_{k+1}) \le F(y_k)$.
- `PaperLib.Optimization.IsProximalBundleSeq.exists_suboptimality_le`: unconditional non-asymptotic
  iteration complexity bound valid for every $\varepsilon > 0$, $t > 0$, $\beta \in (0, 1)$,
  $M \ge 0$, and $D \ge 0$.
- `PaperLib.Optimization.IsProximalBundleSeq.exists_suboptimality_le_of_mul_le_sq`: explicit
  $O(12 M^2 D^4 / (\beta(1-\beta) t \varepsilon^3))$ complexity bound in the regime
  $t \varepsilon \le D^2$.
- `PaperLib.Optimization.IsProximalBundleSeq.exists_suboptimality_le_eventually`: asymptotic
  $O(1/\varepsilon^3)$ complexity statement for fixed problem parameters.
- `PaperLib.Optimization.exists_isProximalBundleSeq_abs_real`: nontrivial concrete witness on `ℝ`
  for $F(x) = \lvert x \rvert$ demonstrating non-vacuity of `IsProximalBundleSeq`.

## References

- R. Correa and C. Lemaréchal, *Convergence of some algorithms for convex minimization*,
  Mathematical Programming (1993), doi:10.1007/bf01585170.
- K. C. Kiwiel, *Methods of Descent for Nondifferentiable Optimization*, Springer (1985),
  doi:10.1007/bfb0074500.
- K. C. Kiwiel, *A Proximal Bundle Method with Approximate Subgradient Linearizations*,
  SIAM Journal on Optimization (2006), doi:10.1137/040603929.
- J. F. Bonnans, J. C. Gilbert, C. Lemaréchal, and C. A. Sagastizábal,
  *Numerical Optimization*, Springer (2006), doi:10.1007/978-3-540-35447-5.
- W. de Oliveira, C. Sagastizábal, and C. Lemaréchal,
  *Convex proximal bundle methods in depth: a unified analysis for inexact oracles*,
  Mathematical Programming (2014), doi:10.1007/s10107-014-0809-6.
- A. Bagirov, N. Karmitsa, and M. M. Mäkelä,
  *Introduction to Nonsmooth Optimization*, Springer (2014), doi:10.1007/978-3-319-08114-4.
* Zilong Cui, Ran Gu, *Heuristic Bundle Upper Bound Based Polyhedral Bundle Method for
  Semidefinite Programming*, arXiv:2510.12374 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Proximal subproblem optimality and Lipschitz subgradient bounds -/

section SubgradientBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order subgradient optimality of a convex proximal minimizer: if `φ : E → ℝ` is convex
on `Set.univ` and `zStar` minimizes `w ↦ φ w + (1 / (2 * t)) * ‖w - y‖ ^ 2` for `t > 0`, then
`(1 / t) • (y - zStar)` is a convex subgradient of `φ` at `zStar`. -/
theorem proximal_subproblem_subgradient {φ : E → ℝ} {y zStar : E} {t : ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (ht : 0 < t)
    (hmin : ∀ w : E,
      φ zStar + (1 / (2 * t)) * ‖zStar - y‖ ^ 2 ≤ φ w + (1 / (2 * t)) * ‖w - y‖ ^ 2) :
    ∀ w : E, φ zStar + ⟪(1 / t) • (y - zStar), w - zStar⟫_ℝ ≤ φ w := by
  intro w
  set d : E := w - zStar
  have hstep : ∀ s : ℝ, 0 < s → s ≤ 1 →
      ⟪(1 / t) • (y - zStar), d⟫_ℝ ≤ φ w - φ zStar + (s / (2 * t)) * ‖d‖ ^ 2 := by
    intro s hs0 hs1
    let ws : E := (1 - s) • zStar + s • w
    have hws_sub : ws - y = (zStar - y) + s • d := by
      simp only [ws, d]; module
    have hconv_s : φ ws ≤ (1 - s) * φ zStar + s * φ w := by
      simpa only [smul_eq_mul] using
        hconv.2 (Set.mem_univ zStar) (Set.mem_univ w) (sub_nonneg.mpr hs1) hs0.le (by ring)
    have hopt := hmin ws
    have hnorm : ‖ws - y‖ ^ 2 =
        ‖zStar - y‖ ^ 2 + 2 * s * ⟪zStar - y, d⟫_ℝ + s ^ 2 * ‖d‖ ^ 2 := by
      rw [hws_sub, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hs0.le]
      ring
    rw [hnorm] at hopt
    have hcomb : 0 ≤ s * (φ w - φ zStar) +
        (1 / (2 * t)) * (2 * s * ⟪zStar - y, d⟫_ℝ + s ^ 2 * ‖d‖ ^ 2) := by
      linarith
    have hdiv : 0 ≤ (φ w - φ zStar) + (1 / t) * ⟪zStar - y, d⟫_ℝ +
        (s / (2 * t)) * ‖d‖ ^ 2 := by
      have hfactor : s * (φ w - φ zStar) +
          (1 / (2 * t)) * (2 * s * ⟪zStar - y, d⟫_ℝ + s ^ 2 * ‖d‖ ^ 2) =
          s * ((φ w - φ zStar) + (1 / t) * ⟪zStar - y, d⟫_ℝ + (s / (2 * t)) * ‖d‖ ^ 2) := by
        field_simp [ht.ne']; ring
      rw [hfactor] at hcomb
      exact nonneg_of_mul_nonneg_right hcomb hs0
    have hinner : ⟪(1 / t) • (y - zStar), d⟫_ℝ = -((1 / t) * ⟪zStar - y, d⟫_ℝ) := by
      rw [inner_smul_left, RCLike.conj_to_real, ← neg_sub zStar y, inner_neg_left]
      ring
    linarith
  have hle_add : ∀ ε : ℝ, 0 < ε → ⟪(1 / t) • (y - zStar), d⟫_ℝ ≤ φ w - φ zStar + ε := by
    intro ε hε
    by_cases hd0 : ‖d‖ = 0
    · have h1 := hstep 1 zero_lt_one le_rfl
      rw [hd0] at h1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
        at h1
      linarith
    · have hdpos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0))
      let s : ℝ := min 1 (ε * t / ‖d‖ ^ 2)
      have hs0 : 0 < s := lt_min zero_lt_one (div_pos (mul_pos hε ht) hdpos)
      have hs1 : s ≤ 1 := min_le_left _ _
      have hs2 : s ≤ ε * t / ‖d‖ ^ 2 := min_le_right _ _
      have hbound : (s / (2 * t)) * ‖d‖ ^ 2 ≤ ε := by
        have h1 : s * ‖d‖ ^ 2 ≤ ε * t := (le_div_iff₀ hdpos).mp hs2
        have h2 : (s / (2 * t)) * ‖d‖ ^ 2 = (s * ‖d‖ ^ 2) / (2 * t) := by ring
        rw [h2, div_le_iff₀ (show 0 < 2 * t by positivity)]
        nlinarith
      linarith [hstep s hs0 hs1]
  have hle0 : ⟪(1 / t) • (y - zStar), d⟫_ℝ ≤ φ w - φ zStar :=
    le_of_forall_pos_le_add hle_add
  linarith

/-- Every convex subgradient of an `M`-Lipschitz function on `E` has norm at most `M`. -/
theorem norm_subgrad_le_of_lipschitz {F : E → ℝ} {M : ℝ} {x g : E}
    (hM : 0 ≤ M) (hlip : ∀ u v : E, |F u - F v| ≤ M * ‖u - v‖)
    (hg : ∀ w : E, F x + ⟪g, w - x⟫_ℝ ≤ F w) :
    ‖g‖ ≤ M := by
  by_cases hg0 : g = 0
  · simpa [hg0] using hM
  · have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    have h1 := hg (x + g)
    have h2 := hlip (x + g) x
    rw [add_sub_cancel_left] at h1 h2
    rw [real_inner_self_eq_norm_sq] at h1
    have h3 : ‖g‖ ^ 2 ≤ M * ‖g‖ := by
      linarith [(le_abs_self (F (x + g) - F x)).trans h2]
    nlinarith

/-- Every convex subgradient of a minorant `φ ≤ F` of an `M`-Lipschitz function `F` has norm
at most `M`. -/
theorem norm_model_subgrad_le_of_minorant_lipschitz {F φ : E → ℝ} {M : ℝ} {z s : E}
    (hM : 0 ≤ M) (hlip : ∀ u v : E, |F u - F v| ≤ M * ‖u - v‖)
    (hmin : ∀ w : E, φ w ≤ F w)
    (hs : ∀ w : E, φ z + ⟪s, w - z⟫_ℝ ≤ φ w) :
    ‖s‖ ≤ M := by
  by_cases hs0 : s = 0
  · simpa [hs0] using hM
  · have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hbound : ∀ r : ℝ, 0 < r → ‖s‖ ^ 2 ≤ (F z - φ z) / r + M * ‖s‖ := by
      intro r hr
      have h1 := hs (z + r • s)
      have h2 := hmin (z + r • s)
      have h3 := hlip (z + r • s) z
      rw [add_sub_cancel_left] at h1 h3
      rw [inner_smul_right, real_inner_self_eq_norm_sq] at h1
      rw [norm_smul, Real.norm_of_nonneg hr.le] at h3
      have h4 : r * ‖s‖ ^ 2 ≤ (F z - φ z) + r * (M * ‖s‖) := by
        linarith [(le_abs_self (F (z + r • s) - F z)).trans h3]
      have h5 := div_le_div_of_nonneg_right h4 hr.le
      have hrne : r ≠ 0 := hr.ne'
      have hl : r * ‖s‖ ^ 2 / r = ‖s‖ ^ 2 := by field_simp
      have hr' : (F z - φ z + r * (M * ‖s‖)) / r = (F z - φ z) / r + M * ‖s‖ := by field_simp
      rw [hl, hr'] at h5
      exact h5
    have hsq : ‖s‖ ^ 2 ≤ M * ‖s‖ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hgap : 0 ≤ F z - φ z := sub_nonneg.mpr (hmin z)
      let r : ℝ := (F z - φ z + 1) / ε
      have hr : 0 < r := div_pos (by linarith) hε
      have hdiv : (F z - φ z) / r ≤ ε := by
        dsimp only [r]
        rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith [hbound r hr]
    nlinarith

end SubgradientBounds

/-! ### Moreau / quadratic inf-envelope gap lower bound -/

section QuadInfEnvelopeGap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lower bound on the Moreau gap `F y - TauCeti.quadInfEnvelope F t y` for convex `F`: if
`xStar` attains `Fstar = F xStar` and `‖y - xStar‖ ≤ D` (`0 < D`), then
`min (t * (F y - Fstar) ^ 2 / (2 * D ^ 2)) ((F y - Fstar) / 2) ≤
  F y - TauCeti.quadInfEnvelope F t y`. -/
theorem min_le_sub_quadInfEnvelope {F : E → ℝ} {Fstar t D : ℝ} (ht : 0 < t) (hD : 0 < D)
    (hconv : ConvexOn ℝ Set.univ F) (hlb : ∀ z : E, Fstar ≤ F z)
    {y xStar : E} (hxStar : F xStar = Fstar) (hdist : ‖y - xStar‖ ≤ D) :
    min (t * (F y - Fstar) ^ 2 / (2 * D ^ 2)) ((F y - Fstar) / 2) ≤
      F y - TauCeti.quadInfEnvelope F t y := by
  have hf : BddBelow (Set.range F) := ⟨Fstar, by rintro _ ⟨w, rfl⟩; exact hlb w⟩
  set Δ : ℝ := F y - Fstar
  have hseg : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      lam * Δ - lam ^ 2 * D ^ 2 / (2 * t) ≤ F y - TauCeti.quadInfEnvelope F t y := by
    intro lam h0 h1
    let z : E := (1 - lam) • y + lam • xStar
    have hconv_z : F z ≤ (1 - lam) * F y + lam * F xStar := by
      simpa only [smul_eq_mul] using
        hconv.2 (Set.mem_univ y) (Set.mem_univ xStar) (sub_nonneg.mpr h1) h0 (by ring)
    have hz_sub : z - y = (-lam) • (y - xStar) := by
      simp only [z]; module
    have hnorm_z : ‖z - y‖ ^ 2 ≤ lam ^ 2 * D ^ 2 := by
      rw [hz_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg h0, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (sq_nonneg lam)
    have hme := TauCeti.quadInfEnvelope_le_add hf ht y z
    rw [dist_eq_norm, norm_sub_rev] at hme
    have hquad : ‖z - y‖ ^ 2 / (2 * t) ≤ lam ^ 2 * D ^ 2 / (2 * t) :=
      div_le_div_of_nonneg_right hnorm_z (by positivity)
    rw [hxStar] at hconv_z
    linarith
  by_cases hcase : t * Δ ≤ D ^ 2
  · have hlam0 : 0 ≤ t * Δ / D ^ 2 := by
      have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hlb y)
      positivity
    have hlam1 : t * Δ / D ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hD)).mpr hcase
    have hval := hseg (t * Δ / D ^ 2) hlam0 hlam1
    have hsimp : (t * Δ / D ^ 2) * Δ - (t * Δ / D ^ 2) ^ 2 * D ^ 2 / (2 * t) =
        t * Δ ^ 2 / (2 * D ^ 2) := by
      field_simp [hD.ne', ht.ne']; ring
    rw [hsimp] at hval
    exact (min_le_left _ _).trans hval
  · push Not at hcase
    have hval := hseg 1 zero_le_one le_rfl
    have hhalf : Δ / 2 ≤ 1 * Δ - 1 ^ 2 * D ^ 2 / (2 * t) := by
      have hdiv : D ^ 2 / (2 * t) ≤ Δ / 2 := by
        rw [div_le_div_iff₀ (show 0 < 2 * t by positivity) zero_lt_two]
        linarith
      rw [one_mul, one_pow, one_mul]
      linarith
    exact (min_le_right _ _).trans (hhalf.trans hval)

end QuadInfEnvelopeGap

/-! ### General proximal bundle sequences -/

section ProximalBundleSeq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A sequence `(y, z, model)` is a *general proximal bundle sequence* for `F : E → ℝ` with
proximal step size `t` and sufficient-decrease parameter `β` if at every iteration `k`:
1. `model k` is convex on `Set.univ`;
2. `z (k + 1)` minimizes `w ↦ model k w + (1 / (2 * t)) * ‖w - y k‖ ^ 2`;
3. `y (k + 1) = z (k + 1)` if `β * (F (y k) - model k (z (k + 1))) ≤ F (y k) - F (z (k + 1))`
   (descent step) and `y (k + 1) = y k` otherwise (null step);
4. `model k ≤ F` everywhere (minorant);
5. `model (k + 1)` dominates some exact subgradient linearization of `F` at `z (k + 1)`;
6. `model (k + 1)` dominates the model subgradient linearization of `model k` at `z (k + 1)`
   with slope `(1 / t) • (y k - z (k + 1))`. -/
def IsProximalBundleSeq (F : E → ℝ) (t β : ℝ) (y z : ℕ → E) (model : ℕ → E → ℝ) : Prop :=
  (∀ k : ℕ, ConvexOn ℝ Set.univ (model k)) ∧
  (∀ k : ℕ, ∀ w : E,
    model k (z (k + 1)) + (1 / (2 * t)) * ‖z (k + 1) - y k‖ ^ 2 ≤
      model k w + (1 / (2 * t)) * ‖w - y k‖ ^ 2) ∧
  (∀ k : ℕ,
    (β * (F (y k) - model k (z (k + 1))) ≤ F (y k) - F (z (k + 1)) → y (k + 1) = z (k + 1)) ∧
    (¬ (β * (F (y k) - model k (z (k + 1))) ≤ F (y k) - F (z (k + 1))) → y (k + 1) = y k)) ∧
  (∀ k : ℕ, ∀ w : E, model k w ≤ F w) ∧
  (∀ k : ℕ, ∃ g : E,
    (∀ w : E, F (z (k + 1)) + ⟪g, w - z (k + 1)⟫_ℝ ≤ F w) ∧
    (∀ w : E, F (z (k + 1)) + ⟪g, w - z (k + 1)⟫_ℝ ≤ model (k + 1) w)) ∧
  (∀ k : ℕ, ∀ w : E,
    model k (z (k + 1)) + ⟪(1 / t) • (y k - z (k + 1)), w - z (k + 1)⟫_ℝ ≤ model (k + 1) w)

/-- Definitional unfolding of `PaperLib.Optimization.IsProximalBundleSeq`. -/
lemma isProximalBundleSeq_def (F : E → ℝ) (t β : ℝ) (y z : ℕ → E) (model : ℕ → E → ℝ) :
    IsProximalBundleSeq F t β y z model =
      ((∀ k : ℕ, ConvexOn ℝ Set.univ (model k)) ∧
      (∀ k : ℕ, ∀ w : E,
        model k (z (k + 1)) + (1 / (2 * t)) * ‖z (k + 1) - y k‖ ^ 2 ≤
          model k w + (1 / (2 * t)) * ‖w - y k‖ ^ 2) ∧
      (∀ k : ℕ,
        (β * (F (y k) - model k (z (k + 1))) ≤ F (y k) - F (z (k + 1)) → y (k + 1) = z (k + 1)) ∧
        (¬ (β * (F (y k) - model k (z (k + 1))) ≤ F (y k) - F (z (k + 1))) → y (k + 1) = y k)) ∧
      (∀ k : ℕ, ∀ w : E, model k w ≤ F w) ∧
      (∀ k : ℕ, ∃ g : E,
        (∀ w : E, F (z (k + 1)) + ⟪g, w - z (k + 1)⟫_ℝ ≤ F w) ∧
        (∀ w : E, F (z (k + 1)) + ⟪g, w - z (k + 1)⟫_ℝ ≤ model (k + 1) w)) ∧
      (∀ k : ℕ, ∀ w : E,
        model k (z (k + 1)) + ⟪(1 / t) • (y k - z (k + 1)), w - z (k + 1)⟫_ℝ ≤
          model (k + 1) w)) := by rfl

namespace IsProximalBundleSeq

/-- Predicted proximal model value `model k (z (k + 1)) + (1 / (2 * t)) * ‖z (k + 1) - y k‖ ^ 2`
is bounded above by `F (y k)`. -/
theorem model_add_prox_le_obj {F : E → ℝ} {t β : ℝ} {y z : ℕ → E} {model : ℕ → E → ℝ}
    (hseq : IsProximalBundleSeq F t β y z model) (k : ℕ) :
    model k (z (k + 1)) + (1 / (2 * t)) * ‖z (k + 1) - y k‖ ^ 2 ≤ F (y k) := by
  have h1 := hseq.2.1 k (y k)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at h1
  exact h1.trans (hseq.2.2.2.1 k (y k))

/-- Predicted decrease `F (y k) - model k (z (k + 1))` is nonnegative. -/
theorem pred_decrease_nonneg {F : E → ℝ} {t β : ℝ} {y z : ℕ → E} {model : ℕ → E → ℝ}
    (hseq : IsProximalBundleSeq F t β y z model) (ht : 0 < t) (k : ℕ) :
    0 ≤ F (y k) - model k (z (k + 1)) := by
  have h1 := hseq.model_add_prox_le_obj k
  have hnn : 0 ≤ (1 / (2 * t)) * ‖z (k + 1) - y k‖ ^ 2 := by positivity
  linarith

/-- Objective values along a proximal bundle sequence are nonincreasing: `F (y (k + 1)) ≤ F (y k)`.
-/
theorem obj_succ_le {F : E → ℝ} {t β : ℝ} {y z : ℕ → E} {model : ℕ → E → ℝ}
    (hseq : IsProximalBundleSeq F t β y z model) (ht : 0 < t) (hβ0 : 0 ≤ β) (k : ℕ) :
    F (y (k + 1)) ≤ F (y k) := by
  by_cases hdesc : β * (F (y k) - model k (z (k + 1))) ≤ F (y k) - F (z (k + 1))
  · rw [(hseq.2.2.1 k).1 hdesc]
    have hnn := mul_nonneg hβ0 (hseq.pred_decrease_nonneg ht k)
    linarith
  · rw [(hseq.2.2.1 k).2 hdesc]

/-- Objective values `k ↦ F (y k)` along a proximal bundle sequence are antitone. -/
theorem antitone_obj {F : E → ℝ} {t β : ℝ} {y z : ℕ → E} {model : ℕ → E → ℝ}
    (hseq : IsProximalBundleSeq F t β y z model) (ht : 0 < t) (hβ0 : 0 ≤ β) :
    Antitone (fun k ↦ F (y k)) :=
  antitone_nat_of_succ_le (hseq.obj_succ_le ht hβ0)

/-- The proximal step `‖z (k + 1) - y k‖` is bounded above by `t * M`. -/
theorem norm_candidate_sub_le {F : E → ℝ} {M t β : ℝ} {y z : ℕ → E} {model : ℕ → E → ℝ}
    (hseq : IsProximalBundleSeq F t β y z model) (hM : 0 ≤ M) (ht : 0 < t)
    (hlip : ∀ u v : E, |F u - F v| ≤ M * ‖u - v‖) (k : ℕ) :
    ‖z (k + 1) - y k‖ ≤ t * M := by
  have hsub := proximal_subproblem_subgradient (hseq.1 k) ht (hseq.2.1 k)
  have hnorm := norm_model_subgrad_le_of_minorant_lipschitz hM hlip (hseq.2.2.2.1 k) hsub
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev] at hnorm
  have hdiv : ‖z (k + 1) - y k‖ / t ≤ M := by simpa [div_eq_inv_mul] using hnorm
  exact (div_le_iff₀ ht).mp hdiv |>.trans (by rw [mul_comm])

/-- Proximal model value at step `k` is bounded above by `TauCeti.quadInfEnvelope F t`. -/
theorem model_add_prox_le_quadInfEnvelope {F : E → ℝ} {t β : ℝ} {y z : ℕ → E} {model : ℕ → E → ℝ}
    (hseq : IsProximalBundleSeq F t β y z model) (k : ℕ) :
    model k (z (k + 1)) + (1 / (2 * t)) * ‖z (k + 1) - y k‖ ^ 2 ≤
      TauCeti.quadInfEnvelope F t (y k) := by
  rw [TauCeti.quadInfEnvelope_def]
  refine @le_ciInf ℝ E _ ⟨y k⟩ _ _ fun w ↦ ?_
  have h1 := hseq.2.1 k w
  have h2 := hseq.2.2.2.1 k w
  rw [dist_eq_norm, norm_sub_rev (y k) w, show ‖w - y k‖ ^ 2 / (2 * t) =
    (1 / (2 * t)) * ‖w - y k‖ ^ 2 by ring]
  linarith

/-- One-step Moreau-gap decrease at a null step `k`: if `y (k + 1) = y k`, then for every
`α ∈ [0, 1]`, the proximal value increases by at least
`α * (F (z (k + 1)) - model k (z (k + 1))) - 2 * t * M ^ 2 * α ^ 2`. -/
theorem null_step_prox_val_increase {F : E → ℝ} {M t β : ℝ} {y z : ℕ → E} {model : ℕ → E → ℝ}
    (hseq : IsProximalBundleSeq F t β y z model) (hM : 0 ≤ M) (ht : 0 < t)
    (hlip : ∀ u v : E, |F u - F v| ≤ M * ‖u - v‖)
    {k : ℕ} (hnull : y (k + 1) = y k) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (model k (z (k + 1)) + (1 / (2 * t)) * ‖z (k + 1) - y k‖ ^ 2) +
      α * (F (z (k + 1)) - model k (z (k + 1))) - 2 * t * M ^ 2 * α ^ 2 ≤
      model (k + 1) (z (k + 2)) + (1 / (2 * t)) * ‖z (k + 2) - y (k + 1)‖ ^ 2 := by
  obtain ⟨g, hgF, hgM⟩ := hseq.2.2.2.2.1 k
  have hg_norm : ‖g‖ ≤ M := norm_subgrad_le_of_lipschitz hM hlip hgF
  let s : E := (1 / t) • (y k - z (k + 1))
  have hs_norm : ‖s‖ ≤ M := by
    dsimp only [s]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
    have hcz := hseq.norm_candidate_sub_le hM ht hlip k
    calc (1 / t) * ‖z (k + 1) - y k‖ ≤ (1 / t) * (t * M) :=
          mul_le_mul_of_nonneg_left hcz (by positivity)
      _ = M := by field_simp [ht.ne']
  have hgs_norm : ‖g - s‖ ≤ 2 * M := by
    calc ‖g - s‖ ≤ ‖g‖ + ‖s‖ := norm_sub_le g s
      _ ≤ M + M := add_le_add hg_norm hs_norm
      _ = 2 * M := by ring
  let w : E := z (k + 2)
  have hcut2 : F (z (k + 1)) + ⟪g, w - z (k + 1)⟫_ℝ ≤ model (k + 1) w := hgM w
  have hcut3 : model k (z (k + 1)) + ⟪s, w - z (k + 1)⟫_ℝ ≤ model (k + 1) w :=
    hseq.2.2.2.2.2 k w
  have hcombo : (1 - α) * (model k (z (k + 1)) + ⟪s, w - z (k + 1)⟫_ℝ) +
      α * (F (z (k + 1)) + ⟪g, w - z (k + 1)⟫_ℝ) ≤ model (k + 1) w := by
    nlinarith
  have hident : (1 / (2 * t)) * ‖w - y k‖ ^ 2 - (1 / (2 * t)) * ‖z (k + 1) - y k‖ ^ 2 +
      ⟪s, w - z (k + 1)⟫_ℝ = (1 / (2 * t)) * ‖w - z (k + 1)‖ ^ 2 := by
    have hw : w - y k = (w - z (k + 1)) - (y k - z (k + 1)) := by abel
    have hz : z (k + 1) - y k = -(y k - z (k + 1)) := by abel
    rw [hw, hz, norm_sub_sq_real, norm_neg]
    dsimp only [s]
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (y k - z (k + 1)) (w - z (k + 1))]
    field_simp [ht.ne']
    ring
  have hinner_diff : (1 - α) * ⟪s, w - z (k + 1)⟫_ℝ + α * ⟪g, w - z (k + 1)⟫_ℝ =
      ⟪s, w - z (k + 1)⟫_ℝ + α * ⟪g - s, w - z (k + 1)⟫_ℝ := by
    rw [inner_sub_left]; ring
  have hcs : -(α * (2 * M) * ‖w - z (k + 1)‖) ≤ α * ⟪g - s, w - z (k + 1)⟫_ℝ := by
    have h1 : |⟪g - s, w - z (k + 1)⟫_ℝ| ≤ ‖g - s‖ * ‖w - z (k + 1)‖ :=
      abs_real_inner_le_norm _ _
    have h2 : ‖g - s‖ * ‖w - z (k + 1)‖ ≤ (2 * M) * ‖w - z (k + 1)‖ :=
      mul_le_mul_of_nonneg_right hgs_norm (norm_nonneg _)
    have h3 : -((2 * M) * ‖w - z (k + 1)‖) ≤ ⟪g - s, w - z (k + 1)⟫_ℝ := by
      linarith [(neg_abs_le (⟪g - s, w - z (k + 1)⟫_ℝ))]
    nlinarith
  have hquad : -(2 * t * M ^ 2 * α ^ 2) ≤
      -(α * (2 * M) * ‖w - z (k + 1)‖) + (1 / (2 * t)) * ‖w - z (k + 1)‖ ^ 2 := by
    have hdiv : 0 ≤ (‖w - z (k + 1)‖ - 2 * t * M * α) ^ 2 / (2 * t) := by positivity
    have heq : (‖w - z (k + 1)‖ - 2 * t * M * α) ^ 2 / (2 * t) =
        -(α * (2 * M) * ‖w - z (k + 1)‖) + (1 / (2 * t)) * ‖w - z (k + 1)‖ ^ 2 +
          2 * t * M ^ 2 * α ^ 2 := by
      field_simp [ht.ne']; ring
    linarith
  rw [hnull]
  linarith

/-- After any null step `k` (`y (k + 1) = y k`), the Moreau gap at step `k + 1` is at most
`(5 / 2) * t * M ^ 2`. -/
theorem quadInfGap_succ_le_of_null {F : E → ℝ} {Fstar M t β : ℝ} {y z : ℕ → E}
    {model : ℕ → E → ℝ} (hseq : IsProximalBundleSeq F t β y z model)
    (hM : 0 ≤ M) (ht : 0 < t) (hlip : ∀ u v : E, |F u - F v| ≤ M * ‖u - v‖)
    (hlb : ∀ w : E, Fstar ≤ F w) {k : ℕ} (hnull : y (k + 1) = y k) :
    TauCeti.quadInfEnvelope F t (y (k + 1)) -
      (model (k + 1) (z (k + 2)) + (1 / (2 * t)) * ‖z (k + 2) - y (k + 1)‖ ^ 2) ≤
      (5 / 2) * t * M ^ 2 := by
  obtain ⟨g, hgF, hgM⟩ := hseq.2.2.2.2.1 k
  have hg_norm : ‖g‖ ≤ M := norm_subgrad_le_of_lipschitz hM hlip hgF
  have hf : BddBelow (Set.range F) := ⟨Fstar, by rintro _ ⟨w, rfl⟩; exact hlb w⟩
  have hme : TauCeti.quadInfEnvelope F t (y (k + 1)) ≤
      F (z (k + 1)) + (1 / (2 * t)) * ‖z (k + 1) - y k‖ ^ 2 := by
    rw [hnull]
    have h := TauCeti.quadInfEnvelope_le_add hf ht (y k) (z (k + 1))
    rw [dist_eq_norm, norm_sub_rev] at h
    linarith [show ‖z (k + 1) - y k‖ ^ 2 / (2 * t) =
      (1 / (2 * t)) * ‖z (k + 1) - y k‖ ^ 2 by ring]
  have hcut := hgM (z (k + 2))
  have h1 : ‖z (k + 1) - y k‖ ≤ t * M := hseq.norm_candidate_sub_le hM ht hlip k
  have h2 : ‖z (k + 2) - y (k + 1)‖ ≤ t * M := hseq.norm_candidate_sub_le hM ht hlip (k + 1)
  have htri : ‖z (k + 2) - z (k + 1)‖ ≤ 2 * t * M := by
    have hsplit : z (k + 2) - z (k + 1) = (z (k + 2) - y (k + 1)) - (z (k + 1) - y k) := by
      rw [hnull]; abel
    rw [hsplit]
    calc ‖(z (k + 2) - y (k + 1)) - (z (k + 1) - y k)‖
        ≤ ‖z (k + 2) - y (k + 1)‖ + ‖z (k + 1) - y k‖ := norm_sub_le _ _
      _ ≤ t * M + t * M := add_le_add h2 h1
      _ = 2 * t * M := by ring
  have hcs : -(2 * t * M ^ 2) ≤ ⟪g, z (k + 2) - z (k + 1)⟫_ℝ := by
    have ha : |⟪g, z (k + 2) - z (k + 1)⟫_ℝ| ≤ ‖g‖ * ‖z (k + 2) - z (k + 1)‖ :=
      abs_real_inner_le_norm _ _
    have hb : ‖g‖ * ‖z (k + 2) - z (k + 1)‖ ≤ M * (2 * t * M) :=
      mul_le_mul hg_norm htri (norm_nonneg _) hM
    linarith [neg_abs_le (⟪g, z (k + 2) - z (k + 1)⟫_ℝ)]
  have hsq1 : (1 / (2 * t)) * ‖z (k + 1) - y k‖ ^ 2 ≤ (1 / 2) * t * M ^ 2 := by
    have hpow : ‖z (k + 1) - y k‖ ^ 2 ≤ (t * M) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc (1 / (2 * t)) * ‖z (k + 1) - y k‖ ^ 2
        ≤ (1 / (2 * t)) * (t * M) ^ 2 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (1 / 2) * t * M ^ 2 := by field_simp [ht.ne']
  have hnn2 : 0 ≤ (1 / (2 * t)) * ‖z (k + 2) - y (k + 1)‖ ^ 2 := by positivity
  linarith

end IsProximalBundleSeq

/-! ### Elementary scalar telescoping inequalities for two-phase null steps and serious steps -/

/-- Clean form of the one-step quadratic optimization bound: for `c > 0`, `u ≥ 0`, if
`δ_drop ≥ α * u - (c / 2) * α ^ 2` for all `α ∈ [0, 1]`, then for every `b ∈ [0, u]` with
`b ≤ c`, `b ^ 2 / (2 * c) ≤ δ_drop`. -/
private lemma quad_step_lower {c u b drop : ℝ} (hc : 0 < c) (hb0 : 0 ≤ b) (hbu : b ≤ u)
    (hbc : b ≤ c) (hdrop : ∀ α : ℝ, 0 ≤ α → α ≤ 1 → α * u - (c / 2) * α ^ 2 ≤ drop) :
    b ^ 2 / (2 * c) ≤ drop := by
  have h1 := hdrop (b / c) (div_nonneg hb0 hc.le) ((div_le_one hc).mpr hbc)
  have h2 : (b / c) * b - (c / 2) * (b / c) ^ 2 = b ^ 2 / (2 * c) := by
    field_simp [hc.ne']; ring
  have h3 : (b / c) * b ≤ (b / c) * u := mul_le_mul_of_nonneg_left hbu (div_nonneg hb0 hc.le)
  linarith

/-- Two-phase reciprocal + linear countdown lemma: if `d : ℕ → ℝ` is nonnegative and satisfies
`d (j + 1) ≤ d j - max (d j ^ 2 / A) (θ ^ 2 / A)` for all `j < N` with `A > 0` and `θ > 0`,
then `(N : ℝ) ≤ 2 * A / θ + 1`. -/
private lemma two_phase_countdown {d : ℕ → ℝ} {A θ : ℝ} {N : ℕ}
    (hA : 0 < A) (hθ : 0 < θ) (hd_nn : ∀ j ≤ N, 0 ≤ d j)
    (hstep1 : ∀ j < N, d j ^ 2 / A ≤ d j - d (j + 1))
    (hstep2 : ∀ j < N, θ ^ 2 / A ≤ d j - d (j + 1)) :
    (N : ℝ) ≤ 2 * A / θ + 1 := by
  have hanti : ∀ j < N, d (j + 1) ≤ d j := fun j hj ↦ by
    have : 0 ≤ d j ^ 2 / A := by positivity
    linarith [hstep1 j hj]
  by_cases hall : ∀ j < N, θ < d j
  · rcases eq_or_ne N 0 with rfl | hN0
    · simp only [Nat.cast_zero]; positivity
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have hrec : ∀ j < N - 1, 1 / A ≤ 1 / d (j + 1) - 1 / d j := by
        intro j hj
        have hdj : 0 < d j := hθ.trans (hall j (by omega))
        have hdj1 : 0 < d (j + 1) := hθ.trans (hall (j + 1) (by omega))
        have hdiff := hstep1 j (by omega)
        have hle := hanti j (by omega)
        rw [div_sub_div _ _ hdj1.ne' hdj.ne', one_mul, mul_one,
          div_le_div_iff₀ hA (mul_pos hdj1 hdj)]
        have h1 : d j ^ 2 ≤ (d j - d (j + 1)) * A := (div_le_iff₀ hA).mp hdiff
        have h2 : d (j + 1) * d j ≤ d j ^ 2 := by nlinarith
        linarith
      have hsum : ((N - 1 : ℕ) : ℝ) / A ≤ 1 / d (N - 1) - 1 / d 0 := by
        have h1 := Finset.sum_le_sum (s := Finset.range (N - 1)) (fun j hj ↦
          hrec j (Finset.mem_range.mp hj))
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_range_sub (fun j ↦ 1 / d j) (N - 1)] at h1
        simpa [div_eq_mul_inv] using h1
      have hd0 : 0 < d 0 := hθ.trans (hall 0 (by omega))
      have hd_last : θ < d (N - 1) := hall (N - 1) (by omega)
      have hinv_last : 1 / d (N - 1) < 1 / θ := one_div_lt_one_div_of_lt hθ hd_last
      have hinv0 : 0 < 1 / d 0 := by positivity
      have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ A / θ := by
        have hle : ((N - 1 : ℕ) : ℝ) / A ≤ 1 / θ := by linarith
        rwa [div_le_iff₀ hA, one_div, inv_mul_eq_div] at hle
      have hcast : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
        have hnat : N = (N - 1) + 1 := (Nat.sub_add_cancel hN1).symm
        exact_mod_cast hnat
      linarith [show 2 * (A / θ) = 2 * A / θ by ring]
  · push Not at hall
    classical
    let P : ℕ → Prop := fun j ↦ j < N ∧ d j ≤ θ
    have hP : ∃ j, P j := hall
    let m : ℕ := Nat.find hP
    have hmP : P m := Nat.find_spec hP
    have hm_lt : m < N := hmP.1
    have hdm_le : d m ≤ θ := hmP.2
    have hm_before : ∀ j < m, θ < d j := fun j hj ↦ by
      by_contra hle; push Not at hle
      exact Nat.find_min hP hj ⟨hj.trans hm_lt, hle⟩
    have hm_bound : (m : ℝ) ≤ A / θ + 1 := by
      rcases eq_or_ne m 0 with hm0 | hm0
      · rw [hm0]; simp only [Nat.cast_zero]; positivity
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hrec : ∀ j < m - 1, 1 / A ≤ 1 / d (j + 1) - 1 / d j := by
          intro j hj
          have hdj : 0 < d j := hθ.trans (hm_before j (by omega))
          have hdj1 : 0 < d (j + 1) := hθ.trans (hm_before (j + 1) (by omega))
          have hdiff := hstep1 j (by omega)
          have hle := hanti j (by omega)
          rw [div_sub_div _ _ hdj1.ne' hdj.ne', one_mul, mul_one,
            div_le_div_iff₀ hA (mul_pos hdj1 hdj)]
          have h1 : d j ^ 2 ≤ (d j - d (j + 1)) * A := (div_le_iff₀ hA).mp hdiff
          have h2 : d (j + 1) * d j ≤ d j ^ 2 := by nlinarith
          linarith
        have hsum : ((m - 1 : ℕ) : ℝ) / A ≤ 1 / d (m - 1) - 1 / d 0 := by
          have h1 := Finset.sum_le_sum (s := Finset.range (m - 1)) (fun j hj ↦
            hrec j (Finset.mem_range.mp hj))
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.sum_range_sub (fun j ↦ 1 / d j) (m - 1)] at h1
          simpa [div_eq_mul_inv] using h1
        have hd0 : 0 < d 0 := hθ.trans (hm_before 0 (by omega))
        have hd_last : θ < d (m - 1) := hm_before (m - 1) (by omega)
        have hinv_last : 1 / d (m - 1) < 1 / θ := one_div_lt_one_div_of_lt hθ hd_last
        have hinv0 : 0 < 1 / d 0 := by positivity
        have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ A / θ := by
          have hle : ((m - 1 : ℕ) : ℝ) / A ≤ 1 / θ := by linarith
          rwa [div_le_iff₀ hA, one_div, inv_mul_eq_div] at hle
        have hcast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
          have hnat : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
          exact_mod_cast hnat
        linarith
    have hrem_bound : ((N - m : ℕ) : ℝ) ≤ A / θ := by
      have hsum : ((N - m : ℕ) : ℝ) * (θ ^ 2 / A) ≤ d m - d N := by
        have h1 := Finset.sum_le_sum (s := Finset.range (N - m)) (fun j hj ↦
          hstep2 (m + j) (by have := Finset.mem_range.mp hj; omega))
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
        have htel : ∑ j ∈ Finset.range (N - m), (d (m + j) - d (m + j + 1)) = d m - d N := by
          have hshift : ∑ j ∈ Finset.range (N - m), (d (m + j) - d (m + j + 1)) =
              -(∑ j ∈ Finset.range (N - m), (d (m + (j + 1)) - d (m + j))) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [show m + j + 1 = m + (j + 1) by omega]; ring
          rw [hshift, Finset.sum_range_sub (fun j ↦ d (m + j)) (N - m)]
          have hidx : m + (N - m) = N := by omega
          rw [add_zero, hidx, neg_sub]
        linarith
      have hdN := hd_nn N le_rfl
      have h2 : ((N - m : ℕ) : ℝ) * (θ ^ 2 / A) ≤ θ := by linarith
      rw [← mul_div_assoc, div_le_iff₀ hA] at h2
      rw [le_div_iff₀ hθ]
      nlinarith
    have hN_eq : (N : ℝ) = (m : ℝ) + ((N - m : ℕ) : ℝ) := by
      have hm_le : m ≤ N := hm_lt.le
      have hnat : N = m + (N - m) := (Nat.add_sub_cancel' hm_le).symm
      exact_mod_cast hnat
    linarith [show 2 * (A / θ) = 2 * A / θ by ring]

/-- Elementary Riemann-sum bound for $1/x^4$: for $0 < b \le a$,
$(a - b) / a^4 \le \frac{1}{3}(1 / b^3 - 1 / a^3)$. -/
private lemma sub_div_pow_four_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    (a - b) / a ^ 4 ≤ (1 / 3) * (1 / b ^ 3 - 1 / a ^ 3) := by
  have ha : 0 < a := hb.trans_le hba
  have h1 : (1 / 3) * (1 / b ^ 3 - 1 / a ^ 3) =
      (a - b) * (a ^ 2 + a * b + b ^ 2) / (3 * a ^ 3 * b ^ 3) := by
    field_simp [ha.ne', hb.ne']; ring
  rw [h1, div_le_div_iff₀ (pow_pos ha 4) (by positivity)]
  have h2 : 3 * b ^ 3 ≤ a * (a ^ 2 + a * b + b ^ 2) := by
    have hba2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb.le hba 2
    have hba_ab : b ^ 2 ≤ a * b := by
      have hmul := mul_le_mul_of_nonneg_right hba hb.le
      rwa [sq]
    have hsum : 3 * b ^ 2 ≤ a ^ 2 + a * b + b ^ 2 := by linarith
    have h3 : 3 * b ^ 3 ≤ b * (a ^ 2 + a * b + b ^ 2) := by
      have := mul_le_mul_of_nonneg_left hsum hb.le
      nlinarith [show b * (3 * b ^ 2) = 3 * b ^ 3 by ring]
    have h4 : b * (a ^ 2 + a * b + b ^ 2) ≤ a * (a ^ 2 + a * b + b ^ 2) := by
      have hab_nn : 0 ≤ a ^ 2 + a * b + b ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right hba hab_nn
    exact h3.trans h4
  have h3 : 3 * (a - b) * b ^ 3 ≤ (a - b) * (a * (a ^ 2 + a * b + b ^ 2)) := by
    have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hba)
    linarith
  have hl : (a - b) * (3 * a ^ 3 * b ^ 3) = a ^ 3 * (3 * (a - b) * b ^ 3) := by ring
  have hr : (a - b) * (a ^ 2 + a * b + b ^ 2) * a ^ 4 =
      a ^ 3 * ((a - b) * (a * (a ^ 2 + a * b + b ^ 2))) := by ring
  rw [hl, hr]
  exact mul_le_mul_of_nonneg_left h3 (pow_pos ha 3).le

/-- Elementary Riemann-sum bound for $1/x^2$: for $0 < b \le a$,
$(a - b) / a^2 \le 1 / b - 1 / a$. -/
private lemma sub_div_sq_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    (a - b) / a ^ 2 ≤ 1 / b - 1 / a := by
  have ha : 0 < a := hb.trans_le hba
  rw [div_sub_div _ _ hb.ne' ha.ne', one_mul, mul_one,
    div_le_div_iff₀ (sq_pos_of_pos ha) (mul_pos hb ha)]
  have h1 : (a - b) * (b * a) ≤ (a - b) * a ^ 2 := by
    have hba' : b * a ≤ a ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hba' (sub_nonneg.mpr hba)
  exact h1

/-! ### Consecutive null-step bound and global convergence theorem -/

namespace IsProximalBundleSeq

/-- Upper bound on the number of consecutive null steps starting from index `k₀`: if steps
`k₀, k₀ + 1, ..., k₀ + N - 1` are all null steps with
`0 < hStar := F (y k₀) - TauCeti.quadInfEnvelope F t (y k₀)` and `0 < M`, then
`(N : ℝ) ≤ 16 * t * M ^ 2 / ((1 - β) * hStar) + 2`. -/
theorem null_step_count_le {F : E → ℝ} {Fstar M t β : ℝ} {y z : ℕ → E} {model : ℕ → E → ℝ}
    (hseq : IsProximalBundleSeq F t β y z model)
    (hM : 0 < M) (ht : 0 < t) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlip : ∀ u v : E, |F u - F v| ≤ M * ‖u - v‖)
    (hlb : ∀ w : E, Fstar ≤ F w)
    {k₀ N : ℕ}
    (hnulls : ∀ j < N, ¬ (β * (F (y (k₀ + j)) - model (k₀ + j) (z (k₀ + j + 1))) ≤
      F (y (k₀ + j)) - F (z (k₀ + j + 1))))
    (hhStar : 0 < F (y k₀) - TauCeti.quadInfEnvelope F t (y k₀)) :
    (N : ℝ) ≤ 16 * t * M ^ 2 / ((1 - β) * (F (y k₀) - TauCeti.quadInfEnvelope F t (y k₀))) + 2 := by
  set y₀ : E := y k₀
  set hStar : ℝ := F y₀ - TauCeti.quadInfEnvelope F t y₀
  have hf : BddBelow (Set.range F) := ⟨Fstar, by rintro _ ⟨w, rfl⟩; exact hlb w⟩
  have hy_const : ∀ j ≤ N, y (k₀ + j) = y₀ := by
    intro j hj
    induction j with
    | zero => simp [y₀]
    | succ j ih =>
      have hjN : j < N := by omega
      have hstep := (hseq.2.2.1 (k₀ + j)).2 (hnulls j hjN)
      simpa [Nat.add_assoc] using hstep.trans (ih (by omega))
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [Nat.cast_zero]
    have hnn : 0 ≤ 16 * t * M ^ 2 / ((1 - β) * hStar) := by positivity
    linarith
  · set N' : ℕ := N - 1
    let d : ℕ → ℝ := fun j ↦
      TauCeti.quadInfEnvelope F t y₀ -
        (model (k₀ + 1 + j) (z (k₀ + 1 + j + 1)) +
          (1 / (2 * t)) * ‖z (k₀ + 1 + j + 1) - y₀‖ ^ 2)
    have hd_nn : ∀ j ≤ N', 0 ≤ d j := fun j hj ↦ by
      dsimp only [d]
      have hyj : y (k₀ + 1 + j) = y₀ := by
        simpa [Nat.add_assoc] using hy_const (1 + j) (by omega)
      have hle := hseq.model_add_prox_le_quadInfEnvelope (k₀ + 1 + j)
      rw [hyj] at hle
      linarith
    have hd0_le : d 0 ≤ (5 / 2) * t * M ^ 2 := by
      dsimp only [d]
      have hnull0 : y (k₀ + 1) = y k₀ := (hseq.2.2.1 k₀).2 (hnulls 0 (by omega))
      have h := hseq.quadInfGap_succ_le_of_null hM.le ht hlip hlb hnull0
      simpa [y₀, hnull0] using h
    have hd_drop : ∀ j < N', ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        α * (F (z (k₀ + 1 + j + 1)) - model (k₀ + 1 + j) (z (k₀ + 1 + j + 1))) -
          2 * t * M ^ 2 * α ^ 2 ≤ d j - d (j + 1) := by
      intro j hj α hα0 hα1
      have hnull_j : y (k₀ + 1 + j + 1) = y (k₀ + 1 + j) :=
        (hseq.2.2.1 (k₀ + 1 + j)).2 (by simpa [Nat.add_assoc] using hnulls (1 + j) (by omega))
      have hinc := hseq.null_step_prox_val_increase hM.le ht hlip hnull_j hα0 hα1
      have hyj : y (k₀ + 1 + j) = y₀ := by
        simpa [Nat.add_assoc] using hy_const (1 + j) (by omega)
      have hyj1 : y (k₀ + 1 + j + 1) = y₀ := hnull_j.trans hyj
      dsimp only [d]
      have hidx1 : k₀ + 1 + (j + 1) = k₀ + 1 + j + 1 := by omega
      rw [hidx1]
      rw [hyj, hyj1] at hinc
      linarith
    have hd_anti : ∀ j < N', d (j + 1) ≤ d j := fun j hj ↦ by
      have h0 := hd_drop j hj 0 le_rfl zero_le_one
      norm_num at h0; linarith
    have hd_le_init : ∀ j ≤ N', d j ≤ (5 / 2) * t * M ^ 2 := by
      intro j hj
      induction j with
      | zero => exact hd0_le
      | succ j ih => exact (hd_anti j (by omega)).trans (ih (by omega))
    have hc_pos : 0 < 4 * t * M ^ 2 := by positivity
    have hstep1 : ∀ j < N', d j ^ 2 / (8 * t * M ^ 2) ≤ d j - d (j + 1) := by
      intro j hj
      have hdj_le_u : d j ≤ F (z (k₀ + 1 + j + 1)) - model (k₀ + 1 + j) (z (k₀ + 1 + j + 1)) := by
        dsimp only [d]
        have hme := TauCeti.quadInfEnvelope_le_add hf ht y₀ (z (k₀ + 1 + j + 1))
        rw [dist_eq_norm, norm_sub_rev] at hme
        have hdiv : ‖z (k₀ + 1 + j + 1) - y₀‖ ^ 2 / (2 * t) =
            (1 / (2 * t)) * ‖z (k₀ + 1 + j + 1) - y₀‖ ^ 2 := by ring
        linarith
      have hdj_le_c : d j ≤ 4 * t * M ^ 2 := by
        have := hd_le_init j (by omega)
        have htm : 0 < t * M ^ 2 := by positivity
        linarith
      have hq := quad_step_lower hc_pos (hd_nn j (by omega)) hdj_le_u hdj_le_c (fun α h0 h1 ↦ by
        have hdrop' := hd_drop j hj α h0 h1
        have heq : (4 * t * M ^ 2 / 2) * α ^ 2 = 2 * t * M ^ 2 * α ^ 2 := by ring
        rw [heq]
        exact hdrop')
      have heq : 2 * (4 * t * M ^ 2) = 8 * t * M ^ 2 := by ring
      rwa [heq] at hq
    have hθ_pos : 0 < (1 - β) * hStar := mul_pos (sub_pos.mpr hβ1) hhStar
    have hstep2 : ∀ j < N', ((1 - β) * hStar) ^ 2 / (8 * t * M ^ 2) ≤ d j - d (j + 1) := by
      intro j hj
      have hnull_ineq := hnulls (1 + j) (by omega)
      push Not at hnull_ineq
      have hyj : y (k₀ + (1 + j)) = y₀ := hy_const (1 + j) (by omega)
      rw [hyj] at hnull_ineq
      have hidx : k₀ + (1 + j) = k₀ + 1 + j := by omega
      rw [hidx] at hnull_ineq
      have hprox_le := hseq.model_add_prox_le_quadInfEnvelope (k₀ + 1 + j)
      have hyj' : y (k₀ + 1 + j) = y₀ := by rw [← hidx]; exact hyj
      rw [hyj'] at hprox_le
      have hnn_prox : 0 ≤ (1 / (2 * t)) * ‖z (k₀ + 1 + j + 1) - y₀‖ ^ 2 := by positivity
      have hθ_le_u : (1 - β) * hStar ≤
          F (z (k₀ + 1 + j + 1)) - model (k₀ + 1 + j) (z (k₀ + 1 + j + 1)) := by
        dsimp only [hStar]
        have h2 : (1 - β) * (F y₀ - TauCeti.quadInfEnvelope F t y₀) ≤
            (1 - β) * (F y₀ - model (k₀ + 1 + j) (z (k₀ + 1 + j + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hβ1.le)
        linarith
      have hStar_le : hStar ≤ t * M ^ 2 / 2 := by
        have hLip : LipschitzWith M.toNNReal F := LipschitzWith.of_dist_le_mul fun u v ↦ by
          simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le] using hlip u v
        have h := (TauCeti.sub_quadInfEnvelope_le_of_lipschitzWith hf hLip ht y₀).2
        rw [Real.coe_toNNReal M hM.le] at h
        dsimp only [hStar]
        linarith
      have hθ_le_c : (1 - β) * hStar ≤ 4 * t * M ^ 2 := by
        have h1 : (1 - β) * hStar ≤ 1 * (t * M ^ 2 / 2) :=
          mul_le_mul (by linarith) hStar_le hhStar.le zero_le_one
        linarith
      have hq := quad_step_lower hc_pos hθ_pos.le hθ_le_u hθ_le_c (fun α h0 h1 ↦ by
        have hdrop' := hd_drop j hj α h0 h1
        have heq : (4 * t * M ^ 2 / 2) * α ^ 2 = 2 * t * M ^ 2 * α ^ 2 := by ring
        rw [heq]
        exact hdrop')
      have heq : 2 * (4 * t * M ^ 2) = 8 * t * M ^ 2 := by ring
      rwa [heq] at hq
    have hcount := two_phase_countdown (show 0 < 8 * t * M ^ 2 by positivity)
      hθ_pos hd_nn hstep1 hstep2
    have hcast : (N : ℝ) = (N' : ℝ) + 1 := by
      have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have hnat : N = (N - 1) + 1 := (Nat.sub_add_cancel hN1).symm
      exact_mod_cast hnat
    have hsimp : 2 * (8 * t * M ^ 2) / ((1 - β) * hStar) =
        16 * t * M ^ 2 / ((1 - β) * hStar) := by ring
    linarith

/-- Potential function $\Phi(x)$ used to count descent and null steps in the global complexity
proof. -/
private noncomputable def bundlePotential (M D t β : ℝ) (x : ℝ) : ℝ :=
  (64 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t)) * (1 / x ^ 3) +
  (64 * t * M ^ 2 / (β * (1 - β)) + 6 * D ^ 2 / (β * t) + 6 * M * D / β) * (1 / x)

private lemma bundlePotential_step_le {M D t β a b h : ℝ}
    (hM : 0 < M) (hD : 0 < D) (ht : 0 < t) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hb_pos : 0 < b) (hba : b ≤ a) (ha_ub : a ≤ M * D) (hh_pos : 0 < h)
    (hdiff : β * h ≤ a - b) (hlb_h : min (t * a ^ 2 / (2 * D ^ 2)) (a / 2) ≤ h) :
    16 * t * M ^ 2 / ((1 - β) * h) + 3 ≤ bundlePotential M D t β b - bundlePotential M D t β a := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have ha_pos : 0 < a := hb_pos.trans_le hba
  have hinv_h2 : 1 / h ^ 2 ≤ 4 * D ^ 4 / (t ^ 2 * a ^ 4) + 4 / a ^ 2 := by
    rcases le_total (t * a ^ 2 / (2 * D ^ 2)) (a / 2) with hmin | hmin
    · rw [min_eq_left hmin] at hlb_h
      have h1 : 1 / h ^ 2 ≤ 1 / (t * a ^ 2 / (2 * D ^ 2)) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlb_h 2)
      have h2 : 1 / (t * a ^ 2 / (2 * D ^ 2)) ^ 2 = 4 * D ^ 4 / (t ^ 2 * a ^ 4) := by
        field_simp [ht.ne', ha_pos.ne', hD.ne']; ring
      linarith [show 0 < 4 / a ^ 2 by positivity]
    · rw [min_eq_right hmin] at hlb_h
      have h1 : 1 / h ^ 2 ≤ 1 / (a / 2) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlb_h 2)
      have h2 : 1 / (a / 2) ^ 2 = 4 / a ^ 2 := by field_simp [ha_pos.ne']; ring
      linarith [show 0 < 4 * D ^ 4 / (t ^ 2 * a ^ 4) by positivity]
  have hinv_h : 1 / h ≤ 2 * D ^ 2 / (t * a ^ 2) + 2 / a := by
    rcases le_total (t * a ^ 2 / (2 * D ^ 2)) (a / 2) with hmin | hmin
    · rw [min_eq_left hmin] at hlb_h
      have h1 : 1 / h ≤ 1 / (t * a ^ 2 / (2 * D ^ 2)) :=
        one_div_le_one_div_of_le (by positivity) hlb_h
      have h2 : 1 / (t * a ^ 2 / (2 * D ^ 2)) = 2 * D ^ 2 / (t * a ^ 2) := by
        field_simp [ht.ne', ha_pos.ne', hD.ne']
      linarith [show 0 < 2 / a by positivity]
    · rw [min_eq_right hmin] at hlb_h
      have h1 : 1 / h ≤ 1 / (a / 2) := one_div_le_one_div_of_le (by positivity) hlb_h
      linarith [show 0 < 2 * D ^ 2 / (t * a ^ 2) by positivity]
  have h1_le_ab : h ≤ (a - b) / β := (le_div_iff₀ hβ0).mpr (by linarith)
  have hterm1 : 1 / h ≤ (a - b) / β * (1 / h ^ 2) := by
    have h2 : 1 / h = h * (1 / h ^ 2) := by field_simp [hh_pos.ne']
    rw [h2]; exact mul_le_mul_of_nonneg_right h1_le_ab (by positivity)
  have hterm1' : 1 / h ≤ (4 * D ^ 4 / (β * t ^ 2)) * ((a - b) / a ^ 4) +
      (4 / β) * ((a - b) / a ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hinv_h2 (div_nonneg (sub_nonneg.mpr hba) hβ0.le)
    have hrw : (a - b) / β * (4 * D ^ 4 / (t ^ 2 * a ^ 4) + 4 / a ^ 2) =
        (4 * D ^ 4 / (β * t ^ 2)) * ((a - b) / a ^ 4) + (4 / β) * ((a - b) / a ^ 2) := by
      field_simp [hβ0.ne', ht.ne', ha_pos.ne']
    linarith
  have hinv_a : 1 / a ≤ M * D / a ^ 2 := by
    rw [div_le_div_iff₀ ha_pos (sq_pos_of_pos ha_pos)]; nlinarith
  have hterm2 : (1 : ℝ) ≤ (2 * D ^ 2 / (β * t) + 2 * M * D / β) * ((a - b) / a ^ 2) := by
    have h1_le : (1 : ℝ) ≤ ((a - b) / β) * (1 / h) := by
      have h2 : (1 : ℝ) = h * (1 / h) := by field_simp [hh_pos.ne']
      have h3 := mul_le_mul_of_nonneg_right h1_le_ab (by positivity : 0 ≤ 1 / h)
      linarith
    have h1 : 1 / h ≤ (2 * D ^ 2 / t + 2 * M * D) / a ^ 2 := by
      have hstep1' : 2 / a ≤ 2 * (M * D / a ^ 2) := by
        have := mul_le_mul_of_nonneg_left hinv_a zero_le_two
        linarith [show 2 / a = 2 * (1 / a) by ring]
      have heq : 2 * D ^ 2 / (t * a ^ 2) + 2 * (M * D / a ^ 2) =
          (2 * D ^ 2 / t + 2 * M * D) / a ^ 2 := by field_simp [ht.ne', ha_pos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg (sub_nonneg.mpr hba) hβ0.le)
    have hrw : (a - b) / β * ((2 * D ^ 2 / t + 2 * M * D) / a ^ 2) =
        (2 * D ^ 2 / (β * t) + 2 * M * D / β) * ((a - b) / a ^ 2) := by
      field_simp [hβ0.ne', ht.ne', ha_pos.ne']
    exact (h1_le.trans hmul).trans_eq hrw
  have hr4 := sub_div_pow_four_le hb_pos hba
  have hr2 := sub_div_sq_le hb_pos hba
  have hpart1 : 16 * t * M ^ 2 / ((1 - β) * h) ≤
      (64 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t)) * (1 / b ^ 3 - 1 / a ^ 3) +
      (64 * t * M ^ 2 / (β * (1 - β))) * (1 / b - 1 / a) := by
    have hmul := mul_le_mul_of_nonneg_left hterm1' (by positivity : 0 ≤ 16 * t * M ^ 2 / (1 - β))
    have hlhs : 16 * t * M ^ 2 / ((1 - β) * h) = (16 * t * M ^ 2 / (1 - β)) * (1 / h) := by
      field_simp [h1β.ne', hh_pos.ne']
    have h1 := mul_le_mul_of_nonneg_left hr4
      (by positivity : 0 ≤ (16 * t * M ^ 2 / (1 - β)) * (4 * D ^ 4 / (β * t ^ 2)))
    have h2 := mul_le_mul_of_nonneg_left hr2
      (by positivity : 0 ≤ (16 * t * M ^ 2 / (1 - β)) * (4 / β))
    have heq1 : (16 * t * M ^ 2 / (1 - β)) * (4 * D ^ 4 / (β * t ^ 2)) * (1 / 3) =
        64 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t) := by
      field_simp [ht.ne', hβ0.ne', h1β.ne']; ring
    have heq2 : (16 * t * M ^ 2 / (1 - β)) * (4 / β) = 64 * t * M ^ 2 / (β * (1 - β)) := by
      field_simp [hβ0.ne', h1β.ne']; ring
    rw [hlhs]
    calc (16 * t * M ^ 2 / (1 - β)) * (1 / h)
        ≤ (16 * t * M ^ 2 / (1 - β)) * (4 * D ^ 4 / (β * t ^ 2)) * ((a - b) / a ^ 4) +
          (16 * t * M ^ 2 / (1 - β)) * (4 / β) * ((a - b) / a ^ 2) := by linarith
      _ ≤ (16 * t * M ^ 2 / (1 - β)) * (4 * D ^ 4 / (β * t ^ 2)) *
            ((1 / 3) * (1 / b ^ 3 - 1 / a ^ 3)) +
          (16 * t * M ^ 2 / (1 - β)) * (4 / β) * (1 / b - 1 / a) := add_le_add h1 h2
      _ = (64 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t)) * (1 / b ^ 3 - 1 / a ^ 3) +
          (64 * t * M ^ 2 / (β * (1 - β))) * (1 / b - 1 / a) := by rw [← heq1, ← heq2]; ring
  have hpart2 : (3 : ℝ) ≤ (6 * D ^ 2 / (β * t) + 6 * M * D / β) * (1 / b - 1 / a) := by
    have h2 := mul_le_mul_of_nonneg_left hr2
      (by positivity : 0 ≤ 6 * D ^ 2 / (β * t) + 6 * M * D / β)
    linarith [show 3 * ((2 * D ^ 2 / (β * t) + 2 * M * D / β) * ((a - b) / a ^ 2)) =
        (6 * D ^ 2 / (β * t) + 6 * M * D / β) * ((a - b) / a ^ 2) by ring]
  have hΦ_diff : bundlePotential M D t β b - bundlePotential M D t β a =
      (64 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t)) * (1 / b ^ 3 - 1 / a ^ 3) +
      (64 * t * M ^ 2 / (β * (1 - β)) + 6 * D ^ 2 / (β * t) + 6 * M * D / β) * (1 / b - 1 / a) := by
    dsimp only [bundlePotential]; ring
  linarith

private lemma bundlePotential_total_le {M D t β ε : ℝ}
    (hM : 0 < M) (hD : 0 < D) (ht : 0 < t) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) :
    bundlePotential M D t β ε +
        (32 * M ^ 2 * D ^ 2 / ((1 - β) * ε ^ 2) + 32 * t * M ^ 2 / ((1 - β) * ε) + 2) + 1 ≤
      256 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t * ε ^ 3) +
      32 * M ^ 2 * D ^ 2 / ((1 - β) * ε ^ 2) +
      160 * t * M ^ 2 / (β * (1 - β) * ε) +
      12 * D ^ 2 / (β * t * ε) +
      12 * M * D / (β * ε) + 5 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  dsimp only [bundlePotential]
  have hterm_a : (64 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t)) * (1 / ε ^ 3) ≤
      256 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t * ε ^ 3) := by
    rw [show (64 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t)) * (1 / ε ^ 3) =
      64 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t * ε ^ 3) by
        field_simp [hβ0.ne', h1β.ne', ht.ne', hε.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg M, sq_nonneg (D ^ 2)]) (by positivity)
  have hterm_b : 32 * t * M ^ 2 / ((1 - β) * ε) ≤ 32 * t * M ^ 2 / (β * (1 - β) * ε) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : β * ((1 - β) * ε) ≤ (1 - β) * ε := by nlinarith [mul_pos h1β hε]
    rw [show 32 * t * M ^ 2 * (β * (1 - β) * ε) = (32 * t * M ^ 2) * (β * ((1 - β) * ε)) by ring,
      show 32 * t * M ^ 2 * ((1 - β) * ε) = (32 * t * M ^ 2) * ((1 - β) * ε) by ring]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hterm_c : (64 * t * M ^ 2 / (β * (1 - β)) + 6 * D ^ 2 / (β * t) + 6 * M * D / β) *
      (1 / ε) = 64 * t * M ^ 2 / (β * (1 - β) * ε) + 6 * D ^ 2 / (β * t * ε) +
      6 * M * D / (β * ε) := by
    field_simp [hβ0.ne', h1β.ne', ht.ne', hε.ne']
  have hsum_mid : 64 * t * M ^ 2 / (β * (1 - β) * ε) + 32 * t * M ^ 2 / (β * (1 - β) * ε) ≤
      160 * t * M ^ 2 / (β * (1 - β) * ε) := by
    have hnn : 0 ≤ t * M ^ 2 / (β * (1 - β) * ε) := by positivity
    linarith [
      show 64 * t * M ^ 2 / (β * (1 - β) * ε) = 64 * (t * M ^ 2 / (β * (1 - β) * ε)) by ring,
      show 32 * t * M ^ 2 / (β * (1 - β) * ε) = 32 * (t * M ^ 2 / (β * (1 - β) * ε)) by ring,
      show 160 * t * M ^ 2 / (β * (1 - β) * ε) = 160 * (t * M ^ 2 / (β * (1 - β) * ε)) by ring]
  have hsum_d : 6 * D ^ 2 / (β * t * ε) ≤ 12 * D ^ 2 / (β * t * ε) :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg D]) (by positivity)
  have hsum_md : 6 * M * D / (β * ε) ≤ 12 * M * D / (β * ε) :=
    div_le_div_of_nonneg_right (by nlinarith [hM.le, hD.le]) (by positivity)
  rw [hterm_c]
  linarith

private lemma bundlePotential_ind_le
    {F : E → ℝ} {Fstar M D t β ε : ℝ} {y z : ℕ → E} {model : ℕ → E → ℝ} {N : ℕ}
    (hseq : IsProximalBundleSeq F t β y z model) (hconv : ConvexOn ℝ Set.univ F)
    (hM : 0 < M) (hD : 0 < D) (ht : 0 < t) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (hlip : ∀ u v : E, |F u - F v| ≤ M * ‖u - v‖) (hlb : ∀ w : E, Fstar ≤ F w)
    (hdist : ∀ k : ℕ, ∃ xStar : E, F xStar = Fstar ∧ ‖y k - xStar‖ ≤ D)
    (hgt : ∀ k ≤ N, ε < F (y k) - Fstar) :
    ∀ m a : ℕ, a ≤ N → N - a = m →
      ((N - a : ℕ) : ℝ) ≤
        bundlePotential M D t β (F (y N) - Fstar) - bundlePotential M D t β (F (y a) - Fstar) +
          (32 * M ^ 2 * D ^ 2 / ((1 - β) * ε ^ 2) +
            32 * t * M ^ 2 / ((1 - β) * ε) + 2) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let isDesc : ℕ → Prop := fun k ↦
    β * (F (y k) - model k (z (k + 1))) ≤ F (y k) - F (z (k + 1))
  have hgap_lb : ∀ k ≤ N,
      min (t * (F (y k) - Fstar) ^ 2 / (2 * D ^ 2)) ((F (y k) - Fstar) / 2) ≤
        F (y k) - TauCeti.quadInfEnvelope F t (y k) := fun k _ ↦ by
    obtain ⟨xStar, hxF, hxD⟩ := hdist k
    exact min_le_sub_quadInfEnvelope ht hD hconv hlb hxF hxD
  have hgap_pos : ∀ k ≤ N, 0 < F (y k) - TauCeti.quadInfEnvelope F t (y k) := fun k hk ↦ by
    have hΔ : 0 < F (y k) - Fstar := hε.trans (hgt k hk)
    exact lt_of_lt_of_le (lt_min (by positivity) (by positivity)) (hgap_lb k hk)
  have hΔ_ub : ∀ k : ℕ, F (y k) - Fstar ≤ M * D := fun k ↦ by
    obtain ⟨xStar, hxF, hxD⟩ := hdist k
    have h1 := (le_abs_self (F (y k) - F xStar)).trans (hlip (y k) xStar)
    rw [hxF] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hxD hM.le)
  have hdesc_dec : ∀ k : ℕ, isDesc k →
      β * (F (y k) - TauCeti.quadInfEnvelope F t (y k)) ≤ F (y k) - F (y (k + 1)) := by
    intro k hk
    rw [(hseq.2.2.1 k).1 hk]
    have hprox := hseq.model_add_prox_le_quadInfEnvelope k
    have hnn : 0 ≤ (1 / (2 * t)) * ‖z (k + 1) - y k‖ ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left (show F (y k) - TauCeti.quadInfEnvelope F t (y k) ≤
      F (y k) - model k (z (k + 1)) by linarith) hβ0.le
    exact h1.trans hk
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a ha _
    by_cases hex : ∃ j < N - a, isDesc (a + j)
    · let j₀ : ℕ := Nat.find hex
      have hj₀_spec := Nat.find_spec hex
      have hnulls : ∀ j < j₀, ¬ isDesc (a + j) := fun j hj hd ↦
        Nat.find_min hex hj ⟨hj.trans hj₀_spec.1, hd⟩
      have hnull_le := hseq.null_step_count_le hM ht hβ0 hβ1 hlip hlb hnulls (hgap_pos a ha)
      have hya_eq : y (a + j₀) = y a := by
        have hconst : ∀ j ≤ j₀, y (a + j) = y a := fun j hj ↦ by
          induction j with
          | zero => simp
          | succ j ihj =>
            simpa [Nat.add_assoc] using
              ((hseq.2.2.1 (a + j)).2 (hnulls j (by omega))).trans (ihj (by omega))
        exact hconst j₀ le_rfl
      have hk1_gt : ε < F (y (a + j₀ + 1)) - Fstar := hgt (a + j₀ + 1) (by omega)
      have hstepΦ := bundlePotential_step_le hM hD ht hβ0 hβ1 (hε.trans hk1_gt)
        (by have := hseq.obj_succ_le ht hβ0.le (a + j₀); linarith)
        (hΔ_ub (a + j₀)) (hgap_pos (a + j₀) (by omega))
        (by have := hdesc_dec (a + j₀) hj₀_spec.2; linarith) (hgap_lb (a + j₀) (by omega))
      rw [hya_eq] at hstepΦ
      have hrec := ih (N - (a + j₀ + 1)) (by omega) (a + j₀ + 1) (by omega) rfl
      have hsplit : ((N - a : ℕ) : ℝ) = (j₀ : ℝ) + 1 + ((N - (a + j₀ + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show N - a = j₀ + 1 + (N - (a + j₀ + 1)) by omega)
      linarith
    · push Not at hex
      have hnull_le := hseq.null_step_count_le hM ht hβ0 hβ1 hlip hlb hex (hgap_pos a ha)
      have hya_eq : y N = y a := by
        have hconst : ∀ j ≤ N - a, y (a + j) = y a := fun j hj ↦ by
          induction j with
          | zero => simp
          | succ j ihj =>
            simpa [Nat.add_assoc] using
              ((hseq.2.2.1 (a + j)).2 (hex j (by omega))).trans (ihj (by omega))
        simpa [show a + (N - a) = N by omega] using hconst (N - a) le_rfl
      have hΦ0 : bundlePotential M D t β (F (y N) - Fstar) -
          bundlePotential M D t β (F (y a) - Fstar) = 0 := by rw [hya_eq, sub_self]
      have hε_lb :
          min (t * ε ^ 2 / (2 * D ^ 2)) (ε / 2) ≤ F (y a) - TauCeti.quadInfEnvelope F t (y a) := by
        refine le_trans ?_ (hgap_lb a ha)
        exact min_le_min (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (hgt a ha).le 2) ht.le)
          (by positivity)) (by linarith [hgt a ha])
      have hinv_le :
          1 / (F (y a) - TauCeti.quadInfEnvelope F t (y a)) ≤ 2 * D ^ 2 / (t * ε ^ 2) + 2 / ε := by
        rcases le_total (t * ε ^ 2 / (2 * D ^ 2)) (ε / 2) with hm | hm
        · rw [min_eq_left hm] at hε_lb
          have h1 := one_div_le_one_div_of_le (by positivity) hε_lb
          have h2 : 1 / (t * ε ^ 2 / (2 * D ^ 2)) = 2 * D ^ 2 / (t * ε ^ 2) := by
            field_simp [ht.ne', hε.ne', hD.ne']
          linarith [show 0 < 2 / ε by positivity]
        · rw [min_eq_right hm] at hε_lb
          have h1 := one_div_le_one_div_of_le (by positivity) hε_lb
          linarith [show 0 < 2 * D ^ 2 / (t * ε ^ 2) by positivity]
      have hmul := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 16 * t * M ^ 2 / (1 - β))
      have hl : 16 * t * M ^ 2 / ((1 - β) * (F (y a) - TauCeti.quadInfEnvelope F t (y a))) =
          (16 * t * M ^ 2 / (1 - β)) * (1 / (F (y a) - TauCeti.quadInfEnvelope F t (y a))) := by
        field_simp [h1β.ne', (hgap_pos a ha).ne']
      have hr : (16 * t * M ^ 2 / (1 - β)) * (2 * D ^ 2 / (t * ε ^ 2) + 2 / ε) =
          32 * M ^ 2 * D ^ 2 / ((1 - β) * ε ^ 2) + 32 * t * M ^ 2 / ((1 - β) * ε) := by
        field_simp [ht.ne', hε.ne', h1β.ne']; ring
      linarith

/-- Core complexity bound assuming explicit point-distance witnesses `‖y k - xStar‖ ≤ D` (`D > 0`,
`M > 0`). -/
private theorem exists_suboptimality_le_aux {F : E → ℝ} {Fstar M D t β ε : ℝ}
    {y z : ℕ → E} {model : ℕ → E → ℝ}
    (hseq : IsProximalBundleSeq F t β y z model) (hconv : ConvexOn ℝ Set.univ F)
    (hM : 0 < M) (hD : 0 < D) (ht : 0 < t) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (hlip : ∀ u v : E, |F u - F v| ≤ M * ‖u - v‖) (hlb : ∀ w : E, Fstar ≤ F w)
    (hdist : ∀ k : ℕ, ∃ xStar : E, F xStar = Fstar ∧ ‖y k - xStar‖ ≤ D) :
    ∃ k : ℕ,
      (k : ℝ) ≤
        256 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t * ε ^ 3) +
        32 * M ^ 2 * D ^ 2 / ((1 - β) * ε ^ 2) +
        160 * t * M ^ 2 / (β * (1 - β) * ε) +
        12 * D ^ 2 / (β * t * ε) +
        12 * M * D / (β * ε) + 5 ∧
      F (y k) - Fstar ≤ ε := by
  set B : ℝ :=
    256 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t * ε ^ 3) +
    32 * M ^ 2 * D ^ 2 / ((1 - β) * ε ^ 2) +
    160 * t * M ^ 2 / (β * (1 - β) * ε) +
    12 * D ^ 2 / (β * t * ε) +
    12 * M * D / (β * ε) + 5
  by_contra hnone; push Not at hnone
  let N : ℕ := Nat.floor B
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hBN : B < (N : ℝ) + 1 := Nat.lt_floor_add_one B
  have hgt : ∀ k ≤ N, ε < F (y k) - Fstar := fun k hk ↦
    hnone k ((Nat.cast_le.mpr hk).trans (Nat.floor_le hB_nn))
  have hN_le := bundlePotential_ind_le hseq hconv hM hD ht hβ0 hβ1 hε hlip hlb hdist hgt N 0
    (Nat.zero_le N) (Nat.sub_zero N)
  rw [Nat.sub_zero] at hN_le
  have hΦ0_nn : 0 ≤ bundlePotential M D t β (F (y 0) - Fstar) := by
    have h0 : 0 < F (y 0) - Fstar := hε.trans (hgt 0 (Nat.zero_le N))
    dsimp only [bundlePotential]; positivity
  have hΦN_le : bundlePotential M D t β (F (y N) - Fstar) ≤ bundlePotential M D t β ε := by
    have hΔN := hgt N le_rfl
    have h1 := one_div_le_one_div_of_le (pow_pos hε 3) (pow_le_pow_left₀ hε.le hΔN.le 3)
    have h2 := one_div_le_one_div_of_le hε hΔN.le
    dsimp only [bundlePotential]
    have hbound1 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 64 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t))
    have hbound2 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 64 * t * M ^ 2 / (β * (1 - β)) + 6 * D ^ 2 / (β * t) + 6 * M * D / β)
    linarith
  have hΦT_le := bundlePotential_total_le hM hD ht hβ0 hβ1 hε
  linarith


omit [InnerProductSpace ℝ E] in
private lemma suboptimality_zero_of_mul_le {F : E → ℝ} {Fstar M D ε : ℝ} {y₀ : E}
    (hM : 0 ≤ M) (hlip : ∀ u v : E, |F u - F v| ≤ M * ‖u - v‖)
    (hCne : {x : E | F x = Fstar}.Nonempty)
    (hdist : Metric.infDist y₀ {x : E | F x = Fstar} ≤ D) (hMD : M * D ≤ ε) :
    F y₀ - Fstar ≤ ε := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hlt : Metric.infDist y₀ {x : E | F x = Fstar} < D + δ / (M + 1) :=
    lt_of_le_of_lt hdist (by linarith [div_pos hδ (show 0 < M + 1 by positivity)])
  obtain ⟨xStar, hxF, hxD⟩ := (Metric.infDist_lt_iff hCne).mp hlt
  rw [dist_eq_norm] at hxD
  have h1 := (le_abs_self (F y₀ - F xStar)).trans (hlip y₀ xStar)
  rw [show F xStar = Fstar from hxF] at h1
  have h2 : M * ‖y₀ - xStar‖ ≤ M * (D + δ / (M + 1)) := mul_le_mul_of_nonneg_left hxD.le hM
  have h3 : M * (δ / (M + 1)) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < M + 1 by positivity)]; nlinarith
  linarith

/-- **Global non-asymptotic convergence of the general proximal bundle method**: for a convex,
`M`-Lipschitz function `F : E → ℝ` attaining its minimum `Fstar` on a nonempty set
`C = {x | F x = Fstar}`, if `(y, z, model)` is a proximal bundle sequence with `t > 0`,
`β ∈ (0, 1)`, and `Metric.infDist (y k) C ≤ D` for all `k`, then for every `ε > 0` there exists
`k : ℕ` achieving `F (y k) - Fstar ≤ ε` with explicit iteration bound. -/
theorem exists_suboptimality_le {F : E → ℝ} {Fstar M D t β ε : ℝ}
    {y z : ℕ → E} {model : ℕ → E → ℝ}
    (hseq : IsProximalBundleSeq F t β y z model)
    (hconv : ConvexOn ℝ Set.univ F)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (ht : 0 < t) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (hlip : ∀ u v : E, |F u - F v| ≤ M * ‖u - v‖)
    (hlb : ∀ w : E, Fstar ≤ F w)
    (hCne : {x : E | F x = Fstar}.Nonempty)
    (hdist : ∀ k : ℕ, Metric.infDist (y k) {x : E | F x = Fstar} ≤ D) :
    ∃ k : ℕ,
      (k : ℝ) ≤
        256 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t * ε ^ 3) +
        32 * M ^ 2 * D ^ 2 / ((1 - β) * ε ^ 2) +
        160 * t * M ^ 2 / (β * (1 - β) * ε) +
        12 * D ^ 2 / (β * t * ε) +
        12 * M * D / (β * ε) + 5 ∧
      F (y k) - Fstar ≤ ε := by
  by_cases hMD : M * D ≤ ε
  · exact ⟨0, by simp only [Nat.cast_zero]; positivity,
      suboptimality_zero_of_mul_le hM hlip hCne (hdist 0) hMD⟩
  · push Not at hMD
    have hMpos : 0 < M := by
      rcases eq_or_lt_of_le hM with rfl | hpos
      · exfalso; simp at hMD; linarith
      · exact hpos
    have hDpos : 0 < D := by
      rcases eq_or_lt_of_le hD with rfl | hpos
      · exfalso; simp at hMD; linarith
      · exact hpos
    let Bfn : ℝ → ℝ := fun r ↦
      256 * M ^ 2 * r ^ 4 / (3 * β * (1 - β) * t * ε ^ 3) +
      32 * M ^ 2 * r ^ 2 / ((1 - β) * ε ^ 2) +
      160 * t * M ^ 2 / (β * (1 - β) * ε) +
      12 * r ^ 2 / (β * t * ε) +
      12 * M * r / (β * ε) + 5
    have happrox : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, (k : ℝ) ≤ Bfn (D + δ) ∧ F (y k) - Fstar ≤ ε := by
      intro δ hδ
      refine hseq.exists_suboptimality_le_aux hconv hMpos (by linarith) ht hβ0 hβ1 hε hlip hlb
        fun k ↦ ?_
      have hlt : Metric.infDist (y k) {x : E | F x = Fstar} < D + δ :=
        lt_of_le_of_lt (hdist k) (by linarith)
      obtain ⟨xStar, hxF, hxD⟩ := (Metric.infDist_lt_iff hCne).mp hlt
      rw [dist_eq_norm] at hxD
      exact ⟨xStar, hxF, hxD.le⟩
    classical
    have hex : ∃ k : ℕ, F (y k) - Fstar ≤ ε := by
      obtain ⟨k, _, hk⟩ := happrox 1 zero_lt_one
      exact ⟨k, hk⟩
    let kStar : ℕ := Nat.find hex
    have hkStar_opt : F (y kStar) - Fstar ≤ ε := Nat.find_spec hex
    refine ⟨kStar, ?_, hkStar_opt⟩
    have hle_all : ∀ δ : ℝ, 0 < δ → (kStar : ℝ) ≤ Bfn (D + δ) := fun δ hδ ↦ by
      obtain ⟨k, hkB, hkopt⟩ := happrox δ hδ
      exact (Nat.cast_le.mpr (Nat.find_min' hex hkopt)).trans hkB
    have hcont : ContinuousAt Bfn D := by
      dsimp only [Bfn]; fun_prop
    have htend : Tendsto (fun n : ℕ ↦ Bfn (D + 1 / ((n : ℝ) + 1))) atTop (𝓝 (Bfn D)) := by
      have harg : Tendsto (fun n : ℕ ↦ D + 1 / ((n : ℝ) + 1)) atTop (𝓝 (D + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at harg
      exact hcont.tendsto.comp harg
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hle_all _ (by positivity))

/-- **Díaz–Grimmer $O(12 M^2 D^4 / (\beta(1-\beta) t \varepsilon^3))$ complexity bound** in the
small-tolerance regime `t * ε ≤ D ^ 2`: for every `ε > 0` with `t * ε ≤ D ^ 2`, there exists
`k : ℕ` with `(k : ℝ) ≤ 26 * (12 * M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3))` and
`F (y k) - Fstar ≤ ε`. -/
theorem exists_suboptimality_le_of_mul_le_sq {F : E → ℝ} {Fstar M D t β ε : ℝ}
    {y z : ℕ → E} {model : ℕ → E → ℝ}
    (hseq : IsProximalBundleSeq F t β y z model)
    (hconv : ConvexOn ℝ Set.univ F)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (ht : 0 < t) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (hregime : t * ε ≤ D ^ 2)
    (hlip : ∀ u v : E, |F u - F v| ≤ M * ‖u - v‖)
    (hlb : ∀ w : E, Fstar ≤ F w)
    (hCne : {x : E | F x = Fstar}.Nonempty)
    (hdist : ∀ k : ℕ, Metric.infDist (y k) {x : E | F x = Fstar} ≤ D) :
    ∃ k : ℕ,
      (k : ℝ) ≤ 26 * (12 * M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3)) ∧
      F (y k) - Fstar ≤ ε := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  by_cases hMD : M * D ≤ ε
  · exact ⟨0, by simp only [Nat.cast_zero]; positivity,
      suboptimality_zero_of_mul_le hM hlip hCne (hdist 0) hMD⟩
  · push Not at hMD
    obtain ⟨k, hkB, hkopt⟩ :=
      hseq.exists_suboptimality_le hconv hM hD ht hβ0 hβ1 hε hlip hlb hCne hdist
    refine ⟨k, hkB.trans ?_, hkopt⟩
    set Q : ℝ := M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3)
    have hdenom : 0 < β * (1 - β) * t * ε ^ 3 := by positivity
    have hεMD : ε ^ 2 ≤ M ^ 2 * D ^ 2 := by
      have : ε ^ 2 ≤ (M * D) ^ 2 := pow_le_pow_left₀ hε.le hMD.le 2
      linarith [mul_pow M D 2]
    have htεD : t ^ 2 * ε ^ 2 ≤ D ^ 4 := by
      have : (t * ε) ^ 2 ≤ (D ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hregime 2
      nlinarith
    have hβ1β : β * (1 - β) ≤ 1 := by nlinarith
    have h1 : 256 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t * ε ^ 3) ≤ 86 * Q := by
      have heq : 256 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t * ε ^ 3) = (256 / 3) * Q := by
        dsimp only [Q]; field_simp [hβ0.ne', h1β.ne', ht.ne', hε.ne']
      have hQ : 0 ≤ Q := by positivity
      linarith
    have h2 : 32 * M ^ 2 * D ^ 2 / ((1 - β) * ε ^ 2) ≤ 32 * Q := by
      dsimp only [Q]
      rw [show 32 * (M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3)) =
        32 * M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3) by ring,
        div_le_div_iff₀ (by positivity) hdenom]
      have hbtε : β * t * ε ≤ D ^ 2 := by nlinarith
      nlinarith [show 0 ≤ M ^ 2 * D ^ 2 * ((1 - β) * ε ^ 2) by positivity]
    have h3 : 160 * t * M ^ 2 / (β * (1 - β) * ε) ≤ 160 * Q := by
      dsimp only [Q]
      rw [show 160 * (M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3)) =
        160 * M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3) by ring,
        div_le_div_iff₀ (by positivity) hdenom]
      nlinarith [show 0 ≤ 160 * M ^ 2 * (β * (1 - β) * ε) by positivity]
    have h4 : 12 * D ^ 2 / (β * t * ε) ≤ 12 * Q := by
      dsimp only [Q]
      rw [show 12 * (M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3)) =
        12 * M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3) by ring,
        div_le_div_iff₀ (by positivity) hdenom]
      have hle : (1 - β) * ε ^ 2 ≤ M ^ 2 * D ^ 2 := by nlinarith
      nlinarith [show 0 ≤ 12 * D ^ 2 * (β * t * ε) by positivity]
    have h5 : 12 * M * D / (β * ε) ≤ 12 * Q := by
      dsimp only [Q]
      rw [show 12 * (M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3)) =
        12 * M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3) by ring,
        div_le_div_iff₀ (by positivity) hdenom]
      have h1' : (1 - β) * (t * ε) ≤ D ^ 2 := by have h0 : 0 < t * ε := mul_pos ht hε; nlinarith
      have hle : (1 - β) * (t * ε) * ε ≤ D ^ 2 * (M * D) :=
        mul_le_mul h1' hMD.le hε.le (sq_nonneg D)
      nlinarith [show 0 ≤ 12 * M * D * (β * ε) by positivity]
    have h6 : (5 : ℝ) ≤ 5 * Q := by
      have h1Q : 1 ≤ Q := by
        dsimp only [Q]
        rw [one_le_div hdenom]
        have h1' : β * (1 - β) * (t * ε) ≤ D ^ 2 :=
          (mul_le_mul_of_nonneg_right hβ1β (mul_pos ht hε).le).trans (by simpa using hregime)
        have h2' : β * (1 - β) * (t * ε) * ε ^ 2 ≤ D ^ 2 * (M ^ 2 * D ^ 2) :=
          mul_le_mul h1' hεMD (sq_nonneg ε) (sq_nonneg D)
        linarith [show β * (1 - β) * t * ε ^ 3 = β * (1 - β) * (t * ε) * ε ^ 2 by ring,
          show M ^ 2 * D ^ 4 = D ^ 2 * (M ^ 2 * D ^ 2) by ring]
      linarith
    have htot : 26 * (12 * M ^ 2 * D ^ 4 / (β * (1 - β) * t * ε ^ 3)) = 312 * Q := by
      dsimp only [Q]; ring
    linarith

/-- **Asymptotic $O(1/\varepsilon^3)$ complexity bound**: for fixed problem parameters with
`0 ≤ M`, `0 ≤ D`, `0 < t`, `0 < β < 1`, there exists `C > 0` depending only on `(M, D, β, t)`
such that for all `ε ∈ (0, 1]` there exists `k : ℕ` with `(k : ℝ) ≤ C / ε ^ 3` and
`F (y k) - Fstar ≤ ε`. -/
theorem exists_suboptimality_le_eventually {F : E → ℝ} {Fstar M D t β : ℝ}
    {y z : ℕ → E} {model : ℕ → E → ℝ}
    (hseq : IsProximalBundleSeq F t β y z model)
    (hconv : ConvexOn ℝ Set.univ F)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (ht : 0 < t) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlip : ∀ u v : E, |F u - F v| ≤ M * ‖u - v‖)
    (hlb : ∀ w : E, Fstar ≤ F w)
    (hCne : {x : E | F x = Fstar}.Nonempty)
    (hdist : ∀ k : ℕ, Metric.infDist (y k) {x : E | F x = Fstar} ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ k : ℕ, (k : ℝ) ≤ C / ε ^ 3 ∧ F (y k) - Fstar ≤ ε := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  refine ⟨256 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t) +
      32 * M ^ 2 * D ^ 2 / (1 - β) + 160 * t * M ^ 2 / (β * (1 - β)) +
      12 * D ^ 2 / (β * t) + 12 * M * D / β + 5, by positivity,
    fun ε hε0 hε1 ↦ ?_⟩
  obtain ⟨k, hkB, hkopt⟩ :=
    hseq.exists_suboptimality_le hconv hM hD ht hβ0 hβ1 hε0 hlip hlb hCne hdist
  refine ⟨k, hkB.trans ?_, hkopt⟩
  have hε2 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hε1' : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
  have hε0' : ε ^ 3 ≤ 1 := by nlinarith [sq_nonneg ε]
  have hinv2 : 1 / ε ^ 2 ≤ 1 / ε ^ 3 := one_div_le_one_div_of_le (pow_pos hε0 3) hε2
  have hinv1 : 1 / ε ≤ 1 / ε ^ 3 := one_div_le_one_div_of_le (pow_pos hε0 3) hε1'
  have hinv0 : (1 : ℝ) ≤ 1 / ε ^ 3 := (one_le_div (pow_pos hε0 3)).mpr hε0'
  have hrw :
      (256 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t) +
        32 * M ^ 2 * D ^ 2 / (1 - β) + 160 * t * M ^ 2 / (β * (1 - β)) +
        12 * D ^ 2 / (β * t) + 12 * M * D / β + 5) / ε ^ 3 =
      256 * M ^ 2 * D ^ 4 / (3 * β * (1 - β) * t * ε ^ 3) +
      (32 * M ^ 2 * D ^ 2 / (1 - β)) * (1 / ε ^ 3) +
      (160 * t * M ^ 2 / (β * (1 - β))) * (1 / ε ^ 3) +
      (12 * D ^ 2 / (β * t)) * (1 / ε ^ 3) +
      (12 * M * D / β) * (1 / ε ^ 3) + 5 * (1 / ε ^ 3) := by
    field_simp [hβ0.ne', h1β.ne', ht.ne', hε0.ne']
  rw [hrw]
  have ha : 32 * M ^ 2 * D ^ 2 / ((1 - β) * ε ^ 2) =
      (32 * M ^ 2 * D ^ 2 / (1 - β)) * (1 / ε ^ 2) := by field_simp [h1β.ne', hε0.ne']
  have hb : 160 * t * M ^ 2 / (β * (1 - β) * ε) =
      (160 * t * M ^ 2 / (β * (1 - β))) * (1 / ε) := by field_simp [hβ0.ne', h1β.ne', hε0.ne']
  have hc : 12 * D ^ 2 / (β * t * ε) = (12 * D ^ 2 / (β * t)) * (1 / ε) := by
    field_simp [hβ0.ne', ht.ne', hε0.ne']
  have hd : 12 * M * D / (β * ε) = (12 * M * D / β) * (1 / ε) := by
    field_simp [hβ0.ne', hε0.ne']
  rw [ha, hb, hc, hd]
  linarith [mul_le_mul_of_nonneg_left hinv2 (show 0 ≤ 32 * M ^ 2 * D ^ 2 / (1 - β) by positivity),
    mul_le_mul_of_nonneg_left hinv1 (show 0 ≤ 160 * t * M ^ 2 / (β * (1 - β)) by positivity),
    mul_le_mul_of_nonneg_left hinv1 (show 0 ≤ 12 * D ^ 2 / (β * t) by positivity),
    mul_le_mul_of_nonneg_left hinv1 (show 0 ≤ 12 * M * D / β by positivity),
    mul_le_mul_of_nonneg_left hinv0 (show (0 : ℝ) ≤ 5 by norm_num)]

end IsProximalBundleSeq

end ProximalBundleSeq

/-! ### Non-vacuity witness on `ℝ` -/

section ConcreteWitness

private lemma convexOn_abs_real : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x|) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)⟩

/-- Nontrivial intended-domain witness: for the nonsmooth convex `1`-Lipschitz objective
$F(x) = \lvert x \rvert$ on $\mathbb{R}$ with $t = 1$, $\beta = 1/2$, initial center $y_0 = 1$,
and cutting-plane model $F_0(x) = x$ followed by $F_{k+1}(x) = \lvert x \rvert$, the sequence
$y_0 = 1, y_{k+1} = 0$ and $z_{k+1} = 0$ satisfies `PaperLib.Optimization.IsProximalBundleSeq`,
attains the global minimum $0$ in one step, and has uniform distance bound $D = 1$. -/
theorem exists_isProximalBundleSeq_abs_real :
    ∃ y z : ℕ → ℝ, ∃ model : ℕ → ℝ → ℝ,
      IsProximalBundleSeq (fun x : ℝ ↦ |x|) 1 (1 / 2) y z model ∧
      y 0 = 1 ∧ y 1 = 0 ∧
      (∀ k : ℕ, Metric.infDist (y k) {x : ℝ | |x| = 0} ≤ 1) := by
  let y : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let z : ℕ → ℝ := fun _ ↦ 0
  let model : ℕ → ℝ → ℝ := fun k x ↦ if k = 0 then x else |x|
  refine ⟨y, z, model, ?_, rfl, rfl, fun k ↦ ?_⟩
  · refine ⟨fun k ↦ ?_, fun k w ↦ ?_, fun k ↦ ?_, fun k w ↦ ?_, fun k ↦ ?_, fun k w ↦ ?_⟩
    · cases k with
      | zero => exact convexOn_id convex_univ
      | succ _ => exact convexOn_abs_real
    · cases k with
      | zero =>
        simp only [y, z, model, ↓reduceIte, zero_sub, norm_neg, Real.norm_eq_abs, abs_one]
        norm_num
        nlinarith [sq_nonneg w]
      | succ _ =>
        simp only [y, z, model, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          abs_zero, sub_self, norm_zero, Real.norm_eq_abs, sq_abs]
        norm_num
        nlinarith [abs_nonneg w, sq_nonneg w]
    · cases k with
      | zero =>
        simp only [y, z, model, ↓reduceIte, abs_one, abs_zero, sub_zero, Nat.add_eq_zero_iff,
          one_ne_zero, and_false]
        exact ⟨fun _ ↦ trivial, fun h ↦ absurd (by norm_num) h⟩
      | succ _ =>
        simp only [y, z, model, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          abs_zero, sub_self, mul_zero]
        exact ⟨fun _ ↦ trivial, fun h ↦ absurd le_rfl h⟩
    · cases k with
      | zero => simpa [model] using le_abs_self w
      | succ _ => simp [model]
    · refine ⟨0, fun w ↦ ?_, fun w ↦ ?_⟩
      · simp [z, abs_nonneg w]
      · simp [z, model, abs_nonneg w]
    · cases k with
      | zero =>
        simp only [y, z, model, ↓reduceIte, sub_zero, one_div, inv_one, one_smul,
          RCLike.inner_apply, conj_trivial, mul_one, zero_add, one_ne_zero]
        exact le_abs_self w
      | succ _ =>
        simp only [y, z, model, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          abs_zero, sub_self, smul_zero, inner_zero_left, add_zero]
        exact abs_nonneg w
  · have hmem0 : (0 : ℝ) ∈ {x : ℝ | |x| = 0} := by simp
    have hle : Metric.infDist (y k) {x : ℝ | |x| = 0} ≤ dist (y k) 0 :=
      Metric.infDist_le_dist_of_mem hmem0
    cases k with
    | zero =>
      have hd : dist (y 0) 0 = 1 := by simp [y]
      linarith
    | succ k =>
      have hd : dist (y (k + 1)) 0 = 0 := by simp [y]
      linarith

end ConcreteWitness

end PaperLib.Optimization
