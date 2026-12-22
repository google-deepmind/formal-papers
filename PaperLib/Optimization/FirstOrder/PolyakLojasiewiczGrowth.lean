/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.RestartedFastGradient
public import PaperLib.Optimization.FirstOrder.Smoothness

import PaperLib.Optimization.Minimax.InexactDescent
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Polyak–Łojasiewicz Modulus Bounds, Bounded-Gradient Rigidity, and Quadratic Growth

Coordinate-free geometric and regularity consequences of the Polyak–Łojasiewicz gradient dominance
inequality (`TauCeti.IsPolyakLojasiewicz`) for Fréchet differentiable and `L`-smooth potentials
(`TauCeti.HasLipschitzGrad`) on real inner product spaces, proved under standard Lean axioms:

1. **Stationarity equivalence, self-bounding gradient, and modulus bound (`μ ≤ L`)**: critical
   points coincide with global minimizers attaining `fStar`
   (`apply_eq_iff_grad_eq_zero_of_hasFDerivAt`, `grad_eq_zero_iff_eq_of_isPolyakLojasiewicz`),
   global lower bounds yield `‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar)`
   (`norm_grad_sq_le_two_mul_sub_of_lowerBound`), and any nonconstant `L`-smooth Polyak–Łojasiewicz
   potential satisfies `μ ≤ L` (`le_of_isPolyakLojasiewicz_of_exists_ne`,
   `le_of_isPolyakLojasiewicz_of_ne`).
2. **Zero-smoothness and bounded-gradient rigidity**: if `L = 0` or `‖g x‖ ≤ B` uniformly on `E`,
   any `L`-smooth Polyak–Łojasiewicz function is identically equal to `fStar`
   (`eq_of_isPolyakLojasiewicz_of_lipschitz_zero`, `eq_of_isPolyakLojasiewicz_of_norm_grad_le`).
3. **Hilbert quadratic distance growth and error bound (`Karimi–Nutini–Schmidt`)**: on complete
   inner product spaces, Ekeland's variational principle applied to `√(f x - fStar)` on sublevel
   sets `{z | f z ≤ c}` yields `{z | f z = fStar}.Nonempty`,
   `(μ / 2) * Metric.infDist x {z | f z = fStar} ^ 2 ≤ f x - fStar`, and
   `Metric.infDist x {z | f z = fStar} ≤ ‖g x‖ / μ` without requiring smoothness. On proper spaces
   this gives `HasQuadraticGrowthOn f Set.univ μ`, with convex converse modulus `μ / 4`.
4. **Sharpness counterexample**: `x ↦ x ^ 4 / 4` fails `IsPolyakLojasiewicz μ fStar` for all
   `μ, fStar : ℝ`.

## Main declarations

* `Optimization.apply_eq_iff_grad_eq_zero_of_hasFDerivAt`,
  `Optimization.grad_eq_zero_iff_eq_of_isPolyakLojasiewicz`,
  `Optimization.norm_grad_sq_le_two_mul_sub_of_lowerBound`,
  `Optimization.le_of_isPolyakLojasiewicz_of_exists_ne`,
  `Optimization.le_of_isPolyakLojasiewicz_of_ne`,
  `Optimization.eq_of_isPolyakLojasiewicz_of_lipschitz_zero`,
  `Optimization.eq_of_isPolyakLojasiewicz_of_norm_grad_le`.
* `Optimization.nonempty_minimizers_sublevel_of_hasFDerivAt`,
  `Optimization.sqrt_mul_infDist_le_sqrt_sub_on_sublevel`,
  `Optimization.half_mul_infDist_minimizers_sq_le_on_sublevel`,
  `Optimization.nonempty_minimizers_of_hasFDerivAt`,
  `Optimization.half_mul_infDist_minimizers_sq_le_of_hasFDerivAt`,
  `Optimization.infDist_minimizers_le_of_hasFDerivAt`,
  `Optimization.half_mul_infDist_minimizers_sq_le_of_isPolyakLojasiewicz`,
  `Optimization.infDist_minimizers_le_of_isPolyakLojasiewicz`,
  `Optimization.exists_isMinOn_norm_sub_sq_le_of_isPolyakLojasiewicz`,
  `Optimization.hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz`,
  `Optimization.isPolyakLojasiewicz_of_convexOn_of_hasQuadraticGrowthOn`.
* `Optimization.not_isPolyakLojasiewicz_quartic`.

## References

* Zhishuai Guo, Yan Yan, Zhuoning Yuan, Tianbao Yang, *Fast Objective & Duality Gap Convergence
  for Non-Convex Strongly-Concave Min-Max Problems with PL Condition*, arXiv:2006.06889 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimization

open PaperLib.Optimization (HasQuadraticGrowthOn)

/-! ### Stationarity, `μ ≤ L` modulus bound, and bounded-gradient rigidity -/

section ModulusAndRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Under `IsPolyakLojasiewicz μ fStar f g` and Fréchet differentiability of `f` with gradient
field `g`, a point `x : E` achieves `f x = fStar` if and only if `g x = 0`. -/
theorem apply_eq_iff_grad_eq_zero_of_hasFDerivAt {μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (x : E) :
    f x = fStar ↔ g x = 0 := by
  refine ⟨fun hx ↦ ?_, hpl.apply_eq_of_eq_zero⟩
  have hloc : IsLocalMin f x :=
    Filter.Eventually.of_forall fun y ↦ hx.symm ▸ hpl.le_apply y
  have hf0 := IsLocalMin.hasFDerivAt_eq_zero hloc (hd x)
  exact innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)

/-- For an `L`-smooth function satisfying `IsPolyakLojasiewicz μ fStar f g`, a point `x : E` has
vanishing gradient `g x = 0` if and only if it attains the optimal value `f x = fStar`. -/
theorem grad_eq_zero_iff_eq_of_isPolyakLojasiewicz {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) : g x = 0 ↔ f x = fStar :=
  (apply_eq_iff_grad_eq_zero_of_hasFDerivAt hpl hs.hasFDerivAt x).symm

/-- Self-bounding gradient inequality `‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar)` for any `L`-smooth
function bounded below by `fStar` on a real inner-product space (valid for all `L ≥ 0`). -/
theorem norm_grad_sq_le_two_mul_sub_of_lowerBound {L fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hlb : ∀ y : E, fStar ≤ f y) (x : E) :
    ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
  rcases hs.nonneg.eq_or_lt with hL0 | hLpos
  · have hg0 : ‖g x‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖g x‖ ^ 2 := sq_pos_of_ne_zero hne
      let t : ℝ := (f x - fStar) / ‖g x‖ ^ 2 + 1
      have hdesc := hs.apply_le_add_inner_add_div_norm_sq x (x - t • g x)
      rw [sub_sub_cancel_left, ← hL0, zero_div, zero_mul, add_zero, inner_neg_right,
        inner_smul_right, real_inner_self_eq_norm_sq] at hdesc
      have hmul : t * ‖g x‖ ^ 2 = f x - fStar + ‖g x‖ ^ 2 := by
        dsimp [t]; field_simp [hpos.ne']
      linarith [hlb (x - t • g x)]
    simp [hg0, ← hL0]
  · have hdesc := hs.apply_le_add_inner_add_div_norm_sq x (x - L⁻¹ • g x)
    rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le), mul_pow] at hdesc
    have halg : -(L⁻¹ * ‖g x‖ ^ 2) + L / 2 * (L⁻¹ ^ 2 * ‖g x‖ ^ 2) =
        -(‖g x‖ ^ 2 / (2 * L)) := by
      field_simp [hLpos.ne']; ring
    have hdiv : ‖g x‖ ^ 2 / (2 * L) ≤ f x - fStar := by linarith [hlb (x - L⁻¹ • g x)]
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * L)).mp hdiv]

/-- **Polyak–Łojasiewicz modulus bound (`μ ≤ L`).** If `(f, g)` is `L`-smooth, satisfies
`IsPolyakLojasiewicz μ fStar f g`, and is not identically equal to `fStar`, then `μ ≤ L`. -/
theorem le_of_isPolyakLojasiewicz_of_exists_ne {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hne : ∃ x : E, f x ≠ fStar) :
    μ ≤ L := by
  obtain ⟨x, hx⟩ := hne
  have hpos : 0 < f x - fStar := sub_pos.2 (lt_of_le_of_ne (hpl.le_apply x) hx.symm)
  have hlow : 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2 := hpl.two_mul_sub_le_norm_sq x
  have hupp : ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) :=
    norm_grad_sq_le_two_mul_sub_of_lowerBound hs hpl.le_apply x
  linarith [le_of_mul_le_mul_right (hlow.trans hupp) hpos]

/-- **Polyak–Łojasiewicz modulus bound (`μ ≤ L`).** If `(f, g)` is `L`-smooth, satisfies
`IsPolyakLojasiewicz μ fStar f g`, attains `fStar` at some `xStar : E`, and is not identically
equal to `fStar`, then `μ ≤ L`. -/
theorem le_of_isPolyakLojasiewicz_of_ne {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    {xStar : E} (hmin : f xStar = fStar) (hne : ∃ x : E, f x ≠ fStar) :
    μ ≤ L := by
  obtain ⟨x, hx⟩ := hne
  have hmin_on : IsMinOn f univ xStar := fun y _ ↦ hmin ▸ hpl.le_apply y
  have hpos : 0 < f x - fStar := sub_pos.2 (lt_of_le_of_ne (hpl.le_apply x) hx.symm)
  have hlow : 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2 := hpl.two_mul_sub_le_norm_sq x
  have hupp : ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
    simpa only [hmin] using hs.norm_grad_sq_le_two_mul_sub_of_isMin hmin_on x
  linarith [le_of_mul_le_mul_right (hlow.trans hupp) hpos]

/-- **Zero-smoothness rigidity under Polyak–Łojasiewicz.** If `(f, g)` is `0`-smooth (`L = 0`) and
satisfies `IsPolyakLojasiewicz μ fStar f g`, then `f x = fStar` for all `x : E`. -/
theorem eq_of_isPolyakLojasiewicz_of_lipschitz_zero {μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad 0 f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) :
    ∀ x : E, f x = fStar := by
  have hg_const : ∀ y : E, g y = g 0 := fun y ↦ by
    have hlip := hs.lipschitz y 0
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip
  have hg0 : g 0 = 0 := by
    by_contra hne
    have hgnorm : 0 < ‖g 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
    let t : ℝ := -((f 0 - fStar + 1) / ‖g 0‖ ^ 2)
    have hsand := hs.abs_sub_sub_inner_le 0 (t • g 0)
    rw [zero_div, zero_mul] at hsand
    have h1 : f (t • g 0) - f 0 = ⟪g 0, t • g 0 - 0⟫ :=
      sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hsand (abs_nonneg _)))
    rw [sub_zero, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have ht_mul : t * ‖g 0‖ ^ 2 = -(f 0 - fStar + 1) := by
      dsimp only [t]; rw [neg_mul, div_mul_cancel₀ _ hgnorm.ne']
    linarith [hpl.le_apply (t • g 0)]
  exact fun x ↦ hpl.apply_eq_of_eq_zero ((hg_const x).trans hg0)

/-- **Bounded-gradient rigidity under Polyak–Łojasiewicz.** If `(f, g)` is `L`-smooth (`0 < L`),
satisfies `IsPolyakLojasiewicz μ fStar f g`, and has uniformly bounded gradient norm
`∀ x, ‖g x‖ ≤ B`, then `f` is identically equal to `fStar`. -/
theorem eq_of_isPolyakLojasiewicz_of_norm_grad_le {L μ fStar B : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hL : 0 < L) (hB : ∀ x : E, ‖g x‖ ≤ B) :
    ∀ x : E, f x = fStar := by
  intro x
  have hB_nonneg : 0 ≤ B := (norm_nonneg (g x)).trans (hB x)
  have hLne : L ≠ 0 := hL.ne'
  have hcoef : L⁻¹ * (2 - L⁻¹ * L) / 2 = (2 * L)⁻¹ := by field_simp; ring
  let u : ℕ → E := fun n ↦ (fun z ↦ z + L⁻¹ • g z)^[n] x
  have hu_succ : ∀ k : ℕ, u (k + 1) = u k + L⁻¹ • g (u k) := fun k ↦
    Function.iterate_succ_apply' (fun z ↦ z + L⁻¹ • g z) k x
  have hmono : ∀ k : ℕ, f x ≤ f (u k) := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hasc := exact_ascent_step_ge hs L⁻¹ (u k)
      rw [← hu_succ k, hcoef] at hasc
      linarith [show 0 ≤ (2 * L)⁻¹ * ‖g (u k)‖ ^ 2 by positivity]
  by_contra hne
  have hgap_pos : 0 < f x - fStar := sub_pos.2 (lt_of_le_of_ne (hpl.le_apply x) (Ne.symm hne))
  have hc_pos : 0 < μ / L * (f x - fStar) := by have := hpl.pos; positivity
  have hbound : ∀ N : ℕ, (N : ℝ) * (μ / L * (f x - fStar)) ≤ B ^ 2 / (2 * μ) := fun N ↦ by
    have hsum := sum_norm_grad_sq_le_of_ascent hs L⁻¹ (u := u) (T := N) (fun k _ ↦ hu_succ k)
    rw [hcoef] at hsum
    have hsum_low : (N : ℝ) * (2 * μ * (f x - fStar)) ≤ ∑ k ∈ range N, ‖g (u k)‖ ^ 2 := by
      calc (N : ℝ) * (2 * μ * (f x - fStar))
          = ∑ _k ∈ range N, 2 * μ * (f x - fStar) := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ range N, ‖g (u k)‖ ^ 2 := sum_le_sum fun k _ ↦
              (mul_le_mul_of_nonneg_left (sub_le_sub_right (hmono k) fStar)
                (by linarith [hpl.pos])).trans (hpl.two_mul_sub_le_norm_sq (u k))
    have hf_upp : f (u N) - fStar ≤ B ^ 2 / (2 * μ) := by
      have hBsq : ‖g (u N)‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB (u N)) 2
      exact (le_div_iff₀ (mul_pos two_pos hpl.pos)).2
        (by linarith [hpl.two_mul_sub_le_norm_sq (u N)])
    have h1 : (2 * L)⁻¹ * ((N : ℝ) * (2 * μ * (f x - fStar))) ≤ f (u N) - f x :=
      (mul_le_mul_of_nonneg_left hsum_low (by positivity)).trans hsum
    have h2 : (2 * L)⁻¹ * ((N : ℝ) * (2 * μ * (f x - fStar))) =
        (N : ℝ) * (μ / L * (f x - fStar)) := by field_simp
    linarith [sub_le_sub_left (hpl.le_apply x) (f (u N))]
  obtain ⟨N, hN⟩ := exists_nat_gt ((B ^ 2 / (2 * μ)) / (μ / L * (f x - fStar)))
  linarith [hbound N, (div_lt_iff₀ hc_pos).1 hN]

end ModulusAndRigidity

/-! ### Variational Łojasiewicz quadratic growth and metric error bound -/

section HilbertErrorBound

/-- Ekeland variational sublevel-set lemma: on a complete real inner product space `E`, if `f` has
Riesz gradient `g` everywhere and satisfies the `μ`-Polyak–Łojasiewicz inequality on `{z | f z ≤ c}`
relative to `fStar`, then for any `ε ∈ (0, √(μ / 2))` and `x` with `f x ≤ c`, there exists
`y : E` with `f y = fStar` and `ε * dist x y ≤ √(f x - fStar)`. -/
private lemma exists_apply_eq_and_mul_dist_le_sqrt_sublevel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ fStar c : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ)
    (hpl : ∀ z : E, f z ≤ c → fStar ≤ f z ∧ 2 * μ * (f z - fStar) ≤ ‖g z‖ ^ 2)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < Real.sqrt (μ / 2)) {x : E} (hx : f x ≤ c) :
    ∃ y : E, f y = fStar ∧ ε * dist x y ≤ Real.sqrt (f x - fStar) := by
  let S : Set E := {z : E | f z ≤ c}
  have hf_cont : Continuous f := Differentiable.continuous fun z ↦ (hd z).differentiableAt
  have hS_closed : IsClosed S := isClosed_le hf_cont continuous_const
  have : CompleteSpace S := hS_closed.completeSpace_coe
  let φ : S → ℝ := fun z ↦ Real.sqrt (f z - fStar)
  have hφ_lsc : LowerSemicontinuous φ :=
    (Real.continuous_sqrt.comp
      ((hf_cont.comp continuous_subtypeVal).sub continuous_const)).lowerSemicontinuous
  have hφ_bdd : BddBelow (range φ) := ⟨0, by rintro _ ⟨z, rfl⟩; exact Real.sqrt_nonneg _⟩
  obtain ⟨y, hle, hlt⟩ := hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hε₀ ⟨x, hx⟩
  have hfy : f y.val = fStar := by
    by_contra hne
    have hyS : f y.val ≤ c := y.property
    have hpos : 0 < f y.val - fStar :=
      sub_pos.mpr (lt_of_le_of_ne (hpl y.val hyS).1 (Ne.symm hne))
    have hdom : 2 * μ * (f y.val - fStar) ≤ ‖g y.val‖ ^ 2 := (hpl y.val hyS).2
    have hgnz_sq : 0 < ‖g y.val‖ ^ 2 :=
      lt_of_lt_of_le (mul_pos (mul_pos two_pos hμ) hpos) hdom
    have hg_pos : 0 < ‖g y.val‖ := by nlinarith [norm_nonneg (g y.val)]
    have hg_ne : ‖g y.val‖ ≠ 0 := hg_pos.ne'
    let u : E := -((‖g y.val‖)⁻¹ • g y.val)
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hg_ne]
    have hline : HasDerivAt (fun t : ℝ ↦ y.val + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y.val
    have hf_comp : HasDerivAt (fun t : ℝ ↦ f (y.val + t • u)) (-‖g y.val‖) 0 := by
      have hy0 : HasFDerivAt f (innerSL ℝ (g y.val)) (y.val + (0 : ℝ) • u) := by
          simpa using hd y.val
      have hcomp := hy0.comp_hasDerivAt 0 hline
      have hinn : innerSL ℝ (g y.val) u = -‖g y.val‖ := by
        simp only [u, innerSL_apply_apply, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp
      exact hinn ▸ hcomp
    have hf_line : HasDerivAt (fun t : ℝ ↦ f (y.val + t • u) - fStar) (-‖g y.val‖) 0 :=
      hf_comp.sub_const fStar
    have hφ_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (f (y.val + t • u) - fStar))
        (-‖g y.val‖ / (2 * Real.sqrt (f y.val - fStar))) 0 := by
      have hsub0 : f (y.val + (0 : ℝ) • u) - fStar ≠ 0 := by simpa using hpos.ne'
      simpa using hf_line.sqrt hsub0
    have hdenom_pos : 0 < 2 * Real.sqrt (f y.val - fStar) :=
      mul_pos two_pos (Real.sqrt_pos.mpr hpos)
    have hsqrt_le : Real.sqrt (μ / 2) * (2 * Real.sqrt (f y.val - fStar)) ≤ ‖g y.val‖ := by
      have hsq_eq : (Real.sqrt (μ / 2) * (2 * Real.sqrt (f y.val - fStar))) ^ 2 =
          2 * μ * (f y.val - fStar) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (half_pos hμ).le, Real.sq_sqrt hpos.le]
        ring
      have hnonneg : 0 ≤ Real.sqrt (μ / 2) * (2 * Real.sqrt (f y.val - fStar)) :=
        mul_nonneg (Real.sqrt_nonneg _) hdenom_pos.le
      nlinarith [norm_nonneg (g y.val)]
    have hderiv_lt : -‖g y.val‖ / (2 * Real.sqrt (f y.val - fStar)) < -ε := by
      rw [div_lt_iff₀ hdenom_pos]
      nlinarith
    have hev_f : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ • (f (y.val + (0 + t) • u) - f (y.val + (0 : ℝ) • u)) ∈ Iio (0 : ℝ) :=
      hf_comp.tendsto_slope_zero_right.eventually (Iio_mem_nhds (neg_lt_zero.mpr hg_pos))
    have hev_φ : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ • (Real.sqrt (f (y.val + (0 + t) • u) - fStar) -
          Real.sqrt (f (y.val + (0 : ℝ) • u) - fStar)) ∈ Iio (-ε) :=
      hφ_deriv.tendsto_slope_zero_right.eventually (Iio_mem_nhds hderiv_lt)
    have hev := hev_f.and hev_φ
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ_pos
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self hδ_pos
    obtain ⟨hf_slope, hφ_slope⟩ := hδ ht_dist ht_pos
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, Set.mem_Iio] at hf_slope hφ_slope
    have hf_sub : f (y.val + t • u) < f y.val := by
      have hm := mul_lt_mul_of_pos_left hf_slope ht_pos
      rw [mul_inv_cancel_left₀ ht_pos.ne', mul_zero] at hm
      linarith
    let z : S := ⟨y.val + t • u, hf_sub.le.trans hyS⟩
    have hstep_lt : φ z + ε * t < φ y := by
      have hm := mul_lt_mul_of_pos_left hφ_slope ht_pos
      rw [mul_inv_cancel_left₀ ht_pos.ne'] at hm
      dsimp only [φ, z]
      linarith
    have hne_zy : z ≠ y := by
      intro heq
      have h1 : (y.val + t • u) - y.val = 0 := by
        simpa [z] using congrArg (fun w : S ↦ w.val - y.val) heq
      rw [add_sub_cancel_left] at h1
      have hnorm0 : ‖t • u‖ = 0 := by rw [h1, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one] at hnorm0
      exact ht_pos.ne' hnorm0
    have hdist_zy : dist z y = t := by
      change dist (y.val + t • u) y.val = t
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm,
        mul_one]
    have hek := hlt z hne_zy
    rw [hdist_zy] at hek
    linarith
  refine ⟨y.val, hfy, ?_⟩
  have hφy : φ y = 0 := by simp [φ, hfy]
  change φ y + ε * dist y.val x ≤ φ ⟨x, hx⟩ at hle
  rw [hφy, zero_add, dist_comm] at hle
  exact hle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Sublevel minimizer attainment** on a complete real inner product space `E`: if `f` is
everywhere Fréchet differentiable with Riesz gradient `g`, satisfies the `μ`-Polyak–Łojasiewicz
inequality on a nonempty sublevel set `{z | f z ≤ c}` relative to `fStar`, then `{z | f z = fStar}`
is nonempty. -/
theorem nonempty_minimizers_sublevel_of_hasFDerivAt [CompleteSpace E] {μ fStar c : ℝ}
    {f : E → ℝ} {g : E → E} (hμ : 0 < μ)
    (hpl : ∀ z : E, f z ≤ c → fStar ≤ f z ∧ 2 * μ * (f z - fStar) ≤ ‖g z‖ ^ 2)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (hne : {z : E | f z ≤ c}.Nonempty) :
    {z : E | f z = fStar}.Nonempty := by
  obtain ⟨x, hx⟩ := hne
  have hsqrt_pos : 0 < Real.sqrt (μ / 2) := Real.sqrt_pos.mpr (half_pos hμ)
  obtain ⟨y, hy, -⟩ := exists_apply_eq_and_mul_dist_le_sqrt_sublevel hμ hpl hd
    (half_pos hsqrt_pos) (half_lt_self hsqrt_pos) hx
  exact ⟨y, hy⟩

/-- **Sublevel square-root growth** `√(μ / 2) * infDist x {z | f z = fStar} ≤ √(f x - fStar)`
for a Fréchet-differentiable function satisfying the `μ`-Polyak–Łojasiewicz inequality on
`{z | f z ≤ c}` in a complete real inner product space `E`. -/
theorem sqrt_mul_infDist_le_sqrt_sub_on_sublevel [CompleteSpace E] {μ fStar c : ℝ}
    {f : E → ℝ} {g : E → E} (hμ : 0 < μ)
    (hpl : ∀ z : E, f z ≤ c → fStar ≤ f z ∧ 2 * μ * (f z - fStar) ≤ ‖g z‖ ^ 2)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) {x : E} (hx : f x ≤ c) :
    Real.sqrt (μ / 2) * Metric.infDist x {z : E | f z = fStar} ≤ Real.sqrt (f x - fStar) := by
  set S : Set E := {z : E | f z = fStar}
  set d : ℝ := Metric.infDist x S
  have hd_nonneg : 0 ≤ d := Metric.infDist_nonneg
  rcases eq_or_lt_of_le hd_nonneg with hd_zero | hd_pos
  · rw [← hd_zero, mul_zero]
    exact Real.sqrt_nonneg _
  · by_contra hlt
    push Not at hlt
    let r : ℝ := Real.sqrt (f x - fStar) / d
    have hr_nonneg : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) hd_pos.le
    have hr_lt : r < Real.sqrt (μ / 2) := (div_lt_iff₀ hd_pos).mpr hlt
    have hsqrt_pos : 0 < Real.sqrt (μ / 2) := Real.sqrt_pos.mpr (half_pos hμ)
    have hε₀ : 0 < (r + Real.sqrt (μ / 2)) / 2 := by linarith
    have hε_lt : (r + Real.sqrt (μ / 2)) / 2 < Real.sqrt (μ / 2) := by linarith
    have hr_eps : r < (r + Real.sqrt (μ / 2)) / 2 := by linarith
    obtain ⟨y, hy, hy_dist⟩ :=
      exists_apply_eq_and_mul_dist_le_sqrt_sublevel hμ hpl hd hε₀ hε_lt hx
    have hd_le : d ≤ dist x y := Metric.infDist_le_dist_of_mem hy
    have hmul_le : (r + Real.sqrt (μ / 2)) / 2 * d ≤ Real.sqrt (f x - fStar) :=
      (mul_le_mul_of_nonneg_left hd_le hε₀.le).trans hy_dist
    have hrd : r * d = Real.sqrt (f x - fStar) := div_mul_cancel₀ _ hd_pos.ne'
    nlinarith

/-- **Sublevel quadratic growth** `(μ / 2) * infDist x {z | f z = fStar} ^ 2 ≤ f x - fStar`
for a Fréchet-differentiable function satisfying the `μ`-Polyak–Łojasiewicz inequality on
`{z | f z ≤ c}` in a complete real inner product space `E`. -/
theorem half_mul_infDist_minimizers_sq_le_on_sublevel [CompleteSpace E] {μ fStar c : ℝ}
    {f : E → ℝ} {g : E → E} (hμ : 0 < μ)
    (hpl : ∀ z : E, f z ≤ c → fStar ≤ f z ∧ 2 * μ * (f z - fStar) ≤ ‖g z‖ ^ 2)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) {x : E} (hx : f x ≤ c) :
    (μ / 2) * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ f x - fStar := by
  have hsqrt := sqrt_mul_infDist_le_sqrt_sub_on_sublevel hμ hpl hd hx
  have hnonneg : 0 ≤ Real.sqrt (μ / 2) * Metric.infDist x {z : E | f z = fStar} :=
    mul_nonneg (Real.sqrt_nonneg _) Metric.infDist_nonneg
  have hsq : (Real.sqrt (μ / 2) * Metric.infDist x {z : E | f z = fStar}) ^ 2 ≤
      Real.sqrt (f x - fStar) ^ 2 :=
    pow_le_pow_left₀ hnonneg hsqrt 2
  rwa [mul_pow, Real.sq_sqrt (half_pos hμ).le,
    Real.sq_sqrt (sub_nonneg.2 (hpl x hx).1)] at hsq

/-- **Smoothness-free global minimizer attainment** on a complete real inner product space `E`:
if `f` is everywhere Fréchet differentiable with Riesz gradient `g` and satisfies
`IsPolyakLojasiewicz μ fStar f g`, then `{z : E | f z = fStar}` is nonempty. -/
theorem nonempty_minimizers_of_hasFDerivAt [CompleteSpace E] {μ fStar : ℝ}
    {f : E → ℝ} {g : E → E} (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    {z : E | f z = fStar}.Nonempty :=
  nonempty_minimizers_sublevel_of_hasFDerivAt (c := f 0) hpl.pos
    (fun z _ ↦ ⟨hpl.le_apply z, hpl.two_mul_sub_le_norm_sq z⟩) hd ⟨0, (le_rfl : f 0 ≤ f 0)⟩

/-- **Smoothness-free global quadratic growth** on a complete real inner product space `E`:
if `f` is everywhere Fréchet differentiable with Riesz gradient `g` and satisfies
`IsPolyakLojasiewicz μ fStar f g`, then
`(μ / 2) * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ f x - fStar` for all `x : E`. -/
theorem half_mul_infDist_minimizers_sq_le_of_hasFDerivAt [CompleteSpace E] {μ fStar : ℝ}
    {f : E → ℝ} {g : E → E} (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (x : E) :
    (μ / 2) * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ f x - fStar :=
  half_mul_infDist_minimizers_sq_le_on_sublevel (c := f x) hpl.pos
    (fun z _ ↦ ⟨hpl.le_apply z, hpl.two_mul_sub_le_norm_sq z⟩) hd (le_rfl : f x ≤ f x)

/-- **Smoothness-free Polyak–Łojasiewicz metric error bound.** On a complete real inner product
space `E`, every everywhere Fréchet differentiable pair `(f, g)` satisfying
`IsPolyakLojasiewicz μ fStar f g` obeys `Metric.infDist x {z | f z = fStar} ≤ ‖g x‖ / μ`. -/
theorem infDist_minimizers_le_of_hasFDerivAt [CompleteSpace E] {μ fStar : ℝ}
    {f : E → ℝ} {g : E → E} (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (x : E) :
    Metric.infDist x {z : E | f z = fStar} ≤ ‖g x‖ / μ := by
  have hμ : 0 < μ := hpl.pos
  have hqg := half_mul_infDist_minimizers_sq_le_of_hasFDerivAt hpl hd x
  have hsq : μ ^ 2 * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ ‖g x‖ ^ 2 := by
    nlinarith [hpl.two_mul_sub_le_norm_sq x]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le,
    Real.sqrt_sq Metric.infDist_nonneg, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact (le_div_iff₀ hμ).2 (by linarith)

/-- **Minimizer existence and quadratic distance growth under Polyak–Łojasiewicz**
(`Karimi–Nutini–Schmidt`). On a complete real inner product space `E`, if `(f, g)` is `L`-smooth
and satisfies `IsPolyakLojasiewicz μ fStar f g`, then `{z : E | f z = fStar}` is nonempty and every
`x : E` satisfies `(μ / 2) * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ f x - fStar`. -/
theorem half_mul_infDist_minimizers_sq_le_of_isPolyakLojasiewicz [CompleteSpace E]
    {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) :
    ({z : E | f z = fStar}).Nonempty ∧
      ∀ x : E, (μ / 2) * Metric.infDist x {z : E | f z = fStar} ^ 2 ≤ f x - fStar :=
  ⟨nonempty_minimizers_of_hasFDerivAt hpl hs.hasFDerivAt,
    fun x ↦ half_mul_infDist_minimizers_sq_le_of_hasFDerivAt hpl hs.hasFDerivAt x⟩

/-- **Polyak–Łojasiewicz metric error bound.** On a complete real inner product space `E`, every
`L`-smooth pair `(f, g)` satisfying `IsPolyakLojasiewicz μ fStar f g` obeys the gradient error
bound `Metric.infDist x {z | f z = fStar} ≤ ‖g x‖ / μ` for all `x : E`. -/
theorem infDist_minimizers_le_of_isPolyakLojasiewicz [CompleteSpace E]
    {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) :
    Metric.infDist x {z : E | f z = fStar} ≤ ‖g x‖ / μ :=
  infDist_minimizers_le_of_hasFDerivAt hpl hs.hasFDerivAt x

/-- **Attained nearest-minimizer quadratic growth on proper inner product spaces.** When `E` is a
proper real inner product space, every `L`-smooth function satisfying
`IsPolyakLojasiewicz μ fStar f g` admits for each `x : E` a global minimizer `xStar : E` with
`f xStar = fStar` and `(μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x - fStar`. -/
theorem exists_isMinOn_norm_sub_sq_le_of_isPolyakLojasiewicz [ProperSpace E]
    {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (x : E) :
    ∃ xStar : E, f xStar = fStar ∧ IsMinOn f univ xStar ∧
      (μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x - fStar := by
  set S : Set E := {z : E | f z = fStar}
  obtain ⟨hne, hqg⟩ := half_mul_infDist_minimizers_sq_le_of_isPolyakLojasiewicz hs hpl
  obtain ⟨xStar, hxStarS, hdist⟩ :=
    (isClosed_eq hs.continuous continuous_const).exists_infDist_eq_dist hne x
  refine ⟨xStar, hxStarS, fun y _ ↦ hxStarS ▸ hpl.le_apply y, ?_⟩
  rw [← dist_eq_norm, ← hdist]
  exact hqg x

/-- **Polyak–Łojasiewicz implies global `μ`-quadratic growth on proper inner product spaces.** If
`E` is a proper real inner product space, `(f, g)` is `L`-smooth, and
`IsPolyakLojasiewicz μ fStar f g` holds, then `HasQuadraticGrowthOn f Set.univ μ`. -/
theorem hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz [ProperSpace E]
    {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) :
    HasQuadraticGrowthOn f univ μ := by
  refine ⟨hpl.pos, Set.univ_nonempty, convex_univ, isClosed_univ, fun x _ ↦ ?_⟩
  obtain ⟨xStar, hxStar_eq, hmin, hgrowth⟩ :=
    exists_isMinOn_norm_sub_sq_le_of_isPolyakLojasiewicz hs hpl x
  exact ⟨xStar, mem_univ xStar, fun y hy ↦ hmin hy, hxStar_eq.symm ▸ hgrowth⟩

/-- **Convex converse (`HasQuadraticGrowthOn` implies `IsPolyakLojasiewicz`).** For a globally
convex differentiable function `f : E → ℝ` with gradient field `g` and `μ`-quadratic growth on
`Set.univ`, choosing any global minimizer `xStar` (`∀ y, f xStar ≤ f y`) yields
`IsPolyakLojasiewicz (μ / 4) (f xStar) f g`. -/
theorem isPolyakLojasiewicz_of_convexOn_of_hasQuadraticGrowthOn {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hQG : HasQuadraticGrowthOn f univ μ) {xStar : E} (hmin : ∀ y : E, f xStar ≤ f y) :
    TauCeti.IsPolyakLojasiewicz (μ / 4) (f xStar) f g := by
  have hμ : 0 < μ := hQG.pos
  refine ⟨by positivity, fun x ↦ ⟨hmin x, ?_⟩⟩
  obtain ⟨xBar, -, hmin_bar, hgrowth⟩ := hQG.exists_isMinOn (mem_univ x)
  have hf_eq : f xBar = f xStar := le_antisymm (hmin_bar xStar (mem_univ xStar)) (hmin xBar)
  have hsupp : f x - f xBar ≤ ⟪g x, x - xBar⟫ := by
    have h := hconv.add_inner_le_of_hasFDerivAt (hd x) xBar
    rw [show xBar - x = -(x - xBar) by abel, inner_neg_right] at h; linarith
  have hcs : f x - f xBar ≤ ‖g x‖ * ‖x - xBar‖ :=
    hsupp.trans (real_inner_le_norm (g x) (x - xBar))
  have hsq : 0 ≤ (μ / 2 * ‖x - xBar‖ - ‖g x‖) ^ 2 := sq_nonneg _
  have hmul_qg : μ ^ 2 / 4 * ‖x - xBar‖ ^ 2 ≤ μ / 2 * (f x - f xBar) := by
    nlinarith [mul_le_mul_of_nonneg_left hgrowth (by positivity : 0 ≤ μ / 2)]
  have h_ineq : μ * (f x - f xBar) ≤ μ * (‖g x‖ * ‖x - xBar‖) :=
    mul_le_mul_of_nonneg_left hcs hμ.le
  rw [← hf_eq]
  nlinarith

end HilbertErrorBound

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Helper converting a scalar `HasDerivAt` on `ℝ` into `HasFDerivAt` with `innerSL ℝ`. -/
private lemma hasFDerivAt_innerSL_of_hasDerivAt {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    HasFDerivAt f (innerSL ℝ d) x :=
  h.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp [innerSL_apply_apply, mul_comm])

/-- The nonconvex Polyak–Łojasiewicz potential `TauCeti.plNonconvexWitness`
(`t ↦ t ^ 2 + 3 * Real.sin t ^ 2`) has `8`-Lipschitz gradient `t ↦ 2 * t + 3 * Real.sin (2 * t)`. -/
private theorem hasLipschitzGrad_plNonconvexWitness :
    TauCeti.HasLipschitzGrad 8 TauCeti.plNonconvexWitness
      (fun t : ℝ ↦ 2 * t + 3 * Real.sin (2 * t)) := by
  refine ⟨by norm_num,
    fun t ↦ hasFDerivAt_innerSL_of_hasDerivAt (TauCeti.hasDerivAt_plNonconvexWitness t),
    fun x y ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show (2 * x + 3 * Real.sin (2 * x)) - (2 * y + 3 * Real.sin (2 * y)) =
      2 * (x - y) + 3 * (Real.sin (2 * x) - Real.sin (2 * y)) by ring]
  have htri := abs_add_le (2 * (x - y)) (3 * (Real.sin (2 * x) - Real.sin (2 * y)))
  have h1 : |2 * (x - y)| = 2 * |x - y| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
  have h2 : |3 * (Real.sin (2 * x) - Real.sin (2 * y))| ≤ 6 * |x - y| := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    have hsin := Real.abs_sin_sub_sin_le (2 * x) (2 * y)
    have h2xy : |2 * x - 2 * y| = 2 * |x - y| := by
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    rw [h2xy] at hsin
    linarith
  linarith

-- Nonconvex quadratic-growth witness: `TauCeti.plNonconvexWitness`
-- (`t ↦ t ^ 2 + 3 * Real.sin t ^ 2`) satisfies `(1 / 32)`-quadratic growth on `Set.univ` yet is not
-- convex on `Set.univ`.
example :
    HasQuadraticGrowthOn TauCeti.plNonconvexWitness univ (1 / 32) ∧
      ¬ ConvexOn ℝ univ TauCeti.plNonconvexWitness :=
  ⟨hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz hasLipschitzGrad_plNonconvexWitness
    TauCeti.isPolyakLojasiewicz_plNonconvexWitness, TauCeti.not_convexOn_plNonconvexWitness⟩

/-- **Quartic sharpness counterexample.** The smooth convex potential `x ↦ x ^ 4 / 4` on `ℝ` with
gradient `x ↦ x ^ 3` fails `IsPolyakLojasiewicz μ fStar` for every `μ, fStar : ℝ`. -/
theorem not_isPolyakLojasiewicz_quartic (μ fStar : ℝ) :
    ¬ TauCeti.IsPolyakLojasiewicz μ fStar (fun x : ℝ ↦ x ^ 4 / 4) (fun x : ℝ ↦ x ^ 3) := by
  intro hpl
  have hμ : 0 < μ := hpl.pos
  have hf0 : fStar = 0 := by
    have h0 := hpl.apply_eq_of_eq_zero (x := 0) (by norm_num)
    linarith [show (0 : ℝ) ^ 4 / 4 = 0 by norm_num]
  let x : ℝ := Real.sqrt (μ / 4)
  have hx_sq : x ^ 2 = μ / 4 := Real.sq_sqrt (by positivity)
  have hle := hpl.two_mul_sub_le_norm_sq x
  rw [hf0, sub_zero, Real.norm_eq_abs, sq_abs,
    show x ^ 4 = (x ^ 2) ^ 2 by ring, show (x ^ 3) ^ 2 = (x ^ 2) ^ 3 by ring, hx_sq] at hle
  nlinarith [pow_pos hμ 3]

end Witnesses

end Optimization

end
