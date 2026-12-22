/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import TauCeti.Analysis.Convex.Superlinear

import PaperLib.Analysis.Convex.LegendreDuality
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.StrictTangent
import TauCeti.Analysis.Convex.Strong

/-!
# Strictly Convex Superlinear Scalar Lagrangians and Legendre Transforms

This module develops the one-dimensional theory of strictly convex, superlinear `C¹` Lagrangians
`L : ℝ → ℝ` normalized at the origin (`L 0 = 0`, `L a > 0` for `a ≠ 0`) and their real-valued
Legendre–Fenchel Hamiltonian conjugates `H(p) = sup_{a ∈ ℝ} (p a - L(a))`.

The proofs build directly on `TauCeti.Analysis.Convex.Superlinear` (coercivity of tilted
superlinear functions, existence and uniqueness of tilted minimizers, and global `C¹` regularity of
conjugates) and `PaperLib.Analysis.Convex.LegendreDuality` (Rockafellar's Legendre-type duality,
Fenchel–Young equality characterization, conjugate gradient inversion, and strict convexity of
conjugates).

## Main declarations

* **Predicate & characterizations**: `TauCeti.IsStrictlyConvexSuperlinearLagrangian`,
  `TauCeti.isStrictlyConvexSuperlinearLagrangian_def`,
  `TauCeti.isStrictlyConvexSuperlinearLagrangian_iff`,
  `TauCeti.tendsto_div_one_add_abs_iff_div_abs`,
  `TauCeti.tendsto_sub_mul_cocompact_atTop_of_superlinear`,
  `TauCeti.forall_pos_of_ne_zero_iff_deriv_zero`,
  `TauCeti.isStrictlyConvexSuperlinearLagrangian_iff_deriv_zero`.
* **Lagrangian properties (`IsStrictlyConvexSuperlinearLagrangian.*`)**: `contDiff`,
  `differentiable`, `continuous`, `strictConvexOn`, `convexOn`, `tendsto_div_one_add_abs`,
  `tendsto_div_abs`, `tendsto_div_norm`, `apply_zero`, `pos_of_ne_zero`, `nonneg`, `eq_zero_iff`,
  `isMinOn_zero`, `deriv_zero`, `strictMono_deriv`, `continuous_deriv`, `range_deriv`,
  `surjective_deriv`, `bijective_deriv`, `tendsto_deriv_atTop`, `tendsto_deriv_atBot`,
  `deriv_pos_of_pos`, `deriv_neg_of_neg`, `deriv_eq_zero_iff`, `strictMonoOn_Ici_zero`,
  `strictAntiOn_Iic_zero`, `tendsto_sub_mul_cocompact_atTop`, `const_mul`,
  `exists_fenchel_gap_lower_bound`.
* **Scalar Legendre–Fenchel conjugate**: `TauCeti.scalarLegendre`, `TauCeti.scalarLegendre_def`,
  `TauCeti.scalarLegendre_apply`, `TauCeti.bddAbove_range_mul_sub_iff_fenchelConjugate_ne_top`,
  `TauCeti.scalarLegendre_eq_fenchelConjugate_toReal`,
  `TauCeti.mul_le_add_scalarLegendre_of_bddAbove`, `TauCeti.bddAbove_range_mul_sub`,
  `TauCeti.existsUnique_isMax_mul_sub`, `TauCeti.mul_le_add_scalarLegendre`,
  `TauCeti.mul_eq_add_scalarLegendre_iff`, `TauCeti.mul_deriv_sub_scalarLegendre_deriv`,
  `TauCeti.scalarLegendre_deriv_eq`, `TauCeti.scalarLegendre_zero`,
  `TauCeti.scalarLegendre_nonneg`, `TauCeti.scalarLegendre_pos_of_ne_zero`,
  `TauCeti.contDiff_one_scalarLegendre`, `TauCeti.hasDerivAt_scalarLegendre`,
  `TauCeti.deriv_scalarLegendre_deriv`, `TauCeti.deriv_deriv_scalarLegendre`,
  `TauCeti.deriv_scalarLegendre_eq_iff`, `TauCeti.deriv_scalarLegendre_zero`,
  `TauCeti.strictConvexOn_scalarLegendre`, `TauCeti.strictMono_deriv_scalarLegendre`,
  `TauCeti.tendsto_scalarLegendre_div_one_add_abs`,
  `TauCeti.isStrictlyConvexSuperlinearLagrangian_scalarLegendre`,
  `TauCeti.scalarLegendre_scalarLegendre`.
* **Quantitative bounds**: `TauCeti.exists_fenchel_gap_lower_bound`,
  `TauCeti.strongConvexOn_univ_of_deriv2_ge`, `TauCeti.sub_ge_mul_deriv_add_sq_of_strongConvex`,
  `TauCeti.convex_comb_sub_ge_of_strongConvex`.
* **Power Lagrangians & witnesses**: `TauCeti.powerLagrangian`, `TauCeti.powerLagrangian_def`,
  `TauCeti.powerLagrangian_apply`, `TauCeti.hasDerivAt_abs_rpow`,
  `TauCeti.isStrictlyConvexSuperlinearLagrangian_abs_rpow`,
  `TauCeti.isStrictlyConvexSuperlinearLagrangian_powerLagrangian`,
  `TauCeti.isStrictlyConvexSuperlinearLagrangian_half_sq`, `TauCeti.scalarLegendre_half_sq`,
  `TauCeti.not_isStrictlyConvexSuperlinearLagrangian_zero`,
  `TauCeti.not_isStrictlyConvexSuperlinearLagrangian_abs`,
  `TauCeti.not_isStrictlyConvexSuperlinearLagrangian_sq_add_one`,
  `TauCeti.not_isStrictlyConvexSuperlinearLagrangian_sq_sub`,
  `TauCeti.not_isStrictlyConvexSuperlinearLagrangian_exp_sub_sub_one`.
-/

public section

noncomputable section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace TauCeti

private lemma tendsto_abs_cocompact_atTop :
    Tendsto (fun a : ℝ ↦ |a|) (cocompact ℝ) atTop :=
  (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun a ↦ Real.norm_eq_abs a

private lemma ereal_sub_eq_coe (L : ℝ → ℝ) (a p : ℝ) :
    ((innerₗ ℝ a p : ℝ) : EReal) - (L a : EReal) = ((p * a - L a : ℝ) : EReal) := by
  rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub]

/-! ### Superlinear strictly convex scalar Lagrangians -/

section Definition

/-- A real function `L : ℝ → ℝ` is a *strictly convex superlinear Lagrangian* (normalized at the
origin) if it is `C¹`, strictly convex on `ℝ`, superlinear (`L a / (1 + |a|) → ∞` along
`cocompact ℝ`), and attains its unique global minimum `0` at `a = 0`. -/
@[expose]
def IsStrictlyConvexSuperlinearLagrangian (L : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 L ∧
    StrictConvexOn ℝ univ L ∧
    Tendsto (fun a : ℝ ↦ L a / (1 + |a|)) (cocompact ℝ) atTop ∧
    L 0 = 0 ∧
    ∀ a : ℝ, a ≠ 0 → 0 < L a

/-- Definitional equality for `IsStrictlyConvexSuperlinearLagrangian`. -/
theorem isStrictlyConvexSuperlinearLagrangian_def (L : ℝ → ℝ) :
    IsStrictlyConvexSuperlinearLagrangian L =
      (ContDiff ℝ 1 L ∧ StrictConvexOn ℝ univ L ∧
        Tendsto (fun a : ℝ ↦ L a / (1 + |a|)) (cocompact ℝ) atTop ∧
        L 0 = 0 ∧ ∀ a : ℝ, a ≠ 0 → 0 < L a) := rfl

/-- Characterization of `IsStrictlyConvexSuperlinearLagrangian` by its defining properties. -/
theorem isStrictlyConvexSuperlinearLagrangian_iff {L : ℝ → ℝ} :
    IsStrictlyConvexSuperlinearLagrangian L ↔
      ContDiff ℝ 1 L ∧ StrictConvexOn ℝ univ L ∧
        Tendsto (fun a : ℝ ↦ L a / (1 + |a|)) (cocompact ℝ) atTop ∧
        L 0 = 0 ∧ ∀ a : ℝ, a ≠ 0 → 0 < L a := Iff.rfl

/-- Superlinearity with denominator `1 + |a|` is equivalent to superlinearity with denominator
`|a|` along `cocompact ℝ`. -/
theorem tendsto_div_one_add_abs_iff_div_abs (L : ℝ → ℝ) :
    Tendsto (fun a : ℝ ↦ L a / (1 + |a|)) (cocompact ℝ) atTop ↔
      Tendsto (fun a : ℝ ↦ L a / |a|) (cocompact ℝ) atTop := by
  constructor
  · intro h
    refine tendsto_atTop_mono' (cocompact ℝ) ?_ h
    filter_upwards [h.eventually_ge_atTop (0 : ℝ),
      tendsto_abs_cocompact_atTop.eventually_ge_atTop (1 : ℝ)] with a ha h1
    have habs : 0 < |a| := lt_of_lt_of_le zero_lt_one h1
    have hL : 0 ≤ L a := (div_nonneg_iff.1 ha).elim (fun hp ↦ hp.1) (fun hn ↦ by linarith)
    exact div_le_div_of_nonneg_left hL habs (by linarith)
  · intro h
    refine tendsto_atTop_mono' (cocompact ℝ) ?_
      (h.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [h.eventually_ge_atTop (0 : ℝ),
      tendsto_abs_cocompact_atTop.eventually_ge_atTop (1 : ℝ)] with a ha h1
    have habs : 0 < |a| := lt_of_lt_of_le zero_lt_one h1
    have hL : 0 ≤ L a := (div_nonneg_iff.1 ha).elim (fun hp ↦ hp.1) (fun hn ↦ by linarith)
    calc (1 / 2 : ℝ) * (L a / |a|) = L a / (2 * |a|) := by ring
      _ ≤ L a / (1 + |a|) := div_le_div_of_nonneg_left hL (by positivity) (by linarith)

/-- Subtracting any linear tilt `a ↦ p * a` from a superlinear scalar function yields a coercive
function tending to `+∞` along `cocompact ℝ`. -/
theorem tendsto_sub_mul_cocompact_atTop_of_superlinear {L : ℝ → ℝ}
    (hsup : Tendsto (fun a : ℝ ↦ L a / (1 + |a|)) (cocompact ℝ) atTop) (p : ℝ) :
    Tendsto (fun a : ℝ ↦ L a - p * a) (cocompact ℝ) atTop := by
  have hnorm : Tendsto (fun a : ℝ ↦ L a / ‖a‖) (cocompact ℝ) atTop :=
    ((tendsto_div_one_add_abs_iff_div_abs L).1 hsup).congr fun a ↦ by rw [Real.norm_eq_abs]
  simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using
    tendsto_sub_atTop_of_superlinear hnorm (p • ContinuousLinearMap.id ℝ ℝ)

private lemma strictTangent_scalar {L : ℝ → ℝ} (hsc : StrictConvexOn ℝ univ L) {c : ℝ}
    (hd : DifferentiableAt ℝ L c) {a : ℝ} (hne : a ≠ c) :
    L c + deriv L c * (a - c) < L a := by
  have hlt := hsc.fderiv_lt_sub_of_mem_closure isOpen_univ
    (by simpa [closure_univ] using hsc.convexOn) (mem_univ c) (by simp) hne.symm hd
  have hfd : fderiv ℝ L c (a - c) = deriv L c * (a - c) := by
    rw [hd.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm]
  linarith

/-- For a globally strictly convex function `L : ℝ → ℝ` differentiable at `0` with `L 0 = 0`,
`0` is the unique global minimizer (`∀ a ≠ 0, 0 < L a`) if and only if `deriv L 0 = 0`. -/
theorem forall_pos_of_ne_zero_iff_deriv_zero {L : ℝ → ℝ}
    (hd : DifferentiableAt ℝ L 0) (hsc : StrictConvexOn ℝ univ L) (h0 : L 0 = 0) :
    (∀ a : ℝ, a ≠ 0 → 0 < L a) ↔ deriv L 0 = 0 := by
  constructor
  · intro hpos
    have hmin : IsMinOn L univ 0 := fun a _ ↦ by
      change L 0 ≤ L a
      rcases eq_or_ne a 0 with rfl | hne
      · exact le_rfl
      · rw [h0]; exact (hpos a hne).le
    exact (hmin.isLocalMin Filter.univ_mem).deriv_eq_zero
  · intro hderiv a hne
    have hlt := strictTangent_scalar hsc hd hne
    rw [h0, hderiv, zero_mul, add_zero] at hlt
    exact hlt

/-- Equivalent characterization of `IsStrictlyConvexSuperlinearLagrangian` replacing the global
strict positivity condition away from `0` by the optimality condition `deriv L 0 = 0`. -/
theorem isStrictlyConvexSuperlinearLagrangian_iff_deriv_zero {L : ℝ → ℝ} :
    IsStrictlyConvexSuperlinearLagrangian L ↔
      ContDiff ℝ 1 L ∧ StrictConvexOn ℝ univ L ∧
        Tendsto (fun a : ℝ ↦ L a / (1 + |a|)) (cocompact ℝ) atTop ∧
        L 0 = 0 ∧ deriv L 0 = 0 := by
  constructor
  · rintro ⟨hcd, hsc, hsup, h0, hpos⟩
    exact ⟨hcd, hsc, hsup, h0,
      (forall_pos_of_ne_zero_iff_deriv_zero (hcd.differentiable one_ne_zero 0) hsc h0).1 hpos⟩
  · rintro ⟨hcd, hsc, hsup, h0, hderiv⟩
    exact ⟨hcd, hsc, hsup, h0,
      (forall_pos_of_ne_zero_iff_deriv_zero (hcd.differentiable one_ne_zero 0) hsc h0).2 hderiv⟩

end Definition

/-! ### Properties of strictly convex superlinear Lagrangians -/

namespace IsStrictlyConvexSuperlinearLagrangian

variable {L : ℝ → ℝ}

/-- A strictly convex superlinear Lagrangian is continuously differentiable (`C¹`). -/
theorem contDiff (hL : IsStrictlyConvexSuperlinearLagrangian L) : ContDiff ℝ 1 L := hL.1

/-- A strictly convex superlinear Lagrangian is differentiable everywhere. -/
theorem differentiable (hL : IsStrictlyConvexSuperlinearLagrangian L) : Differentiable ℝ L :=
  hL.1.differentiable one_ne_zero

/-- A strictly convex superlinear Lagrangian is continuous. -/
theorem continuous (hL : IsStrictlyConvexSuperlinearLagrangian L) : Continuous L := hL.1.continuous

/-- A strictly convex superlinear Lagrangian is strictly convex on `ℝ`. -/
theorem strictConvexOn (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    StrictConvexOn ℝ univ L := hL.2.1

/-- A strictly convex superlinear Lagrangian is convex on `ℝ`. -/
theorem convexOn (hL : IsStrictlyConvexSuperlinearLagrangian L) : ConvexOn ℝ univ L :=
  hL.2.1.convexOn

/-- A strictly convex superlinear Lagrangian satisfies `L a / (1 + |a|) → ∞` along `cocompact ℝ`. -/
theorem tendsto_div_one_add_abs (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    Tendsto (fun a : ℝ ↦ L a / (1 + |a|)) (cocompact ℝ) atTop := hL.2.2.1

/-- A strictly convex superlinear Lagrangian satisfies `L a / |a| → ∞` along `cocompact ℝ`. -/
theorem tendsto_div_abs (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    Tendsto (fun a : ℝ ↦ L a / |a|) (cocompact ℝ) atTop :=
  (tendsto_div_one_add_abs_iff_div_abs L).1 hL.tendsto_div_one_add_abs

/-- Norm-denominator form of superlinearity matching `TauCeti.Analysis.Convex.Superlinear`. -/
theorem tendsto_div_norm (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    Tendsto (fun a : ℝ ↦ L a / ‖a‖) (cocompact ℝ) atTop :=
  hL.tendsto_div_abs.congr fun a ↦ by rw [Real.norm_eq_abs]

/-- A strictly convex superlinear Lagrangian vanishes at `0`. -/
theorem apply_zero (hL : IsStrictlyConvexSuperlinearLagrangian L) : L 0 = 0 := hL.2.2.2.1

/-- A strictly convex superlinear Lagrangian is strictly positive away from `0`. -/
theorem pos_of_ne_zero (hL : IsStrictlyConvexSuperlinearLagrangian L) {a : ℝ} (ha : a ≠ 0) :
    0 < L a := hL.2.2.2.2 a ha

/-- A strictly convex superlinear Lagrangian is everywhere nonnegative. -/
theorem nonneg (hL : IsStrictlyConvexSuperlinearLagrangian L) (a : ℝ) : 0 ≤ L a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact hL.apply_zero.ge
  · exact (hL.pos_of_ne_zero ha).le

/-- A strictly convex superlinear Lagrangian vanishes only at `0`. -/
theorem eq_zero_iff (hL : IsStrictlyConvexSuperlinearLagrangian L) {a : ℝ} : L a = 0 ↔ a = 0 :=
  ⟨fun h ↦ by_contra fun ha ↦ (hL.pos_of_ne_zero ha).ne' h, fun h ↦ h ▸ hL.apply_zero⟩

/-- The origin `0` is a global minimizer of `L`. -/
theorem isMinOn_zero (hL : IsStrictlyConvexSuperlinearLagrangian L) : IsMinOn L univ 0 :=
  fun a _ ↦ by change L 0 ≤ L a; rw [hL.apply_zero]; exact hL.nonneg a

/-- The derivative of `L` vanishes at the origin. -/
theorem deriv_zero (hL : IsStrictlyConvexSuperlinearLagrangian L) : deriv L 0 = 0 :=
  (forall_pos_of_ne_zero_iff_deriv_zero (hL.differentiable 0) hL.strictConvexOn
    hL.apply_zero).1 hL.2.2.2.2

/-- The derivative of `L` is strictly increasing on `ℝ`. -/
theorem strictMono_deriv (hL : IsStrictlyConvexSuperlinearLagrangian L) : StrictMono (deriv L) :=
  fun _ _ hxy ↦ hL.strictConvexOn.strictMonoOn_deriv (fun z _ ↦ hL.differentiable z)
    (mem_univ _) (mem_univ _) hxy

/-- The derivative of `L` is continuous on `ℝ`. -/
theorem continuous_deriv (hL : IsStrictlyConvexSuperlinearLagrangian L) : Continuous (deriv L) :=
  (contDiff_one_iff_deriv.1 hL.contDiff).2

/-- The range of `deriv L` is all of `ℝ`. -/
theorem range_deriv (hL : IsStrictlyConvexSuperlinearLagrangian L) : range (deriv L) = univ := by
  have hgrad : gradient L = deriv L := funext fun _ ↦ gradient_eq_deriv'
  rw [← hgrad, eq_univ_iff_forall]
  intro p
  exact (hL.strictConvexOn.exists_fenchelConjugate_eq_iff_mem_range_gradient
    hL.differentiable p).1
    (hL.continuous.lowerSemicontinuous.exists_fenchelConjugate_eq_of_superlinear
      hL.tendsto_div_norm p)

/-- The derivative `deriv L : ℝ → ℝ` is surjective. -/
theorem surjective_deriv (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    Function.Surjective (deriv L) := range_eq_univ.1 hL.range_deriv

/-- The derivative `deriv L : ℝ → ℝ` is bijective. -/
theorem bijective_deriv (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    Function.Bijective (deriv L) := ⟨hL.strictMono_deriv.injective, hL.surjective_deriv⟩

/-- As `a → +∞`, `deriv L a → +∞`. -/
theorem tendsto_deriv_atTop (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    Tendsto (deriv L) atTop atTop :=
  tendsto_atTop_atTop.2 fun M ↦ let ⟨a₀, ha₀⟩ := hL.surjective_deriv M
    ⟨a₀, fun _ ha ↦ ha₀ ▸ hL.strictMono_deriv.monotone ha⟩

/-- As `a → -∞`, `deriv L a → -∞`. -/
theorem tendsto_deriv_atBot (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    Tendsto (deriv L) atBot atBot :=
  tendsto_atBot_atBot.2 fun M ↦ let ⟨a₀, ha₀⟩ := hL.surjective_deriv M
    ⟨a₀, fun _ ha ↦ ha₀ ▸ hL.strictMono_deriv.monotone ha⟩

/-- The derivative of `L` is strictly positive on `(0, ∞)`. -/
theorem deriv_pos_of_pos (hL : IsStrictlyConvexSuperlinearLagrangian L) {a : ℝ} (ha : 0 < a) :
    0 < deriv L a := hL.deriv_zero ▸ hL.strictMono_deriv ha

/-- The derivative of `L` is strictly negative on `(-∞, 0)`. -/
theorem deriv_neg_of_neg (hL : IsStrictlyConvexSuperlinearLagrangian L) {a : ℝ} (ha : a < 0) :
    deriv L a < 0 := hL.deriv_zero ▸ hL.strictMono_deriv ha

/-- The derivative of `L` vanishes only at `0`. -/
theorem deriv_eq_zero_iff (hL : IsStrictlyConvexSuperlinearLagrangian L) {a : ℝ} :
    deriv L a = 0 ↔ a = 0 :=
  ⟨fun h ↦ hL.strictMono_deriv.injective (h.trans hL.deriv_zero.symm), fun h ↦ h ▸ hL.deriv_zero⟩

/-- `L` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_Ici_zero (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    StrictMonoOn L (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hL.continuous.continuousOn fun _ hx ↦
    hL.deriv_pos_of_pos (by simpa only [interior_Ici, mem_Ioi] using hx)

/-- `L` is strictly decreasing on `(-∞, 0]`. -/
theorem strictAntiOn_Iic_zero (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    StrictAntiOn L (Iic 0) :=
  strictAntiOn_of_deriv_neg (convex_Iic 0) hL.continuous.continuousOn fun _ hx ↦
    hL.deriv_neg_of_neg (by simpa only [interior_Iic, mem_Iio] using hx)

/-- Subtracting any linear tilt `a ↦ p * a` from `L` is coercive along `cocompact ℝ`. -/
theorem tendsto_sub_mul_cocompact_atTop (hL : IsStrictlyConvexSuperlinearLagrangian L) (p : ℝ) :
    Tendsto (fun a : ℝ ↦ L a - p * a) (cocompact ℝ) atTop :=
  tendsto_sub_mul_cocompact_atTop_of_superlinear hL.tendsto_div_one_add_abs p

/-- Positive scalar multiplication preserves `IsStrictlyConvexSuperlinearLagrangian`. -/
theorem const_mul (hL : IsStrictlyConvexSuperlinearLagrangian L) {c : ℝ} (hc : 0 < c) :
    IsStrictlyConvexSuperlinearLagrangian (fun a : ℝ ↦ c * L a) := by
  have hsc : StrictConvexOn ℝ univ (fun a : ℝ ↦ c * L a) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hlt := hL.strictConvexOn.2 (mem_univ x) (mem_univ y) hxy ha hb hab
    simp only [smul_eq_mul] at hlt ⊢
    nlinarith
  refine ⟨contDiff_const.mul hL.contDiff, hsc, ?_, by simp [hL.apply_zero],
    fun _ ha ↦ mul_pos hc (hL.pos_of_ne_zero ha)⟩
  exact (hL.tendsto_div_one_add_abs.const_mul_atTop hc).congr fun a ↦ by ring

end IsStrictlyConvexSuperlinearLagrangian

/-! ### Scalar Legendre–Fenchel conjugate -/

section ScalarLegendre

/-- The scalar Legendre–Fenchel (Hamiltonian) conjugate of `L : ℝ → ℝ`,
`scalarLegendre L p = sSup {p * a - L a | a ∈ ℝ}`.

This coincides unconditionally with `(fenchelConjugate (innerₗ ℝ) (fun a ↦ (L a : EReal)) p).toReal`
(both returning the totalized default `0` when the range is unbounded above); see
`bddAbove_range_mul_sub_iff_fenchelConjugate_ne_top` for the finiteness guard. -/
@[expose]
def scalarLegendre (L : ℝ → ℝ) (p : ℝ) : ℝ :=
  sSup (range fun a : ℝ ↦ p * a - L a)

/-- Definitional equality for `scalarLegendre`. -/
theorem scalarLegendre_def (L : ℝ → ℝ) :
    scalarLegendre L = fun p ↦ sSup (range fun a : ℝ ↦ p * a - L a) := rfl

@[simp, grind =]
theorem scalarLegendre_apply (L : ℝ → ℝ) (p : ℝ) :
    scalarLegendre L p = sSup (range fun a : ℝ ↦ p * a - L a) := rfl

/-- Guard against Mathlib's totalized `sSup`/`EReal.toReal` default: the scalar supremum defining
`scalarLegendre L p` is bounded above if and only if the extended-real conjugate
`fenchelConjugate (innerₗ ℝ) (fun a ↦ (L a : EReal)) p` is not `⊤`. -/
theorem bddAbove_range_mul_sub_iff_fenchelConjugate_ne_top (L : ℝ → ℝ) (p : ℝ) :
    BddAbove (range fun a : ℝ ↦ p * a - L a) ↔
      fenchelConjugate (innerₗ ℝ) (fun a : ℝ ↦ (L a : EReal)) p ≠ ⊤ := by
  constructor
  · rintro ⟨M, hM⟩
    refine ne_top_of_le_ne_top (EReal.coe_ne_top M) (fenchelConjugate_le (innerₗ ℝ) fun a ↦ ?_)
    rw [ereal_sub_eq_coe, EReal.coe_le_coe_iff]
    exact hM ⟨a, rfl⟩
  · intro hne
    have hbot := fenchelConjugate_ne_bot (innerₗ ℝ) (f := fun a : ℝ ↦ (L a : EReal)) (x := 0)
      (EReal.coe_ne_top (L 0)) p
    refine ⟨(fenchelConjugate (innerₗ ℝ) (fun a : ℝ ↦ (L a : EReal)) p).toReal, ?_⟩
    rintro _ ⟨a, rfl⟩
    have hle := sub_le_fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (L x : EReal)) a p
    rw [ereal_sub_eq_coe, ← EReal.coe_toReal hne hbot, EReal.coe_le_coe_iff] at hle
    exact hle

/-- Unconditional bridge between `scalarLegendre L p` and the real representative of
`TauCeti.fenchelConjugate (innerₗ ℝ) (fun a ↦ (L a : EReal)) p`. When the supremum is unbounded
above, both sides equal the totalized default `0`. -/
theorem scalarLegendre_eq_fenchelConjugate_toReal (L : ℝ → ℝ) (p : ℝ) :
    scalarLegendre L p =
      (fenchelConjugate (innerₗ ℝ) (fun a : ℝ ↦ (L a : EReal)) p).toReal := by
  by_cases hbd : BddAbove (range fun a : ℝ ↦ p * a - L a)
  · have hne := (bddAbove_range_mul_sub_iff_fenchelConjugate_ne_top L p).1 hbd
    have hbot := fenchelConjugate_ne_bot (innerₗ ℝ) (f := fun a : ℝ ↦ (L a : EReal)) (x := 0)
      (EReal.coe_ne_top (L 0)) p
    apply le_antisymm
    · rw [scalarLegendre_apply]
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨a, rfl⟩
      have hle := sub_le_fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (L x : EReal)) a p
      rw [ereal_sub_eq_coe, ← EReal.coe_toReal hne hbot, EReal.coe_le_coe_iff] at hle
      exact hle
    · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne hbot]
      refine fenchelConjugate_le (innerₗ ℝ) fun a ↦ ?_
      rw [ereal_sub_eq_coe, EReal.coe_le_coe_iff, scalarLegendre_apply]
      exact le_csSup hbd ⟨a, rfl⟩
  · have htop : fenchelConjugate (innerₗ ℝ) (fun a : ℝ ↦ (L a : EReal)) p = ⊤ := by
      by_contra hne
      exact hbd ((bddAbove_range_mul_sub_iff_fenchelConjugate_ne_top L p).2 hne)
    rw [scalarLegendre_apply, Real.sSup_of_not_bddAbove hbd, htop, EReal.toReal_top]

/-- Pointwise Fenchel–Young inequality under the finiteness guard `BddAbove`. -/
theorem mul_le_add_scalarLegendre_of_bddAbove {L : ℝ → ℝ} {p : ℝ}
    (hb : BddAbove (range fun a : ℝ ↦ p * a - L a)) (a : ℝ) :
    p * a ≤ L a + scalarLegendre L p := by
  have hle : p * a - L a ≤ scalarLegendre L p := by
    rw [scalarLegendre_apply]; exact le_csSup hb ⟨a, rfl⟩
  linarith

private lemma scalarLegendre_eq_toReal_fun (L : ℝ → ℝ) :
    scalarLegendre L =
      fun p ↦ (fenchelConjugate (innerₗ ℝ) (fun a : ℝ ↦ (L a : EReal)) p).toReal :=
  funext (scalarLegendre_eq_fenchelConjugate_toReal L)

variable {L : ℝ → ℝ}

/-- For a strictly convex superlinear Lagrangian `L`, the range `{p * a - L a | a ∈ ℝ}` is bounded
above for every `p ∈ ℝ`. -/
theorem bddAbove_range_mul_sub (hL : IsStrictlyConvexSuperlinearLagrangian L) (p : ℝ) :
    BddAbove (range fun a : ℝ ↦ p * a - L a) := by
  obtain ⟨_, ha⟩ :=
    hL.continuous.lowerSemicontinuous.exists_fenchelConjugate_eq_of_superlinear
      hL.tendsto_div_norm p
  exact (bddAbove_range_mul_sub_iff_fenchelConjugate_ne_top L p).2
    (by rw [ha]; exact EReal.coe_ne_top _)

/-- For every slope `p : ℝ`, the function `a ↦ p * a - L a` attains a unique global maximum. -/
theorem existsUnique_isMax_mul_sub (hL : IsStrictlyConvexSuperlinearLagrangian L) (p : ℝ) :
    ∃! a : ℝ, IsMaxOn (fun x : ℝ ↦ p * x - L x) univ a := by
  have huniq := existsUnique_isMinOn_sub_of_superlinear hL.strictConvexOn hL.tendsto_div_norm
    (p • ContinuousLinearMap.id ℝ ℝ)
  have heq : ∀ a : ℝ, IsMaxOn (fun x : ℝ ↦ p * x - L x) univ a ↔
      IsMinOn (fun x : ℝ ↦ L x - (p • ContinuousLinearMap.id ℝ ℝ) x) univ a := fun a ↦ by
    simp only [isMaxOn_iff, isMinOn_iff, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    exact ⟨fun h x hx ↦ by linarith [h x hx], fun h x hx ↦ by linarith [h x hx]⟩
  simpa only [heq] using huniq

/-- Fenchel–Young inequality for a strictly convex superlinear Lagrangian:
`p * a ≤ L a + scalarLegendre L p` for all `p, a ∈ ℝ`. -/
theorem mul_le_add_scalarLegendre (hL : IsStrictlyConvexSuperlinearLagrangian L) (p a : ℝ) :
    p * a ≤ L a + scalarLegendre L p :=
  mul_le_add_scalarLegendre_of_bddAbove (bddAbove_range_mul_sub hL p) a

/-- Strict Fenchel–Young equality characterization: `p * a = L a + scalarLegendre L p` if and only
if `p = deriv L a`. -/
theorem mul_eq_add_scalarLegendre_iff (hL : IsStrictlyConvexSuperlinearLagrangian L) (p a : ℝ) :
    p * a = L a + scalarLegendre L p ↔ p = deriv L a := by
  have hne := (bddAbove_range_mul_sub_iff_fenchelConjugate_ne_top L p).1
    (bddAbove_range_mul_sub hL p)
  have hbot := fenchelConjugate_ne_bot (innerₗ ℝ) (f := fun z : ℝ ↦ (L z : EReal)) (x := 0)
    (EReal.coe_ne_top (L 0)) p
  have hiff := hL.strictConvexOn.fenchelConjugate_eq_iff_gradient_eq (hL.differentiable a) (y := p)
  rw [gradient_eq_deriv', RCLike.inner_apply, conj_trivial, ← EReal.coe_toReal hne hbot,
    EReal.coe_eq_coe_iff, ← scalarLegendre_eq_fenchelConjugate_toReal L p] at hiff
  exact ⟨fun heq ↦ (hiff.1 (by linarith)).symm, fun hp ↦ by linarith [hiff.2 hp.symm]⟩

/-- Explicit evaluation of `a * deriv L a - L a` in terms of `scalarLegendre L`. -/
theorem mul_deriv_sub_scalarLegendre_deriv (hL : IsStrictlyConvexSuperlinearLagrangian L) (a : ℝ) :
    a * deriv L a - L a = scalarLegendre L (deriv L a) := by
  linarith [(mul_eq_add_scalarLegendre_iff hL (deriv L a) a).2 rfl]

/-- Explicit Legendre formula: `scalarLegendre L (deriv L a) = deriv L a * a - L a`. -/
theorem scalarLegendre_deriv_eq (hL : IsStrictlyConvexSuperlinearLagrangian L) (a : ℝ) :
    scalarLegendre L (deriv L a) = deriv L a * a - L a := by
  linarith [(mul_eq_add_scalarLegendre_iff hL (deriv L a) a).2 rfl]

/-- Normalization at the origin: `scalarLegendre L 0 = 0`. -/
theorem scalarLegendre_zero (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    scalarLegendre L 0 = 0 := by
  have h := scalarLegendre_deriv_eq hL 0
  rw [hL.deriv_zero, hL.apply_zero] at h
  linarith

/-- The scalar Legendre conjugate is everywhere nonnegative. -/
theorem scalarLegendre_nonneg (hL : IsStrictlyConvexSuperlinearLagrangian L) (p : ℝ) :
    0 ≤ scalarLegendre L p := by
  have h := mul_le_add_scalarLegendre hL p 0
  rw [mul_zero, hL.apply_zero, zero_add] at h
  exact h

/-- The scalar Legendre conjugate is strictly positive away from `0`. -/
theorem scalarLegendre_pos_of_ne_zero (hL : IsStrictlyConvexSuperlinearLagrangian L)
    {p : ℝ} (hp : p ≠ 0) : 0 < scalarLegendre L p := by
  refine lt_of_le_of_ne (scalarLegendre_nonneg hL p) fun h0 ↦ hp ?_
  have heq : p * 0 = L 0 + scalarLegendre L p := by rw [mul_zero, hL.apply_zero, ← h0, add_zero]
  exact ((mul_eq_add_scalarLegendre_iff hL p 0).1 heq).trans hL.deriv_zero

/-- The scalar Legendre conjugate `scalarLegendre L` is continuously differentiable (`C¹`). -/
theorem contDiff_one_scalarLegendre (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    ContDiff ℝ 1 (scalarLegendre L) := by
  have heq : scalarLegendre L = legendreTransformToReal L :=
    funext fun p ↦ (scalarLegendre_eq_fenchelConjugate_toReal L p).trans
      (legendreTransformToReal_apply L p).symm
  rw [heq]
  exact hL.strictConvexOn.contDiff_legendreTransformToReal_of_superlinear hL.tendsto_div_norm

/-- The derivative of `scalarLegendre L` at `deriv L a` exists and equals `a`. -/
theorem hasDerivAt_scalarLegendre (hL : IsStrictlyConvexSuperlinearLagrangian L) (a : ℝ) :
    HasDerivAt (scalarLegendre L) a (deriv L a) := by
  rw [scalarLegendre_eq_toReal_fun]
  have hgrad := hL.strictConvexOn.hasGradientAt_fenchelConjugate_toReal hL.differentiable a
  rw [gradient_eq_deriv'] at hgrad
  exact hgrad.hasDerivAt'

/-- Left inverse identity: `deriv (scalarLegendre L) (deriv L a) = a`. -/
theorem deriv_scalarLegendre_deriv (hL : IsStrictlyConvexSuperlinearLagrangian L) (a : ℝ) :
    deriv (scalarLegendre L) (deriv L a) = a :=
  (hasDerivAt_scalarLegendre hL a).deriv

/-- Right inverse identity: `deriv L (deriv (scalarLegendre L) p) = p`. -/
theorem deriv_deriv_scalarLegendre (hL : IsStrictlyConvexSuperlinearLagrangian L) (p : ℝ) :
    deriv L (deriv (scalarLegendre L) p) = p := by
  obtain ⟨a, rfl⟩ := hL.surjective_deriv p
  rw [deriv_scalarLegendre_deriv hL a]

/-- Inversion equivalence between `deriv (scalarLegendre L)` and `deriv L`. -/
theorem deriv_scalarLegendre_eq_iff (hL : IsStrictlyConvexSuperlinearLagrangian L) {p a : ℝ} :
    deriv (scalarLegendre L) p = a ↔ deriv L a = p :=
  ⟨fun h ↦ h ▸ deriv_deriv_scalarLegendre hL p, fun h ↦ h ▸ deriv_scalarLegendre_deriv hL a⟩

/-- The derivative of `scalarLegendre L` vanishes at `0`. -/
theorem deriv_scalarLegendre_zero (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    deriv (scalarLegendre L) 0 = 0 :=
  (deriv_scalarLegendre_eq_iff hL).2 hL.deriv_zero

/-- The scalar Legendre conjugate `scalarLegendre L` is strictly convex on `ℝ`. -/
theorem strictConvexOn_scalarLegendre (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    StrictConvexOn ℝ univ (scalarLegendre L) := by
  rw [scalarLegendre_eq_toReal_fun]
  have hrange : range (gradient L) = univ := by
    have hgrad : gradient L = deriv L := funext fun _ ↦ gradient_eq_deriv'
    rw [hgrad, hL.range_deriv]
  simpa only [hrange] using
    hL.strictConvexOn.strictConvexOn_fenchelConjugate_toReal hL.differentiable

/-- The derivative of `scalarLegendre L` is strictly increasing on `ℝ`. -/
theorem strictMono_deriv_scalarLegendre (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    StrictMono (deriv (scalarLegendre L)) := by
  have hdiff := (contDiff_one_scalarLegendre hL).differentiable one_ne_zero
  exact fun _ _ hxy ↦ (strictConvexOn_scalarLegendre hL).strictMonoOn_deriv (fun z _ ↦ hdiff z)
    (mem_univ _) (mem_univ _) hxy

/-- Superlinearity of the scalar Legendre conjugate: `scalarLegendre L p / (1 + |p|) → ∞` along
`cocompact ℝ`. This holds whenever `scalarLegendre L p` is finite for every `p` (i.e. every
tilted family `{p * a - L a | a ∈ ℝ}` is bounded above). -/
theorem tendsto_scalarLegendre_div_one_add_abs
    (hb : ∀ p : ℝ, BddAbove (range fun a : ℝ ↦ p * a - L a)) :
    Tendsto (fun p : ℝ ↦ scalarLegendre L p / (1 + |p|)) (cocompact ℝ) atTop := by
  rw [tendsto_div_one_add_abs_iff_div_abs, tendsto_atTop]
  intro M
  set R : ℝ := max M 0 + 1
  set C : ℝ := max (max (L R) (L (-R))) 0
  filter_upwards [tendsto_abs_cocompact_atTop.eventually_ge_atTop (max 1 (C + 1))] with p hp
  have hp_pos : 0 < |p| := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hp)
  have hp_C : C + 1 ≤ |p| := (le_max_right _ _).trans hp
  have hlower : R * |p| - C ≤ scalarLegendre L p := by
    rcases le_or_gt 0 p with hge | hlt
    · have hfy := mul_le_add_scalarLegendre_of_bddAbove (hb p) R
      have hLR : L R ≤ C := (le_max_left _ _).trans (le_max_left _ _)
      rw [abs_of_nonneg hge]; linarith
    · have hfy := mul_le_add_scalarLegendre_of_bddAbove (hb p) (-R)
      have hLR : L (-R) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      rw [abs_of_neg hlt]; linarith
  have hdivC : C / |p| ≤ 1 := (div_le_one hp_pos).2 (by linarith)
  have hdiv : R - C / |p| ≤ scalarLegendre L p / |p| := by
    rw [le_div_iff₀ hp_pos, sub_mul, div_mul_cancel₀ _ hp_pos.ne']
    exact hlower
  have hM_le : M ≤ R - 1 := by simp only [R]; linarith [le_max_left M 0]
  linarith

/-- The Legendre–Fenchel conjugate of a strictly convex superlinear Lagrangian is again a strictly
convex superlinear Lagrangian. -/
theorem isStrictlyConvexSuperlinearLagrangian_scalarLegendre
    (hL : IsStrictlyConvexSuperlinearLagrangian L) :
    IsStrictlyConvexSuperlinearLagrangian (scalarLegendre L) :=
  ⟨contDiff_one_scalarLegendre hL, strictConvexOn_scalarLegendre hL,
    tendsto_scalarLegendre_div_one_add_abs (bddAbove_range_mul_sub hL),
    scalarLegendre_zero hL, fun _ hp ↦ scalarLegendre_pos_of_ne_zero hL hp⟩

/-- Biconjugate involution: applying `scalarLegendre` twice to a strictly convex superlinear
Lagrangian recovers `L`. -/
theorem scalarLegendre_scalarLegendre (hL : IsStrictlyConvexSuperlinearLagrangian L) (a : ℝ) :
    scalarLegendre (scalarLegendre L) a = L a := by
  have hH := isStrictlyConvexSuperlinearLagrangian_scalarLegendre hL
  have h1 := scalarLegendre_deriv_eq hH (deriv L a)
  rw [deriv_scalarLegendre_deriv hL a] at h1
  linarith [scalarLegendre_deriv_eq hL a]

end ScalarLegendre

/-! ### Quantitative convexity and strong convexity bounds -/

section QuantitativeBounds

variable {L : ℝ → ℝ}

/-- Quantitative strict-tangent gap: for a globally strictly convex function `L : ℝ → ℝ`
differentiable at `c` and any `ε > 0`, there is a uniform gap `δ > 0` such that
`L a - L c - deriv L c * (a - c) ≥ δ` whenever `|a - c| ≥ ε`. -/
theorem exists_fenchel_gap_lower_bound (hsc : StrictConvexOn ℝ univ L) {c : ℝ}
    (hd : DifferentiableAt ℝ L c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : ℝ, ε ≤ |a - c| → δ ≤ L a - L c - deriv L c * (a - c) := by
  let φ : ℝ → ℝ := fun a ↦ L a - L c - deriv L c * (a - c)
  have hφ_zero : φ c = 0 := by simp [φ]
  have hφ_pos : ∀ a, a ≠ c → 0 < φ a := fun a hne ↦ by
    dsimp only [φ]; linarith [strictTangent_scalar hsc hd hne]
  have hφ_conv : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    have hle := hsc.convexOn.2 (mem_univ x) (mem_univ y) hs ht hst
    simp only [smul_eq_mul] at hle ⊢
    dsimp only [φ]
    have hc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    have hLc : s * L c + t * L c = L c := by rw [← add_mul, hst, one_mul]
    have hcomb : s * x + t * y - c = s * (x - c) + t * (y - c) := by linarith
    rw [hcomb]; linarith
  refine ⟨min (φ (c - ε)) (φ (c + ε)),
    lt_min (hφ_pos (c - ε) (by linarith)) (hφ_pos (c + ε) (by linarith)), fun a ha ↦ ?_⟩
  have hne : a ≠ c := fun h ↦ by subst h; simp only [sub_self, abs_zero] at ha; linarith
  have hφa : 0 ≤ φ a := (hφ_pos a hne).le
  have hcv : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → φ ((1 - t) * c + t * a) ≤ φ a := fun {t} ht0 ht1 ↦ by
    have h := hφ_conv.2 (mem_univ c) (mem_univ a) (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, hφ_zero, mul_zero, zero_add] at h
    exact h.trans (mul_le_of_le_one_left hφa ht1)
  rcases le_or_gt 0 (a - c) with hpos | hneg
  · rw [abs_of_nonneg hpos] at ha
    have hac : 0 < a - c := lt_of_lt_of_le hε ha
    have hpt : (1 - ε / (a - c)) * c + (ε / (a - c)) * a = c + ε := by field_simp [hac.ne']; ring
    exact (min_le_right _ _).trans (hpt ▸ hcv (by positivity) ((div_le_one hac).2 ha))
  · rw [abs_of_neg hneg] at ha
    have hca : 0 < c - a := lt_of_lt_of_le hε (by linarith)
    have hpt : (1 - ε / (c - a)) * c + (ε / (c - a)) * a = c - ε := by field_simp [hca.ne']; ring
    exact (min_le_left _ _).trans (hpt ▸ hcv (by positivity) ((div_le_one hca).2 (by linarith)))

/-- Dot-notation specialization of `exists_fenchel_gap_lower_bound` for a strictly convex
superlinear Lagrangian. -/
theorem IsStrictlyConvexSuperlinearLagrangian.exists_fenchel_gap_lower_bound
    (hL : IsStrictlyConvexSuperlinearLagrangian L) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : ℝ, ε ≤ |a - c| → δ ≤ L a - L c - deriv L c * (a - c) :=
  TauCeti.exists_fenchel_gap_lower_bound hL.strictConvexOn (hL.differentiable c) hε

/-- A twice-differentiable scalar function `L : ℝ → ℝ` with `D ≤ L''(a)` everywhere is
`D`-strongly convex on `ℝ` (for arbitrary `D : ℝ`, not restricted to `0 ≤ D`). -/
theorem strongConvexOn_univ_of_deriv2_ge {D : ℝ} (hL₁ : Differentiable ℝ L)
    (hL₂ : Differentiable ℝ (deriv L)) (hD : ∀ a : ℝ, D ≤ deriv (deriv L) a) :
    StrongConvexOn univ D L := by
  rw [strongConvexOn_iff_convex]
  have hnorm_sq : (fun x : ℝ ↦ L x - D / 2 * ‖x‖ ^ 2) = fun x : ℝ ↦ L x - D / 2 * x ^ 2 :=
    funext fun x ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq]
  let g : ℝ → ℝ := fun x ↦ L x - D / 2 * x ^ 2
  have hg_hasDeriv : ∀ x : ℝ, HasDerivAt g (deriv L x - D * x) x := fun x ↦ by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hquad : HasDerivAt (fun y : ℝ ↦ D / 2 * y ^ 2) (D * x) x := by
      convert hsq.const_mul (D / 2) using 1; ring
    exact (hL₁ x).hasDerivAt.sub hquad
  have hg_deriv : deriv g = fun x ↦ deriv L x - D * x := funext fun x ↦ (hg_hasDeriv x).deriv
  have hg_hasDeriv2 : ∀ x : ℝ, HasDerivAt (deriv g) (deriv (deriv L) x - D) x := fun x ↦ by
    rw [hg_deriv]
    exact (hL₂ x).hasDerivAt.sub (by simpa using (hasDerivAt_id x).const_mul D)
  refine convexOn_univ_of_deriv2_nonneg (fun x ↦ (hg_hasDeriv x).differentiableAt)
    (fun x ↦ (hg_hasDeriv2 x).differentiableAt) fun x ↦ ?_
  change 0 ≤ deriv (deriv g) x
  rw [(hg_hasDeriv2 x).deriv]
  linarith [hD x]

/-- First-order quadratic lower bound for a `C²` function with `D ≤ L''(x)` everywhere
(for arbitrary `D : ℝ`): `L a + L'(a) * (b - a) + (D / 2) * (b - a) ^ 2 ≤ L b`. -/
theorem sub_ge_mul_deriv_add_sq_of_strongConvex {D : ℝ} (hL : ContDiff ℝ 2 L)
    (hD : ∀ x : ℝ, D ≤ deriv (deriv L) x) (a b : ℝ) :
    L a + deriv L a * (b - a) + D / 2 * (b - a) ^ 2 ≤ L b := by
  have hL₁ : Differentiable ℝ L := hL.differentiable (by decide)
  have hsc := strongConvexOn_univ_of_deriv2_ge hL₁ hL.differentiable_deriv_two hD
  have hfd := (hL₁ a).hasDerivAt.hasFDerivAt.hasFDerivWithinAt (s := univ)
  have hle := hsc.add_add_le_of_hasFDerivWithinAt (mem_univ a) (mem_univ b) hfd
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    mul_comm (b - a) (deriv L a), Real.norm_eq_abs, sq_abs] using hle

/-- Strong convex combination inequality for a `C²` function with `D ≤ L''(x)` everywhere:
for every `t ∈ [0, 1]`,
`(D / 2) * t * (1 - t) * (b - a) ^ 2 ≤ (1 - t) * L a + t * L b - L ((1 - t) * a + t * b)`. -/
theorem convex_comb_sub_ge_of_strongConvex {D : ℝ} (hL : ContDiff ℝ 2 L)
    (hD : ∀ x : ℝ, D ≤ deriv (deriv L) x) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : ℝ) :
    D / 2 * t * (1 - t) * (b - a) ^ 2 ≤
      (1 - t) * L a + t * L b - L ((1 - t) * a + t * b) := by
  have hsc := strongConvexOn_univ_of_deriv2_ge (hL.differentiable (by decide))
    hL.differentiable_deriv_two hD
  have hle := hsc.2 (mem_univ a) (mem_univ b) (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hle
  rw [show (a - b) ^ 2 = (b - a) ^ 2 by ring] at hle
  linarith

end QuantitativeBounds

/-! ### Power Lagrangians and canonical witnesses -/

section PowerLagrangian

/-- The power Lagrangian `a ↦ c * |a| ^ q`. For `c > 0` and `q > 1` this is a canonical strictly
convex superlinear `C¹` Lagrangian. -/
@[expose]
def powerLagrangian (c q a : ℝ) : ℝ := c * |a| ^ q

/-- Definitional equality for `powerLagrangian`. -/
theorem powerLagrangian_def (c q : ℝ) :
    powerLagrangian c q = fun a : ℝ ↦ c * |a| ^ q := rfl

@[simp, grind =]
theorem powerLagrangian_apply (c q a : ℝ) : powerLagrangian c q a = c * |a| ^ q := rfl

/-- Explicit derivative formula for `a ↦ |a| ^ q` when `1 < q`:
its derivative is `q * a ^ (q - 1)` for `a ≥ 0` and `-q * (-a) ^ (q - 1)` for `a < 0`
(in particular `0` at `a = 0`). -/
theorem hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (a : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ q)
      (if 0 ≤ a then q * a ^ (q - 1) else -(q * (-a) ^ (q - 1))) a := by
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have hq0 : q ≠ 0 := by linarith
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · rw [ite_eq_right (not_le.2 hneg)]
    have heq : (fun x : ℝ ↦ |x| ^ q) =ᶠ[𝓝 a] (fun x : ℝ ↦ (-x) ^ q) := by
      filter_upwards [Iio_mem_nhds hneg] with x hx
      rw [abs_of_neg hx]
    have hcomp := (Real.hasDerivAt_rpow_const (p := q) (Or.inl (neg_pos.2 hneg).ne')).comp a
      (hasDerivAt_neg a)
    simpa [mul_neg_one] using hcomp.congr_of_eventuallyEq heq
  · rw [ite_eq_left le_rfl, Real.zero_rpow hq1.ne', mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • (|0 + t| ^ q - |0| ^ q)) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun t : ℝ ↦ |t| ^ q / t) := by
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [Real.zero_rpow hq0, div_eq_inv_mul]
    refine Tendsto.congr' hslope.symm (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    have hnorm : (fun t : ℝ ↦ ‖|t| ^ q / t‖) =ᶠ[𝓝[≠] (0 : ℝ)] (fun t : ℝ ↦ |t| ^ (q - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) q),
        ← Real.rpow_sub_one (abs_pos.2 ht).ne' q]
    refine Tendsto.congr' hnorm.symm ?_
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (𝓝 (0 : ℝ)) (𝓝 (|0| ^ (q - 1))) :=
      ((Real.continuous_rpow_const hq1.le).comp continuous_abs).continuousAt
    rw [abs_zero, Real.zero_rpow hq1.ne'] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  · rw [ite_eq_left hpos.le]
    have heq : (fun x : ℝ ↦ |x| ^ q) =ᶠ[𝓝 a] (fun x : ℝ ↦ x ^ q) := by
      filter_upwards [Ioi_mem_nhds hpos] with x hx
      rw [abs_of_pos hx]
    exact (Real.hasDerivAt_rpow_const (p := q) (Or.inl hpos.ne')).congr_of_eventuallyEq heq

/-- For every `q > 1`, the power function `a ↦ |a| ^ q` is a strictly convex superlinear
Lagrangian. -/
theorem isStrictlyConvexSuperlinearLagrangian_abs_rpow {q : ℝ} (hq : 1 < q) :
    IsStrictlyConvexSuperlinearLagrangian (fun a : ℝ ↦ |a| ^ q) := by
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have hq0 : 0 < q := by linarith
  let g : ℝ → ℝ := fun a ↦ if 0 ≤ a then q * a ^ (q - 1) else -(q * (-a) ^ (q - 1))
  have hg_deriv : deriv (fun a : ℝ ↦ |a| ^ q) = g :=
    funext fun a ↦ (hasDerivAt_abs_rpow hq a).deriv
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro a
    rcases lt_trichotomy a 0 with hneg | rfl | hpos
    · have heq : g =ᶠ[𝓝 a] (fun x : ℝ ↦ -(q * (-x) ^ (q - 1))) := by
        filter_upwards [Iio_mem_nhds hneg] with x hx
        exact ite_eq_right (not_le.2 hx)
      exact ((continuous_const.mul
        ((Real.continuous_rpow_const hq1.le).comp continuous_neg)).neg.continuousAt).congr heq.symm
    · have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow hq1.ne']
      rw [ContinuousAt, hg0, tendsto_zero_iff_norm_tendsto_zero]
      have hnorm_eq : ∀ x : ℝ, ‖g x‖ = q * |x| ^ (q - 1) := fun x ↦ by
        dsimp only [g]
        split_ifs with hx
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg hx _)),
            abs_of_nonneg hx]
        · have hx' : x < 0 := lt_of_not_ge hx
          rw [Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg (neg_pos.2 hx').le _)),
            abs_of_neg hx']
      simp_rw [hnorm_eq]
      have hlim : Tendsto (fun x : ℝ ↦ q * |x| ^ (q - 1)) (𝓝 (0 : ℝ))
          (𝓝 (q * |0| ^ (q - 1))) :=
        (continuous_const.mul
          ((Real.continuous_rpow_const hq1.le).comp continuous_abs)).continuousAt
      simpa [Real.zero_rpow hq1.ne'] using hlim
    · have heq : g =ᶠ[𝓝 a] (fun x : ℝ ↦ q * x ^ (q - 1)) := by
        filter_upwards [Ioi_mem_nhds hpos] with x hx
        exact ite_eq_left hx.le
      exact ((continuous_const.mul
        (Real.continuous_rpow_const hq1.le)).continuousAt).congr heq.symm
  have hg_mono : StrictMono g := by
    intro x y hxy
    dsimp only [g]
    split_ifs with hx hy hy
    · exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hq1) hq0
    · linarith
    · have h1 : 0 < q * (-x) ^ (q - 1) :=
        mul_pos hq0 (Real.rpow_pos_of_pos (neg_pos.2 (lt_of_not_ge hx)) _)
      have h2 : 0 ≤ q * y ^ (q - 1) := mul_nonneg hq0.le (Real.rpow_nonneg hy _)
      linarith
    · exact neg_lt_neg (mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (neg_pos.2 (lt_of_not_ge hy)).le (neg_lt_neg hxy) hq1) hq0)
  have hdiff : Differentiable ℝ (fun a : ℝ ↦ |a| ^ q) :=
    fun a ↦ (hasDerivAt_abs_rpow hq a).differentiableAt
  refine ⟨contDiff_one_iff_deriv.2 ⟨hdiff, hg_deriv ▸ hg_cont⟩,
    (hg_deriv ▸ hg_mono).strictConvexOn_univ_of_deriv hdiff.continuous, ?_,
    by simp [Real.zero_rpow hq0.ne'], fun _ ha ↦ Real.rpow_pos_of_pos (abs_pos.2 ha) q⟩
  rw [tendsto_div_one_add_abs_iff_div_abs]
  refine ((tendsto_rpow_atTop hq1).comp tendsto_abs_cocompact_atTop).congr' ?_
  filter_upwards [tendsto_abs_cocompact_atTop.eventually_ge_atTop (1 : ℝ)] with a ha
  exact Real.rpow_sub_one (lt_of_lt_of_le zero_lt_one ha).ne' q

/-- For `c > 0` and `q > 1`, `powerLagrangian c q` is a strictly convex superlinear Lagrangian. -/
theorem isStrictlyConvexSuperlinearLagrangian_powerLagrangian {c q : ℝ} (hc : 0 < c) (hq : 1 < q) :
    IsStrictlyConvexSuperlinearLagrangian (powerLagrangian c q) :=
  (isStrictlyConvexSuperlinearLagrangian_abs_rpow hq).const_mul hc

/-- Concrete positive witness: the quadratic Lagrangian `a ↦ a ^ 2 / 2` satisfies
`IsStrictlyConvexSuperlinearLagrangian`. -/
theorem isStrictlyConvexSuperlinearLagrangian_half_sq :
    IsStrictlyConvexSuperlinearLagrangian (fun a : ℝ ↦ a ^ 2 / 2) := by
  have heq : (fun a : ℝ ↦ a ^ 2 / 2) = powerLagrangian (1 / 2) 2 := funext fun a ↦ by
    simp only [powerLagrangian_apply]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]; ring
  rw [heq]
  exact isStrictlyConvexSuperlinearLagrangian_powerLagrangian (by norm_num) (by norm_num)

/-- Concrete conjugate evaluation witness: `scalarLegendre (fun a ↦ a ^ 2 / 2) p = p ^ 2 / 2`. -/
theorem scalarLegendre_half_sq (p : ℝ) :
    scalarLegendre (fun a : ℝ ↦ a ^ 2 / 2) p = p ^ 2 / 2 := by
  have hderiv : deriv (fun a : ℝ ↦ a ^ 2 / 2) p = p :=
    (by simpa using (hasDerivAt_pow 2 p).div_const 2 :
      HasDerivAt (fun a : ℝ ↦ a ^ 2 / 2) p p).deriv
  have h := scalarLegendre_deriv_eq isStrictlyConvexSuperlinearLagrangian_half_sq p
  rw [hderiv] at h; linarith

/-! ### Negative and sharpness witnesses -/

/-- Negative witness: the identically zero function is not a strictly convex superlinear
Lagrangian (it fails strict positivity away from `0`, strict convexity, and superlinearity). -/
theorem not_isStrictlyConvexSuperlinearLagrangian_zero :
    ¬ IsStrictlyConvexSuperlinearLagrangian (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ lt_irrefl 0 (h.pos_of_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0))

/-- Negative witness: `a ↦ |a|` is not a strictly convex superlinear Lagrangian (it fails `C¹`
smoothness at `0`, strict convexity, and superlinearity). -/
theorem not_isStrictlyConvexSuperlinearLagrangian_abs :
    ¬ IsStrictlyConvexSuperlinearLagrangian (fun a : ℝ ↦ |a|) := by
  intro h
  have htop : Tendsto (fun a : ℝ ↦ |a| / (1 + |a|)) atTop atTop :=
    h.tendsto_div_one_add_abs.mono_left atTop_le_cocompact
  obtain ⟨M, hM⟩ := eventually_atTop.1 (htop.eventually_ge_atTop (2 : ℝ))
  have hge : (2 : ℝ) ≤ |M| / (1 + |M|) := hM M le_rfl
  have hlt : |M| / (1 + |M|) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  linarith

/-- Sharpness witness (normalization `L 0 = 0`): `a ↦ a ^ 2 + 1` is smooth, strictly convex,
superlinear, and strictly positive everywhere, yet fails `L 0 = 0`. -/
theorem not_isStrictlyConvexSuperlinearLagrangian_sq_add_one :
    ¬ IsStrictlyConvexSuperlinearLagrangian (fun a : ℝ ↦ a ^ 2 + 1) := fun h ↦ by
  have h0 : (0 : ℝ) ^ 2 + 1 = 0 := h.apply_zero
  norm_num at h0

/-- Sharpness witness (unique minimizer at `0`): `a ↦ a ^ 2 - a` is smooth, strictly convex,
superlinear, and satisfies `L 0 = 0`, yet fails positivity away from `0` (e.g. at `a = 1 / 2`). -/
theorem not_isStrictlyConvexSuperlinearLagrangian_sq_sub :
    ¬ IsStrictlyConvexSuperlinearLagrangian (fun a : ℝ ↦ a ^ 2 - a) := fun h ↦ by
  have hpos := h.pos_of_ne_zero (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  norm_num at hpos

/-- Sharpness witness (superlinearity on both ends): `a ↦ exp a - a - 1` is `C¹`, strictly convex,
vanishes at `0`, and is strictly positive away from `0`, yet fails superlinearity along `atBot`
since `(exp a - a - 1) / (1 + |a|) ≤ 1` for all `a ≤ 0`. -/
theorem not_isStrictlyConvexSuperlinearLagrangian_exp_sub_sub_one :
    ¬ IsStrictlyConvexSuperlinearLagrangian (fun a : ℝ ↦ Real.exp a - a - 1) := by
  intro h
  have hbot : Tendsto (fun a : ℝ ↦ (Real.exp a - a - 1) / (1 + |a|)) atBot atTop :=
    h.tendsto_div_one_add_abs.mono_left atBot_le_cocompact
  obtain ⟨M, hM⟩ := eventually_atBot.1 (hbot.eventually_ge_atTop (2 : ℝ))
  set a : ℝ := min M (-1)
  have ha0 : a ≤ 0 := (min_le_right _ _).trans (by norm_num)
  have hge : (2 : ℝ) ≤ (Real.exp a - a - 1) / (1 + |a|) := hM a (min_le_left _ _)
  have hexp : Real.exp a ≤ 1 := Real.exp_le_one_iff.2 ha0
  have hnum : Real.exp a - a - 1 ≤ 1 + |a| := by rw [abs_of_nonpos ha0]; linarith
  have hle : (Real.exp a - a - 1) / (1 + |a|) ≤ 1 := (div_le_one (by positivity)).2 hnum
  linarith

end PowerLagrangian

end TauCeti

end

end
