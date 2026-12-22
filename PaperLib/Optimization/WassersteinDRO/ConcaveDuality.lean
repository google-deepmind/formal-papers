/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import PaperLib.Optimization.WassersteinDRO.DualNorm
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

import PaperLib.Analysis.Convex.NormPowerConjugate
import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Slater Duality and Concave Wasserstein Distributionally Robust Duality

Reusable convex-analytic duality theorems supporting finite-max concave 1-Wasserstein
distributionally robust optimization (Mohajerin Esfahani–Kuhn, *Data-driven distributionally
robust optimization using the Wasserstein metric*, Theorem 4.2) and Lagrangian strong duality
under Slater's condition without primal attainment:

1. **Convex Slater strong duality with dual attainment**: for a convex program over a convex
   domain `C` in an arbitrary real module (without assuming primal attainment or finite
   dimension), strict feasibility (`∃ x₀ ∈ C, ∀ j, g j x₀ < 0`) and finite infimum yield
   nonnegative Lagrange multipliers `ν : Fin k → ℝ` attaining strong duality, together with
   concave maximization and single-constraint specializations.
2. **Affine minorants and linear growth for concave continuous functions**: every proper
   lower-semicontinuous convex extended-real function on a normed space admits a continuous
   affine minorant; consequently every concave function continuous on a nonempty closed convex
   subset `Ξ` has a linear upper bound `g x ≤ C₁ + C₂ * ‖x‖` on `Ξ`.
3. **Norm-regularized inner Fenchel–Rockafellar supremum duality**: exact equivalence with dual
   attainment for the inner worst-case concave subproblem
   `sup_{ξ ∈ Ξ} (l ξ - lam * ‖e.symm ξ - e.symm ζ‖) ≤ s` via Fenchel–Rockafellar duality and the
   conjugate of a shifted norm.
4. **Finite-max concave 1-Wasserstein DRO duality (Esfahani–Kuhn Theorem 4.2)**: exact
   feasibility equivalence for positive Wasserstein radius `0 < δ`, together with optimal-value
   strong duality `sSup = concaveWassersteinDualVal` across all `0 ≤ δ` (without lower
   semicontinuity for `0 < δ`, and via Fenchel–Moreau affine minorants at `δ = 0`).
5. **Non-degenerate witnesses**: a convex quadratic Slater witness on `ℝ × ℝ` paired with a
   Slater-failure counterexample, and a two-piece finite-max concave 1-Wasserstein DRO witness on
   `[0, 2] ⊆ ℝ` separating `δ = 1 / 2` from `δ = 0`.

## Main declarations

- `Optimization.exists_lagrangeMultiplier_of_slater_inf`,
  `Optimization.exists_lagrangeMultiplier_of_slater_sup`,
  `Optimization.exists_lagrangeMultiplier_single_sup`.
- `Optimization.exists_affine_le_of_convex_lsc`,
  `Optimization.exists_linearGrowth_of_concaveOn_continuousOn`.
- `Optimization.sup_concave_sub_norm_le_iff_exists_dual`.
- `Optimization.concaveWassersteinDualVal`,
  `Optimization.concaveWassersteinDualVal_def`,
  `Optimization.esfahani_kuhn_concave_duality_le_iff`,
  `Optimization.esfahani_kuhn_concave_duality_eq_of_pos`,
  `Optimization.esfahani_kuhn_concave_duality_eq`.
- `Optimization.slater_duality_quadratic_witness`,
  `Optimization.esfahani_kuhn_concave_duality_witness`.

## References

* Yining Gu, Yanjun Wang, *Distributionally Robust Joint Chance-Constrained Programming with
  Wasserstein Metric*, arXiv:2103.04790 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix Pointwise

namespace Optimization

/-! ### 1. Convex Slater strong duality with dual attainment -/

section SlaterDuality

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

private lemma convex_strict_combo {a b x₁ x₂ y₁ y₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h₁ : x₁ < y₁) (h₂ : x₂ < y₂) :
    a * x₁ + b * x₂ < a * y₁ + b * y₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · nlinarith

private lemma nonneg_of_pos_add_ray {c w : ℝ} (h : ∀ t : ℝ, 0 < t → 0 < c + t * w) :
    0 ≤ w := by
  by_contra hneg
  push Not at hneg
  have hpos : 0 < -w := neg_pos.mpr hneg
  have ht := h ((|c| + 1) / (-w)) (div_pos (by positivity) hpos)
  have hcancel : (|c| + 1) / (-w) * w = -(|c| + 1) := by
    calc
      (|c| + 1) / (-w) * w = -((|c| + 1) / (-w) * (-w)) := by ring
      _ = -(|c| + 1) := by rw [div_mul_cancel₀ _ hpos.ne']
  linarith [le_abs_self c]

/-- **Convex Slater strong duality (minimization, without primal attainment)**: on any convex
set `C` in a real module, if `f₀` and finitely many constraints `g j` are convex on `C`,
Slater's strict feasibility condition holds (`∃ x₀ ∈ C, ∀ j, g j x₀ < 0`), and the feasible
objective image is bounded below, then there exist nonnegative Lagrange multipliers `ν` such
that `sInf (f₀ '' {x ∈ C | ∀ j, g j x ≤ 0}) ≤ f₀ x + ∑ j, ν j * g j x` for every `x ∈ C`. -/
theorem exists_lagrangeMultiplier_of_slater_inf {k : ℕ}
    {C : Set E} {f₀ : E → ℝ} {g : Fin k → E → ℝ}
    (hC : Convex ℝ C) (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ j, ConvexOn ℝ C (g j))
    (hsl : ∃ x₀ ∈ C, ∀ j, g j x₀ < 0)
    (hbdd : BddBelow (f₀ '' {x ∈ C | ∀ j, g j x ≤ 0})) :
    ∃ ν : Fin k → ℝ, (∀ j, 0 ≤ ν j) ∧
      ∀ x ∈ C, sInf (f₀ '' {x ∈ C | ∀ j, g j x ≤ 0}) ≤ f₀ x + ∑ j, ν j * g j x := by
  let v : ℝ := sInf (f₀ '' {x ∈ C | ∀ j, g j x ≤ 0})
  let A : Set ((Fin k → ℝ) × ℝ) :=
    {p | ∃ x ∈ C, (∀ j, g j x < p.1 j) ∧ f₀ x - v < p.2}
  have hA_conv : Convex ℝ A := by
    rintro ⟨u₁, r₁⟩ ⟨x₁, hx₁, hg₁, hf₁⟩ ⟨u₂, r₂⟩ ⟨x₂, hx₂, hg₂, hf₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hC hx₁ hx₂ ha hb hab, fun j ↦ ?_, ?_⟩
    · have hgj := (hg j).2 hx₁ hx₂ ha hb hab
      simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply] at hgj ⊢
      exact hgj.trans_lt (convex_strict_combo ha hb hab (hg₁ j) (hg₂ j))
    · have hf := hf₀.2 hx₁ hx₂ ha hb hab
      simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd] at hf ⊢
      have hsub : f₀ (a • x₁ + b • x₂) - v ≤ a * (f₀ x₁ - v) + b * (f₀ x₂ - v) := by
        have hv : a * v + b * v = v := by rw [← add_mul, hab, one_mul]
        linarith
      exact hsub.trans_lt (convex_strict_combo ha hb hab hf₁ hf₂)
  have hA_open : IsOpen A := by
    have hEq : A = ⋃ x ∈ C,
        ({p : (Fin k → ℝ) × ℝ | f₀ x - v < p.2} ∩
          ⋂ j : Fin k, {p : (Fin k → ℝ) × ℝ | g j x < p.1 j}) := by
      ext ⟨u, r⟩
      simp only [A, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨x, hx, hg', hf'⟩ ↦ ⟨x, hx, hf', hg'⟩,
        fun ⟨x, hx, hf', hg'⟩ ↦ ⟨x, hx, hg', hf'⟩⟩
    rw [hEq]
    exact isOpen_biUnion fun x _ ↦
      (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_iInter_of_finite fun j ↦
          isOpen_lt continuous_const ((continuous_apply j).comp continuous_fst))
  have hzero_notMem : (0 : (Fin k → ℝ) × ℝ) ∉ A := by
    rintro ⟨x, hx, hgx, hfx⟩
    have hv_le : v ≤ f₀ x := csInf_le hbdd ⟨x, ⟨hx, fun j ↦ (hgx j).le⟩, rfl⟩
    simp only [Prod.snd_zero] at hfx
    linarith
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_point_open hA_conv hA_open hzero_notMem
  have hℓ_pos : ∀ p ∈ A, 0 < ℓ p := fun p hp ↦ by simpa only [map_zero] using hℓ p hp
  let ν₀ : Fin k → ℝ := fun j ↦ ℓ (Pi.single j 1, 0)
  let τ : ℝ := ℓ (0, 1)
  have hℓ_decomp : ∀ (u : Fin k → ℝ) (r : ℝ), ℓ (u, r) = (∑ j, ν₀ j * u j) + τ * r := by
    intro u r
    have hp : (u, r) = (∑ j : Fin k, u j • (Pi.single j (1 : ℝ), (0 : ℝ))) +
        r • ((0 : Fin k → ℝ), (1 : ℝ)) := by
      apply Prod.ext
      · ext i
        simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    conv_lhs => rw [hp]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, ν₀, τ]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · exact mul_comm _ _
  obtain ⟨x₀, hx₀C, hx₀g⟩ := hsl
  let u₀ : Fin k → ℝ := fun j ↦ g j x₀ + 1
  let r₀ : ℝ := f₀ x₀ - v + 1
  have hν₀_nonneg : ∀ j, 0 ≤ ν₀ j := fun j ↦ nonneg_of_pos_add_ray fun t ht ↦ by
    have hmem : (u₀ + t • Pi.single j (1 : ℝ), r₀) ∈ A := by
      refine ⟨x₀, hx₀C, fun i ↦ ?_, by dsimp [r₀]; linarith⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₀]
      by_cases hij : i = j
      · subst hij; simp only [Pi.single_eq_same, mul_one]; linarith
      · simp only [Pi.single_eq_of_ne hij, mul_zero, add_zero]; linarith
    have hstep : (u₀ + t • Pi.single j (1 : ℝ), r₀) =
        (u₀, r₀) + t • (Pi.single j (1 : ℝ), (0 : ℝ)) := by ext i <;> simp
    have hpos := hℓ_pos _ hmem
    rwa [hstep, map_add, map_smul, smul_eq_mul] at hpos
  have hτ_pos : 0 < τ := by
    have hτ_nonneg : 0 ≤ τ := nonneg_of_pos_add_ray fun t ht ↦ by
      have hmem : (u₀, r₀ + t) ∈ A :=
        ⟨x₀, hx₀C, fun _ ↦ by dsimp [u₀]; linarith, by dsimp [r₀]; linarith⟩
      have hstep : (u₀, r₀ + t) = (u₀, r₀) + t • ((0 : Fin k → ℝ), (1 : ℝ)) := by ext i <;> simp
      have hpos := hℓ_pos _ hmem
      rwa [hstep, map_add, map_smul, smul_eq_mul] at hpos
    rcases eq_or_lt_of_le hτ_nonneg with hτ0 | hτ_gt
    · exfalso
      have hmem : (fun j ↦ (1 / 2 : ℝ) * g j x₀, r₀) ∈ A :=
        ⟨x₀, hx₀C, fun j ↦ by linarith [hx₀g j], by dsimp [r₀]; linarith⟩
      have hpos := hℓ_pos _ hmem
      rw [hℓ_decomp, ← hτ0, zero_mul, add_zero] at hpos
      have hsum_nonpos : ∑ j : Fin k, ν₀ j * ((1 / 2 : ℝ) * g j x₀) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hν₀_nonneg j) (by linarith [hx₀g j])
      linarith
    · exact hτ_gt
  refine ⟨fun j ↦ ν₀ j / τ, fun j ↦ div_nonneg (hν₀_nonneg j) hτ_pos.le, fun x hxC ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  let S : ℝ := 1 + ∑ j : Fin k, ν₀ j / τ
  have hS_pos : 0 < S := by
    have hsum_nn : 0 ≤ ∑ j : Fin k, ν₀ j / τ :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (hν₀_nonneg j) hτ_pos.le
    linarith
  let δ : ℝ := (v - (f₀ x + ∑ j : Fin k, (ν₀ j / τ) * g j x)) / S
  have hδ_pos : 0 < δ := div_pos (by linarith) hS_pos
  have hmem_x : (fun j ↦ g j x + δ, f₀ x - v + δ) ∈ A :=
    ⟨x, hxC, fun j ↦ by linarith, by linarith⟩
  have hpos := hℓ_pos _ hmem_x
  rw [hℓ_decomp] at hpos
  have hdiv_pos : 0 < ((∑ j : Fin k, ν₀ j * (g j x + δ)) + τ * (f₀ x - v + δ)) / τ :=
    div_pos hpos hτ_pos
  have hrew : ((∑ j : Fin k, ν₀ j * (g j x + δ)) + τ * (f₀ x - v + δ)) / τ =
      (f₀ x + ∑ j : Fin k, (ν₀ j / τ) * g j x - v) + δ * S := by
    rw [add_div, mul_div_cancel_left₀ _ hτ_pos.ne', Finset.sum_div]
    have hsum_eq : (∑ j : Fin k, ν₀ j * (g j x + δ) / τ) =
        (∑ j : Fin k, (ν₀ j / τ) * g j x) + δ * ∑ j : Fin k, ν₀ j / τ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq]; dsimp only [S]; ring
  rw [hrew, div_mul_cancel₀ _ hS_pos.ne'] at hdiv_pos
  linarith

/-- **Convex Slater strong duality (concave maximization)**: if `h₀` is concave on a convex set
`C`, each `g j` is convex on `C`, Slater's strict feasibility condition holds, and the feasible
objective image is bounded above, then there exist nonnegative Lagrange multipliers `ν` such
that `h₀ x - ∑ j, ν j * g j x ≤ sSup (h₀ '' {x ∈ C | ∀ j, g j x ≤ 0})` for all `x ∈ C`. -/
theorem exists_lagrangeMultiplier_of_slater_sup {k : ℕ}
    {C : Set E} {h₀ : E → ℝ} {g : Fin k → E → ℝ}
    (hC : Convex ℝ C) (hh₀ : ConcaveOn ℝ C h₀) (hg : ∀ j, ConvexOn ℝ C (g j))
    (hsl : ∃ x₀ ∈ C, ∀ j, g j x₀ < 0)
    (hbdd : BddAbove (h₀ '' {x ∈ C | ∀ j, g j x ≤ 0})) :
    ∃ ν : Fin k → ℝ, (∀ j, 0 ≤ ν j) ∧
      ∀ x ∈ C, h₀ x - ∑ j, ν j * g j x ≤ sSup (h₀ '' {x ∈ C | ∀ j, g j x ≤ 0}) := by
  let S := {x ∈ C | ∀ j, g j x ≤ 0}
  have himg : (-h₀) '' S = -(h₀ '' S) := by
    ext y
    simp [Set.mem_neg, neg_eq_iff_eq_neg]
  have hbdd_neg : BddBelow ((-h₀) '' S) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨-M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (hM ⟨x, hx, rfl⟩)
  obtain ⟨ν, hν_nn, hν_le⟩ :=
    exists_lagrangeMultiplier_of_slater_inf hC hh₀.neg hg hsl hbdd_neg
  refine ⟨ν, hν_nn, fun x hxC ↦ ?_⟩
  have hinf_eq : sInf ((-h₀) '' S) = -sSup (h₀ '' S) := by
    rw [himg, Real.sInf_neg]
  have hx := hν_le x hxC
  rw [hinf_eq] at hx
  simp only [Pi.neg_apply] at hx
  linarith

/-- **Single-constraint concave Slater strong duality**: if `h₀` is concave and `g` is convex on a
convex set `C`, there exists `x₀ ∈ C` with `g x₀ < 0`, and `h₀ x ≤ M` for every `x ∈ C` with
`g x ≤ 0`, then there exists `η ≥ 0` such that `h₀ x - η * g x ≤ M` for all `x ∈ C`. -/
theorem exists_lagrangeMultiplier_single_sup
    {C : Set E} {h₀ g : E → ℝ} {M : ℝ}
    (hC : Convex ℝ C) (hh₀ : ConcaveOn ℝ C h₀) (hg : ConvexOn ℝ C g)
    (hsl : ∃ x₀ ∈ C, g x₀ < 0)
    (hM : ∀ x ∈ C, g x ≤ 0 → h₀ x ≤ M) :
    ∃ η : ℝ, 0 ≤ η ∧ ∀ x ∈ C, h₀ x - η * g x ≤ M := by
  let g₁ : Fin 1 → E → ℝ := fun _ ↦ g
  obtain ⟨x₀, hx₀C, hx₀g⟩ := hsl
  have hne : (h₀ '' {x ∈ C | ∀ j : Fin 1, g₁ j x ≤ 0}).Nonempty :=
    ⟨h₀ x₀, ⟨x₀, ⟨hx₀C, fun _ ↦ hx₀g.le⟩, rfl⟩⟩
  have hM_ub : ∀ y ∈ h₀ '' {x ∈ C | ∀ j : Fin 1, g₁ j x ≤ 0}, y ≤ M := by
    rintro _ ⟨x, ⟨hxC, hxg⟩, rfl⟩
    exact hM x hxC (hxg 0)
  obtain ⟨ν, hν_nn, hν_le⟩ :=
    exists_lagrangeMultiplier_of_slater_sup hC hh₀ (fun _ ↦ hg) ⟨x₀, hx₀C, fun _ ↦ hx₀g⟩
      ⟨M, hM_ub⟩
  refine ⟨ν 0, hν_nn 0, fun x hxC ↦ ?_⟩
  have hx := hν_le x hxC
  simp only [Fin.sum_univ_one] at hx
  exact hx.trans (csSup_le hne hM_ub)

end SlaterDuality

/-! ### 2. Affine minorants and linear upper bounds for concave continuous functions -/

section LinearGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Continuous affine minorant of a proper lsc convex function**: any lower-semicontinuous
function `h : E → EReal` with convex real epigraph, never taking `⊥`, and finite at some point
admits a continuous linear functional `a : StrongDual ℝ E` and `b : ℝ` with
`((a x + b : ℝ) : EReal) ≤ h x` for all `x : E`. -/
theorem exists_affine_le_of_convex_lsc {h : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous h)
    (hbot : ∀ x, h x ≠ ⊥)
    (htop : ∃ x₀, h x₀ ≠ ⊤) :
    ∃ (a : StrongDual ℝ E) (b : ℝ), ∀ x : E, ((a x + b : ℝ) : EReal) ≤ h x := by
  obtain ⟨x₀, hx₀⟩ := htop
  have ht : (((h x₀).toReal - 1 : ℝ) : EReal) < h x₀ :=
    (EReal.coe_lt_coe_iff.mpr (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hbot x₀))
  obtain ⟨a, b, hle, _⟩ := TauCeti.exists_affine_le_of_lt hconv hlsc hbot ht
  exact ⟨a, b, hle⟩

/-- **Linear upper bound for concave continuous functions on closed convex sets**: if `Ξ ⊆ E` is
nonempty, closed, and convex, and `g : E → ℝ` is concave and continuous on `Ξ`, then there exist
`C₁ ≥ 0` and `C₂ ≥ 0` such that `g x ≤ C₁ + C₂ * ‖x‖` for all `x ∈ Ξ`. -/
theorem exists_linearGrowth_of_concaveOn_continuousOn {Ξ : Set E} {g : E → ℝ}
    (hΞ_ne : Ξ.Nonempty) (hΞ_closed : IsClosed Ξ) (hΞ_conv : Convex ℝ Ξ)
    (hg_conc : ConcaveOn ℝ Ξ g) (hg_cont : ContinuousOn g Ξ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ x ∈ Ξ, g x ≤ C₁ + C₂ * ‖x‖ := by
  classical
  let h : E → EReal := fun x ↦ if x ∈ Ξ then ((-g x : ℝ) : EReal) else ⊤
  have hbot : ∀ x, h x ≠ ⊥ := fun x ↦ by dsimp only [h]; split_ifs <;> simp
  have htop : ∃ x₀, h x₀ ≠ ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hΞ_ne
    exact ⟨x₀, by simp [h, hx₀]⟩
  have hconv : Convex ℝ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [mem_ofPred_eq, h, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hx₁ hx₂ ⊢
    have h₁ : x₁ ∈ Ξ := by by_contra hn; simp [hn] at hx₁
    have h₂ : x₂ ∈ Ξ := by by_contra hn; simp [hn] at hx₂
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h₁).elim), EReal.coe_le_coe_iff] at hx₁
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h₂).elim), EReal.coe_le_coe_iff] at hx₂
    have hmem : a • x₁ + b • x₂ ∈ Ξ := hΞ_conv h₁ h₂ ha hb hab
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hmem).elim), EReal.coe_le_coe_iff]
    have hneg := hg_conc.neg.2 h₁ h₂ ha hb hab
    simp only [Pi.neg_apply, smul_eq_mul] at hneg
    nlinarith
  have hlsc : LowerSemicontinuous h := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      have hempty : h ⁻¹' Set.Iic ⊥ = ∅ := by ext x; simp [hbot x]
      rw [hempty]; exact isClosed_empty
    | top =>
      have huniv : h ⁻¹' Set.Iic ⊤ = Set.univ := by ext x; simp
      rw [huniv]; exact isClosed_univ
    | coe r =>
      have heq : h ⁻¹' Set.Iic (r : EReal) = Ξ ∩ (fun x ↦ -g x) ⁻¹' Set.Iic r := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_inter_iff, h]
        by_cases hx : x ∈ Ξ <;> simp [hx, -EReal.coe_neg]
      rw [heq]
      exact hg_cont.neg.preimage_isClosed_of_isClosed hΞ_closed isClosed_Iic
  obtain ⟨a, b, hle⟩ := exists_affine_le_of_convex_lsc hconv hlsc hbot htop
  refine ⟨|b|, ‖a‖, abs_nonneg b, norm_nonneg a, fun x hx ↦ ?_⟩
  have hax := hle x
  simp only [h, ite_eq_left_iff.mpr (fun hn ↦ (hn hx).elim), EReal.coe_le_coe_iff] at hax
  have habs_ax : -a x ≤ ‖a‖ * ‖x‖ := (neg_le_abs (a x)).trans (by
    simpa [Real.norm_eq_abs] using a.le_opNorm x)
  linarith [neg_le_abs b]

end LinearGrowth

/-! ### 3. Inner norm-regularized Fenchel–Rockafellar supremum duality -/

section InnerNormDuality

private lemma ereal_sub_coe_le_coe_iff {x : EReal} (hx : x ≠ ⊤) (a b : ℝ) :
    x - (a : EReal) ≤ (b : EReal) ↔ x ≤ ((b + a : ℝ) : EReal) := by
  induction x with
  | bot => simp
  | top => exact (hx rfl).elim
  | coe r =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact sub_le_iff_le_add

private lemma ereal_coe_add_sub_coe_le_coe_iff {x : EReal} (hx : x ≠ ⊤) (a b c : ℝ) :
    (a : EReal) + x - (b : EReal) ≤ (c : EReal) ↔ x ≤ ((c + b - a : ℝ) : EReal) := by
  induction x with
  | bot => simp
  | top => exact (hx rfl).elim
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

private lemma ereal_coe_sub_neg_eq_add {x : EReal} (hx : x ≠ ⊤) (a : ℝ) :
    (a : EReal) - (-x) = (a : EReal) + x := by
  induction x with
  | bot => simp
  | top => exact (hx rfl).elim
  | coe r =>
    rw [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, sub_neg_eq_add]

private lemma ereal_add_neg_coe_eq_sub (x : EReal) (a : ℝ) :
    x + ((-a : ℝ) : EReal) = x - (a : EReal) := by
  induction x with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_sub, sub_eq_add_neg]

private lemma convex_epigraph_ite_neg {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)} [DecidablePred (· ∈ Ξ)]
    (hΞ : Convex ℝ Ξ) {l : (Fin m → ℝ) → EReal}
    (hl_conv : Convex ℝ {p : (Fin m → ℝ) × ℝ | -l p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | (if e p.1 ∈ Ξ then -l (e p.1) else ⊤) ≤ (p.2 : EReal)} := by
  rintro ⟨v₁, r₁⟩ hv₁ ⟨v₂, r₂⟩ hv₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd] at hv₁ hv₂ ⊢
  have h₁ : e v₁ ∈ Ξ := by by_contra hn; simp [hn] at hv₁
  have h₂ : e v₂ ∈ Ξ := by by_contra hn; simp [hn] at hv₂
  rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h₁).elim)] at hv₁
  rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h₂).elim)] at hv₂
  have hmem : e (a • v₁ + b • v₂) ∈ Ξ := by
    rw [map_add, map_smul, map_smul]; exact hΞ h₁ h₂ ha hb hab
  rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hmem).elim)]
  have hmem₁ : (e v₁, r₁) ∈ {p : (Fin m → ℝ) × ℝ | -l p.1 ≤ (p.2 : EReal)} := hv₁
  have hmem₂ : (e v₂, r₂) ∈ {p : (Fin m → ℝ) × ℝ | -l p.1 ≤ (p.2 : EReal)} := hv₂
  simpa only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    map_add, map_smul] using hl_conv hmem₁ hmem₂ ha hb hab

private lemma lowerSemicontinuous_ite_neg {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)} [DecidablePred (· ∈ Ξ)]
    (hΞ_closed : IsClosed Ξ) {l : (Fin m → ℝ) → EReal}
    (hl_lsc : LowerSemicontinuous (fun ξ ↦ -l ξ)) (hl_top : ∀ ξ ∈ Ξ, l ξ ≠ ⊤) :
    LowerSemicontinuous (fun v : E ↦ if e v ∈ Ξ then -l (e v) else ⊤) := by
  have hfd : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have he_cont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hbot : ∀ v : E, (if e v ∈ Ξ then -l (e v) else ⊤) ≠ ⊥ := fun v ↦ by
    split_ifs with hv
    · exact fun hb ↦ hl_top (e v) hv (EReal.neg_eq_bot_iff.mp hb)
    · exact top_ne_bot
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | bot =>
    have hempty : (fun v : E ↦ if e v ∈ Ξ then -l (e v) else ⊤) ⁻¹' Set.Iic ⊥ = ∅ := by
      ext v; simp [hbot v]
    rw [hempty]; exact isClosed_empty
  | top =>
    have huniv : (fun v : E ↦ if e v ∈ Ξ then -l (e v) else ⊤) ⁻¹' Set.Iic ⊤ = Set.univ := by
      ext v; simp
    rw [huniv]; exact isClosed_univ
  | coe r =>
    have heq : (fun v : E ↦ if e v ∈ Ξ then -l (e v) else ⊤) ⁻¹' Set.Iic (r : EReal) =
        (e ⁻¹' Ξ) ∩ (e ⁻¹' ((fun ξ ↦ -l ξ) ⁻¹' Set.Iic (r : EReal))) := by
      ext v
      simp only [mem_preimage, mem_Iic, mem_inter_iff]
      by_cases hv : e v ∈ Ξ <;> simp [hv]
    rw [heq]
    exact (hΞ_closed.preimage he_cont).inter
      (((lowerSemicontinuous_iff_isClosed_preimage.mp hl_lsc) (r : EReal)).preimage he_cont)

/-- **Norm-regularized inner concave Fenchel–Rockafellar duality (with exact dual attainment)**:
for a finite-dimensional real normed space `E` identified with `Fin m → ℝ` via `e`, a convex
support `Ξ`, a concave extended-real function `l` (proper on `Ξ`), reference point `ζ`,
`0 ≤ lam`, and threshold `s : ℝ`, the norm-regularized supremum satisfies
`∀ ξ ∈ Ξ, l ξ - lam * ‖e.symm ξ - e.symm ζ‖ ≤ s` if and only if there exists a dual vector
`z : Fin m → ℝ` with dual norm `‖coordDotFunctional e z‖ ≤ lam` such that
`z ⬝ᵥ ξ + l ξ - z ⬝ᵥ ζ ≤ s` for all `ξ ∈ Ξ`. -/
theorem sup_concave_sub_norm_le_iff_exists_dual
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)} (hΞ : Convex ℝ Ξ)
    {l : (Fin m → ℝ) → EReal}
    (hl_conv : Convex ℝ {p : (Fin m → ℝ) × ℝ | -l p.1 ≤ (p.2 : EReal)})
    (hl_top : ∀ ξ ∈ Ξ, l ξ ≠ ⊤)
    (hl_ne_bot : ∃ ξ₀ ∈ Ξ, l ξ₀ ≠ ⊥)
    (ζ : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) :
    (∀ ξ ∈ Ξ, l ξ - ((lam * ‖e.symm ξ - e.symm ζ‖ : ℝ) : EReal) ≤ (s : EReal)) ↔
      ∃ z : Fin m → ℝ,
        ‖coordDotFunctional e z‖ ≤ lam ∧
        ∀ ξ ∈ Ξ, ((z ⬝ᵥ ξ : ℝ) : EReal) + l ξ - ((z ⬝ᵥ ζ : ℝ) : EReal) ≤ (s : EReal) := by
  classical
  constructor
  · intro hprimal
    let f : E → EReal := fun v ↦ if e v ∈ Ξ then -l (e v) else ⊤
    let g : E → EReal := fun v ↦ ((lam * ‖v - e.symm ζ‖ : ℝ) : EReal)
    have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
      convex_epigraph_ite_neg e hΞ hl_conv
    have hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
      rintro ⟨v₁, r₁⟩ hv₁ ⟨v₂, r₂⟩ hv₂ a b ha hb hab
      simp only [mem_ofPred_eq, g, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, smul_eq_mul] at hv₁ hv₂ ⊢
      have hshift : a • v₁ + b • v₂ - e.symm ζ =
          a • (v₁ - e.symm ζ) + b • (v₂ - e.symm ζ) := by
        have h1 : (a + b) • e.symm ζ = e.symm ζ := by rw [hab, one_smul]
        nth_rw 1 [← h1]
        rw [add_smul, smul_sub, smul_sub]
        abel
      have hnorm : ‖a • v₁ + b • v₂ - e.symm ζ‖ ≤
          a * ‖v₁ - e.symm ζ‖ + b * ‖v₂ - e.symm ζ‖ := by
        rw [hshift]
        calc
          ‖a • (v₁ - e.symm ζ) + b • (v₂ - e.symm ζ)‖
              ≤ ‖a • (v₁ - e.symm ζ)‖ + ‖b • (v₂ - e.symm ζ)‖ := norm_add_le _ _
          _ = a * ‖v₁ - e.symm ζ‖ + b * ‖v₂ - e.symm ζ‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      nlinarith
    have hf_bot : ∀ v, f v ≠ ⊥ := fun v ↦ by
      dsimp only [f]
      split_ifs with hv
      · exact fun hbot ↦ hl_top (e v) hv (EReal.neg_eq_bot_iff.mp hbot)
      · exact top_ne_bot
    obtain ⟨ξ₀, hξ₀Ξ, hξ₀_bot⟩ := hl_ne_bot
    have hf_v₀ : f (e.symm ξ₀) ≠ ⊤ := by
      simp only [f, LinearEquiv.apply_symm_apply, ite_eq_left_iff.mpr (fun hn ↦ (hn hξ₀Ξ).elim)]
      exact fun htop ↦ hξ₀_bot (EReal.neg_eq_top_iff.mp htop)
    have hq : TauCeti.HasFenchelQualification f g (ContinuousLinearMap.id ℝ E) := by
      rw [TauCeti.hasFenchelQualification_iff]
      refine ⟨hf_bot, fun _ ↦ EReal.coe_ne_bot _, e.symm ξ₀, Metric.ball (e.symm ξ₀) 1,
        lam * (1 + ‖e.symm ξ₀ - e.symm ζ‖), Metric.ball_mem_nhds _ zero_lt_one, hf_v₀, ?_⟩
      intro y hy
      simp only [Metric.mem_ball, dist_eq_norm] at hy
      simp only [g, EReal.coe_le_coe_iff]
      have htri : ‖y - e.symm ζ‖ ≤ ‖y - e.symm ξ₀‖ + ‖e.symm ξ₀ - e.symm ζ‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - e.symm ξ₀) (e.symm ξ₀ - e.symm ζ)
      nlinarith
    have hprimal_ge : ((-s : ℝ) : EReal) ≤
        TauCeti.fenchelPrimalVal f g (ContinuousLinearMap.id ℝ E) := by
      rw [TauCeti.le_fenchelPrimalVal_iff]
      intro v
      simp only [ContinuousLinearMap.id_apply, f, g]
      by_cases hv : e v ∈ Ξ
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hv).elim)]
        have hle := hprimal (e v) hv
        rw [LinearEquiv.symm_apply_apply] at hle
        have hle' := (ereal_sub_coe_le_coe_iff (hl_top (e v) hv) _ _).mp hle
        cases hlv : l (e v) with
        | bot =>
          rw [EReal.neg_bot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
          exact le_top
        | top => exact (hl_top (e v) hv hlv).elim
        | coe r =>
          rw [hlv, EReal.coe_le_coe_iff] at hle'
          rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
          linarith
      · rw [ite_eq_right_iff.mpr (fun hp ↦ (hv hp).elim),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    have hp_bot : TauCeti.fenchelPrimalVal f g (ContinuousLinearMap.id ℝ E) ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe (-s)).trans_le hprimal_ge)
    obtain ⟨yStar, _, hyStar⟩ :=
      TauCeti.exists_fenchelDual_attainment hf_conv hg_conv hq hp_bot
    have hsum_le :
        TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar) +
          TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar ≤ (s : EReal) := by
      have h1 : ((-s : ℝ) : EReal) ≤
          -(TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar) +
            TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar) := by
        simpa only [ContinuousLinearMap.comp_id] using hprimal_ge.trans_eq hyStar
      simpa only [← EReal.coe_neg, neg_neg] using EReal.neg_le_neg_iff.mpr h1
    have hconj_g : TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar =
        (yStar (e.symm ζ) : EReal) +
          TauCeti.erealIndicator {φ : StrongDual ℝ E | ‖φ‖ ≤ lam} yStar := by
      rw [TauCeti.strongDualPairing_def]
      exact TauCeti.fenchelConjugate_mul_norm_sub hlam (e.symm ζ) yStar
    have hconj_f_ne_bot :
        TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar) ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing hf_v₀ (-yStar)
    have hyStar_norm : ‖yStar‖ ≤ lam := by
      by_contra hgt
      rw [hconj_g, TauCeti.erealIndicator_of_notMem hgt,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.add_top_of_ne_bot hconj_f_ne_bot] at hsum_le
      exact not_le_of_gt (EReal.coe_lt_top s) hsum_le
    rw [hconj_g, TauCeti.erealIndicator_of_mem hyStar_norm, add_zero] at hsum_le
    obtain ⟨z, hz⟩ := eq_coordDotFunctional e (-yStar)
    refine ⟨z, by rw [← hz, norm_neg]; exact hyStar_norm, fun ξ hξ ↦ ?_⟩
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f (e.symm ξ) (-yStar)
    have hpair : TauCeti.strongDualPairing (e.symm ξ) (-yStar) = z ⬝ᵥ ξ := by
      rw [TauCeti.strongDualPairing_apply, hz, coordDotFunctional_apply,
        LinearEquiv.apply_symm_apply]
    have hfv : f (e.symm ξ) = -l ξ := by simp [f, hξ]
    rw [hpair, hfv, ereal_coe_sub_neg_eq_add (hl_top ξ hξ)] at hsub
    have hyζ : yStar (e.symm ζ) = -(z ⬝ᵥ ζ) := by
      have hneg : (-yStar) (e.symm ζ) = z ⬝ᵥ ζ := by
        rw [hz, coordDotFunctional_apply, LinearEquiv.apply_symm_apply]
      rw [FunLike.coe_neg, Pi.neg_apply] at hneg
      linarith
    rw [hyζ] at hsum_le
    have hadd := add_le_add_left hsub ((-(z ⬝ᵥ ζ) : ℝ) : EReal)
    rw [ereal_add_neg_coe_eq_sub] at hadd
    exact hadd.trans hsum_le
  · rintro ⟨z, hz_norm, hz_le⟩ ξ hξ
    have hle := (ereal_coe_add_sub_coe_le_coe_iff (hl_top ξ hξ) _ _ _).mp (hz_le ξ hξ)
    rw [ereal_sub_coe_le_coe_iff (hl_top ξ hξ)]
    refine hle.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hdot : z ⬝ᵥ (ξ - ζ) = coordDotFunctional e z (e.symm ξ - e.symm ζ) := by
      rw [coordDotFunctional_apply, map_sub, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
    have hop : |z ⬝ᵥ (ξ - ζ)| ≤ lam * ‖e.symm ξ - e.symm ζ‖ := by
      rw [hdot]
      have h1 : |coordDotFunctional e z (e.symm ξ - e.symm ζ)| ≤
          ‖coordDotFunctional e z‖ * ‖e.symm ξ - e.symm ζ‖ := by
        simpa [Real.norm_eq_abs] using
          (coordDotFunctional e z).le_opNorm (e.symm ξ - e.symm ζ)
      exact h1.trans (mul_le_mul_of_nonneg_right hz_norm (norm_nonneg _))
    rw [dotProduct_sub] at hop
    linarith [neg_abs_le (z ⬝ᵥ ξ - z ⬝ᵥ ζ)]

end InnerNormDuality

/-! ### 4. Esfahani–Kuhn (2018) Theorem 4.2 — finite-max concave Wasserstein DRO duality -/

section EsfahaniKuhnConcaveDuality

private lemma empiricalFiniteMeasure_eq_finiteProbMeasure_uniform
    {N : ℕ} [NeZero N] {E : Type*} [MeasurableSpace E] (ξHat : Fin N → E) :
    (TauCeti.Probability.empiricalFiniteMeasure ξHat : Measure E) =
      finiteProbMeasure ξHat (fun _ ↦ (N : ℝ)⁻¹) := by
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, finiteProbMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_fin, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos N)),
    ENNReal.ofReal_natCast]

private lemma empiricalWassersteinBall_eq_finiteProbMeasure_uniform
    {N : ℕ} [NeZero N] {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (S : Set E) (ξHat : Fin N → E) (δ : ℝ) :
    ChanceConstrained.empiricalWassersteinBall 1 S ξHat δ =
      ChanceConstrained.wassersteinAmbiguityBall 1 S
        (finiteProbMeasure ξHat (fun _ ↦ (N : ℝ)⁻¹)) δ := by
  rw [ChanceConstrained.empiricalWassersteinBall_def,
    empiricalFiniteMeasure_eq_finiteProbMeasure_uniform]

private lemma isWeightVec_fin_uniform {N : ℕ} [NeZero N] :
    IsWeightVec (fun _ : Fin N ↦ (N : ℝ)⁻¹) := by
  simpa only [Fintype.card_fin] using (isWeightVec_uniform (ι := Fin N))

private lemma measurable_and_linearGrowth_comp_equiv
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)} {l : (Fin m → ℝ) → ℝ}
    (hl_meas : Measurable l)
    (hgrowth : ∃ C₁ C₂ : ℝ, ∀ ξ ∈ Ξ, |l ξ| ≤ C₁ + C₂ * ‖e.symm ξ‖) :
    Measurable (fun v : E ↦ l (e v)) ∧
      ∃ C₁ C₂ : ℝ, ∀ v ∈ e.symm '' Ξ, |l (e v)| ≤ C₁ + C₂ * ‖v‖ := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  refine ⟨hl_meas.comp e.toLinearMap.continuous_of_finiteDimensional.measurable, ?_⟩
  obtain ⟨C₁, C₂, hgrowth'⟩ := hgrowth
  refine ⟨C₁, C₂, ?_⟩
  rintro v ⟨ξ, hξ, rfl⟩
  simpa only [LinearEquiv.apply_symm_apply] using hgrowth' ξ hξ

private lemma dual_feasible_imp_forall_integral_le
    {m N K : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)}
    {ζ : Fin N → (Fin m → ℝ)} (hζ : ∀ i, ζ i ∈ Ξ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {l : (Fin m → ℝ) → ℝ} (hl_meas : Measurable l)
    (hgrowth : ∃ C₁ C₂ : ℝ, ∀ ξ ∈ Ξ, |l ξ| ≤ C₁ + C₂ * ‖e.symm ξ‖)
    {lk : Fin K → (Fin m → ℝ) → EReal}
    (hlk_top : ∀ k, ∀ ξ ∈ Ξ, lk k ξ ≠ ⊤)
    (hl_eq : ∀ ξ ∈ Ξ, (l ξ : EReal) = ⨆ k : Fin K, lk k ξ)
    {lam ε : ℝ} {s : Fin N → ℝ} {z : Fin N → Fin K → Fin m → ℝ}
    (hlam : 0 ≤ lam)
    (hobj : lam * δ + (N : ℝ)⁻¹ * ∑ i, s i ≤ ε)
    (hnorm : ∀ i k, ‖coordDotFunctional e (z i k)‖ ≤ lam)
    (hdual : ∀ i k, ∀ ξ ∈ Ξ,
      ((z i k ⬝ᵥ ξ : ℝ) : EReal) + lk k ξ - ((z i k ⬝ᵥ ζ i : ℝ) : EReal) ≤ (s i : EReal)) :
    ∀ P ∈ ChanceConstrained.empiricalWassersteinBall 1 (e.symm '' Ξ) (e.symm ∘ ζ) δ,
      ∫ v, l (e v) ∂P ≤ ε := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have : SecondCountableTopology E := inferInstance
  obtain ⟨hf_meas, C₁, C₂, hgrowth_S⟩ :=
    measurable_and_linearGrowth_comp_equiv e hl_meas hgrowth
  have hpt : ∀ i : Fin N, ∀ v ∈ e.symm '' Ξ, l (e v) - lam * ‖v - e.symm (ζ i)‖ ≤ s i := by
    rintro i v ⟨ξ, hξ, rfl⟩
    rw [LinearEquiv.apply_symm_apply]
    have hli : (l ξ : EReal) ≤ ((s i + lam * ‖e.symm ξ - e.symm (ζ i)‖ : ℝ) : EReal) := by
      rw [hl_eq ξ hξ]
      refine iSup_le fun k ↦ ?_
      have hle := (ereal_coe_add_sub_coe_le_coe_iff (hlk_top k ξ hξ) _ _ _).mp (hdual i k ξ hξ)
      refine hle.trans (EReal.coe_le_coe_iff.mpr ?_)
      have hdot : z i k ⬝ᵥ (ξ - ζ i) =
          coordDotFunctional e (z i k) (e.symm ξ - e.symm (ζ i)) := by
        rw [coordDotFunctional_apply, map_sub, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply]
      have hop : |z i k ⬝ᵥ (ξ - ζ i)| ≤ lam * ‖e.symm ξ - e.symm (ζ i)‖ := by
        rw [hdot]
        have h1 : |coordDotFunctional e (z i k) (e.symm ξ - e.symm (ζ i))| ≤
            ‖coordDotFunctional e (z i k)‖ * ‖e.symm ξ - e.symm (ζ i)‖ := by
          simpa [Real.norm_eq_abs] using
            (coordDotFunctional e (z i k)).le_opNorm (e.symm ξ - e.symm (ζ i))
        exact h1.trans (mul_le_mul_of_nonneg_right (hnorm i k) (norm_nonneg _))
      rw [dotProduct_sub] at hop
      linarith [neg_abs_le (z i k ⬝ᵥ ξ - z i k ⬝ᵥ ζ i)]
    rw [EReal.coe_le_coe_iff] at hli
    linarith
  have hbdd : ∀ i : Fin N,
      BddAbove ((fun v ↦ l (e v) - lam * ‖v - (e.symm ∘ ζ) i‖) '' (e.symm '' Ξ)) :=
    fun i ↦ ⟨s i, by rintro _ ⟨v, hv, rfl⟩; exact hpt i v hv⟩
  have hsup_le : ∀ i : Fin N,
      sSup ((fun v ↦ l (e v) - lam * ‖v - (e.symm ∘ ζ) i‖) '' (e.symm '' Ξ)) ≤ s i := fun i ↦
    csSup_le ⟨_, ⟨e.symm (ζ i), ⟨ζ i, hζ i, rfl⟩, rfl⟩⟩ fun _ ⟨v, hv, heq⟩ ↦ heq ▸ hpt i v hv
  have hw := isWeightVec_fin_uniform (N := N)
  intro P hP
  rw [empiricalWassersteinBall_eq_finiteProbMeasure_uniform] at hP
  have hint := integrable_of_mem_wassersteinAmbiguityBall_of_linearGrowth hw hP hf_meas hgrowth_S
  refine (integral_le_wassersteinDualObj hw hδ hP hint hlam hbdd).trans ?_
  rw [wassersteinDualObj_apply]
  have hsum_le : ∑ i : Fin N, (N : ℝ)⁻¹ *
      sSup ((fun v ↦ l (e v) - lam * ‖v - (e.symm ∘ ζ) i‖) '' (e.symm '' Ξ)) ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, s i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hsup_le i) (inv_nonneg.mpr (Nat.cast_nonneg N))
  linarith

/-- **Esfahani–Kuhn (2018) Theorem 4.2 — feasibility equivalence for `0 < δ`**: for a
finite-dimensional real normed space `E` identified with `Fin m → ℝ` via `e`, a convex support
`Ξ`, sample points `ζ i ∈ Ξ`, positive radius `0 < δ`, and a measurable linear-growth loss
`l ξ = sup_k lk k ξ` built from proper concave extended-real functions `lk k`, every measure `P`
in the empirical 1-Wasserstein ball satisfies `∫ v, l (e v) ∂P ≤ ε` if and only if there exist
`lam ≥ 0`, epigraph variables `s : Fin N → ℝ`, and dual vectors `z : Fin N → Fin K → Fin m → ℝ`
meeting the dual objective, dual-norm, and conjugate-type bounds. -/
theorem esfahani_kuhn_concave_duality_le_iff
    {m N K : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)} (hΞ : Convex ℝ Ξ)
    {ζ : Fin N → (Fin m → ℝ)} (hζ : ∀ i, ζ i ∈ Ξ)
    {δ : ℝ} (hδ : 0 < δ)
    {l : (Fin m → ℝ) → ℝ} (hl_meas : Measurable l)
    (hgrowth : ∃ C₁ C₂ : ℝ, ∀ ξ ∈ Ξ, |l ξ| ≤ C₁ + C₂ * ‖e.symm ξ‖)
    {lk : Fin K → (Fin m → ℝ) → EReal}
    (hlk_conv : ∀ k, Convex ℝ {p : (Fin m → ℝ) × ℝ | -lk k p.1 ≤ (p.2 : EReal)})
    (hlk_top : ∀ k, ∀ ξ ∈ Ξ, lk k ξ ≠ ⊤)
    (hlk_ne_bot : ∀ k, ∃ ξ₀ ∈ Ξ, lk k ξ₀ ≠ ⊥)
    (hl_eq : ∀ ξ ∈ Ξ, (l ξ : EReal) = ⨆ k : Fin K, lk k ξ)
    (ε : ℝ) :
    (∀ P ∈ ChanceConstrained.empiricalWassersteinBall 1 (e.symm '' Ξ) (e.symm ∘ ζ) δ,
        ∫ v, l (e v) ∂P ≤ ε) ↔
      ∃ (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin K → Fin m → ℝ),
        0 ≤ lam ∧
        lam * δ + (N : ℝ)⁻¹ * ∑ i, s i ≤ ε ∧
        (∀ i k, ‖coordDotFunctional e (z i k)‖ ≤ lam) ∧
        (∀ i k, ∀ ξ ∈ Ξ,
          ((z i k ⬝ᵥ ξ : ℝ) : EReal) + lk k ξ - ((z i k ⬝ᵥ ζ i : ℝ) : EReal) ≤ (s i : EReal)) := by
  constructor
  · intro hP
    have : FiniteDimensional ℝ E := e.symm.finiteDimensional
    have : SecondCountableTopology E := inferInstance
    obtain ⟨hf_meas, C₁, C₂, hgrowth_S⟩ :=
      measurable_and_linearGrowth_comp_equiv e hl_meas hgrowth
    have hξ_S : ∀ i : Fin N, (e.symm ∘ ζ) i ∈ e.symm '' Ξ := fun i ↦ ⟨ζ i, hζ i, rfl⟩
    obtain ⟨lam, hlam, hbdd, _, hval⟩ := exists_isLeast_wassersteinDualObj_of_pos
      hξ_S (isWeightVec_fin_uniform (N := N)) hδ hf_meas hgrowth_S
    have hball_ne : (ChanceConstrained.wassersteinAmbiguityBall 1 (e.symm '' Ξ)
        (finiteProbMeasure (e.symm ∘ ζ) (fun _ ↦ (N : ℝ)⁻¹)) δ).Nonempty := by
      rw [← empiricalWassersteinBall_eq_finiteProbMeasure_uniform]
      exact ChanceConstrained.empiricalWassersteinBall_nonempty 1 _ _ δ (NeZero.pos N) hξ_S
    have hsup_le : sSup ((fun Q ↦ ∫ v, l (e v) ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1 (e.symm '' Ξ)
          (finiteProbMeasure (e.symm ∘ ζ) (fun _ ↦ (N : ℝ)⁻¹)) δ) ≤ ε :=
      csSup_le (hball_ne.image _) fun _ ⟨Q, hQ, heq⟩ ↦ heq ▸ hP Q (by
        rwa [empiricalWassersteinBall_eq_finiteProbMeasure_uniform])
    let s : Fin N → ℝ := fun i ↦
      sSup ((fun v ↦ l (e v) - lam * ‖v - (e.symm ∘ ζ) i‖) '' (e.symm '' Ξ))
    have hobj : lam * δ + (N : ℝ)⁻¹ * ∑ i, s i ≤ ε := by
      have h1 := hval.trans_le hsup_le
      rwa [wassersteinDualObj_apply, ← Finset.mul_sum] at h1
    have hex : ∀ (i : Fin N) (k : Fin K), ∃ z : Fin m → ℝ,
        ‖coordDotFunctional e z‖ ≤ lam ∧
        ∀ ξ ∈ Ξ, ((z ⬝ᵥ ξ : ℝ) : EReal) + lk k ξ - ((z ⬝ᵥ ζ i : ℝ) : EReal) ≤ (s i : EReal) := by
      intro i k
      rw [← sup_concave_sub_norm_le_iff_exists_dual e hΞ (hlk_conv k) (hlk_top k)
        (hlk_ne_bot k) (ζ i) hlam (s i)]
      intro ξ hξ
      have hle_s : l ξ - lam * ‖e.symm ξ - e.symm (ζ i)‖ ≤ s i :=
        le_csSup (hbdd i) ⟨e.symm ξ, ⟨ξ, hξ, rfl⟩, by simp⟩
      have hlk_le : lk k ξ ≤ (l ξ : EReal) := by
        rw [hl_eq ξ hξ]; exact le_iSup (fun k' ↦ lk k' ξ) k
      rw [ereal_sub_coe_le_coe_iff (hlk_top k ξ hξ)]
      exact hlk_le.trans (EReal.coe_le_coe_iff.mpr (by linarith))
    choose z hz_norm hz_le using hex
    exact ⟨lam, s, z, hlam, hobj, hz_norm, hz_le⟩
  · rintro ⟨lam, s, z, hlam, hobj, hnorm, hdual⟩
    exact dual_feasible_imp_forall_integral_le e hζ hδ.le hl_meas hgrowth hlk_top hl_eq
      hlam hobj hnorm hdual

/-- The finite-dimensional convex dual optimal value in Esfahani–Kuhn (2018) Theorem 4.2 for a
finite-max concave loss `l ξ = sup_k lk k ξ` over support `Ξ`, empirical samples `ζ`, and
1-Wasserstein radius `δ`. -/
def concaveWassersteinDualVal {m N K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ))
    (δ : ℝ) (lk : Fin K → (Fin m → ℝ) → EReal) : ℝ :=
  sInf {v : ℝ | ∃ (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin K → Fin m → ℝ),
    v = lam * δ + (N : ℝ)⁻¹ * ∑ i, s i ∧
    0 ≤ lam ∧
    (∀ i k, ‖coordDotFunctional e (z i k)‖ ≤ lam) ∧
    (∀ i k, ∀ ξ ∈ Ξ,
      ((z i k ⬝ᵥ ξ : ℝ) : EReal) + lk k ξ - ((z i k ⬝ᵥ ζ i : ℝ) : EReal) ≤ (s i : EReal))}

/-- Definitional unfolding of `Optimization.concaveWassersteinDualVal`. -/
theorem concaveWassersteinDualVal_def {m N K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) (Ξ : Set (Fin m → ℝ)) (ζ : Fin N → (Fin m → ℝ))
    (δ : ℝ) (lk : Fin K → (Fin m → ℝ) → EReal) :
    concaveWassersteinDualVal e Ξ ζ δ lk =
      sInf {v : ℝ | ∃ (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin K → Fin m → ℝ),
        v = lam * δ + (N : ℝ)⁻¹ * ∑ i, s i ∧
        0 ≤ lam ∧
        (∀ i k, ‖coordDotFunctional e (z i k)‖ ≤ lam) ∧
        (∀ i k, ∀ ξ ∈ Ξ,
          ((z i k ⬝ᵥ ξ : ℝ) : EReal) + lk k ξ - ((z i k ⬝ᵥ ζ i : ℝ) : EReal) ≤ (s i : EReal))} := by
  rfl

/-- **Esfahani–Kuhn (2018) Theorem 4.2 — optimal-value strong duality for `0 < δ`**: without
requiring closedness of `Ξ` or lower semicontinuity of `-lk k`, the worst-case expectation over
the empirical 1-Wasserstein ball of radius `0 < δ` equals `concaveWassersteinDualVal`. -/
theorem esfahani_kuhn_concave_duality_eq_of_pos
    {m N K : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)} (hΞ : Convex ℝ Ξ)
    {ζ : Fin N → (Fin m → ℝ)} (hζ : ∀ i, ζ i ∈ Ξ)
    {δ : ℝ} (hδ : 0 < δ)
    {l : (Fin m → ℝ) → ℝ} (hl_meas : Measurable l)
    (hgrowth : ∃ C₁ C₂ : ℝ, ∀ ξ ∈ Ξ, |l ξ| ≤ C₁ + C₂ * ‖e.symm ξ‖)
    {lk : Fin K → (Fin m → ℝ) → EReal}
    (hlk_conv : ∀ k, Convex ℝ {p : (Fin m → ℝ) × ℝ | -lk k p.1 ≤ (p.2 : EReal)})
    (hlk_top : ∀ k, ∀ ξ ∈ Ξ, lk k ξ ≠ ⊤)
    (hlk_ne_bot : ∀ k, ∃ ξ₀ ∈ Ξ, lk k ξ₀ ≠ ⊥)
    (hl_eq : ∀ ξ ∈ Ξ, (l ξ : EReal) = ⨆ k : Fin K, lk k ξ) :
    sSup ((fun P ↦ ∫ v, l (e v) ∂P) ''
        ChanceConstrained.empiricalWassersteinBall 1 (e.symm '' Ξ) (e.symm ∘ ζ) δ) =
      concaveWassersteinDualVal e Ξ ζ δ lk := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have : SecondCountableTopology E := inferInstance
  obtain ⟨hf_meas, C₁, C₂, hgrowth_S⟩ :=
    measurable_and_linearGrowth_comp_equiv e hl_meas hgrowth
  have hξ_S : ∀ i : Fin N, (e.symm ∘ ζ) i ∈ e.symm '' Ξ := fun i ↦ ⟨ζ i, hζ i, rfl⟩
  let Ball := ChanceConstrained.empiricalWassersteinBall 1 (e.symm '' Ξ) (e.symm ∘ ζ) δ
  let PVal : ℝ := sSup ((fun P ↦ ∫ v, l (e v) ∂P) '' Ball)
  let D : Set ℝ := {v : ℝ | ∃ (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin K → Fin m → ℝ),
    v = lam * δ + (N : ℝ)⁻¹ * ∑ i, s i ∧
    0 ≤ lam ∧
    (∀ i k, ‖coordDotFunctional e (z i k)‖ ≤ lam) ∧
    (∀ i k, ∀ ξ ∈ Ξ,
      ((z i k ⬝ᵥ ξ : ℝ) : EReal) + lk k ξ - ((z i k ⬝ᵥ ζ i : ℝ) : EReal) ≤ (s i : EReal))}
  rw [concaveWassersteinDualVal_def]
  change PVal = sInf D
  have hbddP : BddAbove ((fun P ↦ ∫ v, l (e v) ∂P) '' Ball) := by
    dsimp only [Ball]
    rw [empiricalWassersteinBall_eq_finiteProbMeasure_uniform]
    exact bddAbove_integral_wassersteinAmbiguityBall_of_linearGrowth
      (isWeightVec_fin_uniform (N := N)) hδ.le hf_meas hgrowth_S
  have hball_ne : Ball.Nonempty :=
    ChanceConstrained.empiricalWassersteinBall_nonempty 1 _ _ δ (NeZero.pos N) hξ_S
  have hPVal_le_all : ∀ v ∈ D, PVal ≤ v := by
    rintro v ⟨lam, s, z, rfl, hlam, hnorm, hdual⟩
    refine csSup_le (hball_ne.image _) fun _ ⟨P, hP, heq⟩ ↦ heq ▸
      dual_feasible_imp_forall_integral_le e hζ hδ.le hl_meas hgrowth
        hlk_top hl_eq hlam le_rfl hnorm hdual P hP
  obtain ⟨lam, s, z, hlam, hobj, hnorm, hdual⟩ :=
    (esfahani_kuhn_concave_duality_le_iff e hΞ hζ hδ hl_meas hgrowth
      hlk_conv hlk_top hlk_ne_bot hl_eq PVal).mp fun P hP ↦ le_csSup hbddP ⟨P, hP, rfl⟩
  have hv₀D : lam * δ + (N : ℝ)⁻¹ * ∑ i, s i ∈ D := ⟨lam, s, z, rfl, hlam, hnorm, hdual⟩
  exact le_antisymm (le_csInf ⟨_, hv₀D⟩ hPVal_le_all)
    ((csInf_le ⟨PVal, hPVal_le_all⟩ hv₀D).trans hobj)

/-- **Esfahani–Kuhn (2018) Theorem 4.2 — optimal-value strong duality for all `0 ≤ δ`**: on a
closed convex support `Ξ`, when each `-lk k` is convex and lower semicontinuous, the worst-case
expectation over the empirical 1-Wasserstein ball of any radius `0 ≤ δ` (including `δ = 0`)
equals `concaveWassersteinDualVal`. -/
theorem esfahani_kuhn_concave_duality_eq
    {m N K : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin m → ℝ)) {Ξ : Set (Fin m → ℝ)}
    (hΞ_closed : IsClosed Ξ) (hΞ_conv : Convex ℝ Ξ)
    {ζ : Fin N → (Fin m → ℝ)} (hζ : ∀ i, ζ i ∈ Ξ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {l : (Fin m → ℝ) → ℝ} (hl_meas : Measurable l)
    (hgrowth : ∃ C₁ C₂ : ℝ, ∀ ξ ∈ Ξ, |l ξ| ≤ C₁ + C₂ * ‖e.symm ξ‖)
    {lk : Fin K → (Fin m → ℝ) → EReal}
    (hlk_conv : ∀ k, Convex ℝ {p : (Fin m → ℝ) × ℝ | -lk k p.1 ≤ (p.2 : EReal)})
    (hlk_lsc : ∀ k, LowerSemicontinuous (fun ξ ↦ -lk k ξ))
    (hlk_top : ∀ k, ∀ ξ ∈ Ξ, lk k ξ ≠ ⊤)
    (hlk_ne_bot : ∀ k, ∃ ξ₀ ∈ Ξ, lk k ξ₀ ≠ ⊥)
    (hl_eq : ∀ ξ ∈ Ξ, (l ξ : EReal) = ⨆ k : Fin K, lk k ξ) :
    sSup ((fun P ↦ ∫ v, l (e v) ∂P) ''
        ChanceConstrained.empiricalWassersteinBall 1 (e.symm '' Ξ) (e.symm ∘ ζ) δ) =
      concaveWassersteinDualVal e Ξ ζ δ lk := by
  classical
  rcases lt_or_eq_of_le hδ with hδ_pos | rfl
  · exact esfahani_kuhn_concave_duality_eq_of_pos e hΞ_conv hζ hδ_pos hl_meas hgrowth
      hlk_conv hlk_top hlk_ne_bot hl_eq
  · have : FiniteDimensional ℝ E := e.symm.finiteDimensional
    have : SecondCountableTopology E := inferInstance
    have : CompleteSpace E := inferInstance
    have : PolishSpace E := inferInstance
    have hξ_S : ∀ i : Fin N, (e.symm ∘ ζ) i ∈ e.symm '' Ξ := fun i ↦ ⟨ζ i, hζ i, rfl⟩
    have hprimal_zero :
        sSup ((fun P ↦ ∫ v, l (e v) ∂P) ''
          ChanceConstrained.empiricalWassersteinBall 1 (e.symm '' Ξ) (e.symm ∘ ζ) 0) =
          (N : ℝ)⁻¹ * ∑ i : Fin N, l (ζ i) := by
      rw [ChanceConstrained.empiricalWassersteinBall_zero_eq_singleton 1 (e.symm '' Ξ)
          (e.symm ∘ ζ) one_ne_zero (NeZero.pos N) hξ_S, Set.image_singleton, csSup_singleton,
        empiricalFiniteMeasure_eq_finiteProbMeasure_uniform,
        integral_finiteProbMeasure (e.symm ∘ ζ) (isWeightVec_fin_uniform (N := N)).nonneg,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
    rw [hprimal_zero, concaveWassersteinDualVal_def]
    let D₀ : Set ℝ := {v : ℝ | ∃ (lam : ℝ) (s : Fin N → ℝ) (z : Fin N → Fin K → Fin m → ℝ),
      v = lam * 0 + (N : ℝ)⁻¹ * ∑ i, s i ∧
      0 ≤ lam ∧
      (∀ i k, ‖coordDotFunctional e (z i k)‖ ≤ lam) ∧
      (∀ i k, ∀ ξ ∈ Ξ,
        ((z i k ⬝ᵥ ξ : ℝ) : EReal) + lk k ξ - ((z i k ⬝ᵥ ζ i : ℝ) : EReal) ≤ (s i : EReal))}
    change (N : ℝ)⁻¹ * ∑ i : Fin N, l (ζ i) = sInf D₀
    have hlb : ∀ v ∈ D₀, (N : ℝ)⁻¹ * ∑ i : Fin N, l (ζ i) ≤ v := by
      rintro v ⟨lam, s, z, rfl, _, _, hdual⟩
      rw [mul_zero, zero_add]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg N))
      have hli : (l (ζ i) : EReal) ≤ (s i : EReal) := by
        rw [hl_eq (ζ i) (hζ i)]
        refine iSup_le fun k ↦ ?_
        simpa only [add_sub_cancel_right] using
          (ereal_coe_add_sub_coe_le_coe_iff (hlk_top k (ζ i) (hζ i)) _ _ _).mp
            (hdual i k (ζ i) (hζ i))
      exact EReal.coe_le_coe_iff.mp hli
    have hex_eps : ∀ ε : ℝ, 0 < ε → ∃ v ∈ D₀, v ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, l (ζ i) + ε := by
      intro ε hε
      have hvec : ∀ (i : Fin N) (k : Fin K), ∃ z : Fin m → ℝ,
          ∀ ξ ∈ Ξ, ((z ⬝ᵥ ξ : ℝ) : EReal) + lk k ξ - ((z ⬝ᵥ ζ i : ℝ) : EReal) ≤
            ((l (ζ i) + ε : ℝ) : EReal) := by
        intro i k
        let fk : E → EReal := fun v ↦ if e v ∈ Ξ then -lk k (e v) else ⊤
        have hfk_bot : ∀ v, fk v ≠ ⊥ := fun v ↦ by
          dsimp only [fk]
          split_ifs with hv
          · exact fun hbot ↦ hlk_top k (e v) hv (EReal.neg_eq_bot_iff.mp hbot)
          · exact top_ne_bot
        have hlt : ((-(l (ζ i) + ε) : ℝ) : EReal) < fk (e.symm (ζ i)) := by
          simp only [fk, LinearEquiv.apply_symm_apply,
            ite_eq_left_iff.mpr (fun hn ↦ (hn (hζ i)).elim)]
          have hlk_le : lk k (ζ i) ≤ (l (ζ i) : EReal) := by
            rw [hl_eq (ζ i) (hζ i)]; exact le_iSup (fun k' ↦ lk k' (ζ i)) k
          have hneg_ge : ((-l (ζ i) : ℝ) : EReal) ≤ -lk k (ζ i) := by
            simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr hlk_le
          exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hneg_ge
        obtain ⟨ℓ, c, hle, hval_eq⟩ := TauCeti.exists_affine_le_of_lt
          (convex_epigraph_ite_neg e hΞ_conv (hlk_conv k))
          (lowerSemicontinuous_ite_neg e hΞ_closed (hlk_lsc k) (hlk_top k)) hfk_bot hlt
        obtain ⟨z, hz⟩ := eq_coordDotFunctional e ℓ
        refine ⟨z, fun ξ hξ ↦ ?_⟩
        rw [ereal_coe_add_sub_coe_le_coe_iff (hlk_top k ξ hξ)]
        have hξ_le := hle (e.symm ξ)
        simp only [hz, coordDotFunctional_apply, LinearEquiv.apply_symm_apply,
          ite_eq_left_iff.mpr (fun hn ↦ (hn hξ).elim)] at hξ_le
        rw [hz, coordDotFunctional_apply, LinearEquiv.apply_symm_apply] at hval_eq
        cases hlkv : lk k ξ with
        | bot => exact bot_le
        | top => exact (hlk_top k ξ hξ hlkv).elim
        | coe r =>
          rw [hlkv, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hξ_le
          rw [EReal.coe_le_coe_iff]; linarith
      choose z hz using hvec
      let lam : ℝ := ∑ i : Fin N, ∑ k : Fin K, ‖coordDotFunctional e (z i k)‖
      let s : Fin N → ℝ := fun i ↦ l (ζ i) + ε
      have hlam_nn : 0 ≤ lam :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hnorm : ∀ i k, ‖coordDotFunctional e (z i k)‖ ≤ lam := fun i k ↦
        (Finset.single_le_sum (f := fun k' ↦ ‖coordDotFunctional e (z i k')‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (f := fun i' ↦ ∑ k' : Fin K, ‖coordDotFunctional e (z i' k')‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
      have hv_eq : lam * 0 + (N : ℝ)⁻¹ * ∑ i : Fin N, s i =
          (N : ℝ)⁻¹ * ∑ i : Fin N, l (ζ i) + ε := by
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        simp only [s, mul_zero, zero_add, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
        rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
      exact ⟨lam * 0 + (N : ℝ)⁻¹ * ∑ i : Fin N, s i,
        ⟨lam, s, z, rfl, hlam_nn, hnorm, hz⟩, hv_eq.le⟩
    obtain ⟨v₁, hv₁D, _⟩ := hex_eps 1 zero_lt_one
    refine le_antisymm (le_csInf ⟨v₁, hv₁D⟩ hlb) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨v, hvD, hv_le⟩ := hex_eps ε hε
    exact (csInf_le ⟨_, hlb⟩ hvD).trans hv_le

end EsfahaniKuhnConcaveDuality

/-! ### 5. Non-degenerate witnesses -/

section Witnesses

/-- **Non-degenerate Slater duality witness and Slater-failure counterexample on `ℝ × ℝ`**:
1. Minimizing `-p.1` subject to the convex quadratic constraint `p.1 ^ 2 + p.2 ^ 2 - 1 ≤ 0`
   satisfies Slater's condition at `(0, 0)`, has optimal value `-1`, and attains strong duality
   at the unique nonnegative multiplier `ν 0 = 1 / 2`.
2. Minimizing `p.1` over the convex half-plane `{p : ℝ × ℝ | 0 < p.2}` subject to the convex
   quadratic-over-linear constraint `p.1 ^ 2 / p.2 ≤ 0` has nonempty feasible set and optimal
   value `0`, fails Slater's condition, and admits no nonnegative Lagrange multiplier. -/
theorem slater_duality_quadratic_witness :
    let f₀ : ℝ × ℝ → ℝ := fun p ↦ -p.1
    let g : Fin 1 → ℝ × ℝ → ℝ := fun _ p ↦ p.1 ^ 2 + p.2 ^ 2 - 1
    let C' : Set (ℝ × ℝ) := {p | 0 < p.2}
    let f₀' : ℝ × ℝ → ℝ := fun p ↦ p.1
    let g' : Fin 1 → ℝ × ℝ → ℝ := fun _ p ↦ p.1 ^ 2 / p.2
    (sInf (f₀ '' {p ∈ (Set.univ : Set (ℝ × ℝ)) | ∀ j, g j p ≤ 0}) = -1 ∧
      ∃ ν : Fin 1 → ℝ, (∀ j, 0 ≤ ν j) ∧
        (∀ p : ℝ × ℝ, -1 ≤ f₀ p + ∑ j, ν j * g j p) ∧ ν 0 = 1 / 2) ∧
    (Convex ℝ C' ∧ ConvexOn ℝ C' f₀' ∧ (∀ j, ConvexOn ℝ C' (g' j)) ∧
      sInf (f₀' '' {p ∈ C' | ∀ j, g' j p ≤ 0}) = 0 ∧
      ¬ (∃ ν : Fin 1 → ℝ, (∀ j, 0 ≤ ν j) ∧
        ∀ p ∈ C', 0 ≤ f₀' p + ∑ j, ν j * g' j p)) := by
  intro f₀ g C' f₀' g'
  have hg_conv : ∀ j : Fin 1, ConvexOn ℝ (Set.univ : Set (ℝ × ℝ)) (g j) := fun _ ↦
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [g, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
      nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2), mul_nonneg ha hb]⟩
  have hf₀_conv : ConvexOn ℝ (Set.univ : Set (ℝ × ℝ)) f₀ :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
      simp only [f₀, smul_eq_mul, Prod.smul_fst, Prod.fst_add]; linarith⟩
  have hlb1 : ∀ y ∈ f₀ '' {p ∈ (Set.univ : Set (ℝ × ℝ)) | ∀ j, g j p ≤ 0}, -1 ≤ y := by
    rintro _ ⟨p, ⟨_, hp⟩, rfl⟩
    have hsq : p.1 ^ 2 ≤ 1 := by linarith [hp 0, sq_nonneg p.2]
    have hp1 : p.1 ≤ 1 := by nlinarith [sq_nonneg (p.1 - 1)]
    simp only [f₀]; linarith
  have hmem1 : (-1 : ℝ) ∈ f₀ '' {p ∈ (Set.univ : Set (ℝ × ℝ)) | ∀ j, g j p ≤ 0} :=
    ⟨(1, 0), ⟨trivial, fun _ ↦ by simp [g]⟩, by simp [f₀]⟩
  have hval1 : sInf (f₀ '' {p ∈ (Set.univ : Set (ℝ × ℝ)) | ∀ j, g j p ≤ 0}) = -1 :=
    le_antisymm (csInf_le ⟨-1, hlb1⟩ hmem1) (le_csInf ⟨-1, hmem1⟩ hlb1)
  obtain ⟨ν, hν_nn, hν_le⟩ := exists_lagrangeMultiplier_of_slater_inf
    convex_univ hf₀_conv hg_conv ⟨(0, 0), trivial, fun _ ↦ by simp [g]⟩ ⟨-1, hlb1⟩
  rw [hval1] at hν_le
  have hν_eq : ν 0 = 1 / 2 := by
    have h3 : ∀ t : ℝ, 0 ≤ ν 0 * t ^ 2 + (2 * ν 0 - 1) * t := fun t ↦ by
      have ht := hν_le (1 + t, 0) trivial
      simp only [f₀, g, Fin.sum_univ_one] at ht
      linarith
    have hden : 0 < 2 * (ν 0 + 1) := by linarith [hν_nn 0]
    by_contra hne
    rcases lt_or_gt_of_ne (show 2 * ν 0 - 1 ≠ 0 from fun h0 ↦ hne (by linarith)) with hlt | hgt
    · have ht := h3 ((1 - 2 * ν 0) / (2 * (ν 0 + 1)))
      have ht_pos : 0 < (1 - 2 * ν 0) / (2 * (ν 0 + 1)) := div_pos (by linarith) hden
      have hmul : ν 0 * ((1 - 2 * ν 0) / (2 * (ν 0 + 1))) < 1 - 2 * ν 0 := by
        rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith [hν_nn 0]
      nlinarith
    · have ht := h3 (-((2 * ν 0 - 1) / (2 * (ν 0 + 1))))
      have ht_pos : 0 < (2 * ν 0 - 1) / (2 * (ν 0 + 1)) := div_pos (by linarith) hden
      have hmul : ν 0 * ((2 * ν 0 - 1) / (2 * (ν 0 + 1))) < 2 * ν 0 - 1 := by
        rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith [hν_nn 0]
      nlinarith
  have hC'_conv : Convex ℝ C' := fun x hx y hy a b ha hb hab ↦ by
    simp only [C', mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    exact by simpa only [mul_zero, add_zero] using convex_strict_combo ha hb hab hx hy
  have hf₀'_conv : ConvexOn ℝ C' f₀' :=
    ⟨hC'_conv, fun x _ y _ a b _ _ _ ↦ by
      simp only [f₀', smul_eq_mul, Prod.smul_fst, Prod.fst_add]; linarith⟩
  have hg'_conv : ∀ j : Fin 1, ConvexOn ℝ C' (g' j) := fun _ ↦
    ⟨hC'_conv, fun x hx y hy a b ha hb hab ↦ by
      simp only [C', mem_ofPred_eq] at hx hy
      have hden_pos : 0 < a * x.2 + b * y.2 := by
        simpa only [mul_zero, add_zero] using convex_strict_combo ha hb hab hx hy
      simp only [g', smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
      rw [div_le_iff₀ hden_pos]
      have hdiff : (a * (x.1 ^ 2 / x.2) + b * (y.1 ^ 2 / y.2)) * (a * x.2 + b * y.2) -
          (a * x.1 + b * y.1) ^ 2 = a * b * (x.1 * y.2 - y.1 * x.2) ^ 2 / (x.2 * y.2) := by
        field_simp [hx.ne', hy.ne']; ring
      have hnn : 0 ≤ a * b * (x.1 * y.2 - y.1 * x.2) ^ 2 / (x.2 * y.2) :=
        div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (mul_pos hx hy).le
      linarith⟩
  have hval2 : sInf (f₀' '' {p ∈ C' | ∀ j, g' j p ≤ 0}) = 0 := by
    have hset : f₀' '' {p ∈ C' | ∀ j, g' j p ≤ 0} = {0} := by
      ext r
      simp only [mem_image, mem_ofPred_eq, mem_singleton_iff, f₀', g', C']
      refine ⟨fun ⟨p, ⟨hp2, hpg⟩, heq⟩ ↦ ?_,
        fun hr ↦ by subst hr; exact ⟨(0, 1), ⟨zero_lt_one, fun _ ↦ by simp⟩, rfl⟩⟩
      have h0 := hpg 0
      rw [div_le_iff₀ hp2, zero_mul] at h0
      nlinarith [sq_nonneg p.1]
    rw [hset, csInf_singleton]
  have hno_mult : ¬ (∃ ν : Fin 1 → ℝ, (∀ j, 0 ≤ ν j) ∧
      ∀ p ∈ C', 0 ≤ f₀' p + ∑ j, ν j * g' j p) := by
    rintro ⟨μ, hμ_nn, hμ_le⟩
    have hpos_den : 0 < 2 * μ 0 + 1 := by linarith [hμ_nn 0]
    have hineq := hμ_le (-1, 2 * μ 0 + 1) hpos_den
    simp only [f₀', g', Fin.sum_univ_one] at hineq
    have hmul : 0 ≤ (-1 + μ 0 * ((-1 : ℝ) ^ 2 / (2 * μ 0 + 1))) * (2 * μ 0 + 1) :=
      mul_nonneg hineq hpos_den.le
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hpos_den.ne'] at hmul
    nlinarith [hμ_nn 0]
  exact ⟨⟨hval1, ν, hν_nn, fun p ↦ hν_le p trivial, hν_eq⟩,
    hC'_conv, hf₀'_conv, hg'_conv, hval2, hno_mult⟩

/-- **Non-degenerate Esfahani–Kuhn finite-max concave duality witness on `ℝ`**: for `m = 1`,
`N = 2`, `K = 2`, support `Ξ = [0, 2]`, empirical samples `ζ = ![![0], ![1]]`, and two-piece
concave maximum loss `l(ξ) = max (ξ 0 - 1) (1 - ξ 0) = |ξ 0 - 1|`, the worst-case 1-Wasserstein
expectation equals `concaveWassersteinDualVal` and evaluates to `1` at radius `δ = 1 / 2` and to
`1 / 2` at radius `δ = 0`. -/
theorem esfahani_kuhn_concave_duality_witness :
    let e : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
    let Ξ : Set (Fin 1 → ℝ) := {ξ | 0 ≤ ξ 0 ∧ ξ 0 ≤ 2}
    let ζ : Fin 2 → Fin 1 → ℝ := ![![0], ![1]]
    let l : (Fin 1 → ℝ) → ℝ := fun ξ ↦ max (ξ 0 - 1) (1 - ξ 0)
    let lk : Fin 2 → (Fin 1 → ℝ) → EReal :=
      ![fun ξ ↦ ((ξ 0 - 1 : ℝ) : EReal), fun ξ ↦ ((1 - ξ 0 : ℝ) : EReal)]
    (sSup ((fun P ↦ ∫ v, l (e v) ∂P) ''
        ChanceConstrained.empiricalWassersteinBall 1 (e.symm '' Ξ) (e.symm ∘ ζ) (1 / 2)) = 1 ∧
      concaveWassersteinDualVal e Ξ ζ (1 / 2) lk = 1) ∧
    (sSup ((fun P ↦ ∫ v, l (e v) ∂P) ''
        ChanceConstrained.empiricalWassersteinBall 1 (e.symm '' Ξ) (e.symm ∘ ζ) 0) = 1 / 2 ∧
      concaveWassersteinDualVal e Ξ ζ 0 lk = 1 / 2) := by
  intro e Ξ ζ l lk
  have hΞ_closed : IsClosed Ξ :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le (continuous_apply 0) continuous_const)
  have hΞ_conv : Convex ℝ Ξ := fun x ⟨hx0, hx2⟩ y ⟨hy0, hy2⟩ a b ha hb hab ↦ by
    simp only [Ξ, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  have hζ : ∀ i : Fin 2, ζ i ∈ Ξ := fun i ↦ by
    rcases hfin2 i with rfl | rfl <;> simp [Ξ, ζ]
  have hl_meas : Measurable l :=
    ((measurable_pi_apply 0).sub measurable_const).max
      (measurable_const.sub (measurable_pi_apply 0))
  have hgrowth : ∃ C₁ C₂ : ℝ, ∀ ξ ∈ Ξ, |l ξ| ≤ C₁ + C₂ * ‖e.symm ξ‖ := by
    refine ⟨1, 1, fun ξ _ ↦ ?_⟩
    have he_symm : e.symm ξ = ξ 0 := rfl
    rw [he_symm, Real.norm_eq_abs]
    have hmax : l ξ = |ξ 0 - 1| := by
      dsimp only [l]; rw [abs_eq_max_neg]; simp [neg_sub]
    rw [hmax, abs_abs]
    have htri : |ξ 0 - 1| ≤ |ξ 0| + 1 := by simpa using abs_sub (ξ 0) (1 : ℝ)
    linarith
  have hlk_conv : ∀ k : Fin 2, Convex ℝ {p : (Fin 1 → ℝ) × ℝ | -lk k p.1 ≤ (p.2 : EReal)} := by
    intro k
    rcases hfin2 k with rfl | rfl
    · rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
      simp only [mem_ofPred_eq, lk, Matrix.cons_val_zero, ← EReal.coe_neg,
        EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx₁ hx₂ ⊢
      nlinarith
    · rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
      simp only [mem_ofPred_eq, lk, Matrix.cons_val_one, Matrix.cons_val_zero, ← EReal.coe_neg,
        EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx₁ hx₂ ⊢
      nlinarith
  have hlk_lsc : ∀ k : Fin 2, LowerSemicontinuous (fun ξ ↦ -lk k ξ) := by
    intro k
    rcases hfin2 k with rfl | rfl
    · have heq : (fun ξ : Fin 1 → ℝ ↦ -lk 0 ξ) = fun ξ ↦ ((1 - ξ 0 : ℝ) : EReal) := by
        ext ξ; simp only [lk, Matrix.cons_val_zero, ← EReal.coe_neg, neg_sub]
      rw [heq]
      exact (continuous_coe_real_ereal.comp
        (continuous_const.sub (continuous_apply 0))).lowerSemicontinuous
    · have heq : (fun ξ : Fin 1 → ℝ ↦ -lk 1 ξ) = fun ξ ↦ ((ξ 0 - 1 : ℝ) : EReal) := by
        ext ξ; simp only [lk, Matrix.cons_val_one, Matrix.cons_val_zero, ← EReal.coe_neg, neg_sub]
      rw [heq]
      exact (continuous_coe_real_ereal.comp
        ((continuous_apply 0).sub continuous_const)).lowerSemicontinuous
  have hlk_top : ∀ k : Fin 2, ∀ ξ ∈ Ξ, lk k ξ ≠ ⊤ := fun k ξ _ ↦ by
    rcases hfin2 k with rfl | rfl <;> exact EReal.coe_ne_top _
  have hlk_ne_bot : ∀ k : Fin 2, ∃ ξ₀ ∈ Ξ, lk k ξ₀ ≠ ⊥ := fun k ↦
    ⟨![0], by simp [Ξ], by rcases hfin2 k with rfl | rfl <;> exact EReal.coe_ne_bot _⟩
  have hl_eq : ∀ ξ ∈ Ξ, (l ξ : EReal) = ⨆ k : Fin 2, lk k ξ := fun ξ _ ↦ by
    refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
    · rcases le_total (ξ 0 - 1) (1 - ξ 0) with hle | hle
      · rw [show l ξ = 1 - ξ 0 from max_eq_right hle]
        exact le_iSup (fun k : Fin 2 ↦ lk k ξ) 1
      · rw [show l ξ = ξ 0 - 1 from max_eq_left hle]
        exact le_iSup (fun k : Fin 2 ↦ lk k ξ) 0
    · rcases hfin2 k with rfl | rfl
      · exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)
      · exact EReal.coe_le_coe_iff.mpr (le_max_right _ _)
  have hnorm_coord : ∀ a : Fin 1 → ℝ, ‖coordDotFunctional e a‖ = |a 0| := fun a ↦ by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_) ?_
    · simp only [coordDotFunctional_apply, dotProduct, Fin.sum_univ_one, Real.norm_eq_abs]
      have hex : e x 0 = x := rfl
      rw [hex, abs_mul]
    · have h1 := (coordDotFunctional e a).le_opNorm (1 : ℝ)
      simp only [coordDotFunctional_apply, dotProduct, Fin.sum_univ_one, Real.norm_eq_abs,
        norm_one, mul_one] at h1
      have he1 : e (1 : ℝ) 0 = 1 := rfl
      rwa [he1, mul_one] at h1
  have hdual_half : concaveWassersteinDualVal e Ξ ζ (1 / 2) lk = 1 := by
    rw [concaveWassersteinDualVal_def]
    let z₀ : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ k ↦ if k = 0 then ![-1] else ![1]
    have hmem1 : (1 : ℝ) ∈ {v : ℝ |
        ∃ (lam : ℝ) (s : Fin 2 → ℝ) (z : Fin 2 → Fin 2 → Fin 1 → ℝ),
          v = lam * (1 / 2) + (2 : ℝ)⁻¹ * ∑ i, s i ∧
          0 ≤ lam ∧
          (∀ i k, ‖coordDotFunctional e (z i k)‖ ≤ lam) ∧
          (∀ i k, ∀ ξ ∈ Ξ,
            ((z i k ⬝ᵥ ξ : ℝ) : EReal) + lk k ξ - ((z i k ⬝ᵥ ζ i : ℝ) : EReal) ≤
              (s i : EReal))} := by
      refine ⟨1, ![1, 0], z₀, by norm_num [Fin.sum_univ_two], zero_le_one, ?_, ?_⟩
      · intro _ k
        rw [hnorm_coord]
        rcases hfin2 k with rfl | rfl <;> simp [z₀]
      · intro i k ξ _
        rcases hfin2 i with rfl | rfl <;>
          rcases hfin2 k with rfl | rfl <;>
          (simp only [z₀, lk, ζ, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, ite_true, one_ne_zero, ite_false]
           rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
           linarith)
    have hlb1 : ∀ v ∈ {v : ℝ |
        ∃ (lam : ℝ) (s : Fin 2 → ℝ) (z : Fin 2 → Fin 2 → Fin 1 → ℝ),
          v = lam * (1 / 2) + (2 : ℝ)⁻¹ * ∑ i, s i ∧
          0 ≤ lam ∧
          (∀ i k, ‖coordDotFunctional e (z i k)‖ ≤ lam) ∧
          (∀ i k, ∀ ξ ∈ Ξ,
            ((z i k ⬝ᵥ ξ : ℝ) : EReal) + lk k ξ - ((z i k ⬝ᵥ ζ i : ℝ) : EReal) ≤
              (s i : EReal))}, (1 : ℝ) ≤ v := by
      rintro v ⟨lam, s, z, rfl, _, hnorm, hdual⟩
      have hs0 := hdual 0 1 ![0] (by simp [Ξ])
      simp only [lk, ζ, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hs0
      have hs1 := hdual 1 0 ![2] (by simp [Ξ])
      simp only [lk, ζ, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hs1
      have hz10 : |z 1 0 0| ≤ lam := by rw [← hnorm_coord]; exact hnorm 1 0
      rw [Fin.sum_univ_two]
      linarith [neg_abs_le (z 1 0 0)]
    exact le_antisymm (csInf_le ⟨1, hlb1⟩ hmem1) (le_csInf ⟨1, hmem1⟩ hlb1)
  have heq_half := esfahani_kuhn_concave_duality_eq e hΞ_closed hΞ_conv hζ
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hl_meas hgrowth hlk_conv hlk_lsc hlk_top hlk_ne_bot hl_eq
  have heq_zero := esfahani_kuhn_concave_duality_eq e hΞ_closed hΞ_conv hζ
    (le_rfl : (0 : ℝ) ≤ 0) hl_meas hgrowth hlk_conv hlk_lsc hlk_top hlk_ne_bot hl_eq
  have hprimal_zero : sSup ((fun P ↦ ∫ v, l (e v) ∂P) ''
      ChanceConstrained.empiricalWassersteinBall 1 (e.symm '' Ξ) (e.symm ∘ ζ) 0) = 1 / 2 := by
    have hξ_S : ∀ i : Fin 2, (e.symm ∘ ζ) i ∈ e.symm '' Ξ := fun i ↦ ⟨ζ i, hζ i, rfl⟩
    rw [ChanceConstrained.empiricalWassersteinBall_zero_eq_singleton 1 _ _ one_ne_zero
      (by decide) hξ_S, Set.image_singleton, csSup_singleton,
      empiricalFiniteMeasure_eq_finiteProbMeasure_uniform,
      integral_finiteProbMeasure (e.symm ∘ ζ) (isWeightVec_fin_uniform (N := 2)).nonneg]
    simp only [Fin.sum_univ_two, Function.comp_apply, LinearEquiv.apply_symm_apply,
      smul_eq_mul, ζ, l, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨⟨heq_half.trans hdual_half, hdual_half⟩, ⟨hprimal_zero, heq_zero.symm.trans hprimal_zero⟩⟩

end Witnesses

end Optimization
