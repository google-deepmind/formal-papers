/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.FenchelRockafellar

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Slater Duality for Inequality-Constrained Convex Programs

Lagrangian value duality (weak duality, dual attainment without requiring primal minimizer
existence, strong zero-duality-gap theorem under Slater's constraint qualification) for finite
systems of convex inequality constraints on an arbitrary real vector space, together with the dual
concave maximization formulation and strict duality-gap sharpness witnesses.

## Main declarations

* `Optimization.ineqPrimalVal`, `Optimization.ineqDualFun`, `Optimization.ineqDualDomain`,
  `Optimization.ineqDualVal`: primal value, Lagrangian dual function, effective nonnegative dual
  domain, and dual value for convex inequality minimization `inf_{x ∈ C, g x ≤ 0} f₀ x`.
* `Optimization.convex_ineqDualDomain`, `Optimization.concaveOn_ineqDualFun`,
  `Optimization.ineqDualFun_le_ineqPrimalVal`, `Optimization.ineqDualVal_le_ineqPrimalVal`:
  convexity of the dual domain, concavity of the dual function, and weak duality.
* `Optimization.exists_ineqDual_attainment_of_hasSlaterCondition`,
  `Optimization.ineqDualVal_eq_ineqPrimalVal_of_hasSlaterCondition`: Slater dual attainment and
  zero duality gap without assuming primal minimizer attainment.
* `Optimization.concaveIneqLagrangian`, `Optimization.concaveIneqPrimalVal`,
  `Optimization.concaveIneqDualFun`, `Optimization.concaveIneqDualDomain`,
  `Optimization.concaveIneqDualVal`, `Optimization.concaveIneqPrimalVal_le_concaveIneqDualFun`,
  `Optimization.concaveIneqPrimalVal_le_concaveIneqDualVal`,
  `Optimization.exists_concaveIneqDual_attainment_of_hasSlaterCondition`,
  `Optimization.concaveIneqDualVal_eq_concaveIneqPrimalVal_of_hasSlaterCondition`: corresponding
  weak and strong Slater duality for concave maximization `sup_{x ∈ C, g x ≤ 0} f₀ x`.
* `Optimization.exists_slater_strong_duality_real`, `Optimization.slater_strict_duality_gap_real`:
  concrete real witnesses for Slater strong duality (including unattained primal infimum) and a
  strict duality gap when Slater's condition fails.

## References

* Gokberk Yaylali, Dionysios S. Kalogerias, *Stochastic Resource Allocation via Dual Tail
  Waterfilling*, arXiv:2312.01251 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology BigOperators
open scoped Pointwise
open TauCeti

namespace Optimization

/-! ### Inequality-Constrained Convex Minimization Duality -/

section IneqSlaterDuality

variable {E ι : Type*}

/-- Primal optimal value `inf_{x ∈ ineqFeasibleSet C g} f₀ x` in `ℝ` for an inequality-constrained
program over domain `C` with inequality constraints `g i x ≤ 0`. -/
@[expose] def ineqPrimalVal (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) : ℝ :=
  sInf (f₀ '' ineqFeasibleSet C g)

/-- Defining formula of `Optimization.ineqPrimalVal`. -/
theorem ineqPrimalVal_def (C : Set E) (f₀ : E → ℝ) :
    ineqPrimalVal C f₀ = fun g : ι → E → ℝ ↦ sInf (f₀ '' ineqFeasibleSet C g) := rfl

/-- Unfolding formula of `Optimization.ineqPrimalVal`. -/
theorem ineqPrimalVal_apply (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    ineqPrimalVal C f₀ g = sInf (f₀ '' ineqFeasibleSet C g) := rfl

/-- Any feasible point upper-bounds `Optimization.ineqPrimalVal` when bounded below. -/
theorem ineqPrimalVal_le {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    (hbdd : BddBelow (f₀ '' ineqFeasibleSet C g)) {x : E} (hx : x ∈ ineqFeasibleSet C g) :
    ineqPrimalVal C f₀ g ≤ f₀ x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- Any uniform lower bound on `f₀` over `ineqFeasibleSet C g` bounds
`Optimization.ineqPrimalVal` from below when the feasible set is nonempty. -/
theorem le_ineqPrimalVal {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ} {a : ℝ}
    (hne : (ineqFeasibleSet C g).Nonempty) (ha : ∀ x ∈ ineqFeasibleSet C g, a ≤ f₀ x) :
    a ≤ ineqPrimalVal C f₀ g :=
  le_csInf (hne.image f₀) fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ ha x hx

section FintypeIneq

variable [Fintype ι]

/-- Lagrangian dual function `inf_{x ∈ C} ineqLagrangian f₀ g x lam` in `ℝ`. -/
@[expose] def ineqDualFun (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) (lam : ι → ℝ) : ℝ :=
  sInf ((fun x ↦ ineqLagrangian f₀ g x lam) '' C)

/-- Defining formula of `Optimization.ineqDualFun`. -/
theorem ineqDualFun_def (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    ineqDualFun C f₀ g = fun lam ↦ sInf ((fun x ↦ ineqLagrangian f₀ g x lam) '' C) := rfl

/-- Unfolding formula of `Optimization.ineqDualFun`. -/
theorem ineqDualFun_apply (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) (lam : ι → ℝ) :
    ineqDualFun C f₀ g lam = sInf ((fun x ↦ ineqLagrangian f₀ g x lam) '' C) := rfl

/-- Any `x ∈ C` upper-bounds `Optimization.ineqDualFun` when the Lagrangian is bounded below
on `C`. -/
theorem ineqDualFun_le {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ} {lam : ι → ℝ}
    (hbdd : BddBelow ((fun x ↦ ineqLagrangian f₀ g x lam) '' C)) {x : E} (hx : x ∈ C) :
    ineqDualFun C f₀ g lam ≤ ineqLagrangian f₀ g x lam :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- Any uniform lower bound on the Lagrangian over nonempty `C` lower-bounds
`Optimization.ineqDualFun`. -/
theorem le_ineqDualFun {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ} {lam : ι → ℝ} {a : ℝ}
    (hne : C.Nonempty) (ha : ∀ x ∈ C, a ≤ ineqLagrangian f₀ g x lam) :
    a ≤ ineqDualFun C f₀ g lam :=
  le_csInf (hne.image _) fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ ha x hx

/-- Effective nonnegative dual domain `{lam ≥ 0 | BddBelow ((fun x ↦ L x lam) '' C)}`, avoiding
junk `sInf = 0` values at multipliers where the Lagrangian is unbounded below on `C`. -/
@[expose] def ineqDualDomain (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) : Set (ι → ℝ) :=
  {lam : ι → ℝ | (∀ i, 0 ≤ lam i) ∧ BddBelow ((fun x ↦ ineqLagrangian f₀ g x lam) '' C)}

/-- Defining formula of `Optimization.ineqDualDomain`. -/
theorem ineqDualDomain_def (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    ineqDualDomain C f₀ g =
      {lam : ι → ℝ | (∀ i, 0 ≤ lam i) ∧ BddBelow ((fun x ↦ ineqLagrangian f₀ g x lam) '' C)} :=
  rfl

/-- Membership characterization for `Optimization.ineqDualDomain`. -/
theorem mem_ineqDualDomain_iff {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ} {lam : ι → ℝ} :
    lam ∈ ineqDualDomain C f₀ g ↔
      (∀ i, 0 ≤ lam i) ∧ BddBelow ((fun x ↦ ineqLagrangian f₀ g x lam) '' C) := Iff.rfl

private lemma ineqLagrangian_convex_comb (f₀ : E → ℝ) (g : ι → E → ℝ) (x : E)
    (lam₁ lam₂ : ι → ℝ) {a b : ℝ} (hab : a + b = 1) :
    ineqLagrangian f₀ g x (a • lam₁ + b • lam₂) =
      a * ineqLagrangian f₀ g x lam₁ + b * ineqLagrangian f₀ g x lam₂ := by
  simp only [ineqLagrangian_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : ι, (a * lam₁ i + b * lam₂ i) * g i x =
      a * (∑ i : ι, lam₁ i * g i x) + b * (∑ i : ι, lam₂ i * g i x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  calc
    f₀ x + (a * ∑ i, lam₁ i * g i x + b * ∑ i, lam₂ i * g i x)
        = (a + b) * f₀ x + a * ∑ i, lam₁ i * g i x + b * ∑ i, lam₂ i * g i x := by
          rw [hab, one_mul]; ring
    _ = a * (f₀ x + ∑ i, lam₁ i * g i x) + b * (f₀ x + ∑ i, lam₂ i * g i x) := by ring

/-- The effective dual domain `Optimization.ineqDualDomain C f₀ g` is convex. -/
theorem convex_ineqDualDomain (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    Convex ℝ (ineqDualDomain C f₀ g) := by
  rintro lam₁ ⟨hnn₁, M₁, hM₁⟩ lam₂ ⟨hnn₂, M₂, hM₂⟩ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hnn₁ i)) (mul_nonneg hb (hnn₂ i)),
    a * M₁ + b * M₂, ?_⟩
  rintro _ ⟨x, hxC, rfl⟩
  dsimp only
  rw [ineqLagrangian_convex_comb f₀ g x lam₁ lam₂ hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (hM₁ ⟨x, hxC, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (hM₂ ⟨x, hxC, rfl⟩) hb)

/-- The dual function `Optimization.ineqDualFun C f₀ g` is concave on
`Optimization.ineqDualDomain C f₀ g`. -/
theorem concaveOn_ineqDualFun (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    ConcaveOn ℝ (ineqDualDomain C f₀ g) (ineqDualFun C f₀ g) := by
  refine ⟨convex_ineqDualDomain C f₀ g, fun lam₁ hlam₁ lam₂ hlam₂ a b ha hb hab ↦ ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [ineqDualFun_apply]
  · refine le_ineqDualFun hC fun x hxC ↦ ?_
    rw [ineqLagrangian_convex_comb f₀ g x lam₁ lam₂ hab]
    simpa only [smul_eq_mul] using
      add_le_add (mul_le_mul_of_nonneg_left (ineqDualFun_le hlam₁.2 hxC) ha)
        (mul_le_mul_of_nonneg_left (ineqDualFun_le hlam₂.2 hxC) hb)

/-- Boundedness below of the Lagrangian on `C` at any nonnegative multiplier implies boundedness
below of `f₀` on `ineqFeasibleSet C g`. -/
theorem bddBelow_ineqObjective_of_bddBelow_ineqLagrangian {C : Set E} {f₀ : E → ℝ}
    {g : ι → E → ℝ} {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hbdd : BddBelow ((fun x ↦ ineqLagrangian f₀ g x lam) '' C)) :
    BddBelow (f₀ '' ineqFeasibleSet C g) := by
  rcases hbdd with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_ineqFeasibleSet_iff] at hx
  rcases hx with ⟨hxC, hgx⟩
  have h1 : M ≤ ineqLagrangian f₀ g x lam := hM ⟨x, hxC, rfl⟩
  have h2 : ∑ i : ι, lam i * g i x ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (hgx i)
  rw [ineqLagrangian_def] at h1
  linarith

/-- Weak duality for a single dual-feasible multiplier `lam ∈ Optimization.ineqDualDomain`. -/
theorem ineqDualFun_le_ineqPrimalVal {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ} {lam : ι → ℝ}
    (hne : (ineqFeasibleSet C g).Nonempty) (hlam : lam ∈ ineqDualDomain C f₀ g) :
    ineqDualFun C f₀ g lam ≤ ineqPrimalVal C f₀ g := by
  refine le_ineqPrimalVal hne fun x hxfeas ↦ ?_
  rw [mem_ineqFeasibleSet_iff] at hxfeas
  have h1 : ineqDualFun C f₀ g lam ≤ ineqLagrangian f₀ g x lam :=
    ineqDualFun_le hlam.2 hxfeas.1
  have h2 : ∑ i : ι, lam i * g i x ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam.1 i) (hxfeas.2 i)
  rw [ineqLagrangian_def] at h1
  linarith

/-- Dual optimal value `sup_{lam ∈ ineqDualDomain C f₀ g} ineqDualFun C f₀ g lam` in `ℝ`. -/
@[expose] def ineqDualVal (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) : ℝ :=
  sSup (ineqDualFun C f₀ g '' ineqDualDomain C f₀ g)

/-- Defining formula of `Optimization.ineqDualVal`. -/
theorem ineqDualVal_def (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    ineqDualVal C f₀ g = sSup (ineqDualFun C f₀ g '' ineqDualDomain C f₀ g) := rfl

/-- Unfolding formula of `Optimization.ineqDualVal`. -/
theorem ineqDualVal_apply (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    ineqDualVal C f₀ g = sSup (ineqDualFun C f₀ g '' ineqDualDomain C f₀ g) := rfl

/-- **Weak Lagrangian duality**: whenever both the primal feasible set and the effective dual
domain are nonempty, `ineqDualVal C f₀ g ≤ ineqPrimalVal C f₀ g`. -/
theorem ineqDualVal_le_ineqPrimalVal {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    (hne : (ineqFeasibleSet C g).Nonempty) (hdual_ne : (ineqDualDomain C f₀ g).Nonempty) :
    ineqDualVal C f₀ g ≤ ineqPrimalVal C f₀ g := by
  rw [ineqDualVal_apply]
  refine csSup_le (hdual_ne.image _) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact ineqDualFun_le_ineqPrimalVal hne hlam

/-- **Slater dual attainment theorem (without primal minimizer attainment).** For convex `C`,
`ConvexOn ℝ C f₀`, `ConvexOn ℝ C (g i)`, and `HasSlaterCondition C g`, if `f₀` is bounded below
on `ineqFeasibleSet C g`, then there exists a dual multiplier `lamBar ∈ ineqDualDomain C f₀ g`
such that `ineqPrimalVal C f₀ g ≤ ineqLagrangian f₀ g x lamBar` for all `x ∈ C`,
`ineqDualFun C f₀ g lamBar = ineqPrimalVal C f₀ g`, and `lamBar` maximizes `ineqDualFun C f₀ g`
on `ineqDualDomain C f₀ g`. -/
theorem exists_ineqDual_attainment_of_hasSlaterCondition
    [AddCommGroup E] [Module ℝ E] {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    (hC : Convex ℝ C) (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i))
    (hsl : HasSlaterCondition C g) (hbdd : BddBelow (f₀ '' ineqFeasibleSet C g)) :
    ∃ lamBar ∈ ineqDualDomain C f₀ g,
      (∀ x ∈ C, ineqPrimalVal C f₀ g ≤ ineqLagrangian f₀ g x lamBar) ∧
        ineqDualFun C f₀ g lamBar = ineqPrimalVal C f₀ g ∧
        IsMaxOn (ineqDualFun C f₀ g) (ineqDualDomain C f₀ g) lamBar := by
  classical
  have hfeas_ne : (ineqFeasibleSet C g).Nonempty := hsl.nonempty_ineqFeasibleSet
  set p : ℝ := ineqPrimalVal C f₀ g
  let V := (ι → ℝ) × ℝ
  let W : Set V := {q : V | ∃ x ∈ C, (∀ i, g i x ≤ q.1 i) ∧ f₀ x - p ≤ q.2}
  let K : Set V := (Set.pi Set.univ fun _ : ι ↦ Iio (0 : ℝ)) ×ˢ Iio (0 : ℝ)
  have hK_conv : Convex ℝ K := (convex_pi fun _ _ ↦ convex_Iio (0 : ℝ)).prod (convex_Iio (0 : ℝ))
  have hK_open : IsOpen K := (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Iio).prod isOpen_Iio
  have hW_conv : Convex ℝ W := by
    rintro ⟨u₁, r₁⟩ ⟨x₁, hx₁C, hg₁, hf₁⟩ ⟨u₂, r₂⟩ ⟨x₂, hx₂C, hg₂, hf₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hC hx₁C hx₂C ha hb hab, fun i ↦ ((hg i).2 hx₁C hx₂C ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hg₁ i) ha) (mul_le_mul_of_nonneg_left (hg₂ i) hb)),
      ?_⟩
    have hconv₀ : f₀ (a • x₁ + b • x₂) ≤ a * f₀ x₁ + b * f₀ x₂ := hf₀.2 hx₁C hx₂C ha hb hab
    have hp_eq : p = a * p + b * p := by rw [← add_mul, hab, one_mul]
    change f₀ (a • x₁ + b • x₂) - p ≤ a * r₁ + b * r₂
    linarith [mul_le_mul_of_nonneg_left hf₁ ha, mul_le_mul_of_nonneg_left hf₂ hb]
  have hdisj : Disjoint K W := Set.disjoint_left.2 fun ⟨u, r⟩ ⟨hu, hr⟩ ⟨x, hxC, hgx, hfx⟩ ↦ by
    have hp_le : p ≤ f₀ x := ineqPrimalVal_le hbdd
      (mem_ineqFeasibleSet_iff.2 ⟨hxC, fun i ↦ (hgx i).trans (hu i (mem_univ i)).le⟩)
    have hr' : r < 0 := hr
    linarith
  obtain ⟨Ψ, α, hΨK, hΨW⟩ := geometric_hahn_banach_open hK_conv hK_open hW_conv hdisj
  have hα_nonpos : α ≤ 0 := by
    have hcont : Continuous (fun ε : ℝ ↦ Ψ ((0 : ι → ℝ), ε)) :=
      Ψ.continuous.comp (continuous_const.prodMk continuous_id)
    have h0 : Ψ ((0 : ι → ℝ), (0 : ℝ)) = 0 := map_zero Ψ
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, α ≤ Ψ ((0 : ι → ℝ), ε) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      obtain ⟨y, ⟨x, hxfeas, rfl⟩, hy_lt⟩ :=
        (csInf_lt_iff hbdd (hfeas_ne.image f₀)).1 (lt_add_of_pos_right p hε)
      rw [mem_ineqFeasibleSet_iff] at hxfeas
      have hmemW : ((0 : ι → ℝ), ε) ∈ W :=
        ⟨x, hxfeas.1, hxfeas.2, by dsimp; linarith⟩
      exact hΨW _ hmemW
    exact ge_of_tendsto ((hcont.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds) hev
  have hα_nonneg : 0 ≤ α := by
    by_contra! hα_neg
    have hcont : Continuous (fun ε : ℝ ↦ Ψ ((fun _ : ι ↦ -ε), -ε)) :=
      Ψ.continuous.comp ((continuous_pi fun _ ↦ continuous_neg).prodMk continuous_neg)
    have h0 : Ψ ((fun _ : ι ↦ -(0 : ℝ)), -(0 : ℝ)) = 0 := by
      rw [show ((fun _ : ι ↦ -(0 : ℝ)), -(0 : ℝ)) = (0 : V) by ext <;> simp, map_zero]
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, Ψ ((fun _ : ι ↦ -ε), -ε) ≤ α := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (hΨK ((fun _ : ι ↦ -ε), -ε) ⟨fun _ _ ↦ neg_neg_of_pos hε, neg_neg_of_pos hε⟩).le
    linarith [le_of_tendsto ((hcont.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds) hev]
  have hα0 : α = 0 := le_antisymm hα_nonpos hα_nonneg
  subst hα0
  set μ : ι → ℝ := fun i ↦ Ψ (Pi.single i 1, 0)
  set μ₀ : ℝ := Ψ (0, 1)
  have hΨ_decomp (u : ι → ℝ) (r : ℝ) : Ψ (u, r) = (∑ i, μ i * u i) + μ₀ * r := by
    have hur : ((u, r) : V) =
        (∑ i, u i • ((Pi.single i (1 : ℝ)), (0 : ℝ))) + r • ((0 : ι → ℝ), (1 : ℝ)) := by
      ext i
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hur, map_add, map_sum, map_smul, smul_eq_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    · ring
  have hΨ_ne : Ψ ≠ 0 := fun h0 ↦ by
    have hlt := hΨK ((fun _ : ι ↦ (-1 : ℝ)), (-1 : ℝ)) ⟨fun _ _ ↦ by norm_num, by norm_num⟩
    simp [h0] at hlt
  have hS_nn : 0 ≤ ∑ i, |μ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (μ i)
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ by
    by_contra! hμ_neg
    have hneg_pos : 0 < -μ j := neg_pos.2 hμ_neg
    set S := (∑ i, |μ i|) + |μ₀| + 1
    set R := S / (-μ j) + 1
    have hR_gt1 : 1 < R := lt_add_of_pos_left 1 (div_pos (by positivity) hneg_pos)
    let u : ι → ℝ := Function.update (fun _ ↦ (-1 : ℝ)) j (-R)
    have hlt := hΨK (u, -1) ⟨fun i _ ↦ by
      by_cases hij : i = j
      · subst hij; simp [u]; linarith
      · simp [u, hij], by norm_num⟩
    rw [hΨ_decomp] at hlt
    have hsum_split : ∑ i, μ i * u i = μ j * (-R) + ∑ i ∈ Finset.univ.erase j, μ i * (-1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [u]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [u, Finset.ne_of_mem_erase hi]
    have h1 : ∑ i ∈ Finset.univ.erase j, -(μ i * (-1)) ≤ ∑ i, |μ i| :=
      (Finset.sum_le_sum fun i _ ↦ by simpa using le_abs_self (μ i)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg (μ i))
    rw [Finset.sum_neg_distrib] at h1
    have hμ₀_ge : -|μ₀| ≤ μ₀ * (-1) := by simpa using neg_abs_le (-μ₀)
    have hmain : μ j * (-R) = S + (-μ j) := by
      rw [show μ j * (-R) = (-μ j) * R by ring]
      simp only [R]
      rw [mul_add, mul_div_cancel₀ _ hneg_pos.ne', mul_one]
    have hS_def : S = (∑ i, |μ i|) + |μ₀| + 1 := rfl
    linarith
  have hμ₀_nn : 0 ≤ μ₀ := by
    by_contra! hμ₀_neg
    have hneg_pos : 0 < -μ₀ := neg_pos.2 hμ₀_neg
    set S := (∑ i, |μ i|) + 1
    set R := S / (-μ₀) + 1
    have hlt := hΨK ((fun _ : ι ↦ (-1 : ℝ)), -R)
      ⟨fun _ _ ↦ by norm_num, neg_neg_of_pos (add_pos (div_pos (by positivity) hneg_pos) one_pos)⟩
    rw [hΨ_decomp] at hlt
    have h1 : ∑ i, -(μ i * (-1)) ≤ ∑ i, |μ i| :=
      Finset.sum_le_sum fun i _ ↦ by simpa using le_abs_self (μ i)
    rw [Finset.sum_neg_distrib] at h1
    have hmain : μ₀ * (-R) = S + (-μ₀) := by
      rw [show μ₀ * (-R) = (-μ₀) * R by ring]
      simp only [R]
      rw [mul_add, mul_div_cancel₀ _ hneg_pos.ne', mul_one]
    have hS_def : S = (∑ i, |μ i|) + 1 := rfl
    linarith
  obtain ⟨xHat, hxHatC, hxHat_sl⟩ := hasSlaterCondition_iff.1 hsl
  have hμ₀_pos : 0 < μ₀ := lt_of_le_of_ne hμ₀_nn fun h0 ↦ by
    have hex_pos : ∃ j, 0 < μ j := by
      by_contra! hall
      have hμ_zero : ∀ j, μ j = 0 := fun j ↦ le_antisymm (hall j) (hμ_nn j)
      exact hΨ_ne <| ContinuousLinearMap.ext fun ⟨u, r⟩ ↦ by rw [hΨ_decomp, ← h0]; simp [hμ_zero]
    obtain ⟨j, hj_pos⟩ := hex_pos
    have hge := hΨW (fun i ↦ g i xHat, f₀ xHat - p) ⟨xHat, hxHatC, fun _ ↦ le_rfl, le_rfl⟩
    rw [hΨ_decomp, ← h0, zero_mul, add_zero] at hge
    have hsum_neg : ∑ i, μ i * g i xHat < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      exact add_lt_of_lt_of_nonpos (mul_neg_of_pos_of_neg hj_pos (hxHat_sl j))
        (Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ_nn i) (hxHat_sl i).le)
    linarith
  let lamBar : ι → ℝ := fun i ↦ μ i / μ₀
  have hlam_nn : ∀ i, 0 ≤ lamBar i := fun i ↦ div_nonneg (hμ_nn i) hμ₀_pos.le
  have hlag_ge : ∀ x ∈ C, p ≤ ineqLagrangian f₀ g x lamBar := fun x hxC ↦ by
    have hge := hΨW (fun i ↦ g i x, f₀ x - p) ⟨x, hxC, fun _ ↦ le_rfl, le_rfl⟩
    rw [hΨ_decomp] at hge
    have hdiv := mul_le_mul_of_nonneg_left hge (inv_nonneg.2 hμ₀_pos.le)
    rw [mul_zero, mul_add, Finset.mul_sum, inv_mul_cancel_left₀ hμ₀_pos.ne'] at hdiv
    have hsum_eq : ∑ i, μ₀⁻¹ * (μ i * g i x) = ∑ i, lamBar i * g i x :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [lamBar, div_eq_mul_inv]; ring
    rw [hsum_eq] at hdiv
    rw [ineqLagrangian_def]
    linarith
  have hbdd_lag : BddBelow ((fun x ↦ ineqLagrangian f₀ g x lamBar) '' C) :=
    ⟨p, fun _ ⟨x, hxC, hx_eq⟩ ↦ hx_eq ▸ hlag_ge x hxC⟩
  have hdom : lamBar ∈ ineqDualDomain C f₀ g := ⟨hlam_nn, hbdd_lag⟩
  have hC_ne : C.Nonempty := ⟨xHat, hxHatC⟩
  have hdual_eq : ineqDualFun C f₀ g lamBar = p :=
    le_antisymm (ineqDualFun_le_ineqPrimalVal hfeas_ne hdom) (le_ineqDualFun hC_ne hlag_ge)
  refine ⟨lamBar, hdom, hlag_ge, hdual_eq, fun lam hlam ↦ ?_⟩
  rw [hdual_eq]
  exact ineqDualFun_le_ineqPrimalVal hfeas_ne hlam

/-- **Slater strong duality theorem (zero duality gap):** under convexity of `C`, `f₀`, and `g`,
Slater's condition, and primal boundedness below, `ineqDualVal C f₀ g = ineqPrimalVal C f₀ g`. -/
theorem ineqDualVal_eq_ineqPrimalVal_of_hasSlaterCondition
    [AddCommGroup E] [Module ℝ E] {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    (hC : Convex ℝ C) (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i))
    (hsl : HasSlaterCondition C g) (hbdd : BddBelow (f₀ '' ineqFeasibleSet C g)) :
    ineqDualVal C f₀ g = ineqPrimalVal C f₀ g := by
  obtain ⟨lamBar, hdom, _, hdual_eq, _⟩ :=
    exists_ineqDual_attainment_of_hasSlaterCondition hC hf₀ hg hsl hbdd
  have hweak := ineqDualVal_le_ineqPrimalVal hsl.nonempty_ineqFeasibleSet ⟨lamBar, hdom⟩
  have hge : ineqDualFun C f₀ g lamBar ≤ ineqDualVal C f₀ g := by
    rw [ineqDualVal_apply]
    exact le_csSup ⟨ineqPrimalVal C f₀ g, fun _ ⟨lam, hlam, h_eq⟩ ↦
      h_eq ▸ ineqDualFun_le_ineqPrimalVal hsl.nonempty_ineqFeasibleSet hlam⟩ ⟨lamBar, hdom, rfl⟩
  linarith

end FintypeIneq

end IneqSlaterDuality

/-! ### Inequality-Constrained Concave Maximization Duality -/

section ConcaveIneqSlaterDuality

variable {E ι : Type*}

/-- Primal optimal value `sup_{x ∈ ineqFeasibleSet C g} f₀ x` in `ℝ`. -/
@[expose] def concaveIneqPrimalVal (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) : ℝ :=
  sSup (f₀ '' ineqFeasibleSet C g)

/-- Defining formula of `Optimization.concaveIneqPrimalVal`. -/
theorem concaveIneqPrimalVal_def (C : Set E) (f₀ : E → ℝ) :
    concaveIneqPrimalVal C f₀ = fun g : ι → E → ℝ ↦ sSup (f₀ '' ineqFeasibleSet C g) := rfl

/-- Unfolding formula of `Optimization.concaveIneqPrimalVal`. -/
theorem concaveIneqPrimalVal_apply (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    concaveIneqPrimalVal C f₀ g = sSup (f₀ '' ineqFeasibleSet C g) := rfl

private lemma image_neg_eq_neg_image {α : Type*} (h : α → ℝ) (S : Set α) :
    (-h) '' S = -(h '' S) := by
  ext y
  simp only [Set.mem_image, Set.mem_neg, Pi.neg_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩
  · rintro ⟨x, hx, hxy⟩; exact ⟨x, hx, by linarith⟩

private lemma bddBelow_neg_iff {s : Set ℝ} : BddBelow (-s) ↔ BddAbove s :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨-m, fun _ hx ↦ le_neg.1 (hm (Set.neg_mem_neg.2 hx))⟩,
   fun ⟨M, hM⟩ ↦ ⟨-M, fun _ hx ↦ neg_le.1 (hM (Set.mem_neg.1 hx))⟩⟩

/-- Negation duality between `Optimization.concaveIneqPrimalVal` and
`Optimization.ineqPrimalVal`. -/
theorem concaveIneqPrimalVal_eq_neg_ineqPrimalVal (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    concaveIneqPrimalVal C f₀ g = -ineqPrimalVal C (-f₀) g := by
  rw [concaveIneqPrimalVal_apply, ineqPrimalVal_apply, image_neg_eq_neg_image, Real.sInf_neg,
    neg_neg]

section FintypeConcave

variable [Fintype ι]

/-- Concave-maximization Lagrangian `f₀ x - ∑ i, lam i * g i x` for maximizing `f₀` subject to
inequality constraints `g i x ≤ 0` with multipliers `lam i ≥ 0`. -/
@[expose] def concaveIneqLagrangian (f₀ : E → ℝ) (g : ι → E → ℝ) (x : E) (lam : ι → ℝ) : ℝ :=
  f₀ x - ∑ i, lam i * g i x

/-- Defining formula of `Optimization.concaveIneqLagrangian`. -/
theorem concaveIneqLagrangian_def (f₀ : E → ℝ) (g : ι → E → ℝ) :
    concaveIneqLagrangian f₀ g = fun x lam ↦ f₀ x - ∑ i, lam i * g i x := rfl

/-- Unfolding formula of `Optimization.concaveIneqLagrangian`. -/
theorem concaveIneqLagrangian_apply (f₀ : E → ℝ) (g : ι → E → ℝ) (x : E) (lam : ι → ℝ) :
    concaveIneqLagrangian f₀ g x lam = f₀ x - ∑ i, lam i * g i x := rfl

/-- Negation duality between `Optimization.concaveIneqLagrangian` and `ineqLagrangian`. -/
theorem concaveIneqLagrangian_eq_neg_ineqLagrangian (f₀ : E → ℝ) (g : ι → E → ℝ)
    (x : E) (lam : ι → ℝ) :
    concaveIneqLagrangian f₀ g x lam = -ineqLagrangian (-f₀) g x lam := by
  simp [concaveIneqLagrangian_apply, ineqLagrangian_def]
  ring

/-- Dual function `sup_{x ∈ C} concaveIneqLagrangian f₀ g x lam` in `ℝ`. -/
@[expose] def concaveIneqDualFun (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) (lam : ι → ℝ) : ℝ :=
  sSup ((fun x ↦ concaveIneqLagrangian f₀ g x lam) '' C)

/-- Defining formula of `Optimization.concaveIneqDualFun`. -/
theorem concaveIneqDualFun_def (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    concaveIneqDualFun C f₀ g =
      fun lam ↦ sSup ((fun x ↦ concaveIneqLagrangian f₀ g x lam) '' C) := rfl

/-- Unfolding formula of `Optimization.concaveIneqDualFun`. -/
theorem concaveIneqDualFun_apply (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) (lam : ι → ℝ) :
    concaveIneqDualFun C f₀ g lam = sSup ((fun x ↦ concaveIneqLagrangian f₀ g x lam) '' C) := rfl

/-- Negation duality between `Optimization.concaveIneqDualFun` and
`Optimization.ineqDualFun`. -/
theorem concaveIneqDualFun_eq_neg_ineqDualFun (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ)
    (lam : ι → ℝ) :
    concaveIneqDualFun C f₀ g lam = -ineqDualFun C (-f₀) g lam := by
  have himg : (fun x ↦ ineqLagrangian (-f₀) g x lam) '' C =
      -((fun x ↦ concaveIneqLagrangian f₀ g x lam) '' C) := by
    ext y
    simp only [Set.mem_image, Set.mem_neg, concaveIneqLagrangian_eq_neg_ineqLagrangian]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩
    · rintro ⟨x, hx, hxy⟩; exact ⟨x, hx, by linarith⟩
  rw [concaveIneqDualFun_apply, ineqDualFun_apply, himg, Real.sInf_neg, neg_neg]

/-- Effective nonnegative dual domain `{lam ≥ 0 | BddAbove ((fun x ↦ concaveIneqLagrangian f₀ g x
lam) '' C)}` for concave maximization. -/
@[expose] def concaveIneqDualDomain (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) : Set (ι → ℝ) :=
  {lam : ι → ℝ | (∀ i, 0 ≤ lam i) ∧ BddAbove ((fun x ↦ concaveIneqLagrangian f₀ g x lam) '' C)}

/-- Defining formula of `Optimization.concaveIneqDualDomain`. -/
theorem concaveIneqDualDomain_def (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    concaveIneqDualDomain C f₀ g =
      {lam : ι → ℝ | (∀ i, 0 ≤ lam i) ∧
        BddAbove ((fun x ↦ concaveIneqLagrangian f₀ g x lam) '' C)} := rfl

/-- Membership characterization for `Optimization.concaveIneqDualDomain`. -/
theorem mem_concaveIneqDualDomain_iff {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ} {lam : ι → ℝ} :
    lam ∈ concaveIneqDualDomain C f₀ g ↔
      (∀ i, 0 ≤ lam i) ∧ BddAbove ((fun x ↦ concaveIneqLagrangian f₀ g x lam) '' C) := Iff.rfl

private lemma mem_concaveIneqDualDomain_iff_mem_ineqDualDomain {C : Set E} {f₀ : E → ℝ}
    {g : ι → E → ℝ} {lam : ι → ℝ} :
    lam ∈ concaveIneqDualDomain C f₀ g ↔ lam ∈ ineqDualDomain C (-f₀) g := by
  have himg : (fun x ↦ ineqLagrangian (-f₀) g x lam) '' C =
      -((fun x ↦ concaveIneqLagrangian f₀ g x lam) '' C) := by
    ext y
    simp only [Set.mem_image, Set.mem_neg, concaveIneqLagrangian_eq_neg_ineqLagrangian]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩
    · rintro ⟨x, hx, hxy⟩; exact ⟨x, hx, by linarith⟩
  rw [mem_concaveIneqDualDomain_iff, mem_ineqDualDomain_iff, himg, bddBelow_neg_iff]

/-- Dual optimal value `inf_{lam ∈ concaveIneqDualDomain C f₀ g} concaveIneqDualFun C f₀ g lam`
in `ℝ`. -/
@[expose] def concaveIneqDualVal (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) : ℝ :=
  sInf (concaveIneqDualFun C f₀ g '' concaveIneqDualDomain C f₀ g)

/-- Defining formula of `Optimization.concaveIneqDualVal`. -/
theorem concaveIneqDualVal_def (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    concaveIneqDualVal C f₀ g =
      sInf (concaveIneqDualFun C f₀ g '' concaveIneqDualDomain C f₀ g) := rfl

/-- Unfolding formula of `Optimization.concaveIneqDualVal`. -/
theorem concaveIneqDualVal_apply (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    concaveIneqDualVal C f₀ g =
      sInf (concaveIneqDualFun C f₀ g '' concaveIneqDualDomain C f₀ g) := rfl

/-- Negation duality between `Optimization.concaveIneqDualVal` and
`Optimization.ineqDualVal`. -/
theorem concaveIneqDualVal_eq_neg_ineqDualVal (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    concaveIneqDualVal C f₀ g = -ineqDualVal C (-f₀) g := by
  have hset : concaveIneqDualFun C f₀ g '' concaveIneqDualDomain C f₀ g =
      -(ineqDualFun C (-f₀) g '' ineqDualDomain C (-f₀) g) := by
    ext y
    simp only [Set.mem_image, Set.mem_neg, mem_concaveIneqDualDomain_iff_mem_ineqDualDomain,
      concaveIneqDualFun_eq_neg_ineqDualFun]
    constructor
    · rintro ⟨lam, hlam, rfl⟩; exact ⟨lam, hlam, by ring⟩
    · rintro ⟨lam, hlam, hy⟩; exact ⟨lam, hlam, by linarith⟩
  rw [concaveIneqDualVal_apply, ineqDualVal_apply, hset, Real.sInf_neg]

/-- Convexity of the effective dual domain for concave maximization. -/
theorem convex_concaveIneqDualDomain (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    Convex ℝ (concaveIneqDualDomain C f₀ g) := by
  have hset : concaveIneqDualDomain C f₀ g = ineqDualDomain C (-f₀) g :=
    Set.ext fun _ ↦ mem_concaveIneqDualDomain_iff_mem_ineqDualDomain
  rw [hset]
  exact convex_ineqDualDomain C (-f₀) g

/-- Convexity of the dual function on `Optimization.concaveIneqDualDomain`. -/
theorem convexOn_concaveIneqDualFun (C : Set E) (f₀ : E → ℝ) (g : ι → E → ℝ) :
    ConvexOn ℝ (concaveIneqDualDomain C f₀ g) (concaveIneqDualFun C f₀ g) := by
  have hset : concaveIneqDualDomain C f₀ g = ineqDualDomain C (-f₀) g :=
    Set.ext fun _ ↦ mem_concaveIneqDualDomain_iff_mem_ineqDualDomain
  have hfun : concaveIneqDualFun C f₀ g = -(ineqDualFun C (-f₀) g) := by
    ext lam; exact concaveIneqDualFun_eq_neg_ineqDualFun C f₀ g lam
  rw [hset, hfun]
  exact (concaveOn_ineqDualFun C (-f₀) g).neg

/-- Weak duality for a single dual-feasible multiplier in concave maximization. -/
theorem concaveIneqPrimalVal_le_concaveIneqDualFun {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    {lam : ι → ℝ} (hne : (ineqFeasibleSet C g).Nonempty)
    (hlam : lam ∈ concaveIneqDualDomain C f₀ g) :
    concaveIneqPrimalVal C f₀ g ≤ concaveIneqDualFun C f₀ g lam := by
  rw [concaveIneqPrimalVal_eq_neg_ineqPrimalVal, concaveIneqDualFun_eq_neg_ineqDualFun,
    neg_le_neg_iff]
  exact ineqDualFun_le_ineqPrimalVal hne (mem_concaveIneqDualDomain_iff_mem_ineqDualDomain.1 hlam)

/-- **Weak Lagrangian duality for concave maximization**: whenever both the primal feasible set
and the effective dual domain are nonempty, `concaveIneqPrimalVal ≤ concaveIneqDualVal`. -/
theorem concaveIneqPrimalVal_le_concaveIneqDualVal {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    (hne : (ineqFeasibleSet C g).Nonempty)
    (hdual_ne : (concaveIneqDualDomain C f₀ g).Nonempty) :
    concaveIneqPrimalVal C f₀ g ≤ concaveIneqDualVal C f₀ g := by
  rw [concaveIneqPrimalVal_eq_neg_ineqPrimalVal, concaveIneqDualVal_eq_neg_ineqDualVal,
    neg_le_neg_iff]
  obtain ⟨lam, hlam⟩ := hdual_ne
  exact ineqDualVal_le_ineqPrimalVal hne
    ⟨lam, mem_concaveIneqDualDomain_iff_mem_ineqDualDomain.1 hlam⟩

/-- **Slater dual attainment theorem for concave maximization**: under convexity of `C` and `g`,
concavity of `f₀` on `C`, Slater's condition, and primal boundedness above, there exists a dual
multiplier `lamBar ∈ concaveIneqDualDomain C f₀ g` attaining zero duality gap. -/
theorem exists_concaveIneqDual_attainment_of_hasSlaterCondition
    [AddCommGroup E] [Module ℝ E] {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    (hC : Convex ℝ C) (hf₀ : ConcaveOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i))
    (hsl : HasSlaterCondition C g) (hbdd : BddAbove (f₀ '' ineqFeasibleSet C g)) :
    ∃ lamBar ∈ concaveIneqDualDomain C f₀ g,
      (∀ x ∈ C, concaveIneqLagrangian f₀ g x lamBar ≤ concaveIneqPrimalVal C f₀ g) ∧
        concaveIneqDualFun C f₀ g lamBar = concaveIneqPrimalVal C f₀ g ∧
        IsMinOn (concaveIneqDualFun C f₀ g) (concaveIneqDualDomain C f₀ g) lamBar := by
  have hbdd_neg : BddBelow ((-f₀) '' ineqFeasibleSet C g) := by
    rw [image_neg_eq_neg_image]
    exact bddBelow_neg_iff.2 hbdd
  obtain ⟨lamBar, hdom, hlag, hdual_eq, hmax⟩ :=
    exists_ineqDual_attainment_of_hasSlaterCondition hC hf₀.neg hg hsl hbdd_neg
  refine ⟨lamBar, mem_concaveIneqDualDomain_iff_mem_ineqDualDomain.2 hdom,
    fun x hxC ↦ ?_, ?_, fun lam hlam ↦ ?_⟩
  · rw [concaveIneqLagrangian_eq_neg_ineqLagrangian, concaveIneqPrimalVal_eq_neg_ineqPrimalVal,
      neg_le_neg_iff]
    exact hlag x hxC
  · rw [concaveIneqDualFun_eq_neg_ineqDualFun, concaveIneqPrimalVal_eq_neg_ineqPrimalVal,
      hdual_eq]
  · change concaveIneqDualFun C f₀ g lamBar ≤ concaveIneqDualFun C f₀ g lam
    rw [concaveIneqDualFun_eq_neg_ineqDualFun, concaveIneqDualFun_eq_neg_ineqDualFun,
      neg_le_neg_iff]
    exact hmax (mem_concaveIneqDualDomain_iff_mem_ineqDualDomain.1 hlam)

/-- **Slater strong duality theorem for concave maximization (`P* = D*`)**. -/
theorem concaveIneqDualVal_eq_concaveIneqPrimalVal_of_hasSlaterCondition
    [AddCommGroup E] [Module ℝ E] {C : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ}
    (hC : Convex ℝ C) (hf₀ : ConcaveOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i))
    (hsl : HasSlaterCondition C g) (hbdd : BddAbove (f₀ '' ineqFeasibleSet C g)) :
    concaveIneqDualVal C f₀ g = concaveIneqPrimalVal C f₀ g := by
  have hbdd_neg : BddBelow ((-f₀) '' ineqFeasibleSet C g) := by
    rw [image_neg_eq_neg_image]
    exact bddBelow_neg_iff.2 hbdd
  rw [concaveIneqDualVal_eq_neg_ineqDualVal, concaveIneqPrimalVal_eq_neg_ineqPrimalVal,
    ineqDualVal_eq_ineqPrimalVal_of_hasSlaterCondition hC hf₀.neg hg hsl hbdd_neg]

end FintypeConcave

end ConcaveIneqSlaterDuality

/-! ### Real Strong Duality and Strict Duality-Gap Witnesses -/

section Witnesses

private lemma convexOn_exp_neg_univ : ConvexOn ℝ (Set.univ : Set ℝ) fun x : ℝ ↦ Real.exp (-x) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h := convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
    have heq : -(a * x + b * y) = a * -x + b * -y := by ring
    simpa [smul_eq_mul, heq] using h⟩

/-- Concrete witness of Slater strong duality with dual attainment and no primal minimizer:
for `C = univ : Set ℝ`, `f₀ x = Real.exp x`, and `g _ x = x - 1`, Slater's condition holds,
`ineqPrimalVal C f₀ g = 0` is not attained on `ineqFeasibleSet C g = Set.Iic 1`, yet
`ineqDualVal C f₀ g = 0 = ineqPrimalVal C f₀ g`, attained at `lamBar = 0`. -/
theorem exists_slater_strong_duality_real {ι : Type*} [Fintype ι] [Unique ι] :
    let C : Set ℝ := Set.univ
    let f₀ : ℝ → ℝ := Real.exp
    let g : ι → ℝ → ℝ := fun _ x ↦ x - 1
    HasSlaterCondition C g ∧
      (¬ ∃ x ∈ ineqFeasibleSet C g, IsMinOn f₀ (ineqFeasibleSet C g) x) ∧
      ineqPrimalVal C f₀ g = 0 ∧ ineqDualVal C f₀ g = 0 ∧
      ineqDualFun C f₀ g 0 = ineqPrimalVal C f₀ g := by
  dsimp only
  have hsl : HasSlaterCondition (Set.univ : Set ℝ) (fun _ : ι ↦ fun x : ℝ ↦ x - 1) :=
    hasSlaterCondition_iff.2 ⟨0, mem_univ 0, fun _ ↦ by norm_num⟩
  have hfeas_eq :
      ineqFeasibleSet (Set.univ : Set ℝ) (fun _ : ι ↦ fun x : ℝ ↦ x - 1) = Set.Iic 1 := by
    ext x
    simp [mem_ineqFeasibleSet_iff]
  have hno_min :
      ¬ ∃ x ∈ ineqFeasibleSet (Set.univ : Set ℝ) (fun _ : ι ↦ fun x : ℝ ↦ x - 1),
        IsMinOn Real.exp
          (ineqFeasibleSet (Set.univ : Set ℝ) (fun _ : ι ↦ fun x : ℝ ↦ x - 1)) x := by
    rintro ⟨x, hx, hmin⟩
    have hx1 : x - 1 ∈ ineqFeasibleSet (Set.univ : Set ℝ) (fun _ : ι ↦ fun x : ℝ ↦ x - 1) := by
      rw [hfeas_eq] at hx ⊢
      exact mem_Iic.2 (by linarith [mem_Iic.1 hx])
    have hle : Real.exp x ≤ Real.exp (x - 1) := hmin hx1
    have hlt : Real.exp (x - 1) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hprimal_zero :
      ineqPrimalVal (Set.univ : Set ℝ) Real.exp (fun _ : ι ↦ fun x : ℝ ↦ x - 1) = 0 := by
    apply le_antisymm
    · by_contra! hpos
      have hex : ∃ n : ℕ, Real.exp (-(n : ℝ)) <
          ineqPrimalVal (Set.univ : Set ℝ) Real.exp (fun _ : ι ↦ fun x : ℝ ↦ x - 1) := by
        obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
          ((Real.tendsto_exp_atBot.comp
            (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually
              (gt_mem_nhds hpos))
        exact ⟨n, hn n le_rfl⟩
      obtain ⟨n, hn⟩ := hex
      have hfeas_n : -(n : ℝ) ∈
          ineqFeasibleSet (Set.univ : Set ℝ) (fun _ : ι ↦ fun x : ℝ ↦ x - 1) := by
        rw [hfeas_eq]
        exact mem_Iic.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hle := ineqPrimalVal_le ⟨0, fun _ ⟨x, _, hx_eq⟩ ↦ hx_eq ▸ (Real.exp_pos x).le⟩ hfeas_n
      linarith
    · refine le_ineqPrimalVal hsl.nonempty_ineqFeasibleSet fun x _ ↦ (Real.exp_pos x).le
  have hdual0 :
      ineqDualFun (Set.univ : Set ℝ) Real.exp (fun _ : ι ↦ fun x : ℝ ↦ x - 1) 0 = 0 := by
    rw [ineqDualFun_apply]
    simp only [ineqLagrangian_zero_right, Set.image_univ]
    apply le_antisymm
    · by_contra! hpos
      obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
        ((Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually
            (gt_mem_nhds hpos))
      have hle : sInf (Set.range Real.exp) ≤ Real.exp (-(n : ℝ)) :=
        csInf_le ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ (Real.exp_pos x).le⟩ ⟨-(n : ℝ), rfl⟩
      have hlt : Real.exp (-(n : ℝ)) < sInf (Set.range Real.exp) := hn n le_rfl
      linarith
    · exact le_csInf (Set.range_nonempty Real.exp) fun _ ⟨x, hx⟩ ↦ hx ▸ (Real.exp_pos x).le
  have hdual_val :
      ineqDualVal (Set.univ : Set ℝ) Real.exp (fun _ : ι ↦ fun x : ℝ ↦ x - 1) = 0 := by
    have hg_conv : ∀ _ : ι, ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ x - 1) :=
      fun _ ↦ (convexOn_id convex_univ).sub (concaveOn_const 1 convex_univ)
    rw [ineqDualVal_eq_ineqPrimalVal_of_hasSlaterCondition convex_univ convexOn_exp hg_conv hsl
      ⟨0, fun _ ⟨x, _, hx_eq⟩ ↦ hx_eq ▸ (Real.exp_pos x).le⟩, hprimal_zero]
  exact ⟨hsl, hno_min, hprimal_zero, hdual_val, hdual0.trans hprimal_zero.symm⟩

/-- **Sharpness of Slater's condition for strong value duality**: on `ℝ × ℝ` with convex domain
`C = {(x, y) | 0 < y}`, convex objective `f₀ (x, y) = Real.exp (-x)`, and convex constraint
`g _ (x, y) = x ^ 2 / y`, Slater's condition fails, `ineqPrimalVal C f₀ g = 1`, and
`ineqDualVal C f₀ g = 0 < 1 = ineqPrimalVal C f₀ g`. -/
theorem slater_strict_duality_gap_real {ι : Type*} [Fintype ι] [Unique ι] :
    let C : Set (ℝ × ℝ) := {p | 0 < p.2}
    let f₀ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-p.1)
    let g : ι → ℝ × ℝ → ℝ := fun _ p ↦ p.1 ^ 2 / p.2
    Convex ℝ C ∧ ConvexOn ℝ C f₀ ∧ (∀ i, ConvexOn ℝ C (g i)) ∧ ¬ HasSlaterCondition C g ∧
      ineqPrimalVal C f₀ g = 1 ∧ ineqDualVal C f₀ g = 0 ∧
      ineqDualVal C f₀ g < ineqPrimalVal C f₀ g := by
  dsimp only
  let C : Set (ℝ × ℝ) := {p | 0 < p.2}
  let f₀ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-p.1)
  let g : ι → ℝ × ℝ → ℝ := fun _ p ↦ p.1 ^ 2 / p.2
  have hC : Convex ℝ C := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
    have hp₁' : 0 < p₁.2 := hp₁
    have hp₂' : 0 < p₂.2 := hp₂
    change 0 < (a • p₁ + b • p₂).2
    rcases (lt_or_eq_of_le ha) with ha_pos | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp₁') (mul_nonneg hb (le_of_lt hp₂'))
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      simpa using hp₂'
  have hf₀ : ConvexOn ℝ C f₀ := ⟨hC, fun p₁ _ p₂ _ a b ha hb hab ↦ by
    have h := convexOn_exp_neg_univ.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
    simpa [f₀, smul_eq_mul] using h⟩
  have hg : ∀ i : ι, ConvexOn ℝ C (g i) := fun _ ↦ ⟨hC, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
    have hp₁' : 0 < p₁.2 := hp₁
    have hp₂' : 0 < p₂.2 := hp₂
    have hden : 0 < a * p₁.2 + b * p₂.2 := by
      rcases lt_or_eq_of_le ha with ha_pos | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp₁') (mul_nonneg hb hp₂'.le)
      · have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, zero_add, one_mul]
        exact hp₂'
    change (a * p₁.1 + b * p₂.1) ^ 2 / (a * p₁.2 + b * p₂.2) ≤
      a * (p₁.1 ^ 2 / p₁.2) + b * (p₂.1 ^ 2 / p₂.2)
    rw [div_le_iff₀ hden]
    have hid :
        (a * (p₁.1 ^ 2 / p₁.2) + b * (p₂.1 ^ 2 / p₂.2)) * (a * p₁.2 + b * p₂.2) -
          (a * p₁.1 + b * p₂.1) ^ 2 =
        a * b * (p₁.1 * p₂.2 - p₂.1 * p₁.2) ^ 2 / (p₁.2 * p₂.2) := by
      have hp₁ne : p₁.2 ≠ 0 := hp₁'.ne'
      have hp₂ne : p₂.2 ≠ 0 := hp₂'.ne'
      field_simp
      ring
    have hnonneg : 0 ≤ a * b * (p₁.1 * p₂.2 - p₂.1 * p₁.2) ^ 2 / (p₁.2 * p₂.2) := by positivity
    linarith⟩
  have hno_sl : ¬ HasSlaterCondition C g := fun h ↦ by
    obtain ⟨p, hpC, hp_lt⟩ := hasSlaterCondition_iff.1 h
    have hp2 : 0 < p.2 := hpC
    have hnonneg : 0 ≤ p.1 ^ 2 / p.2 := div_nonneg (sq_nonneg p.1) hp2.le
    linarith [hp_lt default]
  have hfeas_eq : ineqFeasibleSet C g = {p : ℝ × ℝ | p.1 = 0 ∧ 0 < p.2} := by
    ext p
    simp only [mem_ineqFeasibleSet_iff, C, g, mem_ofPred_eq]
    constructor
    · rintro ⟨hp2, hle⟩
      have h0 : p.1 ^ 2 / p.2 = 0 := le_antisymm (hle default) (div_nonneg (sq_nonneg _) hp2.le)
      rw [div_eq_zero_iff] at h0
      exact ⟨sq_eq_zero_iff.1 (h0.resolve_right hp2.ne'), hp2⟩
    · rintro ⟨hp1, hp2⟩
      exact ⟨hp2, fun _ ↦ by simp [hp1]⟩
  have hprimal : ineqPrimalVal C f₀ g = 1 := by
    have himg : f₀ '' ineqFeasibleSet C g = {1} := by
      ext y
      simp only [Set.mem_image, hfeas_eq, mem_ofPred_eq, mem_singleton_iff, f₀]
      constructor
      · rintro ⟨p, ⟨hp1, _⟩, rfl⟩; simp [hp1]
      · rintro rfl; exact ⟨(0, 1), ⟨rfl, one_pos⟩, by simp⟩
    rw [ineqPrimalVal_apply, himg, csInf_singleton]
  have hdual_val : ineqDualVal C f₀ g = 0 := by
    have hdual_fun_eq : ∀ lam ∈ ineqDualDomain C f₀ g, ineqDualFun C f₀ g lam = 0 := by
      intro lam hlam
      have hlam_nn : 0 ≤ lam default := hlam.1 default
      apply le_antisymm
      · set r := ineqDualFun C f₀ g lam
        by_contra! hpos
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          ((Real.tendsto_exp_atBot.comp
            (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually
              (gt_mem_nhds (div_pos hpos (by norm_num : (0 : ℝ) < 2))))
        set x : ℝ := (N : ℝ)
        set y : ℝ := (lam default * x ^ 2 + 1) / (r / 2)
        have hx_exp : Real.exp (-x) < r / 2 := hN N le_rfl
        have hy_pos : 0 < y := div_pos (by positivity) (by positivity)
        have hlam_term : lam default * (x ^ 2 / y) < r / 2 := by
          have h1 : lam default * x ^ 2 < lam default * x ^ 2 + 1 := by linarith
          calc
            lam default * (x ^ 2 / y)
                = (lam default * x ^ 2) / ((lam default * x ^ 2 + 1) / (r / 2)) := by
                  simp only [y, mul_div_assoc]
            _ = (r / 2) * (lam default * x ^ 2 / (lam default * x ^ 2 + 1)) := by
                  have hr0 : r ≠ 0 := hpos.ne'
                  have hden0 : lam default * x ^ 2 + 1 ≠ 0 := by positivity
                  field_simp
            _ < (r / 2) * 1 := by
                  apply mul_lt_mul_of_pos_left _ (by positivity)
                  rw [div_lt_one (by positivity)]
                  exact h1
            _ = r / 2 := mul_one _
        have hle := ineqDualFun_le hlam.2 (show (x, y) ∈ C from hy_pos)
        simp only [ineqLagrangian_def, Fintype.sum_unique, f₀, g] at hle
        change r ≤ Real.exp (-x) + lam default * (x ^ 2 / y) at hle
        linarith
      · refine le_ineqDualFun ⟨(0, 1), by change (0 : ℝ) < (1 : ℝ); exact one_pos⟩ fun p hpC ↦ ?_
        have hp2 : 0 < p.2 := hpC
        have h1 : 0 ≤ Real.exp (-p.1) := (Real.exp_pos _).le
        have h2 : 0 ≤ lam default * (p.1 ^ 2 / p.2) :=
          mul_nonneg hlam_nn (div_nonneg (sq_nonneg _) hp2.le)
        simp only [ineqLagrangian_def, Fintype.sum_unique, f₀, g]
        linarith
    have hzero_dom : (0 : ι → ℝ) ∈ ineqDualDomain C f₀ g :=
      ⟨fun _ ↦ le_rfl, ⟨0, fun _ ⟨p, _, hp_eq⟩ ↦ hp_eq ▸ by
        simp [ineqLagrangian_zero_right, f₀, (Real.exp_pos _).le]⟩⟩
    have himg : ineqDualFun C f₀ g '' ineqDualDomain C f₀ g = {0} := by
      ext y
      simp only [Set.mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨lam, hlam, rfl⟩; exact hdual_fun_eq lam hlam
      · rintro rfl; exact ⟨0, hzero_dom, hdual_fun_eq 0 hzero_dom⟩
    rw [ineqDualVal_apply, himg, csSup_singleton]
  exact ⟨hC, hf₀, hg, hno_sl, hprimal, hdual_val, by rw [hprimal, hdual_val]; norm_num⟩

end Witnesses

end Optimization
