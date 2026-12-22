/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Parametric Partial-Supremum Concavity and Piecewise-Linear Interpolation

This module develops two reusable analytical building blocks for stochastic dynamic programming and
constrained optimization, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Parametric partial-supremum concavity preservation**:
   - `PaperLib.ProbabilityTheory.concaveOn_partial_sSup`: if
     $F : \mathbb{R} \times U \to \mathbb{R}$ is concave on a convex set
     $S \subseteq \mathbb{R} \times U$ with bounded vertical slices, then
     $y \mapsto \sup \{F(y, u) \mid (y, u) \in S\}$ is concave on the projection
     $\{y \in \mathbb{R} \mid \exists u, (y, u) \in S\}$.
   - `PaperLib.ProbabilityTheory.weightedBoxConstraint`,
     `PaperLib.ProbabilityTheory.nonempty_weightedBoxConstraint_iff`, and
     `PaperLib.ProbabilityTheory.concaveOn_weightedBoxSup`: feasibility characterization and
     concavity preservation for the probability-weighted box-constrained maximization problem
     $y \mapsto \sup \{\sum_{x'} p(x') W_{x'}(u(x')) \mid 0 \le u \le \kappa,\,
     \sum_{x'} p(x') u(x') = y\}$.

2. **Sorted finite grids and piecewise-linear interpolation**:
   - `PaperLib.ProbabilityTheory.SortedGrid`: strictly increasing grid
     $0 = y_0 < y_1 < \dots < y_{N+1} = B$ with mesh size
     `PaperLib.ProbabilityTheory.SortedGrid.mesh` and concrete constructors
     `PaperLib.ProbabilityTheory.SortedGrid.uniform` and
     `PaperLib.ProbabilityTheory.SortedGrid.geometric`.
   - `PaperLib.ProbabilityTheory.piecewiseLinearInterp`: continuous piecewise-linear interpolation
     on $[0, B]$ (clamped to $f(0)$ below $0$ and $f(B)$ above $B$), with node exactness, cell
     secant formula, monotonicity, linearity, weighted nodal error propagation
     (`PaperLib.ProbabilityTheory.abs_piecewiseLinearInterp_sub_le_weighted`), concavity
     preservation (`PaperLib.ProbabilityTheory.concaveOn_piecewiseLinearInterp`), and
     $2 L \cdot \mathrm{mesh}$ Lipschitz approximation
     (`PaperLib.ProbabilityTheory.abs_piecewiseLinearInterp_sub_self_le`).

## Main definitions

* `PaperLib.ProbabilityTheory.weightedBoxConstraint`: probability-weighted box-constrained control
  set $\mathcal{B}(p, \kappa, y)$.
* `PaperLib.ProbabilityTheory.SortedGrid`: strictly increasing finite grid on $[0, B]$.
* `PaperLib.ProbabilityTheory.SortedGrid.mesh`, `PaperLib.ProbabilityTheory.SortedGrid.uniform`,
  `PaperLib.ProbabilityTheory.SortedGrid.geometric`: grid mesh width and canonical uniform and
  geometric grid constructors.
* `PaperLib.ProbabilityTheory.piecewiseLinearInterp`: clamped piecewise-linear interpolant on a
  `SortedGrid`.

## Main results

* `PaperLib.ProbabilityTheory.concaveOn_partial_sSup`,
  `PaperLib.ProbabilityTheory.nonempty_weightedBoxConstraint_iff`,
  `PaperLib.ProbabilityTheory.concaveOn_weightedBoxSup`: parametric partial-supremum and weighted
  box-constrained concavity preservation.
* `PaperLib.ProbabilityTheory.SortedGrid.exists_cell`,
  `PaperLib.ProbabilityTheory.SortedGrid.sub_le_mesh`,
  `PaperLib.ProbabilityTheory.SortedGrid.mesh_pos`,
  `PaperLib.ProbabilityTheory.SortedGrid.uniform_mesh`,
  `PaperLib.ProbabilityTheory.SortedGrid.geometric_step`: cell localization, mesh positivity, and
  uniform/geometric grid properties.
* `PaperLib.ProbabilityTheory.piecewiseLinearInterp_eq_cell`,
  `PaperLib.ProbabilityTheory.piecewiseLinearInterp_pt`,
  `PaperLib.ProbabilityTheory.piecewiseLinearInterp_mono`,
  `PaperLib.ProbabilityTheory.piecewiseLinearInterp_add`,
  `PaperLib.ProbabilityTheory.piecewiseLinearInterp_sub`,
  `PaperLib.ProbabilityTheory.piecewiseLinearInterp_smul`,
  `PaperLib.ProbabilityTheory.piecewiseLinearInterp_const`,
  `PaperLib.ProbabilityTheory.piecewiseLinearInterp_linear`: nodal exactness, clamping,
  monotonicity, and linearity of piecewise-linear interpolation.
* `PaperLib.ProbabilityTheory.abs_piecewiseLinearInterp_sub_le_weighted`,
  `PaperLib.ProbabilityTheory.concaveOn_piecewiseLinearInterp`,
  `PaperLib.ProbabilityTheory.abs_piecewiseLinearInterp_sub_self_le`: weighted nodal error
  propagation, concavity preservation, and uniform Lipschitz error bound.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
* R. D. Smallwood and E. J. Sondik, *The optimal control of partially observable Markov processes
  over a finite horizon*, Operations Research **21** (1973), no. 5, 1071–1088,
  `doi:10.1287/opre.21.5.1071`.
* M. Hauskrecht, *Value-function approximations for partially observable Markov decision processes*,
  J. Artificial Intelligence Research **13** (2000), 33–94, `doi:10.1613/jair.678`.
* Xinyi Ni, Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning with Conditional
  Value-at-Risk*, arXiv:2405.01718 (2024) (source licensed under CC BY 4.0).

## Tags

concave envelope, stochastic dynamic programming, piecewise-linear interpolation, sorted grid
-/

public section

open scoped BigOperators

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory (IsProbDist isProbDist_iff)

/-! ### 1. Parametric Partial-Supremum Concavity Preservation -/

section ParametricPartialSup

/-- Partial supremum of a jointly concave function over a convex set in $\mathbb{R} \times U$
preserves concavity on the first-coordinate projection. -/
theorem concaveOn_partial_sSup {U : Type*} [AddCommMonoid U] [Module ℝ U]
    (S : Set (ℝ × U)) (hS : Convex ℝ S) (F : ℝ × U → ℝ) (hF : ConcaveOn ℝ S F)
    (hbdd : ∀ y, BddAbove ((fun u ↦ F (y, u)) '' {u | (y, u) ∈ S})) :
    ConcaveOn ℝ {y : ℝ | ∃ u, (y, u) ∈ S}
      (fun y ↦ sSup ((fun u ↦ F (y, u)) '' {u | (y, u) ∈ S})) := by
  refine ⟨fun y₁ ⟨u₁, hu₁⟩ y₂ ⟨u₂, hu₂⟩ a b ha hb hab ↦
    ⟨a • u₁ + b • u₂, hS hu₁ hu₂ ha hb hab⟩, ?_⟩
  intro y₁ ⟨u₁, hu₁⟩ y₂ ⟨u₂, hu₂⟩ a b ha hb hab
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  have hstep : ∀ v₁, (y₁, v₁) ∈ S → ∀ v₂, (y₂, v₂) ∈ S →
      a * F (y₁, v₁) + b * F (y₂, v₂) ≤
        sSup ((fun u ↦ F (a * y₁ + b * y₂, u)) '' {u | (a * y₁ + b * y₂, u) ∈ S}) := by
    intro v₁ hv₁ v₂ hv₂
    have hconc := hF.2 hv₁ hv₂ ha hb hab
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at hconc
    exact hconc.trans (le_csSup (hbdd _) ⟨a • v₁ + b • v₂, hS hv₁ hv₂ ha hb hab, rfl⟩)
  have h1 : ∀ v₂, (y₂, v₂) ∈ S →
      a * sSup ((fun u ↦ F (y₁, u)) '' {u | (y₁, u) ∈ S}) + b * F (y₂, v₂) ≤
        sSup ((fun u ↦ F (a * y₁ + b * y₂, u)) '' {u | (a * y₁ + b * y₂, u) ∈ S}) := by
    intro v₂ hv₂
    have hsup₁ : sSup ((fun u ↦ F (y₁, u)) '' {u | (y₁, u) ∈ S}) ≤
        (sSup ((fun u ↦ F (a * y₁ + b * y₂, u)) '' {u | (a * y₁ + b * y₂, u) ∈ S}) -
          b * F (y₂, v₂)) / a := by
      refine csSup_le ⟨F (y₁, u₁), u₁, hu₁, rfl⟩ ?_
      rintro _ ⟨v₁, hv₁, rfl⟩
      exact (le_div_iff₀ ha_pos).mpr (by linarith [hstep v₁ hv₁ v₂ hv₂])
    linarith [(le_div_iff₀ ha_pos).mp hsup₁]
  have hsup₂ : sSup ((fun u ↦ F (y₂, u)) '' {u | (y₂, u) ∈ S}) ≤
      (sSup ((fun u ↦ F (a * y₁ + b * y₂, u)) '' {u | (a * y₁ + b * y₂, u) ∈ S}) -
        a * sSup ((fun u ↦ F (y₁, u)) '' {u | (y₁, u) ∈ S})) / b := by
    refine csSup_le ⟨F (y₂, u₂), u₂, hu₂, rfl⟩ ?_
    rintro _ ⟨v₂, hv₂, rfl⟩
    exact (le_div_iff₀ hb_pos).mpr (by linarith [h1 v₂ hv₂])
  linarith [(le_div_iff₀ hb_pos).mp hsup₂]

private lemma le_two_mul_abs_add_of_concaveOn {B : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Icc 0 B) f) {u v w : ℝ}
    (hu : u ∈ Set.Icc 0 B) (hv : v ∈ Set.Icc 0 B) (hfu : 0 ≤ f u)
    {t : ℝ} (ht_half : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1)
    (hcomb : t • u + (1 - t) • v = w) :
    f u ≤ 2 * (|f w| + |f v|) := by
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hconc := hf.2 hu hv (by linarith) h1t0 (add_sub_cancel t 1)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
  have hneg := mul_le_mul_of_nonneg_left (neg_le_abs (f v)) h1t0
  have hle := mul_le_mul_of_nonneg_right (by linarith : 1 - t ≤ 1) (abs_nonneg (f v))
  have htfu : (1 / 2 : ℝ) * f u ≤ t * f u := mul_le_mul_of_nonneg_right ht_half hfu
  linarith [le_abs_self (f w)]

private lemma bddAbove_Icc_of_concaveOn {B : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Icc 0 B) f) :
    BddAbove (f '' Set.Icc 0 B) := by
  set M : ℝ := 2 * (|f (B / 2)| + |f 0| + |f B|)
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total (f x) 0 with hfx0 | hfx0
  · exact hfx0.trans hM0
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hB
  · have hx0 : x = 0 := le_antisymm hx.2 hx.1
    subst hx0
    calc f 0 ≤ |f 0| := le_abs_self _
      _ ≤ M := by simp only [M]; linarith [abs_nonneg (f (0 / 2)), abs_nonneg (f 0)]
  · have h0B : (0 : ℝ) ∈ Set.Icc 0 B := ⟨le_rfl, hB.le⟩
    have hBB : B ∈ Set.Icc 0 B := ⟨hB.le, le_rfl⟩
    rcases le_total x (B / 2) with hx_le | hx_ge
    · set t : ℝ := (B / 2) / (B - x)
      have hBx_pos : 0 < B - x := by linarith
      have ht_half : (1 / 2 : ℝ) ≤ t := by
        rw [le_div_iff₀ hBx_pos, one_div, inv_mul_le_iff₀ (by norm_num)]; linarith [hx.1]
      have hcomb : t • x + (1 - t) • B = B / 2 := by
        simp only [smul_eq_mul, t]; field_simp; ring
      have hbd := le_two_mul_abs_add_of_concaveOn hf hx hBB hfx0 ht_half
        ((div_le_one hBx_pos).mpr (by linarith [hx.1])) hcomb
      simp only [M]; linarith [abs_nonneg (f 0)]
    · set s : ℝ := (B / 2) / x
      have hx_pos : 0 < x := by linarith
      have hs_half : (1 / 2 : ℝ) ≤ s := by
        rw [le_div_iff₀ hx_pos, one_div, inv_mul_le_iff₀ (by norm_num)]; linarith [hx.2]
      have hcomb : s • x + (1 - s) • (0 : ℝ) = B / 2 := by
        simp only [smul_eq_mul, mul_zero, add_zero, s]; field_simp
      have hbd := le_two_mul_abs_add_of_concaveOn hf hx h0B hfx0 hs_half
        ((div_le_one hx_pos).mpr (by linarith)) hcomb
      simp only [M]; linarith [abs_nonneg (f B)]

/-- Weighted box-constrained control set
$\{u : X \to \mathbb{R} \mid (\forall x', 0 \le u(x') \le \kappa(x')) \wedge
\sum_{x'} p(x') u(x') = y\}$. -/
@[expose]
def weightedBoxConstraint {X : Type*} [Fintype X] (p κ : X → ℝ) (y : ℝ) : Set (X → ℝ) :=
  {u : X → ℝ | (∀ x', 0 ≤ u x' ∧ u x' ≤ κ x') ∧ ∑ x', p x' * u x' = y}

/-- Unfolding formula for `PaperLib.ProbabilityTheory.weightedBoxConstraint`. -/
theorem weightedBoxConstraint_def {X : Type*} [Fintype X] (p κ : X → ℝ) (y : ℝ) :
    weightedBoxConstraint p κ y =
      {u : X → ℝ | (∀ x', 0 ≤ u x' ∧ u x' ≤ κ x') ∧ ∑ x', p x' * u x' = y} :=
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.weightedBoxConstraint`. -/
@[grind =]
theorem mem_weightedBoxConstraint_iff {X : Type*} [Fintype X] (p κ : X → ℝ) (y : ℝ)
    (u : X → ℝ) :
    u ∈ weightedBoxConstraint p κ y ↔
      (∀ x', 0 ≤ u x' ∧ u x' ≤ κ x') ∧ ∑ x', p x' * u x' = y :=
  Iff.rfl

/-- Feasibility characterization for `PaperLib.ProbabilityTheory.weightedBoxConstraint`: for a
probability distribution `p` and nonnegative upper bounds `κ`, `weightedBoxConstraint p κ y` is
nonempty if and only if $0 \le y \le \sum_{x'} p(x') \kappa(x')$. -/
theorem nonempty_weightedBoxConstraint_iff {X : Type*} [Fintype X] {p κ : X → ℝ}
    (hp : IsProbDist p) (hκ : ∀ x', 0 ≤ κ x') (y : ℝ) :
    (weightedBoxConstraint p κ y).Nonempty ↔ 0 ≤ y ∧ y ≤ ∑ x', p x' * κ x' := by
  refine ⟨fun ⟨u, hu, hsum⟩ ↦ ⟨?_, ?_⟩, fun ⟨hy0, hyM⟩ ↦ ?_⟩
  · rw [← hsum]
    exact Finset.sum_nonneg fun x' _ ↦ mul_nonneg (hp.nonneg x') (hu x').1
  · rw [← hsum]
    exact Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left (hu x').2 (hp.nonneg x')
  · set M : ℝ := ∑ x', p x' * κ x'
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun x' _ ↦ mul_nonneg (hp.nonneg x') (hκ x')
    rcases eq_or_lt_of_le hM0 with hM_eq | hM_pos
    · have hy_eq : y = 0 := le_antisymm (hyM.trans hM_eq.symm.le) hy0
      exact ⟨fun _ ↦ 0, fun x' ↦ ⟨le_rfl, hκ x'⟩, by simp [hy_eq]⟩
    · refine ⟨fun x' ↦ (y / M) * κ x', fun x' ↦ ?_, ?_⟩
      · refine ⟨mul_nonneg (div_nonneg hy0 hM_pos.le) (hκ x'), ?_⟩
        calc (y / M) * κ x' ≤ 1 * κ x' :=
              mul_le_mul_of_nonneg_right ((div_le_one hM_pos).mpr hyM) (hκ x')
          _ = κ x' := one_mul _
      · calc ∑ x', p x' * ((y / M) * κ x') = (y / M) * ∑ x', p x' * κ x' := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ ↦ by ring
          _ = y := div_mul_cancel₀ y hM_pos.ne'

/-- Concavity preservation for the probability-weighted box-constrained supremum
$y \mapsto \sup \{\sum_{x'} p(x') W_{x'}(u(x')) \mid
u \in \mathrm{weightedBoxConstraint}(p, \kappa, y)\}$. -/
theorem concaveOn_weightedBoxSup {X : Type*} [Fintype X] {p κ : X → ℝ} {B : ℝ}
    {W : X → ℝ → ℝ} (hp : IsProbDist p) (hκ : ∀ x', 0 ≤ κ x') (hκB : ∀ x', κ x' ≤ B)
    (hW : ∀ x', ConcaveOn ℝ (Set.Icc 0 B) (W x')) :
    ConcaveOn ℝ (Set.Icc 0 (∑ x', p x' * κ x'))
      (fun y ↦ sSup ((fun u : X → ℝ ↦ ∑ x', p x' * W x' (u x')) ''
        weightedBoxConstraint p κ y)) := by
  let S : Set (ℝ × (X → ℝ)) := {q | q.2 ∈ weightedBoxConstraint p κ q.1}
  let F : ℝ × (X → ℝ) → ℝ := fun q ↦ ∑ x', p x' * W x' (q.2 x')
  -- Step 1: Verify convexity of the joint feasible graph `S`.
  have hS : Convex ℝ S := by
    rintro ⟨y₁, u₁⟩ hu₁ ⟨y₂, u₂⟩ hu₂ a b ha hb hab
    change u₁ ∈ weightedBoxConstraint p κ y₁ at hu₁
    change u₂ ∈ weightedBoxConstraint p κ y₂ at hu₂
    change a • u₁ + b • u₂ ∈ weightedBoxConstraint p κ (a • y₁ + b • y₂)
    rw [mem_weightedBoxConstraint_iff] at hu₁ hu₂ ⊢
    refine ⟨fun x' ↦ ⟨add_nonneg (mul_nonneg ha (hu₁.1 x').1) (mul_nonneg hb (hu₂.1 x').1), ?_⟩, ?_⟩
    · calc a * u₁ x' + b * u₂ x' ≤ a * κ x' + b * κ x' :=
          add_le_add (mul_le_mul_of_nonneg_left (hu₁.1 x').2 ha)
            (mul_le_mul_of_nonneg_left (hu₂.1 x').2 hb)
        _ = κ x' := by rw [← add_mul, hab, one_mul]
    · calc ∑ x', p x' * (a * u₁ x' + b * u₂ x')
            = a * ∑ x', p x' * u₁ x' + b * ∑ x', p x' * u₂ x' := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x' _ ↦ by ring)
                (Finset.sum_congr rfl fun x' _ ↦ by ring)
        _ = a * y₁ + b * y₂ := by rw [hu₁.2, hu₂.2]
  -- Step 2: Verify joint concavity of `F` on `S`.
  have hF : ConcaveOn ℝ S F := by
    refine ⟨hS, ?_⟩
    rintro ⟨y₁, u₁⟩ hu₁ ⟨y₂, u₂⟩ hu₂ a b ha hb hab
    change u₁ ∈ weightedBoxConstraint p κ y₁ at hu₁
    change u₂ ∈ weightedBoxConstraint p κ y₂ at hu₂
    rw [mem_weightedBoxConstraint_iff] at hu₁ hu₂
    simp only [F, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]
    have hsum : a * ∑ x', p x' * W x' (u₁ x') + b * ∑ x', p x' * W x' (u₂ x') =
        ∑ x', p x' * (a * W x' (u₁ x') + b * W x' (u₂ x')) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x' _ ↦ by ring
    rw [hsum]
    exact Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left ((hW x').2
      ⟨(hu₁.1 x').1, (hu₁.1 x').2.trans (hκB x')⟩
      ⟨(hu₂.1 x').1, (hu₂.1 x').2.trans (hκB x')⟩ ha hb hab) (hp.nonneg x')
  -- Step 3: Bound every vertical slice of `F` above using concavity on `[0, B]`.
  have hbdd : ∀ y, BddAbove ((fun u ↦ F (y, u)) '' {u | (y, u) ∈ S}) := by
    intro y
    choose M hM using fun x' ↦ bddAbove_Icc_of_concaveOn (hW x')
    refine ⟨∑ x', p x' * M x', ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    change u ∈ weightedBoxConstraint p κ y at hu
    rw [mem_weightedBoxConstraint_iff] at hu
    exact Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left
      (hM x' ⟨u x', ⟨(hu.1 x').1, (hu.1 x').2.trans (hκB x')⟩, rfl⟩) (hp.nonneg x')
  -- Step 4: Identify the projected domain and invoke `concaveOn_partial_sSup`.
  have hdom : {y : ℝ | ∃ u, (y, u) ∈ S} = Set.Icc 0 (∑ x', p x' * κ x') := by
    ext y; exact nonempty_weightedBoxConstraint_iff hp hκ y
  have hmain := concaveOn_partial_sSup S hS F hF hbdd
  rwa [hdom] at hmain

end ParametricPartialSup

/-! ### 2. Sorted Finite Grids & Piecewise-Linear Interpolation -/

section SortedGrids

/-- A strictly increasing finite grid $0 = y_0 < y_1 < \dots < y_{N+1} = B$ on $[0, B]$ with
$N + 2$ nodes ($N + 1$ cells). -/
@[ext]
structure SortedGrid (N : ℕ) (B : ℝ) where
  /-- Strictly increasing grid nodes $0 = y_0 < y_1 < \dots < y_{N+1} = B$. -/
  pt : Fin (N + 2) → ℝ
  /-- The initial grid node is $0$. -/
  pt_zero : pt 0 = 0
  /-- The final grid node is $B$. -/
  pt_last : pt ⟨N + 1, Nat.lt_succ_self _⟩ = B
  /-- The grid nodes are strictly increasing. -/
  strictMono : StrictMono pt

namespace SortedGrid

section BasicGrid

variable {N : ℕ} {B : ℝ} (G : SortedGrid N B)

/-- Every nonzero grid index has strictly positive coordinate. -/
theorem pos_of_ne_zero {i : Fin (N + 2)} (hi : i ≠ 0) : 0 < G.pt i := by
  rw [← G.pt_zero]; exact G.strictMono (Fin.pos_of_ne_zero hi)

/-- Every grid coordinate is nonnegative. -/
theorem pt_nonneg (i : Fin (N + 2)) : 0 ≤ G.pt i := by
  rw [← G.pt_zero]; exact G.strictMono.monotone (Fin.zero_le i)

/-- Every grid coordinate is at most the right endpoint `B`. -/
theorem pt_le (i : Fin (N + 2)) : G.pt i ≤ B :=
  calc G.pt i ≤ G.pt (Fin.last (N + 1)) := G.strictMono.monotone (Fin.le_last i)
    _ = B := G.pt_last

/-- Every grid coordinate lies in `[0, B]`. -/
theorem pt_mem_Icc (i : Fin (N + 2)) : G.pt i ∈ Set.Icc 0 B :=
  ⟨G.pt_nonneg i, G.pt_le i⟩

/-- Every point `y ∈ [0, B]` belongs to at least one closed grid cell
`[G.pt i.castSucc, G.pt i.succ]`. -/
theorem exists_cell {y : ℝ} (hy : y ∈ Set.Icc 0 B) :
    ∃ i : Fin (N + 1), y ∈ Set.Icc (G.pt i.castSucc) (G.pt i.succ) := by
  classical
  let S : Finset (Fin (N + 2)) := Finset.univ.filter (fun j ↦ G.pt j ≤ y)
  have h0S : (0 : Fin (N + 2)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.pt_zero ▸ hy.1⟩
  let j₀ : Fin (N + 2) := S.max' ⟨0, h0S⟩
  have hj₀_le : G.pt j₀ ≤ y := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
  rcases eq_or_ne j₀ (Fin.last (N + 1)) with hj₀_last | hj₀_ne
  · have hlast : G.pt (Fin.last (N + 1)) = B := G.pt_last
    have hy_eq : y = B := le_antisymm hy.2 ((hj₀_last ▸ hlast) ▸ hj₀_le)
    refine ⟨Fin.last N, ?_, by rw [Fin.succ_last, hlast, hy_eq]⟩
    exact (G.strictMono.monotone (Fin.castSucc_le_succ (Fin.last N))).trans
      (by rw [Fin.succ_last, hlast, hy_eq])
  · have hj₀_lt : (j₀ : ℕ) < N + 1 := by
      have hle : (j₀ : ℕ) ≤ N + 1 := Nat.lt_succ_iff.mp j₀.isLt
      have hne : (j₀ : ℕ) ≠ N + 1 := fun h ↦ hj₀_ne (Fin.ext h)
      omega
    let i : Fin (N + 1) := ⟨j₀, hj₀_lt⟩
    refine ⟨i, (Fin.ext rfl : i.castSucc = j₀) ▸ hj₀_le, ?_⟩
    by_contra! hlt
    have hle_max : i.succ ≤ j₀ :=
      S.le_max' i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩)
    exact absurd hle_max (not_le_of_gt (by simp [i] : (j₀ : ℕ) < (i.succ : ℕ)))

/-- Mesh width $\max_{0 \le i \le N} (y_{i+1} - y_i)$ of a sorted grid. -/
@[expose]
def mesh : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (N + 1) ↦ G.pt i.succ - G.pt i.castSucc)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.SortedGrid.mesh`. -/
theorem mesh_def :
    G.mesh = Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (N + 1) ↦ G.pt i.succ - G.pt i.castSucc) :=
  rfl

/-- Every cell width is at most `G.mesh`. -/
theorem sub_le_mesh (i : Fin (N + 1)) : G.pt i.succ - G.pt i.castSucc ≤ G.mesh :=
  Finset.le_sup' (fun j : Fin (N + 1) ↦ G.pt j.succ - G.pt j.castSucc) (Finset.mem_univ i)

/-- The mesh width of any sorted grid is strictly positive. -/
theorem mesh_pos : 0 < G.mesh := by
  have hlt : (0 : Fin (N + 1)).castSucc < (0 : Fin (N + 1)).succ := Fin.castSucc_lt_succ
  exact (sub_pos.mpr (G.strictMono hlt)).trans_le (G.sub_le_mesh 0)

/-- The mesh width of any sorted grid is nonnegative. -/
theorem mesh_nonneg : 0 ≤ G.mesh :=
  G.mesh_pos.le

end BasicGrid

/-- The right endpoint `B` of a sorted grid is strictly positive. -/
theorem pos_right {N : ℕ} {B : ℝ} (G : SortedGrid N B) : 0 < B :=
  calc (0 : ℝ) < G.pt ⟨N + 1, Nat.lt_succ_self _⟩ :=
        G.pos_of_ne_zero (Fin.succ_ne_zero (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)))
    _ = B := G.pt_last

/-- Uniform sorted grid on $[0, B]$ with nodes $y_i = \frac{i}{N+1} B$ for $0 \le i \le N + 1$. -/
@[expose]
noncomputable def uniform (N : ℕ) {B : ℝ} (hB : 0 < B) : SortedGrid N B where
  pt i := (i : ℝ) / (N + 1 : ℝ) * B
  pt_zero := by simp
  pt_last := by
    have hN : (N + 1 : ℝ) ≠ 0 := by positivity
    simp [div_self hN]
  strictMono i j hij := by
    have hN : (0 : ℝ) < N + 1 := by positivity
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hN) hB

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.SortedGrid.uniform`. -/
@[simp, grind =]
theorem uniform_pt (N : ℕ) {B : ℝ} (hB : 0 < B) (i : Fin (N + 2)) :
    (uniform N hB).pt i = (i : ℝ) / (N + 1 : ℝ) * B :=
  rfl

/-- The mesh width of `SortedGrid.uniform N hB` equals $B / (N + 1)$. -/
theorem uniform_mesh (N : ℕ) {B : ℝ} (hB : 0 < B) :
    (uniform N hB).mesh = B / (N + 1 : ℝ) := by
  refine le_antisymm ?_ ?_
  · rw [mesh_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    simp only [uniform_pt, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    have hN : (N + 1 : ℝ) ≠ 0 := by positivity
    exact (by field_simp; ring :
      ((i : ℝ) + 1) / (N + 1 : ℝ) * B - (i : ℝ) / (N + 1 : ℝ) * B = B / (N + 1 : ℝ)).le
  · have hle := (uniform N hB).sub_le_mesh 0
    simpa [div_eq_mul_inv, mul_comm] using hle

/-- Geometric sorted grid on $[0, B]$ with $y_0 = 0$ and $y_{k+1} = y_1 (B / y_1)^{k / N}$ for
$0 \le k \le N$ when $N > 0$ (and $y_1 = B$ when $N = 0$). -/
@[expose]
noncomputable def geometric (N : ℕ) {y₁ B : ℝ} (hy₁ : 0 < y₁) (hB : y₁ < B) :
    SortedGrid N B where
  pt := Fin.cases 0 (fun k : Fin (N + 1) ↦
    if N = 0 then B else y₁ * (B / y₁) ^ ((k : ℝ) / (N : ℝ)))
  pt_zero := rfl
  pt_last := by
    have hlast : (⟨N + 1, Nat.lt_succ_self _⟩ : Fin (N + 2)) = (Fin.last N).succ := rfl
    rw [hlast, Fin.cases_succ]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · simp only [hN, ↓reduceIte, Fin.val_last]
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      rw [div_self hN', Real.rpow_one, mul_div_cancel₀ _ hy₁.ne']
  strictMono := by
    have h0B : 0 < B := hy₁.trans hB
    have hpos : ∀ k : Fin (N + 1),
        0 < (if N = 0 then B else y₁ * (B / y₁) ^ ((k : ℝ) / (N : ℝ))) := fun k ↦ by
      split_ifs
      · exact h0B
      · exact mul_pos hy₁ (Real.rpow_pos_of_pos (div_pos h0B hy₁) _)
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ k => simpa using hpos k
    | succ k₁ =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ k₂ =>
        have hk : k₁ < k₂ := Fin.succ_lt_succ_iff.mp hij
        rcases eq_or_ne N 0 with rfl | hN
        · exact absurd (Fin.eq_zero k₁ ▸ Fin.eq_zero k₂ ▸ hk) (lt_irrefl _)
        · simp only [Fin.cases_succ, hN, ↓reduceIte]
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
          exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt
            ((one_lt_div hy₁).mpr hB) (div_lt_div_of_pos_right (Nat.cast_lt.mpr hk) hN_pos)) hy₁

/-- At index $0$, `SortedGrid.geometric` evaluates to $0$. -/
@[simp, grind =]
theorem geometric_zero (N : ℕ) {y₁ B : ℝ} (hy₁ : 0 < y₁) (hB : y₁ < B) :
    (geometric N hy₁ hB).pt 0 = 0 :=
  rfl

/-- Evaluation of `SortedGrid.geometric` at successor indices `k.succ`. -/
theorem geometric_succ (N : ℕ) {y₁ B : ℝ} (hy₁ : 0 < y₁) (hB : y₁ < B) (k : Fin (N + 1)) :
    (geometric N hy₁ hB).pt k.succ =
      if N = 0 then B else y₁ * (B / y₁) ^ ((k : ℝ) / (N : ℝ)) :=
  rfl

/-- Evaluation of `SortedGrid.geometric` at successor indices `k.succ` when `0 < N`. -/
theorem geometric_succ_of_pos {N : ℕ} (hN : 0 < N) {y₁ B : ℝ} (hy₁ : 0 < y₁) (hB : y₁ < B)
    (k : Fin (N + 1)) :
    (geometric N hy₁ hB).pt k.succ = y₁ * (B / y₁) ^ ((k : ℝ) / (N : ℝ)) := by
  rw [geometric_succ, ite_eq_right hN.ne']

/-- Constant multiplicative ratio $\theta = (B / y_1)^{1 / N}$ between consecutive positive nodes
of `SortedGrid.geometric` when `0 < N`. -/
theorem geometric_step {N : ℕ} (hN : 0 < N) {y₁ B : ℝ} (hy₁ : 0 < y₁) (hB : y₁ < B)
    (k : Fin N) :
    (geometric N hy₁ hB).pt ⟨k + 2, by omega⟩ =
      (B / y₁) ^ (1 / (N : ℝ)) * (geometric N hy₁ hB).pt ⟨k + 1, by omega⟩ := by
  have h1 : (⟨k + 2, by omega⟩ : Fin (N + 2)) = (⟨k + 1, by omega⟩ : Fin (N + 1)).succ := rfl
  have h2 : (⟨k + 1, by omega⟩ : Fin (N + 2)) = k.castSucc.succ := rfl
  rw [h1, h2, geometric_succ_of_pos hN, geometric_succ_of_pos hN]
  simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  have hexp : ((k : ℝ) + 1) / (N : ℝ) = 1 / (N : ℝ) + (k : ℝ) / (N : ℝ) := by ring
  rw [hexp, Real.rpow_add (div_pos (hy₁.trans hB) hy₁)]
  ring

end SortedGrid

end SortedGrids

/-! ### 3. Piecewise-Linear Interpolation on Sorted Grids -/

section PiecewiseLinearInterp

private noncomputable def cellSecantLine {N : ℕ} {B : ℝ} (G : SortedGrid N B) (f : ℝ → ℝ)
    (i : Fin (N + 1)) (y : ℝ) : ℝ :=
  f (G.pt i.castSucc) +
    ((f (G.pt i.succ) - f (G.pt i.castSucc)) / (G.pt i.succ - G.pt i.castSucc)) *
      (y - G.pt i.castSucc)

private lemma cellSecantLine_eq_right {N : ℕ} {B : ℝ} (G : SortedGrid N B) (f : ℝ → ℝ)
    (i : Fin (N + 1)) (y : ℝ) :
    cellSecantLine G f i y =
      f (G.pt i.succ) +
        ((f (G.pt i.succ) - f (G.pt i.castSucc)) / (G.pt i.succ - G.pt i.castSucc)) *
          (y - G.pt i.succ) := by
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hne : G.pt i.succ - G.pt i.castSucc ≠ 0 := sub_ne_zero.mpr (G.strictMono hlt).ne'
  simp only [cellSecantLine]; field_simp; ring

private lemma cellSecantLine_eq_convexCombination {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (f : ℝ → ℝ) (i : Fin (N + 1)) (y : ℝ) :
    let t := (y - G.pt i.castSucc) / (G.pt i.succ - G.pt i.castSucc)
    cellSecantLine G f i y = (1 - t) * f (G.pt i.castSucc) + t * f (G.pt i.succ) := by
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hne : G.pt i.succ - G.pt i.castSucc ≠ 0 := sub_ne_zero.mpr (G.strictMono hlt).ne'
  simp only [cellSecantLine]; field_simp; ring

private lemma cellSecantLine_eq_of_lt {N : ℕ} {B : ℝ} (G : SortedGrid N B) (f : ℝ → ℝ)
    {i j : Fin (N + 1)} (hij : i < j) {y : ℝ}
    (hyi : y ∈ Set.Icc (G.pt i.castSucc) (G.pt i.succ))
    (hyj : y ∈ Set.Icc (G.pt j.castSucc) (G.pt j.succ)) :
    cellSecantLine G f i y = cellSecantLine G f j y := by
  have hpt_le : G.pt i.succ ≤ G.pt j.castSucc :=
    G.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
  have hy1 : y = G.pt i.succ := le_antisymm hyi.2 (hpt_le.trans hyj.1)
  have hy2 : y = G.pt j.castSucc := le_antisymm (hyi.2.trans hpt_le) hyj.1
  rw [cellSecantLine_eq_right G f i y, hy1, sub_self, mul_zero, add_zero]
  rw [cellSecantLine, ← hy1, hy2, sub_self, mul_zero, add_zero]

private lemma cellSecantLine_eq_of_mem_Icc {N : ℕ} {B : ℝ} (G : SortedGrid N B) (f : ℝ → ℝ)
    {i j : Fin (N + 1)} {y : ℝ} (hyi : y ∈ Set.Icc (G.pt i.castSucc) (G.pt i.succ))
    (hyj : y ∈ Set.Icc (G.pt j.castSucc) (G.pt j.succ)) :
    cellSecantLine G f i y = cellSecantLine G f j y := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact cellSecantLine_eq_of_lt G f hij hyi hyj
  · rfl
  · exact (cellSecantLine_eq_of_lt G f hji hyj hyi).symm

/-- Continuous piecewise-linear interpolation of `f : ℝ → ℝ` on a sorted grid `G : SortedGrid N B`
over $[0, B]$, clamped to `f 0` for $y < 0$ and `f B` for $y > B$. -/
@[expose]
noncomputable def piecewiseLinearInterp {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if hy : y ∈ Set.Icc 0 B then
    let i := (G.exists_cell hy).choose
    f (G.pt i.castSucc) +
      ((f (G.pt i.succ) - f (G.pt i.castSucc)) / (G.pt i.succ - G.pt i.castSucc)) *
        (y - G.pt i.castSucc)
  else if y < 0 then f 0 else f B

/-- Unfolding formula for `PaperLib.ProbabilityTheory.piecewiseLinearInterp`. -/
theorem piecewiseLinearInterp_def {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (f : ℝ → ℝ) (y : ℝ) :
    piecewiseLinearInterp G f y =
      if hy : y ∈ Set.Icc 0 B then
        let i := (G.exists_cell hy).choose
        f (G.pt i.castSucc) +
          ((f (G.pt i.succ) - f (G.pt i.castSucc)) / (G.pt i.succ - G.pt i.castSucc)) *
            (y - G.pt i.castSucc)
      else if y < 0 then f 0 else f B :=
  rfl

/-- Cell-level linear interpolation formula: whenever `y` belongs to the cell
`[G.pt i.castSucc, G.pt i.succ]`, `piecewiseLinearInterp G f y` equals the affine interpolant on
that cell. -/
theorem piecewiseLinearInterp_eq_cell {N : ℕ} {B : ℝ} (G : SortedGrid N B) (f : ℝ → ℝ)
    {i : Fin (N + 1)} {y : ℝ} (hy : y ∈ Set.Icc (G.pt i.castSucc) (G.pt i.succ)) :
    piecewiseLinearInterp G f y =
      f (G.pt i.castSucc) +
        ((f (G.pt i.succ) - f (G.pt i.castSucc)) / (G.pt i.succ - G.pt i.castSucc)) *
          (y - G.pt i.castSucc) := by
  have hyIcc : y ∈ Set.Icc 0 B :=
    ⟨(G.pt_nonneg i.castSucc).trans hy.1, hy.2.trans (G.pt_le i.succ)⟩
  rw [piecewiseLinearInterp_def]; split_ifs
  exact cellSecantLine_eq_of_mem_Icc G f (G.exists_cell hyIcc).choose_spec hy

/-- Exactness of `PaperLib.ProbabilityTheory.piecewiseLinearInterp` at all grid nodes `G.pt i`. -/
@[simp, grind =]
theorem piecewiseLinearInterp_pt {N : ℕ} {B : ℝ} (G : SortedGrid N B) (f : ℝ → ℝ)
    (i : Fin (N + 2)) :
    piecewiseLinearInterp G f (G.pt i) = f (G.pt i) := by
  induction i using Fin.cases with
  | zero =>
    have hlt : (0 : Fin (N + 1)).castSucc < (0 : Fin (N + 1)).succ := Fin.castSucc_lt_succ
    have hy : G.pt 0 ∈ Set.Icc (G.pt (0 : Fin (N + 1)).castSucc) (G.pt (0 : Fin (N + 1)).succ) :=
      ⟨le_rfl, (G.strictMono hlt).le⟩
    rw [piecewiseLinearInterp_eq_cell G f hy]; simp
  | succ k =>
    have hlt : k.castSucc < k.succ := Fin.castSucc_lt_succ
    rw [piecewiseLinearInterp_eq_cell G f (i := k) ⟨(G.strictMono hlt).le, le_rfl⟩]
    have hne : G.pt k.succ - G.pt k.castSucc ≠ 0 := sub_ne_zero.mpr (G.strictMono hlt).ne'
    field_simp; ring

/-- Clamping below $0$: for $y < 0$, `piecewiseLinearInterp G f y = f 0`. -/
theorem piecewiseLinearInterp_of_lt_zero {N : ℕ} {B : ℝ} (G : SortedGrid N B) (f : ℝ → ℝ)
    {y : ℝ} (hy : y < 0) :
    piecewiseLinearInterp G f y = f 0 := by
  have hnot : y ∉ Set.Icc 0 B := fun h ↦ absurd h.1 (not_le_of_gt hy)
  rw [piecewiseLinearInterp_def]; split_ifs; rfl

/-- Clamping above $B$: for $B < y$, `piecewiseLinearInterp G f y = f B`. -/
theorem piecewiseLinearInterp_of_gt {N : ℕ} {B : ℝ} (G : SortedGrid N B) (f : ℝ → ℝ)
    {y : ℝ} (hy : B < y) :
    piecewiseLinearInterp G f y = f B := by
  have hnot : y ∉ Set.Icc 0 B := fun h ↦ absurd h.2 (not_le_of_gt hy)
  have hnot0 : ¬ (y < 0) := not_lt_of_ge (G.pos_right.le.trans hy.le)
  rw [piecewiseLinearInterp_def]; split_ifs; rfl

/-- Clamping for nonpositive arguments: for $y \le 0$, `piecewiseLinearInterp G f y = f 0`. -/
theorem piecewiseLinearInterp_of_nonpos {N : ℕ} {B : ℝ} (G : SortedGrid N B) (f : ℝ → ℝ)
    {y : ℝ} (hy : y ≤ 0) :
    piecewiseLinearInterp G f y = f 0 := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simpa [G.pt_zero] using piecewiseLinearInterp_pt G f 0
  · exact piecewiseLinearInterp_of_lt_zero G f hlt

/-- Clamping at and above $B$: for $B \le y$, `piecewiseLinearInterp G f y = f B`. -/
theorem piecewiseLinearInterp_of_le {N : ℕ} {B : ℝ} (G : SortedGrid N B) (f : ℝ → ℝ)
    {y : ℝ} (hy : B ≤ y) :
    piecewiseLinearInterp G f y = f B := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simpa [G.pt_last] using piecewiseLinearInterp_pt G f ⟨N + 1, Nat.lt_succ_self _⟩
  · exact piecewiseLinearInterp_of_gt G f hlt

private lemma lt_zero_or_gt_of_not_mem_Icc {B y : ℝ} (hy : y ∉ Set.Icc 0 B) :
    y < 0 ∨ B < y :=
  (lt_or_ge y 0).imp_right fun h ↦ lt_of_not_ge fun hle ↦ hy ⟨h, hle⟩

private lemma cell_param_mem_Icc {N : ℕ} {B : ℝ} (G : SortedGrid N B) (i : Fin (N + 1))
    {y : ℝ} (hy : y ∈ Set.Icc (G.pt i.castSucc) (G.pt i.succ)) :
    let t := (y - G.pt i.castSucc) / (G.pt i.succ - G.pt i.castSucc)
    (0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ 1 - t) ∧
      (1 - t) * G.pt i.castSucc + t * G.pt i.succ = y := by
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hpos : 0 < G.pt i.succ - G.pt i.castSucc := sub_pos.mpr (G.strictMono hlt)
  have ht1 : (y - G.pt i.castSucc) / (G.pt i.succ - G.pt i.castSucc) ≤ 1 :=
    (div_le_one hpos).mpr (sub_le_sub_right hy.2 _)
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hy.1) hpos.le, ht1, sub_nonneg.mpr ht1⟩, ?_⟩
  field_simp; ring

/-- Pointwise monotonicity of `PaperLib.ProbabilityTheory.piecewiseLinearInterp` with respect to
nodal values. -/
theorem piecewiseLinearInterp_mono {N : ℕ} {B : ℝ} (G : SortedGrid N B) {f g : ℝ → ℝ}
    (hfg : ∀ i, f (G.pt i) ≤ g (G.pt i)) (y : ℝ) :
    piecewiseLinearInterp G f y ≤ piecewiseLinearInterp G g y := by
  by_cases hy : y ∈ Set.Icc 0 B
  · obtain ⟨i, hyi⟩ := G.exists_cell hy
    rw [piecewiseLinearInterp_eq_cell G f hyi, piecewiseLinearInterp_eq_cell G g hyi]
    change cellSecantLine G f i y ≤ cellSecantLine G g i y
    rw [cellSecantLine_eq_convexCombination G f i y, cellSecantLine_eq_convexCombination G g i y]
    obtain ⟨⟨ht0, _, h1t0⟩, _⟩ := cell_param_mem_Icc G i hyi
    exact add_le_add (mul_le_mul_of_nonneg_left (hfg i.castSucc) h1t0)
      (mul_le_mul_of_nonneg_left (hfg i.succ) ht0)
  · rcases lt_zero_or_gt_of_not_mem_Icc hy with hy0 | hyB
    · rw [piecewiseLinearInterp_of_lt_zero G f hy0, piecewiseLinearInterp_of_lt_zero G g hy0]
      simpa [G.pt_zero] using hfg 0
    · rw [piecewiseLinearInterp_of_gt G f hyB, piecewiseLinearInterp_of_gt G g hyB]
      simpa [G.pt_last] using hfg ⟨N + 1, Nat.lt_succ_self _⟩

private lemma piecewiseLinearInterp_linear_comb {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (a b : ℝ) (f g : ℝ → ℝ) (y : ℝ) :
    piecewiseLinearInterp G (fun t ↦ a * f t + b * g t) y =
      a * piecewiseLinearInterp G f y + b * piecewiseLinearInterp G g y := by
  by_cases hy : y ∈ Set.Icc 0 B
  · obtain ⟨i, hyi⟩ := G.exists_cell hy
    rw [piecewiseLinearInterp_eq_cell G _ hyi, piecewiseLinearInterp_eq_cell G f hyi,
      piecewiseLinearInterp_eq_cell G g hyi]
    ring
  · rcases lt_zero_or_gt_of_not_mem_Icc hy with hy0 | hyB
    · rw [piecewiseLinearInterp_of_lt_zero G _ hy0, piecewiseLinearInterp_of_lt_zero G f hy0,
        piecewiseLinearInterp_of_lt_zero G g hy0]
    · rw [piecewiseLinearInterp_of_gt G _ hyB, piecewiseLinearInterp_of_gt G f hyB,
        piecewiseLinearInterp_of_gt G g hyB]

/-- Additivity of `PaperLib.ProbabilityTheory.piecewiseLinearInterp` in the interpolated
function. -/
theorem piecewiseLinearInterp_add {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (f g : ℝ → ℝ) (y : ℝ) :
    piecewiseLinearInterp G (f + g) y =
      piecewiseLinearInterp G f y + piecewiseLinearInterp G g y := by
  change piecewiseLinearInterp G (fun t ↦ f t + g t) y = _
  simpa only [one_mul] using piecewiseLinearInterp_linear_comb G 1 1 f g y

/-- Subtraction linearity of `PaperLib.ProbabilityTheory.piecewiseLinearInterp` in the
interpolated function. -/
theorem piecewiseLinearInterp_sub {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (f g : ℝ → ℝ) (y : ℝ) :
    piecewiseLinearInterp G (f - g) y =
      piecewiseLinearInterp G f y - piecewiseLinearInterp G g y := by
  change piecewiseLinearInterp G (fun t ↦ f t - g t) y = _
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using
    piecewiseLinearInterp_linear_comb G 1 (-1) f g y

/-- Scalar homogeneity of `PaperLib.ProbabilityTheory.piecewiseLinearInterp` in the interpolated
function. -/
theorem piecewiseLinearInterp_smul {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (c : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    piecewiseLinearInterp G (c • f) y = c * piecewiseLinearInterp G f y := by
  change piecewiseLinearInterp G (fun t ↦ c * f t) y = _
  simpa only [zero_mul, add_zero] using piecewiseLinearInterp_linear_comb G c 0 f 0 y

/-- Left scalar multiplication linearity of `PaperLib.ProbabilityTheory.piecewiseLinearInterp` in
the interpolated function. -/
theorem piecewiseLinearInterp_const_mul {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (c : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    piecewiseLinearInterp G (fun t ↦ c * f t) y = c * piecewiseLinearInterp G f y :=
  piecewiseLinearInterp_smul G c f y

/-- Preservation of constant functions under `PaperLib.ProbabilityTheory.piecewiseLinearInterp`. -/
theorem piecewiseLinearInterp_const {N : ℕ} {B : ℝ} (G : SortedGrid N B) (c y : ℝ) :
    piecewiseLinearInterp G (fun _ ↦ c) y = c := by
  by_cases hy : y ∈ Set.Icc 0 B
  · obtain ⟨i, hyi⟩ := G.exists_cell hy
    rw [piecewiseLinearInterp_eq_cell G (fun _ ↦ c) hyi]; simp
  · rcases lt_zero_or_gt_of_not_mem_Icc hy with hy0 | hyB
    · exact piecewiseLinearInterp_of_lt_zero G (fun _ ↦ c) hy0
    · exact piecewiseLinearInterp_of_gt G (fun _ ↦ c) hyB

/-- Exact reproduction of linear functions $t \mapsto c t$ on $[0, B]$ by
`PaperLib.ProbabilityTheory.piecewiseLinearInterp`. -/
theorem piecewiseLinearInterp_linear {N : ℕ} {B : ℝ} (G : SortedGrid N B) (c : ℝ)
    {y : ℝ} (hy : y ∈ Set.Icc 0 B) :
    piecewiseLinearInterp G (fun t ↦ c * t) y = c * y := by
  obtain ⟨i, hyi⟩ := G.exists_cell hy
  rw [piecewiseLinearInterp_eq_cell G (fun t ↦ c * t) hyi]
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hne : G.pt i.succ - G.pt i.castSucc ≠ 0 := sub_ne_zero.mpr (G.strictMono hlt).ne'
  field_simp; ring

/-- Weighted nodal error propagation: if $f(0) = g(0) = 0$ and
$|f(y_{i+1}) - g(y_{i+1})| \le y_{i+1} \varepsilon$ for every $i \in \mathrm{Fin}(N + 1)$, then
$|\mathrm{piecewiseLinearInterp}\, G\, f\, y - \mathrm{piecewiseLinearInterp}\, G\, g\, y| \le
y \varepsilon$ for all $y \in [0, B]$. -/
theorem abs_piecewiseLinearInterp_sub_le_weighted {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    {f g : ℝ → ℝ} {ε : ℝ} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfg : ∀ i : Fin (N + 1), |f (G.pt i.succ) - g (G.pt i.succ)| ≤ G.pt i.succ * ε)
    {y : ℝ} (hy : y ∈ Set.Icc 0 B) :
    |piecewiseLinearInterp G f y - piecewiseLinearInterp G g y| ≤ y * ε := by
  have hall : ∀ k : Fin (N + 2), |f (G.pt k) - g (G.pt k)| ≤ G.pt k * ε := fun k ↦ by
    cases k using Fin.cases with
    | zero => simp [G.pt_zero, hf0, hg0]
    | succ i => exact hfg i
  obtain ⟨i, hyi⟩ := G.exists_cell hy
  rw [piecewiseLinearInterp_eq_cell G f hyi, piecewiseLinearInterp_eq_cell G g hyi]
  change |cellSecantLine G f i y - cellSecantLine G g i y| ≤ y * ε
  rw [cellSecantLine_eq_convexCombination G f i y, cellSecantLine_eq_convexCombination G g i y]
  obtain ⟨⟨ht0, _, h1t0⟩, hy_comb⟩ := cell_param_mem_Icc G i hyi
  set x₀ : ℝ := G.pt i.castSucc
  set x₁ : ℝ := G.pt i.succ
  set t : ℝ := (y - x₀) / (x₁ - x₀)
  rw [show ((1 - t) * f x₀ + t * f x₁) - ((1 - t) * g x₀ + t * g x₁) =
      (1 - t) * (f x₀ - g x₀) + t * (f x₁ - g x₁) by ring]
  calc |(1 - t) * (f x₀ - g x₀) + t * (f x₁ - g x₁)|
        ≤ |(1 - t) * (f x₀ - g x₀)| + |t * (f x₁ - g x₁)| := abs_add_le _ _
    _ = (1 - t) * |f x₀ - g x₀| + t * |f x₁ - g x₁| := by
        rw [abs_mul, abs_of_nonneg h1t0, abs_mul, abs_of_nonneg ht0]
    _ ≤ (1 - t) * (x₀ * ε) + t * (x₁ * ε) := add_le_add
        (mul_le_mul_of_nonneg_left (hall i.castSucc) h1t0)
        (mul_le_mul_of_nonneg_left (hall i.succ) ht0)
    _ = ((1 - t) * x₀ + t * x₁) * ε := by ring
    _ = y * ε := by rw [hy_comb]

private lemma concaveOn_cellSecantLine {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (f : ℝ → ℝ) (i : Fin (N + 1)) :
    ConcaveOn ℝ (Set.Icc 0 B) (cellSecantLine G f i) := by
  refine ⟨convex_Icc 0 B, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, cellSecantLine]
  set s : ℝ := (f (G.pt i.succ) - f (G.pt i.castSucc)) / (G.pt i.succ - G.pt i.castSucc)
  calc a * (f (G.pt i.castSucc) + s * (y₁ - G.pt i.castSucc)) +
        b * (f (G.pt i.castSucc) + s * (y₂ - G.pt i.castSucc))
      = (a + b) * f (G.pt i.castSucc) +
          s * ((a * y₁ + b * y₂) - (a + b) * G.pt i.castSucc) := by ring
    _ ≤ f (G.pt i.castSucc) + s * ((a * y₁ + b * y₂) - G.pt i.castSucc) := by
        rw [hab, one_mul, one_mul]

private lemma concaveOn_finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {D : Set ℝ} {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, ConcaveOn ℝ D (g i)) :
    ConcaveOn ℝ D (fun y ↦ s.inf' hs (fun i ↦ g i y)) := by
  have hD : Convex ℝ D := by obtain ⟨i₀, hi₀⟩ := hs; exact (hg i₀ hi₀).1
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine Finset.le_inf' hs _ fun i hi ↦ ?_
  have hconc := (hg i hi).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconc
  exact (add_le_add (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun j ↦ g j x) hi) ha)
    (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun j ↦ g j y) hi) hb)).trans hconc

private lemma secant_anti_of_le {B : ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc 0 B) f)
    {a b c d : ℝ} (ha : a ∈ Set.Icc 0 B) (hd : d ∈ Set.Icc 0 B)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    (f d - f c) / (d - c) ≤ (f b - f a) / (b - a) := by
  rcases eq_or_lt_of_le hbc with rfl | hlt
  · exact hf.slope_anti_adjacent ha hd hab hcd
  · have hb : b ∈ Set.Icc 0 B := ⟨ha.1.trans hab.le, (hlt.trans hcd).le.trans hd.2⟩
    have hc : c ∈ Set.Icc 0 B := ⟨(ha.1.trans hab.le).trans hlt.le, hcd.le.trans hd.2⟩
    exact (hf.slope_anti_adjacent hb hd hlt hcd).trans (hf.slope_anti_adjacent ha hc hab hlt)

private lemma cellSecantLine_le_of_concaveOn {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc 0 B) f) {i j : Fin (N + 1)} {y : ℝ}
    (hyj : y ∈ Set.Icc (G.pt j.castSucc) (G.pt j.succ)) :
    cellSecantLine G f j y ≤ cellSecantLine G f i y := by
  let sec : ℝ → ℝ → ℝ := fun a b ↦ (f b - f a) / (b - a)
  have hlt_i : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hlt_j : j.castSucc < j.succ := Fin.castSucc_lt_succ
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hij_le : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
    have hs_le := secant_anti_of_le hf (G.pt_mem_Icc i.castSucc) (G.pt_mem_Icc j.succ)
      (G.strictMono hlt_i) (G.strictMono.monotone hij_le) (G.strictMono hlt_j)
    have hstep1 : cellSecantLine G f j y ≤
        f (G.pt j.castSucc) + sec (G.pt i.castSucc) (G.pt i.succ) * (y - G.pt j.castSucc) := by
      simp only [cellSecantLine, sec]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs_le (sub_nonneg.mpr hyj.1))
    have hstep2 : f (G.pt j.castSucc) - f (G.pt i.succ) ≤
        sec (G.pt i.castSucc) (G.pt i.succ) * (G.pt j.castSucc - G.pt i.succ) := by
      rcases eq_or_lt_of_le (G.strictMono.monotone hij_le) with heq | hlt
      · simp [heq]
      · have hsl := hf.slope_anti_adjacent (G.pt_mem_Icc i.castSucc) (G.pt_mem_Icc j.castSucc)
          (G.strictMono hlt_i) hlt
        simpa [sec, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] using
          mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
    rw [cellSecantLine_eq_right G f i y]
    change cellSecantLine G f j y ≤
      f (G.pt i.succ) + sec (G.pt i.castSucc) (G.pt i.succ) * (y - G.pt i.succ)
    linarith
  · exact le_rfl
  · have hji_le : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hji
    have hs_le := secant_anti_of_le hf (G.pt_mem_Icc j.castSucc) (G.pt_mem_Icc i.succ)
      (G.strictMono hlt_j) (G.strictMono.monotone hji_le) (G.strictMono hlt_i)
    have hstep1 : f (G.pt j.succ) + sec (G.pt j.castSucc) (G.pt j.succ) * (y - G.pt j.succ) ≤
        f (G.pt j.succ) + sec (G.pt i.castSucc) (G.pt i.succ) * (y - G.pt j.succ) :=
      add_le_add le_rfl (mul_le_mul_of_nonpos_right hs_le (sub_nonpos.mpr hyj.2))
    have hstep2 : sec (G.pt i.castSucc) (G.pt i.succ) * (G.pt i.castSucc - G.pt j.succ) ≤
        f (G.pt i.castSucc) - f (G.pt j.succ) := by
      rcases eq_or_lt_of_le (G.strictMono.monotone hji_le) with heq | hlt
      · simp [heq]
      · have hsl := hf.slope_anti_adjacent (G.pt_mem_Icc j.succ) (G.pt_mem_Icc i.succ)
          hlt (G.strictMono hlt_i)
        simpa [sec, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] using
          mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
    rw [cellSecantLine_eq_right G f j y]
    change f (G.pt j.succ) + sec (G.pt j.castSucc) (G.pt j.succ) * (y - G.pt j.succ) ≤
      f (G.pt i.castSucc) + sec (G.pt i.castSucc) (G.pt i.succ) * (y - G.pt i.castSucc)
    linarith

/-- Concavity preservation: if `f` is concave on `[0, B]`, then `piecewiseLinearInterp G f` is
concave on `[0, B]`. -/
theorem concaveOn_piecewiseLinearInterp {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc 0 B) f) :
    ConcaveOn ℝ (Set.Icc 0 B) (piecewiseLinearInterp G f) := by
  have hinf : ConcaveOn ℝ (Set.Icc 0 B)
      (fun y ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (N + 1) ↦ cellSecantLine G f i y)) :=
    concaveOn_finset_inf' Finset.univ_nonempty fun i _ ↦ concaveOn_cellSecantLine G f i
  refine hinf.congr fun y hy ↦ ?_
  obtain ⟨j, hyj⟩ := G.exists_cell hy
  rw [piecewiseLinearInterp_eq_cell G f hyj]
  change Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (N + 1) ↦ cellSecantLine G f i y) =
    cellSecantLine G f j y
  exact le_antisymm
    (Finset.inf'_le (fun i : Fin (N + 1) ↦ cellSecantLine G f i y) (Finset.mem_univ j))
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ cellSecantLine_le_of_concaveOn G hf hyj)

/-- Uniform $2 L \cdot \mathrm{mesh}$ approximation bound: if `f` is $L$-Lipschitz on `[0, B]` with
$L \ge 0$, then
$|\mathrm{piecewiseLinearInterp}\, G\, f\, y - f(y)| \le 2 L \cdot G.\mathrm{mesh}$
for every $y \in [0, B]$. -/
theorem abs_piecewiseLinearInterp_sub_self_le {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ Set.Icc 0 B, ∀ y ∈ Set.Icc 0 B, |f x - f y| ≤ L * |x - y|)
    {y : ℝ} (hy : y ∈ Set.Icc 0 B) :
    |piecewiseLinearInterp G f y - f y| ≤ 2 * L * G.mesh := by
  obtain ⟨i, hyi⟩ := G.exists_cell hy
  rw [piecewiseLinearInterp_eq_cell G f hyi]
  change |cellSecantLine G f i y - f y| ≤ 2 * L * G.mesh
  rw [cellSecantLine_eq_convexCombination G f i y]
  obtain ⟨⟨ht0, _, h1t0⟩, _⟩ := cell_param_mem_Icc G i hyi
  set x₀ : ℝ := G.pt i.castSucc
  set x₁ : ℝ := G.pt i.succ
  set t : ℝ := (y - x₀) / (x₁ - x₀)
  have hx₀_dist : |x₀ - y| ≤ G.mesh := by
    rw [abs_of_nonpos (sub_nonpos.mpr hyi.1), neg_sub]
    exact (sub_le_sub_right hyi.2 x₀).trans (G.sub_le_mesh i)
  have hx₁_dist : |x₁ - y| ≤ G.mesh := by
    rw [abs_of_nonneg (sub_nonneg.mpr hyi.2)]
    exact (sub_le_sub_left hyi.1 x₁).trans (G.sub_le_mesh i)
  rw [show ((1 - t) * f x₀ + t * f x₁) - f y =
      (1 - t) * (f x₀ - f y) + t * (f x₁ - f y) by ring]
  calc |(1 - t) * (f x₀ - f y) + t * (f x₁ - f y)|
        ≤ |(1 - t) * (f x₀ - f y)| + |t * (f x₁ - f y)| := abs_add_le _ _
    _ = (1 - t) * |f x₀ - f y| + t * |f x₁ - f y| := by
        rw [abs_mul, abs_of_nonneg h1t0, abs_mul, abs_of_nonneg ht0]
    _ ≤ (1 - t) * (L * |x₀ - y|) + t * (L * |x₁ - y|) := add_le_add
        (mul_le_mul_of_nonneg_left (hf x₀ (G.pt_mem_Icc i.castSucc) y hy) h1t0)
        (mul_le_mul_of_nonneg_left (hf x₁ (G.pt_mem_Icc i.succ) y hy) ht0)
    _ ≤ (1 - t) * (L * G.mesh) + t * (L * G.mesh) := add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx₀_dist hL) h1t0)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx₁_dist hL) ht0)
    _ = L * G.mesh := by ring
    _ ≤ 2 * L * G.mesh := by linarith [mul_nonneg hL G.mesh_nonneg]

end PiecewiseLinearInterp

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma concaveOn_neg_sub_sq {D : Set ℝ} (hD : Convex ℝ D) (c d : ℝ) :
    ConcaveOn ℝ D (fun y ↦ -(y - c) ^ 2 + d) := by
  refine ⟨hD, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : a * (-(x - c) ^ 2 + d) + b * (-(y - c) ^ 2 + d) =
      -(a * x + b * y - c) ^ 2 + d - a * b * (x - y) ^ 2 := by
    linear_combination (a * x ^ 2 + b * y ^ 2 - c ^ 2 + d) * hab
  linarith

/-- Non-vacuity witness for `PaperLib.ProbabilityTheory.concaveOn_weightedBoxSup`: a two-state
uniform distribution with heterogeneous upper bounds and quadratic-concave utility functions
produces a concave value function on `[0, 3]` with nonempty feasible sets on the entire domain. -/
private theorem exists_weightedBoxSup_concaveOn_witness :
    ∃ (p κ : Fin 2 → ℝ) (B : ℝ) (W : Fin 2 → ℝ → ℝ),
      IsProbDist p ∧ (∀ x', 0 ≤ κ x') ∧ (∀ x', κ x' ≤ B) ∧
        (∀ x', ConcaveOn ℝ (Set.Icc 0 B) (W x')) ∧
        (∀ y ∈ Set.Icc 0 (∑ x', p x' * κ x'), (weightedBoxConstraint p κ y).Nonempty) ∧
        ConcaveOn ℝ (Set.Icc 0 (∑ x', p x' * κ x'))
          (fun y ↦ sSup ((fun u : Fin 2 → ℝ ↦ ∑ x', p x' * W x' (u x')) ''
            weightedBoxConstraint p κ y)) := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let κ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 4
  let W : Fin 2 → ℝ → ℝ := fun _ x ↦ -(x ^ 2)
  have hp : IsProbDist p :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [p, Fin.sum_univ_two]⟩
  have hκ : ∀ x', 0 ≤ κ x' := fun i ↦ by fin_cases i <;> norm_num [κ]
  have hκB : ∀ x', κ x' ≤ (4 : ℝ) := fun i ↦ by fin_cases i <;> norm_num [κ]
  have hW : ∀ x', ConcaveOn ℝ (Set.Icc 0 (4 : ℝ)) (W x') := fun _ ↦ by
    simpa [W] using concaveOn_neg_sub_sq (convex_Icc (0 : ℝ) 4) 0 0
  exact ⟨p, κ, 4, W, hp, hκ, hκB, hW,
    fun y hy ↦ (nonempty_weightedBoxConstraint_iff hp hκ y).mpr hy,
    concaveOn_weightedBoxSup hp hκ hκB hW⟩

/-- Non-vacuity witness for `PaperLib.ProbabilityTheory.SortedGrid.geometric` and
`PaperLib.ProbabilityTheory.piecewiseLinearInterp`: on the 2-cell geometric grid over `[0, 4]` with
$y_1 = 1$ and step ratio $\theta = 2$, interpolating $f(y) = -(y - 2)^2 + 4$ preserves concavity on
`[0, 4]`, matches $f$ at all grid nodes $0, 1, 2, 4$, and satisfies the $2 L \cdot \mathrm{mesh}$
error bound with $L = 4$. -/
private theorem exists_geometricGrid_piecewiseLinear_witness :
    ∃ (G : SortedGrid 2 4) (f : ℝ → ℝ),
      G.pt 0 = 0 ∧ G.pt 1 = 1 ∧ G.pt 2 = 2 ∧ G.pt 3 = 4 ∧
        ConcaveOn ℝ (Set.Icc 0 4) (piecewiseLinearInterp G f) ∧
        (∀ y ∈ Set.Icc (0 : ℝ) 4, |piecewiseLinearInterp G f y - f y| ≤ 2 * 4 * G.mesh) := by
  let G : SortedGrid 2 4 := SortedGrid.geometric 2 (y₁ := 1) (by norm_num) (by norm_num)
  let f : ℝ → ℝ := fun y ↦ -(y - 2) ^ 2 + 4
  have hconc : ConcaveOn ℝ (Set.Icc 0 4) f :=
    concaveOn_neg_sub_sq (convex_Icc (0 : ℝ) 4) 2 4
  have hLip : ∀ x ∈ Set.Icc (0 : ℝ) 4, ∀ y ∈ Set.Icc (0 : ℝ) 4, |f x - f y| ≤ 4 * |x - y| := by
    intro x hx y hy
    have hfac : f x - f y = -(x + y - 4) * (x - y) := by simp only [f]; ring
    have habs : |-(x + y - 4)| ≤ 4 :=
      abs_le.mpr ⟨by linarith [hx.2, hy.2], by linarith [hx.1, hy.1]⟩
    rw [hfac, abs_mul]
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hp1 : G.pt 1 = 1 := by
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      SortedGrid.geometric_succ_of_pos (by norm_num)]; norm_num
  have hp2 : G.pt 2 = 2 := by
    rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
      SortedGrid.geometric_succ_of_pos (by norm_num)]; norm_num
  exact ⟨G, f, G.pt_zero, hp1, hp2, G.pt_last, concaveOn_piecewiseLinearInterp G hconc,
    fun y hy ↦ abs_piecewiseLinearInterp_sub_self_le G (by norm_num) hLip hy⟩

end Witnesses

end PaperLib.ProbabilityTheory
