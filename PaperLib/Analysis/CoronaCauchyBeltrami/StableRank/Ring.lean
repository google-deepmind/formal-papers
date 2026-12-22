module

public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Bass Stable Rank One, Topological Stable Ranks One and Two, and Bounded Unit-Bézout Solutions

This module develops invertible (unimodular) and reducible pairs, Bass stable rank $1$
($\mathrm{bsr}(A) = 1$), topological stable ranks $1$ and $2$ ($\mathrm{tsr}(A) = 1, 2$), and
$C$-bounded unit-Bézout solutions for commutative unital rings and normed commutative rings,
together with the general Banach-ring inequality $\mathrm{tsr}(A) = 1 \implies \mathrm{bsr}(A) = 1$
and concrete positive and negative `[Nontrivial]` witnesses on $\mathbb{Z}$, $\mathbb{Q}$,
$\mathbb{R}$, and $C([-1, 1], \mathbb{R})$.

## Main declarations

- `Ring.IsInvertiblePair`, `Ring.IsReduciblePair`, `Ring.IsReduciblePair.isInvertiblePair`:
  unimodular and reducible pairs in a commutative unital ring and the implication from reducibility
  to invertibility.
- `Ring.HasBassStableRankOne`, `Ring.HasTopStableRankOne`, `Ring.HasTopStableRankTwo`,
  `Ring.HasTopStableRankOne.hasBassStableRankOne`: Bass stable rank $1$, topological stable ranks
  $1$ and $2$ on normed commutative rings, and the Banach-ring implication
  $\mathrm{tsr}(A) = 1 \implies \mathrm{bsr}(A) = 1$.
- `Ring.HasBoundedUnitBezoutSolution`, `Ring.HasBoundedUnitBezoutSolution.isReduciblePair`:
  $C$-bounded unit-Bézout solutions and the resulting reducibility of the pair.
- `Ring.isInvertiblePair_two_five_int`, `Ring.not_isInvertiblePair_two_four_int`,
  `Ring.isReduciblePair_one_zero_int`, `Ring.not_isReduciblePair_two_five_int`,
  `Ring.hasBassStableRankOne_rat`, `Ring.not_hasBassStableRankOne_int`,
  `Ring.hasTopStableRankOne_real`, `Ring.not_hasTopStableRankTwo_real`,
  `Ring.not_hasTopStableRankOne_continuousMap_Icc`, `Ring.hasTopStableRankTwo_continuousMap_Icc`,
  `Ring.hasBoundedUnitBezoutSolution_one_zero_real`,
  `Ring.not_hasBoundedUnitBezoutSolution_zero_zero_real`: positive non-vacuity and negative
  non-tautology witnesses on $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{R}$, and
  $C([-1, 1], \mathbb{R})$.
-/

@[expose] public section

open Set Polynomial
open scoped Polynomial

namespace Ring

section StableRanksAndUnitBezout

variable {A : Type*}

/-- A pair $(f_1, f_2) \in A^2$ in a commutative unital ring $A$ is *invertible* (unimodular) if
$f_1 g_1 + f_2 g_2 = 1$ for some $g_1, g_2 \in A$. -/
def IsInvertiblePair [CommRing A] (f₁ f₂ : A) : Prop :=
  ∃ g₁ g₂ : A, f₁ * g₁ + f₂ * g₂ = 1

/-- Definitional unfolding of `Ring.IsInvertiblePair`. -/
lemma isInvertiblePair_def [CommRing A] (f₁ f₂ : A) :
    IsInvertiblePair f₁ f₂ = ∃ g₁ g₂ : A, f₁ * g₁ + f₂ * g₂ = 1 := rfl

/-- Characterization of `Ring.IsInvertiblePair` by existence of a Bézout pair. -/
@[simp, grind =]
lemma isInvertiblePair_iff [CommRing A] {f₁ f₂ : A} :
    IsInvertiblePair f₁ f₂ ↔ ∃ g₁ g₂ : A, f₁ * g₁ + f₂ * g₂ = 1 := Iff.rfl

/-- A pair $(f_1, f_2) \in A^2$ in a commutative unital ring $A$ is *reducible* if there exists
$h \in A$ such that $f_1 + h f_2 \in A^\times$. -/
def IsReduciblePair [CommRing A] (f₁ f₂ : A) : Prop :=
  ∃ h : A, IsUnit (f₁ + h * f₂)

/-- Definitional unfolding of `Ring.IsReduciblePair`. -/
lemma isReduciblePair_def [CommRing A] (f₁ f₂ : A) :
    IsReduciblePair f₁ f₂ = ∃ h : A, IsUnit (f₁ + h * f₂) := rfl

/-- Characterization of `Ring.IsReduciblePair` by existence of a unit translate $f_1 + h f_2$. -/
@[simp, grind =]
lemma isReduciblePair_iff [CommRing A] {f₁ f₂ : A} :
    IsReduciblePair f₁ f₂ ↔ ∃ h : A, IsUnit (f₁ + h * f₂) := Iff.rfl

/-- Every reducible pair $(f_1, f_2)$ in a commutative unital ring $A$ is invertible: if
$f_1 + h f_2 = u \in A^\times$, then $f_1 u^{-1} + f_2 (h u^{-1}) = 1$. -/
theorem IsReduciblePair.isInvertiblePair [CommRing A] {f₁ f₂ : A}
    (hred : IsReduciblePair f₁ f₂) : IsInvertiblePair f₁ f₂ := by
  rcases hred with ⟨h, u, hu⟩
  refine ⟨↑u⁻¹, h * ↑u⁻¹, ?_⟩
  calc f₁ * ↑u⁻¹ + f₂ * (h * ↑u⁻¹) = (f₁ + h * f₂) * ↑u⁻¹ := by ring
    _ = ↑u * ↑u⁻¹ := by rw [← hu]
    _ = 1 := Units.mul_inv u

/-- A commutative unital ring $A$ has *Bass stable rank one* ($\mathrm{bsr}(A) = 1$) if every
invertible pair in $A^2$ is reducible. -/
def HasBassStableRankOne (A : Type*) [CommRing A] : Prop :=
  ∀ f₁ f₂ : A, IsInvertiblePair f₁ f₂ → IsReduciblePair f₁ f₂

/-- Definitional unfolding of `Ring.HasBassStableRankOne`. -/
lemma hasBassStableRankOne_def (A : Type*) [CommRing A] :
    HasBassStableRankOne A = ∀ f₁ f₂ : A, IsInvertiblePair f₁ f₂ → IsReduciblePair f₁ f₂ := rfl

/-- Characterization of `Ring.HasBassStableRankOne`. -/
@[simp, grind =]
lemma hasBassStableRankOne_iff [CommRing A] :
    HasBassStableRankOne A ↔ ∀ f₁ f₂ : A, IsInvertiblePair f₁ f₂ → IsReduciblePair f₁ f₂ :=
  Iff.rfl

/-- A normed commutative ring $A$ has *topological stable rank one* ($\mathrm{tsr}(A) = 1$) if its
group of units $A^\times$ is norm-dense in $A$. -/
def HasTopStableRankOne (A : Type*) [NormedCommRing A] : Prop :=
  Dense {u : A | IsUnit u}

/-- Definitional unfolding of `Ring.HasTopStableRankOne`. -/
lemma hasTopStableRankOne_def (A : Type*) [NormedCommRing A] :
    HasTopStableRankOne A = Dense {u : A | IsUnit u} := rfl

/-- Characterization of `Ring.HasTopStableRankOne` as density of units. -/
@[simp, grind =]
lemma hasTopStableRankOne_iff [NormedCommRing A] :
    HasTopStableRankOne A ↔ Dense {u : A | IsUnit u} := Iff.rfl

/-- A normed commutative ring $A$ has *topological stable rank two* ($\mathrm{tsr}(A) = 2$) if
$A^\times$ is not norm-dense in $A$ while the set of invertible pairs is norm-dense in
$A \times A$. -/
def HasTopStableRankTwo (A : Type*) [NormedCommRing A] : Prop :=
  ¬ Dense {u : A | IsUnit u} ∧ Dense {p : A × A | IsInvertiblePair p.1 p.2}

/-- Definitional unfolding of `Ring.HasTopStableRankTwo`. -/
lemma hasTopStableRankTwo_def (A : Type*) [NormedCommRing A] :
    HasTopStableRankTwo A =
      (¬ Dense {u : A | IsUnit u} ∧ Dense {p : A × A | IsInvertiblePair p.1 p.2}) := rfl

/-- Characterization of `Ring.HasTopStableRankTwo`. -/
@[simp, grind =]
lemma hasTopStableRankTwo_iff [NormedCommRing A] :
    HasTopStableRankTwo A ↔
      ¬ Dense {u : A | IsUnit u} ∧ Dense {p : A × A | IsInvertiblePair p.1 p.2} := Iff.rfl

/-- In a commutative Banach ring $A$ (`[NormedCommRing A] [CompleteSpace A]`), topological stable
rank one implies Bass stable rank one ($\mathrm{bsr}(A) \le \mathrm{tsr}(A)$ at rank $1$). -/
theorem HasTopStableRankOne.hasBassStableRankOne [NormedCommRing A] [CompleteSpace A]
    (htsr : HasTopStableRankOne A) : HasBassStableRankOne A := by
  intro f₁ f₂ ⟨g₁, g₂, hbez⟩
  have hpos : 0 < (‖f₁‖ + 1)⁻¹ := inv_pos.mpr (by positivity)
  obtain ⟨u, hu_mem, u₀, rfl⟩ := Metric.dense_iff.mp htsr g₁ (‖f₁‖ + 1)⁻¹ hpos
  rw [Metric.mem_ball, dist_eq_norm] at hu_mem
  have hnorm_lt : ‖-(f₁ * (↑u₀ - g₁))‖ < 1 := by
    rw [norm_neg]
    calc ‖f₁ * (↑u₀ - g₁)‖ ≤ ‖f₁‖ * ‖(↑u₀ : A) - g₁‖ := norm_mul_le _ _
      _ ≤ ‖f₁‖ * (‖f₁‖ + 1)⁻¹ := mul_le_mul_of_nonneg_left hu_mem.le (norm_nonneg _)
      _ < (‖f₁‖ + 1) * (‖f₁‖ + 1)⁻¹ := mul_lt_mul_of_pos_right (lt_add_one ‖f₁‖) hpos
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hu_sum : IsUnit (f₁ * ↑u₀ + f₂ * g₂) := by
    have heq : f₁ * ↑u₀ + f₂ * g₂ = 1 - -(f₁ * (↑u₀ - g₁)) := by
      calc f₁ * ↑u₀ + f₂ * g₂ = (f₁ * g₁ + f₂ * g₂) + f₁ * (↑u₀ - g₁) := by ring
        _ = 1 - -(f₁ * (↑u₀ - g₁)) := by rw [hbez]; ring
    rw [heq]; exact isUnit_one_sub_of_norm_lt_one hnorm_lt
  refine ⟨g₂ * ↑u₀⁻¹, ?_⟩
  have hprod : IsUnit ((f₁ * ↑u₀ + f₂ * g₂) * ↑u₀⁻¹) := hu_sum.mul u₀⁻¹.isUnit
  have hrew : (f₁ * ↑u₀ + f₂ * g₂) * ↑u₀⁻¹ = f₁ + g₂ * ↑u₀⁻¹ * f₂ := by
    calc (f₁ * ↑u₀ + f₂ * g₂) * ↑u₀⁻¹ = f₁ * (↑u₀ * ↑u₀⁻¹) + g₂ * ↑u₀⁻¹ * f₂ := by ring
      _ = f₁ + g₂ * ↑u₀⁻¹ * f₂ := by rw [Units.mul_inv, mul_one]
  rwa [hrew] at hprod

/-- Given $C \in \mathbb{R}$ and $f_1, f_2 \in A$ in a normed commutative ring $A$, $(f_1, f_2)$
admits a *bounded unit-Bézout solution with bound $C$* if there exist a unit $g_1 \in A^\times$ and
$g_2 \in A$ with $\|g_1\| \le C$, $\|g_1^{-1}\| \le C$, $\|g_2\| \le C$, and
$f_1 g_1 + f_2 g_2 = 1$. -/
def HasBoundedUnitBezoutSolution [NormedCommRing A] (C : ℝ) (f₁ f₂ : A) : Prop :=
  ∃ (g₁ : Aˣ) (g₂ : A),
    ‖(g₁ : A)‖ ≤ C ∧ ‖((g₁⁻¹ : Aˣ) : A)‖ ≤ C ∧ ‖g₂‖ ≤ C ∧ f₁ * (g₁ : A) + f₂ * g₂ = 1

/-- Definitional unfolding of `Ring.HasBoundedUnitBezoutSolution`. -/
lemma hasBoundedUnitBezoutSolution_def [NormedCommRing A] (C : ℝ) (f₁ f₂ : A) :
    HasBoundedUnitBezoutSolution C f₁ f₂ =
      ∃ (g₁ : Aˣ) (g₂ : A),
        ‖(g₁ : A)‖ ≤ C ∧ ‖((g₁⁻¹ : Aˣ) : A)‖ ≤ C ∧ ‖g₂‖ ≤ C ∧
          f₁ * (g₁ : A) + f₂ * g₂ = 1 := rfl

/-- Characterization of `Ring.HasBoundedUnitBezoutSolution`. -/
@[simp, grind =]
lemma hasBoundedUnitBezoutSolution_iff [NormedCommRing A] {C : ℝ} {f₁ f₂ : A} :
    HasBoundedUnitBezoutSolution C f₁ f₂ ↔
      ∃ (g₁ : Aˣ) (g₂ : A),
        ‖(g₁ : A)‖ ≤ C ∧ ‖((g₁⁻¹ : Aˣ) : A)‖ ≤ C ∧ ‖g₂‖ ≤ C ∧
          f₁ * (g₁ : A) + f₂ * g₂ = 1 := Iff.rfl

/-- Every pair $(f_1, f_2)$ admitting a bounded unit-Bézout solution is reducible via
$h = g_2 g_1^{-1}$, since $f_1 + (g_2 g_1^{-1}) f_2 = g_1^{-1} \in A^\times$. -/
theorem HasBoundedUnitBezoutSolution.isReduciblePair [NormedCommRing A] {C : ℝ} {f₁ f₂ : A}
    (hsol : HasBoundedUnitBezoutSolution C f₁ f₂) : IsReduciblePair f₁ f₂ := by
  rcases hsol with ⟨g₁, g₂, _, _, _, hbez⟩
  refine ⟨g₂ * ↑g₁⁻¹, ?_⟩
  have heq : f₁ + g₂ * ↑g₁⁻¹ * f₂ = ↑g₁⁻¹ := by
    calc f₁ + g₂ * ↑g₁⁻¹ * f₂
        = f₁ * (↑g₁ * ↑g₁⁻¹) + g₂ * ↑g₁⁻¹ * f₂ := by rw [Units.mul_inv, mul_one]
      _ = (f₁ * ↑g₁ + f₂ * g₂) * ↑g₁⁻¹ := by ring
      _ = ↑g₁⁻¹ := by rw [hbez, one_mul]
  rw [heq]; exact g₁⁻¹.isUnit

/-- Positive non-vacuity witness for `IsInvertiblePair` on $\mathbb{Z}$: $(2, 5)$ is invertible. -/
theorem isInvertiblePair_two_five_int : IsInvertiblePair (2 : ℤ) 5 := ⟨-2, 1, by norm_num⟩

/-- Negative non-tautology witness for `IsInvertiblePair` on $\mathbb{Z}$: $(2, 4)$ is not
invertible. -/
theorem not_isInvertiblePair_two_four_int : ¬ IsInvertiblePair (2 : ℤ) 4 := by
  rintro ⟨_, _, h⟩; omega

/-- Positive non-vacuity witness for `IsReduciblePair` on $\mathbb{Z}$: $(1, 0)$ is reducible. -/
theorem isReduciblePair_one_zero_int : IsReduciblePair (1 : ℤ) 0 := ⟨0, by simp⟩

/-- Negative non-tautology witness for `IsReduciblePair` on $\mathbb{Z}$: $(2, 5)$ is not
reducible in $\mathbb{Z}$. -/
theorem not_isReduciblePair_two_five_int : ¬ IsReduciblePair (2 : ℤ) 5 := by
  rintro ⟨h, hu⟩
  rcases Int.isUnit_iff.mp hu with h1 | hm1 <;> omega

/-- Positive non-vacuity witness for `HasBassStableRankOne`: $\mathbb{Q}$ has Bass stable rank
one. -/
theorem hasBassStableRankOne_rat : HasBassStableRankOne ℚ := by
  intro f₁ f₂ ⟨g₁, g₂, hbez⟩
  by_cases hf₂ : f₂ = 0
  · subst hf₂; rw [zero_mul, add_zero] at hbez
    exact ⟨0, by simp [isUnit_iff_ne_zero, left_ne_zero_of_mul_eq_one hbez]⟩
  · exact ⟨(1 - f₁) / f₂, by rw [div_mul_cancel₀ _ hf₂, add_sub_cancel]; exact isUnit_one⟩

/-- Negative non-tautology witness for `HasBassStableRankOne`: $\mathbb{Z}$ does not have Bass
stable rank one. -/
theorem not_hasBassStableRankOne_int : ¬ HasBassStableRankOne ℤ := fun h ↦
  not_isReduciblePair_two_five_int (h 2 5 isInvertiblePair_two_five_int)

/-- Positive non-vacuity witness for `HasTopStableRankOne`: $\mathbb{R}$ has topological stable
rank one. -/
theorem hasTopStableRankOne_real : HasTopStableRankOne ℝ := by
  intro x
  by_cases hx : x = 0
  · subst hx; rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨ε / 2, isUnit_iff_ne_zero.mpr (by positivity), ?_⟩
    rw [dist_zero_left, Real.norm_of_nonneg (by positivity)]; linarith
  · exact subset_closure (isUnit_iff_ne_zero.mpr hx)

/-- Negative non-tautology witness for `HasTopStableRankTwo`: $\mathbb{R}$ does not have
topological stable rank two. -/
theorem not_hasTopStableRankTwo_real : ¬ HasTopStableRankTwo ℝ := fun h ↦
  h.1 hasTopStableRankOne_real

/-- Negative non-tautology witness for `HasTopStableRankOne`: $C([-1, 1], \mathbb{R})$ does not
have topological stable rank one. -/
theorem not_hasTopStableRankOne_continuousMap_Icc :
    ¬ HasTopStableRankOne C(Icc (-1 : ℝ) 1, ℝ) := by
  rw [hasTopStableRankOne_iff, Metric.dense_iff]
  intro hd
  let idF : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ x.val, continuous_subtypeVal⟩
  obtain ⟨_, hu_dist, u₀, rfl⟩ := hd idF (1 / 2) (by norm_num)
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hd1 : ‖u₀.val ⟨-1, hm1⟩ - (-1)‖ < 1 / 2 :=
    (ContinuousMap.norm_coe_le_norm (u₀.val - idF) ⟨-1, hm1⟩).trans_lt
      (by simpa only [Metric.mem_ball, dist_eq_norm] using hu_dist)
  have hd2 : ‖u₀.val ⟨1, hp1⟩ - 1‖ < 1 / 2 :=
    (ContinuousMap.norm_coe_le_norm (u₀.val - idF) ⟨1, hp1⟩).trans_lt
      (by simpa only [Metric.mem_ball, dist_eq_norm] using hu_dist)
  rw [Real.norm_eq_abs, abs_lt] at hd1 hd2
  have hneg : u₀.val ⟨-1, hm1⟩ < 0 := by linarith
  have hpos : 0 < u₀.val ⟨1, hp1⟩ := by linarith
  let clamp : ℝ → Icc (-1 : ℝ) 1 := fun x ↦
    ⟨max (-1) (min 1 x), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous (fun x : ℝ ↦ u₀.val (clamp x)) :=
    u₀.val.continuous.comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)
  have hpre : IsPreconnected ((fun x : ℝ ↦ u₀.val (clamp x)) '' Icc (-1 : ℝ) 1) :=
    isPreconnected_Icc.image (fun x : ℝ ↦ u₀.val (clamp x)) hclamp_cont.continuousOn
  have hcl_m1 : clamp (-1) = ⟨-1, hm1⟩ := by ext; norm_num [clamp]
  have hcl_p1 : clamp 1 = ⟨1, hp1⟩ := by ext; norm_num [clamp]
  rcases hpre.Icc_subset ⟨-1, hm1, congrArg u₀.val hcl_m1⟩ ⟨1, hp1, congrArg u₀.val hcl_p1⟩
      ⟨hneg.le, hpos.le⟩ with ⟨x, hx, hx0⟩
  dsimp only at hx0
  have hcl : clamp x = ⟨x, hx⟩ := by ext; simp [clamp, min_eq_right hx.2, max_eq_right hx.1]
  rw [hcl] at hx0
  have hmul1 : (u₀.val * ↑u₀⁻¹) ⟨x, hx⟩ = 1 := by rw [Units.mul_inv]; rfl
  have hmul0 : (u₀.val * ↑u₀⁻¹) ⟨x, hx⟩ = 0 := by
    change u₀.val ⟨x, hx⟩ * (↑u₀⁻¹ : C(Icc (-1 : ℝ) 1, ℝ)) ⟨x, hx⟩ = 0
    rw [hx0, zero_mul]
  exact one_ne_zero (hmul1.symm.trans hmul0)

/-- Positive non-vacuity witness for `HasTopStableRankTwo`: $C([-1, 1], \mathbb{R})$ has
topological stable rank two. -/
theorem hasTopStableRankTwo_continuousMap_Icc :
    HasTopStableRankTwo C(Icc (-1 : ℝ) 1, ℝ) := by
  refine ⟨not_hasTopStableRankOne_continuousMap_Icc, Metric.dense_iff.mpr fun q ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_near_continuousMap (-1) 1 q.1 (ε / 2) hε2
  obtain ⟨p₂, hp₂⟩ := exists_polynomial_near_continuousMap (-1) 1 q.2 (ε / 2) hε2
  let P₁ : ℝ[X] := if p₁ = 0 then Polynomial.C (ε / 4) else p₁
  have hP₁_ne : P₁ ≠ 0 := by
    dsimp [P₁]; split_ifs with h0
    · exact Polynomial.C_ne_zero.mpr (by positivity)
    · exact h0
  have hP₁_dist : ‖P₁.toContinuousMapOn (Icc (-1 : ℝ) 1) - q.1‖ < ε := by
    dsimp [P₁]; split_ifs with h0
    · subst h0
      have hzero : (0 : ℝ[X]).toContinuousMapOn (Icc (-1 : ℝ) 1) = 0 := by ext; simp
      rw [hzero, zero_sub, norm_neg] at hp₁
      have hC : ‖(Polynomial.C (ε / 4)).toContinuousMapOn (Icc (-1 : ℝ) 1)‖ ≤ ε / 4 :=
        (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
          rw [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
            Polynomial.eval_C, Real.norm_of_nonneg (by positivity)]
      linarith [norm_sub_le ((Polynomial.C (ε / 4)).toContinuousMapOn (Icc (-1 : ℝ) 1)) q.1]
    · linarith
  obtain ⟨c, hc_mem, hc_not_S⟩ := (Set.Ioo_infinite hε2).exists_notMem_finset
    (P₁.roots.toFinset.image (fun r ↦ p₂.eval r))
  let P₂ : ℝ[X] := p₂ - Polynomial.C c
  have hP₂_dist : ‖P₂.toContinuousMapOn (Icc (-1 : ℝ) 1) - q.2‖ < ε := by
    have heq : P₂.toContinuousMapOn (Icc (-1 : ℝ) 1) - q.2 =
        (p₂.toContinuousMapOn (Icc (-1 : ℝ) 1) - q.2) -
          (Polynomial.C c).toContinuousMapOn (Icc (-1 : ℝ) 1) := by
      ext x; simp only [sub_apply, Polynomial.toContinuousMapOn_apply,
        Polynomial.toContinuousMap_apply, P₂, eval_sub, eval_C]; ring
    rw [heq]
    have hCc : ‖(Polynomial.C c).toContinuousMapOn (Icc (-1 : ℝ) 1)‖ ≤ c :=
      (ContinuousMap.norm_le _ hc_mem.1.le).mpr fun x ↦ by
        rw [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
          Polynomial.eval_C, Real.norm_of_nonneg hc_mem.1.le]
    linarith [norm_sub_le (p₂.toContinuousMapOn (Icc (-1 : ℝ) 1) - q.2)
      ((Polynomial.C c).toContinuousMapOn (Icc (-1 : ℝ) 1)), hc_mem.2]
  let f₁' : C(Icc (-1 : ℝ) 1, ℝ) := P₁.toContinuousMapOn (Icc (-1 : ℝ) 1)
  let f₂' : C(Icc (-1 : ℝ) 1, ℝ) := P₂.toContinuousMapOn (Icc (-1 : ℝ) 1)
  let D : C(Icc (-1 : ℝ) 1, ℝ) := f₁' * f₁' + f₂' * f₂'
  have hD_pos : ∀ x : Icc (-1 : ℝ) 1, D x ≠ 0 := by
    intro x h0
    change P₁.eval x.val * P₁.eval x.val + P₂.eval x.val * P₂.eval x.val = 0 at h0
    have h1 : P₁.eval x.val = 0 := by nlinarith
    have h2 : P₂.eval x.val = 0 := by nlinarith
    have hr : x.val ∈ P₁.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP₁_ne).mpr h1)
    have hp2c : p₂.eval x.val = c := by simp only [P₂, eval_sub, eval_C] at h2; linarith
    exact hc_not_S (Finset.mem_image.mpr ⟨x.val, hr, hp2c⟩)
  let Dinv : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ (D x)⁻¹, Continuous.inv₀ D.continuous hD_pos⟩
  refine ⟨(f₁', f₂'), ?_, ⟨f₁' * Dinv, f₂' * Dinv, ?_⟩⟩
  · rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by simpa only [dist_eq_norm, f₁'] using hP₁_dist)
      (by simpa only [dist_eq_norm, f₂'] using hP₂_dist)
  · ext x
    change f₁' x * (f₁' x * (D x)⁻¹) + f₂' x * (f₂' x * (D x)⁻¹) = 1
    calc f₁' x * (f₁' x * (D x)⁻¹) + f₂' x * (f₂' x * (D x)⁻¹)
        = D x * (D x)⁻¹ := by change _ = (f₁' x * f₁' x + f₂' x * f₂' x) * (D x)⁻¹; ring
      _ = 1 := mul_inv_cancel₀ (hD_pos x)

/-- Positive non-vacuity witness for `HasBoundedUnitBezoutSolution` on $\mathbb{R}$: $(1, 0)$
admits a bounded unit-Bézout solution with bound $1$. -/
theorem hasBoundedUnitBezoutSolution_one_zero_real :
    HasBoundedUnitBezoutSolution (1 : ℝ) (1 : ℝ) 0 :=
  ⟨1, 0, by simp, by simp, by simp, by simp⟩

/-- Negative non-tautology witness for `HasBoundedUnitBezoutSolution` on $\mathbb{R}$: $(0, 0)$
admits no bounded unit-Bézout solution for any bound $C \in \mathbb{R}$. -/
theorem not_hasBoundedUnitBezoutSolution_zero_zero_real (C : ℝ) :
    ¬ HasBoundedUnitBezoutSolution C (0 : ℝ) 0 := by rintro ⟨_, _, _, _, _, h⟩; norm_num at h

end StableRanksAndUnitBezout

end Ring
