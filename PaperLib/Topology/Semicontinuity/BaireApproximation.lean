module

public import PaperLib.Topology.Semicontinuity.ContinuousMajorant
public import PaperLib.Topology.Semicontinuity.SignEnvelope
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Topology.Semicontinuity.Approximation

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Baire Lipschitz Approximation and Finite-Measure Integral Representation

This module develops Baire's monotone Lipschitz continuous approximation theorem for real-valued
upper and lower semicontinuous functions on pseudometric spaces, together with finite-measure
Bochner integral convergence and continuous majorant/minorant extremal representations.

For $g : X \to \mathbb{R}$ on a pseudometric space $X$ and $n \in \mathbb{N}$, the penalized
supremum and infimum approximants `baireSupApprox` and `baireInfApprox` satisfy negation duality
$f_n(-g) = -h_n(g)$, $(n + 1)$-Lipschitz regularity, antitonicity/monotonicity in $n$, pointwise
convergence at points of upper/lower semicontinuity, and infimum/supremum representations over
`continuousMajorantSet` and `continuousMinorantSet`, with `baireInfApprox_eq_lscApproxAux_succ`
bridging to `TauCeti.lscApproxAux` when $0 \le g \le n + 1$. Against any finite measure on an
`OpensMeasurableSpace`, the Bochner integrals converge and yield integral extremal formulas on
compact pseudometric spaces.

## Main declarations

- `baireSupApprox`, `baireInfApprox`, `baireSupApprox_neg`, `baireInfApprox_neg`: penalized
  Lipschitz supremum/infimum approximants and negation duality.
- `baireSupApproxContinuousMap`, `baireInfApproxContinuousMap`,
  `baireInfApprox_eq_lscApproxAux_succ`: bundled continuous approximants and bridge to
  `TauCeti.lscApproxAux`.
- `tendsto_baireSupApprox`, `tendsto_baireInfApprox`, `eq_sInf_continuousMajorantSet`,
  `eq_sSup_continuousMinorantSet`, `UpperSemicontinuous.eq_sInf_continuousMajorantSet`,
  `LowerSemicontinuous.eq_sSup_continuousMinorantSet`: pointwise convergence and extremal formulas.
- `tendsto_integral_baireSupApprox`, `tendsto_integral_baireInfApprox`,
  `UpperSemicontinuous.integral_eq_sInf_continuousMajorantSet`,
  `LowerSemicontinuous.integral_eq_sSup_continuousMinorantSet`: finite-measure Bochner integral
  convergence and extremal representations.
- `baireSupApprox_indUpperPos_zero_neg_quarter`, `baireSupApprox_indUpperPos_three_neg_quarter`,
  `sInf_integral_dirac_Icc_origin_indicator`: concrete step-function and Dirac-measure witnesses.
-/

@[expose] public section

section BoundedRangeHelpers

open Set
open scoped Pointwise

private lemma bddAbove_range_neg_of_bddBelow {α : Type*} {g : α → ℝ}
    (hg : BddBelow (range g)) : BddAbove (range (-g)) := by
  obtain ⟨m, hm⟩ := hg
  exact ⟨-m, by rintro r ⟨x, rfl⟩; exact neg_le_neg (hm ⟨x, rfl⟩)⟩

private lemma bddBelow_range_neg_of_bddAbove {α : Type*} {g : α → ℝ}
    (hg : BddAbove (range g)) : BddBelow (range (-g)) := by
  obtain ⟨M, hM⟩ := hg
  exact ⟨-M, by rintro r ⟨x, rfl⟩; exact neg_le_neg (hM ⟨x, rfl⟩)⟩

private lemma exists_abs_le_of_bddBelow_range_of_bddAbove_range {α : Type*} {g : α → ℝ}
    (hbelow : BddBelow (range g)) (habove : BddAbove (range g)) :
    ∃ C : ℝ, ∀ x : α, |g x| ≤ C := by
  obtain ⟨m, hm⟩ := hbelow
  obtain ⟨M, hM⟩ := habove
  refine ⟨max |m| |M|, fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · exact (neg_le_neg (le_max_left |m| |M|)).trans ((neg_abs_le m).trans (hm ⟨x, rfl⟩))
  · exact (hM ⟨x, rfl⟩).trans ((le_abs_self M).trans (le_max_right |m| |M|))

private lemma image_continuousMinorantSet_eq_neg {X : Type*} [TopologicalSpace X]
    {L : C(X, ℝ) → ℝ} (hL : ∀ φ, L (-φ) = -L φ) (g : X → ℝ) :
    L '' continuousMinorantSet g = -(L '' continuousMajorantSet (-g)) := by
  ext r
  simp only [mem_image, mem_neg]
  refine ⟨fun ⟨φ, hφ, hr⟩ ↦
    ⟨-φ, mem_continuousMajorantSet_neg_iff.mpr (by simpa only [neg_neg] using hφ),
      by rw [hL, hr]⟩,
    fun ⟨ψ, hψ, hr⟩ ↦ ⟨-ψ, neg_mem_continuousMinorantSet_iff.mpr hψ, by linarith [hL ψ]⟩⟩

end BoundedRangeHelpers

section BaireApproximation

open Set Filter
open scoped Topology Pointwise ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-- Penalized Lipschitz supremum approximant
$f_n(x) := \sup_{y \in X} \bigl(g(y) - (n + 1) \, d(x, y)\bigr)$ of $g : X \to \mathbb{R}$. -/
noncomputable def baireSupApprox (g : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  sSup (range fun y : X ↦ g y - ((n : ℝ) + 1) * dist x y)

/-- Explicit function-level unfolding of `baireSupApprox`. -/
theorem baireSupApprox_def (g : X → ℝ) (n : ℕ) :
    baireSupApprox g n = fun x ↦ sSup (range fun y : X ↦ g y - ((n : ℝ) + 1) * dist x y) := rfl

/-- Pointwise unfolding of `baireSupApprox`. -/
@[grind =] theorem baireSupApprox_apply (g : X → ℝ) (n : ℕ) (x : X) :
    baireSupApprox g n x = sSup (range fun y : X ↦ g y - ((n : ℝ) + 1) * dist x y) := rfl

/-- Penalized Lipschitz infimum approximant
$h_n(x) := \inf_{y \in X} \bigl(g(y) + (n + 1) \, d(x, y)\bigr)$ of $g : X \to \mathbb{R}$. -/
noncomputable def baireInfApprox (g : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  sInf (range fun y : X ↦ g y + ((n : ℝ) + 1) * dist x y)

/-- Explicit function-level unfolding of `baireInfApprox`. -/
theorem baireInfApprox_def (g : X → ℝ) (n : ℕ) :
    baireInfApprox g n = fun x ↦ sInf (range fun y : X ↦ g y + ((n : ℝ) + 1) * dist x y) := rfl

/-- Pointwise unfolding of `baireInfApprox`. -/
@[grind =] theorem baireInfApprox_apply (g : X → ℝ) (n : ℕ) (x : X) :
    baireInfApprox g n x = sInf (range fun y : X ↦ g y + ((n : ℝ) + 1) * dist x y) := rfl

/-- Negation duality `baireSupApprox (-g) n x = -baireInfApprox g n x`. -/
@[simp, grind =] theorem baireSupApprox_neg (g : X → ℝ) (n : ℕ) (x : X) :
    baireSupApprox (-g) n x = -baireInfApprox g n x := by
  rw [baireSupApprox_apply, baireInfApprox_apply, ← Real.sSup_neg]
  congr 1
  ext r
  simp only [mem_range, Set.mem_neg, Pi.neg_apply]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, by linarith⟩, fun ⟨y, hy⟩ ↦ ⟨y, by linarith⟩⟩

/-- Negation duality `baireInfApprox (-g) n x = -baireSupApprox g n x`. -/
@[simp, grind =] theorem baireInfApprox_neg (g : X → ℝ) (n : ℕ) (x : X) :
    baireInfApprox (-g) n x = -baireSupApprox g n x := by
  have h := baireSupApprox_neg (-g) n x
  rw [neg_neg] at h
  linarith

/-- When $g : X \to \mathbb{R}$ has bounded-above range, $\{g(y) - (n + 1)\, d(x, y) \mid y \in X\}$
is bounded above at every $x \in X$. -/
theorem bddAbove_range_sub_mul_dist {g : X → ℝ} (hg : BddAbove (range g)) (n : ℕ) (x : X) :
    BddAbove (range fun y : X ↦ g y - ((n : ℝ) + 1) * dist x y) := by
  obtain ⟨M, hM⟩ := hg
  refine ⟨M, ?_⟩
  rintro r ⟨y, rfl⟩
  have hd : 0 ≤ ((n : ℝ) + 1) * dist x y := mul_nonneg (by positivity) dist_nonneg
  linarith [hM ⟨y, rfl⟩]

/-- Each Baire supremum approximant majorizes $g$ pointwise: $g \le f_n$. -/
theorem le_baireSupApprox {g : X → ℝ} (hg : BddAbove (range g)) (n : ℕ) :
    g ≤ baireSupApprox g n := fun x ↦ by
  rw [baireSupApprox_apply]
  simpa only [dist_self, mul_zero, sub_zero] using
    le_csSup (bddAbove_range_sub_mul_dist hg n x) ⟨x, rfl⟩

/-- Least-upper-bound elimination rule for `baireSupApprox g n x`. -/
theorem baireSupApprox_le_of_forall_le {g : X → ℝ} (n : ℕ) (x : X) {C : ℝ}
    (hC : ∀ y : X, g y - ((n : ℝ) + 1) * dist x y ≤ C) :
    baireSupApprox g n x ≤ C :=
  csSup_le ⟨_, x, rfl⟩ (by rintro r ⟨y, rfl⟩; exact hC y)

/-- Evaluation of `baireSupApprox` on a constant function equals the constant. -/
@[simp] theorem baireSupApprox_const (c : ℝ) (n : ℕ) (x : X) :
    baireSupApprox (fun _ : X ↦ c) n x = c := by
  refine le_antisymm (baireSupApprox_le_of_forall_le n x fun y ↦ ?_)
    (le_baireSupApprox ⟨c, by rintro r ⟨_, rfl⟩; exact le_rfl⟩ n x)
  have hd : 0 ≤ ((n : ℝ) + 1) * dist x y := mul_nonneg (by positivity) dist_nonneg
  linarith

/-- Evaluation of `baireInfApprox` on a constant function equals the constant. -/
@[simp] theorem baireInfApprox_const (c : ℝ) (n : ℕ) (x : X) :
    baireInfApprox (fun _ : X ↦ c) n x = c := by
  have h := baireSupApprox_neg (fun _ : X ↦ c) n x
  rw [show -(fun _ : X ↦ c) = fun _ : X ↦ -c from rfl, baireSupApprox_const] at h
  linarith

/-- Global upper bound $f_n(x) \le \sup_{y \in X} g(y)$ for `baireSupApprox`. -/
theorem baireSupApprox_le_sSup_range {g : X → ℝ} (hg : BddAbove (range g)) (n : ℕ) (x : X) :
    baireSupApprox g n x ≤ sSup (range g) := by
  refine baireSupApprox_le_of_forall_le n x fun y ↦ ?_
  have hd : 0 ≤ ((n : ℝ) + 1) * dist x y := mul_nonneg (by positivity) dist_nonneg
  linarith [le_csSup hg ⟨y, rfl⟩]

/-- Global lower bound $\inf_{y \in X} g(y) \le f_n(x)$ for `baireSupApprox`. -/
theorem sInf_range_le_baireSupApprox {g : X → ℝ}
    (hbelow : BddBelow (range g)) (habove : BddAbove (range g)) (n : ℕ) (x : X) :
    sInf (range g) ≤ baireSupApprox g n x :=
  (csInf_le hbelow ⟨x, rfl⟩).trans (le_baireSupApprox habove n x)

/-- Uniform absolute-value bound $|f_n(x)| \le M$ when $|g(y)| \le M$ for all $y \in X$. -/
theorem abs_baireSupApprox_le {g : X → ℝ} {M : ℝ} (hM : ∀ y : X, |g y| ≤ M) (n : ℕ) (x : X) :
    |baireSupApprox g n x| ≤ M := by
  have habove : BddAbove (range g) := ⟨M, by rintro r ⟨y, rfl⟩; exact (abs_le.mp (hM y)).2⟩
  refine abs_le.mpr ⟨(abs_le.mp (hM x)).1.trans (le_baireSupApprox habove n x),
    baireSupApprox_le_of_forall_le n x fun y ↦ ?_⟩
  have hd : 0 ≤ ((n : ℝ) + 1) * dist x y := mul_nonneg (by positivity) dist_nonneg
  linarith [(abs_le.mp (hM y)).2]

/-- The sequence `baireSupApprox g` is antitone in $n$: $m \le n \implies f_n \le f_m$. -/
theorem baireSupApprox_antitone {g : X → ℝ} (hg : BddAbove (range g)) :
    Antitone (baireSupApprox g) := fun m n hmn x ↦
  baireSupApprox_le_of_forall_le n x fun y ↦ by
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hmn' dist_nonneg) (g y)).trans
      (le_csSup (bddAbove_range_sub_mul_dist hg m x) ⟨y, rfl⟩)

/-- Stepwise decrease $f_{n+1} \le f_n$ of `baireSupApprox`. -/
theorem baireSupApprox_succ_le {g : X → ℝ} (hg : BddAbove (range g)) (n : ℕ) :
    baireSupApprox g (n + 1) ≤ baireSupApprox g n :=
  baireSupApprox_antitone hg (Nat.le_succ n)

/-- Each `baireSupApprox g n` is $(n + 1)$-Lipschitz when $g$ is bounded above. -/
theorem lipschitzWith_baireSupApprox {g : X → ℝ} (hg : BddAbove (range g)) (n : ℕ) :
    LipschitzWith (n + 1) (baireSupApprox g n) := by
  refine LipschitzWith.of_le_add_mul (n + 1) fun x₁ x₂ ↦
    baireSupApprox_le_of_forall_le n x₁ fun y ↦ ?_
  have htri : dist x₂ y ≤ dist x₁ x₂ + dist x₁ y :=
    dist_comm x₁ x₂ ▸ dist_triangle x₂ x₁ y
  have hy : g y - ((n : ℝ) + 1) * dist x₂ y ≤ baireSupApprox g n x₂ :=
    le_csSup (bddAbove_range_sub_mul_dist hg n x₂) ⟨y, rfl⟩
  have hcast : ((n + 1 : ℝ≥0) : ℝ) = (n : ℝ) + 1 := by norm_cast
  rw [hcast]
  have hmul : ((n : ℝ) + 1) * dist x₂ y ≤ ((n : ℝ) + 1) * (dist x₁ x₂ + dist x₁ y) :=
    mul_le_mul_of_nonneg_left htri (by positivity)
  linarith

/-- Continuity of `baireSupApprox g n` when $g$ is bounded above. -/
theorem continuous_baireSupApprox {g : X → ℝ} (hg : BddAbove (range g)) (n : ℕ) :
    Continuous (baireSupApprox g n) :=
  (lipschitzWith_baireSupApprox hg n).continuous

/-- Bundled continuous map in $C(X, \mathbb{R})$ associated to `baireSupApprox g n`. -/
noncomputable def baireSupApproxContinuousMap (g : X → ℝ) (hg : BddAbove (range g)) (n : ℕ) :
    C(X, ℝ) :=
  ⟨baireSupApprox g n, continuous_baireSupApprox hg n⟩

/-- Explicit constructor unfolding of `baireSupApproxContinuousMap`. -/
theorem baireSupApproxContinuousMap_def (g : X → ℝ) (hg : BddAbove (range g)) (n : ℕ) :
    baireSupApproxContinuousMap g hg n = ⟨baireSupApprox g n, continuous_baireSupApprox hg n⟩ := rfl

/-- Evaluation of `baireSupApproxContinuousMap` agrees with `baireSupApprox`. -/
@[simp, grind =] theorem baireSupApproxContinuousMap_apply
    (g : X → ℝ) (hg : BddAbove (range g)) (n : ℕ) (x : X) :
    baireSupApproxContinuousMap g hg n x = baireSupApprox g n x := rfl

/-- Every `baireSupApproxContinuousMap g hg n` lies in `continuousMajorantSet g`. -/
theorem baireSupApproxContinuousMap_mem_continuousMajorantSet
    {g : X → ℝ} (hg : BddAbove (range g)) (n : ℕ) :
    baireSupApproxContinuousMap g hg n ∈ continuousMajorantSet g :=
  mem_continuousMajorantSet_iff.mpr (le_baireSupApprox hg n)

/-- Each Baire infimum approximant minorizes $g$ pointwise: $h_n \le g$. -/
theorem baireInfApprox_le {g : X → ℝ} (hg : BddBelow (range g)) (n : ℕ) :
    baireInfApprox g n ≤ g := fun x ↦ by
  have h := le_baireSupApprox (bddAbove_range_neg_of_bddBelow hg) n x
  simp only [Pi.neg_apply, baireSupApprox_neg] at h
  linarith

/-- Greatest-lower-bound introduction rule for `baireInfApprox g n x`. -/
theorem le_baireInfApprox_of_forall_le {g : X → ℝ} (n : ℕ) (x : X) {c : ℝ}
    (hc : ∀ y : X, c ≤ g y + ((n : ℝ) + 1) * dist x y) :
    c ≤ baireInfApprox g n x := by
  have h := baireSupApprox_le_of_forall_le (g := -g) n x (C := -c) fun y ↦ by
    simp only [Pi.neg_apply]
    linarith [hc y]
  rw [baireSupApprox_neg] at h
  linarith

/-- Global lower bound $\inf_{y \in X} g(y) \le h_n(x)$ for `baireInfApprox`. -/
theorem sInf_range_le_baireInfApprox {g : X → ℝ} (hg : BddBelow (range g)) (n : ℕ) (x : X) :
    sInf (range g) ≤ baireInfApprox g n x := by
  refine le_baireInfApprox_of_forall_le n x fun y ↦ ?_
  have hd : 0 ≤ ((n : ℝ) + 1) * dist x y := mul_nonneg (by positivity) dist_nonneg
  linarith [csInf_le hg ⟨y, rfl⟩]

/-- Global upper bound $h_n(x) \le \sup_{y \in X} g(y)$ for `baireInfApprox`. -/
theorem baireInfApprox_le_sSup_range {g : X → ℝ}
    (hbelow : BddBelow (range g)) (habove : BddAbove (range g)) (n : ℕ) (x : X) :
    baireInfApprox g n x ≤ sSup (range g) :=
  (baireInfApprox_le hbelow n x).trans (le_csSup habove ⟨x, rfl⟩)

/-- Uniform absolute-value bound $|h_n(x)| \le M$ when $|g(y)| \le M$ for all $y \in X$. -/
theorem abs_baireInfApprox_le {g : X → ℝ} {M : ℝ} (hM : ∀ y : X, |g y| ≤ M) (n : ℕ) (x : X) :
    |baireInfApprox g n x| ≤ M := by
  have h := abs_baireSupApprox_le (g := -g)
    (fun y ↦ by simpa only [Pi.neg_apply, abs_neg] using hM y) n x
  simpa only [baireSupApprox_neg, abs_neg] using h

/-- The sequence `baireInfApprox g` is monotone in $n$: $m \le n \implies h_m \le h_n$. -/
theorem baireInfApprox_monotone {g : X → ℝ} (hg : BddBelow (range g)) :
    Monotone (baireInfApprox g) := fun m n hmn x ↦ by
  have h := baireSupApprox_antitone (bddAbove_range_neg_of_bddBelow hg) hmn x
  simpa only [baireSupApprox_neg, neg_le_neg_iff] using h

/-- Stepwise increase $h_n \le h_{n+1}$ of `baireInfApprox`. -/
theorem le_baireInfApprox_succ {g : X → ℝ} (hg : BddBelow (range g)) (n : ℕ) :
    baireInfApprox g n ≤ baireInfApprox g (n + 1) :=
  baireInfApprox_monotone hg (Nat.le_succ n)

/-- Each `baireInfApprox g n` is $(n + 1)$-Lipschitz when $g$ is bounded below. -/
theorem lipschitzWith_baireInfApprox {g : X → ℝ} (hg : BddBelow (range g)) (n : ℕ) :
    LipschitzWith (n + 1) (baireInfApprox g n) := by
  have h := (lipschitzWith_baireSupApprox (bddAbove_range_neg_of_bddBelow hg) n).neg
  have heq : -baireSupApprox (-g) n = baireInfApprox g n :=
    funext fun x ↦ by simp only [Pi.neg_apply, baireSupApprox_neg, neg_neg]
  exact heq ▸ h

/-- Continuity of `baireInfApprox g n` when $g$ is bounded below. -/
theorem continuous_baireInfApprox {g : X → ℝ} (hg : BddBelow (range g)) (n : ℕ) :
    Continuous (baireInfApprox g n) :=
  (lipschitzWith_baireInfApprox hg n).continuous

/-- Bundled continuous map in $C(X, \mathbb{R})$ associated to `baireInfApprox g n`. -/
noncomputable def baireInfApproxContinuousMap (g : X → ℝ) (hg : BddBelow (range g)) (n : ℕ) :
    C(X, ℝ) :=
  ⟨baireInfApprox g n, continuous_baireInfApprox hg n⟩

/-- Explicit constructor unfolding of `baireInfApproxContinuousMap`. -/
theorem baireInfApproxContinuousMap_def (g : X → ℝ) (hg : BddBelow (range g)) (n : ℕ) :
    baireInfApproxContinuousMap g hg n = ⟨baireInfApprox g n, continuous_baireInfApprox hg n⟩ := rfl

/-- Evaluation of `baireInfApproxContinuousMap` agrees with `baireInfApprox`. -/
@[simp, grind =] theorem baireInfApproxContinuousMap_apply
    (g : X → ℝ) (hg : BddBelow (range g)) (n : ℕ) (x : X) :
    baireInfApproxContinuousMap g hg n x = baireInfApprox g n x := rfl

/-- Every `baireInfApproxContinuousMap g hg n` lies in `continuousMinorantSet g`. -/
theorem baireInfApproxContinuousMap_mem_continuousMinorantSet
    {g : X → ℝ} (hg : BddBelow (range g)) (n : ℕ) :
    baireInfApproxContinuousMap g hg n ∈ continuousMinorantSet g :=
  mem_continuousMinorantSet_iff.mpr (baireInfApprox_le hg n)

/-- Bridge to `TauCeti.lscApproxAux`: whenever $0 \le g \le n + 1$ on $X$, `baireInfApprox g n`
coincides with the truncated inf-convolution `TauCeti.lscApproxAux` at truncation level $n + 1$. -/
theorem baireInfApprox_eq_lscApproxAux_succ {g : X → ℝ} {n : ℕ}
    (h0 : ∀ y, 0 ≤ g y) (hn : ∀ y, g y ≤ (n : ℝ) + 1) (x : X) :
    baireInfApprox g n x = TauCeti.lscApproxAux (fun y ↦ ENNReal.ofReal (g y)) (n + 1) x := by
  have htrunc : ∀ y : X, (ENNReal.ofReal (g y) ⊓ ((n + 1 : ℕ) : ℝ≥0∞)).toReal = g y := fun y ↦ by
    have hle : ENNReal.ofReal (g y) ≤ ((n + 1 : ℕ) : ℝ≥0∞) :=
      (ENNReal.ofReal_le_ofReal (by exact_mod_cast hn y)).trans (ENNReal.ofReal_natCast (n + 1)).le
    rw [inf_eq_left.mpr hle, ENNReal.toReal_ofReal (h0 y)]
  refine le_antisymm (TauCeti.le_lscApproxAux fun y ↦ ?_)
    (le_baireInfApprox_of_forall_le n x fun y ↦ ?_)
  · rw [htrunc y, Nat.cast_add, Nat.cast_one, baireInfApprox_apply]
    exact csInf_le ⟨0, forall_mem_range.2 fun z ↦ by have := h0 z; positivity⟩ ⟨y, rfl⟩
  · have hadd := TauCeti.lscApproxAux_le_add (fun z ↦ ENNReal.ofReal (g z)) (n + 1) x y
    rwa [htrunc y, Nat.cast_add, Nat.cast_one] at hadd

/-- Pointwise convergence $f_n(x) \to g(x)$ as $n \to \infty$ at any point $x$ where $g$ is upper
semicontinuous, assuming $g$ is bounded above. -/
theorem tendsto_baireSupApprox_of_upperSemicontinuousAt {g : X → ℝ} (hg : BddAbove (range g))
    {x : X} (hx : UpperSemicontinuousAt g x) :
    Tendsto (fun n : ℕ ↦ baireSupApprox g n x) atTop (𝓝 (g x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (hx (g x + ε / 2) (lt_add_of_pos_right (g x) (half_pos hε)))
  have ⟨M, hM⟩ := hg
  obtain ⟨N, hN⟩ := exists_nat_ge ((M - g x) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hge : g x ≤ baireSupApprox g n x := le_baireSupApprox hg n x
  have hle : baireSupApprox g n x ≤ g x + ε / 2 := by
    refine baireSupApprox_le_of_forall_le n x fun y ↦ ?_
    rcases lt_or_ge (dist x y) δ with hlt | hδ_le
    · have hy : g y < g x + ε / 2 := hδ (by rwa [dist_comm])
      have hd : 0 ≤ ((n : ℝ) + 1) * dist x y := mul_nonneg (by positivity) dist_nonneg
      linarith
    · have hn_ge : (M - g x) / δ ≤ (n : ℝ) + 1 := by
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have hmul₁ : M - g x ≤ ((n : ℝ) + 1) * δ := (div_le_iff₀ hδ_pos).mp hn_ge
      have hmul₂ : ((n : ℝ) + 1) * δ ≤ ((n : ℝ) + 1) * dist x y :=
        mul_le_mul_of_nonneg_left hδ_le (by positivity)
      linarith [hM ⟨y, rfl⟩]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

/-- Baire's pointwise convergence theorem for bounded-above upper semicontinuous functions. -/
theorem tendsto_baireSupApprox {g : X → ℝ} (hg : BddAbove (range g))
    (husc : UpperSemicontinuous g) (x : X) :
    Tendsto (fun n : ℕ ↦ baireSupApprox g n x) atTop (𝓝 (g x)) :=
  tendsto_baireSupApprox_of_upperSemicontinuousAt hg (husc x)

/-- Pointwise infimum representation $g(x) = \inf \{\varphi(x) \mid \varphi \in C^0(X, \ge g)\}$
for any bounded-above upper semicontinuous function $g : X \to \mathbb{R}$ on a pseudometric
space. -/
theorem eq_sInf_continuousMajorantSet {g : X → ℝ} (hg : BddAbove (range g))
    (husc : UpperSemicontinuous g) (x : X) :
    g x = sInf ((fun φ : C(X, ℝ) ↦ φ x) '' continuousMajorantSet g) := by
  refine le_antisymm (le_csInf (image_eval_continuousMajorantSet_nonempty hg x) ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rintro r ⟨φ, hφ, rfl⟩
    exact mem_continuousMajorantSet_iff.mp hφ x
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_baireSupApprox hg husc x) ε hε
    have hdist := hN N le_rfl
    rw [Real.dist_eq] at hdist
    have hle_N : baireSupApprox g N x ≤ g x + ε := by linarith [(abs_lt.mp hdist).2]
    exact (csInf_le (bddBelow_image_eval_continuousMajorantSet g x)
      ⟨baireSupApproxContinuousMap g hg N,
        baireSupApproxContinuousMap_mem_continuousMajorantSet hg N, rfl⟩).trans hle_N

/-- Pointwise Baire supremum convergence on a compact pseudometric space. -/
theorem UpperSemicontinuous.tendsto_baireSupApprox [CompactSpace X] {g : X → ℝ}
    (husc : UpperSemicontinuous g) (x : X) :
    Tendsto (fun n : ℕ ↦ baireSupApprox g n x) atTop (𝓝 (g x)) :=
  _root_.tendsto_baireSupApprox husc.bddAbove_range husc x

/-- Pointwise continuous-majorant infimum identity on a compact pseudometric space. -/
theorem UpperSemicontinuous.eq_sInf_continuousMajorantSet [CompactSpace X] {g : X → ℝ}
    (husc : UpperSemicontinuous g) (x : X) :
    g x = sInf ((fun φ : C(X, ℝ) ↦ φ x) '' continuousMajorantSet g) :=
  _root_.eq_sInf_continuousMajorantSet husc.bddAbove_range husc x

/-- Pointwise convergence $h_n(x) \to g(x)$ as $n \to \infty$ at any point $x$ where $g$ is lower
semicontinuous, assuming $g$ is bounded below. -/
theorem tendsto_baireInfApprox_of_lowerSemicontinuousAt {g : X → ℝ} (hg : BddBelow (range g))
    {x : X} (hx : LowerSemicontinuousAt g x) :
    Tendsto (fun n : ℕ ↦ baireInfApprox g n x) atTop (𝓝 (g x)) := by
  have h := (tendsto_baireSupApprox_of_upperSemicontinuousAt
    (bddAbove_range_neg_of_bddBelow hg) hx.neg).neg
  simpa only [Pi.neg_apply, baireSupApprox_neg, neg_neg] using h

/-- Baire's pointwise convergence theorem for bounded-below lower semicontinuous functions. -/
theorem tendsto_baireInfApprox {g : X → ℝ} (hg : BddBelow (range g))
    (hlsc : LowerSemicontinuous g) (x : X) :
    Tendsto (fun n : ℕ ↦ baireInfApprox g n x) atTop (𝓝 (g x)) :=
  tendsto_baireInfApprox_of_lowerSemicontinuousAt hg (hlsc x)

/-- Pointwise supremum representation $g(x) = \sup \{\varphi(x) \mid \varphi \in C^0(X, \le g)\}$
for any bounded-below lower semicontinuous function $g : X \to \mathbb{R}$ on a pseudometric
space. -/
theorem eq_sSup_continuousMinorantSet {g : X → ℝ} (hg : BddBelow (range g))
    (hlsc : LowerSemicontinuous g) (x : X) :
    g x = sSup ((fun φ : C(X, ℝ) ↦ φ x) '' continuousMinorantSet g) := by
  rw [image_continuousMinorantSet_eq_neg (fun φ ↦ neg_apply φ x) g, Real.sSup_neg]
  have h := eq_sInf_continuousMajorantSet (bddAbove_range_neg_of_bddBelow hg) hlsc.neg x
  simp only [Pi.neg_apply] at h
  linarith

/-- Pointwise Baire infimum convergence on a compact pseudometric space. -/
theorem LowerSemicontinuous.tendsto_baireInfApprox [CompactSpace X] {g : X → ℝ}
    (hlsc : LowerSemicontinuous g) (x : X) :
    Tendsto (fun n : ℕ ↦ baireInfApprox g n x) atTop (𝓝 (g x)) :=
  _root_.tendsto_baireInfApprox hlsc.bddBelow_range hlsc x

/-- Pointwise continuous-minorant supremum identity on a compact pseudometric space. -/
theorem LowerSemicontinuous.eq_sSup_continuousMinorantSet [CompactSpace X] {g : X → ℝ}
    (hlsc : LowerSemicontinuous g) (x : X) :
    g x = sSup ((fun φ : C(X, ℝ) ↦ φ x) '' continuousMinorantSet g) :=
  _root_.eq_sSup_continuousMinorantSet hlsc.bddBelow_range hlsc x

end BaireApproximation

section TopologicalIntegralBounds

open MeasureTheory Set Filter

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- On a compact space, $\{\int \varphi \, d\mu \mid \varphi \in C^0(X, \ge g)\}$ is nonempty for
any upper semicontinuous $g$. -/
theorem image_integral_continuousMajorantSet_nonempty [CompactSpace X] {g : X → ℝ}
    (husc : UpperSemicontinuous g) :
    ((fun φ : C(X, ℝ) ↦ ∫ x, φ x ∂μ) '' continuousMajorantSet g).Nonempty :=
  (continuousMajorantSet_nonempty_of_bddAbove husc.bddAbove_range).image _

/-- On a compact space, $\{\int \varphi \, d\mu \mid \varphi \in C^0(X, \le g)\}$ is nonempty for
any lower semicontinuous $g$. -/
theorem image_integral_continuousMinorantSet_nonempty [CompactSpace X] {g : X → ℝ}
    (hlsc : LowerSemicontinuous g) :
    ((fun φ : C(X, ℝ) ↦ ∫ x, φ x ∂μ) '' continuousMinorantSet g).Nonempty :=
  (continuousMinorantSet_nonempty_of_bddBelow hlsc.bddBelow_range).image _

variable [OpensMeasurableSpace X] [IsFiniteMeasure μ]

/-- Any bounded upper semicontinuous function $g : X \to \mathbb{R}$ is Bochner integrable with
respect to any finite measure on a space with measurable open sets. -/
theorem integrable_of_bddBelow_of_bddAbove_of_upperSemicontinuous {g : X → ℝ}
    (hbelow : BddBelow (range g)) (habove : BddAbove (range g)) (husc : UpperSemicontinuous g) :
    Integrable g μ := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_bddBelow_range_of_bddAbove_range hbelow habove
  refine Integrable.of_bound husc.measurable.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hC x

/-- Any bounded lower semicontinuous function $g : X \to \mathbb{R}$ is Bochner integrable with
respect to any finite measure on a space with measurable open sets. -/
theorem integrable_of_bddBelow_of_bddAbove_of_lowerSemicontinuous {g : X → ℝ}
    (hbelow : BddBelow (range g)) (habove : BddAbove (range g)) (hlsc : LowerSemicontinuous g) :
    Integrable g μ := by
  have h := integrable_of_bddBelow_of_bddAbove_of_upperSemicontinuous (μ := μ)
    (bddBelow_range_neg_of_bddAbove habove) (bddAbove_range_neg_of_bddBelow hbelow) hlsc.neg
  simpa only [neg_neg] using h.neg

/-- Every continuous real-valued map on a compact space is Bochner integrable with respect to any
finite measure on a space with measurable open sets. -/
theorem ContinuousMap.integrable_of_compactSpace [CompactSpace X] (φ : C(X, ℝ)) :
    Integrable φ μ :=
  integrable_of_bddBelow_of_bddAbove_of_upperSemicontinuous
    φ.continuous.lowerSemicontinuous.bddBelow_range
    φ.continuous.upperSemicontinuous.bddAbove_range φ.continuous.upperSemicontinuous

/-- Bochner integrability of a bounded-below upper semicontinuous function on a compact space. -/
theorem UpperSemicontinuous.integrable_of_bddBelow [CompactSpace X] {g : X → ℝ}
    (husc : UpperSemicontinuous g) (hbelow : BddBelow (range g)) :
    Integrable g μ :=
  integrable_of_bddBelow_of_bddAbove_of_upperSemicontinuous hbelow husc.bddAbove_range husc

/-- Bochner integrability of a bounded-above lower semicontinuous function on a compact space. -/
theorem LowerSemicontinuous.integrable_of_bddAbove [CompactSpace X] {g : X → ℝ}
    (hlsc : LowerSemicontinuous g) (habove : BddAbove (range g)) :
    Integrable g μ :=
  integrable_of_bddBelow_of_bddAbove_of_lowerSemicontinuous hlsc.bddBelow_range habove hlsc

/-- On a compact space, $\{\int \varphi \, d\mu \mid \varphi \in C^0(X, \ge g)\}$ is bounded below
by $\int g \, d\mu$ for any bounded-below upper semicontinuous $g$. -/
theorem bddBelow_image_integral_continuousMajorantSet [CompactSpace X] {g : X → ℝ}
    (hbelow : BddBelow (range g)) (husc : UpperSemicontinuous g) :
    BddBelow ((fun φ : C(X, ℝ) ↦ ∫ x, φ x ∂μ) '' continuousMajorantSet g) := by
  refine ⟨∫ x, g x ∂μ, ?_⟩
  rintro r ⟨φ, hφ, rfl⟩
  exact integral_mono (husc.integrable_of_bddBelow hbelow)
    (φ.integrable_of_compactSpace (μ := μ)) (mem_continuousMajorantSet_iff.mp hφ)

/-- On a compact space, $\{\int \varphi \, d\mu \mid \varphi \in C^0(X, \le g)\}$ is bounded above
by $\int g \, d\mu$ for any bounded-above lower semicontinuous $g$. -/
theorem bddAbove_image_integral_continuousMinorantSet [CompactSpace X] {g : X → ℝ}
    (habove : BddAbove (range g)) (hlsc : LowerSemicontinuous g) :
    BddAbove ((fun φ : C(X, ℝ) ↦ ∫ x, φ x ∂μ) '' continuousMinorantSet g) := by
  refine ⟨∫ x, g x ∂μ, ?_⟩
  rintro r ⟨φ, hφ, rfl⟩
  exact integral_mono (φ.integrable_of_compactSpace (μ := μ))
    (hlsc.integrable_of_bddAbove habove) (mem_continuousMinorantSet_iff.mp hφ)

end TopologicalIntegralBounds

section BaireIntegralConvergence

open MeasureTheory Set Filter
open scoped Topology Pointwise

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
variable [OpensMeasurableSpace X] [IsFiniteMeasure μ]

/-- Bochner integrability of `baireSupApprox g n` when $g$ is bounded. -/
theorem integrable_baireSupApprox {g : X → ℝ}
    (hbelow : BddBelow (range g)) (habove : BddAbove (range g)) (n : ℕ) :
    Integrable (baireSupApprox g n) μ := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_bddBelow_range_of_bddAbove_range hbelow habove
  refine Integrable.of_bound
    (continuous_baireSupApprox habove n).measurable.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_baireSupApprox_le hC n x

/-- Bochner integrability of `baireInfApprox g n` when $g$ is bounded. -/
theorem integrable_baireInfApprox {g : X → ℝ}
    (hbelow : BddBelow (range g)) (habove : BddAbove (range g)) (n : ℕ) :
    Integrable (baireInfApprox g n) μ := by
  have h := integrable_baireSupApprox (μ := μ)
    (bddBelow_range_neg_of_bddAbove habove) (bddAbove_range_neg_of_bddBelow hbelow) n
  have heq : -baireSupApprox (-g) n = baireInfApprox g n :=
    funext fun x ↦ by simp only [Pi.neg_apply, baireSupApprox_neg, neg_neg]
  exact heq ▸ h.neg

/-- Convergence of Bochner integrals $\int f_n \, d\mu \to \int g \, d\mu$ for the Baire supremum
approximants of a bounded upper semicontinuous function $g$ against a finite measure. -/
theorem tendsto_integral_baireSupApprox {g : X → ℝ}
    (hbelow : BddBelow (range g)) (habove : BddAbove (range g)) (husc : UpperSemicontinuous g) :
    Tendsto (fun n : ℕ ↦ ∫ x, baireSupApprox g n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  obtain ⟨C, h_abs⟩ := exists_abs_le_of_bddBelow_range_of_bddAbove_range hbelow habove
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun n ↦
      (continuous_baireSupApprox habove n).measurable.aestronglyMeasurable)
    ⟨C, Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_⟩
    (Eventually.of_forall fun x ↦ tendsto_baireSupApprox habove husc x)
  rw [Real.norm_eq_abs]
  exact abs_baireSupApprox_le h_abs n x

/-- Convergence of Bochner integrals $\int h_n \, d\mu \to \int g \, d\mu$ for the Baire infimum
approximants of a bounded lower semicontinuous function $g$ against a finite measure. -/
theorem tendsto_integral_baireInfApprox {g : X → ℝ}
    (hbelow : BddBelow (range g)) (habove : BddAbove (range g)) (hlsc : LowerSemicontinuous g) :
    Tendsto (fun n : ℕ ↦ ∫ x, baireInfApprox g n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have h := (tendsto_integral_baireSupApprox (μ := μ)
    (bddBelow_range_neg_of_bddAbove habove) (bddAbove_range_neg_of_bddBelow hbelow) hlsc.neg).neg
  have hfun : (fun n : ℕ ↦ -∫ x, baireSupApprox (-g) n x ∂μ) =
      fun n : ℕ ↦ ∫ x, baireInfApprox g n x ∂μ := by
    ext n
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [baireSupApprox_neg, neg_neg])
  have hlim : -∫ x, (-g) x ∂μ = ∫ x, g x ∂μ := by rw [Pi.neg_def, integral_neg, neg_neg]
  rwa [hfun, hlim] at h

/-- Convergence of Bochner integrals $\int f_n \, d\mu \to \int g \, d\mu$ on a compact
pseudometric space. -/
theorem UpperSemicontinuous.tendsto_integral_baireSupApprox [CompactSpace X] {g : X → ℝ}
    (husc : UpperSemicontinuous g) (hbelow : BddBelow (range g)) :
    Tendsto (fun n : ℕ ↦ ∫ x, baireSupApprox g n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
  _root_.tendsto_integral_baireSupApprox hbelow husc.bddAbove_range husc

/-- Convergence of Bochner integrals $\int h_n \, d\mu \to \int g \, d\mu$ on a compact
pseudometric space. -/
theorem LowerSemicontinuous.tendsto_integral_baireInfApprox [CompactSpace X] {g : X → ℝ}
    (hlsc : LowerSemicontinuous g) (habove : BddAbove (range g)) :
    Tendsto (fun n : ℕ ↦ ∫ x, baireInfApprox g n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
  _root_.tendsto_integral_baireInfApprox hlsc.bddBelow_range habove hlsc

/-- Finite-measure integral infimum identity on a compact pseudometric space: for bounded-below
upper semicontinuous $g : X \to \mathbb{R}$,
$\int g \, d\mu = \inf \{\int \varphi \, d\mu \mid \varphi \in C^0(X, \ge g)\}$. -/
theorem UpperSemicontinuous.integral_eq_sInf_continuousMajorantSet [CompactSpace X] {g : X → ℝ}
    (husc : UpperSemicontinuous g) (hbelow : BddBelow (range g)) :
    ∫ x, g x ∂μ = sInf ((fun φ : C(X, ℝ) ↦ ∫ x, φ x ∂μ) '' continuousMajorantSet g) := by
  refine le_antisymm (le_csInf (image_integral_continuousMajorantSet_nonempty (μ := μ) husc) ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rintro r ⟨φ, hφ, rfl⟩
    exact integral_mono (husc.integrable_of_bddBelow hbelow)
      (φ.integrable_of_compactSpace (μ := μ)) (mem_continuousMajorantSet_iff.mp hφ)
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (husc.tendsto_integral_baireSupApprox (μ := μ) hbelow) ε hε
    have hdist := hN N le_rfl
    rw [Real.dist_eq] at hdist
    have hle_N : ∫ x, baireSupApprox g N x ∂μ ≤ ∫ x, g x ∂μ + ε := by linarith [(abs_lt.mp hdist).2]
    exact (csInf_le (bddBelow_image_integral_continuousMajorantSet (μ := μ) hbelow husc)
      ⟨baireSupApproxContinuousMap g husc.bddAbove_range N,
        baireSupApproxContinuousMap_mem_continuousMajorantSet husc.bddAbove_range N, rfl⟩).trans
      hle_N

/-- Finite-measure integral supremum identity on a compact pseudometric space: for bounded-above
lower semicontinuous $g : X \to \mathbb{R}$,
$\int g \, d\mu = \sup \{\int \varphi \, d\mu \mid \varphi \in C^0(X, \le g)\}$. -/
theorem LowerSemicontinuous.integral_eq_sSup_continuousMinorantSet [CompactSpace X] {g : X → ℝ}
    (hlsc : LowerSemicontinuous g) (habove : BddAbove (range g)) :
    ∫ x, g x ∂μ = sSup ((fun φ : C(X, ℝ) ↦ ∫ x, φ x ∂μ) '' continuousMinorantSet g) := by
  rw [image_continuousMinorantSet_eq_neg (fun φ ↦ integral_neg (φ : X → ℝ)) g, Real.sSup_neg]
  have h := hlsc.neg.integral_eq_sInf_continuousMajorantSet (μ := μ)
    (bddBelow_range_neg_of_bddAbove habove)
  have hint : (∫ x, (-g) x ∂μ) = -∫ x, g x ∂μ := integral_neg g
  rw [hint] at h
  linarith

end BaireIntegralConvergence

section ConcreteBaireWitnesses

open Set

private lemma bddAbove_range_indUpperPos : BddAbove (range indUpperPos) :=
  ⟨1, by rintro _ ⟨y, rfl⟩; exact indUpperPos_le_one y⟩

private lemma baireSupApprox_indUpperPos_neg_quarter_le (n : ℕ) :
    baireSupApprox indUpperPos n (-1 / 4 : ℝ) ≤ max (1 - ((n : ℝ) + 1) / 4) 0 := by
  refine baireSupApprox_le_of_forall_le n (-1 / 4 : ℝ) fun y ↦ ?_
  rcases le_or_gt 0 y with hy | hy
  · rw [indUpperPos_of_nonneg hy, Real.dist_eq, abs_of_nonpos (by linarith)]
    have hle : 1 - ((n : ℝ) + 1) * (-(-1 / 4 - y)) ≤ 1 - ((n : ℝ) + 1) / 4 := by nlinarith
    exact hle.trans (le_max_left _ _)
  · rw [indUpperPos_of_neg hy]
    have hd : 0 ≤ ((n : ℝ) + 1) * dist (-1 / 4 : ℝ) y := mul_nonneg (by positivity) dist_nonneg
    exact (show 0 - ((n : ℝ) + 1) * dist (-1 / 4 : ℝ) y ≤ 0 by linarith).trans (le_max_right _ _)

/-- Explicit evaluation `baireSupApprox indUpperPos 0 (-1 / 4) = 3 / 4` at a negative point. -/
theorem baireSupApprox_indUpperPos_zero_neg_quarter :
    baireSupApprox indUpperPos 0 (-1 / 4 : ℝ) = 3 / 4 := by
  refine le_antisymm ((baireSupApprox_indUpperPos_neg_quarter_le 0).trans (by norm_num)) ?_
  rw [baireSupApprox_apply]
  refine le_trans ?_ (le_csSup
    (bddAbove_range_sub_mul_dist bddAbove_range_indUpperPos 0 (-1 / 4 : ℝ)) ⟨0, rfl⟩)
  dsimp only
  rw [indUpperPos_of_nonneg le_rfl, Real.dist_eq]
  norm_num

/-- Explicit evaluation `baireSupApprox indUpperPos 3 (-1 / 4) = 0`, witnessing strict decrease
across $n$ toward `indUpperPos (-1 / 4) = 0`. -/
theorem baireSupApprox_indUpperPos_three_neg_quarter :
    baireSupApprox indUpperPos 3 (-1 / 4 : ℝ) = 0 := by
  refine le_antisymm ((baireSupApprox_indUpperPos_neg_quarter_le 3).trans (by norm_num)) ?_
  have hge := le_baireSupApprox bddAbove_range_indUpperPos 3 (-1 / 4 : ℝ)
  simpa only [indUpperPos_of_neg (by norm_num : (-1 / 4 : ℝ) < 0)] using hge

/-- Concrete finite Borel measure witness on $[-1, 1]$: for the Dirac measure at $0 \in [-1, 1]$,
the infimum of $\int \varphi \, d\delta_0$ over the continuous majorants of $\mathbf{1}_{\{0\}}$
equals $1$. -/
theorem sInf_integral_dirac_Icc_origin_indicator :
    sInf ((fun φ : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
        ∫ x, φ x ∂(MeasureTheory.Measure.dirac ⟨0, by norm_num⟩)) ''
      continuousMajorantSet (Set.indicator {(⟨0, by norm_num⟩ : Set.Icc (-1 : ℝ) 1)} 1)) = 1 := by
  let x₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let g : Set.Icc (-1 : ℝ) 1 → ℝ := Set.indicator {x₀} 1
  have husc : UpperSemicontinuous g :=
    isClosed_singleton.upperSemicontinuous_indicator zero_le_one
  have hbelow : BddBelow (Set.range g) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x⟩
  rw [← husc.integral_eq_sInf_continuousMajorantSet (μ := MeasureTheory.Measure.dirac x₀) hbelow]
  rw [MeasureTheory.integral_dirac' g x₀ husc.measurable.stronglyMeasurable]
  simp only [g, Set.indicator_of_mem (Set.mem_singleton x₀), Pi.one_apply]

end ConcreteBaireWitnesses
